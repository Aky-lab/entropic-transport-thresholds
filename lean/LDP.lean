import Planar

open MeasureTheory Set Filter Topology
noncomputable section
namespace Selection

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]
variable {c : X → Y → ℝ} {b : ℝ} {x₀ : X}

/- Large deviations stated in exponential form. Upper bounds apply to
   Borel sets uniformly. Lower bounds use points of open sets. -/

def massOn (μ : Measure X) (ν : Measure Y) (c : X → Y → ℝ)
    (b : ℝ) (f : X → ℝ) (g : Y → ℝ) (A : Set (X × Y)) : ℝ :=
  ∫ z, A.indicator (rho b (fun p => slack c f g p.1 p.2)) z ∂μ.prod ν

def UpperRate (μ : Measure X) (ν : Measure Y) (c : X → Y → ℝ) (x₀ : X)
    (s : X × Y → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ b : ℝ, M ≤ b → ∀ f g,
    Solves μ ν c x₀ b f g → ∀ A : Set (X × Y), MeasurableSet A →
    ∀ a : ℝ, (∀ z ∈ A, a ≤ s z) → massOn μ ν c b f g A ≤ Real.exp (-b * (a - ε))

def LowerRate (μ : Measure X) (ν : Measure Y) (c : X → Y → ℝ) (x₀ : X)
    (s : X × Y → ℝ) : Prop :=
  ∀ A : Set (X × Y), IsOpen A → ∀ z ∈ A, ∀ ε : ℝ, 0 < ε →
    ∃ M : ℝ, 0 < M ∧ ∀ b : ℝ, M ≤ b → ∀ f g,
    Solves μ ν c x₀ b f g → Real.exp (-b * (s z + ε)) ≤ massOn μ ν c b f g A

variable {F : X → ℝ} {G : Y → ℝ}

omit [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] in
theorem ZeroLimit.upper
    (lim : ZeroLimit μ ν c x₀ F G) (cc : Continuous fun z : X × Y => c z.1 z.2) :
    UpperRate μ ν c x₀ (fun z => slack c F G z.1 z.2) := by
  intro ε he
  obtain ⟨M,hm,hM⟩ := lim (ε/2) (by linarith)
  refine ⟨M,hm,?_⟩
  intro b hb f g hs A ha a hl
  obtain ⟨hf,hg⟩ := hM b hb f g hs
  have hp := hm.trans_le hb
  let r (z : X × Y) := slack c f g z.1 z.2
  have hc : Continuous r := (cc.sub (hs.cf.comp continuous_fst)).sub (hs.cg.comp continuous_snd)
  let d := Real.exp (-b * (a - ε))
  have eq : (∫ _ : X × Y, d ∂μ.prod ν) = d := by simp
  refine le_trans ?_ eq.le
  apply integral_mono ((ci (crho b hc)).indicator ha) (integrable_const d)
  intro z
  by_cases hz : z ∈ A
  · rw [Set.indicator_of_mem hz]
    have low := hl z hz
    unfold slack at low
    have hh : a - ε ≤ r z := by
      unfold r slack
      linarith [abs_lt.mp (hf z.1),abs_lt.mp (hg z.2)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (neg_neg_of_pos hp).le)
  · rw [Set.indicator_of_notMem hz]
    exact (Real.exp_pos _).le


theorem ZeroLimit.lower
    (lim : ZeroLimit μ ν c x₀ F G) (cc : Continuous fun z : X × Y => c z.1 z.2)
    (cf : Continuous F) (cg : Continuous G) :
    LowerRate μ ν c x₀ (fun z => slack c F G z.1 z.2) := by
  intro A ha x hx ε he
  let s (z : X × Y) := slack c F G z.1 z.2
  have sc : Continuous s := (cc.sub (cf.comp continuous_fst)).sub (cg.comp continuous_snd)
  let U := A ∩ {z | s z < s x + ε / 3}
  have uo : IsOpen U := ha.inter (isOpen_lt sc continuous_const)
  have xu : x ∈ U := ⟨hx,by change s x < _; linarith⟩
  obtain ⟨w,zr,one,unit⟩ := exists_continuous_zero_one_of_isClosed uo.isClosed_compl
    (isClosed_singleton (x := x)) (Set.disjoint_singleton_right.mpr (not_not.mpr xu))
  let I := ∫ z, w z ∂μ.prod ν
  have atx : w x = 1 := one (mem_singleton x)
  have hi : 0 < I := integral_pos_of_integrable_nonneg_nonzero w.continuous (ci w.continuous)
    (fun z => (unit z).1) (x := x) (by rw [atx]; norm_num)
  obtain ⟨M,hm,hM⟩ := lim (ε/6) (by linarith)
  refine ⟨max M (1 / I / (ε/3)),lt_of_lt_of_le hm (le_max_left _ _),?_⟩
  intro b hb f g hs
  obtain ⟨hb1,hb2⟩ := max_le_iff.mp hb
  obtain ⟨hf,hg⟩ := hM b hb1 f g hs
  have hp := hm.trans_le hb1
  let r (z : X × Y) := slack c f g z.1 z.2
  have hc : Continuous r := (cc.sub (hs.cf.comp continuous_fst)).sub (hs.cg.comp continuous_snd)
  let d := Real.exp (-b * (s x + 2 * ε/3))
  have big : 1 ≤ Real.exp (b * (ε/3)) * I := by
    apply (div_le_iff₀ hi).mp
    have hh := (div_le_iff₀ (by linarith : 0 < ε/3)).mp hb2
    linarith [Real.add_one_le_exp (b * (ε/3))]
  have eq : d = Real.exp (-b * (s x + ε)) * Real.exp (b * (ε/3)) := by
    unfold d
    rw [← Real.exp_add]
    congr 1
    ring
  refine le_trans (b := d * I) ?_ ?_
  · rw [eq,mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos _).le big
  unfold I
  rw [← integral_const_mul]
  have iw : Integrable (fun z => d * w z) (μ.prod ν) := ci (continuous_const.mul w.continuous)
  apply integral_mono iw ((ci (crho b hc)).indicator ha.measurableSet)
  intro z
  by_cases hz : z ∈ U
  · rw [Set.indicator_of_mem hz.1]
    have low : s z < s x + ε/3 := hz.2
    have hh : r z ≤ s x + 2 * ε/3 := by
      change slack c F G z.1 z.2 < _ at low
      unfold slack at low
      unfold r slack
      linarith [abs_lt.mp (hf z.1),abs_lt.mp (hg z.2)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (unit z).2).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (neg_neg_of_pos hp).le))
  · have hh : w z = 0 := zr hz
    change d * w z ≤ _
    rw [hh,mul_zero]
    exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z

variable {x₁ x₂ : X → ℝ} {y₁ y₂ : Y → ℝ}

/-- The continuous slack of the uniform limit is a full large-deviation rate. -/
theorem planarLDP (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]
    (x₀ : X) (cx : Continuous x₁) (dx : Continuous x₂) (cy : Continuous y₁) (dy : Continuous y₂) :
    let c := quadCost x₁ x₂ y₁ y₂
    ∃ (F : X → ℝ) (G : Y → ℝ), Continuous F ∧ Continuous G ∧ F x₀ = 0 ∧
      ZeroLimit μ ν c x₀ F G ∧
      ∃ s : X × Y → ℝ, Continuous s ∧ (∀ z, s z = slack c F G z.1 z.2) ∧
        (∀ z, 0 ≤ s z) ∧ UpperRate μ ν c x₀ s ∧ LowerRate μ ν c x₀ s := by
  intro c
  obtain ⟨F,G,cf,cg,norm,le,lim⟩ := (planarTheorem μ ν x₀ cx dx cy dy).2
  have cc : Continuous (fun z : X × Y => c z.1 z.2) := by
    unfold c quadCost
    fun_prop
  refine ⟨F,G,cf,cg,norm,lim,(fun z => slack c F G z.1 z.2),
    (cc.sub (cf.comp continuous_fst)).sub (cg.comp continuous_snd),
    fun _ => rfl,?_,lim.upper cc,lim.lower cc cf cg⟩
  intro z
  unfold slack c
  linarith [le z.1 z.2]

end Selection

#print axioms Selection.planarTheorem
#print axioms Selection.planarLDP
