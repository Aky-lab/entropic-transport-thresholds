import Ascoli
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open MeasureTheory Set Filter Topology
noncomputable section
namespace Selection

/- Existence for each positive temperature. The two one-sided
   normalizations are nonexpansive and strictly decrease nonconstant
   differences. Compactness supplies a point of least displacement. -/

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
variable [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
variable [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
variable {c : X → Y → ℝ} {b : ℝ}

abbrev BC (X : Type*) [MetricSpace X] := BoundedContinuousFunction X ℝ

def Rows (ν : Measure Y) (c : X → Y → ℝ) (b : ℝ) (f : X → ℝ) (g : Y → ℝ) :=
  ∀ x, (∫ y, rho b (slack c f g x) y ∂ν) = 1

/-- Solve one marginal by a logarithm. -/
lemma solve_rows (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    (cc : Continuous fun z : X × Y => c z.1 z.2)
    (hp : 0 < b) (g : BC Y) : ∃ f : BC X, Rows ν c b f g := by
  let a (x : X) (y : Y) := c x y - g y
  let I (x : X) := ∫ y, rho b (a x) y ∂ν
  let f (x : X) := -Real.log (I x) / b
  have hj (x : X) : 0 < I x := by
    have hc : Continuous (a x) :=
      (cc.comp (continuous_const.prodMk continuous_id)).sub g.continuous
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure ν
    exact integral_pos_of_integrable_nonneg_nonzero (crho _ hc) (ci (crho _ hc))
      (fun _ => (Real.exp_pos _).le) (x := y) (Real.exp_pos _).ne'
  have row : Rows ν c b f g := by
    intro x
    have eq : rho b (slack c f g x) = fun y => (I x)⁻¹ * rho b (a x) y := by
      funext y
      have hh : -b * slack c f g x y = -Real.log (I x) + -b * a x y := by
        unfold slack f a
        field_simp
        ring
      unfold rho
      rw [hh, Real.exp_add, Real.exp_neg, Real.exp_log (hj x)]
    rw [eq,integral_const_mul]
    exact inv_mul_cancel₀ (hj x).ne'
  have osc : Osc c (fun _ : Unit => f) :=
    osc_row (ν := ν) (g := fun _ => ⇑g) (β := fun _ => b) cc
      (fun _ => g.continuous) (fun _ => hp) (fun _ => row)
  have cf : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    obtain ⟨δ,hd,hδ⟩ := Metric.uniformEquicontinuous_iff.mp (osc.uniform cc) ε he
    exact ⟨δ,hd,fun u hu => hδ u x hu ()⟩
  exact ⟨BoundedContinuousFunction.mkOfCompact ⟨f,cf⟩,row⟩

lemma dense_equal {a d : Y → ℝ} (hp : 0 < b) (ha : Continuous a) (hd : Continuous d)
    (eq : (∫ z, rho b a z ∂ν) = ∫ z, rho b d z ∂ν)
    (hle : ∀ y, a y ≤ d y) (y : Y) : a y = d y := by
  by_contra hn
  have pos : 0 < rho b a y - rho b d y := sub_pos.mpr
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left ((hle y).lt_of_ne hn) (neg_neg_of_pos hp)))
  have hc : Continuous (fun z => rho b a z - rho b d z) := (crho _ ha).sub (crho _ hd)
  have hp' : 0 ≤ (fun z => rho b a z - rho b d z) := fun z => sub_nonneg.mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hle z) (neg_neg_of_pos hp).le))
  have he := integral_pos_of_integrable_nonneg_nonzero hc (ci (μ := ν) hc) hp' pos.ne'
  rw [integral_sub (ci (crho _ ha)) (ci (crho _ hd)), eq, sub_self] at he
  exact lt_irrefl _ he


variable {f f' : BC X} {g g' : BC Y}

omit [CompactSpace X] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma slice (cc : Continuous fun z : X × Y => c z.1 z.2)
    (f : BC X) (g : BC Y) (x : X) : Continuous (slack c f g x) :=
  ((cc.comp (continuous_const.prodMk continuous_id)).sub continuous_const).sub g.continuous

omit [CompactSpace X] in
lemma Rows.shift (h : Rows ν c b f g) (k : Rows ν c b f' g')
    (cc : Continuous fun z : X × Y => c z.1 z.2) (hp : 0 < b)
    {d : ℝ} (hd : ∀ y, g' y - g y ≤ d) (x : X) : f x - f' x ≤ d := by
  obtain ⟨y,hy⟩ := crosses hp (slice cc f g x) (slice cc f' g' x) ((h x).trans (k x).symm)
  unfold slack at hy
  linarith [hd y]

omit [CompactSpace X] in
lemma Rows.strict (h : Rows ν c b f g) (k : Rows ν c b f' g')
    (cc : Continuous fun z : X × Y => c z.1 z.2) (hp : 0 < b)
    {d : ℝ} (hd : ∀ y, g' y - g y ≤ d) (hs : ∃ y, g' y - g y < d)
    (x : X) : f x - f' x < d := by
  by_contra! hge
  obtain ⟨y,hy⟩ := hs
  have hh : ∀ z, slack c f g x z ≤ slack c f' g' x z := by
    intro z
    unfold slack
    linarith [hd z]
  have he := dense_equal hp (slice cc f g x) (slice cc f' g' x)
    ((h x).trans (k x).symm) hh y
  unfold slack at he
  linarith

omit [CompactSpace X] in
lemma Rows.nonexp (h : Rows ν c b f g) (k : Rows ν c b f' g')
    (cc : Continuous fun z : X × Y => c z.1 z.2) (hp : 0 < b) :
    dist f f' ≤ dist g g' := by
  have bound (y : Y) : |g y - g' y| ≤ dist g g' := by
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  rw [BoundedContinuousFunction.dist_le dist_nonneg]
  intro x
  rw [Real.dist_eq, abs_le]
  have a := h.shift k cc hp (d := dist g g') (fun y => by linarith [abs_le.mp (bound y)]) x
  have e := k.shift h cc hp (d := dist g g') (fun y => (abs_le.mp (bound y)).2) x
  constructor <;> linarith

lemma Rows.strict_dist [Nonempty X] (h : Rows ν c b f g) (k : Rows ν c b f' g')
    (cc : Continuous fun z : X × Y => c z.1 z.2) (hp : 0 < b)
    (a : ∃ y, g y ≤ g' y) (e : ∃ y, g' y ≤ g y) (ne : g ≠ g') :
    dist f f' < dist g g' := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f.continuous.dist f'.continuous).continuousOn
  have upper : dist f f' ≤ dist (f x) (f' x) :=
    (BoundedContinuousFunction.dist_le dist_nonneg).mpr (fun y => hx (mem_univ y))
  have bound (y : Y) : |g y - g' y| ≤ dist g g' := by
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := e
  have hd := dist_pos.mpr ne
  have h₁ := h.strict k cc hp (d := dist g g') (fun y => by linarith [abs_le.mp (bound y)])
    ⟨v,by linarith⟩ x
  have h₂ := k.strict h cc hp (d := dist g g') (fun y => (abs_le.mp (bound y)).2)
    ⟨u,by linarith⟩ x
  refine lt_of_le_of_lt upper ?_
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

omit [CompactSpace X] in
lemma Rows.translate (h : Rows ν c b f g) (k : Rows ν c b f' g')
    (cc : Continuous fun z : X × Y => c z.1 z.2) (hp : 0 < b)
    {d : ℝ} (hd : ∀ y, g' y = g y + d) (x : X) : f' x = f x + -d := by
  have a := h.shift k cc hp (d := d) (fun y => by rw [hd]; linarith) x
  have e := k.shift h cc hp (d := -d) (fun y => by rw [hd]; linarith) x
  linarith

end Selection
