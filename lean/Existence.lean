import Scaling

open MeasureTheory Set Filter Topology
noncomputable section
namespace Selection

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]
variable {c : X → Y → ℝ} {b : ℝ} {x₀ : X}

/- Existence and uniqueness of continuous Schrödinger scaling at fixed
   positive inverse temperature. -/

/-- The equations use the density exp(-b (c - f - g)) relative to μ × ν. -/
structure Solves (μ : Measure X) (ν : Measure Y) (c : X → Y → ℝ)
    (x₀ : X) (b : ℝ) (f : X → ℝ) (g : Y → ℝ) : Prop where
  cf : Continuous f
  cg : Continuous g
  norm : f x₀ = 0
  row : ∀ x, (∫ y, Real.exp (-b * (c x y - f x - g y)) ∂ν) = 1
  col : ∀ y, (∫ x, Real.exp (-b * (c x y - f x - g y)) ∂μ) = 1

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] [MeasurableSpace Y]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] in
lemma flip_rows {g : Y → ℝ} {f : X → ℝ} :
    Rows μ (Function.swap c) b g f ↔
      ∀ y, (∫ x, Real.exp (-b * (c x y - f x - g y)) ∂μ) = 1 := by
  unfold Rows rho slack
  simp only [Function.swap,sub_right_comm (c _ _) (g _)]

omit [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] in
lemma equal_mass (cc : Continuous fun z : X × Y => c z.1 z.2)
    {f f' : BC X} {g : BC Y} (h : Rows ν c b f g) (k : Rows μ (Function.swap c) b g f') :
    (∫ z : X × Y, rho b (fun p : X × Y => slack c f g p.1 p.2) z ∂μ.prod ν) =
    ∫ z : X × Y, rho b (fun p : X × Y => slack c f' g p.1 p.2) z ∂μ.prod ν := by
  have hc (a : BC X) : Continuous (fun p : X × Y => slack c a g p.1 p.2) :=
    (cc.sub (a.continuous.comp continuous_fst)).sub (g.continuous.comp continuous_snd)
  rw [integral_prod _ (ci (crho _ (hc f))),integral_prod_symm _ (ci (crho _ (hc f')))]
  have km := flip_rows.mp k
  unfold Rows rho slack at h
  simp only [rho,slack,h,km]
  simp

lemma straddles (cc : Continuous fun z : X × Y => c z.1 z.2) (hp : 0 < b)
    {f f' : BC X} {g : BC Y} (h : Rows ν c b f g) (k : Rows μ (Function.swap c) b g f') :
    (∃ x, f x ≤ f' x) ∧ (∃ x, f' x ≤ f x) := by
  have hc (a : BC X) : Continuous (fun p : X × Y => slack c a g p.1 p.2) :=
    (cc.sub (a.continuous.comp continuous_fst)).sub (g.continuous.comp continuous_snd)
  have hm := equal_mass cc h k
  obtain ⟨z,hz⟩ := crosses hp (hc f) (hc f') hm
  obtain ⟨w,hw⟩ := crosses hp (hc f') (hc f) hm.symm
  unfold slack at hz hw
  exact ⟨⟨z.1,by linarith⟩,⟨w.1,by linarith⟩⟩


theorem exists_scaling (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]
    (cc : Continuous fun z : X × Y => c z.1 z.2)
    (x₀ : X) (hp : 0 < b) : ∃ f g, Solves μ ν c x₀ b f g := by
  letI : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have cd : Continuous fun z : Y × X => Function.swap c z.1 z.2 := cc.comp continuous_swap
  choose F hF using solve_rows ν cc hp
  choose G hG using solve_rows μ cd hp
  let T (f : BC X) := F (G f)
  let S (f : BC X) := T f - BoundedContinuousFunction.const X (T f x₀)
  have st (f : BC X) (x : X) : S f x = T f x + -(T f x₀) := sub_eq_add_neg _ _
  have norm (f : BC X) : S f x₀ = 0 := by rw [st,add_neg_cancel]
  have lip (f g : BC X) : dist (T f) (T g) ≤ dist f g :=
    ((hF (G f)).nonexp (hF (G g)) cc hp).trans ((hG f).nonexp (hG g) cd hp)
  have cont : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun f g => by simpa using lip f g)).continuous
  have compact : IsCompact (closure (range S)) := by
    obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn cc.continuousOn
    have hc : ∀ x y, |c x y| ≤ M := by
      intro x y
      simpa [Real.norm_eq_abs] using hm (x,y) (mem_univ _)
    have ho : Osc c (fun f => ⇑(T f)) :=
      osc_row (ν := ν) (g := fun f => ⇑(G f)) (β := fun _ => b) cc
        (fun f => (G f).continuous) (fun _ => hp) (fun f => hF (G f))
    have os : Osc c (fun f => ⇑(S f)) := by
      intro f x u
      obtain ⟨y,hy⟩ := ho f x u
      change T f x - T f u ≤ _ at hy
      refine ⟨y,?_⟩
      change S f x - S f u ≤ _
      rw [st,st]
      linarith
    exact os.compact cc (fun f => (S f).continuous) (os.bound hc x₀ norm)
  obtain ⟨f,_,least⟩ := compact.exists_isMinOn (range_nonempty S).closure
    (cont.dist continuous_id).continuousOn
  have low : dist (T f) f ≤ dist (T (S f)) (S f) :=
    least (subset_closure (mem_range_self f))
  have upper : dist (T (S f)) (S f) ≤ dist (G (T f)) (G f) := by
    have eq (x : X) : T (S f) x = T (T f) x + -(T f x₀) := by
      have hh := (hG (T f)).translate (hG (S f)) cd hp (st f)
      have ee := (hF (G (T f))).translate (hF (G (S f))) cc hp hh x
      simpa [T] using ee
    refine le_trans (b := dist (T (T f)) (T f)) ?_ ((hF _).nonexp (hF _) cc hp)
    rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro x
    rw [eq,st,dist_add_right]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have eq : T f = f := by
    by_contra hn
    obtain ⟨a,e⟩ := straddles cc hp (hF (G f)) (hG f)
    have strict := (hG (T f)).strict_dist (hG f) cd hp a e hn
    exact not_lt_of_ge (low.trans upper) strict
  have final : T (S f) = S f := by
    rw [eq,dist_self] at upper
    exact dist_eq_zero.mp (le_antisymm upper dist_nonneg)
  have left : Rows ν c b (S f) (G (S f)) := by
    have rr : Rows ν c b (T (S f)) (G (S f)) := hF (G (S f))
    rwa [final] at rr
  exact ⟨S f,G (S f),(S f).continuous,(G (S f)).continuous,norm f,left,flip_rows.mp (hG (S f))⟩


theorem unique_scaling (cc : Continuous fun z : X × Y => c z.1 z.2)
    (hp : 0 < b) {f f' : X → ℝ} {g g' : Y → ℝ}
    (h : Solves μ ν c x₀ b f g) (k : Solves μ ν c x₀ b f' g') :
    f = f' ∧ g = g' := by
  letI : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  let F : BC X := BoundedContinuousFunction.mkOfCompact ⟨f,h.cf⟩
  let G : BC Y := BoundedContinuousFunction.mkOfCompact ⟨g,h.cg⟩
  let U : BC X := BoundedContinuousFunction.mkOfCompact ⟨f',k.cf⟩
  let V : BC Y := BoundedContinuousFunction.mkOfCompact ⟨g',k.cg⟩
  have a : Rows ν c b F G := h.row
  have d : Rows ν c b U V := k.row
  have e : Rows μ (Function.swap c) b G F := flip_rows.mpr h.col
  have r : Rows μ (Function.swap c) b V U := flip_rows.mpr k.col
  have cd : Continuous fun z : Y × X => Function.swap c z.1 z.2 := cc.comp continuous_swap
  have eq : F x₀ = U x₀ := h.norm.trans k.norm.symm
  have same : F = U := by
    by_contra hn
    have strict := e.strict_dist r cd hp ⟨x₀,eq.le⟩ ⟨x₀,eq.ge⟩ hn
    exact not_lt_of_ge (a.nonexp d cc hp) strict
  have same' : G = V := by
    have le := e.nonexp r cd hp
    rw [same, dist_self] at le
    exact dist_eq_zero.mp (le_antisymm le dist_nonneg)
  exact ⟨congrArg (fun q : BC X => ⇑q) same, congrArg (fun q : BC Y => ⇑q) same'⟩

end Selection

#print axioms Selection.exists_scaling
#print axioms Selection.unique_scaling
