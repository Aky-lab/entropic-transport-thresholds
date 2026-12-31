import Gibbs

open MeasureTheory Set Filter Topology
noncomputable section
namespace Selection

/- Oscillation bounds and compactness for the marginal equations. -/

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

lemma crosses {μ : Measure Z} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {a b : Z → ℝ} {β : ℝ} (hp : 0 < β) (ha : Continuous a) (hb : Continuous b)
    (eq : (∫ z, rho β a z ∂μ) = ∫ z, rho β b z ∂μ) : ∃ z, b z ≤ a z := by
  by_contra! h
  have pos (z : Z) : 0 < rho β a z - rho β b z :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left (h z) (neg_neg_of_pos hp)))
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure μ
  have hc : Continuous (fun z => rho β a z - rho β b z) := (crho _ ha).sub (crho _ hb)
  have he := integral_pos_of_integrable_nonneg_nonzero hc (ci (μ := μ) hc)
    (fun z => (pos z).le) (pos z).ne'
  rw [integral_sub (ci (crho _ ha)) (ci (crho _ hb)), eq, sub_self] at he
  exact lt_irrefl _ he

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]

variable {ι : Type*}

def Osc (c : X → Y → ℝ) (f : ι → X → ℝ) :=
  ∀ n x u, ∃ y, f n x - f n u ≤ c x y - c u y

omit [CompactSpace X] in
lemma osc_row [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {c : X → Y → ℝ} {f : ι → X → ℝ} {g : ι → Y → ℝ} {β : ι → ℝ}
    (cc : Continuous fun z : X × Y => c z.1 z.2)
    (cg : ∀ n, Continuous (g n)) (hp : ∀ n, 0 < β n)
    (row : ∀ n x, (∫ y, rho (β n) (slack c (f n) (g n) x) y ∂ν) = 1) : Osc c f := by
  intro n x u
  have ca (a : X) : Continuous (slack c (f n) (g n) a) :=
    ((cc.comp (continuous_const.prodMk continuous_id)).sub continuous_const).sub (cg n)
  obtain ⟨y,hy⟩ := crosses (hp n) (ca x) (ca u) ((row n x).trans (row n u).symm)
  unfold slack at hy
  exact ⟨y,by linarith⟩


def pack (f : ι → X → ℝ) (cf : ∀ n, Continuous (f n)) (n : ι) :
    BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨f n,cf n⟩

lemma Osc.uniform {c : X → Y → ℝ} {f : ι → X → ℝ}
    (ho : Osc c f) (cc : Continuous fun z : X × Y => c z.1 z.2) :
    UniformEquicontinuous f := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cc) ε he
  refine ⟨δ,hd,?_⟩
  have one (x u : X) (hu : dist x u < δ) (n : ι) : f n x - f n u < ε := by
    obtain ⟨y,hy⟩ := ho n x u
    have d : dist (x,y) (u,y) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hu, by simpa⟩
    have e : dist (c x y) (c u y) < ε := hδ d
    rw [Real.dist_eq] at e
    exact lt_of_le_of_lt hy (abs_lt.mp e).2
  intro x u hu n
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [one u x (by rwa [dist_comm]) n],one x u hu n⟩

lemma Osc.compact {c : X → Y → ℝ} {f : ι → X → ℝ}
    (ho : Osc c f) (cc : Continuous fun z : X × Y => c z.1 z.2)
    (cf : ∀ n, Continuous (f n)) {M : ℝ} (hb : ∀ n x, |f n x| ≤ M) :
    IsCompact (closure (range (pack f cf))) := by
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc
  · rintro _ x ⟨n,rfl⟩
    exact abs_le.mp (hb n x)
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformEquicontinuous_iff.mp (ho.uniform cc) ε he
  refine ⟨δ,hd,?_⟩
  rintro x u hu ⟨_,n,rfl⟩
  exact hδ x u hu n

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] in
lemma Osc.bound {c : X → Y → ℝ} {f : ι → X → ℝ} (ho : Osc c f)
    {M : ℝ} (hc : ∀ x y, |c x y| ≤ M) (x₀ : X) (norm : ∀ n, f n x₀ = 0) :
    ∀ n x, |f n x| ≤ 2*M := by
  intro n x
  obtain ⟨y,hy⟩ := ho n x x₀
  obtain ⟨v,hv⟩ := ho n x₀ x
  rw [abs_le]
  constructor <;> linarith [norm n,abs_le.mp (hc x y),abs_le.mp (hc x₀ y),
    abs_le.mp (hc x v),abs_le.mp (hc x₀ v)]


omit [CompactSpace Y] in
lemma other_bound [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {c : X → Y → ℝ} {f : ι → X → ℝ} {g : ι → Y → ℝ} {β : ι → ℝ}
    (cc : Continuous fun z : X × Y => c z.1 z.2)
    (cf : ∀ n, Continuous (f n)) (hp : ∀ n, 0 < β n)
    (col : ∀ n y, (∫ x, rho (β n) (fun u => slack c (f n) (g n) u y) x ∂μ) = 1)
    {M : ℝ} (hc : ∀ x y, |c x y| ≤ M) (hb : ∀ n x, |f n x| ≤ 2*M) :
    ∀ n y, |g n y| ≤ 3*M := by
  intro n y
  let a := fun x => slack c (f n) (g n) x y
  have ca : Continuous a :=
    ((cc.comp (continuous_id.prodMk continuous_const)).sub (cf n)).sub continuous_const
  have cz : Continuous (fun _ : X => (0 : ℝ)) := continuous_const
  have eq : (∫ x, rho (β n) a x ∂μ) = ∫ x, rho (β n) (fun _ => 0) x ∂μ := by
    refine (col n y).trans ?_
    simp [rho]
  obtain ⟨x,hx⟩ := crosses (hp n) ca cz eq
  obtain ⟨u,hu⟩ := crosses (hp n) cz ca eq.symm
  unfold a slack at hx hu
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hc x y),abs_le.mp (hc u y),
    abs_le.mp (hb n x),abs_le.mp (hb n u)]

end Selection
