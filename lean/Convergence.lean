import Ascoli
import Joint

open MeasureTheory Set Filter Topology
noncomputable section
namespace Selection

/- Uniform convergence of planar Schrödinger potentials. -/

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {β : ℕ → ℝ} {r : ℕ → X × Y → ℝ} {s : X × Y → ℝ}

variable {c : X → Y → ℝ} {f : ℕ → X → ℝ} {g : ℕ → Y → ℝ}
variable [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]

/-- The precompactness conclusion is for arbitrary continuous costs. -/
theorem compact_pairs
    (cc : Continuous fun z : X × Y => c z.1 z.2)
    (cf : ∀ n, Continuous (f n)) (cg : ∀ n, Continuous (g n)) (hp : ∀ n, 0 < β n)
    (m : Marginals μ ν β (fun n z => slack c (f n) (g n) z.1 z.2))
    (x₀ : X) (norm : ∀ n, f n x₀ = 0) :
    IsCompact (closure (range (pack f cf)) ×ˢ closure (range (pack g cg))) := by
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn cc.continuousOn
  have hc : ∀ x y, |c x y| ≤ M := by
    intro x y
    simpa [Real.norm_eq_abs] using hm (x,y) (mem_univ _)
  have of' : Osc c f := osc_row (ν := ν) cc cg hp m.row
  have hb := of'.bound hc x₀ norm
  have hg := other_bound (μ := μ) (g := g) cc cf hp m.col hc hb
  let d (y : Y) (x : X) := c x y
  have cd : Continuous fun z : Y × X => d z.1 z.2 := cc.comp continuous_swap
  have og : Osc d g := by
    apply osc_row (ν := μ) cd cf hp
    intro n y
    have eq : slack d (g n) (f n) y = (fun x => slack c (f n) (g n) x y) := by
      funext x
      unfold slack d
      ring
    rw [eq]
    exact m.col n y
  exact (of'.compact cc cf hb).prod (og.compact cd cg hg)

omit [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] [CompactSpace X] [CompactSpace Y]
  [BorelSpace X] [BorelSpace Y] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma candidate_of_limit
    (cc : Continuous fun z : X × Y => c z.1 z.2)
    (cf : ∀ n, Continuous (f n)) (cg : ∀ n, Continuous (g n)) (hp : ∀ n, 0 < β n)
    (grow : Tendsto β atTop atTop)
    (m : Marginals μ ν β (fun n z => slack c (f n) (g n) z.1 z.2))
    {φ : ℕ → ℕ} (mono : StrictMono φ) {F : BoundedContinuousFunction X ℝ}
    {G : BoundedContinuousFunction Y ℝ}
    (lf : TendstoUniformly (f ∘ φ) F atTop)
    (lg : TendstoUniformly (g ∘ φ) G atTop) :
    Candidate μ ν c F G := by
  let R (n : ℕ) (z : X × Y) := slack c (f (φ n)) (g (φ n)) z.1 z.2
  refine ⟨F.continuous,G.continuous,β ∘ φ,R,?_,
    ⟨fun n => m.row (φ n), fun n => m.col (φ n)⟩⟩
  refine ⟨fun n => hp (φ n),grow.comp mono.tendsto_atTop,?_,?_,?_⟩
  · intro n
    exact (cc.sub ((cf (φ n)).comp continuous_fst)).sub ((cg (φ n)).comp continuous_snd)
  · exact (cc.sub (F.continuous.comp continuous_fst)).sub (G.continuous.comp continuous_snd)
  · rw [Metric.tendstoUniformly_iff]
    intro ε he
    have hh : 0 < ε/2 := by linarith
    filter_upwards [Metric.tendstoUniformly_iff.mp lf _ hh,
      Metric.tendstoUniformly_iff.mp lg _ hh] with n hu hv
    intro z
    specialize hu z.1
    specialize hv z.2
    simp only [Function.comp_apply, Real.dist_eq, abs_lt, R, slack] at hu hv ⊢
    constructor <;> linarith


lemma converge_by_uniqueness {P : Type*} [MetricSpace P] {K : Set P} {u : ℕ → P}
    (compact : IsCompact K) (mem : ∀ n, u n ∈ K) (H : P → Prop)
    (has : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v, Tendsto (u ∘ φ) atTop (𝓝 v) → H v)
    (uniq : ∀ v w, H v → H w → v = w) :
    ∃ v, H v ∧ Tendsto u atTop (𝓝 v) := by
  obtain ⟨v,_,φ,hφ,hv⟩ := compact.tendsto_subseq mem
  have ha := has φ hφ v hv
  refine ⟨v,ha,?_⟩
  by_contra hn
  obtain ⟨A,hA,hout⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨ψ,hψ,hp⟩ := extraction_of_frequently_atTop hout
  obtain ⟨w,_,σ,hσ,hw⟩ := compact.tendsto_subseq (fun n => mem (ψ n))
  have hb := has (ψ ∘ σ) (hψ.comp hσ) w hw
  have eq := uniq v w ha hb
  subst w
  obtain ⟨n,hn⟩ := (hw.eventually hA).exists
  exact hp (σ n) hn

variable {x₁ x₂ : X → ℝ} {y₁ y₂ : Y → ℝ}

lemma candidate_uniq {F F' : BoundedContinuousFunction X ℝ}
    {G G' : BoundedContinuousFunction Y ℝ} (x₀ : X)
    (h : Candidate μ ν (quadCost x₁ x₂ y₁ y₂) F G) (hn : F x₀ = 0)
    (k : Candidate μ ν (quadCost x₁ x₂ y₁ y₂) F' G') (kn : F' x₀ = 0) :
    (F,G) = (F',G') := by
  have hh := planarCandidateUnique x₁ x₂ y₁ y₂ h k
  have hg (y : Y) : G y = G' y := by linarith [hh x₀ y]
  obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure ν
  have hf (x : X) : F x = F' x := by linarith [hh x y,hg y]
  exact Prod.ext (BoundedContinuousFunction.ext hf) (BoundedContinuousFunction.ext hg)


/-- For every sequence of continuous normalized solutions, the two
    potentials converge uniformly as the inverse temperature goes to infinity.
    X and Y are abstract compact metric spaces with continuous coordinates. -/
theorem planarSequence
    (cx : Continuous x₁) (dx : Continuous x₂) (cy : Continuous y₁) (dy : Continuous y₂)
    (cf : ∀ n, Continuous (f n)) (cg : ∀ n, Continuous (g n)) (hp : ∀ n, 0 < β n)
    (grow : Tendsto β atTop atTop)
    (m : Marginals μ ν β (fun n z => slack (quadCost x₁ x₂ y₁ y₂) (f n) (g n) z.1 z.2))
    (x₀ : X) (norm : ∀ n, f n x₀ = 0) :
    ∃ (F : BoundedContinuousFunction X ℝ) (G : BoundedContinuousFunction Y ℝ),
      Candidate μ ν (quadCost x₁ x₂ y₁ y₂) F G ∧ F x₀ = 0 ∧
      TendstoUniformly f F atTop ∧ TendstoUniformly g G atTop := by
  let c := quadCost x₁ x₂ y₁ y₂
  have cc : Continuous (fun z : X × Y => c z.1 z.2) := by
    unfold c quadCost
    fun_prop
  let u := fun n => (pack f cf n, pack g cg n)
  let H : BoundedContinuousFunction X ℝ × BoundedContinuousFunction Y ℝ → Prop :=
    fun p => Candidate μ ν c p.1 p.2 ∧ p.1 x₀ = 0
  have has (φ : ℕ → ℕ) (mono : StrictMono φ) (p)
      (lim : Tendsto (u ∘ φ) atTop (𝓝 p)) : H p := by
    have lf : TendstoUniformly (f ∘ φ) p.1 atTop :=
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp lim.fst_nhds
    have lg : TendstoUniformly (g ∘ φ) p.2 atTop :=
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp lim.snd_nhds
    refine ⟨candidate_of_limit cc cf cg hp grow m mono lf lg,?_⟩
    exact tendsto_nhds_unique (lf.tendsto_at x₀) (by
      simp only [Function.comp_apply, norm]
      exact tendsto_const_nhds)
  have uniq : ∀ v w, H v → H w → v = w := by
    rintro ⟨F,G⟩ ⟨F',G'⟩ ⟨h,hn⟩ ⟨k,kn⟩
    exact candidate_uniq x₀ h hn k kn
  have compact := compact_pairs cc cf cg hp m x₀ norm
  obtain ⟨p,hp',lim⟩ := converge_by_uniqueness (u := u) compact
    (fun n => ⟨subset_closure (mem_range_self n),subset_closure (mem_range_self n)⟩)
    H has uniq
  exact ⟨p.1,p.2,hp'.1,hp'.2,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp lim.fst_nhds,
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp lim.snd_nhds⟩

end Selection

#print axioms Selection.planarSequence
