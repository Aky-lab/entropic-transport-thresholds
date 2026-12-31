import Contact

open MeasureTheory Set Filter Topology
noncomputable section
namespace Selection

/- From the two marginal equations to a common balanced contact relation. -/

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {β : ℕ → ℝ} {r : ℕ → X × Y → ℝ} {s : X × Y → ℝ}

/-- Both marginals of the density relative to the product equal one. -/
structure Marginals (μ : Measure X) (ν : Measure Y) (β : ℕ → ℝ)
    (r : ℕ → X × Y → ℝ) : Prop where
  row : ∀ n x, (∫ y, rho (β n) (r n) (x,y) ∂ν) = 1
  col : ∀ n y, (∫ x, rho (β n) (r n) (x,y) ∂μ) = 1

lemma Marginals.mass (m : Marginals μ ν β r) (h : Cold β r s) : UnitMass (μ.prod ν) β r := by
  intro n
  rw [integral_prod _ (ci (crho _ (h.cr n)))]
  simp [m.row]

lemma Marginals.left (m : Marginals μ ν β r) (h : Cold β r s)
    (a : X → ℝ) (ca : Continuous a) : FixedTest (μ.prod ν) β r (a ∘ Prod.fst) := by
  intro n
  have ec : Continuous fun z : X × Y => (a ∘ Prod.fst) z * rho (β n) (r n) z :=
    (ca.comp continuous_fst).mul (crho _ (h.cr n))
  rw [integral_prod _ (ci ec), integral_prod (a ∘ Prod.fst) (ci (ca.comp continuous_fst))]
  simp [integral_const_mul, m.row]

lemma Marginals.right (m : Marginals μ ν β r) (h : Cold β r s)
    (b : Y → ℝ) (cb : Continuous b) : FixedTest (μ.prod ν) β r (b ∘ Prod.snd) := by
  intro n
  have ec : Continuous fun z : X × Y => (b ∘ Prod.snd) z * rho (β n) (r n) z :=
    (cb.comp continuous_snd).mul (crho _ (h.cr n))
  rw [integral_prod_symm _ (ci ec), integral_prod_symm (b ∘ Prod.snd) (ci (cb.comp continuous_snd))]
  simp [integral_const_mul, m.col]

lemma Marginals.sub (m : Marginals μ ν β r) (h : Cold β r s)
    {a : X → ℝ} {b : Y → ℝ} (ca : Continuous a) (cb : Continuous b) :
    FixedTest (μ.prod ν) β r (fun z => b z.2 - a z.1) := by
  intro n
  have cf : Continuous (a ∘ Prod.fst : X × Y → ℝ) := ca.comp continuous_fst
  have cg : Continuous (b ∘ Prod.snd : X × Y → ℝ) := cb.comp continuous_snd
  have ep := crho (β n) (h.cr n)
  have ia : Integrable (fun z => a z.1 * rho (β n) (r n) z) (μ.prod ν) := ci (cf.mul ep)
  have ib : Integrable (fun z => b z.2 * rho (β n) (r n) z) (μ.prod ν) := ci (cg.mul ep)
  have ha := m.left h a ca n
  have hb := m.right h b cb n
  simp only [Function.comp_apply] at ha hb
  simp only [sub_mul]
  rw [integral_sub ib ia, ha, hb]
  exact (integral_sub (ci cg) (ci cf)).symm


variable {β' : ℕ → ℝ} {r' : ℕ → X × Y → ℝ} {t : X × Y → ℝ}
variable [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]

def touch (s t : X × Y → ℝ) (x : X) (y : Y) := s (x,y) = 0 ∧ t (x,y) = 0

/-- Two limiting slacks whose difference is additive share a contact set
    with surjective projections. Their slacks balance across its clopen cuts. -/
theorem joint (m : Marginals μ ν β r) (m' : Marginals μ ν β' r')
    (h : Cold β r s) (k : Cold β' r' t)
    (diff : FixedTest (μ.prod ν) β r (fun z => t z - s z))
    (diff' : FixedTest (μ.prod ν) β' r' (fun z => t z - s z)) :
    (∀ x, ∃ y, touch s t x y) ∧ (∀ y, ∃ x, touch s t x y) ∧
    Balanced (touch s t) (fun x y => s (x,y)) := by
  letI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  letI : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have mass := m.mass h
  have mass' := m'.mass k
  have left (x : X) : ∃ y, touch s t x y := by
    obtain ⟨⟨u,v⟩,hx,he⟩ := h.fiber k mass mass' diff diff' Prod.fst continuous_fst
      Prod.fst_surjective (m.left h) x
    change u = x at hx
    subst u
    exact ⟨v,he⟩
  have right (y : Y) : ∃ x, touch s t x y := by
    obtain ⟨⟨u,v⟩,hy,he⟩ := h.fiber k mass mass' diff diff' Prod.snd continuous_snd
      Prod.snd_surjective (m.right h) y
    change v = y at hy
    subst v
    exact ⟨u,he⟩
  refine ⟨left,right,?_⟩
  intro A B ca cb sync ha hb
  let U := A ×ˢ Bᶜ
  let V := Aᶜ ×ˢ B
  have cu : IsClopen U := ca.prod cb.compl
  have cv : IsClopen V := ca.compl.prod cb
  have ne : U.Nonempty := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨u,hu⟩ := hb
    obtain ⟨y,hy⟩ := left u
    exact ⟨(x,y),hx,fun hz => hu ((sync u y hy).mpr hz)⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,low⟩ := cu.isClosed.isCompact.exists_isMinOn ne h.cs.continuousOn
  let a := A.indicator (fun _ => (1 : ℝ))
  let b := B.indicator (fun _ => (1 : ℝ))
  have ac : Continuous a := ca.continuous_indicator continuous_const
  have bc : Continuous b := cb.continuous_indicator continuous_const
  let w (z : X × Y) := b z.2 - a z.1
  have wc : Continuous w := (bc.comp continuous_snd).sub (ac.comp continuous_fst)
  have wf : FixedTest (μ.prod ν) β r w := m.sub h ac bc
  have wz : ∀ z : X × Y, s z = 0 → t z = 0 → w z ≤ 0 := by
    rintro ⟨u,v⟩ hs ht
    have eq := sync u v ⟨hs,ht⟩
    by_cases hu : u ∈ A
    · simp [w,b,a,hu,eq.mp hu]
    · simp [w,b,a,hu,mt eq.mpr hu]
  have sign := h.onContact k mass mass' diff diff' wc wf wz
  have cmp (n : ℕ) : (∫ z, V.indicator (rho (β n) (r n)) z ∂μ.prod ν) ≤
      ∫ z, U.indicator (rho (β n) (r n)) z ∂μ.prod ν := by
    let p := rho (β n) (r n)
    have pc : Continuous p := crho _ (h.cr n)
    have id : (fun z => w z * rho (β n) (r n) z) =
        (fun z => V.indicator p z - U.indicator p z) := by
      funext z
      by_cases ha' : z.1 ∈ A <;> by_cases hb' : z.2 ∈ B <;>
        simp [w,a,b,U,V,p,ha',hb']
    rw [← wf n, id, integral_sub (ci (cv.continuous_indicator pc))
      (ci (cu.continuous_indicator pc))] at sign
    exact sub_nonpos.mp sign
  refine ⟨x,hx,y,hy,?_⟩
  intro u hu v hv
  exact h.compare h cv cu cmp (m := s (x,y)) (fun _ hz => low hz)
    (show (u,v) ∈ V from ⟨hu,hv⟩)


/-- The diagonal limit of continuous Gibbs slacks with the prescribed
    marginals. No differentiability or convergence of plans is assumed. -/
def Candidate (μ : Measure X) (ν : Measure Y) (c : X → Y → ℝ)
    (f : X → ℝ) (g : Y → ℝ) : Prop :=
  Continuous f ∧ Continuous g ∧ ∃ (β : ℕ → ℝ) (r : ℕ → X × Y → ℝ),
    Cold β r (fun z => slack c f g z.1 z.2) ∧ Marginals μ ν β r

omit [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] in
lemma Marginals.difference (m : Marginals μ ν β r) (h : Cold β r s)
    (c : X → Y → ℝ) {f f' : X → ℝ} {g g' : Y → ℝ}
    (cf : Continuous f) (cg : Continuous g) (cf' : Continuous f') (cg' : Continuous g') :
    FixedTest (μ.prod ν) β r (fun z => slack c f' g' z.1 z.2 - slack c f g z.1 z.2) := by
  have eq : (fun z : X × Y => slack c f' g' z.1 z.2 - slack c f g z.1 z.2) =
      fun z => (g - g') z.2 - (f' - f) z.1 := by
    funext z
    simp only [slack, Pi.sub_apply]
    ring
  rw [eq]
  exact m.sub h (cf'.sub cf) (cg.sub cg')

theorem planarCandidateUnique (x₁ x₂ : X → ℝ) (y₁ y₂ : Y → ℝ)
    {f f' : X → ℝ} {g g' : Y → ℝ}
    (a : Candidate μ ν (quadCost x₁ x₂ y₁ y₂) f g)
    (b : Candidate μ ν (quadCost x₁ x₂ y₁ y₂) f' g') :
    ∀ x y, f x + g y = f' x + g' y := by
  obtain ⟨cf,cg,β,r,h,m⟩ := a
  obtain ⟨cf',cg',β',r',k,m'⟩ := b
  let c := quadCost x₁ x₂ y₁ y₂
  let s (z : X × Y) := slack c f g z.1 z.2
  let t (z : X × Y) := slack c f' g' z.1 z.2
  obtain ⟨left,right,bal⟩ := joint m m' h k
    (m.difference h c cf cg cf' cg') (m'.difference k c cf cg cf' cg')
  have bal' := (joint m' m k h
    (m'.difference k c cf' cg' cf cg) (m.difference h c cf' cg' cf cg)).2.2
  have eq : touch t s = touch s t := by
    funext x y
    exact propext and_comm
  exact planarBalancedUnique x₁ x₂ y₁ y₂ (touch s t) left right f f' g g'
    cf cf' cg cg' (fun x y => h.feasible (m.mass h) (x,y))
    (fun x y => k.feasible (m'.mass k) (x,y)) (fun _ _ he => he.1) (fun _ _ he => he.2)
    bal (eq ▸ (show Balanced (touch t s) (fun x y => t (x,y)) from bal'))

end Selection

#print axioms Selection.planarCandidateUnique
