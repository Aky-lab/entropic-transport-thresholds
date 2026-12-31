import Gibbs
import Mathlib.Topology.UrysohnsLemma

open MeasureTheory Set Filter Topology
noncomputable section
namespace Selection

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
variable {μ : Measure Z} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
variable {β : ℕ → ℝ} {r : ℕ → Z → ℝ} {s : Z → ℝ}

/- A common contact relation without a compactness theorem for measures. -/

variable {t w : Z → ℝ} {β' : ℕ → ℝ} {r' : ℕ → Z → ℝ}

lemma Cold.prefer (h : Cold β r s) (k : Cold β' r' t)
    (mass : UnitMass μ β r) (mass' : UnitMass μ β' r')
    (diff : FixedTest μ β' r' (fun z => t z - s z)) :
    (∫ z, t z - s z ∂μ) ≤ 0 := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,hn⟩ := k.upper mass' ε he
  rw [← diff n, zero_add]
  refine le_trans ?_ hn
  have hc := crho (β' n) (k.cr n)
  apply integral_mono (ci ((k.cs.sub h.cs).mul hc)) (ci (k.cs.mul hc))
  intro z
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (h.feasible mass z)) (Real.exp_pos _).le

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma compact_control (hs : Continuous s) (hw : Continuous w)
    (sn : ∀ z, 0 ≤ s z) (zero : ∀ z, s z = 0 → w z ≤ 0)
    (ε : ℝ) (he : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ z, w z ≤ ε + K * s z := by
  let A := {z | ε ≤ w z}
  by_cases ne : A.Nonempty
  · have hc : IsClosed A := isClosed_le continuous_const hw
    obtain ⟨x,hx,hmin⟩ := hc.isCompact.exists_isMinOn ne hs.continuousOn
    obtain ⟨y,hy,hmax⟩ := hc.isCompact.exists_isMaxOn ne hw.continuousOn
    have ep : 0 < s x := (sn x).lt_of_ne (by
      intro eq
      exact (not_le_of_gt he) (le_trans hx (zero x eq.symm)))
    have yp : 0 < w y := lt_of_lt_of_le he hy
    have kp : 0 < w y / s x := div_pos yp ep
    refine ⟨_, kp, fun z => ?_⟩
    by_cases hz : z ∈ A
    · have h1 : s x ≤ s z := hmin hz
      have h2 : w z ≤ w y := hmax hz
      have hh := mul_le_mul_of_nonneg_left h1 kp.le
      rw [div_mul_cancel₀ _ ep.ne'] at hh
      linarith
    · have hh := mul_nonneg kp.le (sn z)
      change ¬ ε ≤ w z at hz
      linarith
  · refine ⟨1,one_pos,fun z => ?_⟩
    have hh : ¬ ε ≤ w z := fun hz => ne ⟨z,hz⟩
    linarith [sn z]


/-- A fixed continuous test which is nonpositive on the common zero set
    has nonpositive integral. No extraction of a limiting plan is needed. -/
theorem Cold.onContact (h : Cold β r s) (k : Cold β' r' t)
    (mass : UnitMass μ β r) (mass' : UnitMass μ β' r')
    (diff : FixedTest μ β r (fun z => t z - s z))
    (diff' : FixedTest μ β' r' (fun z => t z - s z))
    (wc : Continuous w) (fix : FixedTest μ β r w)
    (zero : ∀ z, s z = 0 → t z = 0 → w z ≤ 0) : (∫ z, w z ∂μ) ≤ 0 := by
  have hp := h.feasible mass
  have hq := k.feasible mass'
  have sn : ∀ z, 0 ≤ s z + t z := fun z => add_nonneg (hp z) (hq z)
  have hz : ∀ z, s z + t z = 0 → w z ≤ 0 := fun z hh =>
    zero z (by linarith [hp z,hq z]) (by linarith [hp z,hq z])
  have pref := h.prefer k mass mass' diff'
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨K,hK,hl⟩ := compact_control (h.cs.add k.cs) wc sn hz (ε / 2) (by linarith)
  simp only [Pi.add_apply] at hl
  obtain ⟨n,hn⟩ := h.upper mass (ε / 2 / (2*K)) (by positivity)
  let p := rho (β n) (r n)
  have pc : Continuous p := crho _ (h.cr n)
  have ep (z : Z) : 0 ≤ p z := (Real.exp_pos _).le
  have i₁ : Integrable (fun z => ε/2 * p z) μ := ci (continuous_const.mul pc)
  have i₂ : Integrable (fun z => (2*K) * (s z * p z)) μ := ci (continuous_const.mul (h.cs.mul pc))
  have i₃ : Integrable (fun z => K * ((t z - s z) * p z)) μ :=
    ci (continuous_const.mul ((k.cs.sub h.cs).mul pc))
  rw [← fix n, zero_add]
  refine le_trans (b := ∫ z, (ε/2 * p z + (2*K) * (s z * p z)) +
      K * ((t z - s z) * p z) ∂μ) ?_ ?_
  · apply integral_mono (ci (wc.mul pc)) ((i₁.add i₂).add i₃)
    intro z
    simp only [Pi.mul_apply, Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right (hl z) (ep z)]
  · rw [integral_add (f := fun z => ε/2 * p z + (2*K) * (s z * p z)) (i₁.add i₂) i₃, integral_add i₁ i₂,
        integral_const_mul, integral_const_mul, integral_const_mul]
    unfold p
    rw [mass n, diff n]
    have hu := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp hn
    linarith only [hu, mul_nonpos_of_nonneg_of_nonpos hK.le pref]


/-- Every fiber of a continuous surjection on which all tests are fixed
    meets the common zero set. -/
theorem Cold.fiber {X : Type*} [MetricSpace X] (h : Cold β r s) (k : Cold β' r' t)
    (mass : UnitMass μ β r) (mass' : UnitMass μ β' r')
    (diff : FixedTest μ β r (fun z => t z - s z))
    (diff' : FixedTest μ β' r' (fun z => t z - s z))
    (p : Z → X) (pc : Continuous p) (onto : Function.Surjective p)
    (fix : ∀ a : X → ℝ, Continuous a → FixedTest μ β r (a ∘ p)) (x : X) :
    ∃ z, p z = x ∧ s z = 0 ∧ t z = 0 := by
  let E := {z | s z = 0} ∩ {z | t z = 0}
  have ec : IsClosed E := (isClosed_eq h.cs continuous_const).inter
    (isClosed_eq k.cs continuous_const)
  suffices hx : x ∈ p '' E by
    obtain ⟨z,hz,eq⟩ := hx
    exact ⟨z,eq,hz⟩
  by_contra hn
  obtain ⟨a,ha,hb,hc⟩ := exists_continuous_zero_one_of_isClosed
    (ec.isCompact.image pc).isClosed isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
  have nonpos := h.onContact k mass mass' diff diff' (a.continuous.comp pc)
    (fix a a.continuous) (fun z hs ht => (ha (show p z ∈ p '' E from ⟨z,⟨hs,ht⟩,rfl⟩)).le)
  obtain ⟨z,hz⟩ := onto x
  have pos : (a ∘ p) z ≠ 0 := by
    have hh : a x = 1 := hb (mem_singleton x)
    simp [hz,hh]
  exact (not_lt_of_ge nonpos) (integral_pos_of_integrable_nonneg_nonzero
    (a.continuous.comp pc) (ci (a.continuous.comp pc)) (fun y => (hc (p y)).1) pos)

end Selection
