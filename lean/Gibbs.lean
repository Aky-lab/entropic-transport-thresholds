import Balanced
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Selection

/- Exponential comparison and dual tests for Gibbs densities. -/
variable {Z : Type*} [MetricSpace Z]

/-- A sequence of continuous exponents, with speed β tending to infinity. -/
structure Cold (β : ℕ → ℝ) (r : ℕ → Z → ℝ) (s : Z → ℝ) : Prop where
  positive : ∀ n, 0 < β n
  grow : Tendsto β atTop atTop
  cr : ∀ n, Continuous (r n)
  cs : Continuous s
  lim : TendstoUniformly r s atTop

def rho (b : ℝ) (r : Z → ℝ) (z : Z) := Real.exp (-b * r z)

lemma crho {r : Z → ℝ} (b : ℝ) (hr : Continuous r) : Continuous (rho b r) :=
  Real.continuous_exp.comp (continuous_const.mul hr)

variable [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
variable {μ : Measure Z} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
variable {β : ℕ → ℝ} {r : ℕ → Z → ℝ} {s : Z → ℝ}

omit [μ.IsOpenPosMeasure] in
lemma ci {f : Z → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The density preserves the integral of a test function. -/
def FixedTest (μ : Measure Z) (β : ℕ → ℝ) (r : ℕ → Z → ℝ) (w : Z → ℝ) :=
  ∀ n, (∫ z, w z * rho (β n) (r n) z ∂μ) = ∫ z, w z ∂μ

def UnitMass (μ : Measure Z) (β : ℕ → ℝ) (r : ℕ → Z → ℝ) :=
  ∀ n, (∫ z, rho (β n) (r n) z ∂μ) = 1


/-- If the left exponential integral is smaller, every value of its limiting
    exponent on the left lies above every lower bound on the right. -/
theorem Cold.compare {t : ℕ → Z → ℝ} {u : Z → ℝ}
    (h : Cold β r s) (k : Cold β t u) {A B : Set Z} (ha : IsClopen A) (hb : IsClopen B)
    (cmp : ∀ n, (∫ x, A.indicator (rho (β n) (r n)) x ∂μ) ≤
      ∫ x, B.indicator (rho (β n) (t n)) x ∂μ)
    {m : ℝ} (low : ∀ y ∈ B, m ≤ u y) {z : Z} (hz : z ∈ A) : m ≤ s z := by
  by_contra! hgap
  let d := (m - s z) / 4
  have hd : 0 < d := by unfold d; linarith
  let w := A.indicator (fun x => min 1 (max 0 (s z + d - s x)))
  have wc : Continuous w := ha.continuous_indicator
    (continuous_const.min (continuous_const.max (continuous_const.sub h.cs)))
  have wn : 0 ≤ w := Set.indicator_nonneg
    (fun _ _ => le_min zero_le_one (le_max_left _ _))
  have wp : 0 < w z := by
    unfold w
    rw [Set.indicator_of_mem hz]
    exact lt_min zero_lt_one (lt_max_of_lt_right (by linarith))
  let I := ∫ x, w x ∂μ
  have hi : 0 < I := integral_pos_of_integrable_nonneg_nonzero wc (ci wc) wn wp.ne'
  obtain ⟨n,hs,hu,hn⟩ := ((Metric.tendstoUniformly_iff.mp h.lim d hd).and
    ((Metric.tendstoUniformly_iff.mp k.lim d hd).and
      (h.grow.eventually (eventually_gt_atTop (1 / I / d))))).exists
  have hp := h.positive n
  let a := Real.exp (-β n * (s z + 2*d))
  let b := Real.exp (-β n * (m - d))
  have al : a * I ≤ ∫ x, A.indicator (rho (β n) (r n)) x ∂μ := by
    unfold I
    rw [← integral_const_mul]
    apply integral_mono (ci (continuous_const.mul wc))
      (ci (ha.continuous_indicator (crho _ (h.cr n))))
    intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      by_cases hw : 0 < w x
      · have hsmall : s x < s z + d := by
          unfold w at hw
          rw [Set.indicator_of_mem hx] at hw
          have aux := (lt_min_iff.mp hw).2
          exact sub_pos.mp ((lt_max_iff.mp aux).resolve_left (lt_irrefl _))
        have hupp : w x ≤ 1 := by
          unfold w
          rw [Set.indicator_of_mem hx]
          exact min_le_left _ _
        have hh := hs x
        rw [Real.dist_eq, abs_lt] at hh
        have hle : r n x ≤ s z + 2*d := by linarith
        exact (mul_le_of_le_one_right (Real.exp_pos _).le hupp).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (by linarith)))
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_of_not_gt hw)).trans
          (Real.exp_pos _).le
    · simp [w,hx]
  have bu : (∫ x, B.indicator (rho (β n) (t n)) x ∂μ) ≤ b := by
    have e : (∫ _ : Z, b ∂μ) = b := by simp
    refine le_trans ?_ e.le
    apply integral_mono (ci (hb.continuous_indicator (crho _ (k.cr n)))) (integrable_const b)
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hh := hu x
      rw [Real.dist_eq, abs_lt] at hh
      have hle : m - d ≤ t n x := by linarith [low x hx]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (by linarith))
    · rw [Set.indicator_of_notMem hx]
      exact (Real.exp_pos _).le
  have factor : a = b * Real.exp (β n * d) := by
    unfold a b
    rw [← Real.exp_add]
    congr 1
    unfold d
    ring
  have hh : 1 / I < Real.exp (β n * d) :=
    lt_of_lt_of_le ((div_lt_iff₀ hd).mp hn)
      (by linarith [Real.add_one_le_exp (β n * d)])
  have bad : b < a * I := by
    rw [factor, mul_assoc]
    exact lt_mul_of_one_lt_right (Real.exp_pos _) ((div_lt_iff₀ hi).mp hh)
  exact (not_lt_of_ge ((al.trans (cmp n)).trans bu)) bad

theorem Cold.feasible (h : Cold β r s) (mass : UnitMass μ β r) (z : Z) : 0 ≤ s z := by
  have k : Cold β (fun _ _ : _ => (0 : ℝ)) (fun _ : Z => (0 : ℝ)) := by
    refine ⟨h.positive, h.grow, fun _ => continuous_const, continuous_const, ?_⟩
    exact Metric.tendstoUniformly_iff.mpr (fun ε he => Eventually.of_forall (by simp [he]))
  apply h.compare (μ := μ) k isClopen_univ isClopen_univ _ (fun _ _ => le_rfl) (mem_univ z)
  intro n
  have hn := mass n
  simpa [rho] using hn.le


omit [μ.IsOpenPosMeasure] in
/-- The expected limiting slack can be made arbitrarily small. -/
theorem Cold.upper (h : Cold β r s) (mass : UnitMass μ β r) (ε : ℝ) (he : 0 < ε) :
    ∃ n, (∫ z, s z * rho (β n) (r n) z ∂μ) ≤ ε := by
  obtain ⟨n,hs,hn⟩ := ((Metric.tendstoUniformly_iff.mp h.lim (ε / 2) (by linarith)).and
    (h.grow.eventually (eventually_gt_atTop (1 / (ε / 2))))).exists
  have hp := h.positive n
  have hbig := (div_lt_iff₀ (by linarith : 0 < ε / 2)).mp hn
  have hc := crho (β n) (h.cr n)
  refine ⟨n, le_trans (b := ∫ z, ε/2 + ε/2 * rho (β n) (r n) z ∂μ) ?_ ?_⟩
  · apply integral_mono (ci (h.cs.mul hc)) (ci (continuous_const.add (continuous_const.mul hc)))
    intro z
    have hh := hs z
    rw [Real.dist_eq, abs_lt] at hh
    have ep : 0 < rho (β n) (r n) z := Real.exp_pos _
    have ee : Real.exp (β n * r n z) * rho (β n) (r n) z = 1 := by
      unfold rho
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have aux : β n * r n z ≤ Real.exp (β n * r n z) := by
      linarith [Real.add_one_le_exp (β n * r n z)]
    have small : r n z * rho (β n) (r n) z ≤ ε / 2 := by
      apply le_of_mul_le_mul_left _ hp
      rw [← mul_assoc]
      exact ((mul_le_mul_of_nonneg_right aux ep.le).trans ee.le).trans hbig.le
    simp only [Pi.mul_apply, Pi.add_apply]
    linarith [mul_le_mul_of_nonneg_right (show s z ≤ r n z + ε/2 by linarith) ep.le]
  · rw [integral_add (g := fun z => ε / 2 * rho (β n) (r n) z)
      (integrable_const _) (ci (continuous_const.mul hc)),
      integral_const_mul, mass n]
    simp

end Selection
