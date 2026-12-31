import Convergence
import Existence

open MeasureTheory Set Filter Topology
noncomputable section
namespace Selection

/- Public statements. Real inverse temperature b runs through all positive
   numbers. The final limit is uniform in x and y, not just pointwise. -/

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]
variable {c : X → Y → ℝ} {b : ℝ} {x₀ : X}

/-- For sufficiently large real b every normalized solution is within ε
    of (F,G) in each uniform norm. -/
def ZeroLimit (μ : Measure X) (ν : Measure Y) (c : X → Y → ℝ)
    (x₀ : X) (F : X → ℝ) (G : Y → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ b : ℝ, M ≤ b → ∀ f g,
    Solves μ ν c x₀ b f g → (∀ x, |F x - f x| < ε) ∧ (∀ y, |G y - g y| < ε)

variable {x₁ x₂ : X → ℝ} {y₁ y₂ : Y → ℝ}

lemma candidate_limit
    (cx : Continuous x₁) (dx : Continuous x₂) (cy : Continuous y₁) (dy : Continuous y₂)
    {F : BC X} {G : BC Y} (h : Candidate μ ν (quadCost x₁ x₂ y₁ y₂) F G)
    (hn : F x₀ = 0) : ZeroLimit μ ν (quadCost x₁ x₂ y₁ y₂) x₀ F G := by
  let c := quadCost x₁ x₂ y₁ y₂
  intro ε he
  by_contra bad
  have counter (n : ℕ) : ∃ b : ℝ, (n : ℝ) + 1 ≤ b ∧ ∃ f g, Solves μ ν c x₀ b f g ∧
      ¬ ((∀ x, |F x - f x| < ε) ∧ (∀ y, |G y - g y| < ε)) := by
    by_contra ht
    apply bad
    refine ⟨(n : ℝ) + 1,by positivity,?_⟩
    intro b hb f g hs
    by_contra he'
    exact ht ⟨b,hb,f,g,hs,he'⟩
  choose β hβ using counter
  have hb (n) := (hβ n).1
  choose f g hfg using fun n => (hβ n).2
  have hs (n) := (hfg n).1
  have hu (n) := (hfg n).2
  have hp (n) : 0 < β n := lt_of_lt_of_le (by positivity) (hb n)
  have gr : Tendsto β atTop atTop := tendsto_atTop_mono
    (f := fun n : ℕ => (n : ℝ)) (fun n => by linarith [hb n]) tendsto_natCast_atTop_atTop
  obtain ⟨U,V,k,kn,lf,lg⟩ := planarSequence (μ := μ) (ν := ν) (f := f) (g := g)
    cx dx cy dy (fun n => (hs n).cf) (fun n => (hs n).cg) hp gr
    ⟨fun n => (hs n).row,fun n => (hs n).col⟩ x₀ (fun n => (hs n).norm)
  have eq := candidate_uniq x₀ h hn k kn
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨n,hf,hg⟩ := ((Metric.tendstoUniformly_iff.mp lf ε he).and
    (Metric.tendstoUniformly_iff.mp lg ε he)).exists
  apply hu n
  exact ⟨fun x => by simpa only [Real.dist_eq] using hf x,
         fun y => by simpa only [Real.dist_eq] using hg y⟩


/-- Existence, uniqueness and uniform zero-temperature convergence for the
    planar squared cost, with no density or regularity hypotheses on the
    marginals beyond full support on their compact parameter spaces. -/
theorem planarTheorem (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]
    (x₀ : X) (cx : Continuous x₁) (dx : Continuous x₂) (cy : Continuous y₁) (dy : Continuous y₂) :
    (∀ b : ℝ, 0 < b → ∃ f g, Solves μ ν (quadCost x₁ x₂ y₁ y₂) x₀ b f g ∧
      ∀ f' g', Solves μ ν (quadCost x₁ x₂ y₁ y₂) x₀ b f' g' → f = f' ∧ g = g') ∧
    ∃ (F : X → ℝ) (G : Y → ℝ), Continuous F ∧ Continuous G ∧ F x₀ = 0 ∧
      (∀ x y, F x + G y ≤ quadCost x₁ x₂ y₁ y₂ x y) ∧
      ZeroLimit μ ν (quadCost x₁ x₂ y₁ y₂) x₀ F G := by
  let c := quadCost x₁ x₂ y₁ y₂
  have cc : Continuous (fun z : X × Y => c z.1 z.2) := by
    unfold c quadCost
    fun_prop
  constructor
  · intro b hb
    obtain ⟨f,g,h⟩ := exists_scaling μ ν cc x₀ hb
    exact ⟨f,g,h,fun _ _ => unique_scaling cc hb h⟩
  let β (n : ℕ) := (n : ℝ) + 1
  have hp (n) : 0 < β n := by unfold β; positivity
  have gr : Tendsto β atTop atTop := tendsto_atTop_mono
    (f := fun n : ℕ => (n : ℝ)) (fun n => by unfold β; linarith) tendsto_natCast_atTop_atTop
  choose f g hs using fun n => exists_scaling μ ν cc x₀ (hp n)
  obtain ⟨F,G,h,hn,_,_⟩ := planarSequence (μ := μ) (ν := ν) (f := f) (g := g)
    cx dx cy dy (fun n => (hs n).cf) (fun n => (hs n).cg) hp gr
    ⟨fun n => (hs n).row,fun n => (hs n).col⟩ x₀ (fun n => (hs n).norm)
  refine ⟨F,G,h.1,h.2.1,hn,?_,candidate_limit cx dx cy dy h hn⟩
  intro x y
  obtain ⟨_,_,_,_,k,m⟩ := h
  have ha := k.feasible (m.mass k) (x,y)
  simp only [slack] at ha
  linarith

end Selection

#print axioms Selection.planarTheorem
