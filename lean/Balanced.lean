import Square

/- Balanced dual uniqueness for compact quadratic transport in the plane.
   The spaces X and Y parametrize the supports. The contact relation E
   has surjective projections. The displayed cut predicate is tested
   only on clopen sets agreeing on all E-pairs. -/

open Set
noncomputable section
namespace Selection

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def quadCost (x₁ x₂ : X → ℝ) (y₁ y₂ : Y → ℝ) (x : X) (y : Y) : ℝ :=
  ((x₁ x-y₁ y)^2+(x₂ x-y₂ y)^2)/2

def slack (c : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) (x : X) (y : Y) :=
  c x y - f x - g y

/-- On each oriented clopen cut the cheapest forward slack is no greater
    than any backward slack. Applying the same to the opposite cut gives equality. -/
def Balanced (E : X → Y → Prop) (s : X → Y → ℝ) : Prop :=
  ∀ A : Set X, ∀ B : Set Y, IsClopen A → IsClopen B →
    (∀ x y, E x y → (x ∈ A ↔ y ∈ B)) → A.Nonempty → Aᶜ.Nonempty →
    ∃ x ∈ A, ∃ y ∉ B, ∀ u ∉ A, ∀ v ∈ B, s x y ≤ s u v

lemma threshold_clopen {h : X → ℝ} (hh : Continuous h) {t : ℝ}
    (ht : ∀ x, h x ≠ t) : IsClopen {x | h x > t} := by
  constructor
  · have eq : {x | h x > t} = {x | t ≤ h x} := by
      ext x
      change t < h x ↔ t ≤ h x
      exact ⟨le_of_lt,fun hx => lt_of_le_of_ne hx (Ne.symm (ht x))⟩
    rw [eq]
    exact isClosed_le continuous_const hh
  · exact isOpen_lt continuous_const hh

theorem planarBalancedUnique
    (x₁ x₂ : X → ℝ) (y₁ y₂ : Y → ℝ)
    (E : X → Y → Prop) (left : ∀ x, ∃ y, E x y) (right : ∀ y, ∃ x, E x y)
    (f f' : X → ℝ) (g g' : Y → ℝ)
    (cf : Continuous f) (cf' : Continuous f') (cg : Continuous g) (cg' : Continuous g')
    (pos : ∀ x y, 0 ≤ slack (quadCost x₁ x₂ y₁ y₂) f g x y)
    (pos' : ∀ x y, 0 ≤ slack (quadCost x₁ x₂ y₁ y₂) f' g' x y)
    (tight : ∀ x y, E x y → slack (quadCost x₁ x₂ y₁ y₂) f g x y = 0)
    (tight' : ∀ x y, E x y → slack (quadCost x₁ x₂ y₁ y₂) f' g' x y = 0)
    (bal : Balanced E (slack (quadCost x₁ x₂ y₁ y₂) f g))
    (bal' : Balanced E (slack (quadCost x₁ x₂ y₁ y₂) f' g')) :
    ∀ x y, f x + g y = f' x + g' y := by
  let h (x : X) := f x - f' x
  let k (y : Y) := g' y - g y
  have same (x : X) (y : Y) (e : E x y) : h x = k y := by
    have hu := tight x y e
    have hv := tight' x y e
    unfold h k
    unfold slack at hu hv
    linarith
  choose T hT using left
  let p (x : X) := x₁ x + y₁ (T x)
  let q (x : X) := x₂ x + y₂ (T x)
  have crit : Quad p q h := by
    intro x u
    have ax := tight x (T x) (hT x)
    have au := tight u (T u) (hT u)
    have bx := tight' x (T x) (hT x)
    have bu := tight' u (T u) (hT u)
    have uu := pos x (T u)
    have vv := pos u (T x)
    have uu' := pos' x (T u)
    have vv' := pos' u (T x)
    unfold h p q
    unfold slack quadCost at ax au bx bu uu vv uu' vv'
    apply abs_le.mpr
    constructor <;> linarith only [ax,au,bx,bu,uu,vv,uu',vv',
      sq_nonneg ((x₁ x-x₁ u) - (y₁ (T x)-y₁ (T u))),
      sq_nonneg ((x₂ x-x₂ u) - (y₂ (T x)-y₂ (T u))),
      sq_nonneg ((x₁ x-x₁ u) + (y₁ (T x)-y₁ (T u))),
      sq_nonneg ((x₂ x-x₂ u) + (y₂ (T x)-y₂ (T u)))]
  have not_lt (a b : X) : ¬ h a < h b := by
    intro lt
    obtain ⟨t,ta,tb,miss⟩ := missingLevel crit lt
    have hx : ∀ x, h x ≠ t := fun x e => miss ⟨x,e⟩
    have hy : ∀ y, k y ≠ t := by
      intro y
      obtain ⟨x,he⟩ := right y
      rw [← same x y he]
      exact hx x
    let A : Set X := {x | h x > t}
    let B : Set Y := {y | k y > t}
    have ca : IsClopen A := threshold_clopen (cf.sub cf') hx
    have cb : IsClopen B := threshold_clopen (cg'.sub cg) hy
    have sync : ∀ x y, E x y → (x ∈ A ↔ y ∈ B) := by
      intro x y he
      change h x > t ↔ k y > t
      rw [same x y he]
    have ha : A.Nonempty := ⟨b,tb⟩
    have hb : Aᶜ.Nonempty := ⟨a,not_lt_of_ge ta.le⟩
    obtain ⟨x,hx1,y,hy1,hu⟩ := bal' A B ca cb sync ha hb
    obtain ⟨u,hu1,v,hv1,hv⟩ := bal Aᶜ Bᶜ ca.compl cb.compl
      (fun s t he => not_congr (sync s t he)) hb (by simpa)
    have hv2 : v ∈ B := by simpa using hv1
    have one := hu u hu1 v hv2
    have two := hv x (by simpa) y hy1
    change t < f x - f' x at hx1
    change ¬ t < g' y - g y at hy1
    change ¬ t < f u - f' u at hu1
    change t < g' v - g v at hv2
    unfold slack at one two
    linarith only [hx1,hy1,hu1,hv2,one,two]
  intro x y
  obtain ⟨u,eu⟩ := right y
  have hu : h x = h u := le_antisymm (le_of_not_gt (not_lt u x)) (le_of_not_gt (not_lt x u))
  rw [same u y eu] at hu
  unfold h k at hu
  linarith

end Selection

#print axioms Selection.criticalImage
#print axioms Selection.planarBalancedUnique
