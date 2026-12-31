import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Selection

/- A critical exponent lemma on arbitrary subsets of the plane.
   No measurability of the subset or of the three coordinate maps is needed. -/
variable {α : Type*}

def InBox (p q : α → ℝ) (x y d : ℝ) (a : α) : Prop :=
  x ≤ p a ∧ p a < x+d ∧ y ≤ q a ∧ q a < y+d

def values (p q f : α → ℝ) (x y d : ℝ) : Set ℝ :=
  {z | ∃ a, InBox p q x y d a ∧ f a = z}

def Quad (p q f : α → ℝ) : Prop :=
  ∀ a b, |f a - f b| ≤ (p a - p b)^2 + (q a - q b)^2

variable {p q f : α → ℝ}

lemma sqdiff {s t a b d : ℝ} (_hd : 0 ≤ d)
    (hs : a ≤ s) (hs' : s < a+d) (ht : b ≤ t) (ht' : t < b+d)
    (hab : |a-b| ≤ d) : (s-t)^2 ≤ 4*d^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hab
  have h₁ : 0 ≤ 2*d - (s-t) := by linarith
  have h₂ : 0 ≤ 2*d + (s-t) := by linarith
  nlinarith [mul_nonneg h₁ h₂]

lemma adjacent (H : Quad p q f) {x y u v d : ℝ} {a b : α}
    (hd : 0 ≤ d) (ha : InBox p q x y d a) (hb : InBox p q u v d b)
    (hx : |x-u| ≤ d) (hy : |y-v| ≤ d) : |f a - f b| ≤ 8*d^2 := by
  rcases ha with ⟨a1,a2,a3,a4⟩
  rcases hb with ⟨b1,b2,b3,b4⟩
  linarith [H a b, sqdiff hd a1 a2 b1 b2 hx, sqdiff hd a3 a4 b3 b4 hy]

lemma floorCell {d x s : ℝ} {n : ℕ} (hd : 0 < d)
    (hl : x ≤ s) (hu : s < x+n*d) :
    ∃ i : Fin n, x+i.val*d ≤ s ∧ s < (x+i.val*d)+d := by
  have h0 : 0 ≤ (s-x)/d := div_nonneg (by linarith) hd.le
  have h1 : (s-x)/d < n := (div_lt_iff₀ hd).mpr (by linarith)
  refine ⟨⟨⌊(s-x)/d⌋₊,(Nat.floor_lt h0).mpr h1⟩, ?_⟩
  have h2 := (le_div_iff₀ hd).mp (Nat.floor_le h0)
  have h3 := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((s-x)/d))
  dsimp
  constructor <;> linarith

lemma cover (p q f : α → ℝ) (x y : ℝ) {d : ℝ} (hd : 0 < d)
    (n : ℕ) :
    values p q f x y (n*d) =
    ⋃ ij : Fin n × Fin n, values p q f (x+ij.1.val*d) (y+ij.2.val*d) d := by
  ext z
  simp only [values,mem_setOf_eq,mem_iUnion]
  constructor
  · rintro ⟨a,⟨hx,hx',hy,hy'⟩,rfl⟩
    obtain ⟨i,hi,hi'⟩ := floorCell hd hx hx'
    obtain ⟨j,hj,hj'⟩ := floorCell hd hy hy'
    exact ⟨(i,j),a,⟨hi,hi',hj,hj'⟩,rfl⟩
  · rintro ⟨⟨i,j⟩,a,⟨hx,hx',hy,hy'⟩,rfl⟩
    dsimp at hx hx' hy hy'
    have hi : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    have hi0 : 0 ≤ (i.val : ℝ)*d := by positivity
    have hj0 : 0 ≤ (j.val : ℝ)*d := by positivity
    refine ⟨a,⟨?_,?_,?_,?_⟩,rfl⟩ <;>
      linarith [mul_le_mul_of_nonneg_right hi hd.le, mul_le_mul_of_nonneg_right hj hd.le]


lemma massBound {S : Set ℝ} {a L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t ∈ S, |t-a| ≤ L) : volume.real S ≤ 2*L := by
  have hsub : S ⊆ Icc (a-L) (a+L) := by
    intro t ht
    obtain ⟨hl,hu⟩ := abs_le.mp (h t ht)
    constructor <;> linarith
  refine (measureReal_mono hsub ?_).trans ?_
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  · rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith

lemma coarseBound (H : Quad p q f) (x y : ℝ) {d : ℝ} (hd : 0 < d) :
    volume.real (values p q f x y d) ≤ 16*d^2 := by
  by_cases he : (values p q f x y d).Nonempty
  · obtain ⟨_,a,ha,rfl⟩ := he
    rw [show 16*d^2 = 2*(8*d^2) by ring]
    apply massBound (a := f a) (by positivity)
    rintro _ ⟨b,hb,rfl⟩
    exact adjacent H hd.le hb ha (by simpa using hd.le) (by simpa using hd.le)
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp; positivity

lemma gridReach (H : Quad p q f) {x y d : ℝ} {n : ℕ} (hd : 0 < d)
    (full : ∀ i j : ℕ, i < n → j < n →
      ∃ a, InBox p q (x+i*d) (y+j*d) d a)
    {a : α} (ha : InBox p q x y d a)
    (i j : ℕ) (hi : i < n) (hj : j < n)
    (b : α) (hb : InBox p q (x+i*d) (y+j*d) d b) :
    |f b - f a| ≤ (i+j+1 : ℝ)*(8*d^2) := by
  induction i generalizing b with
  | zero =>
    induction j generalizing b with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero] at hb
      simpa using adjacent H hd.le hb ha (by simpa using hd.le) (by simpa using hd.le)
    | succ j ih =>
      obtain ⟨c,hc⟩ := full 0 j hi (by omega)
      have hnear := adjacent H hd.le hb hc (by simpa using hd.le)
        (by rw [show (y+↑(j+1)*d)-(y+j*d) = d by push_cast; ring, abs_of_pos hd])
      have hfar := ih (by omega) c hc
      have hh := abs_sub_le (f b) (f c) (f a)
      push_cast at *
      linarith
  | succ i ih =>
    obtain ⟨c,hc⟩ := full i j (by omega) hj
    have hnear := adjacent H hd.le hb hc
      (by rw [show (x+↑(i+1)*d)-(x+i*d) = d by push_cast; ring, abs_of_pos hd])
      (by simpa using hd.le)
    have hfar := ih (by omega) c hc
    have hh := abs_sub_le (f b) (f c) (f a)
    push_cast at *
    linarith

lemma fullBound (H : Quad p q f) {x y d : ℝ} {n : ℕ} (hn : 0 < n) (hd : 0 < d)
    (full : ∀ i j : ℕ, i < n → j < n →
      ∃ a, InBox p q (x+i*d) (y+j*d) d a) :
    volume.real (values p q f x y (n*d)) ≤ 32*n*d^2 := by
  obtain ⟨a,ha⟩ := full 0 0 hn hn
  simp only [Nat.cast_zero,zero_mul,add_zero] at ha
  rw [show 32*n*d^2 = 2*((2*n)*(8*d^2)) by ring]
  apply massBound (a := f a) (by positivity)
  rintro _ ⟨b,⟨hx,hx',hy,hy'⟩,rfl⟩
  obtain ⟨i,hi,hi'⟩ := floorCell hd hx hx'
  obtain ⟨j,hj,hj'⟩ := floorCell hd hy hy'
  refine (gridReach H hd full ha i.val j.val i.isLt j.isLt b
    ⟨hi,hi',hj,hj'⟩).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show i.val + j.val + 1 ≤ 2*n by omega)


def densities (p q f : α → ℝ) : Set ℝ :=
  {r | ∃ x y d : ℝ, 0 < d ∧ r = volume.real (values p q f x y d) / d^2}

lemma squareZero (H : Quad p q f) (x y : ℝ) {d : ℝ} (hd : 0 < d) :
    volume.real (values p q f x y d) = 0 := by
  let S := densities p q f
  let M := sSup S
  have bound : BddAbove S := by
    refine ⟨16, ?_⟩
    rintro _ ⟨u,v,r,hr,rfl⟩
    exact (div_le_iff₀ (by positivity)).mpr (coarseBound H u v hr)
  have inz : volume.real (values p q f x y d) / d^2 ∈ S := ⟨x,y,d,hd,rfl⟩
  apply le_antisymm _ measureReal_nonneg
  by_contra! hpos
  have hm : 0 < M := lt_of_lt_of_le (by positivity) (le_csSup bound inz)
  obtain ⟨n,hn⟩ := exists_nat_gt (32/M)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hc : max (32/(n:ℝ)) (M - M/(n:ℝ)^2) < M := by
    refine max_lt ?_ (sub_lt_self _ (by positivity))
    rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ hm] at hn
    linarith
  obtain ⟨s,⟨u,v,w,hw,rfl⟩,hbig⟩ :=
    exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,inz⟩) hc
  obtain ⟨hbig1,hbig2⟩ := max_lt_iff.mp hbig
  let r := w/n
  have hr : 0 < r := by unfold r; positivity
  have hw' : w = n*r := by unfold r; field_simp
  rw [lt_div_iff₀ (sq_pos_of_pos hw),hw'] at hbig1 hbig2
  by_cases full : ∀ i j : ℕ, i < n → j < n →
      ∃ a, InBox p q (u+i*r) (v+j*r) r a
  · have hb := fullBound H hn0 hr full
    rw [show 32 / (n:ℝ) * ((n:ℝ)*r)^2 = 32*n*r^2 by field_simp] at hbig1
    exact (not_lt.mpr hb) hbig1
  push Not at full
  obtain ⟨i,j,hi,hj,he⟩ := full
  let idx : Fin n × Fin n := (⟨i,hi⟩,⟨j,hj⟩)
  let A := fun ij : Fin n × Fin n => values p q f (u+ij.1.val*r) (v+ij.2.val*r) r
  let m := fun ij => volume.real (A ij)
  have hz : m idx = 0 := by
    have hz' : A idx = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro t ⟨a,ha,_⟩
      exact he a ha
    unfold m
    rw [hz',measureReal_empty]
  have hb : ∀ ij, m ij ≤ M*r^2 := by
    intro ij
    have hmem : m ij / r^2 ∈ S := ⟨_,_,r,hr,rfl⟩
    exact (div_le_iff₀ (by positivity)).mp (le_csSup bound hmem)
  have ht := Finset.sum_le_card_nsmul (Finset.univ.erase idx) m (M*r^2)
      (fun ij _ => hb ij)
  rw [nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at ht
  rw [Nat.cast_sub (show 1 ≤ n*n from Nat.mul_pos hn0 hn0),Nat.cast_mul,Nat.cast_one] at ht
  have hs : volume.real (values p q f u v (n*r)) ≤ ∑ ij, m ij := by
    rw [cover p q f u v hr n]
    exact measureReal_iUnion_fintype_le A
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ idx),hz,add_zero] at hs
  rw [show (M-M/(n:ℝ)^2)*((n:ℝ)*r)^2 = (n*n-1:ℝ)*(M*r^2) by
    field_simp] at hbig2
  exact (not_lt.mpr (hs.trans ht)) hbig2


lemma squareFinite (H : Quad p q f) (x y : ℝ) {d : ℝ} (hd : 0 < d) :
    volume (values p q f x y d) < ∞ := by
  by_cases he : (values p q f x y d).Nonempty
  · obtain ⟨_,a,ha,rfl⟩ := he
    refine measure_lt_top_mono (t := Icc (f a-8*d^2) (f a+8*d^2)) ?_ measure_Icc_lt_top
    rintro z ⟨b,hb,rfl⟩
    obtain ⟨hl,hu⟩ := abs_le.mp (adjacent H hd.le hb ha
       (by simpa using hd.le) (by simpa using hd.le))
    constructor <;> linarith
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp

/-- A quadratically continuous scalar on a planar set has null range. -/
theorem criticalImage (H : Quad p q f) : volume (range f) = 0 := by
  let boxes (n : ℕ) := values p q f (-(n:ℝ)) (-(n:ℝ)) (2*n+1)
  have he : ∀ n : ℕ, volume (boxes n) = 0 := by
    intro n
    have hd : 0 < (2*n+1 : ℝ) := by positivity
    exact (measureReal_eq_zero_iff (squareFinite H _ _ hd).ne).mp (squareZero H _ _ hd)
  refine measure_mono_null ?_ (measure_iUnion_null he)
  rintro _ ⟨a,rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|p a|+|q a|)
  refine mem_iUnion.mpr ⟨n,a,⟨?_,?_,?_,?_⟩,rfl⟩ <;>
    linarith [le_abs_self (p a), neg_le_abs (p a), le_abs_self (q a), neg_le_abs (q a)]

theorem missingLevel (H : Quad p q f) {a b : α} (hlt : f a < f b) :
    ∃ c : ℝ, f a < c ∧ c < f b ∧ c ∉ range f := by
  by_contra! h
  have sub : Ioo (f a) (f b) ⊆ range f := fun t ht => h t ht.1 ht.2
  have he := measure_mono_null sub (criticalImage H)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at he
  linarith

end Selection
