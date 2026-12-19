import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset Real
namespace Market

variable {I : Type} [Fintype I]

def Prob (p : I → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def Full (p : I → ℝ) := Prob p ∧ ∀ i, 0 < p i
abbrev Rule (I : Type) := (I → ℝ) → I → ℝ
def ev (p x : I → ℝ) := ∑ i, p i * x i
def mix (t : ℝ) (p q : I → ℝ) := fun i => t * p i + (1-t) * q i
def entropy (S : Rule I) (p : I → ℝ) := ev p (S p)
def Proper (S : Rule I) := ∀ p q, Prob p → Prob q → ev p (S q) ≤ entropy S p
def Strict (S : Rule I) := ∀ p q, Prob p → Prob q → p ≠ q → ev p (S q) < entropy S p
def Jensen (G : (I → ℝ) → ℝ) := ∀ p q t, Prob p → Prob q → 0 < t → t < 1 →
  G (mix t p q) ≤ t * G p + (1-t) * G q
def StrictJensen (G : (I → ℝ) → ℝ) := ∀ p q t, Prob p → Prob q → 0 < t → t < 1 →
  p ≠ q → G (mix t p q) < t * G p + (1-t) * G q
def Supports (G : (I → ℝ) → ℝ) (g : Rule I) := ∀ p q, Prob p → Prob q →
  G q + ev p (g q) - ev q (g q) ≤ G p
def score (G : (I → ℝ) → ℝ) (g : Rule I) : Rule I :=
  fun q i => G q + g q i - ev q (g q)
def Represents (S : Rule I) (G : (I → ℝ) → ℝ) (g : Rule I) :=
  Supports G g ∧ ∀ q, Prob q → S q = score G g q

theorem ev_cash {p : I → ℝ} (hp : Prob p) (x : I → ℝ) (c : ℝ) :
    ev p (fun i => x i + c) = ev p x + c := by
  simp only [ev, mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]

theorem ev_sub (p x y : I → ℝ) : ev p (fun i => x i - y i) = ev p x - ev p y := by
  simp [ev, mul_sub, sum_sub_distrib]

theorem ev_mix (p q x : I → ℝ) (t : ℝ) :
    ev (mix t p q) x = t * ev p x + (1-t) * ev q x := by
  simp [ev, mix, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem mix_prob {p q : I → ℝ} {t : ℝ} (hp : Prob p) (hq : Prob q) (ht : 0 < t)
    (hu : t < 1) : Prob (mix t p q) := by
  refine ⟨fun i => add_nonneg (mul_nonneg ht.le (hp.1 i))
    (mul_nonneg (sub_nonneg.mpr hu.le) (hq.1 i)), ?_⟩
  simp [mix, sum_add_distrib, ← mul_sum, hp.2, hq.2]

theorem strict_proper {S : Rule I} (h : Strict S) : Proper S := by
  intro p q hp hq
  by_cases e : p = q
  · subst q; exact le_rfl
  exact (h p q hp hq e).le

theorem entropy_convex {S : Rule I} (h : Proper S) : Jensen (entropy S) := by
  intro p q t hp hq ht hu
  have hm := mix_prob hp hq ht hu
  unfold entropy at *
  rw [ev_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ _ hp hm) ht.le)
    (mul_le_mul_of_nonneg_left (h _ _ hq hm) (by linarith))

theorem entropy_strict {S : Rule I} (h : Strict S) : StrictJensen (entropy S) := by
  intro p q t hp hq ht hu ne
  have hm := mix_prob hp hq ht hu
  unfold entropy
  rw [ev_mix]
  by_cases e : p = mix t p q
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (strict_proper h _ _ hp hm) ht.le)
      (mul_lt_mul_of_pos_left (h _ _ hq hm (fun f => ne (e.trans f.symm))) (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h _ _ hp hm e) ht)
    (mul_le_mul_of_nonneg_left (strict_proper h _ _ hq hm) (by linarith))

theorem canonical {S : Rule I} (h : Proper S) : Represents S (entropy S) S := by
  constructor
  · intro p q hp hq
    unfold entropy; simpa [entropy] using (show ev q (S q) + ev p (S q) - ev q (S q) ≤
      ev p (S p) by have := h p q hp hq; unfold entropy at this; linarith)
  intro q _
  funext i; unfold score entropy; ring

variable {S : Rule I} {G : (I → ℝ) → ℝ} {g : Rule I}

theorem expected_support (r : Represents S G g) {p q : I → ℝ} (hp : Prob p) (hq : Prob q) :
    ev p (S q) = G q + ev p (g q) - ev q (g q) := by
  rw [r.2 q hq, show score G g q = (fun i => g q i + (G q - ev q (g q))) by
    funext i; unfold score; ring, ev_cash hp]; ring

theorem truthful (r : Represents S G g) {p : I → ℝ} (hp : Prob p) : entropy S p = G p := by
  unfold entropy; rw [expected_support r hp hp]; ring

theorem savage (S : Rule I) : Proper S ↔ ∃ G g, Jensen G ∧ Represents S G g := by
  refine ⟨fun h => ⟨_, _, entropy_convex h, canonical h⟩, ?_⟩
  rintro ⟨G,g,_,r⟩ p q hp hq
  rw [expected_support r hp hq, truthful r hp]
  exact r.1 p q hp hq

theorem savage_strict (S : Rule I) :
    Strict S ↔ ∃ G g, StrictJensen G ∧ Represents S G g := by
  refine ⟨fun h => ⟨_, _, entropy_strict h, canonical (strict_proper h)⟩, ?_⟩
  rintro ⟨G,g,h,r⟩ p q hp hq ne
  have hm := mix_prob hp hq (t := 1/2) (by norm_num) (by norm_num)
  have a := r.1 _ q hm hq
  rw [ev_mix] at a
  have b := h p q (1/2) hp hq (by norm_num) (by norm_num) ne
  rw [expected_support r hp hq, truthful r hp]
  linarith

def divg (G : (I → ℝ) → ℝ) (g : Rule I) (p q : I → ℝ) :=
  G p - G q - (ev p (g q) - ev q (g q))

theorem bregman (r : Represents S G g) {p q : I → ℝ} (hp : Prob p) (hq : Prob q) :
    entropy S p - ev p (S q) = divg G g p q := by
  rw [expected_support r hp hq, truthful r hp]; unfold divg; ring

theorem calibration {J : Type} [Fintype J] (w : J → ℝ) (p q : J → I → ℝ)
    (hp : ∀ j, Prob (p j)) (hq : ∀ j, Prob (q j)) (r : Represents S G g)
    {u : I → ℝ} (hu : Prob u) (avg : ∀ i, ∑ j, w j * p j i = u i) :
    ∑ j, w j * ev (p j) (S (q j)) =
    G u + ∑ j, w j * divg G g (p j) u - ∑ j, w j * divg G g (p j) (q j) := by
  have a : ∑ j, w j * ev (p j) (S u) = G u := by
    simp only [ev, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, avg]
    exact truthful r hu
  rw [← a, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← bregman r (hp j) hu, ← bregman r (hp j) (hq j)]
  ring

end Market
