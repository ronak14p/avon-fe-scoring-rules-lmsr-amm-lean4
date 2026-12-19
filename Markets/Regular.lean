import Markets.Rules

noncomputable section
open Finset
namespace Market
variable {I : Type} [Fintype I]

-- The value at a coordinate outside the mask is ignored, representing minus infinity.
abbrev Mask (I : Type) := (I → ℝ) → I → Prop
def Usable (M : Mask I) (p q : I → ℝ) := ∀ i, 0 < p i → M q i
def Regular (M : Mask I) := ∀ p, Prob p → Usable M p p
open Classical in
def extended (M : Mask I) (S : Rule I) (p q : I → ℝ) : WithBot ℝ :=
  if Usable M p q then ↑(ev p (S q)) else ⊥
def EProper (M : Mask I) (S : Rule I) := ∀ p q, Prob p → Prob q →
  extended M S p q ≤ extended M S p p
def EStrict (M : Mask I) (S : Rule I) := ∀ p q, Prob p → Prob q → p ≠ q →
  extended M S p q < extended M S p p
def ERep (M : Mask I) (S : Rule I) (G : (I → ℝ) → ℝ) (g : Rule I) :=
  (∀ p q, Prob p → Prob q → Usable M p q → G q + ev p (g q) - ev q (g q) ≤ G p) ∧
  (∀ q, Prob q → ∀ i, M q i → S q i = score G g q i)

variable {M : Mask I} {S : Rule I} {G : (I → ℝ) → ℝ} {g : Rule I}
  {p q : I → ℝ}

theorem extended_log (p q : I → ℝ) :
    extended (fun r i => 0 < r i) logs p q = logEV p q := by
  classical
  unfold extended logEV Covers Usable; split <;> simp_all

theorem elog_strict : EStrict (fun p i => 0 < p i) (logs (I := I)) := by
  intro p q hp hq ne
  rw [extended_log,extended_log]; exact log_strict hp hq ne

theorem proper_use (r : Regular M) (h : EProper M S) (hp : Prob p) (hq : Prob q)
    (a : Usable M p q) : ev p (S q) ≤ entropy S p := by
  have z := h p q hp hq
  unfold extended at z
  rw [if_pos a,if_pos (r p hp)] at z
  exact WithBot.coe_le_coe.mp z

theorem strict_use (r : Regular M) (h : EStrict M S) (hp : Prob p) (hq : Prob q)
    (a : Usable M p q) (ne : p ≠ q) : ev p (S q) < entropy S p := by
  have z := h p q hp hq ne
  unfold extended at z
  rw [if_pos a,if_pos (r p hp)] at z
  exact WithBot.coe_lt_coe.mp z

theorem mix_use (r : Regular M) (hp : Prob p) (hq : Prob q) {t : ℝ}
    (ht : 0 < t) (hu : t < 1) : Usable M p (mix t p q) ∧ Usable M q (mix t p q) := by
  have a := r _ (mix_prob hp hq ht hu)
  exact ⟨fun i hi => a i (add_pos_of_pos_of_nonneg (mul_pos ht hi)
    (mul_nonneg (sub_nonneg.mpr hu.le) (hq.1 i))),fun i hi => a i
    (add_pos_of_nonneg_of_pos (mul_nonneg ht.le (hp.1 i)) (mul_pos (sub_pos.mpr hu) hi))⟩

theorem ecanonical (r : Regular M) (h : EProper M S) : ERep M S (entropy S) S := by
  constructor
  · intro p q hp hq a
    have z := proper_use r h hp hq a
    unfold entropy at *; linarith
  intro q _ i _; unfold score entropy; ring

theorem eexpected (r : ERep M S G g) (hp : Prob p) (hq : Prob q) (a : Usable M p q) :
    ev p (S q) = G q + ev p (g q) - ev q (g q) := by
  have e : ev p (S q) = ev p (score G g q) := by
    apply sum_congr rfl; intro i _
    rcases (hp.1 i).eq_or_lt with z|z
    · simp [← z]
    rw [r.2 q hq i (a i z)]
  rw [e,show score G g q = (fun i => g q i + (G q - ev q (g q))) by
    funext i; unfold score; ring, ev_cash hp]; ring

theorem regular_savage (r : Regular M) (S : Rule I) :
    EProper M S ↔ ∃ G g, Jensen G ∧ ERep M S G g := by
  constructor
  · intro h
    refine ⟨_,_,?_,ecanonical r h⟩
    intro p q t hp hq ht hu
    have hm := mix_prob hp hq ht hu
    obtain ⟨a,b⟩ := mix_use r hp hq ht hu
    unfold entropy; rw [ev_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (proper_use r h hp hm a) ht.le)
      (mul_le_mul_of_nonneg_left (proper_use r h hq hm b) (by linarith))
  rintro ⟨G,g,_,d⟩ p q hp hq
  unfold extended; rw [if_pos (r p hp)]
  split
  · rename_i a; apply WithBot.coe_le_coe.mpr
    rw [eexpected d hp hq a,eexpected d hp hp (r p hp)]
    linarith [d.1 p q hp hq a]
  exact bot_le

theorem regular_savage_strict (r : Regular M) (S : Rule I) :
    EStrict M S ↔ ∃ G g, StrictJensen G ∧ ERep M S G g := by
  constructor
  · intro h
    have w : EProper M S := by
      intro p q hp hq
      by_cases e : p = q
      · subst q; exact le_rfl
      exact (h p q hp hq e).le
    refine ⟨_,_,?_,ecanonical r w⟩
    intro p q t hp hq ht hu ne
    have hm := mix_prob hp hq ht hu
    obtain ⟨a,b⟩ := mix_use r hp hq ht hu
    unfold entropy; rw [ev_mix]
    by_cases e : p = mix t p q
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (proper_use r w hp hm a) ht.le)
        (mul_lt_mul_of_pos_left (strict_use r h hq hm b (fun f => ne (e.trans f.symm)))
          (by linarith))
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (strict_use r h hp hm a e) ht)
      (mul_le_mul_of_nonneg_left (proper_use r w hq hm b) (by linarith))
  rintro ⟨G,g,c,d⟩ p q hp hq ne
  unfold extended; rw [if_pos (r p hp)]
  split
  · rename_i a; apply WithBot.coe_lt_coe.mpr
    rw [eexpected d hp hq a,eexpected d hp hp (r p hp)]
    have hm := mix_prob hp hq (t := 1/2) (by norm_num) (by norm_num)
    have u : Usable M (mix (1/2) p q) q := by
      intro i hi
      by_cases z : 0 < p i
      · exact a i z
      apply r q hq i
      unfold mix at hi; linarith
    have l := d.1 _ q hm hq u
    rw [ev_mix] at l
    linarith [c p q (1/2) hp hq (by norm_num) (by norm_num) ne]
  exact WithBot.bot_lt_coe _

end Market
