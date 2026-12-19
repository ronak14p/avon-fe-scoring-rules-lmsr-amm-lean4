import Markets.Core

noncomputable section
open Finset Real
namespace Market
variable {I : Type} [Fintype I] {p q : I → ℝ}

def quad (p : I → ℝ) := ev p p
def brier (p : I → ℝ) := fun i => 2 * p i + (-quad p)
def len (p : I → ℝ) := √(quad p)
def spherical (p : I → ℝ) := fun i => p i / len p

theorem distance (p q : I → ℝ) :
    ∑ i, (p i - q i)^2 = quad p - 2 * ev p q + quad q := by
  simp only [quad, ev, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intros; ring

theorem distance_pos (hne : p ≠ q) : 0 < ∑ i, (p i - q i)^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

theorem brier_gap (hp : Prob p) (q : I → ℝ) :
    entropy brier p - ev p (brier q) = ∑ i, (p i - q i)^2 := by
  rw [distance]; unfold entropy brier
  rw [ev_cash hp, ev_cash hp]
  simp only [quad, ev, mul_left_comm (p _) (2 : ℝ), ← mul_sum]; ring

theorem brier_strict : Strict (brier (I := I)) := by
  intro p q hp _ ne
  exact sub_pos.mp ((brier_gap hp q).symm ▸ distance_pos ne : 0 < entropy brier p - ev p (brier q))

theorem len_pos (hp : Prob p) : 0 < len p := by
  have n : p ≠ fun _ => 0 := by
    intro h; have := hp.2; simp [h] at this
  apply Real.sqrt_pos_of_pos
  simpa [quad, ev, pow_two] using distance_pos n

theorem unit_quad (hp : Prob p) : quad (spherical p) = 1 := by
  have h := len_pos hp
  have h2 : len p ^ 2 = quad p := sq_sqrt (by
    unfold quad ev; exact sum_nonneg fun i _ => mul_self_nonneg _)
  simp only [quad, spherical, ev, div_mul_div_comm]
  simp only [div_eq_mul_inv, ← sum_mul]
  change quad p * (len p * len p)⁻¹ = 1
  rw [← div_eq_mul_inv]
  rw [← pow_two, ← h2, div_self (pow_ne_zero _ h.ne')]

theorem unit_injective (hp : Prob p) (hq : Prob q) (e : spherical p = spherical q) : p = q := by
  have a := congrArg (fun z : I → ℝ => ∑ i, z i) e
  simp only [spherical, div_eq_mul_inv, ← sum_mul, hp.2, hq.2, one_mul, inv_inj] at a
  funext i
  have b := congrFun e i
  simp only [spherical, a] at b
  exact (div_left_inj' (len_pos hq).ne').mp b

theorem spherical_gap (hp : Prob p) (hq : Prob q) :
    entropy spherical p - ev p (spherical q) =
    len p / 2 * ∑ i, (spherical p i - spherical q i)^2 := by
  have scale (x : I → ℝ) : ev p x = len p * ev (spherical p) x := by
    have h := (len_pos hp).ne'
    unfold ev spherical
    rw [mul_sum]; apply sum_congr rfl; intros; field_simp
  unfold entropy
  rw [distance, unit_quad hp, unit_quad hq, scale, scale (spherical q)]
  change len p * quad (spherical p) - _ = _
  rw [unit_quad hp]; ring

theorem spherical_strict : Strict (spherical (I := I)) := by
  intro p q hp hq ne
  apply sub_pos.mp
  rw [spherical_gap hp hq]
  exact mul_pos (half_pos (len_pos hp)) (distance_pos (fun h => ne (unit_injective hp hq h)))

def logs (q : I → ℝ) := fun i => log (q i)
def Covers (p q : I → ℝ) := ∀ i, 0 < p i → 0 < q i
open Classical in
def logEV (p q : I → ℝ) : WithBot ℝ :=
  if Covers p q then ↑(ev p (logs q)) else ⊥

theorem log_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x → 0 < y)
    (ne : x ≠ y) : x * log y < x * log x + (y-x) := by
  rcases hx.eq_or_lt with e|a
  · subst x; simpa using hy.lt_of_ne ne
  have b := h a
  have z := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos b a)
    (mt (div_eq_one_iff_eq a.ne').mp ne.symm)) a
  rw [log_div b.ne' a.ne', mul_sub x (y/x), mul_div_cancel₀ _ a.ne'] at z
  linarith

theorem log_gap (hp : Prob p) (hq : Prob q) (h : Covers p q) (ne : p ≠ q) :
    ev p (logs q) < ev p (logs p) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have a : ∑ j, p j * log (q j) < ∑ j, (p j * log (p j) + (q j - p j)) := by
    refine sum_lt_sum ?_ ⟨i,mem_univ _,log_tangent (hp.1 i) (hq.1 i) (h i) hi⟩
    intro j _
    by_cases e : p j = q j
    · simp [e]
    exact (log_tangent (hp.1 j) (hq.1 j) (h j) e).le
  simpa [sum_add_distrib, sum_sub_distrib, hp.2, hq.2, ev, logs] using a

theorem log_strict (hp : Prob p) (hq : Prob q) (ne : p ≠ q) :
    logEV p q < logEV p p := by
  classical
  have h : Covers p p := fun _ a => a
  unfold logEV; rw [if_pos h]
  split
  · exact WithBot.coe_lt_coe.mpr (log_gap hp hq (by assumption) ne)
  exact WithBot.bot_lt_coe _

end Market
