import Markets.Dual
import Markets.Rules

noncomputable section
open Finset Real
namespace Market
variable {I : Type} [Fintype I] [Nonempty I] {b : ℝ}

def partition (b : ℝ) (x : I → ℝ) := ∑ i, exp (x i / b)
def cost (b : ℝ) (x : I → ℝ) := b * log (partition b x)
def price (b : ℝ) (x : I → ℝ) := fun i => exp (x i / b) / partition b x
def penalty (b : ℝ) (p : I → ℝ) := b * entropy logs p
def ticket (b : ℝ) (p : I → ℝ) := fun i => b * log (p i)

theorem partition_pos (b : ℝ) (x : I → ℝ) : 0 < partition b x :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem full_price (b : ℝ) (x : I → ℝ) : Full (price b x) := by
  have h (i : I) : 0 < price b x i := div_pos (exp_pos _) (partition_pos b x)
  refine ⟨⟨fun i => (h i).le,?_⟩,h⟩
  simp only [price, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (partition_pos b x).ne'

omit [Nonempty I] in
theorem price_ticket (hb : 0 < b) {p : I → ℝ} (hp : Full p) :
    price b (ticket b p) = p := by
  funext i
  simp only [price, partition, ticket, mul_div_cancel_left₀ _ hb.ne', exp_log (hp.2 _),
    hp.1.2, div_one]

theorem log_price (hb : 0 < b) (x : I → ℝ) (i : I) :
    ticket b (price b x) i = x i - cost b x := by
  unfold ticket price cost
  rw [log_div (exp_pos _).ne' (partition_pos b x).ne', log_exp, mul_sub,
    mul_div_cancel₀ _ hb.ne']

theorem ticket_ev (hb : 0 < b) (x : I → ℝ) {p : I → ℝ} (hp : Prob p) :
    ev p x - cost b x = b * ev p (logs (price b x)) := by
  have eq : (fun i => x i + (-cost b x)) = ticket b (price b x) := by
    funext i; rw [log_price hb]; ring
  rw [sub_eq_add_neg, ← ev_cash hp, eq]
  unfold ev ticket logs; rw [mul_sum]; apply sum_congr rfl; intros; ring

theorem contact (hb : 0 < b) (x : I → ℝ) :
    ev (price b x) x - penalty b (price b x) = cost b x := by
  unfold penalty entropy
  linarith [ticket_ev hb x (full_price b x).1]

theorem lmsr_dual (hb : 0 < b) : Dual (Full (I := I)) (penalty b) (cost b) := by
  have strict (x p : I → ℝ) (hp : Full p) (ne : p ≠ price b x) :
      ev p x - penalty b p < cost b x := by
    have a := log_gap hp.1 (full_price b x).1 (fun i _ => (full_price b x).2 i) ne
    unfold penalty entropy
    linarith [ticket_ev hb x hp.1, mul_lt_mul_of_pos_left a hb]
  refine ⟨fun _ h => h.1,?_,fun x => ⟨_,full_price b x,contact hb x,strict x⟩⟩
  intro x p hp
  by_cases e : p = price b x
  · subst p; exact (contact hb x).le
  exact (strict x p hp e).le

omit [Nonempty I] in
theorem cost_zero (b : ℝ) : cost b (0 : I → ℝ) = b * log (Fintype.card I) := by
  simp [cost,partition]

theorem gain_log (hb : 0 < b) (x : I → ℝ) (i : I) :
    gain (cost b) 0 x i = b * log (Fintype.card I) + b * log (price b x i) := by
  have a := log_price hb x i
  unfold ticket at a
  simp only [gain, Pi.zero_apply, cost_zero]; linarith

theorem finite_strict (hb : 0 < b) (hn : 1 < Fintype.card I) (x : I → ℝ) (i : I) :
    gain (cost b) 0 x i < b * log (Fintype.card I) := by
  classical
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hn i
  have h := full_price b x
  have a : price b x i < 1 := by
    have z := single_le_sum (f := price b x) (fun k _ => h.1.1 k)
      (show j ∈ univ.erase i by simp [hj])
    have e := sum_erase_add univ (price b x) (mem_univ i)
    linarith [h.2 j,h.1.2]
  rw [gain_log hb]; exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hb (log_neg (h.2 i) a))

def settlement (b : ℝ) (p : I → ℝ) (i : I) := b * log (Fintype.card I) + b * log (p i)

omit [Nonempty I] in
theorem boundary_attainment [DecidableEq I] (b : ℝ) (i : I) :
    settlement b (vertex i) i = b * log (Fintype.card I) := by simp [settlement,vertex]

theorem exact_sup (hb : 0 < b) (i : I) :
    IsLUB (Set.range (fun x => gain (cost b) 0 x i)) (b * log (Fintype.card I)) := by
  classical
  constructor
  · rintro _ ⟨x,rfl⟩
    have h := full_price b x
    have a : price b x i ≤ 1 := h.1.2 ▸
      single_le_sum (f := price b x) (fun k _ => h.1.1 k) (mem_univ i)
    change gain (cost b) 0 x i ≤ _
    rw [gain_log hb]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hb.le (log_nonpos (h.1.1 i) a))
  intro u hu
  by_contra! lt
  let t := exp ((u - b * log (Fintype.card I)) / b)
  have ht : 0 < t := exp_pos _
  have hu' : t < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hb)
  let p := mix t (vertex i) (price b 0)
  have pos (j : I) : 0 < (1-t) * price b (0 : I → ℝ) j :=
    mul_pos (by linarith) ((full_price b _).2 j)
  have hp : Full p := ⟨mix_prob (vertex_prob i) (full_price b 0).1 ht hu',
    fun j => add_pos_of_nonneg_of_pos (mul_nonneg ht.le ((vertex_prob i).1 j)) (pos j)⟩
  have a : t < p i := by simpa [p,mix,vertex] using pos i
  have c := hu (Set.mem_range_self (f := fun x => gain (cost b) 0 x i) (ticket b p))
  change gain (cost b) 0 (ticket b p) i ≤ u at c
  rw [gain_log hb,price_ticket hb hp] at c
  have e := log_lt_log ht a
  unfold t at e; rw [log_exp] at e
  linarith [(div_lt_iff₀ hb).mp e]

def profit (b : ℝ) (p x : I → ℝ) := ev p x - (cost b x - cost b (0 : I → ℝ))

omit [Nonempty I] in
theorem profit_gain (b : ℝ) {p : I → ℝ} (hp : Prob p) (x : I → ℝ) :
    profit b p x = ev p (gain (cost b) 0 x) := by
  unfold gain
  simp only [profit, Pi.zero_apply, neg_zero, add_zero, sub_eq_add_neg, ev_cash hp]

theorem liquidity {c : ℝ} (hb : 0 < b) (hbc : b < c) (p x : I → ℝ)
    (nonflat : ∃ i j, x i ≠ x j) : profit b p x < profit c p x := by
  have hc := hb.trans hbc
  let q := price c x
  have hq : Full q := full_price _ _
  have ne : q ≠ price b 0 := by
    obtain ⟨i,j,hij⟩ := nonflat
    intro e
    have a : price c x i = price c x j := by change q i = q j; rw [e]; simp [price]
    have z := log_price hc x i
    unfold ticket at z; rw [a] at z
    have y := log_price hc x j
    unfold ticket at y; exact hij (by linarith)
  have a := (lmsr_dual hb).2.1 x q hq
  have z := dual_strict (lmsr_dual hb) (full_price b 0) hq (contact hb 0) ne
  have y : ev q x - penalty c q = cost c x := contact hc x
  simp only [penalty, show ev q 0 = 0 by simp [ev], cost_zero] at z
  have t : 0 < entropy logs q + log (Fintype.card I) := by
    apply pos_of_mul_pos_right _ hb.le; linarith
  unfold penalty at a y
  unfold profit; rw [cost_zero, cost_zero]
  linarith [mul_pos (sub_pos.mpr hbc) t]

end Market

noncomputable section
open Real
namespace Market
variable {I : Type} [Fintype I]

theorem hedge_settlement (b : ℝ) (p x : I → ℝ) (i : I) :
    gain (cost b) 0 x i + (ev p x - x i) = profit b p x := by
  simp only [gain, Pi.zero_apply, profit]; ring

theorem log_trade [Nonempty I] {b : ℝ} (hb : 0 < b) {p q : I → ℝ}
    (hp : Full p) (hq : Full q) (i : I) :
    gain (cost b) (ticket b p) (ticket b q) i = b * (log (q i) - log (p i)) := by
  have a := log_price hb (ticket b p) i
  have c := log_price hb (ticket b q) i
  rw [price_ticket hb hp] at a
  rw [price_ticket hb hq] at c
  unfold gain ticket at *
  linarith

end Market
