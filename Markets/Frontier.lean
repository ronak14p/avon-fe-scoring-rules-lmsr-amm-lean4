import Markets.LMSR
noncomputable section
open Finset Real
namespace Market
variable {I : Type} [Fintype I] {p x : I → ℝ} {b m H δ : ℝ} {K : ℕ}

def Box (H : ℝ) (x : I → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ H
def Grid (δ : ℝ) (K : ℕ) (x : I → ℝ) := ∀ i, ∃ k : ℕ, k ≤ K ∧ x i = δ * k
def Cap (m : ℝ) (p : I → ℝ) := Prob p ∧ ∀ i, m * p i ≤ 1
def base (n m b H : ℝ) := m + (n-m) * exp (-H/b)
def frontier (n m b H : ℝ) := b * (log n - log (base n m b H))
def slack (b H w d : ℝ) :=
  w * (exp (d/b) - (d/b + 1)) + (1-w) * (exp (d/b) - exp (-H/b))

omit [Fintype I] in
theorem grid_box (hd : 0 < δ) (h : Grid δ K x) : Box (δ*K) x := by
  intro i
  obtain ⟨k,hk,e⟩ := h i
  rw [e]; exact ⟨mul_nonneg hd.le (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hd.le⟩

theorem ev_box (hp : Prob p) (hx : Box H x) : ev p x ≤ H := by
  calc
    _ ≤ ∑ i, p i * H := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (hp.1 i)
    _ = H := by rw [← sum_mul,hp.2,one_mul]

theorem slack_nonneg (hb : 0 < b) (hm : 0 < m) (hp : Cap m p) (hx : Box H x) (i : I) :
    0 ≤ slack b H (m * p i) (x i - ev p x) := by
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg hm.le (hp.1.1 i)) (sub_nonneg.mpr (add_one_le_exp _))
  exact mul_nonneg (sub_nonneg.mpr (hp.2 i)) (sub_nonneg.mpr (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith [(hx i).1, ev_box hp.1 hx]) hb.le)))

theorem slack_identity (hp : Prob p) (x : I → ℝ) (m b H : ℝ) :
    ∑ i, exp ((x i - ev p x)/b) = base (Fintype.card I) m b H +
    ∑ i, slack b H (m * p i) (x i - ev p x) := by
  have z : ∑ i, p i * (x i - ev p x) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul, ev, sub_self]
  have e (i : I) : exp ((x i - ev p x)/b) =
      m * p i + (1 - m * p i) * exp (-H/b) + m / b * (p i * (x i - ev p x)) +
      slack b H (m * p i) (x i - ev p x) := by unfold slack; ring
  simp_rw [e]
  simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum, hp.2, z, sum_const,
    card_univ, nsmul_eq_mul, base]
  ring

variable [Nonempty I]

theorem profit_rep (hb : 0 < b) (p x : I → ℝ) :
    profit b p x = b * (log (Fintype.card I) - log (∑ i, exp ((x i - ev p x)/b))) := by
  have a : ∑ i, exp ((x i - ev p x)/b) = partition b x / exp (ev p x/b) := by
    simp only [sub_div, exp_sub]
    simp only [div_eq_mul_inv, ← sum_mul, partition]
  rw [a, log_div (partition_pos b x).ne' (exp_pos _).ne', log_exp]
  unfold profit; rw [cost_zero]; unfold cost
  field_simp; ring

theorem profit_bound (hb : 0 < b) (hm : 0 < m) (hn : m ≤ (Fintype.card I : ℝ))
    (hp : Cap m p) (hx : Box H x) : profit b p x ≤ frontier (Fintype.card I) m b H := by
  rw [profit_rep hb,slack_identity hp.1 x m b H]
  have h : 0 < base (Fintype.card I) m b H :=
    add_pos_of_pos_of_nonneg hm (mul_nonneg (sub_nonneg.mpr hn) (exp_pos _).le)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (log_le_log h
    (le_add_of_nonneg_right (sum_nonneg (fun i _ => slack_nonneg hb hm hp hx i)))) _) hb.le

theorem grid_bound (hb : 0 < b) (hm : 0 < m) (hn : m ≤ (Fintype.card I : ℝ))
    (hp : Cap m p) (hd : 0 < δ) (hx : Grid δ K x) :
    profit b p x ≤ frontier (Fintype.card I) m b (δ*K) :=
  profit_bound hb hm hn hp (grid_box hd hx)

variable [DecidableEq I]
def block (A : Finset I) (H : ℝ) := fun i => if i ∈ A then H else 0
def hedge (A : Finset I) := block A (1 / (A.card : ℝ))

omit [Nonempty I] in
theorem hedge_cap {A : Finset I} (ha : A.Nonempty) : Cap A.card (hedge A) := by
  have a : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  refine ⟨⟨fun i => ?_,?_⟩,fun i => ?_⟩
  · unfold hedge block; split <;> positivity
  · simp [hedge, block,a.ne']
  unfold hedge block; split <;> simp [a.ne']

omit [Nonempty I] [Fintype I] in
theorem block_grid (A : Finset I) (δ : ℝ) (K : ℕ) : Grid δ K (block A (δ*K)) := by
  intro i
  by_cases h : i ∈ A
  · exact ⟨K,le_rfl,by simp [block,h]⟩
  exact ⟨0,Nat.zero_le _,by simp [block,h]⟩

omit [Nonempty I] in
theorem hedge_ev {A : Finset I} (ha : A.Nonempty) (H : ℝ) : ev (hedge A) (block A H) = H := by
  have e (i : I) : hedge A i * block A H i = hedge A i * H := by
    by_cases h : i ∈ A <;> simp [hedge,block,h]
  unfold ev; simp_rw [e]; rw [← sum_mul,(hedge_cap ha).1.2,one_mul]

theorem tight (hb : 0 < b) {A : Finset I} (ha : A.Nonempty) (H : ℝ) :
    profit b (hedge A) (block A H) = frontier (Fintype.card I) A.card b H := by
  rw [profit_rep hb,slack_identity (hedge_cap ha).1 _ A.card b H, hedge_ev ha]
  have a : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  rw [sum_eq_zero, add_zero]
  · rfl
  intro i _
  by_cases h : i ∈ A <;> simp [slack,hedge,block,h,a.ne']

omit [DecidableEq I] in
theorem maker_bound (hb : 0 < b) (hd : 0 < δ) (hx : Grid δ K x) (i : I) :
    gain (cost b) 0 x i ≤ frontier (Fintype.card I) 1 b (δ*K) := by
  classical
  have a : Cap 1 (vertex i) := by
    refine ⟨vertex_prob i,fun j => ?_⟩; unfold vertex; split <;> norm_num
  have n : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have z := grid_bound hb zero_lt_one n a hd hx
  rw [profit_gain b a.1,vertex_ev] at z
  exact z

theorem maker_tight (hb : 0 < b) (i : I) (H : ℝ) :
    gain (cost b) 0 (block {i} H) i = frontier (Fintype.card I) 1 b H := by
  have z := tight hb (singleton_nonempty i) H
  rw [profit_gain b (hedge_cap (singleton_nonempty i)).1,
    show hedge {i} = vertex i by funext j; simp [hedge,block,vertex],vertex_ev] at z
  simpa using z

theorem frontier_strict {c : ℝ} (hb : 0 < b) (hbc : b < c) {A : Finset I} (ha : A.Nonempty)
    (hj : ∃ j, j ∉ A) (hH : 0 < H) :
    frontier (Fintype.card I) A.card b H < frontier (Fintype.card I) A.card c H := by
  rw [← tight hb ha, ← tight (hb.trans hbc) ha]
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hj
  exact liquidity hb hbc _ _ ⟨i,j,by simp [block,hi,hj,hH.ne']⟩

end Market
