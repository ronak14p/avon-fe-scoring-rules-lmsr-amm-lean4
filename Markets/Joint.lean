import Markets.Frontier
import Mathlib.Analysis.Convex.Jensen

noncomputable section
open Finset Real
namespace Market
variable {I : Type} [Fintype I] {p x : I → ℝ} {b m H δ θ : ℝ} {K : ℕ}

def joint (θ b : ℝ) (p x : I → ℝ) (i : I) :=
  (1-θ) * gain (cost b) 0 x i + θ * profit b p x
def denom (n m b H d : ℝ) := 1 + (n-m)*exp (-H/b) + (m-1)*exp (-d/b)
def candidate (n m b H θ d : ℝ) :=
  b * (log n - log (denom n m b H d)) - θ * ((m-1)/m) * d
def relative (b : ℝ) (x : I → ℝ) (i : I) := ∑ j, exp (-(x i - x j)/b)

theorem joint_rep [Nonempty I] (hb : 0 < b) (θ : ℝ) (p x : I → ℝ) (i : I) :
    joint θ b p x i = b * (log (Fintype.card I) - log (relative b x i)) -
    θ * (x i - ev p x) := by
  classical
  have a := profit_rep hb (vertex i) x
  rw [vertex_ev,profit_gain b (vertex_prob i),vertex_ev] at a
  simp only [joint, relative, neg_sub, ← a]
  simp only [gain, profit, Pi.zero_apply]; ring

omit [Fintype I] in
theorem average_log {s : Finset I} {w z : I → ℝ} {Z : ℝ}
    (hw : ∀ j ∈ s, 0 ≤ w j) (hs : ∑ j ∈ s, w j = 1) (hz : ∀ j ∈ s, 0 < z j)
    (hZ : ∑ j ∈ s, w j * z j ≤ Z) : ∑ j ∈ s, w j * log (z j) ≤ log Z := by
  have a := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := z) hw hs hz
  simp only [smul_eq_mul] at a
  have pos : 0 < ∑ j ∈ s, w j * z j := by
    by_contra! h
    have eq := (sum_eq_zero_iff_of_nonneg (s := s) (f := fun j => w j * z j)
      (fun j hj => mul_nonneg (hw j hj) (hz j hj).le)).mp
      (le_antisymm h (sum_nonneg fun j hj => mul_nonneg (hw j hj) (hz j hj).le))
    have a0 := sum_eq_zero (s := s) (f := w) fun j hj =>
      (mul_eq_zero.mp (eq j hj)).resolve_right (hz j hj).ne'
    linarith
  exact a.trans (log_le_log pos hZ)

variable [DecidableEq I]

theorem conditional_weights (hm : 1 < m) (hp : Cap m p) (i : I) :
    ∃ w : I → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j ∈ univ.erase i, w j = 1) ∧
      ∀ j, (m-1) * w j ≤ m * p j := by
  have t : 0 < 1 - p i := by
    apply pos_of_mul_pos_right _ (by linarith : 0 ≤ m)
    linarith [hp.2 i]
  refine ⟨fun j => p j / (1-p i),fun j => div_nonneg (hp.1.1 j) t.le,?_,?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_erase_eq_sub (mem_univ i), hp.1.2, mul_inv_cancel₀ t.ne']
  intro j
  rw [← mul_div_assoc,div_le_iff₀ t]
  linarith [mul_le_mul_of_nonneg_right (hp.2 i) (hp.1.1 j)]

theorem denominator_bound (hb : 0 < b) (hp : Cap m p) (hx : Box H x)
    (i : I) {w : I → ℝ} (hs : ∑ j ∈ univ.erase i, w j = 1)
    (hw : ∀ j, (m-1) * w j ≤ m * p j) :
    ∑ j ∈ univ.erase i, w j * denom (Fintype.card I) m b H (x i - x j) ≤ relative b x i := by
  let y := fun j => exp (-(x i - x j)/b)
  let E := exp (-H/b)
  have one (j : I) : w j * ((m-1)*y j) + (1 - (m-1)*w j) * E ≤ y j := by
    have a : E ≤ y j := exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith [(hx i).2,(hx j).1]) hb.le)
    linarith [mul_nonneg (sub_nonneg.mpr ((hw j).trans (hp.2 j))) (sub_nonneg.mpr a)]
  have s := sum_le_sum (s := univ.erase i) (fun j _ => one j)
  have c : ((univ.erase i).card : ℝ) = Fintype.card I - (1:ℝ) := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),
      Nat.cast_one]
  have e : relative b x i = (∑ j ∈ univ.erase i, y j) + 1 := by
    have a := sum_erase_add univ y (mem_univ i)
    rw [show y i = 1 by simp [y]] at a; exact a.symm
  simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum,hs,sum_const,nsmul_eq_mul,c] at s
  change ∑ j ∈ univ.erase i, w j * (1 + (Fintype.card I - m) * E + (m-1) * y j) ≤ _
  simp only [mul_add, sum_add_distrib, ← sum_mul, hs,e]
  linarith

theorem gap_bound (hm : 1 < m) (hp : Cap m p) {i : I} (hi : ∀ j, x j ≤ x i)
    {w : I → ℝ} (hw : ∀ j, (m-1) * w j ≤ m * p j) :
    (m-1)/m * ∑ j ∈ univ.erase i, w j * (x i - x j) ≤ x i - ev p x := by
  have h := sum_le_sum (s := univ.erase i) (fun j _ =>
    mul_le_mul_of_nonneg_right (hw j) (sub_nonneg.mpr (hi j)))
  simp only [mul_assoc, ← mul_sum] at h
  have a : ∑ j ∈ univ.erase i, p j * (x i - x j) = x i - ev p x := by
    rw [sum_erase_eq_sub (mem_univ i)]
    simp [mul_sub,sum_sub_distrib,← sum_mul,hp.1.2,ev]
  rw [a] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < m),mul_comm (x i - _)]
  exact h

omit [DecidableEq I] [Fintype I] in
theorem grid_gap (hd : 0 < δ) (hx : Grid δ K x) {i j : I} (h : x j ≤ x i) :
    ∃ k : ℕ, k ≤ K ∧ x i - x j = δ*k := by
  obtain ⟨u,hu,eu⟩ := hx i
  obtain ⟨v,_,ev⟩ := hx j
  rw [eu,ev] at h
  have a : v ≤ u := Nat.cast_le.mp (le_of_mul_le_mul_left h hd)
  exact ⟨u-v,(Nat.sub_le _ _).trans hu,by rw [Nat.cast_sub a,eu,ev,mul_sub]⟩

theorem joint_upper [Nonempty I] (hb : 0 < b) (hm : 1 < m) (hn : m ≤ (Fintype.card I : ℝ))
    (hp : Cap m p) (hd : 0 < δ) (hx : Grid δ K x) (ht : 0 ≤ θ)
    {i : I} (hi : ∀ j, x j ≤ x i) {U : ℝ}
    (hu : ∀ k : ℕ, k ≤ K → candidate (Fintype.card I) m b (δ*K) θ (δ*k) ≤ U) :
    joint θ b p x i ≤ U := by
  obtain ⟨w,hw,hs,hw'⟩ := conditional_weights hm hp i
  let z := fun j => denom (Fintype.card I) m b (δ*K) (x i-x j)
  have hz (j : I) : 0 < z j := by
    unfold z denom
    have a := sub_nonneg.mpr hn
    have c := sub_pos.mpr hm
    positivity
  have l := average_log (fun j _ => hw j) hs (fun j _ => hz j)
    (denominator_bound hb hp (grid_box hd hx) i hs hw')
  have g := gap_bound hm hp hi hw'
  have e (j : I) : w j * candidate (Fintype.card I) m b (δ*K) θ (x i - x j) =
      w j * (b * log (Fintype.card I)) - b * (w j * log (z j)) -
      θ * ((m-1)/m) * (w j * (x i - x j)) := by unfold candidate z; ring
  have a : ∑ j ∈ univ.erase i, w j * candidate (Fintype.card I) m b (δ*K) θ (x i-x j)
      ≤ ∑ j ∈ univ.erase i, w j * U := by
    apply sum_le_sum; intro j _
    obtain ⟨k,hk,ek⟩ := grid_gap hd hx (hi j)
    rw [ek]; exact mul_le_mul_of_nonneg_left (hu k hk) (hw j)
  simp_rw [e] at a
  simp only [sum_sub_distrib,← sum_mul,← mul_sum,hs] at a
  rw [joint_rep hb]
  linarith [mul_le_mul_of_nonneg_left l hb.le,mul_le_mul_of_nonneg_left g ht]

def tier (A : Finset I) (i : I) (H d : ℝ) :=
  fun j => if j = i then H else if j ∈ A then H-d else 0

omit [Fintype I] in
theorem tier_grid (A : Finset I) (i : I) (δ : ℝ) {k : ℕ} (hk : k ≤ K) :
    Grid δ K (tier A i (δ*K) (δ*k)) := by
  intro j
  unfold tier; split
  · exact ⟨K,le_rfl,rfl⟩
  split
  · exact ⟨K-k,Nat.sub_le _ _,by rw [Nat.cast_sub hk,mul_sub]⟩
  exact ⟨0,Nat.zero_le _,by simp⟩

omit [Fintype I] in
theorem tier_peak (A : Finset I) (i : I) {d : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ d) (j : I) :
    tier A i H d j ≤ tier A i H d i := by
  simp only [tier, if_true]
  split
  · exact le_rfl
  split <;> linarith

theorem tier_relative {A : Finset I} {i : I} (hi : i ∈ A) (H d b : ℝ) :
    relative b (tier A i H d) i = denom (Fintype.card I) A.card b H d := by
  have e (j : I) : exp (-(tier A i H d i - tier A i H d j)/b) =
      exp (-H/b) + (if j ∈ A then exp (-d/b) - exp (-H/b) else 0) +
      (if j = i then 1 - exp (-d/b) else 0) := by
    by_cases a : j = i
    · subst j; simp [tier,hi]
    by_cases c : j ∈ A <;> simp [tier,a,c]
  unfold relative
  simp_rw [e]
  simp [sum_add_distrib,denom]
  ring

theorem tier_gap {A : Finset I} {i : I} (hi : i ∈ A) (H d : ℝ) :
    tier A i H d i - ev (hedge A) (tier A i H d) = ((A.card:ℝ)-1)/A.card * d := by
  have a : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
  have e (j : I) : hedge A j * tier A i H d j =
      hedge A j * (H-d) + (if j = i then d / A.card else 0) := by
    by_cases h : j = i
    · subst j; simp [hedge,block,tier,hi]; ring
    by_cases c : j ∈ A <;> simp [tier,h,c,hedge,block]
  unfold ev; simp_rw [e]
  rw [sum_add_distrib,← sum_mul,(hedge_cap (show A.Nonempty from ⟨i,hi⟩)).1.2]
  simp [tier]; field_simp; ring

theorem joint_tight [Nonempty I] (hb : 0 < b) {A : Finset I} {i : I} (hi : i ∈ A)
    (H d θ : ℝ) : joint θ b (hedge A) (tier A i H d) i =
      candidate (Fintype.card I) A.card b H θ d := by
  rw [joint_rep hb,tier_gap hi,tier_relative hi]; unfold candidate; ring

theorem joint_max [Nonempty I] (hb : 0 < b) {A : Finset I} {i : I} (hi : i ∈ A)
    (hm : 1 < (A.card : ℝ)) (hd : 0 < δ) (K : ℕ) (ht : 0 ≤ θ) :
    ∃ k : ℕ, k ≤ K ∧ IsGreatest
      {u | ∃ p x : I → ℝ, Cap A.card p ∧ Grid δ K x ∧ (∀ j, x j ≤ x i) ∧ u = joint θ b p x i}
      (candidate (Fintype.card I) A.card b (δ*K) θ (δ*k)) := by
  obtain ⟨k,hk,e⟩ := exists_max_image (range (K+1))
    (fun k => candidate (Fintype.card I) A.card b (δ*K) θ (δ*k)) (nonempty_range_iff.mpr (by omega))
  have a : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
  refine ⟨k,a,⟨_,_,hedge_cap ⟨i,hi⟩,tier_grid A i δ a,
    tier_peak A i (by positivity) (by positivity),(joint_tight hb hi _ _ _).symm⟩,?_⟩
  rintro _ ⟨p,x,hp,hx,hj,rfl⟩
  have hn : (A.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ A
  exact joint_upper hb hm hn hp hd hx ht hj (fun j h => e j (mem_range.mpr (Nat.lt_succ_of_le h)))

omit [DecidableEq I] [Fintype I] in
theorem crossover {n d e : ℝ} (hm : 1 < m) (h : d < e) :
    candidate n m b H θ d ≤ candidate n m b H θ e ↔
    θ ≤ b * (log (denom n m b H d) - log (denom n m b H e)) / (((m-1)/m)*(e-d)) := by
  have a : 0 < m := by linarith
  rw [le_div_iff₀ (mul_pos (div_pos (sub_pos.mpr hm) a) (sub_pos.mpr h))]
  unfold candidate; constructor <;> intro hl <;> linarith

theorem candidate_liquidity [Nonempty I] {c : ℝ} (hb : 0 < b) (hbc : b < c)
    {A : Finset I} {i j : I} (hi : i ∈ A) (hj : j ∉ A) (hH : 0 < H) (d θ : ℝ) :
    candidate (Fintype.card I) A.card b H θ d <
      candidate (Fintype.card I) A.card c H θ d := by
  rw [← joint_tight hb hi, ← joint_tight (hb.trans hbc) hi]
  have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
  have a := liquidity hb hbc (hedge A) (tier A i H d) ⟨i,j,by simp [tier,ne,hj,hH.ne']⟩
  unfold joint profit gain at *
  simp only [Pi.zero_apply] at *
  linarith

omit [DecidableEq I] in
theorem positive_mix {q : I → ℝ} (hp : Cap m p) (hq : Cap m q) (hf : Full q)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    Cap m (mix t q p) ∧ Full (mix t q p) := by
  have h := mix_prob hq.1 hp.1 ht hu
  refine ⟨⟨h,fun j => ?_⟩,h,fun j => add_pos_of_pos_of_nonneg (mul_pos ht (hf.2 j))
    (mul_nonneg (sub_nonneg.mpr hu.le) (hp.1.1 j))⟩
  unfold mix
  linarith [mul_le_mul_of_nonneg_left (hq.2 j) ht.le,
    mul_le_mul_of_nonneg_left (hp.2 j) (sub_nonneg.mpr hu.le)]

omit [DecidableEq I] in
theorem positive_sup {i : I} {V : ℝ} {q : I → ℝ} (hq : Cap m q) (hf : Full q)
    (h : IsGreatest {u | ∃ p x : I → ℝ, Cap m p ∧ Grid δ K x ∧
      (∀ j, x j ≤ x i) ∧ u = joint θ b p x i} V) :
    IsLUB {u | ∃ p x : I → ℝ, Cap m p ∧ Full p ∧ Grid δ K x ∧
      (∀ j, x j ≤ x i) ∧ u = joint θ b p x i} V := by
  constructor
  · rintro _ ⟨p,x,hp,_,hx,hi,e⟩; exact h.2 ⟨p,x,hp,hx,hi,e⟩
  intro u hu
  obtain ⟨p,x,hp,hx,hi,e⟩ := h.1
  by_contra! a
  let W := joint θ b q x i
  have w : W ≤ u := hu ⟨q,x,hq,hf,hx,hi,rfl⟩
  let t := (V-u)/(V-W+1)
  have pos : 0 < V-W+1 := by linarith
  have ht : 0 < t := div_pos (sub_pos.mpr a) pos
  have small : t < 1 := (div_lt_one pos).mpr (by linarith)
  obtain ⟨hc,hd⟩ := positive_mix hp hq hf ht small
  have z : joint θ b (mix t q p) x i ≤ u := hu ⟨_,x,hc,hd,hx,hi,rfl⟩
  have l : joint θ b (mix t q p) x i = t * W + (1-t) * V := by
    rw [e]; unfold W joint profit; rw [ev_mix]; ring
  have f : t * (V-W+1) = V-u := div_mul_cancel₀ _ pos.ne'
  linarith

theorem joint_liquidity [Nonempty I] {c : ℝ} (hb : 0 < b) (hbc : b < c)
    {A : Finset I} {i j : I} (hi : i ∈ A) (hj : j ∉ A) (hm : 1 < (A.card : ℝ))
    (hd : 0 < δ) (hK : 0 < K) (ht : 0 ≤ θ) {U V : ℝ}
    (hu : IsGreatest {u | ∃ p x : I → ℝ, Cap A.card p ∧ Grid δ K x ∧
      (∀ l, x l ≤ x i) ∧ u = joint θ b p x i} U)
    (hv : IsGreatest {u | ∃ p x : I → ℝ, Cap A.card p ∧ Grid δ K x ∧
      (∀ l, x l ≤ x i) ∧ u = joint θ c p x i} V) : U < V := by
  obtain ⟨k,hk,a⟩ := joint_max hb hi hm hd K ht
  have hH : 0 < δ * K := by positivity
  rw [hu.unique a]
  apply lt_of_lt_of_le (candidate_liquidity hb hbc hi hj hH (δ*k) θ)
  exact hv.2 ⟨_,_,hedge_cap ⟨i,hi⟩,tier_grid A i δ hk,tier_peak A i hH.le
    (by positivity),(joint_tight (hb.trans hbc) hi _ _ _).symm⟩

end Market
