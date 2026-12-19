import Markets.Core
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open Finset Filter
namespace Market
variable {I : Type} [Fintype I]

def Dual (D : (I → ℝ) → Prop) (G C : (I → ℝ) → ℝ) :=
  (∀ p, D p → Prob p) ∧
  (∀ x p, D p → ev p x - G p ≤ C x) ∧
  ∀ x, ∃ p, D p ∧ ev p x - G p = C x ∧
    ∀ q, D q → q ≠ p → ev q x - G q < C x

def vertex [DecidableEq I] (i : I) : I → ℝ := fun j => if j = i then 1 else 0

theorem vertex_prob [DecidableEq I] (i : I) : Prob (vertex i) := by
  constructor
  · intro j; unfold vertex; split <;> norm_num
  simp [vertex]

theorem vertex_ev [DecidableEq I] (i : I) (x : I → ℝ) : ev (vertex i) x = x i := by
  simp [vertex,ev]

theorem exists_dual [Nonempty I] {S : Rule I} (h : Strict S) :
    ∃ C, Dual Prob (entropy S) C := by
  classical
  let f := fun x p : I → ℝ => ev p x - entropy S p
  have mx (x : I → ℝ) : ∃ p, Prob p ∧ ∀ q, Prob q → f x q ≤ f x p := by
    have sc : UpperSemicontinuousOn (f x) (stdSimplex ℝ I) := by
      intro p hp y hy
      have c : Continuous (fun q => ev q x - ev q (S p)) := by
        unfold ev; exact (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).mul continuous_const).sub
          (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
      have a := c.continuousWithinAt.upperSemicontinuousWithinAt
        (s := stdSimplex ℝ I) (x := p) y hy
      filter_upwards [a, self_mem_nhdsWithin] with q hq hmem
      exact lt_of_le_of_lt (sub_le_sub_left (strict_proper h q p hmem hp) _) hq
    exact UpperSemicontinuousOn.exists_isMaxOn (s := stdSimplex ℝ I)
      ⟨_, vertex_prob (Classical.arbitrary I)⟩ (isCompact_stdSimplex ℝ I) sc
  choose P hp hm using mx
  refine ⟨fun x => f x (P x), fun _ a => a, hm, fun x => ⟨_,hp x,rfl,?_⟩⟩
  intro q hq ne
  have a := hm x _ (mix_prob hq (hp x) (t := 1/2) (by norm_num) (by norm_num))
  have b := entropy_strict h q (P x) (1/2) hq (hp x) (by norm_num) (by norm_num) ne
  unfold f at *
  rw [ev_mix] at a
  linarith

variable {D : (I → ℝ) → Prop} {G C : (I → ℝ) → ℝ}

theorem dual_strict (h : Dual D G C) {p q x : I → ℝ} (hp : D p) (hq : D q)
    (e : ev p x - G p = C x) (ne : q ≠ p) : ev q x - G q < C x := by
  obtain ⟨u,_,_,a⟩ := h.2.2 x
  by_cases b : p = u
  · exact a q hq (ne ∘ (·.trans b.symm))
  exact False.elim ((a p hp b).ne e)

theorem duality [Nonempty I] (S : Rule I) :
    Strict S ↔ ∃ C, Dual Prob (entropy S) C ∧ ∀ p, Prob p → C (S p) = 0 := by
  constructor
  · intro h
    obtain ⟨C,d⟩ := exists_dual h
    refine ⟨C,d,fun p hp => ?_⟩
    obtain ⟨q,hq,e,_⟩ := d.2.2 (S p)
    have a := d.2.1 (S p) p hp
    have b := strict_proper h q p hq hp
    change entropy S p - entropy S p ≤ _ at a
    linarith
  rintro ⟨C,d,z⟩ p q hp hq ne
  have a := dual_strict d hq hp (x := S q) (by rw [z q hq]; exact sub_self _) ne
  rw [z q hq] at a
  exact sub_neg.mp a

def normalized (C : (I → ℝ) → ℝ) (x : I → ℝ) := fun i => x i + (-C x)

theorem recover (d : Dual D G C) (X : Rule I)
    (h : ∀ p, D p → ev p (X p) - G p = C (X p)) {p q : I → ℝ}
    (hp : D p) (hq : D q) (ne : p ≠ q) :
    ev p (normalized C (X q)) < ev p (normalized C (X p)) := by
  unfold normalized
  rw [ev_cash (d.1 _ hp), ev_cash (d.1 _ hp)]
  linarith [h p hp, dual_strict d hq hp (h q hq) ne]

theorem cost_convex (d : Dual D G C) (x y : I → ℝ) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    C (mix t x y) ≤ t * C x + (1-t) * C y := by
  obtain ⟨p,hp,e,_⟩ := d.2.2 (mix t x y)
  have a : ev p (mix t x y) = t * ev p x + (1-t) * ev p y := by
    simp only [mix, ev, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intros; ring
  rw [← e, a]
  linarith [mul_le_mul_of_nonneg_left (d.2.1 x p hp) ht.le,
    mul_le_mul_of_nonneg_left (d.2.1 y p hp) (sub_nonneg.mpr hu.le)]

theorem cash (d : Dual D G C) (x : I → ℝ) (a : ℝ) :
    C (fun i => x i + a) = C x + a := by
  obtain ⟨p,hp,e,_⟩ := d.2.2 x
  obtain ⟨q,hq,f,_⟩ := d.2.2 (fun i => x i + a)
  have z := d.2.1 (fun i => x i + a) p hp
  rw [ev_cash (d.1 _ hp)] at z
  rw [ev_cash (d.1 _ hq)] at f
  linarith [d.2.1 x q hq]

def gain (C : (I → ℝ) → ℝ) (x y : I → ℝ) := fun i => y i - x i - (C y - C x)

omit [Fintype I] in
theorem path (C : (I → ℝ) → ℝ) (x y z : I → ℝ) (i : I) :
    gain C x y i + gain C y z i = gain C x z i := by unfold gain; ring

theorem no_arbitrage (d : Dual D G C) (x y : I → ℝ) :
    ∃ p, D p ∧ ev p (gain C x y) ≤ 0 := by
  obtain ⟨p,hp,e,_⟩ := d.2.2 x
  refine ⟨p,hp,?_⟩
  unfold gain
  simp only [sub_eq_add_neg (y _ - x _), ev_cash (d.1 _ hp), ev_sub]
  linarith [d.2.1 y p hp]

theorem no_sure_gain (d : Dual D G C) (x y : I → ℝ) : ¬∀ i, 0 < gain C x y i := by
  obtain ⟨p,hp,a⟩ := no_arbitrage d x y
  intro h
  have pos : ∃ i, 0 < p i := by
    by_contra! hn
    have a0 := sum_nonpos (s := univ) (fun i _ => hn i)
    rw [(d.1 _ hp).2] at a0; norm_num at a0
  obtain ⟨i,hi⟩ := pos
  exact a.not_gt (sum_pos' (fun j _ => mul_nonneg ((d.1 _ hp).1 j) (h j).le)
    ⟨i,mem_univ _,mul_pos hi (h i)⟩)

theorem no_free_lunch (d : Dual Full G C) (x y : I → ℝ) (h : ∀ i, 0 ≤ gain C x y i) :
    ∀ i, gain C x y i = 0 := by
  obtain ⟨p,hp,a⟩ := no_arbitrage d x y
  intro i
  by_contra ne
  exact a.not_gt (sum_pos' (fun j _ => mul_nonneg (hp.1.1 j) (h j))
    ⟨i,mem_univ _,mul_pos (hp.2 i) ((h i).lt_of_ne (Ne.symm ne))⟩)

theorem loss_bound [DecidableEq I] (d : Dual Prob G C) (x y : I → ℝ) (i : I) :
    gain C x y i ≤ G (vertex i) - x i + C x := by
  have a := d.2.1 y _ (vertex_prob i)
  rw [vertex_ev] at a; unfold gain; linarith

theorem loss_attained [DecidableEq I] {S : Rule I} (z : ∀ p, Prob p → C (S p) = 0)
    (x : I → ℝ) (i : I) : gain C x (S (vertex i)) i = entropy S (vertex i) - x i + C x := by
  unfold gain entropy
  rw [z _ (vertex_prob i), vertex_ev]; ring

theorem score_trade {S : Rule I} (z : ∀ p, Prob p → C (S p) = 0)
    {p q : I → ℝ} (hp : Prob p) (hq : Prob q) (i : I) :
    gain C (S p) (S q) i = S q i - S p i := by simp [gain,z p hp,z q hq]

theorem cost_unique {C' : (I → ℝ) → ℝ} (d : Dual D G C) (e : Dual D G C') : C = C' := by
  funext x
  obtain ⟨p,hp,a,_⟩ := d.2.2 x
  obtain ⟨q,hq,f,_⟩ := e.2.2 x
  linarith [d.2.1 x q hq,e.2.1 x p hp]

theorem reverse_dual (d : Dual D G C) {p x : I → ℝ} (hp : D p)
    (hx : ev p x - G p = C x) : IsGreatest (Set.range (fun y => ev p y - C y)) (G p) := by
  refine ⟨⟨x,?_⟩,?_⟩
  · change ev p x - C x = _; linarith
  rintro _ ⟨y,rfl⟩
  change ev p y - C y ≤ _
  linarith [d.2.1 y p hp]

end Market
