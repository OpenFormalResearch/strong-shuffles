module
public import JPAlgebra

/-! The two-point law is determined by its value off the diagonal.
Only distinct pairs are used in the last transport. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Finset Equiv

variable {E : Type} [DecidableEq E]

theorem Prog.total_two [Fintype E] (P : Prog E) (x y : E) :
    ∑ a, ∑ b, P.two x y a b = 1 := by
  unfold Prog.two C6.expect
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  simp [ite_and, mul_ite, P.net.norm]

theorem Prog.uniform_of_constant [Fintype E] (P : Prog E)
    (h : ∀ x y : E, x ≠ y → ∃ r : ℝ, ∀ a b, a ≠ b → P.two x y a b = r) :
    P.Two := by
  intro x y a b hxy hab
  obtain ⟨r, hr⟩ := h x y hxy
  have hf (u v : E) : P.two x y u v = r - (if u = v then r else 0) := by
    by_cases huv : u = v
    · subst v
      have hn (i : P.Ω) : ¬(P.σ i x = u ∧ P.σ i y = u) :=
        fun h' => hxy ((P.σ i).injective (h'.1.trans h'.2.symm))
      simp [Prog.two, C6.expect, hn]
    · rw [hr u v huv, ite_eq_right huv, sub_zero]
  have ht := P.total_two x y
  simp only [hf, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true] at ht
  rw [hr a b hab]
  apply eq_inv_of_mul_eq_one_right
  conv_rhs => rw [← ht]
  ring

theorem Prog.eliminate [Fintype E] (P Q : Prog E) (f : E → E → ℝ) (z : ℝ)
    (hp : ∀ x y, x ≠ y → ∃ c d : ℝ, ∀ u v, u ≠ v → P.two x y u v = c + d * f u v)
    (hq : ∀ u v, u ≠ v → Q.push f u v = z) :
    (P.next Q).Two := by
  apply Prog.uniform_of_constant
  intro x y hxy
  obtain ⟨c,d,h⟩ := hp x y hxy
  refine ⟨c + d * z, ?_⟩
  intro a b hab
  rw [Prog.next_two_push, ← hq a b hab]
  have hh (i : Q.Ω) := h _ _ ((Q.σ i).symm.injective.ne hab)
  simp only [Prog.push, C6.expect, hh, mul_add, sum_add_distrib]
  rw [← sum_mul, Q.net.norm, one_mul, mul_sum]
  exact congrArg (c + ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)

end JJLk.Pair
