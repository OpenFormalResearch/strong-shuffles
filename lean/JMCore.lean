module
public import JPBase
public import JPAlgebra
public import Mathlib.Tactic.FieldSimp

/-! Oriented adjacency and the probabilities in the recursive matching step. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Match
open Equiv Finset
variable {E I : Type} [DecidableEq E] [DecidableEq I]

def adj (P : Prog E) (x y a b : E) : ℝ :=
  P.two x y a b + P.two y x a b

def target (n : ℝ) := 2 / (n * (n - 1))
def rate (n : ℝ) := (n - 1) / (2*n - 1)

theorem rate_valid {n : ℝ} (hn : 1 < n) : 0 ≤ rate n ∧ rate n ≤ 1 := by
  have h : 0 < 2*n - 1 := by linarith
  exact ⟨div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith)⟩

theorem rate_cross {n : ℝ} (hn : 1 < n) :
    (1 - rate n) * (n⁻¹*n⁻¹) = target (2*n) := by
  have hn' : 0 < n := by linarith
  have h : 0 < 2*n - 1 := by linarith
  have hp : 1 - rate n = n / (2*n - 1) := by
    unfold rate
    rw [eq_div_iff h.ne', sub_mul, div_mul_cancel₀ _ h.ne']
    ring
  rw [hp]
  unfold target
  field_simp

theorem rate_inside {n : ℝ} (hn : 1 < n) :
    rate n * target n = 2 * target (2*n) := by
  have hn' : 0 < n := by linarith
  have h : 0 < 2*n - 1 := by linarith
  have h' : 0 < n - 1 := by linarith
  unfold rate target
  field_simp

theorem next_expect (P Q : Prog E) (f : Perm E → ℝ) :
    C6.expect (P.next Q).w (fun t => f ((P.next Q).σ t)) =
    C6.expect P.w (fun t => C6.expect Q.w (fun u => f ((P.σ t).trans (Q.σ u)))) := by
  change C6.expect (fun z : P.Ω × Q.Ω => P.w z.1 * Q.w z.2)
    (fun z => f ((P.σ z.1).trans (Q.σ z.2))) = _
  simp only [C6.expect, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem two_forward (P Q : Prog E) (x y a b : E) :
    (P.next Q).two x y a b =
      C6.expect P.w (fun t => Q.two (P.σ t x) (P.σ t y) a b) :=
  next_expect P Q (fun p => if p x = a ∧ p y = b then 1 else 0)

theorem adj_forward (P Q : Prog E) (x y a b : E) :
    adj (P.next Q) x y a b =
      C6.expect P.w (fun t => adj Q (P.σ t x) (P.σ t y) a b) := by
  simp only [adj, two_forward, C6.expect, mul_add, sum_add_distrib]

theorem two_backward (P Q : Prog E) (x y a b : E) :
    (P.next Q).two x y a b = Q.push (P.two x y) a b := by
  rw [two_forward]
  unfold Prog.two Prog.push
  rw [C6.expect_comm P.w Q.w
    (fun t u => if Q.σ u (P.σ t x) = a ∧ Q.σ u (P.σ t y) = b then 1 else 0)]
  simp only [Equiv.eq_symm_apply]

theorem adj_backward (P Q : Prog E) (x y a b : E) :
    adj (P.next Q) x y a b = Q.push (adj P x y) a b := by
  simp only [adj, two_backward, Prog.push, C6.expect, mul_add, sum_add_distrib]

theorem one_forward (P Q : Prog E) (x a : E) :
    (P.next Q).one x a = C6.expect P.w (fun t => Q.one (P.σ t x) a) :=
  next_expect P Q (fun p => if p x = a then 1 else 0)

theorem one_backward (P Q : Prog E) (x a : E) :
    (P.next Q).one x a = C6.expect Q.w (fun t => P.one x ((Q.σ t).symm a)) := by
  rw [one_forward]
  unfold Prog.one
  rw [C6.expect_comm P.w Q.w (fun t u => if Q.σ u (P.σ t x) = a then 1 else 0)]
  simp only [Equiv.eq_symm_apply]

/-- The induction invariant for the prescribed edges. -/
def Good [Fintype I] (P : Prog (Bool × I)) : Prop :=
  P.One ∧ ∀ (i : I) (a b : Bool × I), a ≠ b →
    adj P (false,i) (true,i) a b = target (2 * (Fintype.card I : ℝ))

end JJLk.Pair.Match
