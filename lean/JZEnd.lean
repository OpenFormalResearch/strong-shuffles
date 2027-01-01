module
public import JZGrid
public import JLTheta

/-! Both formulations are unconditional. Gate locations and biases are
chosen before the two injections are specified. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Asymptotics Filter Finset Equiv
open scoped Classical

theorem pair_cost (n : ℕ) (hn : 1 ≤ n) :
    C0.U 2 n ≤ 6498*n*n.log2 :=
  pair_cost_of_grid pair_grid n hn

theorem question_four_three :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (G : Type) (_ : Fintype G) (order : List G) (a b : G → Fin n) (p : G → ℝ),
        order.Nodup ∧ (∀ i, i ∈ order) ∧ order.length ≤ D*n*n.log2 ∧
        (∀ i, a i ≠ b i) ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
        ∀ x y : Fin 2 ↪ Fin n,
          (∑ z : G → Bool, (∏ g, C6.coin (p g) (z g)) *
            (if (fun i => order.foldl (fun s g => C6.gate (a g) (b g) (z g) s) (x i)) = y
              then (1:ℝ) else 0)) = ((n.descFactorial 2 : ℕ) : ℝ)⁻¹ :=
  question_four_three_of_grid pair_grid

theorem question_four_three_theta :
    (fun n : ℕ => (C0.U 2 n : ℝ)) =Θ[atTop] (fun n => (n : ℝ) * Real.log n) :=
  pair_theta_of_grid pair_grid

end JJLk.Pair
