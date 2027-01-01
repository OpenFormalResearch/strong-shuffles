module
public import JGColumns
public import JGRows

/-! Four-layer preparation of an ordered pair, ending on the transposed grid. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset Prepare

/-- A distinct ordered pair is sent to a law in the span of the constant
    and the same-row indicator. Only the sum of the two-site kernels
    of the middle columns is prescribed. -/
theorem prepare_pairs {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (row2 : Prog N) (col : N → Prog M) (row1 : Prog N) (col1 : Prog M)
    (h2 : row2.Two) (h21 : row2.One) (hc : ∀ i, (col i).One)
    (havg : ∀ x y a b, x ≠ y → a ≠ b →
      ∑ i, (col i).two x y a b =
        (Fintype.card N : ℝ) * ((Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 1))⁻¹)
    (hr : row1.One) (hk : col1.One) :
    ∃ P : Prog (N × M),
      P.cost ≤ Fintype.card M * row2.cost + (∑ i, (col i).cost) +
        Fintype.card M * row1.cost + Fintype.card N * col1.cost ∧
      ∀ x y, x ≠ y → ∃ c d : ℝ, ∀ u v : N × M, u ≠ v →
        P.two x y u v = c + d * (if u.1 = v.1 then 1 else 0) := by
  let S := turn (fun _ : M => row2) col
  let T := turn (fun _ : M => row1) (fun _ : N => col1)
  refine ⟨S.next T, ?_, ?_⟩
  · exact le_of_eq (by simp [S, T, turn, Prog.next_cost, Prog.cast_cost, rows_cost, Nat.add_assoc])
  intro x y hxy
  obtain ⟨A, B, hA, hB⟩ := columns row2 col h2 h21 hc havg x y hxy
  obtain ⟨D, hG⟩ := horizontal row1 hr (S.two x y) A B hA hB
  obtain ⟨c, d, hcd⟩ := vertical col1 hk _ A D hG
  refine ⟨c, d, ?_⟩
  intro u v huv
  unfold T
  rw [Prog.next_two_push, turn, Prog.next_push]
  exact hcd u v huv

end JJLk.Pair
