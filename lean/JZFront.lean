module
public import JGPrepare
public import JCColumns
public import JDProg

/-! The first four layers with one copy of the recursive cost per row.
The leftover columns need only two-point uniformity. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Finset Equiv C0

theorem prepare_bound (M N G : Type) [Fintype M] [Fintype N] [Fintype G]
    [DecidableEq M] [DecidableEq N] (hm : 2 ≤ Fintype.card M) (hn : 2 ≤ Fintype.card N)
    (hg : Fintype.card G = Fintype.card M * (Fintype.card M - 1))
    (π : G → Perm M) (hπ : Sharp π) :
    ∃ P : Prog (N × M),
      P.cost ≤ Fintype.card M * U 2 (Fintype.card N) +
        (Fintype.card N * (U 1 (Fintype.card M) + Fintype.card M) +
          Fintype.card M ^ 2 * U 2 (Fintype.card M)) +
        Fintype.card M * U 1 (Fintype.card N) + Fintype.card N * U 1 (Fintype.card M) ∧
      ∀ x y, x ≠ y → ∃ c d : ℝ, ∀ u v : N × M, u ≠ v →
        P.two x y u v = c + d * (if u.1 = v.1 then 1 else 0) := by
  obtain ⟨R, hR, hR2, hR1⟩ := prog_two N hn
  obtain ⟨S, hS, hS1⟩ := prog_one N (by omega)
  obtain ⟨T, hT, hT1⟩ := prog_one M (by omega)
  obtain ⟨V, hV, hV2, hV1⟩ := prog_two M hm
  obtain ⟨col, hc, h1, havg⟩ := exists_columns (N := N) hm hg π hπ T V hT1 ⟨hV2, hV1⟩
  obtain ⟨P, hp, h⟩ := prepare_pairs R col S T hR2 hR1 h1 havg hS1 hT1
  refine ⟨P, hp.trans ?_, h⟩
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ hT)
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ hS)
  apply Nat.add_le_add (Nat.mul_le_mul_left _ hR) (hc.trans _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right hT _))
    (Nat.mul_le_mul_left _ hV)

end JJLk.Pair
