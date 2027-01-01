module
public import K4Hyper
public import K7Row

/-! Exact agreement of the right-hand red count for the physical
paired Bernoulli experiment and a uniform random permutation. -/

@[expose] public section
noncomputable section
namespace JJLk.C4
open Finset Equiv

theorem coupled_right_law (I : Type) [Fintype I] [DecidableEq I] :
    ∃ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
      ∀ j, (∑ z, if j = (C1.rowSet true z).card then C1.joint p z else 0) =
        ∑ π, if j =
          ((C6.redSplit (C6.mass ((Bool × I) ⊕ (Bool × I))) id).right π).card
            then C6.mass ((Bool × I) ⊕ (Bool × I)) π else 0 := by
  obtain ⟨p,hp,hl⟩ := C7.row_law I
  refine ⟨p,hp,fun j => ?_⟩
  exact (hl j).trans (red_right_law (Bool × I) j).symm

theorem coupled_right (I : Type) [Fintype I] [DecidableEq I] :
    ∃ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
      ∀ f : ℕ → ℝ, (∑ z, C1.joint p z * f (C1.rowSet true z).card) =
        ∑ π, C6.mass ((Bool × I) ⊕ (Bool × I)) π *
          f ((C6.redSplit (C6.mass ((Bool × I) ⊕ (Bool × I))) id).right π).card := by
  obtain ⟨p,hp,hl⟩ := coupled_right_law I
  refine ⟨p,hp,fun f => ?_⟩
  rw [C7.expect_fibre (C1.joint p) (fun z => (C1.rowSet true z).card)
    (fun z => card_le_univ (C1.rowSet true z))]
  rw [C7.expect_fibre (C6.mass ((Bool × I) ⊕ (Bool × I)))
    (fun π => ((C6.redSplit (C6.mass ((Bool × I) ⊕ (Bool × I))) id).right π).card)
    (fun π => card_le_univ ((C6.redSplit
      (C6.mass ((Bool × I) ⊕ (Bool × I))) id).right π))]
  exact sum_congr rfl fun j _ => congrArg (· * f j) (hl j)

end JJLk.C4
