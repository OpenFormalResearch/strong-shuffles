module
public import JMSides
public import JASwaps

/-! The physical recursion, including the exact number of gates. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Match
open Equiv Finset
variable (I : Type) [Fintype I] [DecidableEq I]

theorem vertical_exists : ∃ V : Prog (Bool × I), Vertical V :=
  exists_swaps (fun i : I => (false,i)) (fun i : I => (true,i))
    (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h)
    (by simp) (1/2) (by norm_num) (by norm_num)

theorem diagonal_exists (hn : 1 < (Fintype.card (Bool × I) : ℝ)) :
    ∃ D : Prog (Bool × Bool × I), Diagonal (rate (Fintype.card (Bool × I) : ℝ)) D :=
  exists_swaps (fun i : I => (false,true,i)) (fun i : I => (true,false,i))
    (fun _ _ h => congrArg (fun x => x.2.2) h) (fun _ _ h => congrArg (fun x => x.2.2) h)
    (by simp) _ (rate_valid hn).1 (rate_valid hn).2

theorem witness (P : Prog (Bool × I)) (hP : Good P)
    (hn : 1 < (Fintype.card (Bool × I) : ℝ)) :
    ∃ Q : Prog (Bool × Bool × I), Q.cost = 2 * P.cost + 3 * Fintype.card I ∧ Good Q := by
  obtain ⟨D,hD⟩ := diagonal_exists I hn
  obtain ⟨V,hV⟩ := vertical_exists (Bool × I)
  refine ⟨(D.next (sides P)).next V, ?_, step hP hD hV hn⟩
  have cost {E : Type} [DecidableEq E] (U W : Prog E) :
      (U.next W).cost = U.cost + W.cost := U.net.cost_serial W.net _ (by intros; rfl)
  rw [cost, cost, hD.cost, hV.cost, sides, rows_cost]
  simp [Fintype.card_prod]
  omega

end JJLk.Pair.Match
