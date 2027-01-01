module
public import K7Test
public import K1Finsets

/-! Physical red count, for a paired experiment indexed by any finite type. -/
@[expose] public section
noncomputable section
namespace JJLk.C7
open Finset

universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem row_law :
    ∃ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
      ∀ j, (∑ z, if j = (C1.rowSet true z).card then C1.joint p z else 0) =
        hyper (Fintype.card (Bool × I)) (Fintype.card (Bool × I)) j := by
  let n := Fintype.card I
  obtain ⟨t,ht,hs⟩ := split_pairs _ n (kernel_card (le_refl (2*n))) (symmetric_roots _)
  obtain ⟨r,hr⟩ := enum_values _ ht
  let e := Fintype.equivFin I
  let p := fun i => r (e i)
  have hp : values p = values r := by
    rw [values_sum, values_sum]
    exact Equiv.sum_comp e (fun j => ({r j} : Multiset ℝ))
  have hv : values (C1.paired p) = (kernel (2*n) (2*n)).roots := by
    rw [paired_values, hp, hr, hs]
  obtain ⟨hb,hl⟩ := exact_of_values (le_refl (2*n)) hv
  refine ⟨p,fun i => hb (i,false),fun j => ?_⟩
  rw [C1.rowSet_law, Fintype.card_prod, Fintype.card_bool]
  exact hl j

theorem row_expect :
    ∃ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧
      ∀ f : ℕ → ℝ, (∑ z, C1.joint p z * f (C1.rowSet true z).card) =
        ∑ j ∈ range (Fintype.card (Bool × I)+1),
          hyper (Fintype.card (Bool × I)) (Fintype.card (Bool × I)) j * f j := by
  obtain ⟨p,hp,hl⟩ := row_law I
  refine ⟨p,hp,fun f => ?_⟩
  rw [expect_fibre (C1.joint p) (fun z => (C1.rowSet true z).card)
    (fun z => card_le_univ (C1.rowSet true z))]
  exact sum_congr rfl (fun j _ => congrArg (· * f j) (hl j))

end JJLk.C7
