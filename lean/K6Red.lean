module
public import K6Blocks
public import K0Mixed
public import Mathlib.Data.Finset.Sum
/-! The left and right red sets, with the deterministic balance invariant. -/
@[expose] public section
noncomputable section
namespace JJLk.C6
open Finset Equiv
variable {E Γ : Type} [Fintype E] [DecidableEq E]

def redSplit (w : Γ → ℝ) (σ : Γ → Perm (E ⊕ E)) : C0.Split E Γ where
  w := w
  left t := ((leftSet E E).image (σ t)).toLeft
  right t := ((leftSet E E).image (σ t)).toRight
  balance t := by
    rw [card_toLeft_add_card_toRight,card_image_of_injective _ (σ t).injective,
      leftSet,card_image_of_injective _ Sum.inl_injective,card_univ]

end JJLk.C6
