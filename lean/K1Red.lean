module
public import K1Symmetry
public import K1Sequence
public import K6Red

/-! The image of the initially red half, in the sum coordinates of the recursion. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset Equiv
variable {I : Type}

def tag (I : Type) : ((Bool × I) ⊕ (Bool × I)) ≃ Site I where
  toFun := Sum.elim (Prod.mk false) (Prod.mk true)
  invFun x := if x.1 then Sum.inr x.2 else Sum.inl x.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨b,v⟩; cases b <;> rfl

def sigma (z : Arena I) : Perm ((Bool × I) ⊕ (Bool × I)) :=
  (tag I).trans ((shuffle z).trans (tag I).symm)

theorem sigma_pull (z : Arena I) (x : (Bool × I) ⊕ (Bool × I)) :
    tag I ((sigma z).symm x) = (shuffle z).symm (tag I x) := by
  simp [sigma]

variable [Fintype I] [DecidableEq I]

theorem red_input (x : (Bool × I) ⊕ (Bool × I)) :
    x ∈ C6.leftSet (Bool × I) (Bool × I) ↔ (tag I x).1 = false := by
  cases x <;> simp [C6.leftSet,tag]

theorem red_image (z : Arena I) (x : (Bool × I) ⊕ (Bool × I)) :
    x ∈ (C6.leftSet (Bool × I) (Bool × I)).image (sigma z) ↔
      ((shuffle z).symm (tag I x)).1 = false := by
  rw [← sigma_pull, ← red_input]
  exact C6.image_mem _ _ _

omit [DecidableEq I] in
theorem red_at (z : Arena I) (r d : Bool) (i : I) :
    ((shuffle z).symm (r,d,i)).1 = false ↔ (d,i) ∈ rowSet r z := by
  rw [mem_rowSet,← colour]
  cases ((shuffle z).symm (r,d,i)).1 <;> decide

theorem red_left (b : I → ℝ) :
    (C6.redSplit (joint b) sigma).left = rowSet false := by
  funext z
  ext x
  rcases x with ⟨d,i⟩
  change (d,i) ∈ ((C6.leftSet (Bool × I) (Bool × I)).image (sigma z)).toLeft ↔ _
  rw [mem_toLeft,red_image]
  exact red_at z false d i

theorem red_right (b : I → ℝ) :
    (C6.redSplit (joint b) sigma).right = rowSet true := by
  funext z
  ext x
  rcases x with ⟨d,i⟩
  change (d,i) ∈ ((C6.leftSet (Bool × I) (Bool × I)).image (sigma z)).toRight ↔ _
  rw [mem_toRight,red_image]
  exact red_at z true d i

end JJLk.C1
