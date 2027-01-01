module
public import K1Finsets

/-! A single measure-preserving involution exchanges the two full output rows.
Its first two bits are complemented and interchanged. Their respective biases
are therefore unchanged, even when the biases differ across indices. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset
universe u
variable {I : Type u}

def mirror (z : Arena I) : Arena I :=
  (fun i => (!(z.1 i).2.1,!(z.1 i).1,!(z.2 i)), fun i => !(z.1 i).2.2)

theorem mirror_twice (z : Arena I) : mirror (mirror z) = z := by
  simp [mirror]

def mirrorPerm (I : Type u) : Equiv.Perm (Arena I) :=
  ⟨mirror,mirror,mirror_twice,mirror_twice⟩

theorem mirror_red (r d : Bool) (z : Arena I) (i : I) :
    reds r d (mirror z) i = reds (!r) d z i := by
  cases r <;> cases d <;> cases ha : (z.1 i).2.2 <;> cases hb : z.2 i <;>
    simp [reds,child,red,view,reflect,mirror,ha,hb]

theorem mirror_mass (p : ℝ) (a b c d : Bool) :
    mass p (!b,!a,!d) = mass p (a,b,c) := by
  cases a <;> cases b <;> simp [mass,bern,mul_comm]

variable [Fintype I]

theorem mirror_joint (p : I → ℝ) (z : Arena I) : joint p (mirror z) = joint p z := by
  unfold joint W
  congr 1
  exact prod_congr rfl (fun i _ => mirror_mass (p i) _ _ _ _)

theorem mirror_set (r : Bool) (z : Arena I) : rowSet r (mirror z) = rowSet (!r) z := by
  ext x
  rcases x with ⟨d,i⟩
  rw [mem_rowSet,mem_rowSet,mirror_red]

variable [DecidableEq I]

theorem row_exchange (p : I → ℝ) (f : Finset (Bool × I) → Finset (Bool × I) → ℝ) :
    (∑ z, joint p z * f (rowSet false z) (rowSet true z)) =
      ∑ z, joint p z * f (rowSet true z) (rowSet false z) := by
  rw [← Equiv.sum_comp (mirrorPerm I)]
  simp only [mirrorPerm,Equiv.coe_fn_mk,mirror_joint,mirror_set,Bool.not_false,Bool.not_true]

theorem row_same (p : I → ℝ) (f : Finset (Bool × I) → ℝ) (r : Bool) :
    (∑ z, joint p z * f (rowSet r z)) = ∑ z, joint p z * f (rowSet true z) := by
  cases r
  · exact row_exchange p (fun x _ => f x)
  · rfl

theorem row_law (p : I → ℝ) (r : Bool) (j : ℕ) :
    (∑ z, if j = (rowSet r z).card then joint p z else 0) =
      ∑ s : I × Bool → Bool, if j = count s then ∏ i, bern (paired p i) (s i) else 0 := by
  rw [← rowSet_law p j]
  simpa only [mul_ite,mul_zero,mul_one] using! row_same p
    (fun X => if j = X.card then 1 else 0) r

end JJLk.C1
