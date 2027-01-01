module
public import K1Arena

/-! Simultaneous disjoint crossings followed by disjoint fair swaps inside each row. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset
universe u
variable {I : Type u}

abbrev Site (I : Type u) := Bool × Bool × I

def toggle (t b : Bool) := if t then !b else b

theorem toggle_twice (t b : Bool) : toggle t (toggle t b) = b := by
  cases t <;> simp [toggle]

def crossing (z : Arena I) (x : Site I) : Site I :=
  (toggle (if x.2.1 then (z.1 x.2.2).2.1 else (z.1 x.2.2).1) x.1, x.2)

def within (z : Arena I) (x : Site I) : Site I :=
  (x.1,toggle (if x.1 then (z.1 x.2.2).2.2 else z.2 x.2.2) x.2.1,x.2.2)

theorem crossing_twice (z : Arena I) (x : Site I) : crossing z (crossing z x) = x := by
  dsimp only [crossing]
  rw [toggle_twice]

theorem within_twice (z : Arena I) (x : Site I) : within z (within z x) = x := by
  dsimp only [within]
  rw [toggle_twice]

def shuffle (z : Arena I) : Equiv.Perm (Site I) where
  toFun x := within z (crossing z x)
  invFun x := crossing z (within z x)
  left_inv x := by simp [within_twice,crossing_twice]
  right_inv x := by simp [within_twice,crossing_twice]

theorem colour (r d : Bool) (z : Arena I) (i : I) :
    (!((shuffle z).symm (r,d,i)).1) = reds r d z i := by
  change (!(crossing z (within z (r,d,i))).1) = _
  cases r <;> cases d <;> cases ha : (z.1 i).2.2 <;> cases hb : z.2 i <;>
    simp [crossing,within,reds,child,red,view,reflect,toggle,ha,hb]

variable [Fintype I] [DecidableEq I]

theorem physical_moment (p : I → ℝ) (r d : Bool) (S : Finset I) :
    (∑ z : Arena I, if ∀ i ∈ S, ((shuffle z).symm (r,d,i)).1 = false
      then joint p z else 0) = (1/2:ℝ)^S.card := by
  have h (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simpa only [← colour, h] using! joint_moment p r d S

omit [DecidableEq I] in
theorem joint_product (p : I → ℝ) (z : Arena I) :
    joint p z = ∏ i, bern (p i) (z.1 i).1 * bern (1-p i) (z.1 i).2.1 *
      bern (1/2) (z.1 i).2.2 * bern (1/2) (z.2 i) := by
  have h (b : Bool) : bern (1/2) b = 1/2 := by cases b <;> norm_num [bern]
  simp only [h,joint,W,mass,prod_mul_distrib,prod_const,card_univ]

end JJLk.C1
