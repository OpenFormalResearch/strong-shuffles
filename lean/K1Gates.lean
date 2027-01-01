module
public import K1Physical
public import Mathlib.Logic.Equiv.Basic

/-! The sample is equivalent to one independent bit per gate, including both fair rows. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset
universe u
variable {I : Type u}

def bitAt (z : Arena I) (g : Site I) : Bool :=
  if g.1 then (if g.2.1 then (z.1 g.2.2).2.2 else z.2 g.2.2)
  else (if g.2.1 then (z.1 g.2.2).2.1 else (z.1 g.2.2).1)

def rates (p : I → ℝ) (g : Site I) : ℝ :=
  if g.1 then 1/2 else (if g.2.1 then 1-p g.2.2 else p g.2.2)

def allBits (I : Type u) : Arena I ≃ (Site I → Bool) where
  toFun := bitAt
  invFun s := (fun i => (s (false,false,i),s (false,true,i),s (true,true,i)),
    fun i => s (true,false,i))
  left_inv _ := rfl
  right_inv s := by
    funext g
    rcases g with ⟨r,d,i⟩
    cases r <;> cases d <;> rfl

theorem rates_valid {p : I → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (g : Site I) :
    0 ≤ rates p g ∧ rates p g ≤ 1 := by
  rcases g with ⟨r,d,i⟩
  obtain ⟨hl,hu⟩ := hp i
  cases r <;> cases d <;> simp [rates,hl,hu] <;> linarith

variable [Fintype I]

theorem all_product (p : I → ℝ) (z : Arena I) :
    joint p z = ∏ g : Site I, bern (rates p g) (bitAt z g) := by
  rw [joint_product]
  simp [Fintype.prod_prod_type,prod_mul_distrib,rates,bitAt]
  ring

theorem gate_count (I : Type u) [Fintype I] : Fintype.card (Site I) = 4*Fintype.card I := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  ring

end JJLk.C1
