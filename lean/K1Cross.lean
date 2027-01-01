module
public import K1Physical
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset
universe u
variable {I : Type u}

def paired (p : I → ℝ) (x : I × Bool) := if x.2 then 1-p x.1 else p x.1

def pack (I : Type u) : (((I × Bool) → Bool) × (I → Bool)) ≃ (I → Trial) where
  toFun z i := (z.1 (i,false),z.1 (i,true),z.2 i)
  invFun s := (fun x => if x.2 then (s x.1).2.1 else (s x.1).1,fun i => (s i).2.2)
  left_inv z := by
    apply Prod.ext
    · funext x
      rcases x with ⟨i,d⟩
      cases d <;> rfl
    · rfl
  right_inv _ := rfl

variable [Fintype I] [DecidableEq I]

theorem crossing_test (p : I → ℝ) (f : ℕ → ℝ) :
    (∑ z, joint p z * f (swapCount z)) =
      ∑ s : I × Bool → Bool, (∏ i, bern (paired p i) (s i)) * f (count s) := by
  let h (s : I → Trial) := f (count (fun i => (s i).1)+count (fun i => (s i).2.1))
  change (∑ z, joint p z * h z.1) = _
  rw [joint_first,← Equiv.sum_comp (pack I),Fintype.sum_prod_type]
  refine sum_congr rfl (fun s _ => ?_)
  simp only [pack,Equiv.coe_fn_mk,W,h,mass,prod_mul_distrib,prod_const,card_univ]
  rw [← sum_mul,← mul_sum,fair_sum,mul_one]
  simp [Fintype.prod_prod_type,Fintype.sum_prod_type,count,paired,prod_mul_distrib,
    sum_add_distrib,add_comm,mul_comm]

theorem crossing_law (p : I → ℝ) (j : ℕ) :
    (∑ z, if j = swapCount z then joint p z else 0) =
      ∑ s : I × Bool → Bool, if j = count s then ∏ i, bern (paired p i) (s i) else 0 := by
  simpa only [mul_ite,mul_zero,mul_one] using! crossing_test p (fun n => if j=n then 1 else 0)

end JJLk.C1
