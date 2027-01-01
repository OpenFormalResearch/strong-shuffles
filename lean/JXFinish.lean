module
public import JESpec
public import JEMass
public import JPBlockPush

/-! Final transport of the common-row indicator for pairs. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Finset

variable {I M : Type} [Fintype I] [DecidableEq I] [DecidableEq M]

namespace PairFinish

/-- Turn each two-row program into a block of the whole grid. -/
def regroup (I M : Type) : (I × Bool × M) ≃ (Bool × I) × M where
  toFun z := ((z.2.1,z.1),z.2.2)
  invFun z := (z.1.2,z.1.1,z.2)
  left_inv _ := rfl
  right_inv _ := rfl

def paired (B : I → Prog (Bool × M)) : Prog ((Bool × I) × M) :=
  (rows B).cast (regroup I M)

def color (x y : (Bool × I) × M) : ℝ := if x.1 = y.1 then 1 else 0

omit [Fintype I] in
def kernel (B : I → Prog (Bool × M)) (c d : M) (x y : Bool × I) : ℝ :=
  if x.2 = y.2 then (B x.2).push stripe (x.1,c) (y.1,d) else 0

theorem paired_push (B : I → Prog (Bool × M)) (c d : M) (x y : Bool × I) :
    (paired B).push color (x,c) (y,d) = kernel B c d x y := by
  rcases x with ⟨s,i⟩
  rcases y with ⟨t,j⟩
  rw [paired, Prog.cast_push]
  change (rows B).push (fun u v => color (regroup I M u) (regroup I M v))
    (i,s,c) (j,t,d) = _
  by_cases h : i = j
  · subst j
    rw [rows_push_same]
    simp [kernel, color, regroup]
    rfl
  · simp [Prog.push, C6.expect, rows_symm_apply, kernel, color, regroup, h]

theorem localize (B : I → Prog (Bool × M)) (c d : M) (f : (Bool × I) → (Bool × I) → ℝ) :
    (∑ x, ∑ y, kernel B c d x y * f x y) =
      ∑ i, ∑ s : Bool, ∑ t : Bool,
        (B i).push stripe (s,c) (t,d) * f (s,i) (t,i) := by
  simp only [Fintype.sum_prod_type, kernel, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [sum_comm]

theorem same (B : I → Prog (Bool × M)) (w : I → ℝ) (Q : Prog (Bool × I))
    (h01 : ∀ i u, (B i).push stripe (false,u) (true,u) = w i)
    (h10 : ∀ i u, (B i).push stripe (true,u) (false,u) = w i)
    (c : M) (a b : Bool × I) (hab : a ≠ b) (k : ℝ)
    (hMatch : ∀ i, Q.two (false,i) (true,i) a b + Q.two (true,i) (false,i) a b = k) :
    Q.push (kernel B c c) a b = (∑ i, w i) * k := by
  have hd (x : Bool × I) : Q.two x x a b = 0 := by
    have h (t : Q.Ω) : ¬ (Q.σ t x = a ∧ Q.σ t x = b) :=
      fun e => hab (e.1.symm.trans e.2)
    simp [Prog.two, C6.expect, h]
  rw [Prog.push_eq_sum, localize B c c (fun x y => Q.two x y a b), sum_mul]
  refine sum_congr rfl ?_
  intro i _
  simp only [Fintype.sum_bool, hd, mul_zero, zero_add, add_zero, h01, h10]
  rw [← mul_add, add_comm, hMatch]

variable [Fintype M]

theorem columns_diff (Q : Prog (Bool × I)) (hQ : Q.One) (F : (M × Bool × I) → (M × Bool × I) → ℝ)
    (c d : M) (hcd : c ≠ d) (a b : Bool × I) :
    (rows (fun _ : M => Q)).push F (c,a) (d,b) =
      (∑ x, ∑ y, F (c,x) (d,y)) *
      (Fintype.card (Bool × I) : ℝ)⁻¹ * (Fintype.card (Bool × I) : ℝ)⁻¹ := by
  rw [Prog.push_eq_sum, Fintype.sum_prod_type, sum_eq_single_of_mem c (mem_univ c)]
  · simp only [sum_mul]
    refine sum_congr rfl ?_
    intro x _
    rw [Fintype.sum_prod_type, sum_eq_single_of_mem d (mem_univ d)]
    · refine sum_congr rfl ?_
      intro y _
      rw [rows_two_diff _ c d x y a b hcd, hQ, hQ, mul_assoc]
    · intro j _ hj
      exact sum_eq_zero (fun y _ => by
        rw [rows_two_ne _ c j c d x y a b (Or.inr hj), mul_zero])
  · intro i _ hi
    refine sum_eq_zero fun x _ => sum_eq_zero ?_
    rintro ⟨j,y⟩ _
    rw [rows_two_ne _ i j c d x y a b (Or.inl hi), mul_zero]

omit [Fintype M] in
theorem kernel_total (B : I → Prog (Bool × M)) (c d : M) :
    (∑ x, ∑ y, kernel B c d x y) = ∑ i, blockMass (B i) c d := by
  simpa only [mul_one, blockMass] using localize B c d (fun _ _ => 1)

end PairFinish

open PairFinish
variable [Fintype M]

/-- Two block layers transform the common-row indicator at every ordered
pair of distinct output sites. The matching law is required only for the
two orientations together. -/
theorem pairFinish (B : I → Prog (Bool × M)) (w : I → ℝ) (A : ℝ) (Q : Prog (Bool × I))
    (hw : (∑ i, w i) = A)
    (h01 : ∀ i u, (B i).push stripe (false,u) (true,u) = w i)
    (h10 : ∀ i u, (B i).push stripe (true,u) (false,u) = w i)
    (hMass : ∀ c d : M, c ≠ d → (∑ i, blockMass (B i) c d) =
      2 * (Fintype.card I : ℝ) - 2*A/((Fintype.card M : ℝ)-1))
    (hQ : Q.One)
    (hMatch : ∀ i a b, a ≠ b → Q.two (false,i) (true,i) a b + Q.two (true,i) (false,i) a b =
      2 / ((Fintype.card (Bool × I) : ℝ)*((Fintype.card (Bool × I) : ℝ)-1))) :
    ∃ R : Prog ((Bool × I) × M), R.cost ≤ (∑ i, (B i).cost) + Fintype.card M * Q.cost ∧
      ∀ u v : (Bool × I) × M, u ≠ v →
        R.push (fun x y => if x.1 = y.1 then 1 else 0) u v =
          if u.2 = v.2 then
            A * (2 / ((Fintype.card (Bool × I) : ℝ)*((Fintype.card (Bool × I) : ℝ)-1)))
          else
            ((Fintype.card (Bool × I) : ℝ)-2*A/((Fintype.card M : ℝ)-1)) *
              (Fintype.card (Bool × I) : ℝ)⁻¹ * (Fintype.card (Bool × I) : ℝ)⁻¹ := by
  let e := Equiv.prodComm M (Bool × I)
  let C := rows (fun _ : M => Q)
  refine ⟨(paired B).next (C.cast e), ?_, ?_⟩
  · simp [Prog.next_cost, Prog.cast_cost, paired, rows_cost, C]
  · rintro ⟨a,c⟩ ⟨b,d⟩ hne
    rw [Prog.next_push, Prog.cast_push]
    change C.push (fun x y => (paired B).push color (x.2,x.1) (y.2,y.1)) (c,a) (d,b) =
      if c = d then _ else _
    by_cases h : c = d
    · subst d
      have hab : a ≠ b := fun h => hne (congrArg (fun u => (u,c)) h)
      rw [ite_eq_left rfl, rows_push_same]
      simp only [paired_push]
      rw [same B w Q h01 h10 c a b hab _ (fun i => hMatch i a b hab), hw]
    · rw [ite_eq_right h, columns_diff Q hQ _ c d h]
      simp only [paired_push]
      rw [kernel_total, hMass c d h, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
        Nat.cast_ofNat]

end JJLk.Pair
