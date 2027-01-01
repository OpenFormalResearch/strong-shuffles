module
public import K1Physical

/-! Centred mixed moments vanish as soon as one index occurs only once. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset
universe u

def central (b : Bool) : ℝ := (if b then 1 else 0) - 1/2

theorem central_zero (p : ℝ) (d : Bool) :
    (∑ z : Trial, mass p z * central (red d z)) = 0 := by
  cases d <;> simp [Fintype.sum_prod_type,mass,bern,red,central] <;> ring

theorem central_two (p : ℝ) :
    (∑ z : Trial, mass p z * central (red false z) * central (red true z)) =
      -(p-1/2)^2 := by
  simp [Fintype.sum_prod_type,mass,bern,red,central]
  ring

variable {I : Type u} [Fintype I] [DecidableEq I]

def centralMoment (p : I → ℝ) (r : Bool) (S T : Finset I) : ℝ :=
  ∑ z : Arena I, joint p z * (∏ i ∈ S, central (reds r false z i)) *
    (∏ i ∈ T, central (reds r true z i))

def localCenter (S T : Finset I) (p : I → ℝ) (i : I) (z : Trial) : ℝ :=
  mass (p i) z * (if i ∈ S then central (red false z) else 1) *
    (if i ∈ T then central (red true z) else 1)

theorem central_prod (p : I → ℝ) (r : Bool) (S T : Finset I) :
    centralMoment p r S T =
      ∏ i, ∑ z, localCenter S T (fun j => if r then p j else 1-p j) i z := by
  let f (s : I → Trial) := (∏ i ∈ S, central (child false s i)) *
    (∏ i ∈ T, central (child true s i))
  let q (j : I) := if r then p j else 1-p j
  calc
    _ = ∑ z, joint p z * f (view r z) := by simp only [centralMoment,reds,f,mul_assoc]
    _ = ∑ s, W q s * f s := joint_view p r f
    _ = ∑ s : I → Trial, ∏ i, localCenter S T q i (s i) := by
      refine sum_congr rfl (fun s _ => ?_)
      simp only [localCenter,prod_mul_distrib]
      simp [W,f,child,mul_assoc]
    _ = _ := (Fintype.prod_sum (κ := fun _ : I => Trial) (localCenter S T q)).symm

theorem central_ne (p : I → ℝ) (r : Bool) (S T : Finset I) (h : S ≠ T) :
    centralMoment p r S T = 0 := by
  rw [central_prod]
  have hn : ¬ ∀ i, i ∈ S ↔ i ∈ T := fun he => h (Finset.ext he)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  apply prod_eq_zero (mem_univ i)
  by_cases hs : i ∈ S
  · have ht : i ∉ T := fun ht => hi (iff_of_true hs ht)
    simp [localCenter,hs,ht,central_zero]
  · have ht : i ∈ T := by
      by_contra ht
      exact hi (iff_of_false hs ht)
    simp [localCenter,hs,ht,central_zero]

theorem central_ne_card (p : I → ℝ) (r : Bool) (S T : Finset I) (h : S.card ≠ T.card) :
    centralMoment p r S T = 0 := central_ne p r S T (fun he => h (congrArg card he))

theorem central_diag (p : I → ℝ) (r : Bool) (S : Finset I) :
    centralMoment p r S S = ∏ i ∈ S, -(p i - 1/2)^2 := by
  rw [central_prod]
  let q (j : I) := if r then p j else 1-p j
  have hh (i : I) : (∑ z, localCenter S S q i z) =
      if i ∈ S then -(p i-1/2)^2 else 1 := by
    by_cases hi : i ∈ S
    · simp only [localCenter,ite_eq_left hi,central_two]
      unfold q
      cases r <;> simp
      ring
    · simp [localCenter,hi,mass_sum]
  change (∏ i, ∑ z, localCenter S S q i z) = _
  simp [hh]

end JJLk.C1
