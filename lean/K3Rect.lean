module
public import K3RectCore
public import K6Rect

/-! A crossing-count law and two independent block shuffles suffice. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset Equiv
variable {L R Γ Ω Ξ : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  [Fintype Γ] [Fintype Ω] [Fintype Ξ] {k : ℕ}

variable (P : C0.Shuffle (L ⊕ R) Γ) (Q : C0.Shuffle L Ω) (U : C0.Shuffle R Ξ)

omit [Fintype L] [Fintype R] in
theorem rect_average (S H : Finset (L ⊕ R)) :
    (∑ z, (C6.rectPost P Q U).w z *
      C0.test S (H.image ((C6.rectPost P Q U).perm z))) =
    C6.expect P.w (fun z => rectKernel Q U S H (P.perm z)) := by
  let F := fun z i j => rectEval Q U S H (P.perm z) i j
  have he (i : Ω) :
      C6.expect P.w (fun z => C6.expect U.w (F z i)) =
      C6.expect U.w (fun j => C6.expect P.w (fun z => F z i j)) :=
    C6.expect_comm P.w U.w (fun z j => F z i j)
  change _ = C6.expect P.w (fun z => C6.expect Q.w (fun i => C6.expect U.w (F z i)))
  rw [C6.expect_comm P.w Q.w (fun z i => C6.expect U.w (F z i))]
  simp_rw [he]
  simp only [C6.rectPost,Fintype.sum_prod_type,C6.expect,F,rectEval,mul_sum,mul_assoc]

theorem rect_general (H : Finset (L ⊕ R)) (hq : Q.smooth k) (hu : U.smooth k)
    (hc : ∀ f : ℕ → ℝ, (∑ z, P.w z * f (rightCount H (P.perm z))) =
      ∑ π : Perm (L ⊕ R), C6.mass (L ⊕ R) π * f (rightCount H π)) :
    C6.SK k H (C6.rectPost P Q U).w (C6.rectPost P Q U).perm := by
  intro S hs
  have hfac := rect_factor Q U S H hq hu hs
  let f := Function.extend (rightCount H) (rectKernel Q U S H) (fun _ => 0)
  have he (π : Perm (L ⊕ R)) : f (rightCount H π) = rectKernel Q U S H π :=
    hfac.extend_apply _ π
  have h := hc f
  simp_rw [he] at h
  exact (rect_average P Q U S H).trans (h.trans (rect_stationary Q U S H))

theorem rectangular (hq : C6.KU k Q.w Q.perm) (hu : C6.KU k U.w U.perm)
    (hc : ∀ f : ℕ → ℝ,
      (∑ z, P.w z * f (((C6.leftSet L R).image (P.perm z)).toRight.card)) =
      ∑ π : Perm (L ⊕ R), C6.mass (L ⊕ R) π *
        f (((C6.leftSet L R).image π).toRight.card)) :
    C6.SK k (C6.leftSet L R) (C6.rectPost P Q U).w (C6.rectPost P Q U).perm :=
  rect_general P Q U (C6.leftSet L R) (hq.smooth (L := Q)) (hu.smooth (L := U)) hc

end JJLk.C3
