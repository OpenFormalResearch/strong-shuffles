module
public import K3Expand
public import K6Inverse

/-! Ordered k-wise uniformity implies equality of pullback expectations. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset
universe u
variable {E : Type u}

def shiftRight (π : Equiv.Perm E) : Equiv.Perm (Equiv.Perm E) where
  toFun q := q.trans π.symm
  invFun q := q.trans π
  left_inv q := by ext x; simp
  right_inv q := by ext x; simp

variable [Fintype E] [DecidableEq E]

theorem uniform_equal (A B : Finset E) (h : A.card = B.card) (f : Finset E → ℝ) :
    uniformLaw f A = uniformLaw f B := by
  obtain ⟨π,hπ⟩ := map_finsets h
  subst B
  have he := Equiv.sum_comp (shiftRight π)
    (fun q : Equiv.Perm E => uniformWeight q * f (A.image q.symm))
  unfold uniformLaw applyLaw
  rw [← he]
  refine sum_congr rfl (fun q _ => ?_)
  rw [image_image]
  rfl

theorem pull_of_KU {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {r : ℕ} {p : Ω → ℝ} {σ : Ω → Equiv.Perm I}
    (h : C6.KU r p σ) : equalPull r p σ := by
  intro A B hab ha f
  have hb : B.card ≤ r := hab.ge.trans ha
  exact (h.inverse_image A ha f).trans ((uniform_equal A B hab f).trans
    (h.inverse_image B hb f).symm)

end JJLk.C3
