module
public import K3Expand

/-! Actual independent samples for the two child permutations and the initial law. -/
@[expose] public section
noncomputable section
namespace JJLk.C3
open Finset
universe u v w t
variable {E : Type u} [DecidableEq E] {Ω : Type v} {Ξ : Type w} {Λ : Type t}
  [Fintype Ω] [Fintype Ξ] [Fintype Λ]

def jointWeight (p : Ω → ℝ) (q : Ξ → ℝ) (w : Λ → ℝ) (z : Ω × Ξ × Λ) : ℝ :=
  p z.1 * (q z.2.1 * w z.2.2)

def leftVal (σ : Ω → Equiv.Perm E) (X : Λ → E → ℝ)
    (z : Ω × Ξ × Λ) (i : E) : ℝ :=
  X z.2.2 ((σ z.1).symm i)

def rightVal (τ : Ξ → Equiv.Perm E) (Y : Λ → E → ℝ)
    (z : Ω × Ξ × Λ) (i : E) : ℝ :=
  Y z.2.2 ((τ z.2.1).symm i)

theorem mixed_pair (p : Ω → ℝ) (σ : Ω → Equiv.Perm E)
    (q : Ξ → ℝ) (τ : Ξ → Equiv.Perm E) (w : Λ → ℝ) (X Y : Λ → E → ℝ) :
    prodPair (jointWeight p q w) (leftVal σ X) (rightVal τ Y) =
      mix p σ q τ (prodPair w X Y) := by
  funext A B
  simp only [prodPair, jointWeight, leftVal, rightVal, mix, Fintype.sum_prod_type,
    mul_sum, mul_assoc]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => sum_congr rfl (fun z _ => ?_)))
  rw [prod_image (σ x).symm.injective.injOn, prod_image (τ y).symm.injective.injOn]

theorem from_center {k : ℕ} {p : Ω → ℝ} {σ : Ω → Equiv.Perm E}
    {q : Ξ → ℝ} {τ : Ξ → Equiv.Perm E} (w : Λ → ℝ) (X Y : Λ → E → ℝ)
    (hp : equalPull (k/2) p σ) (hq : equalPull (k/2) q τ)
    (hz : ∀ A B : Finset E, A.card ≠ B.card →
      prodPair w (centered X) (centered Y) A B = 0) :
    countOnly k (prodPair (jointWeight p q w) (leftVal σ X) (rightVal τ Y)) := by
  apply uncenter
  change countOnly k (prodPair (jointWeight p q w)
    (leftVal σ (centered X)) (rightVal τ (centered Y)))
  rw [mixed_pair]
  exact mix_centered hp hq hz

end JJLk.C3
