module
public import ExactQuestion

/-! A common interface for the two-point grid construction. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset

structure Prog (E : Type) [DecidableEq E] where
  Ω : Type
  [fin : Fintype Ω]
  w : Ω → ℝ
  σ : Ω → Perm E
  net : C6.Net w σ

attribute [instance] Prog.fin

namespace Prog
variable {E D : Type} [DecidableEq E] [DecidableEq D]

def cost (P : Prog E) : ℕ := P.net.cost
def one (P : Prog E) (x a : E) : ℝ :=
  C6.expect P.w (fun t => if P.σ t x = a then 1 else 0)
def two (P : Prog E) (x y a b : E) : ℝ :=
  C6.expect P.w (fun t => if P.σ t x = a ∧ P.σ t y = b then 1 else 0)
def push (P : Prog E) (f : E → E → ℝ) (a b : E) : ℝ :=
  C6.expect P.w (fun t => f ((P.σ t).symm a) ((P.σ t).symm b))
def next (P Q : Prog E) : Prog E where
  Ω := P.Ω × Q.Ω
  w := fun z => P.w z.1 * Q.w z.2
  σ := fun z => (P.σ z.1).trans (Q.σ z.2)
  net := P.net.serial Q.net _ (by intros; rfl)
def inv (P : Prog E) : Prog E where
  Ω := P.Ω
  w := P.w
  σ := fun t => (P.σ t).symm
  net := P.net.inverse
def cast (P : Prog E) (e : E ≃ D) : Prog D where
  Ω := P.Ω
  w := P.w
  σ := fun t => e.permCongr (P.σ t)
  net := P.net.relabel e _ (by intro t x; simp)
def One [Fintype E] (P : Prog E) : Prop :=
  ∀ x a : E, P.one x a = (Fintype.card E : ℝ)⁻¹
def Two [Fintype E] (P : Prog E) : Prop :=
  ∀ x y a b : E, x ≠ y → a ≠ b →
    P.two x y a b = ((Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1))⁻¹

end Prog
end JJLk.Pair
