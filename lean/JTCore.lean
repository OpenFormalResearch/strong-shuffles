module
public import JESpec
public import JEMass
public import JFSharp

/-! One full batch of relabelled blocks and a zero-gate residual block. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Batch
open Equiv Finset

/-- A residual pair of rows is left entirely unchanged. -/
def idle (E : Type) [DecidableEq E] : Prog E where
  Ω := Unit
  w := fun _ => 1
  σ := fun _ => Equiv.refl E
  net := {
    gates := Empty
    enum := inferInstance
    bits := ⟨fun _ _ => false, fun _ => (), fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩
    rate := Empty.elim
    valid := fun i => i.elim
    a := Empty.elim
    b := Empty.elim
    distinct := fun i => i.elim
    order := []
    once := List.nodup_nil
    covers := fun i => i.elim
    law := by simp
    run := by intros; rfl }

theorem idle_cost (E : Type) [DecidableEq E] : (idle E).cost = 0 := rfl

theorem idle_push {E : Type} [DecidableEq E] (f : E → E → ℝ) (x y : E) :
    (idle E).push f x y = f x y := by
  change (∑ _ : Unit, (1 : ℝ) * f x y) = f x y
  simp

variable {M : Type} [DecidableEq M]

theorem idle_mass (x y : M) : blockMass (idle (Bool × M)) x y = 2 := by
  simp [blockMass, idle_push, stripe]

/-- Relabel the columns only. This costs no additional gates. -/
def turn (P : Prog (Bool × M)) (ρ : Perm M) : Prog (Bool × M) :=
  P.cast (Equiv.prodCongr (Equiv.refl Bool) ρ)

theorem turn_cost (P : Prog (Bool × M)) (ρ : Perm M) : (turn P ρ).cost = P.cost := rfl

theorem turn_push (P : Prog (Bool × M)) (ρ : Perm M) (s t : Bool) (x y : M) :
    (turn P ρ).push stripe (s, x) (t, y) = P.push stripe (s, ρ.symm x) (t, ρ.symm y) := rfl

theorem turn_mass (P : Prog (Bool × M)) (ρ : Perm M) (x y : M) :
    blockMass (turn P ρ) x y = blockMass P (ρ.symm x) (ρ.symm y) := rfl

variable [Fintype M] {G : Type} [Fintype G]

/-- Sum the actual two-by-two masses. In particular the four diagonal
terms are included before deleting the repeated column. -/
theorem full_mass (hm : 2 ≤ Fintype.card M)
    (hG : Fintype.card G = Fintype.card M * (Fintype.card M - 1))
    (π : G → Perm M) (hs : Sharp π)
    (P : Prog (Bool × M)) (p : ℝ)
    (hd : ∀ u, blockMass P u u = 2 + 2*p)
    (hr : ∀ u, (∑ v, blockMass P u v) = 2 * (Fintype.card M : ℝ))
    {x y : M} (hxy : x ≠ y) :
    (∑ g, blockMass (turn P (π g)) x y) =
      2 * (Fintype.card G : ℝ) - 2 * (Fintype.card G : ℝ) * p / ((Fintype.card M : ℝ) - 1) := by
  simp only [turn_mass]
  rw [hs.symm.sum_pair hxy (blockMass P)]
  have hinner (u : M) :
      (∑ v, if u ≠ v then blockMass P u v else 0) =
        2 * (Fintype.card M : ℝ) - (2 + 2*p) := by
    simp only [← Finset.sum_filter, ne_comm (a := u), Finset.filter_ne']
    rw [Finset.sum_erase_eq_sub (mem_univ u), hr, hd]
  simp_rw [hinner]
  have h1 : 1 < Fintype.card M := hm
  have hn : (Fintype.card M : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr
    (ne_of_gt (by exact_mod_cast h1))
  rw [sum_const, card_univ, nsmul_eq_mul, hG, Nat.cast_mul, Nat.cast_sub h1.le,
    Nat.cast_one]
  generalize (Fintype.card M : ℝ) = m at *
  rw [show 2 * (m * (m - 1)) * p = (2 * m * p) * (m - 1) by ring,
    mul_div_cancel_right₀ _ hn]
  ring

end JJLk.Pair.Batch
