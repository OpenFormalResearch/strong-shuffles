module
public import JPBase

/-! One- and two-site tests of the uniform permutation measure. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset
variable {E : Type} [Fintype E] [DecidableEq E]

namespace Event
def atOne (x : E) : Unit ↪ E :=
  ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩

def atPair (x y : E) (h : x ≠ y) : Bool ↪ E :=
  ⟨fun b => if b then y else x, by
    intro s t hs
    cases s <;> cases t <;> simp [h,h.symm] at hs ⊢⟩

theorem one (x a : E) :
    C6.avg (fun p : Perm E => if p x = a then 1 else 0) = (Fintype.card E : ℝ)⁻¹ := by
  have he := C0.event_exact (atOne x) (atOne a)
  rw [Fintype.card_unit,Nat.descFactorial_one] at he
  apply Eq.trans _ he
  apply C6.expect_congr
  intro p
  have h : p ∘ atOne x = (atOne a : Unit → E) ↔ p x = a :=
    ⟨fun e => congrFun e (),fun e => funext fun _ => e⟩
  simp only [C0.event,h]

theorem two (x y a b : E) (hxy : x ≠ y) (hab : a ≠ b) :
    C6.avg (fun p : Perm E => if p x = a ∧ p y = b then 1 else 0) =
      ((Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1))⁻¹ := by
  have hE : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨x⟩
  have he := C0.event_exact (atPair x y hxy) (atPair a b hab)
  rw [Fintype.card_bool,Nat.descFactorial_succ,Nat.descFactorial_one,
    Nat.cast_mul,Nat.cast_sub hE,Nat.cast_one,mul_comm] at he
  apply Eq.trans _ he
  apply C6.expect_congr
  intro p
  have h : p ∘ atPair x y hxy = (atPair a b hab : Bool → E) ↔ p x = a ∧ p y = b := by
    constructor
    · intro e
      exact ⟨congrFun e false,congrFun e true⟩
    · intro e
      funext t
      cases t
      · exact e.1
      · exact e.2
  simp only [C0.event,h]

end Event

theorem prog_one_of_ku (P : Prog E) {k : ℕ} (hk : 1 ≤ k) (h : C6.KU k P.w P.σ) :
    P.One := by
  intro x a
  exact (h Unit (by simpa using hk) (fun _ => x)
    (fun z => if z () = a then 1 else 0)).trans (Event.one x a)

theorem prog_two_of_ku (P : Prog E) (h : C6.KU 2 P.w P.σ) : P.Two := by
  intro x y a b hxy hab
  exact (h Bool (by simp) (Event.atPair x y hxy)
    (fun z => if z false = a ∧ z true = b then 1 else 0)).trans
      (Event.two x y a b hxy hab)

end JJLk.Pair
