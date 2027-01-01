module
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Tactic.Ring

/-!
The deterministic part of the fixed-order shuffle recurrence.
All costs are natural numbers indexed by the actual input size.
A dyadic bound C a^d is normalized per position by writing its
unnormalized form C a^d 2^a. The arguments never round a real logarithm.
-/

@[expose] public section
namespace JJLk.C4

def Dyadic (V : ℕ → ℕ) (C d : ℕ) : Prop :=
  ∀ a : ℕ, V (2^a) ≤ C*a^d*2^a

/-- S is the fixed half-subset shuffle, T is the lower-order shuffle,
and U is the full shuffle at this order. The extra gates cost at most
c times the size, including the two-position base case. -/
structure StepCost (S T U : ℕ → ℕ) (c : ℕ) : Prop where
  single : S 1 = 0
  pair : S 2 ≤ 2*c
  split : ∀ a : ℕ, S (2^(a+2)) ≤
    2*S (2^(a+1)) + 4*T (2^a) + 2*T (2^(a+1)) + c*2^(a+2)
  initial : U 1 = 0
  finish : ∀ a : ℕ, U (2^(a+1)) ≤ 2*U (2^a) + S (2^(a+1))

variable {S T U V : ℕ → ℕ} {C D c d : ℕ}

theorem Dyadic.enlarge (hv : Dyadic V C d) (hc : C ≤ D) : Dyadic V D d := by
  intro a
  exact (hv a).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

/-- One summation in the exponent costs one power of the exponent. -/
theorem sum_steps (h0 : V 1 = 0)
    (hs : ∀ a : ℕ, V (2^(a+1)) ≤ 2*V (2^a) + C*(a+1)^d*2^(a+1)) :
    Dyadic V C (d+1) := by
  intro a
  induction a with
  | zero =>
    simp [h0]
  | succ a ih =>
    have hm := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_succ a) d)
    calc
      _ ≤ 2*V (2^a) + C*(a+1)^d*2^(a+1) := hs a
      _ ≤ 2*(C*a^(d+1)*2^a) + C*(a+1)^d*2^(a+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 ih) _
      _ = C*(a^d*a + (a+1)^d)*2^(a+1) := by ring
      _ ≤ C*((a+1)^d*a + (a+1)^d)*2^(a+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _))
      _ = _ := by ring

theorem StepCost.first (h : StepCost S T U c) (ht : Dyadic T C d) :
    Dyadic S (2*C+c) (d+1) := by
  apply sum_steps h.single
  intro m
  cases m with
  | zero =>
    change S 2 ≤ 2*S 1 + (2*C+c)*1^d*2
    rw [Nat.one_pow,Nat.mul_one,h.single]
    have hp := h.pair
    omega
  | succ a =>
    have t₀ : T (2^a) ≤ C*(a+2)^d*2^a := (ht a).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (show a ≤ a+2 by omega) d)))
    have t₁ : T (2^(a+1)) ≤ C*(a+2)^d*2^(a+1) := (ht (a+1)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (show a+1 ≤ a+2 by omega) d)))
    have h1 : 1 ≤ (a+2)^d := Nat.one_le_pow d (a+2) (by omega)
    have t₂ : c*2^(a+2) ≤ c*(a+2)^d*2^(a+2) := by
      have t := Nat.mul_le_mul_left c h1
      rw [Nat.mul_one] at t
      exact Nat.mul_le_mul_right _ t
    change S (2^(a+2)) ≤ 2*S (2^(a+1)) + (2*C+c)*(a+2)^d*2^(a+2)
    calc
      _ ≤ 2*S (2^(a+1)) + 4*T (2^a) + 2*T (2^(a+1)) + c*2^(a+2) := h.split a
      _ ≤ 2*S (2^(a+1)) + 4*(C*(a+2)^d*2^a) +
            2*(C*(a+2)^d*2^(a+1)) + c*(a+2)^d*2^(a+2) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
          (Nat.mul_le_mul_left 4 t₀) _) (Nat.mul_le_mul_left 2 t₁)) t₂
      _ = _ := by ring

theorem StepCost.second (h : StepCost S T U c) (hs : Dyadic S C d) :
    Dyadic U C (d+1) := by
  apply sum_steps h.initial
  intro a
  exact (h.finish a).trans (Nat.add_le_add_left (hs (a+1)) _)

/-- A single reduction of the order costs two powers and changes
the coefficient from C to 2C+c. -/
theorem StepCost.raise (h : StepCost S T U c) (ht : Dyadic T C d) :
    Dyadic U (2*C+c) (d+2) :=
  h.second (h.first ht)

end JJLk.C4
