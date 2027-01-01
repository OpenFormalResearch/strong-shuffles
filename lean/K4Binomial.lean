module
public import K4Sharp
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact finite majorant when the final two lower-order shuffles
are omitted. The compressed cost contract is an external hypothesis. -/
@[expose] public section
namespace JJLk.C4
open Finset

def scoreTerm (a j : ℕ) : ℕ := 2*a.choose (2*j+2) + a.choose (2*j+3)
def edgeTerm (a j : ℕ) : ℕ := 2*a.choose (2*j+1) + a.choose (2*j+2)

/-- Twice the upper bound per wire at logarithmic size a and order depth r. -/
def score (a r : ℕ) : ℕ := a + ∑ j ∈ range r, scoreTerm a j
def edge (a r : ℕ) : ℕ := 1 + ∑ j ∈ range r, edgeTerm a j

theorem score_up (a r : ℕ) : score a (r+1) = score a r + scoreTerm a r := by
  rw [score,score,sum_range_succ,Nat.add_assoc]

theorem edge_up (a r : ℕ) : edge a (r+1) = edge a r + edgeTerm a r := by
  rw [edge,edge,sum_range_succ,Nat.add_assoc]

theorem scoreTerm_change (a j : ℕ) :
    scoreTerm (a+1) j = scoreTerm a j + edgeTerm a j := by
  have h₁ : (a+1).choose (2*j+2) = a.choose (2*j+1) + a.choose (2*j+2) :=
    Nat.choose_succ_succ' a (2*j+1)
  have h₂ : (a+1).choose (2*j+3) = a.choose (2*j+2) + a.choose (2*j+3) :=
    Nat.choose_succ_succ' a (2*j+2)
  unfold scoreTerm edgeTerm
  rw [h₁,h₂]
  omega

theorem edgeTerm_change (a j : ℕ) :
    edgeTerm (a+1) (j+1) = edgeTerm a (j+1) + scoreTerm a j := by
  have h₁ : (a+1).choose (2*j+3) = a.choose (2*j+2) + a.choose (2*j+3) :=
    Nat.choose_succ_succ' a (2*j+2)
  have h₂ : (a+1).choose (2*j+4) = a.choose (2*j+3) + a.choose (2*j+4) :=
    Nat.choose_succ_succ' a (2*j+3)
  unfold edgeTerm scoreTerm
  rw [show 2*(j+1)+1 = 2*j+3 by omega,show 2*(j+1)+2 = 2*j+4 by omega,h₁,h₂]
  omega

theorem score_succ (a r : ℕ) : score (a+1) r = score a r + edge a r := by
  induction r with
  | zero => simp [score,edge]
  | succ r ih =>
    rw [score_up,score_up,edge_up,scoreTerm_change,ih]
    omega

theorem edge_succ (a r : ℕ) :
    edge (a+1) (r+1) = edge a (r+1) + score a r + 2 := by
  induction r with
  | zero =>
    have h : (a+1).choose 2 = a + a.choose 2 := by
      rw [Nat.choose_succ_succ' a 1,Nat.choose_one_right]
    simp [edge,score,edgeTerm,h]
    omega
  | succ r ih =>
    rw [edge_up (a+1) (r+1),edge_up a (r+1),score_up a r,edgeTerm_change,ih]
    omega

theorem edge_zero (r : ℕ) : edge 0 r = 1 := by
  induction r with
  | zero => simp [edge]
  | succ r ih =>
    rw [edge_up,ih,edgeTerm,Nat.choose_eq_zero_of_lt (show 0 < 2*r+1 by omega),
      Nat.choose_eq_zero_of_lt (show 0 < 2*r+2 by omega)]

theorem score_strict (r : ℕ) {i j : ℕ} (hij : i < j) : score i r < score j r := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [score_succ]
    by_cases he : i = j
    · subst i
      unfold edge
      omega
    have hh := ih (by omega)
    omega

/-- No call on the two half-size lower-order inputs. -/
structure ShortStep (S T U : ℕ → ℕ) : Prop where
  pair : S 2 ≤ 1
  split : ∀ a : ℕ, S (2^(a+2)) ≤ 2*S (2^(a+1)) + 4*T (2^a) + 2^(a+2)
  initial : U 1 = 0
  finish : ∀ a : ℕ, U (2^(a+1)) ≤ 2*U (2^a) + S (2^(a+1))

def BinCost (V : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ a : ℕ, 2*V (2^a) ≤ score a r * 2^a

variable {S T U V : ℕ → ℕ} {r : ℕ}

theorem ShortStep.first (h : ShortStep S T U) (ht : BinCost T r) (a : ℕ) :
    2*S (2^(a+1)) ≤ edge a (r+1) * 2^(a+1) := by
  induction a with
  | zero =>
    rw [edge_zero]
    change 2*S 2 ≤ 2
    have hp := h.pair
    omega
  | succ a ih =>
    calc
      _ ≤ 2*(2*S (2^(a+1)) + 4*T (2^a) + 2^(a+2)) :=
        Nat.mul_le_mul_left 2 (h.split a)
      _ = 2*(2*S (2^(a+1))) + 4*(2*T (2^a)) + 2*2^(a+2) := by ring
      _ ≤ 2*(edge a (r+1)*2^(a+1)) + 4*(score a r*2^a) + 2*2^(a+2) :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ ih)
          (Nat.mul_le_mul_left _ (ht a))) _
      _ = (edge a (r+1) + score a r + 2) * 2^(a+2) := by ring
      _ = _ := by rw [← edge_succ]

theorem ShortStep.raise (h : ShortStep S T U) (ht : BinCost T r) : BinCost U (r+1) := by
  intro a
  induction a with
  | zero =>
    rw [Nat.pow_zero,h.initial,Nat.mul_zero]
    exact Nat.zero_le _
  | succ a ih =>
    calc
      _ ≤ 2*(2*U (2^a) + S (2^(a+1))) := Nat.mul_le_mul_left 2 (h.finish a)
      _ = 2*(2*U (2^a)) + 2*S (2^(a+1)) := by ring
      _ ≤ 2*(score a (r+1)*2^a) + edge a (r+1)*2^(a+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (h.first ht a)
      _ = _ := by rw [score_succ]; ring

theorem bin_dyadic {F W : ℕ → ℕ → ℕ} (h1 : FirstCost (W 1))
    (hstep : ∀ j : ℕ, 1 < j → ShortStep (F j) (W (j/2)) (W j))
    (k : ℕ) (hk : 1 ≤ k) : BinCost (W k) k.log2 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k = 1
    · subst k
      intro a
      have ht := h1.twice a
      rw [show (1:ℕ).log2 = 0 by decide]
      simpa [score] using ht
    · have h2 : 2 ≤ k := by omega
      rw [Nat.log2_def k,ite_eq_left h2]
      exact (hstep k h2).raise (ih (k/2) (by omega) (by omega))

end JJLk.C4
