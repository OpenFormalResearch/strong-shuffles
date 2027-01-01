module
public import JMSwaps
public import JPBlockLaw

/-! Two independent recursive programs, and the balanced adjacency after them. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Match
open Equiv Finset
variable {J I : Type} [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I]

def sides (P : Prog J) := rows (fun _ : Bool => P)

theorem sides_index {P : Prog J} (hP : P.One) : IndexOne (sides P) := by
  rintro ⟨s,x⟩ i
  unfold sides
  cases s
  · rw [rows_one, rows_one_ne _ _ _ _ _ (by decide), hP, add_zero]
  · rw [rows_one_ne _ _ _ _ _ (by decide), rows_one, hP, zero_add]

omit [Fintype J] in
theorem same_row (P : Prog J) (s u v : Bool) (x y a b : J) :
    adj (sides P) (s,x) (s,y) (u,a) (v,b) =
      if s = u ∧ s = v then adj P x y a b else 0 := by
  unfold adj sides
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      rw [rows_two_same, rows_two_same]
  · next h =>
      have h' : s ≠ u ∨ s ≠ v := not_and_or.mp h
      rw [rows_two_ne _ _ _ _ _ _ _ _ _ h', rows_two_ne _ _ _ _ _ _ _ _ _ h', add_zero]

theorem diff_rows {P : Prog J} (hP : P.One) (s t u v : Bool) (x y a b : J) (hst : s ≠ t) :
    (sides P).two (s,x) (t,y) (u,a) (v,b) =
      if s = u ∧ t = v then (Fintype.card J : ℝ)⁻¹ * (Fintype.card J : ℝ)⁻¹ else 0 := by
  unfold sides
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      rw [rows_two_diff _ _ _ _ _ _ _ hst, hP, hP]
  · next h => exact rows_two_ne _ _ _ _ _ _ _ _ _ (not_and_or.mp h)

theorem cross_rows {P : Prog J} (hP : P.One) (u v : Bool) (x a b : J) :
    adj (sides P) (false,x) (true,x) (u,a) (v,b) =
      if u = v then 0 else (Fintype.card J : ℝ)⁻¹ * (Fintype.card J : ℝ)⁻¹ := by
  rw [adj, diff_rows hP _ _ _ _ _ _ _ _ (by decide),
    diff_rows hP _ _ _ _ _ _ _ _ (by decide)]
  cases u <;> cases v <;> simp

theorem intermediate {P : Prog (Bool × I)} (hP : P.One)
    {p : ℝ} {D : Prog (Bool × Bool × I)} (hD : Diagonal p D)
    (s : Bool) (i : I) (u v : Bool) (a b : Bool × I) :
    adj (D.next (sides P)) (false,s,i) (true,s,i) (u,a) (v,b) =
      (1-p) * (if u = v then 0 else
        (Fintype.card (Bool × I) : ℝ)⁻¹ * (Fintype.card (Bool × I) : ℝ)⁻¹) +
      p * (if s = u ∧ s = v then adj P (false,i) (true,i) a b else 0) := by
  rw [adj_forward, diagonal_test hD (fun x y => adj (sides P) x y (u,a) (v,b)) s i,
    cross_rows hP, same_row]

theorem balance {P : Prog (Bool × I)} (hP : Good P)
    {D : Prog (Bool × Bool × I)}
    (hD : Diagonal (rate (Fintype.card (Bool × I) : ℝ)) D)
    (hn : 1 < (Fintype.card (Bool × I) : ℝ)) (s : Bool) (i : I) :
    Balanced (adj (D.next (sides P)) (false,s,i) (true,s,i))
      (target (2 * (Fintype.card (Bool × I) : ℝ))) := by
  constructor
  · intro a b
    rw [intermediate hP.1 hD]
    cases s <;> simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, false_and,
      ↓reduceIte, mul_zero, add_zero, rate_cross hn]
  · intro a b
    rw [intermediate hP.1 hD]
    cases s <;> simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, false_and,
      ↓reduceIte, mul_zero, add_zero, rate_cross hn]
  · intro a b hab
    rw [intermediate hP.1 hD, intermediate hP.1 hD, hP.2 i a b hab]
    have hm : 2 * (Fintype.card I : ℝ) = (Fintype.card (Bool × I) : ℝ) := by simp
    rw [hm]
    cases s <;> simp only [Bool.false_eq_true, Bool.true_eq_false, and_self,
      ↓reduceIte, mul_zero, zero_add, add_zero, rate_inside hn]

theorem step {P : Prog (Bool × I)} (hP : Good P)
    {D V : Prog (Bool × Bool × I)}
    (hD : Diagonal (rate (Fintype.card (Bool × I) : ℝ)) D)
    (hV : Vertical V) (hn : 1 < (Fintype.card (Bool × I) : ℝ)) :
    Good ((D.next (sides P)).next V) := by
  refine ⟨finish_one (prefix_index D _ (sides_index hP.1)) hV, ?_⟩
  rintro ⟨s,i⟩ a b hne
  rw [adj_backward]
  exact finish_adj hV (balance hP hD hn s i) a b hne

end JJLk.Pair.Match
