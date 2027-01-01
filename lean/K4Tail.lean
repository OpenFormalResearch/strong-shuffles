module
public import K4Binomial

/-!
Uniform all-size binomial tails for the compressed recurrence.
The grid argument only uses the strict increase of the integer score.
-/

@[expose] public section
namespace JJLk.C4
open Finset

def Scored (V : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ a : ℕ, V (2^a) ≤ score a r * 2^a

variable {V : ℕ → ℕ} {r : ℕ}

theorem absorb_score {v B i j : ℕ} (hv : v ≤ i*B) (hij : i < j) :
    2*v + 2*B ≤ 2*(j*B) := by
  calc
    _ ≤ 2*(i*B)+2*B := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hv) _
    _ = 2*((i+1)*B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hij)

theorem scored_triple (hp : Scored V r)
    (hs : SpliceTwo V) (j : ℕ) :
    V (3 * 2^j) ≤ 2*score (j+1) r*(3 * 2^j) := by
  have hpos : 1 ≤ 2^j := Nat.two_pow_pos j
  have hb : 2^j ≤ 2^(j+1) := by rw [Nat.pow_add_one']; omega
  have he : 3 * 2^j = 2^(j+1) + 2^j := by rw [Nat.pow_add_one']; omega
  calc
    _ = V (2^(j+1) + 2^j) := congrArg V he
    _ ≤ 2*V (2^(j+1)) + 2*V (2^j) + 2*2^j := hs _ _ hpos hb
    _ = 2*V (2^(j+1)) + (2*V (2^j) + 2*2^j) := Nat.add_assoc _ _ _
    _ ≤ 2*(score (j+1) r*2^(j+1)) + 2*(score (j+1) r*2^j) :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 (hp (j+1)))
        (absorb_score (hp j) (score_strict r (Nat.lt_succ_self _)))
    _ = _ := by rw [Nat.pow_add_one']; ring

theorem scored_balance (hp : Scored V r) (hs : SpliceTwo V)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : ℕ, n = A+B ∧ 1 ≤ A ∧ 2*B ≤ A ∧
      2*V A + 6*score n.log2 r*B ≤ 6*score n.log2 r*A := by
  obtain ⟨j,A,B,hj,he,ha,hb,caseA⟩ := grid_split hn
  refine ⟨A,B,he,ha,hb,?_⟩
  have hh : V A ≤ score n.log2 r*A ∨ (V A ≤ 2*score n.log2 r*A ∧ 3*B ≤ A) := by
    rw [hj]
    rcases caseA with h | ⟨h,h₃⟩
    · left
      rw [h]
      exact hp (j+1)
    · right
      refine ⟨?_,h₃⟩
      rw [h]
      exact scored_triple hp hs j
  rcases hh with h | ⟨h,h₃⟩
  · have hsize : 3*B ≤ 2*A := by omega
    calc
      _ ≤ 2*(score n.log2 r*A) + 6*score n.log2 r*B :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
      _ = 2*score n.log2 r*A + 2*score n.log2 r*(3*B) := by ring
      _ ≤ 2*score n.log2 r*A + 2*score n.log2 r*(2*A) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hsize) _
      _ = _ := by ring
  · calc
      _ ≤ 2*(2*score n.log2 r*A) + 6*score n.log2 r*B :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
      _ = 4*score n.log2 r*A + 2*score n.log2 r*(3*B) := by ring
      _ ≤ 4*score n.log2 r*A + 2*score n.log2 r*A :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h₃) _
      _ = _ := by ring

theorem scored_transfer (hp : Scored V r)
    (hs : SpliceTwo V) (n : ℕ) (hn : 1 ≤ n) :
    V n ≤ 6*score n.log2 r*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 1
    · subst n
      have hz := hp 0
      rw [Nat.pow_zero] at hz
      rw [show (1:ℕ).log2 = 0 by decide]
      omega
    obtain ⟨A,B,heq,ha,hb,hcost⟩ := scored_balance hp hs (show 2 ≤ n by omega)
    by_cases hz : B = 0
    · have heA : A = n := by omega
      rw [heA] at hcost
      omega
    have hlog : (2*B).log2 ≤ n.log2 :=
      (Nat.le_log2 (by omega : n ≠ 0)).mpr
        ((Nat.log2_self_le (by omega : 2*B ≠ 0)).trans (by omega))
    rw [Nat.log2_two_mul hz] at hlog
    have hB := absorb_score (ih B (by omega) (by omega))
      (Nat.mul_lt_mul_of_pos_left (score_strict r (show B.log2 < n.log2 from hlog))
        (show 0 < 6 by decide))
    calc
      V n = V (A+B) := congrArg V heq
      _ ≤ 2 * V A + 2 * V B + 2*B := hs A B (by omega) (by omega)
      _ = 2 * V A + (2 * V B + 2*B) := Nat.add_assoc _ _ _
      _ ≤ 2 * V A + 2*(6*score n.log2 r*B) := Nat.add_le_add_left hB _
      _ = (2 * V A + 6*score n.log2 r*B) + 6*score n.log2 r*B := by ring
      _ ≤ 6*score n.log2 r*A + 6*score n.log2 r*B := Nat.add_le_add_right hcost _
      _ = 6*score n.log2 r*(A+B) := by ring
      _ = _ := by rw [← heq]

theorem score_le_tail (a r : ℕ) :
    score a r ≤ 2 * ∑ i ∈ range (2*r+2), a.choose i := by
  induction r with
  | zero =>
    have hb : (∑ i ∈ range (1+1), a.choose i) = 1+a := by
      rw [sum_range_succ,sum_range_one,Nat.choose_zero_right,Nat.choose_one_right]
    have he : score a 0 = a := by simp [score]
    rw [he,show 2*0+2 = 1+1 by rfl,hb]
    omega
  | succ r ih =>
    rw [score_up,scoreTerm,show 2*(r+1)+2 = (2*r+2)+1+1 by omega,
      sum_range_succ,sum_range_succ]
    change score a r + (2*a.choose (2*r+2)+a.choose (2*r+3)) ≤
      2*((∑ i ∈ range (2*r+2), a.choose i)+a.choose (2*r+2)+a.choose (2*r+3))
    omega

variable {F W : ℕ → ℕ → ℕ}

theorem bin_all (h1 : FirstCost (W 1))
    (hstep : ∀ j : ℕ, 1 < j → ShortStep (F j) (W (j/2)) (W j))
    (k : ℕ) (hk : 1 ≤ k) (hs : Splice (W k)) (n : ℕ) (hn : 1 ≤ n) :
    W k n ≤ 3*score n.log2 k.log2*n := by
  have hp : Scored (fun m => 2*W k m) k.log2 := bin_dyadic h1 hstep k hk
  have h := scored_transfer hp hs.twice n hn
  rw [show 6*score n.log2 k.log2*n = 2*(3*score n.log2 k.log2*n) by ring] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

theorem bin_tail (h1 : FirstCost (W 1))
    (hstep : ∀ j : ℕ, 1 < j → ShortStep (F j) (W (j/2)) (W j))
    (k : ℕ) (hk : 1 ≤ k) (hs : Splice (W k)) (n : ℕ) (hn : 1 ≤ n) :
    W k n ≤ 6*n * ∑ i ∈ range (2*k.log2+2), n.log2.choose i := by
  calc
    _ ≤ 3*score n.log2 k.log2*n := bin_all h1 hstep k hk hs n hn
    _ ≤ 3*(2 * ∑ i ∈ range (2*k.log2+2), n.log2.choose i)*n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (score_le_tail _ _))
    _ = _ := by ring

end JJLk.C4
