module
public import K4Order

/-!
Passing from powers of two to arbitrary sizes. The cost of the
two-block splice is an external input. No divisibility is assumed.
-/

@[expose] public section
namespace JJLk.C4

def Splice (V : ℕ → ℕ) : Prop :=
  ∀ A B : ℕ, 1 ≤ B → B ≤ A → V (A+B) ≤ 2*V A + 2*V B + B

/-- This version also handles doubled costs, whose per-wire fee is two. -/
def SpliceTwo (V : ℕ → ℕ) : Prop :=
  ∀ A B : ℕ, 1 ≤ B → B ≤ A → V (A+B) ≤ 2*V A + 2*V B + 2*B

variable {V : ℕ → ℕ} {C d : ℕ}

theorem Splice.loose (hs : Splice V) : SpliceTwo V := by
  intro A B hB hA
  exact (hs A B hB hA).trans (Nat.add_le_add_left (by omega) _)

theorem Splice.twice (hs : Splice V) : SpliceTwo (fun n => 2*V n) := by
  intro A B hB hA
  have h := hs A B hB hA
  dsimp
  omega

/-- Increasing the logarithmic level by at least one pays for the
cross-swaps even for a block of just one point. -/
theorem absorb {v B i j : ℕ} (hc : 1 ≤ C) (hd : 1 ≤ d)
    (hv : v ≤ C*i^d*B) (hij : i < j) : 2*v+2*B ≤ 2*(C*j^d*B) := by
  have hpow := Nat.pow_lt_pow_left hij (by omega : d ≠ 0)
  have hgap : C*i^d+1 ≤ C*j^d :=
    Nat.mul_lt_mul_of_pos_left hpow hc
  calc
    _ ≤ 2*(C*i^d*B)+2*B := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hv) _
    _ = 2*((C*i^d+1)*B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hgap)

theorem triple (hp : Dyadic V C d) (hc : 1 ≤ C) (hd : 1 ≤ d)
    (hs : SpliceTwo V) (j : ℕ) :
    V (3 * 2^j) ≤ 2*C*(j+1)^d*(3 * 2^j) := by
  have hpos : 1 ≤ 2^j := Nat.two_pow_pos j
  have hb : 2^j ≤ 2^(j+1) := by rw [Nat.pow_add_one']; omega
  have he : 3 * 2^j = 2^(j+1) + 2^j := by rw [Nat.pow_add_one']; omega
  calc
    _ = V (2^(j+1) + 2^j) := congrArg V he
    _ ≤ 2*V (2^(j+1)) + 2*V (2^j) + 2*2^j := hs _ _ hpos hb
    _ = 2*V (2^(j+1)) + (2*V (2^j) + 2*2^j) := Nat.add_assoc _ _ _
    _ ≤ 2*(C*(j+1)^d*2^(j+1)) + 2*(C*(j+1)^d*2^j) :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 (hp (j+1)))
        (absorb hc hd (hp j) (Nat.lt_succ_self _))
    _ = _ := by rw [Nat.pow_add_one']; ring

/-- The triple grid gives the stronger ratio 3B ≤ A when needed. -/
theorem grid_split {n : ℕ} (hn : 2 ≤ n) :
    ∃ j A B : ℕ, n.log2 = j+1 ∧ n = A+B ∧ 1 ≤ A ∧ 2*B ≤ A ∧
      (A = 2^(j+1) ∨ (A = 3 * 2^j ∧ 3*B ≤ A)) := by
  have h0 : n ≠ 0 := by omega
  have hk : 1 ≤ n.log2 := (Nat.le_log2 h0).mpr hn
  let j := n.log2 - 1
  have hj : n.log2 = j+1 := by omega
  obtain ⟨lo,hi⟩ := (Nat.log2_eq_iff h0).mp hj
  rw [Nat.pow_add_one'] at lo
  rw [Nat.pow_add_one', Nat.pow_add_one'] at hi
  have hpos := Nat.two_pow_pos j
  by_cases ht : n < 3 * 2^j
  · refine ⟨j, 2 * 2^j, n - 2 * 2^j, hj, ?_, ?_, ?_, Or.inl ?_⟩
    · omega
    · omega
    · omega
    · exact Nat.pow_add_one'.symm
  · refine ⟨j, 3 * 2^j, n - 3 * 2^j, hj, ?_, ?_, ?_, Or.inr ⟨rfl,?_⟩⟩ <;> omega

theorem grid_balance (hp : Dyadic V C d) (hc : 1 ≤ C) (hd : 1 ≤ d) (hs : SpliceTwo V)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : ℕ, n = A+B ∧ 1 ≤ A ∧ 2*B ≤ A ∧
      2*V A + 6*C*n.log2^d*B ≤ 6*C*n.log2^d*A := by
  obtain ⟨j,A,B,hj,he,ha,hb,caseA⟩ := grid_split hn
  refine ⟨A,B,he,ha,hb,?_⟩
  have hh : V A ≤ C*n.log2^d*A ∨ (V A ≤ 2*C*n.log2^d*A ∧ 3*B ≤ A) := by
    rw [hj]
    rcases caseA with h | ⟨h,h₃⟩
    · left
      rw [h]
      exact hp (j+1)
    · right
      refine ⟨?_,h₃⟩
      rw [h]
      exact triple hp hc hd hs j
  rcases hh with h | ⟨h,h₃⟩
  · have hsize : 3*B ≤ 2*A := by omega
    calc
      _ ≤ 2*(C*n.log2^d*A) + 6*C*n.log2^d*B :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
      _ = 2*C*n.log2^d*A + 2*C*n.log2^d*(3*B) := by ring
      _ ≤ 2*C*n.log2^d*A + 2*C*n.log2^d*(2*A) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hsize) _
      _ = _ := by ring
  · calc
      _ ≤ 2*(2*C*n.log2^d*A) + 6*C*n.log2^d*B :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
      _ = 4*C*n.log2^d*A + 2*C*n.log2^d*(3*B) := by ring
      _ ≤ 4*C*n.log2^d*A + 2*C*n.log2^d*A :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h₃) _
      _ = _ := by ring

/-- The all-size bound costs a factor of six, independently of d. -/
theorem transfer_two (hp : Dyadic V C d) (hc : 1 ≤ C) (hd : 1 ≤ d)
    (hs : SpliceTwo V) (n : ℕ) (hn : 1 ≤ n) :
    V n ≤ 6*C*n.log2^d*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 1
    · subst n
      have hz := hp 0
      rw [Nat.pow_zero,Nat.zero_pow hd] at hz
      omega
    obtain ⟨A,B,heq,ha,hb,hcost⟩ := grid_balance hp hc hd hs (show 2 ≤ n by omega)
    by_cases hz : B = 0
    · have heA : A = n := by omega
      rw [heA] at hcost
      omega
    have hlog : (2*B).log2 ≤ n.log2 :=
      (Nat.le_log2 (by omega : n ≠ 0)).mpr
        ((Nat.log2_self_le (by omega : 2*B ≠ 0)).trans (by omega))
    rw [Nat.log2_two_mul hz] at hlog
    have hB := absorb (by omega : 1 ≤ 6*C) hd
      (ih B (by omega) (by omega)) (show B.log2 < n.log2 from hlog)
    calc
      V n = V (A+B) := congrArg V heq
      _ ≤ 2 * V A + 2 * V B + 2*B := hs A B (by omega) (by omega)
      _ = 2 * V A + (2 * V B + 2*B) := Nat.add_assoc _ _ _
      _ ≤ 2 * V A + 2*(6*C*n.log2^d*B) := Nat.add_le_add_left hB _
      _ = (2 * V A + 6*C*n.log2^d*B) + 6*C*n.log2^d*B := by ring
      _ ≤ 6*C*n.log2^d*A + 6*C*n.log2^d*B := Nat.add_le_add_right hcost _
      _ = 6*C*n.log2^d*(A+B) := by ring
      _ = _ := by rw [← heq]

theorem dyadic_to_all (hp : Dyadic V C d) (hc : 1 ≤ C) (hd : 1 ≤ d)
    (hs : Splice V) (n : ℕ) (hn : 1 ≤ n) :
    V n ≤ 6*C*n.log2^d*n :=
  transfer_two hp hc hd hs.loose n hn

theorem doubled_to_all (hp : Dyadic (fun n => 2*V n) C d) (hc : 1 ≤ C) (hd : 1 ≤ d)
    (hs : Splice V) (n : ℕ) (hn : 1 ≤ n) :
    V n ≤ 3*C*n.log2^d*n := by
  have h := transfer_two hp hc hd hs.twice n hn
  rw [show 6*C*n.log2^d*n = 2*(3*C*n.log2^d*n) by ring] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

end JJLk.C4
