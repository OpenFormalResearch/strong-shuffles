module
public import K4Grid

/-!
All-size deterministic consequences. The principal fixed_order result
uses only the dyadic first-order sweep cost, the halving construction
costs, and the two-block splice at the requested order. All statements
remain conditional on the corresponding shuffle constructions.
-/

@[expose] public section
namespace JJLk.C4

variable {S U : ℕ → ℕ → ℕ} {C c : ℕ}

/-- The ordinary butterfly costs one new parallel matching per bit. -/
structure FirstCost (V : ℕ → ℕ) : Prop where
  one : V 1 = 0
  matchings : ∀ a : ℕ, V (2^(a+1)) ≤ 2*V (2^a) + 2^a

theorem FirstCost.dyadic {V : ℕ → ℕ} (h : FirstCost V) :
    Dyadic V 1 1 := by
  apply sum_steps (d := 0) h.one
  intro a
  refine (h.matchings a).trans (Nat.add_le_add_left ?_ _)
  rw [Nat.pow_zero,Nat.one_mul,Nat.pow_add_one']
  omega

theorem order_one {parent : ℕ → ℕ} (h1 : FirstCost (U 1))
    (hstep : ∀ k : ℕ, 1 < k → StepCost (S k) (U (parent k)) (U k) 1) :
    OrderCost S U parent 1 1 1 := by
  refine ⟨?_,hstep⟩
  intro k hk hlo
  have he : k = 1 := by omega
  rw [he]
  exact h1.dyadic

/-- The predecessor version gives the exponent 2k−1. -/
theorem baseline (h1 : FirstCost (U 1))
    (hstep : ∀ j : ℕ, 1 < j → StepCost (S j) (U (j-1)) (U j) 1)
    (k : ℕ) (hk : 1 ≤ k) (hs : Splice (U k)) (n : ℕ) (hn : 1 ≤ n) :
    U k n ≤ 6*2^k*n.log2^(2*k-1)*n := by
  have hc := order_one (parent := fun j => j-1) h1 hstep
  have hd := predecessor_dyadic hc k hk
  have he : (1+1)*2^(k-1) = 2^k := by
    calc
      _ = 2^(k-1+1) := Nat.pow_add_one'.symm
      _ = _ := by rw [show k-1+1 = k by omega]
  rw [he] at hd
  exact dyadic_to_all hd (Nat.two_pow_pos k) (by omega) hs n hn

/-- The halving construction, allowing general constant per-wire costs. -/
theorem halving_all (hc : OrderCost S U (fun k => k/2) 1 C c)
    (hcpos : 1 ≤ C+c) (k : ℕ) (hk : 1 ≤ k) (hs : Splice (U k))
    (n : ℕ) (hn : 1 ≤ n) :
    U k n ≤ 6*((C+c)*k)*n.log2^(2*k.log2+1)*n := by
  have hpos : 1 ≤ (C+c)*k := Nat.mul_le_mul hcpos hk
  exact dyadic_to_all (halving_linear hc k hk) hpos (by omega) hs n hn

/-- With exactly one additional swap per position available in S,
the all-size coefficient is at most 12k. -/
theorem fixed_order (h1 : FirstCost (U 1))
    (hstep : ∀ j : ℕ, 1 < j → StepCost (S j) (U (j/2)) (U j) 1)
    (k : ℕ) (hk : 1 ≤ k) (hs : Splice (U k)) (n : ℕ) (hn : 1 ≤ n) :
    U k n ≤ 12*k*n.log2^(2*k.log2+1)*n := by
  have hc := order_one (parent := fun j => j/2) h1 hstep
  calc
    _ ≤ 6*((1+1)*k)*n.log2^(2*k.log2+1)*n := halving_all hc (by decide) k hk hs n hn
    _ = _ := by ring

/-- If orders through three have linear logarithmic dyadic estimates,
the exponent drops by two from order four onward. -/
theorem with_three (hc : OrderCost S U (fun k => k/2) 3 C c)
    (hcpos : 1 ≤ C+c) (k : ℕ) (hk : 1 ≤ k) (hs : Splice (U k))
    (n : ℕ) (hn : 1 ≤ n) :
    U k n ≤ 6*((C+c)*2^(k.log2-1))*n.log2^(2*(k.log2-1)+1)*n := by
  have hpos : 1 ≤ (C+c)*2^(k.log2-1) := Nat.mul_le_mul hcpos (Nat.two_pow_pos _)
  exact dyadic_to_all (halving_from_three hc k hk) hpos (by omega) hs n hn

end JJLk.C4
