module
public import JPBase
public import Mathlib.Tactic.GCongr

/-! The grid construction: cost of the auxiliary programs, with the cost
of the recursive calls left explicit. -/
@[expose] public section
namespace JJLk.Pair

private theorem square_dyadic (a : ℕ) (ha : 4 ≤ a) : a^2 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
      rw [pow_succ 2 a]
      nlinarith [Nat.mul_le_mul_left 2 ih]

/-- The residual two-point term fits in one copy of the row logarithm.
Only the displayed numerical bounds on the component programs are used. -/
theorem grid_count (a b m n u v r s t : ℕ) (ha : 4 ≤ a) (hab : 4*a ≤ b)
    (hm : m = 2^a) (hn : n = 2^b) (hv : v ≤ a*m) (hr : r ≤ a^3*m)
    (hs : s ≤ b*n) (ht : t ≤ 2*b*n) :
    m*u + (n*(v+m)+m^2*r) + m*s + n*v + (n*m + m*t) ≤
      m*u + 6*(a+b)*(m*n) := by
  have ha2 : a^2 ≤ m := hm.symm ▸ square_dyadic a ha
  have hm3 : m^3 ≤ n := by
    rw [hm, hn, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hres : m^2*r ≤ a*(m*n) := by
    calc
      m^2*r ≤ m^2*(a^3*m) := Nat.mul_le_mul_left _ hr
      _ = (a*m)*(a^2*m^2) := by ring
      _ ≤ (a*m)*(m*m^2) := by gcongr
      _ = (a*m)*m^3 := by ring
      _ ≤ (a*m)*n := Nat.mul_le_mul_left _ hm3
      _ = a*(m*n) := by ring
  calc
    _ ≤ m*u + (n*(a*m+m)+a*(m*n)) + m*(b*n) + n*(a*m) + (n*m + m*(2*b*n)) := by
      gcongr
    _ = m*u + (3*a+3*b+2)*(m*n) := by ring
    _ ≤ m*u + 6*(a+b)*(m*n) := by
      gcongr
      omega

end JJLk.Pair
