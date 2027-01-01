module
public import JPAlgebra

/-! Common-row indicator and the two-by-two mass of a transported indicator. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair

variable {M : Type}

/-- The two sites start in the same row. -/
def stripe (x y : Bool × M) : ℝ := if x.1 = y.1 then 1 else 0

/-- Include all four ordered site pairs, even when the columns coincide. -/
def blockMass [DecidableEq M] (P : Prog (Bool × M)) (u v : M) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, P.push stripe (s,u) (t,v)

end JJLk.Pair
