module
public import JPBase

/-! Evaluation rules for one layer of disjoint lazy transpositions. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair

/-- The layer acts on the pairs `(u i,v i)`. A fresh coin of bias `p` is used
for each pair. These properties record all single- and double-site tests. -/
structure Swaps {I E : Type} [Fintype I] [DecidableEq E]
    (u v : I → E) (p : ℝ) (Q : Prog E) : Prop where
  cost : Q.cost = Fintype.card I
  symm : ∀ t, (Q.σ t).symm = Q.σ t
  fixed : ∀ (t : Q.Ω) (x : E), (∀ i, x ≠ u i) → (∀ i, x ≠ v i) → Q.σ t x = x
  uOne : ∀ (f : E → ℝ) i, C6.expect Q.w (fun t => f (Q.σ t (u i))) =
    (1-p)*f (u i) + p*f (v i)
  uu : ∀ (f : E → E → ℝ) {i j : I}, i ≠ j → Q.push f (u i) (u j) =
    (1-p)*(1-p)*f (u i) (u j) + (1-p)*p*f (u i) (v j) +
    p*(1-p)*f (v i) (u j) + p*p*f (v i) (v j)
  uuSame : ∀ (f : E → E → ℝ) (i : I), Q.push f (u i) (u i) =
    (1-p)*f (u i) (u i) + p*f (v i) (v i)
  uv : ∀ (f : E → E → ℝ) {i j : I}, i ≠ j → Q.push f (u i) (v j) =
    (1-p)*(1-p)*f (u i) (v j) + (1-p)*p*f (u i) (u j) +
    p*(1-p)*f (v i) (v j) + p*p*f (v i) (u j)
  uvSame : ∀ (f : E → E → ℝ) (i : I), Q.push f (u i) (v i) =
    (1-p)*f (u i) (v i) + p*f (v i) (u i)
  vOne : ∀ (f : E → ℝ) i, C6.expect Q.w (fun t => f (Q.σ t (v i))) =
    (1-p)*f (v i) + p*f (u i)
  vu : ∀ (f : E → E → ℝ) {i j : I}, i ≠ j → Q.push f (v i) (u j) =
    (1-p)*(1-p)*f (v i) (u j) + (1-p)*p*f (v i) (v j) +
    p*(1-p)*f (u i) (u j) + p*p*f (u i) (v j)
  vuSame : ∀ (f : E → E → ℝ) (i : I), Q.push f (v i) (u i) =
    (1-p)*f (v i) (u i) + p*f (u i) (v i)
  vv : ∀ (f : E → E → ℝ) {i j : I}, i ≠ j → Q.push f (v i) (v j) =
    (1-p)*(1-p)*f (v i) (v j) + (1-p)*p*f (v i) (u j) +
    p*(1-p)*f (u i) (v j) + p*p*f (u i) (u j)
  vvSame : ∀ (f : E → E → ℝ) (i : I), Q.push f (v i) (v i) =
    (1-p)*f (v i) (v i) + p*f (u i) (u i)
end JJLk.Pair
