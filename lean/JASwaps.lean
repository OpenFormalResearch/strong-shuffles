module
public import JANet

/-! A physical matching with arbitrary common bias and its evaluation rules. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open DisjointLayer

/-- One independent lazy transposition for each pair, with no additional gates.
The index and site types may be empty. -/
theorem exists_swaps {I E : Type} [Fintype I] [DecidableEq E]
    (u v : I → E) (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ i j, u i ≠ v j) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ Q : Prog E, Swaps u v p Q := by
  classical
  let a : I ⊕ I → E := Sum.elim u v
  have ha : Function.Injective a := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (hu h)
    · exact (hd i j h).elim
    · exact (hd j i h.symm).elim
    · exact congrArg Sum.inr (hv h)
  let Q := program a ha p hp hp'
  have left (t : I → Bool) (i : I) : act a t (u i) = if t i then v i else u i := by
    rw [show u i = a (.inl i) from rfl, act_on a ha]
    cases h : t i <;> simp [C1.partner, h, a]
  have right (t : I → Bool) (i : I) : act a t (v i) = if t i then u i else v i := by
    rw [show v i = a (.inr i) from rfl, act_on a ha]
    cases h : t i <;> simp [C1.partner, h, a]
  refine ⟨Q, ?_⟩
  constructor
  · exact Q.net.cost_card
  · intro t
    rfl
  · intro t x hx hy
    apply act_off a t x
    rintro (i|i)
    · exact hx i
    · exact hy i
  · intro f i
    change C6.expect (weight p) (fun t => f (act a t (u i))) = _
    simp only [left]
    exact test_one p i (fun b => f (if b then v i else u i))
  · intro f i j hij
    change C6.expect (weight p) (fun t => f (act a t (u i)) (act a t (u j))) = _
    simp only [left]
    exact test_two p hij (fun x y => f (if x then v i else u i) (if y then v j else u j))
  · intro f i
    change C6.expect (weight p) (fun t => f (act a t (u i)) (act a t (u i))) = _
    simp only [left]
    exact test_one p i (fun x => f (if x then v i else u i) (if x then v i else u i))
  · intro f i j hij
    change C6.expect (weight p) (fun t => f (act a t (u i)) (act a t (v j))) = _
    simp only [left, right]
    exact test_two p hij (fun x y => f (if x then v i else u i) (if y then u j else v j))
  · intro f i
    change C6.expect (weight p) (fun t => f (act a t (u i)) (act a t (v i))) = _
    simp only [left, right]
    exact test_one p i (fun x => f (if x then v i else u i) (if x then u i else v i))
  · intro f i
    change C6.expect (weight p) (fun t => f (act a t (v i))) = _
    simp only [right]
    exact test_one p i (fun b => f (if b then u i else v i))
  · intro f i j hij
    change C6.expect (weight p) (fun t => f (act a t (v i)) (act a t (u j))) = _
    simp only [right, left]
    exact test_two p hij (fun x y => f (if x then u i else v i) (if y then v j else u j))
  · intro f i
    change C6.expect (weight p) (fun t => f (act a t (v i)) (act a t (u i))) = _
    simp only [right, left]
    exact test_one p i (fun x => f (if x then u i else v i) (if x then v i else u i))
  · intro f i j hij
    change C6.expect (weight p) (fun t => f (act a t (v i)) (act a t (v j))) = _
    simp only [right]
    exact test_two p hij (fun x y => f (if x then u i else v i) (if y then u j else v j))
  · intro f i
    change C6.expect (weight p) (fun t => f (act a t (v i)) (act a t (v i))) = _
    simp only [right]
    exact test_one p i (fun x => f (if x then u i else v i) (if x then u i else v i))

end JJLk.Pair
