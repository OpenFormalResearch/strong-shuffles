module
public import JMCore
public import JASpec

/-! The diagonal and vertical layers of the matching recursion. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Match
open Equiv Finset
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Vertical (V : Prog (Bool × I)) : Prop :=
  Swaps (fun i : I => (false,i)) (fun i : I => (true,i)) (1/2) V

abbrev Diagonal (p : ℝ) (D : Prog (Bool × Bool × I)) : Prop :=
  Swaps (fun i : I => (false,true,i)) (fun i : I => (true,false,i)) p D

/-- For either input edge, a successful diagonal gate maps its endpoints
to the prescribed edge inside one side, in the indicated order. -/
theorem diagonal_test {D : Prog (Bool × Bool × I)} {p : ℝ} (hD : Diagonal p D)
    (F : (Bool × Bool × I) → (Bool × Bool × I) → ℝ) (s : Bool) (i : I) :
    C6.expect D.w (fun t => F (D.σ t (false,s,i)) (D.σ t (true,s,i))) =
      (1-p) * F (false,s,i) (true,s,i) + p * F (s,false,i) (s,true,i) := by
  cases s
  · have h (t : D.Ω) : D.σ t (false,false,i) = (false,false,i) :=
      hD.fixed t _ (by simp) (by simp)
    simp only [h]
    exact hD.vOne (F (false,false,i)) i
  · have h (t : D.Ω) : D.σ t (true,true,i) = (true,true,i) :=
      hD.fixed t _ (by simp) (by simp)
    simp only [h]
    exact hD.uOne (fun x => F x (true,true,i)) i

def IndexOne (P : Prog (Bool × I)) : Prop :=
  ∀ x i, P.one x (false,i) + P.one x (true,i) = (Fintype.card I : ℝ)⁻¹

theorem prefix_index (D P : Prog (Bool × I)) (hP : IndexOne P) :
    IndexOne (D.next P) := by
  intro x i
  rw [one_forward, one_forward]
  have h := C6.expect_const D.net.norm (Fintype.card I : ℝ)⁻¹
  refine Eq.trans ?_ h
  conv_rhs =>
    arg 2
    ext t
    rw [← hP (D.σ t x) i]
  simp only [C6.expect, mul_add, sum_add_distrib]

theorem finish_one {P V : Prog (Bool × I)} (hP : IndexOne P) (hV : Vertical V) :
    (P.next V).One := by
  rintro x ⟨s,i⟩
  rw [one_backward]
  simp only [hV.symm, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
  have h := hP x i
  cases s
  · rw [hV.uOne (P.one x) i, ← h]
    ring
  · rw [hV.vOne (P.one x) i, ← h]
    ring

structure Balanced (F : (Bool × I) → (Bool × I) → ℝ) (c : ℝ) : Prop where
  lr : ∀ i j, F (false,i) (true,j) = c
  rl : ∀ i j, F (true,i) (false,j) = c
  sides : ∀ i j, i ≠ j → F (false,i) (false,j) + F (true,i) (true,j) = 2*c

/-- The vertical fair gates average four cells at distinct indices and
only the two cross cells at a common index. -/
theorem finish_adj {V : Prog (Bool × I)} (hV : Vertical V)
    {F : (Bool × I) → (Bool × I) → ℝ} {c : ℝ} (hF : Balanced F c)
    (a b : Bool × I) (hne : a ≠ b) : V.push F a b = c := by
  rcases a with ⟨s,i⟩
  rcases b with ⟨t,j⟩
  by_cases hij : i = j
  · subst j
    cases s <;> cases t
    · exact (hne rfl).elim
    · rw [hV.uvSame, hF.lr, hF.rl]
      ring
    · rw [hV.vuSame, hF.rl, hF.lr]
      ring
    · exact (hne rfl).elim
  · have hs := hF.sides i j hij
    cases s <;> cases t
    · rw [hV.uu F hij, hF.lr, hF.rl]
      linarith
    · rw [hV.uv F hij, hF.lr, hF.rl]
      linarith
    · rw [hV.vu F hij, hF.lr, hF.rl]
      linarith
    · rw [hV.vv F hij, hF.lr, hF.rl]
      linarith

theorem base {V : Prog (Bool × Fin 1)} (hV : Vertical V) : Good V := by
  constructor
  · rintro ⟨s,i⟩ ⟨t,j⟩
    have hij : j = i := Subsingleton.elim _ _
    subst j
    unfold Prog.one
    cases s
    · rw [hV.uOne (fun x => if x = (t,i) then 1 else 0) i]
      cases t <;> norm_num
    · rw [hV.vOne (fun x => if x = (t,i) then 1 else 0) i]
      cases t <;> norm_num
  · rintro i ⟨s,j⟩ ⟨t,k⟩ hne
    have hj : j = i := Subsingleton.elim _ _
    have hk : k = i := Subsingleton.elim _ _
    subst j k
    let F := fun x y : Bool × Fin 1 =>
      (if x = (s,i) ∧ y = (t,i) then (1:ℝ) else 0) +
      (if y = (s,i) ∧ x = (t,i) then (1:ℝ) else 0)
    have he : adj V (false,i) (true,i) (s,i) (t,i) = V.push F (false,i) (true,i) := by
      simp only [adj, Prog.two, Prog.push, hV.symm, C6.expect, F, mul_add, sum_add_distrib]
    rw [he, hV.uvSame]
    cases s <;> cases t
    · exact (hne rfl).elim
    · norm_num [F,target]
    · norm_num [F,target]
    · exact (hne rfl).elim

end JJLk.Pair.Match
