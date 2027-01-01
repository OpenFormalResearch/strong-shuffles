module
public import JPAlgebra

/-! Realizing a fixed permutation by a physical program. The weights
on the full bit space are retained even when some bits have rate one. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair.Prog
open Equiv Finset
variable {M : Type} [DecidableEq M]

def Realizes (Q : Prog M) (e : Perm M) : Prop :=
  ∀ t, Q.w t ≠ 0 → Q.σ t = e

private def noGates (M : Type) [DecidableEq M] : Prog M where
  Ω := Empty → Bool
  w := fun _ => 1
  σ := fun _ => Equiv.refl M
  net :=
    { gates := Empty
      enum := inferInstance
      bits := Equiv.refl _
      rate := Empty.elim
      valid := fun g => g.elim
      a := Empty.elim
      b := Empty.elim
      distinct := fun g => g.elim
      order := []
      once := List.nodup_nil
      covers := fun g => g.elim
      law := fun _ => by simp
      run := fun _ _ => rfl }

private def forceSwap (a b : M) (hab : a ≠ b) : Prog M where
  Ω := Unit → Bool
  w := fun t => C6.coin 1 (t ())
  σ := fun t => if t () then Equiv.swap a b else Equiv.refl M
  net :=
    { gates := Unit
      enum := inferInstance
      bits := Equiv.refl _
      rate := fun _ => 1
      valid := fun _ => ⟨zero_le_one, le_rfl⟩
      a := fun _ => a
      b := fun _ => b
      distinct := fun _ => hab
      order := [()]
      once := by simp
      covers := by simp
      law := fun _ => by simp
      run := fun t x => by cases h : t () <;> simp [C6.gate, h] }

private theorem forceSwap_realizes {a b : M} (hab : a ≠ b) :
    (forceSwap a b hab).Realizes (Equiv.swap a b) := by
  intro t ht
  change C6.coin 1 (t ()) ≠ 0 at ht
  change (if t () then Equiv.swap a b else Equiv.refl M) = Equiv.swap a b
  cases h : t () <;> simp [C6.coin, h] at ht ⊢

theorem Realizes.next {P Q : Prog M} {d e : Perm M} (hp : P.Realizes d) (hq : Q.Realizes e) :
    (P.next Q).Realizes (d.trans e) := by
  rintro ⟨i, j⟩ hij
  change P.w i * Q.w j ≠ 0 at hij
  change (P.σ i).trans (Q.σ j) = _
  rw [hp i (left_ne_zero_of_mul hij), hq j (right_ne_zero_of_mul hij)]

private theorem realizes_on (s : Finset M) (e : Perm M) (he : ∀ x ∉ s, e x = x) :
    ∃ Q : Prog M, Q.cost ≤ s.card ∧ Q.Realizes e := by
  induction s using Finset.induction_on generalizing e with
  | empty =>
    refine ⟨noGates M, le_rfl, ?_⟩
    intro _ _
    exact Equiv.ext fun x => (he x (notMem_empty _)).symm
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha]
    by_cases h : e a = a
    · obtain ⟨Q, hc, hQ⟩ := ih e (by
        intro x hx
        by_cases hxa : x = a
        · exact hxa.symm ▸ h
        · exact he x (by simp [hxa, hx]))
      exact ⟨Q, hc.trans (Nat.le_succ _), hQ⟩
    let d := e.trans (Equiv.swap a (e a))
    have hd (x : M) (hx : x ∉ s) : d x = x := by
      by_cases hxa : x = a
      · subst x
        simp [d]
      have hf := he x (by simp [hxa, hx])
      have hxe : x ≠ e a := fun h' => hxa (e.injective (hf.trans h'))
      simp [d, hf, Equiv.swap_apply_of_ne_of_ne hxa hxe]
    obtain ⟨Q, hc, hQ⟩ := ih d hd
    refine ⟨Q.next (forceSwap a (e a) (Ne.symm h)), ?_, ?_⟩
    · rw [next_cost]
      exact Nat.add_le_add_right hc 1
    · have hde : d.trans (Equiv.swap a (e a)) = e := by ext x; simp [d]
      exact (congrArg (Realizes _) hde).mp (hQ.next (forceSwap_realizes (Ne.symm h)))

theorem exists_realizes [Fintype M] (e : Perm M) :
    ∃ Q : Prog M, Q.cost ≤ Fintype.card M ∧ Q.Realizes e := by
  rw [← card_univ]
  exact realizes_on univ e (by simp)

theorem Realizes.expect {Q : Prog M} {e : Perm M} (h : Q.Realizes e)
    (f : Perm M → ℝ) : C6.expect Q.w (fun t => f (Q.σ t)) = f e := by
  unfold C6.expect
  calc
    _ = ∑ t, Q.w t * f e := by
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : Q.w t = 0
      · simp [ht]
      · exact congrArg (fun d => Q.w t * f d) (h t ht)
    _ = f e := by rw [← sum_mul, Q.net.norm, one_mul]

theorem Realizes.next_one [Fintype M] {Q : Prog M} {e : Perm M} (h : Q.Realizes e)
    (P : Prog M) (x a : M) : (P.next Q).one x a = P.one x (e.symm a) := by
  have hh (s : M) : Q.one s a = if e s = a then 1 else 0 :=
    h.expect (fun d => if d s = a then 1 else 0)
  rw [Prog.next_one]
  simp [hh, ← e.eq_symm_apply, mul_ite]

theorem Realizes.next_two {Q : Prog M} {e : Perm M} (h : Q.Realizes e)
    (P : Prog M) (x y a b : M) : (P.next Q).two x y a b = P.two x y (e.symm a) (e.symm b) := by
  rw [Prog.next_two_push]
  exact h.expect (fun d => P.two x y (d.symm a) (d.symm b))

end JJLk.Pair.Prog
