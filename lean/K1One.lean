module
public import K6Law
public import K0Post
public import K1Arena
public import K0Pull
public import K6Program

/-! First-order red-set uniformity by one perfect matching of fair switches. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset Equiv
variable {I : Type}

def partner (t : I → Bool) : I ⊕ I → I ⊕ I
  | .inl i => if t i then .inr i else .inl i
  | .inr i => if t i then .inl i else .inr i

theorem partner_twice (t : I → Bool) (x : I ⊕ I) : partner t (partner t x) = x := by
  rcases x with i | i <;> cases h : t i <;> simp [partner,h]

def onePerm (t : I → Bool) : Perm (I ⊕ I) :=
  ⟨partner t,partner t,partner_twice t,partner_twice t⟩

def opposite (I : Type) : Perm (I → Bool) :=
  ⟨fun t i => !(t i),fun t i => !(t i),by intro t; simp,by intro t; simp⟩

theorem opposite_perm (t : I → Bool) :
    onePerm (opposite I t) = (sumComm I I).trans (onePerm t) := by
  ext x
  rcases x with i | i <;> cases h : t i <;> simp [partner,h,opposite,onePerm]

variable [DecidableEq I]

def jump (t : I → Bool) (x : I ⊕ I) (i : I) :=
  C6.gate (Sum.inl i) (Sum.inr i) (t i) x

theorem run_matching (t : I → Bool) (L : List I) (hn : L.Nodup)
    (x : I ⊕ I) : L.foldl (jump t) x =
      if Sum.elim id id x ∈ L then partner t x else x := by
  induction L generalizing x with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    rw [List.foldl_cons,ih hl]
    rcases x with j | j
    · by_cases he : j = i
      · subst j
        cases ht : t i <;> simp [jump,C6.gate,partner,ht,hi]
      · have h1 : (Sum.inl j : I ⊕ I) ≠ Sum.inl i := by simp [he]
        have h2 : (Sum.inl j : I ⊕ I) ≠ Sum.inr i := by simp
        simp [jump,C6.gate,swap_apply_of_ne_of_ne h1 h2,he]
    · by_cases he : j = i
      · subst j
        cases ht : t i <;> simp [jump,C6.gate,partner,ht,hi]
      · have h1 : (Sum.inr j : I ⊕ I) ≠ Sum.inl i := by simp
        have h2 : (Sum.inr j : I ⊕ I) ≠ Sum.inr i := by simp [he]
        simp [jump,C6.gate,swap_apply_of_ne_of_ne h1 h2,he]

variable [Fintype I]

def oneShuffle (I : Type) [Fintype I] [DecidableEq I] : C0.Shuffle (I ⊕ I) (I → Bool) where
  w _ := (1/2)^Fintype.card I
  perm := onePerm
  nonneg _ := pow_nonneg (by norm_num) _
  norm := fair_sum I

def oneNet (I : Type) [Fintype I] [DecidableEq I] :
    C6.Net (oneShuffle I).w (oneShuffle I).perm where
  gates := I
  enum := inferInstance
  bits := Equiv.refl _
  rate _ := 1/2
  valid _ := by norm_num
  a := Sum.inl
  b := Sum.inr
  distinct _ := by simp
  order := (univ : Finset I).toList
  once := nodup_toList _
  covers _ := by simp
  law t := by
    have h (b : Bool) : C6.coin (1/2) b = 1/2 := by cases b <;> norm_num [C6.coin]
    simp only [oneShuffle,h,prod_const,card_univ]
  run t x := by
    change (univ : Finset I).toList.foldl (jump t) x = partner t x
    rw [run_matching _ _ (nodup_toList _)]
    simp

theorem oneNet_cost (I : Type) [Fintype I] [DecidableEq I] :
    (oneNet I).cost = Fintype.card I := by simp [oneNet,C6.Net.cost]

theorem flip_input (x : I ⊕ I) :
    (sumComm I I).symm x ∈ C6.leftSet I I ↔ x ∉ C6.leftSet I I := by
  cases x <;> simp [C6.leftSet]

theorem one_chance {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (σ : Ω → Perm (I ⊕ I))
    (hn : (∑ t, w t) = 1) (e : Perm Ω)
    (hw : ∀ t, w (e t) = w t)
    (he : ∀ t, σ (e t) = (sumComm I I).trans (σ t)) (x : I ⊕ I) :
    (∑ t, w t * (if {x} ⊆ (C6.leftSet I I).image (σ t) then (1:ℝ) else 0)) = 1/2 := by
  let f (t : Ω) := w t * (if {x} ⊆ (C6.leftSet I I).image (σ t) then (1:ℝ) else 0)
  have h (t : Ω) : f t + f (e t) = w t := by
    simp only [f,hw,he,singleton_subset_iff,C6.image_mem,Equiv.symm_trans_apply,flip_input]
    by_cases hm : (σ t).symm x ∈ C6.leftSet I I <;> simp [hm]
  have hh : (∑ t, f t) + (∑ t, f (e t)) = 1 := by
    rw [← sum_add_distrib]
    simp only [h,hn]
  rw [Equiv.sum_comp e f] at hh
  change (∑ t, f t) = 1/2
  linarith

theorem one_SK (I : Type) [Fintype I] [DecidableEq I] :
    C6.SK 1 (C6.leftSet I I) (oneShuffle I).w (oneShuffle I).perm := by
  intro T ht
  by_cases h : T.card = 0
  · have ht0 := card_eq_zero.mp h
    simp [ht0,(oneShuffle I).norm,C6.mass_sum]
  · obtain ⟨x,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    have hl := one_chance (oneShuffle I).w (oneShuffle I).perm
      (oneShuffle I).norm (opposite I) (fun _ => rfl) opposite_perm x
    have hr := one_chance (C6.mass (I ⊕ I)) id (C6.mass_sum _)
      (C6.before (sumComm I I)) (fun _ => rfl) (fun _ => rfl) x
    exact hl.trans hr.symm

theorem one (I : Type) [Fintype I] [DecidableEq I] :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : C0.Shuffle (I ⊕ I) Ω) (N : C6.Net P.w P.perm),
      N.cost ≤ Fintype.card I ∧ C6.SK 1 (C6.leftSet I I) P.w P.perm :=
  ⟨I → Bool, inferInstance, oneShuffle I, oneNet I, (oneNet_cost I).le, one_SK I⟩

end JJLk.C1
