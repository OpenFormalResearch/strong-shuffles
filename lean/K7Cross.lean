module
public import K6Law
public import K0Post
public import K7Test
public import K4Hyper
public import K6Program
public import K0Pull

@[expose] public section
noncomputable section
namespace JJLk.C7
open Finset Equiv
variable {A B : ℕ} (h : B ≤ A) (t : Fin B → Bool)

def gateP (i : Fin B) : Perm (Fin A ⊕ Fin B) :=
  if t i then swap (.inl (Fin.castLE h i)) (.inr i) else Equiv.refl _

noncomputable def rectP : List (Fin B) → Perm (Fin A ⊕ Fin B)
  | [] => Equiv.refl _
  | i::L => (gateP h t i).trans (rectP L)

theorem runP (L : List (Fin B)) (x : Fin A ⊕ Fin B) :
    L.foldl (fun y i => C6.gate (.inl (Fin.castLE h i)) (.inr i) (t i) y) x =
    rectP h t L x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons,ih]
    cases ht : t i <;> simp [rectP,gateP,C6.gate,ht]

theorem invP (L : List (Fin B)) (hn : L.Nodup) (j : Fin B) :
    (rectP h t L).symm (.inr j) =
    if j ∈ L ∧ t j then .inl (Fin.castLE h j) else .inr j := by
  induction L with
  | nil => simp [rectP]
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    rw [rectP,Equiv.symm_trans_apply,ih hl]
    by_cases he : j = i
    · subst j
      cases ht : t i <;> simp [gateP,ht,hi]
    · have hc : Fin.castLE h j ≠ Fin.castLE h i := fun e => he (Fin.ext (congrArg (@Fin.val A) e))
      have h1 : (Sum.inl (Fin.castLE h j) : Fin A ⊕ Fin B) ≠ Sum.inl (Fin.castLE h i) := by simp [hc]
      have h2 : (Sum.inl (Fin.castLE h j) : Fin A ⊕ Fin B) ≠ Sum.inr i := by simp
      have h3 : (Sum.inr j : Fin A ⊕ Fin B) ≠ Sum.inl (Fin.castLE h i) := by simp
      have h4 : (Sum.inr j : Fin A ⊕ Fin B) ≠ Sum.inr i := by simp [he]
      cases ht : t i <;> simp [gateP,ht,he,apply_ite,swap_apply_of_ne_of_ne h1 h2,
        swap_apply_of_ne_of_ne h3 h4]

theorem countP :
    ((C6.leftSet (Fin A) (Fin B)).image (rectP h t univ.toList)).toRight.card = hits t := by
  have e : ((C6.leftSet (Fin A) (Fin B)).image (rectP h t univ.toList)).toRight =
      univ.filter (fun j => t j = true) := by
    ext j
    rw [mem_toRight,C6.image_mem,invP _ _ _ (nodup_toList _)]
    cases ht : t j <;> simp [C6.leftSet,ht]
  rw [e,hits,Finset.card_eq_sum_ones,sum_filter]
  exact sum_congr rfl fun j _ => by cases t j <;> rfl

def rectShuffle (p : Fin B → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    C0.Shuffle (Fin A ⊕ Fin B) (Fin B → Bool) where
  w := mass p
  perm s := rectP h s univ.toList
  nonneg := mass_nonneg p hp
  norm := mass_sum p

def rectNet (p : Fin B → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    C6.Net (rectShuffle h p hp).w (rectShuffle h p hp).perm where
  gates := Fin B
  enum := inferInstance
  bits := Equiv.refl _
  rate := p
  valid := hp
  a i := Sum.inl (Fin.castLE h i)
  b := Sum.inr
  distinct _ := by simp
  order := univ.toList
  once := nodup_toList _
  covers _ := by simp
  law _ := rfl
  run t x := runP h t _ x

theorem rectangular (A B : ℕ) (h : B ≤ A) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : C0.Shuffle (Fin A ⊕ Fin B) Ω) (N : C6.Net P.w P.perm),
      N.cost = B ∧ ∀ f : ℕ → ℝ,
        (∑ z, P.w z * f (((C6.leftSet (Fin A) (Fin B)).image (P.perm z)).toRight.card)) =
        ∑ π, C6.mass (Fin A ⊕ Fin B) π * f (((C6.leftSet (Fin A) (Fin B)).image π).toRight.card) := by
  obtain ⟨p,hp,hl⟩ := exact_expect h
  have hv : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => ⟨(hp i).1.le,(hp i).2.le⟩
  refine ⟨Fin B → Bool,inferInstance,rectShuffle h p hv,rectNet h p hv,
    by simp [rectNet,C6.Net.cost],fun f => ?_⟩
  let obs (π : Perm (Fin A ⊕ Fin B)) := ((C6.leftSet (Fin A) (Fin B)).image π).toRight.card
  have hb (π : Perm (Fin A ⊕ Fin B)) : obs π ≤ B := by
    simpa using card_le_univ ((C6.leftSet (Fin A) (Fin B)).image π).toRight
  simp only [rectShuffle,countP]
  rw [hl f,expect_fibre (C6.mass _) obs hb f]
  apply sum_congr rfl
  intro j _
  have he : (A+B).choose A = (A+B).choose B := by
    simpa using (Nat.choose_symm (show A ≤ A+B by omega)).symm
  simp only [obs,C4.rectangular_law,Fintype.card_fin,he,hyper,weight,total]

end JJLk.C7
