module
public import K0Cost
public import K4Tail
public import K3Rect
public import K7Cross
public import Mathlib.Data.Nat.Find

/-! Minimal gate costs for finite, exactly realizable laws. -/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Equiv Finset
variable {k n a b c : ℕ}

def least (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ c, P c then Nat.find h else 0

theorem least_spec {P : ℕ → Prop} (h : ∃ c, P c) : P (least P) := by
  classical
  unfold least
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem least_le {P : ℕ → Prop} (h : P c) : least P ≤ c := by
  classical
  have he : ∃ t, P t := ⟨c,h⟩
  unfold least
  rw [dite_eq_left he]
  exact Nat.find_min' he h

abbrev U (k n : ℕ) := least (ordered k (Fin n))
abbrev S (k n : ℕ) := least (red k (C6.leftSet (Fin (n/2)) (Fin (n/2))))

theorem U_one (k : ℕ) : U k 1 = 0 := Nat.eq_zero_of_le_zero (least_le (ordered.unit k))

theorem S_pair (k : ℕ) : S k 2 ≤ 1 := by
  have h : ordered k (Fin 1 ⊕ Fin 1) 1 := (ordered.pair k).of_card (by simp)
  exact least_le (h.as_red _)

theorem S_single (k : ℕ) : S k 1 = 0 := by
  obtain ⟨Ω,inst,P,N,hn,hp⟩ := C1.one (Fin 0)
  have h : red k (C6.leftSet (Fin 0) (Fin 0)) 0 := by
    refine ⟨Ω,inst,P,N,hn,fun T _ => hp T ?_⟩
    exact (card_le_univ T).trans (by simp)
  exact Nat.eq_zero_of_le_zero (least_le h)

theorem ordered.splice {A B : ℕ} (ha : ordered k (Fin A) a) (hb : ordered k (Fin B) b)
    (hB : 1 ≤ B) (hAB : B ≤ A) : ordered k (Fin (A+B)) (2*a+2*b+B) := by
  let : Nonempty (Fin A) := ⟨⟨0,by omega⟩⟩
  let : Nonempty (Fin B) := ⟨⟨0,by omega⟩⟩
  obtain ⟨Γ,inst,P,p,hp,hc⟩ := C7.rectangular A B hAB
  obtain ⟨Ω,inst',X,x,hx,hX⟩ := ha
  obtain ⟨Ξ,inst'',Y,y,hy,hY⟩ := hb
  obtain ⟨W,N,hn,hW⟩ := C6.rect_step P X Y p x y (C3.rectangular P X Y hX hY hc) hX hY
  apply ordered.of_card (E := Fin A ⊕ Fin B) _ (by simp)
  exact ⟨(Ω × Ξ × Γ) × Ω × Ξ,inferInstance,W,N,by omega,hW⟩

theorem U_spec (k n : ℕ) (hn : 1 ≤ n) : ordered k (Fin n) (U k n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      rw [Nat.zero_add,U_one]
      exact ordered.unit k
    · have hp : 1 ≤ n := by omega
      exact least_spec ⟨_,(ih hp).splice (ordered.unit k) (by decide) hp⟩

theorem U_splice (k : ℕ) : C4.Splice (U k) :=
  fun A B hB hab => least_le ((U_spec k A (hB.trans hab)).splice (U_spec k B hB) hB hab)

abbrev H (n : ℕ) := C6.leftSet (Fin n) (Fin n)

theorem S_twice (k n : ℕ) : S k (2*n) = least (red k (H n)) := by
  unfold S
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem S_spec (k n : ℕ) (hn : 1 ≤ n) : red k (H n) (S k (2*n)) := by
  rw [S_twice]
  have hu : ordered k (Fin n ⊕ Fin n) (U k (2*n)) :=
    (U_spec k _ (by omega)).of_card (by simp [two_mul])
  exact least_spec ⟨_,hu.as_red _⟩

theorem S_double (k n : ℕ) (hn : 1 ≤ n) :
    S k (2*(2*n)) ≤ 2*S k (2*n) + 4*U (k/2) n + 2*(2*n) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hx := (S_spec k n hn).step (U_spec (k/2) n hn)
  rw [Fintype.card_fin] at hx
  have he : 2*(2*n) = 4*n := by omega
  rw [S_twice,he]
  refine least_le (hx.of_card ?_ ?_)
  · simp
  · simp [H,left_card]

theorem U_double (k n : ℕ) (hn : 1 ≤ n) :
    U k (2*n) ≤ 2*U k n + S k (2*n) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact least_le (((U_spec k n hn).join (S_spec k n hn)).of_card (by simp [two_mul]))

theorem U_first : C4.FirstCost (U 1) := by
  refine ⟨U_one _,fun a => ?_⟩
  rw [Nat.pow_add_one']
  apply (U_double 1 (2^a) (Nat.two_pow_pos a)).trans
  apply Nat.add_le_add_left
  rw [S_twice]
  have h : red 1 (H (2^a)) (Fintype.card (Fin (2^a))) := C1.one _
  rw [Fintype.card_fin] at h
  exact least_le h

theorem short_step (k : ℕ) : C4.ShortStep (S k) (U (k/2)) (U k) := by
  refine ⟨S_pair k,?_,U_one k,?_⟩
  · intro a
    rw [Nat.pow_add_one',Nat.pow_add_one']
    exact S_double k (2^a) (Nat.two_pow_pos a)
  · intro a
    rw [Nat.pow_add_one']
    exact U_double k (2^a) (Nat.two_pow_pos a)

theorem long_step (k : ℕ) : C4.StepCost (S k) (U (k/2)) (U k) 1 := by
  have h := short_step k
  refine ⟨S_single k,h.pair.trans (by decide),?_,h.initial,h.finish⟩
  intro a
  have he := h.split a
  rw [Nat.one_mul]
  omega

end JJLk.C0
