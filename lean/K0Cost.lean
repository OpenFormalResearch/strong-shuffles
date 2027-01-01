module
public import K0Construct
public import K6Base
public import K6Law
public import K1One
public import K4Sharp

/-! Cost certificates over arbitrary finite site types. -/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Equiv Finset
variable {E D : Type} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
  {k a b c : ℕ}

def ordered (k : ℕ) (E : Type) [Fintype E] [DecidableEq E] (c : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Shuffle E Ω) (N : C6.Net P.w P.perm),
    N.cost ≤ c ∧ C6.KU k P.w P.perm

def red (k : ℕ) (H : Finset E) (c : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Shuffle E Ω) (N : C6.Net P.w P.perm),
    N.cost ≤ c ∧ C6.SK k H P.w P.perm

theorem ordered.move (h : ordered k E c) (e : E ≃ D) : ordered k D c := by
  obtain ⟨Ω,inst,P,N,hn,hp⟩ := h
  let A := N.relabel e (fun t => e.permCongr (P.perm t)) (by intro t x; simp)
  exact ⟨Ω,inst,A.toShuffle,A,hn,C7.ku_transport e hp⟩

theorem red.move {H : Finset E} (h : red k H c) (e : E ≃ D) : red k (H.image e) c := by
  obtain ⟨Ω,inst,P,N,hn,hp⟩ := h
  let A := N.relabel e (fun t => e.permCongr (P.perm t)) (by intro t x; simp)
  exact ⟨Ω,inst,A.toShuffle,A,hn,C7.sk_transport e hp⟩

theorem ordered.of_card (h : ordered k E c) (he : Fintype.card E = Fintype.card D) :
    ordered k D c := h.move (Fintype.equivOfCardEq he)

theorem red.of_card {H : Finset E} {K : Finset D} (h : red k H c)
    (he : Fintype.card E = Fintype.card D) (hh : H.card = K.card) : red k K c := by
  let e := Fintype.equivOfCardEq he
  have he' := h.move e
  have hc : (H.image e).card = K.card := (card_image_of_injective _ e.injective).trans hh
  obtain ⟨p,hp⟩ := C3.map_finsets hc
  rw [← hp]
  exact he'.move p

theorem ordered.as_red (h : ordered k E c) (H : Finset E) : red k H c := by
  obtain ⟨Ω,inst,P,N,hn,hp⟩ := h
  refine ⟨Ω,inst,P,N,hn,fun T ht => ?_⟩
  have hh := hp.inverse_image T ht (fun S => test S H)
  simp only [test,C3.pull_subset] at hh
  exact hh

theorem ordered.unit (k : ℕ) : ordered k (Fin 1) 0 := by
  obtain ⟨Ω,inst,P,N,hn,hp⟩ := C6.empty_base k
  exact ordered.of_card (E := Unit) ⟨Ω,inst,P,N,hn.le,hp⟩ (by simp)

theorem ordered.pair (k : ℕ) : ordered k (Fin 2) 1 := by
  obtain ⟨Ω,inst,P,N,hn,hp⟩ := C6.pair_base k
  exact ordered.of_card (E := Bool) ⟨Ω,inst,P,N,hn.le,hp⟩ (by simp)

theorem ordered.up (h : ordered k E a) (hac : a ≤ c) : ordered k E c := by
  obtain ⟨Ω,inst,P,N,hn,hp⟩ := h
  exact ⟨Ω,inst,P,N,hn.trans hac,hp⟩

theorem ordered.join [Nonempty E] (h : ordered k E a)
    (hs : red k (C6.leftSet E E) b) : ordered k (E ⊕ E) (2*a+b) := by
  obtain ⟨Ω,inst,P,N,hn,hp⟩ := h
  obtain ⟨Γ,inst',Q,M,hm,hq⟩ := hs
  exact ⟨Γ × Ω × Ω,inferInstance,(M.combine N N).toShuffle,M.combine N N,
    (M.cost_combine N N).trans_le (by omega),C6.combine hq hp hp⟩

theorem left_card (E : Type) [Fintype E] [DecidableEq E] :
    (C6.leftSet E E).card = Fintype.card E := by
  rw [C6.leftSet,card_image_of_injective _ Sum.inl_injective,card_univ]

theorem red.step [Nonempty E] (h : red k (C6.leftSet E E) a)
    (hu : ordered (k/2) E b) :
    red k (C6.leftSet (Bool × E) (Bool × E)) (2*a+4*b+4*Fintype.card E) := by
  have hx : red k (C1.H E) a := by
    have he := h.move (C7.rowEquiv E).symm
    have hy : (C6.leftSet E E).image (C7.rowEquiv E).symm = C1.H E := by
      rw [← C7.rowEquiv_H,image_image]
      simp
    rw [hy] at he
    exact he
  obtain ⟨Γ,inst,P,M,hm,hp⟩ := hx
  obtain ⟨Ω,inst',Q,N,hn,hq⟩ := hu
  obtain ⟨L,W,hw,hs⟩ := red_step P Q M N hp hq
  exact ⟨Web E Γ Ω,inferInstance,L,W,hw.trans_le (by omega),hs⟩
