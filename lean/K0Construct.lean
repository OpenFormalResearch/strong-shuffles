module
public import K0Counts
public import K1Net
public import K3Eta
public import K4Couple
public import K6Post
public import K7Eta

/-! The shortened recursion as an actual independent product of lazy transpositions. -/
@[expose] public section
noncomputable section
namespace JJLk.C0
open Finset Equiv
variable {I Γ Ω : Type} [Fintype I] [DecidableEq I]
  [Fintype Γ] [Fintype Ω] {k : ℕ}

def initial (b : I → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    Shuffle ((Bool × I) ⊕ (Bool × I)) (C1.Arena I) where
  w := C1.joint b
  perm := C1.sigma
  nonneg := C1.joint_nonneg hb
  norm := C1.joint_sum b

variable (P : Shuffle (Bool × I) Γ) (Q : Shuffle I Ω)

def stage : Shuffle (Bool × I) (Γ × Ω × Ω) where
  w := C6.productMass P.w Q.w Q.w
  perm z := (C3.childPerm (Q.perm z.2.1) (Q.perm z.2.2)).trans (P.perm z.1)
  nonneg _ := mul_nonneg (P.nonneg _) (mul_nonneg (Q.nonneg _) (Q.nonneg _))
  norm := by
    simp only [C6.productMass,Fintype.sum_prod_type,← mul_sum,P.norm,Q.norm,mul_one]

open Shuffle
variable [Nonempty I]

theorem stage_ku (hs : C6.SK k (C1.H I) P.w P.perm) (hu : C6.KU (k/2) Q.w Q.perm) :
    C6.KU (k/2) (stage P Q).w (stage P Q).perm :=
  C7.eta_KU hs hu

abbrev Web (I Γ Ω : Type) := (Γ × Ω × Ω) × (Γ × Ω × Ω) × C1.Arena I

def build (b : I → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    Shuffle ((Bool × I) ⊕ (Bool × I)) (Web I Γ Ω) :=
  (initial b hb).post (stage P Q) (stage P Q)

theorem build_spec (hs : C6.SK k (C1.H I) P.w P.perm) (hu : C6.KU (k/2) Q.w Q.perm)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (hc : Counts (C1.joint b) (C1.rowSet true) (ref (Bool × I)).w (ref (Bool × I)).right) :
    C6.SK k (C6.leftSet (Bool × I) (Bool × I)) (build P Q b hb).w (build P Q b hb).perm := by
  have hl : (initial b hb).halves.left = C1.rowSet false := C1.red_left b
  have hr : (initial b hb).halves.right = C1.rowSet true := C1.red_right b
  have hm := Counts.mirror (initial b hb).halves (ref (Bool × I))
    (show Counts _ _ _ _ from (by rw [hr]; exact hc))
  rw [hl] at hm
  have hx := stage_ku P Q hs hu
  apply (initial b hb).short _ _ hx hx (Nat.le_refl _)
  · rw [hl]
    intro T ht
    exact (C3.eta_forward b false hu hs T ht).trans ((hm.uniform T).trans (ref_left T))
  · rw [hr]
    intro T ht
    exact (C3.eta_forward b true hu hs T ht).trans ((hc.uniform T).trans (ref_right T))

omit [Nonempty I] in
def buildNet (A : C6.Net P.w P.perm) (B : C6.Net Q.w Q.perm)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    C6.Net (build P Q b hb).w (build P Q b hb).perm :=
  C6.Net.post (P := initial b hb) (L := stage P Q) (R := stage P Q)
    (C1.sigmaNet b hb) (A.eta B) (A.eta B)

omit [Nonempty I] in
theorem buildNet_cost (A : C6.Net P.w P.perm) (B : C6.Net Q.w Q.perm)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    (buildNet P Q A B b hb).cost = 2*A.cost + 4*B.cost + 4*Fintype.card I := by
  refine (C6.Net.cost_post (P := initial b hb) (L := stage P Q) (R := stage P Q)
    (C1.sigmaNet b hb) (A.eta B) (A.eta B)).trans ?_
  change (C1.sigmaNet b hb).cost + (A.eta B).cost + (A.eta B).cost = 2*A.cost + 4*B.cost + 4*Fintype.card I
  rw [C1.sigmaNet_cost,C6.Net.cost_eta]
  omega

theorem red_step (A : C6.Net P.w P.perm) (B : C6.Net Q.w Q.perm)
    (hs : C6.SK k (C1.H I) P.w P.perm) (hu : C6.KU (k/2) Q.w Q.perm) :
    ∃ (L : Shuffle ((Bool × I) ⊕ (Bool × I)) (Web I Γ Ω)) (N : C6.Net L.w L.perm),
      N.cost = 2*A.cost + 4*B.cost + 4*Fintype.card I ∧
      C6.SK k (C6.leftSet (Bool × I) (Bool × I)) L.w L.perm := by
  obtain ⟨b,hb,hc⟩ := C4.coupled_right I
  have hb' : ∀ i, 0 ≤ b i ∧ b i ≤ 1 := fun i => ⟨(hb i).1.le,(hb i).2.le⟩
  exact ⟨build P Q b hb',buildNet P Q A B b hb',buildNet_cost P Q A B b hb',
    build_spec P Q hs hu b hb' hc⟩

end JJLk.C0
