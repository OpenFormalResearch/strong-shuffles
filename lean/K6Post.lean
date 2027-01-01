module
public import K6Serial
public import K0Post
public import K3Rows

/-! Physical witnesses for both directions of the recursion. -/
@[expose] public section
noncomputable section
namespace JJLk.C6.Net
open Finset Equiv
variable {E Γ Ω Ξ : Type} [DecidableEq E]

section Post
variable [Fintype Γ] [Fintype Ω] [Fintype Ξ]
    {P : C0.Shuffle (E ⊕ E) Γ} {L : C0.Shuffle E Ω} {R : C0.Shuffle E Ξ}

def post (p : Net P.w P.perm) (l : Net L.w L.perm) (r : Net R.w R.perm) :
    Net (P.post L R).w (P.post L R).perm :=
  (p.serial (l.parallel r) (fun z =>
    (P.perm z.1).trans (Equiv.sumCongr (L.perm z.2.1) (R.perm z.2.2)))
    (fun _ _ _ => rfl)).reindex
      ⟨fun z => (z.2.2,z.1,z.2.1),fun z => (z.2.1,z.2.2,z.1),fun _ => rfl,fun _ => rfl⟩
      _ _ (by
        intro z
        change P.w z.2.2 * (L.w z.1 * R.w z.2.1) = L.w z.1 * (R.w z.2.1 * P.w z.2.2)
        ring) (fun _ => rfl)

theorem cost_post (p : Net P.w P.perm) (l : Net L.w L.perm) (r : Net R.w R.perm) :
    (post p l r).cost = p.cost + l.cost + r.cost := by
  apply (cost_serial p (l.parallel r) (fun z =>
    (P.perm z.1).trans (Equiv.sumCongr (L.perm z.2.1) (R.perm z.2.2)))
    (fun _ _ _ => rfl)).trans
  rw [cost_parallel,Nat.add_assoc]

end Post

def twoTags (E : Type) : (E ⊕ E) ≃ Bool × E where
  toFun := Sum.elim (Prod.mk false) (Prod.mk true)
  invFun x := if x.1 then Sum.inr x.2 else Sum.inl x.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨b,v⟩; cases b <;> rfl

section Eta
variable {p : Γ → ℝ} {σ : Γ → Perm (Bool × E)}
    {q : Ω → ℝ} {τ : Ω → Perm E} {v : Ξ → ℝ} {υ : Ξ → Perm E}

def child (T : Net q τ) (U : Net v υ) :
    Net (fun z : Ω × Ξ => q z.1 * v z.2)
      (fun z => C3.childPerm (τ z.1) (υ z.2)) :=
  (T.parallel U).relabel (twoTags E) _ (by intro z x; cases x <;> rfl)

theorem cost_child (T : Net q τ) (U : Net v υ) :
    (T.child U).cost = T.cost + U.cost := cost_parallel T U

def etaTwo (P : Net p σ) (T : Net q τ) (U : Net v υ) :
    Net (productMass p q v)
      (fun z => (C3.childPerm (τ z.2.1) (υ z.2.2)).trans (σ z.1)) :=
  ((T.child U).serial P (fun z =>
    (C3.childPerm (τ z.1.1) (υ z.1.2)).trans (σ z.2)) (fun _ _ _ => rfl)).reindex
      (Equiv.prodComm Γ (Ω × Ξ)) _ _ (fun _ => mul_comm _ _) (fun _ => rfl)

theorem cost_etaTwo (P : Net p σ) (T : Net q τ) (U : Net v υ) :
    (P.etaTwo T U).cost = P.cost + T.cost + U.cost := by
  apply (cost_serial (T.child U) P (fun z =>
    (C3.childPerm (τ z.1.1) (υ z.1.2)).trans (σ z.2)) (fun _ _ _ => rfl)).trans
  rw [cost_child]
  omega

def eta (P : Net p σ) (T : Net q τ) :
    Net (productMass p q q)
      (fun z => (C3.childPerm (τ z.2.1) (τ z.2.2)).trans (σ z.1)) :=
  P.etaTwo T T

theorem cost_eta (P : Net p σ) (T : Net q τ) :
    (P.eta T).cost = P.cost + 2 * T.cost := by
  rw [eta,cost_etaTwo]
  omega

end Eta
end JJLk.C6.Net
