module
public import K6Program

/-! Product bits, disjoint sides, and inverse-first schedules. -/
@[expose] public section
noncomputable section
namespace JJLk.C6.Net
open Finset Equiv
variable {E D Ω Γ Ξ : Type} [DecidableEq E] {w : Ω → ℝ} {σ : Ω → Perm E}

def serial {v : Ξ → ℝ} {τ : Ξ → Perm E} (P : Net w σ) (Q : Net v τ)
    (ρ : Ω × Ξ → Perm E) (hp : ∀ t s x, τ s (σ t x) = ρ (t,s) x) :
    Net (fun z : Ω × Ξ => w z.1 * v z.2) ρ where
  gates := P.gates ⊕ Q.gates
  enum := by letI := P.enum; letI := Q.enum; infer_instance
  bits := (Equiv.prodCongr P.bits Q.bits).trans
    (Equiv.sumArrowEquivProdArrow P.gates Q.gates Bool).symm
  rate := Sum.elim P.rate Q.rate
  valid g := by
    cases g with
    | inl i => exact P.valid i
    | inr j => exact Q.valid j
  a := Sum.elim P.a Q.a
  b := Sum.elim P.b Q.b
  distinct g := by
    cases g with
    | inl i => exact P.distinct i
    | inr j => exact Q.distinct j
  order := P.order.map Sum.inl ++ Q.order.map Sum.inr
  once := by
    refine List.nodup_append'.mpr
      ⟨P.once.map Sum.inl_injective,Q.once.map Sum.inr_injective,?_⟩
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hy
    cases hj
  covers g := by
    cases g with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (P.covers i))
    | inr j => exact List.mem_append_right _ (List.mem_map_of_mem (Q.covers j))
  law z := by
    let _ := P.enum
    let _ := Q.enum
    rw [P.law, Q.law, Fintype.prod_sum_type]
    rfl
  run z x := by
    rcases z with ⟨t,s⟩
    rw [List.foldl_append,List.foldl_map,List.foldl_map]
    exact (congrArg (fun y => Q.order.foldl
      (fun a g => gate (Q.a g) (Q.b g) (Q.bits s g) a) y) (P.run t x)).trans
      ((Q.run s (σ t x)).trans (hp t s x))

theorem cost_serial {v : Ξ → ℝ} {τ : Ξ → Perm E} (P : Net w σ) (Q : Net v τ)
    (ρ : Ω × Ξ → Perm E) (hp : ∀ t s x, τ s (σ t x) = ρ (t,s) x) :
    (P.serial Q ρ hp).cost = P.cost + Q.cost := by
  change (P.order.map (Sum.inl : P.gates → P.gates ⊕ Q.gates) ++
    Q.order.map Sum.inr).length = _
  rw [List.length_append,List.length_map,List.length_map]
  rfl

variable [DecidableEq D] {v : Ξ → ℝ} {τ : Ξ → Perm D}

def onLeft (D : Type) [DecidableEq D] (P : Net w σ) :
    Net w (fun t => Equiv.sumCongr (σ t) (Equiv.refl D)) :=
  P.lift Sum.inl Sum.inl_injective _ (fun _ _ => rfl) (by
    intro t y hy
    cases y with
    | inl x => exact (hy x rfl).elim
    | inr _ => rfl)

def onRight (E : Type) [DecidableEq E] (Q : Net v τ) :
    Net v (fun s => Equiv.sumCongr (Equiv.refl E) (τ s)) :=
  Q.lift Sum.inr Sum.inr_injective _ (fun _ _ => rfl) (by
    intro t y hy
    cases y with
    | inl _ => rfl
    | inr x => exact (hy x rfl).elim)

def parallel (P : Net w σ) (Q : Net v τ) :
    Net (fun z : Ω × Ξ => w z.1 * v z.2)
      (fun z => Equiv.sumCongr (σ z.1) (τ z.2)) :=
  (P.onLeft D).serial (Q.onRight E) _ (by intro t s x; cases x <;> rfl)

theorem cost_parallel (P : Net w σ) (Q : Net v τ) :
    (P.parallel Q).cost = P.cost + Q.cost := by
  unfold parallel
  rw [cost_serial]
  rfl

variable {u : Γ → ℝ} {ρ : Γ → Perm (E ⊕ D)}

def combine (A : Net u ρ) (P : Net w σ) (Q : Net v τ) :
    Net (productMass u w v) (combined ρ σ τ) :=
  A.inverse.serial (P.parallel Q) (combined ρ σ τ) (fun _ _ _ => rfl)

theorem cost_combine (A : Net u ρ) (P : Net w σ) (Q : Net v τ) :
    (A.combine P Q).cost = A.cost + P.cost + Q.cost := by
  apply (cost_serial A.inverse (P.parallel Q) (combined ρ σ τ) (fun _ _ _ => rfl)).trans
  rw [cost_parallel,cost_inverse,Nat.add_assoc]

end JJLk.C6.Net
