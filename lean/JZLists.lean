module
public import JZEnd

/-! Compare the formal minimum with arbitrary finite lists of independent
lazy transpositions, using just the two-label probabilities. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open C0 Finset Equiv
open scoped Classical

variable {n : ℕ} {G : Type}

def act (a b : G → Fin n) (z : G → Bool) (order : List G) : Perm (Fin n) where
  toFun := fun x => order.foldl (fun s g => C6.gate (a g) (b g) (z g) s) x
  invFun := fun y => order.reverse.foldl (fun s g => C6.gate (a g) (b g) (z g) s) y
  left_inv := C6.reverse_fold _ (by intro x i; cases z i <;> simp [C6.gate]) order
  right_inv y := by
    have hr := C6.reverse_fold (fun s g => C6.gate (a g) (b g) (z g) s)
      (by intro x i; cases z i <;> simp [C6.gate]) order.reverse y
    rwa [List.reverse_reverse] at hr

def pairMap (x y : Fin n) (h : x ≠ y) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then x else y, by
    intro i j h'
    dsimp only at h'
    split at h' <;> split at h' <;> omega⟩

def listPair (n L : ℕ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (order : List G) (a b : G → Fin n) (p : G → ℝ),
    order.Nodup ∧ (∀ i, i ∈ order) ∧ order.length ≤ L ∧
    (∀ i, a i ≠ b i) ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    ∀ x y : Fin 2 ↪ Fin n,
      (∑ z : G → Bool, (∏ g, C6.coin (p g) (z g)) *
        (if (fun i => order.foldl (fun s g => C6.gate (a g) (b g) (z g) s) (x i)) = y
          then (1:ℝ) else 0)) = ((n.descFactorial 2 : ℕ) : ℝ)⁻¹

theorem list_pair_iff (hn : 2 ≤ n) (L : ℕ) : listPair n L ↔ U 2 n ≤ L := by
  constructor
  · rintro ⟨G,inst,order,a,b,p,ho,hc,hl,hd,hp,h⟩
    let P : Prog (Fin n) :=
      { Ω := G → Bool
        w := fun z => ∏ g, C6.coin (p g) (z g)
        σ := fun z => act a b z order
        net := {
          gates := G
          enum := inst
          bits := Equiv.refl _
          rate := p
          valid := hp
          a := a
          b := b
          distinct := hd
          order := order
          once := ho
          covers := hc
          law := fun _ => rfl
          run := fun _ _ => rfl } }
    have htwo : P.Two := by
      intro x y u v hxy huv
      have h' := h (pairMap x y hxy) (pairMap u v huv)
      rw [Fintype.card_fin]
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_comm] at h'
      refine Eq.trans ?_ h'
      unfold Prog.two C6.expect
      refine sum_congr rfl fun z _ => ?_
      have he : ((fun i => order.foldl (fun s g => C6.gate (a g) (b g) (z g) s)
          (pairMap x y hxy i)) = (pairMap u v huv : Fin 2 → Fin n)) ↔
          P.σ z x = u ∧ P.σ z y = v := by
        constructor
        · intro e
          exact ⟨congrFun e 0, congrFun e 1⟩
        · rintro ⟨e,f⟩
          funext i
          by_cases hi : i = 0
          · subst i
            exact e
          · have hi' : i = 1 := by omega
            subst i
            exact f
      simp only [he]
      rfl
    have hi := two_bound P (by simpa using hn) htwo
    rw [Fintype.card_fin] at hi
    exact hi.trans hl
  · intro h
    obtain ⟨G,inst,order,a,b,p,ho,hc,hl,hd,hp,hu⟩ :=
      ordered_bits (U_spec 2 n (by omega))
    exact ⟨G,inst,order,a,b,p,ho,hc,hl.trans h,hd,hp,hu 2 le_rfl⟩

end JJLk.Pair
