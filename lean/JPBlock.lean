module
public import JPBase

/-! Independent physical programs on the rows of a rectangular grid.
The sample space is a dependent product. The gates are the disjoint union
of the given gate sets, executed in any fixed order of the rows. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open Equiv Finset

namespace RowBlock
variable {I E : Type} [DecidableEq E] (f : I → Prog E)

abbrev Sample := ∀ i, (f i).Ω
abbrev Gate := Σ i, (f i).net.gates

def bits : Sample f ≃ (Gate f → Bool) where
  toFun t g := (f g.1).net.bits (t g.1) g.2
  invFun b i := (f i).net.bits.symm (fun g => b ⟨i,g⟩)
  left_inv t := by
    funext i
    exact (f i).net.bits.symm_apply_apply (t i)
  right_inv b := by
    funext ⟨i,g⟩
    exact congrFun ((f i).net.bits.apply_symm_apply (fun h => b ⟨i,h⟩)) g

def perm (t : Sample f) : Perm (I × E) where
  toFun p := (p.1, (f p.1).σ (t p.1) p.2)
  invFun p := (p.1, ((f p.1).σ (t p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def batch (i : I) : List (Gate f) := (f i).net.order.map (Sigma.mk i)

theorem nodup (l : List I) (hl : l.Nodup) : (l.flatMap (batch f)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons]
    refine List.nodup_append'.mpr
      ⟨(f i).net.once.map sigma_mk_injective, ih hn, ?_⟩
    intro g hg hg'
    obtain ⟨j,hj,hg'⟩ := List.mem_flatMap.mp hg'
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨b,_,he⟩ := List.mem_map.mp hg'
    have heq : j = i := congrArg Sigma.fst he
    subst j
    exact hi hj

def a (g : Gate f) := (g.1, (f g.1).net.a g.2)
def b (g : Gate f) := (g.1, (f g.1).net.b g.2)
variable [DecidableEq I]

def step (t : Sample f) (p : I × E) (g : Gate f) : I × E :=
  C6.gate (a f g) (b f g) (bits f t g) p

theorem run_here (t : Sample f) (i : I) (x : E) :
    (batch f i).foldl (step f t) (i,x) = (i, (f i).σ (t i) x) := by
  let u : E → I × E := Prod.mk i
  have hu : Function.Injective u := fun _ _ h => congrArg Prod.snd h
  let s := fun y g => C6.gate ((f i).net.a g) ((f i).net.b g) ((f i).net.bits (t i) g) y
  have h (l : List (f i).net.gates) (z : E) :
      (l.map (Sigma.mk i)).foldl (step f t) (u z) = u (l.foldl s z) := by
    induction l generalizing z with
    | nil => rfl
    | cons g l ih =>
      have he : step f t (u z) ⟨i,g⟩ = u (s z g) := by
        change C6.gate (u ((f i).net.a g)) (u ((f i).net.b g))
          ((f i).net.bits (t i) g) (u z) = _
        cases hb : (f i).net.bits (t i) g <;> simp [s,C6.gate,hb,hu.swap_apply]
      rw [List.map_cons,List.foldl_cons,List.foldl_cons,he,ih]
  exact (h _ x).trans (congrArg u ((f i).net.run (t i) x))

theorem run_other (t : Sample f) (i j : I) (x : E) (hne : i ≠ j) :
    (batch f j).foldl (step f t) (i,x) = (i,x) := by
  have h (l : List (f j).net.gates) :
      (l.map (Sigma.mk j)).foldl (step f t) (i,x) = (i,x) := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      have he : step f t (i,x) ⟨j,g⟩ = (i,x) := by
        have ha : (i,x) ≠ a f ⟨j,g⟩ := fun eq => hne (congrArg Prod.fst eq)
        have hb : (i,x) ≠ b f ⟨j,g⟩ := fun eq => hne (congrArg Prod.fst eq)
        simp [step,C6.gate,Equiv.swap_apply_of_ne_of_ne ha hb]
      rw [List.map_cons,List.foldl_cons,he,ih]
  exact h _

theorem run (t : Sample f) (l : List I) (hl : l.Nodup) (i : I) (x : E) :
    (l.flatMap (batch f)).foldl (step f t) (i,x) =
      if i ∈ l then (i, (f i).σ (t i) x) else (i,x) := by
  induction l generalizing x with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons,List.foldl_append]
    by_cases he : i = j
    · subst j
      rw [run_here,ih hn]
      simp [hj]
    · rw [run_other f t i j x he,ih hn]
      simp [he]

variable [Fintype I]

def weight (t : Sample f) : ℝ := ∏ i, (f i).w (t i)

def net : C6.Net (weight f) (perm f) where
  gates := Gate f
  enum := by
    letI : ∀ i, Fintype (f i).net.gates := fun i => (f i).net.enum
    exact inferInstanceAs (Fintype (Σ i, (f i).net.gates))
  bits := bits f
  rate g := (f g.1).net.rate g.2
  valid g := (f g.1).net.valid g.2
  a := a f
  b := b f
  distinct g h := (f g.1).net.distinct g.2 (congrArg Prod.snd h)
  order := (univ : Finset I).toList.flatMap (batch f)
  once := nodup f _ (nodup_toList _)
  covers g := by
    rcases g with ⟨i,g⟩
    exact List.mem_flatMap.mpr ⟨i, by simp, List.mem_map_of_mem ((f i).net.covers g)⟩
  law t := by
    let _ : ∀ i, Fintype (f i).net.gates := fun i => (f i).net.enum
    rw [Fintype.prod_sigma]
    exact prod_congr rfl (fun i _ => (f i).net.law (t i))
  run t p := by
    rcases p with ⟨i,x⟩
    exact (run f t _ (nodup_toList univ) i x).trans (ite_eq_left (by simp))

end RowBlock

variable {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E] (f : I → Prog E)

/-- Apply every row program, with disjoint independent bits for all rows. -/
def rows : Prog (I × E) where
  Ω := RowBlock.Sample f
  w := RowBlock.weight f
  σ := RowBlock.perm f
  net := RowBlock.net f

theorem rows_apply (t : (rows f).Ω) (i : I) (x : E) :
    (rows f).σ t (i,x) = (i, (f i).σ (t i) x) := rfl

theorem rows_symm_apply (t : (rows f).Ω) (i : I) (x : E) :
    ((rows f).σ t).symm (i,x) = (i, ((f i).σ (t i)).symm x) := rfl

theorem rows_cost : (rows f).cost = ∑ i, (f i).cost := by
  let _ : ∀ i, Fintype (f i).net.gates := fun i => (f i).net.enum
  rw [Prog.cost,C6.Net.cost_card]
  change Fintype.card (Σ i, (f i).net.gates) = _
  rw [Fintype.card_sigma]
  exact sum_congr rfl (fun i _ => (f i).net.cost_card.symm)

end JJLk.Pair
