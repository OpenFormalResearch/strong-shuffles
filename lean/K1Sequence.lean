module
public import K1Gates
public import Mathlib.Data.List.Nodup

/-! Sequential realisation of both matchings. Each gate uses its own bit exactly once. -/
@[expose] public section
noncomputable section
namespace JJLk.C1
open Finset
universe u
variable {I : Type u}

abbrev Edge (I : Type u) := Bool × I

def port (a : Bool) (i : Edge I) (d : Bool) : Site I :=
  if a then (i.1,d,i.2) else (d,i.1,i.2)

theorem port_inj (a : Bool) (i j : Edge I) (d e : Bool) :
    port a i d = port a j e ↔ i = j ∧ d = e := by
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  cases a <;> simp [port,and_assoc,and_left_comm,and_comm]

theorem port_distinct (a : Bool) (i : Edge I) : port a i false ≠ port a i true := by
  simp [port_inj]

variable [DecidableEq I]

def step (a : Bool) (i : Edge I) (z : Arena I) (x : Site I) :=
  if bitAt z (a,i) then Equiv.swap (port a i false) (port a i true) x else x

theorem step_port (a : Bool) (i j : Edge I) (z : Arena I) (d : Bool) :
    step a i z (port a j d) =
      if j = i then port a j (toggle (bitAt z (a,j)) d) else port a j d := by
  by_cases he : j = i
  · subst j
    cases ht : bitAt z (a,i) <;> cases d <;> simp [step,ht,toggle]
  · rw [ite_eq_right he]
    have h (e : Bool) : port a j d ≠ port a i e := by simp [port_inj,he]
    simp [step,Equiv.swap_apply_of_ne_of_ne (h false) (h true)]

def run (a : Bool) (z : Arena I) (L : List (Edge I)) (x : Site I) :=
  L.foldl (fun y i => step a i z y) x

theorem run_port (a : Bool) (z : Arena I) (L : List (Edge I)) (hn : L.Nodup)
    (j : Edge I) (d : Bool) :
    run a z L (port a j d) =
      if j ∈ L then port a j (toggle (bitAt z (a,j)) d) else port a j d := by
  induction L generalizing d with
  | nil => simp [run]
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    change run a z L (step a i z (port a j d)) = _
    rw [step_port]
    by_cases he : j = i
    · subst j
      simp [ih hl,hi]
    · simp [he,ih hl]

variable [Fintype I]

def orderEdges (I : Type u) [Fintype I] := (univ : Finset (Edge I)).toList

theorem run_all (a : Bool) (z : Arena I) (j : Edge I) (d : Bool) :
    run a z (orderEdges I) (port a j d) = port a j (toggle (bitAt z (a,j)) d) := by
  rw [orderEdges,run_port _ _ _ (nodup_toList _)]
  simp

theorem run_crossing (z : Arena I) (x : Site I) :
    run false z (orderEdges I) x = crossing z x :=
  run_all false z x.2 x.1

theorem run_within (z : Arena I) (x : Site I) :
    run true z (orderEdges I) x = within z x :=
  run_all true z (x.1,x.2.2) x.2.1

def program (I : Type u) [Fintype I] : List (Site I) :=
  (orderEdges I).map (Prod.mk false) ++ (orderEdges I).map (Prod.mk true)

theorem program_spec (z : Arena I) (x : Site I) :
    (program I).foldl (fun y g => step g.1 g.2 z y) x = shuffle z x := by
  rw [program,List.foldl_append,List.foldl_map,List.foldl_map]
  change run true z (orderEdges I) (run false z (orderEdges I) x) = _
  rw [run_crossing,run_within]
  rfl

theorem program_length (I : Type u) [Fintype I] :
    (program I).length = Fintype.card (Site I) := by
  simp only [program,List.length_append,List.length_map,orderEdges,length_toList,
    card_univ,Edge,Site,Fintype.card_prod,Fintype.card_bool]
  ring

theorem program_nodup (I : Type u) [Fintype I] :
    (program I).Nodup := by
  have h : (orderEdges I).Nodup := nodup_toList _
  have hi (b : Bool) : Function.Injective (Prod.mk b : Edge I → Site I) :=
    fun _ _ he => congrArg Prod.snd he
  refine List.nodup_append'.mpr ⟨h.map (hi false), h.map (hi true), ?_⟩
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,he⟩ := List.mem_map.mp hy
  exact Bool.noConfusion (congrArg Prod.fst he)

omit [DecidableEq I] in
theorem program_mem (g : Site I) : g ∈ program I := by
  rcases g with ⟨b,j⟩
  cases b <;> simp [program,orderEdges]

end JJLk.C1
