module
public import JZFront
public import JZBack
public import JZNormalize
public import JFAffine
public import JNBounds
public import JRRate

/-! A single physical program realizing the dyadic recurrence. -/
@[expose] public section
noncomputable section
namespace JJLk.Pair
open C0 Equiv Finset

theorem pair_grid : GridStep 6 := by
  intro a b ha hab
  let M := Fin (2 ^ a)
  let I := Fin (2 ^ (b-1))
  let G := Fin (2^a * (2^a - 1))
  have cm : Fintype.card M = 2^a := Fintype.card_fin _
  have cn : Fintype.card (Bool × I) = 2^b := by
    rw [Fintype.card_prod, Fintype.card_bool, show Fintype.card I = 2^(b-1) from Fintype.card_fin _]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have cg : Fintype.card G = Fintype.card M * (Fintype.card M - 1) := by
    rw [cm]
    exact Fintype.card_fin _
  have hm : 4 ≤ Fintype.card M := by
    rw [cm]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ a)
  have hn : 2 ≤ Fintype.card (Bool × I) := by
    rw [cn]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ b)
  have he : Even (Fintype.card M) := by
    rw [cm]
    exact Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  have hbig : Fintype.card M ^ 4 ≤ Fintype.card (Bool × I) := by
    rw [cm, cn, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨π,hπ⟩ := exists_sharp (by omega : 1 ≤ a) (rfl : 2^a = 2^a)
  obtain ⟨P, hc, hp⟩ := prepare_bound M (Bool × I) G (by omega) hn cg π hπ
  obtain ⟨Q, hq, hQ, hmatch⟩ := matching b (by omega)
  obtain ⟨R, hd, z, hz⟩ := finish_bound M I G hm he hbig cg π hπ Q hQ (by
    rw [cn, Nat.cast_pow, Nat.cast_ofNat]
    exact hmatch)
  have htwo := Prog.eliminate P R (fun u v => if u.1 = v.1 then 1 else 0) z hp hz
  have hn' : 2 ≤ Fintype.card ((Bool × I) × M) := by
    rw [Fintype.card_prod]
    exact hn.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hu := two_bound _ hn' htwo
  rw [Fintype.card_prod, cn, cm, Nat.mul_comm, Prog.next_cost] at hu
  rw [cm, cn] at hc
  rw [cm, cn] at hd
  rw [pow_add]
  refine hu.trans ((Nat.add_le_add hc hd).trans ?_)
  exact grid_count a b _ _ _ _ _ _ _ ha hab rfl rfl (one_dyadic a)
    (by have hh := two_dyadic_twice a; omega) (one_dyadic b) hq

end JJLk.Pair
