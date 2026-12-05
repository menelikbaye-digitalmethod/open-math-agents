import OMAStatements.S_oeis_a003989
import Mathlib

private def translations (G : Type*) [AddCommGroup G] : Multiplicative G →* Equiv.Perm G where
  toFun a := Equiv.addRight a.toAdd
  map_one' := by ext x; simp
  map_mul' a b := by ext x; change x + (a.toAdd + b.toAdd) = (x + b.toAdd) + a.toAdd; abel

theorem OMA.solution : type_of% @OMA.S_oeis_a003989.main := by
  intro m n hm _
  letI : NeZero m := ⟨by omega⟩
  let a : ZMod m := n
  let H := AddSubgroup.zmultiples a
  have e : Quotient (Equiv.Perm.SameCycle.setoid (Equiv.addRight a)) ≃ ZMod m ⧸ H := by
    apply Quotient.congrRight
    intro x y
    change (∃ i : ℤ, ((Equiv.addRight a : Equiv.Perm (ZMod m)) ^ i) x = y) ↔ _
    rw [QuotientAddGroup.leftRel_apply]
    change (∃ i : ℤ, ((Equiv.addRight a : Equiv.Perm (ZMod m)) ^ i) x = y) ↔
      ∃ i : ℤ, i • a = -x + y
    apply exists_congr
    intro i
    have h := (translations (ZMod m)).map_zpow (Multiplicative.ofAdd a) i
    change Equiv.addRight (i • a) = (Equiv.addRight a : Equiv.Perm (ZMod m)) ^ i at h
    rw [← h]
    change x + i • a = y ↔ i • a = -x + y
    constructor <;> intro hxy
    · rw [← hxy]; abel
    · rw [hxy]; abel
  rw [Nat.card_congr e]
  have hc := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  rw [Nat.card_zmod, Nat.card_zmultiples, ZMod.addOrderOf_coe n (by omega : m ≠ 0)] at hc
  have hd := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  rw [mul_comm] at hd
  have hpos : 0 < m / m.gcd n := Nat.div_pos (Nat.gcd_le_left n (by omega)) (Nat.gcd_pos_of_pos_left n (by omega))
  exact Nat.eq_of_mul_eq_mul_right hpos (hc.symm.trans hd.symm)