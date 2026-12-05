import OMAStatements.S_mo_409204
import Mathlib

namespace OMA.P_mo_409204

open OMA.S_mo_409204

private theorem circle_eq_of_sub_int {u v : ℚ} (k : ℤ) (h : u - v = (k : ℚ)) :
    (u : AddCircle (1 : ℚ)) = (v : AddCircle (1 : ℚ)) := by
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simpa [zsmul_eq_mul] using h.symm⟩

private theorem discriminantValue_intCast {a : ℕ} (ha : 0 < a) (x : ℤ) :
    discriminantValue a (x : ZMod (a * 2)) =
      (((x : ℚ) ^ 2 / (4 * (a : ℚ)) : ℚ) : AddCircle (1 : ℚ)) := by
  let : NeZero (a * 2) := ⟨by positivity⟩
  let t : ZMod (a * 2) := x
  have hzero : (((t.val : ℤ) - x : ℤ) : ZMod (a * 2)) = 0 := by
    push_cast
    change (t.val : ZMod (a * 2)) - t = 0
    rw [ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hval : (t.val : ℚ) = (x : ℚ) + 2 * (a : ℚ) * (k : ℚ) := by
    have hint : (t.val : ℤ) = x + 2 * (a : ℤ) * k := by
      push_cast at hk
      linarith only [hk]
    exact_mod_cast hint
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  change (((t.val : ℚ) ^ 2 / (4 * (a : ℚ)) : ℚ) : AddCircle (1 : ℚ)) = _
  apply circle_eq_of_sub_int (x * k + (a : ℤ) * k ^ 2)
  rw [hval]
  push_cast
  field_simp
  ring

private def factorEquiv {a b : ℕ} (h : a.Coprime b) :
    ZMod a × ZMod b ≃+ ZMod (a * b) :=
  ((AddAut.mulRight (ZMod.unitOfCoprime b h.symm)).prodCongr
    (AddAut.mulRight (ZMod.unitOfCoprime a h))).trans (ZMod.chineseRemainder h).symm.toAddEquiv

private theorem factorEquiv_apply {a b : ℕ} (h : a.Coprime b) (x y : ℤ) :
    factorEquiv h ((x : ZMod a), (y : ZMod b)) =
      ((b : ℤ) * x + (a : ℤ) * y : ℤ) := by
  apply (ZMod.chineseRemainder h).injective
  change (ZMod.chineseRemainder h) ((ZMod.chineseRemainder h).symm
    ((x : ZMod a) * ↑(ZMod.unitOfCoprime b h.symm),
     (y : ZMod b) * ↑(ZMod.unitOfCoprime a h))) = _
  rw [RingEquiv.apply_symm_apply, map_intCast]
  apply Prod.ext
  · simp [ZMod.coe_unitOfCoprime, Int.cast_add, Int.cast_mul, mul_comm]
  · simp [ZMod.coe_unitOfCoprime, Int.cast_add, Int.cast_mul, mul_comm]

private theorem twoSummands {a : ℕ} (ha : 0 < a) (ho : Odd a) : TwoSummands a := by
  refine ⟨factorEquiv ho.coprime_two_right, fun x y => ⟨factorEquiv_apply _ x y, ?_⟩⟩
  rw [factorEquiv_apply, discriminantValue_intCast ha]
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  apply circle_eq_of_sub_int (x * y)
  push_cast
  field_simp
  ring

private theorem threeSummands {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) : ThreeSummands p q := by
  have hpq := (Nat.coprime_primes hp hq).mpr hne
  have htwo := (hop.mul hoq).coprime_two_right
  let e := ((factorEquiv hpq).prodCongr (AddEquiv.refl (ZMod 2))).trans (factorEquiv htwo)
  refine ⟨e, fun x y z => ?_⟩
  have he : e (((x : ZMod p), (y : ZMod q)), (z : ZMod 2)) =
      (2 * ((q : ℤ) * x + (p : ℤ) * y) + (p : ℤ) * (q : ℤ) * z : ℤ) := by
    change factorEquiv htwo (factorEquiv hpq ((x : ZMod p), (y : ZMod q)), (z : ZMod 2)) = _
    rw [factorEquiv_apply hpq, factorEquiv_apply htwo]
    norm_num [Nat.cast_mul]
  refine ⟨he, ?_⟩
  rw [he, discriminantValue_intCast (Nat.mul_pos hp.pos hq.pos)]
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  apply circle_eq_of_sub_int (2 * x * y + (q : ℤ) * x * z + (p : ℤ) * y * z)
  push_cast
  field_simp
  <;> ring

end OMA.P_mo_409204

theorem OMA.solution : type_of% @OMA.S_mo_409204.main := by
  refine ⟨OMA.P_mo_409204.twoSummands (by decide) ⟨1, by decide⟩, ?_, ?_⟩
  · intro p hp ho
    exact OMA.P_mo_409204.twoSummands hp.pos ho
  · intro p q hp hq hop hoq
    split
    · exact OMA.P_mo_409204.twoSummands (Nat.mul_pos hp.pos hq.pos) (hop.mul hoq)
    · rename_i hne
      exact OMA.P_mo_409204.threeSummands hp hq hop hoq hne
