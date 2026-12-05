import OMAReductions.R_oeis_a317357_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic

/-! The power sum on each full residue block is the finite-field power sum. -/

-- Credit: @DTitovAI

open Finset

private theorem finiteFieldPowerSum (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    (∑ x : ZMod p, x ^ e) = if p - 1 ∣ e then -1 else 0 := by
  classical
  let units : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hunits : univ.map units = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, units] using! (isUnit_iff_ne_zero (a := x))
  calc
    (∑ x : ZMod p, x ^ e) = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ e := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton,
        zero_pow (Nat.ne_of_gt he), add_zero]
    _ = ∑ u : (ZMod p)ˣ, (u ^ e : ZMod p) := by
      simp [units, ← hunits, univ.sum_map units]
    _ = _ := by simpa only [ZMod.card] using FiniteField.sum_pow_units (ZMod p) e

private theorem fullResidueBlock (p e : ℕ) [NeZero p] :
    (∑ i ∈ range p, (i : ZMod p) ^ e) = ∑ x : ZMod p, x ^ e := by
  let residues : Fin p ≃ ZMod p :=
    { toFun := fun i ↦ (i.val : ZMod p)
      invFun := fun x ↦ ⟨x.val, x.val_lt⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv residues _ _ fun _ ↦ rfl

private theorem fullResidueBlocks (p e k : ℕ) [NeZero p] :
    (∑ i ∈ range (p * k), (i : ZMod p) ^ e) = (k : ZMod p) * ∑ x : ZMod p, x ^ e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp [Nat.cast_add, Nat.cast_mul, fullResidueBlock, add_mul]

theorem OMA.solution : OMA.R_oeis_a317357_R1_H2_R1.H1 := by
  intro m e p he hp hpm
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hpm
  rw [Nat.mul_div_cancel_left k hp.pos, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one,
    ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [fullResidueBlocks, finiteFieldPowerSum p e he]
  by_cases hd : p - 1 ∣ e
  · simp only [hd, if_pos, mul_neg, mul_one, true_and]
    simpa only [sub_eq_add_neg, eq_comm] using (sub_eq_zero : (1 : ZMod p) - (k : ZMod p) = 0 ↔ _)
  · simp [hd]
