import OMAReductions.R_OeisA5258_conjecture_R1_H2_R1
import Mathlib

/-!
For degree `p ^ r`, the reversed Apéry polynomial is congruent to `X ^ (p ^ r) + 2`
modulo `p ^ 2`. Substituting `X - 2` gives an Eisenstein polynomial at `p`
under the prime hypothesis of `H1`.
-/

open Polynomial Finset

namespace AperyPrimePower

-- The integral model and its primitivity argument follow OeisA5258.conjecture.R1.H1.
private def aperyCoeff (n k : ℕ) : ℕ := n.choose k ^ 2 * (n + k).choose k

private noncomputable def intPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C (aperyCoeff n k : ℤ) * X ^ k

private theorem coeff_intPoly (n i : ℕ) :
    (intPoly n).coeff i = if i ≤ n then (aperyCoeff n i : ℤ) else 0 := by
  simp [intPoly, finsetSum_coeff]

private theorem intPoly_natDegree (n : ℕ) : (intPoly n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [coeff_intPoly, not_le.mpr hi]
  · have hn : 0 < (n + n).choose n := Nat.choose_pos (by omega)
    simpa [coeff_intPoly, aperyCoeff] using hn.ne'

private theorem intPoly_coeff_zero (n : ℕ) : (intPoly n).coeff 0 = 1 := by
  simp [coeff_intPoly, aperyCoeff]

private theorem intPoly_primitive (n : ℕ) : (intPoly n).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro c hc
  apply isUnit_iff_dvd_one.mpr
  simpa [intPoly_coeff_zero] using (C_dvd_iff_dvd_coeff _ _).mp hc 0

private theorem central_cast {p r m : ℕ} (hp : p.Prime) (hm : m ∣ p ^ 2) :
    (((p ^ r + p ^ r).choose (p ^ r) : ℕ) : ZMod m) = 2 := by
  let n := p ^ r
  have hn : n ≠ 0 := pow_ne_zero _ hp.ne_zero
  change ((n + n).choose n : ZMod m) = 2
  rw [← two_mul, ← Nat.sum_range_choose_sq, Nat.cast_sum, sum_range_succ]
  simp only [Nat.choose_self, one_pow, Nat.cast_one, ← one_add_one_eq_two]
  congr 1
  calc
    ∑ k ∈ range n, (↑(n.choose k ^ 2) : ZMod m) = (↑(n.choose 0 ^ 2) : ZMod m) := by
      apply sum_eq_single 0
      · intro k hk hk0
        have hkn : k ≠ n := (mem_range.mp hk).ne
        exact (ZMod.natCast_eq_zero_iff _ _).2
          (hm.trans (pow_dvd_pow_of_dvd (hp.dvd_choose_pow hk0 hkn) 2))
      · simp [Nat.pos_of_ne_zero hn]
    _ = 1 := by simp

private theorem map_reverse_intPoly {p r m : ℕ} (hp : p.Prime) (hm : m ∣ p ^ 2) :
    ((intPoly (p ^ r)).reverse.map (Int.castRingHom (ZMod m))) = X ^ (p ^ r) + C 2 := by
  let n := p ^ r
  have hn : 0 < n := pow_pos hp.pos _
  change ((intPoly n).reverse.map (Int.castRingHom (ZMod m))) = X ^ n + C 2
  ext i
  rw [coeff_map, coeff_reverse, intPoly_natDegree, coeff_add, coeff_X_pow, coeff_C]
  by_cases hi : i ≤ n
  · rw [revAt_le hi, coeff_intPoly, if_pos (Nat.sub_le ..)]
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa [aperyCoeff, hn.ne] using (central_cast (r := r) hp hm)
    rcases eq_or_ne i n with rfl | hin
    · simp [aperyCoeff, hn.ne']
    have hdiv : m ∣ aperyCoeff n (n - i) := by
      apply dvd_mul_of_dvd_left
      exact hm.trans (pow_dvd_pow_of_dvd (hp.dvd_choose_pow (by omega) (by omega)) 2)
    simp [hi0, hin, (ZMod.natCast_eq_zero_iff _ _).2 hdiv]
  · have hni : n < i := Nat.lt_of_not_ge hi
    rw [revAt_eq_self_of_lt hni, coeff_intPoly, if_neg hi]
    simp [hni.ne', (hn.trans hni).ne']

private theorem two_pow_primePower {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 0 < r) :
    (2 : ZMod (p ^ 2)) ^ (p ^ r) = 2 ^ p := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have ht : Nat.totient (p ^ 2) = p * (p - 1) := by
    simpa using Nat.totient_prime_pow_succ hp 1
  have hc : Nat.Coprime 2 (p ^ 2) := (hp.odd_of_ne_two hp2).coprime_two_left.pow_right 2
  have hperiod : (2 : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    simpa [ht] using (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hc)
  have hpone : Nat.ModEq (p - 1) 1 p := (Nat.modEq_iff_dvd' hp.one_lt.le).2 dvd_rfl
  apply pow_eq_pow_of_modEq _ hperiod
  simpa [pow_succ'] using (hpone.symm.pow s).mul_left' p

private theorem shifted_constant_ne_zero {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hbase : p = 2 ∨ ¬ Nat.ModEq (p ^ 2) (2 ^ (p - 1)) 1) :
    (-2 : ZMod (p ^ 2)) ^ (p ^ r) + 2 ≠ 0 := by
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hsq : (-2 : ZMod (2 ^ 2)) ^ 2 = 0 := by decide
    rw [pow_succ' (2 : ℕ) s, pow_mul, hsq, zero_pow (pow_ne_zero _ (by decide : 2 ≠ 0))]
    decide
  · have hodd : Odd (p ^ r) := (hp.odd_of_ne_two hp2).pow
    rw [hodd.neg_pow, two_pow_primePower hp hp2 hr]
    intro hzero
    have hpow : (2 : ZMod (p ^ 2)) ^ p = 2 := by
      rwa [add_comm, ← sub_eq_add_neg, sub_eq_zero, eq_comm] at hzero
    have hc : Nat.Coprime 2 (p ^ 2) := (hp.odd_of_ne_two hp2).coprime_two_left.pow_right 2
    have hu : IsUnit (2 : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime _ _).2 hc
    apply hbase.resolve_left hp2
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    push_cast
    apply hu.mul_left_cancel
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le, hpow]

private theorem reverse_natDegree_of_coeff_zero_ne_zero {f : ℤ[X]} (h0 : f.coeff 0 ≠ 0) :
    f.reverse.natDegree = f.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h0), tsub_zero]

private theorem intPoly_reverse_monic (n : ℕ) : (intPoly n).reverse.Monic := by
  rw [Monic, reverse_leadingCoeff,
    trailingCoeff_eq_coeff_zero (by simp [intPoly_coeff_zero]),
    intPoly_coeff_zero]

private theorem isUnit_of_reverse {f : ℤ[X]} (h0 : f.coeff 0 ≠ 0) (h : IsUnit f.reverse) :
    IsUnit f := by
  have hdeg := natDegree_eq_zero_of_isUnit h
  rw [reverse_natDegree_of_coeff_zero_ne_zero h0] at hdeg
  rw [eq_C_of_natDegree_eq_zero hdeg, reverse_C] at h
  rwa [eq_C_of_natDegree_eq_zero hdeg]

private theorem map_shifted_reverse_intPoly {p r m : ℕ} (hp : p.Prime) (hm : m ∣ p ^ 2) :
    (((intPoly (p ^ r)).reverse.comp (X + C (-2))).map (Int.castRingHom (ZMod m))) =
      (X + C (-2)) ^ (p ^ r) + C 2 := by
  rw [Polynomial.map_comp, map_reverse_intPoly hp hm]
  simp [map_ofNat]

private theorem reverse_irreducible {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hbase : p = 2 ∨ ¬ Nat.ModEq (p ^ 2) (2 ^ (p - 1)) 1) :
    Irreducible (intPoly (p ^ r)).reverse := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := (intPoly (p ^ r)).reverse
  let g := f.comp (X + C (-2))
  have hmonic : g.Monic := (intPoly_reverse_monic _).comp_X_add_C _
  have hdeg : g.natDegree = p ^ r := by
    dsimp [g, f]
    rw [natDegree_comp, natDegree_X_add_C, mul_one,
      reverse_natDegree_of_coeff_zero_ne_zero (by simp [intPoly_coeff_zero]), intPoly_natDegree]
  have hmap : g.map (Int.castRingHom (ZMod p)) = X ^ (p ^ r) := by
    calc
      _ = (X + C (-2)) ^ (p ^ r) + C 2 :=
        map_shifted_reverse_intPoly hp (dvd_pow_self p (by decide : 2 ≠ 0))
      _ = X ^ (p ^ r) + C ((-2 : ZMod p) ^ (p ^ r) + 2) := by
        rw [add_pow_char_pow (X : (ZMod p)[X]) (C (-2)) p r, ← C_pow, add_assoc, ← C_add]
      _ = X ^ (p ^ r) := by simp
  have hconstant : (g.coeff 0 : ZMod (p ^ 2)) ≠ 0 := by
    change Int.castRingHom (ZMod (p ^ 2)) (g.coeff 0) ≠ 0
    rw [← coeff_map, show g.map (Int.castRingHom (ZMod (p ^ 2))) = _ from
      map_shifted_reverse_intPoly (r := r) hp (dvd_refl (p ^ 2)), coeff_zero_eq_eval_zero]
    simpa using shifted_constant_ne_zero hp hr hbase
  have hprime : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
      (Nat.prime_iff_prime_int.mp hp)
  have heis : g.IsEisensteinAt (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
    apply hmonic.isEisensteinAt_of_mem_of_notMem hprime.ne_top
    · intro i hi
      rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change Int.castRingHom (ZMod p) (g.coeff i) = 0
      rw [← coeff_map, hmap, coeff_X_pow, if_neg ((hdeg ▸ hi).ne)]
    · simpa only [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← Int.natCast_pow,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd] using hconstant
  have hg := heis.irreducible hprime hmonic.isPrimitive (hdeg ▸ pow_pos hp.pos r)
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC (-2 : ℤ))).1 hg

private theorem intPoly_irreducible {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hbase : p = 2 ∨ ¬ Nat.ModEq (p ^ 2) (2 ^ (p - 1)) 1) :
    Irreducible (intPoly (p ^ r)) := by
  have hrev := reverse_irreducible hp hr hbase
  refine ⟨not_isUnit_of_natDegree_pos _ (by rw [intPoly_natDegree]; exact pow_pos hp.pos _), ?_⟩
  intro a b hab
  have h0 : a.coeff 0 * b.coeff 0 ≠ 0 := by
    rw [← mul_coeff_zero, ← hab, intPoly_coeff_zero]
    exact one_ne_zero
  have hfactor : (intPoly (p ^ r)).reverse = a.reverse * b.reverse := by
    rw [hab, reverse_mul_of_domain]
  exact (hrev.isUnit_or_isUnit hfactor).imp
    (isUnit_of_reverse (left_ne_zero_of_mul h0)) (isUnit_of_reverse (right_ne_zero_of_mul h0))

end AperyPrimePower

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R1_H2_R1.H1 := by
  intro p r hp hr hbase
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (AperyPrimePower.intPoly_primitive (p ^ r))).mp
      (AperyPrimePower.intPoly_irreducible hp hr hbase)
  simpa [AperyPrimePower.intPoly, AperyPrimePower.aperyCoeff, OeisA5258.aperyPoly,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow] using h
