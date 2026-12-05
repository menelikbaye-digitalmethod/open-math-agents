import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace E396P52168H1
open Finset Polynomial

lemma primary_cyclotomic {p r y : ℕ} (hp : p.Prime) (hr : 0 < r) (hpr : ¬ p ∣ r)
    (hy : 2 ≤ y) (hit : p ∣ y ^ r - 1) :
    ∃ d ∈ r.divisors,
      p ^ ((y ^ r - 1).factorization p) ∣ ((cyclotomic d ℤ).eval (y : ℤ)).natAbs := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F (d : ℕ) := ((cyclotomic d ℤ).eval (y : ℤ)).natAbs
  have prod : ∏ d ∈ r.divisors, F d = y ^ r - 1 := by
    have h := congrArg (Polynomial.eval (y : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hr ℤ)
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
    have a := congrArg Int.natAbs h
    have py : 1 ≤ y ^ r := Nat.one_le_pow _ _ (by omega)
    rw [← Int.natCast_pow, ← Int.natCast_one, ← Int.natCast_sub py] at a
    change Int.natAbsHom _ = y ^ r - 1 at a
    simpa only [F, map_prod, Int.natAbsHom_apply] using a
  have index (c : ℕ) (hc : c ∈ r.divisors) (hd : p ∣ F c) :
      c = orderOf (y : ZMod p) := by
    have : NeZero (c : ZMod p) := NeZero.of_not_dvd (ZMod p)
      (fun h => hpr (h.trans (Nat.dvd_of_mem_divisors hc)))
    have iv : (p : ℤ) ∣ (cyclotomic c ℤ).eval (y : ℤ) :=
      Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hd)
    have rt : (cyclotomic c (ZMod p)).IsRoot (y : ZMod p) := by
      rw [IsRoot.def, ← map_cyclotomic_int c (ZMod p), ← Int.cast_natCast,
        eval_intCast_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact iv
    exact (isRoot_cyclotomic_iff.mp rt).eq_orderOf
  obtain ⟨d, hd, hdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp
    (prod ▸ hit : p ∣ ∏ b ∈ r.divisors, F b)
  have pos (b : ℕ) : F b ≠ 0 := by
    have hyZ : 1 < (y : ℤ) := by exact_mod_cast (show 1 < y by omega)
    exact (Int.natAbs_pos.mpr (cyclotomic_pos' b hyZ).ne').ne'
  have val : (y ^ r - 1).factorization p = (F d).factorization p := by
    rw [← prod, Nat.factorization_prod_apply (fun b _ => pos b)]
    apply Finset.sum_eq_single_of_mem d hd
    intro b hb hbd
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun h => hbd ((index b hb h).trans (index d hd hdvd).symm))
  exact ⟨d, hd, val ▸ Nat.ordProj_dvd (F d) p⟩

end E396P52168H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro d y r u p hd hdp hy hr hp outside ratio divides
  have less : ¬ p ∣ d := fun h => (Nat.not_le_of_lt hdp) (Nat.le_of_dvd hd h)
  have hit := (hp.dvd_mul.mp divides).resolve_left less
  obtain ⟨e, he, whole⟩ := E396P52168H1.primary_cyclotomic hp hr outside hy hit
  let Q := p ^ ((y ^ r - 1).factorization p)
  have yr : 1 < (y : ℝ) := by exact_mod_cast (show 1 < y by omega)
  have yz : 1 < (y : ℤ) := by exact_mod_cast (show 1 < y by omega)
  have positive := Polynomial.cyclotomic_pos' e yz
  have upper : ((Polynomial.cyclotomic e ℤ).eval (y : ℤ)).natAbs ≤ (y + 1) ^ e.totient := by
    rw [← @Nat.cast_le ℝ, Nat.cast_natAbs, abs_of_pos positive]
    have lift := Polynomial.cyclotomic.eval_apply (y : ℤ) e (algebraMap ℤ ℝ)
    have bound := Polynomial.cyclotomic_eval_le_add_one_pow_totient yr e
    simp only [algebraMap_int_eq, eq_intCast] at lift
    push_cast at lift ⊢
    simpa [← lift] using bound
  have boundQ : Q ≤ (y + 1) ^ e.totient :=
    (Nat.le_of_dvd (Int.natAbs_pos.mpr positive.ne') whole).trans upper
  have ef := Nat.le_of_dvd (Nat.totient_pos.mpr hr)
    (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors he))
  have large : Q ^ (u + 1) ≤ y ^ r := calc
    Q ^ (u + 1) ≤ ((y + 1) ^ e.totient) ^ (u + 1) := Nat.pow_le_pow_left boundQ _
    _ ≤ ((y ^ 2) ^ e.totient) ^ (u + 1) := Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (by nlinarith : y + 1 ≤ y ^ 2) _) _
    _ = y ^ (2 * (u + 1) * e.totient) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ ≤ y ^ r := Nat.pow_le_pow_right (by omega) (le_trans (Nat.mul_le_mul_left _ ef) ratio)
  have yp : 1 < y ^ r := Nat.one_lt_pow hr.ne' (by omega)
  have nz : y ^ r - 1 ≠ 0 := by omega
  have epos := (hp.dvd_iff_one_le_factorization nz).mp hit
  have qp : 1 < Q := Nat.one_lt_pow (by omega) hp.one_lt
  have streng : Q ^ u < Q ^ (u + 1) := Nat.pow_lt_pow_right qp (Nat.lt_succ_self u)
  have ltY := streng.trans_le large
  have thin : Q ^ u ≤ y ^ r - 1 := by omega
  have fac : (d * (y ^ r - 1)).factorization p = (y ^ r - 1).factorization p := by
    rw [Nat.factorization_mul hd.ne' nz, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd less, Nat.zero_add]
  rw [fac]
  apply Nat.le_log_of_pow_le hp.one_lt
  rw [Nat.mul_comm u, pow_mul]
  exact thin.trans (Nat.le_mul_of_pos_left _ hd)
