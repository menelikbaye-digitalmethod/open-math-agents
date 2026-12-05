import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Primitive prime divisor for `1 + p ^ a` (`Erdos1052.erdos_1052.R4.H2.R1.H1.R2.H2.R1.H2`)

For a prime `p ≡ 1 (mod 4)` and `a ≥ 4`, we prove Zsigmondy's theorem for `1 + p ^ a`
via the cyclotomic value `M = |Φ_{2a}(p)|`. Since `p ≥ 5` and `2a ≥ 8`, `M > 4 ^ φ(2a) > 4a`.
Any odd prime `r ∣ M` with `orderOf (p : ZMod r) ≠ 2a` must divide `2a`, satisfy
`orderOf (p : ZMod r) = m < r` where `2a = r ^ k * m` and `¬ r ∣ m`, be the unique largest
prime factor of `2a`, and satisfy `¬ r ^ 2 ∣ M` by lifting the exponent mod `r ^ 2`.
Since `1 + p ^ a ≡ 2 (mod 4)`, `¬ 4 ∣ M`, forcing `M ≤ 2 * (2a)`, a contradiction.
-/

namespace OMA.Proof_Erdos1052_R4_H2_R1_H1_R2_H2_R1_H2

open Finset Polynomial

private lemma odd_le_totient_sq (m : ℕ) (hm : 0 < m) (hodd : Odd m) : m ≤ m.totient ^ 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · decide
    have hm2 : 1 < m := by omega
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime hm1
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hq2 : q ≠ 2 := by
      rintro h2
      have h2m : 2 ∣ m := h2 ▸ hqm
      obtain ⟨t, ht⟩ := hodd
      omega
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    let k := m.factorization q
    have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hq hm.ne' hqm
    let m' := m / q ^ k
    have hqk_dvd : q ^ k ∣ m := Nat.ordProj_dvd m q
    have hsplit : q ^ k * m' = m := Nat.mul_div_cancel' hqk_dvd
    have hm'_pos : 0 < m' :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hsplit; omega
    have hm'_odd : Odd m' := by
      obtain ⟨t, ht⟩ := hodd
      refine Nat.odd_iff.mpr ?_
      by_contra he
      have h2m' : 2 ∣ m' := by omega
      have h2m : 2 ∣ m := hsplit ▸ dvd_mul_of_dvd_right h2m' _
      omega
    have hqk_gt1 : 1 < q ^ k := one_lt_pow₀ hq.one_lt (by omega)
    have hm'_lt : m' < m := by
      calc m' = 1 * m' := (one_mul m').symm
        _ < q ^ k * m' := Nat.mul_lt_mul_of_pos_right hqk_gt1 hm'_pos
        _ = m := hsplit
    have hnotdvd : ¬ q ∣ m' := Nat.not_dvd_ordCompl hq hm.ne'
    have hcop : Nat.Coprime (q ^ k) m' :=
      (hq.coprime_iff_not_dvd.mpr hnotdvd).pow_left k
    have hih : m' ≤ m'.totient ^ 2 := ih m' hm'_lt hm'_pos hm'_odd
    have hqk_bound : q ^ k ≤ (q ^ k).totient ^ 2 := by
      rw [Nat.totient_prime_pow hq (by omega)]
      rw [mul_pow, ← pow_mul]
      by_cases hk1 : k = 1
      · rw [hk1]
        simp only [Nat.sub_self, zero_mul, pow_zero, one_mul, pow_one]
        have hq1 : 2 ≤ q - 1 := by omega
        have hqeq : q = (q - 1) + 1 := by omega
        nlinarith
      · have h2k : k ≤ (k - 1) * 2 := by omega
        have h1 : q ^ k ≤ q ^ ((k - 1) * 2) := Nat.pow_le_pow_right hq.pos h2k
        have hq1 : 1 ≤ q - 1 := by omega
        have h2 : 1 ≤ (q - 1) ^ 2 := one_le_pow₀ hq1
        calc q ^ k ≤ q ^ ((k - 1) * 2) := h1
          _ = q ^ ((k - 1) * 2) * 1 := (mul_one _).symm
          _ ≤ q ^ ((k - 1) * 2) * (q - 1) ^ 2 := Nat.mul_le_mul_left _ h2
    calc m = q ^ k * m' := hsplit.symm
      _ ≤ (q ^ k).totient ^ 2 * m'.totient ^ 2 := Nat.mul_le_mul hqk_bound hih
      _ = ((q ^ k).totient * m'.totient) ^ 2 := (mul_pow _ _ 2).symm
      _ = (q ^ k * m').totient ^ 2 := by rw [Nat.totient_mul hcop]
      _ = m.totient ^ 2 := by rw [hsplit]

private lemma le_two_mul_totient_sq (n : ℕ) (hn : 0 < n) : n ≤ 2 * n.totient ^ 2 := by
  let k := n.factorization 2
  let m := n / 2 ^ k
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  have hsplit : 2 ^ k * m = n := Nat.mul_div_cancel' h2k_dvd
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hsplit; omega
  have hnotdvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnotdvd).pow_left k
  have hm_bound : m ≤ m.totient ^ 2 := odd_le_totient_sq m hm_pos hm_odd
  have h2k_bound : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
    by_cases hk0 : k = 0
    · rw [hk0]; decide
    · rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp only [Nat.reduceSub, mul_one, ← pow_mul]
      have h1 : k ≤ 1 + (k - 1) * 2 := by omega
      calc 2 ^ k ≤ 2 ^ (1 + (k - 1) * 2) := Nat.pow_le_pow_right (by decide) h1
        _ = 2 * 2 ^ ((k - 1) * 2) := by rw [pow_add, pow_one]
  calc n = 2 ^ k * m := hsplit.symm
    _ ≤ (2 * (2 ^ k).totient ^ 2) * m.totient ^ 2 := Nat.mul_le_mul h2k_bound hm_bound
    _ = 2 * ((2 ^ k).totient * m.totient) ^ 2 := by ring
    _ = 2 * (2 ^ k * m).totient ^ 2 := by rw [Nat.totient_mul hcop]
    _ = 2 * n.totient ^ 2 := by rw [hsplit]

private lemma four_mul_sq_lt_four_pow (t : ℕ) (ht : 4 ≤ t) : 4 * t ^ 2 < 4 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsq : 4 * (k + 1) ^ 2 ≤ 4 * (4 * k ^ 2) := by nlinarith
    calc 4 * (k + 1) ^ 2 ≤ 4 * (4 * k ^ 2) := hsq
      _ < 4 * 4 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 4 ^ (k + 1) := by rw [pow_succ']

private lemma two_mul_lt_four_pow_totient (n : ℕ) (hn : 8 ≤ n) : 2 * n < 4 ^ n.totient := by
  have htot4 : 4 ≤ n.totient := by
    by_cases h18 : n ≤ 18
    · interval_cases n <;> decide
    · have hle := le_two_mul_totient_sq n (by omega)
      nlinarith
  have h1 := le_two_mul_totient_sq n (by omega)
  have h2 := four_mul_sq_lt_four_pow n.totient htot4
  omega

private lemma cyclotomic_two_mul_dvd_pow_add_one (a : ℕ) (ha : 0 < a) (p : ℕ) :
    ((cyclotomic (2 * a) ℤ).eval (p : ℤ)).natAbs ∣ 1 + p ^ a := by
  have h2a_pos : 0 < 2 * a := by omega
  have hsub : a.divisors ⊆ (2 * a).divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨hd.1.trans (dvd_mul_left a 2), h2a_pos.ne'⟩
  have hprod2a := prod_cyclotomic_eq_X_pow_sub_one h2a_pos ℤ
  have hproda := prod_cyclotomic_eq_X_pow_sub_one ha ℤ
  rw [← Finset.prod_sdiff hsub, hproda] at hprod2a
  have hfact : (X : ℤ[X]) ^ (2 * a) - 1 = (X ^ a + 1) * (X ^ a - 1) := by
    rw [mul_comm 2 a, pow_mul]
    ring
  rw [hfact] at hprod2a
  have hne : (X : ℤ[X]) ^ a - 1 ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℤ)) h0
    simp [zero_pow ha.ne'] at he
  have hdivpoly : ∏ d ∈ (2 * a).divisors \ a.divisors, cyclotomic d ℤ = X ^ a + 1 :=
    mul_right_cancel₀ hne hprod2a
  have hmem : 2 * a ∈ (2 * a).divisors \ a.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, h2a_pos.ne'⟩, ?_⟩
    rintro ⟨hdvd, _⟩
    have := Nat.le_of_dvd ha hdvd
    omega
  have hdvd : cyclotomic (2 * a) ℤ ∣ X ^ a + 1 := by
    rw [← hdivpoly]
    exact Finset.dvd_prod_of_mem _ hmem
  have hdvdZ : (cyclotomic (2 * a) ℤ).eval (p : ℤ) ∣ (p : ℤ) ^ a + 1 := by
    obtain ⟨Q, hQ⟩ := hdvd
    refine ⟨Q.eval (p : ℤ), ?_⟩
    have := congrArg (Polynomial.eval (p : ℤ)) hQ
    simpa [eval_add, eval_pow, eval_X, eval_one, eval_mul] using this
  have hdvdN := Int.natAbs_dvd_natAbs.mpr hdvdZ
  have hcast : ((p : ℤ) ^ a + 1).natAbs = 1 + p ^ a := by
    have : (p : ℤ) ^ a + 1 = ((1 + p ^ a : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  rwa [hcast] at hdvdN

private lemma cyclotomic_dvd_geom_sum {n r : ℕ} (hr : r.Prime) (hrn : r ∣ n)
    (hn : 0 < n) (p : ℕ) :
    ((cyclotomic n ℤ).eval (p : ℤ)).natAbs ∣ ∑ j ∈ Finset.range r, (p ^ (n / r)) ^ j := by
  let u := n / r
  have hu_mul : u * r = n := Nat.div_mul_cancel hrn
  have hu_pos : 0 < u :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hu_mul; omega
  have hsub : u.divisors ⊆ n.divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨hd.1.trans (hu_mul ▸ dvd_mul_right u r), hn.ne'⟩
  have hprodn := prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  have hprodu := prod_cyclotomic_eq_X_pow_sub_one hu_pos ℤ
  rw [← Finset.prod_sdiff hsub, hprodu] at hprodn
  have hfact : (X : ℤ[X]) ^ n - 1 = (∑ j ∈ Finset.range r, (X ^ u) ^ j) * (X ^ u - 1) := by
    rw [geom_sum_mul, ← pow_mul, hu_mul]
  rw [hfact] at hprodn
  have hne : (X : ℤ[X]) ^ u - 1 ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℤ)) h0
    simp [zero_pow hu_pos.ne'] at he
  have hdivpoly :
      ∏ d ∈ n.divisors \ u.divisors, cyclotomic d ℤ = ∑ j ∈ Finset.range r, (X ^ u) ^ j :=
    mul_right_cancel₀ hne hprodn
  have hmem : n ∈ n.divisors \ u.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
    rintro ⟨hdvd, _⟩
    have hle := Nat.le_of_dvd hu_pos hdvd
    have hr2 := hr.two_le
    nlinarith
  have hdvd : cyclotomic n ℤ ∣ ∑ j ∈ Finset.range r, (X ^ u) ^ j := by
    rw [← hdivpoly]
    exact Finset.dvd_prod_of_mem _ hmem
  have hdvdZ :
      (cyclotomic n ℤ).eval (p : ℤ) ∣ ∑ j ∈ Finset.range r, ((p : ℤ) ^ u) ^ j := by
    obtain ⟨Q, hQ⟩ := hdvd
    refine ⟨Q.eval (p : ℤ), ?_⟩
    have := congrArg (Polynomial.eval (p : ℤ)) hQ
    simpa [eval_finsetSum, eval_pow, eval_X, eval_mul] using this
  have hdvdN := Int.natAbs_dvd_natAbs.mpr hdvdZ
  have hcast :
      (∑ j ∈ Finset.range r, ((p : ℤ) ^ u) ^ j).natAbs =
        ∑ j ∈ Finset.range r, (p ^ u) ^ j := by
    have : (∑ j ∈ Finset.range r, ((p : ℤ) ^ u) ^ j : ℤ) =
        ((∑ j ∈ Finset.range r, (p ^ u) ^ j : ℕ) : ℤ) := by
      push_cast; rfl
    rw [this, Int.natAbs_natCast]
  rwa [hcast] at hdvdN

private lemma not_sq_dvd_geom_sum_of_odd_prime {r x : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hx : x % r = 1) : ¬ r ^ 2 ∣ ∑ j ∈ Finset.range r, x ^ j := by
  let k := x / r
  have hx_eq : x = 1 + k * r := by
    have hdm := Nat.div_add_mod x r
    rw [hx, mul_comm r (x / r)] at hdm
    change k * r + 1 = x at hdm
    omega
  have hpow_zmod (j : ℕ) :
      ((x ^ j : ℕ) : ZMod (r ^ 2)) = 1 + (j : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : ((x ^ (j + 1) : ℕ) : ZMod (r ^ 2)) =
          ((x ^ j : ℕ) : ZMod (r ^ 2)) * (x : ZMod (r ^ 2)) := by
        rw [pow_succ x j, Nat.cast_mul]
      rw [h1, ih, hx_eq]
      have hrr : ((r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) = 0 := by
        rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
      push_cast
      calc (1 + (j : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) *
              (1 + (k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)))
          = 1 + ((j : ZMod (r ^ 2)) + 1) * (k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) +
              (j : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) ^ 2 * ((r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) := by ring
        _ = 1 + ((j : ZMod (r ^ 2)) + 1) * (k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) := by
            rw [hrr, mul_zero, add_zero]
  have hsum_zmod :
      ((∑ j ∈ Finset.range r, x ^ j : ℕ) : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
    rw [Nat.cast_sum]
    calc ∑ j ∈ Finset.range r, ((x ^ j : ℕ) : ZMod (r ^ 2))
        = ∑ j ∈ Finset.range r,
            (1 + (j : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) :=
          Finset.sum_congr rfl fun j _ => hpow_zmod j
      _ = (r : ZMod (r ^ 2)) +
            ((∑ j ∈ Finset.range r, j : ℕ) : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (r : ZMod (r ^ 2)) := by
          have hodd : 2 ∣ r - 1 := by
            rcases hr.eq_two_or_odd with h2 | hodd
            · exact (hr2 h2).elim
            · omega
          have hsid : ∑ j ∈ Finset.range r, j = r * ((r - 1) / 2) := by
            rw [Finset.sum_range_id, Nat.mul_div_assoc r hodd]
          have hdvd_r2 : r ^ 2 ∣ (∑ j ∈ Finset.range r, j) * r := by
            rw [hsid]
            refine ⟨(r - 1) / 2, ?_⟩
            ring
          have hzero :
              ((∑ j ∈ Finset.range r, j : ℕ) : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
            rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
            exact hdvd_r2
          rw [hzero, zero_mul, add_zero]
  intro hdvd
  have h0 : ((∑ j ∈ Finset.range r, x ^ j : ℕ) : ZMod (r ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [hsum_zmod, ZMod.natCast_eq_zero_iff] at h0
  have hle := Nat.le_of_dvd hr.pos h0
  have := hr.two_le
  nlinarith

end OMA.Proof_Erdos1052_R4_H2_R1_H1_R2_H2_R1_H2

open Finset Polynomial OMA.Proof_Erdos1052_R4_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R1.H2 := by
  intro p a hp hp4 ha
  have hp5 : 5 ≤ p := by
    have hp2 := hp.two_le
    by_contra hlt
    have hp5' : p < 5 := by omega
    interval_cases p
    · omega
    · omega
    · norm_num at hp
  let n := 2 * a
  have hn8 : 8 ≤ n := by dsimp only [n]; omega
  let M := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
  have hMdvd : M ∣ 1 + p ^ a := cyclotomic_two_mul_dvd_pow_add_one a (by omega) p
  have hMgt : 2 * n < M := by
    have h1 := two_mul_lt_four_pow_totient n hn8
    have h2 : 4 ^ n.totient ≤ (p - 1) ^ n.totient := Nat.pow_le_pow_left (by omega) _
    have h3 : (p - 1) ^ n.totient < M :=
      sub_one_pow_totient_lt_natAbs_cyclotomic_eval (by omega) (by omega)
    omega
  have hM0 : M ≠ 0 := by omega
  have hnot4 : ¬ 4 ∣ M := by
    intro h4
    have h4p : 4 ∣ 1 + p ^ a := h4.trans hMdvd
    have hmod : p ^ a % 4 = 1 := by
      rw [Nat.pow_mod, hp4, one_pow]
      decide
    omega
  by_contra hno
  push Not at hno
  have hodd_prop : ∀ r ∈ M.primeFactors, r ≠ 2 →
      r ∣ n ∧ M.factorization r ≤ 1 ∧ ∀ q ∈ n.primeFactors, q ≤ r := by
    intro r hrM hr2
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hrM
    have hrdvdM : r ∣ M := Nat.dvd_of_mem_primeFactors hrM
    have hrdvd1 : r ∣ 1 + p ^ a := hrdvdM.trans hMdvd
    have hord_ne : orderOf (p : ZMod r) ≠ n := hno r hr hr2 hrdvd1
    let k := n.factorization r
    let m := n / r ^ k
    have hrk_dvd : r ^ k ∣ n := Nat.ordProj_dvd n r
    have hsplit : r ^ k * m = n := Nat.mul_div_cancel' hrk_dvd
    have hm_pos : 0 < m :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hsplit; omega
    have hr_not_m : ¬ r ∣ m := Nat.not_dvd_ordCompl hr (by omega)
    have : Fact r.Prime := ⟨hr⟩
    have : NeZero (m : ZMod r) := ⟨fun h0 => hr_not_m ((ZMod.natCast_eq_zero_iff m r).mp h0)⟩
    have hroot : (cyclotomic n (ZMod r)).IsRoot (p : ZMod r) := by
      rw [IsRoot.def, ← map_cyclotomic_int n (ZMod r)]
      have hev : (Polynomial.map (Int.castRingHom (ZMod r)) (cyclotomic n ℤ)).eval (p : ZMod r) =
          (((cyclotomic n ℤ).eval (p : ℤ) : ℤ) : ZMod r) := by
        rw [Polynomial.eval_map]
        simp
      rw [hev, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.mpr hrdvdM
    rw [← hsplit] at hroot
    have hprim : IsPrimitiveRoot (p : ZMod r) m :=
      (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (m := m) (k := k) (p := r) (R := ZMod r)).mp hroot
    have hord_eq : orderOf (p : ZMod r) = m := hprim.eq_orderOf.symm
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero, one_mul] at hsplit
      exact hord_ne (hord_eq.trans hsplit)
    have hr_dvd_n : r ∣ n := (dvd_pow_self r (by omega)).trans hrk_dvd
    have hp_ne0 : (p : ZMod r) ≠ 0 := by
      intro h0
      have hrp : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp h0
      have hrpa : r ∣ p ^ a := hrp.trans (dvd_pow_self p (by omega))
      have hr1 : r ∣ 1 := (Nat.dvd_add_left hrpa).mp hrdvd1
      exact hr.not_dvd_one hr1
    have hfermat : (p : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne0
    have hm_dvd_r1 : m ∣ r - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hfermat
    have hm_lt_r : m < r := by
      have hle := Nat.le_of_dvd (by have := hr.two_le; omega) hm_dvd_r1
      omega
    have hnot_r2 : ¬ r ^ 2 ∣ M := by
      intro hr2M
      have hgeom := cyclotomic_dvd_geom_sum hr hr_dvd_n (by omega) p
      have hnr : n / r = r ^ (k - 1) * m := by
        have : n = r * (r ^ (k - 1) * m) := by
          calc n = r ^ k * m := hsplit.symm
            _ = r ^ (k - 1 + 1) * m := by rw [Nat.sub_add_cancel hk_pos]
            _ = r * (r ^ (k - 1) * m) := by rw [pow_succ']; ring
        rw [this, Nat.mul_div_cancel_left _ hr.pos]
      have hmod1 : p ^ (n / r) % r = 1 := by
        have hz : ((p ^ (n / r) : ℕ) : ZMod r) = 1 := by
          rw [hnr, mul_comm, pow_mul, Nat.cast_pow, Nat.cast_pow, hprim.pow_eq_one, one_pow]
        have hz' : ((p ^ (n / r) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by simpa using hz
        rw [ZMod.natCast_eq_natCast_iff'] at hz'
        simpa [Nat.mod_eq_of_lt hr.one_lt] using hz'
      exact not_sq_dvd_geom_sum_of_odd_prime hr hr2 hmod1 (hr2M.trans hgeom)
    have hfac_le : M.factorization r ≤ 1 := by
      by_contra hgt
      have h2le : 2 ≤ M.factorization r := by omega
      exact hnot_r2 ((Nat.pow_dvd_pow r h2le).trans (Nat.ordProj_dvd M r))
    refine ⟨hr_dvd_n, hfac_le, ?_⟩
    intro q hqn
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqn
    have hqdvd : q ∣ r ^ k * m := hsplit.symm ▸ Nat.dvd_of_mem_primeFactors hqn
    rcases hq.dvd_mul.mp hqdvd with hqr | hqm
    · have hqr' := hq.dvd_of_dvd_pow hqr
      exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr')
    · exact (Nat.le_of_dvd hm_pos hqm).trans hm_lt_r.le
  have hfac2 : M.factorization 2 ≤ 1 := by
    by_contra hgt
    have h2le : 2 ≤ M.factorization 2 := by omega
    exact hnot4 ((Nat.pow_dvd_pow 2 h2le).trans (Nat.ordProj_dvd M 2))
  have hfac_all : ∀ q ∈ M.primeFactors, M.factorization q ≤ 1 := by
    intro q hq
    by_cases hq2 : q = 2
    · exact hq2 ▸ hfac2
    · exact (hodd_prop q hq hq2).2.1
  have hM_le_prod : M ≤ ∏ q ∈ M.primeFactors, q := by
    calc M = ∏ q ∈ M.primeFactors, q ^ M.factorization q :=
          (Nat.prod_factorization_pow_eq_self hM0).symm
      _ ≤ ∏ q ∈ M.primeFactors, q ^ 1 := by
          apply Finset.prod_le_prod'
          intro q hq
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (hfac_all q hq)
      _ = ∏ q ∈ M.primeFactors, q := by simp
  have herase_card : (M.primeFactors.erase 2).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    obtain ⟨hr₁2, hr₁M⟩ := Finset.mem_erase.mp hr₁
    obtain ⟨hr₂2, hr₂M⟩ := Finset.mem_erase.mp hr₂
    have h1 := hodd_prop r₁ hr₁M hr₁2
    have h2 := hodd_prop r₂ hr₂M hr₂2
    have hr₁_mem : r₁ ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr₁M, h1.1, by omega⟩
    have hr₂_mem : r₂ ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr₂M, h2.1, by omega⟩
    exact le_antisymm (h2.2.2 r₁ hr₁_mem) (h1.2.2 r₂ hr₂_mem)
  have hprod_erase_le : ∏ q ∈ M.primeFactors.erase 2, q ≤ n := by
    rcases Finset.card_le_one_iff_subset_singleton.mp herase_card with ⟨r₀, hr₀⟩
    by_cases hempty : M.primeFactors.erase 2 = ∅
    · rw [hempty, Finset.prod_empty]; omega
    · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hrr0 : r = r₀ := Finset.mem_singleton.mp (hr₀ hr)
      have heq : M.primeFactors.erase 2 = {r} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx; exact (Finset.mem_singleton.mp (hr₀ hx)).trans hrr0.symm
        · rintro rfl; exact hr
      rw [heq, Finset.prod_singleton]
      obtain ⟨hr2, hrM⟩ := Finset.mem_erase.mp hr
      exact Nat.le_of_dvd (by omega) (hodd_prop r hrM hr2).1
  have hprod_le : ∏ q ∈ M.primeFactors, q ≤ 2 * n := by
    by_cases h2M : 2 ∈ M.primeFactors
    · rw [← Finset.mul_prod_erase M.primeFactors (fun q => q) h2M]
      exact Nat.mul_le_mul_left 2 hprod_erase_le
    · rw [Finset.erase_eq_of_notMem h2M] at hprod_erase_le
      omega
  omega
