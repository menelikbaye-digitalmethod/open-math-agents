import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1

/-!
Direct proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1.H2` (`F_9` stratum).

The prime `q = 7455602825647884208337395736200454918783366342657` divides `F_9 = 2 ^ 512 + 1`, hence
`2 ^ a + 1` (`a` an odd multiple of `512`), hence `n`; it is not in `S = {2424833, w}`, so it is a simple
prime of `n`, and so is `5`. Then `(1 + q) * (1 + 5) ∣ 2 * n` with `q % 3 = 2`, so `9 ∣ n` and `3 ∈ S`,
against `128 ≤ z` for `z ∈ S`. The primality of `q` is a chain of Lucas certificates checked by the
kernel (`luc`):
  q - 1 = 2^11 * 19 * 47 * 82488781 * 1143290228161321 * 43226490359557706629,
  1143290228161321 - 1 = 2^3 * 3^2 * 5 * 29 * 101 * 1084262953,
  1084262953 - 1 = 2^3 * 3 * 45177623,
  43226490359557706629 - 1 = 2^2 * 3 * 7 * 514601075709020317,
  514601075709020317 - 1 = 2^2 * 3 * 594163 * 72174509311,
  72174509311 - 1 = 2 * 3 * 5 * 11299 * 212923.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
  (odd_multiple_factor component_divisor)

/-- Lucas test: `p + 1` is prime if `p` is the product of the primes in `l`, `a ^ p = 1` and
`a ^ (p / x) ≠ 1` for `x ∈ l` (powers by binary recursion, so that the kernel can check them). -/
private theorem luc {p : ℕ} (a : ZMod (p + 1)) (l : List ℕ) (hl : ∀ x ∈ l, x.Prime)
    (h : p = l.prod ∧ npowBinRecAuto p a = 1 ∧ ∀ x ∈ l, npowBinRecAuto (p / x) a ≠ 1) :
    (p + 1).Prime := by
  have e (k) : a ^ k = npowBinRecAuto k a := by
    change npowRecAuto k a = _; rw [npowRec_eq_npowBinRec]
  refine lucas_primality _ a (by simpa [e] using h.2.1) fun q hq hd => ?_
  rw [Nat.add_sub_cancel, h.1, Prime.dvd_prod_iff hq.prime] at hd
  obtain ⟨x, hx, hqx⟩ := hd
  rw [Nat.add_sub_cancel, e, (Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 hqx]
  exact h.2.2 x hx

private lemma solve_f9 {n w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n)
    (h48 : 48 ≤ padicValNat 2 n)
    (ha : padicValNat 2 n % 1024 = 512)
    (hSw : S = {2424833, w}) (hwlo : 2626 ≤ w) (hwhi : w ≤ 25260) : False := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have h1 : Nat.Prime 1084262953 := luc 5 [2, 2, 2, 3, 45177623] (by norm_num) (by decide +kernel)
  have h2 : Nat.Prime 1143290228161321 :=
    luc 26 [2, 2, 2, 3, 3, 5, 29, 101, 1084262953] (by simp [h1]; norm_num) (by decide +kernel)
  have h3 : Nat.Prime 72174509311 := luc 3 [2, 3, 5, 11299, 212923] (by norm_num) (by decide +kernel)
  have h4 : Nat.Prime 514601075709020317 :=
    luc 5 [2, 2, 3, 594163, 72174509311] (by simp [h3]; norm_num) (by decide +kernel)
  have h5' : Nat.Prime 43226490359557706629 :=
    luc 6 [2, 2, 3, 7, 514601075709020317] (by simp [h4]; norm_num) (by decide +kernel)
  have h6 : Nat.Prime 7455602825647884208337395736200454918783366342657 :=
    luc 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 47, 82488781, 1143290228161321, 43226490359557706629]
      (by simp [h2, h5']; norm_num) (by decide +kernel)
  obtain ⟨q, hq, hq_f9, hq3, hq2, hq1, hqw⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ 512 + 1 ∧ q % 3 = 2 ∧
      q ≠ 2 ∧ q ≠ 2424833 ∧ 25260 < q := ⟨_, h6, by decide +kernel⟩
  have hq_a : q ∣ 2 ^ padicValNat 2 n + 1 :=
    hq_f9.trans (odd_multiple_factor (b := 2) (d := 512) (m := padicValNat 2 n) (by simpa using ha))
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hqcop : q.Coprime 2 :=
    hq.coprime_iff_not_dvd.mpr fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hqn : q ∣ n := component_divisor hn Nat.prime_two h2n hqcop (by rwa [h2fac])
  have simple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hpS : p ∉ S) :
      n.factorization p = 1 := by
    have := hp.factorization_pos_of_dvd hpos.ne' hpn
    have : n.factorization p < 2 := by
      by_contra h
      exact hpS ((hS p).mpr ⟨hp, hp2, (Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd n p)⟩)
    omega
  have hqfac := simple hq hq2 hqn (by rw [hSw]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have h5fac := simple (by norm_num) (by norm_num) h5 fun h => by have := (hmin 5 h).1; omega
  have hprod_dvd := Finset.prod_dvd_prod_of_subset {q, 5} n.primeFactors
    (fun x => 1 + x ^ n.factorization x) (Finset.insert_subset_iff.2
      ⟨Nat.mem_primeFactors.2 ⟨hq, hqn, hpos.ne'⟩, by simpa using Nat.mem_primeFactors.2 ⟨by norm_num, h5, hpos.ne'⟩⟩)
  rw [Finset.prod_pair (by omega), hs, hqfac, h5fac, pow_one, pow_one] at hprod_dvd
  have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left
    ((mul_dvd_mul (Nat.dvd_of_mod_eq_zero (by omega) : 3 ∣ 1 + q) (by norm_num : 3 ∣ 1 + 5)).trans hprod_dvd)
  have := (hmin 3 ((hS 3).mpr ⟨by decide, by decide, h9n⟩)).1
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hmin _ _ h5 _ _ _ _ _ _ _ h48 ha _ w hSw hwlo hwhi _ _
  exact False.elim (solve_f9 hn hS hmin h5 h48 ha hSw hwlo hwhi)
