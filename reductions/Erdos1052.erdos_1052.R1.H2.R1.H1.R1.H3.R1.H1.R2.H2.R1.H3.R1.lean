import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1

/-! # Source-regime split and unrestricted odd-tower capacity for exponent-lifting multiplicity

Decomposes `∑ q ∈ Q, ∑ p ∈ sources q, (n.factorization p).factorization q` by swapping the sum
to source primes `p ∈ n.primeFactors`, proving:
1. Every `q ∈ Q` satisfies `5 ≤ q`, so every source prime `p` with `n.factorization p < 5` (all
   simple primes and exponents `2, 3, 4`) contributes `0`, and only `q ≠ p` with `q ∣ n.factorization p`
   survive.
2. For all odd `x` and odd `p`, `(x ^ p + 1) / (x + 1)` is odd (`odd_quot_pow_add_one`), removing
   the `2 ∣ x ∨ x % 4 = 1` hypothesis from `fresh_prime` / `many_prime_divisors` (`many_prime_divisors_any`).
   Consequently every source prime `p ≠ 3` with `¬ 3 ∣ 1 + p ^ e` has at least
   `(n.factorization p).factorization q + 1` distinct odd `2 mod 3` prime factors in `1 + p ^ e`.
3. Splits the surviving `5 ≤ n.factorization p` sum into:
   * `H1`: the binary component `p = 2` (`5 ≤ n.factorization 2`), with the odd-tower lower bound
     when `Even (n.factorization 2)`.
   * `H2`: a pointwise single-prime bound for `p = 3` or `3 ∣ 1 + p ^ e` (multiplied by `B + 1` in
     `main` since `{3} ∪ {u | 3 ∣ 1 + u ^ e}` has cardinality at most `B + 1`).
   * `H3`: repeated odd primes `5 ≤ p` with `5 ≤ n.factorization p` and `¬ 3 ∣ 1 + p ^ e`, equipped
     with `p % 3 = 1 ∨ (p % 3 = 2 ∧ Even (n.factorization p))` and the proved `(j + 1)`-divisor
     tower lower bound at every active `q`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H3
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos pmod_one pmod_two_even pmod_two_odd)

lemma five_le_of_prime_mod3_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2) :
    5 ≤ q := by
  have h2 := hq.two_le
  omega

lemma odd_quot_pow_add_one {x p : ℕ} (hx : Odd x) (hp : Odd p) :
    Odd ((x ^ p + 1) / (x + 1)) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := hp
  induction k with
  | zero =>
    rw [Nat.mul_zero, zero_add, pow_one, Nat.div_self (Nat.succ_pos _)]
    exact ⟨0, rfl⟩
  | succ k ih =>
    let x := 2 * a + 1
    have hd : x + 1 ∣ x ^ (2 * k + 1) + 1 := by
      simpa using Odd.nat_add_dvd_pow_add_pow x 1 ⟨k, rfl⟩
    let Q := (x ^ (2 * k + 1) + 1) / (x + 1)
    have hQ : (x + 1) * Q = x ^ (2 * k + 1) + 1 := Nat.mul_div_cancel' hd
    obtain ⟨b, hb⟩ : Odd Q := ih
    let Q' := 2 * (x ^ 2 * b + a * x) + 1
    have h1 : Q' + 2 * a = x ^ 2 * (2 * b + 1) := by dsimp only [Q', x]; ring
    have h2 : 1 + (x + 1) * (2 * a) = x ^ 2 := by dsimp only [x]; ring
    have h3 : (x + 1) * Q' + (x + 1) * (2 * a) =
        (x ^ (2 * (k + 1) + 1) + 1) + (x + 1) * (2 * a) := by
      calc (x + 1) * Q' + (x + 1) * (2 * a)
          = (x + 1) * (Q' + 2 * a) := by ring
        _ = x ^ 2 * ((x + 1) * Q) := by rw [h1, ← hb]; ring
        _ = x ^ 2 * (x ^ (2 * k + 1) + 1) := by rw [hQ]
        _ = x ^ (2 * k + 1) * x ^ 2 + (1 + (x + 1) * (2 * a)) := by rw [h2]; ring
        _ = (x ^ (2 * (k + 1) + 1) + 1) + (x + 1) * (2 * a) := by
            rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]; ring
    have h4 : (x + 1) * Q' = x ^ (2 * (k + 1) + 1) + 1 := Nat.add_right_cancel h3
    change Odd (((x ^ (2 * (k + 1) + 1) + 1)) / (x + 1))
    rw [← h4, Nat.mul_div_cancel_left Q' (Nat.succ_pos x)]
    exact ⟨x ^ 2 * b + a * x, rfl⟩

lemma quotient_valuation {p q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqx : q ∣ x + 1) (hpodd : Odd p) :
    padicValNat q ((x ^ p + 1) / (x + 1)) = padicValNat q p := by
  let : Fact q.Prime := ⟨hq⟩
  have hd : x + 1 ∣ x ^ p + 1 := by simpa using hpodd.nat_add_dvd_pow_add_pow x 1
  have hqx' : ¬ q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp hqx)
  rw [padicValNat.div_of_dvd hd]
  have hl := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) hqx hqx' hpodd
  simp only [one_pow] at hl
  omega

theorem fresh_prime_any {x p : ℕ} (hx3 : x % 3 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hpx : p ∣ x + 1) :
    ∃ q, q.Prime ∧ q % 3 = 2 ∧ q ≠ 2 ∧ ¬ q ∣ x + 1 ∧ q ∣ x ^ p + 1 := by
  by_cases h2x : 2 ∣ x
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2.fresh_prime
      hx3 (Or.inl h2x) hp hp2 hp3 hpx
  · let : Fact p.Prime := ⟨hp⟩
    let Q := (x ^ p + 1) / (x + 1)
    have hpodd := hp.odd_of_ne_two hp2
    have hd : x + 1 ∣ x ^ p + 1 := by simpa using hpodd.nat_add_dvd_pow_add_pow x 1
    have he : Q * (x + 1) = x ^ p + 1 := Nat.div_mul_cancel hd
    have hQ : Q ≠ 0 := by intro h; rw [h, zero_mul] at he; omega
    have hval : padicValNat p Q = 1 := by
      rw [quotient_valuation hp hp2 hpx hpodd, padicValNat_self]
    have hdp : p ∣ Q := dvd_of_one_le_padicValNat (by omega)
    let R := Q / p
    have hR : R * p = Q := Nat.div_mul_cancel hdp
    have hR0 : R ≠ 0 := by intro h; rw [h, zero_mul] at hR; exact hQ hR.symm
    have hpR : ¬ p ∣ R := by
      apply mt (dvd_iff_padicValNat_ne_zero hR0).mp
      simp [R, padicValNat.div hdp, hval]
    have hxpow : x ^ p % 3 = 1 := by
      have h : x ≡ 1 [MOD 3] := hx3
      simpa [Nat.ModEq] using h.pow p
    have hQ3 : Q % 3 = 1 := by
      have h := congrArg (fun t : ℕ => t % 3) he
      change (Q * (x + 1)) % 3 = (x ^ p + 1) % 3 at h
      rw [Nat.mul_mod, Nat.add_mod, hx3, Nat.add_mod (x ^ p), hxpow] at h
      change (Q % 3 * 2) % 3 = 2 at h
      omega
    have hR3 : R % 3 = 2 := by
      have h := congrArg (fun t : ℕ => t % 3) hR
      change (R * p) % 3 = Q % 3 at h
      rw [Nat.mul_mod, hp3, hQ3] at h
      omega
    obtain ⟨q, hq, hqR, hq3⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 R hR3
    have hqQ : q ∣ Q := hqR.trans (hR ▸ dvd_mul_right R p)
    have hqBig : q ∣ x ^ p + 1 := hqQ.trans (he ▸ dvd_mul_right Q (x + 1))
    have hq2 : q ≠ 2 := by
      rintro rfl
      have hxodd : Odd x := Nat.odd_iff.mpr (by omega)
      obtain ⟨t, ht⟩ := odd_quot_pow_add_one hxodd hpodd
      obtain ⟨s, hs⟩ := hqQ
      change Q = 2 * t + 1 at ht
      omega
    refine ⟨q, hq, hq3, hq2, ?_, hqBig⟩
    intro hqx
    let : Fact q.Prime := ⟨hq⟩
    have hqp : q ≠ p := by rintro rfl; exact hpR hqR
    have hv := quotient_valuation hq hq2 hqx hpodd
    have hn : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
    change padicValNat q Q = _ at hv
    rw [padicValNat.eq_zero_of_not_dvd hn] at hv
    exact ((dvd_iff_padicValNat_ne_zero hQ).mp hqQ) hv

theorem many_prime_divisors_any {x p : ℕ} (hx3 : x % 3 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hpx : p ∣ x + 1) (j : ℕ) :
    ∃ A : Finset ℕ, A.card = j + 1 ∧
      ∀ q ∈ A, q.Prime ∧ q % 3 = 2 ∧ q ≠ 2 ∧ q ∣ x ^ (p ^ j) + 1 := by
  induction j with
  | zero =>
    refine ⟨{p}, by simp, ?_⟩
    intro q hq
    obtain rfl : q = p := Finset.mem_singleton.mp hq
    exact ⟨hp, hp3, hp2, by simpa using hpx⟩
  | succ j ih =>
    obtain ⟨A, hA, ha⟩ := ih
    let X := x ^ (p ^ j)
    have hpodd := hp.odd_of_ne_two hp2
    have hD : x + 1 ∣ X + 1 := by simpa [X] using (hpodd.pow (n := j)).nat_add_dvd_pow_add_pow x 1
    have hX3 : X % 3 = 1 := by
      have hm : x ≡ 1 [MOD 3] := hx3
      simpa [Nat.ModEq, X] using hm.pow (p ^ j)
    obtain ⟨q, hq, hq3, hq2, hnew, hqbig⟩ := fresh_prime_any hX3 hp hp2 hp3 (hpx.trans hD)
    have hnot : q ∉ A := fun h => hnew (ha q h).2.2.2
    have hstep : X + 1 ∣ X ^ p + 1 := by simpa using hpodd.nat_add_dvd_pow_add_pow X 1
    refine ⟨insert q A, by rw [Finset.card_insert_of_notMem hnot, hA], ?_⟩
    intro r hr
    rw [pow_succ p j, pow_mul]
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨hq, hq3, hq2, hqbig⟩
    · exact ⟨(ha r hr).1, (ha r hr).2.1, (ha r hr).2.2.1, ((ha r hr).2.2.2).trans hstep⟩

lemma parity_and_tower_of_not_three_dvd {p e : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hno3 : ¬ 3 ∣ 1 + p ^ e) :
    (p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) ∧
    ∀ q : ℕ, q.Prime → q ≠ 2 → q % 3 = 2 → q ∣ 1 + p ^ (ordCompl[q] e) →
      e.factorization q + 1 ≤
        ((1 + p ^ e).primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2)).card := by
  have hpmod0 : p % 3 ≠ 0 := fun h0 =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hpar : p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e) := by
    by_cases h1 : p % 3 = 1
    · exact Or.inl h1
    · have h2 : p % 3 = 2 := by omega
      refine Or.inr ⟨h2, ?_⟩
      rw [Nat.even_iff]
      by_contra hodd
      have hm := pmod_two_odd (e := e) h2 (by omega)
      exact hno3 (by omega)
  refine ⟨hpar, ?_⟩
  intro q hq hq2 hqm3 hqd
  have hx3 : (p ^ (ordCompl[q] e)) % 3 = 1 := by
    rcases hpar with h1 | ⟨h2, hev⟩
    · exact pmod_one h1
    · have hrod : Odd (q ^ e.factorization q) := (hq.odd_of_ne_two hq2).pow
      have hbeq : ordCompl[q] e * q ^ e.factorization q = e :=
        (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self e q)
      have hb0 : ordCompl[q] e % 2 = 0 := by
        by_contra hb1
        have hbo : Odd (ordCompl[q] e) := Nat.odd_iff.mpr (by omega)
        have heo : Odd e := hbeq ▸ hbo.mul hrod
        obtain ⟨k, hk⟩ := hev
        obtain ⟨m, hm⟩ := heo
        omega
      exact pmod_two_even h2 hb0
  obtain ⟨A, hAcard, hA⟩ := many_prime_divisors_any hx3 hq hq2 hqm3
    (by simpa [Nat.add_comm] using hqd) (e.factorization q)
  have hpow : (p ^ (ordCompl[q] e)) ^ (q ^ e.factorization q) + 1 = 1 + p ^ e := by
    rw [← pow_mul, (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self e q), Nat.add_comm]
  have hsub : A ⊆ (1 + p ^ e).primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2) := by
    intro r hr
    obtain ⟨hrp, hrm3, hr2, hrd⟩ := hA r hr
    rw [hpow] at hrd
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, hrd, by positivity⟩, hr2, hrm3⟩
  exact hAcard ▸ Finset.card_le_card hsub

lemma three_donor_odd_prime {p e : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (h3 : 3 ∣ 1 + p ^ e) : p % 3 = 2 ∧ Odd e := by
  have hpmod0 : p % 3 ≠ 0 := fun h0 =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hpmod2 : p % 3 = 2 := by
    by_contra hne2
    have h1 : p % 3 = 1 := by omega
    have hm := pmod_one (e := e) h1
    omega
  refine ⟨hpmod2, ?_⟩
  rw [Nat.odd_iff]
  by_contra hev
  have hm := pmod_two_even (e := e) hpmod2 (by omega)
  omega

lemma inner_sum_eq_filtered {n p : ℕ} (hp : p ∈ n.primeFactors) :
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    (∑ q ∈ Q, if q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))
      then (n.factorization p).factorization q else 0) =
    ∑ q ∈ Q.filter (fun q => 5 ≤ q ∧ q ≠ p ∧ q ∣ n.factorization p ∧
      q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))),
      (n.factorization p).factorization q := by
  intro Q
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hqmem, hq2, hq3, _⟩ := Finset.mem_filter.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hqmem
  have hq5 : 5 ≤ q := five_le_of_prime_mod3_two hqp hq2 hq3
  have hepos : 1 ≤ n.factorization p := fact_pos hp
  by_cases hd : q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))
  · have hqnep : q ≠ p := by
      rintro rfl
      have hbpos : 0 < ordCompl[q] (n.factorization q) := Nat.ordCompl_pos q (by omega)
      have hpow : q ∣ q ^ (ordCompl[q] (n.factorization q)) := dvd_pow_self q hbpos.ne'
      exact hqp.not_dvd_one ((Nat.dvd_add_left hpow).mp hd)
    by_cases hqdvd : q ∣ n.factorization p
    · simp [hd, hq5, hqnep, hqdvd]
    · simp [hqdvd, Nat.factorization_eq_zero_of_not_dvd hqdvd]
  · simp [hd]

lemma filtered_sum_zero_of_lt_five {n p : ℕ} (hp : p ∈ n.primeFactors)
    (hlt : n.factorization p < 5) (Q : Finset ℕ) :
    (∑ q ∈ Q.filter (fun q => 5 ≤ q ∧ q ≠ p ∧ q ∣ n.factorization p ∧
      q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))),
      (n.factorization p).factorization q) = 0 := by
  refine Finset.sum_eq_zero fun q hq => ?_
  obtain ⟨_, hq5, _, hqdvd, _⟩ := Finset.mem_filter.mp hq
  have hle : q ≤ n.factorization p := Nat.le_of_dvd (fact_pos hp) hqdvd
  omega

lemma card_three_donors_le {n B : ℕ}
    (hB : (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ 5 ≤ n.factorization p ∧
      (p = 3 ∨ 3 ∣ 1 + p ^ n.factorization p))).card ≤ B + 1 := by
  let D := n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ 5 ≤ n.factorization p ∧
      (p = 3 ∨ 3 ∣ 1 + p ^ n.factorization p)) ⊆ insert 3 D := by
    intro p hp
    obtain ⟨hpmem, _, _, hcases⟩ := Finset.mem_filter.mp hp
    rcases hcases with rfl | h3
    · exact Finset.mem_insert_self 3 D
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpmem, h3⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le 3 D
  exact h1.trans (h2.trans (Nat.add_le_add_right hB 1))

lemma sum_three_way_le (P U W : Finset ℕ) (g : ℕ → ℕ) (K1 K2 K3 B : ℕ)
    (hU : U ⊆ P) (hW : W ⊆ P)
    (hcover : ∀ p ∈ P, g p = 0 ∨ p = 2 ∨ p ∈ U ∨ p ∈ W)
    (h2 : 2 ∈ P → g 2 ≤ K1)
    (hUcard : U.card ≤ B + 1)
    (hUbound : ∀ p ∈ U, g p ≤ K2)
    (hWbound : ∑ p ∈ W, g p ≤ K3) :
    ∑ p ∈ P, g p ≤ K1 + (B + 1) * K2 + K3 := by
  have hpt : ∀ p ∈ P, g p ≤
      (if p = 2 then K1 else 0) + (if p ∈ U then g p else 0) + (if p ∈ W then g p else 0) := by
    intro p hp
    rcases hcover p hp with h0 | rfl | hpU | hpW
    · omega
    · have := h2 hp; simp; omega
    · simp [hpU]; omega
    · simp [hpW]
  have hs2 : (∑ p ∈ P, if p = 2 then K1 else 0) ≤ K1 := by
    rw [← Finset.sum_filter]
    have hsub : P.filter (fun p => p = 2) ⊆ ({2} : Finset ℕ) := fun p hp =>
      Finset.mem_singleton.mpr (Finset.mem_filter.mp hp).2
    have hc : (P.filter (fun p => p = 2)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    have heq : (∑ _p ∈ P.filter (fun p => p = 2), K1) = (P.filter (fun p => p = 2)).card * K1 := by
      simp
    rw [heq]
    simpa using Nat.mul_le_mul_right K1 hc
  have hsU : (∑ p ∈ P, if p ∈ U then g p else 0) ≤ (B + 1) * K2 := by
    rw [← Finset.sum_filter]
    have heq : P.filter (fun p => p ∈ U) = U := by
      ext p; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hU h, h⟩⟩
    rw [heq]
    calc ∑ p ∈ U, g p
        ≤ ∑ _p ∈ U, K2 := Finset.sum_le_sum hUbound
      _ = U.card * K2 := by simp
      _ ≤ (B + 1) * K2 := Nat.mul_le_mul_right K2 hUcard
  have hsW : (∑ p ∈ P, if p ∈ W then g p else 0) ≤ K3 := by
    rw [← Finset.sum_filter]
    have heq : P.filter (fun p => p ∈ W) = W := by
      ext p; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hW h, h⟩⟩
    rw [heq]
    exact hWbound
  calc ∑ p ∈ P, g p
      ≤ ∑ p ∈ P, ((if p = 2 then K1 else 0) + (if p ∈ U then g p else 0) +
          (if p ∈ W then g p else 0)) := Finset.sum_le_sum hpt
    _ = (∑ p ∈ P, if p = 2 then K1 else 0) + (∑ p ∈ P, if p ∈ U then g p else 0) +
        (∑ p ∈ P, if p ∈ W then g p else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ K1 + (B + 1) * K2 + K3 := Nat.add_le_add (Nat.add_le_add hs2 hsU) hsW

lemma prime_classify_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  have := hp.two_le
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  omega

def H1 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n) →
    (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B →
    5 ≤ n.factorization 2 →
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    (¬ 3 ∣ 1 + 2 ^ n.factorization 2 → Even (n.factorization 2) ∧
      ∀ q ∈ Q, q ∣ 1 + 2 ^ (ordCompl[q] (n.factorization 2)) →
        (n.factorization 2).factorization q + 1 ≤
          ((1 + 2 ^ n.factorization 2).primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2)).card) →
    (∑ q ∈ Q.filter (fun q => 5 ≤ q ∧ q ≠ 2 ∧ q ∣ n.factorization 2 ∧
      q ∣ 1 + 2 ^ (ordCompl[q] (n.factorization 2))),
      (n.factorization 2).factorization q) ≤ K

def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n) →
    (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B →
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    ∀ p ∈ n.primeFactors, p ≠ 2 → 5 ≤ n.factorization p →
      (p = 3 ∨ (p % 3 = 2 ∧ Odd (n.factorization p) ∧ 3 ∣ 1 + p ^ n.factorization p)) →
      (∑ q ∈ Q.filter (fun q => 5 ≤ q ∧ q ≠ p ∧ q ∣ n.factorization p ∧
        q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))),
        (n.factorization p).factorization q) ≤ K

def H3 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n) →
    (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B →
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    let W := n.primeFactors.filter
      (fun p => 5 ≤ p ∧ 5 ≤ n.factorization p ∧ ¬ 3 ∣ 1 + p ^ n.factorization p)
    (∀ p ∈ W, (p % 3 = 1 ∨ (p % 3 = 2 ∧ Even (n.factorization p))) ∧
      ∀ q ∈ Q, q ∣ 1 + p ^ (ordCompl[q] (n.factorization p)) →
        (n.factorization p).factorization q + 1 ≤
          ((1 + p ^ n.factorization p).primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2)).card) →
    (∑ p ∈ W, ∑ q ∈ Q.filter (fun q => 5 ≤ q ∧ q ≠ p ∧ q ∣ n.factorization p ∧
      q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))),
      (n.factorization p).factorization q) ≤ K

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.H3 := by
  intro h1 h2 h3 B
  obtain ⟨K1, hK1⟩ := h1 B
  obtain ⟨K2, hK2⟩ := h2 B
  obtain ⟨K3, hK3⟩ := h3 B
  refine ⟨K1 + (B + 1) * K2 + K3, ?_⟩
  intro n hn h9 hother hB Q sources
  let g := fun p : ℕ => ∑ q ∈ Q.filter (fun q => 5 ≤ q ∧ q ≠ p ∧ q ∣ n.factorization p ∧
    q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))), (n.factorization p).factorization q
  let U := n.primeFactors.filter (fun p => p ≠ 2 ∧ 5 ≤ n.factorization p ∧
    (p = 3 ∨ 3 ∣ 1 + p ^ n.factorization p))
  let W := n.primeFactors.filter
    (fun p => 5 ≤ p ∧ 5 ≤ n.factorization p ∧ ¬ 3 ∣ 1 + p ^ n.factorization p)
  have hswap : (∑ q ∈ Q, ∑ p ∈ sources q, (n.factorization p).factorization q) =
      ∑ p ∈ n.primeFactors, g p := by
    calc (∑ q ∈ Q, ∑ p ∈ sources q, (n.factorization p).factorization q)
        = ∑ q ∈ Q, ∑ p ∈ n.primeFactors,
            if q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))
            then (n.factorization p).factorization q else 0 :=
          Finset.sum_congr rfl fun q _ => Finset.sum_filter _ _
      _ = ∑ p ∈ n.primeFactors, ∑ q ∈ Q,
            if q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))
            then (n.factorization p).factorization q else 0 := Finset.sum_comm
      _ = ∑ p ∈ n.primeFactors, g p :=
          Finset.sum_congr rfl fun p hp => inner_sum_eq_filtered hp
  rw [hswap]
  refine sum_three_way_le n.primeFactors U W g K1 K2 K3 B
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_ ?_
    (card_three_donors_le hB) ?_ ?_
  · intro p hp
    by_cases h5e : n.factorization p < 5
    · exact Or.inl (filtered_sum_zero_of_lt_five hp h5e Q)
    have hge5 : 5 ≤ n.factorization p := Nat.le_of_not_lt h5e
    by_cases hp2 : p = 2
    · exact Or.inr (Or.inl hp2)
    by_cases h3case : p = 3 ∨ 3 ∣ 1 + p ^ n.factorization p
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hp, hp2, hge5, h3case⟩)))
    · rw [not_or] at h3case
      have hp5 : 5 ≤ p := prime_classify_five (Nat.prime_of_mem_primeFactors hp) hp2 h3case.1
      exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hp, hp5, hge5, h3case.2⟩)))
  · intro h2mem
    by_cases h5e : n.factorization 2 < 5
    · rw [show g 2 = 0 from filtered_sum_zero_of_lt_five h2mem h5e Q]
      exact Nat.zero_le K1
    · refine hK1 n hn h9 hother hB (Nat.le_of_not_lt h5e) (fun hno3 => ?_)
      obtain ⟨hpar, htow⟩ := parity_and_tower_of_not_three_dvd Nat.prime_two (by decide) hno3
      have hev : Even (n.factorization 2) := by
        rcases hpar with h1 | ⟨_, hev⟩
        · exfalso; norm_num at h1
        · exact hev
      refine ⟨hev, fun q hq hqd => ?_⟩
      obtain ⟨hqmem, hq2, hq3, _⟩ := Finset.mem_filter.mp hq
      exact htow q (Nat.prime_of_mem_primeFactors hqmem) hq2 hq3 hqd
  · intro p hpU
    obtain ⟨hp, hp2, hge5, hcases⟩ := Finset.mem_filter.mp hpU
    refine hK2 n hn h9 hother hB p hp hp2 hge5 ?_
    rcases hcases with rfl | h3d
    · exact Or.inl rfl
    · by_cases hp3 : p = 3
      · exact Or.inl hp3
      · obtain ⟨hm3, hodde⟩ := three_donor_odd_prime (Nat.prime_of_mem_primeFactors hp) hp2 hp3 h3d
        exact Or.inr ⟨hm3, hodde, h3d⟩
  · refine hK3 n hn h9 hother hB (fun p hpW => ?_)
    obtain ⟨hp, hp5, _, hno3⟩ := Finset.mem_filter.mp hpW
    have hp3 : p ≠ 3 := by intro h; subst h; norm_num at hp5
    obtain ⟨hpar, htow⟩ :=
      parity_and_tower_of_not_three_dvd (Nat.prime_of_mem_primeFactors hp) hp3 hno3
    refine ⟨hpar, fun q hq hqd => ?_⟩
    obtain ⟨hqmem, hq2, hq3, _⟩ := Finset.mem_filter.mp hq
    exact htow q (Nat.prime_of_mem_primeFactors hqmem) hq2 hq3 hqd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H3_R1
