import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1.H3
-- Credit: @proxical
-- uses note #286630

/-!
The unitary product supplies each simple Mersenne factor. Every such prime is
three modulo four, excluding the factor from two and every repeated factor
with even exponent. The residue condition on the repeated primes then leaves
only odd exponents at primes congruent to one modulo three. Simple Mersenne
factors themselves contribute only powers of two to the product.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1_H3_R1

/-- Bound simple Mersenne primes supplied by repeated primes with odd exponent. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := (n.primeFactors.erase 2) \ S
    4 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (2 ^ padicValNat 2 n + 1) * (∏ q ∈ S, (1 + q ^ n.factorization q)) *
      (∏ p ∈ P, (p + 1)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) →
    (P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧
      p ∣ (∏ q ∈ S.filter (fun q => Odd (n.factorization q) ∧ q % 3 = 1),
        (1 + q ^ n.factorization q)))).card ≤ K

/-- Bound simple Mersenne primes supplied by simple non-Mersenne primes. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := (n.primeFactors.erase 2) \ S
    4 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (2 ^ padicValNat 2 n + 1) * (∏ q ∈ S, (1 + q ^ n.factorization q)) *
      (∏ p ∈ P, (p + 1)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) →
    (P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧
      p ∣ (∏ q ∈ P.filter (fun q => q + 1 ≠ 2 ^ (q + 1).factorization 2), (q + 1)))).card ≤ K

private theorem mersenne_mod_four {p k : ℕ} (hp : p.Prime) (h : p + 1 = 2 ^ k) :
    p % 4 = 3 := by
  have hk : 2 ≤ k := by
    by_contra! hlt
    have hp2 := hp.two_le
    interval_cases k <;> norm_num at h <;> omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add] at h
  norm_num at h
  omega

private theorem not_dvd_even_power_add_one {p x e : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (he : Even e) : ¬ p ∣ 1 + x ^ e := by
  obtain ⟨k, rfl⟩ := he
  letI : Fact p.Prime := ⟨hp⟩
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  rw [pow_add] at hz
  have hs : IsSquare (-1 : ZMod p) :=
    ⟨(x : ZMod p) ^ k, (eq_neg_of_add_eq_zero_right hz).symm⟩
  exact ZMod.exists_sq_eq_neg_one_iff.mp hs hmod

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H3 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨K + L, ?_⟩
  intro n hn hns S hS hmin hprod h4 h3 hN
  dsimp only
  intro ha hcard hodd hcross
  let P := (n.primeFactors.erase 2) \ S
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro q hq
    obtain ⟨hq', hne, hd⟩ := (hS q).mp hq
    exact Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
      ⟨hq', (dvd_pow_self q two_ne_zero).trans hd, hn0⟩⟩
  have hsf : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → n.factorization q = 1 := by
    intro q hq hne hout
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hpos := hq'.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
    have hlt : ¬ 2 ≤ n.factorization q := fun h =>
      hout ((hS q).mpr ⟨hq', hne, (hq'.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hfilterS : (n.primeFactors.erase 2).filter (fun q => q ∈ S) = S := by
    ext q
    exact Finset.mem_filter.trans ⟨And.right, fun hq => ⟨hSsub hq, hq⟩⟩
  have hfilterP : (n.primeFactors.erase 2).filter (fun q => q ∉ S) = P := by
    ext q
    simp [P]
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hsf
  rw [hfilterS, hfilterP, hfac] at E
  have hSK := hK n hn hns S hS hmin hprod h4 h3 hN ha hcard hodd hcross E
  have hPL := hL n hn hns S hS hmin hprod h4 h3 hN ha hcard hodd hcross E
  have hevenS := (hN S subset_rfl
    (fun q hq => ⟨((hS q).mp hq).1, hmin q hq⟩) hprod).2
  have hevenA : Even (padicValNat 2 n) := by
    obtain ⟨d, hd⟩ := h4
    exact ⟨2 * d, by omega⟩
  let A := P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧
    p ∣ ∏ q ∈ S.filter (fun q => Odd (n.factorization q) ∧ q % 3 = 1),
      (1 + q ^ n.factorization q))
  let B := P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2 ∧
    p ∣ ∏ q ∈ P.filter (fun q => q + 1 ≠ 2 ^ (q + 1).factorization 2), (q + 1))
  change (P.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ K + L
  refine (Finset.card_le_card (t := A ∪ B) ?_).trans
    ((Finset.card_union_le A B).trans (Nat.add_le_add hSK hPL))
  intro p hp
  obtain ⟨hpP, hM⟩ := Finset.mem_filter.mp hp
  have hpErase := (Finset.mem_sdiff.mp hpP).1
  have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpErase)
  have hmod := mersenne_mod_four hpPrime hM
  have hdiv := Finset.dvd_prod_of_mem (fun q => q) hpP
  have htotal : p ∣ (2 ^ padicValNat 2 n + 1) * (∏ q ∈ S, (1 + q ^ n.factorization q)) *
      (∏ q ∈ P, (q + 1)) := E ▸ dvd_mul_of_dvd_right hdiv _
  rcases hpPrime.dvd_mul.mp htotal with hleft | hright
  · rcases hpPrime.dvd_mul.mp hleft with hA | hSdiv
    · exact (not_dvd_even_power_add_one hpPrime hmod hevenA (by simpa [add_comm] using hA)).elim
    obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff hpPrime.prime _).mp hSdiv
    have hqOdd : Odd (n.factorization q) :=
      Nat.not_even_iff_odd.mp fun he => not_dvd_even_power_add_one hpPrime hmod he hd
    have hq2 : q % 3 ≠ 2 := fun hm => (Nat.not_even_iff_odd.mpr hqOdd) (hevenS q hq hm)
    have hq0 : q % 3 ≠ 0 := by
      intro hm
      have hq3 := (Nat.dvd_prime_two_le ((hS q).mp hq).1 (by decide : 2 ≤ 3)).mp
        (Nat.dvd_of_mod_eq_zero hm)
      have := (hmin q hq).1
      omega
    have hqFilter : q ∈ S.filter (fun r => Odd (n.factorization r) ∧ r % 3 = 1) :=
      Finset.mem_filter.mpr ⟨hq, hqOdd, by omega⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
      ⟨hpP, hM, hd.trans (Finset.dvd_prod_of_mem _ hqFilter)⟩))
  · obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff hpPrime.prime _).mp hright
    have hqM : q + 1 ≠ 2 ^ (q + 1).factorization 2 := by
      intro hm
      rw [hm] at hd
      exact (Finset.ne_of_mem_erase hpErase)
        ((Nat.dvd_prime Nat.prime_two).mp (hpPrime.dvd_of_dvd_pow hd) |>.resolve_left hpPrime.ne_one)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨hpP, hM, hd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hq, hqM⟩))⟩))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1_H3_R1
