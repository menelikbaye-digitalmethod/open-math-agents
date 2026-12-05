import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-!
# The repeated supplier of 17 in a 3-free unitary perfect number

When the exponent of 17 is twice an odd number, the factor
17² + 1 = 2 · 5 · 29 forces two other repeated primes. If one of those
two primes supplies 17, its exponent is 8 modulo 16. Its eighth power
plus one then forces a fourth repeated odd prime. This eliminates the
entire case of at most three repeated odd primes in that residue class.

The remaining uniform bounds concern the class where the exponent is
divisible by four, and the class containing 5, 17, 29 and a fourth prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

private theorem odd_dvd_of_component {n p d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hd : Odd d) (hs : d ∣ 1 + p ^ n.factorization p) : d ∣ n := by
  have coprime : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd' =>
    (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hd')).symm
  exact coprime.dvd_of_dvd_mul_left (dvd_two_mul_of_src h hp hs)

private theorem square_dvd_of_even_exponent {n q : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hd : q ∣ n) (he : n.factorization q % 2 = 0) : q ^ 2 ∣ n := by
  have exponent_pos := hq.factorization_pos_of_dvd hn hd
  exact (hq.pow_dvd_iff_le_factorization hn).mpr (by omega)

/-- When the exponent of 17 is twice an odd number, both 5 and 29
must occur with even, positive exponents. -/
theorem forced_squares {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h17 : 17 ∈ n.primeFactors) (he : n.factorization 17 % 4 = 2)
    (hparity : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) :
    5 ^ 2 ∣ n ∧ 29 ^ 2 ∣ n := by
  have component : (1 + (17 : ℕ) ^ 2) ∣ 1 + 17 ^ n.factorization 17 :=
    one_add_pow_dvd_of_odd_mul he
  have d5 : 5 ∣ n := odd_dvd_of_component h h17 (by decide)
    ((by decide : 5 ∣ 1 + (17 : ℕ) ^ 2).trans component)
  have d29 : 29 ∣ n := odd_dvd_of_component h h17 (by decide)
    ((by decide : 29 ∣ 1 + (17 : ℕ) ^ 2).trans component)
  have h29 : (29 : ℕ).Prime := by decide
  exact ⟨square_dvd_of_even_exponent h.2.ne' (by decide) d5
      (hparity 5 (Nat.mem_primeFactors.mpr ⟨by decide, d5, h.2.ne'⟩) (by decide)),
    square_dvd_of_even_exponent h.2.ne' h29 d29
      (hparity 29 (Nat.mem_primeFactors.mpr ⟨h29, d29, h.2.ne'⟩) (by decide))⟩

theorem forced_repeated_primes {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (h17 : 17 ∈ S)
    (he : n.factorization 17 % 4 = 2)
    (hparity : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) :
    5 ∈ S ∧ 29 ∈ S ∧ 3 ≤ S.card := by
  obtain ⟨h17prime, _, h17square⟩ := (hS 17).mp h17
  have h17factor : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h17prime, (dvd_pow_self 17 (by decide : (2 : ℕ) ≠ 0)).trans h17square, h.2.ne'⟩
  obtain ⟨h5square, h29square⟩ := forced_squares h h17factor he hparity
  have h5 := (hS 5).mpr ⟨by decide, by decide, h5square⟩
  have h29 := (hS 29).mpr ⟨by decide, by decide, h29square⟩
  have subset : ({5, 17, 29} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact h5
    · exact h17
    · exact h29
  exact ⟨h5, h29, (by decide : 3 ≤ ({5, 17, 29} : Finset ℕ).card).trans
    (Finset.card_le_card subset)⟩

private theorem exponent_eight_mod_sixteen {q e : ℕ} (hq : q = 5 ∨ q = 29)
    (hd : 17 ∣ 1 + q ^ e) : e % 16 = 8 := by
  have h16 : (q : ZMod 17) ^ 16 = 1 := by
    rcases hq with rfl | rfl <;> decide
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have hexp : (q : ZMod 17) ^ e = (q : ZMod 17) ^ (e % 16) := by
    conv_lhs => rw [← Nat.mod_add_div e 16]
    rw [pow_add, pow_mul, h16, one_pow, mul_one]
  rw [hexp] at hzero
  have hsmall : ∀ r : Fin 16, 1 + (q : ZMod 17) ^ r.val = 0 → r.val = 8 := by
    rcases hq with rfl | rfl <;> decide
  exact hsmall ⟨e % 16, Nat.mod_lt _ (by decide)⟩ hzero

private theorem extra_repeated_prime {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hparity : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (hq : q ∈ n.primeFactors) (hcase : q = 5 ∨ q = 29)
    (h17 : 17 ∣ 1 + q ^ n.factorization q) :
    ∃ p ∈ S, p ≠ 5 ∧ p ≠ 17 ∧ p ≠ 29 := by
  let m := (1 + q ^ 8) / 34
  have hm : m % 3 = 2 ∧ m ∣ 1 + q ^ 8 ∧ Odd m ∧ ¬ 5 ∣ m ∧ ¬ 17 ∣ m ∧ ¬ 29 ∣ m := by
    rcases hcase with rfl | rfl <;> decide
  obtain ⟨p, hp, hpm, hp3⟩ := exists_prime_mod3 m hm.1
  obtain ⟨hmuldvd, hmodd, hm5, hm17, hm29⟩ := hm.2
  have hp2 : p ≠ 2 := fun hp2 => Nat.not_even_iff_odd.mpr hmodd (even_iff_two_dvd.mpr (hp2 ▸ hpm))
  have hpodd := hp.odd_of_ne_two hp2
  have hdepth := exponent_eight_mod_sixteen hcase h17
  have hpdvd : p ∣ n := odd_dvd_of_component h hq hpodd
    (hpm.trans (hmuldvd.trans (one_add_pow_dvd_of_odd_mul hdepth)))
  have hpf := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, h.2.ne'⟩
  have hpsq := square_dvd_of_even_exponent h.2.ne' hp hpdvd (hparity p hpf hp3)
  exact ⟨p, (hS p).mpr ⟨hp, hp2, hpsq⟩, fun eq => hm5 (eq ▸ hpm),
    fun eq => hm17 (eq ▸ hpm), fun eq => hm29 (eq ▸ hpm)⟩

/-- An external repeated supplier of 17 forces a fourth repeated prime
in the branch where the exponent of 17 is twice an odd number. -/
theorem four_le_card_of_supplier {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (h17 : 17 ∈ S)
    (he : n.factorization 17 % 4 = 2)
    (hparity : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hsupplier : ∃ q ∈ S, q ≠ 17 ∧ 17 ∣ 1 + q ^ n.factorization q) :
    4 ≤ S.card := by
  obtain ⟨h5, h29, _⟩ := forced_repeated_primes h hS h17 he hparity
  obtain ⟨q, hqS, hq17, hsource⟩ := hsupplier
  have hextra : ∃ p ∈ S, p ≠ 5 ∧ p ≠ 17 ∧ p ≠ 29 := by
    by_cases hq : q = 5 ∨ q = 29
    · obtain ⟨hqprime, _, hqsq⟩ := (hS q).mp hqS
      have hqf := Nat.mem_primeFactors.mpr
        ⟨hqprime, (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hqsq, h.2.ne'⟩
      exact extra_repeated_prime h hS hparity hqf hq hsource
    · exact ⟨q, hqS, fun eq => hq (Or.inl eq), hq17, fun eq => hq (Or.inr eq)⟩
  obtain ⟨p, hpS, hp5, hp17, hp29⟩ := hextra
  have hsubset : ({5, 17, 29} : Finset ℕ) ⊆ S := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact h5
    · exact h17
    · exact h29
  have hpnew : p ∉ ({5, 17, 29} : Finset ℕ) := by simp [hp5, hp17, hp29]
  have hcard := Finset.card_le_card (Finset.insert_subset hpS hsubset)
  rw [Finset.card_insert_of_notMem hpnew, show ({5, 17, 29} : Finset ℕ).card = 3 by decide] at hcard
  exact hcard

/-- The uniform bound when the exponent of 17 is divisible by four. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 4 = 0 → padicValNat 2 n ≤ A

/-- The uniform bound on the remaining configurations with at least
four repeated odd primes, including 5, 17 and 29. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 4 = 2 → 5 ∈ S → 29 ∈ S → 4 ≤ S.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨A, hzero⟩ ⟨B, htwo⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hsize hkernel h3 heven hlarge hsimple hparity hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier
  have h17sq := ((hS 17).1 h17).2.2
  have h17prime : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 17 (by decide : (2 : ℕ) ≠ 0)).trans h17sq, hn.2.ne'⟩
  have h17even := hparity 17 h17prime (by decide)
  by_cases hz : n.factorization 17 % 4 = 0
  · exact (hzero n hn S hS hsize hkernel h3 heven hlarge hsimple hparity hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier hz).trans (le_max_left A B)
  · have ht : n.factorization 17 % 4 = 2 := by omega
    have hsupply : ∃ q ∈ S, q ≠ 17 ∧ 17 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨q, hqS, hq17, _, hodd⟩ := hsupplier
      exact ⟨q, hqS, hq17, ((by decide : Nat.Prime 17).dvd_iff_one_le_factorization
        (by positivity)).2 hodd.pos⟩
    obtain ⟨h5, h29, _⟩ := forced_repeated_primes hn hS h17 ht hparity
    have hfour := four_le_card_of_supplier hn hS h17 ht hparity hsupply
    exact (htwo n hn S hS hsize hkernel h3 heven hlarge hsimple hparity hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier ht h5 h29 hfour).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
