import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2

/-! Three distinct repeated odd primes in the four-mod-eight branch of Erdős 1052. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2 (four_mod_eight)

private theorem exponent_residue {q k e : ℕ} (hk : 0 < k)
    (period : (q : ZMod 17) ^ (2 * k) = 1)
    (unique_residue : ∀ r : Fin (2 * k), 1 + (q : ZMod 17) ^ r.val = 0 → r.val = k)
    (hd : 17 ∣ 1 + q ^ e) : e % (2 * k) = k := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hpow : (q : ZMod 17) ^ e = (q : ZMod 17) ^ (e % (2 * k)) := by
    conv_lhs => rw [← Nat.mod_add_div e (2 * k)]
    rw [pow_add, pow_mul, period, one_pow, mul_one]
  rw [hpow] at hz
  exact unique_residue ⟨_, Nat.mod_lt _ (by omega)⟩ hz

private theorem component_witness {q e : ℕ} (hq : q = 5 ∨ q = 19 ∨ q = 41761)
    (hd : 17 ∣ 1 + q ^ e) :
    ∃ m : ℕ, m % 3 = 2 ∧ Odd m ∧ ¬ (17 ∣ m) ∧ ¬ (q ∣ m) ∧ m ∣ 1 + q ^ e := by
  have choose_m (k m : ℕ) (hk : 0 < k)
      (period : (q : ZMod 17) ^ (2 * k) = 1)
      (uniq : ∀ r : Fin (2 * k), 1 + (q : ZMod 17) ^ r.val = 0 → r.val = k)
      (hm : m % 3 = 2 ∧ Odd m ∧ ¬ (17 ∣ m) ∧ ¬ (q ∣ m) ∧ m ∣ 1 + q ^ k) :
      ∃ m : ℕ, m % 3 = 2 ∧ Odd m ∧ ¬ (17 ∣ m) ∧ ¬ (q ∣ m) ∧ m ∣ 1 + q ^ e := by
    obtain ⟨h3, hodd, h17, hq', hdiv⟩ := hm
    exact ⟨m, h3, hodd, h17, hq', hdiv.trans
      (one_add_pow_dvd_of_odd_mul (exponent_residue hk period uniq hd))⟩
  rcases hq with rfl | rfl | rfl
  · exact choose_m 8 11489 (by decide) (by decide) (by decide) (by decide)
  · exact choose_m 4 3833 (by decide) (by decide) (by decide) (by decide)
  · exact choose_m 4 89455004423659313 (by decide) (by decide) (by decide) (by decide)

private theorem repeated_factor {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hpar : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (hqf : q ∈ n.primeFactors) (hq : q = 5 ∨ q = 19 ∨ q = 41761)
    (hd : 17 ∣ 1 + q ^ n.factorization q) : ∃ p ∈ S, p ≠ 17 ∧ p ≠ q ∧ p % 3 = 2 := by
  obtain ⟨m, hm3, hodd, hm17, hmq, hm⟩ := component_witness hq hd
  obtain ⟨p, hp, hpm, hp3⟩ := exists_prime_mod3 m hm3
  have hp2 : p ≠ 2 := fun heq =>
    Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (heq ▸ hpm))
  have hcop : p.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd' =>
    (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two hp2)) (even_iff_two_dvd.mpr hd')).symm
  have hpn : p ∣ n := hcop.dvd_of_dvd_mul_left
    (dvd_two_mul_of_src hn hqf (hpm.trans hm))
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have heven := hpar p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩) hp3
  have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization p by omega)
  exact ⟨p, (hS p).mpr ⟨hp, hp2, hsq⟩, fun eq => hm17 (eq ▸ hpm), fun eq => hmq (eq ▸ hpm), hp3⟩

/-- A repeated supplier of 17 forces at least three distinct repeated odd primes
when the exponent of 17 is four modulo eight. -/
theorem three_le_card {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hpar : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (h17 : 17 ∈ S) (he : n.factorization 17 % 8 = 4)
    (hs : ∃ q ∈ S, q ≠ 17 ∧ 17 ∣ 1 + q ^ n.factorization q) : 3 ≤ S.card := by
  have factor_of_mem (r : ℕ) (hr : r ∈ S) : r ∈ n.primeFactors := by
    obtain ⟨hprime, _, hsq⟩ := (hS r).mp hr
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, (dvd_pow_self r (by decide : (2 : ℕ) ≠ 0)).trans hsq, hn.2.ne'⟩
  obtain ⟨q, hqS, hq17, hd⟩ := hs
  obtain ⟨_, forced⟩ := four_mod_eight hn hS hpar (factor_of_mem 17 h17) he
  have extra : ∃ p ∈ S, p ≠ 17 ∧ p ≠ q := by
    by_cases hq : q = 5 ∨ q = 19 ∨ q = 41761
    · obtain ⟨p, hp, hp17, hpq, _⟩ := repeated_factor hn hS hpar (factor_of_mem q hqS) hq hd
      exact ⟨p, hp, hp17, hpq⟩
    · rcases forced with hbig | h19 | h5
      · exact ⟨41761, hbig, by decide, fun eq => hq (Or.inr (Or.inr eq.symm))⟩
      · exact ⟨19, h19, by decide, fun eq => hq (Or.inr (Or.inl eq.symm))⟩
      · exact ⟨5, h5, by decide, fun eq => hq (Or.inl eq.symm)⟩
  obtain ⟨p, hpS, hp17, hpq⟩ := extra
  have hsub : ({q, 17} : Finset ℕ) ⊆ S := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hqS
    · exact h17
  have hpnew : p ∉ ({q, 17} : Finset ℕ) := by simp [hpq, hp17]
  have hcard := Finset.card_le_card (Finset.insert_subset hpS hsub)
  have hqnew : q ∉ ({17} : Finset ℕ) := by simpa using hq17
  rw [Finset.card_insert_of_notMem hpnew, Finset.card_insert_of_notMem hqnew,
    Finset.card_singleton] at hcard
  exact hcard

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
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
    n.factorization 17 % 8 = 4 → 41761 ∈ n.primeFactors →
    (41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S) →
    (∃ q ∈ S, (q = 5 ∨ q = 19 ∨ q = 41761) ∧ 17 ∣ 1 + q ^ n.factorization q ∧
      ∃ p ∈ S, p ≠ 17 ∧ p ≠ q ∧ p % 3 = 2) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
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
    n.factorization 17 % 8 = 4 → 41761 ∈ n.primeFactors →
    (41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S) →
    (∃ q ∈ S, q ≠ 17 ∧ q ≠ 5 ∧ q ≠ 19 ∧ q ≠ 41761 ∧ 17 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS _hsize hkernel h3 heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier he hbig hcases
  have hs := hsupplier
  obtain ⟨q, hqS, hq17, _, hodd⟩ := hs
  have hd : 17 ∣ 1 + q ^ n.factorization q :=
    ((by decide : Nat.Prime 17).dvd_iff_one_le_factorization (by positivity)).2 hodd.pos
  have hthree := three_le_card hn hS hpar h17 he ⟨q, hqS, hq17, hd⟩
  by_cases hq : q = 5 ∨ q = 19 ∨ q = 41761
  · obtain ⟨hqprime, _, hqsq⟩ := (hS q).mp hqS
    have hqf := Nat.mem_primeFactors.mpr
      ⟨hqprime, (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hqsq, hn.2.ne'⟩
    exact (hA n hn S hS hthree hkernel h3 heven hlarge hsimple hpar hseed hcount hbalance
      hmod h17 hnot17 hnosimple hsupplier he hbig hcases
      ⟨q, hqS, hq, hd, repeated_factor hn hS hpar hqf hq hd⟩).trans (le_max_left A B)
  · exact (hB n hn S hS hthree hkernel h3 heven hlarge hsimple hpar hseed hcount hbalance
      hmod h17 hnot17 hnosimple hsupplier he hbig hcases
      ⟨q, hqS, hq17, fun eq => hq (Or.inl eq), fun eq => hq (Or.inr (Or.inl eq)),
        fun eq => hq (Or.inr (Or.inr eq)), hd⟩).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2
