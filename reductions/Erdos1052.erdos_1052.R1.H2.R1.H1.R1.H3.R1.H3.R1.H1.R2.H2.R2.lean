import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2

Credit: @cipherianable

Orthogonal parity and mod-9 reduction (complementary to the 2-adic `v_17(n)` split in R1):
Since `q % 3 = 2`, `q % 9 ≠ 8`, `n.factorization q = 1`, and
`n.primeFactors.card % 2 = 0 ↔ (1 + q ^ 1) % 9 = 3`, the parity of `n.primeFactors.card`
determines `q % 9 ∈ {2, 5}`:

1. Unconditionally in both branches, we prove `Even (n.factorization 17)`,
   `¬ 5 ∣ 2 ^ padicValNat 2 n + 1`, the universal mod-9 lifting law
   `∀ c, c.Prime → c % 9 = 8 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S`, and the concrete
   forced-kernel implications `41 ∣ a → 13121 ∈ S` and `59 ∣ a → 1889 ∈ S`.
2. `H1` (`n.primeFactors.card % 2 = 0`): proves `q % 9 = 2`, `q ≠ 5`, the mod-9 lifting law
   `∀ c, c.Prime → c % 9 = 5 → c ∣ 2 ^ a + 1 → c ∈ S`, and `25 ∣ a → 401 ∈ S`, `61 ∣ a → 977 ∈ S`.
3. `H2` (`n.primeFactors.card % 2 = 1`): proves `q % 9 = 5`, the mod-9 lifting law
   `∀ c, c.Prime → c % 9 = 2 → c ∣ 2 ^ a + 1 → c ∈ S`, and `11 ∣ a → 353 ∈ S`,
   `19 ∣ a → 1217 ∈ S`, `71 ∣ a → 2273 ∈ S`, `85 ∣ a → 1361 ∈ S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

private theorem mod_eight_mul_of_dvd {a d : ℕ} (ha : a % 8 = 4) (hd : Odd d) (hda : d ∣ a) :
    a % (2 * (4 * d)) = 4 * d := by
  obtain ⟨k, hk⟩ : ∃ k, a = 4 * (2 * k + 1) := ⟨a / 8, by omega⟩
  have hcop : Nat.Coprime d 4 := (Nat.coprime_two_left.mpr hd).symm.pow_right 2
  have hdk : d ∣ 2 * k + 1 := hcop.dvd_of_dvd_mul_left (hk ▸ hda)
  obtain ⟨b, hb⟩ := hdk
  have hbo : Odd b := by
    rcases Nat.even_or_odd b with ⟨c, rfl⟩ | ho
    · have h2d : 2 ∣ 2 * k + 1 := hb ▸ dvd_mul_of_dvd_right ⟨c, by ring⟩ d
      omega
    · exact ho
  obtain ⟨c, rfl⟩ := hbo
  have ha_eq : a = (4 * d) * (2 * c + 1) := by rw [hk, hb]; ring
  rw [ha_eq]
  have hrew : (4 * d) * (2 * c + 1) = (2 * (4 * d)) * c + (4 * d) := by ring
  rw [hrew, Nat.mul_add_mod_self_left]
  have hdpos : 0 < d := by have := Nat.odd_iff.mp hd; omega
  exact Nat.mod_eq_of_lt (by omega)

private theorem dvd_two_pow_add_one_of_zmod {e c : ℕ}
    (h : (1 + (2 : ZMod c) ^ e) = 0) : c ∣ 1 + 2 ^ e := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

private theorem force_in_S_of_dvd {a d c : ℕ} {S : Finset ℕ}
    (ha : a % 8 = 4) (hd : Odd d) (hda : d ∣ a)
    (hc : c.Prime) (hcdiv : c ∣ 1 + 2 ^ (4 * d))
    (hlift : c.Prime → c ∣ 2 ^ a + 1 → c ∈ S) : c ∈ S := by
  have hmod := mod_eight_mul_of_dvd ha hd hda
  have hpow : 1 + 2 ^ (4 * d) ∣ 1 + 2 ^ a := one_add_pow_dvd_of_odd_mul hmod
  exact hlift hc (by simpa [add_comm] using hcdiv.trans hpow)

private theorem not_five_dvd_two_pow_add_one {a : ℕ} (ha : a % 8 = 4) : ¬ 5 ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 4 * k := ⟨a / 4, by omega⟩
  rw [hk]
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ (4 * k) + 1) 5).mpr hd
  push_cast at hz
  rw [pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow] at hz
  revert hz; decide

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 → 17 ∈ S →
    Even (n.factorization 17) →
    ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    n.primeFactors.card % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 9 = 2 ∧ q ≠ 5 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ c, c.Prime → (c % 9 = 5 ∨ c % 9 = 8) → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    (25 ∣ padicValNat 2 n → 401 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    (59 ∣ padicValNat 2 n → 1889 ∈ S) →
    (61 ∣ padicValNat 2 n → 977 ∈ S) →
    (71 ∣ padicValNat 2 n → 2273 ∈ S) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 → 17 ∈ S →
    Even (n.factorization 17) →
    ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    n.primeFactors.card % 2 = 1 →
    (∃ q ∈ n.primeFactors, q % 9 = 5 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ c, c.Prime → (c % 9 = 2 ∨ c % 9 = 8) → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    (59 ∣ padicValNat 2 n → 1889 ∈ S) →
    (85 ∣ padicValNat 2 n → 1361 ∈ S) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS hcard hna h3 _ hqex _ _ _ ha8 h17S
  obtain ⟨q, hqpf, hq3, hq9, hq1, huniq, _, hseed, _, _, hpar, hqndvd⟩ := hqex
  have hn0 : n ≠ 0 := hn.2.ne'
  have h17pf : 17 ∈ n.primeFactors := by
    have h17info := (hS 17).mp h17S
    exact Nat.mem_primeFactors.mpr
      ⟨h17info.1, (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans h17info.2.2, hn0⟩
  have h17ge2 : 2 ≤ n.factorization 17 :=
    ((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hn0).mp ((hS 17).mp h17S).2.2
  have heven17 : Even (n.factorization 17) := by
    rw [Nat.even_iff]
    by_contra hodd
    have h17q : 17 = q := huniq 17 h17pf (by decide) (by omega)
    rw [h17q, hq1] at h17ge2
    omega
  have hnot5 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 := not_five_dvd_two_pow_add_one ha8
  by_cases hcard_even : n.primeFactors.card % 2 = 0
  · have hqmod9 : q % 9 = 2 := by
      have h9 := hpar.mp hcard_even
      rw [hq1, pow_one] at h9
      omega
    have hlift : ∀ c, c.Prime → (c % 9 = 5 ∨ c % 9 = 8) → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S := by
      intro c hc hc9 hcd
      have hc3 : c % 3 = 2 := by omega
      rcases hseed c hc hc3 hcd with rfl | hcS
      · omega
      · exact hcS
    have h25 : 25 ∣ padicValNat 2 n → 401 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨12, rfl⟩ hd (by norm_num) (by norm_num)
        (fun hc hcd => hlift 401 hc (by decide) hcd)
    have h41 : 41 ∣ padicValNat 2 n → 13121 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨20, rfl⟩ hd (by norm_num) (by norm_num)
        (fun hc hcd => hlift 13121 hc (by decide) hcd)
    have h59 : 59 ∣ padicValNat 2 n → 1889 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨29, rfl⟩ hd (by norm_num) (by norm_num)
        (fun hc hcd => hlift 1889 hc (by decide) hcd)
    have h61 : 61 ∣ padicValNat 2 n → 977 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨30, rfl⟩ hd (by norm_num) (by norm_num)
        (fun hc hcd => hlift 977 hc (by decide) hcd)
    have h71 : 71 ∣ padicValNat 2 n → 2273 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨35, rfl⟩ hd (by norm_num)
        (Nat.dvd_iff_mod_eq_zero.mpr (by
          rw [show 4 * (2 * 35 + 1) = 142 * 2 by rfl, pow_mul, Nat.add_mod, Nat.pow_mod]
          norm_num))
        (fun hc hcd => hlift 2273 hc (by decide) hcd)
    exact (hA1 n hn S hS hcard hna h3 ha8 h17S heven17 hnot5 hcard_even
      ⟨q, hqpf, hqmod9, by omega, hq1, huniq, hseed, hqndvd⟩ hlift h25 h41 h59 h61 h71).trans
      (le_max_left _ _)
  · have hcard_odd : n.primeFactors.card % 2 = 1 := by omega
    have hqmod9 : q % 9 = 5 := by
      have h9 : (1 + q ^ n.factorization q) % 9 ≠ 3 := fun h => hcard_even (hpar.mpr h)
      rw [hq1, pow_one] at h9
      omega
    have hlift : ∀ c, c.Prime → (c % 9 = 2 ∨ c % 9 = 8) → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S := by
      intro c hc hc9 hcd
      have hc3 : c % 3 = 2 := by omega
      rcases hseed c hc hc3 hcd with rfl | hcS
      · omega
      · exact hcS
    have h11 : 11 ∣ padicValNat 2 n → 353 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨5, rfl⟩ hd (by norm_num) (by norm_num)
        (fun hc hcd => hlift 353 hc (by decide) hcd)
    have h19 : 19 ∣ padicValNat 2 n → 1217 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨9, rfl⟩ hd (by norm_num) (by norm_num)
        (fun hc hcd => hlift 1217 hc (by decide) hcd)
    have h41 : 41 ∣ padicValNat 2 n → 13121 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨20, rfl⟩ hd (by norm_num) (by norm_num)
        (fun hc hcd => hlift 13121 hc (by decide) hcd)
    have h59 : 59 ∣ padicValNat 2 n → 1889 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨29, rfl⟩ hd (by norm_num) (by norm_num)
        (fun hc hcd => hlift 1889 hc (by decide) hcd)
    have h85 : 85 ∣ padicValNat 2 n → 1361 ∈ S := fun hd =>
      force_in_S_of_dvd ha8 ⟨42, rfl⟩ hd (by norm_num)
        (Nat.dvd_iff_mod_eq_zero.mpr (by
          rw [show 4 * (2 * 42 + 1) = 170 * 2 by rfl, pow_mul, Nat.add_mod, Nat.pow_mod]
          norm_num))
        (fun hc hcd => hlift 1361 hc (by decide) hcd)
    exact (hA2 n hn S hS hcard hna h3 ha8 h17S heven17 hnot5 hcard_odd
      ⟨q, hqpf, hqmod9, hq1, huniq, hseed, hqndvd⟩ hlift h11 h19 h41 h59 h85).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2
