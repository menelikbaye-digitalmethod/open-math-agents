import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

/-!
# Exact `2`-adic excess-budget localization and `C(n) = ∅` vs `C(n).Nonempty` dichotomy (`Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H4.R3`)

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4` (`4 ∣ a` branch with exact 2-adic balance
`a + 1 = ∑_{p ∈ O} v_2(1 + p ^ e_p)`) into two hypotheses `H1` and `H2` according to whether the
higher-2-adic class `C(n) = (n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))`
is empty or nonempty, proving unconditionally inside `main`:

1. **Exact `2`-adic valuation dichotomy on odd prime powers**:
   For every odd prime `p`:
   - If `p % 4 = 1 ∨ Even e`, then `p ^ e % 4 = 1`, hence `(1 + p ^ e).factorization 2 = 1`.
   - If `p % 4 = 3 ∧ Odd e`, then `4 ∣ 1 + p ^ e`, hence `2 ≤ (1 + p ^ e).factorization 2`.
2. **Disjointness of `C(n)` from `(2 ^ a + 1).primeFactors`**:
   Every prime divisor `q ∣ 2 ^ a + 1` satisfies `q % 8 = 1` (`q % 4 = 1`), hence `q ∉ C(n)`.
3. **Exact count saturation vs sharpened prime-count cap**:
   - `H1` (`C(n) = ∅`): every odd prime contributes `1`, forcing exact prime-count saturation
     `S.card + R.card = padicValNat 2 n + 1`, `∀ p ∈ S, p % 4 = 1`, and
     `∀ q ∈ R, q % 4 = 3 → Even (n.factorization q)`.
   - `H2` (`C(n).Nonempty`): a witness `p₀ ∈ C(n)` contributes `≥ 2`, sharpening the odd prime
     count to `S.card + R.card ≤ padicValNat 2 n` with `Disjoint C(n) (2 ^ a + 1).primeFactors`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2_H4_R3

open Finset

lemma odd_split (n : ℕ) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma odd_disj (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma sq_mod_four_of_odd {p : ℕ} (hodd : Odd p) (k : ℕ) : (p ^ 2) ^ k % 4 = 1 := by
  obtain ⟨m, rfl⟩ := hodd
  have hsq : (2 * m + 1) ^ 2 % 4 = 1 := by
    have : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
    omega
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hsq]

lemma fact2_eq_one_of_mod4_one_or_even {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p % 4 = 1 ∨ Even e) : (1 + p ^ e).factorization 2 = 1 := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hpow_mod4 : p ^ e % 4 = 1 := by
    rcases h with hm1 | hev
    · induction e with
      | zero => norm_num
      | succ e ih => rw [pow_succ, Nat.mul_mod, ih, hm1]
    · obtain ⟨k, rfl⟩ := hev
      have h2k : k + k = 2 * k := by ring
      rw [h2k, pow_mul, sq_mod_four_of_odd hpo k]
  have hsum_mod4 : (1 + p ^ e) % 4 = 2 := by omega
  obtain ⟨t, ht⟩ : ∃ t, 1 + p ^ e = 2 * (2 * t + 1) := ⟨(1 + p ^ e) / 4, by omega⟩
  rw [ht, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two]
  have hnot2 : ¬ 2 ∣ 2 * t + 1 := by omega
  rw [Nat.factorization_eq_zero_of_not_dvd hnot2]

lemma fact2_ge_two_of_mod4_three_and_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm3 : p % 4 = 3) (hodd_e : Odd e) : 2 ≤ (1 + p ^ e).factorization 2 := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨k, rfl⟩ := hodd_e
  have hmod4 : (1 + p ^ (2 * k + 1)) % 4 = 0 := by
    rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, sq_mod_four_of_odd hpo k, hm3]
  have h4dvd : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := Nat.dvd_of_mod_eq_zero hmod4
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd

/-- Saturated unit-valuation branch (`C(n) = ∅`): every odd prime factor satisfies
`p % 4 = 1 ∨ Even (v_p(n))`, forcing exact odd prime-count saturation `S.card + R.card = a + 1`,
`∀ p ∈ S, p % 4 = 1`, and `∀ q ∈ R, q % 4 = 3 → Even (v_q(n))`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    S.card + R.card = padicValNat 2 n + 1 →
    (∀ p ∈ S, p % 4 = 1) →
    (∀ q ∈ R, q % 4 = 3 → Even (n.factorization q)) →
    (∀ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∈ n.primeFactors.erase 2 ∧ 17 ≤ q ∧ (1 + q ^ n.factorization q).factorization 2 = 1) →
    1 ≤ R.card →
    padicValNat 2 n ≤ A

/-- Higher-2-adic `3 mod 4` witness branch (`C(n).Nonempty`): at least one odd prime `p₀` has
`p₀ % 4 = 3 ∧ Odd (v_{p₀}(n))` (`2 ≤ v_2(1 + p₀ ^ e)`), sharpening the odd prime count to
`S.card + R.card ≤ padicValNat 2 n` with `C(n)` disjoint from `(2 ^ a + 1).primeFactors`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let C := (n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
    C.Nonempty →
    Disjoint C (2 ^ padicValNat 2 n + 1).primeFactors →
    (∀ p ∈ C, 2 ≤ (1 + p ^ n.factorization p).factorization 2) →
    S.card + R.card ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∈ n.primeFactors.erase 2 ∧ 17 ≤ q ∧ (1 + q ^ n.factorization q).factorization 2 = 1) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn hnsq ha1 h4a hnot3 hnot5 hq8 hsum2 hqinfo hwt hR1 => ?_⟩
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set O := n.primeFactors.erase 2
  set C := O.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
  have hO_card : O.card = S.card + R.card := by
    rw [show O = S ∪ R from odd_split n, card_union_of_disjoint (odd_disj n)]
  by_cases hCne : C.Nonempty
  · have hC_ge2 : ∀ p ∈ C, 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hpC
      obtain ⟨hpO, hm3, hodd_e⟩ := mem_filter.mp hpC
      obtain ⟨hp2, hppf⟩ := mem_erase.mp hpO
      exact fact2_ge_two_of_mod4_three_and_odd (Nat.prime_of_mem_primeFactors hppf) hp2 hm3 hodd_e
    have hO_ge1 : ∀ p ∈ O, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hpO
      obtain ⟨hp2, hppf⟩ := mem_erase.mp hpO
      have hpp := Nat.prime_of_mem_primeFactors hppf
      by_cases hp_in_C : p % 4 = 3 ∧ Odd (n.factorization p)
      · have := fact2_ge_two_of_mod4_three_and_odd hpp hp2 hp_in_C.1 hp_in_C.2
        omega
      · have hor : p % 4 = 1 ∨ Even (n.factorization p) := by
          have hp_odd_mod : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
          by_cases hm1 : p % 4 = 1
          · exact Or.inl hm1
          · have hm3 : p % 4 = 3 := by omega
            have hnot_odd : ¬ Odd (n.factorization p) := fun ho => hp_in_C ⟨hm3, ho⟩
            exact Or.inr (Nat.not_odd_iff_even.mp hnot_odd)
        rw [fact2_eq_one_of_mod4_one_or_even hpp hp2 hor]
    have ⟨p0, hp0C⟩ := hCne
    have hp0O : p0 ∈ O := (mem_filter.mp hp0C).1
    have hsum_gt : O.card + 1 ≤ ∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2 := by
      have her_sum : (O.erase p0).card ≤
          ∑ p ∈ O.erase p0, (1 + p ^ n.factorization p).factorization 2 := by
        have hsum := sum_le_sum (s := O.erase p0) (f := fun _ => 1)
          (g := fun p => (1 + p ^ n.factorization p).factorization 2)
          (fun p hp => hO_ge1 p (mem_of_mem_erase hp))
        simpa using hsum
      have hp0_ge2 := hC_ge2 p0 hp0C
      have hcard_er := card_erase_add_one hp0O
      have hsum_er := add_sum_erase O (fun p => (1 + p ^ n.factorization p).factorization 2) hp0O
      omega
    have hSR_le_a : S.card + R.card ≤ padicValNat 2 n := by omega
    have hdisj_seed : Disjoint C (2 ^ padicValNat 2 n + 1).primeFactors := by
      rw [disjoint_left]
      intro q hqC hq_seed
      have hq8_eq : q % 8 = 1 :=
        hq8 q (Nat.prime_of_mem_primeFactors hq_seed) (Nat.dvd_of_mem_primeFactors hq_seed)
      have hq3_eq : q % 4 = 3 := (mem_filter.mp hqC).2.1
      omega
    exact (h2 n hn hnsq ha1 h4a hnot3 hnot5 hq8 hCne hdisj_seed hC_ge2 hSR_le_a
      hsum2 hqinfo hwt hR1).trans (le_max_right _ _)
  · have hC_emp : C = ∅ := not_nonempty_iff_eq_empty.mp hCne
    have hall_v2_one : ∀ p ∈ O, (1 + p ^ n.factorization p).factorization 2 = 1 := by
      intro p hpO
      obtain ⟨hp2, hppf⟩ := mem_erase.mp hpO
      have hpp := Nat.prime_of_mem_primeFactors hppf
      have hp_not_C : ¬ (p % 4 = 3 ∧ Odd (n.factorization p)) := by
        intro hbad
        have hmemC : p ∈ C := mem_filter.mpr ⟨hpO, hbad⟩
        rw [hC_emp] at hmemC
        simp at hmemC
      have hor : p % 4 = 1 ∨ Even (n.factorization p) := by
        have hp_odd_mod : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
        by_cases hm1 : p % 4 = 1
        · exact Or.inl hm1
        · have hm3 : p % 4 = 3 := by omega
          exact Or.inr (Nat.not_odd_iff_even.mp (fun ho => hp_not_C ⟨hm3, ho⟩))
      exact fact2_eq_one_of_mod4_one_or_even hpp hp2 hor
    have hsum_eq_card : (∑ p ∈ O, (1 + p ^ n.factorization p).factorization 2) = O.card := by
      rw [sum_congr rfl hall_v2_one]
      simp
    have hSR_eq : S.card + R.card = padicValNat 2 n + 1 := by omega
    have hS_mod4 : ∀ p ∈ S, p % 4 = 1 := by
      intro p hpS
      obtain ⟨hppf, hp2, hp1⟩ := mem_filter.mp hpS
      have hpp := Nat.prime_of_mem_primeFactors hppf
      have hp_odd_mod : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
      by_contra hne1
      have hm3 : p % 4 = 3 := by omega
      have hmemC : p ∈ C := mem_filter.mpr ⟨mem_erase.mpr ⟨hp2, hppf⟩, hm3, hp1 ▸ odd_one⟩
      rw [hC_emp] at hmemC
      simp at hmemC
    have hR_mod4 : ∀ q ∈ R, q % 4 = 3 → Even (n.factorization q) := by
      intro q hqR hqm3
      obtain ⟨hqpf, hq2, _⟩ := mem_filter.mp hqR
      by_contra hnot_ev
      have hodd_q : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hnot_ev
      have hmemC : q ∈ C := mem_filter.mpr ⟨mem_erase.mpr ⟨hq2, hqpf⟩, hqm3, hodd_q⟩
      rw [hC_emp] at hmemC
      simp at hmemC
    exact (h1 n hn hnsq ha1 h4a hnot3 hnot5 hq8 hSR_eq hS_mod4 hR_mod4 hall_v2_one
      hqinfo hR1).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2_H4_R3
