import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1

/-!
# Small Repeated-Prime Extraction and Seed Two-Part Ceiling for R3.H1.R1.H3

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1.H3` using two verified
structural theorems:
1. `least_repeated_odd_prime_spec`: extracts the minimum repeated odd prime `p₀ ∈ S`
   (`p₀.Prime`, `3 ≤ p₀`, `p₀ ≤ M`, `∀ r ∈ S, p₀ ≤ r`) from any bounded witness `w ∈ S`.
2. `seed_coupled_two_part_bound`: derives `2 ^ (a.factorization 2 + 1) + 1 ≤ z` from
   Euler-Lagrange totient divisibility `2 * d ∣ z - 1` and odd quotient `Odd (a / d)`.

This splits `R3.H1.R1.H3` cleanly into two hypotheses:
- `H1`: Kobayashi-Wall small repeated-prime witness extraction `∃ w ∈ S, w ≤ M`.
- `H2`: Combined cardinality and uniform `padicValNat 2 n ≤ A₁` bound conditioned on
  the minimal repeated prime `p₀ ≤ M` and Fermat seed ceiling `2 ^ (v_2(a) + 1) + 1 ≤ z`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R3

open scoped BigOperators

/-- From a bounded witness `w ∈ S`, extract the minimum repeated odd prime `p₀ ∈ S`
together with `p₀.Prime`, `3 ≤ p₀`, `p₀ ≤ M`, and minimality `∀ r ∈ S, p₀ ≤ r`. -/
theorem least_repeated_odd_prime_spec {n M : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSne : S.Nonempty)
    (hw : ∃ w ∈ S, w ≤ M) :
    ∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r := by
  obtain ⟨w, hwS, hwM⟩ := hw
  refine ⟨S.min' hSne, Finset.min'_mem S hSne, ?_, ?_, ?_, fun r hr => Finset.min'_le S r hr⟩
  · exact ((hS _).1 (Finset.min'_mem S hSne)).1
  · have hprop := (hS _).1 (Finset.min'_mem S hSne)
    have h2 : 2 ≤ S.min' hSne := hprop.1.two_le
    omega
  · exact (Finset.min'_le S w hwS).trans hwM

/-- From a seed divisor `z` with `d = orderOf (2 : ZMod z) / 2`, `0 < d`, `Even (orderOf (2 : ZMod z))`,
`d ∣ a`, and `Odd (a / d)`, derive `2 ^ (a.factorization 2 + 1) + 1 ≤ z`. -/
theorem seed_coupled_two_part_bound {a z : ℕ} (ha : 1 ≤ a) (hz : z.Prime) (hz2 : z ≠ 2)
    (hdpos : 0 < orderOf (2 : ZMod z) / 2) (hdeven : Even (orderOf (2 : ZMod z)))
    (hddvd : orderOf (2 : ZMod z) / 2 ∣ a) (hdodd : Odd (a / (orderOf (2 : ZMod z) / 2))) :
    2 ^ (a.factorization 2 + 1) + 1 ≤ z := by
  set d := orderOf (2 : ZMod z) / 2
  have h2d_eq : 2 * d = orderOf (2 : ZMod z) := by
    obtain ⟨m, hm⟩ := hdeven
    dsimp [d]
    omega
  have : Fact z.Prime := ⟨hz⟩
  have h2ne : (2 : ZMod z) ≠ 0 := by
    intro h0
    have hdvd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hz.two_le
    omega
  have hord_dvd : orderOf (2 : ZMod z) ∣ z - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have h2d_dvd : 2 * d ∣ z - 1 := h2d_eq ▸ hord_dvd
  have h2le := hz.two_le
  have hz_sub_pos : 0 < z - 1 := by omega
  have h2d_le : 2 * d + 1 ≤ z := by
    have := Nat.le_of_dvd hz_sub_pos h2d_dvd
    omega
  have ha_eq : d * (a / d) = a := Nat.mul_div_cancel' hddvd
  have hq_ne : a / d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha_eq
    omega
  have hnot_dvd2 : ¬ 2 ∣ a / d := by
    intro h
    obtain ⟨m, hm⟩ := hdodd
    obtain ⟨k, hk⟩ := h
    omega
  have hq_v2 : (a / d).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot_dvd2
  have hv2_eq : a.factorization 2 = d.factorization 2 := by
    have hmul := Nat.factorization_mul hdpos.ne' hq_ne
    have hm := Finsupp.ext_iff.mp hmul 2
    simp only [Finsupp.coe_add, Pi.add_apply, hq_v2, add_zero, ha_eq] at hm
    exact hm
  have hpow_le : 2 ^ d.factorization 2 ≤ d :=
    Nat.le_of_dvd hdpos (Nat.ordProj_dvd d 2)
  rw [hv2_eq, pow_succ']
  have := Nat.mul_le_mul_left 2 hpow_le
  omega

/-- Kobayashi-Wall small repeated-prime witness extraction. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ S : Finset ℕ, S.Nonempty → S.card ≤ K →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ∃ w ∈ S, w ≤ M

/-- Combined repeated-prime cardinality and `padicValNat 2 n ≤ A₁` bound given the minimal
repeated odd prime `p₀ ≤ M` and the Fermat seed 2-part ceiling `2 ^ (v_2(a) + 1) + 1 ≤ z`. -/
def H2 : Prop :=
  ∃ K : ℕ,
    (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
        ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
      (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
        2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z) →
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
      2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
      (∀ q ∈ S, q ^ n.factorization q ∣
        (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
      S.card ≤ K) ∧
    (∀ M : ℕ, ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
        2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z) →
      (∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r) →
      S.card ≤ K →
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
      2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
      (∀ q ∈ S, q ^ n.factorization q ∣
        (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
      padicValNat 2 n ≤ A₁)

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨K, hcard, hbound⟩ := h2
  obtain ⟨M, hM⟩ := h1 K
  obtain ⟨A₁, hA⟩ := hbound M
  refine ⟨A₁, fun n hn hnsq S hS hnot hseed ha1 hcnt hodd hcross => ?_⟩
  obtain ⟨z, hzS, hzdvd, hdpos, hdeven, hddvd, hdodd⟩ := hseed
  have hzprop := (hS z).1 hzS
  have hceil : 2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z :=
    seed_coupled_two_part_bound ha1 hzprop.1 hzprop.2.1 hdpos hdeven hddvd hdodd
  have hseed' : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z := ⟨z, hzS, hzdvd, hceil⟩
  have hSne : S.Nonempty := ⟨z, hzS⟩
  have hScard : S.card ≤ K := hcard n hn hnsq S hS hnot hseed' ha1 hcnt hodd hcross
  have hw : ∃ w ∈ S, w ≤ M := hM S hSne hScard hnot
  have hp0 := least_repeated_odd_prime_spec hS hSne hw
  exact hA n hn hnsq S hS hseed' hp0 hScard ha1 hcnt hodd hcross

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R3
