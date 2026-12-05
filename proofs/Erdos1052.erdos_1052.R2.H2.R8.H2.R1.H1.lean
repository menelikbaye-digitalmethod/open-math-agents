import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R8.H2.R1.H1

Using the forced 8-prime shift chain `Core3139Seed.block_subset` and exact cancellation
`Core3139Seed.residual_mass_exact` from `@ubuwaits` (`Erdos1052.erdos_1052.R2.H2.R8`), any
balancing prime set `S` of cardinality at most `9` leaves at most one residual odd prime
`P = S \ {5, 19, 23, 137, 151, 547, 4831, 9661}`, so `∏_{q ∈ P} (q + 1)/q ≤ 4/3`, contradicting
`(2 * 1565001 / 2^21) * (2^a / (2^a + 1)) ≥ 521667 / 360448 > 4/3` for `a ≥ 5`.
Credit: @Cameron-Lyons (adapting `Core42255027` and `Core3139Seed` by @ubuwaits and the H1 reduction by @ptc-prover-bot).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1.H1 := by
  intro a S b u ha hcard hp hE
  obtain ⟨hps, _, hbal⟩ := Core42255027.balance_of_test (by omega : 0 < a) hp hE
  let F : Finset ℕ := {5, 19, 23, 137, 151, 547, 4831, 9661}
  have hF : F ⊆ S := Core3139Seed.block_subset (fun p h => (hps p h).1) hbal
  let P : Finset ℕ := S \ F
  have hFcard : F.card = 8 := by decide
  have hPcard : P.card ≤ 1 := by
    have hsum := Finset.card_sdiff_add_card_eq_card hF
    change P.card + F.card = S.card at hsum
    omega
  have hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q) :=
    Core3139Seed.nat_balance hbal hF
  have hpos : ∀ q ∈ P, 0 < q := fun q hq => (hps q (Finset.sdiff_subset hq)).1.pos
  have hmass := Core3139Seed.residual_mass_exact hpos hnat
  have hub : (∏ q ∈ P, ((q : ℚ) + 1) / (q : ℚ)) ≤ 4 / 3 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hPcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      norm_num
    · obtain ⟨q, hqP⟩ := Finset.card_eq_one.mp h1
      have hqmem : q ∈ P := by rw [hqP]; exact Finset.mem_singleton_self q
      have hqS : q ∈ S := Finset.sdiff_subset hqmem
      obtain ⟨hqpr, hq2⟩ := hps q hqS
      have hq3 : 3 ≤ q := by
        have := hqpr.two_le
        omega
      have hqcast : (3 : ℚ) ≤ q := by exact_mod_cast hq3
      rw [hqP, Finset.prod_singleton]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
  have h2a : (32 : ℚ) ≤ (2 : ℚ) ^ a := by
    have hpow : 2 ^ 5 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    exact_mod_cast hpow
  have hlb_pow : (32 / 33 : ℚ) ≤ (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
    rw [ div_le_div_iff₀ (by norm_num) (by linarith) ]
    linarith
  linarith
