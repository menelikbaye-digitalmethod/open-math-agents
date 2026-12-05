import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1
-- Proves unconditional structural and modular upgrades for every q ∈ T and composite-odd-part
-- chain 1 + s = m * q with p' ∣ ordCompl[2] m and ¬ (ordCompl[2] m).Prime:
-- (1) 128 ∣ 1 + q and q % 5 = 2 ∨ q % 5 = 3;
-- (2) 2 ∣ m and 3 * p' ≤ ordCompl[2] m (forcing 9 ≤ ordCompl[2] m and 18 ≤ m);
-- (3) s ≠ 3 (so ¬ 3 ∣ s), which with q % 3 = 1 forces m % 3 ≠ 1.
-- Splits cleanly at 3 ∣ m (forcing s % 3 = 2, H1) vs m % 3 = 2 (forcing s % 3 = 1, H2).

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1

open scoped Classical

private lemma two_pow_mod_five_of_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    2 ^ m % 5 = 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 3 := ⟨m / 4, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, pow_add]
    have : 2 ^ 4 = 16 := by decide
    rw [this]
    omega

private lemma dvd_128_and_mod_five {q : ℕ} (h32 : 32 ∣ 1 + q)
    (hmod4 : (1 + q).factorization 2 % 4 = 3)
    (hr5 : ordCompl[2] (1 + q) % 5 = 1 ∨ ordCompl[2] (1 + q) % 5 = 3) :
    128 ∣ 1 + q ∧ (q % 5 = 2 ∨ q % 5 = 3) := by
  have hne : 1 + q ≠ 0 := by omega
  have h2p : Nat.Prime 2 := Nat.prime_two
  have hv5 : 5 ≤ (1 + q).factorization 2 := by
    have h25 : 2 ^ 5 ∣ 1 + q := by simpa using h32
    exact (h2p.pow_dvd_iff_le_factorization hne).mp h25
  have hv7 : 7 ≤ (1 + q).factorization 2 := by omega
  have h128 : 128 ∣ 1 + q := by
    have h27 : 2 ^ 7 ∣ 1 + q := (h2p.pow_dvd_iff_le_factorization hne).mpr hv7
    simpa using h27
  have hdecomp : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hpow5 : 2 ^ (1 + q).factorization 2 % 5 = 3 :=
    two_pow_mod_five_of_mod_four_eq_three hmod4
  have hq5 : q % 5 = 2 ∨ q % 5 = 3 := by
    have hprod5 : (1 + q) % 5 = (2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q)) % 5 :=
      congrArg (· % 5) hdecomp.symm
    rw [Nat.mul_mod, hpow5] at hprod5
    rcases hr5 with h1 | h3
    · rw [h1] at hprod5
      left; omega
    · rw [h3] at hprod5
      right; omega
  exact ⟨h128, hq5⟩

private lemma composite_chain_structure {s p' q m : ℕ}
    (hs : s.Prime) (hp' : p'.Prime) (hq : q.Prime)
    (hs3 : 3 ≤ s) (hp'3 : 3 ≤ p') (hq3 : 3 ≤ q)
    (hqmod3 : q % 3 = 1)
    (hp'dvd : p' ∣ ordCompl[2] m) (hnotp : ¬ (ordCompl[2] m).Prime)
    (heq : 1 + s = m * q) :
    2 ∣ m ∧ 3 * p' ≤ ordCompl[2] m ∧ ((3 ∣ m ∧ s % 3 = 2) ∨ (m % 3 = 2 ∧ s % 3 = 1)) := by
  have hsodd : s % 2 = 1 := (hs.eq_two_or_odd).resolve_left (by omega)
  have hqodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  have hmne : m ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heq; omega
  have h2m : 2 ∣ m := by
    have hmod2 : (1 + s) % 2 = (m * q) % 2 := congrArg (· % 2) heq
    rw [Nat.mul_mod, hqodd] at hmod2
    omega
  have hord_ne : ordCompl[2] m ≠ 0 := by
    have hdecomp := Nat.ordProj_mul_ordCompl_eq_self m 2
    intro h0; rw [h0, mul_zero] at hdecomp; exact hmne hdecomp.symm
  have hord_odd : ¬ 2 ∣ ordCompl[2] m := Nat.not_dvd_ordCompl Nat.prime_two hmne
  obtain ⟨k, hk⟩ := hp'dvd
  have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; exact hord_ne hk
  have hk_ne1 : k ≠ 1 := by intro h1; rw [h1, mul_one] at hk; exact hnotp (hk ▸ hp')
  have hk_odd : k % 2 = 1 := by
    by_contra hev
    have h2k : 2 ∣ k := by omega
    exact hord_odd (hk ▸ dvd_mul_of_dvd_right h2k p')
  have hk3 : 3 ≤ k := by omega
  have h3p' : 3 * p' ≤ ordCompl[2] m := by
    rw [hk, mul_comm]
    exact Nat.mul_le_mul_left p' hk3
  have hord_le_m : ordCompl[2] m ≤ m := Nat.div_le_self m _
  have hm18 : 18 ≤ m := by
    have hord9 : 9 ≤ ordCompl[2] m := by omega
    have h2pos : 1 ≤ m.factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization hmne).mp h2m
    have hpow2 : 2 ≤ 2 ^ m.factorization 2 := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ m.factorization 2 := Nat.pow_le_pow_right (by decide) h2pos
    have hdecomp := Nat.ordProj_mul_ordCompl_eq_self m 2
    have hge : 2 * 9 ≤ 2 ^ m.factorization 2 * ordCompl[2] m := Nat.mul_le_mul hpow2 hord9
    omega
  have hs_ne3 : s ≠ 3 := by
    intro h3
    have hge : 18 * 3 ≤ m * q := Nat.mul_le_mul hm18 hq3
    omega
  have hs_not3 : s % 3 ≠ 0 := by
    intro h0
    rcases hs.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
    · omega
    · exact hs_ne3 h3.symm
  have hmod3 : (1 + s) % 3 = (m * q) % 3 := congrArg (· % 3) heq
  rw [Nat.mul_mod, hqmod3] at hmod3
  refine ⟨h2m, h3p', ?_⟩
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm3 with h0 | h1 | h2
  · left
    rw [h0] at hmod3
    exact ⟨Nat.dvd_of_mod_eq_zero h0, by omega⟩
  · exfalso
    rw [h1] at hmod3
    omega
  · right
    rw [h2] at hmod3
    exact ⟨h2, by omega⟩

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧ (q % 5 = 2 ∨ q % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
        p' ≠ q ∧ L < m ∧ 2 ∣ m ∧ 3 ∣ m ∧ s % 3 = 2 ∧
        p' ∣ ordCompl[2] m ∧ 3 * p' ≤ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
        1 + s = m * q)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧ (q % 5 = 2 ∨ q % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
        p' ≠ q ∧ L < m ∧ 2 ∣ m ∧ m % 3 = 2 ∧ s % 3 = 1 ∧
        p' ∣ ordCompl[2] m ∧ 3 * p' ≤ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
        1 + s = m * q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 c hc hcfac
  obtain ⟨L1, K1, hH1⟩ := h1 c hc hcfac
  obtain ⟨L2, K2, hH2⟩ := h2 c hc hcfac
  refine ⟨max L1 L2, K1 + K2, ?_⟩
  intro a S
  dsimp only
  intro ha5 hS4 hSsub hSprime hbal
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let T := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
  let T' := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧ (q % 5 = 2 ∨ q % 5 = 3))
  let A_zero := T'.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
    p' ≠ q ∧ L1 < m ∧ 2 ∣ m ∧ 3 ∣ m ∧ s % 3 = 2 ∧
    p' ∣ ordCompl[2] m ∧ 3 * p' ≤ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
    1 + s = m * q)
  let A_two := T'.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
    p' ≠ q ∧ L2 < m ∧ 2 ∣ m ∧ m % 3 = 2 ∧ s % 3 = 1 ∧
    p' ∣ ordCompl[2] m ∧ 3 * p' ≤ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
    1 + s = m * q)
  have h0_le : A_zero.card ≤ K1 := hH1 a S ha5 hS4 hSsub hSprime hbal
  have h2_le : A_two.card ≤ K2 := hH2 a S ha5 hS4 hSsub hSprime hbal
  have hsub : T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
      p' ≠ q ∧ max L1 L2 < m ∧ p' ∣ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
      1 + s = m * q) ⊆ A_zero ∪ A_two := by
    intro q hq
    obtain ⟨hqT, s, hsS, p', hp'S, m, hp'q, hLlt, hp'dvd, hnotp, heq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hrS, h32, hmod4, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hqT
    obtain ⟨h128, hq5⟩ := dvd_128_and_mod_five h32 hmod4 hr5
    have hqT' : q ∈ T' :=
      Finset.mem_filter.mpr ⟨hqS, hrS, h128, hmod4, hr3, hq3, hr5, hq5⟩
    have hs3 : 3 ≤ s := (Finset.mem_Icc.mp (hSsub hsS)).1
    have hp'3 : 3 ≤ p' := (Finset.mem_Icc.mp (hSsub hp'S)).1
    have hq3le : 3 ≤ q := (Finset.mem_Icc.mp (hSsub hqS)).1
    obtain ⟨h2m, h3p', hmod⟩ :=
      composite_chain_structure (hSprime s hsS).1 (hSprime p' hp'S).1 (hSprime q hqS).1
        hs3 hp'3 hq3le hq3 hp'dvd hnotp heq
    rcases hmod with ⟨h3m, hs2⟩ | ⟨hm2, hs1⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hqT', s, hsS, p', hp'S, m, hp'q, lt_of_le_of_lt (le_max_left L1 L2) hLlt,
          h2m, h3m, hs2, hp'dvd, h3p', hnotp, heq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hqT', s, hsS, p', hp'S, m, hp'q, lt_of_le_of_lt (le_max_right L1 L2) hLlt,
          h2m, hm2, hs1, hp'dvd, h3p', hnotp, heq⟩)
  calc (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
        p' ≠ q ∧ max L1 L2 < m ∧ p' ∣ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
        1 + s = m * q)).card
      ≤ (A_zero ∪ A_two).card := Finset.card_le_card hsub
    _ ≤ A_zero.card + A_two.card := Finset.card_union_le A_zero A_two
    _ ≤ K1 + K2 := Nat.add_le_add h0_le h2_le

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1
