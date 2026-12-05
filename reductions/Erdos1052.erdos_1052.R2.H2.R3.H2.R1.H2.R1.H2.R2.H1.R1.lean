import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H1.R1
-- Uses: #273833
-- Proves unconditional modular upgrades for every q ∈ T and chain 1 + s = 2^j * p' * q:
-- (1) 32 ∣ 1 + q and v₂(1 + q) % 4 = 3 force v₂(1 + q) ≥ 7, hence 128 ∣ 1 + q;
-- (2) 2^v₂(1 + q) ≡ 3 (mod 5) and r % 5 ∈ {1, 3} force q % 5 = 2 ∨ q % 5 = 3;
-- (3) s, p', q ≥ 3 odd primes force 1 ≤ j and s ≠ 3 (so ¬ 3 ∣ s), locking p' mod 3 to the parity of j:
--     Odd j → p' % 3 ≠ 2, and Even j → 2 ≤ j ∧ p' % 3 ≠ 1.
-- Splits the counted set by the parity of j into H1 (Odd j) and H2 (Even j), combining via (max L1 L2, K1 + K2).

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H1_R1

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

private lemma two_pow_mod_three_odd {j : ℕ} (hj : Odd j) : 2 ^ j % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hj
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma two_pow_mod_three_even {j : ℕ} (hj : Even j) : 2 ^ j % 3 = 1 := by
  obtain ⟨k, rfl⟩ := hj
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show (k + 1) + (k + 1) = (k + k) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma chain_parity_lock {s p' q j : ℕ}
    (hs : s.Prime) (hp' : p'.Prime) (hq : q.Prime)
    (hs3 : 3 ≤ s) (hp'3 : 3 ≤ p') (hq3 : 3 ≤ q)
    (hqmod3 : q % 3 = 1) (heq : 1 + s = 2 ^ j * p' * q) :
    1 ≤ j ∧ (Odd j → p' % 3 ≠ 2) ∧ (Even j → 2 ≤ j ∧ p' % 3 ≠ 1) := by
  have hsodd : s % 2 = 1 := (hs.eq_two_or_odd).resolve_left (by omega)
  have hp'odd : p' % 2 = 1 := (hp'.eq_two_or_odd).resolve_left (by omega)
  have hqodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hjeq : j = 0 := by omega
    rw [hjeq, pow_zero, one_mul] at heq
    have hmod2 : (1 + s) % 2 = (p' * q) % 2 := congrArg (· % 2) heq
    rw [Nat.mul_mod, hp'odd, hqodd] at hmod2
    omega
  have hs_ne3 : s ≠ 3 := by
    intro h3
    have h2j : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    have hge : 18 ≤ 2 ^ j * p' * q := Nat.mul_le_mul (Nat.mul_le_mul h2j hp'3) hq3
    omega
  have hs_not3 : s % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ s := Nat.dvd_of_mod_eq_zero h0
    rcases hs.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3
    · omega
    · exact hs_ne3 h3.symm
  refine ⟨hj1, ?_, ?_⟩
  · intro hodd hp'2
    have hpow := two_pow_mod_three_odd hodd
    have hmod3 : (1 + s) % 3 = (2 ^ j * p' * q) % 3 := congrArg (· % 3) heq
    rw [Nat.mul_mod, Nat.mul_mod (2 ^ j) p', hpow, hp'2, hqmod3] at hmod3
    omega
  · intro heven
    obtain ⟨k, hk⟩ := heven
    have hj2 : 2 ≤ j := by omega
    refine ⟨hj2, ?_⟩
    intro hp'1
    have hpow := two_pow_mod_three_even ⟨k, hk⟩
    have hmod3 : (1 + s) % 3 = (2 ^ j * p' * q) % 3 := congrArg (· % 3) heq
    rw [Nat.mul_mod, Nat.mul_mod (2 ^ j) p', hpow, hp'1, hqmod3] at hmod3
    omega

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
      (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
        Odd j ∧ p' % 3 ≠ 2 ∧ p' ≠ q ∧ L < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q)).card ≤ K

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
      (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
        Even j ∧ 2 ≤ j ∧ p' % 3 ≠ 1 ∧ p' ≠ q ∧ L < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2.H1 := by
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
  let A_odd := T'.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
    Odd j ∧ p' % 3 ≠ 2 ∧ p' ≠ q ∧ L1 < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q)
  let A_even := T'.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
    Even j ∧ 2 ≤ j ∧ p' % 3 ≠ 1 ∧ p' ≠ q ∧ L2 < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q)
  have hodd_le : A_odd.card ≤ K1 := hH1 a S ha5 hS4 hSsub hSprime hbal
  have heven_le : A_even.card ≤ K2 := hH2 a S ha5 hS4 hSsub hSprime hbal
  have hsub : T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
      p' ≠ q ∧ max L1 L2 < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q) ⊆ A_odd ∪ A_even := by
    intro q hq
    obtain ⟨hqT, s, hsS, p', hp'S, j, hp'q, hLlt, heq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hrS, h32, hmod4, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hqT
    obtain ⟨h128, hq5⟩ := dvd_128_and_mod_five h32 hmod4 hr5
    have hqT' : q ∈ T' :=
      Finset.mem_filter.mpr ⟨hqS, hrS, h128, hmod4, hr3, hq3, hr5, hq5⟩
    have hs3 : 3 ≤ s := (Finset.mem_Icc.mp (hSsub hsS)).1
    have hp'3 : 3 ≤ p' := (Finset.mem_Icc.mp (hSsub hp'S)).1
    have hq3le : 3 ≤ q := (Finset.mem_Icc.mp (hSsub hqS)).1
    obtain ⟨_, hoddLock, hevenLock⟩ :=
      chain_parity_lock (hSprime s hsS).1 (hSprime p' hp'S).1 (hSprime q hqS).1
        hs3 hp'3 hq3le hq3 heq
    rcases Nat.even_or_odd j with heven | hodd
    · obtain ⟨hj2, hp'ne1⟩ := hevenLock heven
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hqT', s, hsS, p', hp'S, j, heven, hj2, hp'ne1, hp'q,
          lt_of_le_of_lt (le_max_right L1 L2) hLlt, heq⟩)
    · have hp'ne2 := hoddLock hodd
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hqT', s, hsS, p', hp'S, j, hodd, hp'ne2, hp'q,
          lt_of_le_of_lt (le_max_left L1 L2) hLlt, heq⟩)
  calc (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
        p' ≠ q ∧ max L1 L2 < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q)).card
      ≤ (A_odd ∪ A_even).card := Finset.card_le_card hsub
    _ ≤ A_odd.card + A_even.card := Finset.card_union_le A_odd A_even
    _ ≤ K1 + K2 := Nat.add_le_add hodd_le heven_le

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H1_R1
