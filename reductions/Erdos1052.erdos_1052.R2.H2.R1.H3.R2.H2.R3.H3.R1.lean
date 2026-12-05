import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3

/-!
# Odd-part orbits in the unitary-divisor balance

The largest starting prime of an orbit that stays in the set has no predecessor
in the odd-part map. Above the core cutoff, its source is the seed factor or a
proper prime factor of an odd part. Below the cutoff, strict descent gives the bound.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R3.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R3.H3
-- Credit: @proxical
-- uses note #266633

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3_H3_R1

open scoped BigOperators

private lemma oddPartStep_lt {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ordCompl[2] (1 + p) < p := by
  have heven : 2 ∣ 1 + p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have htwo : 2 ≤ ordProj[2] (1 + p) :=
    Nat.le_of_dvd (Nat.ordProj_pos _ _)
      (Nat.dvd_ordProj_of_dvd (by omega) Nat.prime_two heven)
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hbound := Nat.mul_le_mul_right (ordCompl[2] (1 + p)) htwo
  omega

private lemma escape_by_value (S : Finset ℕ) (f : ℕ → ℕ)
    (hstep : ∀ q ∈ S, f q < q) (p : ℕ) :
    ∃ n ≤ p, f^[n] p ∉ S := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p ∈ S
    · have hpstep := hstep p hp
      obtain ⟨n, hn, hout⟩ := ih (f p) hpstep
      exact ⟨n + 1, by omega, by simpa only [Function.iterate_succ_apply] using hout⟩
    · exact ⟨0, Nat.zero_le _, by simpa only [Function.iterate_zero_apply] using hp⟩

private lemma escape_of_roots (S : Finset ℕ) (f : ℕ → ℕ) (L : ℕ)
    (hstep : ∀ q ∈ S, f q < q)
    (hroot : ∀ p ∈ S, (∀ y ∈ S, f y ≠ p) → ∃ n ≤ L, f^[n] p ∉ S) :
    ∀ p ∈ S, ∃ n ≤ L, f^[n] p ∉ S := by
  classical
  intro p hp
  by_contra! hbad
  let B := S.filter fun q => ∀ n ≤ L, f^[n] q ∈ S
  have hB : B.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hbad⟩⟩
  let q := B.max' hB
  obtain ⟨hq, hqbad⟩ : q ∈ S ∧ ∀ n ≤ L, f^[n] q ∈ S :=
    Finset.mem_filter.mp (Finset.max'_mem B hB)
  have hqroot : ∀ y ∈ S, f y ≠ q := by
    intro y hy hyq
    have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hy, by
      intro n hn
      cases n with
      | zero => simpa only [Function.iterate_zero_apply] using hy
      | succ n =>
        rw [Function.iterate_succ_apply, hyq]
        exact hqbad n (by omega)⟩
    have hyLe : y ≤ q := Finset.le_max' B y hyB
    have hlt := hstep y hy
    omega
  obtain ⟨n, hn, hnot⟩ := hroot q hq hqroot
  exact hnot (hqbad n hn)

-- The chain starts at a prime supplied by the seed factor.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧ 91 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let MF := S.filter (fun t => ordCompl[2] (1 + t) = 1)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      MF.card * (MF.card + 3) ≤ 2 * (a + 1) →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      ∀ p ∈ S, c + 1 < p → (∀ y ∈ S, ordCompl[2] (1 + y) ≠ p) →
      p ∣ 2 ^ a + 1 → ∃ n ≤ L, (fun q : ℕ => ordCompl[2] (1 + q))^[n] p ∉ S

-- The chain starts at a proper prime factor of an odd part.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧ 91 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let MF := S.filter (fun t => ordCompl[2] (1 + t) = 1)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      MF.card * (MF.card + 3) ≤ 2 * (a + 1) →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      ∀ p ∈ S, c + 1 < p → (∀ y ∈ S, ordCompl[2] (1 + y) ≠ p) →
      (∃ y ∈ S, p ∣ ordCompl[2] (1 + y) ∧ p < ordCompl[2] (1 + y)) →
      ∃ n ≤ L, (fun q : ℕ => ordCompl[2] (1 + q))^[n] p ∉ S

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3.H3 := by
  intro hseed hproper c hc hpow hcard h91
  obtain ⟨Lseed, hseed⟩ := hseed c hc hpow hcard h91
  obtain ⟨Lproper, hproper⟩ := hproper c hc hpow hcard h91
  refine ⟨max (c + 1) (max Lseed Lproper), ?_⟩
  intro a S b u MF ha hS4 hsub hS hbalance htri hsrc
  let f : ℕ → ℕ := fun q => ordCompl[2] (1 + q)
  have hstep : ∀ q ∈ S, f q < q := fun q hq =>
    oddPartStep_lt (hS q hq).1 (Finset.mem_Icc.mp (hsub hq)).1
  refine escape_of_roots S f _ hstep ?_
  intro p hp hroot
  by_cases hsmall : p ≤ c + 1
  · obtain ⟨n, hn, hnot⟩ := escape_by_value S f hstep p
    exact ⟨n, (hn.trans hsmall).trans (le_max_left _ _), hnot⟩
  · have hlarge := Nat.lt_of_not_ge hsmall
    rcases hsrc p hp hlarge with hdiv | ⟨y, hy, hdiv⟩
    · obtain ⟨n, hn, hnot⟩ :=
        hseed a S ha hS4 hsub hS hbalance htri hsrc p hp hlarge hroot hdiv
      exact ⟨n, hn.trans ((le_max_left _ _).trans (le_max_right _ _)), hnot⟩
    · have hpodd := (hS p hp).1.odd_iff.mpr (Finset.mem_Icc.mp (hsub hp)).1
      have hd : p ∣ f y := Nat.dvd_ordCompl_of_dvd_not_dvd hdiv hpodd.not_two_dvd_nat
      have hfpos : 0 < f y := Nat.ordCompl_pos 2 (by omega)
      have hlt : p < f y := lt_of_le_of_ne (Nat.le_of_dvd hfpos hd) (hroot y hy).symm
      obtain ⟨n, hn, hnot⟩ :=
        hproper a S ha hS4 hsub hS hbalance htri hsrc p hp hlarge hroot ⟨y, hy, hd, hlt⟩
      exact ⟨n, hn.trans ((le_max_right _ _).trans (le_max_right _ _)), hnot⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3_H3_R1
