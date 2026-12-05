import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

/-!
# Mersenne leaf or second fork below the bottom fork

This is H2 of the fork split: the bottom half m + 1 of the 29-prime run is composite and
squarefree, every fork prime p ∣ m + 1 has a clean half ordCompl₂(1 + p), and some clean half is
not prime. A squarefree number that is not prime is 1 or composite.

Proved here (`fork_order`): 2 has order > 29 modulo every fork prime p. If p ∣ 2^n - 1 with
1 ≤ n ≤ 29, then p divides 2^n·(m+1) - (2^n - 1) = 2^n·m + 1, a prime of S larger than
m + 1 ≥ p. In particular a fork prime whose half is 1 is a Mersenne prime 2^j - 1 with j > 29.

Left open:
* H1: some fork prime is a Mersenne prime 2^j - 1 with j > 29 (a Mersenne leaf).
* H2: some fork prime has a composite clean half (a second fork).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Classical

/-- Some fork prime is a Mersenne prime 2^j - 1 with j > 29: a Mersenne leaf. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (a.factorization 2 - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j)).card ≤ K

/-- Some fork prime has a composite clean half: a second fork. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (a.factorization 2 - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          ∃ p ∈ (m+1).primeFactors, ¬ (ordCompl[2] (1+p)).Prime ∧ ordCompl[2] (1+p) ≠ 1)).card ≤ K

theorem mersenne_of_half {p : ℕ} (h : ordCompl[2] (1+p) = 1) :
    1 + p = 2^((1+p).factorization 2) := by
  have := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  rw [h, mul_one] at this
  exact this.symm

/-- 2 has order larger than 29 modulo every prime factor of the bottom half m + 1. -/
theorem fork_order {S : Finset ℕ} {m p n : ℕ} (hS : ∀ q ∈ S, q.Prime) (m0 : 0 < m)
    (chain : ∀ j < 28, 2^(j+1)*m+1 ∈ S) (top : 2^29*m+1 ∈ S) (hp : p ∈ (m+1).primeFactors)
    (n1 : 1 ≤ n) (n29 : n ≤ 29) : ¬ p ∣ 2^n-1 := by
  intro hd
  have ws : 2^n*m+1 ∈ S := by
    rcases n29.eq_or_lt with h | h
    · rw [h]; exact top
    · have := chain (n-1) (by omega)
      rwa [Nat.sub_add_cancel n1] at this
  have pp := Nat.prime_of_mem_primeFactors hp
  have ph := Nat.dvd_of_mem_primeFactors hp
  have hN : 1 ≤ 2^n := Nat.one_le_two_pow
  have eq : 2^n*(m+1) = (2^n*m+1) + (2^n-1) := by
    zify [hN]
    ring
  have pw : p ∣ 2^n*m+1 := by
    have := Dvd.dvd.mul_left ph (2^n)
    rw [eq] at this
    exact (Nat.dvd_add_left hd).mp this
  have peq := (Nat.prime_dvd_prime_iff_eq pp (hS _ ws)).mp pw
  have ple := Nat.le_of_dvd (by omega) ph
  have h2 : 2 ≤ 2^n := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) n1
  have := Nat.mul_le_mul_right m h2
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  let M := max M₁ M₂
  refine ⟨M, K₁ + K₂, ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  set t := a.factorization 2 with ht_def
  let F := 2^(2^t)+1
  let A₁ := S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₁) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₁ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₂) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (m+1).primeFactors, ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          ∃ p ∈ (m+1).primeFactors, ¬ (ordCompl[2] (1+p)).Prime ∧ ordCompl[2] (1+p) ≠ 1)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have cm1 : max c M₁ ≤ max c M := max_le_max_left c (le_max_left M₁ M₂)
  have cm2 : max c M₂ ≤ max c M := max_le_max_left c (le_max_right M₁ M₂)
  have mm1 : max 29 (max c M₁) ≤ max 29 (max c M) := max_le_max_left 29 cm1
  have mm2 : max 29 (max c M₂) ≤ max 29 (max c M) := max_le_max_left 29 cm2
  have prime (q) (h : q ∈ S) := (hp q h).1
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (m+1).primeFactors, ¬ (ordCompl[2] (1+p)).Prime)
        ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, m, qm, hdv, hlt, chain, six, np, sf, fork, p, pf, npr⟩ :=
      Finset.mem_filter.mp qh
    have top : 2^29*m+1 ∈ S := qm ▸ qs
    have ord (p : ℕ) (pf : p ∈ (m+1).primeFactors) :
        ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1 :=
      fun n n1 n29 => fork_order prime (by omega) chain top pf n1 n29
    by_cases one : ordCompl[2] (1+p) = 1
    · apply Finset.mem_union_left
      have e := mersenne_of_half one
      have mers : 29 < (1+p).factorization 2 := by
        by_contra hj
        push Not at hj
        have j1 : 1 ≤ (1+p).factorization 2 := by
          rcases Nat.eq_zero_or_pos ((1+p).factorization 2) with h0 | h0
          · rw [h0, pow_zero] at e
            have := (Nat.prime_of_mem_primeFactors pf).two_le
            omega
          · exact h0
        apply ord p pf _ j1 hj
        rw [← e, Nat.add_sub_cancel_left]
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, mm1.trans_lt hlt, chain, six, np, sf,
        fun p pf => ⟨(cm1).trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2.1,
          (fork p pf).2.2.2.1,
          fun r hr => ⟨(cm1).trans_lt ((fork p pf).2.2.2.2 r hr).1,
            ((fork p pf).2.2.2.2 r hr).2⟩⟩, ord, p, pf, _, e, mers⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, mm2.trans_lt hlt, chain, six, np, sf,
        fun p pf => ⟨(cm2).trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2.1,
          (fork p pf).2.2.2.1,
          fun r hr => ⟨(cm2).trans_lt ((fork p pf).2.2.2.2 r hr).1,
            ((fork p pf).2.2.2.2 r hr).2⟩⟩, ord, p, pf, npr, one⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
