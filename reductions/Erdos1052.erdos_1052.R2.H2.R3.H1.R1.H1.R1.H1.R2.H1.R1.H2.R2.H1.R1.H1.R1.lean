import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1

/-!
# The Mersenne bottom, made explicit

This is H1 of the parent: the run reaches its bottom 2o + 1 and the odd part of o + 1 is 1, so
o + 1 = 2^j and the bottom 2o + 1 = 2^(j+1) - 1 is a Mersenne prime of S.

Proved here: j + 1 is prime (`Nat.prime_of_pow_sub_one_prime`), and 1260 ∣ j. The primes
3, 5, 11, 13, 19, 29 all divide o = 2^j - 1, and 2 has order 2, 4, 10, 12, 18, 28 modulo
them, so j is a multiple of lcm(2, 4, 10, 12, 18, 28) = 1260. In particular the bottom is a
Mersenne prime with exponent at least 1261.

Split by how the run length s compares with the Mersenne exponent:
H1: s ≤ j. H2: j < s.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1

open scoped BigOperators Classical

/-- Explicit Mersenne bottom, run no longer than the exponent: s ≤ j. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) = 1 ∧
          ∃ j : ℕ, o+1 = 2^j ∧ (j+1).Prime ∧ 1260 ∣ j ∧ s ≤ j)).card ≤ K

/-- Explicit Mersenne bottom, run longer than the exponent: j < s. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) = 1 ∧
          ∃ j : ℕ, o+1 = 2^j ∧ (j+1).Prime ∧ 1260 ∣ j ∧ j < s)).card ≤ K

theorem ord_mod (o j l L : ℕ) (hl : 1 < l) (hL : 0 < L) (ho : o + 1 = 2^j) (hd : l ∣ o)
    (hpow : 2^L % l = 1) (hchk : ∀ r, r < L → 2^r % l = 1 → r = 0) : j % L = 0 := by
  have e1 : 2^j % l = 1 := by
    rw [← ho, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hl]
  have e2 : 2^j % l = 2^(j % L) % l := by
    conv_lhs => rw [← Nat.div_add_mod j L, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hpow, one_pow, Nat.mod_eq_of_lt hl, one_mul, Nat.mod_mod]
  exact hchk _ (Nat.mod_lt _ hL) (e2 ▸ e1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1.H1 := by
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
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₁) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) = 1 ∧
          ∃ j : ℕ, o+1 = 2^j ∧ (j+1).Prime ∧ 1260 ∣ j ∧ s ≤ j)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) = 1 ∧
          ∃ j : ℕ, o+1 = 2^j ∧ (j+1).Prime ∧ 1260 ∣ j ∧ j < s)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have l1 : M₁ ≤ M := le_max_left ..
  have l2 : M₂ ≤ M := le_max_right ..
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) = 1) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, oodd, qo, hs, mlt, six, run, w1⟩ := Finset.mem_filter.mp qh
    have hj : o + 1 = 2^((o+1).factorization 2) := by
      have := Nat.ordProj_mul_ordCompl_eq_self (o+1) 2
      rw [w1, mul_one] at this
      exact this.symm
    set j := (o+1).factorization 2 with hjdef
    have o1 : 1 ≤ o := oodd.pos
    have j0 : j ≠ 0 := by
      intro h
      rw [h, pow_zero] at hj
      omega
    have bs := run 1 le_rfl (by omega)
    have beq : 2^1*o+1 = 2^(j+1) - 1 := by
      rw [pow_succ]
      omega
    have bp : (2^(j+1) - 1).Prime := beq ▸ (hp _ bs).1
    have jp : (j+1).Prime := (Nat.prime_of_pow_sub_one_prime (by omega) bp).2
    have d3 := ord_mod o j 3 2 (by norm_num) (by norm_num) hj (six 3 (by simp)) (by norm_num) (by decide)
    have d5 := ord_mod o j 5 4 (by norm_num) (by norm_num) hj (six 5 (by simp)) (by norm_num) (by decide)
    have d11 := ord_mod o j 11 10 (by norm_num) (by norm_num) hj (six 11 (by simp)) (by norm_num) (by decide)
    have d13 := ord_mod o j 13 12 (by norm_num) (by norm_num) hj (six 13 (by simp)) (by norm_num) (by decide)
    have d19 := ord_mod o j 19 18 (by norm_num) (by norm_num) hj (six 19 (by simp)) (by norm_num) (by decide)
    have d29 := ord_mod o j 29 28 (by norm_num) (by norm_num) hj (six 29 (by simp)) (by norm_num) (by decide)
    have a4 : 4 ∣ j := Nat.dvd_of_mod_eq_zero d5
    have a9 : 9 ∣ j := dvd_trans (by norm_num : 9 ∣ 18) (Nat.dvd_of_mod_eq_zero d19)
    have a5 : 5 ∣ j := dvd_trans (by norm_num : 5 ∣ 10) (Nat.dvd_of_mod_eq_zero d11)
    have a7 : 7 ∣ j := dvd_trans (by norm_num : 7 ∣ 28) (Nat.dvd_of_mod_eq_zero d29)
    have b1 : 4*9 ∣ j := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a4 a9
    have b2 : 4*9*5 ∣ j := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) b1 a5
    have b3 : 4*9*5*7 ∣ j := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) b2 a7
    have dj : 1260 ∣ j := by simpa using b3
    have mm (Mi : ℕ) (h : Mi ≤ M) : max 29 (max c Mi) < 2^s*o :=
      lt_of_le_of_lt (max_le_max_left 29 (max_le_max_left c h)) mlt
    by_cases hsj : s ≤ j
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs, mm M₁ l1,
        six, run, w1, j, hj, jp, dj, hsj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs, mm M₂ l2,
        six, run, w1, j, hj, jp, dj, Nat.lt_of_not_le hsj⟩)
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1
