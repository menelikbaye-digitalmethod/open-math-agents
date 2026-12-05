import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

/-!
# Downward multiplicative-arity decomposition for non-seed branching primes

Reduction of `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2` (uniform bound on `min p r` for
distinct odd primes `p, r in S` with `p * r | 1 + q`, where `q in S` does not divide `2 ^ a + 1`).

Credit: @Narden91.

Completely orthogonal to upward parent-edge tracing (`R1`), we analyze the downward odd-part
factorization `ordCompl[2] (1 + q)` of the branching shift `1 + q` itself.
For every valid tuple `(a, S)`, `q in S` (`not (q | 2 ^ a + 1)`), and distinct primes
`p, r in S` with `p * r | 1 + q`, we prove unconditionally inside `main`:
1. Since `p, r in S` are distinct odd primes not dividing `2 ^ a * c`, `p * r | ordCompl[2] (1 + q)`.
2. By `sq_dvd_succ_dvd_core`, neither `p ^ 2` nor `r ^ 2` divides `1 + q`.
3. Consequently, either `ordCompl[2] (1 + q) = p * r` (exact semiprime odd part,
   `1 + q = 2 ^ v * p * r`), or the odd cofactor `ordCompl[2] (1 + q) / (p * r) > 1` has an odd
   prime factor `t` distinct from both `p` and `r` with `p * r * t | 1 + q`; by
   `mem_S_of_dvd_succ`, either `t | c` (a core-coupled fork) or `t in S` (a triple simple fork).

This splits the target into three structurally distinct downward-arity regimes:
- `H1`: exact semiprime odd shift (`ordCompl[2] (1 + q) = p * r`).
- `H2`: core-coupled fork (`exists t, t.Prime and t | c and p * r * t | 1 + q`).
- `H3`: triple simple fork (`exists t in S, t.Prime and t != p and t != r and p * r * t | 1 + q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

private lemma downward_arity_trichotomy {a c q p r : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
        (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hqS : q ∈ S) (hp : p.Prime) (hr : r.Prime) (hpS : p ∈ S) (hrS : r ∈ S)
    (hne : p ≠ r) (hpr : p * r ∣ 1 + q) :
    ordCompl[2] (1 + q) = p * r ∨
    (∃ t : ℕ, t.Prime ∧ t ∣ c ∧ p * r * t ∣ 1 + q) ∨
    (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q) := by
  have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hp2 : p ≠ 2 := fun h => (hS p hpS).2 (h ▸ h2b)
  have hr2 : r ≠ 2 := fun h => (hS r hrS).2 (h ▸ h2b)
  have hpc : ¬ p ∣ c := fun h => (hS p hpS).2 (dvd_mul_of_dvd_right h (2 ^ a))
  have hrc : ¬ r ∣ c := fun h => (hS r hrS).2 (dvd_mul_of_dvd_right h (2 ^ a))
  have hp_nsq : ¬ p ^ 2 ∣ 1 + q := fun hsq =>
    hpc (sq_dvd_succ_dvd_core hS hbal hqS hp hp2 hsq)
  have hr_nsq : ¬ r ^ 2 ∣ 1 + q := fun hsq =>
    hrc (sq_dvd_succ_dvd_core hS hbal hqS hr hr2 hsq)
  let m := ordCompl[2] (1 + q)
  have hcop_p : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h =>
    hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
  have hcop_r : Nat.Coprime r 2 := hr.coprime_iff_not_dvd.mpr fun h =>
    hr2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hr.ne_one)
  have hcop_pr : Nat.Coprime (p * r) (ordProj[2] (1 + q)) :=
    (hcop_p.mul_left hcop_r).pow_right _
  have hprm : p * r ∣ m := by
    have hmul : p * r ∣ ordProj[2] (1 + q) * m := by
      rwa [Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2]
    exact hcop_pr.dvd_of_dvd_mul_left hmul
  have hm_dvd : m ∣ 1 + q := Nat.ordCompl_dvd (1 + q) 2
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by positivity)
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by positivity)
  obtain ⟨k, hk⟩ := hprm
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', mul_zero] at hk
    omega
  by_cases hk1 : k = 1
  · left
    simpa [m, hk1] using hk
  · right
    obtain ⟨t, ht_prime, ht_dvd_k⟩ := Nat.exists_prime_and_dvd hk1
    have ht_dvd_m : t ∣ m := by
      rw [hk]
      exact dvd_mul_of_dvd_right ht_dvd_k (p * r)
    have ht2 : t ≠ 2 := fun h => hm_odd (h ▸ ht_dvd_m)
    have hprt_dvd_m : p * r * t ∣ m := by
      rw [hk]
      exact Nat.mul_dvd_mul_left (p * r) ht_dvd_k
    have hprt : p * r * t ∣ 1 + q := hprt_dvd_m.trans hm_dvd
    have ht_dvd_1q : t ∣ 1 + q := (dvd_mul_left t (p * r)).trans hprt
    have htp : t ≠ p := by
      rintro rfl
      have hsq : t ^ 2 ∣ 1 + q := by
        have h : t ^ 2 ∣ t * r * t := ⟨r, by ring⟩
        exact h.trans hprt
      exact hp_nsq hsq
    have htr : t ≠ r := by
      rintro rfl
      have hsq : t ^ 2 ∣ 1 + q := by
        have h : t ^ 2 ∣ p * t * t := ⟨p, by ring⟩
        exact h.trans hprt
      exact hr_nsq hsq
    by_cases htc : t ∣ c
    · exact Or.inl ⟨t, ht_prime, htc, hprt⟩
    · have htS : t ∈ S := mem_S_of_dvd_succ hS hbal hqS ht_prime ht2 htc ht_dvd_1q
      exact Or.inr ⟨t, htS, ht_prime, htp, htr, hprt⟩

/-- Exact semiprime odd-shift regime: `ordCompl[2] (1 + q) = p * r` for the branching
non-seed prime `q ∈ S` (`¬ q ∣ 2 ^ a + 1`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        ordCompl[2] (1 + q) = p * r → min p r ≤ B₁

/-- Core-coupled fork regime: `1 + q` is divisible by `p * r * t` for some prime `t ∣ c`
alongside the distinct simple primes `p, r ∈ S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t : ℕ, t.Prime ∧ t ∣ c ∧ p * r * t ∣ 1 + q) → min p r ≤ B₂

/-- Triple simple fork regime: `1 + q` is divisible by three pairwise distinct simple primes
`p, r, t ∈ S` (`p * r * t ∣ 1 + q`). -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₃ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q) → min p r ≤ B₃

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 c hc_odd hc_pow
  obtain ⟨B₁, hB₁⟩ := h1 c hc_odd hc_pow
  obtain ⟨B₂, hB₂⟩ := h2 c hc_odd hc_pow
  obtain ⟨B₃, hB₃⟩ := h3 c hc_odd hc_pow
  refine ⟨max B₁ (max B₂ B₃), fun a S ha hScard hSsub hS hbal q hqS hq_nseed p r hp hr hpS hrS hne hpr => ?_⟩
  rcases downward_arity_trichotomy ha hS hbal hqS hp hr hpS hrS hne hpr with hsemi | hcore | htrip
  · exact (hB₁ a S ha hScard hSsub hS hbal q hqS hq_nseed p r hp hr hpS hrS hne hsemi).trans
      (le_max_left _ _)
  · exact (hB₂ a S ha hScard hSsub hS hbal q hqS hq_nseed p r hp hr hpS hrS hne hcore).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB₃ a S ha hScard hSsub hS hbal q hqS hq_nseed p r hp hr hpS hrS hne htrip).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3
