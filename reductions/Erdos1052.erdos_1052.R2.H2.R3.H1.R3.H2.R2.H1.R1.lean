import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2

/-!
# Mersenne Exponent Primality, Mod-24 Seed Exclusion, and `7 ^ |M|` Product Bound for `R2.H2.R3.H1.R3.H2.R2.H1`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1` (bounding direct Mersenne children
`q > 3` of a seed prime `r ∣ 2 ^ a + 1`).

We isolate three independent proved number-theoretic invariants and the refined count:
1. `H1`: Mersenne exponent primality (`3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2)`).
2. `H2`: Mod-24 congruence (`q % 24 = 7`), floor `7 ≤ q`, and seed exclusion (`¬ q ∣ 2 ^ a + 1`).
3. `H3`: Exponential product floor `7 ^ M.card ≤ ordCompl[2] (1 + r) ∧ 2 * (∏ q ∈ M, q) ≤ 1 + r`
   and per-child `q < r ∧ 2 * q ≤ 1 + r`.
4. `H4`: Refined direct-Mersenne-child count bound carrying all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1

open scoped Classical BigOperators

/-- Every Mersenne prime `q > 3` has prime 2-adic exponent `≥ 3`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2)

/-- Every Mersenne prime `q > 3` satisfies `7 ≤ q`, `q % 24 = 7`, and avoids `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ q a : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1

/-- Distinct Mersenne prime children `≥ 7` of `1 + r` satisfy `7 ^ |M| ≤ ordCompl[2] (1 + r)` and `2 * ∏ q ≤ 1 + r`. -/
def H3 : Prop :=
  ∀ (r : ℕ) (M : Finset ℕ), r.Prime → 3 ≤ r →
    (∀ q ∈ M, q.Prime ∧ 7 ≤ q ∧ q ∣ 1 + r) →
    7 ^ M.card ≤ ordCompl[2] (1 + r) ∧ 2 * (∏ q ∈ M, q) ≤ 1 + r ∧
      ∀ q ∈ M, q < r ∧ 2 * q ≤ 1 + r

/-- Uniform direct-Mersenne-child count refined with exponent primality, mod-24 exclusion, and `7 ^ |M|` floor. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ r ∈ S, r ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + r ∧
          3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
          7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 ∧ q < r ∧ 2 * q ≤ 1 + r)
        (∏ q ∈ M, q) ∣ 1 + r → M.card ^ 2 + 2 * M.card ≤ a + 1 →
        7 ^ M.card ≤ ordCompl[2] (1 + r) → 2 * (∏ q ∈ M, q) ≤ 1 + r →
        M.card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal r hrS hrseed hord hprod hquad => ?_⟩
  let M0 := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + r)
  let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + r ∧
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
    7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 ∧ q < r ∧ 2 * q ≤ 1 + r)
  have hrp := (hpS r hrS).1
  have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
  have hM0all : ∀ q ∈ M0, q.Prime ∧ 7 ≤ q ∧ q ∣ 1 + r := by
    intro q hq
    obtain ⟨hqS, hqgt, hmer, hqd⟩ := Finset.mem_filter.mp hq
    have hqp := (hpS q hqS).1
    exact ⟨hqp, (h2 q a hqp hqgt hmer).1, hqd⟩
  obtain ⟨h7pow, h2prod, hper⟩ := h3 r M0 hrp hr3 hM0all
  have hMeq : M = M0 := by
    ext q
    simp only [M, M0, Finset.mem_filter]
    constructor
    · rintro ⟨hqS, hqgt, hmer, hqd, _⟩
      exact ⟨hqS, hqgt, hmer, hqd⟩
    · rintro ⟨hqS, hqgt, hmer, hqd⟩
      have hqp := (hpS q hqS).1
      obtain ⟨he3, heprime⟩ := h1 q hqp hqgt hmer
      obtain ⟨hq7, hq24, hqseed⟩ := h2 q a hqp hqgt hmer
      obtain ⟨hqr, h2q⟩ := hper q (Finset.mem_filter.mpr ⟨hqS, hqgt, hmer, hqd⟩)
      exact ⟨hqS, hqgt, hmer, hqd, he3, heprime, hq7, hq24, hqseed, hqr, h2q⟩
  change (∏ q ∈ M0, q) ∣ 1 + r at hprod
  change M0.card ^ 2 + 2 * M0.card ≤ a + 1 at hquad
  change M0.card ≤ K
  rw [← hMeq] at hprod hquad h7pow h2prod ⊢
  exact hK a S ha hS4 hSsub hpS hbal r hrS hrseed hord hprod hquad h7pow h2prod

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1
