import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2

/-!
# Mersenne Primality, Mod-24 Exclusion, and Intermediate-Child Bounds for `R2.H2.R3.H1.R3.H2.R2.H2`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H2` (bounding multi-step Mersenne
descendants `q > 3` of a seed prime `r ∣ 2 ^ a + 1` passing through a non-Mersenne child `p ∈ S`).

We isolate three independent proved number-theoretic invariants and the refined count:
1. `H1`: Mersenne exponent primality (`3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2)`).
2. `H2`: Mod-24 congruence (`q % 24 = 7`), floor `7 ≤ q`, and seed exclusion (`¬ q ∣ 2 ^ a + 1`).
3. `H3`: Intermediate-child and root floors (`2 * q ≤ 1 + p ∧ 13 ≤ p ∧ 2 * p ≤ 1 + r ∧ 29 ≤ r`).
4. `H4`: Refined multi-step Mersenne descendant count bound carrying all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1

open scoped Classical BigOperators

/-- Every Mersenne prime `q > 3` has prime 2-adic exponent `≥ 3`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2)

/-- Every Mersenne prime `q > 3` satisfies `7 ≤ q`, `q % 24 = 7`, and avoids `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ q a : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1

/-- Along a multi-step descent `r → p →* q` (`7 ≤ q < p < r`), `2 * q ≤ 1 + p`, `13 ≤ p`, `2 * p ≤ 1 + r`, and `29 ≤ r`. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (r p q : ℕ), r.Prime → p.Prime → q.Prime → 7 ≤ q →
    q < p → p < r → p ∣ 1 + r →
    (∀ x ∈ S, x.Prime ∧ 3 ≤ x) →
    Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1 + x) p q →
    2 * q ≤ 1 + p ∧ 13 ≤ p ∧ 2 * p ≤ 1 + r ∧ 29 ≤ r

/-- Uniform multi-step Mersenne descendant bound refined with primality, mod-24 exclusion, and intermediate bounds. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
          3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
          7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 ∧ 29 ≤ r ∧
          ∃ p ∈ S, p < r ∧ p ∣ 1 + r ∧ ordCompl[2] (1 + p) ≠ 1 ∧ q < p ∧ reaches p q ∧
            2 * q ≤ 1 + p ∧ 13 ≤ p ∧ 2 * p ≤ 1 + r)
        M.card ^ 2 + 2 * M.card ≤ a + 1 →
        M.card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2.H2 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal r hrS hrseed hord hquad => ?_⟩
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
  let M0 := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
    ∃ p ∈ S, p < r ∧ p ∣ 1 + r ∧ ordCompl[2] (1 + p) ≠ 1 ∧ q < p ∧ reaches p q)
  let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
    7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 ∧ 29 ≤ r ∧
    ∃ p ∈ S, p < r ∧ p ∣ 1 + r ∧ ordCompl[2] (1 + p) ≠ 1 ∧ q < p ∧ reaches p q ∧
      2 * q ≤ 1 + p ∧ 13 ≤ p ∧ 2 * p ≤ 1 + r)
  have hSall : ∀ x ∈ S, x.Prime ∧ 3 ≤ x := fun x hx =>
    ⟨(hpS x hx).1, (Finset.mem_Icc.mp (hSsub hx)).1⟩
  have hMeq : M = M0 := by
    ext q
    simp only [M, M0, Finset.mem_filter]
    constructor
    · rintro ⟨hqS, hqgt, hmer, _, _, _, _, _, _, p, hpS', hpr, hpd, hpnm, hqp_lt, hpq, _⟩
      exact ⟨hqS, hqgt, hmer, p, hpS', hpr, hpd, hpnm, hqp_lt, hpq⟩
    · rintro ⟨hqS, hqgt, hmer, p, hpS', hpr, hpd, hpnm, hqp_lt, hpq⟩
      have hqp := (hpS q hqS).1
      have hpp := (hpS p hpS').1
      have hrp := (hpS r hrS).1
      obtain ⟨he3, heprime⟩ := h1 q hqp hqgt hmer
      obtain ⟨hq7, hq24, hqseed⟩ := h2 q a hqp hqgt hmer
      obtain ⟨h2q, hp13, h2p, hr29⟩ := h3 S r p q hrp hpp hqp hq7 hqp_lt hpr hpd hSall hpq
      exact ⟨hqS, hqgt, hmer, he3, heprime, hq7, hq24, hqseed, hr29,
        p, hpS', hpr, hpd, hpnm, hqp_lt, hpq, h2q, hp13, h2p⟩
  change M0.card ^ 2 + 2 * M0.card ≤ a + 1 at hquad
  change M0.card ≤ K
  rw [← hMeq] at hquad ⊢
  exact hK a S ha hS4 hSsub hpS hbal r hrS hrseed hord hquad

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1
