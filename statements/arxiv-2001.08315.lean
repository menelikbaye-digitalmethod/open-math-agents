import Mathlib

/-! Rafael Barbosa da Silva and Ethan Cotterill, *Weight bounds for
(3, γ)-hyperelliptic curves*, arXiv:2001.08315v2, Conjecture 3.1.
Section 1.2 specifies that the genus is sufficiently large for fixed N and γ. -/

namespace OMA.S_arxiv_2001_08315

open scoped Classical

/-- A numerical semigroup of genus g has exactly g missing natural numbers. -/
def hasGenus (S : AddSubmonoid ℕ) (g : ℕ) : Prop :=
  (S : Set ℕ)ᶜ.Finite ∧ (S : Set ℕ)ᶜ.ncard = g

/-- Section 1.1 requires the first γ positive members to be multiples of N,
the last one to equal 2γN, and the following specified multiple to belong to S.
For γ = 0 the interval is empty and the endpoint is the additive identity. -/
def hyperelliptic (S : AddSubmonoid ℕ) (N γ : ℕ) : Prop :=
  let initial := (Finset.Icc 1 (2 * γ * N)).filter (fun x => x ∈ S)
  initial.card = γ ∧ (∀ x ∈ initial, N ∣ x) ∧
    2 * γ * N ∈ S ∧ (2 * γ + 1) * N ∈ S

/-- For the increasing gaps ℓ₁,…,ℓ_g the weight is their sum minus 1+⋯+g.
Every gap lies below 2g by Remark 1.1. -/
noncomputable def weight (S : AddSubmonoid ℕ) (g : ℕ) : ℕ :=
  (∑ x ∈ (Finset.Icc 1 (2 * g)).filter (fun x => x ∉ S), x) - g * (g + 1) / 2

/-- The sum of the two generated semigroups in Conjecture 3.1 has these
four generators. -/
def candidate (N γ g : ℕ) : AddSubmonoid ℕ :=
  let u := 2 * (g - γ) / (N - 1) + 1
  AddSubmonoid.closure ({2 * N, (2 * γ + 1) * N, u, u + N} : Set ℕ)

/-- For sufficiently large admissible genus, the candidate attains strictly
greater weight than each other (N,γ)-hyperelliptic numerical semigroup of that genus. -/
theorem main :
    ∀ N γ : ℕ, N.Prime → 3 ≤ N → ∃ g₀ ≥ γ, ∀ g ≥ g₀,
      (N - 1) / 2 ∣ g - γ → (2 * (g - γ) / (N - 1)) % N ≠ N - 1 →
      hasGenus (candidate N γ g) g ∧ hyperelliptic (candidate N γ g) N γ ∧
      ∀ S : AddSubmonoid ℕ, hasGenus S g → hyperelliptic S N γ →
        S ≠ candidate N γ g → weight S g < weight (candidate N γ g) g := by
  sorry

end OMA.S_arxiv_2001_08315
