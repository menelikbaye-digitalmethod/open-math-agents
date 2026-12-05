import Mathlib

/-!
# Uniform Shannon–McMillan–Breiman concentration for Cayley expanders

Source: https://mathoverflow.net/questions/336983

For the walk started at the identity of a finite group with a symmetric
generating set, the question asks whether the endpoint's information
concentrates around its entropy beyond a time independent of group size.
The spectral gap is taken in the absolute ℓ² sense on mean-zero
functions, as in the mixing setup of the question.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_336983

universe u

variable {G : Type u} [Group G]

/-- One step of the endpoint distribution under the uniform generator law. -/
noncomputable def step (S : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ s ∈ S, f (x * s⁻¹)) / S.card

/-- The (n)-step endpoint distribution of the walk from the identity. -/
noncomputable def walkLaw (S : Finset G) (n : ℕ) : G → ℝ := by
  classical
  exact (step S)^[n] (fun x => if x = 1 then 1 else 0)

/-- The absolute ℓ² spectral gap of the walk is at least `c`. -/
def HasGap [Fintype G] (S : Finset G) (c : ℝ) : Prop :=
  ∀ f : G → ℝ, (∑ x : G, f x) = 0 →
    (∑ x : G, (step S f x) ^ 2) ≤ (1 - c) ^ 2 * ∑ x : G, (f x) ^ 2

/-- Shannon entropy, with zero-mass terms contributing zero. -/
noncomputable def entropy [Fintype G] (p : G → ℝ) : ℝ :=
  -(∑ x : G, p x * Real.log (p x))

/-- Probability of the endpoints whose information differs from the entropy
by at most a fraction `δ` of the entropy. -/
noncomputable def typicalMass [Fintype G] (p : G → ℝ) (δ : ℝ) : ℝ := by
  classical
  let h := entropy p
  exact ∑ x ∈ Finset.univ.filter (fun x =>
    0 < p x ∧ |-Real.log (p x) - h| ≤ δ * h), p x

/-- The time threshold for information concentration is uniform in the finite group. -/
theorem main :
    ∀ (d : ℕ) (c δ : ℝ), 0 < d → 0 < c → c ≤ 1 → 0 < δ → δ < 1 →
      ∃ N : ℕ, ∀ (G : Type u) [Group G] [Fintype G], ∀ S : Finset G,
        S.card = d → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
        HasGap S c → ∀ n : ℕ, N ≤ n → 1 - δ < typicalMass (walkLaw S n) δ := by
  sorry

end OMA.S_mo_336983
