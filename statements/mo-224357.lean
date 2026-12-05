import Mathlib

/-!
For G = Sₙ, the full symmetric-group case mentioned in the question, the
rearrangement inequality shows that matching equally sorted coordinates
maximizes the correlation among all permutations. This formalizes the
claim for arbitrary length and real input vectors.

Source: https://mathoverflow.net/questions/224357
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_224357

theorem main : ∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b →
    ∀ σ : Equiv.Perm (Fin n),
      (∑ i, a i * b (σ i)) ≤ ∑ i, a i * b i := by sorry

end OMA.S_mo_224357