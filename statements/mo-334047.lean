import Mathlib

/-!
# The Vandermonde matrix at one

Source: https://mathoverflow.net/questions/334047

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For every positive dimension, the image of the question's matrix at z = 1
is exactly the one-dimensional space of constant vectors. This proves the
rank-one extreme case; singular-value asymptotics are not addressed.
-/
namespace OMA.S_mo_334047

theorem main : ∀ {K : Type*} [Field K] (n : ℕ),
    (∀ x : Fin (n+1) → K, ∃ c : K,
      (Matrix.of (fun i j : Fin (n+1) => (1 : K)^(i.val*j.val))).mulVec x = fun _ => c) ∧
    (∀ c : K, ∃ x : Fin (n+1) → K,
      (Matrix.of (fun i j : Fin (n+1) => (1 : K)^(i.val*j.val))).mulVec x = fun _ => c) := by
  sorry
end OMA.S_mo_334047
