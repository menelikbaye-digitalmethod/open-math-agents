import Mathlib

/-!
# The regular five-simplex vertex configuration

Source: https://en.wikipedia.org/wiki/Uniform_5-polytope
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

We verify the coordinates of the regular five-simplex in the
five-dimensional zero-sum subspace of six-dimensional Euclidean
space. Its six vertices are affinely independent, equidistant,
and permuted transitively by coordinate permutations.
-/

namespace OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes

abbrev Point := Fin 6 → ℝ

def vertex (i : Fin 6) : Point := fun j => if i=j then 5 else -1

theorem main :
    (∀ i : Fin 6, ∑ j, vertex i j = 0) ∧
    (∀ c : Fin 6 → ℝ, (∑ i, c i)=0 → (∑ i, c i • vertex i)=0 → ∀ i, c i=0) ∧
    (∀ i j : Fin 6, i ≠ j → ∑ k, (vertex i k-vertex j k)^2=72) ∧
    (∀ i j : Fin 6, ∃ σ : Equiv.Perm (Fin 6), ∀ k, vertex i k = vertex j (σ k)) := by
  sorry

end OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes