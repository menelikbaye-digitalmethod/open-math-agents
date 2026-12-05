import Mathlib

namespace OMA.S_arxiv_2310_15909

/-- The number of vertices that complete the pair `{u, v}` to a
hyperedge. -/
private noncomputable def codegree {n : ℕ}
    (H : Set (Finset (Fin n))) (u v : Fin n) : ℕ :=
  ({w : Fin n | w ≠ u ∧ w ≠ v ∧ (insert w {u, v} : Finset (Fin n)) ∈ H} :
    Set (Fin n)).ncard

/-- Lee, arXiv:2310.15909, Conjecture 7.1
(https://arxiv.org/html/2310.15909).
For sufficiently large admissible orders, codegree at least `3 * n / 4 + C`
in every color class guarantees a transversal Steiner triple system.
The triple indexed by `i` lies in color class `i`, and each distinct
vertex pair occurs in exactly one indexed triple. -/
theorem main :
    ∃ (n₀ : ℕ) (C : ℝ), ∀ n : ℕ, n₀ ≤ n → (n % 6 = 1 ∨ n % 6 = 3) →
      ∀ H : Fin (n * (n - 1) / 6) → Set (Finset (Fin n)),
        (∀ i e, e ∈ H i → e.card = 3) →
        (∀ i (u v : Fin n), u ≠ v →
          (3 : ℝ) * n / 4 + C ≤ (codegree (H i) u v : ℝ)) →
        ∃ T : Fin (n * (n - 1) / 6) → Finset (Fin n),
          (∀ i, T i ∈ H i) ∧
          ∀ u v : Fin n, u ≠ v → ∃! i, u ∈ T i ∧ v ∈ T i := by
  sorry

end OMA.S_arxiv_2310_15909
