import Mathlib

/-!
# Judicious bipartitions of directed graphs (Lee, Loh, Sudakov)

Source: https://arxiv.org/abs/1805.05506
(A bound on judicious bipartitions of directed graphs)
Credit: @faddat

From the abstract: Lee, Loh, and Sudakov conjectured that every directed graph D with m
arcs and minimum outdegree at least d >= 2 admits a bipartition V(D) = V_1 union V_2
such that
  min{e(V_1, V_2), e(V_2, V_1)} >= ((d - 1) / (2 (2d - 1)) + o(1)) m,
where e(V_i, V_{3-i}) denotes the number of arcs in D from V_i to V_{3-i}.

Directed graphs are finite, without loops and without parallel arcs (two opposite arcs
between a pair of vertices are allowed), as in Lee, Loh and Sudakov. The o(1) term tends
to 0 as m tends to infinity for fixed d: for every eps > 0 the bound with
(d - 1) / (2 (2d - 1)) - eps holds for all such digraphs with sufficiently many arcs.
-/

namespace OMA.S_arxiv_1805_05506

/-- The number of arcs of `D` from `S` to `T`. -/
noncomputable def arcsBetween {n : ℕ} (D : Fin n → Fin n → Prop) (S T : Set (Fin n)) : ℕ :=
  Set.ncard {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∈ T ∧ D p.1 p.2}

/-- The conjecture of Lee, Loh and Sudakov. -/
theorem main : ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
    ∀ (n : ℕ) (D : Fin n → Fin n → Prop), (∀ v, ¬ D v v) →
      (∀ v, d ≤ Set.ncard {w : Fin n | D v w}) →
      M ≤ arcsBetween D Set.univ Set.univ →
      ∃ S : Set (Fin n),
        (((d : ℝ) - 1) / (2 * (2 * (d : ℝ) - 1)) - ε) * (arcsBetween D Set.univ Set.univ : ℝ)
          ≤ min (arcsBetween D S Sᶜ : ℝ) (arcsBetween D Sᶜ S : ℝ) := by
  sorry

end OMA.S_arxiv_1805_05506
