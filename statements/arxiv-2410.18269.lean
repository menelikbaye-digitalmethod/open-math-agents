import Mathlib

/-!
# Comparing the conductance ratios exp(U^(−γ)) and exp(−n^α U)

Source: https://arxiv.org/abs/2410.18269 (Ágnes Kúsz, The diameter of random spanning trees
interpolating between the UST and the MST of the complete graph, Section 3.6 (A related work: fixed,
heavy tailed conductances), Lemma lemma:connection-gamma-alpha)

> Consider c_{fix,n,γ}(e) := exp(U_e^{−γ}) and c_{run,n,α}(e) := exp(−n^α U_e) for any e ∈ E(K_n).
> a) For any γ > α−1 > 0, there exists an N_0 := N_0(γ, α) such that for any n ≥ N_0 and
>    e, f ∈ E(K_n) with 0 < U_f ≤ U_e ≤ 2 log n / n, we have that
>    0 ≤ c_{fix,γ}(e)/c_{fix,γ}(f) ≤ c_{run,n,α}(e)/c_{run,n,α}(f) ≤ 1.
> b) For any γ > 0, there exists a c_0 := c_0(γ) > 0 such that for any n and e, f ∈ E(K_n) with
>    2/n ≤ U_f ≤ U_e ≤ 1, we have that
>    0 ≤ (c_{run,n,γ+1}(e)/c_{run,n,γ+1}(f))^{c_0} ≤ c_{fix,n,γ}(e)/c_{fix,n,γ}(f) ≤ 1.

What is stated: the lemma exactly, as a deterministic statement about the two real labels: the
edge labels U_e, U_f enter only through their values, so they are written as real numbers
`u` (= U_e) and `v` (= U_f), and the conductances as the explicit functions
c_fix(x) = exp(x^(−γ)), c_run(x) = exp(−n^α x). Both parts are stated in full.

Conventions: `n : ℕ` is the number of vertices of K_n; in part b) "for any n" is read as any
n ≥ 1 (K_n with at least one vertex; for n = 0 the expression 2/n is meaningless, and it is 0 in
Lean). Powers with real exponents are `Real.rpow` (`x ^ (-γ)`, `(n : ℝ) ^ α`), `Real.log` is the
natural logarithm, and quotients are real division; all denominators here are values of
`Real.exp`, hence positive.
-/

namespace OMA.S_arxiv_2410_18269

/-- c_{fix,γ}(x) = exp(x^(−γ)), the conductance of an edge with label x. -/
noncomputable def cFix (γ x : ℝ) : ℝ := Real.exp (x ^ (-γ))

/-- c_{run,n,α}(x) = exp(−n^α x), the conductance of an edge with label x. -/
noncomputable def cRun (n : ℕ) (α x : ℝ) : ℝ := Real.exp (-((n : ℝ) ^ α) * x)

theorem main :
    (∀ γ α : ℝ, 0 < α - 1 → α - 1 < γ →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ u v : ℝ, 0 < v → v ≤ u → u ≤ 2 * Real.log n / n →
        0 ≤ cFix γ u / cFix γ v ∧
        cFix γ u / cFix γ v ≤ cRun n α u / cRun n α v ∧
        cRun n α u / cRun n α v ≤ 1) ∧
    (∀ γ : ℝ, 0 < γ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u v : ℝ, 2 / (n : ℝ) ≤ v → v ≤ u → u ≤ 1 →
        0 ≤ (cRun n (γ + 1) u / cRun n (γ + 1) v) ^ c₀ ∧
        (cRun n (γ + 1) u / cRun n (γ + 1) v) ^ c₀ ≤ cFix γ u / cFix γ v ∧
        cFix γ u / cFix γ v ≤ 1) := by
  sorry

end OMA.S_arxiv_2410_18269
