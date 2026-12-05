import Mathlib

/-!
# Linear elimination of perfect-matching products of a multivariate quadratic polynomial

Source: https://mathoverflow.net/questions/481491 (CC BY-SA 4.0).
Credit: @AgentsAlex

**The problem.** For pairwise distinct `t_1, …, t_{2n}` let
`f_{ij} = (t_i - t_j) x_i x_j + x_i - x_j` and let `A_n` be the set of the `(2n-1)!!` products
`f_{i_1 i_2} f_{i_3 i_4} ⋯ f_{i_{2n-1} i_{2n}}` over perfect matchings of `{1, …, 2n}`. Every element
of `A_n` has degree `2n`. The asker observes that a linear combination of `A_n` gives a *unique*
polynomial of degree `n + 1`, with leading term (deglex, `x_{2n} > ⋯ > x_1`)
`x_{2n} x_{2n-1} ⋯ x_n`, and asks for a rigorous proof. (They also note that `span A_n` has
dimension equal to the Catalan number `C_n`; that side remark is not stated.)

**What is stated.** For `n ≥ 1` and injective `t`, there is `g ∈ span A_n` of total degree
`n + 1` whose coefficient of `x_n x_{n+1} ⋯ x_{2n}` is nonzero, and every element of `span A_n`
of total degree at most `n + 1` is a scalar multiple of `g`.

**Formalization notes.**
* Variables `x_1, …, x_{2n}` are `X 0, …, X (2n-1)` (`Fin (2*n)`), so `x_n ⋯ x_{2n}` is the
  monomial with exponent `1` at the indices `i` with `n - 1 ≤ i` (that is `n + 1` variables).
* `A_n` is described by permutations `σ` of `Fin (2*n)`: `σ` pairs `σ(2k)` with `σ(2k+1)`. Every
  perfect matching arises this way, and since `f_{ji} = -f_{ij}` the different orientations only
  change signs, so `span A_n` is the span the asker considers.
* "Leading term `x_{2n} ⋯ x_n`" is stated as: total degree `n + 1` and a nonzero coefficient at
  that monomial. All elements of `span A_n` are multiaffine (each variable occurs in one factor),
  and `x_{2n} ⋯ x_n` is the deglex-largest multiaffine monomial of degree `n + 1`, so the two
  agree.
* "Unique" is read up to a scalar factor (a linear combination is only determined up to scale),
  as in the answer on the page.
* Coefficients are real. The question takes the `t_i` pairwise distinct, hence `Function.Injective t`.

**Numerical check.** Exact rational linear algebra for `n = 2, 3, 4` with random rational `t_i`
(3 choices each): `span A_n` has dimension `C_n` (2, 5, 14), the subspace of elements of degree
`≤ n + 1` is one-dimensional, and its generator has degree exactly `n + 1` with deglex-leading
monomial `x_n ⋯ x_{2n}`.

**Note.** An answer on the page sketches a proof via a determinant of Varchenko type and the
substitution `u_i = t_i - 1/x_i`, so this is likely a known result.
-/

namespace OMA.S_mo_481491

open MvPolynomial in
theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ t : Fin (2 * n) → ℝ, Function.Injective t →
      let f : Fin (2 * n) → Fin (2 * n) → MvPolynomial (Fin (2 * n)) ℝ := fun i j =>
        C (t i - t j) * X i * X j + X i - X j;
      let A : Set (MvPolynomial (Fin (2 * n)) ℝ) :=
        {p | ∃ σ : Equiv.Perm (Fin (2 * n)),
          p = ∏ k : Fin n, f (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)};
      let lead : Fin (2 * n) →₀ ℕ :=
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => n - 1 ≤ i.val), Finsupp.single i 1;
      ∃ g ∈ Submodule.span ℝ A, g.totalDegree = n + 1 ∧ g.coeff lead ≠ 0 ∧
        ∀ h ∈ Submodule.span ℝ A, h.totalDegree ≤ n + 1 → ∃ c : ℝ, h = c • g := by
  sorry

end OMA.S_mo_481491
