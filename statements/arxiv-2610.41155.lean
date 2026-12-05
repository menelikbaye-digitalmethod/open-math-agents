import Mathlib

namespace OMA.S_arxiv_2610_41155

open scoped BigOperators

/-- Functions in the indeterminate `t` and `n` independent variables. -/
private abbrev Functions (n : ℕ) := FractionRing (MvPolynomial (Option (Fin n)) ℚ)

private noncomputable def variableAt {n : ℕ} (i : Option (Fin n)) : Functions n :=
  algebraMap (MvPolynomial (Option (Fin n)) ℚ) (Functions n) (MvPolynomial.X i)

/-- Padded partitions of weight `d`, represented with `d + 1` parts. -/
private noncomputable def partitions (d : ℕ) : Finset (Fin (d + 1) → Fin (d + 1)) := by
  classical
  exact Finset.univ.filter fun part =>
    Antitone part ∧ (∑ i, (part i).val) = d

/-- The finite-variable Hall–Littlewood P-function, using the usual
symmetrization formula. The normalization includes zero parts. -/
private noncomputable def hallLittlewoodP {n : ℕ}
    (part : Fin n → Fin n) (u : Functions n) : Functions n :=
  let x : Fin n → Functions n := fun i => variableAt (some i)
  let normalization := ∏ a : Fin n,
    let multiplicity := (Finset.univ.filter fun i : Fin n => part i = a).card
    ∏ j ∈ Finset.range multiplicity, ∑ k ∈ Finset.range (j + 1), u ^ k
  (∑ sigma : Equiv.Perm (Fin n),
    (∏ i, x (sigma i) ^ (part i).val) *
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      (x (sigma i) - u * x (sigma j)) / (x (sigma i) - x (sigma j))) / normalization

/-- Bhattacharya, Dai, Hou and Tong, arXiv:2610.41155, Conjecture 1.2
(https://arxiv.org/html/2610.41155).
In the expansion of `P_lambda(t)` in the basis `P_mu(t + 1)`, all
transition coefficients are polynomials in `t` with nonnegative integer
coefficients. Homogeneity permits restricting the sum to partitions of
the same weight, in sufficiently many variables for that weight. -/
theorem main :
    ∀ d : ℕ, ∀ lambda ∈ partitions d,
      ∃ b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ,
        (∀ mu ∈ partitions d, ∀ k : ℕ, 0 ≤ (b mu).coeff k) ∧
        let t : Functions (d + 1) := variableAt none
        hallLittlewoodP lambda t =
          ∑ mu ∈ partitions d,
            (b mu).eval₂ (Int.castRingHom (Functions (d + 1))) t *
              hallLittlewoodP mu (t + 1) := by
  sorry

end OMA.S_arxiv_2610_41155
