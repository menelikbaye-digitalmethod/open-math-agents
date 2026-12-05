import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.FractionRing

namespace OMA.S_arxiv_2511_17034

/-- Rational functions in the independent indeterminates t, x₁, …, xₙ. -/
abbrev Coeff (n : ℕ) := FractionRing (MvPolynomial (Option (Fin n)) ℚ)

noncomputable def variableAt {n : ℕ} (j : Option (Fin n)) : Coeff n :=
  algebraMap (MvPolynomial (Option (Fin n)) ℚ) (Coeff n) (MvPolynomial.X j)

/-- The elementary symmetric function in x₁, x₁⁻¹, …, xₙ, xₙ⁻¹. -/
noncomputable def elementary {n : ℕ} (x : Fin n → Coeff n) (r : ℤ) : Coeff n :=
  if r < 0 then 0 else
    ∑ S ∈ (Finset.univ : Finset (Fin n × Bool)).powersetCard r.toNat,
      ∏ i ∈ S, if i.2 then (x i.1)⁻¹ else x i.1

/-- The rectangular type C Hall–Littlewood polynomial, using the
signed-variable formula for positive width and the normalization at zero width. -/
noncomputable def hallLittlewoodC {n : ℕ} (t s : Coeff n)
    (x : Fin n → Coeff n) (k : ℕ) : Coeff n :=
  if k = 0 then 1 else
    ∑ ε : Fin n → Bool,
      let y : Fin n → Coeff n := fun i => if ε i then (x i)⁻¹ else x i
      (∏ i, (y i) ^ (-(k : ℤ)) * ((1 - s * y i ^ 2) / (1 - y i ^ 2))) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - t * y i * y j) / (1 - y i * y j)

/-- The determinant sum for the two type C identities. For either period in
main, every nonzero row has its coordinate in [−(n + 2k), n + 2k]. -/
noncomputable def determinantSum {n : ℕ} (t : Coeff n) (x : Fin n → Coeff n)
    (k : ℕ) (halfPeriod : ℤ) (evenOnly : Bool) : Coeff n :=
  let B := n + 2 * k
  ∑ a : Fin k → Fin (2 * B + 1),
    let y : Fin k → ℤ := fun i => ((a i).val : ℤ) - (B : ℤ)
    if evenOnly = true ∧ ¬ Even (∑ i, y i) then 0 else
      Matrix.det (fun (i j : Fin k) =>
        let row : ℤ := (i.val : ℤ) + 1
        let col : ℤ := (j.val : ℤ) + 1
        let shift := 2 * halfPeriod * y i
        t ^ (halfPeriod * (y i) ^ 2 - col * y i) *
          (elementary x ((n : ℤ) - row + col - shift) -
            elementary x ((n : ℤ) + row + col - shift)) : Matrix (Fin k) (Fin k) (Coeff n))

/-- The two type C affine dual Jacobi–Trudi identities in Warnaar,
Conjecture 1.3, proved in Character expansions and affine Jacobi–Trudi
identities, Corollary 1.4. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ k : ℕ,
      let t : Coeff n := variableAt none
      let x : Fin n → Coeff n := fun i => variableAt (some i)
      hallLittlewoodC t 0 x k = determinantSum t x k ((k : ℤ) + 1) false ∧
      hallLittlewoodC t t x k = determinantSum t x k (k : ℤ) true := by
  sorry

end OMA.S_arxiv_2511_17034
