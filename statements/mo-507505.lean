import Mathlib

/-!
# Finite bases and interpolation for real powers at polygon vertices

Question by Malkoun: https://mathoverflow.net/questions/507505

A cut avoiding the open domain gives a holomorphic logarithm of the displacement
from the corresponding vertex. The vertices can be any points of the boundary
of the open polygon. The statement below also works for other open domains.

Group identical pairs of vertex and exponent before using the first assertion.
Keep every non-polynomial column. For the polynomial columns, ordinary Gaussian
elimination on the displayed binomial matrix selects the remaining basis.
The second assertion describes interpolation for any independent holomorphic
basis so obtained, including arbitrary nonsingular changes of basis.
-/

open Set Complex
namespace OMA.S_mo_507505

def logBranch (U : Set ℂ) (v : ℂ) (L : ℂ → ℂ) : Prop :=
  (∀ z ∈ U, DifferentiableAt ℂ L z) ∧ ∀ z ∈ U, Complex.exp (L z) = z - v

noncomputable def power (L : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) * L z)

theorem main :
    (∀ (n m D : ℕ) (U : Set ℂ), IsOpen U → U.Nonempty →
      ∀ (v : Fin n → ℂ) (L : Fin n → ℂ → ℂ) (a : Fin n → ℝ),
      (∀ i, v i ∈ closure U) → (∀ i, logBranch U (v i) (L i)) →
      (∀ i, a i ∉ Set.range ((↑) : ℕ → ℝ)) → Function.Injective (fun i => (v i, a i)) →
      ∀ (w : Fin m → ℂ) (d : Fin m → ℕ), (∀ j, d j ≤ D) →
      (∀ (c : Fin n → ℂ) (b : Fin m → ℂ),
      (∀ z ∈ U, (∑ i, c i * power (L i) (a i) z) + ∑ j, b j * (z - w j) ^ d j = 0) ↔
      (∀ i, c i = 0) ∧ ∀ k : Fin (D + 1),
        ∑ j, b j * ((-w j) ^ (d j - k.val) * ((d j).choose k.val : ℂ)) = 0) ∧
      (LinearIndependent ℂ (Sum.elim (fun i (z : U) => power (L i) (a i) z)
          (fun j (z : U) => ((z : ℂ) - w j) ^ d j)) ↔
        LinearIndependent ℂ (fun j (k : Fin (D+1)) =>
          (-w j) ^ (d j - k.val) * ((d j).choose k.val : ℂ)))) ∧
    (∀ (U : Set ℂ), IsOpen U → IsPreconnected U → ∀ (v : ℂ) (L M : ℂ → ℂ),
      logBranch U v L → logBranch U v M → ∀ a : ℝ,
      ∃ q : ℂ, q ≠ 0 ∧ ∀ z ∈ U, power L a z = q * power M a z) ∧
    (∀ (U : Set ℂ) (v : ℂ) (L : ℂ → ℂ), logBranch U v L →
      ∀ z ∈ U, ∀ m : ℕ, power L m z = (z-v)^m) ∧
    (∀ (n : ℕ) (U : Set ℂ), IsOpen U → IsPreconnected U →
      ∀ f : Fin n → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (f i) U) →
      LinearIndependent ℂ (fun i (z : U) => f i z) →
      (∃ p : Fin n ↪ U, (Matrix.of (fun i j => f j (p i))).det ≠ 0 ∧
        ∀ y : Fin n → ℂ, ∃! c : Fin n → ℂ, ∀ i, ∑ j, f j (p i) * c j = y i) ∧
      (let Ω := Set.univ.pi (fun _ : Fin n => U)
       let G := {p : Fin n → ℂ | p ∈ Ω ∧ (Matrix.of fun i j => f j (p i)).det ≠ 0}
       IsOpen G ∧ Ω ⊆ closure G)) := by
  sorry

end OMA.S_mo_507505
