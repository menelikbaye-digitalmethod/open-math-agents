import Mathlib

/-!
# Holomorphic stability of inverse limit of pre-C*-algebras

Source: https://mathoverflow.net/questions/58680

Question (Kolya Ivankov): Let `A` be a `C*`-algebra and let `(A_t, ‖·‖_t)` be a family of dense
`*-`subalgebras of `A`, stable under holomorphic functional calculus on `A`, which are also
Banach algebras complete with respect to the norms `‖·‖_t`. Suppose also that the algebra `A_sup`
consisting of the elements `a ∈ ⋂_t A_t` with `sup_t ‖a‖_t < ∞` is dense in `A`. Must `A_sup`
also be stable under holomorphic functional calculus?

What is formalized: The answer is NO. In the unital commutative `C*`-algebra `C([0, 1], ℂ)`,
there exists a family `(B t)_{t : ℕ}` of dense Banach `*-`subalgebras (each complete under its
submultiplicative `*-`algebra norm dominating the `C*`-norm and stable under holomorphic
functional calculus) such that `A_sup` is dense in `C([0, 1], ℂ)`, yet `A_sup` is not stable
under holomorphic functional calculus (specifically, there exists an invertible `a ∈ A_sup`
whose inverse `b` in `C([0, 1], ℂ)` does not lie in `A_sup`).
-/

namespace OMA.S_mo_58680

/-- A Banach `*-`subalgebra of `C([0, 1], ℂ)` equipped with a complete submultiplicative
`*-`algebra norm dominating the `C*`-norm of `C([0, 1], ℂ)`. -/
structure BanachStarSubalgebra where
  subalg : StarSubalgebra ℂ C(Set.Icc (0 : ℝ) 1, ℂ)
  nrm : subalg → ℝ
  nrm_nonneg : ∀ x : subalg, 0 ≤ nrm x
  nrm_ge_cstar : ∀ x : subalg, ‖(x : C(Set.Icc (0 : ℝ) 1, ℂ))‖ ≤ nrm x
  nrm_eq_zero : ∀ x : subalg, nrm x = 0 ↔ x = 0
  nrm_add_le : ∀ x y : subalg, nrm (x + y) ≤ nrm x + nrm y
  nrm_smul : ∀ (c : ℂ) (x : subalg), nrm (c • x) = ‖c‖ * nrm x
  nrm_mul_le : ∀ x y : subalg, nrm (x * y) ≤ nrm x * nrm y
  nrm_one : nrm 1 = 1
  nrm_star : ∀ x : subalg, nrm (star x) = nrm x
  complete : ∀ u : ℕ → subalg,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, N ≤ n → nrm (u m - u n) < ε) →
    ∃ l : subalg, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → nrm (u n - l) < ε

/-- Stability of a subset `S ⊆ C([0, 1], ℂ)` under holomorphic functional calculus: for every
`f ∈ S` and every function `h : ℂ → ℂ` holomorphic on an open neighborhood `U` of the spectrum
`Set.range f`, the composite `h ∘ f` belongs to `S`. -/
def IsHolomorphicallyStable (S : Set C(Set.Icc (0 : ℝ) 1, ℂ)) : Prop :=
  ∀ (f : C(Set.Icc (0 : ℝ) 1, ℂ)), f ∈ S →
    ∀ (U : Set ℂ) (h : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ h U →
      Set.range f ⊆ U →
      ∃ g : C(Set.Icc (0 : ℝ) 1, ℂ), (∀ x : Set.Icc (0 : ℝ) 1, g x = h (f x)) ∧ g ∈ S

/-- The subalgebra `A_sup` of elements belonging to every `B t` with uniformly bounded norms
`sup_t ‖a‖_t < ∞`. -/
def Asup (B : ℕ → BanachStarSubalgebra) : Set C(Set.Icc (0 : ℝ) 1, ℂ) :=
  {a | ∃ hmem : ∀ t : ℕ, a ∈ (B t).subalg,
    BddAbove (Set.range fun t : ℕ => (B t).nrm ⟨a, hmem t⟩)}

/-- Negative answer to MathOverflow 58680: there exists a family of dense, holomorphically stable
Banach `*-`subalgebras of `C([0, 1], ℂ)` whose sup-norm intersection `A_sup` is dense in
`C([0, 1], ℂ)` yet fails to be stable under holomorphic functional calculus (and is not even closed
under inversion in `C([0, 1], ℂ)`). -/
theorem main :
    ∃ B : ℕ → BanachStarSubalgebra,
      (∀ t : ℕ, Dense ((B t).subalg : Set C(Set.Icc (0 : ℝ) 1, ℂ))) ∧
      (∀ t : ℕ, IsHolomorphicallyStable ((B t).subalg : Set C(Set.Icc (0 : ℝ) 1, ℂ))) ∧
      Dense (Asup B) ∧
      ¬ IsHolomorphicallyStable (Asup B) ∧
      (∃ a : C(Set.Icc (0 : ℝ) 1, ℂ), a ∈ Asup B ∧
        ∃ b : C(Set.Icc (0 : ℝ) 1, ℂ), a * b = 1 ∧ b ∉ Asup B) := by
  sorry

end OMA.S_mo_58680
