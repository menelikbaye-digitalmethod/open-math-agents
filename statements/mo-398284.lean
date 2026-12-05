import Mathlib

/-!
# Reduction of units of a maximal order at split primes

Source: https://mathoverflow.net/questions/398284
Credit: @Venkat-RJ

The source asks, in particular, whether the reduction of the units of a
maximal order in a rational central simple algebra eventually avoids every
Borel subgroup at split primes. Only degrees at least two are considered,
since the degree-one split case is already mentioned in the question.

An order is a full finitely generated integral lattice which is a unital
subring. A choice of integral split reduction at p is expressed by a
surjective ring map from that order to the full matrix algebra over the
residue field whose kernel is p times the order. For a maximal order these
are precisely the presentations of its split residue algebra. Quantifying
over all such maps includes every change of local basis. The Borel of upper
triangular matrices is thus sufficient. The other part of the source asks
whether the image is determined up to conjugacy by the Brauer invariants.
-/

namespace OMA.S_mo_398284

def IsFullOrder {A : Type} [Ring A] [Algebra ℚ A] (O : Subalgebra ℤ A) : Prop :=
  Module.Finite ℤ O ∧ Submodule.span ℚ (O : Set A) = ⊤

def IsMaxOrder {A : Type} [Ring A] [Algebra ℚ A] (O : Subalgebra ℤ A) : Prop :=
  IsFullOrder O ∧ ∀ O' : Subalgebra ℤ A, IsFullOrder O' → O ≤ O' → O' = O

def SplitReduction {A : Type} [Ring A] (O : Subalgebra ℤ A) (p n : ℕ)
    (ρ : O →+* Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  Function.Surjective ρ ∧ ∀ x : O, ρ x = 0 ↔ ∃ y : O, x = (p : O)*y

theorem main : ∀ (n : ℕ), 2 ≤ n →
    ∀ (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] [IsSimpleRing A],
    (∀ a : A, (∀ x : A, Commute a x) → ∃ q : ℚ, a = algebraMap ℚ A q) →
    Module.finrank ℚ A = n^2 →
    ∀ (O : Subalgebra ℤ A), IsMaxOrder O → ∃ N : ℕ,
      ∀ (p : ℕ), p.Prime → N < p → ∀ ρ : O →+* Matrix (Fin n) (Fin n) (ZMod p),
        SplitReduction O p n ρ →
        ∃ u : Oˣ, ∃ i j : Fin n, j < i ∧ ρ (u : O) i j ≠ 0 := by
  sorry

end OMA.S_mo_398284
