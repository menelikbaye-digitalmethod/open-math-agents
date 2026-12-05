import Mathlib

/-!
# Versions of Helly's Theorem for Unbounded Parallelpipeds

Source: https://mathoverflow.net/questions/100880 (Cordyceps, 28 June 2012).
Credit: @MattGaiser

The source asks whether n strips at a time having representatives of the residue classes
forces all strips to have them. Its displayed notation for a residue class is ambiguous;
we follow the stated Frobenius-splitting context, where each intersection must represent
every class of `(1/q)ℤ^n / ℤ^n`.
The assertion is stated for arbitrary collections of primitive lattice vectors, with repeated
entries allowed in a tuple. The negative answer is stated below. Multiplication by q converts
representatives into integer vectors `r + q*z`, preserving the strict strip inequality.
Primitivity is the standard Bézout condition that the coordinates generate the unit ideal.
-/

namespace OMA.S_mo_100880

def Primitive {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∃ c : Fin n → ℤ, ∑ j, c j * v j = 1

def Satisfies {n q : ℕ} (v r z : Fin n → ℤ) : Prop :=
  |∑ j, v j * (r j + (q : ℤ) * z j)| < (q : ℤ)

theorem main :
    ¬ ∀ (n q : ℕ), 2 ≤ q → ∀ (ι : Type) (v : ι → Fin n → ℤ),
      (∀ i, Primitive (v i)) →
      (∀ (σ : Fin n → ι) (r : Fin n → ℤ), ∃ z : Fin n → ℤ,
        ∀ j, Satisfies (q := q) (v (σ j)) r z) →
      ∀ r : Fin n → ℤ, ∃ z : Fin n → ℤ, ∀ i, Satisfies (q := q) (v i) r z := by
  sorry

end OMA.S_mo_100880
