import Mathlib

/-! # Lattice Sieving in Number Field Sieve
Source: https://mathoverflow.net/questions/272637
-/
namespace OMA.S_mo_272637

noncomputable def point (L : Submodule ℤ (ℤ × ℤ)) (V : Module.Basis (Fin 2) ℤ L) (c d : ℤ) : ℤ × ℤ :=
  c • (V 0 : ℤ × ℤ) + d • (V 1 : ℤ × ℤ)

def array (L : Submodule ℤ (ℤ × ℤ)) (V : Module.Basis (Fin 2) ℤ L) (C D : ℤ) : Set (ℤ × ℤ) :=
  {p | ∃ c d : ℤ, -C ≤ c ∧ c ≤ C ∧ 1 ≤ d ∧ d ≤ D ∧ point L V c d = p}

def smooth (B : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n.natAbs → p ≤ B

/-- Homogenization of X² - (3k+1)X + 3+3k, with simple root 0 modulo 3. -/
def normForm (k a b : ℤ) := a^2 - (3*k+1)*a*b + (3+3*k)*b^2

/-- All window sizes preserve membership, and any finite target with positive row
coordinates can be covered. At fixed smoothness bounds, coverage is exactly a
coordinate test. No rectangle guarantees all smooth pairs in general: for the
special-3 lattice a ≡ 0 mod 3, reduced basis ((0,1),(3,0)), the last clause
constructs a missed primitive pair even at fixed smoothness bound 3 on both sides.
Here the linear form is a-mb, with m a root of the quadratic modulo N. -/
theorem main : (∀ (L : Submodule ℤ (ℤ × ℤ)) (V : Module.Basis (Fin 2) ℤ L),
    (∀ c d : ℤ, point L V c d ∈ L) ∧
    (∀ T : Finset L, (∀ x ∈ T, 1 ≤ V.repr x 1) → ∃ C D : ℤ, 1 ≤ D ∧ D < C ∧ ∀ x ∈ T, (x : ℤ × ℤ) ∈ array L V C D) ∧
    ∀ (C D : ℤ) (r a : (ℤ × ℤ) → ℤ) (R A : ℕ) (x : L), smooth R (r x) → smooth A (a x) →
      ((x : ℤ × ℤ) ∉ array L V C D ↔ V.repr x 0 < -C ∨ C < V.repr x 0 ∨ V.repr x 1 < 1 ∨ D < V.repr x 1)) ∧
    ∀ C D : ℤ, 1 ≤ D → D < C → ∃ k m N a b : ℤ, 1 < N ∧ N ∣ normForm k m 1 ∧ 3 ∣ a ∧ IsCoprime a b ∧
      smooth 3 (a-m*b) ∧ smooth 3 (normForm k a b) ∧
      ¬ ∃ c d : ℤ, -C ≤ c ∧ c ≤ C ∧ 1 ≤ d ∧ d ≤ D ∧ (3*d,c) = (a,b) := by sorry

end OMA.S_mo_272637
