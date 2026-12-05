import Mathlib

/-! # Can the Weyl orbits of fundamental weights tell us the Cartan matrix?
https://mathoverflow.net/questions/320840

Use fundamental-weight coordinates. Row `i` of `A` consists of the simple root
αᵢ's coordinates (Cartan pairings with the simple coroots). Thus the simple
reflection sends x to x − xᵢ αᵢ. We give an orbit-only formula for each entry,
valid whenever the fundamental-weight orbits are finite.
-/
namespace OMA.S_mo_320840

def simpleReflection {n : ℕ} (A : Fin n → Fin n → ℚ) (i : Fin n) (x : Fin n → ℚ) : Fin n → ℚ := fun j => x j - x i * A i j

def orbit {n : ℕ} (A : Fin n → Fin n → ℚ) (i : Fin n) : Set (Fin n → ℚ) :=
  {x | Relation.ReflTransGen (fun u v => ∃ k, v = simpleReflection A k u) (Pi.single i 1) x}

theorem main : ∀ (n : ℕ) (A : Fin n → Fin n → ℚ), (∀ i, A i i = 2) →
    ∀ (O : Fin n → Finset (Fin n → ℚ)), (∀ i, (O i : Set _) = orbit A i) →
    ∀ i j, A i j = (2 * ∑ x ∈ O i, x i * x j) / (∑ x ∈ O i, (x i)^2) := by sorry

end OMA.S_mo_320840
