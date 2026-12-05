import Mathlib
/-!
# Self-intersection in the Picard–Lefschetz formula
The question compares the map T(x)=x+(x,δ)δ with reflections and
mentions a (−1)-curve as δ. If δ itself has self-intersection −1, T
annihilates it and cannot be a reflection. For self-intersection −2,
the same formula instead sends δ to −δ. This isolates the distinction
between curve classes and the roots used in the comparison.
Source: https://mathoverflow.net/questions/337620
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_337620

def transform {V : Type} [AddCommGroup V] (b : V →ₗ[ℤ] V →ₗ[ℤ] ℤ) (d x : V) : V :=
  x + (b x d) • d

theorem main : ∀ (V : Type) [AddCommGroup V] (b : V →ₗ[ℤ] V →ₗ[ℤ] ℤ) (d : V),
  (d ≠ 0 → b d d = -1 → transform b d d = 0 ∧ ¬ Function.Injective (transform b d)) ∧
  (b d d = -2 → transform b d d = -d) := by sorry
end OMA.S_mo_337620