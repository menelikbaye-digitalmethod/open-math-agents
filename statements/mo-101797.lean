import Mathlib

/-! # Direct Image of Symmetric Differentials for Cyclic Covers
Source: https://mathoverflow.net/questions/101797
-/
namespace OMA.S_mo_101797
/-- Local membership in the pushforward inside the logarithmic pushforward in every symmetric degree. In adapted coordinates `b,y` with branch equation `b`, the cover has basis `1,t` with `t²=b`. The tuple `c` gives coefficients of `(db/b)^i (dy)^(m-i)` in that basis, in the local frames of `𝒪` and `ℒ⁻¹`. The ordinary basis `(2 dt)^i (dy)^(m-i)` maps to `t^i` times the log basis. Thus the left side is the image of regular symmetric tensors and the right describes its two eigensheaves by base coefficient ideals. These tests describe subsheaves of the canonical log ambient bundle, not a global splitting by coordinate monomials. -/
theorem main : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (b : A) (t : B) (e : (A × A) ≃ B),
    (∀ p : A × A, e p = algebraMap A B p.1 + t * algebraMap A B p.2) →
    t ^ 2 = algebraMap A B b →
    ∀ (m : ℕ) (c : Fin (m + 1) → A × A),
      (∃ a : Fin (m + 1) → B, ∀ i : Fin (m+1), t ^ (i : ℕ) * a i = e (c i)) ↔
      (∀ i : Fin (m+1), b ^ (((i : ℕ) + 1) / 2) ∣ (c i).1 ∧ b ^ ((i : ℕ) / 2) ∣ (c i).2) := by sorry
end OMA.S_mo_101797
