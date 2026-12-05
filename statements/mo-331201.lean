import Mathlib

/-! Trying to understand why Eisenstein series is well defined
https://mathoverflow.net/questions/331201 -/
namespace OMA.S_mo_331201

open NumberField

/-- Abstract Iwasawa data: G and A are the rational and adelic point groups,
B is the adelic parabolic. The character modulus on B is pulled back from
its Levi quotient. On rational points its value is the product of the local
absolute values of a rational character. H records all character pairings. -/
theorem main : ∀ (G A : Type*) [Group G] [Group A] (i : G →* A)
    (P : Subgroup G) (B K : Subgroup A) (j : P →* B)
    (hj : ∀ p : P, (j p : A) = i p)
    (iw : ∀ a : A, ∃ b : B, ∃ k : K, a = (b : A) * k)
    (X : Type*) (χ : X → P →* ℚˣ) (normχ : X → B →* ℝ)
    (rat : ∀ c p, normχ c (j p) =
      (∏ w : InfinitePlace ℚ, w (χ c p : ℚ) ^ w.mult) * ∏ᶠ w : FinitePlace ℚ, w (χ c p : ℚ))
    (H : A → X → ℝ) (height : ∀ (b : B) (k : K) c, H ((b : A) * k) c = Real.log (normχ c b))
    (pairing : (X → ℝ) → ℝ) (x : A),
    ∃! F : Quotient (QuotientGroup.rightRel P) → ℝ, ∀ g : G,
      F (Quotient.mk (QuotientGroup.rightRel P) g) = Real.exp (pairing (H (i g * x))) := by sorry
end OMA.S_mo_331201
