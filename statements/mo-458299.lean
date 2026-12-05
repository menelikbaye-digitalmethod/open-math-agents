import Mathlib
/-! # Is there a fast way to do this tensor power/trace operation?
https://mathoverflow.net/questions/458299
-/
namespace OMA.S_mo_458299

abbrev Tensor (M N P : ℕ) := Fin M → Fin N → Fin P → ℝ

noncomputable def cube {M N P : ℕ} (T : Tensor M N P) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, ∑ j, ∑ i, ∑ r, ∑ s, ∑ l, ∑ k,
    T a i p * T b j p * T c i q * T d j q * T a k r * T b l r * T c k s * T d l s

/-- Dot product of two columns from specified M-slices. -/
noncomputable def dot {M N P : ℕ} (T : Tensor M N P) (a c : Fin M) (p q : Fin P) : ℝ :=
  ∑ i, T a i p * T c i q

/-- For fixed a,c the P-by-P table of dots can be reused for every b,d;
other dots can be streamed without constructing the N²-by-P² matrix. -/
theorem main : ∀ (M N P : ℕ), 0 < M → 0 < N → 0 < P → ∀ T : Tensor M N P,
    cube T = ∑ a, ∑ c, ∑ b, ∑ d, (∑ p, ∑ q, dot T a c p q * dot T b d p q)^2 := by sorry
end OMA.S_mo_458299
