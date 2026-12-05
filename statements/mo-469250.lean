import Mathlib

/-!
# Gradient descent over the set of complex symmetric matrices
Source: https://mathoverflow.net/questions/469250

Use the scalar weighted sum of squared entry moduli and the real Frobenius metric.
-/
namespace OMA.S_mo_469250

variable {m n : ℕ}
noncomputable def loss (A : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ q, W i q * Complex.normSq ((A * L) i q)

noncomputable def ambient (A : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun p q => ∑ i, (2 * W i q) • (star (A i p) * (A * L) i q)

noncomputable def sym (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun p q => (G p q + G q p) / 2

noncomputable def frob (G H : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ p, ∑ q, ((G p q).re * (H p q).re + (G p q).im * (H p q).im)

theorem main : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℂ), L.IsSymm →
  let G := sym (ambient A W L)
  G.IsSymm ∧ (∀ α : ℝ, (L - α • G).IsSymm) ∧ ∀ H : Matrix (Fin n) (Fin n) ℂ, H.IsSymm →
    HasDerivAt (fun t : ℝ => loss A W (L + t • H)) (frob G H) 0 := by sorry

end OMA.S_mo_469250
