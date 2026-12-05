import Mathlib
/-! # Levelset of band limited function
https://mathoverflow.net/questions/56436

Finite periodic grid version. The prescribed list `k` specifies the `m` allowed
frequency vectors (in particular it can list the chosen lowest modes).
We use real sine and cosine quadratures for each mode. The test has no
level parameter: its rows are differences of Fourier feature vectors.
-/
namespace OMA.S_mo_56436

abbrev Grid (N : ℕ) := Fin N × Fin N

noncomputable def phase {N : ℕ} (k : ℤ × ℤ) (p : Grid N) : ℝ :=
  2 * Real.pi * ((k.1 : ℝ) * (p.1.val : ℝ) + (k.2 : ℝ) * (p.2.val : ℝ)) / N

noncomputable def synthesis {N m : ℕ} (k : Fin m → ℤ × ℤ)
    (a b : Fin m → ℝ) (p : Grid N) : ℝ :=
  ∑ j, (a j * Real.cos (phase (k j) p) + b j * Real.sin (phase (k j) p))

theorem main : ∀ (N m : ℕ), 0 < N → 0 < m → ∀ (k : Fin m → ℤ × ℤ) (S : Finset (Grid N)),
    (∃ (f : Grid N → ℝ) (t : ℝ), (∃ a b, f = synthesis k a b) ∧
      ∀ p, p ∈ S ↔ f p ≤ t) ↔
    ∃ (a b : Fin m → ℝ), ∀ p ∈ S, ∀ q : Grid N, q ∉ S →
      0 < ∑ j, (a j * (Real.cos (phase (k j) q) - Real.cos (phase (k j) p)) +
               b j * (Real.sin (phase (k j) q) - Real.sin (phase (k j) p))) := by sorry

end OMA.S_mo_56436
