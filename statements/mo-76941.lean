import Mathlib
/-! # Red-black ordering on a periodic grid
For a periodic one-dimensional grid with n distinct points, the usual parity
coloring gives opposite colors to every neighboring pair, including the wrap
edge, exactly when n is even. This resolves the parity issue for that coloring.
Source: https://mathoverflow.net/questions/76941
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_76941
theorem main : ∀ n : ℕ, 0 < n →
  ((∀ i : ℕ, i < n → i % 2 ≠ ((i+1) % n) % 2) ↔ n % 2 = 0) := by sorry
end OMA.S_mo_76941