import OMAReductions.R_OeisA34693_exists_k_R1
import Mathlib
/-!
# A034693, step `OeisA34693.exists_k.R1.H2`: split at `n = 5000`
* `H1`: `n ≤ 5000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 5000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA34693_exists_k_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 2000 < n → n ≤ 5000 →
    ∃ k < n, (n * k + 1).Prime

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → 5000 < n →
    ∃ k < n, (n * k + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 5000
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA34693_exists_k_R1_H2_R1
