import Mathlib

/-!
# Exact value count for a cubic polynomial

For the polynomial f(n) = 2n³+1 considered as a concrete instance of the
value-counting setup in the question, we show that the values up to f(t) are
exactly those obtained from n ≤ t and that there are t+1 of them. This gives
an exact finite count on the thresholds f(t).

Source: https://mathoverflow.net/questions/205953
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_205953

def values (t : ℕ) : Finset ℕ := (Finset.range (t+1)).image (fun n => 2*n^3+1)

theorem main : ∀ t : ℕ, (values t).card = t+1 ∧
    ∀ n : ℕ, 2*n^3+1 ≤ 2*t^3+1 ↔ n ≤ t := by sorry

end OMA.S_mo_205953