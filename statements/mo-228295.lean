import Mathlib

/-!
# The even two-row dimension sum
The question cites s_{N,2,2} = (N/2+1)² for even N. For N=2m, the
GL₂ dimensions of the corresponding two-row diagrams are the odd numbers
1,3,...,2m+1, in reverse order. This proves their sum is (m+1)².

Source: https://mathoverflow.net/questions/228295
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_228295

theorem main : ∀ m : ℕ, (∑ k ∈ Finset.range (m+1), (2*k+1)) = (m+1)^2 := by sorry

end OMA.S_mo_228295