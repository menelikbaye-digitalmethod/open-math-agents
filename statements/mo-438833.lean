import Mathlib

/-!
# Summing a dense Arnoldi operation-count model

If iteration i incurs N² operations for a dense matrix-vector product and
2Ni for orthogonalization against i vectors, the accumulated count is
kN² + Nk(k−1). This is an exact identity for that stated model; it does not
model eigenvalue extraction, convergence, or establish an implementation's
full complexity.

Source: https://mathoverflow.net/questions/438833
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_438833

theorem main : ∀ (N k : ℕ),
  (∑ i ∈ Finset.range k, ((N:ℤ)^2 + 2*N*i)) =
    (k:ℤ)*N^2 + N*k*(k-1) := by sorry

end OMA.S_mo_438833