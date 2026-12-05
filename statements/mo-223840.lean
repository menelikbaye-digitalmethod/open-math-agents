import Mathlib

namespace OMA.S_mo_223840

/-- https://mathoverflow.net/questions/223840
The structure constants of any associative finite-rank based ring give
its left regular integer-matrix representation: matrix Mᵢ has entries
(Mᵢ)ₘₗ=Nᵢₗᵐ, and MᵢMⱼ=∑ₖNᵢⱼᵏMₖ. This constructs a canonical
representation; it does not classify its irreducible constituents. -/
theorem main : ∀ (n : ℕ) (N : Fin n → Fin n → Fin n → ℤ) (ha : ∀ i j l m, (∑ k, N i j k * N k l m) = ∑ k, N j l k * N i k m),
    let M : Fin n → Matrix (Fin n) (Fin n) ℤ := fun i row col => N i col row
    ∀ i j, M i * M j = ∑ k, N i j k • M k := by
  sorry

end OMA.S_mo_223840
