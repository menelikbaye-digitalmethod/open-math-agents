import Mathlib
/-! # Injective map between tensor products of two irreducible sl modules
Source: https://mathoverflow.net/questions/344821

The combinatorial formulation uses the multiplicity-free vertical-strip Pieri
rule. `pieri N a b c` lists the column heights of constituents of the product
of the two-column shape (b,a) with the column (c). `tableaux` counts semistandard
tableaux with alphabet of size N, hence the dimensions of those constituents.
The excess constituents are exactly those whose second column has height b.
-/
namespace OMA.S_mo_344821
abbrev Diagram (N : ℕ) := Fin (N+1) × Fin (N+1) × Fin (N+1)
def pieri (N a b c : ℕ) : Finset (Diagram N) :=
  Finset.univ.filter fun d => b ≤ d.1.val ∧ d.2.1.val ≤ b ∧
    a ≤ d.2.1.val ∧ d.2.2.val ≤ a ∧
    d.1.val + d.2.1.val + d.2.2.val = a+b+c
def tableaux {N : ℕ} (d : Diagram N) : Finset (Fin 3 × Fin N → Fin N) :=
  Finset.univ.filter fun t =>
    (∀ j r s, r < s → s.val < (![d.1.val,d.2.1.val,d.2.2.val] : Fin 3 → ℕ) j → t (j,r) < t (j,s)) ∧
    (∀ j k r, j < k → r.val < (![d.1.val,d.2.1.val,d.2.2.val] : Fin 3 → ℕ) k → t (j,r) ≤ t (k,r)) ∧
    (∀ j r, (![d.1.val,d.2.1.val,d.2.2.val] : Fin 3 → ℕ) j ≤ r.val → (t (j,r)).val = 0)
theorem main : ∀ (N a b c : ℕ), 0 < a → a < b → b < c → c < N →
  let S := pieri N a (b-1) (c+1)
  let T := pieri N a b c
  let E := T.filter (fun d => d.2.1.val = b)
  S ⊆ T ∧ T \ S = E ∧
    (∑ d ∈ S, ((tableaux d).card : ℤ)) - (∑ d ∈ T, ((tableaux d).card : ℤ)) =
      -(∑ d ∈ E, ((tableaux d).card : ℤ)) := by sorry
end OMA.S_mo_344821
