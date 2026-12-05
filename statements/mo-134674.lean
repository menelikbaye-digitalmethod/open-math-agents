import Mathlib

/-!
# Pebody's unavoidable array

Source: https://mathoverflow.net/questions/134674 (Douglas S. Stones).
Credit: @MattGaiser

For a positive order n, put k = floor(n/3)+1. Rows, columns, and symbols
are partitioned into the first k, the next k, and the remaining elements.
The source's three diagonal blocks forbid exactly the corresponding symbol
classes. A Latin square is a function whose rows and columns are injective;
on the finite set Fin n these conditions say each is a permutation. The
conclusion is that some cell contains one of its forbidden symbols. For n=1,
the first block contains the only cell; for n>=2 the three blocks have the
sizes described in the question.
-/

namespace OMA.S_mo_134674

def block {n : ℕ} (x : Fin n) : Fin 3 :=
  if x.val < n / 3 + 1 then 0 else if x.val < 2 * (n / 3 + 1) then 1 else 2

theorem main : ∀ (n : ℕ), 0 < n → ∀ L : Fin n → Fin n → Fin n,
    (∀ i, Function.Injective (L i)) →
    (∀ j, Function.Injective (fun i => L i j)) →
    ∃ i j, block i = block j ∧ block j = block (L i j) := by
  sorry

end OMA.S_mo_134674
