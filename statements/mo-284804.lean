import Mathlib

/-!
# A bound on reaching a residue by repeated addition

The question considers repeatedly adding a residue δ coprime to n. For any
positive modulus n, any start x and any target c in ℤ/nℤ, some k < n
satisfies x + kδ = c. In particular, every nonempty interval of residues is
reached within n steps. This establishes existence and a bound, rather than
a formula for the least such k.

Source: https://mathoverflow.net/questions/284804
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_284804

theorem main : ∀ n δ : ℕ, 0 < n → Nat.Coprime δ n →
    ∀ x c : ZMod n, ∃ k : ℕ, k < n ∧ x + (k : ZMod n) * δ = c := by sorry

end OMA.S_mo_284804