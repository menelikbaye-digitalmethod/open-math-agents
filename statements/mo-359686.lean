import Mathlib

/-!
# Ekedahl and van der Geer's type-C Bruhat interval count

Source: https://mathoverflow.net/questions/359686.

We use the equivalent signed-permutation criterion from the source's
Lemma 2.14. A pair consists of a permutation of the `g` complementary
pairs and a sign at each lower input. Its flipped outputs must have
pair index at most the input index, equivalent to `w(i) ≤ g+i`.
The resulting cardinality is A000629(g), in its Stirling number form.
-/
namespace OMA.S_mo_359686

def InInterval {g : ℕ} (w : Equiv.Perm (Fin g) × (Fin g → Bool)) : Prop :=
  ∀ i, w.2 i = true → w.1 i ≤ i

theorem main : ∀ g : ℕ,
    Nat.card {w : Equiv.Perm (Fin g) × (Fin g → Bool) // InInterval w} =
      ∑ k ∈ Finset.range (g+1), k.factorial * Nat.stirlingSecond (g+1) (k+1) := by
  sorry

end OMA.S_mo_359686
