import Mathlib

/-!
# How hard is recognizing a permutation that is a square for the shift product?

Source: https://mathoverflow.net/questions/219089
Credit: @marcusbuffett

Compose the input with the index shift, then test whether the resulting
permutation has an ordinary square root. The ordinary test traverses the
cycles and checks that each even cycle length occurs an even number of
times. Odd cycles can be rooted individually, and equal-length even cycles
can be interleaved in pairs. The reduction adds a single composition,
and the root is converted back by composing with the inverse shift.
-/

namespace OMA.S_mo_219089

/-- The shift of indices by k modulo n. -/
def indexShift (n k : ℕ) : Equiv.Perm (ZMod n) :=
  Equiv.addRight (k : ZMod n)

/-- The shift product uses the shifted permutation as the outer map. -/
def shiftProduct {n : ℕ} (k : ℕ) (p : Equiv.Perm (ZMod n)) : Equiv.Perm (ZMod n) :=
  p * indexShift n k * p

theorem main :
    ∀ (n k : ℕ), 0 < k → k < n → ∀ p : Equiv.Perm (ZMod n),
      ∃ e : {q : Equiv.Perm (ZMod n) // shiftProduct k q = p} ≃
          {r : Equiv.Perm (ZMod n) // r ^ 2 = p * indexShift n k},
        (∀ q, (e q).val = q.val * indexShift n k) ∧
        (∀ r, (e.symm r).val = r.val * (indexShift n k)⁻¹) := by
  sorry

end OMA.S_mo_219089
