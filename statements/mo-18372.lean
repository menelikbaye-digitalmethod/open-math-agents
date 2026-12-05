import Mathlib

/-!
# Algebraic Kneser conjecture?

Source: https://mathoverflow.net/questions/18372
Credit: @zarnab222-dev

Recalling the Kneser conjecture (Lovasz theorem) for colourings of the k-subsets of a
(2k+d)-set M, d >= 1, by d+1 colours, the source notes: (easy to see that for d+2 colors it does
not hold, say, if M = {1,2,...,2k+d}, then color K to color i in {1,...,d+1} if min K = i and
color K to color d+2 if min K > d+1). That claim is stated here: under this colouring with d+2
colours, no two distinct disjoint k-subsets get the same colour. The set M is modelled as
Fin (2k+d), the element x standing for x + 1, so min K = i means that the least element of K
has value i - 1; the colour of the empty set (relevant only for k = 0) is set to d+2.
-/

namespace OMA.S_mo_18372

/-- The colouring of the source: colour i if min K = i <= d+1, colour d+2 otherwise. -/
def col {k d : ℕ} (K : Finset (Fin (2 * k + d))) : ℕ :=
  if h : K.Nonempty then
    (if (K.min' h).val + 1 ≤ d + 1 then (K.min' h).val + 1 else d + 2)
  else d + 2

theorem main : ∀ k d : ℕ, 1 ≤ d → ∀ A B : Finset (Fin (2 * k + d)),
    A.card = k → B.card = k → Disjoint A B → A ≠ B → col A ≠ col B := by
  sorry

end OMA.S_mo_18372
