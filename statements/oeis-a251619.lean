import Mathlib

/-!
# OEIS A251619: smallest prime factor of the smallest multiple of prime(n) in A098550

Source: https://oeis.org/A251619

Credit: @max-otc

Claim: for n > 2, a(n) = 2 or a(n) = 3; and for n > 25, a(n) = 2.
Conventions: offset 1. A098550 (Yellowstone permutation) is Y 1 = 1, Y 2 = 2, Y 3 = 3, then the smallest
unused number coprime to Y(n-1) and not coprime to Y(n-2). a(n) is the smallest prime factor of the
first term of Y (in index order) divisible by prime(n), where prime(n) = Nat.nth Nat.Prime (n-1).
Both conjectures are stated as a conjunction.
-/

namespace OMA.S_oeis_a251619

/-- One step: given the reversed list of earlier terms (most recent first), the next term. -/
noncomputable def yStep (l : List ℕ) : ℕ :=
  if l.length < 3 then l.length + 1
  else sInf {m : ℕ | m ∉ l ∧ Nat.Coprime m l.headI ∧ ¬ Nat.Coprime m l.tail.headI}

/-- Reversed list of the first k terms of the Yellowstone sequence. -/
noncomputable def yl : ℕ → List ℕ
  | 0 => []
  | k + 1 => yStep (yl k) :: yl k

/-- A098550 (offset 1): the Yellowstone permutation. -/
noncomputable def Y (n : ℕ) : ℕ := (yl n).headI

/-- Index of the first term of Y divisible by prime(n). -/
noncomputable def idx (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ Nat.nth Nat.Prime (n - 1) ∣ Y k}

/-- A251619 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.minFac (Y (idx n))

theorem main : (∀ n : ℕ, 2 < n → a n = 2 ∨ a n = 3) ∧ (∀ n : ℕ, 25 < n → a n = 2) := by
  sorry

end OMA.S_oeis_a251619
