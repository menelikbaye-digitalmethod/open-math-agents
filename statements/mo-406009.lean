import Mathlib

/-!
# What is the group completion of the groupoid of even finite sets and even permutations?

Source: https://mathoverflow.net/questions/406009
Credit: @bry789123-star

On the way to its question the post states that, in the groupoid of finite sets
and permutations with its additive monoidal structure, the symmetry
`σ_{n,m} : n ⊕ m → m ⊕ n` has sign `(-1)^(nm)`.
The symmetry is taken in its standard form, the block swap: the bijection
`finAddFlip : Fin (n + m) ≃ Fin (m + n)` that moves the first `n` points behind the
last `m` points, read as a permutation of `Fin (n + m)` through the identity
identification `Fin (m + n) = Fin (n + m)`.
The post's actual question (the group completion of the even part) is not stated here.
-/

namespace OMA.S_mo_406009

theorem main : ∀ n m : ℕ,
    Equiv.Perm.sign
      ((finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans (finCongr (Nat.add_comm m n)))
      = (-1 : ℤˣ) ^ (n * m) := by
  sorry

end OMA.S_mo_406009
