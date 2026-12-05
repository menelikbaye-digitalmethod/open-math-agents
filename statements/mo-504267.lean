import Mathlib

/-!
# Spreading out the number of irreducible components

Source: https://mathoverflow.net/questions/504267
Credit: @zarnab222-dev

To show that the number of irreducible components of the fibres of a scheme of finite type over Z
need not be eventually constant, the source gives the example: Z[x]/(x^2+1) is split and nonsplit
for infinitely many primes. Stated here: there are infinitely many primes p for which x^2 + 1 is
reducible in F_p[x] (so the fibre has two components or a double one) and infinitely many primes
p for which x^2 + 1 is irreducible in F_p[x] (one component). F_p is ZMod p.
-/

namespace OMA.S_mo_504267

open Polynomial

theorem main :
    {p : ℕ | p.Prime ∧ ¬ Irreducible (X ^ 2 + 1 : (ZMod p)[X])}.Infinite ∧
    {p : ℕ | p.Prime ∧ Irreducible (X ^ 2 + 1 : (ZMod p)[X])}.Infinite := by
  sorry

end OMA.S_mo_504267
