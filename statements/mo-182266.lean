import Mathlib

/-!
# Upper bound for the number of cyclic difference sets of a given order

Source: https://mathoverflow.net/questions/182266
Credit: @harryxo

The problem asks for nontrivial upper bounds on the number of cyclic difference sets,
including the count $N_{v,n}$ of difference sets of order $n$ in $\mathbb Z/v\mathbb Z$.

Formalization notes

* A subset of the cyclic group of positive order $v$ is a finset of `ZMod v`.
  Distinct subsets are counted individually, including translates.
* For a residue $b$, the ordered pairs with difference $b$ have the form $(a+b,a)$.
  Hence counting those pairs amounts to counting $a$ in the subset for which $a+b$
  also belongs to the subset.
* For a set of size $k$, order $n$ means that the required multiplicity of each nonzero
  difference is $k-n$, with $n\le k$.
* `main` gives the bound $N_{v,n}\le 2\binom{v}{2n}$ when $v>1$. For the group of
  order one it uses the bound of two subsets, since this group has no nonzero difference.
-/

namespace OMA.S_mo_182266

def differenceCount {v : ℕ} (D : Finset (ZMod v)) (b : ZMod v) : ℕ :=
  (D.filter fun a => a + b ∈ D).card

def ofOrder (v n : ℕ) [NeZero v] : Finset (Finset (ZMod v)) :=
  Finset.univ.filter fun D =>
    n ≤ D.card ∧ ∀ b : ZMod v, b ≠ 0 → differenceCount D b = D.card - n

theorem main : ∀ (v n : ℕ) [NeZero v],
    (ofOrder v n).card ≤ if v = 1 then 2 else 2 * v.choose (2 * n) := by
  sorry

end OMA.S_mo_182266
