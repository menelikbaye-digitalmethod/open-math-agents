import Mathlib

/-!
# Tamari lattices and lattices of inflationary order preserving maps

Source: https://mathoverflow.net/questions/480418
Credit: @zarnab222-dev

The source defines the Tamari lattice T_n as the maps f on {1,...,n} with i <= f(i) and
(i <= j <= f(i) implies f(j) <= f(i)), and D_n as the maps with i <= f(i) and (i <= j <= f(i) implies
f(i) <= f(j)), both ordered valuewise, and asserts that D_n has the same number of elements as T_n and
that it is always distributive. This states both assertions; the equal count is stated for n <= 5 only,
distributivity for every n (D_n with the valuewise order carries a distributive lattice structure).
The set {1,...,n} is modelled as Fin n, with its usual order.
-/

namespace OMA.S_mo_480418

/-- The Tamari lattice T_n, as a set of maps. -/
def Tset (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (fun f => (∀ i, i ≤ f i) ∧ ∀ i j, i ≤ j → j ≤ f i → f j ≤ f i)

/-- The lattice D_n of inflationary order preserving maps, in the source's form. -/
def Dset (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (fun f => (∀ i, i ≤ f i) ∧ ∀ i j, i ≤ j → j ≤ f i → f i ≤ f j)

theorem main : (∀ n ≤ 5, (Tset n).card = (Dset n).card) ∧
    ∀ n : ℕ, ∃ L : DistribLattice {f : Fin n → Fin n // f ∈ Dset n},
      ∀ f g : {f : Fin n → Fin n // f ∈ Dset n}, L.le f g ↔ ∀ i, f.1 i ≤ g.1 i := by
  sorry

end OMA.S_mo_480418
