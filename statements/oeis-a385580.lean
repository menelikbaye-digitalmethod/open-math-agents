import Mathlib

/-!
# OEIS A385580: partitions of an n X n X n cube into four noncongruent cuboids of distinct volumes

Source: https://oeis.org/A385580
Credit: Sudharsan Rajendiran

A385580(n) is the number of ways to partition an `n X n X n` cube into four noncongruent cuboids
of different volumes; A384311(n) is the number of ways to partition it into four noncongruent
cuboids (without the volume condition). The entry conjectures `a(p) = A384311(p)` for every prime
`p`. We state this.

Conventions (following the alternative description in both entries): a cuboid shape is an
unordered triple of positive side lengths, represented as a `Multiset ℕ` of size 3. A split
replaces one shape by two, cutting one of its sides `a` into `r` and `a - r` with `0 < r < a`.
A way is a set of four distinct shapes that is reachable from the single shape `{n, n, n}` by
splits (three splits are needed to reach four pieces). For A385580 the four volumes (products of
the sides) must also be distinct. A brute-force computation of these definitions reproduces
A385580(1..11) and A384311(1..11).
-/

namespace OMA.S_oeis_a385580

/-- One split step on a multiset of cuboid shapes. -/
def Step (M N : Multiset (Multiset ℕ)) : Prop :=
  ∃ P ∈ M, ∃ a ∈ P, ∃ r : ℕ, 0 < r ∧ r < a ∧
    N = (M.erase P) + {(P.erase a).cons r, (P.erase a).cons (a - r)}

/-- The sets of four distinct shapes reachable from the cube `{n, n, n}`. -/
def Ways (n : ℕ) : Set (Finset (Multiset ℕ)) :=
  {S | S.card = 4 ∧ Relation.ReflTransGen Step {{n, n, n}} S.val}

/-- A384311(n): partitions of the cube into four noncongruent cuboids. -/
noncomputable def A384311 (n : ℕ) : ℕ := (Ways n).ncard

/-- A385580(n): such partitions whose four cuboids have distinct volumes. -/
noncomputable def A385580 (n : ℕ) : ℕ :=
  {S | S ∈ Ways n ∧ Set.InjOn (fun P : Multiset ℕ => P.prod) (S : Set (Multiset ℕ))}.ncard

theorem main : ∀ p : ℕ, p.Prime → A385580 p = A384311 p := by
  sorry

end OMA.S_oeis_a385580
