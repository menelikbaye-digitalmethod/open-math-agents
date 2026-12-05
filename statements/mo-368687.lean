import Mathlib

/-!
# Distributive lattices with periodic Coxeter matrix (Question 2: the case r = 11)

Source: https://mathoverflow.net/questions/368687
Credit: @isaiahadams7

The post asks:
'Let $L$ be a finite distributive lattice and $U$ its incidence matrix with entries $u_{i,j}=1$ iff $i \leq j$ and
$u_{i,j}=0$ else. Then $U^{-1}$ is the Moebius matrix of $L$ and $C_L:=- U^{-1} U^{T}$ is the Coxeter matrix of $L$.
Question: For which $L$ is the Coxeter matrix periodic, that is $C_L^n$ is the identity matrix for some $n$?
Call such a lattice (or its incidence algebra) periodic. For example any divisor lattice (products of chains) is
periodic. For distributive lattices on $r \geq 2$ points, the number of periodic distributive lattices starts with
1,1,2,3,5,7,11,8,15 for $r \leq 10$ and oeis finds this : https://oeis.org/A053724 .
Question: Is this still true for $r=11$?'

`main` states that the number of isomorphism classes of periodic distributive lattices on 11 points is not 16,
where 16 is the term of OEIS A053724 that continues the quoted match at r = 11. The first question (for which L is
the Coxeter matrix periodic) and the third question (free distributive lattices) are NOT covered.

Reading choices:
* A distributive lattice on r points is a term of `DistribLattice (Fin r)`: a distributive lattice structure on the
  fixed carrier `Fin r` (the structure is arbitrary and unrelated to the usual order of `Fin r`). Every
  distributive lattice with r elements is isomorphic to one of these.
* The number of periodic distributive lattices is read as the number of isomorphism classes (the post's counts
  1,1,2,3,5,... are counts up to isomorphism). Two structures are isomorphic when some permutation of `Fin r`
  carries one order relation to the other; the count is `Nat.card` of the quotient by this equivalence. The
  quotient is finite, so `Nat.card` is the true count and not a junk value.
* The incidence matrix has entries in the rationals, with entry 1 at (i, j) iff i is below or equal to j in the
  lattice order, and 0 otherwise. It is unitriangular after reordering, so the Mathlib matrix inverse is its true
  inverse. The Coxeter matrix is `-(U⁻¹ * Uᵀ)`.
* Periodic means `C ^ n = 1` for some POSITIVE n (n = 0 would make every lattice periodic).
* 'Is this still true for r = 11' is read as: does the number of periodic distributive lattices on 11 points
  equal the corresponding term of OEIS A053724. A053724 is the number of 7-core partitions of n, with offset 0
  and terms 1, 1, 2, 3, 5, 7, 11, 8, 15, 16, 21, ... The post matches r = 2, ..., 10 with n = 0, ..., 8, so
  r = 11 corresponds to n = 9, whose term is 16. The value 16 is written as a literal.
* The answer is read as no: `main` is the claim that the number of periodic distributive lattices on 11 points
  is not 16.

Disclosure: there are no answers on the page as of the dump. A comment by Martin Rubey reports that the sequence
begins with 1,1,2,3,5,7,11,8,15,19 (periodicity checked with an upper bound of 1000), that is, 19 periodic
lattices for r = 11, which is not in the OEIS; the asker accepts this in a reply.
-/

open Matrix

namespace OMA.S_mo_368687

/-- The incidence matrix `U` of a lattice structure `L` on `Fin r`, with rational entries:
the entry at `(i, j)` is `1` if `i` is below or equal to `j` in the order of `L`, and `0` otherwise. -/
noncomputable def incidence (r : ℕ) (L : DistribLattice (Fin r)) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => by
    classical
    exact if L.le i j then 1 else 0

/-- The Coxeter matrix `C = -(U⁻¹ * Uᵀ)` of a lattice structure `L` on `Fin r`. -/
noncomputable def coxeter (r : ℕ) (L : DistribLattice (Fin r)) : Matrix (Fin r) (Fin r) ℚ :=
  -((incidence r L)⁻¹ * (incidence r L)ᵀ)

/-- A lattice structure is periodic if some positive power of its Coxeter matrix is the identity matrix. -/
def IsPeriodic (r : ℕ) (L : DistribLattice (Fin r)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ coxeter r L ^ n = 1

/-- Isomorphism of periodic distributive lattice structures on `Fin r`: some permutation of `Fin r`
carries the order relation of the first structure to the order relation of the second. -/
def isoSetoid (r : ℕ) : Setoid {L : DistribLattice (Fin r) // IsPeriodic r L} where
  r L₁ L₂ := ∃ e : Equiv.Perm (Fin r), ∀ i j, L₁.1.le i j ↔ L₂.1.le (e i) (e j)
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
      symm := fun ⟨e, he⟩ => ⟨e.symm, fun i j => by
        have h := he (e.symm i) (e.symm j)
        simp only [Equiv.apply_symm_apply] at h
        exact h.symm⟩
      trans := fun ⟨e, he⟩ ⟨f, hf⟩ => ⟨e.trans f, fun i j => (he i j).trans (hf (e i) (e j))⟩ }

/-- The number of periodic distributive lattices on `r` points, counted up to isomorphism. -/
noncomputable def periodicCount (r : ℕ) : ℕ :=
  Nat.card (Quotient (isoSetoid r))

/-- The number of periodic distributive lattices on 11 points (up to isomorphism) is not 16, the term of
OEIS A053724 that would continue the match observed in the post for 2 ≤ r ≤ 10. -/
theorem main : periodicCount 11 ≠ 16 := by
  sorry

end OMA.S_mo_368687
