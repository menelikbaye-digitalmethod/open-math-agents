import Mathlib

/-!
# Integers u with u and u⁴ - 1 both units in the p-adic integers

Title of the post: 'Structure of $\bigwedge^{2}_{\mathbb{Z}}(A)$ with $A$ a local integral domain'.

Source: https://mathoverflow.net/questions/403921

The posing sentences, quoted from the post (TeX as posted):

'For $A=\mathbb{Z}_{p}$ ( $p$ -adic integers) then, if $u\in A^{\times}\cap\mathbb{Z}$ , I have that the
ideal $I$ contains elements of the form $(u^{4}-1)(a\wedge b)$ . Thus if $u^{4}-1\in A^{\times}$ , then the
quotient is zero. If $p\geq 7$ , there exist $u\in A^{\times}\cap\mathbb{Z}$ such that $u^{4}-1$ is a unit in
$A^{\times}$ (take $u=2$ ). If $p\leq5$ there is not $u\in A^{\times}\cap \mathbb{Z}$ such that $u^{4}-1$ is a
unit, since I get that $u^{4}-1\in M$ .'

Reading choices.
* $A = \mathbb{Z}_p$ is Mathlib's ring `ℤ_[p]` of p-adic integers, for a prime p.
* '$u\in A^{\times}\cap\mathbb{Z}$' is an integer u whose image in `ℤ_[p]` is a unit.
* The two sentences 'If $p\geq 7$ ...' and 'If $p\leq5$ ...' together say that an integer u with u and
  u⁴ - 1 both units of `ℤ_[p]` exists exactly when p ≥ 7. That equivalence is stated, for every prime p.
* Not formalized: the post's main question (whether the quotient of $\bigwedge^{2}_{\mathbb{Z}}(A)$ by I is
  zero for local domains with small residue field), which has no stated answer, and the parallel sentence about
  the localization $\mathbb{Z}_{(p)}$.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_403921

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∃ u : ℤ, IsUnit (u : ℤ_[p]) ∧ IsUnit ((u : ℤ_[p]) ^ 4 - 1)) ↔ 7 ≤ p := by
  sorry

end OMA.S_mo_403921
