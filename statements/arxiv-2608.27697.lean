import Mathlib

/-!
# Diophantine m-tuples of triangular numbers

Source: https://arxiv.org/abs/2608.27697 (Sounak Bagchi, Christian Zhou-Zheng), abstract,
Proposition 4 and the theorem on $D(n)$ triangular pairs for $n \equiv 2, 5 \pmod 9$.

Abstract of the source: A $m$-tuple with the property $D(n)$ is a tuple of $m$ positive integers
$(a_1, a_2, \ldots, a_m)$ such that $a_i a_j + n$ is an square, for $1 \le i < j \le m$. The $k$th
triangular number is $T_k = k(k+1)/2$ for nonnegative integers $k$. We consider $D(1)$ tuples
consisting only of triangular numbers. We prove the nonexistence of any $D(1)$ triangular
quadruple and describe an algorithm to generate an infinite family of $D(1)$ triangular triples,
which we conjecture contains all $D(1)$ triangular triples. [...] We then prove that no $D(n)$
triangular pair exists for $n \equiv 2, 5 \pmod 9$, and discuss other values of $n$ for which
there appear to be no $D(n)$ triangular pairs. [...]

Formalization notes:
* A triangular $D(n)$ pair is a pair of positive triangular numbers $T_a, T_b$ with
  $T_a T_b + n$ a perfect square; a triangular $D(1)$ triple is a set of three distinct positive
  triangular numbers any two of which have product one less than a perfect square. Squares are
  squares of integers.
* `main` states two results that the abstract announces as proved: there are infinitely many
  triangular $D(1)$ triples (Proposition 4 of the source: $\{T_n, T_{n+4}, T_{4n^2+20n+8}\}$),
  and no triangular $D(n)$ pair exists when $n \equiv 2$ or $5 \pmod 9$. The value of $n$ is an
  arbitrary integer in that residue class. The nonexistence of triangular $D(1)$ quadruples,
  which the source derives from the theorem of He, Togbé and Ziegler on $D(1)$ quintuples, and
  the conjecture that the family describes all triangular $D(1)$ triples are not asserted here.
-/

namespace OMA.S_arxiv_2608_27697

/-- The `k`-th triangular number `T_k = k (k + 1) / 2`. -/
def tri (k : ℕ) : ℤ := (k * (k + 1) / 2 : ℕ)

/-- `T_a, T_b` form a triangular `D(n)` pair: both are positive and `T_a T_b + n` is a square. -/
def IsTriangularDPair (n : ℤ) (a b : ℕ) : Prop :=
  0 < tri a ∧ 0 < tri b ∧ IsSquare (tri a * tri b + n)

/-- `T_a, T_b, T_c` form a triangular `D(1)` triple: three distinct positive triangular numbers,
the product of any two of which is one less than a square. -/
def IsTriangularD1Triple (a b c : ℕ) : Prop :=
  0 < tri a ∧ 0 < tri b ∧ 0 < tri c ∧ tri a ≠ tri b ∧ tri a ≠ tri c ∧ tri b ≠ tri c ∧
    IsSquare (tri a * tri b + 1) ∧ IsSquare (tri a * tri c + 1) ∧ IsSquare (tri b * tri c + 1)

theorem main :
    {t : ℤ × ℤ × ℤ | ∃ a b c : ℕ, IsTriangularD1Triple a b c ∧ t = (tri a, tri b, tri c)}.Infinite ∧
      ∀ n : ℤ, (n % 9 = 2 ∨ n % 9 = 5) → ∀ a b : ℕ, ¬ IsTriangularDPair n a b := by
  sorry

end OMA.S_arxiv_2608_27697
