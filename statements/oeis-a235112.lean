import Mathlib

/-!
# OEIS A235112: the largest M-index of the trees with n vertices

Source: https://oeis.org/A235112
Credit: Sudharsan Rajendiran

The M-index of a (free) tree `T` is the smallest Matula number of the rooted trees obtained by
rooting `T` at one of its vertices. A235112(n) is the largest M-index of the trees with `n`
vertices: `1, 2, 3, 7, 16, 32, 64, 152, 361, 1273, ...`. Emeric Deutsch conjectured (Jan 2014)
that `a(n) = A235120(n-6)` for `n >= 7`, where `A235120(k) = b((k+1)/2)^2` for odd `k` and
`A235120(k) = b(k/2) b(k/2+1)` for even `k`, with `b = A057452`: `b(1) = 8`,
`b(j+1) = the b(j)-th prime`.

Formalization conventions.
* Matula numbers: the one-vertex rooted tree has number `1`; a rooted tree whose root has subtrees
  with numbers `m_1, ..., m_s` has number `prime(m_1) * ... * prime(m_s)`, `prime(k)` being the
  `k`-th prime (`prime(1) = 2`). This is a bijection between rooted trees (up to isomorphism) and
  positive integers. The `k`-th prime is `Nat.nth Nat.Prime (k - 1)`, and the subtree belonging
  to a prime factor `p` has number `Nat.primeCounting p`.
* The number of vertices `V m` is computed by the recursion `V m = 1 + Sum_p e_p V(primeCounting p)`
  over the prime factorization `m = Prod p^(e_p)`, with fuel `m` (enough, since
  `primeCounting p < p <= m`).
* Rerooting: if `m = prime(c) * r`, i.e. the root has a child subtree `c` and the rest of the tree
  (root with its other subtrees) has number `r`, then rerooting at that child gives
  `c * prime(r)`. Two Matula numbers belong to the same free tree exactly when they are related by
  the reflexive-transitive closure of this step (moving the root along edges; the step is its own
  reverse). The M-index of `m` is the least number in its class.
* `a n` is the supremum of the M-indices of the `m >= 1` with `V m = n` (a finite set). We checked
  by computer that this reproduces the data for `n = 1..10`, and the conjecture for `n = 7..10`.
-/

namespace OMA.S_oeis_a235112

/-- The `k`-th prime, `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- Number of vertices of the rooted tree with Matula number `m`, computed with fuel `f`. -/
def Vf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => 1 + ∑ p ∈ m.primeFactors, m.factorization p * Vf f (Nat.primeCounting p)

/-- The number of vertices of the rooted tree with Matula number `m >= 1`. -/
def V (m : ℕ) : ℕ := Vf m m

/-- One rerooting step: from `prime c * r` (root with child subtree `c`) to `c * prime r`. -/
def Step (m m' : ℕ) : Prop :=
  ∃ c r : ℕ, 1 ≤ c ∧ 1 ≤ r ∧ m = prime c * r ∧ m' = c * prime r

/-- The M-index: the least Matula number of a rooted tree with the same underlying free tree. -/
noncomputable def MIndex (m : ℕ) : ℕ := sInf {m' : ℕ | Relation.ReflTransGen Step m m'}

/-- A235112(n): the largest M-index of the trees with `n` vertices. -/
noncomputable def a (n : ℕ) : ℕ := sSup (MIndex '' {m : ℕ | 1 ≤ m ∧ V m = n})

/-- A057452 (offset 1): `b 1 = 8`, `b (j+1) = prime (b j)`. -/
noncomputable def b : ℕ → ℕ
  | 0 => 0
  | 1 => 8
  | j + 2 => prime (b (j + 1))

/-- A235120(k): `b((k+1)/2)^2` for odd `k`, `b(k/2) * b(k/2+1)` for even `k`. -/
noncomputable def A235120 (k : ℕ) : ℕ :=
  if k % 2 = 1 then b ((k + 1) / 2) ^ 2 else b (k / 2) * b (k / 2 + 1)

theorem main : ∀ n : ℕ, 7 ≤ n → a n = A235120 (n - 6) := by
  sorry

end OMA.S_oeis_a235112
