import Mathlib

/-!
# A fusion ring identity

Source: https://mathoverflow.net/questions/352017
Credit: @xor2k

The question (MathOverflow 352017) defines a fusion ring as follows:
  consider a free Z-module ZB with finite basis B={b_1,b_2,...,b_n}. Equip this module with a
  binary product such that we get a Z-algebra F=(ZB,.) where b_1 acts as a multiplicative
  identity in the ring F and b_i . b_j = sum_k N_ij^k b_k , N_ij^k in N_0
  [...]
  We add the following bit of structure ('invertibility'): for every b_i in B, there exists some
  unique b_j in B such that b_1 occurs in the decomposition of b_i . b_j and b_j . b_i. Denote
  this 'inverse' by b_(i^*). That is, for all i there is a unique j : N_ij^1 = N_ji^1 > 0 where
  N_(i^* k)^1 = N_(k i^*)^1 = delta_ik
and asks:
  it is asserted (in the comments) that N_ij^k = N_(j^* i^*)^(k^*) for all i,j,k.
  Question: For a fusion algebra with the above structure (neutrality, invertibility and
  associativity of product), what's the proof (or a reference for one) for this identity?
  [...] it appears that a few places seem to include '*' inducing an anti-isomorphism of F as
  part of the definition. [...] Still, I wonder if this is absolutely necessary...

What is stated: the identity follows from the three axioms of the question (neutrality,
invertibility, associativity), for every finite rank. `main` asserts this; it is false (see the
proof file).

Conventions and reading choices:
* The ring is given by its structure constants: the basis is indexed by `Fin (n + 1)`, index `0`
  is b_1, and `N i j k` is N_ij^k, a natural number. A bilinear product on the free Z-module
  with these structure constants is associative exactly when
  sum_l N_ij^l N_lk^m = sum_l N_jk^l N_il^m for all i, j, k, m; b_1 is a two-sided identity
  exactly when N_1i^k = N_i1^k = delta_ik.
* The map `star` is the inverse i -> i^* of the question; the invertibility hypothesis is the
  question's: N_(i i^*)^1 = N_(i^* i)^1 > 0, the index i^* is the only j with
  N_ij^1 = N_ji^1 > 0, and N_(i^* k)^1 = N_(k i^*)^1 = delta_ik for all i, k.
* No further axiom (in particular no anti-isomorphism property of star) is assumed, as the
  question asks whether the identity follows without it.
-/

namespace OMA.S_mo_352017

/-- The basis element of index `0` (b_1 of the question) is a two-sided identity. -/
def Neutral {n : ℕ} (N : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ) : Prop :=
  ∀ i k : Fin (n + 1), N 0 i k = (if i = k then 1 else 0) ∧ N i 0 k = (if i = k then 1 else 0)

/-- The product with structure constants `N` is associative. -/
def Assoc {n : ℕ} (N : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ) : Prop :=
  ∀ i j k m : Fin (n + 1),
    ∑ l, N i j l * N l k m = ∑ l, N j k l * N i l m

/-- The invertibility structure of the question, with `star i` the inverse `i^*`. -/
def Invertible {n : ℕ} (N : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ)
    (star : Fin (n + 1) → Fin (n + 1)) : Prop :=
  (∀ i : Fin (n + 1), N i (star i) 0 = N (star i) i 0 ∧ 0 < N i (star i) 0) ∧
  (∀ i j : Fin (n + 1), N i j 0 = N j i 0 → 0 < N i j 0 → j = star i) ∧
  (∀ i k : Fin (n + 1), N (star i) k 0 = (if i = k then 1 else 0) ∧
    N k (star i) 0 = (if i = k then 1 else 0))

/-- The identity N_ij^k = N_(j^* i^*)^(k^*) holds in every fusion ring of the question. -/
theorem main : ∀ (n : ℕ) (N : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ)
    (star : Fin (n + 1) → Fin (n + 1)),
    Neutral N → Assoc N → Invertible N star →
    ∀ i j k : Fin (n + 1), N i j k = N (star j) (star i) (star k) := by
  sorry

end OMA.S_mo_352017
