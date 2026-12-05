import Mathlib

/-!
# A335081: first elements of maximal isospectral chains of length 2

Source: https://oeis.org/A335081
Credit: @trnorga

`a(n)` is the `n`-th number that is the first element of a maximal isospectral chain of length 2:
84, 228, 280, 340, 372, 408, ...

The definitions below are the ones the entry uses (after G. Sobczyk, `The Missing Spectral Basis in
Algebra and Number Theory`, Amer. Math. Monthly 108 (2001), 336-346):

* the `spectral basis` of an integer `N` is the set of primitive idempotents of `ZMod N`, one for
  each prime `p` dividing `N`: the residue `e` with `e * e ≡ e (mod N)` which is `1` modulo the prime
  power `p ^ a` exactly dividing `N` and `0` modulo the complementary factor. The entry's example is
  `N = 84 = 2 ^ 2 * 3 * 7`, whose spectral basis is `{21, 28, 36}`: indeed `21 ≡ 1 (mod 4)`,
  `28 ≡ 1 (mod 3)`, `36 ≡ 1 (mod 7)`, each is divisible by the other two prime powers, and
  `21 + 28 + 36 = 85`;
* the `spectral sum` of `N` is the sum of the elements of its spectral basis; it is always of the
  form `k * N + 1` with `k` a positive integer, and `k` is called the `index` of `N`
  (`index 84 = 1`, and `42` has the same spectral basis `{21, 28, 36}` with sum `85 = 2 * 42 + 1`,
  so `index 42 = 2`);
* an `isospectral chain` of length `n` is a sequence `N_1, ..., N_n` of integers with the same
  spectral basis such that `N_1 = 2 * N_2 = ... = n * N_n` and `index N_k = k` for every `k`.

`main` is the entry's Isospectral Chain Conjecture: there exist isospectral chains of any positive
length. (A335081 itself lists the first elements of *maximal* chains of length 2; maximality is not
part of the conjecture, which only asks for chains of every length, and every chain of length
`n + 1` contains one of length `n`, so the two readings agree on existence.)

The three definitions were checked out of band against the entry's own data: they reproduce all 36
listed terms of A335081 (84, 228, 280, 340, 372, 408, 468, 480, 516, 624, ...), the 63 terms of
A335080 below 106 (numbers with spectral basis of index 1), and the first term 10980 of A335082
(length 3).
-/

namespace OMA.S_oeis_a335081

/-- `e` is a primitive idempotent modulo `N`: it is idempotent mod `N` and exactly one of its
residues modulo the prime powers `p ^ a` exactly dividing `N` equals `1` (all the others are then
`0`, since the only idempotents modulo a prime power are `0` and `1`). -/
def IsPrimitiveIdempotent (N e : ℕ) : Prop :=
  e < N ∧ e * e % N = e % N ∧
    (N.factorization.support.filter (fun p => e % (p ^ (N.factorization p)) = 1)).card = 1

/-- The predicate above is decidable, so that the spectral basis can be carved out of `range N`. -/
instance decidableIsPrimitiveIdempotent (N e : ℕ) : Decidable (IsPrimitiveIdempotent N e) := by
  unfold IsPrimitiveIdempotent
  infer_instance

/-- The spectral basis of `N`: the primitive idempotents of `ZMod N`, as a set of residues. -/
def spectralBasis (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (IsPrimitiveIdempotent N)

/-- The spectral sum of `N`: the sum of the elements of its spectral basis. -/
def spectralSum (N : ℕ) : ℕ :=
  (spectralBasis N).sum (fun e => e)

/-- `N` has index `k`: its spectral sum is `k * N + 1`. -/
def HasIndex (N k : ℕ) : Prop :=
  spectralSum N = k * N + 1

/-- `N` is the first element of an isospectral chain of length `n`: `N = k * N_k` where `N_k` has
the same spectral basis as `N` and index `k`, for every `k = 1, ..., n`. -/
def IsospectralChain (n N : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 n, k ∣ N ∧ spectralBasis (N / k) = spectralBasis N ∧ HasIndex (N / k) k

/-- Isospectral Chain Conjecture of OEIS A335081 (W. Kehowski): there exist isospectral chains of
any positive length. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, IsospectralChain n N := by
  sorry

end OMA.S_oeis_a335081
