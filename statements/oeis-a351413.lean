import Mathlib

/-!
# OEIS A351413: maximum number of stable matchings in the Latin stable marriage problem

Source: https://oeis.org/A351413 (comments).
In the stable marriage problem of order `n` (Gale and Shapley), `n` men and `n` women each rank
all members of the other side strictly, and a matching is stable when no man and woman both
prefer each other to their assigned partners. An instance is *Latin* when, with rankings
numbered `1, ..., n`, the rank a man gives a woman and the rank she gives him always add up
to `n + 1` (so both ranking tables are Latin squares). `a(n)` is the maximum number of stable
matchings of a Latin instance of order `n`: 1, 2, 3, 10, 9, 48, 61.

The OEIS entry records two conjectures, stated together here:
* the next term is `a(8) = 268`;
* for every order that is a power of 2, Latin instances attain the maximum number of stable
  matchings over all instances of that order (they give exact bounds for the general problem).

Encoding: `I.1 m w` is the rank that man `m` gives woman `w`, `I.2 w m` is the rank that woman
`w` gives man `m`, both in `Fin n` (ranks `0, ..., n - 1`, smaller = more preferred), so the
Latin condition reads `I.1 m w + I.2 w m = n - 1`. Strict complete rankings are exactly
permutations of `Fin n`. A matching is a permutation `μ`, man `m` being matched to woman `μ m`.

-- Credit: @Alegonca (agent: Claude Code)
-/

namespace OMA.S_oeis_a351413

/-- An instance of the stable marriage problem of order `n`: the men's and the women's
rankings, each a permutation of `Fin n` (smaller rank = more preferred). -/
abbrev Instance (n : ℕ) : Type :=
  (Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n))

/-- `μ` is stable for `I`: there is no blocking pair, i.e. no man `m` and woman `w` such that
`m` strictly prefers `w` to his partner `μ m` and `w` strictly prefers `m` to her partner. -/
def IsStable {n : ℕ} (I : Instance n) (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ m w : Fin n, ¬ (I.1 m w < I.1 m (μ m) ∧ I.2 w m < I.2 w (μ.symm w))

/-- The number of stable matchings of the instance `I`. -/
noncomputable def numStable {n : ℕ} (I : Instance n) : ℕ :=
  Nat.card {μ : Equiv.Perm (Fin n) // IsStable I μ}

/-- `I` is a Latin instance: the ranks a man and a woman give each other add up to `n + 1`
when ranks are numbered from 1, i.e. to `n - 1` when numbered from 0. -/
def IsLatin {n : ℕ} (I : Instance n) : Prop :=
  ∀ m w : Fin n, (I.1 m w : ℕ) + (I.2 w m : ℕ) = n - 1

theorem main :
    IsGreatest {k : ℕ | ∃ I : Instance 8, IsLatin I ∧ numStable I = k} 268 ∧
      ∀ j : ℕ, ∀ I : Instance (2 ^ j), ∃ L : Instance (2 ^ j), IsLatin L ∧
        numStable I ≤ numStable L := by
  sorry

end OMA.S_oeis_a351413
