import OMAStatements.S_oeis_a073659

-- Reduction oeis-a073659.R2 of A073659: a(1) = 1; for n > 1, a(n) is the smallest even number not already in the sequence such that a(1) + ... + a(n) is a prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A073659: the greedy even-prime-sum sequence exists unconditionally

The target `OMA.S_oeis_a073659.main` asks for a greedy sequence `a` with `a 1 = 1`,
`a (n+1)` the least eligible even number (unused, new partial sum prime), and such that
every positive even number occurs among the `a n`.

This file removes the *existence* half, which is elementary: at any stage the partial sum
`S` is odd and only finitely many even numbers have been used, so choose a prime
`p > S + max(used)` (there are infinitely many primes); then `m = p - S` is a positive even
number, unused because `m > max(used)`, and `S + m = p` is prime. Hence the greedy sequence
is defined at every step. We build it by recursion on finite prefixes (`pref`), which carry
the oddness of their sum as an invariant, and prove `IsGreedy seqA`.

The still-open content is exactly the conjecture "every even number appears", which we split
into the two residue classes modulo 4:

* `H1`: every positive multiple of 4 occurs in every greedy sequence;
* `H2`: every positive `2 mod 4` even number occurs in every greedy sequence.

This refines the earlier reduction `oeis-a073659.R1` (which left existence of the greedy
sequence as a hypothesis): existence is proved outright here, and the open surjectivity core
is cut into two residue classes.

`main` constructs the greedy sequence (proved here) and dispatches an arbitrary even `k` to
`H1` or `H2` according to `k % 4 ∈ {0, 2}`.
-/

open OMA.S_oeis_a073659


namespace OMA.R_oeis_a073659_R2

private def eligList (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ Even m ∧ m ∉ l.toFinset ∧ (l.sum + m).Prime

private theorem exists_eligList {l : List ℕ} (hodd : Odd l.sum) : ∃ m, eligList l m := by
  have hpos : 0 < l.sum := by
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (l.sum + l.sum + 2)
  have hgt : l.sum < p := by omega
  have hpodd : Odd p := hpp.odd_of_ne_two (by omega)
  refine ⟨p - l.sum, by omega, Nat.Odd.sub_odd hpodd hodd, ?_, ?_⟩
  · intro hmem
    have hx : p - l.sum ∈ l := List.mem_toFinset.mp hmem
    have hle : p - l.sum ≤ l.sum := List.le_sum_of_mem hx
    omega
  · rw [Nat.add_sub_cancel' (le_of_lt hgt)]
    exact hpp

private structure Pref where
  l : List ℕ
  hne : l ≠ []
  hodd : Odd l.sum

private noncomputable def nextTerm (P : Pref) : ℕ := by
  classical
  exact Nat.find (exists_eligList P.hodd)

private lemma nextTerm_spec (P : Pref) : eligList P.l (nextTerm P) := by
  classical
  unfold nextTerm
  exact Nat.find_spec _

private lemma nextTerm_min (P : Pref) {m : ℕ} (hm : eligList P.l m) : nextTerm P ≤ m := by
  classical
  unfold nextTerm
  exact Nat.find_min' _ hm

private noncomputable def step (P : Pref) : Pref :=
  { l := P.l ++ [nextTerm P],
    hne := by simp,
    hodd := by
      have hm : Even (nextTerm P) := (nextTerm_spec P).2.1
      rw [List.sum_append, List.sum_singleton]
      exact P.hodd.add_even hm }

private noncomputable def pref : ℕ → Pref
  | 0 => { l := [1], hne := by simp, hodd := by norm_num }
  | n + 1 => step (pref n)

private noncomputable def seqA : ℕ → ℕ
  | 0 => 0
  | k + 1 => (pref k).l.getLast (pref k).hne

private lemma seqA_succ (k : ℕ) :
    seqA (k + 2) = nextTerm (pref k) := by
  simp [seqA, pref, step]

private lemma pref_succ (n : ℕ) :
    (pref (n + 1)).l = (pref n).l ++ [seqA (n + 2)] := by
  rw [seqA_succ]
  rfl

private lemma pref_sum (n : ℕ) :
    (pref n).l.sum = partialSum seqA (n + 1) := by
  induction n with
  | zero =>
      simp [pref, seqA, partialSum]
  | succ n ih =>
      rw [pref_succ, List.sum_append, List.sum_singleton, ih]
      have h := Finset.sum_Icc_succ_top (a := 1) (b := n + 1) (by omega) (seqA)
      simp only [partialSum]
      rw [h]

private lemma pref_toFinset (n : ℕ) :
    (pref n).l.toFinset = used seqA (n + 1) := by
  induction n with
  | zero =>
      ext x
      simp [pref, seqA, used]
  | succ n ih =>
      have hsingle : ([seqA (n + 2)] : List ℕ).toFinset = {seqA (n + 2)} := by simp
      rw [pref_succ, List.toFinset_append, hsingle, ih]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, used, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro (⟨k, hk, hkx⟩ | hx)
        · exact ⟨k, ⟨hk.1, by omega⟩, hkx⟩
        · subst hx
          exact ⟨n + 2, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨k, hk, hkx⟩
        rcases Nat.lt_or_ge k (n + 2) with h | h
        · left; exact ⟨k, ⟨hk.1, by omega⟩, hkx⟩
        · right
          have hk2 : k = n + 2 := by omega
          rw [hk2] at hkx
          exact hkx.symm

private theorem exists_greedy : ∃ a : ℕ → ℕ, IsGreedy a := by
  refine ⟨seqA, ?_, ?_⟩
  · simp [seqA, pref]
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hspec := nextTerm_spec (pref k)
    have hget : seqA (k + 2) = nextTerm (pref k) := seqA_succ k
    constructor
    · rw [hget]
      refine ⟨hspec.1, hspec.2.1, ?_, ?_⟩
      · have h := hspec.2.2.1
        rwa [pref_toFinset k] at h
      · have h := hspec.2.2.2
        rwa [pref_sum k] at h
    · intro m' hm'
      rw [hget]
      apply nextTerm_min
      refine ⟨hm'.1, hm'.2.1, ?_, ?_⟩
      · rw [pref_toFinset k]
        exact hm'.2.2.1
      · rw [pref_sum k]
        exact hm'.2.2.2

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, Even k → 0 < k → k % 4 = 0 →
    ∃ n : ℕ, 1 ≤ n ∧ a n = k

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, Even k → 0 < k → k % 4 = 2 →
    ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073659.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := exists_greedy
  refine ⟨a, ha, ?_⟩
  intro k hk hk0
  have hmod : k % 4 = 0 ∨ k % 4 = 2 := by
    obtain ⟨r, rfl⟩ := hk
    omega
  rcases hmod with h | h
  · exact h1 a ha k hk hk0 h
  · exact h2 a ha k hk hk0 h

end OMA.R_oeis_a073659_R2
