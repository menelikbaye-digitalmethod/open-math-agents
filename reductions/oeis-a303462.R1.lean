import OMAStatements.S_oeis_a303462

-- Reduction oeis-a303462.R1 of A303462: Lexicographically earliest sequence of distinct terms such that the digits succession stays the same if every second digit among a
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A303462: well-definedness of the greedy sequence, and surjectivity

`terms k` lists the first `k` greedy choices. Each term is the least `m` that keeps the prefix
`Extendable`, meaning some `Valid` sequence (injective, positive, self-similar digit string) begins
with it.

* `H1` (provable): every greedy prefix is extendable, so the greedy never gets stuck. A valid sequence
  exists: the repunits `1, 11, 111, ...` have digit string `111...`, which satisfies
  `D[2i] = D[i]`. An extendable prefix `l` with witness `f` extends to `l ++ [f l.length]`, so the
  set inside the `sInf` is nonempty and `Nat.sInf_mem` applies.
* `H2` (open core, the OEIS conjecture): every `m ≥ 1` occurs as some `a n`.

`main` gets `MapsTo` and `InjOn` from `H1`. The prefix `terms N` agrees with `a` below `N`, and its
valid witness is positive and injective there. `SurjOn` is `H2`.

Remark for `H2`. The digit condition only forces the even positions (`D[n] = D[odd part of n]`). A
prefix is extendable iff its next start position is odd, or is even with a nonzero forced digit.
So `m` fits at a start `p` iff `D[⌈p/2⌉ ..]` begins with the digits of `m` at the forced offsets.
-/

namespace OMA.R_oeis_a303462_R1

open OMA.S_oeis_a303462

/-- Provable: every greedy prefix is the beginning of a valid sequence. -/
def H1 : Prop := ∀ k : ℕ, Extendable (terms k)

/-- Open: every positive integer occurs in the sequence. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

/-- Later prefixes extend earlier ones. -/
theorem terms_getD {k n : ℕ} (hkn : k ≤ n) {i : ℕ} (hi : i < k) :
    (terms n).getD i 0 = (terms k).getD i 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    have hlen : i < (terms n).length := by rw [terms_length]; omega
    rw [show terms (n + 1) = terms n ++ [sInf {m : ℕ | Extendable (terms n ++ [m])}] from rfl,
      List.getD_append _ _ _ _ hlen, ih]

/-- The prefix `terms N` agrees with `a` below `N`. -/
theorem terms_getD_eq_a {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    (terms N).getD (n - 1) 0 = a n :=
  terms_getD hnN (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303462.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    obtain ⟨f, ⟨_, hpos, _⟩, hf⟩ := h1 n
    have hlt : n - 1 < (terms n).length := by rw [terms_length]; omega
    rw [← terms_getD_eq_a hn le_rfl, ← hf (n - 1) hlt]
    exact hpos _
  · intro n hn n' hn' heq
    change 1 ≤ n at hn
    change 1 ≤ n' at hn'
    obtain ⟨N, hnN, hn'N⟩ : ∃ N, n ≤ N ∧ n' ≤ N := ⟨n + n', by omega, by omega⟩
    obtain ⟨f, ⟨hinj, _, _⟩, hf⟩ := h1 N
    have e1 : f (n - 1) = a n := by
      rw [hf (n - 1) (by rw [terms_length]; omega), terms_getD_eq_a hn hnN]
    have e2 : f (n' - 1) = a n' := by
      rw [hf (n' - 1) (by rw [terms_length]; omega), terms_getD_eq_a hn' hn'N]
    have := hinj (e1.trans (heq.trans e2.symm))
    omega
  · intro m hm
    obtain ⟨n, hn, h⟩ := h2 m hm
    exact ⟨n, hn, h⟩

end OMA.R_oeis_a303462_R1
