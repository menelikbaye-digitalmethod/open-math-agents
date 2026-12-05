import OMAStatements.S_oeis_a361504

-- Reduction oeis-a361504.R1 of A361504: Index of n in A359804, or -1 if n never appears there.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a361504: the index function of A359804 is a bijection iff A359804 is a permutation

`a n` is the first index of `n` in A359804 (or `-1`). The target `Set.BijOn a {n ≥ 1} {z ≥ 1}` follows from two
statements about A359804 itself.

* `H1` (provable): A359804 is positive and injective on indices `≥ 1`. Each next term is the least unused positive
  multiple of a prime, so it is positive and new; a candidate always exists (a large multiple of that prime).
* `H2` (open): every positive integer occurs in A359804. As noted on the problem page, this needs every prime to be
  chosen at some step, which needs consecutive terms divisible by all smaller primes.

`main` proves the target: with `H2` every `n ≥ 1` has a first index `a n ≥ 1` (MapsTo), equal first indices give
equal values (InjOn), and for `z ≥ 1` the value `n = A359804 z` has first index `z` by injectivity (SurjOn).
-/

namespace OMA.R_oeis_a361504_R1

open OMA.S_oeis_a361504

/-- A359804 is positive and injective on indices `≥ 1`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → 1 ≤ OMA.S_oeis_a361504.A359804 k) ∧
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → OMA.S_oeis_a361504.A359804 i = OMA.S_oeis_a361504.A359804 j → i = j

/-- Every positive integer occurs in A359804. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a361504.A359804 k = n

lemma a_spec (h2 : H2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ A359804 k = n ∧ a n = (k : ℤ) ∧ ∀ k', k' < k → ¬ (1 ≤ k' ∧ A359804 k' = n) := by
  have h := h2 n hn
  unfold a
  rw [dif_pos h]
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, rfl, fun k' hk' => Nat.find_min h hk'⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361504.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun m hm n hn hmn => ?_, fun z hz => ?_⟩
  · obtain ⟨k, hk1, -, he, -⟩ := a_spec h2 n hn
    show (1 : ℤ) ≤ a n
    rw [he]
    exact_mod_cast hk1
  · obtain ⟨k, -, hkm, hem, -⟩ := a_spec h2 m hm
    obtain ⟨l, -, hln, hen, -⟩ := a_spec h2 n hn
    rw [hem, hen] at hmn
    have hkl : k = l := by exact_mod_cast hmn
    rw [hkl] at hkm
    rw [← hkm, ← hln]
  · have hz' : (1 : ℤ) ≤ z := hz
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = (k : ℤ) := ⟨z.toNat, by omega⟩
    have hk : 1 ≤ k := by exact_mod_cast hz'
    have hn1 : 1 ≤ A359804 k := h1.1 k hk
    refine ⟨A359804 k, hn1, ?_⟩
    obtain ⟨k', hk'1, hk'e, he, -⟩ := a_spec h2 (A359804 k) hn1
    rw [he, h1.2 k' k hk'1 hk hk'e]

end OMA.R_oeis_a361504_R1
