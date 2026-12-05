import OMAStatements.S_oeis_a068227

-- Reduction oeis-a068227.R1 of A068227: The "genity" sequence of the primes, i.e., a(n) = g(p) = ((p mod 4) + (p mod 6))/2, where p is the n-th prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target asks every finite word over {1,2,3,4} to occur infinitely often among the genity
-- values of consecutive primes. This file proves the two degenerate lengths outright:
-- k = 0 (no constraint at all) and k = 1 (a single prescribed residue class mod 12, which is
-- Dirichlet's theorem on primes in arithmetic progressions). The remaining difficulty is split
-- into H1 (words of length 2) and H2 (words of length at least 3): for length >= 2 the word mixes
-- residue classes, and even the constant-class case for two consecutive primes is Shiu's
-- theorem / Banks-Freiberg-Turnage-Butterbaugh, which Mathlib does not have.

namespace OMA.R_oeis_a068227_R1

open OMA.S_oeis_a068227

/-- Infinitely many indices `m` whose genity value is `genity r`, for any `r` coprime to `12`.
Dirichlet's theorem gives arbitrarily large primes `p ≡ r [MOD 12]`, and the indices of those
primes in the enumeration of the primes are unbounded. -/
theorem infinite_index_genity {r : ℕ} (hcop : r.Coprime 12) :
    Set.Infinite {m : ℕ | 1 ≤ m ∧ genity (nthPrime m) = genity r} := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, hpgt, hpp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (Nat.nth Nat.Prime n) (by norm_num) hcop
  have hcount : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hpp
  have hle : n ≤ Nat.count Nat.Prime p := by
    by_contra hlt
    push_neg at hlt
    have hmono := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 hlt
    rw [hcount] at hmono
    exact absurd hmono (not_lt.2 hpgt.le)
  refine ⟨Nat.count Nat.Prime p + 1, ⟨by omega, ?_⟩, Nat.lt_succ_of_le hle⟩
  have hnth : nthPrime (Nat.count Nat.Prime p + 1) = p := by
    unfold nthPrime
    rw [Nat.add_sub_cancel]
    exact hcount
  rw [hnth]
  unfold genity
  have h4 : p % 4 = r % 4 := hpmod.of_dvd (by norm_num : 4 ∣ 12)
  have h6 : p % 6 = r % 6 := hpmod.of_dvd (by norm_num : 6 ∣ 12)
  rw [h4, h6]

/-- The length-one case: every single value in `{1,2,3,4}` occurs infinitely often. -/
theorem one_case {v : ℕ} (hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) :
    Set.Infinite {m : ℕ | 1 ≤ m ∧ genity (nthPrime m) = v} := by
  rcases hv with rfl | rfl | rfl | rfl
  · have h := infinite_index_genity (r := 1) (by norm_num)
    have hg : genity (1 : ℕ) = 1 := by norm_num [genity]
    simpa [hg] using h
  · have h := infinite_index_genity (r := 7) (by norm_num)
    have hg : genity (7 : ℕ) = 2 := by norm_num [genity]
    simpa [hg] using h
  · have h := infinite_index_genity (r := 5) (by norm_num)
    have hg : genity (5 : ℕ) = 3 := by norm_num [genity]
    simpa [hg] using h
  · have h := infinite_index_genity (r := 11) (by norm_num)
    have hg : genity (11 : ℕ) = 4 := by norm_num [genity]
    simpa [hg] using h

/-- Words of length two. -/
def H1 : Prop :=
  ∀ (f : Fin 2 → ℕ), (∀ i : Fin 2, f i = 1 ∨ f i = 2 ∨ f i = 3 ∨ f i = 4) →
    Set.Infinite {m : ℕ | 1 ≤ m ∧ ∀ i : Fin 2, genity (nthPrime (m + i.val)) = f i}

/-- Words of length at least three. -/
def H2 : Prop :=
  ∀ (k : ℕ) (f : Fin k → ℕ), 3 ≤ k → (∀ i : Fin k, f i = 1 ∨ f i = 2 ∨ f i = 3 ∨ f i = 4) →
    Set.Infinite {m : ℕ | 1 ≤ m ∧ ∀ i : Fin k, genity (nthPrime (m + i.val)) = f i}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068227.main := by
  intro h1 h2 k f hf
  obtain hk | hk := Nat.lt_or_ge k 3
  · interval_cases k
    · rw [Set.infinite_iff_exists_gt]
      intro n
      exact ⟨n + 1, ⟨by omega, fun i => i.elim0⟩, Nat.lt_succ_self n⟩
    · have hset : {m : ℕ | 1 ≤ m ∧ ∀ i : Fin 1, genity (nthPrime (m + i.val)) = f i}
          = {m : ℕ | 1 ≤ m ∧ genity (nthPrime m) = f 0} := by
        ext m
        simp [Fin.forall_fin_one]
      rw [hset]
      exact one_case (v := f 0) (hf 0)
    · exact h1 f hf
  · exact h2 k f hk hf

end OMA.R_oeis_a068227_R1
