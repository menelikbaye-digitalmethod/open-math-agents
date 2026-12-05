import OMAStatements.S_oeis_a100348

-- Reduction oeis-a100348.R1 of A100348: Numbers n such that n-4^k is a prime for all k > 0 with 4^k < n.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Call n good if 4 < n and n - 4^k is prime for every k > 0 with 4^k < n.
-- Proved here: no good n >= 20000 lies in any of these residue classes (p divides n - 4^k
-- for the k with 4^k = n mod p, and n - 4^k > p):
--   n even (k = 1);            n mod 3 = 1 (k = 1);        n mod 5 in {4, 1} (k = 1, 2);
--   n mod 7 in {4, 2, 1};      n mod 11 in {4, 5, 9, 3, 1};  n mod 13 in {4, 3, 12, 9, 10, 1};
--   n mod 17 in {4, 16, 13, 1};  n mod 31 in {4, 16, 2, 8, 1};
--   n mod 43 in {4, 16, 21, 41, 35, 11, 1}  (k runs over one period of 4^k mod p).
-- Left open: only finitely many good n lie in the surviving classes, split by n mod 3 = 0 (H1)
-- and n mod 3 = 2 (H2).

namespace OMA.R_oeis_a100348_R1

/-- Eventually, no odd multiple of 3 outside the proved residue classes is good. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 2 = 1 → n % 3 = 0 →
    n % 5 ∉ ({1, 4} : Finset ℕ) → n % 7 ∉ ({1, 2, 4} : Finset ℕ) →
    n % 11 ∉ ({1, 3, 4, 5, 9} : Finset ℕ) → n % 13 ∉ ({1, 3, 4, 9, 10, 12} : Finset ℕ) →
    n % 17 ∉ ({1, 4, 13, 16} : Finset ℕ) → n % 31 ∉ ({1, 2, 4, 8, 16} : Finset ℕ) →
    n % 43 ∉ ({1, 4, 11, 16, 21, 35, 41} : Finset ℕ) →
    ∃ k : ℕ, 0 < k ∧ 4 ^ k < n ∧ ¬ (n - 4 ^ k).Prime

/-- Eventually, no odd `n` with `n mod 3 = 2` outside the proved residue classes is good. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 2 = 1 → n % 3 = 2 →
    n % 5 ∉ ({1, 4} : Finset ℕ) → n % 7 ∉ ({1, 2, 4} : Finset ℕ) →
    n % 11 ∉ ({1, 3, 4, 5, 9} : Finset ℕ) → n % 13 ∉ ({1, 3, 4, 9, 10, 12} : Finset ℕ) →
    n % 17 ∉ ({1, 4, 13, 16} : Finset ℕ) → n % 31 ∉ ({1, 2, 4, 8, 16} : Finset ℕ) →
    n % 43 ∉ ({1, 4, 11, 16, 21, 35, 41} : Finset ℕ) →
    ∃ k : ℕ, 0 < k ∧ 4 ^ k < n ∧ ¬ (n - 4 ^ k).Prime

lemma kill (n k p : ℕ) (hk : 0 < k) (hlt : 4 ^ k + p < n) (hm : n % p = 4 ^ k % p)
    (hp : 2 ≤ p) (h : ∀ k : ℕ, 0 < k → 4 ^ k < n → (n - 4 ^ k).Prime) : False := by
  have hd : p ∣ n - 4 ^ k := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm)
  have hP := h k hk (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  have h1 := hP.eq_one_or_self_of_dvd p hd
  generalize 4 ^ k = T at hlt h1
  rcases h1 with h1 | h1 <;> omega

lemma core (n : ℕ) (hn : 20000 ≤ n) (h : ∀ k : ℕ, 0 < k → 4 ^ k < n → (n - 4 ^ k).Prime) :
    n % 2 = 1 ∧ n % 3 ≠ 1 ∧
    n % 5 ∉ ({1, 4} : Finset ℕ) ∧ n % 7 ∉ ({1, 2, 4} : Finset ℕ) ∧
    n % 11 ∉ ({1, 3, 4, 5, 9} : Finset ℕ) ∧ n % 13 ∉ ({1, 3, 4, 9, 10, 12} : Finset ℕ) ∧
    n % 17 ∉ ({1, 4, 13, 16} : Finset ℕ) ∧ n % 31 ∉ ({1, 2, 4, 8, 16} : Finset ℕ) ∧
    n % 43 ∉ ({1, 4, 11, 16, 21, 35, 41} : Finset ℕ) := by
  have K : ∀ k p r : ℕ, 0 < k → 2 ≤ p → 4 ^ k + p < 20000 → 4 ^ k % p = r → n % p = r → False :=
    fun k p r hk hp hb hr hc => kill n k p hk (lt_of_lt_of_le hb hn) (hc.trans hr.symm) hp h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · exact (K 1 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2).elim
    · exact h2
  · exact fun hc => K 1 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  -- mod 5
  · exact fun hc => K 2 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 1 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  -- mod 7
  · exact fun hc => K 3 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 1 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  -- mod 11
  · exact fun hc => K 5 11 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 4 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 1 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 2 11 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 3 11 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  -- mod 13
  · exact fun hc => K 6 13 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 2 13 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 1 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 4 13 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 5 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 3 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  -- mod 17
  · exact fun hc => K 4 17 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 1 17 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 3 17 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 2 17 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  -- mod 31
  · exact fun hc => K 5 31 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 3 31 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 1 31 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 4 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 2 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  -- mod 43
  · exact fun hc => K 7 43 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 1 43 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 6 43 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 2 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 3 43 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 5 43 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact fun hc => K 4 43 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100348.main := by
  rintro ⟨N1, hN1⟩ ⟨N2, hN2⟩
  apply (Set.finite_lt_nat (N1 + N2 + 20000)).subset
  rintro n ⟨_, h⟩
  simp only [Set.mem_ofPred_eq]
  by_contra hlt
  have hn : 20000 ≤ n := by omega
  obtain ⟨c2, c3, c5, c7, c11, c13, c17, c31, c43⟩ := core n hn h
  have h3 : n % 3 = 0 ∨ n % 3 = 2 := by omega
  rcases h3 with e | e
  · obtain ⟨k, hk, hk', hnp⟩ := hN1 n (by omega) c2 e c5 c7 c11 c13 c17 c31 c43
    exact hnp (h k hk hk')
  · obtain ⟨k, hk, hk', hnp⟩ := hN2 n (by omega) c2 e c5 c7 c11 c13 c17 c31 c43
    exact hnp (h k hk hk')

end OMA.R_oeis_a100348_R1
