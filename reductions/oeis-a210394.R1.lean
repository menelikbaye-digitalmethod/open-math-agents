import OMAStatements.S_oeis_a210394

-- Reduction oeis-a210394.R1 of A210394: a(n) = least integer m>1 such that m divides none of Si!+Sj! with 0<i<j<=n where S_k is the sum of the first k primes.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a210394_R1

open OMA.S_oeis_a210394

/-- The open core of Sun's conjecture. For `n ≥ 4` some prime in `(S (n-1), S n]` divides none of
`(S i)! + (S j)!` with `1 ≤ i < j < n`. Pairs that involve `S n` need no condition: such a prime divides
`(S n)!` but no `(S i)!` with `i < n`. Checked numerically for `4 ≤ n ≤ 150`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ p : ℕ, p.Prime ∧ S (n - 1) < p ∧ p ≤ S n ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j < n → ¬ p ∣ (S i).factorial + (S j).factorial

/-- Elementary: for `n ≥ 4` every composite number in `(S (n-1), S n]` divides `(S (n-1))!`. The proof
uses `p_n ≤ S (n-1)` (Bertrand's postulate), so a composite `m ≤ S n ≤ 2 S (n-1)` is `a * b` with
`a < b ≤ S (n-1)`, or `q ^ 2` with `2 q ≤ S (n-1)`. It fails for `n = 3` (`m = 9`). -/
def H2 : Prop :=
  ∀ n m : ℕ, 4 ≤ n → S (n - 1) < m → m ≤ S n → ¬ m.Prime → m ∣ (S (n - 1)).factorial

lemma S_mono {i j : ℕ} (h : i ≤ j) : S i ≤ S j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma S_one : S 1 = 2 := by
  simp [S, Nat.nth_prime_zero_eq_two]

lemma S_two : S 2 = 5 := by
  simp [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

lemma S_three : S 3 = 10 := by
  simp [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

/-- A modulus dividing `(S (n-1))!` and at most `S n` divides `(S (n-1))! + (S n)!`. -/
lemma not_adm_of_dvd_pred {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ S n)
    (hd : m ∣ (S (n - 1)).factorial) (hadm : IsAdmissible n m) : False := by
  have hm0 : 0 < m := by have := hadm.1; omega
  have h1 : m ∣ (S n).factorial := Nat.dvd_factorial hm0 hm
  exact hadm.2 (n - 1) n (by omega) (by omega) le_rfl (dvd_add hd h1)

/-- `main` settles `n ≤ 3` by computation (`a = 2, 3, 7`). For `n ≥ 4`, the prime of `H1` is
admissible, every modulus up to `S (n-1)` is not, and `H2` excludes the composite ones above it. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210394.main := by
  intro h1 h2 n m hn hm
  obtain ⟨hadm, hleast⟩ := hm
  change IsAdmissible n m at hadm
  have hm1 : 1 < m := hadm.1
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | rfl | hn4
  · -- n = 1: no pairs, so `a 1 = 2`
    have h2adm : IsAdmissible 1 2 := ⟨by norm_num, fun i j hi hij hj => by omega⟩
    have hle : m ≤ 2 := hleast h2adm
    obtain rfl : m = 2 := by omega
    exact ⟨Nat.prime_two, by rw [S_one]⟩
  · -- n = 2: the only pair gives `2! + 5! = 122`, so `a 2 = 3`
    have h3adm : IsAdmissible 2 3 := by
      refine ⟨by norm_num, fun i j hi hij hj => ?_⟩
      obtain rfl : i = 1 := by omega
      obtain rfl : j = 2 := by omega
      rw [S_one, S_two]
      decide
    have hle : m ≤ 3 := hleast h3adm
    rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
    · exact absurd (hadm.2 1 2 le_rfl (by norm_num) le_rfl) (by rw [S_one, S_two]; decide)
    · exact ⟨Nat.prime_three, by rw [S_two]; norm_num⟩
  · -- n = 3: `7` is admissible and every `m ≤ 6` divides `5! + 10!`, so `a 3 = 7`
    have h7adm : IsAdmissible 3 7 := by
      refine ⟨by norm_num, fun i j hi hij hj => ?_⟩
      rcases (show (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [S_one, S_two]; decide
      · rw [S_one, S_three]; decide
      · rw [S_two, S_three]; decide
    have hle : m ≤ 7 := hleast h7adm
    rcases (show m ≤ 6 ∨ m = 7 by omega) with h6 | rfl
    · have hd : m ∣ (S 2).factorial + (S 3).factorial := by
        rw [S_two, S_three]
        interval_cases m <;> decide
      exact absurd hd (hadm.2 2 3 (by norm_num) (by norm_num) le_rfl)
    · exact ⟨by norm_num, by rw [S_three]; norm_num⟩
  · -- n ≥ 4
    obtain ⟨p, hp, hpl, hpu, hpairs⟩ := h1 n hn4
    have hpadm : IsAdmissible n p := by
      refine ⟨hp.one_lt, fun i j hi hij hj => ?_⟩
      rcases Nat.lt_or_ge j n with hjn | hjn
      · exact hpairs i j hi hij hjn
      · obtain rfl : j = n := le_antisymm hj hjn
        intro hdvd
        have hpn : p ∣ (S j).factorial := (Nat.Prime.dvd_factorial hp).mpr hpu
        have hpi : p ∣ (S i).factorial := (Nat.dvd_add_iff_left hpn).mpr hdvd
        have hpi' : p ≤ S i := (Nat.Prime.dvd_factorial hp).mp hpi
        have hSi : S i ≤ S (j - 1) := S_mono (by omega)
        omega
    have hmS : m ≤ S n := le_trans (hleast hpadm) hpu
    have hlow : S (n - 1) < m := by
      by_contra hcon
      exact not_adm_of_dvd_pred (by omega) hmS (Nat.dvd_factorial (by omega) (by omega)) hadm
    refine ⟨?_, hmS⟩
    by_contra hnp
    exact not_adm_of_dvd_pred (by omega) hmS (h2 n m hn4 hlow hmS hnp) hadm

end OMA.R_oeis_a210394_R1
