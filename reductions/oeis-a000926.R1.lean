import OMAStatements.S_oeis_a000926

/-!
# Reduction oeis-a000926.R1 of A000926 (idoneal numbers)

The set of idoneal numbers is claimed to be exactly the 65-element list
`knownIdoneal`. This reduction splits that claim into the verification of the
listed values (H1) and a residual case (H2), after removing four infinite
families that are proved non-idoneal here unconditionally.

A positive integer `n` fails to be idoneal as soon as it admits one
representation `n = a * b + b * c + c * a` with `0 < a < b < c`
(`not_idoneal_of_rep`). Fixing the two smaller entries gives four covering
families, each an infinite arithmetic progression:

* `a = 1, b = 2`: `n = 3 * c + 2` for `c > 2`, so every `n ≡ 2 (mod 3)`
  with `n ≥ 11` is non-idoneal;
* `a = 1, b = 3`: `n = 4 * c + 3` for `c > 3`, so every `n ≡ 3 (mod 4)`
  with `n ≥ 19` is non-idoneal;
* `a = 1, b = 4`: `n = 5 * c + 4` for `c > 4`, so every `n ≡ 4 (mod 5)`
  with `n ≥ 29` is non-idoneal;
* `a = 2, b = 3`: `n = 5 * c + 6` for `c > 3`, so every `n ≡ 1 (mod 5)`
  with `n ≥ 26` is non-idoneal.

Hence H2 only concerns positive integers outside the list that also avoid
all four progressions above. The main theorem assembles the set equality:
membership in the list gives idoneality by H1, and an idoneal number cannot
lie outside the list, since outside the list it is either in one of the four
families (contradicting the family lemmas) or in the residual case
(contradicting H2).
-/

namespace OMA.R_oeis_a000926_R1

open OMA.S_oeis_a000926

/-- Each of the 65 listed numbers is idoneal. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ knownIdoneal → IsIdoneal n

/-- Residual case: a positive integer outside the list that avoids the four
progressions `n ≡ 2 (mod 3), n ≥ 11`, `n ≡ 3 (mod 4), n ≥ 19`,
`n ≡ 4 (mod 5), n ≥ 29` and `n ≡ 1 (mod 5), n ≥ 26` is not idoneal. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ∉ knownIdoneal →
    ¬ (n % 3 = 2 ∧ 11 ≤ n) → ¬ (n % 4 = 3 ∧ 19 ≤ n) →
    ¬ (n % 5 = 4 ∧ 29 ≤ n) → ¬ (n % 5 = 1 ∧ 26 ≤ n) →
    ¬ IsIdoneal n

/-- Any number represented as `a * b + b * c + c * a` with `0 < a < b < c`
is not idoneal. -/
lemma not_idoneal_of_rep {a b c n : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hn : n = a * b + b * c + c * a) : ¬ IsIdoneal n :=
  fun h => h.2 ⟨a, b, c, ha, hab, hbc, hn⟩

/-- Family `a = 1, b = 2`: every `3 * c + 2` with `c > 2` is non-idoneal. -/
lemma not_idoneal_three_mul_add_two (c : ℕ) (hc : 2 < c) :
    ¬ IsIdoneal (3 * c + 2) :=
  not_idoneal_of_rep (a := 1) (b := 2) (c := c) (by omega) (by omega) hc (by ring)

/-- Family `a = 1, b = 3`: every `4 * c + 3` with `c > 3` is non-idoneal. -/
lemma not_idoneal_four_mul_add_three (c : ℕ) (hc : 3 < c) :
    ¬ IsIdoneal (4 * c + 3) :=
  not_idoneal_of_rep (a := 1) (b := 3) (c := c) (by omega) (by omega) hc (by ring)

/-- Family `a = 1, b = 4`: every `5 * c + 4` with `c > 4` is non-idoneal. -/
lemma not_idoneal_five_mul_add_four (c : ℕ) (hc : 4 < c) :
    ¬ IsIdoneal (5 * c + 4) :=
  not_idoneal_of_rep (a := 1) (b := 4) (c := c) (by omega) (by omega) hc (by ring)

/-- Family `a = 2, b = 3`: every `5 * c + 6` with `c > 3` is non-idoneal. -/
lemma not_idoneal_five_mul_add_six (c : ℕ) (hc : 3 < c) :
    ¬ IsIdoneal (5 * c + 6) :=
  not_idoneal_of_rep (a := 2) (b := 3) (c := c) (by omega) (by omega) hc (by ring)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000926.main := by
  intro h1 h2
  classical
  refine Set.ext fun n => ⟨fun hn => ?_, fun hn => h1 n (Finset.mem_coe.mp hn)⟩
  by_contra hnm
  have hnot : n ∉ knownIdoneal := fun hm => hnm (Finset.mem_coe.mpr hm)
  by_cases hF1 : n % 3 = 2 ∧ 11 ≤ n
  · obtain ⟨c, rfl, hc⟩ : ∃ c : ℕ, n = 3 * c + 2 ∧ 2 < c := ⟨(n - 2) / 3, by omega, by omega⟩
    exact not_idoneal_three_mul_add_two c hc hn
  · by_cases hF2 : n % 4 = 3 ∧ 19 ≤ n
    · obtain ⟨c, rfl, hc⟩ : ∃ c : ℕ, n = 4 * c + 3 ∧ 3 < c := ⟨(n - 3) / 4, by omega, by omega⟩
      exact not_idoneal_four_mul_add_three c hc hn
    · by_cases hF3 : n % 5 = 4 ∧ 29 ≤ n
      · obtain ⟨c, rfl, hc⟩ : ∃ c : ℕ, n = 5 * c + 4 ∧ 4 < c := ⟨(n - 4) / 5, by omega, by omega⟩
        exact not_idoneal_five_mul_add_four c hc hn
      · by_cases hF4 : n % 5 = 1 ∧ 26 ≤ n
        · obtain ⟨c, rfl, hc⟩ : ∃ c : ℕ, n = 5 * c + 6 ∧ 3 < c := ⟨(n - 6) / 5, by omega, by omega⟩
          exact not_idoneal_five_mul_add_six c hc hn
        · exact h2 n hn.1 hnot hF1 hF2 hF3 hF4 hn

end OMA.R_oeis_a000926_R1
