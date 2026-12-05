import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

/-!
# For k = 4 every solution contains 5, 11 and at least two of 19, 23, 31

Parent: the bound on `p` for the solutions of `(2^p+1) * ∏ (r+1) = 2^(p-3k) * 9^k * ∏ r`
(`T` a finite set of primes above 3 avoiding 7, 17, 67, 83, 331, 661; `p` a prime above 400 with
`p % 3 = 2`; `2 ≤ k ≤ 4`) that contain one of 5, 11, 23, 47, 53.

H1: for `k = 4` every solution contains 5 and 11, and at least two of 19, 23, 31. H2 keeps the
bound for `k = 4` with these members, H3 the bound for `k = 2` and `k = 3`.

Why 5 and 11 are forced (`k = 4`). If `5 ∉ T`, the members up to 127 lie in
{11, 23, 31, 43, 47, 53, 61, 71, 107, 127}, and a weight bound with cutoff 127 gives at most
1.4517, below `(9/8)^4 = 1.6018`. If `5 ∈ T` and `11 ∉ T`, the same kind of bound over the 3952
admissible small configurations gives at most 1.5838.

Why two of 19, 23, 31 are forced (`k = 4`, `5 ∈ T`, `11 ∈ T`). The members up to 127 lie in
{5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} (13, 41, 97
need 7; 101 needs 17; 103 needs 13). A prime of `T` divides at most one `r+1`, so each small
member has at most one parent. The 3-adic budget is 7; one unit sits on a prime factor of `2^p+1`
above 800. A leaf `l > 127` (no child above 127) either has `3 ∣ l+1` (then `l ≥ 131`), or is a
Mersenne prime with exponent at least 13, or has `3 ∤ l+1` and a child `c ≤ 127`, and then `l` is at
least 229, 439, 151, 229, 463, 619, 739, 859, 751, 211, 1297, 487, 283, 1459, 157, 1423, 1069, 2179,
1129, 2539 for `c` = 5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127.
Exact rational arithmetic over the 632 admissible small configurations that contain at most one
of 19, 23, 31 gives a weight of at most 1.5980, below `(9/8)^4 * 2^p/(2^p+1) > 1.6018`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3

/-- For `k = 4` every solution contains 5, 11 and at least two of 19, 23, 31. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    5 ∈ T ∧ 11 ∈ T ∧ ((19 ∈ T ∧ 23 ∈ T) ∨ (19 ∈ T ∧ 31 ∈ T) ∨ (23 ∈ T ∧ 31 ∈ T))

/-- The bound on `p` for `k = 4` with these members. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    5 ∈ T → 11 ∈ T → ((19 ∈ T ∧ 23 ∈ T) ∨ (19 ∈ T ∧ 31 ∈ T) ∨ (23 ∈ T ∧ 31 ∈ T)) → p ≤ B

/-- The bound on `p` for `k = 2` and `k = 3`. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 3 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) →
    (5 ∈ T ∨ 11 ∈ T ∨ 23 ∈ T ∨ 47 ∈ T ∨ 53 ∈ T) → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H2 := by
  rintro h1 ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨max B2 B3, fun p hp h400 h3 k hk2 hk4 T hT E hsmall => ?_⟩
  by_cases hk : k = 4
  · subst hk
    obtain ⟨h5, h11, hor⟩ := h1 p hp h400 h3 T hT E
    exact le_trans (hB2 p hp h400 h3 T hT E h5 h11 hor) (le_max_left _ _)
  · exact le_trans (hB3 p hp h400 h3 k hk2 (by omega) T hT E hsmall) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3
