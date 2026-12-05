import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1

/-!
# A small prime with 3 ∣ r + 1 must occur in every solution

The balance is `(2^p+1) * ∏ (r+1) = 2^(p-3k) * 9^k * ∏ r` over a finite set `T` of primes
above 3, with `2 ≤ k ≤ 4`.

H1 needs no bound on `p`: every solution contains one of the primes 5, 11, 23, 47, 53.
Reason. Call `r ∈ T` a leaf when no prime of `T` divides `r+1`. A prime of `T` divides at most
one `r+1`, so choosing a child for each non-leaf is injective, and `2 * child ≤ parent + 1`
gives `∏_T (r+1)/r ≤ ∏_leaves (l+1)/(l-1)`.
A leaf has `l+1 = 2^g * 3^b`. If `b = 0` then `g ≥ 5` (3 and 7 are excluded, 15 is composite),
and distinct exponents contribute at most `8/7` in total. If `b ≥ 1` then `3 ∣ l+1`; since
`3 ∣ 2^p+1`, at most `2k-1` such leaves exist. If none of 5, 11, 23, 47, 53 lies in `T`, each
of them is at least 59 (17 is excluded, 41 would force 7, 29 would force 5), so the product is
at most `(8/7) * (30/29)^(2k-1)`, which is below `(9/8)^k * 2^p/(2^p+1)` for `k = 2, 3, 4`.

H2 keeps the bound on `p` for the solutions that do contain one of these five primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

/-- Every solution of the balance contains one of the primes 5, 11, 23, 47, 53. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) →
    5 ∈ T ∨ 11 ∈ T ∨ 23 ∈ T ∨ 47 ∈ T ∨ 53 ∈ T

/-- The bound on `p` for the solutions that contain one of these five primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) →
    (5 ∈ T ∨ 11 ∈ T ∨ 23 ∈ T ∨ 47 ∈ T ∨ 53 ∈ T) → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  rintro h1 ⟨B, hB⟩
  exact ⟨B, fun p hp h400 h3 k hk2 hk4 T hT E =>
    hB p hp h400 h3 k hk2 hk4 T hT E (h1 p hp h400 h3 k hk2 hk4 T hT E)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1
