import OMAReductions.R_OeisA247824_conjecture_1_R1

-- Reduction OeisA247824.conjecture_1.R1.H1.R1 of step OeisA247824.conjecture_1.R1.H1.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is a finite check, but its cost is set by the size of the least witness `m`, because each
-- witness needs the exact value of `prime m`, i.e. an exact prime count up to it. From the OEIS b-file:
-- max a(n) for n ≤ 300 is 7351 (prime ≈ 7.5·10^4), for n ≤ 2000 it is 647386 (prime ≈ 9.8·10^6),
-- and for n ≤ 10^5 it is 3141281384 (prime ≈ 7·10^10). So the range is split where the cost jumps:
-- H1 needs primes below 10^5 (one CI file), H2 below 10^7 (many chunked files), H3 is the rest.

namespace OMA.R_OeisA247824_conjecture_1_R1_H1_R1

/-- Small range: `0 < n ≤ 300` (all least witnesses are at most 7351). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 →
    ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty

/-- Middle range: `300 < n ≤ 2000` (all least witnesses are at most 647386). -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 2000 →
    ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty

/-- Large range: `2000 < n ≤ 400000` (least witnesses up to about `2·10^10`). -/
def H3 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 400000 →
    ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty

theorem main : H1 → H2 → H3 → OMA.R_OeisA247824_conjecture_1_R1.H1 := by
  intro h1 h2 h3 n hn hn'
  by_cases a : n ≤ 300
  · exact h1 n hn a
  · by_cases b : n ≤ 2000
    · exact h2 n (by omega) b
    · exact h3 n (by omega) hn'

end OMA.R_OeisA247824_conjecture_1_R1_H1_R1
