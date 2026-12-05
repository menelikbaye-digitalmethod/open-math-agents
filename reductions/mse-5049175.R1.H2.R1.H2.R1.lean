import OMAReductions.R_mse_5049175_R1_H2_R1

-- Credit: @thesky1231
/-!
# Finite exceptional partners and the fourth through twelfth powers

For minima four and five the remaining irreducible quadratic factor has
a positive root. A uniform zero-free interval for higher power sums
excludes this factor. For every fixed larger degree the residual task is to
check a finite list with an explicit upper bound depending only on the index.
A 3-adic comparison settles the sixth power and an explicit complex estimate settles the seventh. Exact finite differences and residue-field certificates handle the eighth through twelfth powers, with the known exception at (9,10).
-/

namespace OMA.R_mse_5049175_R1_H2_R1_H2_R1

open OMA.S_mse_5049175 Polynomial

/-- The gcd upper bound with one index equal to 4 or 5. -/
def H1 : Prop := ∀ n m : ℕ, (min n m = 4 ∨ min n m = 5) → n ≠ m →
    gcd (f n) (f m) ∣
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

/-- The list of partners sharing a nonstandard root is confined to an explicit O(n log n) interval.
Every partner outside this list already has the required gcd upper bound. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
    let order (a : ℚ) (p : ℚ[X]) := ((Finset.range (p.natDegree+1)).filter
      (fun k => p %ₘ ((X-C a)^k) = 0)).sup id
    let strip (a : ℚ) (p : ℚ[X]) := p /ₘ (X-C a)^order a p
    let q := strip (-1/2) (strip (-1) (strip 0 (f n)))
    let den := q.support.lcm (fun i => (q.coeff i).den)
    let c (i : ℕ) : ℤ := (q.coeff i).num * (den / (q.coeff i).den : ℕ)
    let D := q.natDegree
    let A := max 1 (c D).natAbs
    let R := min (2 + (Finset.range D).sup (fun i => (c i).natAbs) / A) (2*(n+1))
    let U := 2^(D+1) * A * (2*R+1)^D
    let B := min (32*(R+1) + 2*(Nat.log 2 U+1) + 2) (100*(n+2)*(Nat.log 2 (n+2)+1))
    ∃ S : Finset ℕ,
    (∀ k : ℕ, k ∈ S ↔ ∃ z : ℂ, z ∉ ({0, -1, -1/2} : Set ℂ) ∧
        ((f n).map (algebraMap ℚ ℂ)).IsRoot z ∧ ((f k).map (algebraMap ℚ ℂ)).IsRoot z) ∧
    (∀ m ∈ S, m + 1 < B) ∧
    (∀ m : ℕ, 5 < n → 5 < m → n ≠ m → min n m ≤ 12 → ¬ (n = 9 ∧ m = 10) → ¬ (n = 10 ∧ m = 9) → m ∉ S) ∧
    ∀ m : ℕ, 1 < m → m ∉ S → gcd (f n) (f m) ∣
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

/-- For any fixed n at least thirteen, only the explicitly bounded partners
need to be checked. The diagonal is excluded. -/
def H3 : Prop := ∀ n : ℕ,
    let order (a : ℚ) (p : ℚ[X]) := ((Finset.range (p.natDegree+1)).filter
      (fun k => p %ₘ ((X-C a)^k) = 0)).sup id
    let strip (a : ℚ) (p : ℚ[X]) := p /ₘ (X-C a)^order a p
    let q := strip (-1/2) (strip (-1) (strip 0 (f n)))
    let den := q.support.lcm (fun i => (q.coeff i).den)
    let c (i : ℕ) : ℤ := (q.coeff i).num * (den / (q.coeff i).den : ℕ)
    let D := q.natDegree
    let A := max 1 (c D).natAbs
    let R := min (2 + (Finset.range D).sup (fun i => (c i).natAbs) / A) (2*(n+1))
    let U := 2^(D+1) * A * (2*R+1)^D
    let B := min (32*(R+1) + 2*(Nat.log 2 U+1) + 2) (100*(n+2)*(Nat.log 2 (n+2)+1))
    ∀ m : ℕ, 12 < n → 12 < m → m + 1 < B → n ≠ m →
    gcd (f n) (f m) ∣
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

theorem main : H1 → H2 → H3 → OMA.R_mse_5049175_R1_H2_R1.H2 := by
  intro low finite lists n m hn hm hne h9 h10
  by_cases h : min n m = 4 ∨ min n m = 5
  · exact low n m h hne
  · obtain ⟨S, _, bound, small, outside⟩ := finite n (by omega)
    by_cases hmem : m ∈ S
    · have hbig : 12 < min n m := by
        by_contra! hsmall
        exact small m (by omega) (by omega) hne hsmall h9 h10 hmem
      exact lists n m (by omega) (by omega) (bound m hmem) hne
    · exact outside m (by omega) hmem

end OMA.R_mse_5049175_R1_H2_R1_H2_R1
