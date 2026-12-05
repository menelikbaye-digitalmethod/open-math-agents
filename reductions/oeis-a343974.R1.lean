import OMAStatements.S_oeis_a343974

/-!
# A343974 via twin primes modulo 3

A common prime `p` of the Goldbach sets of `k` and `k + 2` means that `q = k - p` and `q + 2` are
both prime. If `k - 3` is prime, `p = k - 3` is common (`q = 3`). If `k ≡ 2 (mod 6)`, twin primes
`q, q + 2` with `q > 3` satisfy `q ≡ 2 (mod 3)`, which forces `p ≡ 0 (mod 3)`, so `p = 3` and
`k - 3` is prime. H1 records these two facts (proved). H2 is the open remainder: every even
`k ≥ 6` with `k ≢ 2 (mod 6)` has a common Goldbach prime with `k + 2`.
-/
namespace OMA.R_oeis_a343974_R1
open OMA.S_oeis_a343974

/-- Proved part: `k - 3` prime gives a common prime; for `k ≡ 2 (mod 6)` that is the only way. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Even k →
    ((k - 3).Prime → ¬ Disjoint (goldbachPrimes k) (goldbachPrimes (k + 2))) ∧
    (k % 6 = 2 → ¬ (k - 3).Prime → Disjoint (goldbachPrimes k) (goldbachPrimes (k + 2)))

/-- Open part: for `k ≡ 0, 4 (mod 6)` the two Goldbach sets always meet. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Even k → k % 6 ≠ 2 →
    ¬ Disjoint (goldbachPrimes k) (goldbachPrimes (k + 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343974.main := by
  intro h1 h2
  have part1 : ∀ k ∈ S, k % 6 = 2 ∧ ¬ (k - 3).Prime := by
    rintro k ⟨hk6, hke, hd⟩
    have h62 : k % 6 = 2 := by
      by_contra h
      exact h2 k hk6 hke h hd
    exact ⟨h62, fun hp => (h1 k hk6 hke).1 hp hd⟩
  refine ⟨part1, ?_⟩
  ext k
  constructor
  · intro hk
    obtain ⟨h62, hnp⟩ := part1 k hk
    have hk6 : 6 ≤ k := hk.1
    refine ⟨(k - 2) / 6, by omega, ?_, by omega⟩
    have : 6 * ((k - 2) / 6) - 1 = k - 3 := by omega
    rw [this]
    exact hnp
  · rintro ⟨m, hm, hnp, rfl⟩
    have he : Even (6 * m + 2) := ⟨3 * m + 1, by ring⟩
    have h3 : 6 * m + 2 - 3 = 6 * m - 1 := by omega
    refine ⟨by omega, he, ?_⟩
    exact (h1 (6 * m + 2) (by omega) he).2 (by omega) (by rw [h3]; exact hnp)

end OMA.R_oeis_a343974_R1

