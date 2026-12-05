import OMAReductions.R_mo_194216_R1

-- Reduction mo-194216.R1.H2.R1 of step mo-194216.R1.H2
-- Credit: @journeyseeker29-dotcom

/-! General factorization family. If `p + b = k e (2 b u - e)` with `b ≡ 3 (mod 4)`, `u ≥ 1`,
`0 < e < 2 b u`, then `a = k u ^ 2` gives `a ^ 2 b ^ 2 - a b - a p = (k u (u b - e)) ^ 2`.
The three families of `mo-194216.R1` are the special cases `(b, e) = (3, 2)`,
`(e, u) = (2, 1)` and `e = 1`. So `H2` follows from the existence of such a factorization.

Numerics: below `200000` exactly 8 primes are left by the three families with `p % 48 ≠ 1`
(313, 2521, 14281, 15241, 28921, 54121, 64153, 101161, all `≡ 25 (mod 48)`), and each has a
factorization with `e ∈ {3, 4, 8, 12}`, e.g. `313 + 7 = 20 * 4 * (14 - 4)` (`b = 7, u = 1, e = 4`).
The existence statement is split at `200000`: `H1` is a finite range, `H2` the tail. -/

namespace OMA.R_mo_194216_R1_H2_R1

/-- A general factorization exists for the residual primes below `200000`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → p % 48 ≠ 1 → p < 200000 →
    (∀ q : ℕ, q ∣ (p + 3) / 4 → q % 3 ≠ 2) → (∀ d : ℕ, d ∣ p + 1 → d % 4 ≠ 3) →
    (∀ b u : ℕ, b % 4 = 3 → 0 < u → ¬ (2 * b * u - 1) ∣ p + b) →
    ∃ b u e : ℕ, b % 4 = 3 ∧ 0 < u ∧ 0 < e ∧ e < 2 * b * u ∧ e * (2 * b * u - e) ∣ p + b

/-- A general factorization exists for the residual primes from `200000` on. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → p % 48 ≠ 1 → 200000 ≤ p →
    (∀ q : ℕ, q ∣ (p + 3) / 4 → q % 3 ≠ 2) → (∀ d : ℕ, d ∣ p + 1 → d % 4 ≠ 3) →
    (∀ b u : ℕ, b % 4 = 3 → 0 < u → ¬ (2 * b * u - 1) ∣ p + b) →
    ∃ b u e : ℕ, b % 4 = 3 ∧ 0 < u ∧ 0 < e ∧ e < 2 * b * u ∧ e * (2 * b * u - e) ∣ p + b

/-- The general family: a factorization `p + b = k e (2 b u - e)` gives a square. -/
lemma family (p b u e : ℕ) (hb : b % 4 = 3) (hu : 0 < u) (he : 0 < e) (heb : e < 2 * b * u)
    (hd : e * (2 * b * u - e) ∣ p + b) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
      IsSquare ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (a : ℤ) * b - (a : ℤ) * p) := by
  obtain ⟨k, hk⟩ := hd
  have hb0 : 0 < b := by omega
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk; omega
    · exact h
  refine ⟨k * u ^ 2, b, by positivity, hb0, hb, k * u * (u * b - e), ?_⟩
  have hsub : ((2 * b * u - e : ℕ) : ℤ) = 2 * (b : ℤ) * u - e := by
    rw [Nat.cast_sub heb.le]; push_cast; ring
  have hkz : ((p + b : ℕ) : ℤ) = ((e * (2 * b * u - e) * k : ℕ) : ℤ) := by rw [hk]
  push_cast [hsub] at hkz
  have hp : (p : ℤ) = (e : ℤ) * (2 * b * u - e) * k - b := by linarith
  push_cast
  rw [hp]
  ring

theorem main : H1 → H2 → OMA.R_mo_194216_R1.H2 := by
  intro h1 h2 p hp hp4 hp48 hq hd hbu
  obtain ⟨b, u, e, hb, hu, he, heb, hdiv⟩ :=
    if hlt : p < 200000 then h1 p hp hp4 hp48 hlt hq hd hbu
    else h2 p hp hp4 hp48 (by omega) hq hd hbu
  exact family p b u e hb hu he heb hdiv

end OMA.R_mo_194216_R1_H2_R1
