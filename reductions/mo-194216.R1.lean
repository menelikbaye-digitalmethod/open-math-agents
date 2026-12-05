import OMAStatements.S_mo_194216

-- Reduction mo-194216.R1 (a^2 b^2 - a b - a p is a square for some b = 3 mod 4).
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of MO 194216 to a sparse residual set of primes.

Writing `a = k u ^ 2`, the value `a (a b ^ 2 - b - p)` equals `(k u (u b - e)) ^ 2` whenever
`p + b = k e (2 b u - e)`. Three explicit families of such factorizations are proved here:

* `b = 3`, `e = 2`: some divisor `q` of `(p + 3) / 4` has `q % 3 = 2`
  (this covers every `p ≡ 5 (mod 8)` and every `p ≡ 5 (mod 12)`);
* `e = 2`, `u = 1`: some divisor `d` of `p + 1` has `d % 4 = 3`, with `b = (p + 1) / d + 1`;
* `e = 1`: some `b ≡ 3 (mod 4)` and `u ≥ 1` have `2 b u - 1 ∣ p + b`.

Only primes avoiding all three families remain (11 of the 3018 primes `p ≡ 1 (mod 4)` below
`60000`, the first being 193, 313, 673, 1489, 2521). They are split by `p mod 48` into `H1`, `H2`. -/

namespace OMA.R_mo_194216_R1

/-- Residual primes with `p ≡ 1 (mod 48)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 48 = 1 →
    (∀ q : ℕ, q ∣ (p + 3) / 4 → q % 3 ≠ 2) → (∀ d : ℕ, d ∣ p + 1 → d % 4 ≠ 3) →
    (∀ b u : ℕ, b % 4 = 3 → 0 < u → ¬ (2 * b * u - 1) ∣ p + b) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
      IsSquare ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (a : ℤ) * b - (a : ℤ) * p)

/-- Residual primes `p ≡ 1 (mod 4)` with `p` not `≡ 1 (mod 48)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → p % 48 ≠ 1 →
    (∀ q : ℕ, q ∣ (p + 3) / 4 → q % 3 ≠ 2) → (∀ d : ℕ, d ∣ p + 1 → d % 4 ≠ 3) →
    (∀ b u : ℕ, b % 4 = 3 → 0 < u → ¬ (2 * b * u - 1) ∣ p + b) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
      IsSquare ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (a : ℤ) * b - (a : ℤ) * p)

/-- Family `b = 3`, `e = 2`. -/
lemma famA (p q : ℕ) (hp4 : p % 4 = 1) (hq : q ∣ (p + 3) / 4) (hq3 : q % 3 = 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
      IsSquare ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (a : ℤ) * b - (a : ℤ) * p) := by
  obtain ⟨k, hk⟩ := hq
  have hN : p + 3 = 4 * (q * k) := by omega
  obtain ⟨u, hu⟩ : ∃ u, q + 1 = 3 * u := ⟨(q + 1) / 3, by omega⟩
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have hu0 : 0 < u := by omega
  refine ⟨k * u ^ 2, 3, by positivity, by norm_num, by norm_num, k * u * (3 * u - 2), ?_⟩
  have hpz : (p : ℤ) = 4 * ((3 * u - 1) * k) - 3 := by
    have h1 : ((p + 3 : ℕ) : ℤ) = ((4 * (q * k) : ℕ) : ℤ) := by rw [hN]
    have h2 : ((q + 1 : ℕ) : ℤ) = ((3 * u : ℕ) : ℤ) := by rw [hu]
    push_cast at h1 h2
    have hq' : (q : ℤ) = 3 * u - 1 := by linarith
    rw [hq'] at h1
    linarith
  push_cast
  rw [hpz]
  ring

/-- Family `e = 2`, `u = 1`. -/
lemma famD (p d : ℕ) (hp4 : p % 4 = 1) (hd : d ∣ p + 1) (hd4 : d % 4 = 3) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
      IsSquare ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (a : ℤ) * b - (a : ℤ) * p) := by
  obtain ⟨t, ht⟩ := hd
  obtain ⟨k, hk⟩ : ∃ k, d + 1 = 4 * k := ⟨(d + 1) / 4, by omega⟩
  have ht4 : t % 4 = 2 := by
    have hm := Nat.mul_mod d t 4
    rw [← ht, hd4] at hm
    have : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases h : t % 4 <;> omega
  refine ⟨k, t + 1, by omega, by omega, by omega, k * ((t : ℤ) - 1), ?_⟩
  have hpz : (p : ℤ) = (4 * k - 1) * t - 1 := by
    have h1 : ((p + 1 : ℕ) : ℤ) = ((d * t : ℕ) : ℤ) := by rw [ht]
    have h2 : ((d + 1 : ℕ) : ℤ) = ((4 * k : ℕ) : ℤ) := by rw [hk]
    push_cast at h1 h2
    have hd' : (d : ℤ) = 4 * k - 1 := by linarith
    rw [hd'] at h1
    linarith
  push_cast
  rw [hpz]
  ring

/-- Family `e = 1`. -/
lemma famE (p b u : ℕ) (hb : b % 4 = 3) (hu : 0 < u) (h : (2 * b * u - 1) ∣ p + b) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
      IsSquare ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (a : ℤ) * b - (a : ℤ) * p) := by
  obtain ⟨c, hc⟩ := h
  have hbu : 1 ≤ b * u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 2 * b * u := ⟨2 * b * u - 1, by rw [Nat.mul_assoc]; omega⟩
  have hm' : 2 * b * u - 1 = m := by omega
  rw [hm'] at hc
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; omega
    · exact h0
  refine ⟨c * u ^ 2, b, by positivity, by omega, hb, c * u * ((u : ℤ) * b - 1), ?_⟩
  have hpz : (p : ℤ) = c * (2 * b * u - 1) - b := by
    have h1 : ((p + b : ℕ) : ℤ) = ((m * c : ℕ) : ℤ) := by rw [hc]
    have h2 : ((m + 1 : ℕ) : ℤ) = ((2 * b * u : ℕ) : ℤ) := by rw [hm]
    push_cast at h1 h2
    have hm'' : (m : ℤ) = 2 * b * u - 1 := by linarith
    rw [hm''] at h1
    linarith
  push_cast
  rw [hpz]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_194216.main := by
  intro h1 h2 p hp hp4
  by_cases hA : ∃ q, q ∣ (p + 3) / 4 ∧ q % 3 = 2
  · obtain ⟨q, hq, hq3⟩ := hA
    exact famA p q hp4 hq hq3
  by_cases hD : ∃ d, d ∣ p + 1 ∧ d % 4 = 3
  · obtain ⟨d, hd, hd4⟩ := hD
    exact famD p d hp4 hd hd4
  by_cases hE : ∃ b u, b % 4 = 3 ∧ 0 < u ∧ (2 * b * u - 1) ∣ p + b
  · obtain ⟨b, u, hb, hu, h⟩ := hE
    exact famE p b u hb hu h
  have nA : ∀ q : ℕ, q ∣ (p + 3) / 4 → q % 3 ≠ 2 := fun q hq hq3 => hA ⟨q, hq, hq3⟩
  have nD : ∀ d : ℕ, d ∣ p + 1 → d % 4 ≠ 3 := fun d hd hd4 => hD ⟨d, hd, hd4⟩
  have nE : ∀ b u : ℕ, b % 4 = 3 → 0 < u → ¬ (2 * b * u - 1) ∣ p + b :=
    fun b u hb hu h => hE ⟨b, u, hb, hu, h⟩
  by_cases h48 : p % 48 = 1
  · exact h1 p hp h48 nA nD nE
  · exact h2 p hp hp4 h48 nA nD nE

end OMA.R_mo_194216_R1
