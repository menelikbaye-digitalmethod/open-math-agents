import OMAReductions.R_Lemoine_lemoine_conjecture_R1

-- Reduction Lemoine.lemoine_conjecture.R1.H2.R1
-- of step Lemoine.lemoine_conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Small-prime witness elimination and exact mod-6 residue-class split for Lemoine.lemoine_conjecture.R1.H2

For every odd `n > 10001`:
1. **Unconditional elimination of small-prime witnesses:** if any of `n - 4, n - 6, n - 10, n - 14`
   is prime (giving `q ∈ {2, 3, 5, 7}`) or any of `(n - 3)/2, (n - 5)/2, (n - 7)/2` is prime
   (giving `p ∈ {3, 5, 7}`), then `n = p + 2 * q` holds directly.
2. **Exact mod-6 residue-class split with forced prime congruences:** since every odd `n` satisfies
   `n % 6 ∈ {1, 3, 5}`, we split into:
   - `H1` (`n % 6 = 1`): representations `p + 2 * q = n` with `11 ≤ p`, `13 ≤ q`, `p % 6 = 5`,
     `q % 6 = 1` (the unique mod-6 solution class for `p, q ≥ 11`).
   - `H2` (`n % 6 = 5`): representations `p + 2 * q = n` with `13 ≤ p`, `11 ≤ q`, `p % 6 = 1`,
     `q % 6 = 5` (the unique mod-6 solution class for `p, q ≥ 11`).
   - `H3` (`n % 6 = 3`): representations `p + 2 * q = n` with `11 ≤ p`, `11 ≤ q`, `p % 6 = q % 6`.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1

/-- Residue class `n ≡ 1 (mod 6)`, `10001 < n`, after discharging small witnesses
`q ∈ {2, 3, 5, 7}` and `p ∈ {3, 5, 7}`: forces `p ≡ 5 (mod 6)` and `q ≡ 1 (mod 6)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10001 < n → n % 6 = 1 →
    ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime →
    ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ 13 ≤ q ∧ p % 6 = 5 ∧ q % 6 = 1 ∧ p + 2 * q = n

/-- Residue class `n ≡ 5 (mod 6)`, `10001 < n`, after discharging small witnesses
`q ∈ {2, 3, 5, 7}` and `p ∈ {3, 5, 7}`: forces `p ≡ 1 (mod 6)` and `q ≡ 5 (mod 6)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10001 < n → n % 6 = 5 →
    ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime →
    ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ 11 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n

/-- Residue class `n ≡ 3 (mod 6)`, `10001 < n`, after discharging small witnesses
`q ∈ {2, 3, 5, 7}` and `p ∈ {3, 5, 7}`: forces `p ≡ q (mod 6)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 10001 < n → n % 6 = 3 →
    ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime →
    ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ 11 ≤ q ∧ p % 6 = q % 6 ∧ p + 2 * q = n

theorem main : H1 → H2 → H3 → OMA.R_Lemoine_lemoine_conjecture_R1.H2 := by
  intro h1 h5 h3 n hn hodd
  by_cases hq2 : (n - 4).Prime
  · exact ⟨n - 4, 2, hq2, by decide, by omega⟩
  by_cases hq3 : (n - 6).Prime
  · exact ⟨n - 6, 3, hq3, by decide, by omega⟩
  by_cases hq5 : (n - 10).Prime
  · exact ⟨n - 10, 5, hq5, by decide, by omega⟩
  by_cases hq7 : (n - 14).Prime
  · exact ⟨n - 14, 7, hq7, by decide, by omega⟩
  have hodd_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
  by_cases hp3 : ((n - 3) / 2).Prime
  · exact ⟨3, (n - 3) / 2, by decide, hp3, by omega⟩
  by_cases hp5 : ((n - 5) / 2).Prime
  · exact ⟨5, (n - 5) / 2, by decide, hp5, by omega⟩
  by_cases hp7 : ((n - 7) / 2).Prime
  · exact ⟨7, (n - 7) / 2, by decide, hp7, by omega⟩
  have hmod6 : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
  rcases hmod6 with hm1 | hm3 | hm5
  · obtain ⟨p, q, hp, hq, _, _, _, _, heq⟩ := h1 n hn hm1 hq2 hq3 hq5 hq7 hp3 hp5 hp7
    exact ⟨p, q, hp, hq, heq⟩
  · obtain ⟨p, q, hp, hq, _, _, _, heq⟩ := h3 n hn hm3 hq2 hq3 hq5 hq7 hp3 hp5 hp7
    exact ⟨p, q, hp, hq, heq⟩
  · obtain ⟨p, q, hp, hq, _, _, _, _, heq⟩ := h5 n hn hm5 hq2 hq3 hq5 hq7 hp3 hp5 hp7
    exact ⟨p, q, hp, hq, heq⟩

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1
