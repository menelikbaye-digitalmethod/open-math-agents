import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1

-- Reduction DubnerConjecture.dubner_conjecture.R1.H2.R1
-- of step DubnerConjecture.dubner_conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Small twin-prime witness elimination and exact mod-6 twin-pair decomposition for DubnerConjecture.dubner_conjecture.R1.H2

For every even `n > 10000`:
1. **Unconditional elimination of small twin-prime witnesses:** if `n - p` is a twin prime for any
   `p ∈ {3, 5, 7, 11, 13, 17, 19}`, then `p + (n - p) = n` immediately resolves `n`.
2. **Exact mod-6 split with explicit lower/upper twin pairs (eliminating `IsTwinPrime`):**
   - `H1` (`n % 6 = 0`): sum of a lower twin `p ≡ 5 (mod 6)` (`p.Prime ∧ (p + 2).Prime`, `29 ≤ p`)
     and an upper twin `q ≡ 1 (mod 6)` (`q.Prime ∧ (q - 2).Prime`, `31 ≤ q`).
   - `H2` (`n % 6 = 2`): sum of two upper twins `p, q ≡ 1 (mod 6)` (`p.Prime ∧ (p - 2).Prime`,
     `q.Prime ∧ (q - 2).Prime`, `31 ≤ p, q`).
   - `H3` (`n % 6 = 4`): sum of two lower twins `p, q ≡ 5 (mod 6)` (`p.Prime ∧ (p + 2).Prime`,
     `q.Prime ∧ (q + 2).Prime`, `29 ≤ p, q`).
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1

open DubnerConjecture

private theorem isTwinPrime_of_lower {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) :
    IsTwinPrime p :=
  ⟨hp, Or.inr hp2⟩

private theorem isTwinPrime_of_upper {p : ℕ} (hp : p.Prime) (hp2 : (p - 2).Prime) :
    IsTwinPrime p :=
  ⟨hp, Or.inl hp2⟩

/-- Residue class `n ≡ 0 (mod 6)`, `10000 < n`, after eliminating small twin witnesses
`p ∈ {3, 5, 7, 11, 13, 17, 19}`: decomposed into a lower twin `p ≡ 5 (mod 6)` plus an upper twin
`q ≡ 1 (mod 6)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 6 = 0 →
    ¬ IsTwinPrime (n - 3) → ¬ IsTwinPrime (n - 5) → ¬ IsTwinPrime (n - 7) →
    ¬ IsTwinPrime (n - 11) → ¬ IsTwinPrime (n - 13) → ¬ IsTwinPrime (n - 17) →
    ¬ IsTwinPrime (n - 19) →
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q - 2).Prime ∧
      29 ≤ p ∧ 31 ≤ q ∧ p % 6 = 5 ∧ q % 6 = 1 ∧ p + q = n

/-- Residue class `n ≡ 2 (mod 6)`, `10000 < n`, after eliminating small twin witnesses
`p ∈ {3, 5, 7, 11, 13, 17, 19}`: decomposed into two upper twins `p, q ≡ 1 (mod 6)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 6 = 2 →
    ¬ IsTwinPrime (n - 3) → ¬ IsTwinPrime (n - 5) → ¬ IsTwinPrime (n - 7) →
    ¬ IsTwinPrime (n - 11) → ¬ IsTwinPrime (n - 13) → ¬ IsTwinPrime (n - 17) →
    ¬ IsTwinPrime (n - 19) →
    ∃ p q : ℕ, p.Prime ∧ (p - 2).Prime ∧ q.Prime ∧ (q - 2).Prime ∧
      31 ≤ p ∧ 31 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 1 ∧ p + q = n

/-- Residue class `n ≡ 4 (mod 6)`, `10000 < n`, after eliminating small twin witnesses
`p ∈ {3, 5, 7, 11, 13, 17, 19}`: decomposed into two lower twins `p, q ≡ 5 (mod 6)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 6 = 4 →
    ¬ IsTwinPrime (n - 3) → ¬ IsTwinPrime (n - 5) → ¬ IsTwinPrime (n - 7) →
    ¬ IsTwinPrime (n - 11) → ¬ IsTwinPrime (n - 13) → ¬ IsTwinPrime (n - 17) →
    ¬ IsTwinPrime (n - 19) →
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧
      29 ≤ p ∧ 29 ≤ q ∧ p % 6 = 5 ∧ q % 6 = 5 ∧ p + q = n

theorem main : H1 → H2 → H3 → OMA.R_DubnerConjecture_dubner_conjecture_R1.H2 := by
  intro h0 h2 h4 n hn heven
  by_cases ht3 : IsTwinPrime (n - 3)
  · exact ⟨3, n - 3, ⟨by decide, Or.inr (by decide)⟩, ht3, by omega⟩
  by_cases ht5 : IsTwinPrime (n - 5)
  · exact ⟨5, n - 5, ⟨by decide, Or.inr (by decide)⟩, ht5, by omega⟩
  by_cases ht7 : IsTwinPrime (n - 7)
  · exact ⟨7, n - 7, ⟨by decide, Or.inl (by decide)⟩, ht7, by omega⟩
  by_cases ht11 : IsTwinPrime (n - 11)
  · exact ⟨11, n - 11, ⟨by decide, Or.inr (by decide)⟩, ht11, by omega⟩
  by_cases ht13 : IsTwinPrime (n - 13)
  · exact ⟨13, n - 13, ⟨by decide, Or.inl (by decide)⟩, ht13, by omega⟩
  by_cases ht17 : IsTwinPrime (n - 17)
  · exact ⟨17, n - 17, ⟨by decide, Or.inr (by decide)⟩, ht17, by omega⟩
  by_cases ht19 : IsTwinPrime (n - 19)
  · exact ⟨19, n - 19, ⟨by decide, Or.inl (by decide)⟩, ht19, by omega⟩
  have hev : n % 2 = 0 := Nat.even_iff.mp heven
  have hmod6 : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by omega
  rcases hmod6 with hm0 | hm2 | hm4
  · obtain ⟨p, q, hp, hp2, hq, hq2, _, _, _, _, heq⟩ :=
      h0 n hn hm0 ht3 ht5 ht7 ht11 ht13 ht17 ht19
    exact ⟨p, q, isTwinPrime_of_lower hp hp2, isTwinPrime_of_upper hq hq2, heq⟩
  · obtain ⟨p, q, hp, hp2, hq, hq2, _, _, _, _, heq⟩ :=
      h2 n hn hm2 ht3 ht5 ht7 ht11 ht13 ht17 ht19
    exact ⟨p, q, isTwinPrime_of_upper hp hp2, isTwinPrime_of_upper hq hq2, heq⟩
  · obtain ⟨p, q, hp, hp2, hq, hq2, _, _, _, _, heq⟩ :=
      h4 n hn hm4 ht3 ht5 ht7 ht11 ht13 ht17 ht19
    exact ⟨p, q, isTwinPrime_of_lower hp hp2, isTwinPrime_of_lower hq hq2, heq⟩

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1
