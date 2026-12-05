import OMAStatements.S_oeis_a004432

-- Credit: @MattGaiser

namespace OMA.R_oeis_a004432_R2

open OMA.S_oeis_a004432

/-- Descent for positive cores that are not divisible by four. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → IsSumOfThreeSquares n → ¬ IsSumOfThreeDistinctNonzeroSquares n →
    n ∈ exceptions ∨ ∃ s k : ℕ, n = k ^ 2 * s ∧ 2 ^ 30 ≤ s ∧ Squarefree s ∧
      IsSumOfThreeSquares s ∧ ¬ IsSumOfThreeDistinctNonzeroSquares s

/-- The determinant and prime estimates confine a large squarefree exception
to a finite interval and constrain its odd prime factors and splitting primes. -/
def H2 : Prop :=
  ∀ s : ℕ, 2 ^ 30 ≤ s → Squarefree s → IsSumOfThreeSquares s → ¬ IsSumOfThreeDistinctNonzeroSquares s →
    s < 2 ^ 39 ∧ s < 2 ^ (22 + 2 * (s.primeFactors.erase 2).card) ∧
    (∃ f : Bool, ∀ p ∈ s.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = (if f then 3 else 5)) ∧
    ¬ (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (s : ZMod p) = 0)

/-- Finite factor sieve for the odd prime residues 1 and 5 modulo 8. -/
def H3 : Prop :=
  ∀ s : ℕ, 2 ^ 30 ≤ s → s < 2 ^ 39 →
    (∀ p ∈ s.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 5) →
    2 ^ (22 + 2 * (s.primeFactors.erase 2).card) ≤ s ∨
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (s : ZMod p) = 0

/-- Finite factor sieve for the odd prime residues 1 and 3 modulo 8. -/
def H4 : Prop :=
  ∀ s : ℕ, 2 ^ 30 ≤ s → s < 2 ^ 39 →
    (∀ p ∈ s.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 3) →
    2 ^ (22 + 2 * (s.primeFactors.erase 2).card) ≤ s ∨
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (s : ZMod p) = 0

section Proof

private theorem square_mod_four (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have h := Nat.mod_lt a (by decide : 0 < 4)
  have hs : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by simp [Nat.pow_mod]
  interval_cases (a % 4) <;> norm_num at * <;> omega

private theorem even_of_three_squares (a b c : ℕ)
    (h : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have ha := square_mod_four a
  have hb := square_mod_four b
  have hc := square_mod_four c
  have hm : (a ^ 2 % 4 + b ^ 2 % 4 + c ^ 2 % 4) % 4 = 0 := by simpa [Nat.add_mod] using h
  have ea : a ^ 2 % 4 = 0 := by omega
  have eb : b ^ 2 % 4 = 0 := by omega
  have ec : c ^ 2 % 4 = 0 := by omega
  have even_sq (x : ℕ) (hx : x ^ 2 % 4 = 0) : 2 ∣ x := by
    have hm2 : x ^ 2 % 2 = 0 := by omega
    have : x % 2 = 0 := by
      have ht := Nat.mod_lt x (by decide : 0 < 2)
      have hs : x ^ 2 % 2 = (x % 2) ^ 2 % 2 := by simp [Nat.pow_mod]
      interval_cases (x % 2) <;> norm_num at * <;> omega
    exact Nat.dvd_of_mod_eq_zero this
  exact ⟨even_sq a ea, even_sq b eb, even_sq c ec⟩

private theorem threeSquares_four (n : ℕ) : IsSumOfThreeSquares (4*n) ↔ IsSumOfThreeSquares n := by
  constructor
  · rintro ⟨a,b,c,h⟩
    have hv : (a^2+b^2+c^2) % 4 = 0 := by rw [← h]; omega
    obtain ⟨⟨a, rfl⟩,⟨b, rfl⟩,⟨c, rfl⟩⟩ := even_of_three_squares a b c hv
    refine ⟨a,b,c, ?_⟩
    nlinarith
  · rintro ⟨a,b,c,h⟩
    refine ⟨2*a,2*b,2*c, ?_⟩
    nlinarith

private theorem distinct_four (n : ℕ) : IsSumOfThreeDistinctNonzeroSquares (4*n) ↔ IsSumOfThreeDistinctNonzeroSquares n := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    have hv : (a^2+b^2+c^2) % 4 = 0 := by rw [← h]; omega
    obtain ⟨⟨a, rfl⟩,⟨b, rfl⟩,⟨c, rfl⟩⟩ := even_of_three_squares a b c hv
    refine ⟨a,b,c, by omega, by omega, by omega, ?_⟩
    nlinarith
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    refine ⟨2*a,2*b,2*c, by omega, by omega, by omega, ?_⟩
    nlinarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private theorem finite_nonrepresentation :
    ∀ a b c : Fin 27, 0 < a.val → a.val < b.val → b.val < c.val →
      a.val ^ 2 + b.val ^ 2 + c.val ^ 2 ∉ exceptions := by
  decide +kernel

private theorem listed_core {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares s ∧ ¬ IsSumOfThreeDistinctNonzeroSquares s := by
  have hbound : s ≤ 697 := by
    have h : ∀ s ∈ exceptions, s ≤ 697 := by
      intro s hs
      fin_cases hs <;> decide
    exact h s hs
  constructor
  · fin_cases hs
    all_goals first
    | exact ⟨0, 0, 1, by decide⟩
    | exact ⟨0, 1, 1, by decide⟩
    | exact ⟨1, 1, 1, by decide⟩
    | exact ⟨0, 1, 2, by decide⟩
    | exact ⟨1, 1, 2, by decide⟩
    | exact ⟨0, 0, 3, by decide⟩
    | exact ⟨0, 1, 3, by decide⟩
    | exact ⟨1, 1, 3, by decide⟩
    | exact ⟨0, 2, 3, by decide⟩
    | exact ⟨0, 1, 4, by decide⟩
    | exact ⟨0, 3, 3, by decide⟩
    | exact ⟨1, 3, 3, by decide⟩
    | exact ⟨2, 3, 3, by decide⟩
    | exact ⟨0, 0, 5, by decide⟩
    | exact ⟨1, 1, 5, by decide⟩
    | exact ⟨1, 4, 4, by decide⟩
    | exact ⟨0, 3, 5, by decide⟩
    | exact ⟨0, 1, 6, by decide⟩
    | exact ⟨3, 3, 5, by decide⟩
    | exact ⟨1, 1, 7, by decide⟩
    | exact ⟨2, 2, 7, by decide⟩
    | exact ⟨0, 3, 7, by decide⟩
    | exact ⟨3, 3, 7, by decide⟩
    | exact ⟨0, 3, 8, by decide⟩
    | exact ⟨0, 1, 9, by decide⟩
    | exact ⟨0, 2, 9, by decide⟩
    | exact ⟨0, 4, 9, by decide⟩
    | exact ⟨1, 7, 7, by decide⟩
    | exact ⟨1, 1, 10, by decide⟩
    | exact ⟨1, 1, 11, by decide⟩
    | exact ⟨0, 3, 11, by decide⟩
    | exact ⟨1, 9, 9, by decide⟩
    | exact ⟨2, 2, 13, by decide⟩
    | exact ⟨3, 3, 13, by decide⟩
    | exact ⟨0, 7, 12, by decide⟩
    | exact ⟨5, 11, 11, by decide⟩
    | exact ⟨1, 1, 25, by decide⟩
    | exact ⟨0, 11, 24, by decide⟩
  · rintro ⟨a, b, c, ha, hab, hbc, he⟩
    have hc : c < 27 := by
      by_contra! h
      have hh : 27 ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact finite_nonrepresentation ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hc⟩
      ha hab hbc (he ▸ hs)

private theorem listed_scale (i : ℕ) {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares (4 ^ i * s) ∧
      ¬ IsSumOfThreeDistinctNonzeroSquares (4 ^ i * s) := by
  induction i with
  | zero => simpa using listed_core hs
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact ⟨(threeSquares_four _).mpr ih.1, mt (distinct_four _).mp ih.2⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a004432.main := by
  intro descent confine sieveFive sieveThree n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    constructor
    · rintro ⟨hr, hb⟩
      by_cases hfour : 4 ∣ n
      · obtain ⟨m, rfl⟩ := hfour
        obtain ⟨j, s, hs, he⟩ := (ih m (by omega) (by omega)).mp
          ⟨(threeSquares_four m).mp hr, fun h => hb ((distinct_four m).mpr h)⟩
        exact ⟨j + 1, s, hs, by rw [he, pow_succ', mul_assoc]⟩
      rcases descent n hn hfour hr hb with listed | ⟨s, _, _, hs, hsf, hrep, hbad⟩
      · exact ⟨0, n, listed, by simp⟩
      · obtain ⟨hu, hlt, ⟨f, hf⟩, hnone⟩ := confine s hs hsf hrep hbad
        cases f with
        | false => exact ((sieveFive s hs hu hf).elim (Nat.not_le_of_gt hlt) hnone).elim
        | true => exact ((sieveThree s hs hu hf).elim (Nat.not_le_of_gt hlt) hnone).elim
    · rintro ⟨j, s, hs, rfl⟩
      exact listed_scale j hs

end Proof

end OMA.R_oeis_a004432_R2
