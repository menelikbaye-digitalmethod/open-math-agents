import FormalConjectures.OEIS.«236998»

-- Reduction OeisA236998.conjecture_1.R2 of Number of $0 < k < n/2$ such that $\phi(k)\phi(n-k)$ is a square — conjecture 1
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Prime-factor descent for the square-totient split conjecture. -/

namespace OMA.R_OeisA236998_conjecture_1_R2

private theorem positive_of_split {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : IsSquare (x.totient * y.totient)) : 0 < OeisA236998.a (x + y) := by
  have hmem : x ∈ Finset.Icc 1 ((x + y - 1) / 2) := by
    rw [Finset.mem_Icc]
    omega
  rw [OeisA236998.a]
  apply (Finset.sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).2
  refine ⟨x, hmem, ?_⟩
  simp [hs]

private theorem positive_ten_mul {n : ℕ} (hn : 0 < n) (h : 10 ∣ n) :
    0 < OeisA236998.a n := by
  obtain ⟨m, rfl⟩ := h
  rw [show 10 * m = 2 * m + 2 * (2 * (2 * m)) by omega]
  apply positive_of_split (by omega) (by omega)
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 (2 * m)),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 m)]
  exact ⟨2 * (2 * m).totient, by ring⟩

private theorem positive_three_mul {n : ℕ} (hn : 0 < n) (h : 3 ∣ n) (h10 : ¬10 ∣ n) :
    0 < OeisA236998.a n := by
  obtain ⟨m, rfl⟩ := h
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨k, rfl⟩ := hm.two_dvd
    have hk : ¬5 ∣ k := by
      rintro ⟨l, rfl⟩
      exact h10 ⟨3 * l, by omega⟩
    rw [show 3 * (2 * k) = k + 5 * k by omega]
    apply positive_of_split (by omega) (by omega)
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_five hk]
    exact ⟨2 * k.totient, by ring⟩
  · rw [show 3 * m = m + 2 * m by omega]
    apply positive_of_split (by omega) (by omega)
    rw [Nat.totient_two_mul_of_odd hm]
    exact IsSquare.mul_self _

private theorem positive_seven_mul {n : ℕ} (hn : 0 < n) (h : 7 ∣ n) (h3 : ¬3 ∣ n) :
    0 < OeisA236998.a n := by
  obtain ⟨m, rfl⟩ := h
  have hm3 : ¬3 ∣ m := fun hd => h3 (dvd_mul_of_dvd_right hd 7)
  have hφ3 : (3 * m).totient = 2 * m.totient :=
    Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hm3
  rcases Nat.even_or_odd m with hm | hm
  · have hEven : 2 ∣ 3 * m := dvd_mul_of_dvd_right hm.two_dvd 3
    rw [show 7 * m = m + 2 * (3 * m) by omega]
    apply positive_of_split (by omega) (by omega)
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two hEven, hφ3]
    exact ⟨2 * m.totient, by ring⟩
  · rw [show 7 * m = 3 * m + 2 * (2 * m) by omega]
    apply positive_of_split (by omega) (by omega)
    rw [hφ3, Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 m),
      Nat.totient_two_mul_of_odd hm]
    exact IsSquare.mul_self _

private theorem positive_small_base :
    0 < OeisA236998.a 16 ∧ 0 < OeisA236998.a 25 := by
  have h7 : (7 : ℕ).totient = 6 := Nat.totient_prime Nat.prime_seven
  have h9 : (9 : ℕ).totient = 6 := Nat.totient_prime_pow_succ Nat.prime_three 1
  have h18 : (18 : ℕ).totient = 6 := by
    change (2 * (9 : ℕ)).totient = 6
    rw [Nat.totient_two_mul_of_odd (show Odd (9 : ℕ) from ⟨4, rfl⟩), h9]
  constructor
  · apply positive_of_split (x := 7) (y := 9) (by omega) (by omega)
    rw [h7, h9]
    exact IsSquare.mul_self _
  · apply positive_of_split (x := 7) (y := 18) (by omega) (by omega)
    rw [h7, h18]
    exact IsSquare.mul_self _

private theorem small_repeated_prime {m p : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hm : m ≤ 8) (hn : 8 < p * m) (h3 : ¬3 ∣ p * m) (h7 : ¬7 ∣ p * m)
    (h10 : ¬10 ∣ p * m) : p * m = 16 ∨ p * m = 25 := by
  have hm0 : 0 < m := by
    by_contra! h0
    simp [Nat.le_zero.mp h0] at hn
  have hp2 := hp.two_le
  have hp8 := (Nat.le_of_dvd hm0 hd).trans hm
  interval_cases p <;> norm_num at hp <;> omega

/-- Lift positivity through a prime already dividing the input or at least as large as it.
Uses the prime multiplication identities in Mathlib, Data.Nat.Totient. -/
def H1 : Prop :=
  ∀ n p : ℕ, 8 < n → p.Prime → (p ∣ n ∨ n ≤ p) → 0 < OeisA236998.a n →
    0 < OeisA236998.a (p * n)

/-- Find a square-totient split of a squarefree input outside the explicit and inductive cases. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → Squarefree n → ¬3 ∣ n → ¬7 ∣ n → ¬10 ∣ n →
    (∀ p m : ℕ, p.Prime → p * m = n → 8 < m → p < m) →
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = n ∧ IsSquare (x.totient * y.totient)

theorem main : H1 → H2 → type_of% @OeisA236998.conjecture_1 := by
  intro hLift hSquarefree n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have liftFrom {p m : ℕ} (hp : p.Prime) (hm : 8 < m) (hpm : p * m = n)
        (h : p ∣ m ∨ m ≤ p) : 0 < OeisA236998.a n := by
      have hlt : m < n := by
        rw [← hpm]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega : 0 < m)
      rw [← hpm]
      exact hLift m p hm hp h (ih m hlt hm)
    by_cases h10 : 10 ∣ n
    · exact positive_ten_mul (by omega) h10
    by_cases h3 : 3 ∣ n
    · exact positive_three_mul (by omega) h3 h10
    by_cases h7 : 7 ∣ n
    · exact positive_seven_mul (by omega) h7 h3
    by_cases hlarge : ∃ p m : ℕ, p.Prime ∧ p * m = n ∧ 8 < m ∧ m ≤ p
    · obtain ⟨p, m, hp, hpm, hm, hmp⟩ := hlarge
      exact liftFrom hp hm hpm (.inr hmp)
    by_cases hsf : Squarefree n
    · have hcofactors : ∀ p m : ℕ, p.Prime → p * m = n → 8 < m → p < m := by
        intro p m hp hpm hm
        exact lt_of_not_ge fun hmp => hlarge ⟨p, m, hp, hpm, hm, hmp⟩
      obtain ⟨x, y, hx, hxy, rfl, hs⟩ := hSquarefree n hn hsf h3 h7 h10 hcofactors
      exact positive_of_split hx hxy hs
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p, hp, k, hk⟩ := hsf
    have hpm : p * (p * k) = n := by rw [hk, mul_assoc]
    have hd : p ∣ p * k := dvd_mul_right p k
    by_cases hm : 8 < p * k
    · exact liftFrom hp hm hpm (.inl hd)
    · rw [← hpm] at hn h3 h7 h10 ⊢
      rcases small_repeated_prime hp hd (by omega) hn h3 h7 h10 with h16 | h25
      · rw [h16]
        exact positive_small_base.1
      · rw [h25]
        exact positive_small_base.2

end OMA.R_OeisA236998_conjecture_1_R2
