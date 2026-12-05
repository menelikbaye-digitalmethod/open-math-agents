import OMAStatements.S_oeis_a068869

-- Reduction oeis-a068869.R1 of A068869: Smallest number k such that n! + k is a square.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`a n = n ^ 2` forces `n ! + n ^ 2` to be a square (`a n` is the least element of a nonempty set,
so it lies in the set). This file proves that `n ! + n ^ 2` is never a square when

* `n = 1` (`2` is not a square) or `n = 4` (`40` is not a square), and
* `n = p` is prime: `p ! + p ^ 2 = p * ((p - 1)! + p)`, and `p` does not divide `(p - 1)! + p`
  because `p ∤ (p - 1)!`; so `p` divides the number exactly once and it is not a square.

What is left is the composite case, split by parity:
* `H1`: even `n ≥ 6`;
* `H2`: odd composite `n ≥ 9`.
-/

namespace OMA.R_oeis_a068869_R1

/-- Even `n ≥ 6`: `n! + n^2` is not a perfect square. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ¬ IsSquare (Nat.factorial n + n ^ 2)

/-- Odd composite `n ≥ 9`: `n! + n^2` is not a perfect square. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → Odd n → ¬ n.Prime → ¬ IsSquare (Nat.factorial n + n ^ 2)

/-- If `a n = n ^ 2` then `n ! + n ^ 2` is a square. -/
lemma isSquare_of_a_eq (n : ℕ) (h : OMA.S_oeis_a068869.a n = n ^ 2) :
    IsSquare (Nat.factorial n + n ^ 2) := by
  have hne : {k : ℕ | IsSquare (Nat.factorial n + k)}.Nonempty := by
    refine ⟨Nat.factorial n * Nat.factorial n - Nat.factorial n, ?_⟩
    show IsSquare (Nat.factorial n + (Nat.factorial n * Nat.factorial n - Nat.factorial n))
    have hle : Nat.factorial n ≤ Nat.factorial n * Nat.factorial n :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
    rw [Nat.add_sub_cancel' hle]
    exact ⟨Nat.factorial n, rfl⟩
  have hmem := Nat.sInf_mem hne
  have h' : sInf {k : ℕ | IsSquare (Nat.factorial n + k)} = n ^ 2 := h
  rw [h'] at hmem
  exact hmem

/-- The prime case: `p ! + p ^ 2` is not a square. -/
lemma prime_case (p : ℕ) (hp : p.Prime) : ¬ IsSquare (Nat.factorial p + p ^ 2) := by
  rintro ⟨s, hs⟩
  have hnd : ¬ p ∣ Nat.factorial (p - 1) := by
    rw [hp.dvd_factorial]
    have := hp.two_le
    omega
  have hfac : p * Nat.factorial (p - 1) = Nat.factorial p := Nat.mul_factorial_pred hp.ne_zero
  rw [← hfac] at hs
  generalize Nat.factorial (p - 1) = f at hs hnd
  have hsum : p * f + p ^ 2 = p * (f + p) := by ring
  have h1 : p ∣ s * s := by
    rw [← hs, hsum]; exact dvd_mul_right _ _
  have h2 : p ∣ s := ((Nat.Prime.dvd_mul hp).1 h1).elim id id
  obtain ⟨t, rfl⟩ := h2
  have h3 : p * (p * (t * t)) = p * (f + p) := by
    calc p * (p * (t * t)) = p * t * (p * t) := by ring
      _ = p * f + p ^ 2 := hs.symm
      _ = p * (f + p) := hsum
  have h4 : p * (t * t) = f + p := Nat.eq_of_mul_eq_mul_left hp.pos h3
  have h5 : p ∣ p + f := ⟨t * t, by rw [add_comm, ← h4]⟩
  exact hnd ((Nat.dvd_add_right (dvd_refl p)).1 h5)

/-- `n = 1`: `1! + 1 = 2` is not a square. -/
lemma one_case : ¬ IsSquare (Nat.factorial 1 + 1 ^ 2) := by
  rintro ⟨s, hs⟩
  norm_num [Nat.factorial] at hs
  have : s ≤ 2 := by nlinarith
  interval_cases s <;> omega

/-- `n = 4`: `4! + 16 = 40` is not a square. -/
lemma four_case : ¬ IsSquare (Nat.factorial 4 + 4 ^ 2) := by
  rintro ⟨s, hs⟩
  norm_num [Nat.factorial] at hs
  have : s ≤ 7 := by nlinarith
  interval_cases s <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068869.main := by
  intro h1 h2 n hn ha
  have hsq := isSquare_of_a_eq n ha
  by_cases hp : n.Prime
  · exact prime_case n hp hsq
  rcases Nat.even_or_odd n with he | ho
  · by_cases h6 : 6 ≤ n
    · exact h1 n h6 he hsq
    · have h4 : n = 4 := by
        obtain ⟨r, hr⟩ := he
        interval_cases n <;> first | omega | exact absurd (by norm_num) hp
      subst h4
      exact four_case hsq
  · by_cases h9 : 9 ≤ n
    · exact h2 n h9 ho hp hsq
    · have h1' : n = 1 := by
        obtain ⟨r, hr⟩ := ho
        interval_cases n <;> first | omega | exact absurd (by norm_num) hp
      subst h1'
      exact one_case hsq

end OMA.R_oeis_a068869_R1
