import OMAStatements.S_oeis_a007366
import Mathlib

-- Reduction oeis-a007366.R1 of A007366: if phi takes the value k exactly twice, at x < y,
-- then y = 2x.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A007366 to 4 | x and 4 | y
Credit: @loopstudioapp

Let {m | phi(m) = k} = {x, y} with x < y. Then x > 0 (phi(m) = 0 only for m = 0).
Using phi(2m) = phi(m) for odd m:
* x odd: 2x is a third candidate, so y = 2x.
* x = 2c with c odd: phi(c) = phi(x) with c < x, impossible.
* y odd: phi(2y) = phi(y) with 2y different from x and y, impossible.
* y = 2d with d odd: phi(d) = phi(y), d < y, so d = x and y = 2x.
So only 4 | x and 4 | y remain. If 3 | x this is H1. If 3 does not divide x, write
x = 2c (c even): phi(3c) = 2 phi(c) = phi(x), so y = 3c, and 4 | 3c gives 8 | x.
H2 says this configuration {x, 3(x/2)} never occurs.
-/

namespace OMA.R_oeis_a007366_R1

/-- The case 4 | x, 4 | y, 3 | x. -/
def H1 : Prop :=
  ∀ k x y : ℕ, x < y → { m : ℕ | Nat.totient m = k } = {x, y} → 4 ∣ x → 4 ∣ y → 3 ∣ x →
    y = 2 * x

/-- For 8 | x and 3 not dividing x, phi never takes a value exactly at x and 3 (x / 2). -/
def H2 : Prop :=
  ∀ k x : ℕ, 0 < x → 8 ∣ x → ¬ 3 ∣ x → { m : ℕ | Nat.totient m = k } ≠ {x, 3 * (x / 2)}

lemma tot_two_mul_odd {m : ℕ} (hm : ¬ 2 ∣ m) : Nat.totient (2 * m) = Nat.totient m := by
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hm]
  simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007366.main := by
  intro h1 h2 k x y hxy hS
  have mem : ∀ m, Nat.totient m = k ↔ m = x ∨ m = y := by
    intro m
    have := Set.ext_iff.1 hS m
    simpa using this
  have hx : Nat.totient x = k := (mem x).2 (Or.inl rfl)
  have hy : Nat.totient y = k := (mem y).2 (Or.inr rfl)
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · exfalso
      subst h
      rw [Nat.totient_zero] at hx
      rw [← hx, Nat.totient_eq_zero] at hy
      omega
    · exact h
  -- x odd
  by_cases hx2 : 2 ∣ x
  swap
  · rcases (mem (2 * x)).1 (by rw [tot_two_mul_odd hx2, hx]) with h | h <;> omega
  obtain ⟨c, rfl⟩ := hx2
  by_cases hc2 : 2 ∣ c
  swap
  · exfalso
    rcases (mem c).1 (by rw [← hx, tot_two_mul_odd hc2]) with h | h <;> omega
  -- y odd
  by_cases hy2 : 2 ∣ y
  swap
  · exfalso
    rcases (mem (2 * y)).1 (by rw [tot_two_mul_odd hy2, hy]) with h | h <;> omega
  obtain ⟨d, rfl⟩ := hy2
  by_cases hd2 : 2 ∣ d
  swap
  · rcases (mem d).1 (by rw [← hy, tot_two_mul_odd hd2]) with h | h <;> omega
  have h4x : 4 ∣ 2 * c := by
    obtain ⟨e, rfl⟩ := hc2
    exact ⟨e, by ring⟩
  have h4y : 4 ∣ 2 * d := by
    obtain ⟨e, rfl⟩ := hd2
    exact ⟨e, by ring⟩
  by_cases h3 : 3 ∣ 2 * c
  · exact h1 k (2 * c) (2 * d) hxy hS h4x h4y h3
  · exfalso
    have hc3 : ¬ 3 ∣ c := fun h => h3 (dvd_mul_of_dvd_right h 2)
    have hφ : Nat.totient (3 * c) = k := by
      rw [← hx, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hc3,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two hc2]
    rcases (mem (3 * c)).1 hφ with h | h
    · omega
    · have h8 : 8 ∣ 2 * c := by omega
      apply h2 k (2 * c) hx0 h8 h3
      rw [hS, ← h]
      congr 2
      omega

end OMA.R_oeis_a007366_R1
