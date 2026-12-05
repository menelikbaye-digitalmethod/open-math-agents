import OMAStatements.S_mo_179385
import Mathlib

open Polynomial

namespace OMA.P179385

lemma uniq (J J0 : ℚ[X]) (h1 : derivative J = derivative J0) (h2 : J.eval 0 = J0.eval 0) :
    J = J0 := by
  have h : derivative (J - J0) = 0 := by simp [h1]
  have hc := Polynomial.eq_C_of_derivative_eq_zero h
  have h3 : (J - J0).eval 0 = 0 := by simp [h2]
  have h4 : (J - J0).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; simpa using h3
  rw [h4] at hc
  have : J - J0 = 0 := by simpa using hc
  exact sub_eq_zero.mp this

noncomputable abbrev Hq (n : ℕ) : ℚ[X] := (hermite n).map (Int.castRingHom ℚ)

lemma hq_succ (n : ℕ) : Hq (n+1) = X * Hq n - derivative (Hq n) := by
  simp [Hq, hermite_succ, Polynomial.derivative_map]

lemma hq0 : Hq 0 = 1 := by simp [Hq]
lemma hq1 : Hq 1 = X := by simp [hq_succ, hq0]
lemma hq2 : Hq 2 = X^2 - C 1 := by
  rw [hq_succ, hq1]; simp [pow_two]
lemma hq3 : Hq 3 = X^3 - C 3 * X := by
  apply Polynomial.funext; intro x
  rw [hq_succ, hq2]; simp [derivative_sub, derivative_mul, pow_succ]; ring
lemma hq4 : Hq 4 = X^4 - C 6 * X^2 + C 3 := by
  apply Polynomial.funext; intro x
  rw [hq_succ, hq3]; simp [derivative_sub, derivative_mul, pow_succ]; ring
lemma hq5 : Hq 5 = X^5 - C 10 * X^3 + C 15 * X := by
  apply Polynomial.funext; intro x
  rw [hq_succ, hq4]; simp [derivative_sub, derivative_mul, derivative_add, pow_succ]; ring
lemma hq6 : Hq 6 = X^6 - C 15 * X^4 + C 45 * X^2 - C 15 := by
  apply Polynomial.funext; intro x
  rw [hq_succ, hq5]; simp [derivative_sub, derivative_mul, derivative_add, pow_succ]; ring
lemma hq7 : Hq 7 = X^7 - C 21 * X^5 + C 105 * X^3 - C 105 * X := by
  apply Polynomial.funext; intro x
  rw [hq_succ, hq6]; simp [derivative_sub, derivative_mul, derivative_add, pow_succ]; ring
lemma hq8 : Hq 8 = X^8 - C 28 * X^6 + C 210 * X^4 - C 420 * X^2 + C 105 := by
  apply Polynomial.funext; intro x
  rw [hq_succ, hq7]; simp [derivative_sub, derivative_mul, derivative_add, pow_succ]; ring

lemma d1 : derivative (Hq 1) = C 1 := by rw [hq1]; simp
lemma d2 : derivative (Hq 2) = C 2 * X := by
  apply Polynomial.funext; intro x
  rw [hq2]; simp [derivative_sub, pow_two, derivative_mul]; ring
lemma d3 : derivative (Hq 3) = C 3 * X^2 - C 3 := by
  apply Polynomial.funext; intro x
  rw [hq3]; simp [derivative_sub, derivative_mul, pow_succ]; ring
lemma d4 : derivative (Hq 4) = C 4 * X^3 - C 12 * X := by
  apply Polynomial.funext; intro x
  rw [hq4]; simp [derivative_sub, derivative_add, derivative_mul, pow_succ]; ring

end OMA.P179385

open OMA.P179385 in
theorem OMA.solution : type_of% @OMA.S_mo_179385.main := by
  intro n h1 h4
  have e : ∀ m, (hermite m).map (Int.castRingHom ℚ) = Hq m := fun _ => rfl
  simp only [e]
  have key : ∀ (J0 : ℚ[X]) , derivative J0 = (derivative (Hq n))^2 → J0.eval 0 = 0 →
      (∀ J : ℚ[X], derivative J = (derivative (Hq n))^2 → J.eval 0 = 0 → J = J0) := by
    intro J0 hd he J hJ hJ0
    exact uniq J J0 (hJ.trans hd.symm) (by rw [hJ0, he])
  interval_cases n
  · have hd : derivative (X : ℚ[X]) = (derivative (Hq 1))^2 := by
      rw [d1]; simp
    have he : (X : ℚ[X]).eval 0 = 0 := by simp
    refine ⟨⟨X, hd, he⟩, fun J hJ hJ0 => ?_⟩
    rw [key X hd he J hJ hJ0]
    rw [show Finset.Icc 1 1 = {1} by decide]
    apply Polynomial.funext; intro x
    simp [hq1, hq2]; ring
  · have hd : derivative (C (4/3) * X^3 : ℚ[X]) = (derivative (Hq 2))^2 := by
      apply Polynomial.funext; intro x
      rw [d2]; simp; ring
    have he : (C (4/3) * X^3 : ℚ[X]).eval 0 = 0 := by simp
    refine ⟨⟨_, hd, he⟩, fun J hJ hJ0 => ?_⟩
    rw [key _ hd he J hJ hJ0]
    rw [show Finset.Icc 1 2 = {1, 2} by decide]
    apply Polynomial.funext; intro x
    simp [hq1, hq2, hq4, Finset.sum_pair]
    norm_num [Nat.factorial, Nat.choose]; ring
  · have hd : derivative (C 9 * X + C (-6) * X^3 + C (9/5) * X^5 : ℚ[X]) = (derivative (Hq 3))^2 := by
      apply Polynomial.funext; intro x
      rw [d3]; simp; ring
    have he : (C 9 * X + C (-6) * X^3 + C (9/5) * X^5 : ℚ[X]).eval 0 = 0 := by simp
    refine ⟨⟨_, hd, he⟩, fun J hJ hJ0 => ?_⟩
    rw [key _ hd he J hJ hJ0]
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
    apply Polynomial.funext; intro x
    simp [hq1, hq2, hq3, hq4, hq6, Finset.sum_pair]
    norm_num [Nat.factorial, Nat.choose]; ring
  · have hd : derivative (C 48 * X^3 + C (-96/5) * X^5 + C (16/7) * X^7 : ℚ[X]) = (derivative (Hq 4))^2 := by
      apply Polynomial.funext; intro x
      rw [d4]; simp; ring
    have he : (C 48 * X^3 + C (-96/5) * X^5 + C (16/7) * X^7 : ℚ[X]).eval 0 = 0 := by simp
    refine ⟨⟨_, hd, he⟩, fun J hJ hJ0 => ?_⟩
    rw [key _ hd he J hJ hJ0]
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    apply Polynomial.funext; intro x
    simp [hq1, hq2, hq3, hq4, hq6, hq8, Finset.sum_pair]
    norm_num [Nat.factorial, Nat.choose]; ring
