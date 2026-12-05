import OMAStatements.S_oeis_a051694
import Mathlib

/-!
# Two Fibonacci indices suffice for the least-multiple conjecture

Frobenius either fixes or interchanges the two distinct roots of X²-X-1.
The corresponding index p-1 or p+1 gives a Fibonacci multiple of p.
The gcd identity transfers a witness of simple divisibility to the least
positive Fibonacci multiple, as also observed in the desk note by @hiattco.
-/

namespace OMA.R_oeis_a051694_R1
open OMA.S_oeis_a051694

def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p → ¬ p^2 ∣ Nat.fib (p-1)

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p → ¬ p^2 ∣ Nat.fib (p+1)

lemma root_formula {K : Type*} [Field K] {a b : K}
    (ha : a^2 = a+1) (hb : b^2 = b+1) (n : ℕ) :
    (a-b) * (Nat.fib n : K) = a^n - b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [Nat.fib_add_two, Nat.cast_add, mul_add, h₀, h₁, pow_add a n 2, pow_add b n 2,
      ha, hb, pow_succ, pow_succ]
    ring

lemma fixed_power {K : Type*} [Field K] {a : K} {p : ℕ} (hp : 1 ≤ p)
    (ha : a ≠ 0) (h : a^p = a) : a^(p-1) = 1 := by
  apply mul_right_cancel₀ ha
  simpa [← pow_succ, Nat.sub_add_cancel hp] using h

lemma frobenius_indices (p : ℕ) (hp : p.Prime) (hlarge : 5 < p) :
    p ∣ Nat.fib (p-1) ∨ p ∣ Nat.fib (p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have nonzero (i : ℕ) (hi : 0 < i) (hlt : i < p) : (i : K) ≠ 0 := fun eq =>
    hlt.not_ge (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff K p i).mp eq))
  have hfive : (5 : K) ≠ 0 := nonzero 5 (by decide) hlarge
  have hdeg : (Polynomial.X^2 - Polynomial.X - 1 : Polynomial K).degree = 2 := by
    compute_degree!
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_root _ (hdeg.trans_ne (by decide))
  have ha : a^2 = a+1 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at ha'
    linear_combination ha'
  let b : K := 1-a
  have hb : b^2 = b+1 := by dsimp [b]; linear_combination ha
  have hab : a ≠ b := by
    intro eq
    change a = 1-a at eq
    exact hfive (by linear_combination (2*a-1) * eq - 4 * ha)
  have a0 : a ≠ 0 := fun e => by simp [e] at ha
  have b0 : b ≠ 0 := fun e => by simp [e] at hb
  have lift (n : ℕ) (e : a^n = b^n) : p ∣ Nat.fib n := by
    apply (CharP.cast_eq_zero_iff K p _).mp
    exact (mul_eq_zero.mp ((root_formula ha hb n).trans (sub_eq_zero.mpr e))).resolve_left
      (sub_ne_zero.mpr hab)
  have hpow : (a^p)^2 = a^p+1 := calc
    _ = (a^2)^p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := by rw [ha, add_pow_char, one_pow]
  have roots : (a^p-a)*(a^p-b) = 0 := by dsimp [b]; linear_combination hpow - ha
  have bp : b^p = 1 - a^p := by dsimp [b]; rw [sub_pow_char, one_pow]
  rcases mul_eq_zero.mp roots with e | e
  · have e' := sub_eq_zero.mp e
    have eb : b^p = b := by rw [bp, e']
    exact Or.inl (lift _ ((fixed_power (by omega) a0 e').trans (fixed_power (by omega) b0 eb).symm))
  · have e' := sub_eq_zero.mp e
    have eb : b^p = a := by rw [bp, e']; dsimp [b]; ring
    exact Or.inr (lift _ (by rw [pow_succ, pow_succ, e', eb, mul_comm]))

lemma least_from_simple {p k : ℕ} (hk : 0 < k) (hd : p ∣ Nat.fib k)
    (hs : ¬ p^2 ∣ Nat.fib k) : ∃ a,
    IsLeast (positiveFibonacciMultiples p) a ∧ ¬ p^2 ∣ a := by
  classical
  have ex : ∃ a, a ∈ positiveFibonacciMultiples p :=
    ⟨Nat.fib k, Nat.fib_pos.mpr hk, hd, k, rfl⟩
  let a := Nat.find ex
  have least : IsLeast (positiveFibonacciMultiples p) a :=
    ⟨Nat.find_spec ex, fun _ hx => Nat.find_min' ex hx⟩
  obtain ⟨ha, hp, t, ht⟩ := least.1
  have hg : Nat.gcd a (Nat.fib k) ∈ positiveFibonacciMultiples p :=
    ⟨Nat.gcd_pos_of_pos_left _ ha, Nat.dvd_gcd hp hd, Nat.gcd t k,
      by rw [ht, Nat.fib_gcd]⟩
  have eq := le_antisymm (least.2 hg) (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..))
  refine ⟨a,least,fun h => hs (dvd_trans h ?_)⟩
  conv_lhs => rw [eq]
  exact Nat.gcd_dvd_right ..

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a051694.main := by
  intro h₁ h₂ p hp
  by_cases hl : 5 < p
  · rcases frobenius_indices p hp hl with hd | hd
    · exact least_from_simple (by omega) hd (h₁ p hp hl)
    · exact least_from_simple (by omega) hd (h₂ p hp hl)
  · have small : p = 2 ∨ p = 3 ∨ p = 5 := by interval_cases p <;> norm_num at *
    rcases small with rfl | rfl | rfl
    · exact least_from_simple (k := 3) (by decide) (by decide) (by decide)
    · exact least_from_simple (k := 4) (by decide) (by decide) (by decide)
    · exact least_from_simple (k := 5) (by decide) (by decide) (by decide)

end OMA.R_oeis_a051694_R1
