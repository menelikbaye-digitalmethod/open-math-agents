import OMAStatements.S_oeis_a227051
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a227051

open OMA.S_oeis_a227051

private lemma sum_range_two_mul_add_one {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ r ∈ Finset.range (2 * n + 1), f r =
      (∑ k ∈ Finset.range (n + 1), f (2 * k)) + (∑ j ∈ Finset.range n, f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (f := fun k => f (2 * k)) (n + 1),
      Finset.sum_range_succ (f := fun j => f (2 * j + 1)) n]
    have h2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [h2]
    abel

/-- `(1 + t)^(2n)` split into its even- and odd-index halves. Specialising `t` to `±1, ±2`
(over `ℤ` and `ZMod 5`, where `2^2 = -1`) gives every binomial sum used below. -/
private lemma binom_split {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    (1 + t) ^ (2 * n) = ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : R) * (t ^ 2) ^ k +
      t * ∑ j ∈ Finset.range n, (t ^ 2) ^ j * (Nat.choose (2 * n) (2 * j + 1) : R) := by
  rw [add_comm, add_pow, sum_range_two_mul_add_one, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

private lemma halves_even (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ∣ ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℤ) ∧
    (2 : ℤ) ∣ ∑ j ∈ Finset.range n, (Nat.choose (2 * n) (2 * j + 1) : ℤ) := by
  have h1 := binom_split (1 : ℤ) n
  have h2 := binom_split (-1 : ℤ) n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [pow_succ, pow_mul] at h1 h2
  omega

private lemma denomCoeff_mod2 (k : ℕ) : (denomCoeff k : ZMod 2) = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [denomCoeff]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (halves_even k hk).2
  push_cast [denomCoeff] at this ⊢
  simp [show (-1 : ZMod 2) = 1 from rfl, this]

private lemma denomCoeff_mod5 (k : ℕ) :
    (denomCoeff k : ZMod 5) = 2 * (-1 : ZMod 5) ^ k - 1 := by
  have h1 := binom_split (2 : ZMod 5) k
  have h2 := binom_split (-2 : ZMod 5) k
  simp only [pow_mul, show (2 : ZMod 5) ^ 2 = -1 by decide, show (-2 : ZMod 5) ^ 2 = -1 by decide,
    show (1 + 2 : ZMod 5) ^ 2 = -1 by decide, show (1 + -2 : ZMod 5) ^ 2 = 1 by decide, one_pow] at h1 h2
  push_cast [denomCoeff]
  linear_combination (norm := ring_nf) h2 - h1
  reduce_mod_char

private lemma sum_cd_mod5 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ZMod 5) * denomCoeff k =
      3 * (-1 : ZMod 5) ^ m + 1 := by
  have h1 := binom_split (2 : ZMod 5) m
  have h2 := binom_split (-2 : ZMod 5) m
  have h3 := binom_split (1 : ZMod 5) m
  have h4 := binom_split (-1 : ZMod 5) m
  simp only [pow_mul, show (2 : ZMod 5) ^ 2 = -1 by decide, show (-2 : ZMod 5) ^ 2 = -1 by decide,
    show (1 + 2 : ZMod 5) ^ 2 = -1 by decide, show (1 + -2 : ZMod 5) ^ 2 = 1 by decide,
    show (1 + 1 : ZMod 5) ^ 2 = -1 by decide, show (1 + -1 : ZMod 5) ^ 2 = 0 by decide,
    zero_pow (by omega : m ≠ 0), neg_one_sq, one_pow, mul_one] at h1 h2 h3 h4
  simp only [denomCoeff_mod5, mul_sub, mul_one, Finset.sum_sub_distrib, mul_left_comm _ (2 : ZMod 5),
    ← Finset.mul_sum]
  linear_combination (norm := ring_nf) -(h1 + h2) - 2 * (h3 + h4)
  reduce_mod_char

private lemma prove_a227051 (a : ℕ → ℤ) (ha0 : a 0 = 1)
    (harec : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose (2 * n) (2 * k) : ℤ) * denomCoeff k * a (n - k) = 0)
    (n : ℕ) (hn : 1 ≤ n) : a n ≡ 3 [ZMOD 10] := by
  -- `a m` is odd: modulo 2 the recurrence reads `a m + ∑_{k ≥ 1} C(2m, 2k) = 0`.
  have hmod2 : ∀ m : ℕ, (a m : ZMod 2) = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [ha0]
      have hrec := congr_arg (Int.cast (R := ZMod 2)) (harec m hm)
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (halves_even m hm).1
      push_cast [denomCoeff_mod2, mul_one] at hrec h
      have e : ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (2 * m) (2 * k) : ZMod 2) * ((a (m - k) : ZMod 2) - 1) = a m - 1 := by
        rw [Finset.sum_eq_single 0 (fun k hk hk0 => by rw [ih _ (by omega), sub_self, mul_zero]) (by simp)]
        simp
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hrec, h] at e
      linear_combination -e
  -- `a m ≡ 3 (mod 5)` for `m ≥ 1`: compare the recurrence with `∑ C(2m, 2k) d(k) * 3`.
  have hmod5 : ∀ m : ℕ, 1 ≤ m → (a m : ZMod 5) = 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hrec := congr_arg (Int.cast (R := ZMod 5)) (harec m hm)
      push_cast at hrec
      have e : ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ZMod 5) * denomCoeff k *
          ((a (m - k) : ZMod 5) - 3) = a m - 3 - 2 * denomCoeff m := by
        rw [Finset.sum_eq_add 0 m (by omega)
          (fun k hk h => by rw [ih _ (by omega) (by simp at hk; omega), sub_self, mul_zero])
          (by simp) (by simp)]
        simp [ha0, show denomCoeff 0 = 1 by simp [denomCoeff]]
        ring
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at e
      rw [hrec, sum_cd_mod5 m hm, denomCoeff_mod5] at e
      linear_combination (norm := ring_nf) -e
      reduce_mod_char
  have h2 := (ZMod.intCast_eq_intCast_iff' (a n) 1 2).1 (by simpa using hmod2 n)
  have h5 := (ZMod.intCast_eq_intCast_iff' (a n) 3 5).1 (by simpa using hmod5 n hn)
  unfold Int.ModEq
  omega

end OMA.P_oeis_a227051

theorem OMA.solution : type_of% @OMA.S_oeis_a227051.main :=
  OMA.P_oeis_a227051.prove_a227051
