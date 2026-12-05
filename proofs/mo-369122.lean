import OMAStatements.S_mo_369122
import Mathlib

/-!
# Polynomials that arise from sums of first `n` `k`-th powers (MathOverflow 369122): proof

A proof that avoids Catalan's conjecture. If `P_k = Q^s` with `s ≥ 2`, evaluating at `2` gives
`Q(2)^s = 1 + 2^k`. A rational number whose `s`-th power is an integer is an integer, so
`y^s = 1 + 2^k` with `y = Q(2) ∈ ℤ`.
* If `s = 2t`, then `w = |y^t|` satisfies `(w-1)(w+1) = 2^k`; both factors are powers of `2`
  differing by `2`, so they are `2` and `4`, and `k = 3`.
* If `s` is odd, then `y > 1` is odd and `(y-1)(1 + y + ... + y^(s-1)) = 2^k`. The second factor
  is a sum of `s` odd numbers, hence odd, and at least `1 + y > 1`; an odd divisor of `2^k` is `1`,
  a contradiction.
`P_k` exists by Faulhaber's formula (`sum_Ico_pow`), and `P_3 = (X(X+1)/2)^2` because both sides
agree at every natural number.
-/

namespace OMA.P_mo_369122

open OMA.S_mo_369122 Polynomial Finset

theorem exists_P (k : ℕ) : ∃ P : Polynomial ℚ, IsPowerSum k P := by
  refine ⟨∑ i ∈ range (k + 1),
    C (bernoulli' i * ((k + 1).choose i : ℚ) / ((k : ℚ) + 1)) * X ^ (k + 1 - i), fun n => ?_⟩
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_pow, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem sum_cubes (n : ℕ) :
    ∑ m ∈ Icc 1 n, (m : ℚ) ^ 3 = ((n : ℚ) * (n + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_add_one_right_eq_Icc, ih]
    push_cast
    ring

theorem cube_square (P : Polynomial ℚ) (hP : IsPowerSum 3 P) :
    ∃ Q : Polynomial ℚ, P = Q ^ 2 := by
  refine ⟨C (1 / 2 : ℚ) * X * (X + 1), ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective
  intro n
  simp only [Set.mem_ofPred_eq, hP n, sum_cubes, eval_pow, eval_mul, eval_C, eval_X, eval_add,
    eval_one]
  ring

/-- `w^2 = 1 + 2^k` only for `k = 3`. -/
theorem sq_eq (w k : ℕ) (h : w ^ 2 = 1 + 2 ^ k) : k = 3 := by
  have hw : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp at h
      exact absurd h.symm (by positivity)
    · exact hw
  have hmul : (w - 1) * (w + 1) = 2 ^ k := by
    have : (w - 1) * (w + 1) + 1 = w ^ 2 := by
      obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    omega
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hmul)
  have hk : 2 ^ i * 2 ^ j = 2 ^ k := by rw [← hi', ← hj', hmul]
  rw [← pow_add] at hk
  have hk' := Nat.pow_right_injective (le_refl 2) hk
  have hd : 2 ^ j = 2 ^ i + 2 := by omega
  rcases i with _ | _ | i
  · -- 2^j = 3
    have : (2 : ℕ) ^ j % 2 = 1 := by rw [hd]; norm_num
    rcases j with _ | j
    · norm_num at hd
    · rw [pow_succ] at this; omega
  · -- 2^j = 4
    have : j = 2 := by
      have h4 : (2 : ℕ) ^ j = 2 ^ 2 := by rw [hd]; norm_num
      exact Nat.pow_right_injective (le_refl 2) h4
    omega
  · -- 4 ∣ 2^j and 4 ∣ 2^(i+2), so 4 ∣ 2
    rcases j with _ | _ | j
    · rw [pow_succ, pow_succ] at hd; norm_num at hd
    · rw [pow_succ, pow_succ] at hd; norm_num at hd
    · have e1 : (2 : ℕ) ^ (i + 1 + 1) = 2 ^ i * 2 * 2 := by ring
      have e2 : (2 : ℕ) ^ (j + 1 + 1) = 2 ^ j * 2 * 2 := by ring
      rw [e1, e2] at hd
      omega

/-- `y^s = 1 + 2^k` with `s ≥ 2` forces `k = 3`. -/
theorem int_pow_eq (y : ℤ) (s k : ℕ) (hs : 2 ≤ s) (h : y ^ s = 1 + 2 ^ k) : k = 3 := by
  rcases Nat.even_or_odd s with ⟨t, rfl⟩ | hodd
  · apply sq_eq (y ^ t).natAbs k
    have : ((y ^ t).natAbs : ℤ) ^ 2 = 1 + 2 ^ k := by
      rw [Int.natAbs_sq, ← pow_mul, mul_two, h]
    exact_mod_cast this
  · exfalso
    -- `y - 1` and the geometric sum multiply to `2^k`; the sum is odd and larger than `1`
    have hpos : 0 < y ^ s := by rw [h]; positivity
    have hy : 0 < y := hodd.pow_pos_iff.1 hpos
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h2 : y ^ s = 2 := by rw [h]; norm_num
      have : (2 : ℤ) ^ s ≤ y ^ s := by
        rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | h2y
        · simp at h2
        · exact pow_le_pow_left₀ (by norm_num) h2y s
      have : (2 : ℤ) ^ 2 ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
      omega
    have hyodd : Odd y := by
      have : Odd (y ^ s) := by
        rw [h]; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact ⟨2 ^ k', by ring⟩
      exact (Int.odd_pow.1 this).resolve_right (by omega)
    set g := ∑ i ∈ range s, y ^ i with hg
    have hgm : g * (y - 1) = 2 ^ k := by rw [hg, geom_sum_mul, h]; ring
    have hgodd : Odd g := by
      have : ∀ n : ℕ, Odd (∑ i ∈ range n, y ^ i) ↔ Odd n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, Int.odd_add, Nat.odd_add_one, ← ih]
          have : ¬ Even (y ^ n) := Int.not_even_iff_odd.2 hyodd.pow
          tauto
      exact (this s).2 hodd
    have hy2 : 2 ≤ y := by
      rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | h2y
      · simp at h
      · exact h2y
    have hg2 : 1 + y ≤ g := by
      obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
      rw [hg, sum_range_succ, sum_range_succ]
      have h1 : 1 ≤ y ^ u := one_le_pow₀ (by omega)
      have h2 : y ≤ y ^ (u + 1) := le_self_pow₀ (by omega) (by omega)
      have h3 : 0 ≤ ∑ i ∈ range u, y ^ i := Finset.sum_nonneg fun i _ => by positivity
      linarith
    -- `g` is an odd divisor of `2^k`, hence `g = 1`
    have hgpos : 0 < g := by omega
    have hdvd : g.natAbs ∣ 2 ^ k := by
      have : (g.natAbs : ℤ) ∣ (2 : ℤ) ^ k := by
        rw [Int.natAbs_of_nonneg hgpos.le]; exact Dvd.intro _ hgm
      exact_mod_cast this
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    have hgn : (g.natAbs : ℤ) = g := Int.natAbs_of_nonneg hgpos.le
    rcases i with _ | i
    · simp at hi; omega
    · have : Even g := by
        rw [← hgn, hi]; push_cast; exact ⟨2 ^ i, by ring⟩
      exact (Int.not_even_iff_odd.2 hgodd) this

theorem only_cube (k s : ℕ) (hs : 2 ≤ s) (P Q : Polynomial ℚ) (hP : IsPowerSum k P)
    (hPQ : P = Q ^ s) : k = 3 := by
  have h2 : (Q.eval 2) ^ s = 1 + 2 ^ k := by
    have := hP 2
    rw [hPQ, eval_pow] at this
    rw [show ((2 : ℕ) : ℚ) = 2 by norm_num] at this
    rw [this, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    push_cast
    ring
  obtain ⟨y, hy⟩ : ∃ y : ℤ, Q.eval 2 = y := by
    by_contra hn
    have hx : ((Q.eval 2 : ℚ) : ℝ) ^ s = ((1 + 2 ^ k : ℤ) : ℝ) := by
      have := congrArg (fun r : ℚ => (r : ℝ)) h2
      push_cast at this ⊢
      exact this
    exact Rat.not_irrational _ (irrational_nrt_of_notint_nrt s _ hx
      (fun ⟨y, hy'⟩ => hn ⟨y, by exact_mod_cast hy'⟩) (by omega))
  rw [hy] at h2
  exact int_pow_eq y s k hs (by exact_mod_cast h2)

end OMA.P_mo_369122

open OMA.S_mo_369122 OMA.P_mo_369122 in
theorem OMA.solution : type_of% @OMA.S_mo_369122.main :=
  ⟨exists_P, cube_square, only_cube⟩
