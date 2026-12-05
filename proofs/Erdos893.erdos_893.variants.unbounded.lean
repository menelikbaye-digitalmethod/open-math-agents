import FormalConjectures.ErdosProblems.«893»

/-! Along `n_i = 2^i * 3^(2c)`, each doubling multiplies `σ 0 (2^(n_i) - 1)` by a coprime
factor `σ 0 (2^(n_i) + 1) ≥ 2c`, giving `(2c)^i ≤ f(n_i) ≤ c^i * f(n_0)` and a contradiction
for `i = f(n_0)`. -/

open Finset ArithmeticFunction Erdos893
open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @Erdos893.erdos_893.variants.unbounded := by
  rintro ⟨b, hb⟩
  obtain ⟨c, hc⟩ := exists_nat_gt (max b 1)
  have cpos : 0 < c := by exact_mod_cast (show (0 : ℝ) < c by linarith [le_max_right b 1])
  have term_le {n} (hn : 0 < n) : σ 0 (2 ^ n - 1) ≤ f n :=
    single_le_sum (f := fun j => σ 0 (2 ^ j - 1)) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hn, le_rfl⟩)
  have term_pos {n} (hn : 0 < n) : 0 < σ 0 (2 ^ n - 1) :=
    sigma_pos_iff.mpr (Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (by decide)))
  have bound {n} (hn : 0 < n) : f (2 * n) ≤ c * f n := by
    have hf : 0 < f n := (term_pos hn).trans_le (term_le hn)
    exact_mod_cast (div_le_iff₀ (by exact_mod_cast hf : (0 : ℝ) < f n)).mp
      ((hb (Set.mem_range_self n)).trans ((le_max_left ..).trans hc.le))
  let t := 2 * c
  let n (i : ℕ) := 2 ^ i * 3 ^ t
  have pos (i) : 0 < n i := by dsimp [n]; positivity
  have dbl (i) : n (i + 1) = 2 * n i := by dsimp [n]; ring
  have low (i : ℕ) : t ^ i ≤ σ 0 (2 ^ n i - 1) := by
    induction i with
    | zero => exact Nat.succ_le_of_lt (term_pos (pos 0))
    | succ i ih =>
      have hn := pos i
      have h2 : 2 ∣ 2 ^ n i := dvd_pow_self 2 hn.ne'
      have h1 : 1 ≤ 2 ^ n i := Nat.one_le_two_pow
      have cop : Nat.Coprime (2 ^ n i + 1) (2 ^ n i - 1) := by
        rw [show 2 ^ n i + 1 = 2 + (2 ^ n i - 1) by omega, Nat.coprime_add_self_left,
          Nat.coprime_two_left]
        exact ⟨2 ^ n i / 2 - 1, by omega⟩
      have hmul : σ 0 (2 ^ (2 * n i) - 1) = σ 0 (2 ^ n i + 1) * σ 0 (2 ^ n i - 1) := by
        conv_lhs => rw [mul_comm 2, pow_mul, ← one_pow 2, Nat.sq_sub_sq]
        exact isMultiplicative_sigma.map_mul_of_coprime cop
      rw [dbl, hmul, pow_succ, mul_comm (t ^ i)]
      refine Nat.mul_le_mul ?_ ih
      let x := 2 ^ 2 ^ i
      have hx : 1 < x := Nat.one_lt_pow (by positivity) (by decide)
      let F (j : ℕ) := x ^ 3 ^ j + 1
      have hinj : Function.Injective F := StrictMono.injective fun a b hab =>
        Nat.add_lt_add_right (Nat.pow_lt_pow_right hx (Nat.pow_lt_pow_right (by decide) hab)) _
      have hsub : (range t).image F ⊆ (F t).divisors := by
        rintro _ h; obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (mem_range.mp hj).le
        exact Nat.mem_divisors.mpr ⟨by
          simpa [F, hk, pow_add, pow_mul] using
            Odd.nat_add_dvd_pow_add_pow (x ^ 3 ^ j) 1 ((by decide : Odd 3).pow (n := k)),
          by dsimp [F]; omega⟩
      simpa [F, x, n, pow_mul, sigma_zero_apply, card_image_of_injective _ hinj] using card_le_card hsub
  have high (i : ℕ) : f (n i) ≤ c ^ i * f (n 0) := by
    induction i with
    | zero => simp
    | succ i ih => rw [dbl, pow_succ]; exact (bound (pos i)).trans (by nlinarith)
  have h := (low (f (n 0))).trans ((term_le (pos _)).trans (high _))
  rw [show t ^ f (n 0) = c ^ f (n 0) * 2 ^ f (n 0) by dsimp [t]; rw [mul_pow, mul_comm]] at h
  exact (not_le.mpr Nat.lt_two_pow_self) (Nat.le_of_mul_le_mul_left h (pow_pos cpos _))
