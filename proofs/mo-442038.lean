import OMAStatements.S_mo_442038
import Mathlib


open scoped BigOperators

-- Process the remaining powers in increasing order. At each step the least
-- remaining power divides both the target sum and the remaining summands,
-- so adding the next summand at most doubles the positive accumulator.
private theorem dyadic_sum_bound {ι : Type*} [DecidableEq ι] (e : ι → ℕ) (D : ℕ)
    (S : Finset ι) (he : ∀ j ∈ S, e j ≤ D) (acc : ℕ) (ha : 0 < acc)
    (hs : acc + (∑ j ∈ S, 2 ^ e j) = 2 ^ D) :
    2 ^ D ≤ acc * 2 ^ S.card := by
  induction S using Finset.strongInductionOn generalizing acc with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨j, hj, hmin⟩ := S.exists_min_image e hn
      have hr : 2 ^ e j ∣ ∑ k ∈ S, (2 : ℕ) ^ e k :=
        Finset.dvd_sum fun k hk => Nat.pow_dvd_pow 2 (hmin k hk)
      have ht : 2 ^ e j ∣ (2 : ℕ) ^ D := Nat.pow_dvd_pow 2 (he j hj)
      have hd : 2 ^ e j ∣ acc := by
        rw [← hs] at ht
        simpa using Nat.dvd_sub ht hr
      have hle : 2 ^ e j ≤ acc := Nat.le_of_dvd ha hd
      have hsplit : acc + 2 ^ e j + (∑ k ∈ S.erase j, 2 ^ e k) = 2 ^ D := by
        have hsum := Finset.sum_erase_add S (fun k => (2 : ℕ) ^ e k) hj
        omega
      have hbound := ih (S.erase j) (Finset.erase_ssubset hj)
        (fun k hk => he k (Finset.mem_of_mem_erase hk)) (acc + 2 ^ e j) (by omega) hsplit
      calc
        2 ^ D ≤ (acc + 2 ^ e j) * 2 ^ (S.erase j).card := hbound
        _ ≤ (acc * 2) * 2 ^ (S.erase j).card := by
          exact Nat.mul_le_mul_right _ (by omega)
        _ = acc * 2 ^ S.card := by
          have hc := Finset.card_erase_of_mem hj
          have hcard : S.card = (S.erase j).card + 1 := by
            have hp := Finset.card_pos.mpr hn
            omega
          rw [hcard, pow_succ]
          ac_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hs ⊢
      simpa using hs.ge

theorem OMA.solution : type_of% @OMA.S_mo_442038.main := by
  intro n hn a b
  let P : Polynomial ℤ := ∑ i, Polynomial.X ^ a i * (1 - Polynomial.X) ^ b i
  have heval (x : ℝ) : (P.map (Int.castRingHom ℝ)).eval x =
      ∑ i, x ^ a i * (1 - x) ^ b i := by
    simp [P, Polynomial.map_sum, Polynomial.eval_finsetSum]
  change (∀ θ : ℝ, _) ↔ (∀ i, a i + b i < n) ∧ P = 1
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hsin : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
        rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hcos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
        rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      let d (i : Fin n) := a i + b i
      have hhalf : ∑ i, (1 / 2 : ℝ) ^ d i = 1 := by
        simpa only [d, pow_mul, hsin, hcos, ← pow_add] using h (Real.pi / 4)
      intro i
      obtain ⟨j, _, hmax⟩ := (Finset.univ : Finset (Fin n)).exists_max_image d
        ⟨i, Finset.mem_univ i⟩
      let D := d j
      let e (k : Fin n) := D - d k
      have hd (k : Fin n) : d k ≤ D := hmax k (Finset.mem_univ k)
      have hsum : ∑ k, (2 : ℕ) ^ e k = 2 ^ D := by
        have hterm (k : Fin n) : (1 / 2 : ℝ) ^ d k * 2 ^ D = 2 ^ e k := by
          have hde : d k + e k = D := Nat.add_sub_of_le (hd k)
          calc
            (1 / 2 : ℝ) ^ d k * 2 ^ D = (1 / 2 : ℝ) ^ d k * 2 ^ (d k + e k) := by rw [hde]
            _ = 2 ^ e k := by
              rw [pow_add (2 : ℝ) (d k) (e k), ← mul_assoc, ← mul_pow]
              norm_num
        have hs := congrArg (fun y : ℝ => y * 2 ^ D) hhalf
        change (∑ k, (1 / 2 : ℝ) ^ d k) * 2 ^ D = 1 * 2 ^ D at hs
        rw [Finset.sum_mul, one_mul] at hs
        simp only [hterm] at hs
        exact_mod_cast hs
      have hj : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
      have hsplit : 1 + (∑ k ∈ Finset.univ.erase j, (2 : ℕ) ^ e k) = 2 ^ D := by
        have hh := Finset.sum_erase_add Finset.univ (fun k => (2 : ℕ) ^ e k) hj
        have he : e j = 0 := Nat.sub_self _
        rw [he, pow_zero, hsum] at hh
        omega
      have hbound := dyadic_sum_bound e D (Finset.univ.erase j)
        (fun k _ => Nat.sub_le _ _) 1 (by decide) hsplit
      rw [one_mul, Finset.card_erase_of_mem hj, Finset.card_univ, Fintype.card_fin] at hbound
      have hmono : StrictMono (fun m : ℕ => (2 : ℕ) ^ m) :=
        strictMono_nat_of_lt_succ fun m => by
          rw [pow_succ]
          have hpos : 0 < (2 : ℕ) ^ m := by positivity
          omega
      have hD : D ≤ n - 1 := hmono.le_iff_le.mp hbound
      have hi := hd i
      change a i + b i < n
      change a i + b i ≤ D at hi
      omega
    · apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
      rw [Polynomial.map_one]
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).mono ?_
      intro x hx
      have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.1
      have hx1 : Real.sqrt x ≤ 1 := by
        nlinarith [Real.sqrt_nonneg x, hx.2]
      let θ := Real.arcsin (Real.sqrt x)
      have hsin : Real.sin θ ^ 2 = x := by
        rw [show Real.sin θ = Real.sqrt x from Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) hx1, hsq]
      have hcos : Real.cos θ ^ 2 = 1 - x := by
        linarith [Real.sin_sq_add_cos_sq θ]
      change (P.map (Int.castRingHom ℝ)).eval x = (1 : Polynomial ℝ).eval x
      rw [heval, Polynomial.eval_one]
      simpa only [pow_mul, hsin, hcos] using h θ
  · rintro ⟨_, h⟩ θ
    have hval := heval (Real.sin θ ^ 2)
    rw [h, Polynomial.map_one, Polynomial.eval_one] at hval
    have hcos : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    simpa only [hcos, pow_mul] using hval.symm

