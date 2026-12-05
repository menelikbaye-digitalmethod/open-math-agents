import OMAStatements.S_oeis_a392208
import Mathlib

namespace OMA.P_oeis_a392208

open Finset PowerSeries

private def hmul {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), (n.choose k : R) * f k * g (n - k)

private noncomputable def egf (f : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (f n : ℚ) / (n.factorial : ℚ)

private lemma egf_inj {f g : ℕ → ℤ} (h : egf f = egf g) : f = g := by
  ext n
  have hn := congr_arg (coeff n) h
  simp only [egf, coeff_mk] at hn
  have hq : (f n : ℚ) = (g n : ℚ) :=
    mul_right_cancel₀ (by positivity : ((n.factorial : ℚ)⁻¹) ≠ 0) (by simpa [div_eq_mul_inv] using hn)
  exact_mod_cast hq

private lemma egf_deriv (f : ℕ → ℤ) : derivative ℚ (egf f) = egf (fun n => f (n + 1)) := by
  ext n
  simp only [egf, coeff_derivative, coeff_mk, Nat.factorial_succ]
  push_cast
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [h1]

private lemma egf_mul (f g : ℕ → ℤ) : egf f * egf g = egf (hmul f g) := by
  ext n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i (egf f) * coeff j (egf g))]
  simp only [egf, coeff_mk, hmul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := by positivity
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have hn0 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hk0, hnk0, hn0]
  linear_combination (f k : ℚ) * (g (n - k) : ℚ) * hch.symm

private lemma hmul_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f g : ℕ → R) (n : ℕ) :
    φ (hmul f g n) = hmul (φ ∘ f) (φ ∘ g) n := by
  simp [hmul, map_sum, map_mul, map_natCast]

private lemma hmul_map_fun {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f g : ℕ → R) :
    φ ∘ hmul f g = hmul (φ ∘ f) (φ ∘ g) :=
  funext (hmul_map φ f g)

private lemma hmul_self_zmod2 (f : ℕ → ZMod 2) (n : ℕ) :
    hmul f f n = if n = 0 then f 0 ^ 2 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hmul, sq]
  · rw [if_neg hn.ne']
    unfold hmul
    let S1 := (range (n + 1)).filter fun k => 2 * k < n
    let S2 := (range (n + 1)).filter fun k => n < 2 * k
    let S0 := (range (n + 1)).filter fun k => 2 * k = n
    have hpart : ∑ k ∈ range (n + 1), (n.choose k : ZMod 2) * f k * f (n - k) =
        (∑ k ∈ S1, (n.choose k : ZMod 2) * f k * f (n - k)) +
        (∑ k ∈ S2, (n.choose k : ZMod 2) * f k * f (n - k)) +
        (∑ k ∈ S0, (n.choose k : ZMod 2) * f k * f (n - k)) := by
      have hu : range (n + 1) = S1 ∪ S2 ∪ S0 := by
        ext k; simp only [S1, S2, S0, mem_union, mem_filter, mem_range]; omega
      have hd12 : Disjoint S1 S2 := disjoint_left.mpr fun k h1 h2 => by
        simp only [S1, S2, mem_filter] at h1 h2; omega
      have hd120 : Disjoint (S1 ∪ S2) S0 := disjoint_left.mpr fun k h1 h2 => by
        simp only [S1, S2, S0, mem_union, mem_filter] at h1 h2; omega
      rw [hu, sum_union hd120, sum_union hd12]
    have h12 : ∑ k ∈ S1, (n.choose k : ZMod 2) * f k * f (n - k) =
        ∑ k ∈ S2, (n.choose k : ZMod 2) * f k * f (n - k) := by
      refine sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [S1, S2, mem_filter, mem_range] at hk ⊢; omega
      · intro a ha b hb hab; simp only [S1, mem_filter, mem_range] at ha hb; omega
      · intro k hk
        simp only [S2, mem_filter, mem_range] at hk
        exact ⟨n - k, by simp only [S1, mem_filter, mem_range]; omega, by omega⟩
      · intro k hk
        simp only [S1, mem_filter, mem_range] at hk
        rw [Nat.choose_symm (by omega), show n - (n - k) = k by omega]; ring
    have h0 : ∑ k ∈ S0, (n.choose k : ZMod 2) * f k * f (n - k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      simp only [S0, mem_filter, mem_range] at hk
      have h2k : n = 2 * k := hk.2.symm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hch : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ,
          show (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m by
            rw [← Nat.choose_symm (by omega)]; congr 1; omega]
        ring
      have hev : (n.choose (m + 1) : ZMod 2) = 0 := by
        rw [h2k, hch, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
      rw [hev, zero_mul, zero_mul]
    rw [hpart, h12, h0, add_zero]
    have : ∀ x : ZMod 2, x + x = 0 := by decide
    exact this _

private lemma hmul_delta_left {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    hmul (fun k => if k = 0 then (1 : R) else 0) f n = f n := by
  unfold hmul
  rw [sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (mem_range.mpr (Nat.succ_pos n)) h

private def target (n : ℕ) : ZMod 2 := if n % 3 = 0 then 0 else 1

private lemma target_recurrence (n : ℕ) :
    target (n + 2) = target (n + 1) +
      hmul (hmul target (fun k => target (k + 1))) (fun k => target (k + 2)) n := by
  let poly : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  let F4 := AdjoinRoot poly
  let ω : F4 := AdjoinRoot.root poly
  have hpoly_deg : poly.natDegree = 2 := by
    have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    have h2 : poly = Polynomial.X ^ 2 + (Polynomial.X + 1) := by simp [poly, add_assoc]
    rw [h2, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (lt_of_le_of_lt h1 (by simp)), Polynomial.natDegree_X_pow]
  have : Nontrivial F4 := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    rcases htop with ⟨q, hq⟩
    have hne : poly ≠ 0 := by intro h0; rw [h0] at hpoly_deg; simp at hpoly_deg
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have hdeg := congr_arg Polynomial.natDegree hq
    rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hne hq0, hpoly_deg] at hdeg
    omega
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root poly
    simpa [poly, ω] using h
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h2F4 : ∀ x : F4, x + x = 0 := fun x => by
    have h2 : (2 : F4) = 0 := by
      rw [← map_ofNat (AdjoinRoot.of poly) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    linear_combination x * h2
  have hpow_exp : ∀ α β : F4, ∀ m : ℕ, hmul (fun k => α ^ k) (fun k => β ^ k) m = (α + β) ^ m := by
    intro α β m
    rw [add_pow, hmul]
    refine sum_congr rfl fun k _ => by ring
  have htarget_eq : ∀ k : ℕ, AdjoinRoot.of poly (target k) = ω ^ k + (ω ^ 2) ^ k := by
    intro k
    have hmod : ω ^ k = ω ^ (k % 3) := by
      conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, hω3, one_pow, one_mul]
    have hmod2 : (ω ^ 2) ^ k = (ω ^ 2) ^ (k % 3) := by
      rw [← pow_mul, mul_comm 2 k, pow_mul, hmod, ← pow_mul, mul_comm (k % 3) 2, pow_mul]
    rw [hmod, hmod2]
    unfold target
    have hr : k % 3 < 3 := Nat.mod_lt k (by norm_num)
    interval_cases h : k % 3
    · simp [h2F4]
    · simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, map_one, pow_one]
      linear_combination h2F4 1 - hω
    · simp only [show (2 : ℕ) ≠ 0 by decide, ite_false, map_one]
      linear_combination h2F4 1 - hω - ω * hω3
  let c0 : ℕ → F4 := fun k => AdjoinRoot.of poly (target k)
  let c1 : ℕ → F4 := fun k => AdjoinRoot.of poly (target (k + 1))
  let c2 : ℕ → F4 := fun k => AdjoinRoot.of poly (target (k + 2))
  have hc01 : ∀ m : ℕ, hmul c0 c1 m = (1 : F4) - (0 : F4) ^ m := by
    intro m
    have hexp : hmul c0 c1 m =
        ω * hmul (fun k => ω ^ k) (fun k => ω ^ k) m +
        ω ^ 2 * hmul (fun k => ω ^ k) (fun k => (ω ^ 2) ^ k) m +
        ω * hmul (fun k => (ω ^ 2) ^ k) (fun k => ω ^ k) m +
        ω ^ 2 * hmul (fun k => (ω ^ 2) ^ k) (fun k => (ω ^ 2) ^ k) m := by
      simp only [hmul, c0, c1, htarget_eq]
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ _ (m - k), pow_succ _ (m - k)]; ring
    rw [hexp, hpow_exp, hpow_exp, hpow_exp, hpow_exp, h2F4 ω, h2F4 (ω ^ 2),
      show ω + ω ^ 2 = 1 by linear_combination hω - h2F4 1,
      show ω ^ 2 + ω = 1 by linear_combination hω - h2F4 1, one_pow]
    linear_combination (1 + (0 : F4) ^ m) * (hω - h2F4 1) + h2F4 ((0 : F4) ^ m)
  have hc012 : hmul (hmul c0 c1) c2 n = c1 n + c2 n := by
    have hfun : hmul c0 c1 = fun m => (1 : F4) - (0 : F4) ^ m := funext hc01
    rw [hfun]
    have hω4 : (ω ^ 2) ^ 2 = ω := by linear_combination ω * hω3
    have hexp : hmul (fun m => (1 : F4) - (0 : F4) ^ m) c2 n =
        ω ^ 2 * hmul (fun k => (1 : F4) ^ k) (fun k => ω ^ k) n +
        ω * hmul (fun k => (1 : F4) ^ k) (fun k => (ω ^ 2) ^ k) n -
        ω ^ 2 * hmul (fun k => (0 : F4) ^ k) (fun k => ω ^ k) n -
        ω * hmul (fun k => (0 : F4) ^ k) (fun k => (ω ^ 2) ^ k) n := by
      simp only [hmul, c2, htarget_eq, one_pow]
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add _ (n - k) 2, pow_add _ (n - k) 2, hω4]; ring
    rw [hexp, hpow_exp, hpow_exp, hpow_exp, hpow_exp, zero_add, zero_add,
      show (1 : F4) + ω = ω ^ 2 by linear_combination hω - h2F4 (ω ^ 2),
      show (1 : F4) + ω ^ 2 = ω by linear_combination hω - h2F4 ω]
    simp only [c1, c2, htarget_eq]
    rw [pow_succ _ n, pow_succ _ n, pow_add _ n 2, pow_add _ n 2, hω4]
    linear_combination -h2F4 (ω ^ 2 * ω ^ n + ω * (ω ^ 2) ^ n)
  apply RingHom.injective (AdjoinRoot.of poly)
  rw [map_add, hmul_map, hmul_map_fun]
  change c2 n = c1 n + hmul (hmul c0 c1) c2 n
  rw [hc012]
  linear_combination -h2F4 (c1 n)

private lemma prove_a392208 : type_of% @OMA.S_oeis_a392208.main := by
  intro a A hA ha0 hEq
  have hAegf : A = egf a := hA
  set B : PowerSeries ℚ := A * (derivative ℚ A) ^ 3
  have hB0 : constantCoeff B = 0 := by
    simp [B, hAegf, egf, ha0]
  have hsub : HasSubst B := HasSubst.of_constantCoeff_zero hB0
  have ha1 : a 1 = 1 := by
    have h0 := congr_arg constantCoeff hEq
    have hcs : constantCoeff (subst B (exp ℚ)) = 1 := by
      have h := PowerSeries.constantCoeff_subst hsub (exp ℚ)
      change constantCoeff (subst B (exp ℚ)) = _ at h
      rw [h, finsum_eq_single _ 0]
      · simp
      · intro d hd
        have hb0 : MvPowerSeries.constantCoeff B = 0 := hB0
        rw [map_pow, hb0, zero_pow hd, smul_zero]
    rw [hcs, hAegf, egf_deriv] at h0
    simp only [egf, constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    exact_mod_cast h0
  have hode : derivative ℚ (derivative ℚ A) =
      (((derivative ℚ A * derivative ℚ A) * (derivative ℚ A * derivative ℚ A)) * derivative ℚ A) +
      (3 : PowerSeries ℚ) * ((A * ((derivative ℚ A * derivative ℚ A) * derivative ℚ A)) *
        derivative ℚ (derivative ℚ A)) := by
    have hd := congr_arg (derivative ℚ) hEq
    rw [derivative_subst hsub, derivative_exp, ← hEq] at hd
    have hdB : derivative ℚ B =
        (derivative ℚ A) ^ 4 + 3 * A * (derivative ℚ A) ^ 2 * derivative ℚ (derivative ℚ A) := by
      simp only [B, Derivation.leibniz, derivative_pow, smul_eq_mul]
      ring
    rw [hdB] at hd
    linear_combination hd
  have hrecZ : ∀ n : ℕ, a (n + 2) =
      hmul (hmul (hmul (fun k => a (k + 1)) (fun k => a (k + 1)))
        (hmul (fun k => a (k + 1)) (fun k => a (k + 1)))) (fun k => a (k + 1)) n +
      3 * hmul (hmul a (hmul (hmul (fun k => a (k + 1)) (fun k => a (k + 1)))
        (fun k => a (k + 1)))) (fun k => a (k + 2)) n := by
    have hegf : egf (fun n => a (n + 2)) =
        egf (fun n =>
          hmul (hmul (hmul (fun k => a (k + 1)) (fun k => a (k + 1)))
            (hmul (fun k => a (k + 1)) (fun k => a (k + 1)))) (fun k => a (k + 1)) n +
          3 * hmul (hmul a (hmul (hmul (fun k => a (k + 1)) (fun k => a (k + 1)))
            (fun k => a (k + 1)))) (fun k => a (k + 2)) n) := by
      rw [hAegf, egf_deriv, egf_deriv] at hode
      simp only [egf_mul] at hode
      ext n
      have hn := congr_arg (coeff n) hode
      rw [map_add, ← map_ofNat C 3, coeff_C_mul] at hn
      simp only [egf, coeff_mk] at hn ⊢
      rw [hn]; push_cast; ring
    exact congr_fun (egf_inj hegf)
  let b : ℕ → ZMod 2 := fun n => (a n : ZMod 2)
  have hrec2 : ∀ n : ℕ, b (n + 2) =
      b (n + 1) + hmul (hmul b (fun k => b (k + 1))) (fun k => b (k + 2)) n := by
    intro n
    have h := congr_arg (Int.castRingHom (ZMod 2)) (hrecZ n)
    simp only [map_add, map_mul, map_ofNat, hmul_map, hmul_map_fun] at h
    have hsq : hmul (fun k => b (k + 1)) (fun k => b (k + 1)) =
        fun k => if k = 0 then (1 : ZMod 2) else 0 := by
      ext k; rw [hmul_self_zmod2]; simp [b, ha1]
    have hsq2 : hmul (fun k => if k = 0 then (1 : ZMod 2) else 0)
        (fun k => if k = 0 then (1 : ZMod 2) else 0) =
        fun k => if k = 0 then (1 : ZMod 2) else 0 := by
      ext k; rw [hmul_delta_left]
    have h3 : (3 : ZMod 2) = 1 := by decide
    change b (n + 2) = _ at h
    rw [show (Int.castRingHom (ZMod 2) ∘ fun k => a (k + 1)) = fun k => b (k + 1) from rfl,
      show (Int.castRingHom (ZMod 2) ∘ fun k => a (k + 2)) = fun k => b (k + 2) from rfl,
      show (Int.castRingHom (ZMod 2) ∘ a) = b from rfl, hsq, hsq2, h3, one_mul] at h
    have hd1 : hmul (fun k => if k = 0 then (1 : ZMod 2) else 0) (fun k => b (k + 1)) =
        fun k => b (k + 1) := funext (hmul_delta_left _)
    rw [hd1] at h
    exact h
  have hmatch : ∀ n : ℕ, b n = target n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [b, ha0, target]
      | 1 => simp [b, ha1, target]
      | m + 2 =>
        rw [hrec2 m, target_recurrence m, ih (m + 1) (by omega)]
        congr 1
        unfold hmul
        refine sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [b, ha0, target]
        · dsimp only
          rw [ih (m - k + 2) (by omega)]
          congr 2
          refine sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
          rw [ih j (by omega), ih (k - j + 1) (by omega)]
  intro n _
  have hbn := hmatch n
  have hev : Even (a n) ↔ b n = 0 := by
    rw [even_iff_two_dvd]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a n) 2).symm
  rw [hev, hbn]
  unfold target
  constructor
  · intro h
    by_contra hnd
    have hmod : n % 3 ≠ 0 := by omega
    rw [if_neg hmod] at h
    exact one_ne_zero h
  · intro hd
    rw [if_pos (Nat.mod_eq_zero_of_dvd hd)]

end OMA.P_oeis_a392208

theorem OMA.solution : type_of% @OMA.S_oeis_a392208.main :=
  OMA.P_oeis_a392208.prove_a392208
