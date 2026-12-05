import OMAStatements.S_oeis_a165940
import Mathlib

namespace OMA.S_oeis_a165940

open PowerSeries BigOperators

private def expLogCoeffs (C : ℕ → ℤ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      (∑ k : Fin (n + 1), (C (k.val + 1) : ℚ) * expLogCoeffs C (n - k.val)) / ((n + 1 : ℕ) : ℚ)
termination_by n => n
decreasing_by
  have := k.isLt
  omega

private noncomputable def expLogSeries (C : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk (expLogCoeffs C)

private def isIntegerSeries (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n F = (z : ℚ)

/-- Differential equation characterizing `expLogSeries C`:
`X * (expLogSeries C)' = (expLogSeries C) * (∑_{n ≥ 1} C(n) * X^n)`. -/
private lemma expLogSeries_ode (C : ℕ → ℤ) :
    PowerSeries.X * PowerSeries.derivative ℚ (expLogSeries C) =
      expLogSeries C * PowerSeries.mk fun n => if n = 0 then 0 else (C n : ℚ) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
      simp
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, expLogSeries,
          PowerSeries.coeff_mk, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i (PowerSeries.mk (expLogCoeffs C)) *
              PowerSeries.coeff j (PowerSeries.mk fun m => if m = 0 then 0 else (C m : ℚ)))]
      rw [expLogCoeffs]
      have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [div_mul_cancel₀ _ hpos]
      rw [Finset.sum_range_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.sub_self]
      simp only [↓reduceIte, mul_zero, add_zero]
      -- Reverse the sum `i ↦ n - i`!
      rw [Fin.sum_univ_eq_sum_range (fun k => (C (k + 1) : ℚ) * expLogCoeffs C (n - k)) (n + 1)]
      rw [← Finset.sum_range_reflect (fun k => (C (k + 1) : ℚ) * expLogCoeffs C (n - k)) (n + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < n + 1 := Finset.mem_range.mp hi
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hne : n + 1 - i ≠ 0 := by omega
      have h1 : n + 1 - 1 - i + 1 = n + 1 - i := by omega
      have h2 : n - (n + 1 - 1 - i) = i := by omega
      simp only [hne, ↓reduceIte, h1, h2]
      ring


/-- Integer-coefficient power series `(1 - X^d)^(-m)` for `d ≥ 1` and `m : ℤ`. -/
private noncomputable def eulerFactor (d : ℕ) (m : ℤ) : PowerSeries ℚ :=
  if 0 ≤ m then
    ((PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0) ^ m.toNat)
  else
    ((1 - PowerSeries.X ^ d) ^ (-m).toNat)

private lemma isIntegerSeries_mul {f g : PowerSeries ℚ}
    (hf : isIntegerSeries f) (hg : isIntegerSeries g) : isIntegerSeries (f * g) := by
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  choose zf hzf using hf
  choose zg hzg using hg
  refine ⟨∑ k ∈ Finset.range (n + 1), zf k * zg (n - k), ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hzf k, hzg (n - k), Int.cast_mul]

private lemma isIntegerSeries_one : isIntegerSeries (1 : PowerSeries ℚ) := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private lemma isIntegerSeries_pow {f : PowerSeries ℚ} (hf : isIntegerSeries f) :
    ∀ k : ℕ, isIntegerSeries (f ^ k)
  | 0 => by simpa using isIntegerSeries_one
  | k + 1 => by rw [pow_succ]; exact isIntegerSeries_mul (isIntegerSeries_pow hf k) hf

private lemma isIntegerSeries_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, isIntegerSeries (f i)) : isIntegerSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegerSeries_one
  | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact isIntegerSeries_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isIntegerSeries_eulerFactor (d : ℕ) (m : ℤ) : isIntegerSeries (eulerFactor d m) := by
  unfold eulerFactor
  split_ifs
  · apply isIntegerSeries_pow
    intro n; rw [PowerSeries.coeff_mk]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · apply isIntegerSeries_pow
    intro n; rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    refine ⟨(if n = 0 then 1 else 0) - (if n = d then 1 else 0), ?_⟩
    push_cast; split_ifs <;> ring

private lemma geom_mul_one_sub (d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d) * (PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0) = 1 := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ d ≤ 0 := by omega
    simp [hnot]
  · simp only [hn0, ↓reduceIte]
    by_cases hle : d ≤ n
    · simp only [hle, ↓reduceIte, PowerSeries.coeff_mk]
      have hiff : d ∣ n - d ↔ d ∣ n := by
        constructor
        · intro h; rw [← Nat.sub_add_cancel hle]; exact dvd_add h (dvd_refl d)
        · intro h; exact (Nat.dvd_sub_self_right.mpr (Or.inl h))
      by_cases hdiv : d ∣ n
      · simp [hdiv, hiff.mpr hdiv]
      · simp [hdiv, mt hiff.mp hdiv]
    · simp only [hle, ↓reduceIte, sub_zero]
      have hndiv : ¬ d ∣ n := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp [hndiv]

private lemma coeff_zero_eulerFactor (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    PowerSeries.coeff 0 (eulerFactor d m) = 1 := by
  unfold eulerFactor
  split_ifs
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_mk]
    simp
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_sub, map_one, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero, one_pow]

private lemma eulerFactor_ode (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    PowerSeries.X * PowerSeries.derivative ℚ (eulerFactor d m) =
      eulerFactor d m * PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (m : ℚ)) else 0 := by
  set G : PowerSeries ℚ := PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0
  have hG : (1 - PowerSeries.X ^ d) * G = 1 := geom_mul_one_sub d hd
  have hG_tail : PowerSeries.mk (fun n => if n ≠ 0 ∧ d ∣ n then (1 : ℚ) else 0) =
      PowerSeries.X ^ d * G := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    by_cases hle : d ≤ n
    · have hn0 : n ≠ 0 := by omega
      simp only [hle, hn0, ne_eq, not_false_eq_true, true_and, ↓reduceIte, G, PowerSeries.coeff_mk]
      have hiff : d ∣ n - d ↔ d ∣ n := by
        constructor
        · intro h; rw [← Nat.sub_add_cancel hle]; exact dvd_add h (dvd_refl d)
        · intro h; exact Nat.dvd_sub_self_right.mpr (Or.inl h)
      by_cases hdiv : d ∣ n
      · simp [hdiv, hiff.mpr hdiv]
      · simp [hdiv, mt hiff.mp hdiv]
    · simp only [hle, ↓reduceIte]
      split_ifs with h
      · exfalso; exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) h.2)
      · rfl
  have hRHS_eq :
      PowerSeries.mk (fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (m : ℚ)) else 0) =
      PowerSeries.C ((d : ℚ) * (m : ℚ)) * (PowerSeries.X ^ d * G) := by
    rw [← hG_tail]
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    split_ifs <;> ring
  rw [hRHS_eq]
  have hd_one_sub : PowerSeries.X * PowerSeries.derivative ℚ (1 - PowerSeries.X ^ d) =
      -PowerSeries.C (d : ℚ) * PowerSeries.X ^ d := by
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, mul_neg, Derivation.leibniz_pow,
        PowerSeries.derivative_X, smul_eq_mul, mul_one, nsmul_eq_mul]
    have hX : PowerSeries.X * ((d : PowerSeries ℚ) * PowerSeries.X ^ (d - 1)) =
        PowerSeries.C (d : ℚ) * PowerSeries.X ^ d := by
      have hpow : (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X ^ (d - 1) = PowerSeries.X ^ d := by
        rw [← pow_succ']; congr 1; omega
      rw [show (d : PowerSeries ℚ) = PowerSeries.C (d : ℚ) by rw [map_natCast]]
      linear_combination PowerSeries.C (d : ℚ) * hpow
    rw [hX]; ring
  have hdG : PowerSeries.X * PowerSeries.derivative ℚ G =
      PowerSeries.C (d : ℚ) * PowerSeries.X ^ d * G * G := by
    have hdiff := congr_arg (fun f => PowerSeries.X * PowerSeries.derivative ℚ f) hG
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, mul_zero, mul_add] at hdiff
    simp only [smul_eq_mul] at hdiff
    have h1 : PowerSeries.X * (G * PowerSeries.derivative ℚ (1 - PowerSeries.X ^ d)) =
        -PowerSeries.C (d : ℚ) * PowerSeries.X ^ d * G := by
      calc
        PowerSeries.X * (G * PowerSeries.derivative ℚ (1 - PowerSeries.X ^ d))
          = G * (PowerSeries.X * PowerSeries.derivative ℚ (1 - PowerSeries.X ^ d)) := by ring
        _ = G * (-PowerSeries.C (d : ℚ) * PowerSeries.X ^ d) := by rw [hd_one_sub]
        _ = -PowerSeries.C (d : ℚ) * PowerSeries.X ^ d * G := by ring
    have h2 : (1 - PowerSeries.X ^ d) * (PowerSeries.X * PowerSeries.derivative ℚ G) =
        PowerSeries.C (d : ℚ) * PowerSeries.X ^ d * G := by
      linear_combination hdiff - h1
    calc
      PowerSeries.X * PowerSeries.derivative ℚ G
        = ((1 - PowerSeries.X ^ d) * G) * (PowerSeries.X * PowerSeries.derivative ℚ G) := by
            rw [hG, one_mul]
      _ = G * ((1 - PowerSeries.X ^ d) * (PowerSeries.X * PowerSeries.derivative ℚ G)) := by ring
      _ = G * (PowerSeries.C (d : ℚ) * PowerSeries.X ^ d * G) := by rw [h2]
      _ = PowerSeries.C (d : ℚ) * PowerSeries.X ^ d * G * G := by ring
  unfold eulerFactor
  split_ifs with hm
  · cases hk : m.toNat with
    | zero =>
        have hm0 : (m : ℚ) = 0 := by
          have h1 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
          rw [hk] at h1
          exact_mod_cast h1.symm
        simp [hm0]
    | succ k =>
        have hmk : ((k + 1 : ℕ) : ℚ) = (m : ℚ) := by
          have : ((k + 1 : ℕ) : ℤ) = m := by rw [← hk]; exact Int.toNat_of_nonneg hm
          exact_mod_cast this
        rw [Derivation.leibniz_pow, nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]
        change PowerSeries.X * (((k + 1 : ℕ) : PowerSeries ℚ) * (G ^ k * PowerSeries.derivative ℚ G)) = _
        calc
          PowerSeries.X * (((k + 1 : ℕ) : PowerSeries ℚ) * (G ^ k * PowerSeries.derivative ℚ G))
            = ((k + 1 : ℕ) : PowerSeries ℚ) * G ^ k * (PowerSeries.X * PowerSeries.derivative ℚ G) := by ring
          _ = ((k + 1 : ℕ) : PowerSeries ℚ) * G ^ k * (PowerSeries.C (d : ℚ) * PowerSeries.X ^ d * G * G) := by
                rw [hdG]
          _ = G ^ (k + 1) * (PowerSeries.C ((d : ℚ) * (m : ℚ)) * (PowerSeries.X ^ d * G)) := by
                rw [pow_succ, ← hmk, map_mul, show ((k + 1 : ℕ) : PowerSeries ℚ) =
                  PowerSeries.C ((k + 1 : ℕ) : ℚ) by rw [map_natCast]]
                ring
  · cases hk : (-m).toNat with
    | zero =>
        have hm0 : (m : ℚ) = 0 := by
          have h1 : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
          rw [hk] at h1
          have hmz : m = 0 := by omega
          exact_mod_cast hmz
        simp [hm0]
    | succ k =>
        have hmk : ((k + 1 : ℕ) : ℚ) = -(m : ℚ) := by
          have : ((k + 1 : ℕ) : ℤ) = -m := by rw [← hk]; exact Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [Derivation.leibniz_pow, nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]
        calc
          PowerSeries.X * (((k + 1 : ℕ) : PowerSeries ℚ) * ((1 - PowerSeries.X ^ d) ^ k *
              PowerSeries.derivative ℚ (1 - PowerSeries.X ^ d)))
            = ((k + 1 : ℕ) : PowerSeries ℚ) * (1 - PowerSeries.X ^ d) ^ k *
                (PowerSeries.X * PowerSeries.derivative ℚ (1 - PowerSeries.X ^ d)) := by ring
          _ = ((k + 1 : ℕ) : PowerSeries ℚ) * (1 - PowerSeries.X ^ d) ^ k *
                (-PowerSeries.C (d : ℚ) * PowerSeries.X ^ d) := by rw [hd_one_sub]
          _ = ((k + 1 : ℕ) : PowerSeries ℚ) * (1 - PowerSeries.X ^ d) ^ k *
                (-PowerSeries.C (d : ℚ) * PowerSeries.X ^ d) * ((1 - PowerSeries.X ^ d) * G) := by
                rw [hG, mul_one]
          _ = (1 - PowerSeries.X ^ d) ^ (k + 1) *
                (PowerSeries.C ((d : ℚ) * (m : ℚ)) * (PowerSeries.X ^ d * G)) := by
                have hm_eq : PowerSeries.C (m : ℚ) = -((k + 1 : ℕ) : PowerSeries ℚ) := by
                  have h1 : (m : ℚ) = -((k + 1 : ℕ) : ℚ) := by linarith
                  rw [h1, map_neg, map_natCast]
                rw [pow_succ, map_mul, hm_eq]
                ring

/-- Product rule for `X * (∏ f_i)' = (∏ f_i) * ∑ (X * f_i' / f_i)`. -/
private lemma prod_eulerFactor_ode (N : ℕ) (M : ℕ → ℤ) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ d ∈ Finset.Icc 1 N, eulerFactor d (M d)) =
      (∏ d ∈ Finset.Icc 1 N, eulerFactor d (M d)) *
        ∑ d ∈ Finset.Icc 1 N,
          PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (M d : ℚ)) else 0 := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.prod_insert hnot, Finset.sum_insert hnot, Derivation.leibniz,
          smul_eq_mul, smul_eq_mul, mul_add]
      set P := ∏ d ∈ Finset.Icc 1 N, eulerFactor d (M d)
      set F := eulerFactor (N + 1) (M (N + 1))
      have hF := eulerFactor_ode (N + 1) (by omega) (M (N + 1))
      calc
        PowerSeries.X * (F * PowerSeries.derivative ℚ P) +
            PowerSeries.X * (P * PowerSeries.derivative ℚ F)
          = F * (PowerSeries.X * PowerSeries.derivative ℚ P) +
              P * (PowerSeries.X * PowerSeries.derivative ℚ F) := by ring
        _ = F * (P * ∑ d ∈ Finset.Icc 1 N,
                PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (M d : ℚ)) else 0) +
              P * (F * PowerSeries.mk fun n =>
                if n ≠ 0 ∧ (N + 1) ∣ n then (((N + 1 : ℕ) : ℚ) * (M (N + 1) : ℚ)) else 0) := by
              rw [ih, hF]
        _ = F * P * (PowerSeries.mk (fun n =>
                if n ≠ 0 ∧ (N + 1) ∣ n then (((N + 1 : ℕ) : ℚ) * (M (N + 1) : ℚ)) else 0) +
              ∑ d ∈ Finset.Icc 1 N,
                PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (M d : ℚ)) else 0) := by
              ring

/-- **Direction ⇐**: If `C(n) = ∑_{d ∣ n} d * M(d)` for some `M : ℕ → ℤ`,
then `expLogSeries C` has integer coefficients! -/
private lemma isIntegerSeries_of_euler_decomp (C M : ℕ → ℤ)
    (hCM : ∀ n : ℕ, 1 ≤ n → C n = ∑ d ∈ Nat.divisors n, (d : ℤ) * M d) :
    isIntegerSeries (expLogSeries C) := by
  intro N
  set P : PowerSeries ℚ := ∏ d ∈ Finset.Icc 1 N, eulerFactor d (M d)
  have hP_int : isIntegerSeries P :=
    isIntegerSeries_prod _ _ fun d _ => isIntegerSeries_eulerFactor d (M d)
  -- Show `coeff n P = coeff n (expLogSeries C)` for all `n ≤ N`!
  have hagree : ∀ n ≤ N, PowerSeries.coeff n P = PowerSeries.coeff n (expLogSeries C) := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
          have hP0 : PowerSeries.coeff 0 P = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
            refine Finset.prod_eq_one fun d hd => ?_
            rw [← PowerSeries.coeff_zero_eq_constantCoeff]
            exact coeff_zero_eulerFactor d (Finset.mem_Icc.mp hd).1 (M d)
          rw [hP0, expLogSeries, PowerSeries.coeff_mk, expLogCoeffs]
      | succ n =>
          have hP_ode := congr_arg (PowerSeries.coeff (n + 1)) (prod_eulerFactor_ode N M)
          have hE_ode := congr_arg (PowerSeries.coeff (n + 1)) (expLogSeries_ode C)
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => PowerSeries.coeff i P *
                  PowerSeries.coeff j (∑ d ∈ Finset.Icc 1 N,
                    PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then ((d : ℚ) * (M d : ℚ)) else 0))] at hP_ode
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => PowerSeries.coeff i (expLogSeries C) *
                  PowerSeries.coeff j (PowerSeries.mk fun m => if m = 0 then 0 else (C m : ℚ)))] at hE_ode
          have hsum_eq :
              ∑ k ∈ Finset.range (n + 2),
                PowerSeries.coeff k P *
                  PowerSeries.coeff (n + 1 - k) (∑ d ∈ Finset.Icc 1 N,
                    PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then ((d : ℚ) * (M d : ℚ)) else 0) =
              ∑ k ∈ Finset.range (n + 2),
                PowerSeries.coeff k (expLogSeries C) *
                  PowerSeries.coeff (n + 1 - k) (PowerSeries.mk fun m => if m = 0 then 0 else (C m : ℚ)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkl : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            by_cases hkeq : k = n + 1
            · subst hkeq; simp [map_sum]
            · rw [ih k (by omega) (by omega)]
              congr 1
              rw [map_sum, PowerSeries.coeff_mk]
              have hm_pos : 1 ≤ n + 1 - k := by omega
              have hm_ne : n + 1 - k ≠ 0 := by omega
              simp only [hm_ne, ne_eq, not_false_eq_true, true_and, ↓reduceIte, PowerSeries.coeff_mk]
              rw [← Finset.sum_filter]
              have hfilt : (Finset.Icc 1 N).filter (fun d => d ∣ n + 1 - k) = Nat.divisors (n + 1 - k) := by
                ext d
                simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
                constructor
                · intro ⟨_, hd⟩; exact ⟨hd, hm_ne⟩
                · intro ⟨hd, _⟩
                  exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm_pos,
                    le_trans (Nat.le_of_dvd hm_pos hd) (by omega)⟩, hd⟩
              rw [hfilt, hCM (n + 1 - k) hm_pos, Int.cast_sum]
              refine Finset.sum_congr rfl fun d _ => by push_cast; ring
          rw [hsum_eq, ← hE_ode] at hP_ode
          have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
          exact mul_right_cancel₀ hpos hP_ode
  obtain ⟨z, hz⟩ := hP_int N
  exact ⟨z, (hagree N (le_refl N)).symm.trans hz⟩



/-- Binomial lifting: for any `b : ℤ`, prime `p`, `r ≥ 1`, `p^r ∣ (b^(p^r) - b^(p^(r-1)))`. -/
private lemma pow_prime_pow_sub_dvd {p : ℕ} (hp : p.Prime) (b : ℤ) :
    ∀ r : ℕ, 1 ≤ r → ((p ^ r : ℕ) : ℤ) ∣ (b ^ (p ^ r) - b ^ (p ^ (r - 1)))
  | 0, h => by omega
  | 1, _ => by
      simp only [pow_one, Nat.sub_self, pow_zero]
      have : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [ZMod.pow_card]
  | r + 2, _ => by
      have ih := pow_prime_pow_sub_dvd hp b (r + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      obtain ⟨t, ht⟩ := ih
      set u : ℤ := b ^ (p ^ r)
      have hbu : b ^ (p ^ (r + 1)) = u + ((p ^ (r + 1) : ℕ) : ℤ) * t := by linarith
      have hpow1 : b ^ (p ^ (r + 2)) = (b ^ (p ^ (r + 1))) ^ p := by
        rw [← pow_mul, ← pow_succ]
      have hpow2 : b ^ (p ^ (r + 1)) = u ^ p := by
        simp only [u, ← pow_mul, ← pow_succ]
      have hr2 : r + 2 - 1 = r + 1 := by omega
      rw [hr2, hpow1]
      nth_rw 1 [hbu]
      rw [add_comm u, add_pow, Finset.sum_range_succ', Nat.sub_zero, ← hpow2]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
        add_sub_cancel_right]
      refine Finset.dvd_sum fun j hj => ?_
      have hjlt : j < p := Finset.mem_range.mp hj
      by_cases hjp : j + 1 = p
      · rw [hjp]
        have hdvd : ((p ^ (r + 2) : ℕ) : ℤ) ∣ (((p ^ (r + 1) : ℕ) : ℤ) * t) ^ p := by
          rw [mul_pow, ← Nat.cast_pow, ← pow_mul]
          refine dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p ?_)) _
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      · have hch : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) (by omega)
        have hch_z : (p : ℤ) ∣ (Nat.choose p (j + 1) : ℤ) := Int.natCast_dvd_natCast.mpr hch
        have hpow_z : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (((p ^ (r + 1) : ℕ) : ℤ) * t) ^ (j + 1) := by
          conv_rhs => rw [pow_succ']
          exact dvd_mul_of_dvd_left (dvd_mul_right _ t) _
        have hprod : ((p ^ (r + 2) : ℕ) : ℤ) ∣
            (((p ^ (r + 1) : ℕ) : ℤ) * t) ^ (j + 1) * (Nat.choose p (j + 1) : ℤ) := by
          rw [pow_succ, Nat.cast_mul]
          exact mul_dvd_mul hpow_z hch_z
        have hre : (((p ^ (r + 1) : ℕ) : ℤ) * t) ^ (j + 1) * u ^ (p - (j + 1)) *
            (Nat.choose p (j + 1) : ℤ) =
            u ^ (p - (j + 1)) * ((((p ^ (r + 1) : ℕ) : ℤ) * t) ^ (j + 1) * (Nat.choose p (j + 1) : ℤ)) := by
          ring
        rw [hre]
        exact dvd_mul_of_dvd_right hprod _


/-- Divisibility of the Möbius convolution by `d` from Gauss congruences:
if `C` satisfies Gauss congruences at all prime powers, then
`d ∣ ∑_{k ∣ d} μ(d / k) * C(k)` for every `d ≥ 1`! -/
private lemma dvd_moebius_sum_of_gauss_cong (C : ℕ → ℤ)
    (hC : ∀ {p r m : ℕ}, p.Prime → 1 ≤ r → 1 ≤ m → ¬ p ∣ m →
      ((p ^ r : ℕ) : ℤ) ∣ (C (p ^ r * m) - C (p ^ (r - 1) * m)))
    (d : ℕ) (hd : 1 ≤ d) :
    (d : ℤ) ∣ ∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k := by
  -- Suffices to show `p^r ∣ sum` for every prime power `p^r ‖ d`, by strong induction on `d`!
  -- Better: use `Nat.Coprime` decomposition `d = p^r * u` with `p ∤ u`!
  have hprime_pow : ∀ {p r u : ℕ}, p.Prime → 1 ≤ r → 1 ≤ u → ¬ p ∣ u →
      ((p ^ r : ℕ) : ℤ) ∣
        ∑ k ∈ Nat.divisors (p ^ r * u), (ArithmeticFunction.moebius (p ^ r * u / k) : ℤ) * C k := by
    intro p r u hp hr hu hpu
    -- Reindex by `t = d / k` (`∑_{t ∣ d} μ(t) * C(d / t)`)!
    have hreidx :
        ∑ k ∈ Nat.divisors (p ^ r * u), (ArithmeticFunction.moebius (p ^ r * u / k) : ℤ) * C k =
        ∑ t ∈ Nat.divisors (p ^ r * u), (ArithmeticFunction.moebius t : ℤ) * C (p ^ r * u / t) := by
      refine Finset.sum_nbij (fun k => p ^ r * u / k) ?_ ?_ ?_ ?_
      · intro k hk
        have hkd := (Nat.mem_divisors.mp hk).1
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hkd, Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega)⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Nat.mem_divisors.mp hk₁).1
        have h2 := (Nat.mem_divisors.mp hk₂).1
        have hpos : 0 < p ^ r * u := Nat.mul_pos (pow_pos hp.pos r) hu
        have h1' : k₁ * (p ^ r * u / k₁) = p ^ r * u := Nat.mul_div_cancel' h1
        have h2' : k₂ * (p ^ r * u / k₂) = p ^ r * u := Nat.mul_div_cancel' h2
        have hdiv_pos : 0 < p ^ r * u / k₁ := Nat.div_pos (Nat.le_of_dvd hpos h1) (Nat.pos_of_dvd_of_pos h1 hpos)
        dsimp at heq
        rw [← heq] at h2'
        exact Nat.eq_of_mul_eq_mul_right hdiv_pos (h1'.trans h2'.symm)
      · intro t ht
        have htd := (Nat.mem_divisors.mp ht).1
        have hpos : 0 < p ^ r * u := Nat.mul_pos (pow_pos hp.pos r) hu
        refine ⟨p ^ r * u / t, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd htd,
          Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega)⟩, ?_⟩
        exact Nat.div_div_self htd (by omega)
      · intro k hk
        have hkd := (Nat.mem_divisors.mp hk).1
        have hpos : 0 < p ^ r * u := Nat.mul_pos (pow_pos hp.pos r) hu
        rw [Nat.div_div_self hkd (by omega)]
    rw [hreidx]
    -- Reindex `t ∈ divisors (p^r * u)` as `(i, s) ∈ range (r + 1) ×ˢ divisors u` via `(i, s) ↦ p^i * s`!
    have hsplit :
        ∑ t ∈ Nat.divisors (p ^ r * u), (ArithmeticFunction.moebius t : ℤ) * C (p ^ r * u / t) =
        ∑ x ∈ Finset.range (r + 1) ×ˢ Nat.divisors u,
          (ArithmeticFunction.moebius (p ^ x.1 * x.2) : ℤ) * C (p ^ r * u / (p ^ x.1 * x.2)) := by
      symm
      refine Finset.sum_nbij (fun x => p ^ x.1 * x.2) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 : x.1 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hx).1)
        have h2 : x.2 ∣ u := (Nat.mem_divisors.mp (Finset.mem_product.mp hx).2).1
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.pow_dvd_pow p h1) h2,
          Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega)⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp at heq
        have hs1 : x₁.2 ∣ u := (Nat.mem_divisors.mp (Finset.mem_product.mp hx₁).2).1
        have hs2 : x₂.2 ∣ u := (Nat.mem_divisors.mp (Finset.mem_product.mp hx₂).2).1
        have hnp1 : ¬ p ∣ x₁.2 := fun h => hpu (dvd_trans h hs1)
        have hnp2 : ¬ p ∣ x₂.2 := fun h => hpu (dvd_trans h hs2)
        have hi : x₁.1 = x₂.1 := by
          have h1 : (p ^ x₁.1 * x₁.2).factorization p = x₁.1 := by
            rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_dvd_of_pos hs1 hu).ne',
                Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd hnp1, add_zero]
          have h2 : (p ^ x₂.1 * x₂.2).factorization p = x₂.1 := by
            rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_dvd_of_pos hs2 hu).ne',
                Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd hnp2, add_zero]
          rw [← h1, heq, h2]
        have hs : x₁.2 = x₂.2 := by
          rw [hi] at heq
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos x₂.1) heq
        exact Prod.ext hi hs
      · intro t ht
        have htd : t ∣ p ^ r * u := (Nat.mem_divisors.mp ht).1
        obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp htd
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
        exact ⟨(i, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Nat.mem_divisors.mpr ⟨hb, by omega⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hsplit, Finset.sum_product_right]
    refine Finset.dvd_sum fun s hs => ?_
    have hsu : s ∣ u := (Nat.mem_divisors.mp hs).1
    have hps : ¬ p ∣ s := fun h => hpu (dvd_trans h hsu)
    have hcop_ps : Nat.Coprime p s := hp.coprime_iff_not_dvd.mpr hps
    have hus_pos : 1 ≤ u / s := Nat.div_pos (Nat.le_of_dvd hu hsu) (Nat.pos_of_dvd_of_pos hsu hu)
    have hpus : ¬ p ∣ u / s := fun h => hpu (dvd_trans h (Nat.div_dvd_of_dvd hsu))
    -- Split `range (r + 1)` into `i = 0`, `i = 1`, and `i ≥ 2` (where `moebius (p^i * s) = 0`)!
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    dsimp only
    simp only [Nat.succ_eq_add_one]
    have hzero :
        ∑ i ∈ Finset.range r',
          (ArithmeticFunction.moebius (p ^ (i + 1 + 1) * s) : ℤ) *
            C (p ^ (r' + 1) * u / (p ^ (i + 1 + 1) * s)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnsq : ¬ Squarefree (p ^ (i + 1 + 1) * s) := by
        intro hsq
        have hp2 : p * p ∣ p ^ (i + 1 + 1) * s := by
          have : p * p ∣ p ^ (i + 1 + 1) := by
            rw [← sq]; exact Nat.pow_dvd_pow p (by omega)
          exact dvd_mul_of_dvd_left this s
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
    rw [hzero, zero_add]
    have h0 : p ^ (r' + 1) * u / (p ^ 0 * s) = p ^ (r' + 1) * (u / s) := by
      rw [pow_zero, one_mul, Nat.mul_div_assoc _ hsu]
    have h1 : p ^ (r' + 1) * u / (p ^ 1 * s) = p ^ r' * (u / s) := by
      rw [pow_one, pow_succ', mul_assoc, Nat.mul_div_mul_left _ _ hp.pos, Nat.mul_div_assoc _ hsu]
    have hmu1 : (ArithmeticFunction.moebius (p ^ 1 * s) : ℤ) = -(ArithmeticFunction.moebius s : ℤ) := by
      rw [pow_one, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ps,
          ArithmeticFunction.moebius_apply_prime hp]
      ring
    rw [zero_add, h0, h1, hmu1, pow_zero, one_mul]
    have hcomb : -(ArithmeticFunction.moebius s : ℤ) * C (p ^ r' * (u / s)) +
        (ArithmeticFunction.moebius s : ℤ) * C (p ^ (r' + 1) * (u / s)) =
        (ArithmeticFunction.moebius s : ℤ) *
          (C (p ^ (r' + 1) * (u / s)) - C (p ^ r' * (u / s))) := by ring
    rw [hcomb]
    have hstep : ((p ^ (r' + 1) : ℕ) : ℤ) ∣
        (C (p ^ (r' + 1) * (u / s)) - C (p ^ r' * (u / s))) := by
      simpa [Nat.add_sub_cancel] using hC hp (show 1 ≤ r' + 1 by omega) hus_pos hpus
    exact dvd_mul_of_dvd_right hstep _
  -- Combine all prime-power divisibilities via `Nat.prod_factorization_pow_eq_self`!
  have hd_ne : d ≠ 0 := by omega
  have hprod_eq : (∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℤ)) = (d : ℤ) := by
    rw [← Nat.cast_prod, ← Nat.support_factorization d]
    exact_mod_cast Nat.prod_factorization_pow_eq_self hd_ne
  rw [← hprod_eq]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    exact (((Nat.coprime_primes hp' hq').mpr hpq).pow _ _).isCoprime
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hr : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hpow_dvd : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
    set r := d.factorization p
    set u := d / p ^ r
    have hdu : p ^ r * u = d := Nat.mul_div_cancel' hpow_dvd
    have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hpow_dvd) (pow_pos hp'.pos r)
    have hpu : ¬ p ∣ u := by
      intro h
      have hpow1 : p ^ (r + 1) ∣ d := by
        rw [← hdu, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ r) h
      have hle := (hp'.pow_dvd_iff_le_factorization hd_ne).mp hpow1
      omega
    rw [← hdu]
    exact hprime_pow hp' hr hu_pos hpu

/-- **Direction ⇐ (Gauss congruence version)**:
if `C` satisfies Gauss congruences at all prime powers, then `expLogSeries C` has integer coefficients! -/
private lemma isIntegerSeries_of_gauss_cong (C : ℕ → ℤ)
    (hC : ∀ {p r m : ℕ}, p.Prime → 1 ≤ r → 1 ≤ m → ¬ p ∣ m →
      ((p ^ r : ℕ) : ℤ) ∣ (C (p ^ r * m) - C (p ^ (r - 1) * m))) :
    isIntegerSeries (expLogSeries C) := by
  let M : ℕ → ℤ := fun d =>
    if d = 0 then 0 else (∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k) / (d : ℤ)
  apply isIntegerSeries_of_euler_decomp C M
  intro n hn
  have hd_mul : ∀ d ∈ Nat.divisors n,
      (d : ℤ) * M d = ∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    simp only [M, show d ≠ 0 by omega, ↓reduceIte]
    exact Int.mul_ediv_cancel' (dvd_moebius_sum_of_gauss_cong C hC d hd1)
  rw [Finset.sum_congr rfl hd_mul]
  -- Apply Möbius inversion: `∑_{d ∣ n} ∑_{k ∣ d} μ(d / k) * C(k) = C(n)`!
  -- Rewrite as `∑_{k ∣ n} C(k) * (∑_{t ∣ n / k} μ(t))` and use `∑_{t ∣ m} μ(t) = [m = 1]`!
  have hswap :
      ∑ d ∈ Nat.divisors n, ∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k =
      ∑ k ∈ Nat.divisors n, C k * ∑ t ∈ Nat.divisors (n / k), (ArithmeticFunction.moebius t : ℤ) := by
    have h1 :
        ∑ d ∈ Nat.divisors n, ∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k =
        ∑ p ∈ (Nat.divisors n).sigma Nat.divisors, (ArithmeticFunction.moebius (p.1 / p.2) : ℤ) * C p.2 :=
      Finset.sum_sigma' (Nat.divisors n) Nat.divisors
        (fun d k => (ArithmeticFunction.moebius (d / k) : ℤ) * C k)
    have h2 :
        ∑ k ∈ Nat.divisors n, C k * ∑ t ∈ Nat.divisors (n / k), (ArithmeticFunction.moebius t : ℤ) =
        ∑ p ∈ (Nat.divisors n).sigma (fun k => Nat.divisors (n / k)),
          C p.1 * (ArithmeticFunction.moebius p.2 : ℤ) := by
      rw [← Finset.sum_sigma' (Nat.divisors n) (fun k => Nat.divisors (n / k))
        (fun k t => C k * (ArithmeticFunction.moebius t : ℤ))]
      refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    rw [h1, h2]
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hd := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).1).1
      have hk := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1
      have hkn : p.2 ∣ n := dvd_trans hk hd
      have hpos : 0 < p.2 := Nat.pos_of_dvd_of_pos hkn (by omega)
      have hdiv_pos : 0 < n / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hkn) hpos
      refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hkn, by omega⟩,
        Nat.mem_divisors.mpr ⟨?_, Nat.ne_of_gt hdiv_pos⟩⟩
      obtain ⟨c, hc⟩ := hd
      obtain ⟨e, he⟩ := hk
      refine ⟨c, ?_⟩
      rw [hc, he, mul_assoc, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hk1 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp₁).2).1
      have hk2 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp₂).2).1
      have h2eq : p₁.2 = p₂.2 := congr_arg Sigma.fst heq
      have hdiv : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by
        simpa [h2eq] using (Sigma.mk.inj_iff.mp heq).2
      have h1eq : p₁.1 = p₂.1 := by
        rw [← Nat.mul_div_cancel' hk1, ← Nat.mul_div_cancel' hk2, hdiv, h2eq]
      exact Sigma.ext h1eq (heq_of_eq h2eq)
    · intro q hq
      have hkn := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hq).1).1
      have htn := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hq).2).1
      have hpos : 0 < q.1 := Nat.pos_of_dvd_of_pos hkn (by omega)
      refine ⟨⟨q.1 * q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, by
          have htpos : 0 < q.2 := Nat.pos_of_dvd_of_pos htn (Nat.div_pos (Nat.le_of_dvd (by omega) hkn) hpos)
          positivity⟩⟩, ?_⟩
      · have := Nat.mul_dvd_mul_left q.1 htn
        rwa [Nat.mul_div_cancel' hkn] at this
      · ext
        · rfl
        · exact heq_of_eq (Nat.mul_div_cancel_left q.2 hpos)
    · intro p _; ring
  rw [hswap, Finset.sum_eq_single n]
  · rw [Nat.div_self (by omega)]; simp
  · intro k hk hne
    have hkn := (Nat.mem_divisors.mp hk).1
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkn (by omega)
    have hdiv_gt : n / k ≠ 1 := by
      intro h1
      have := Nat.mul_div_cancel' hkn
      rw [h1, mul_one] at this
      exact hne this
    have hmu0 : ∑ t ∈ Nat.divisors (n / k), (ArithmeticFunction.moebius t : ℤ) = 0 := by
      have h := congr_arg (fun f : ArithmeticFunction ℤ => f (n / k))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, if_neg hdiv_gt] at h
      rw [← h, Nat.sum_divisorsAntidiagonal
        (fun x y => ArithmeticFunction.moebius x * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) y)]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hdiv_pos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkn) hk_pos
      have ht_dvd := (Nat.mem_divisors.mp ht).1
      have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht_dvd hdiv_pos
      have hq_pos : 0 < n / k / t := Nat.div_pos (Nat.le_of_dvd hdiv_pos ht_dvd) ht_pos
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hq_pos.ne']
    rw [hmu0, mul_zero]
  · intro h; exfalso; exact h (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)


/-- Helper: a rational q is p-integral (∃ num : ℤ, ∃ den : ℕ, ¬ p ∣ den ∧ q = num / den). -/
private def isPInt (p : ℕ) (q : ℚ) : Prop :=
  ∃ (num : ℤ) (den : ℕ), ¬ p ∣ den ∧ q = (num : ℚ) / (den : ℚ)

private lemma isPInt_int {p : ℕ} (hp : p.Prime) (z : ℤ) : isPInt p (z : ℚ) :=
  ⟨z, 1, hp.not_dvd_one, by simp⟩

private lemma isPInt_zero (p : ℕ) (hp : p.Prime) : isPInt p 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

private lemma isPInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : isPInt p x) (hy : isPInt p y) :
    isPInt p (x + y) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by intro h; subst h; exact hb (dvd_zero p))
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by intro h; subst h; exact hd (dvd_zero p))
  refine ⟨a * d + c * b, b * d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
  push_cast; field_simp [hb0, hd0]

private lemma isPInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : isPInt p x) (hy : isPInt p y) :
    isPInt p (x * y) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  refine ⟨a * c, b * d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
  push_cast; ring

private lemma isPInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, isPInt p (f i)) : isPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_zero p hp
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact isPInt_add hp (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isPInt_div_nat {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : isPInt p x)
    {u : ℕ} (hu : ¬ p ∣ u) : isPInt p (x / (u : ℚ)) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  refine ⟨a, b * u, fun h => (hp.dvd_mul.mp h).elim hb hu, ?_⟩
  rw [div_div, Nat.cast_mul]

private lemma not_dvd_den_of_isPInt {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : isPInt p q) :
    ¬ p ∣ q.den := by
  obtain ⟨a, b, hb, heq⟩ := hq
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
  have h1 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq] at heq
    have hqd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hbq0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    field_simp [hqd0, hbq0] at heq
    linarith
  have hz : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h1
  intro hpd
  have hpdz : (p : ℤ) ∣ (q.den : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  have hprod : (p : ℤ) ∣ q.num * (b : ℤ) := by rw [hz]; exact dvd_mul_of_dvd_right hpdz a
  have hpn : (p : ℤ) ∣ q.num := by
    have hcop : IsCoprime (p : ℤ) (b : ℤ) := (hp.coprime_iff_not_dvd.mpr hb).isCoprime
    exact hcop.dvd_of_dvd_mul_right hprod
  have hp_num : p ∣ q.num.natAbs := by
    obtain ⟨t, ht⟩ := hpn
    exact ⟨t.natAbs, by
      have := congr_arg Int.natAbs ht
      simpa [Int.natAbs_mul] using this⟩
  have hcop_q : Nat.Coprime q.num.natAbs q.den := q.reduced
  exact hp.not_dvd_one (hcop_q ▸ Nat.dvd_gcd hp_num hpd)

/-- Part 1: a165940 n is 2-integral for every 
 : ℕ! -/
private lemma isPInt_two_a165940 : ∀ n : ℕ, isPInt 2 (a165940 n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
        refine ⟨1, 1, by decide, ?_⟩
        simp [a165940, a165940SeriesCoeffs]
    | succ n =>
        set N := n + 1
        set v := N.factorization 2
        set u := N / 2 ^ v
        have hN_pos : 0 < N := Nat.succ_pos n
        have hpow_dvd : 2 ^ v ∣ N := Nat.ordProj_dvd N 2
        have hNu : 2 ^ v * u = N := Nat.mul_div_cancel' hpow_dvd
        have h2u : ¬ 2 ∣ u := by
          intro h
          have hpow1 : 2 ^ (v + 1) ∣ N := by
            rw [← hNu, pow_succ]; exact Nat.mul_dvd_mul_left (2 ^ v) h
          have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hN_pos.ne').mp hpow1
          omega
        have hv_lt : v < N := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd hN_pos hpow_dvd)
        have ha_eq : a165940 N =
            (∑ k : Fin N,
              (2 : ℚ) ^ (2 * (k.val + 1) * (n - k.val) + (k.val + 1) - v) * a165940 (n - k.val)) /
              (u : ℚ) := by
          have hN_cast : (N : ℚ) = (2 : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hNu.symm
          have h2v0 : (2 : ℚ) ^ v ≠ 0 := by positivity
          have hu0 : (u : ℚ) ≠ 0 := by
            exact_mod_cast (show u ≠ 0 by intro h; rw [h, mul_zero] at hNu; omega)
          rw [a165940, a165940SeriesCoeffs, mul_div_assoc', hN_cast, Finset.mul_sum,
              ← div_div, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hklt : k.val < N := k.isLt
          have hexp_ge : v ≤ 2 * (k.val + 1) * (n - k.val) + (k.val + 1) := by
            by_cases hkeq : k.val = n
            · omega
            · have h1 : 1 ≤ n - k.val := by omega
              have h2 : 1 ≤ k.val + 1 := by omega
              have h3 : (k.val + 1) + (n - k.val) = N := by omega
              nlinarith
          have hexp_eq : N ^ 2 + N =
              (k.val + 1) ^ 2 + ((n - k.val) ^ 2 + (n - k.val)) +
              (2 * (k.val + 1) * (n - k.val) + (k.val + 1) - v) + v := by
            have hsum : (k.val + 1) + (n - k.val) = N := by omega
            have h1 : N ^ 2 + N =
                (k.val + 1) ^ 2 + ((n - k.val) ^ 2 + (n - k.val)) +
                (2 * (k.val + 1) * (n - k.val) + (k.val + 1)) := by
              zify [hsum]; nlinarith
            omega
          rw [a165940]
          have h2k0 : (2 : ℚ) ^ ((k.val + 1) ^ 2) ≠ 0 := by positivity
          rw [hexp_eq, pow_add, pow_add, pow_add]
          field_simp [h2v0, h2k0]
        rw [ha_eq]
        refine isPInt_div_nat Nat.prime_two ?_ h2u
        refine isPInt_sum Nat.prime_two Finset.univ _ fun k _ => ?_
        refine isPInt_mul Nat.prime_two ?_ (ih (n - k.val) (by omega))
        exact ⟨(2 ^ (2 * (k.val + 1) * (n - k.val) + (k.val + 1) - v) : ℕ), 1, by decide, by simp⟩

/-- Part 2: For every odd prime p, a165940 N is p-integral! -/
private lemma isPInt_odd_a165940 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) :
    isPInt p (a165940 N) := by
  set K := (N + 1) * (N + 2) / 2
  have hK_pos : 1 ≤ K := by
    have : 2 ≤ (N + 1) * (N + 2) := by nlinarith
    omega
  have hcop2 : Nat.Coprime 2 (p ^ K) := by
    have hnp2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    exact (hp.coprime_iff_not_dvd.mpr hnp2).symm.pow_right K
  have : NeZero (p ^ K) := ⟨(pow_pos hp.pos K).ne'⟩
  let inv2 : ℤ := (((ZMod.unitOfCoprime 2 hcop2)⁻¹ : (ZMod (p ^ K))ˣ).val.val : ℤ)
  have h2inv : ((p ^ K : ℕ) : ℤ) ∣ (2 * inv2 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (2 : ZMod (p ^ K)) * (inv2 : ZMod (p ^ K)) = 1 := by
      simp only [inv2, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact (ZMod.unitOfCoprime 2 hcop2).mul_inv
    push_cast; rw [h1, sub_self]
  let C : ℕ → ℤ := fun k => inv2 ^ (k ^ 2)
  have hC_int : isIntegerSeries (expLogSeries C) := by
    apply isIntegerSeries_of_gauss_cong C
    intro q r m hq hr hm _
    have h1 := pow_prime_pow_sub_dvd hq (inv2 ^ (m ^ 2)) (2 * r) (by omega)
    have h2 := pow_prime_pow_sub_dvd hq (inv2 ^ (m ^ 2)) (2 * r - 1) (by omega)
    have h1' : ((q ^ r : ℕ) : ℤ) ∣
        ((inv2 ^ (m ^ 2)) ^ (q ^ (2 * r)) - (inv2 ^ (m ^ 2)) ^ (q ^ (2 * r - 1))) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow q (by omega))) h1
    have h2' : ((q ^ r : ℕ) : ℤ) ∣
        ((inv2 ^ (m ^ 2)) ^ (q ^ (2 * r - 1)) - (inv2 ^ (m ^ 2)) ^ (q ^ (2 * r - 1 - 1))) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow q (by omega))) h2
    have hadd := dvd_add h1' h2'
    have hEq1 : C (q ^ r * m) = (inv2 ^ (m ^ 2)) ^ (q ^ (2 * r)) := by
      simp only [C, ← pow_mul, mul_pow, ← pow_mul]
      congr 1; ring
    have hEq2 : C (q ^ (r - 1) * m) = (inv2 ^ (m ^ 2)) ^ (q ^ (2 * r - 1 - 1)) := by
      simp only [C, ← pow_mul, mul_pow, ← pow_mul]
      congr 1
      have : (r - 1) * 2 = 2 * r - 1 - 1 := by omega
      rw [this, mul_comm]
    rw [hEq1, hEq2]
    simpa [sub_add_sub_cancel] using hadd
  -- Prove by strong induction on n <= N
  -- is (p ^ (K - n * (n + 1) / 2) : ℚ) * y for some p-integral y!
  have hdiff : ∀ n ≤ N, ∃ y : ℚ, isPInt p y ∧
      a165940SeriesCoeffs n - expLogCoeffs C n = (p ^ (K - n * (n + 1) / 2) : ℚ) * y := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
          exact ⟨0, isPInt_zero p hp, by simp [a165940SeriesCoeffs, expLogCoeffs]⟩
      | succ n =>
          set M := n + 1
          set v := M.factorization p
          set u := M / p ^ v
          have hM_pos : 0 < M := Nat.succ_pos n
          have hpow_dvd : p ^ v ∣ M := Nat.ordProj_dvd M p
          have hMu : p ^ v * u = M := Nat.mul_div_cancel' hpow_dvd
          have hpu : ¬ p ∣ u := by
            intro h
            have hpow1 : p ^ (v + 1) ∣ M := by
              rw [← hMu, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ v) h
            have hle := (hp.pow_dvd_iff_le_factorization hM_pos.ne').mp hpow1
            omega
          have hv_le : v ≤ M := by
            have h2v : v < 2 ^ v := Nat.lt_two_pow_self
            have h2p : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
            have hpm : p ^ v ≤ M := Nat.le_of_dvd hM_pos hpow_dvd
            omega
          have htri_step : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
            have h1 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
            have h2 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
            rw [h2, Nat.add_mul_div_left _ _ (by omega)]
          have htri_le : (n + 1) * (n + 2) / 2 ≤ K := by
            exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
          -- Rewrite a165940SeriesCoeffs (n + 1) - expLogCoeffs C (n + 1) term by term!
          have hterm_diff : ∀ k : Fin M, ∃ z : ℚ, isPInt p z ∧
              ((1 : ℚ) / (2 : ℚ) ^ ((k.val + 1) ^ 2)) * a165940SeriesCoeffs (n - k.val) -
              (C (k.val + 1) : ℚ) * expLogCoeffs C (n - k.val) =
              (p ^ (K - n * (n + 1) / 2) : ℚ) * z := by
            intro k
            obtain ⟨y, hy_int, hy_eq⟩ := ih (n - k.val) (by omega) (by omega)
            have hf_int : isPInt p (a165940SeriesCoeffs (n - k.val)) := by
              obtain ⟨zC, hzC⟩ := hC_int (n - k.val)
              have hCeq : expLogCoeffs C (n - k.val) = (zC : ℚ) := by simpa [expLogSeries] using hzC
              have hfeq : a165940SeriesCoeffs (n - k.val) =
                  (zC : ℚ) + (p ^ (K - (n - k.val) * (n - k.val + 1) / 2) : ℚ) * y := by
                linarith
              rw [hfeq]
              refine isPInt_add hp (isPInt_int hp zC) (isPInt_mul hp ?_ hy_int)
              exact ⟨(p ^ (K - (n - k.val) * (n - k.val + 1) / 2) : ℕ), 1, hp.not_dvd_one, by simp⟩
            have hcoeff_diff : ∃ w : ℚ, isPInt p w ∧
                ((1 : ℚ) / (2 : ℚ) ^ ((k.val + 1) ^ 2)) - (C (k.val + 1) : ℚ) =
                (p ^ K : ℚ) * w := by
              have hdvd_pow : ((p ^ K : ℕ) : ℤ) ∣ (1 - (2 * inv2) ^ ((k.val + 1) ^ 2)) := by
                have h := dvd_trans h2inv (sub_dvd_pow_sub_pow (2 * inv2) 1 ((k.val + 1) ^ 2))
                simpa using dvd_neg.mpr h
              obtain ⟨t, ht⟩ := hdvd_pow
              have h2nd : ¬ p ∣ 2 ^ ((k.val + 1) ^ 2) := by
                intro h
                have := hp.dvd_of_dvd_pow h
                exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
              refine ⟨(t : ℚ) / ((2 ^ ((k.val + 1) ^ 2) : ℕ) : ℚ),
                ⟨t, 2 ^ ((k.val + 1) ^ 2), h2nd, rfl⟩, ?_⟩
              have h2pos : (2 : ℚ) ^ ((k.val + 1) ^ 2) ≠ 0 := by positivity
              have ht_q : (1 : ℚ) - (2 : ℚ) ^ ((k.val + 1) ^ 2) * (C (k.val + 1) : ℚ) =
                  (p ^ K : ℚ) * (t : ℚ) := by
                have ht' : (1 : ℤ) - (2 : ℤ) ^ ((k.val + 1) ^ 2) * C (k.val + 1) =
                    ((p ^ K : ℕ) : ℤ) * t := by
                  simpa [C, mul_pow] using ht
                exact_mod_cast ht'
              push_cast
              field_simp [h2pos]
              linarith
            obtain ⟨w, hw_int, hw_eq⟩ := hcoeff_diff
            have hle1 : K - n * (n + 1) / 2 ≤ K := Nat.sub_le _ _
            have hle2 : K - n * (n + 1) / 2 ≤ K - (n - k.val) * (n - k.val + 1) / 2 := by
              apply Nat.sub_le_sub_left
              exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
            set e1 := K - (K - n * (n + 1) / 2)
            set e2 := (K - (n - k.val) * (n - k.val + 1) / 2) - (K - n * (n + 1) / 2)
            refine ⟨(p ^ e1 : ℚ) * w * a165940SeriesCoeffs (n - k.val) +
                    (C (k.val + 1) : ℚ) * (p ^ e2 : ℚ) * y, ?_, ?_⟩
            · refine isPInt_add hp
                (isPInt_mul hp (isPInt_mul hp ⟨(p ^ e1 : ℕ), 1, hp.not_dvd_one, by simp⟩ hw_int) hf_int)
                (isPInt_mul hp (isPInt_mul hp (isPInt_int hp _) ⟨(p ^ e2 : ℕ), 1, hp.not_dvd_one, by simp⟩) hy_int)
            · have hsplit :
                  ((1 : ℚ) / (2 : ℚ) ^ ((k.val + 1) ^ 2)) * a165940SeriesCoeffs (n - k.val) -
                  (C (k.val + 1) : ℚ) * expLogCoeffs C (n - k.val) =
                  (((1 : ℚ) / (2 : ℚ) ^ ((k.val + 1) ^ 2)) - (C (k.val + 1) : ℚ)) *
                    a165940SeriesCoeffs (n - k.val) +
                  (C (k.val + 1) : ℚ) * (a165940SeriesCoeffs (n - k.val) - expLogCoeffs C (n - k.val)) := by
                ring
              rw [hsplit, hw_eq, hy_eq]
              have hp1 : (p : ℚ) ^ K = (p : ℚ) ^ (K - n * (n + 1) / 2) * (p : ℚ) ^ e1 := by
                rw [← pow_add]; congr 1; omega
              have hp2' : (p : ℚ) ^ (K - (n - k.val) * (n - k.val + 1) / 2) =
                  (p : ℚ) ^ (K - n * (n + 1) / 2) * (p : ℚ) ^ e2 := by
                rw [← pow_add]; congr 1; omega
              rw [hp1, hp2']
              ring
          choose zf hzf_int hzf_eq using hterm_diff
          have hM_cast : (M : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hMu.symm
          have hrem_exp : K - n * (n + 1) / 2 = (K - (n + 1) * (n + 2) / 2) + (M - v) + v := by
            omega
          refine ⟨((p ^ (M - v) : ℚ) * (∑ k : Fin M, zf k)) / (u : ℚ), ?_, ?_⟩
          · exact isPInt_div_nat hp
              (isPInt_mul hp ⟨(p ^ (M - v) : ℕ), 1, hp.not_dvd_one, by simp⟩
                (isPInt_sum hp Finset.univ zf fun k _ => hzf_int k)) hpu
          · rw [a165940SeriesCoeffs, expLogCoeffs, ← sub_div, ← Finset.sum_sub_distrib]
            have hsum_eq :
                ∑ k : Fin M,
                  (((1 : ℚ) / (2 : ℚ) ^ ((k.val + 1) ^ 2)) * a165940SeriesCoeffs (n - k.val) -
                   (C (k.val + 1) : ℚ) * expLogCoeffs C (n - k.val)) =
                (p ^ (K - n * (n + 1) / 2) : ℚ) * ∑ k : Fin M, zf k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => hzf_eq k
            rw [hsum_eq, hM_cast, hrem_exp, pow_add, pow_add]
            have hpv0 : (p : ℚ) ^ v ≠ 0 := by
              have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
              positivity
            have hu0 : (u : ℚ) ≠ 0 := by
              exact_mod_cast (show u ≠ 0 by intro h; rw [h, mul_zero] at hMu; omega)
            field_simp [hpv0, hu0]
            ring
  obtain ⟨y, hy_int, hy_eq⟩ := hdiff N (le_refl N)
  obtain ⟨zC, hzC⟩ := hC_int N
  have hCeq : expLogCoeffs C N = (zC : ℚ) := by simpa [expLogSeries] using hzC
  have hf_int : isPInt p (a165940SeriesCoeffs N) := by
    have hfeq : a165940SeriesCoeffs N = (zC : ℚ) + (p ^ (K - N * (N + 1) / 2) : ℚ) * y := by
      linarith
    rw [hfeq]
    refine isPInt_add hp (isPInt_int hp zC) (isPInt_mul hp ?_ hy_int)
    exact ⟨(p ^ (K - N * (N + 1) / 2) : ℕ), 1, hp.not_dvd_one, by simp⟩
  rw [a165940]
  exact isPInt_mul hp ⟨(2 ^ (N ^ 2 + N) : ℕ), 1, hp.not_dvd_one, by simp⟩ hf_int

theorem main_proof :
    ∀ n : ℕ, ∃ z : ℤ, a165940 n = (z : ℚ) := by
  intro n
  have hden : (a165940 n).den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    by_cases hp2 : p = 2
    · subst hp2
      exact not_dvd_den_of_isPInt Nat.prime_two (isPInt_two_a165940 n) hpd
    · exact not_dvd_den_of_isPInt hp (isPInt_odd_a165940 hp hp2 n) hpd
  refine ⟨(a165940 n).num, ?_⟩
  rw [← Rat.num_div_den (a165940 n), hden]
  simp

end OMA.S_oeis_a165940

theorem OMA.solution : type_of% @OMA.S_oeis_a165940.main :=
  OMA.S_oeis_a165940.main_proof
