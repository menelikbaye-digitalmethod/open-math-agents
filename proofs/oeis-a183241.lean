import OMAStatements.S_oeis_a183241
import Mathlib

namespace OMA.S_oeis_a183241

open PowerSeries BigOperators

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


/-! ### Part 2: Multinomial Power Sums and Cyclic `p`-Group Gauss Congruence -/

private lemma zmod_prime_pow_card_sub_fix_dvd
    {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {X : Type*} [Fintype X] [DecidableEq X]
    (act : ZMod (p ^ r) → X → X)
    (hact_zero : ∀ x, act 0 x = x)
    (hact_add : ∀ g₁ g₂ x, act (g₁ + g₂) x = act g₁ (act g₂ x)) :
    (p ^ r : ℕ) ∣
      (Fintype.card X -
        (Finset.univ.filter fun x : X => act ((p ^ (r - 1) : ℕ) : ZMod (p ^ r)) x = x).card) := by
  let q := p ^ r
  let q' := p ^ (r - 1)
  have hq_pos : 0 < q := pow_pos hp.pos r
  have hq'_pos : 0 < q' := pow_pos hp.pos (r - 1)
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hqq' : q = p * q' := by
    simp only [q, q']; rw [← pow_succ', Nat.sub_add_cancel hr]
  let g₀ : ZMod q := (q' : ZMod q)
  let Fix : Finset X := Finset.univ.filter fun x => act g₀ x = x
  let Free : Finset X := Finset.univ.filter fun x => act g₀ x ≠ x
  have hcard_split : Fintype.card X = Fix.card + Free.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
      (p := fun x => act g₀ x = x)
    simpa [Fix, Free] using h.symm
  change q ∣ Fintype.card X - Fix.card
  rw [hcard_split, Nat.add_sub_cancel_left]
  have hact_nsmul : ∀ (n : ℕ) (g : ZMod q) (x : X), act g x = x → act (n • g) x = x := by
    intro n g x hx
    induction n with
    | zero => simpa using hact_zero x
    | succ n ih => rw [succ_nsmul, hact_add, hx, ih]
  have hfree_triv : ∀ x ∈ Free, ∀ g : ZMod q, act g x = x → g = 0 := by
    intro x hx g hg
    by_contra hg0
    have hxfree : act g₀ x ≠ x := (Finset.mem_filter.mp hx).2
    set k := g.val
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h => hg0 ((ZMod.val_eq_zero g).mp h)
    have hk_lt : k < q := ZMod.val_lt g
    set v := k.factorization p
    have hv_lt : v < r := by
      by_contra hge; push Not at hge
      have hdvd : q ∣ k := dvd_trans (Nat.pow_dvd_pow p hge) (Nat.ordProj_dvd k p)
      exact absurd (Nat.le_of_dvd hk_pos hdvd) (not_le_of_gt hk_lt)
    obtain ⟨u, hku⟩ := Nat.ordProj_dvd k p
    have hpu : ¬ p ∣ u := by
      intro ⟨w, hw⟩
      have h1 : p ^ (v + 1) ∣ k := ⟨w, by rw [hku, hw, pow_succ]; ring⟩
      have h2 := (hp.pow_dvd_iff_le_factorization hk_pos.ne').mp h1
      omega
    have hcop : Nat.Coprime u q := (hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right r
    set w : ℕ := ((ZMod.unitOfCoprime u hcop)⁻¹ : (ZMod q)ˣ).val.val
    have huw : (u : ZMod q) * (w : ZMod q) = 1 := by
      have hw : (w : ZMod q) = (((ZMod.unitOfCoprime u hcop)⁻¹ : (ZMod q)ˣ) : ZMod q) := by
        simp [w]
      have hu : (u : ZMod q) = ((ZMod.unitOfCoprime u hcop : (ZMod q)ˣ) : ZMod q) := rfl
      rw [hu, hw, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmul_eq : (p ^ (r - 1 - v) * w) • g = g₀ := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val g]
      change ((p ^ (r - 1 - v) * w : ℕ) : ZMod q) * (k : ZMod q) = (q' : ZMod q)
      rw [← Nat.cast_mul, hku]
      have hre : p ^ (r - 1 - v) * w * (p ^ v * u) = q' * (u * w) := by
        have hpow_add : p ^ (r - 1 - v) * p ^ v = q' := by
          rw [← pow_add]; simp only [q']; congr 1; omega
        calc p ^ (r - 1 - v) * w * (p ^ v * u)
            = (p ^ (r - 1 - v) * p ^ v) * (u * w) := by ring
          _ = q' * (u * w) := by rw [hpow_add]
      rw [hre, Nat.cast_mul, Nat.cast_mul, huw, mul_one]
    exact hxfree (hmul_eq ▸ hact_nsmul (p ^ (r - 1 - v) * w) g x hg)
  let orb (x : X) : Finset X := Finset.univ.image fun g : ZMod q => act g x
  have horb_sub : ∀ x ∈ Free, orb x ⊆ Free := by
    intro x hx y hy
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix => ?_⟩
    have h1 : act g (act g₀ x) = act g x := by rw [← hact_add, add_comm g g₀, hact_add, hfix]
    have h2 := congr_arg (act (-g)) h1
    rw [← hact_add (-g) g (act g₀ x), ← hact_add (-g) g x, neg_add_cancel, hact_zero, hact_zero] at h2
    exact (Finset.mem_filter.mp hx).2 h2
  have horb_card : ∀ x ∈ Free, (orb x).card = q := by
    intro x hx
    rw [Finset.card_image_of_injective _ (fun g₁ g₂ heq => by
      have h1 := congr_arg (act (-g₂)) heq
      rw [← hact_add, ← hact_add, neg_add_cancel, hact_zero] at h1
      exact eq_of_sub_eq_zero (by rw [sub_eq_neg_add]; exact hfree_triv x hx (-g₂ + g₁) h1))]
    rw [Finset.card_univ, ZMod.card]
  have horb_eq_or_disj : ∀ x₁ x₂ : X, orb x₁ = orb x₂ ∨ Disjoint (orb x₁) (orb x₂) := by
    intro x₁ x₂
    by_cases h : ∃ y, y ∈ orb x₁ ∧ y ∈ orb x₂
    · left
      obtain ⟨y, hy1, hy2⟩ := h
      obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨g₂, _, heq⟩ := Finset.mem_image.mp hy2
      have hx2 : x₂ = act (g₁ - g₂) x₁ := by
        have := congr_arg (act (-g₂)) heq
        rw [← hact_add, ← hact_add, neg_add_cancel, hact_zero] at this
        simpa [sub_eq_neg_add] using this
      ext z
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨g - (g₁ - g₂), by rw [hx2, ← hact_add, sub_add_cancel]⟩
      · rintro ⟨g, rfl⟩; exact ⟨g + (g₁ - g₂), by rw [hx2, ← hact_add]⟩
    · right; rw [Finset.disjoint_left]; intro y h1 h2; exact h ⟨y, h1, h2⟩
  let S : Finset (Finset X) := Free.image orb
  have hFree_eq : Free = S.biUnion id := by
    ext x
    simp only [S, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hx; exact ⟨orb x, ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hact_zero x⟩⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩; exact horb_sub y hy hxy
  have hS_disj : (S : Set (Finset X)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    exact (horb_eq_or_disj x₁ x₂).resolve_left hne
  rw [hFree_eq, Finset.card_biUnion hS_disj]
  have hsum : ∑ O ∈ S, O.card = ∑ _O ∈ S, q := by
    refine Finset.sum_congr rfl fun O hO => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
    exact horb_card x hx
  simp only [id_eq]; rw [hsum, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left q S.card

/-- Functions `α → Fin L.length` whose fiber sizes match the list `L`. -/
private abbrev Labeled (α : Type*) [Fintype α] [DecidableEq α] (L : List ℕ) :=
  { f : α → Fin L.length // ∀ i : Fin L.length, (Finset.univ.filter fun x => f x = i).card = L.get i }

private lemma card_labeled_mul_prod_fact :
    ∀ (L : List ℕ) (α : Type*) [Fintype α] [DecidableEq α],
      L.sum = Fintype.card α →
      Fintype.card (Labeled α L) * (L.map Nat.factorial).prod = Nat.factorial (Fintype.card α) := by
  intro L
  induction L with
  | nil =>
      intro α _ _ hsum
      have h0 : Fintype.card α = 0 := hsum.symm
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
      have : Unique (Labeled α []) :=
        { default := ⟨fun x => isEmptyElim x, fun i => Fin.elim0 i⟩
          uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun x => isEmptyElim x) }
      simp
  | cons a rest ih =>
      intro α _ _ hsum
      have ha_le : a ≤ Fintype.card α := by simp only [List.sum_cons] at hsum; omega
      let e : Labeled α (a :: rest) ≃
          Σ S : { S : Finset α // S.card = a }, Labeled { x : α // x ∉ S.1 } rest :=
        { toFun := fun ⟨f, hf⟩ =>
            let S : { S : Finset α // S.card = a } :=
              ⟨Finset.univ.filter fun x => f x = 0, hf 0⟩
            ⟨S, ⟨fun ⟨x, hx⟩ =>
                (f x).pred (by
                  intro h0
                  exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)),
              fun i => by
                have hcard : (Finset.univ.filter fun x => f x = i.succ).card = rest.get i := hf i.succ
                rw [← hcard]
                refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
                · intro ⟨x, hx⟩ hmem
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
                  have hne : f x ≠ 0 := fun h0 => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
                  have := congrArg Fin.succ hmem
                  simpa [Fin.succ_pred] using this
                · intro ⟨x₁, _⟩ _ ⟨x₂, _⟩ _ h; exact Subtype.ext h
                · intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  have hxS : x ∉ S.1 := by
                    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hx]
                    exact Fin.succ_ne_zero i
                  refine ⟨⟨x, hxS⟩, ?_, rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact Fin.succ_inj.mp (by simpa [Fin.succ_pred] using hx)⟩⟩
          invFun := fun ⟨⟨S, hS⟩, ⟨g, hg⟩⟩ =>
            ⟨fun x => if hx : x ∈ S then 0 else (g ⟨x, hx⟩).succ, fun i => by
              refine Fin.cases ?_ ?_ i
              · have hfilt : (Finset.univ.filter fun x : α =>
                    (if hx : x ∈ S then (0 : Fin (a :: rest).length) else (g ⟨x, hx⟩).succ) = 0) = S := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases hx : x ∈ S
                  · simp [hx]
                  · simp [hx, Fin.succ_ne_zero]
                rw [hfilt, hS]; rfl
              · intro j
                have hcard : (Finset.univ.filter fun x => g x = j).card = (a :: rest).get j.succ := hg j
                rw [← hcard]
                symm
                refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
                · intro ⟨x, hx⟩ hmem
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
                  simp [hx, hmem]
                · intro ⟨x₁, _⟩ _ ⟨x₂, _⟩ _ h; exact Subtype.ext h
                · intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  have hxS : x ∉ S := by
                    intro h; simp [h, (Fin.succ_ne_zero j).symm] at hx
                  refine ⟨⟨x, hxS⟩, ?_, rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  simp only [hxS, ↓reduceDIte] at hx
                  exact Fin.succ_inj.mp hx⟩
          left_inv := fun ⟨f, hf⟩ => by
            apply Subtype.ext; funext x
            by_cases hx : f x = 0
            · have hmem : x ∈ Finset.univ.filter (fun y => f y = 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
              simp [hmem, hx]
            · have hmem : x ∉ Finset.univ.filter (fun y => f y = 0) := by simp [hx]
              simp [hmem, Fin.succ_pred]
          right_inv := fun ⟨⟨S, hS⟩, ⟨g, hg⟩⟩ => by
            have hS' : (Finset.univ.filter fun x : α =>
                (if hx : x ∈ S then (0 : Fin (a :: rest).length) else (g ⟨x, hx⟩).succ) = 0) = S := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hx : x ∈ S <;> simp [hx, Fin.succ_ne_zero]
            have hsecond : ∀ (S₁ S₂ : { S : Finset α // S.card = a }) (_ : S₁ = S₂)
                (g₁ : Labeled { x : α // x ∉ S₁.1 } rest) (g₂ : Labeled { x : α // x ∉ S₂.1 } rest),
                (∀ x (hx₁ : x ∉ S₁.1) (hx₂ : x ∉ S₂.1), g₁.1 ⟨x, hx₁⟩ = g₂.1 ⟨x, hx₂⟩) →
                HEq g₁ g₂ := by
              rintro S₁ _ rfl g₁ g₂ h
              exact heq_of_eq (Subtype.ext (funext fun ⟨x, hx⟩ => h x hx hx))
            refine Sigma.ext (Subtype.ext hS') (hsecond _ _ (Subtype.ext hS') _ _ fun x hx₁ hx₂ => ?_)
            simp [hx₂] }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      have hsub_card : ∀ S : { S : Finset α // S.card = a },
          Fintype.card { x : α // x ∉ S.1 } = Fintype.card α - a := fun ⟨S, hS⟩ => by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hS]
      have hterm : ∀ S : { S : Finset α // S.card = a },
          Fintype.card (Labeled { x : α // x ∉ S.1 } rest) * (rest.map Nat.factorial).prod =
          Nat.factorial (Fintype.card α - a) := fun S => by
        have hsum' : rest.sum = Fintype.card { x : α // x ∉ S.1 } := by
          rw [hsub_card S]; simp only [List.sum_cons] at hsum; omega
        rw [ih _ hsum', hsub_card S]
      have hcard_S : Fintype.card { S : Finset α // S.card = a } = Nat.choose (Fintype.card α) a := by
        rw [Fintype.card_subtype,
            show (Finset.univ.filter fun s : Finset α => s.card = a) = Finset.powersetCard a Finset.univ by
              ext s; simp [Finset.mem_powersetCard],
            Finset.card_powersetCard, Finset.card_univ]
      calc (∑ S : { S : Finset α // S.card = a }, Fintype.card (Labeled { x : α // x ∉ S.1 } rest)) *
              ((a :: rest).map Nat.factorial).prod
          = (∑ S : { S : Finset α // S.card = a },
              Fintype.card (Labeled { x : α // x ∉ S.1 } rest) * (rest.map Nat.factorial).prod) *
              Nat.factorial a := by
            simp only [List.map_cons, List.prod_cons, ← Finset.sum_mul]
            ring
        _ = (∑ _S : { S : Finset α // S.card = a }, Nat.factorial (Fintype.card α - a)) * Nat.factorial a := by
            rw [Finset.sum_congr rfl fun S _ => hterm S]
        _ = Nat.choose (Fintype.card α) a * Nat.factorial a * Nat.factorial (Fintype.card α - a) := by
            rw [Finset.sum_const, Finset.card_univ, hcard_S, smul_eq_mul]; ring
        _ = Nat.factorial (Fintype.card α) := Nat.choose_mul_factorial_mul_factorial ha_le

private lemma card_labeled_eq_div (L : List ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (hsum : L.sum = Fintype.card α) :
    Fintype.card (Labeled α L) = Nat.factorial (Fintype.card α) / (L.map Nat.factorial).prod := by
  have hprod_pos : 0 < (L.map Nat.factorial).prod :=
    List.prod_pos fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.factorial_pos y
  exact Nat.eq_div_of_mul_eq_left hprod_pos.ne' (card_labeled_mul_prod_fact L α hsum)

private lemma mul_sum_map_div {p : ℕ} (M : List ℕ) (h : ∀ a ∈ M, p ∣ a) :
    p * (M.map (· / p)).sum = M.sum := by
  induction M with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : p ∣ a := h a List.mem_cons_self
      have hr : ∀ b ∈ rest, p ∣ b := fun b hb => h b (List.mem_cons_of_mem a hb)
      rw [mul_add, Nat.mul_div_cancel' ha, ih hr]

/-- Key `ZMod (p^r)` congruence for any partition `P` of `p^r * m`:
- if some part of `P` is not divisible by `p`, then `p^r ∣ (multinom (p^r * m) P) ^ k`;
- if `P = p • Q` for `Q : Nat.Partition (p^(r-1) * m)`, then `p^r ∣ ((multinom (p^r * m) P)^k - (multinom (p^(r-1) * m) Q)^k)`. -/
private lemma multinom_pow_part_cong {k p r m : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hr : 1 ≤ r)
    (L : List ℕ) (hL_sum : L.sum = p ^ r * m) :
    ((p ^ r : ℕ) : ℤ) ∣
      (((Nat.factorial (p ^ r * m) / (L.map Nat.factorial).prod) ^ k : ℕ) : ℤ) -
        (if ∀ a ∈ L, p ∣ a then
          (((Nat.factorial (p ^ (r - 1) * m) / ((L.map (· / p)).map Nat.factorial).prod) ^ k : ℕ) : ℤ)
        else 0) := by
  set q := p ^ r
  set q' := p ^ (r - 1)
  have hq_pos : 0 < q := pow_pos hp.pos r
  have hq'_pos : 0 < q' := pow_pos hp.pos (r - 1)
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : NeZero q' := ⟨hq'_pos.ne'⟩
  have hqq' : q = p * q' := by simp only [q, q']; rw [← pow_succ', Nat.sub_add_cancel hr]
  have hdvd : q' ∣ q := ⟨p, by rw [hqq', mul_comm]⟩
  set α := Fin m × ZMod q
  set α' := Fin m × ZMod q'
  have hα : Fintype.card α = q * m := by simp [α, ZMod.card, mul_comm]
  have hα' : Fintype.card α' = q' * m := by simp [α', ZMod.card, mul_comm]
  set X := Fin k → Labeled α L
  have hcard_X : Fintype.card X = (Nat.factorial (q * m) / (L.map Nat.factorial).prod) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, card_labeled_eq_div L α (by rw [hα, hL_sum]), hα]
  let shift (g : ZMod q) : α ≃ α :=
    { toFun := fun x => (x.1, x.2 + g)
      invFun := fun x => (x.1, x.2 - g)
      left_inv := fun ⟨a, b⟩ => Prod.ext rfl (add_sub_cancel_right b g)
      right_inv := fun ⟨a, b⟩ => Prod.ext rfl (sub_add_cancel b g) }
  let act (g : ZMod q) (F : X) : X := fun j =>
    ⟨fun x => (F j).1 (shift g x), fun i => by
      have h := (F j).2 i
      rw [← h]
      refine Finset.card_bij (fun x _ => shift g x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
      · intro x₁ _ x₂ _ heq; exact (shift g).injective heq
      · intro y hy; exact ⟨(shift g).symm y, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rwa [(shift g).apply_symm_apply], (shift g).apply_symm_apply y⟩⟩
  have hact_zero : ∀ F, act 0 F = F := fun F => funext fun j => Subtype.ext (funext fun ⟨a, b⟩ => by
    simp [act, shift])
  have hact_add : ∀ g₁ g₂ F, act (g₁ + g₂) F = act g₁ (act g₂ F) := fun g₁ g₂ F =>
    funext fun j => Subtype.ext (funext fun ⟨a, b⟩ => by
      simp [act, shift, add_assoc, add_comm g₁ g₂])
  set g₀ : ZMod q := (q' : ZMod q)
  set Fix : Finset X := Finset.univ.filter fun F => act g₀ F = F
  have hdvd_nat := zmod_prime_pow_card_sub_fix_dvd hp hr act hact_zero hact_add
  have hfix_le : Fix.card ≤ Fintype.card X := by
    simpa [Fix] using Finset.card_le_univ Fix
  have hdvd_int : (q : ℤ) ∣ ((Fintype.card X : ℤ) - (Fix.card : ℤ)) := by
    have : ((Fintype.card X - Fix.card : ℕ) : ℤ) = (Fintype.card X : ℤ) - (Fix.card : ℤ) :=
      Nat.cast_sub hfix_le
    rw [← this]
    exact Int.natCast_dvd_natCast.mpr hdvd_nat
  -- Projection `π : α → α'` with fibers of size `p`:
  let πZ : ZMod q →+* ZMod q' := ZMod.castHom hdvd (ZMod q')
  let π : α → α' := fun x => (x.1, πZ x.2)
  have hπ_surj : Function.Surjective π := by
    rintro ⟨a, b'⟩
    refine ⟨(a, (b'.val : ZMod q)), Prod.ext rfl ?_⟩
    dsimp only [π, πZ]; rw [map_natCast, ZMod.natCast_zmod_val]
  have hπ_shift : ∀ x : α, π (shift g₀ x) = π x := by
    intro ⟨a, b⟩
    refine Prod.ext rfl ?_
    simp only [π, shift, Equiv.coe_fn_mk, g₀, πZ]
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  have hπ_fiber : ∀ x y : α, π x = π y ↔ ∃ t : ℕ, t < p ∧ y = shift (t • g₀) x := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    constructor
    · intro heq
      have ha : a₁ = a₂ := congr_arg Prod.fst heq
      have hb : πZ b₁ = πZ b₂ := congr_arg Prod.snd heq
      subst ha
      have hsub0 : πZ (b₂ - b₁) = 0 := by rw [map_sub, hb, sub_self]
      have hval_dvd : q' ∣ (b₂ - b₁).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        have : ((b₂ - b₁).val : ZMod q') = πZ (b₂ - b₁) := by
          rw [← map_natCast πZ, ZMod.natCast_zmod_val]
        rw [this, hsub0]
      obtain ⟨t, ht⟩ := hval_dvd
      have ht_lt : t < p := by
        have hlt : (b₂ - b₁).val < q := ZMod.val_lt _
        rw [ht, hqq', mul_comm p q'] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨t, ht_lt, Prod.ext rfl ?_⟩
      simp only [shift, Equiv.coe_fn_mk]
      have hcast : (b₂ - b₁) = t • g₀ := by
        rw [← ZMod.natCast_zmod_val (b₂ - b₁), ht, Nat.cast_mul, nsmul_eq_mul, mul_comm]
      rw [← hcast, add_sub_cancel]
    · rintro ⟨t, _, heq⟩
      rw [heq]
      have hstep : ∀ n : ℕ, π (shift (n • g₀) (a₁, b₁)) = π (a₁, b₁) := by
        intro n
        induction n with
        | zero => simp [shift]
        | succ n ih =>
            have : shift ((n + 1) • g₀) (a₁, b₁) = shift g₀ (shift (n • g₀) (a₁, b₁)) := by
              ext <;> (simp [shift, add_assoc]; try ring)
            rw [this, hπ_shift, ih]
      exact (hstep t).symm
  have hfib_card : ∀ y : α', (Finset.univ.filter fun x : α => π x = y).card = p := by
    intro y
    obtain ⟨x₀, rfl⟩ := hπ_surj y
    have hset : (Finset.univ.filter fun x : α => π x = π x₀) =
        (Finset.range p).image (fun t => shift (t • g₀) x₀) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      rw [eq_comm, hπ_fiber x₀ x]
      exact exists_congr fun t => and_congr_right fun _ => eq_comm
    rw [hset, Finset.card_image_of_injOn]
    · exact Finset.card_range p
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht1 : t₁ < p := Finset.mem_range.mp ht₁
      have ht2 : t₂ < p := Finset.mem_range.mp ht₂
      have hb : x₀.2 + t₁ • g₀ = x₀.2 + t₂ • g₀ := congr_arg Prod.snd heq
      have htg : ((t₁ * q' : ℕ) : ZMod q) = ((t₂ * q' : ℕ) : ZMod q) := by
        have := add_left_cancel hb
        simpa [g₀, nsmul_eq_mul, Nat.cast_mul] using this
      have hlt1 : t₁ * q' < q := by rw [hqq']; exact Nat.mul_lt_mul_of_pos_right ht1 hq'_pos
      have hlt2 : t₂ * q' < q := by rw [hqq']; exact Nat.mul_lt_mul_of_pos_right ht2 hq'_pos
      have hval := congr_arg ZMod.val htg
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact Nat.eq_of_mul_eq_mul_right hq'_pos hval
  have hlift_card : ∀ S' : Finset α', (Finset.univ.filter fun x : α => π x ∈ S').card = p * S'.card := by
    intro S'
    have hbi : (Finset.univ.filter fun x : α => π x ∈ S') =
        S'.biUnion (fun y => Finset.univ.filter fun x : α => π x = y) := by
      ext x; simp
    rw [hbi, Finset.card_biUnion (fun y₁ _ y₂ _ hne => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    rw [Finset.sum_congr rfl fun y _ => hfib_card y, Finset.sum_const, smul_eq_mul, mul_comm]
  have hinv_factors : ∀ (f : α → Fin L.length), (∀ x, f (shift g₀ x) = f x) →
      ∀ x y, π x = π y → f x = f y := by
    intro f hf x y hxy
    obtain ⟨t, _, rfl⟩ := (hπ_fiber x y).mp hxy
    have hstep : ∀ n : ℕ, f (shift (n • g₀) x) = f x := by
      intro n
      induction n with
      | zero => simp [shift]
      | succ n ih =>
          have : shift ((n + 1) • g₀) x = shift g₀ (shift (n • g₀) x) := by
            ext <;> (simp [shift, add_assoc]; try ring)
          rw [this, hf, ih]
    exact (hstep t).symm
  by_cases hdiv : ∀ a ∈ L, p ∣ a
  · rw [if_pos hdiv]
    set L' := L.map (· / p)
    have hL'_sum : L'.sum = Fintype.card α' := by
      have hmul : p * L'.sum = L.sum := mul_sum_map_div L hdiv
      rw [hα']
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hmul, hL_sum, hqq']; ring)
    set X' := Fin k → Labeled α' L'
    have hcard_X' : Fintype.card X' = (Nat.factorial (q' * m) / (L'.map Nat.factorial).prod) ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, card_labeled_eq_div L' α' hL'_sum, hα']
    -- Bijection `Fix ≃ X'`!
    have hFix_card : Fix.card = Fintype.card X' := by
      rw [← Fintype.card_coe]
      let eLen : Fin L.length ≃ Fin L'.length := finCongr (List.length_map (· / p)).symm
      refine Fintype.card_congr
        { toFun := fun ⟨F, hF⟩ j =>
            have hFfix : act g₀ F = F := (Finset.mem_filter.mp hF).2
            have hinv : ∀ x, (F j).1 (shift g₀ x) = (F j).1 x := fun x =>
              congrFun (congrArg Subtype.val (congrFun hFfix j)) x
            ⟨fun y => eLen ((F j).1 (Classical.choose (hπ_surj y))), fun i' => by
              set i := eLen.symm i'
              have hpre : (Finset.univ.filter fun x : α => (F j).1 x = i) =
                  Finset.univ.filter fun x : α =>
                    π x ∈ Finset.univ.filter fun y : α' =>
                      eLen ((F j).1 (Classical.choose (hπ_surj y))) = i' := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hxy := hinv_factors (F j).1 hinv (Classical.choose (hπ_surj (π x))) x
                  (Classical.choose_spec (hπ_surj (π x)))
                rw [hxy]
                exact ⟨fun h => by simp [i, h], fun h => by simpa [i] using congrArg eLen.symm h⟩
              have hc := (F j).2 i
              rw [hpre, hlift_card] at hc
              have hget : L'.get i' = L.get i / p := by
                simp only [L', i, eLen, List.get_eq_getElem, List.getElem_map]
                rfl
              rw [hget]
              have hd : p ∣ L.get i := hdiv (L.get i) (List.get_mem L i)
              exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hc, Nat.mul_div_cancel' hd])⟩
          invFun := fun G =>
            ⟨fun j =>
              ⟨fun x => eLen.symm ((G j).1 (π x)), fun i => by
                set i' := eLen i
                have hpre : (Finset.univ.filter fun x : α => eLen.symm ((G j).1 (π x)) = i) =
                    Finset.univ.filter fun x : α =>
                      π x ∈ Finset.univ.filter fun y : α' => (G j).1 y = i' := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun h => by simpa [i'] using congrArg eLen h, fun h => by simp [i', h]⟩
                rw [hpre, hlift_card, (G j).2 i']
                have hget : L'.get i' = L.get i / p := by
                  simp only [L', i', eLen, List.get_eq_getElem, List.getElem_map]
                  rfl
                rw [hget]
                exact Nat.mul_div_cancel' (hdiv (L.get i) (List.get_mem L i))⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => Subtype.ext (funext fun x => by
               simp only [act, hπ_shift])⟩⟩
          left_inv := fun ⟨F, hF⟩ => by
            apply Subtype.ext; funext j; apply Subtype.ext; funext x
            have hFfix : act g₀ F = F := (Finset.mem_filter.mp hF).2
            have hinv : ∀ z, (F j).1 (shift g₀ z) = (F j).1 z := fun z =>
              congrFun (congrArg Subtype.val (congrFun hFfix j)) z
            simp only [Equiv.symm_apply_apply]
            exact hinv_factors (F j).1 hinv (Classical.choose (hπ_surj (π x))) x
              (Classical.choose_spec (hπ_surj (π x)))
          right_inv := fun G => by
            funext j; apply Subtype.ext; funext y
            simp only [Equiv.apply_symm_apply, Classical.choose_spec (hπ_surj y)] }
    rwa [← hcard_X, ← hcard_X', ← hFix_card]
  · rw [if_neg hdiv, sub_zero]
    have hFix_empty : Fix.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro F hF
      have hFfix : act g₀ F = F := (Finset.mem_filter.mp hF).2
      apply hdiv
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      let j₀ : Fin k := ⟨0, by omega⟩
      have hinv : ∀ x, (F j₀).1 (shift g₀ x) = (F j₀).1 x := fun x =>
        congrFun (congrArg Subtype.val (congrFun hFfix j₀)) x
      let S' : Finset α' := Finset.univ.filter fun y => (F j₀).1 (Classical.choose (hπ_surj y)) = i
      have hpre : (Finset.univ.filter fun x : α => (F j₀).1 x = i) =
          Finset.univ.filter fun x : α => π x ∈ S' := by
        ext x
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
        have hxy := hinv_factors (F j₀).1 hinv (Classical.choose (hπ_surj (π x))) x
          (Classical.choose_spec (hπ_surj (π x)))
        rw [hxy]
      have hc := (F j₀).2 i
      rw [hpre, hlift_card] at hc
      exact ⟨S'.card, hc.symm⟩
    rw [hFix_empty, Nat.cast_zero, sub_zero] at hdvd_int
    rwa [← hcard_X]

private lemma multiPowSum_gauss_cong {k p r m : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hr : 1 ≤ r) :
    ((p ^ r : ℕ) : ℤ) ∣
      ((multiPowSum k (p ^ r * m) : ℤ) - (multiPowSum k (p ^ (r - 1) * m) : ℤ)) := by
  set q := p ^ r
  set q' := p ^ (r - 1)
  have hqq' : q = p * q' := by simp only [q, q']; rw [← pow_succ', Nat.sub_add_cancel hr]
  simp only [multiPowSum, Nat.cast_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Nat.Partition (q * m)))
      (fun P => ∀ a ∈ P.parts, p ∣ a)]
  have hrew : (∑ P ∈ Finset.univ.filter (fun P : Nat.Partition (q * m) => ∀ a ∈ P.parts, p ∣ a),
        ((multinom (q * m) P ^ k : ℕ) : ℤ)) +
      (∑ P ∈ Finset.univ.filter (fun P : Nat.Partition (q * m) => ¬ ∀ a ∈ P.parts, p ∣ a),
        ((multinom (q * m) P ^ k : ℕ) : ℤ)) -
      (∑ Q : Nat.Partition (q' * m), ((multinom (q' * m) Q ^ k : ℕ) : ℤ)) =
      ((∑ P ∈ Finset.univ.filter (fun P : Nat.Partition (q * m) => ∀ a ∈ P.parts, p ∣ a),
        ((multinom (q * m) P ^ k : ℕ) : ℤ)) -
      (∑ Q : Nat.Partition (q' * m), ((multinom (q' * m) Q ^ k : ℕ) : ℤ))) +
      (∑ P ∈ Finset.univ.filter (fun P : Nat.Partition (q * m) => ¬ ∀ a ∈ P.parts, p ∣ a),
        ((multinom (q * m) P ^ k : ℕ) : ℤ)) := by ring
  rw [hrew]
  refine dvd_add ?_ ?_
  · -- Biject `{P : Nat.Partition (q * m) | ∀ a ∈ P.parts, p ∣ a}` with `Nat.Partition (q' * m)`!
    let scale (Q : Nat.Partition (q' * m)) : Nat.Partition (q * m) :=
      { parts := Q.parts.map (p * ·)
        parts_pos := fun hx => by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
          exact Nat.mul_pos hp.pos (Q.parts_pos ha)
        parts_sum := by
          rw [Multiset.sum_map_mul_left, Multiset.map_id', Q.parts_sum, hqq']; ring }
    have hbij : ∑ P ∈ Finset.univ.filter (fun P : Nat.Partition (q * m) => ∀ a ∈ P.parts, p ∣ a),
        ((multinom (q * m) P ^ k : ℕ) : ℤ) =
        ∑ Q : Nat.Partition (q' * m), ((multinom (q * m) (scale Q) ^ k : ℕ) : ℤ) := by
      symm
      refine Finset.sum_nbij scale ?_ ?_ ?_ ?_
      · intro Q _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
        exact dvd_mul_right p b
      · intro Q₁ _ Q₂ _ heq
        have hp_eq : Q₁.parts.map (p * ·) = Q₂.parts.map (p * ·) := congrArg Nat.Partition.parts heq
        apply Nat.Partition.ext
        exact Multiset.map_injective (mul_right_injective₀ hp.ne_zero) hp_eq
      · intro P hP
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        let Q : Nat.Partition (q' * m) :=
          { parts := P.parts.map (· / p)
            parts_pos := fun hx => by
              obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
              have ha_pos : 0 < a := P.parts_pos ha
              have hd := hP a ha
              exact Nat.div_pos (Nat.le_of_dvd ha_pos hd) hp.pos
            parts_sum := by
              have hmul : p * (P.parts.map (· / p)).sum = P.parts.sum := by
                rw [← Multiset.sum_map_mul_left]
                have hcongr : P.parts.map (fun a => p * (a / p)) = P.parts := by
                  conv_rhs => rw [← Multiset.map_id' P.parts]
                  exact Multiset.map_congr rfl fun a ha => Nat.mul_div_cancel' (hP a ha)
                rw [hcongr]
              exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hmul, P.parts_sum, hqq']; ring) }
        refine ⟨Q, Finset.mem_coe.mpr (Finset.mem_univ Q), ?_⟩
        apply Nat.Partition.ext
        simp only [scale, Q, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id' P.parts]
        exact Multiset.map_congr rfl fun a ha => Nat.mul_div_cancel' (hP a ha)
      · intro Q _; rfl
    rw [hbij, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun Q _ => ?_
    let L : List ℕ := (scale Q).parts.sort (· ≥ ·)
    have hL_sum : L.sum = q * m := by
      rw [← Multiset.sum_coe]
      simp only [L, Multiset.sort_eq, (scale Q).parts_sum]
    have hL_div : ∀ a ∈ L, p ∣ a := by
      intro a ha
      have ha' : a ∈ (scale Q).parts := (Multiset.mem_sort (· ≥ ·)).mp ha
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha'
      exact dvd_mul_right p b
    have hcong := multinom_pow_part_cong hk hp hr L hL_sum
    rw [if_pos hL_div] at hcong
    have hprod1 : (L.map Nat.factorial).prod = ((scale Q).parts.map Nat.factorial).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
      simp only [L, Multiset.sort_eq]
    have hprod2 : ((L.map (· / p)).map Nat.factorial).prod = (Q.parts.map Nat.factorial).prod := by
      have hcoe : ((L.map (· / p) : List ℕ) : Multiset ℕ) = Q.parts := by
        rw [← Multiset.map_coe]
        simp only [L, Multiset.sort_eq, scale, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id' Q.parts]
        exact Multiset.map_congr rfl fun b _ => Nat.mul_div_cancel_left b hp.pos
      rw [← Multiset.prod_coe, ← Multiset.map_coe, hcoe]
    rw [hprod1, hprod2] at hcong
    exact hcong
  · refine Finset.dvd_sum fun P hP => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    let L : List ℕ := P.parts.sort (· ≥ ·)
    have hL_sum : L.sum = q * m := by
      rw [← Multiset.sum_coe]
      simp only [L, Multiset.sort_eq, P.parts_sum]
    have hL_ndiv : ¬ ∀ a ∈ L, p ∣ a := fun h =>
      hP fun a ha => h a ((Multiset.mem_sort (· ≥ ·)).mpr ha)
    have hcong := multinom_pow_part_cong hk hp hr L hL_sum
    rw [if_neg hL_ndiv, sub_zero] at hcong
    have hprod1 : (L.map Nat.factorial).prod = (P.parts.map Nat.factorial).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
      simp only [L, Multiset.sort_eq]
    rw [hprod1] at hcong
    exact hcong

theorem main_proof :
    isIntegerSeries (expLogSeries fun n => (multiPowSum 2 n : ℤ)) := by
  apply isIntegerSeries_of_gauss_cong (fun n => (multiPowSum 2 n : ℤ))
  intro p r m hp hr _ _
  exact multiPowSum_gauss_cong (k := 2) (by omega) hp hr

end OMA.S_oeis_a183241

theorem OMA.solution : type_of% @OMA.S_oeis_a183241.main :=
  OMA.S_oeis_a183241.main_proof
