import OMAStatements.S_oeis_a168268
import Mathlib

namespace OMA.S_oeis_a168268

open PowerSeries BigOperators

private def q3 (C : ℕ → ℤ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      (∑ k : Fin (n + 1), (C (k.val + 1) : ℚ) * q3 C (n - k.val)) / ((n + 1 : ℕ) : ℚ)
termination_by n => n
decreasing_by
  have := k.isLt
  omega

private noncomputable def q2 (C : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk (q3 C)

private def q1 (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n F = (z : ℚ)

/-- Differential equation characterizing `q2 C`:
`X * (q2 C)' = (q2 C) * (∑_{n ≥ 1} C(n) * X^n)`. -/
private lemma expLogSeries_ode (C : ℕ → ℤ) :
    PowerSeries.X * PowerSeries.derivative ℚ (q2 C) =
      q2 C * PowerSeries.mk fun n => if n = 0 then 0 else (C n : ℚ) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
      simp
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, q2,
          PowerSeries.coeff_mk, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i (PowerSeries.mk (q3 C)) *
              PowerSeries.coeff j (PowerSeries.mk fun m => if m = 0 then 0 else (C m : ℚ)))]
      rw [q3]
      have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [div_mul_cancel₀ _ hpos]
      rw [Finset.sum_range_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.sub_self]
      simp only [↓reduceIte, mul_zero, add_zero]
      -- Reverse the sum `i ↦ n - i`!
      rw [Fin.sum_univ_eq_sum_range (fun k => (C (k + 1) : ℚ) * q3 C (n - k)) (n + 1)]
      rw [← Finset.sum_range_reflect (fun k => (C (k + 1) : ℚ) * q3 C (n - k)) (n + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < n + 1 := Finset.mem_range.mp hi
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hne : n + 1 - i ≠ 0 := by omega
      have h1 : n + 1 - 1 - i + 1 = n + 1 - i := by omega
      have h2 : n - (n + 1 - 1 - i) = i := by omega
      simp only [hne, ↓reduceIte, h1, h2]
      ring


/-- Integer-coefficient power series `(1 - X^d)^(-m)` for `d ≥ 1` and `m : ℤ`. -/
private noncomputable def q4 (d : ℕ) (m : ℤ) : PowerSeries ℚ :=
  if 0 ≤ m then
    ((PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0) ^ m.toNat)
  else
    ((1 - PowerSeries.X ^ d) ^ (-m).toNat)

private lemma isIntegerSeries_mul {f g : PowerSeries ℚ}
    (hf : q1 f) (hg : q1 g) : q1 (f * g) := by
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  choose zf hzf using hf
  choose zg hzg using hg
  refine ⟨∑ k ∈ Finset.range (n + 1), zf k * zg (n - k), ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hzf k, hzg (n - k), Int.cast_mul]

private lemma isIntegerSeries_one : q1 (1 : PowerSeries ℚ) := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private lemma isIntegerSeries_pow {f : PowerSeries ℚ} (hf : q1 f) :
    ∀ k : ℕ, q1 (f ^ k)
  | 0 => by simpa using isIntegerSeries_one
  | k + 1 => by rw [pow_succ]; exact isIntegerSeries_mul (isIntegerSeries_pow hf k) hf

private lemma isIntegerSeries_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, q1 (f i)) : q1 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegerSeries_one
  | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact isIntegerSeries_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isIntegerSeries_eulerFactor (d : ℕ) (m : ℤ) : q1 (q4 d m) := by
  unfold q4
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
    PowerSeries.coeff 0 (q4 d m) = 1 := by
  unfold q4
  split_ifs
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_mk]
    simp
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_sub, map_one, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero, one_pow]

private lemma eulerFactor_ode (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    PowerSeries.X * PowerSeries.derivative ℚ (q4 d m) =
      q4 d m * PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (m : ℚ)) else 0 := by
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
  unfold q4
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
    PowerSeries.X * PowerSeries.derivative ℚ (∏ d ∈ Finset.Icc 1 N, q4 d (M d)) =
      (∏ d ∈ Finset.Icc 1 N, q4 d (M d)) *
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
      set P := ∏ d ∈ Finset.Icc 1 N, q4 d (M d)
      set F := q4 (N + 1) (M (N + 1))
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
then `q2 C` has integer coefficients! -/
private lemma isIntegerSeries_of_euler_decomp (C M : ℕ → ℤ)
    (hCM : ∀ n : ℕ, 1 ≤ n → C n = ∑ d ∈ Nat.divisors n, (d : ℤ) * M d) :
    q1 (q2 C) := by
  intro N
  set P : PowerSeries ℚ := ∏ d ∈ Finset.Icc 1 N, q4 d (M d)
  have hP_int : q1 P :=
    isIntegerSeries_prod _ _ fun d _ => isIntegerSeries_eulerFactor d (M d)
  -- Show `coeff n P = coeff n (q2 C)` for all `n ≤ N`!
  have hagree : ∀ n ≤ N, PowerSeries.coeff n P = PowerSeries.coeff n (q2 C) := by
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
          rw [hP0, q2, PowerSeries.coeff_mk, q3]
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
                (fun i j => PowerSeries.coeff i (q2 C) *
                  PowerSeries.coeff j (PowerSeries.mk fun m => if m = 0 then 0 else (C m : ℚ)))] at hE_ode
          have hsum_eq :
              ∑ k ∈ Finset.range (n + 2),
                PowerSeries.coeff k P *
                  PowerSeries.coeff (n + 1 - k) (∑ d ∈ Finset.Icc 1 N,
                    PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then ((d : ℚ) * (M d : ℚ)) else 0) =
              ∑ k ∈ Finset.range (n + 2),
                PowerSeries.coeff k (q2 C) *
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
if `C` satisfies Gauss congruences at all prime powers, then `q2 C` has integer coefficients! -/
private lemma isIntegerSeries_of_gauss_cong (C : ℕ → ℤ)
    (hC : ∀ {p r m : ℕ}, p.Prime → 1 ≤ r → 1 ≤ m → ¬ p ∣ m →
      ((p ^ r : ℕ) : ℤ) ∣ (C (p ^ r * m) - C (p ^ (r - 1) * m))) :
    q1 (q2 C) := by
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


private lemma a168268Coeffs_eq_expLogCoeffs :
    ∀ n : ℕ, a168268Coeffs n = q3 (fun m => (a007837 m : ℤ)) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [a168268Coeffs, q3]
    | succ n =>
        rw [a168268Coeffs, q3]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt : n - k.val < n + 1 := by omega
        rw [ih (n - k.val) hlt]
        simp

/-- Polymorphic predicate for a set partition with pairwise distinct block sizes. -/
private def q5 {α : Type*} [Fintype α] [DecidableEq α] (P : Finset (Finset α)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
  P.biUnion id = Finset.univ ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁.card = B₂.card → B₁ = B₂)

private lemma isDBSP_image_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {P : Finset (Finset α)} (hP : q5 P) :
    q5 (P.image (Finset.image e)) := by
  rcases hP with ⟨hne, hdisj, hunion, hcard⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    exact (hne A hA).image e
  · intro B₁ hB₁ B₂ hB₂ hneB
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
    have hneA : A₁ ≠ A₂ := fun h => hneB (by rw [h])
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hy₂
    have hx := e.injective heq
    subst hx
    exact (Finset.disjoint_left.mp (hdisj A₁ hA₁ A₂ hA₂ hneA)) hx₁ hx₂
  · ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
    have hx : e.symm y ∈ P.biUnion id := by rw [hunion]; exact Finset.mem_univ _
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
    exact ⟨A.image e, ⟨A, hA, rfl⟩, Finset.mem_image.mpr ⟨e.symm y, hxA, e.apply_symm_apply y⟩⟩
  · intro B₁ hB₁ B₂ hB₂ hc
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
    rw [Finset.card_image_of_injective _ e.injective,
        Finset.card_image_of_injective _ e.injective] at hc
    rw [hcard A₁ hA₁ A₂ hA₂ hc]

private noncomputable instance {α : Type*} [Fintype α] [DecidableEq α] :
    DecidablePred (q5 (α := α)) := fun _ => Classical.propDecidable _

private lemma card_dbsp_congr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Fintype.card { P : Finset (Finset α) // q5 P } =
    Fintype.card { P : Finset (Finset β) // q5 P } := by
  classical
  refine Fintype.card_congr
    { toFun := fun ⟨P, hP⟩ => ⟨P.image (Finset.image e), isDBSP_image_equiv e hP⟩
      invFun := fun ⟨Q, hQ⟩ => ⟨Q.image (Finset.image e.symm), isDBSP_image_equiv e.symm hQ⟩
      left_inv := fun ⟨P, _⟩ => by
        apply Subtype.ext
        ext A
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨A', hA', rfl⟩, rfl⟩
          have : (A'.image e).image e.symm = A' := by
            ext x; simp
          rwa [this]
        · intro hA
          refine ⟨A.image e, ⟨A, hA, rfl⟩, ?_⟩
          ext x; simp
      right_inv := fun ⟨Q, _⟩ => by
        apply Subtype.ext
        ext B
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩
          have : (B'.image e.symm).image e = B' := by
            ext y; simp
          rwa [this]
        · intro hB
          refine ⟨B.image e.symm, ⟨B, hB, rfl⟩, ?_⟩
          ext y; simp }

private lemma a007837_eq_card_dbsp (n : ℕ) :
    a007837 n = Fintype.card { P : Finset (Finset (Fin n)) // q5 P } := by
  classical
  rw [a007837, Fintype.card_subtype]
  congr 1

/-- Gauss congruence for OEIS A007837 via the ZMod (p^r)-action on partitions of
Fin m × ZMod (p^r) with distinct block sizes! -/
private lemma a007837_gauss_cong {p r m : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (_hm : 1 ≤ m) :
    ((p ^ r : ℕ) : ℤ) ∣ ((a007837 (p ^ r * m) : ℤ) - (a007837 (p ^ (r - 1) * m) : ℤ)) := by
  classical
  set q := p ^ r
  set q' := p ^ (r - 1)
  have hq_pos : 0 < q := pow_pos hp.pos r
  have hq'_pos : 0 < q' := pow_pos hp.pos (r - 1)
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : NeZero q' := ⟨hq'_pos.ne'⟩
  have hqq' : q = p * q' := by
    simp only [q, q']
    rw [← pow_succ']
    congr 1; omega
  have hdvd : q' ∣ q := ⟨p, by rw [hqq', mul_comm]⟩
  -- Identify Fin (q * m) ≃ Fin m × ZMod q and Fin (q' * m) ≃ Fin m × ZMod q'.
  let eBig : Fin (q * m) ≃ Fin m × ZMod q :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm])
  let eSmall : Fin (q' * m) ≃ Fin m × ZMod q' :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm])
  rw [a007837_eq_card_dbsp, a007837_eq_card_dbsp, card_dbsp_congr eBig, card_dbsp_congr eSmall]
  -- Define the ZMod q shift action on X = { P : Finset (Finset (Fin m × ZMod q)) // q5 P }.
  let shift (g : ZMod q) : Equiv.Perm (Fin m × ZMod q) :=
    { toFun := fun x => (x.1, x.2 + g)
      invFun := fun x => (x.1, x.2 - g)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  let X := { P : Finset (Finset (Fin m × ZMod q)) // q5 P }
  let act (g : ZMod q) (P : X) : X :=
    ⟨P.1.image (Finset.image (shift g)), isDBSP_image_equiv (shift g) P.2⟩
  have hact_zero : ∀ P : X, act 0 P = P := by
    intro ⟨P, hP⟩
    apply Subtype.ext
    dsimp only [act]
    have hsh : ∀ B : Finset (Fin m × ZMod q), B.image (shift 0) = B := by
      intro B; ext ⟨a, b⟩; simp [shift]
    conv_rhs => rw [← Finset.image_id (s := P)]
    exact Finset.image_congr fun B _ => hsh B
  have hact_add : ∀ (g₁ g₂ : ZMod q) (P : X), act (g₁ + g₂) P = act g₁ (act g₂ P) := by
    intro g₁ g₂ ⟨P, hP⟩
    apply Subtype.ext
    dsimp only [act]
    rw [Finset.image_image]
    refine Finset.image_congr fun B _ => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.image_image]
    refine Finset.image_congr fun ⟨a, b⟩ _ => ?_
    simp [shift, add_assoc, add_comm g₁ g₂]
  have hact_nsmul : ∀ (n : ℕ) (g : ZMod q) (P : X), act g P = P → act (n • g) P = P := by
    intro n g P hfix
    induction n with
    | zero => simpa using hact_zero P
    | succ n ih =>
        rw [succ_nsmul, hact_add, hfix, ih]
  let g₀ : ZMod q := (q' : ZMod q)
  let Fix : Finset X := Finset.univ.filter fun P : X => act g₀ P = P
  let Free : Finset X := Finset.univ.filter fun P : X => act g₀ P ≠ P
  have hcard_split : Fintype.card X = Fix.card + Free.card := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun P : X => act g₀ P = P)]
  -- Step 1: q ∣ Free.card (every orbit in Free has size q)!
  have hfree_triv : ∀ P ∈ Free, ∀ g : ZMod q, act g P = P → g = 0 := by
    intro P hP g hg
    have hPfree : act g₀ P ≠ P := (Finset.mem_filter.mp hP).2
    by_contra hg0
    have hk_pos : 0 < g.val := Nat.pos_of_ne_zero (fun h => hg0 (by rw [← ZMod.natCast_zmod_val g, h, Nat.cast_zero]))
    have hk_lt : g.val < q := ZMod.val_lt g
    set k := g.val
    set v := k.factorization p
    set u := k / p ^ v
    have hpow_dvd : p ^ v ∣ k := Nat.ordProj_dvd k p
    have hku : p ^ v * u = k := Nat.mul_div_cancel' hpow_dvd
    have hv_lt : v < r := by
      by_contra hge
      have : q ∣ k := dvd_trans (Nat.pow_dvd_pow p (by omega)) hpow_dvd
      exact absurd (Nat.le_of_dvd hk_pos this) (by omega)
    have hpu : ¬ p ∣ u := by
      intro h
      have hpow1 : p ^ (v + 1) ∣ k := by
        rw [← hku, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ v) h
      have hle := (hp.pow_dvd_iff_le_factorization hk_pos.ne').mp hpow1
      omega
    have hcop : Nat.Coprime u q := (hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right r
    let w : ℕ := ((ZMod.unitOfCoprime u hcop)⁻¹ : (ZMod q)ˣ).val.val
    have huw : ((u * w : ℕ) : ZMod q) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact (ZMod.unitOfCoprime u hcop).mul_inv
    have hmul_eq : (p ^ (r - 1 - v) * w) • g = g₀ := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val g]
      change ((p ^ (r - 1 - v) * w : ℕ) : ZMod q) * (k : ZMod q) = (q' : ZMod q)
      rw [← Nat.cast_mul, ← hku]
      have hre : p ^ (r - 1 - v) * w * (p ^ v * u) = q' * (u * w) := by
        have hpow_add : p ^ (r - 1 - v) * p ^ v = q' := by
          rw [← pow_add]; simp only [q']; congr 1; omega
        calc p ^ (r - 1 - v) * w * (p ^ v * u)
          _ = (p ^ (r - 1 - v) * p ^ v) * (u * w) := by ring
          _ = q' * (u * w) := by rw [hpow_add]
      rw [hre, Nat.cast_mul, huw, mul_one]
    have hfix0 : act g₀ P = P := by
      rw [← hmul_eq]
      exact hact_nsmul (p ^ (r - 1 - v) * w) g P hg
    exact hPfree hfix0
  have hq_dvd_free : q ∣ Free.card := by
    let orb (P : X) : Finset X := Finset.univ.image fun g : ZMod q => act g P
    have horb_sub : ∀ P ∈ Free, orb P ⊆ Free := by
      intro P hP Q hQ
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hQ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix => ?_⟩
      have h1 : act g (act g₀ P) = act g P := by
        rw [← hact_add, add_comm g g₀, hact_add, hfix]
      have h2 : act (-g) (act g (act g₀ P)) = act (-g) (act g P) := congr_arg (act (-g)) h1
      rw [← hact_add (-g) g (act g₀ P), ← hact_add (-g) g P, neg_add_cancel, hact_zero, hact_zero] at h2
      exact (Finset.mem_filter.mp hP).2 h2
    have horb_card : ∀ P ∈ Free, (orb P).card = q := by
      intro P hP
      rw [Finset.card_image_of_injective _ (fun g₁ g₂ heq => by
        have h1 : act (-g₂) (act g₁ P) = act (-g₂) (act g₂ P) := congr_arg (act (-g₂)) heq
        rw [← hact_add, ← hact_add, neg_add_cancel, hact_zero] at h1
        have h0 := hfree_triv P hP (-g₂ + g₁) h1
        exact eq_of_sub_eq_zero (by rwa [sub_eq_neg_add]))]
      rw [Finset.card_univ, ZMod.card]
    have horb_eq_or_disj : ∀ P₁ P₂ : X, orb P₁ = orb P₂ ∨ Disjoint (orb P₁) (orb P₂) := by
      intro P₁ P₂
      by_cases h : ∃ Q, Q ∈ orb P₁ ∧ Q ∈ orb P₂
      · left
        obtain ⟨Q, hQ1, hQ2⟩ := h
        obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hQ1
        obtain ⟨g₂, _, heq⟩ := Finset.mem_image.mp hQ2
        have hP2 : P₂ = act (g₁ - g₂) P₁ := by
          have := congr_arg (act (-g₂)) heq
          rw [← hact_add, ← hact_add, neg_add_cancel, hact_zero] at this
          simpa [sub_eq_neg_add] using this
        ext R
        simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨g, rfl⟩
          exact ⟨g - (g₁ - g₂), by rw [hP2, ← hact_add, sub_add_cancel]⟩
        · rintro ⟨g, rfl⟩
          exact ⟨g + (g₁ - g₂), by rw [hP2, ← hact_add]⟩
      · right
        rw [Finset.disjoint_left]
        intro Q h1 h2; exact h ⟨Q, h1, h2⟩
    let S : Finset (Finset X) := Free.image orb
    have hFree_eq : Free = S.biUnion id := by
      ext P
      simp only [S, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · intro hP
        exact ⟨orb P, ⟨P, hP, rfl⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hact_zero P⟩⟩
      · rintro ⟨_, ⟨Q, hQ, rfl⟩, hPQ⟩
        exact horb_sub Q hQ hPQ
    have hS_disj : (S : Set (Finset X)).PairwiseDisjoint id := by
      intro O₁ hO₁ O₂ hO₂ hne
      obtain ⟨P₁, _, rfl⟩ := Finset.mem_image.mp hO₁
      obtain ⟨P₂, _, rfl⟩ := Finset.mem_image.mp hO₂
      exact (horb_eq_or_disj P₁ P₂).resolve_left hne
    rw [hFree_eq, Finset.card_biUnion hS_disj]
    have hsum : ∑ O ∈ S, O.card = ∑ _O ∈ S, q := by
      refine Finset.sum_congr rfl fun O hO => ?_
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hO
      exact horb_card P hP
    simp only [id_eq]; rw [hsum, Finset.sum_const, smul_eq_mul]
    exact dvd_mul_left q S.card
  -- Step 2: Fix.card = Fintype.card { Q : Finset (Finset (Fin m × ZMod q')) // q5 Q }!
  let πZ : ZMod q →+* ZMod q' := ZMod.castHom hdvd (ZMod q')
  let π : Fin m × ZMod q → Fin m × ZMod q' := fun x => (x.1, πZ x.2)
  have hπ_surj : Function.Surjective π := by
    rintro ⟨a, b'⟩
    refine ⟨(a, (b'.val : ZMod q)), Prod.ext rfl ?_⟩
    dsimp only [π, πZ]; rw [map_natCast, ZMod.natCast_zmod_val]
  have hπ_shift : ∀ (x : Fin m × ZMod q), π (shift g₀ x) = π x := by
    intro ⟨a, b⟩
    refine Prod.ext rfl ?_
    simp only [π, shift, Equiv.coe_fn_mk, g₀, πZ]
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  have hπ_fiber : ∀ (x y : Fin m × ZMod q), π x = π y ↔ ∃ t : ℕ, t < p ∧ y = shift (t • g₀) x := by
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
  let liftB (B' : Finset (Fin m × ZMod q')) : Finset (Fin m × ZMod q) :=
    Finset.univ.filter fun x => π x ∈ B'
  have hliftB_card : ∀ B' : Finset (Fin m × ZMod q'), (liftB B').card = p * B'.card := by
    intro B'
    have hfib_card : ∀ y ∈ B', (Finset.univ.filter fun x => π x = y).card = p := by
      intro y _
      obtain ⟨x₀, rfl⟩ := hπ_surj y
      have hset : (Finset.univ.filter fun x => π x = π x₀) =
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
    -- Prove liftB B' = B'.biUnion (fun y => univ.filter (fun x => π x = y)) directly!
    have hbi : liftB B' = B'.biUnion (fun y => Finset.univ.filter fun x => π x = y) := by
      ext x; simp [liftB]
    rw [hbi, Finset.card_biUnion (fun y₁ _ y₂ _ hne => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]
  have hliftB_image : ∀ B' : Finset (Fin m × ZMod q'), (liftB B').image π = B' := by
    intro B'
    ext y
    simp only [Finset.mem_image, liftB, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; obtain ⟨x, rfl⟩ := hπ_surj y; exact ⟨x, hy, rfl⟩
  have hliftB_inv : ∀ B' : Finset (Fin m × ZMod q'), (liftB B').image (shift g₀) = liftB B' := by
    intro B'
    ext x
    simp only [Finset.mem_image, liftB, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x₀, hx₀, rfl⟩; rwa [hπ_shift]
    · intro hx
      refine ⟨(shift g₀).symm x, ?_, (shift g₀).apply_symm_apply x⟩
      have := hπ_shift ((shift g₀).symm x)
      rw [(shift g₀).apply_symm_apply] at this
      rwa [← this]
  have hB_eq_lift : ∀ B : Finset (Fin m × ZMod q), B.image (shift g₀) = B →
      liftB (B.image π) = B := by
    intro B hB
    have hB_pow : ∀ t : ℕ, B.image (shift (t • g₀)) = B := by
      intro t
      induction t with
      | zero => ext x; simp [shift]
      | succ t ih =>
          have hcomp : B.image (shift ((t + 1) • g₀)) = (B.image (shift (t • g₀))).image (shift g₀) := by
            rw [Finset.image_image]
            refine Finset.image_congr fun ⟨a, b⟩ _ => ?_
            ext <;> (simp [shift, Function.comp_apply, add_assoc]; try ring)
          rw [hcomp, ih, hB]
    ext x
    simp only [liftB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨x₀, hx₀, hπeq⟩
      obtain ⟨t, _, rfl⟩ := (hπ_fiber x₀ x).mp hπeq
      rw [← hB_pow t]
      exact Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩
    · intro hx; exact ⟨x, hx, rfl⟩
  -- Bijection between Fix and Y = { Q : Finset (Finset (Fin m × ZMod q')) // q5 Q }!
  let Y := { Q : Finset (Finset (Fin m × ZMod q')) // q5 Q }
  have hFix_card : Fix.card = Fintype.card Y := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨P, hP⟩ =>
          have hPfix : act g₀ P = P := (Finset.mem_filter.mp hP).2
          have hBfix : ∀ B ∈ P.1, B.image (shift g₀) = B := by
            intro B hB
            have hmem : B.image (shift g₀) ∈ P.1 := by
              have : (act g₀ P).1 = P.1 := congr_arg Subtype.val hPfix
              rw [← this]
              exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
            exact P.2.2.2.2 _ hmem B hB (Finset.card_image_of_injective B (shift g₀).injective)
          ⟨P.1.image (Finset.image π), by
            rcases P.2 with ⟨hne, hdisj, hunion, hcard⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro B' hB'
              obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
              exact (hne B hB).image π
            · intro B₁' hB₁' B₂' hB₂' hne'
              obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hB₁'
              obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hB₂'
              have hneB : B₁ ≠ B₂ := fun h => hne' (by rw [h])
              rw [Finset.disjoint_left]
              intro y hy₁ hy₂
              obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
              obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hy₂
              have hx1_in_B2 : x₁ ∈ B₂ := by
                rw [← hB_eq_lift B₂ (hBfix B₂ hB₂)]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨x₂, hx₂, heq⟩⟩
              exact (Finset.disjoint_left.mp (hdisj B₁ hB₁ B₂ hB₂ hneB)) hx₁ hx1_in_B2
            · ext y
              simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
              obtain ⟨x, rfl⟩ := hπ_surj y
              have hx : x ∈ P.1.biUnion id := by rw [hunion]; exact Finset.mem_univ _
              obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
              exact ⟨B.image π, ⟨B, hB, rfl⟩, Finset.mem_image.mpr ⟨x, hxB, rfl⟩⟩
            · intro B₁' hB₁' B₂' hB₂' hc
              obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hB₁'
              obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hB₂'
              have hc1 : B₁.card = p * (B₁.image π).card := by
                rw [← hliftB_card, hB_eq_lift B₁ (hBfix B₁ hB₁)]
              have hc2 : B₂.card = p * (B₂.image π).card := by
                rw [← hliftB_card, hB_eq_lift B₂ (hBfix B₂ hB₂)]
              have hBeq : B₁ = B₂ := hcard B₁ hB₁ B₂ hB₂ (by rw [hc1, hc2, hc])
              rw [hBeq]⟩
        invFun := fun ⟨Q, hQ⟩ =>
          ⟨⟨Q.image liftB, by
            rcases hQ with ⟨hne, hdisj, hunion, hcard⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro B hB
              obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
              obtain ⟨y, hy⟩ := hne B' hB'
              obtain ⟨x, rfl⟩ := hπ_surj y
              exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
            · intro B₁ hB₁ B₂ hB₂ hneB
              obtain ⟨B₁', hB₁', rfl⟩ := Finset.mem_image.mp hB₁
              obtain ⟨B₂', hB₂', rfl⟩ := Finset.mem_image.mp hB₂
              have hne' : B₁' ≠ B₂' := fun h => hneB (by rw [h])
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              exact (Finset.disjoint_left.mp (hdisj B₁' hB₁' B₂' hB₂' hne'))
                (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
            · ext x
              simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
              have hy : π x ∈ Q.biUnion id := by rw [hunion]; exact Finset.mem_univ _
              obtain ⟨B', hB', hyB'⟩ := Finset.mem_biUnion.mp hy
              exact ⟨liftB B', ⟨B', hB', rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB'⟩⟩
            · intro B₁ hB₁ B₂ hB₂ hc
              obtain ⟨B₁', hB₁', rfl⟩ := Finset.mem_image.mp hB₁
              obtain ⟨B₂', hB₂', rfl⟩ := Finset.mem_image.mp hB₂
              rw [hliftB_card, hliftB_card] at hc
              have hc' : B₁'.card = B₂'.card := Nat.eq_of_mul_eq_mul_left hp.pos hc
              rw [hcard B₁' hB₁' B₂' hB₂' hc']⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
             apply Subtype.ext
             dsimp only [act]
             rw [Finset.image_image]
             exact Finset.image_congr fun B' _ => hliftB_inv B'⟩⟩
        left_inv := fun ⟨P, hP⟩ => by
          apply Subtype.ext; apply Subtype.ext
          dsimp only
          have hPfix : act g₀ P = P := (Finset.mem_filter.mp hP).2
          have hBfix : ∀ B ∈ P.1, B.image (shift g₀) = B := by
            intro B hB
            have hmem : B.image (shift g₀) ∈ P.1 := by
              have : (act g₀ P).1 = P.1 := congr_arg Subtype.val hPfix
              rw [← this]; exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
            exact P.2.2.2.2 _ hmem B hB (Finset.card_image_of_injective B (shift g₀).injective)
          rw [Finset.image_image]
          conv_rhs => rw [← Finset.image_id (s := P.1)]
          exact Finset.image_congr fun B hB => hB_eq_lift B (hBfix B hB)
        right_inv := fun ⟨Q, hQ⟩ => by
          apply Subtype.ext
          dsimp only
          rw [Finset.image_image]
          conv_rhs => rw [← Finset.image_id (s := Q)]
          exact Finset.image_congr fun B' _ => hliftB_image B' }
  have hdiff : (Fintype.card X : ℤ) - (Fintype.card Y : ℤ) = (Free.card : ℤ) := by
    rw [hcard_split, hFix_card, Nat.cast_add]; ring
  rw [hdiff]
  exact Int.natCast_dvd_natCast.mpr hq_dvd_free

theorem main_proof :
    ∀ n : ℕ, ∃ z : ℤ, a168268Coeffs n = (z : ℚ) := by
  have hint : q1 (q2 fun n => (a007837 n : ℤ)) := by
    apply isIntegerSeries_of_gauss_cong (fun n => (a007837 n : ℤ))
    intro p r m hp hr hm _
    exact a007837_gauss_cong hp hr hm
  intro n
  rw [a168268Coeffs_eq_expLogCoeffs n]
  simpa [q2] using hint n

end OMA.S_oeis_a168268

theorem OMA.solution : type_of% @OMA.S_oeis_a168268.main :=
  OMA.S_oeis_a168268.main_proof
