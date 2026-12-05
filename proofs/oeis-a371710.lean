import OMAStatements.S_oeis_a371710

namespace OMA.P_oeis_a371710

open PowerSeries Finset

private def IsH (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, coeff n F = (z : ℚ) / (n.factorial : ℚ)

private def IsH3 (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, coeff n F = ((3 * z : ℤ) : ℚ) / (n.factorial : ℚ)

private lemma IsH.mul {F G : PowerSeries ℚ} (hF : IsH F) (hG : IsH G) : IsH (F * G) := fun n => by
  choose a ha using hF; choose b hb using hG
  refine ⟨∑ k ∈ range (n + 1), (n.choose k : ℤ) * a k * b (n - k), ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i F * coeff j G),
    Int.cast_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [ha k, hb (n - k)]; push_cast; rw [Nat.cast_choose ℚ hkn]; field_simp

private lemma IsH.deriv {F : PowerSeries ℚ} (hF : IsH F) : IsH (derivative ℚ F) := fun n => by
  obtain ⟨a, ha⟩ := hF (n + 1)
  exact ⟨a, by rw [coeff_derivative, ha, Nat.factorial_succ]; push_cast; field_simp⟩

private lemma IsH.of_deriv {F : PowerSeries ℚ} (h0 : coeff 0 F = 0) (hd : IsH (derivative ℚ F)) :
    IsH F := fun n => by
  cases n with
  | zero => exact ⟨0, by simp [h0]⟩
  | succ n =>
    obtain ⟨a, ha⟩ := hd n
    rw [coeff_derivative] at ha
    refine ⟨a, ?_⟩
    rw [Nat.factorial_succ]; push_cast
    apply mul_right_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0)
    rw [ha]; field_simp

private lemma IsH.div_pow {F : PowerSeries ℚ} (hF : IsH F) (h0 : coeff 0 F = 0) :
    ∀ m : ℕ, IsH ((1 / (m.factorial : ℚ)) • F ^ m)
  | 0 => fun n => ⟨if n = 0 then 1 else 0, by
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_smul, coeff_one]
      split_ifs with h <;> simp [h]⟩
  | m + 1 => by
    apply IsH.of_deriv
    · rw [coeff_smul, smul_eq_mul, coeff_zero_eq_constantCoeff, map_pow,
        ← coeff_zero_eq_constantCoeff, h0, zero_pow (Nat.succ_ne_zero m), mul_zero]
    · have hd : derivative ℚ ((1 / ((m + 1).factorial : ℚ)) • F ^ (m + 1)) =
          ((1 / (m.factorial : ℚ)) • F ^ m) * derivative ℚ F := by
        have hsm : derivative ℚ ((1 / ((m + 1).factorial : ℚ)) • F ^ (m + 1)) =
            (1 / ((m + 1).factorial : ℚ)) • derivative ℚ (F ^ (m + 1)) :=
          (derivative ℚ).toLinearMap.map_smul _ _
        rw [hsm, derivative_pow, Nat.add_sub_cancel, ← smul_mul_assoc]
        congr 1; ext k
        rw [coeff_smul, coeff_smul, ← nsmul_eq_mul, map_nsmul, smul_eq_mul, smul_eq_mul,
          nsmul_eq_mul, Nat.factorial_succ]
        push_cast; field_simp
      rw [hd]
      exact (hF.div_pow h0 m).mul hF.deriv

private lemma IsH3.of_nat_mul {F : PowerSeries ℚ} (hF : IsH F) {c : ℕ} (hc : 3 ∣ c) :
    IsH3 ((c : ℚ) • F) := fun n => by
  obtain ⟨q, rfl⟩ := hc; obtain ⟨a, ha⟩ := hF n
  exact ⟨q * a, by rw [coeff_smul, smul_eq_mul, ha]; push_cast; ring⟩

private lemma IsH3.sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, IsH3 (f i)) : IsH3 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0, by simp⟩
  | insert a s ha ih =>
    intro n
    obtain ⟨x, hx⟩ := h a (mem_insert_self a s) n
    obtain ⟨y, hy⟩ := ih (fun i hi => h i (mem_insert_of_mem hi)) n
    exact ⟨x + y, by rw [sum_insert ha, map_add, hx, hy]; push_cast; ring⟩

private def hmul3 (f g : ℕ → ZMod 3) (n : ℕ) : ZMod 3 :=
  ∑ k ∈ range (n + 1), (n.choose k : ZMod 3) * f k * g (n - k)

private lemma hmul3_comm (f g : ℕ → ZMod 3) (n : ℕ) : hmul3 f g n = hmul3 g f n := by
  simp only [hmul3]; rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, Nat.choose_symm hkn]; ring

private lemma hmul3_add_left (f1 f2 g : ℕ → ZMod 3) (n : ℕ) :
    hmul3 (fun k => f1 k + f2 k) g n = hmul3 f1 g n + hmul3 f2 g n := by
  simp only [hmul3, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

private lemma hmul3_add_right (f g1 g2 : ℕ → ZMod 3) (n : ℕ) :
    hmul3 f (fun k => g1 k + g2 k) n = hmul3 f g1 n + hmul3 f g2 n := by
  rw [hmul3_comm, hmul3_add_left, hmul3_comm, hmul3_comm g2]

private lemma hmul3_sub_left (f1 f2 g : ℕ → ZMod 3) (n : ℕ) :
    hmul3 (fun k => f1 k - f2 k) g n = hmul3 f1 g n - hmul3 f2 g n := by
  simp only [hmul3, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

private lemma hmul3_sub_right (f g1 g2 : ℕ → ZMod 3) (n : ℕ) :
    hmul3 f (fun k => g1 k - g2 k) n = hmul3 f g1 n - hmul3 f g2 n := by
  rw [hmul3_comm, hmul3_sub_left, hmul3_comm, hmul3_comm g2]

private lemma hmul3_exp (c1 c2 : ZMod 3) (n : ℕ) :
    hmul3 (fun k => c1 ^ k) (fun k => c2 ^ k) n = (c1 + c2) ^ n := by
  simp only [hmul3]; rw [add_pow]; exact sum_congr rfl fun _ _ => by ring

private lemma hmul3_shift_left (g h : ℕ → ZMod 3) (n : ℕ) :
    hmul3 (fun k => if k = 0 then 0 else (k : ZMod 3) * g (k - 1)) h n =
      if n = 0 then 0 else (n : ZMod 3) * hmul3 g h (n - 1) := by
  cases n with
  | zero => simp [hmul3]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, hmul3, sum_range_succ', hmul3, mul_sum]
    simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    refine sum_congr rfl fun k _ => ?_
    have hch : ((n + 1).choose (k + 1) : ZMod 3) * ((k + 1 : ℕ) : ZMod 3) =
        ((n + 1 : ℕ) : ZMod 3) * (n.choose k : ZMod 3) := by
      have := Nat.add_one_mul_choose_eq n k
      rw [← Nat.cast_mul, ← Nat.cast_mul]
      exact congrArg (Nat.cast : ℕ → ZMod 3) (by linarith)
    rw [show n + 1 - (k + 1) = n - k by omega]
    linear_combination hch * g k * h (n - k)

private def f0 (k : ℕ) : ZMod 3 :=
  (if k = 0 then 1 else 0) - (-1 : ZMod 3) ^ k +
    if k = 0 then 0 else (k : ZMod 3) * (1 + (-1 : ZMod 3) ^ (k - 1) + if k - 1 = 0 then 1 else 0)

private lemma hmul3_f0_f0 (m : ℕ) :
    hmul3 f0 f0 m = if 2 ≤ m ∧ Even m then 2 else 0 := by
  let d0 : ℕ → ZMod 3 := fun k => if k = 0 then 1 else 0
  let e1 : ℕ → ZMod 3 := fun k => (1 : ZMod 3) ^ k
  let em1 : ℕ → ZMod 3 := fun k => (-1 : ZMod 3) ^ k
  let u : ℕ → ZMod 3 := fun k => d0 k - em1 k
  let v : ℕ → ZMod 3 := fun k => e1 k + em1 k + d0 k
  let dv : ℕ → ZMod 3 := fun k => if k = 0 then 0 else (k : ZMod 3) * v (k - 1)
  have hf0 : f0 = fun k => u k + dv k := by funext k; simp [f0, u, dv, v, d0, e1, em1]
  have hd0L (g : ℕ → ZMod 3) (n : ℕ) : hmul3 d0 g n = g n := by
    simp only [hmul3, d0]
    rw [sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (mem_range.mpr (Nat.succ_pos n)) h
  have hd0R (g : ℕ → ZMod 3) (n : ℕ) : hmul3 g d0 n = g n := by rw [hmul3_comm, hd0L]
  have he1m1 (n : ℕ) : hmul3 e1 em1 n = d0 n := by
    rw [hmul3_exp, add_neg_cancel]; cases n <;> simp [d0]
  have hem1e1 (n : ℕ) : hmul3 em1 e1 n = d0 n := by rw [hmul3_comm, he1m1]
  have he11 (n : ℕ) : hmul3 e1 e1 n = em1 n := by
    rw [hmul3_exp, show (1 : ZMod 3) + 1 = -1 by decide]
  have hem11 (n : ℕ) : hmul3 em1 em1 n = e1 n := by
    rw [hmul3_exp, show (-1 : ZMod 3) + (-1) = 1 by decide]
  have huv (n : ℕ) : hmul3 u v n = 0 := by
    simp only [u, v, hmul3_sub_left, hmul3_add_right, hd0L, hd0R, hem1e1, hem11]; ring
  have hvv (n : ℕ) : hmul3 v v n = 0 := by
    simp only [v, hmul3_add_left, hmul3_add_right, hd0L, hd0R, he11, he1m1, hem1e1, hem11]
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination (e1 n + em1 n + d0 n) * h3
  have huu (n : ℕ) : hmul3 u u n = d0 n + em1 n + e1 n := by
    simp only [u, hmul3_sub_left, hmul3_sub_right, hd0L, hd0R, hem11]
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination -em1 n * h3
  have hudv (n : ℕ) : hmul3 u dv n = 0 := by
    rw [hmul3_comm, hmul3_shift_left]; split_ifs with h
    · rfl
    · rw [hmul3_comm, huv, mul_zero]
  have hdvdv (n : ℕ) : hmul3 dv dv n = 0 := by
    rw [hmul3_shift_left]; split_ifs with h
    · rfl
    · rw [hmul3_comm, hmul3_shift_left]; split_ifs with h'
      · simp
      · rw [hvv, mul_zero, mul_zero]
  rw [hf0, hmul3_add_left, hmul3_add_right, hmul3_add_right, huu, hudv, hmul3_comm dv u, hudv,
    hdvdv, add_zero, add_zero, add_zero]
  cases m with
  | zero => simp [d0, em1, e1]; decide
  | succ m =>
    simp only [d0, em1, e1, Nat.succ_ne_zero, ↓reduceIte, one_pow, zero_add]
    by_cases hev : Even (m + 1)
    · have h2 : 2 ≤ m + 1 := by obtain ⟨r, hr⟩ := hev; omega
      rw [hev.neg_one_pow, if_pos ⟨h2, hev⟩]; decide
    · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow, if_neg (by tauto)]; ring

private theorem main_proved : type_of% @OMA.S_oeis_a371710.main := by
  intro a ha0 heq
  let A : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ) / (n.factorial : ℚ)
  have hA : IsH A := fun n => ⟨a n, by simp [A]⟩
  have hA0 : coeff 0 A = 0 := by simp [A, ha0]
  have hnegX : IsH (-X : PowerSeries ℚ) := fun n => ⟨if n = 1 then -1 else 0, by
    rw [map_neg, coeff_X]; split_ifs with h <;> simp [h]⟩
  have hterm_ge3 (n : ℕ) (hn : 3 ≤ n) :
      IsH3 ((1 / (n.factorial : ℚ)) • (A ^ n - X) ^ n - (1 / (n.factorial : ℚ)) • (-X) ^ n) := by
    have hexp : (1 / (n.factorial : ℚ)) • (A ^ n - X) ^ n - (1 / (n.factorial : ℚ)) • (-X) ^ n =
        ∑ j ∈ Icc 1 n,
          (((n * j).factorial / j.factorial : ℕ) : ℚ) •
            (((1 / ((n - j).factorial : ℚ)) • (-X) ^ (n - j)) *
              ((1 / ((n * j).factorial : ℚ)) • A ^ (n * j))) := by
      rw [show A ^ n - X = A ^ n + -X from sub_eq_add_neg _ _, add_pow, sum_range_succ',
        Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one, Nat.sub_zero, smul_add,
        add_sub_cancel_right, smul_sum,
        show Icc 1 n = (range n).image (· + 1) by
          ext x; simp only [mem_Icc, mem_image, mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩, by rintro ⟨y, hy, rfl⟩; omega⟩,
        sum_image fun _ _ _ _ h => by omega]
      refine sum_congr rfl fun i hi => ?_
      have hi1 : i + 1 ≤ n := by have := mem_range.mp hi; omega
      rw [← pow_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_assoc]
      have hdvd : (i + 1).factorial ∣ (n * (i + 1)).factorial :=
        Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (by omega))
      have hch : (n.choose (i + 1) : ℚ) * ((i + 1).factorial : ℚ) * ((n - (i + 1)).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi1
      have hdiv : (((n * (i + 1)).factorial / (i + 1).factorial : ℕ) : ℚ) * ((i + 1).factorial : ℚ) =
          ((n * (i + 1)).factorial : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
      have hcoeff : (1 / (n.factorial : ℚ)) * (n.choose (i + 1) : ℚ) =
          (((n * (i + 1)).factorial / (i + 1).factorial : ℕ) : ℚ) *
            (1 / ((n - (i + 1)).factorial : ℚ)) * (1 / ((n * (i + 1)).factorial : ℚ)) := by
        field_simp
        apply mul_right_cancel₀ (by positivity : ((i + 1).factorial : ℚ) ≠ 0)
        linear_combination (n * (i + 1)).factorial * hch - (n.factorial : ℚ) * hdiv
      rw [← mul_assoc, mul_comm _ ((n.choose (i + 1) : ℕ) : PowerSeries ℚ), ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hcoeff, mul_comm (A ^ (n * (i + 1)))]
    rw [hexp]
    refine IsH3.sum _ _ fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have h3dvd : 3 ∣ (n * j).factorial / j.factorial := by
      have hdvd : j.factorial ∣ (n * j).factorial :=
        Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (by omega))
      refine (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos j)).mp ?_
      rw [Nat.mul_div_cancel' hdvd]
      by_cases hj' : j = 1
      · subst hj'; simp [Nat.dvd_factorial (by omega) hn]
      · have hprod : 3 ∣ (j + 1) * (j + 2) * (j + 3) := by
          have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
          rcases this with h | h | h
          · exact dvd_mul_of_dvd_right ⟨j / 3 + 1, by omega⟩ _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨j / 3 + 1, by omega⟩ _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨j / 3 + 1, by omega⟩ _) _
        calc j.factorial * 3 ∣ j.factorial * ((j + 1) * (j + 2) * (j + 3)) :=
              Nat.mul_dvd_mul_left _ hprod
          _ = (j + 3).factorial := by simp [Nat.factorial_succ]; ring
          _ ∣ (n * j).factorial :=
              Nat.factorial_dvd_factorial ((show j + 3 ≤ 3 * j by omega).trans (Nat.mul_le_mul_right j hn))
    exact IsH3.of_nat_mul ((hnegX.div_pow (by simp) (n - j)).mul (hA.div_pow hA0 (n * j))) h3dvd
  have hterm_2 : IsH3 ((1 / ((2 : ℕ).factorial : ℚ)) • (A ^ 2 - X) ^ 2 -
      (-X * A ^ 2 + (1 / 2 : ℚ) • X ^ 2)) := by
    have heq2 : (1 / ((2 : ℕ).factorial : ℚ)) • (A ^ 2 - X) ^ 2 - (-X * A ^ 2 + (1 / 2 : ℚ) • X ^ 2) =
        ((12 : ℕ) : ℚ) • ((1 / ((4 : ℕ).factorial : ℚ)) • A ^ 4) := by
      ext r
      have hring : (A ^ 2 - X) ^ 2 = A ^ 4 - (2 : ℚ) • (X * A ^ 2) + X ^ 2 := by
        rw [Algebra.smul_def, map_ofNat]; ring
      rw [hring]; simp [Nat.factorial]; ring
    rw [heq2]; exact IsH3.of_nat_mul (hA.div_pow hA0 4) (by decide)
  have hA2_coeff (m : ℕ) :
      coeff m (A ^ 2) = ((∑ i ∈ range (m + 1), (m.choose i : ℤ) * a i * a (m - i) : ℤ) : ℚ) / (m.factorial : ℚ) := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i A * coeff j A),
      Int.cast_sum, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [A, coeff_mk]; push_cast; rw [Nat.cast_choose ℚ him]; field_simp
  have hrec (k : ℕ) (hk : 3 ≤ k) :
      (a k : ZMod 3) = (k : ZMod 3) * hmul3 (fun i => (a i : ZMod 3))
        (fun i => (a i : ZMod 3)) (k - 1) - (-1 : ZMod 3) ^ k := by
    have hsum := heq k
    dsimp only at hsum
    rw [if_neg (by omega : k ≠ 0)] at hsum
    obtain ⟨z3, hz3⟩ := (IsH3.sum (Ico 3 (k + 1)) _ fun n hn => hterm_ge3 n (mem_Ico.mp hn).1) k
    obtain ⟨z2, hz2⟩ := hterm_2 k
    have hsplit : range (k + 1) = range 3 ∪ Ico 3 (k + 1) := by
      ext x; simp only [mem_union, mem_range, mem_Ico]; omega
    rw [hsplit, sum_union (disjoint_left.mpr fun x hx1 hx2 => by
      simp only [mem_range, mem_Ico] at hx1 hx2; omega)] at hsum
    have htail : ∑ n ∈ Ico 3 (k + 1), (1 / (n.factorial : ℚ)) * coeff k ((A ^ n - X) ^ n) =
        (((-1 : ℤ) ^ k + 3 * z3 : ℤ) : ℚ) / (k.factorial : ℚ) := by
      have hsub : ((3 * z3 : ℤ) : ℚ) / (k.factorial : ℚ) =
          (∑ n ∈ Ico 3 (k + 1), (1 / (n.factorial : ℚ)) * coeff k ((A ^ n - X) ^ n)) -
          ∑ n ∈ Ico 3 (k + 1), (1 / (n.factorial : ℚ)) * coeff k ((-X) ^ n) := by
        rw [← hz3, map_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by simp
      have hneg : ∑ n ∈ Ico 3 (k + 1), (1 / (n.factorial : ℚ)) * coeff k ((-X) ^ n) =
          (((-1 : ℤ) ^ k : ℤ) : ℚ) / (k.factorial : ℚ) := by
        rw [sum_eq_single k]
        · rw [neg_pow, show (-1 : PowerSeries ℚ) ^ k = C ((-1 : ℚ) ^ k) by simp,
            coeff_C_mul, coeff_X_pow_self]; push_cast; ring
        · intro n _ hnk
          rw [neg_pow, show (-1 : PowerSeries ℚ) ^ n = C ((-1 : ℚ) ^ n) by simp,
            coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hnk), mul_zero, mul_zero]
        · intro h; exact absurd (mem_Ico.mpr ⟨hk, by omega⟩) h
      push_cast at hsub hneg ⊢; rw [add_div]; linarith
    have h2eq : (1 / ((2 : ℕ).factorial : ℚ)) * coeff k ((A ^ 2 - X) ^ 2) =
        ((-(k : ℤ) * ∑ i ∈ range k, ((k - 1).choose i : ℤ) * a i * a (k - 1 - i) + 3 * z2 : ℤ) : ℚ) /
          (k.factorial : ℚ) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [map_sub, map_add, coeff_smul, smul_eq_mul, coeff_smul, smul_eq_mul, coeff_X_pow,
        if_neg (by omega : j.succ ≠ 2), mul_zero, add_zero, neg_mul, map_neg, coeff_succ_X_mul,
        hA2_coeff j, Nat.factorial_succ j, Nat.succ_eq_add_one] at hz2
      rw [Nat.factorial_succ j, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      push_cast at hz2 ⊢; field_simp at hz2 ⊢; linarith
    rw [sum_range_succ, sum_range_succ, sum_range_succ, range_zero, sum_empty, zero_add,
      htail, h2eq] at hsum
    have h01 : (1 / ((0 : ℕ).factorial : ℚ)) * coeff k ((A ^ 0 - X) ^ 0) +
        (1 / ((1 : ℕ).factorial : ℚ)) * coeff k ((A ^ 1 - X) ^ 1) = (a k : ℚ) / (k.factorial : ℚ) := by
      simp [coeff_one, coeff_X, A, show k ≠ 0 by omega, show k ≠ 1 by omega]
    rw [h01] at hsum
    have hz0 : a k - (k : ℤ) * (∑ i ∈ range k, ((k - 1).choose i : ℤ) * a i * a (k - 1 - i)) +
        (-1 : ℤ) ^ k + 3 * (z2 + z3) = 0 := by
      have hq : ((a k - (k : ℤ) * (∑ i ∈ range k, ((k - 1).choose i : ℤ) * a i * a (k - 1 - i)) +
          (-1 : ℤ) ^ k + 3 * (z2 + z3) : ℤ) : ℚ) / (k.factorial : ℚ) = 0 := by
        push_cast at hsum ⊢; linear_combination hsum
      exact_mod_cast (div_eq_zero_iff.mp hq).resolve_right (by positivity : (k.factorial : ℚ) ≠ 0)
    have hm3 := congrArg (Int.cast : ℤ → ZMod 3) hz0
    push_cast at hm3
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero,
      show (∑ x ∈ range k, ((k - 1).choose x : ZMod 3) * (a x : ZMod 3) * (a (k - 1 - x) : ZMod 3)) =
        hmul3 (fun i => (a i : ZMod 3)) (fun i => (a i : ZMod 3)) (k - 1) by
          simp [hmul3, show k - 1 + 1 = k by omega]] at hm3
    linear_combination hm3
  have ha_eq : ∀ k : ℕ, (a k : ZMod 3) = f0 k := fun k => by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | _ | k
      · simp [ha0, f0]
      · have h1 := heq 1
        simp [sum_range_succ, coeff_one, coeff_X] at h1
        have ha1 : a 1 = 1 := by exact_mod_cast (sub_eq_zero.mp h1)
        rw [ha1]; simp [f0]; decide
      · have h2 := heq 2
        obtain ⟨z2, hz2⟩ := hterm_2 2
        rw [map_sub, map_add, coeff_smul, smul_eq_mul, coeff_smul, smul_eq_mul, coeff_X_pow_self,
          neg_mul, map_neg, coeff_succ_X_mul, hA2_coeff 1] at hz2
        simp [sum_range_succ, coeff_one, coeff_X, A, ha0, Nat.factorial] at h2 hz2
        have ha2 : a 2 + 1 + 3 * z2 = 0 := by
          have hq : ((a 2 + 1 + 3 * z2 : ℤ) : ℚ) = 0 := by push_cast; linarith
          exact_mod_cast hq
        have hm := congrArg (Int.cast : ℤ → ZMod 3) ha2
        push_cast at hm; rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero] at hm
        simp [f0]; linear_combination hm
      · rw [hrec (k + 3) (by omega)]
        have hhm : hmul3 (fun i => (a i : ZMod 3)) (fun i => (a i : ZMod 3)) (k + 2) = hmul3 f0 f0 (k + 2) :=
          sum_congr rfl fun i hi => by
            have := Nat.lt_succ_iff.mp (mem_range.mp hi)
            dsimp only; rw [ih i (by omega), ih (k + 2 - i) (by omega)]
        rw [show k + 3 - 1 = k + 2 by omega, hhm, hmul3_f0_f0]
        simp only [show 2 ≤ k + 2 by omega, true_and, f0, Nat.succ_ne_zero,
          show k + 3 - 1 = k + 2 by omega, show k + 2 ≠ 0 by omega, ↓reduceIte, zero_sub, add_zero]
        by_cases hev : Even (k + 2)
        · rw [if_pos hev, hev.neg_one_pow]; ring
        · rw [if_neg hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring
  have hmod3 (m r : ℕ) (hr : r < 3) (h : (a m : ZMod 3) = (r : ZMod 3)) : a m % 3 = (r : ℤ) := by
    have hd : (3 : ℤ) ∣ a m - r :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact sub_eq_zero.mpr h)
    omega
  intro n hn
  have hf (r : ℕ) (hr : 2 ≤ 6 * n + r) :
      (a (6 * n + r) : ZMod 3) =
        -(-1 : ZMod 3) ^ r + (r : ZMod 3) * (1 + (-1 : ZMod 3) ^ (r + 1)) := by
    rw [ha_eq]
    simp only [f0, show 6 * n + r ≠ 0 by omega, show 6 * n + r - 1 ≠ 0 by omega, ↓reduceIte,
      zero_sub, add_zero]
    have h6 : ((6 * n + r : ℕ) : ZMod 3) = (r : ZMod 3) := by
      push_cast; rw [show (6 : ZMod 3) = 0 by decide, zero_mul, zero_add]
    have hp1 : (-1 : ZMod 3) ^ (6 * n + r) = (-1 : ZMod 3) ^ r := by
      rw [pow_add, show 6 * n = 2 * (3 * n) by omega, pow_mul]; norm_num
    have hp2 : (-1 : ZMod 3) ^ (6 * n + r - 1) = (-1 : ZMod 3) ^ (r + 1) := by
      rw [show 6 * n + r - 1 = 2 * (3 * n - 1) + (r + 1) by omega, pow_add, pow_mul]; norm_num
    rw [h6, hp1, hp2]
  refine ⟨hmod3 _ 2 (by omega) ?_, hmod3 _ 0 (by omega) ?_, hmod3 _ 2 (by omega) ?_,
    hmod3 _ 1 (by omega) ?_, hmod3 _ 2 (by omega) ?_, hmod3 _ 2 (by omega) ?_⟩
  · simpa using (hf 0 (by omega)).trans (by decide)
  · exact (hf 1 (by omega)).trans (by decide)
  · exact (hf 2 (by omega)).trans (by decide)
  · exact (hf 3 (by omega)).trans (by decide)
  · exact (hf 4 (by omega)).trans (by decide)
  · exact (hf 5 (by omega)).trans (by decide)

end OMA.P_oeis_a371710

theorem OMA.solution : type_of% @OMA.S_oeis_a371710.main :=
  OMA.P_oeis_a371710.main_proved
