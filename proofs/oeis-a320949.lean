import OMAStatements.S_oeis_a320949
import Mathlib

namespace OMA.P_oeis_a320949

open Finset PowerSeries

private lemma sum_range_choose (n d : ℕ) :
    ∑ k ∈ range (n + 1), k.choose d = (n + 1).choose (d + 1) := by
  induction n with
  | zero => cases d <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih => rw [sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ]

private lemma hasSum_choose_div_pow2 (d : ℕ) :
    HasSum (fun n : ℕ => (n.choose d : ℝ) / 2 ^ (n + 1)) 1 := by
  have h0 : HasSum (fun n : ℕ => (1 : ℝ) / 2 ^ (n + 1)) 1 := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2)
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at h
    refine h.congr_fun fun n => ?_
    rw [pow_succ, one_div, one_div, inv_pow, mul_inv]; ring
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    have hs1 : Summable (fun n : ℕ => ‖(n.choose d : ℝ) / 2 ^ (n + 1)‖) :=
      ih.summable.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
    have hs2 : Summable (fun n : ℕ => ‖(1 : ℝ) / 2 ^ (n + 1)‖) :=
      h0.summable.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
    have hp := hasSum_sum_range_mul_of_summable_norm hs1 hs2
    rw [ih.tsum_eq, h0.tsum_eq, mul_one] at hp
    have hsh : HasSum (fun n : ℕ => ((n + 1).choose (d + 1) : ℝ) / 2 ^ (n + 2)) 1 := by
      refine hp.congr_fun fun n => ?_
      have ht : ∀ k ∈ range (n + 1),
          ((k.choose d : ℝ) / 2 ^ (k + 1)) * ((1 : ℝ) / 2 ^ (n - k + 1)) =
            (k.choose d : ℝ) / 2 ^ (n + 2) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [div_mul_div_comm, mul_one, ← pow_add, show k + 1 + (n - k + 1) = n + 2 by omega]
      rw [sum_congr rfl ht, ← sum_div, ← Nat.cast_sum, sum_range_choose]
    have hfull := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (n.choose (d + 1) : ℝ) / 2 ^ (n + 1))).mp
      (by simpa using hsh)
    simpa using hfull

private lemma hasSum_choose_add_div_pow2 {a d : ℕ} (had : a ≤ d) :
    HasSum (fun n : ℕ => ((n + a).choose d : ℝ) / 2 ^ (n + 1)) ((2 : ℝ) ^ a) := by
  have h1 := (hasSum_nat_add_iff' a (f := fun n : ℕ => (n.choose d : ℝ) / 2 ^ (n + 1))).mpr
    (hasSum_choose_div_pow2 d)
  have hzero : ∑ i ∈ range a, (i.choose d : ℝ) / 2 ^ (i + 1) = 0 :=
    sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le (mem_range.mp hi) had), Nat.cast_zero, zero_div]
  rw [hzero, sub_zero] at h1
  have h2 := h1.mul_left ((2 : ℝ) ^ a)
  rw [mul_one] at h2
  refine h2.congr_fun fun n => ?_
  have hpow : (2 : ℝ) ^ (n + a + 1) = (2 : ℝ) ^ a * (2 : ℝ) ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, mul_div_assoc', mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ a ≠ 0)]

/-- Unified triangular polynomial-basis expansion and weighted geometric sum evaluation. -/
private lemma triangular_hasSum (pts : ℕ → ℚ) (hpts : Function.Injective pts)
    (basis : ℕ → Polynomial ℚ) (val : ℕ → ℕ → ℤ) (sumVal : ℕ → ℤ)
    (hdegB : ∀ m, (basis m).natDegree ≤ m)
    (hevalB : ∀ m n, (basis m).eval (pts n) = (val m n : ℚ))
    (hzeroB : ∀ m i, i < m → val m i = 0)
    (honeB : ∀ m, val m m = 1)
    (hsumB : ∀ m, HasSum (fun n : ℕ => (val m n : ℝ) / 2 ^ (n + 1)) (sumVal m : ℝ))
    (s d : ℕ) (Q : Polynomial ℚ) (hdegQ : Q.natDegree ≤ d)
    (hrootQ : ∀ i < s, Q.eval (pts i) = 0)
    (hintQ : ∀ n : ℕ, ∃ z : ℤ, Q.eval (pts n) = (z : ℚ)) :
    ∃ c : ℕ → ℤ,
      HasSum (fun n : ℕ => ((Q.eval (pts n) : ℚ) : ℝ) / 2 ^ (n + 1))
        ((∑ m ∈ Ico s (d + 1), c m * sumVal m : ℤ) : ℝ) := by
  have hexp : ∀ t u : ℕ, ∀ P : Polynomial ℚ,
      P.natDegree < u + t → (∀ i < u, P.eval (pts i) = 0) →
      (∀ n : ℕ, ∃ z : ℤ, P.eval (pts n) = (z : ℚ)) →
      ∃ c : ℕ → ℤ, ∀ n : ℕ, P.eval (pts n) = ∑ m ∈ Ico u (u + t), (c m : ℚ) * (val m n : ℚ) := by
    intro t
    induction t with
    | zero =>
      intro u P hdeg hroot _
      have hP0 : P = 0 := by
        apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P ((range u).image pts)
        · intro x hx
          rcases mem_image.mp hx with ⟨i, hi, rfl⟩
          exact hroot i (mem_range.mp hi)
        · rw [card_image_of_injective _ hpts, card_range]; omega
      exact ⟨fun _ => 0, fun n => by simp [hP0]⟩
    | succ t ih =>
      intro u P hdeg hroot hint
      obtain ⟨cu, hcu⟩ := hint u
      let P' : Polynomial ℚ := P - Polynomial.C (cu : ℚ) * basis u
      have hdeg' : P'.natDegree < (u + 1) + t := by
        have h1 : (Polynomial.C (cu : ℚ) * basis u).natDegree ≤ u :=
          (Polynomial.natDegree_C_mul_le _ _).trans (hdegB u)
        exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by omega) (by omega))
      have hroot' : ∀ i < u + 1, P'.eval (pts i) = 0 := by
        intro i hi
        simp only [P', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hevalB]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · rw [hroot i hlt, hzeroB u i hlt, Int.cast_zero, mul_zero, sub_zero]
        · rw [hcu, honeB i, Int.cast_one, mul_one, sub_self]
      have hint' : ∀ n : ℕ, ∃ z : ℤ, P'.eval (pts n) = (z : ℚ) := by
        intro n
        obtain ⟨z, hz⟩ := hint n
        refine ⟨z - cu * val u n, ?_⟩
        simp only [P', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hevalB, hz]
        push_cast; ring
      obtain ⟨c', hc'⟩ := ih (u + 1) P' hdeg' hroot' hint'
      refine ⟨fun m => if m = u then cu else c' m, fun n => ?_⟩
      have hP : P.eval (pts n) = (cu : ℚ) * (val u n : ℚ) + P'.eval (pts n) := by
        simp [P', hevalB]
      rw [hP, hc' n, show u + (t + 1) = (u + 1) + t by omega,
        sum_eq_sum_Ico_succ_bot (by omega : u < (u + 1) + t)]
      simp only [ite_true]
      congr 1
      refine sum_congr rfl fun m hm => ?_
      rw [if_neg (by have := (mem_Ico.mp hm).1; omega)]
  by_cases hsd : s ≤ d + 1
  · obtain ⟨c, hc⟩ := hexp (d + 1 - s) s Q (by omega) hrootQ hintQ
    refine ⟨c, ?_⟩
    have hsum : HasSum (fun n : ℕ => ∑ m ∈ Ico s (d + 1),
        (c m : ℝ) * ((val m n : ℝ) / 2 ^ (n + 1)))
        (∑ m ∈ Ico s (d + 1), (c m : ℝ) * (sumVal m : ℝ)) :=
      hasSum_sum fun m _ => (hsumB m).mul_left (c m : ℝ)
    rw [show (∑ m ∈ Ico s (d + 1), (c m : ℝ) * (sumVal m : ℝ)) =
        ((∑ m ∈ Ico s (d + 1), c m * sumVal m : ℤ) : ℝ) by push_cast; rfl] at hsum
    refine hsum.congr_fun fun n => ?_
    have hq : ((Q.eval (pts n) : ℚ) : ℝ) =
        ∑ m ∈ Ico s (d + 1), (c m : ℝ) * (val m n : ℝ) := by
      have := congr_arg (Rat.cast (K := ℝ)) (hc n)
      rw [show s + (d + 1 - s) = d + 1 by omega] at this
      simpa using this
    rw [hq, sum_div]
    refine sum_congr rfl fun m _ => by ring
  · have hQ0 : Q = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range s).image pts)
      · intro x hx
        rcases mem_image.mp hx with ⟨i, hi, rfl⟩
        exact hrootQ i (mem_range.mp hi)
      · rw [card_image_of_injective _ hpts, card_range]; omega
    exact ⟨fun _ => 0, by simp [hQ0, Ico_eq_empty_of_le (by omega : d + 1 ≤ s)]⟩

private noncomputable def binomPoly (m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((m.factorial : ℚ)⁻¹) * ∏ j ∈ range m, (Polynomial.X - Polynomial.C (j : ℚ))

private lemma natDegree_binomPoly_le (m : ℕ) : (binomPoly m).natDegree ≤ m :=
  (Polynomial.natDegree_C_mul_le _ _).trans <|
    (Polynomial.natDegree_prod_le _ _).trans (by
      simp only [Polynomial.natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl])

private lemma eval_binomPoly (m n : ℕ) : (binomPoly m).eval (n : ℚ) = (n.choose m : ℚ) := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases h : n < m
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero,
      prod_eq_zero (mem_range.mpr h) (sub_self _), mul_zero]
  · have hle : m ≤ n := not_lt.mp h
    have hprod : ∏ j ∈ range m, ((n : ℚ) - (j : ℚ)) = (n.descFactorial m : ℚ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine prod_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (le_trans (le_of_lt (mem_range.mp hj)) hle)]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      inv_mul_cancel_left₀ (by positivity : (m.factorial : ℚ) ≠ 0)]

private lemma exists_int_hasSum_choose_mul (j r : ℕ) :
    ∃ z : ℤ, HasSum (fun n : ℕ => (((n + 1).choose r * (n ^ 2).choose j : ℕ) : ℝ) / 2 ^ (n + 1)) (z : ℝ) := by
  let P : Polynomial ℚ :=
    (binomPoly r).comp (Polynomial.X + 1) * (binomPoly j).comp (Polynomial.X ^ 2)
  have hP : ∀ n : ℕ, P.eval (n : ℚ) = (((n + 1).choose r * (n ^ 2).choose j : ℕ) : ℚ) := by
    intro n
    simp only [P, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
      show ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) by push_cast; rfl,
      show ((n : ℚ) ^ 2) = ((n ^ 2 : ℕ) : ℚ) by push_cast; rfl,
      eval_binomPoly, Nat.cast_mul]
  obtain ⟨c, hc⟩ := triangular_hasSum Nat.cast Nat.cast_injective binomPoly
    (fun m n => (n.choose m : ℤ)) (fun _ => 1) natDegree_binomPoly_le
    (fun m n => by simpa using eval_binomPoly m n)
    (fun m i hi => by simp [Nat.choose_eq_zero_of_lt hi])
    (fun m => by simp)
    (fun m => by simpa using hasSum_choose_div_pow2 m)
    0 P.natDegree P le_rfl (fun _ hi => by omega)
    (fun n => ⟨((n + 1).choose r * (n ^ 2).choose j : ℕ), by simpa using hP n⟩)
  exact ⟨_, hc.congr_fun fun n => by rw [hP n]; push_cast; rfl⟩

private noncomputable def evenPoly (m : ℕ) : Polynomial ℚ :=
  if m = 0 then 1 else
    Polynomial.C (2 / ((2 * m).factorial : ℚ)) * Polynomial.X *
      ∏ j ∈ Ico 1 m, (Polynomial.X - Polynomial.C ((j ^ 2 : ℕ) : ℚ))

private lemma natDegree_evenPoly_le (m : ℕ) : (evenPoly m).natDegree ≤ m := by
  unfold evenPoly
  split_ifs with hm
  · simp [hm]
  · have h1 : (Polynomial.C (2 / ((2 * m).factorial : ℚ)) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h2 : (∏ j ∈ Ico 1 m, (Polynomial.X - Polynomial.C ((j ^ 2 : ℕ) : ℚ))).natDegree ≤ m - 1 :=
      (Polynomial.natDegree_prod_le _ _).trans (by
        simp only [Polynomial.natDegree_X_sub_C, sum_const, Nat.card_Ico, smul_eq_mul, mul_one, le_refl])
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma descFactorial_odd_eq (n : ℕ) : ∀ m : ℕ, 1 ≤ m → m ≤ n →
    ((n + m - 1).descFactorial (2 * m - 1) : ℚ) =
      (n : ℚ) * ∏ j ∈ Ico 1 m, ((n : ℚ) ^ 2 - (j : ℚ) ^ 2)
  | 0, hm, _ => by omega
  | 1, _, _ => by simp
  | m + 2, _, hmn => by
    have ih := descFactorial_odd_eq n (m + 1) (by omega) (by omega)
    have hstep : (n + (m + 2) - 1).descFactorial (2 * (m + 2) - 1) =
        (n + m + 1) * (n - (m + 1)) * (n + (m + 1) - 1).descFactorial (2 * (m + 1) - 1) := by
      have h1 : n + (m + 2) - 1 = (n + m) + 1 := by omega
      have h2 : 2 * (m + 2) - 1 = (2 * m + 2) + 1 := by omega
      rw [h1, h2, Nat.succ_descFactorial_succ, Nat.descFactorial_succ,
        show n + m - (2 * m + 1) = n - (m + 1) by omega,
        show n + (m + 1) - 1 = n + m by omega,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      ring
    rw [hstep, Nat.cast_mul, Nat.cast_mul, ih,
      show Ico 1 (m + 2) = insert (m + 1) (Ico 1 (m + 1)) by ext; simp; omega,
      prod_insert (by simp), Nat.cast_sub (by omega : m + 1 ≤ n)]
    push_cast; ring

private def evenVal (m n : ℕ) : ℤ :=
  if m = 0 then 1 else ((n + m).choose (2 * m) + (n + m - 1).choose (2 * m) : ℕ)

private lemma eval_evenPoly (m n : ℕ) :
    (evenPoly m).eval ((n ^ 2 : ℕ) : ℚ) = (evenVal m n : ℚ) := by
  unfold evenPoly evenVal
  split_ifs with hm
  · simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases h : n < m
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), add_zero,
        Nat.cast_zero, Int.cast_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [prod_eq_zero (mem_Ico.mpr ⟨hn, h⟩) (sub_self _), mul_zero]
    · have hle : m ≤ n := not_lt.mp h
      have hfac_ne : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hfac_ne
      have hsum : ((2 * m).factorial : ℚ) *
          ((((n + m).choose (2 * m) + (n + m - 1).choose (2 * m) : ℕ) : ℤ) : ℚ) =
          ((n + m).descFactorial (2 * m) + (n + m - 1).descFactorial (2 * m) : ℚ) := by
        rw [Int.cast_natCast, Nat.cast_add, mul_add, ← Nat.cast_mul, ← Nat.cast_mul,
          ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hdesc : ((n + m).descFactorial (2 * m) + (n + m - 1).descFactorial (2 * m) : ℚ) =
          2 * (n : ℚ) * ((n + m - 1).descFactorial (2 * m - 1) : ℚ) := by
        have h1 : (n + m).descFactorial (2 * m) =
            (n + m) * (n + m - 1).descFactorial (2 * m - 1) := by
          conv_lhs => rw [show n + m = (n + m - 1) + 1 by omega, show 2 * m = (2 * m - 1) + 1 by omega]
          rw [Nat.succ_descFactorial_succ, show n + m - 1 + 1 = n + m by omega]
        have h2 : (n + m - 1).descFactorial (2 * m) =
            (n - m) * (n + m - 1).descFactorial (2 * m - 1) := by
          conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
          rw [Nat.descFactorial_succ, show n + m - 1 - (2 * m - 1) = n - m by omega, mul_comm]
        rw [h1, h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle]
        push_cast; ring
      rw [hsum, hdesc, descFactorial_odd_eq n m hm1 hle]
      have hprod : ∏ j ∈ Ico 1 m, (((n ^ 2 : ℕ) : ℚ) - ((j ^ 2 : ℕ) : ℚ)) =
          ∏ j ∈ Ico 1 m, ((n : ℚ) ^ 2 - (j : ℚ) ^ 2) :=
        prod_congr rfl fun j _ => by push_cast; rfl
      rw [hprod]
      field_simp [hfac_ne]
      push_cast; ring

private lemma exists_three_dvd_hasSum_chooseSq {k : ℕ} (hk : 1 ≤ k) :
    ∃ z : ℤ, HasSum (fun n : ℕ => (((n ^ 2).choose k : ℕ) : ℝ) / 2 ^ (n + 1)) ((3 * z : ℤ) : ℝ) := by
  let sumV : ℕ → ℤ := fun m => if m = 0 then 1 else 3 * (2 : ℤ) ^ (m - 1)
  have hsumV : ∀ m, HasSum (fun n : ℕ => (evenVal m n : ℝ) / 2 ^ (n + 1)) (sumV m : ℝ) := by
    intro m
    unfold evenVal sumV
    split_ifs with hm
    · simpa using hasSum_choose_div_pow2 0
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have h1 := hasSum_choose_add_div_pow2 (a := m) (d := 2 * m) (by omega)
      have h2 := hasSum_choose_add_div_pow2 (a := m - 1) (d := 2 * m) (by omega)
      have hval : (2 : ℝ) ^ m + (2 : ℝ) ^ (m - 1) = ((3 * (2 : ℤ) ^ (m - 1) : ℤ) : ℝ) := by
        rw [show (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ, mul_comm]]
        push_cast; ring
      rw [← hval]
      refine (h1.add h2).congr_fun fun n => ?_
      rw [show n + m - 1 = n + (m - 1) by omega, Int.cast_natCast, Nat.cast_add, add_div]
  obtain ⟨c, hc⟩ := triangular_hasSum (fun i : ℕ => ((i ^ 2 : ℕ) : ℚ))
    (fun a b h => by
      dsimp only at h
      have hsq : a ^ 2 = b ^ 2 := by exact_mod_cast h
      nlinarith)
    evenPoly evenVal sumV natDegree_evenPoly_le eval_evenPoly
    (fun m i hi => by
      unfold evenVal; rw [if_neg (by omega)]
      simp [Nat.choose_eq_zero_of_lt (by omega : i + m < 2 * m),
        Nat.choose_eq_zero_of_lt (by omega : i + m - 1 < 2 * m)])
    (fun m => by
      unfold evenVal; split_ifs with hm
      · rfl
      · simp [show m + m = 2 * m by omega, Nat.choose_eq_zero_of_lt (by omega : 2 * m - 1 < 2 * m)])
    hsumV 1 k (binomPoly k) (natDegree_binomPoly_le k)
    (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0, show (0 ^ 2 : ℕ) = 0 by norm_num, eval_binomPoly, Nat.choose_eq_zero_of_lt hk,
        Nat.cast_zero])
    (fun n => ⟨((n ^ 2).choose k : ℕ), by rw [eval_binomPoly]; simp⟩)
  refine ⟨∑ m ∈ Ico 1 (k + 1), c m * (2 : ℤ) ^ (m - 1), ?_⟩
  have hsumEq : ∑ m ∈ Ico 1 (k + 1), c m * sumV m =
      3 * ∑ m ∈ Ico 1 (k + 1), c m * (2 : ℤ) ^ (m - 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (mem_Ico.mp hm).1; omega
    simp only [sumV, if_neg hm0]; ring
  rw [hsumEq] at hc
  refine hc.congr_fun fun n => ?_
  rw [eval_binomPoly]; push_cast; rfl

private abbrev Z2 := Localization.Away (2 : ℤ)

private noncomputable def toRat : Z2 →+* ℚ :=
  IsLocalization.Away.lift (x := (2 : ℤ)) (g := Int.castRingHom ℚ)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private noncomputable def toZMod3 : Z2 →+* ZMod 3 :=
  IsLocalization.Away.lift (x := (2 : ℤ)) (g := Int.castRingHom (ZMod 3))
    (isUnit_iff_ne_zero.mpr (by decide))

private lemma toRat_injective : Function.Injective toRat := by
  rw [injective_iff_map_eq_zero]
  intro x
  refine Localization.induction_on x (fun ⟨a, b⟩ h => ?_)
  have hmul : toRat (algebraMap ℤ Z2 b) * toRat (Localization.mk a b) = toRat (algebraMap ℤ Z2 a) := by
    rw [← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec']
  rw [h, mul_zero] at hmul
  have ha0 : (a : ℚ) = 0 := by simpa [toRat, IsLocalization.Away.lift_eq] using hmul.symm
  have ha : a = 0 := by exact_mod_cast ha0
  rw [ha, Localization.mk_zero]

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {F : PowerSeries R} {d : ℕ}
    (hF : ∀ i < d, coeff i F = 0) : ∀ r m : ℕ, m < r * d → coeff m (F ^ r) = 0
  | 0, _, hm => by omega
  | r + 1, m, hm => by
    rw [pow_succ, coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = m := mem_antidiagonal.mp hx
    by_cases h2 : x.2 < d
    · rw [hF x.2 h2, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt hF r x.1 (by nlinarith), zero_mul]

private theorem main_proved : type_of% @OMA.S_oeis_a320949.main := by
  intro a ha0 B hB hsum
  let u2 : Z2ˣ := (IsLocalization.Away.algebraMap_isUnit (S := Z2) (2 : ℤ)).unit
  have hu2 : (u2 : Z2) = 2 := by
    change algebraMap ℤ Z2 2 = 2
    exact map_ofNat (algebraMap ℤ Z2) 2
  let half : Z2 := (u2⁻¹ : Z2ˣ)
  have h2half : (2 : Z2) * half = 1 := by rw [← hu2]; exact Units.mul_inv u2
  have htoRat_half : toRat half = 1 / 2 := by
    have h := congr_arg toRat h2half
    simp only [map_mul, map_ofNat, map_one] at h
    linarith
  have htoZMod3_half : toZMod3 half = 2 := by
    have h := congr_arg toZMod3 h2half
    simp only [map_mul, map_ofNat, map_one] at h
    have h4 : (2 : ZMod 3) * 2 = 1 := by decide
    linear_combination 2 * h - toZMod3 half * h4
  let A_Z2 : PowerSeries Z2 := PowerSeries.mk (fun k => (a k : Z2))
  have hunit : IsUnit (1 + A_Z2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : constantCoeff (1 + A_Z2) = (u2 : Z2) := by
      simp [A_Z2, ha0, hu2]; norm_num
    rw [hcc]; exact u2.isUnit
  let B_Z2 : PowerSeries Z2 := (hunit.unit⁻¹ : (PowerSeries Z2)ˣ)
  have hBZ2 : B_Z2 * (1 + A_Z2) = 1 := hunit.val_inv_mul
  have hBmap : B_Z2.map toRat = B := by
    have hAmap : (1 + A_Z2).map toRat = 1 + PowerSeries.mk (fun k => (a k : ℚ)) := by
      ext k; simp [A_Z2]
    have hm1 : (B_Z2.map toRat) * (1 + PowerSeries.mk (fun k => (a k : ℚ))) = 1 := by
      rw [← hAmap, ← map_mul, hBZ2, map_one]
    calc B_Z2.map toRat = (B_Z2.map toRat) * ((1 + PowerSeries.mk (fun k => (a k : ℚ))) * B) := by
            rw [mul_comm _ B, hB, mul_one]
      _ = ((B_Z2.map toRat) * (1 + PowerSeries.mk (fun k => (a k : ℚ)))) * B := by ring
      _ = B := by rw [hm1, one_mul]
  let C_Z2 : PowerSeries Z2 := B_Z2 - C half
  have hB0 : coeff 0 B_Z2 = half := by
    have h0 := congr_arg constantCoeff hBZ2
    have hcc : constantCoeff (1 + A_Z2) = 2 := by
      simp [A_Z2, ha0]; norm_num
    rw [map_mul, hcc, map_one] at h0
    have h1 : constantCoeff B_Z2 * 2 * half = half := by rw [h0, one_mul]
    rw [mul_assoc, h2half, mul_one] at h1
    rwa [coeff_zero_eq_constantCoeff]
  have hC0 : coeff 0 C_Z2 = 0 := by
    simp [C_Z2, -coeff_zero_eq_constantCoeff, hB0]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let Cbar : PowerSeries (ZMod 3) := C_Z2.map toZMod3
    let Bbar : PowerSeries (ZMod 3) := B_Z2.map toZMod3
    let Pbar : PowerSeries (ZMod 3) := 1 + A_Z2.map toZMod3
    have hBbar : Bbar * Pbar = 1 := by
      rw [← map_one (PowerSeries.map toZMod3), ← hBZ2, map_mul, map_add, map_one]
    have hBbar0 : coeff 0 Bbar = 2 := by
      simp [Bbar, coeff_map, hB0, htoZMod3_half]
    have hPbar : ∀ j ≤ k, coeff j Pbar = if j = 0 then 2 else if j = k then (a k : ZMod 3) else 0 := by
      intro j hjk
      simp only [Pbar, map_add, coeff_one, coeff_map, coeff_mk, A_Z2]
      by_cases hj0 : j = 0
      · subst hj0; simp [ha0]; norm_num
      · rw [if_neg hj0, if_neg hj0, zero_add]
        by_cases hjk' : j = k
        · subst hjk'; simp
        · rw [if_neg hjk']
          have hdvd : (3 : ℤ) ∣ a j := ih j (by omega) (by omega)
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (a j) 3).mpr hdvd
    have hBbar_le : ∀ j ≤ k, 0 < j → coeff j Bbar = if j = k then -(a k : ZMod 3) else 0 := by
      intro j hjk hj
      have hmj := congr_arg (coeff j) hBbar
      rw [coeff_mul, coeff_one, if_neg hj.ne'] at hmj
      have hsumj : ∑ x ∈ antidiagonal j, coeff x.1 Bbar * coeff x.2 Pbar =
          coeff j Bbar * 2 + if j = k then 2 * (a k : ZMod 3) else 0 := by
        rw [Nat.sum_antidiagonal_eq_sum_range_succ (f := fun x y => coeff x Bbar * coeff y Pbar),
          sum_range_succ, Nat.sub_self]
        have h0 : coeff j Bbar * coeff 0 Pbar = coeff j Bbar * 2 := by
          rw [hPbar 0 (by omega)]; simp
        rw [h0, add_comm]
        congr 1
        have hrest : ∀ i ∈ range j,
            coeff i Bbar * coeff (j - i) Pbar =
              if j = k ∧ i = 0 then 2 * (a k : ZMod 3) else 0 := by
          intro i hi
          have hij : i < j := mem_range.mp hi
          rw [hPbar (j - i) (by omega), if_neg (by omega)]
          split_ifs with h1 h2 h2
          · have hi0 : i = 0 := h2.2
            subst hi0; rw [hBbar0]
          · exfalso; exact h2 ⟨by omega, by omega⟩
          · exfalso; exact h1 (by omega)
          · rw [mul_zero]
        rw [sum_congr rfl hrest]
        by_cases hjk' : j = k
        · subst hjk'
          simp [mem_range, hj]
        · simp [hjk']
      rw [hsumj] at hmj
      have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      split_ifs with hjk'
      · rw [if_pos hjk'] at hmj
        linear_combination 2 * hmj - (coeff j Bbar + (a k : ZMod 3)) * h22
      · rw [if_neg hjk', add_zero] at hmj
        linear_combination 2 * hmj - coeff j Bbar * h22
    have hCbar_lt : ∀ j < k, coeff j Cbar = 0 := by
      intro j hjk
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [Cbar, hC0]
      · have hCj : coeff j Cbar = coeff j Bbar := by
          simp [Cbar, Bbar, C_Z2, coeff_C, if_neg hj.ne']
        rw [hCj, hBbar_le j (by omega) hj, if_neg (by omega)]
    have hCbar_k : coeff k Cbar = -(a k : ZMod 3) := by
      have hCk : coeff k Cbar = coeff k Bbar := by
        simp [Cbar, Bbar, C_Z2, coeff_C, if_neg hk.ne']
      rw [hCk, hBbar_le k le_rfl hk, if_pos rfl]
    choose S hS using exists_int_hasSum_choose_mul
    obtain ⟨z0, hz0⟩ := exists_three_dvd_hasSum_chooseSq hk
    have hS0k : S k 0 = 3 * z0 :=
      Int.cast_injective (α := ℝ) ((hS k 0).unique (by simpa using hz0))
    have hS01 : S 0 1 = 2 :=
      Int.cast_injective (α := ℝ)
        ((hS 0 1).unique (by simpa using hasSum_choose_add_div_pow2 (a := 1) (d := 1) le_rfl))
    have hterm_eq : ∀ n : ℕ,
        ((coeff k ((1 + X) ^ (n ^ 2) * B ^ (n + 1)) : ℚ) : ℝ) =
          ∑ r ∈ range (k + 1), ∑ j ∈ range (k + 1),
            ((toRat (coeff (k - j) (C_Z2 ^ r) * (2 : Z2) ^ r) : ℚ) : ℝ) *
              ((((n + 1).choose r * (n ^ 2).choose j : ℕ) : ℝ) / 2 ^ (n + 1)) := by
      intro n
      have hBsplit : B = C (1 / 2 : ℚ) + C_Z2.map toRat := by
        rw [← hBmap, ← htoRat_half]
        simp [C_Z2]
      have hC0Q : coeff 0 (C_Z2.map toRat) = 0 := by simp [hC0]
      have hpowB : B ^ (n + 1) =
          ∑ r ∈ range (n + 2), C (((n + 1).choose r : ℚ) * (1 / 2 : ℚ) ^ (n + 1 - r)) *
            (C_Z2.map toRat) ^ r := by
        rw [hBsplit, add_comm, add_pow]
        refine sum_congr rfl fun r _ => ?_
        simp only [map_mul, map_pow, map_natCast]; ring
      have hpow1X : (1 + X : PowerSeries ℚ) ^ (n ^ 2) =
          ∑ j ∈ range (n ^ 2 + 1), C (((n ^ 2).choose j : ℚ)) * X ^ j := by
        rw [add_comm, add_pow]
        refine sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one, ← map_natCast C]; ring
      have hq : coeff k ((1 + X) ^ (n ^ 2) * B ^ (n + 1)) =
          ∑ r ∈ range (k + 1), ∑ j ∈ range (k + 1),
            toRat (coeff (k - j) (C_Z2 ^ r) * (2 : Z2) ^ r) *
              ((((n + 1).choose r * (n ^ 2).choose j : ℕ) : ℚ) / 2 ^ (n + 1)) := by
        rw [hpow1X, hpowB, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
          (f := fun j l => coeff j (∑ i ∈ range (n ^ 2 + 1), C (((n ^ 2).choose i : ℚ)) * X ^ i) *
            coeff l (∑ r ∈ range (n + 2), C (((n + 1).choose r : ℚ) * (1 / 2 : ℚ) ^ (n + 1 - r)) *
              (C_Z2.map toRat) ^ r))]
        have hj : ∀ j ∈ range (k + 1),
            coeff j (∑ i ∈ range (n ^ 2 + 1), C (((n ^ 2).choose i : ℚ)) * X ^ i) =
              ((n ^ 2).choose j : ℚ) := by
          intro j _
          rw [map_sum]
          simp only [coeff_C_mul_X_pow]
          rw [sum_ite_eq]
          split_ifs with h
          · rfl
          · rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at h; omega), Nat.cast_zero]
        have hr : ∀ j ∈ range (k + 1),
            coeff (k - j) (∑ r ∈ range (n + 2),
                C (((n + 1).choose r : ℚ) * (1 / 2 : ℚ) ^ (n + 1 - r)) * (C_Z2.map toRat) ^ r) =
              ∑ r ∈ range (k + 1),
                toRat (coeff (k - j) (C_Z2 ^ r) * (2 : Z2) ^ r) *
                  (((n + 1).choose r : ℚ) / 2 ^ (n + 1)) := by
          intro j _
          rw [map_sum]
          simp only [coeff_C_mul]
          have h1 : ∑ r ∈ range (n + 2),
              ((n + 1).choose r : ℚ) * (1 / 2 : ℚ) ^ (n + 1 - r) *
                coeff (k - j) ((C_Z2.map toRat) ^ r) =
              ∑ r ∈ range (max (n + 2) (k + 1)),
                ((n + 1).choose r : ℚ) * (1 / 2 : ℚ) ^ (n + 1 - r) *
                  coeff (k - j) ((C_Z2.map toRat) ^ r) := by
            refine sum_subset (range_mono (le_max_left _ _)) fun r _ hr' => ?_
            rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hr'; omega), Nat.cast_zero,
              zero_mul, zero_mul]
          have h2 : ∑ r ∈ range (k + 1),
              ((n + 1).choose r : ℚ) * (1 / 2 : ℚ) ^ (n + 1 - r) *
                coeff (k - j) ((C_Z2.map toRat) ^ r) =
              ∑ r ∈ range (max (n + 2) (k + 1)),
                ((n + 1).choose r : ℚ) * (1 / 2 : ℚ) ^ (n + 1 - r) *
                  coeff (k - j) ((C_Z2.map toRat) ^ r) := by
            refine sum_subset (range_mono (le_max_right _ _)) fun r _ hr' => ?_
            have hlt : k - j < r * 1 := by rw [mem_range] at hr'; omega
            rw [coeff_pow_eq_zero_of_lt (d := 1) (fun i hi => by
              have hi0 : i = 0 := by omega
              rw [hi0]; exact hC0Q) r (k - j) hlt, mul_zero]
          rw [h1, ← h2]
          refine sum_congr rfl fun r _ => ?_
          by_cases hrn : r ≤ n + 1
          · rw [← map_pow (PowerSeries.map toRat), coeff_map, map_mul, map_pow toRat, map_ofNat]
            have h2pow : (2 : ℚ) ^ r * (1 / 2 : ℚ) ^ (n + 1) = (1 / 2 : ℚ) ^ (n + 1 - r) := by
              rw [show n + 1 = r + (n + 1 - r) by omega, pow_add, ← mul_assoc, ← mul_pow]
              norm_num
            rw [← h2pow, one_div, inv_pow, div_eq_mul_inv]; ring
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul,
              zero_div, mul_zero]
        rw [sum_congr rfl fun j hj' => by rw [hj j hj', hr j hj', mul_sum]]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [hq]
      push_cast; rfl
    have hsum_eq : HasSum (fun n : ℕ =>
        ((coeff k ((1 + X) ^ (n ^ 2) * B ^ (n + 1)) : ℚ) : ℝ))
        (∑ r ∈ range (k + 1), ∑ j ∈ range (k + 1),
          ((toRat (coeff (k - j) (C_Z2 ^ r) * (2 : Z2) ^ r) : ℚ) : ℝ) * (S j r : ℝ)) := by
      have hs := hasSum_sum fun r (_ : r ∈ range (k + 1)) =>
        hasSum_sum fun j (_ : j ∈ range (k + 1)) =>
          (hS j r).mul_left ((toRat (coeff (k - j) (C_Z2 ^ r) * (2 : Z2) ^ r) : ℚ) : ℝ)
      exact hs.congr_fun fun n => hterm_eq n
    have hR0 : ∑ r ∈ range (k + 1), ∑ j ∈ range (k + 1),
        ((toRat (coeff (k - j) (C_Z2 ^ r) * (2 : Z2) ^ r) : ℚ) : ℝ) * (S j r : ℝ) = 0 := by
      have hk0 := hsum k
      rw [if_neg hk.ne'] at hk0
      exact hsum_eq.unique hk0
    have hQ0 : ∑ r ∈ range (k + 1), ∑ j ∈ range (k + 1),
        toRat (coeff (k - j) (C_Z2 ^ r) * (2 : Z2) ^ r * (S j r : Z2)) = 0 := by
      apply Rat.cast_injective (α := ℝ)
      simpa using hR0
    have hZ2_0 : ∑ r ∈ range (k + 1), ∑ j ∈ range (k + 1),
        coeff (k - j) (C_Z2 ^ r) * (2 : Z2) ^ r * (S j r : Z2) = 0 := by
      apply toRat_injective
      simpa [map_sum] using hQ0
    have hZ3_0 : ∑ r ∈ range (k + 1), ∑ j ∈ range (k + 1),
        coeff (k - j) (Cbar ^ r) * (2 : ZMod 3) ^ r * (S j r : ZMod 3) = 0 := by
      have h := congr_arg toZMod3 hZ2_0
      simp only [map_sum, map_mul, map_pow, map_ofNat, map_intCast, map_zero] at h
      refine Eq.trans ?_ h
      refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
      rw [show Cbar ^ r = (C_Z2 ^ r).map toZMod3 by rw [map_pow], coeff_map]
    have hterm3 : ∀ r ∈ range (k + 1), ∀ j ∈ range (k + 1),
        coeff (k - j) (Cbar ^ r) * (2 : ZMod 3) ^ r * (S j r : ZMod 3) =
          if r = 1 ∧ j = 0 then -(a k : ZMod 3) else 0 := by
      intro r hr j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rcases r with _ | _ | r
      · rw [if_neg (by omega), pow_zero, pow_zero, mul_one]
        by_cases hjk' : j = k
        · subst hjk'
          rw [hS0k, Int.cast_mul, Int.cast_ofNat]
          have h3 : (3 : ZMod 3) = 0 := rfl
          rw [h3, zero_mul, mul_zero]
        · rw [coeff_one, if_neg (by omega), zero_mul]
      · by_cases hj0 : j = 0
        · subst hj0
          rw [if_pos ⟨rfl, rfl⟩, Nat.sub_zero, pow_one, pow_one, hCbar_k, hS01]
          have h4 : (2 : ZMod 3) * (2 : ℤ) = 1 := by decide
          linear_combination -(a k : ZMod 3) * h4
        · rw [if_neg (by omega), pow_one, hCbar_lt (k - j) (by omega), zero_mul, zero_mul]
      · rw [if_neg (by omega)]
        have hlt : k - j < (r + 2) * k := by
          have h2k : 2 * k ≤ (r + 2) * k := Nat.mul_le_mul_right k (by omega)
          omega
        rw [coeff_pow_eq_zero_of_lt hCbar_lt (r + 2) (k - j) hlt, zero_mul, zero_mul]
    have hsum3 : ∑ r ∈ range (k + 1), ∑ j ∈ range (k + 1),
        coeff (k - j) (Cbar ^ r) * (2 : ZMod 3) ^ r * (S j r : ZMod 3) = -(a k : ZMod 3) := by
      rw [sum_congr rfl fun r hr => sum_congr rfl fun j hj => hterm3 r hr j hj]
      have h1 : ∀ r ∈ range (k + 1),
          (∑ j ∈ range (k + 1), if r = 1 ∧ j = 0 then -(a k : ZMod 3) else 0) =
            if r = 1 then -(a k : ZMod 3) else 0 := by
        intro r _
        by_cases hr1 : r = 1
        · subst hr1; simp [mem_range]
        · simp [hr1]
      rw [sum_congr rfl h1, sum_ite_eq', if_pos (mem_range.mpr (by omega))]
    rw [hsum3] at hZ3_0
    have ha3 : (a k : ZMod 3) = 0 := neg_eq_zero.mp hZ3_0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a k) 3).mp ha3

end OMA.P_oeis_a320949

theorem OMA.solution : type_of% @OMA.S_oeis_a320949.main :=
  OMA.P_oeis_a320949.main_proved
