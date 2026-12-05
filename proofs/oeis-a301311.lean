import OMAStatements.S_oeis_a301311
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

namespace OMA.P_oeis_a301311

open Finset

private lemma sum_range_choose (n d : ℕ) :
    ∑ k ∈ range (n + 1), k.choose d = (n + 1).choose (d + 1) := by
  induction n with
  | zero => cases d <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih => rw [sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ]

private lemma hasSum_choose_23 (d : ℕ) :
    HasSum (fun n : ℕ => (2 : ℝ) ^ n * (n.choose d : ℝ) / (3 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ d) := by
  have h0 : HasSum (fun n : ℕ => (2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1)) 1 := by
    have h := (hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 3)
    rw [show (1 / 3 : ℝ) * (1 - 2 / 3)⁻¹ = 1 by norm_num] at h
    exact h.congr_fun fun n => by rw [div_pow, pow_succ]; ring
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    have hs1 : Summable (fun n : ℕ => ‖(2 : ℝ) ^ n * (n.choose d : ℝ) / (3 : ℝ) ^ (n + 1)‖) :=
      ih.summable.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
    have hs2 : Summable (fun n : ℕ => ‖(2 : ℝ) ^ n / (3 : ℝ) ^ (n + 1)‖) :=
      h0.summable.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
    have hp := (hasSum_sum_range_mul_of_summable_norm hs1 hs2).mul_left 2
    rw [ih.tsum_eq, h0.tsum_eq, mul_one, ← pow_succ'] at hp
    have hsh : HasSum (fun n : ℕ => (2 : ℝ) ^ (n + 1) * ((n + 1).choose (d + 1) : ℝ) / (3 : ℝ) ^ (n + 2))
        ((2 : ℝ) ^ (d + 1)) := by
      refine hp.congr_fun fun n => ?_
      have ht : ∀ k ∈ range (n + 1),
          ((2 : ℝ) ^ k * (k.choose d : ℝ) / (3 : ℝ) ^ (k + 1)) *
            ((2 : ℝ) ^ (n - k) / (3 : ℝ) ^ (n - k + 1)) =
            (2 : ℝ) ^ n * (k.choose d : ℝ) / (3 : ℝ) ^ (n + 2) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [div_mul_div_comm,
          show (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (n - k + 1) = (3 : ℝ) ^ (n + 2) by
            rw [← pow_add]; congr 1; omega]
        congr 1
        rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hkn]
      rw [sum_congr rfl ht, ← sum_div, ← mul_sum, ← Nat.cast_sum, sum_range_choose, pow_succ]
      ring
    simpa using (hasSum_nat_add_iff' 1
      (f := fun n : ℕ => (2 : ℝ) ^ n * (n.choose (d + 1) : ℝ) / (3 : ℝ) ^ (n + 1))).mp
      (by simpa using hsh)

private lemma hasSum_choose_add_23 {a d : ℕ} (had : a ≤ d) :
    HasSum (fun n : ℕ => (2 : ℝ) ^ n * ((n + a).choose d : ℝ) / (3 : ℝ) ^ (n + 1))
      ((3 : ℝ) ^ a * (2 : ℝ) ^ (d - a)) := by
  have h1 := (hasSum_nat_add_iff' a
    (f := fun n : ℕ => (2 : ℝ) ^ n * (n.choose d : ℝ) / (3 : ℝ) ^ (n + 1))).mpr
    (hasSum_choose_23 d)
  have hzero : ∑ i ∈ range a, (2 : ℝ) ^ i * (i.choose d : ℝ) / (3 : ℝ) ^ (i + 1) = 0 :=
    sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le (mem_range.mp hi) had), Nat.cast_zero,
        mul_zero, zero_div]
  rw [hzero, sub_zero] at h1
  have h2 := h1.mul_left ((3 / 2 : ℝ) ^ a)
  rw [div_pow, show (2 : ℝ) ^ d = (2 : ℝ) ^ a * (2 : ℝ) ^ (d - a) by
    rw [← pow_add, Nat.add_sub_of_le had], ← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ a ≠ 0)] at h2
  refine h2.congr_fun fun n => ?_
  rw [show (3 : ℝ) ^ (n + a + 1) = (3 : ℝ) ^ a * (3 : ℝ) ^ (n + 1) by
    rw [← pow_add]; congr 1; omega,
    show (2 : ℝ) ^ (n + a) = (2 : ℝ) ^ a * (2 : ℝ) ^ n by rw [← pow_add, add_comm]]
  field_simp [show (2 : ℝ) ^ a ≠ 0 by positivity, show (3 : ℝ) ^ a ≠ 0 by positivity]

private noncomputable def evenPoly (j : ℕ) : Polynomial ℚ :=
  Polynomial.C (2 / ((2 * j).factorial : ℚ)) * Polynomial.X *
    ∏ i ∈ Ico 1 j, (Polynomial.X - Polynomial.C ((i : ℚ) ^ 2))

private lemma natDegree_evenPoly_le {j : ℕ} (hj : 1 ≤ j) : (evenPoly j).natDegree ≤ j := by
  have h1 : (Polynomial.C (2 / ((2 * j).factorial : ℚ)) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (∏ i ∈ Ico 1 j, (Polynomial.X - Polynomial.C ((i : ℚ) ^ 2))).natDegree ≤ j - 1 :=
    (Polynomial.natDegree_prod_le _ _).trans (by
      simp only [Polynomial.natDegree_X_sub_C, sum_const, Nat.card_Ico, smul_eq_mul, mul_one, le_refl])
  exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma descFactorial_odd_eq (n : ℕ) : ∀ j : ℕ, 1 ≤ j → j ≤ n →
    ((n + j - 1).descFactorial (2 * j - 1) : ℚ) =
      (n : ℚ) * ∏ i ∈ Ico 1 j, ((n : ℚ) ^ 2 - (i : ℚ) ^ 2)
  | 0, hj, _ => by omega
  | 1, _, _ => by simp
  | j + 2, _, hjn => by
    have ih := descFactorial_odd_eq n (j + 1) (by omega) (by omega)
    have hstep : (n + (j + 2) - 1).descFactorial (2 * (j + 2) - 1) =
        (n + j + 1) * (n - (j + 1)) * (n + (j + 1) - 1).descFactorial (2 * (j + 1) - 1) := by
      rw [show n + (j + 2) - 1 = (n + j) + 1 by omega,
        show 2 * (j + 2) - 1 = (2 * j + 2) + 1 by omega,
        Nat.succ_descFactorial_succ, Nat.descFactorial_succ,
        show n + j - (2 * j + 1) = n - (j + 1) by omega,
        show n + (j + 1) - 1 = n + j by omega,
        show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
      ring
    rw [hstep, Nat.cast_mul, Nat.cast_mul, ih,
      show Ico 1 (j + 2) = insert (j + 1) (Ico 1 (j + 1)) by ext; simp; omega,
      prod_insert (by simp), Nat.cast_sub (by omega : j + 1 ≤ n)]
    push_cast; ring

private lemma eval_evenPoly {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    (evenPoly j).eval ((n : ℚ) ^ 2) =
      (((n + j).choose (2 * j) + (n + j - 1).choose (2 * j) : ℕ) : ℚ) := by
  unfold evenPoly
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases h : n < j
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), add_zero,
      Nat.cast_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [prod_eq_zero (mem_Ico.mpr ⟨hn, h⟩) (sub_self _), mul_zero]
  · have hle : j ≤ n := not_lt.mp h
    have hfac_ne : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hfac_ne
    have hsum : ((2 * j).factorial : ℚ) *
        (((n + j).choose (2 * j) + (n + j - 1).choose (2 * j) : ℕ) : ℚ) =
        ((n + j).descFactorial (2 * j) + (n + j - 1).descFactorial (2 * j) : ℚ) := by
      rw [Nat.cast_add, mul_add, ← Nat.cast_mul, ← Nat.cast_mul,
        ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hdesc : ((n + j).descFactorial (2 * j) + (n + j - 1).descFactorial (2 * j) : ℚ) =
        2 * (n : ℚ) * ((n + j - 1).descFactorial (2 * j - 1) : ℚ) := by
      have h1 : (n + j).descFactorial (2 * j) =
          (n + j) * (n + j - 1).descFactorial (2 * j - 1) := by
        conv_lhs => rw [show n + j = (n + j - 1) + 1 by omega, show 2 * j = (2 * j - 1) + 1 by omega]
        rw [Nat.succ_descFactorial_succ, show n + j - 1 + 1 = n + j by omega]
      have h2 : (n + j - 1).descFactorial (2 * j) =
          (n - j) * (n + j - 1).descFactorial (2 * j - 1) := by
        conv_lhs => rw [show 2 * j = (2 * j - 1) + 1 by omega]
        rw [Nat.descFactorial_succ, show n + j - 1 - (2 * j - 1) = n - j by omega, mul_comm]
      rw [h1, h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle]
      push_cast; ring
    rw [hsum, hdesc, descFactorial_odd_eq n j hj hle]
    field_simp [hfac_ne]

private lemma even_poly_expand : ∀ t u : ℕ, 1 ≤ u → ∀ Q : Polynomial ℚ,
    Q.natDegree < u + t → (∀ i < u, Q.eval ((i : ℚ) ^ 2) = 0) →
    (∀ n : ℕ, ∃ z : ℤ, Q.eval ((n : ℚ) ^ 2) = (z : ℚ)) →
    ∃ c : ℕ → ℤ, ∀ n : ℕ, Q.eval ((n : ℚ) ^ 2) =
      ∑ j ∈ Ico u (u + t), (c j : ℚ) *
        (((n + j).choose (2 * j) + (n + j - 1).choose (2 * j) : ℕ) : ℚ)
  | 0, u, _, Q, hdeg, hroot, _ => by
    have hQ0 : Q = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
        ((range u).image (fun i : ℕ => (i : ℚ) ^ 2))
      · intro x hx
        rcases mem_image.mp hx with ⟨i, hi, rfl⟩
        exact hroot i (mem_range.mp hi)
      · rw [card_image_of_injective _ (fun a b h => by
          have : (a : ℚ) ^ 2 = (b : ℚ) ^ 2 := h
          have : a ^ 2 = b ^ 2 := by exact_mod_cast this
          nlinarith), card_range]
        omega
    exact ⟨fun _ => 0, fun n => by simp [hQ0]⟩
  | t + 1, u, hu, Q, hdeg, hroot, hint => by
    obtain ⟨cu, hcu⟩ := hint u
    let Q' : Polynomial ℚ := Q - Polynomial.C (cu : ℚ) * evenPoly u
    have hdeg' : Q'.natDegree < (u + 1) + t := by
      have h1 : (Polynomial.C (cu : ℚ) * evenPoly u).natDegree ≤ u :=
        (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_evenPoly_le hu)
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by omega) (by omega))
    have hroot' : ∀ i < u + 1, Q'.eval ((i : ℚ) ^ 2) = 0 := by
      intro i hi
      simp only [Q', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_evenPoly hu]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · rw [hroot i hlt, Nat.choose_eq_zero_of_lt (by omega),
          Nat.choose_eq_zero_of_lt (by omega), add_zero, Nat.cast_zero, mul_zero, sub_zero]
      · rw [hcu, show i + i = 2 * i by omega, Nat.choose_self,
          Nat.choose_eq_zero_of_lt (by omega : 2 * i - 1 < 2 * i), add_zero, Nat.cast_one,
          mul_one, sub_self]
    have hint' : ∀ n : ℕ, ∃ z : ℤ, Q'.eval ((n : ℚ) ^ 2) = (z : ℚ) := by
      intro n
      obtain ⟨z, hz⟩ := hint n
      refine ⟨z - cu * ((n + u).choose (2 * u) + (n + u - 1).choose (2 * u) : ℕ), ?_⟩
      simp only [Q', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_evenPoly hu, hz]
      push_cast; ring
    obtain ⟨c', hc'⟩ := even_poly_expand t (u + 1) (by omega) Q' hdeg' hroot' hint'
    refine ⟨fun j => if j = u then cu else c' j, fun n => ?_⟩
    have hQ : Q.eval ((n : ℚ) ^ 2) =
        (cu : ℚ) * (((n + u).choose (2 * u) + (n + u - 1).choose (2 * u) : ℕ) : ℚ) +
          Q'.eval ((n : ℚ) ^ 2) := by
      simp [Q', eval_evenPoly hu]
    rw [hQ, hc' n, show u + (t + 1) = (u + 1) + t by omega,
      sum_eq_sum_Ico_succ_bot (by omega : u < (u + 1) + t)]
    simp only [ite_true]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [if_neg (by have := (mem_Ico.mp hj).1; omega)]

private lemma prove_a301311 (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℕ, HasSum (fun n : ℕ => (2 : ℝ) ^ n * (Nat.choose (n ^ 2 + m - 1) m : ℝ) / (3 : ℝ) ^ (n + 1))
      ((10 * k : ℕ) : ℝ) := by
  let P : Polynomial ℚ := Polynomial.C ((m.factorial : ℚ)⁻¹) * ascPochhammer ℚ m
  have hP : ∀ n : ℕ, P.eval ((n : ℚ) ^ 2) = (((n ^ 2 + m - 1).choose m : ℕ) : ℚ) := by
    intro n
    rw [Nat.cast_choose_eq_ascPochhammer_div (K := ℚ), show n ^ 2 + m - 1 - (m - 1) = n ^ 2 by omega]
    simp [P, div_eq_inv_mul]
  have hdegP : P.natDegree ≤ m :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by rw [ascPochhammer_natDegree])
  obtain ⟨c, hc⟩ := even_poly_expand m 1 le_rfl P (lt_of_le_of_lt hdegP (by omega))
    (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0, hP 0, show 0 ^ 2 + m - 1 = m - 1 by omega,
        Nat.choose_eq_zero_of_lt (by omega : m - 1 < m), Nat.cast_zero])
    (fun n => ⟨((n ^ 2 + m - 1).choose m : ℕ), by simpa using hP n⟩)
  let z : ℤ := ∑ j ∈ Ico 1 (1 + m), c j * ((2 : ℤ) ^ (j - 1) * (3 : ℤ) ^ (j - 1))
  have hz : HasSum (fun n : ℕ => (2 : ℝ) ^ n * ((n ^ 2 + m - 1).choose m : ℝ) / (3 : ℝ) ^ (n + 1))
      ((10 * z : ℤ) : ℝ) := by
    have hsum : HasSum (fun n : ℕ => ∑ j ∈ Ico 1 (1 + m),
        (c j : ℝ) * ((2 : ℝ) ^ n * (((n + j).choose (2 * j) + (n + j - 1).choose (2 * j) : ℕ) : ℝ) /
          (3 : ℝ) ^ (n + 1)))
        (∑ j ∈ Ico 1 (1 + m), (c j : ℝ) * ((3 : ℝ) ^ j * (2 : ℝ) ^ (2 * j - j) +
          (3 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (2 * j - (j - 1)))) := by
      refine hasSum_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
      have h1 := hasSum_choose_add_23 (a := j) (d := 2 * j) (by omega)
      have h2 := hasSum_choose_add_23 (a := j - 1) (d := 2 * j) (by omega)
      refine ((h1.add h2).mul_left (c j : ℝ)).congr_fun fun n => ?_
      rw [show n + j - 1 = n + (j - 1) by omega, Nat.cast_add, mul_add, add_div]
    have hval : ∑ j ∈ Ico 1 (1 + m), (c j : ℝ) * ((3 : ℝ) ^ j * (2 : ℝ) ^ (2 * j - j) +
        (3 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (2 * j - (j - 1))) = ((10 * z : ℤ) : ℝ) := by
      dsimp only [z]
      push_cast [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
      rw [show (3 : ℝ) ^ j = 3 * (3 : ℝ) ^ (j - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ, mul_comm],
        show (2 : ℝ) ^ (2 * j - j) = 2 * (2 : ℝ) ^ (j - 1) by
          rw [show 2 * j - j = (j - 1) + 1 by omega, pow_succ, mul_comm],
        show (2 : ℝ) ^ (2 * j - (j - 1)) = 4 * (2 : ℝ) ^ (j - 1) by
          rw [show 2 * j - (j - 1) = (j - 1) + 2 by omega, pow_add]; ring]
      ring
    rw [hval] at hsum
    refine hsum.congr_fun fun n => ?_
    have hq : (((n ^ 2 + m - 1).choose m : ℕ) : ℝ) =
        ∑ j ∈ Ico 1 (1 + m), (c j : ℝ) *
          (((n + j).choose (2 * j) + (n + j - 1).choose (2 * j) : ℕ) : ℝ) := by
      have := congr_arg (Rat.cast (K := ℝ)) ((hP n).symm.trans (hc n))
      simpa using this
    rw [hq, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => by ring
  have hnn : (0 : ℤ) ≤ 10 * z := by exact_mod_cast (hz.nonneg fun n => by positivity)
  refine ⟨z.toNat, ?_⟩
  have hcast : ((10 * z.toNat : ℕ) : ℝ) = ((10 * z : ℤ) : ℝ) := by
    have : ((10 * z.toNat : ℕ) : ℤ) = 10 * z := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; norm_num
    rw [← this, Int.cast_natCast]
  rwa [hcast]

end OMA.P_oeis_a301311

theorem OMA.solution : type_of% @OMA.S_oeis_a301311.main :=
  OMA.P_oeis_a301311.prove_a301311
