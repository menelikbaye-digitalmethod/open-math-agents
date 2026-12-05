import OMAStatements.S_mo_121954
import Mathlib

open Finset Polynomial Filter Topology

namespace MOX121954

noncomputable section

lemma hexp (x : ℝ) : HasSum (fun n => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
  first
  | (rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x)
  | (rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (𝕂 := ℝ) x)
  | (rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ℝ x)

lemma ser (a : ℕ → ℚ) (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : ∀ n, |(a n : ℝ)| ≤ C * M ^ n / (Nat.factorial n : ℝ)) (w : ℂ) :
    Summable (fun n => ‖(a n : ℂ) * w ^ n‖) ∧
    ‖∑' n, (a n : ℂ) * w ^ n‖ ≤ C * Real.exp (M * ‖w‖) := by
  have hb : ∀ n, ‖(a n : ℂ) * w ^ n‖ ≤ C * ((M * ‖w‖) ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    have h1 : ‖(a n : ℂ)‖ = |(a n : ℝ)| := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_pow, h1, mul_pow]
    calc |(a n : ℝ)| * ‖w‖ ^ n ≤ (C * M ^ n / (Nat.factorial n : ℝ)) * ‖w‖ ^ n :=
          mul_le_mul_of_nonneg_right (ha n) (by positivity)
      _ = C * (M ^ n * ‖w‖ ^ n / (Nat.factorial n : ℝ)) := by ring
  have hs : HasSum (fun n => C * ((M * ‖w‖) ^ n / (Nat.factorial n : ℝ)))
      (C * Real.exp (M * ‖w‖)) := (hexp _).mul_left C
  have hs' : Summable (fun n => ‖(a n : ℂ) * w ^ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hs.summable
  refine ⟨hs', ?_⟩
  exact (hs'.of_norm.hasSum).norm_le_of_bounded hs hb

lemma ord (F : ℂ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (h : ∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖ ^ 2)) : OMA.S_mo_121954.OrderAtMost F 3 := by
  intro ε hε
  refine ⟨A * Real.exp (B ^ 3 + 1), fun z => ?_⟩
  have key : B * ‖z‖ ^ 2 ≤ ‖z‖ ^ ((3:ℝ) + ε) + (B ^ 3 + 1) := by
    have r0 : 0 ≤ ‖z‖ := norm_nonneg _
    have h1 : B * ‖z‖ ^ 2 ≤ ‖z‖ ^ 3 + B ^ 3 := by
      rcases le_total ‖z‖ B with h | h
      · have := mul_le_mul h h r0 (by linarith)
        nlinarith [pow_nonneg r0 3]
      · nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖z‖), pow_nonneg (by linarith : (0:ℝ) ≤ B) 3]
    have h2 : ‖z‖ ^ 3 ≤ ‖z‖ ^ ((3:ℝ) + ε) + 1 := by
      rcases le_total ‖z‖ 1 with h | h
      · have : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ r0 h
        have : 0 ≤ ‖z‖ ^ ((3:ℝ) + ε) := Real.rpow_nonneg r0 _
        linarith
      · have : ‖z‖ ^ (3:ℝ) ≤ ‖z‖ ^ ((3:ℝ) + ε) :=
          Real.rpow_le_rpow_of_exponent_le h (by linarith)
        rw [show ‖z‖ ^ (3:ℝ) = ‖z‖ ^ (3:ℕ) by norm_cast] at this
        linarith
    linarith
  calc ‖F z‖ ≤ A * Real.exp (B * ‖z‖ ^ 2) := h z
    _ ≤ A * Real.exp (‖z‖ ^ ((3:ℝ) + ε) + (B ^ 3 + 1)) := by gcongr
    _ = A * Real.exp (B ^ 3 + 1) * Real.exp (‖z‖ ^ ((3:ℝ) + ε)) := by
      rw [Real.exp_add]; ring

lemma emb (c : ℕ → ℚ) (z S : ℂ) (h : HasSum (fun n => (c n : ℂ) * (z ^ 2) ^ n) S) :
    HasSum (fun m => ((if Even m then c (m / 2) else 0 : ℚ) : ℂ) * z ^ m) S := by
  have inj : Function.Injective (fun n : ℕ => 2 * n) := fun a b hab => by simpa using hab
  refine (inj.hasSum_iff ?_).mp ?_
  · intro m hm
    have : ¬ Even m := by
      rintro ⟨k, hk⟩; exact hm ⟨k, by simp only; omega⟩
    simp [this]
  · convert h using 1
    funext n
    simp [pow_mul]

lemma exists_e : ∃ e : ℕ → ℚ, (∀ n, |(e n : ℝ)| ≤ 3 * 1 ^ n / (Nat.factorial n : ℝ)) ∧
    HasSum (fun n => (e n : ℂ) * 2 ^ n) (Real.sqrt 2 : ℂ) := by
  have hr : ∀ n : ℕ, ∃ q : ℚ, Real.sqrt 2 < q ∧
      (q : ℝ) < Real.sqrt 2 + 1 / (Nat.factorial (n + 1) : ℝ) :=
    fun n => exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose r hr1 hr2 using hr
  have s2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  let b : ℕ → ℚ := fun n => if n = 0 then r 0 else r n - r (n - 1)
  have hbb : ∀ n, |(b n : ℝ)| ≤ 3 / (Nat.factorial n : ℝ) := by
    intro n
    rcases n with _ | k
    · simp only [b, if_pos rfl, Nat.factorial_zero, Nat.cast_one]
      have a1 := hr1 0; have a2 := hr2 0
      norm_num at a2
      rw [div_one, abs_le]; constructor <;> linarith
    · simp only [b, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      have a1 := hr1 (k + 1); have a2 := hr2 (k + 1); have a3 := hr1 k; have a4 := hr2 k
      have f1 : (1:ℝ) / (Nat.factorial (k + 1 + 1) : ℝ) ≤ 1 / (Nat.factorial (k + 1) : ℝ) := by
        gcongr
        first | omega | exact_mod_cast Nat.factorial_le (by omega)
      have f2 : (1:ℝ) / (Nat.factorial (k + 1) : ℝ) ≤ 3 / (Nat.factorial (k + 1) : ℝ) := by
        gcongr; norm_num
      push_cast
      rw [abs_le]; constructor <;> linarith
  have hbs : Summable (fun n => (b n : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun n => 3 * (1 ^ n / (Nat.factorial n : ℝ)))
      ((hexp 1).mul_left 3).summable ?_
    intro n; rw [Real.norm_eq_abs, one_pow, mul_one_div]; exact hbb n
  have hpart : ∀ N, ∑ i ∈ range (N + 1), (b i : ℝ) = r N := by
    intro N
    induction N with
    | zero => simp [b]
    | succ N ih =>
      rw [sum_range_succ, ih]
      simp [b]
  have hb : HasSum (fun n => (b n : ℝ)) (Real.sqrt 2) := by
    rw [hbs.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
    simp only [hpart]
    have up : Tendsto (fun n : ℕ => Real.sqrt 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (Real.sqrt 2)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun n => (hr1 n).le) (fun n => ?_)
    have : (1:ℝ) / (Nat.factorial (n + 1) : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
      first | exact_mod_cast Nat.self_le_factorial (n + 1) | (push_cast; exact_mod_cast Nat.self_le_factorial (n + 1))
    linarith [hr2 n]
  refine ⟨fun n => b n / 2 ^ n, fun n => ?_, ?_⟩
  · push_cast
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ n), one_pow, mul_one]
    calc |(b n : ℝ)| / 2 ^ n ≤ |(b n : ℝ)| / 1 := by
          gcongr; exact one_le_pow₀ (by norm_num)
      _ ≤ _ := by rw [div_one]; exact hbb n
  · have := Complex.hasSum_ofReal.mpr hb
    convert this using 1
    funext n
    push_cast
    field_simp

lemma cauchy (e : ℕ → ℚ) (he : ∀ n, |(e n : ℝ)| ≤ 3 * 1 ^ n / (Nat.factorial n : ℝ)) (w : ℂ) :
    HasSum (fun m => ((∑ ij ∈ antidiagonal m, e ij.1 * e ij.2 : ℚ) : ℂ) * w ^ m)
      ((∑' n, (e n : ℂ) * w ^ n) ^ 2) := by
  have hs := (ser e 3 1 (by norm_num) (by norm_num) he w).1
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs
  rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  have hf : (fun m => ((∑ ij ∈ antidiagonal m, e ij.1 * e ij.2 : ℚ) : ℂ) * w ^ m) =
      (fun n => ∑ kl ∈ antidiagonal n, (e kl.1 : ℂ) * w ^ kl.1 * ((e kl.2 : ℂ) * w ^ kl.2)) := by
    funext m
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij, pow_add]; ring
  rw [hf]
  exact (h1.of_norm).hasSum

lemma fact_bound (i l : ℕ) :
    1 / ((Nat.factorial i : ℝ) * (Nat.factorial l : ℝ)) ≤ 2 ^ (i + l) / (Nat.factorial (i + l) : ℝ) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial i l
  have hc : (i + l).choose l ≤ 2 ^ (i + l) := Nat.choose_le_two_pow _ _
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have : ((Nat.factorial (i + l) : ℕ) : ℝ) = ((i + l).choose l : ℝ) * (Nat.factorial i) * (Nat.factorial l) := by
    rw [← h]; push_cast; ring
  rw [this]
  have : ((i + l).choose l : ℝ) ≤ 2 ^ (i + l) := by exact_mod_cast hc
  have : (0:ℝ) ≤ (Nat.factorial i : ℝ) * (Nat.factorial l) := by positivity
  nlinarith

def kk (q : ℕ → ℚ) : ℕ → ℚ
  | 0 => -q 0 / 2
  | j + 1 => (kk q j - q (j + 1)) / 2

end

end MOX121954

open MOX121954 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121954.main) := by
  intro hmain
  obtain ⟨e, he, he2⟩ := exists_e
  let E : ℂ → ℂ := fun w => ∑' n, (e n : ℂ) * w ^ n
  have hE : ∀ w, HasSum (fun n => (e n : ℂ) * w ^ n) (E w) :=
    fun w => (ser e 3 1 (by norm_num) (by norm_num) he w).1.of_norm.hasSum
  have hEb : ∀ w, ‖E w‖ ≤ 3 * Real.exp (1 * ‖w‖) :=
    fun w => (ser e 3 1 (by norm_num) (by norm_num) he w).2
  have E2 : E 2 = (Real.sqrt 2 : ℂ) := (hE 2).unique he2
  have hδ : ∀ z : ℂ, HasSum (fun m => ((if m = 1 then 1 else 0 : ℚ) : ℂ) * z ^ m) z := by
    intro z
    have h := hasSum_single (f := fun m => ((if m = 1 then 1 else 0 : ℚ) : ℂ) * z ^ m) 1
      (fun m hm => by simp [hm])
    simpa using h
  let s : ℕ → ℚ := fun m => ∑ ij ∈ antidiagonal m, e ij.1 * e ij.2
  let d : ℕ → ℚ := fun m => if m = 1 then 1 else 0
  let q : ℕ → ℚ := fun m => s m - d m
  have hq : ∀ w, HasSum (fun m => (q m : ℂ) * w ^ m) (E w ^ 2 - w) := by
    intro w
    have h := (cauchy e he w).sub (hδ w)
    have hf : (fun m => (q m : ℂ) * w ^ m) = fun m => ((∑ ij ∈ antidiagonal m, e ij.1 * e ij.2 : ℚ) : ℂ) * w ^ m - ((if m = 1 then 1 else 0 : ℚ) : ℂ) * w ^ m := by
      funext m
      show ((s m - d m : ℚ) : ℂ) * w ^ m = _
      rw [Rat.cast_sub, sub_mul]
    rw [hf]; exact h
  have hqb : ∀ m, |(q m : ℝ)| ≤ 10 * 4 ^ m / (Nat.factorial m : ℝ) := by
    intro m
    have hs : |(s m : ℝ)| ≤ 9 * 4 ^ m / (Nat.factorial m : ℝ) := by
      show |((∑ ij ∈ antidiagonal m, e ij.1 * e ij.2 : ℚ) : ℝ)| ≤ _
      push_cast
      calc |∑ ij ∈ antidiagonal m, (e ij.1 : ℝ) * e ij.2|
            ≤ ∑ ij ∈ antidiagonal m, |(e ij.1 : ℝ) * e ij.2| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij ∈ antidiagonal m, 9 * (2 ^ m / (Nat.factorial m : ℝ)) := by
          refine sum_le_sum fun ij hij => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hij
          have a1 := he ij.1
          have a2 := he ij.2
          rw [one_pow, mul_one] at a1 a2
          have fb := fact_bound ij.1 ij.2
          rw [hij] at fb
          rw [abs_mul]
          calc |(e ij.1 : ℝ)| * |(e ij.2 : ℝ)|
                ≤ (3 / (Nat.factorial ij.1 : ℝ)) * (3 / (Nat.factorial ij.2 : ℝ)) :=
                mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
            _ = 9 * (1 / ((Nat.factorial ij.1 : ℝ) * (Nat.factorial ij.2))) := by
                field_simp; ring
            _ ≤ 9 * (2 ^ m / (Nat.factorial m : ℝ)) := by gcongr
        _ = (m + 1 : ℝ) * 9 * (2 ^ m / (Nat.factorial m : ℝ)) := by
          rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring
        _ ≤ 9 * 4 ^ m / (Nat.factorial m : ℝ) := by
          have h0 : m + 1 ≤ 2 ^ m := by
            first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow m | exact Nat.lt_two_pow_self m
          have h1 : (m + 1 : ℝ) ≤ 2 ^ m := by exact_mod_cast h0
          have h2 : (4:ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
          have : (0:ℝ) ≤ 2 ^ m / (Nat.factorial m : ℝ) := by positivity
          calc (m + 1 : ℝ) * 9 * (2 ^ m / (Nat.factorial m : ℝ))
                ≤ 2 ^ m * 9 * (2 ^ m / (Nat.factorial m : ℝ)) := by gcongr
            _ = 9 * 4 ^ m / (Nat.factorial m : ℝ) := by rw [h2]; ring
    have hd : |(d m : ℝ)| ≤ 4 ^ m / (Nat.factorial m : ℝ) := by
      show |((if m = 1 then 1 else 0 : ℚ) : ℝ)| ≤ _
      split_ifs with h
      · subst h; norm_num
      · simp only [Rat.cast_zero, abs_zero]; positivity
    have : (q m : ℝ) = (s m : ℝ) - (d m : ℝ) := Rat.cast_sub _ _
    rw [this]
    calc |(s m : ℝ) - (d m : ℝ)| ≤ |(s m : ℝ)| + |(d m : ℝ)| := abs_sub _ _
      _ ≤ 9 * 4 ^ m / (Nat.factorial m : ℝ) + 4 ^ m / (Nat.factorial m : ℝ) := add_le_add hs hd
      _ = 10 * 4 ^ m / (Nat.factorial m : ℝ) := by ring
  have hq2 : HasSum (fun m => (q m : ℂ) * 2 ^ m) 0 := by
    have h := hq 2
    have h0 : E 2 ^ 2 - 2 = 0 := by
      rw [E2, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h0] at h; exact h
  have hT : ∀ j, HasSum (fun i => (q (j + 1 + i) : ℂ) * 2 ^ i) (kk q j : ℂ) := by
    intro j
    induction j with
    | zero =>
      have h := (hasSum_nat_add_iff' 1).mpr hq2
      simp only [sum_range_one, pow_zero, mul_one, zero_sub] at h
      have h' := h.div_const 2
      have hf : (fun i => (q (0 + 1 + i) : ℂ) * 2 ^ i) =
          fun n => (q (n + 1) : ℂ) * 2 ^ (n + 1) / 2 := by
        funext n; rw [show 0 + 1 + n = n + 1 by omega, pow_succ]; field_simp
      have hv : ((kk q 0 : ℚ) : ℂ) = -(q 0 : ℂ) / 2 := by simp [kk]
      rw [hf, hv]; exact h'
    | succ j ih =>
      have h := (hasSum_nat_add_iff' 1).mpr ih
      simp only [sum_range_one, pow_zero, mul_one, add_zero] at h
      have h' := h.div_const 2
      have hf : (fun i => (q (j + 1 + 1 + i) : ℂ) * 2 ^ i) =
          fun n => (q (j + 1 + (n + 1)) : ℂ) * 2 ^ (n + 1) / 2 := by
        funext n; rw [show j + 1 + (n + 1) = j + 1 + 1 + n by omega, pow_succ]; field_simp
      have hv : ((kk q (j + 1) : ℚ) : ℂ) = ((kk q j : ℂ) - (q (j + 1) : ℂ)) / 2 := by
        simp [kk]
      rw [hf, hv]; exact h'
  have hkb : ∀ j, |(kk q j : ℝ)| ≤ (40 * Real.exp 8) * 4 ^ j / (Nat.factorial j : ℝ) := by
    intro j
    have hg : HasSum (fun i => (10 * 4 ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
        (8 ^ i / (Nat.factorial i : ℝ)))
        ((10 * 4 ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) * Real.exp 8) := (hexp 8).mul_left _
    have hb : ∀ i, ‖(q (j + 1 + i) : ℂ) * 2 ^ i‖ ≤ (10 * 4 ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
        (8 ^ i / (Nat.factorial i : ℝ)) := by
      intro i
      have hn : ‖(q (j + 1 + i) : ℂ)‖ = |(q (j + 1 + i) : ℝ)| := by
        rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      have f : (Nat.factorial (j + 1) : ℝ) * (Nat.factorial i : ℝ) ≤ (Nat.factorial (j + 1 + i) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
      rw [norm_mul, norm_pow, hn, Complex.norm_ofNat]
      calc |(q (j + 1 + i) : ℝ)| * 2 ^ i
            ≤ (10 * 4 ^ (j + 1 + i) / (Nat.factorial (j + 1 + i) : ℝ)) * 2 ^ i := by
              gcongr; exact hqb _
        _ ≤ (10 * 4 ^ (j + 1 + i) / ((Nat.factorial (j + 1) : ℝ) * (Nat.factorial i : ℝ))) * 2 ^ i := by
              gcongr
        _ = _ := by
              rw [pow_add, show (8:ℝ) ^ i = 4 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
              field_simp
    have hle := (hT j).norm_le_of_bounded hg hb
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq_of_le ?_ (div_le_self (by positivity)
      (by norm_cast; omega : (1:ℝ) ≤ (j : ℝ) + 1)))
    rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp; ring
  have hKs := fun w => ser (kk q) (40 * Real.exp 8) 4 (by positivity) (by norm_num) hkb w
  let K : ℂ → ℂ := fun w => ∑' j, (kk q j : ℂ) * w ^ j
  have hK : ∀ w, HasSum (fun j => (kk q j : ℂ) * w ^ j) (K w) :=
    fun w => (hKs w).1.of_norm.hasSum
  have hKid : ∀ w, (w - 2) * K w = E w ^ 2 - w := by
    intro w
    have hA : HasSum (fun j => (if j = 0 then 0 else (kk q (j - 1) : ℂ)) * w ^ j) (w * K w) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [sum_range_one, if_pos rfl, ↓reduceIte, zero_mul, sub_zero]
      have hf : (fun n => (if n + 1 = 0 then 0 else (kk q (n + 1 - 1) : ℂ)) * w ^ (n + 1)) =
          fun n => w * ((kk q n : ℂ) * w ^ n) := by
        funext n; simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
      rw [hf]; exact (hK w).mul_left w
    have hB := hA.sub ((hK w).mul_left 2)
    have hf : (fun j => (if j = 0 then 0 else (kk q (j - 1) : ℂ)) * w ^ j -
        2 * ((kk q j : ℂ) * w ^ j)) = fun j => (q j : ℂ) * w ^ j := by
      funext j
      rcases j with _ | j
      · simp [kk]; ring
      · simp [kk]; ring
    rw [hf] at hB
    have := hB.unique (hq w)
    rw [← this]; ring
  let F : ℂ → ℂ := fun z => E (z ^ 2) - z
  let G : ℂ → ℂ := fun z => E (z ^ 2) + z
  let H : ℂ → ℂ := fun z => K (z ^ 2)
  have hFE : ∀ z, ‖E (z ^ 2)‖ ≤ 3 * Real.exp (1 * ‖z‖ ^ 2) := fun z => by
    have := hEb (z ^ 2); rwa [norm_pow] at this
  have hz : ∀ z : ℂ, ‖z‖ ≤ Real.exp (1 * ‖z‖ ^ 2) := fun z => by
    have := Real.add_one_le_exp (1 * ‖z‖ ^ 2); nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  have hFR : F ∈ OMA.S_mo_121954.R 3 := by
    show OMA.S_mo_121954.RatPowerSeriesEverywhere F ∧ OMA.S_mo_121954.OrderAtMost F 3
    refine ⟨⟨fun m => (if Even m then e (m / 2) else 0) - (if m = 1 then 1 else 0), fun z => ?_⟩, ?_⟩
    · have h2 := (emb e z _ (hE (z ^ 2))).sub (hδ z)
      have hf : (fun m => ((((if Even m then e (m / 2) else 0) - (if m = 1 then 1 else 0)) : ℚ) : ℂ) * z ^ m) =
          fun m => ((if Even m then e (m / 2) else 0 : ℚ) : ℂ) * z ^ m - ((if m = 1 then 1 else 0 : ℚ) : ℂ) * z ^ m := by
        funext m; rw [Rat.cast_sub, sub_mul]
      rw [← hf] at h2; exact h2
    · refine ord F 4 1 (by norm_num) le_rfl fun z => ?_
      calc ‖F z‖ ≤ ‖E (z ^ 2)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 3 * Real.exp (1 * ‖z‖ ^ 2) + Real.exp (1 * ‖z‖ ^ 2) := add_le_add (hFE z) (hz z)
        _ = 4 * Real.exp (1 * ‖z‖ ^ 2) := by ring
  have hGR : G ∈ OMA.S_mo_121954.R 3 := by
    show OMA.S_mo_121954.RatPowerSeriesEverywhere G ∧ OMA.S_mo_121954.OrderAtMost G 3
    refine ⟨⟨fun m => (if Even m then e (m / 2) else 0) + (if m = 1 then 1 else 0), fun z => ?_⟩, ?_⟩
    · have h2 := (emb e z _ (hE (z ^ 2))).add (hδ z)
      have hf : (fun m => ((((if Even m then e (m / 2) else 0) + (if m = 1 then 1 else 0)) : ℚ) : ℂ) * z ^ m) =
          fun m => ((if Even m then e (m / 2) else 0 : ℚ) : ℂ) * z ^ m + ((if m = 1 then 1 else 0 : ℚ) : ℂ) * z ^ m := by
        funext m; rw [Rat.cast_add, add_mul]
      rw [← hf] at h2; exact h2
    · refine ord G 4 1 (by norm_num) le_rfl fun z => ?_
      calc ‖G z‖ ≤ ‖E (z ^ 2)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 3 * Real.exp (1 * ‖z‖ ^ 2) + Real.exp (1 * ‖z‖ ^ 2) := add_le_add (hFE z) (hz z)
        _ = 4 * Real.exp (1 * ‖z‖ ^ 2) := by ring
  have hHR : H ∈ OMA.S_mo_121954.R 3 := by
    show OMA.S_mo_121954.RatPowerSeriesEverywhere H ∧ OMA.S_mo_121954.OrderAtMost H 3
    refine ⟨⟨fun m => if Even m then kk q (m / 2) else 0, fun z => emb (kk q) z _ (hK (z ^ 2))⟩, ?_⟩
    refine ord H (40 * Real.exp 8) 4 (by positivity) (by norm_num) fun z => ?_
    have := (hKs (z ^ 2)).2
    rwa [norm_pow] at this
  have irr : Irreducible (X ^ 2 - C 2 : ℚ[X]) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have h1 : Real.sqrt 2 = |(b : ℝ)| := by
      rw [← Real.sqrt_sq_eq_abs]; congr 1; exact_mod_cast hb.symm
    exact irrational_sqrt_two.ne_rat |b| (by rw [h1, Rat.cast_abs])
  have hp : ∀ z : ℂ, Polynomial.aeval z (X ^ 2 - C 2 : ℚ[X]) = z ^ 2 - 2 := fun z => by simp
  have hg := hmain 3 (by norm_num) _ irr
  unfold OMA.S_mo_121954.GeneratesPrime at hg
  obtain ⟨_, h2⟩ := hg
  have s2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have s2' : (-(Real.sqrt 2 : ℂ)) ^ 2 = 2 := by rw [neg_sq, s2]
  have sne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have hFG : F * G = (fun z => Polynomial.aeval z (X ^ 2 - C 2 : ℚ[X])) * H := by
    funext z
    simp only [Pi.mul_apply, hp]
    show (E (z ^ 2) - z) * (E (z ^ 2) + z) = (z ^ 2 - 2) * K (z ^ 2)
    rw [hKid (z ^ 2)]; ring
  rcases h2 F hFR G hGR ⟨H, hHR, hFG⟩ with ⟨H', _, hH'⟩ | ⟨H', _, hH'⟩
  · have := congrFun hH' (-(Real.sqrt 2 : ℂ))
    simp only [Pi.mul_apply, hp] at this
    have h3 : E ((-(Real.sqrt 2 : ℂ)) ^ 2) - -(Real.sqrt 2 : ℂ) =
        ((-(Real.sqrt 2 : ℂ)) ^ 2 - 2) * H' (-(Real.sqrt 2 : ℂ)) := this
    rw [s2', E2, sub_self, zero_mul] at h3
    exact sne (by linear_combination h3 / 2)
  · have := congrFun hH' (Real.sqrt 2 : ℂ)
    simp only [Pi.mul_apply, hp] at this
    have h3 : E ((Real.sqrt 2 : ℂ) ^ 2) + (Real.sqrt 2 : ℂ) =
        ((Real.sqrt 2 : ℂ) ^ 2 - 2) * H' (Real.sqrt 2 : ℂ) := this
    rw [s2, E2, sub_self, zero_mul] at h3
    exact sne (by linear_combination h3 / 2)
