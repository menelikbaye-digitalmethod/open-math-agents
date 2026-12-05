import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/- Siegel-Walfisz theorem; adapted from Whidden, PrimeNumberTheoremAnd, Robin1984, and openai/math (Apache-2.0). -/

noncomputable section
abbrev Ā := DirichletCharacter ℂ
abbrev ā := ArithmeticFunction.vonMangoldt
abbrev Ă := Real.log
abbrev ă := @mul_le_mul_of_nonneg_left
abbrev Ą := @mul_le_mul_of_nonneg_right
abbrev ą {N M : ℕ} := @DirichletCharacter.mul ℂ _ N M
abbrev Ć (n : ℕ) := NeZero n
abbrev ć := @toArithmeticFunction ℂ _
abbrev Ĉ (n : ℕ) := ArithmeticFunction.vonMangoldt_nonneg (n := n)
abbrev ĉ {N : ℕ} [NeZero N] {χ : Ā N} (h : χ ≠ 1) := DirichletCharacter.differentiable_LFunction h
abbrev Ċ {N : ℕ} [NeZero N] (χ : Ā N) {s : ℂ} (h : 1 < s.re) := DirichletCharacter.LFunction_eq_LSeries χ h
abbrev ċ {x : ℝ} (h : 0 < x) (y : ℝ) := Real.rpow_pos_of_pos h y
abbrev Č {x y z : ℝ} (h1 : 1 ≤ x) (h2 : y ≤ z) := Real.rpow_le_rpow_of_exponent_le h1 h2
abbrev č {x y z : ℝ} (h1 : 0 < x) (h2 : x ≤ y) (h3 : z ≤ 0) := Real.rpow_le_rpow_of_nonpos h1 h2 h3
abbrev Ď {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_nonneg h y
abbrev ď {x : ℝ} (h : 0 < x) (y z : ℝ) := Real.rpow_add h y z
abbrev Đ {x : ℝ} (h : 1 ≤ x) := Real.log_nonneg h
abbrev đ {x y : ℝ} (h1 : 0 < x) (h2 : x ≤ y) := Real.log_le_log h1 h2
abbrev Ē (x : ℝ) := Real.norm_eq_abs x
abbrev ē {E : Type*} [SeminormedRing E] [NormMulClass E] (a b : E) := norm_mul a b
abbrev Ĕ {E : Type*} [SeminormedAddCommGroup E] (a : E) := norm_nonneg a
abbrev ĕ {α : Type*} [MulZeroClass α] [PartialOrder α] [PosMulMono α] {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) := mul_nonneg ha hb
abbrev Ė (n : ℕ) [NeZero n] := NeZero.pos n
abbrev ė {G : Type*} [DivisionMonoid G] (a b : G) := div_eq_mul_inv a b
abbrev Ę {a : ℝ} (h : 0 ≤ a) := abs_of_nonneg h
abbrev ę := Finset.range
abbrev Ě := @Finset.Icc ℕ _
abbrev ě {x : ℝ} (hx : 0 < x) (y : ℂ) := Complex.norm_cpow_eq_rpow_re_of_pos hx y
abbrev Ĝ {α : Type*} {f : Filter α} {p : α → Prop} (h : ∀ x, p x) := Filter.Eventually.of_forall (f := f) h
abbrev Ğ (n : ℕ) := Complex.ofReal_natCast n
abbrev ğ : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
abbrev Ġ {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) := mul_le_mul h1 h2 hc hb
abbrev Ĥ {a : ℝ} (h : a ≠ 0) : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
abbrev ĥ {f g : ArithmeticFunction ℂ} {s : ℂ} (hf : LSeriesSummable (f ·) s) (hg : LSeriesSummable (g ·) s) := ArithmeticFunction.LSeriesSummable_mul hf hg
abbrev Ħ {N M : ℕ} (h : N ∣ M) := DirichletCharacter.changeLevel (R := ℂ) h
abbrev Ĩ := ArithmeticFunction
abbrev ĩ {E : Type*} [SeminormedAddCommGroup E] (a b : E) := norm_add_le a b
abbrev Ī {E : Type*} [SeminormedAddCommGroup E] (a b : E) := norm_sub_le a b
abbrev ī {E : Type*} [NormedDivisionRing E] (a b : E) := norm_div a b
abbrev Ĭ (r : ℝ) := Complex.norm_real r
abbrev ĭ {a : ℝ} (h : 1 ≤ a) : 0 < a := zero_lt_one.trans_le h
abbrev Į {a : ℝ} (h : 1 ≤ a) : 0 ≤ a := zero_le_one.trans h
abbrev į {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_left h1 h2
abbrev İ {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_right h1 h2
abbrev ı {a b : ℝ} (h1 : 0 < a) (h2 : a ≤ b) := one_div_le_one_div_of_le h1 h2
abbrev Ĳ {a b c : ℝ} (h1 : a < b) (h2 : b ≤ c) := lt_of_lt_of_le h1 h2
abbrev ĳ (a : ℝ) := Filter.eventually_ge_atTop a
abbrev ĵ {N : ℕ} (χ : Ā N) (a : ℤ) := DirichletCharacter.apply_eq_zero_iff χ a
abbrev Ķ {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) := div_le_div_of_nonneg_right h1 h2
abbrev ķ {a b c : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : 0 ≤ c) := Real.rpow_le_rpow h1 h2 h3
abbrev ĸ {a : ℝ} (h : 0 < a) := abs_of_pos h
abbrev Ĺ {a : ℝ} (h : 1 < a) := Real.log_pos h
abbrev ĺ {a b : ℝ} (h1 : a ≠ 0) (h2 : b ≠ 0) := Real.log_mul h1 h2
abbrev Ļ := @Finset.sum_le_sum


section
open Complex Filter LSeries Metric Set Topology
namespace H
variable (t : ℝ)
lemma ń0 {s : ℂ} (ϊ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at ϊ
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma ł9 {s : ℂ} (ϊ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at ϊ
  have h := norm_sub_norm_le s (2+I*t)
  have h' := ĩ (2:ℂ) (I*t)
  simp at h'
  linarith
def ņ {N : ℕ} [Ć N]
    (χ : Ā N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

lemma ï {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    ņ χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [ņ]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one ϊ, zero_mul, sub_zero]
lemma þ {N : ℕ} [Ć N]
    (χ : Ā N) (ϋ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (ņ χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have ώ : N ≠ 1 := by
    intro h
    subst N
    exact ϋ (Subsingleton.elim _ _)
  rw [show ņ χ k = λ s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact ï χ ϋ k s]
  intro s ϐ
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j ϑ
  by_cases ϊ : j = 0
  · subst j
    rw [χ.map_zero' ώ]
    simp
  · have ύ : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have Ϗ : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr ϊ
        omega)
    have ό : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl ύ)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl ό))).const_mul (χ j)
lemma ļ3 {s : ℂ} {x y : ℝ} (ϑ : 1 ≤ x) (Ϗ : x ≤ y)
    (ń0 : (1 / 4 : ℝ) ≤ s.re) (ϓ : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have ϒ : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at ń0
  have ύ (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (λ u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (Ĳ zero_lt_one (ϑ.trans ht.1)))
      ϒ).hasDerivWithinAt
  have ώ (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have ό : 0 < u := Ĳ zero_lt_one (ϑ.trans ht.1)
    have ϋ : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Č
      · exact ϑ.trans ht.1
      · linarith
    have ϊ : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact č (Ĳ zero_lt_one ϑ) ht.1 (by norm_num)
    rw [ē, norm_neg, ě ό]
    exact Ġ ϓ (ϋ.trans ϊ) (Ď ό.le _) (by positivity)
  have ϐ := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    ύ ώ (left_mem_Icc.mpr Ϗ) (right_mem_Icc.mpr Ϗ)
  rw [norm_sub_rev, Ē, Ę (sub_nonneg.mpr Ϗ)] at ϐ
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := ϐ
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring
def ś (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma ż {N : ℕ} [Ć N]
    (χ : Ā N) (ϗ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (Ϙ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖ņ χ k s‖ ≤ ś t N k := by
  have ϙ : N ≠ 1 := by
    intro h
    subst N
    exact ϗ (Subsingleton.elim _ _)
  rw [ï χ ϗ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Ļ
      intro j Ϝ
      by_cases ϕ : j = 0
      · subst j
        rw [χ.map_zero' ϙ]
        simp only [zero_mul, norm_zero]
        positivity
      · have Ϛ : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr ϕ
        have ϋ : 1 ≤ k * N + j.val := by omega
        have ϊ : k * N + j.val ≤ (k + 1) * N := by
          have ϒ := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have ό : (k + 1) * N - (k * N + j.val) ≤ N := by
          have ϒ := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have ύ : k + 1 ≤ k * N + j.val := by
          have ϖ := Ė N
          have ϛ : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k ϖ
          omega
        have ώ : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast ϋ
        have ϓ : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast ϊ
        have ϑ : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub ϊ]
          exact_mod_cast ό
        have ϔ : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast ύ
        have ϐ : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact č (by positivity) ϔ (by norm_num)
        have Ϗ := ļ3 t ώ ϓ
          (le_of_lt (ń0 t Ϙ))
          (ł9 t Ϙ)
        rw [ē]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            ă Ϗ (Ĕ _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact Ą
              (ă ϑ (by positivity)) (Ď (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact ă ϐ (by positivity)
    _ = ś t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [ś]
      ring
def ō {N : ℕ} [Ć N]
    (χ : Ā N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, ņ χ k s

lemma Ŭ (N : ℕ) :
    Summable (ś t N) := by
  have ϋ : Summable (λ n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have ϊ := (summable_nat_add_iff 1).mpr ϋ
  change Summable (λ k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact ϊ.mul_left ((4+|t|) * (N : ℝ) ^ 2)
lemma ä {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) :
    DifferentiableOn ℂ (ō χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (λ s ↦ ∑' k : ℕ, ņ χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (Ŭ t N)
    (λ k ↦ þ t χ ϊ k)
    (by exact Metric.isOpen_ball)
    (λ k s hs ↦ ż t χ ϊ k hs)
lemma Ť {N : ℕ} [Ć N]
    (χ : Ā N) (ϕ : N ≠ 1) {s : ℂ} (ϓ : 1 < s.re) :
    χ.LFunction s = ō χ s ∧ Summable (λ k ↦ ņ χ k s) := by
  have ϊ : (λ n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' ϕ
  have ό : Summable (λ n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ ϊ s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ ϓ
  have ϋ (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have Ϗ : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [Ϗ]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have ύ (j : ZMod N) :
      Summable (λ k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have ϐ : Function.Injective (λ k : ℕ ↦ j.val + N * k) := by
      intro a b ϑ
      exact Nat.mul_left_cancel (Ė N) (Nat.add_left_cancel ϑ)
    have h := ό.comp_injective ϐ
    exact h.congr (ϋ j)
  have ώ := Summable.tsum_finsetSum (s := Finset.univ)
    (λ j _hj ↦ ύ j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := Ċ χ ϓ
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ ϊ]
      congr 1
      funext n
      rw [Complex.cpow_neg, ė]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses ό N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j ϔ
      exact tsum_congr (ϋ j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using ώ.symm
    _ = ō χ s := rfl

  · classical
    have ϒ (S : Finset (ZMod N)) : Summable (λ k : ℕ ↦ ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S ϔ ih => simpa [Finset.sum_insert ϔ] using (ύ j).add ih
    exact ϒ _
lemma Ç {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) {s : ℂ}
    (ό : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = ō χ s := by
  have ώ : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (ĉ ϊ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have Ϗ : AnalyticOnNhd ℂ (ō χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (ä t χ ϊ).analyticOnNhd Metric.isOpen_ball
  have ϐ : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] ō χ := by
    have ύ : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [ύ] with z ϋ
    exact (Ť χ (by rintro rfl; exact ϊ (Subsingleton.elim _ _)) ϋ).1
  exact ώ.eqOn_of_preconnected_of_eventuallyEq Ϗ
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected ϐ heq ό
lemma ô (N : ℕ) [Ć N] :
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) ≤ 2 * (harmonic N : ℝ) := by
  calc
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) = ∑ i : Fin N, ((i.val : ℝ)⁻¹) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
      intro i
      change ((i.val : ℝ)⁻¹) = ((((ZMod.finEquiv N) i).val : ℝ)⁻¹)
      congr 2
      obtain _ | n := N
      · exact (NeZero.ne 0 rfl).elim
      · rfl
    _ ≤ ∑ i : Fin N, 2 * ((((i.val + 1 : ℕ) : ℝ))⁻¹) := by
      apply Ļ
      intro i Ϗ
      by_cases ύ : i.val = 0
      · simp [ύ]
      · have ϋ : (0 : ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero ύ
        have ϊ : (0 : ℝ) < i.val + 1 := by positivity
        rw [← one_div, ← ė]
        norm_num only [Nat.cast_add, Nat.cast_one]
        rw [div_le_div_iff₀ ϋ ϊ]
        norm_num
        have ό : i.val + 1 ≤ 2 * i.val := by omega
        exact_mod_cast ό
    _ = 2 * (harmonic N : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_fin_eq_sum_range, harmonic, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro x ώ
      simp [Finset.mem_range.mp ώ]
lemma ł3 {s : ℂ} {x U : ℝ} (ύ : 1 ≤ x) (ϋ : x ≤ U)
    (h : (1-s.re)*Ă U ≤ 1) : ‖(x:ℂ)^(-s)‖ ≤ Real.exp 1 / x := by
  have ϊ : 0 < x := by linarith
  rw [ě ϊ, neg_re, le_div_iff₀ ϊ]
  nth_rw 2 [← Real.rpow_one x]
  rw [← ď ϊ]
  rw [Real.rpow_def_of_pos ϊ, Real.exp_le_exp]
  by_cases ό : 0 ≤ 1-s.re
  · nlinarith [ă (đ ϊ ϋ) ό]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ό) (Đ ύ)]
lemma first {N : ℕ} [Ć N] (χ : Ā N) (ϊ : N ≠ 1)
    {s : ℂ} {U : ℝ} (ύ : (N:ℝ) ≤ U) (h : (1-s.re)*Ă U ≤ 1) :
    ‖ņ χ 0 s‖ ≤ Real.exp 1 * (2*(1+Ă N)) := by
  simp only [ņ, zero_mul, zero_add]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : ZMod N, Real.exp 1 * (j.val : ℝ)⁻¹ := by
      apply Ļ; intro j _
      by_cases ό : j = 0
      · subst j; simp [χ.map_zero' ϊ]
      have ϋ : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero j).mpr ό)
      rw [ē]
      apply (į (Ĕ _) (χ.norm_le_one j)).trans
      simpa only [ofReal_natCast, ė] using ł3 (s:=s) (x:=(j.val:ℝ)) (by exact_mod_cast ϋ)
        ((show (j.val:ℝ) ≤ N by exact_mod_cast j.val_lt.le).trans ύ) h
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact (ô N).trans (by gcongr; exact harmonic_le_one_add_log N)
lemma ł4 {N : ℕ} [Ć N] (χ : Ā N)
    (k : ℕ) {s : ℂ} {U : ℝ} (ύ : ((k+2:ℕ):ℝ)*N ≤ U) (h : (1-s.re)*Ă U ≤ 1) :
    ‖ņ χ (k+1) s‖ ≤ Real.exp 1 / (k+1) := by
  have ϋ : 0 < ((k+1)*N) := Nat.mul_pos (by omega) (Ė N)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : ZMod N, Real.exp 1 / (((k+1)*N:ℕ):ℝ) := by
      apply Ļ; intro j _
      let n := (k+1)*N+j.val
      have ό : 1 ≤ n := by dsimp [n]; omega
      have ϊ : n ≤ (k+2)*N := by
        dsimp [n]
        have ώ := j.val_lt
        nlinarith
      rw [ē]; apply (į (Ĕ _) (χ.norm_le_one j)).trans
      change ‖(n:ℂ)^(-s)‖ ≤ _
      rw [← Ğ n]
      apply (ł3 (s:=s) (x:=(n:ℝ)) (by exact_mod_cast ό) ((show (n:ℝ) ≤ ((k+2:ℕ):ℝ)*N by exact_mod_cast ϊ).trans ύ) h).trans
      gcongr; first | exact_mod_cast ϋ | exact_mod_cast Nat.le_add_right ((k+1)*N) j.val
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [NeZero.ne N]
def Ľ9 : ℝ := ∑' i : ℕ, ((i+1:ℕ):ℝ)^(-9/8:ℝ)
lemma Ł3 : Summable (λ i : ℕ ↦ ((i+1:ℕ):ℝ)^(-9/8:ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))

lemma Ł4 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    {s : ℂ} (ό : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (K : ℕ) {U : ℝ} (Ϗ : ((K+2:ℕ):ℝ)*N ≤ U)
    (h : (1-s.re)*Ă U ≤ 1) (ϕ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖χ.LFunction s‖ ≤ Real.exp 1 * (2*(1+Ă N) + (1+Ă K)) + Ľ9 := by
  let f := λ i ↦ ‖ņ χ i s‖
  have ύ : Summable f := (Ŭ t N).of_nonneg_of_le
    (λ _ ↦ Ĕ _) (λ i ↦ ż t χ ϋ i ό)
  rw [Ç t χ ϋ ό, ō]
  apply (norm_tsum_le_tsum_norm ύ).trans
  change ∑' i, f i ≤ _
  rw [← ύ.sum_add_tsum_nat_add (K+1), Finset.sum_range_succ' f K]
  have ϊ := first χ (by rintro rfl; exact ϋ (Subsingleton.elim _ _)) (show (N:ℝ) ≤ U by apply le_trans _ Ϗ; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, ĕ (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have ϐ : ∑ i ∈ ę K, f (i+1) ≤ Real.exp 1 * (1+Ă K) := by
    calc
      _ ≤ ∑ i ∈ ę K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Ļ; intro i ϓ
        simpa only [ė, Nat.cast_add, Nat.cast_one] using ł4 χ i (s:=s) (U:=U) (by apply le_trans _ Ϗ; gcongr; exact (Finset.mem_range.mp ϓ).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have ώ : (∑' i : ℕ, f (i+(K+1))) ≤ Ľ9 := by
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff _).mpr ύ) Ł3
    intro i
    let y : ℝ := ((i+(K+1)+1:ℕ):ℝ)
    have ϑ : 0 < y := by dsimp [y]; positivity
    have ϒ : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ i+(K+1)+1)
    have ϖ : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have ϔ := ķ (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (ϕ.trans ϒ) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at ϔ
    apply (ż t χ ϋ _ ό).trans
    change (4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ ≤ y^(1/8:ℝ)*y^(-5/4:ℝ) := by gcongr
      _ = y^(-9/8:ℝ) := by rw [← ď ϑ]; norm_num
      _ ≤ _ := č (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ i+(K+1)+1)) (by norm_num)
  change f 0 ≤ _ at ϊ
  linarith
def Q (N : ℕ) (t : ℝ) := 2+(N:ℝ)*(2+|t|)
def C := 30*Real.exp 1 + |Ľ9|
lemma Ł2 {N : ℕ} [Ć N] : 4+|t| ≤ Q N t := by
  have ϊ : (1:ℝ) ≤ N := by exact_mod_cast Ė N
  unfold Q; nlinarith [Ą ϊ (show 0 ≤ 2+|t| by positivity)]
lemma ŀ0 {N : ℕ} [Ć N] : 1 ≤ Ă (Q N t) := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith [Ł2 (N:=N) t, abs_nonneg t])]
  linarith [Real.exp_one_lt_d9, Ł2 (N:=N) t, abs_nonneg t]

lemma ŀ1 {N : ℕ} [Ć N] (χ : Ā N) (ϓ : χ ≠ 1)
    {s : ℂ} (ϐ : dist s (1+I*t) ≤ 1/(26*Ă (Q N t))) :
    ‖χ.LFunction s‖ ≤ C*Ă (Q N t) := by
  let A := Q N t
  have Ϙ : 4 ≤ A := by linarith [Ł2 (N:=N) t, abs_nonneg t]
  have ό : 1 ≤ Ă A := ŀ0 t
  have ϕ : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [ĕ (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have ϑ : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ϗ : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have ώ : (0:ℝ) < K := Ĳ (by positivity) ϑ
  have ϊ := đ ώ (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at ϊ
  have ύ := đ (show (0:ℝ) < N by exact_mod_cast Ė N) ϕ
  change dist s _ ≤ 1/(26*Ă A) at ϐ
  have Ϗ := (le_div_iff₀ (by positivity : 0 < 26*Ă A)).mp ϐ
  have ϔ : dist s (1+I*t) ≤ 1/26 := by nlinarith [ă ό (dist_nonneg (x:=s) (y:=1+I*t))]
  have ϖ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    have H := dist_triangle s (1+I*t) (2+I*t)
    rw [dist_add_right] at H; norm_num [dist_eq_norm] at H ϔ ⊢; linarith
  apply (Ł4 t χ ϓ ϖ K (U:=A^26) (by
    push_cast; rw [pow_succ A 25]; gcongr) (by
    dsimp [Ă]; rw [Real.log_pow]; have ϒ := abs_re_le_norm (s-(1+I*t))
    norm_num [sub_re, add_re, mul_re] at ϒ
    rw [dist_eq_norm] at Ϗ
    norm_num only [Nat.cast_ofNat]
    apply le_trans _ Ϗ
    apply Ą _ (by positivity)
    linarith [neg_le_abs (s.re-1)]) (by
    apply le_trans _ ϑ
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Ł2 t
      _ = _ := by ring)).trans
  change _ ≤ C*Ă A
  norm_num only [Nat.cast_ofNat] at ϊ
  unfold C; have ϋ := Real.exp_pos 1
  nlinarith [ă ύ ϋ.le, ă ϊ ϋ.le,
    ă ό (abs_nonneg Ľ9), le_abs_self Ľ9,
    ă ό ϋ.le]
lemma Ł6 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    {s : ℂ} (ώ : dist s (1+I*t) ≤ 1/(52*Ă (Q N t))) :
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Ă (Q N t))^2 := by
  have h := ŀ0 (N:=N) t
  let R := 1/(52*Ă (Q N t))
  have ό : 0 < R := by dsimp [R]; positivity
  have H := norm_deriv_le_of_forall_mem_sphere_norm_le (f:=χ.LFunction) (c:=s) ό
    (ĉ ϋ).diffContOnCl (C:=C*Ă (Q N t)) (by
      intro z ϊ; apply ŀ1 t χ ϋ
      apply (dist_triangle z s _).trans
      rw [mem_sphere_iff_norm] at ϊ
      rw [dist_eq_norm z s, ϊ]; change R+_ ≤ _
      have ύ : R+R = 1/(26*Ă (Q N t)) := by dsimp [R]; ring
      rw [← ύ]; gcongr)
  apply H.trans_eq; dsimp [R]; rw [div_div_eq_mul_div, div_one]; ring
def ŀ3 {N : ℕ} (χ : Ā N) [Ć N] : ℂ :=
  (∑ j : ZMod N, χ j) / N
lemma Ł9 {N : ℕ} [Ć N] (χ : Ā N) : ‖ŀ3 χ‖ ≤ 1 := by
  have ϊ : (0:ℝ) < N := by exact_mod_cast Ė N
  rw [ŀ3, ī, Complex.norm_natCast, div_le_iff₀ ϊ, one_mul]
  apply (norm_sum_le _ _).trans
  simpa using Ļ (s:=Finset.univ) (λ (j : ZMod N) _ ↦ χ.norm_le_one j)
def Ŀ6 (N k : ℕ) (s : ℂ) : ℂ :=
  (((k*N:ℕ):ℂ)^(-s+1))/(-s+1)
lemma Ń3 {N k : ℕ} (ϊ : 0 < k*N) {s : ℂ} (ϋ : 1 < s.re) :
    ‖Ŀ6 N k s‖ ≤ 1/‖-s+1‖ := by
  rw [Ŀ6,ī]; gcongr
  rw [← ofReal_natCast, ě (by exact_mod_cast ϊ)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ϊ); simp; linarith
lemma ł6 {N : ℕ} [Ć N] (χ : Ā N)
    {s : ℂ} (Ϗ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϔ : 1 < s.re) {k : ℕ} (ϒ : 1 ≤ k) :
    ‖ņ χ k s - ŀ3 χ * (Ŀ6 N (k+1) s - Ŀ6 N k s)‖ ≤
    2*(4+|t|)*(N:ℝ)^2*(k:ℝ)^(-5/4:ℝ) := by
  let a : ℝ := (k*N:ℕ)
  let b : ℝ := ((k+1)*N:ℕ)
  let F := λ x : ℝ ↦ (x:ℂ)^(-s)
  have ϋ : (k:ℝ) ≤ a := by dsimp [a]; exact_mod_cast (Nat.le_mul_of_pos_right k (Ė N))
  have ύ : (1:ℝ) ≤ k := by exact_mod_cast ϒ
  have ώ : b-a=N := by dsimp [a,b]; push_cast; ring
  have ϐ : (0:ℝ) < N := by exact_mod_cast Ė N
  have hab' : a ≤ b := by linarith
  have var (x : ℝ) (ϊ : x ∈ Icc a b) : ‖F x - F b‖ ≤ (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
    apply (ļ3 t (ύ.trans (ϋ.trans ϊ.1)) ϊ.2 (ń0 t Ϗ).le (ł9 t Ϗ)).trans
    apply Ġ (ă (by linarith [ϊ.1]) (by positivity))
      (č (by positivity) (ϋ.trans ϊ.1) (by norm_num)) (Ď (by linarith [ϊ.1]) _) (by positivity)
  let S := ∑ j : ZMod N, χ j
  have H1 : ‖ņ χ k s-S*F b‖ ≤ N*((4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) := by
    unfold ņ; dsimp only [S]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : ZMod N, (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
        apply Ļ; intro j _; rw [← mul_sub,ē]
        apply (į (Ĕ _) (χ.norm_le_one j)).trans
        simpa only [F,ofReal_natCast] using var ((k*N+j.val:ℕ):ℝ) (by
          change _ ≤ _ ∧ _ ≤ _; dsimp [a,b]; exact_mod_cast (show k*N ≤ k*N+j.val ∧ k*N+j.val ≤ (k+1)*N by have := j.val_lt; constructor <;> nlinarith))
      _ = _ := by simp
  have intF : IntervalIntegrable F MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x ϊ; apply (hasDerivAt_ofReal_cpow_const (x:=x) _ _).continuousAt.continuousWithinAt
    · rw [uIcc_of_le hab'] at ϊ; linarith [ϊ.1]
    · intro H; have H' := congrArg Complex.re H; simp at H'; linarith
  have H2 := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=λ x ↦ F b - F x) (C:=(4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) (by
    intro x ϊ; rw [uIoc_of_le hab'] at ϊ; rw [norm_sub_rev]; exact var _ ⟨ϊ.1.le,ϊ.2⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const intF, intervalIntegral.integral_const, ώ,ĸ ϐ] at H2
  have ϓ : (∫ x in a..b, F x) = Ŀ6 N (k+1) s - Ŀ6 N k s := by
    dsimp only [F]; rw [integral_cpow (Or.inr ⟨by intro H; have ό := congrArg Complex.re H; simp at ό; linarith, by rw [uIcc_of_le hab']; intro ό; linarith [ό.1]⟩),sub_div]; simp [Ŀ6,a,b]
  rw [ϓ, Complex.real_smul] at H2
  have he' : ŀ3 χ*(N:ℂ)=S := by dsimp [ŀ3,S]; field_simp [NeZero.ne N]
  calc
    _ = ‖(ņ χ k s-S*F b)+ŀ3 χ*((N:ℂ)*F b-(Ŀ6 N (k+1) s-Ŀ6 N k s))‖ := by congr 1; rw [← he']; ring
    _ ≤ _ := by apply (ĩ _ _).trans; rw [ē]; have ϑ := Ł9 χ; push_cast at H2; nlinarith [į (Ĕ ((N:ℂ)*F b-(Ŀ6 N (k+1) s-Ŀ6 N k s))) ϑ]
lemma Ł1 {N : ℕ} [Ć N] (χ : Ā N)
    {s : ℂ} (ώ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϊ : 1 < s.re) (K m : ℕ) (ϑ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖∑ i ∈ ę m, ņ χ (K+1+i) s‖ ≤ 2*Ľ9+2/‖-s+1‖ := by
  let p := λ i ↦ Ŀ6 N (K+1+i) s
  let f := λ i ↦ ņ χ (K+1+i) s
  let e := λ i ↦ f i-ŀ3 χ*(p (i+1)-p i)
  have err (i : ℕ) : ‖e i‖ ≤ 2*((i+1:ℕ):ℝ)^(-9/8:ℝ) := by
    let y : ℝ := ((K+1+i:ℕ):ℝ)
    have ό : 0 < y := by dsimp [y]; positivity
    have ύ : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ K+1+i)
    have ϒ : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have Ϗ := ķ (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (ϑ.trans ύ) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at Ϗ
    apply (ł6 t χ ώ ϊ (k:=K+1+i) (by omega)).trans
    change 2*(4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ = 2*(((4+|t|)*(N:ℝ)^2)*y^(-5/4:ℝ)) := by ring
      _ ≤ 2*(y^(1/8:ℝ)*y^(-5/4:ℝ)) := by gcongr
      _ = 2*y^(-9/8:ℝ) := by rw [← ď ό]; norm_num
      _ ≤ _ := ă (č (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ K+1+i)) (by norm_num)) (by norm_num)
  have ϐ : ‖∑ i ∈ ę m, e i‖ ≤ 2*Ľ9 := by
    apply (norm_sum_le _ _).trans; apply (Ļ (λ i _ ↦ err i)).trans
    rw [← Finset.mul_sum]; gcongr; exact Ł3.sum_le_tsum _ (by intros; positivity)
  have ϋ (i : ℕ) : ‖p i‖ ≤ 1/‖-s+1‖ := Ń3 (Nat.mul_pos (by omega) (Ė N)) ϊ
  have H : ‖ŀ3 χ*(p m-p 0)‖ ≤ 2/‖-s+1‖ := by
    rw [ē]; apply (į (Ĕ _) (Ł9 χ)).trans
    apply (Ī _ _).trans
    apply (add_le_add (ϋ m) (ϋ 0)).trans_eq; ring
  have eqn : ∑ i ∈ ę m, e i = ∑ i ∈ ę m, f i-ŀ3 χ*(p m-p 0) := by
    dsimp only [e]; rw [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_range_sub]
  change ‖∑ i ∈ ę m, f i‖ ≤ _
  rw [← sub_add_cancel (∑ i ∈ ę m, f i) (ŀ3 χ*(p m-p 0)), ← eqn]
  exact (ĩ _ _).trans (add_le_add ϐ H)
lemma Ł5 {N : ℕ} [Ć N] (χ : Ā N) (ώ : N ≠ 1)
    {s : ℂ} (ϗ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϑ : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 2*C*Ă (Q N t) + 2/‖-s+1‖ := by
  let A := Q N t
  have ϝ : 4 ≤ A := by linarith [Ł2 (N:=N) t, abs_nonneg t]
  have ϔ : 1 ≤ Ă A := ŀ0 t
  have ϙ : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [ĕ (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have ϒ : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ϛ : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have ϐ : (0:ℝ) < K := Ĳ (by positivity) ϒ
  have ό := đ ϐ (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at ό
  have Ϗ := đ (show (0:ℝ) < N by exact_mod_cast Ė N) ϙ
  let U := A^26
  have ϕ : ((K+2:ℕ):ℝ)*N ≤ U := by dsimp [U]; push_cast; rw [pow_succ A 25]; gcongr
  have h : (1-s.re)*Ă U ≤ 1 := by
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Đ (one_le_pow₀ (by linarith)))) (by norm_num)
  let f := λ k ↦ ‖ņ χ k s‖
  have ϊ := first χ ώ (show (N:ℝ) ≤ U by apply le_trans _ ϕ; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, ĕ (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have ϖ : ∑ i ∈ ę K, f (i+1) ≤ Real.exp 1 * (1+Ă K) := by
    calc
      _ ≤ ∑ i ∈ ę K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Ļ; intro i Ϙ
        simpa only [ė, Nat.cast_add, Nat.cast_one] using ł4 χ i (s:=s) (U:=U) (by apply le_trans _ ϕ; gcongr; exact (Finset.mem_range.mp Ϙ).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have Ϛ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K := by
    apply le_trans _ ϒ
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Ł2 t
      _ = _ := by ring
  obtain ⟨ύ,ϓ⟩ := Ť χ ώ ϑ
  rw [ύ,ō,← ϓ.sum_add_tsum_nat_add (K+1)]
  apply (ĩ _ _).trans
  have ϋ := norm_sum_le (ę (K+1)) (λ i ↦ ņ χ i s)
  change _ ≤ ∑ i ∈ ę (K+1), f i at ϋ
  rw [Finset.sum_range_succ' f K] at ϋ; change f 0 ≤ _ at ϊ
  have H := ((summable_nat_add_iff (K+1)).mpr ϓ).tendsto_sum_tsum_nat.norm
  have Ϝ := le_of_tendsto H (Ĝ (λ m ↦ by simpa only [Nat.add_comm _ (K+1)] using Ł1 t χ ϗ ϑ K m Ϛ))
  change _ ≤ 2*C*Ă A + _
  have HC : Real.exp 1 * (2*(1+Ă N)+(1+Ă K)) + 2*Ľ9 ≤ 2*C*Ă A := by
    norm_num only [Nat.cast_ofNat] at ό
    unfold C; have ύ := Real.exp_pos 1
    nlinarith [ă Ϗ ύ.le, ă ό ύ.le,
      ă ϔ (abs_nonneg Ľ9), le_abs_self Ľ9,
      ă ϔ ύ.le]
  linarith
lemma Ń4 {N : ℕ} [Ć N] (χ : Ā N) (ώ : χ ≠ 1)
    {x : ℝ} (ϓ : 0 < x) (ϒ : x ≤ 1) (ϋ : t ≠ 0) :
    ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ 2*C*Ă (Q N (2*t)) + 1/|t| := by
  let s : ℂ := 1+x+2*I*t
  have ϑ : N ≠ 1 := by rintro rfl; exact ώ (Subsingleton.elim _ _)
  have ύ : 1 < s.re := by dsimp [s]; norm_num [add_re,mul_re,mul_im]; linarith
  have ό : s ∈ ball (2+I*(2*t:ℝ):ℂ) (7/4:ℝ) := by
    rw [mem_ball,dist_eq_norm]; have eqn : s-(2+I*(2*t:ℝ)) = ((x-1:ℝ):ℂ) := by dsimp [s]; push_cast; ring
    rw [eqn,norm_real,Ē,abs_of_nonpos (by linarith)]; linarith
  apply (Ł5 (2*t) (χ^2) ϑ ό ύ).trans; apply add_le_add le_rfl
  have ϐ := abs_im_le_norm (-s+1)
  have Ϗ : (-s+1).im = -(2*t) := by dsimp [s]; norm_num [add_im,mul_im,mul_re]
  rw [Ϗ, abs_neg,abs_mul,ĸ (by norm_num : (0:ℝ)<2)] at ϐ
  have ϊ := abs_pos.mpr ϋ
  exact (div_le_div_iff₀ (by linarith : 0 < ‖-s+1‖) ϊ).mpr (by linarith)
lemma Ń6 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    (s : ℂ) (ϊ : |s.re-1| ≤ 1/(52*Ă (Q N s.im))) :
    ‖χ.LFunction s‖ ≤ C*Ă (Q N s.im) ∧
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Ă (Q N s.im))^2 := by
  have e : dist s (1+I*s.im) = |s.re-1| := by
    rw [dist_eq_norm]; have ό : s-(1+I*s.im) = ((s.re-1:ℝ):ℂ) := by apply Complex.ext <;> simp [mul_re,mul_im]
    rw [ό,norm_real,Ē]
  rw [← e] at ϊ
  refine ⟨ŀ1 s.im χ ϋ (ϊ.trans ?_),Ł6 s.im χ ϋ ϊ⟩
  have := ŀ0 (N:=N) s.im
  apply ı (by positivity); linarith

end H
end

section
open Filter LSeries Metric Set Topology ArithmeticFunction
open scoped ComplexOrder
namespace S


def ľ : Ā 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma Š : ľ ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one

lemma ŗ : ľ ≠ 1 := by
  rw [ľ, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  intro ώ
  have ϊ := congrArg (λ chi : MulChar (ZMod 4) ℤ ↦ chi (3 : ℕ)) ώ
  have ό : ZMod.χ₄ (3 : ℕ) = -1 :=
    ZMod.χ₄_nat_three_mod_four (by norm_num)
  rw [ό] at ϊ
  have ύ : IsUnit (3 : ZMod 4) := by decide
  have ϋ : (1 : MulChar (ZMod 4) ℤ) ((3 : ℕ) : ZMod 4) = 1 :=
    MulChar.one_apply ύ
  rw [ϋ] at ϊ
  norm_num at ϊ
lemma î {N : ℕ} [Ć N]
    (ϋ : Ā N) (ϊ : ϋ ≠ 1) : 3 ≤ N := by
  by_contra hN
  have ό : N ≤ 2 := by omega
  interval_cases N
  · exact (NeZero.ne 0) rfl
  · exact ϊ (Subsingleton.elim _ _)
  · apply ϊ
    ext x
    have ύ : x = 1 := Subsingleton.elim _ _
    subst x
    simp
lemma Ű {N : ℕ} [Ć N]
    (ϋ : Ā N) (ό : ϋ ≠ 1) :
    ϋ.primitiveCharacter ≠ 1 := by
  intro ϊ
  apply ό
  rw [← ϋ.changeLevel_primitiveCharacter, ϊ]
  simp
lemma Ž {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϋ : ϊ ^ 2 = 1) :
    ϊ.primitiveCharacter ^ 2 = 1 := by
  apply DirichletCharacter.changeLevel_injective ϊ.conductor_dvd_level
  rw [map_pow, ϊ.changeLevel_primitiveCharacter, ϋ, map_one]
lemma ļ8 {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϋ : ϊ ≠ 1) :
    3 ≤ ϊ.conductor := by
  let _ : Ć ϊ.conductor := ⟨ϊ.conductor_ne_zero⟩
  exact î ϊ.primitiveCharacter
    (Ű ϊ ϋ)
lemma ŧ :
    DirichletCharacter.IsPrimitive ľ := by
  rw [DirichletCharacter.IsPrimitive]
  have ό := ļ8 ľ
    ŗ
  have ϊ := ľ.conductor_dvd_level
  have ϋ : ľ.conductor ≤ 4 :=
    Nat.le_of_dvd (by norm_num) ϊ
  interval_cases ľ.conductor
  · norm_num at ϊ
  · rfl
lemma ó {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1) :
    ą ύ ό ^ 2 = 1 := by
  change (Ħ (Nat.dvd_lcm_left N M) ύ *
      Ħ (Nat.dvd_lcm_right N M) ό) ^ 2 = 1
  rw [mul_pow, ← map_pow, ϋ, map_one, ← map_pow, ϊ, map_one, one_mul]
lemma ŵ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϋ : Ā M)
    (ϐ : DirichletCharacter.IsPrimitive ό)
    (ώ : DirichletCharacter.IsPrimitive ϋ) (ϑ : N ≠ M) :
    ą ό ϋ ≠ 1 := by
  intro ύ
  change Ħ (Nat.dvd_lcm_left N M) ό *
      Ħ (Nat.dvd_lcm_right N M) ϋ = 1 at ύ
  have Ϗ : Ħ (Nat.dvd_lcm_left N M) ό =
      (Ħ (Nat.dvd_lcm_right N M) ϋ)⁻¹ :=
    eq_inv_of_mul_eq_one_left ύ
  have ϊ := congrArg DirichletCharacter.conductor Ϗ
  rw [DirichletCharacter.conductor_changeLevel,
    DirichletCharacter.conductor_inv,
    DirichletCharacter.conductor_changeLevel,
    ϐ, ώ] at ϊ
  exact ϑ ϊ
lemma ŝ {N : ℕ} (χ : Ā N)
    (ϊ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr ϊ n
def Ì {N : ℕ} [Ć N]
    (ϊ : Ā N) (s : ℝ) : ℂ :=
  ∏ p ∈ N.primeFactors,
    (1 - ϊ.primitiveCharacter p * (p : ℂ) ^ (-(s : ℂ)))
lemma Ľ3 {N : ℕ} [Ć N]
    (ώ : Ā N) (ϋ : ώ ^ 2 = 1)
    {s : ℝ} (ϑ : 0 < s) : 0 < Ì ώ s := by
  rw [Ì]
  apply Finset.prod_pos
  intro p ϒ
  have ύ : p.Prime := Nat.prime_of_mem_primeFactors ϒ
  have ϐ : (1 : ℝ) < p := by exact_mod_cast ύ.one_lt
  have ϊ : (0 : ℝ) ≤ p := by positivity
  have Ϗ : 0 < (p : ℝ) ^ (-s) := ċ (by positivity) _
  have ό : (p : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg ϐ (neg_neg_of_pos ϑ)
  rcases ŝ ώ.primitiveCharacter
      (Ž ώ ϋ) p with hzero | hone | hneg
  · simp [hzero]
  · rw [hone, one_mul, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ p, ← Complex.ofReal_cpow ϊ (-s),
      ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.zero_lt_real.mpr (sub_pos.mpr ό)
  · rw [hneg, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ p, ← Complex.ofReal_cpow ϊ (-s)]
    convert Complex.zero_lt_real.mpr (show 0 < 1 + (p : ℝ) ^ (-s) by positivity) using 1
    norm_num [Complex.ofReal_add]
lemma ë {N : ℕ} [Ć N]
    (ϊ : Ā N) [Ć ϊ.conductor]
    (ύ : ϊ ≠ 1) {s : ℝ} :
    ϊ.LFunction s =
      ϊ.primitiveCharacter.LFunction s * Ì ϊ s := by
  have ό := Ű ϊ ύ
  have ϋ := DirichletCharacter.LFunction_changeLevel ϊ.conductor_dvd_level
    ϊ.primitiveCharacter (s := (s : ℂ)) (.inl ό)
  rw [ϊ.changeLevel_primitiveCharacter] at ϋ
  exact ϋ
lemma Ũ {N : ℕ} [Ć N]
    (ϊ : Ā N) (ώ : ϊ ^ 2 = 1)
    {x : ℝ} (Ϗ : 1 < x) : (ϊ.LFunction x).im = 0 := by
  rw [Ċ ϊ (by simpa using Ϗ)]
  rw [LSeries, Complex.im_tsum (ϊ.LSeriesSummable_of_one_lt_re (by simpa using Ϗ))]
  convert tsum_zero with n
  rcases eq_or_ne n 0 with rfl | ϐ
  · simp
  · rw [LSeries.term_of_ne_zero ϐ]
    rcases ŝ ϊ ώ n with ϋ | ό | ύ
    · simp [ϋ]
    · rw [ό, ← Ğ, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
    · rw [ύ, ← Ğ, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
lemma Ů {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϑ : ϊ ^ 2 = 1) (ϋ : ϊ ≠ 1) :
    (ϊ.LFunction 1).im = 0 := by
  let f : ℝ → ℝ := λ x ↦ (ϊ.LFunction x).im
  have Ϗ : ContinuousAt ϊ.LFunction (1 : ℂ) :=
    (ϊ.differentiableAt_LFunction 1 (.inr ϋ)).continuousAt
  have ώ : ContinuousAt (λ x : ℝ ↦ ϊ.LFunction x) 1 :=
    Ϗ.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  have ύ : ContinuousAt f 1 :=
    Complex.continuous_im.continuousAt.comp' ώ
  have ό : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds (f 1)) :=
    ύ.mono_left inf_le_left
  have ϐ : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x ϒ
    exact (Ũ ϊ ϑ ϒ).symm
  exact tendsto_nhds_unique ό ϐ
lemma Ţ {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϖ : ϊ ^ 2 = 1) (ϋ : ϊ ≠ 1) :
    0 < (ϊ.LFunction 1).re := by
  have ϛ : LSeries.abscissaOfAbsConv (ϊ ·) < ⊤ := by
    rw [DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne N) ϊ]
    exact EReal.coe_lt_top 1
  have ϑ : Tendsto (λ x : ℝ ↦ LSeries (ϊ ·) x) atTop (nhds 1) := by
    simpa using LSeries.tendsto_atTop ϛ
  have ϡ : Tendsto (λ x : ℝ ↦ ϊ.LFunction x) atTop (nhds 1) := by
    apply ϑ.congr'
    filter_upwards [eventually_gt_atTop 1] with x Ϡ
    exact (Ċ ϊ (by simpa using Ϡ)).symm
  have Ϝ : Tendsto (λ x : ℝ ↦ (ϊ.LFunction x).re) atTop (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp ϡ using 1 <;>
      simp [Function.comp_def]
  have ό : ∀ᶠ x : ℝ in atTop, 0 < (ϊ.LFunction x).re :=
    Ϝ (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨X, ϗ, Ϙ⟩ :=
    (ό.and (eventually_gt_atTop (a := (1 : ℝ)))).exists
  by_contra hnot
  have Ϗ := Ů ϊ ϖ ϋ
  have ώ : (ϊ.LFunction 1).re ≠ 0 := by
    intro ϒ
    apply ϊ.LFunction_apply_one_ne_zero ϋ
    apply Complex.ext
    · simpa using ϒ
    · simpa using Ϗ
  have ύ : (ϊ.LFunction 1).re < 0 :=
    lt_of_le_of_ne (le_of_not_gt hnot) ώ
  let f : ℝ → ℝ := λ x ↦ (ϊ.LFunction x).re
  have ϓ : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ϕ : ContinuousAt ϊ.LFunction (x : ℂ) :=
      (ϊ.differentiable_LFunction ϋ).continuous.continuousAt
    have ϔ : ContinuousAt (λ y : ℝ ↦ ϊ.LFunction y) x :=
      ϕ.comp_of_eq Complex.continuous_ofReal.continuousAt rfl
    exact Complex.continuous_re.continuousAt.comp' ϔ
  have ϐ : 0 ∈ Icc (f 1) (f X) := ⟨ύ.le, ϗ.le⟩
  obtain ⟨y, ϟ, ϝ⟩ := intermediate_value_Icc Ϙ.le ϓ.continuousOn ϐ
  have Ϛ : (ϊ.LFunction y).im = 0 := by
    rcases ϟ.1.eq_or_lt with rfl | ϙ
    · exact Ϗ
    · exact Ũ ϊ ϖ ϙ
  have Ϟ : ϊ.LFunction y = 0 := by
    apply Complex.ext
    · simpa [f] using ϝ
    · simpa using Ϛ
  exact ϊ.LFunction_ne_zero_of_one_le_re (.inl ϋ) (by simpa using ϟ.1) Ϟ
lemma ù {N : ℕ} [Ć N]
    (ϋ : Ā N) (ό : ϋ ^ 2 = 1) (ϊ : ϋ ≠ 1) :
    ‖ϋ.LFunction 1‖ = (ϋ.LFunction 1).re := by
  have ώ := Ů ϋ ό ϊ
  have ύ := Ţ ϋ ό ϊ
  rw [Complex.norm_def, Complex.normSq_apply, ώ]
  norm_num [← pow_two, Real.sqrt_sq_eq_abs, ĸ ύ]
abbrev ű (N : ℕ) :=
  Σ M : Fin (N + 1), Ā M.val

def ů (ϊ : ℝ) {N : ℕ}
    (entry : ű N) : ℝ := by
  classical
  exact if hlevel : 0 < entry.1.val then
      let _ : Ć entry.1.val := ⟨hlevel.ne'⟩
      if hquadratic : entry.2 ^ 2 = 1 ∧ Ne entry.2 1 then
        (entry.2.LFunction 1).re * (entry.1.val : ℝ) ^ ϊ
      else
        1
    else
      1
lemma Ŀ8 (ϊ : ℝ) {N : ℕ}
    (entry : ű N) :
    0 < ů ϊ entry := by
  classical
  rw [ů]
  split
  · next hlevel =>
      let _ : Ć entry.1.val := ⟨hlevel.ne'⟩
      split
      · next hquadratic =>
          have ϋ : (0 : ℝ) < (entry.1.val : ℕ) := by
            exact_mod_cast hlevel
          exact mul_pos
            (Ţ entry.2 hquadratic.1 hquadratic.2)
            (ċ ϋ ϊ)
      · norm_num
  · norm_num
def Ş (ϊ : ℝ) (N : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (ű N)).image
    (ů ϊ)
lemma ß (ϊ : ℝ) (N : ℕ) :
    (Ş ϊ N).Nonempty := by
  classical
  unfold Ş
  exact Finset.image_nonempty.mpr Finset.univ_nonempty
def ş (ϊ : ℝ) (N : ℕ) : ℝ :=
  (Ş ϊ N).min' (ß ϊ N)
lemma ľ6 (ϊ : ℝ) (N : ℕ) :
    0 < ş ϊ N := by
  classical
  have ό := Finset.min'_mem (Ş ϊ N)
    (ß ϊ N)
  unfold Ş at ό
  obtain ⟨entry, _, ϋ⟩ := Finset.mem_image.mp ό
  unfold ş
  unfold Ş
  rw [← ϋ]
  exact Ŀ8 ϊ entry
lemma Ľ1 {ϊ : ℝ} {N M : ℕ}
    [Ć M] (ϖ : M ≤ N) (ϗ : 3 ≤ M)
    (Ϗ : Ā M) (ώ : Ϗ ^ 2 = 1)
    (ϕ : Ne Ϗ 1) :
    ş ϊ N * (M : ℝ) ^ (-ϊ) ≤
      (Ϗ.LFunction 1).re := by
  classical
  let ό : Fin (N + 1) := ⟨M, Nat.lt_succ_of_le ϖ⟩
  let entry : ű N := ⟨ό, Ϗ⟩
  have ϓ : 0 < ό.val := by
    dsimp [ό]
    omega
  have ύ : ů ϊ entry =
      (Ϗ.LFunction 1).re * (M : ℝ) ^ ϊ := by
    rw [ů]
    simp [entry, ό, ϓ, ώ, ϕ]
  have ϐ : ů ϊ entry ∈ Ş ϊ N := by
    rw [Ş]
    exact Finset.mem_image.mpr ⟨entry, Finset.mem_univ _, rfl⟩
  have ϋ : ş ϊ N ≤ ů ϊ entry := by
    exact Finset.min'_le _ _ ϐ
  rw [ύ] at ϋ
  have ϑ : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ϔ : (0 : ℝ) < M := by exact_mod_cast Ė M
  have ϒ := Ą ϋ
    (Ď ϑ (-ϊ))
  calc
    ş ϊ N * (M : ℝ) ^ (-ϊ) ≤
        ((Ϗ.LFunction 1).re * (M : ℝ) ^ ϊ) *
          (M : ℝ) ^ (-ϊ) := ϒ
    _ = (Ϗ.LFunction 1).re := by
      rw [mul_assoc, ← ď ϔ]
      norm_num
def Í (ϊ : ℝ) (D : ℕ) : ℝ :=
  max (7 / 8) (1 - ϊ / (2 * ((D : ℝ) + 1)))
lemma í (ϊ : ℝ) (D : ℕ) :
    7 / 8 ≤ Í ϊ D :=
  le_max_left _ _
lemma Ľ8 {ϊ : ℝ} (ό : 0 < ϊ)
    (D : ℕ) : Í ϊ D < 1 := by
  apply max_lt
  · norm_num
  · have ϋ : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have : 0 < ϊ / (2 * ((D : ℝ) + 1)) := div_pos ό ϋ
    linarith
lemma ľ3 {ϊ s : ℝ} (ϋ : 0 < ϊ)
    (D : ℕ) (ϓ : Í ϊ D ≤ s) :
    (D : ℝ) * (1 - s) + ϊ / 2 ≤ ϊ := by
  have ό : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have ώ : 0 < (D : ℝ) + 1 := by positivity
  have ϒ : 1 - ϊ / (2 * ((D : ℝ) + 1)) ≤ s :=
    (le_max_right (7 / 8) (1 - ϊ / (2 * ((D : ℝ) + 1)))).trans ϓ
  have Ϗ : 1 - s ≤ ϊ / (2 * ((D : ℝ) + 1)) := by linarith
  have ϐ : (D : ℝ) * (1 - s) ≤
      (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) :=
    ă Ϗ ό
  have ύ : (D : ℝ) / ((D : ℝ) + 1) ≤ 1 :=
    (div_le_one ώ).2 (by linarith)
  have ϑ : (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) ≤ ϊ / 2 := by
    calc
      (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) =
          (ϊ / 2) * ((D : ℝ) / ((D : ℝ) + 1)) := by
        field_simp
      _ ≤ ϊ / 2 :=
        İ (div_nonneg ϋ.le zero_le_two) ύ
  linarith
def Ŝ : Set ℂ := sphere 2 (3 / 2 : ℝ)

lemma š {s : ℂ}
    (ύ : s ∈ Ŝ) : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
  have ϋ : dist s (2 : ℂ) = (3 / 2 : ℝ) := by
    simpa only [Ŝ, mem_sphere] using ύ
  have ϊ : dist s (2 : ℂ) ≤ dist s (1 : ℂ) + dist (1 : ℂ) (2 : ℂ) :=
    dist_triangle _ _ _
  rw [ϋ] at ϊ
  simp only [Complex.dist_eq] at ϊ
  norm_num at ϊ
  have ό : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  try rw [ό] at ϊ
  linarith
lemma å {s : ℂ} (ϋ : s ∈ Ŝ) : s ≠ 1 := by
  intro h
  subst s
  have ϊ := š ϋ
  norm_num at ϊ
def Ō : Set ℂ := ball 2 (7 / 4 : ℝ)

lemma Ü :
    ∀ {s : ℂ}, s ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ) → s ∈ Ō := by
  intro s ϊ
  rw [Metric.mem_sphere] at ϊ
  rw [Ō, mem_ball, ϊ]
  norm_num
abbrev Ö {N : ℕ} [Ć N] := @H.ņ N _
abbrev ÿ {N : ℕ} [Ć N] := @H.ō N _
abbrev Ż (N k : ℕ) : ℝ := H.ś 0 N k

lemma Ë (N : ℕ) :
    Summable (Ż N) := H.Ŭ 0 N

lemma Ñ {N : ℕ} [Ć N] (χ : Ā N) (ϊ : χ ≠ 1)
    (k : ℕ) {s : ℂ} (ϋ : s ∈ Ō) :
    ‖Ö χ k s‖ ≤ Ż N k :=
  H.ż 0 χ ϊ k (by simpa [Ō] using ϋ)
lemma Æ {N : ℕ} [Ć N] (χ : Ā N)
    (ϊ : χ ≠ 1) {s : ℂ} (ϋ : s ∈ Ō) :
    χ.LFunction s = ÿ χ s :=
  H.Ç 0 χ ϊ (by simpa [Ō] using ϋ)
def ł : ℝ := 3 * H.C

lemma ų : 0 < ł := by
  unfold ł H.C
  have := Real.exp_pos 1
  have := abs_nonneg H.Ľ9
  linarith

lemma æ {N : ℕ} [Ć N]
    (χ : Ā N) (ό : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ ł * (1 + Ă N) := by
  have ϐ := H.ŀ1 0 χ ό (s := 1) (by
    simp only [Complex.ofReal_zero, mul_zero, add_zero, dist_self]
    have := H.ŀ0 (N := N) 0
    positivity)
  have ώ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have ύ : H.Q N 0 ≤ 4 * N := by unfold H.Q; simp; linarith
  have ϊ : Ă (H.Q N 0) ≤ 3 * (1 + Ă N) := by
    have ϋ := đ (by unfold H.Q; positivity) ύ
    rw [ĺ (by norm_num) (by positivity)] at ϋ
    have ϑ : Ă 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by norm_num)
    linarith [Đ ώ]
  have Ϗ : 0 ≤ H.C := by unfold H.C; positivity
  calc ‖χ.LFunction 1‖ ≤ H.C * Ă (H.Q N 0) := ϐ
    _ ≤ H.C * (3 * (1 + Ă N)) := ă ϊ Ϗ
    _ = ł * (1 + Ă N) := by unfold ł; ring
def Ľ : ℝ :=
  1 + ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma Â : 0 < Ľ := by
  have ϊ : 0 ≤ ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) :=
    tsum_nonneg λ k ↦ by positivity
  unfold Ľ; linarith
lemma Ŏ {N : ℕ} [Ć N]
    (χ : Ā N) (ό : χ ≠ 1) {s : ℂ} (ύ : s ∈ Ō) :
    ‖χ.LFunction s‖ ≤ Ľ * (N : ℝ) ^ 2 := by
  rw [Æ χ ό ύ]
  have ϊ := Ë N
  have ϋ : Summable (λ k : ℕ ↦ ‖Ö χ k s‖) :=
    ϊ.of_nonneg_of_le (λ _ ↦ Ĕ _) (λ k ↦ Ñ χ ό k ύ)
  refine (norm_tsum_le_tsum_norm ϋ).trans ((ϋ.tsum_le_tsum (λ k ↦ Ñ χ ό k ύ) ϊ).trans ?_)
  have heq : (∑' k : ℕ, Ż N k) =
      (N : ℝ) ^ 2 * ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr λ k ↦ ?_
    unfold Ż H.ś
    simp only [abs_zero, add_zero]; ring
  rw [heq]
  have ώ : (∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) ≤ Ľ := by
    unfold Ľ; linarith
  calc _ ≤ (N : ℝ) ^ 2 * Ľ := ă ώ (by positivity)
    _ = Ľ * (N : ℝ) ^ 2 := mul_comm _ _
lemma ž {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ Ľ * (N : ℝ) ^ 2 :=
  Ŏ χ ϊ (by rw [Ō, mem_ball]; norm_num [Complex.dist_eq])
lemma ŕ (f g : Ĩ ℂ)
    {p r : ℕ} (ϊ : p.Prime) :
    (f * g) (p ^ r) = ∑ i ∈ ę (r + 1), f (p ^ i) * g (p ^ (r - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (λ x y ↦ f x * g y),
    Nat.sum_divisors_prime_pow ϊ]
  apply Finset.sum_congr rfl
  intro i ϋ
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp ϋ)) ϊ.pos]
def ń {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) : Ĩ ℂ :=
  ć λ n ↦ χ n * ψ n

lemma è (f : ℕ → ℂ) {n : ℕ} (ϊ : n ≠ 0) :
    ć f n = f n := by
  simp [toArithmeticFunction, ϊ]
lemma Ý {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    (ń χ ψ).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, λ {m n} hm hn _ ↦ ?_⟩
  · simp [ń, toArithmeticFunction]
  · simp [ń, toArithmeticFunction, hm, hn, map_mul]
    ring

lemma ľ1 {p i : ℕ} (ϊ : p.Prime) :
    (ArithmeticFunction.zeta : Ĩ ℂ) (p ^ i) = 1 := by
  simp [ϊ.ne_zero]
lemma Ŵ {N : ℕ} (χ : Ā N)
    {p i : ℕ} (ϊ : p.Prime) :
    ć (χ ·) (p ^ i) = (χ p) ^ i := by
  rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero i ϊ.ne_zero), Nat.cast_pow,
    map_pow]
lemma Å {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p i : ℕ} (ϋ : p.Prime) :
    ń χ ψ (p ^ i) = (χ p * ψ p) ^ i := by
  have ϊ : p ^ i ≠ 0 := pow_ne_zero i ϋ.ne_zero
  rw [ń, è _ ϊ]
  simp only [Nat.cast_pow, map_pow, mul_pow]
def Ŀ {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) : Ĩ ℂ :=
  ArithmeticFunction.zeta * ć (χ ·) * ć (ψ ·) *
    ń χ ψ

lemma ŭ {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    (Ŀ χ ψ).IsMultiplicative := by
  exact (((isMultiplicative_zeta.natCast.mul χ.isMultiplicative_toArithmeticFunction).mul
    ψ.isMultiplicative_toArithmeticFunction).mul (Ý χ ψ))

lemma ö {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ =
      ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (χ ·)) *
        (ć (ψ ·) * ń χ ψ) := by
  rw [Ŀ, mul_assoc]

lemma Ź {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ =
      ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (ψ ·)) *
        (ć (χ ·) * ń χ ψ) := by
  rw [Ŀ]
  ring

def Ń (a b : ℂ) (r : ℕ) : ℂ :=
  ∑ i ∈ ę (r + 1), a ^ i * b ^ (r - i)

lemma Ő
    (f g : Ĩ ℂ) (a b : ℂ) {p r : ℕ} (ϊ : p.Prime)
    (ό : ∀ i : ℕ, f (p ^ i) = a ^ i) (ϋ : ∀ i : ℕ, g (p ^ i) = b ^ i) :
    (f * g) (p ^ r) = Ń a b r := by
  rw [ŕ f g ϊ, Ń]
  apply Finset.sum_congr rfl
  intro i _
  rw [ό, ϋ]
lemma ç (a b : ℂ) (r : ℕ) :
    Ń a b r = Ń b a r := by
  simpa [Ń] using (Commute.all a b).geom_sum₂_comm (r + 1)

lemma ê (b : ℂ) (r : ℕ) :
    Ń 1 b r = ∑ i ∈ ę (r + 1), b ^ i := by
  calc
    Ń 1 b r = Ń b 1 r :=
      ç 1 b r
    _ = ∑ i ∈ ę (r + 1), b ^ i := by
      simp [Ń]

lemma Ŋ (b : ℂ)
    (ϊ : b = 0 ∨ b = 1 ∨ b = -1) (r : ℕ) :
    0 ≤ Ń 1 b r := by
  rw [ê]
  rcases ϊ with rfl | rfl | rfl
  · simp [zero_geom_sum]
  · simp only [one_geom_sum]
    exact_mod_cast Nat.zero_le (r + 1)
  · rw [neg_one_geom_sum]
    split_ifs <;> simp
lemma é (a : ℂ)
    (ϊ : a = 0 ∨ a = 1 ∨ a = -1) (r : ℕ) :
    0 ≤ Ń a 1 r := by
  rw [ç]
  exact Ŋ a ϊ r
lemma ſ (r : ℕ) :
    0 ≤ Ń 0 0 r := by
  cases r with
  | zero => simp [Ń]
  | succ r =>
      rw [Ń]
      apply Finset.sum_nonneg
      intro i ϋ
      rcases eq_or_ne i 0 with rfl | ϊ
      · simp
      · simp [zero_pow ϊ]
lemma ŷ {N : ℕ} (χ : Ā N)
    {p r : ℕ} (ϊ : p.Prime) :
    ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (χ ·))
        (p ^ r) = Ń 1 (χ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ by simpa using ľ1 ϊ)
    (λ _ ↦ Ŵ χ ϊ)
lemma Ù {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p r : ℕ} (ϊ : p.Prime) :
    (ć (χ ·) * ń χ ψ) (p ^ r) =
      Ń (χ p) (χ p * ψ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ Ŵ χ ϊ)
    (λ _ ↦ Å χ ψ ϊ)
lemma ò {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p r : ℕ} (ϊ : p.Prime) :
    (ć (ψ ·) * ń χ ψ) (p ^ r) =
      Ń (ψ p) (χ p * ψ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ Ŵ ψ ϊ)
    (λ _ ↦ Å χ ψ ϊ)
lemma Ú {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    (Ϗ : χ ^ 2 = 1) (ύ : ψ ^ 2 = 1) {p r : ℕ} (ό : p.Prime) :
    0 ≤ Ŀ χ ψ (p ^ r) := by
  rcases ŝ χ Ϗ p with ϊ | ϊ | ϊ
  · rw [Ź,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ ψ ό]
      exact Ŋ _ (ŝ ψ ύ p) i
    · rw [Ù χ ψ ό, ϊ, zero_mul]
      exact ſ (r - i)
  · rw [Ź,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ ψ ό]
      exact Ŋ _ (ŝ ψ ύ p) i
    · rw [Ù χ ψ ό, ϊ, one_mul]
      exact Ŋ _ (ŝ ψ ύ p) (r - i)
  · rw [ö,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ χ ό, ϊ]
      exact Ŋ (-1) (Or.inr (Or.inr rfl)) i
    · rw [ò χ ψ ό, ϊ]
      rcases ŝ ψ ύ p with ϋ | ϋ | ϋ
      · rw [ϋ]
        norm_num
        exact ſ (r - i)
      · rw [ϋ]
        norm_num
        exact Ŋ (-1) (Or.inr (Or.inr rfl)) (r - i)
      · rw [ϋ]
        norm_num
        exact é (-1) (Or.inr (Or.inr rfl)) (r - i)
lemma Ê {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    (ϋ : χ ^ 2 = 1) (ϊ : ψ ^ 2 = 1) (n : ℕ) :
    0 ≤ Ŀ χ ψ n := by
  rcases eq_or_ne n 0 with rfl | ό
  · simp only [ArithmeticFunction.map_zero, le_refl]
  · simpa only [(ŭ χ ψ).multiplicative_factorization
      _ ό] using!
      Finset.prod_nonneg λ p hp ↦
        Ú χ ψ ϋ ϊ
          (Nat.prime_of_mem_primeFactors hp)
lemma ļ4 {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ 1 = 1 :=
  (ŭ χ ψ).map_one

lemma ľ7 {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) (n : ℕ) :
    ą χ ψ n = χ n * ψ n := by
  unfold ą DirichletCharacter.mul; rw [MulChar.mul_apply]
  by_cases ϒ : n.Coprime N
  · by_cases ϓ : n.Coprime M
    · have ό : n.Coprime (N.lcm M) :=
        Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul N M) (ϒ.mul_right ϓ)
      have ϊ : IsCoprime (n : ℤ) (N.lcm M) :=
        Nat.isCoprime_iff_coprime.mpr ό
      have Ϗ :
          Ħ (Nat.dvd_lcm_left N M) χ n = χ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ _ ϊ
      have ώ :
          Ħ (Nat.dvd_lcm_right N M) ψ n = ψ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ _ ϊ
      rw [Ϗ, ώ]
    · have ό : ¬n.Coprime (N.lcm M) := λ h ↦
        ϓ (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_right N M) h)
      have ϊ : ¬IsCoprime (n : ℤ) (N.lcm M) := λ h ↦
        ό (Nat.isCoprime_iff_coprime.mp h)
      have ϑ : ¬IsCoprime (n : ℤ) M := λ h ↦
        ϓ (Nat.isCoprime_iff_coprime.mp h)
      have ϋ :
          Ħ (Nat.dvd_lcm_right N M) ψ n = 0 := by
        simpa using (ĵ _ _).mpr ϊ
      have ύ : ψ n = 0 := by
        simpa using (ĵ _ _).mpr ϑ
      rw [ϋ, ύ, mul_zero, mul_zero]
  · have ό : ¬n.Coprime (N.lcm M) := λ h ↦
      ϒ (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_left N M) h)
    have ϊ : ¬IsCoprime (n : ℤ) (N.lcm M) := λ h ↦
      ό (Nat.isCoprime_iff_coprime.mp h)
    have ϐ : ¬IsCoprime (n : ℤ) N := λ h ↦
      ϒ (Nat.isCoprime_iff_coprime.mp h)
    have ϋ :
        Ħ (Nat.dvd_lcm_left N M) χ n = 0 := by
      simpa using (ĵ _ _).mpr ϊ
    have ύ : χ n = 0 := by
      simpa using (ĵ _ _).mpr ϐ
    rw [ϋ, ύ, zero_mul, zero_mul]
lemma À {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    ń χ ψ =
      ć (ą χ ψ ·) := by
  rw [ń]
  apply toArithmeticFunction_congr
  intro n _
  exact (ľ7 χ ψ n).symm

lemma ŏ {N : ℕ}
    (χ : Ā N) {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (ć (χ ·)) s := by
  exact (LSeriesSummable_congr s λ hn ↦
    (χ.apply_eq_toArithmeticFunction_apply hn).symm).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ ϊ)
lemma Ŷ {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (ń χ ψ) s := by
  rw [À]
  exact ŏ (ą χ ψ) ϊ
lemma Ų {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (Ŀ χ ψ) s := by
  rw [Ŀ]
  exact ĥ
    (ĥ
      (ĥ
        (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ϊ)
        (ŏ χ ϊ))
      (ŏ ψ ϊ))
    (Ŷ χ ψ ϊ)
lemma ř {N : ℕ} [Ć N]
    (χ : Ā N) {s : ℂ} (ϊ : 1 < s.re) :
    LSeries (ć (χ ·)) s = χ.LFunction s := by
  rw [LSeries_congr (λ hn ↦ (χ.apply_eq_toArithmeticFunction_apply hn).symm) s]
  exact (Ċ χ ϊ).symm
lemma Õ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeries (ń χ ψ) s =
      (ą χ ψ).LFunction s := by
  rw [À]
  exact ř (ą χ ψ) ϊ
lemma ľ2 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϋ : 1 < s.re) :
    LSeries (Ŀ χ ψ) s =
      riemannZeta s * χ.LFunction s * ψ.LFunction s *
        (ą χ ψ).LFunction s := by
  have ϊ : LSeriesSummable (ArithmeticFunction.zeta : Ĩ ℂ) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ϋ
  have ύ := ŏ χ ϋ
  have ώ := ŏ ψ ϋ
  have ό := Ŷ χ ψ ϋ
  rw [Ŀ,
    ArithmeticFunction.LSeries_mul'
      (ĥ
        (ĥ ϊ ύ) ώ) ό,
    ArithmeticFunction.LSeries_mul'
      (ĥ ϊ ύ) ώ,
    ArithmeticFunction.LSeries_mul' ϊ ύ,
    ř χ ϋ,
    ř ψ ϋ,
    Õ χ ψ ϋ]
  simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta ϋ,
    ← ArithmeticFunction.natCoe_apply]
def Ŕ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M) (s : ℂ) : ℂ :=
  χ.LFunction s * ψ.LFunction s * (ą χ ψ).LFunction s

def ļ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M) : ℂ :=
  χ.LFunction 1 * ψ.LFunction 1 * (ą χ ψ).LFunction 1

lemma Ø {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ό : χ ≠ 1) (ϋ : ψ ≠ 1) (ϊ : ą χ ψ ≠ 1) :
    Differentiable ℂ (Ŕ χ ψ) := by
  exact ((ĉ ό).mul
    (ĉ ϋ)).mul
      (ĉ ϊ)
lemma ŀ2 {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M) :
    Ŕ χ ψ 1 = ļ χ ψ :=
  rfl

def Ņ : ℝ := Ľ ^ 3

lemma Ô : 0 < Ņ := by
  rw [Ņ]
  exact pow_pos Â 3

lemma Ľ0 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ϕ : χ ≠ 1) (ϔ : ψ ≠ 1) (ώ : ą χ ψ ≠ 1) :
    ‖ļ χ ψ‖ ≤
      Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have ϒ := ž χ ϕ
  have ϐ := ž ψ ϔ
  have ύ := ž (ą χ ψ) ώ
  have Ϗ : 0 ≤ Ľ := Â.le
  have ό : 0 < N * M := Nat.mul_pos (Ė N) (Ė M)
  have ϊ : N.lcm M ≤ N * M := Nat.le_of_dvd ό (Nat.lcm_dvd_mul N M)
  have ϓ : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast ϊ
  have ϋ : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [ļ, ē, ē]
  calc
    ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ * ‖(ą χ ψ).LFunction 1‖
        ≤ (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) *
              (Ľ * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have ϑ : ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ ≤
          (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) := by
        exact Ġ ϒ ϐ (Ĕ _) (ĕ Ϗ (sq_nonneg _))
      exact Ġ ϑ ύ (Ĕ _) (ĕ
        (ĕ Ϗ (sq_nonneg _)) (ĕ Ϗ (sq_nonneg _)))
    _ = Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact ă ϋ
        (ĕ (pow_nonneg Ϗ _) (sq_nonneg _))
    _ = Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [Ņ]
      ring
lemma Ŀ1 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ϖ : χ ≠ 1) (ϕ : ψ ≠ 1) (Ϗ : ą χ ψ ≠ 1)
    {s : ℂ} (ϗ : s ∈ Ŝ) :
    ‖Ŕ χ ψ s‖ ≤
      Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have ϊ := Ü ϗ
  have ϓ := Ŏ χ ϖ ϊ
  have ϑ := Ŏ ψ ϕ ϊ
  have ώ := Ŏ
    (ą χ ψ) Ϗ ϊ
  have ϐ : 0 ≤ Ľ := Â.le
  have ύ : 0 < N * M := Nat.mul_pos (Ė N) (Ė M)
  have ϋ : N.lcm M ≤ N * M := Nat.le_of_dvd ύ (Nat.lcm_dvd_mul N M)
  have ϔ : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast ϋ
  have ό : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [Ŕ, ē, ē]
  calc
    ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ * ‖(ą χ ψ).LFunction s‖
        ≤ (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) *
              (Ľ * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have ϒ : ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ ≤
          (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) := by
        exact Ġ ϓ ϑ (Ĕ _) (ĕ ϐ (sq_nonneg _))
      exact Ġ ϒ ώ (Ĕ _) (ĕ
        (ĕ ϐ (sq_nonneg _)) (ĕ ϐ (sq_nonneg _)))
    _ = Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact ă ό
        (ĕ (pow_nonneg ϐ _) (sq_nonneg _))
    _ = Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [Ņ]
      ring
lemma Ò : Differentiable ℂ riemannZeta₀ :=
  differentiable_riemannZeta₀

lemma Ã {s : ℂ} (ϊ : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s :=
  riemannZeta_eq_inv_sub_add ϊ
lemma ñ :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ŝ, ‖riemannZeta₀ s‖ ≤ C := by
  obtain ⟨M, ϋ⟩ := (isCompact_sphere (2 : ℂ) (3 / 2 : ℝ)).bddAbove_image
    Ò.continuous.norm.continuousOn
  refine ⟨max 1 M, Ĳ zero_lt_one (le_max_left _ _), ?_⟩
  intro s ϊ
  exact (ϋ (mem_image_of_mem _ ϊ)).trans (le_max_right _ _)
lemma ļ1 :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ŝ, ‖riemannZeta s‖ ≤ C := by
  obtain ⟨C, Ϗ, ϊ⟩ := ñ
  refine ⟨2 + C, by linarith, ?_⟩
  intro s ώ
  have ό := š ώ
  have ϋ : 0 < ‖s - 1‖ := Ĳ (by norm_num) ό
  have ύ : ‖(s - 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ ϋ]
      linarith
    simpa using this
  rw [Ã (å ώ)]
  exact (ĩ _ _).trans ((add_le_add ύ (ϊ s ώ)).trans_eq (by ring))
def Ś (f : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  Function.update (λ z ↦ (f z - f c) / (z - c)) c (deriv f c)

lemma Ä (f : ℂ → ℂ) {c z : ℂ} (ϊ : z ≠ c) :
    Ś f c z = (f z - f c) / (z - c) := by
  rw [Ś, Function.update_of_ne ϊ]
lemma Ŧ (f : ℂ → ℂ) {c z : ℂ}
    (ώ : Differentiable ℂ f) (ό : z ≠ c) :
    DifferentiableAt ℂ (Ś f c) z := by
  apply DifferentiableAt.congr_of_eventuallyEq
  · have ϊ : DifferentiableAt ℂ (λ _ : ℂ ↦ f c) z := by fun_prop
    have ϋ : DifferentiableAt ℂ (λ w : ℂ ↦ w - c) z := by fun_prop
    exact ((ώ z).sub ϊ).div ϋ (sub_ne_zero.mpr ό)
  · filter_upwards [eventually_ne_nhds ό] with w ύ
    exact Ä f ύ
lemma ã (f : ℂ → ℂ) (c : ℂ)
    (ϊ : Differentiable ℂ f) :
    Differentiable ℂ (Ś f c) := by
  intro z
  rcases eq_or_ne z c with rfl | ϋ
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w ό
      exact Ŧ f ϊ (by simpa using ό)
    · simpa [Ś] using (ϊ z).hasDerivAt.continuousAt_div
  · exact Ŧ f ϊ ϋ
def Ł {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M) :
    ℂ → ℂ := λ s ↦
  riemannZeta₀ s * Ŕ χ ψ s +
    Ś (Ŕ χ ψ) 1 s

lemma Ÿ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ό : χ ≠ 1) (ϋ : ψ ≠ 1) (ϊ : ą χ ψ ≠ 1) :
    Differentiable ℂ (Ł χ ψ) := by
  exact Ò.mul (Ø χ ψ ό ϋ ϊ) |>.add
    (ã _ _
      (Ø χ ψ ό ϋ ϊ))
lemma ū {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : s ≠ 1) :
    Ł χ ψ s =
      riemannZeta s * Ŕ χ ψ s - ļ χ ψ / (s - 1) := by
  rw [Ł, Ä _ ϊ,
    ŀ2, Ã ϊ]
  field_simp [sub_ne_zero.mpr ϊ]
  ring
lemma ø :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (χ : Ā N) (ψ : Ā M),
        χ ≠ 1 → ψ ≠ 1 → ą χ ψ ≠ 1 →
          ∀ {s : ℂ}, s ∈ Ŝ →
            ‖Ł χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K := by
  obtain ⟨ϊ, ϋ, ώ⟩ := ļ1
  refine ⟨(ϊ + 2) * Ņ,
    mul_pos (by linarith) Ô, 4, ?_⟩
  intro N M ϔ ϕ ϒ χ ψ ϗ ϖ ύ s ϓ
  have Ϙ := Ŀ1 χ ψ ϗ ϖ ύ ϓ
  have ϐ := Ľ0 χ ψ ϗ ϖ ύ
  have Ϗ := š ϓ
  have ό : 0 < ‖s - 1‖ := Ĳ (by norm_num) Ϗ
  have ϑ : ‖s - 1‖⁻¹ ≤ 2 := by
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ ό]
      linarith
    simpa using this
  rw [ū χ ψ (å ϓ)]
  calc
    ‖riemannZeta s * Ŕ χ ψ s - ļ χ ψ / (s - 1)‖
        ≤ ‖riemannZeta s * Ŕ χ ψ s‖ +
          ‖ļ χ ψ / (s - 1)‖ := Ī _ _
    _ = ‖riemannZeta s‖ * ‖Ŕ χ ψ s‖ +
          ‖ļ χ ψ‖ * ‖s - 1‖⁻¹ := by
      rw [ē, ī, ė]
    _ ≤ ϊ * (Ņ * ((N : ℝ) * (M : ℝ)) ^ 4) +
          (Ņ * ((N : ℝ) * (M : ℝ)) ^ 4) * 2 := by
      apply add_le_add
      · exact Ġ (ώ s ϓ) Ϙ (Ĕ _) ϋ.le
      · exact Ġ ϐ ϑ (inv_nonneg.mpr (Ĕ _))
          (ĕ Ô.le (pow_nonneg (by positivity) _))
    _ = ((ϊ + 2) * Ņ) * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      ring
def ŋ (f : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f c / (n.factorial : ℂ)

lemma ľ0 {f : ℂ → ℂ} {c : ℂ} {R C : ℝ}
    (n : ℕ) (ύ : 0 < R) (ό : Differentiable ℂ f)
    (ώ : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C) :
    ‖ŋ f c n‖ ≤ C / R ^ n := by
  have ϊ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n ύ ό.diffContOnCl ώ
  have ϋ : 0 < (n.factorial : ℝ) := by positivity
  rw [ŋ, ī]
  simp only [norm_natCast]
  calc
    ‖iteratedDeriv n f c‖ / n.factorial ≤
        (n.factorial * C / R ^ n) / n.factorial :=
      (div_le_div_iff_of_pos_right ϋ).2 ϊ
    _ = C / R ^ n := by
      field_simp [Nat.factorial_ne_zero]
def ŀ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * ŋ
    (Ł χ ψ) 2 m

lemma ļ6 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (m : ℕ) :
    ‖ŀ χ ψ m‖ =
      ‖ŋ
        (Ł χ ψ) 2 m‖ := by
  rw [ŀ, ē, norm_pow, norm_neg]
  have ϊ : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  rw [ϊ, one_pow, one_mul]
lemma É
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    (ώ : χ ≠ 1) (ύ : ψ ≠ 1) (ό : ą χ ψ ≠ 1)
    {C : ℝ} {K : ℕ}
    (ϊ : ∀ {s : ℂ}, s ∈ Ŝ →
      ‖Ł χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K)
    (m : ℕ) :
    ‖ŀ χ ψ m‖ ≤
      C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  rw [ļ6]
  have ϋ := ľ0
    m (by norm_num : (0 : ℝ) < 3 / 2)
    (Ÿ χ ψ ώ ύ ό)
    (λ z hz ↦ ϊ hz)
  calc
    ‖ŋ
        (Ł χ ψ) 2 m‖
        ≤ (C * ((N : ℝ) * (M : ℝ)) ^ K) / (3 / 2 : ℝ) ^ m := ϋ
    _ = C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
      rw [ė, ← inv_pow]
      norm_num
lemma Î :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (χ : Ā N) (ψ : Ā M),
        χ ≠ 1 → ψ ≠ 1 → ą χ ψ ≠ 1 →
          ∀ m : ℕ, ‖ŀ χ ψ m‖ ≤
            C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  obtain ⟨C, ϑ, K, ϊ⟩ := ø
  refine ⟨C, ϑ, K, ?_⟩
  intro N M ύ ώ ό χ ψ ϐ Ϗ ϋ m
  exact É χ ψ ϐ Ϗ ϋ
    (ϊ χ ψ ϐ Ϗ ϋ) m
lemma ļ0 {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (Ϗ : ϋ ≠ 1) (ό : ϊ ≠ 1)
    (ώ : ą ϋ ϊ ≠ 1) (s : ℂ) :
    HasSum (λ m : ℕ ↦ ŀ ϋ ϊ m * (2 - s) ^ m)
      (Ł ϋ ϊ s) := by
  have h := Complex.hasSum_taylorSeries_of_entire
    (Ÿ ϋ ϊ Ϗ ό ώ) 2 s
  refine HasSum.congr_fun h (λ m ↦ ?_)
  unfold ŀ ŋ
  simp only [smul_eq_mul]
  have ύ : (s - 2) ^ m = (-1 : ℂ) ^ m * (2 - s) ^ m := by
    rw [show s - 2 = -(2 - s) by ring, neg_pow]
  rw [ύ]
  field_simp [Nat.factorial_ne_zero]
def ň {N M : ℕ}
    (ϋ : Ā N) (ϊ : Ā M) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * ŋ
    (LSeries (Ŀ ϋ ϊ)) 2 m
lemma Ó {N M : ℕ}
    (ό : Ā N) (ϋ : Ā M)
    (ϐ : ό ^ 2 = 1) (Ϗ : ϋ ^ 2 = 1) (m : ℕ) :
    0 ≤ ň ό ϋ m := by
  have ώ : LSeriesSummable (Ŀ ό ϋ) (3 / 2 : ℂ) :=
    Ų ό ϋ (by norm_num)
  have ϑ : LSeries.abscissaOfAbsConv (Ŀ ό ϋ) < (2 : ℝ) :=
    ώ.abscissaOfAbsConv_le.trans_lt (by norm_num)
  have ύ := LSeries.iteratedDeriv_alternating
    (Ê ό ϋ ϐ Ϗ) ϑ m
  have ϊ : (0 : ℂ) ≤ m.factorial := by positivity
  simpa [ň,
    ŋ, mul_div_assoc] using
      div_nonneg ύ ϊ
lemma ð {N M : ℕ}
    (ϋ : Ā N) (ϊ : Ā M)
    (ώ : ϋ ^ 2 = 1) (ύ : ϊ ^ 2 = 1) :
    (1 : ℂ) ≤ ň ϋ ϊ 0 := by
  rw [ň,
    ŋ]
  simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [LSeries]
  have ό : Summable (LSeries.term (Ŀ ϋ ϊ) 2) :=
    Ų ϋ ϊ (by norm_num)
  calc
    (1 : ℂ) = ∑ n ∈ {1}, LSeries.term (Ŀ ϋ ϊ) 2 n := by
      simp [LSeries.term_def, ļ4]
    _ ≤ ∑' n, LSeries.term (Ŀ ϋ ϊ) 2 n :=
      ό.sum_le_tsum {1} λ n _ ↦
        LSeries.term_nonneg (Ê ϋ ϊ ώ ύ n) 2
lemma ľ4 (ϊ : ℂ) (m : ℕ) :
    (-1 : ℂ) ^ m * ŋ
      (λ s : ℂ ↦ ϊ / (s - 1)) 2 m = ϊ := by
  rw [ŋ,
    show (λ s : ℂ ↦ ϊ / (s - 1)) = λ s : ℂ ↦ ϊ * (s - 1)⁻¹ by
      funext s
      rw [ė],
    iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_eq_iterate]
  have ό : deriv^[m] (λ s : ℂ ↦ (s - 1)⁻¹) 2 =
      (-1 : ℂ) ^ m * m.factorial := by
    have h := congrFun (iter_deriv_inv_linear_sub m (1 : ℂ) 1) 2
    norm_num at h
    simpa using h
  rw [ό]
  field_simp [Nat.factorial_ne_zero]
  have ϋ : (((-1 : ℂ) ^ m) ^ 2) = 1 := by
    rw [← pow_mul]
    simp
  rw [ϋ, one_mul]
lemma ť {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (ϖ : ϋ ≠ 1) (ϔ : ϊ ≠ 1)
    (ϕ : ą ϋ ϊ ≠ 1) (m : ℕ) :
    ň ϋ ϊ m =
      ŀ ϋ ϊ m + ļ ϋ ϊ := by
  let ό : Set ℂ := {s | 1 < s.re}
  have ϒ : IsOpen ό := isOpen_lt continuous_const Complex.continuous_re
  have ϓ : (2 : ℂ) ∈ ό := by norm_num [ό]
  have heq : ό.EqOn (LSeries (Ŀ ϋ ϊ))
      (λ s ↦ Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1)) := by
    intro s ϗ
    have ϐ : s ≠ 1 := by
      intro h
      subst s
      norm_num [ό] at ϗ
    rw [ľ2 ϋ ϊ ϗ]
    change _ = Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1)
    rw [ū ϋ ϊ ϐ]
    rw [Ŕ]
    ring
  have ώ := heq.iteratedDeriv_of_isOpen ϒ m ϓ
  have Ϗ : ContDiffAt ℂ m (Ł ϋ ϊ) 2 :=
    (Ÿ ϋ ϊ ϖ ϔ ϕ).contDiff.contDiffAt
  have ϑ : ContDiffAt ℂ m
      (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 := by
    fun_prop (disch := norm_num)
  change iteratedDeriv m (LSeries (Ŀ ϋ ϊ)) 2 =
    iteratedDeriv m
      (Ł ϋ ϊ +
        λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 at ώ
  rw [iteratedDeriv_add Ϗ ϑ] at ώ
  rw [ň, ŀ,
    ŋ,
    ŋ, ώ]
  calc
    (-1 : ℂ) ^ m *
          ((iteratedDeriv m (Ł ϋ ϊ) 2 +
            iteratedDeriv m (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2) /
            (m.factorial : ℂ)) =
        (-1 : ℂ) ^ m *
            (iteratedDeriv m (Ł ϋ ϊ) 2 / (m.factorial : ℂ)) +
          (-1 : ℂ) ^ m *
            (iteratedDeriv m (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 /
              (m.factorial : ℂ)) := by ring
    _ = (-1 : ℂ) ^ m *
          (iteratedDeriv m (Ł ϋ ϊ) 2 / (m.factorial : ℂ)) +
        ļ ϋ ϊ := by
      have ύ := ľ4 (ļ ϋ ϊ) m
      rw [ŋ] at ύ
      rw [ύ]
def ũ {N M : ℕ}
    (ό : Ā N) (ϋ : Ā M)
    (ϊ : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ ę ϊ, ň ό ϋ m * (t : ℂ) ^ m
lemma ļ5 {N M : ℕ}
    (ώ : Ā N) (ύ : Ā M)
    (ϋ : ώ ^ 2 = 1) (ϊ : ύ ^ 2 = 1)
    {ό : ℕ} (Ϗ : 0 < ό) {t : ℝ} (ϐ : 0 ≤ t) :
    (1 : ℂ) ≤ ũ ώ ύ ό t := by
  calc
    (1 : ℂ) ≤ ň ώ ύ 0 :=
      ð ώ ύ ϋ ϊ
    _ = ň ώ ύ 0 * (t : ℂ) ^ 0 := by simp
    _ ≤ ∑ m ∈ ę ό,
        ň ώ ύ m * (t : ℂ) ^ m := by
      exact Finset.single_le_sum
        (λ m _ ↦ ĕ
          (Ó ώ ύ ϋ ϊ m)
          (pow_nonneg (by exact_mod_cast ϐ) m))
        (Finset.mem_range.mpr Ϗ)
lemma Þ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϋ : Ā M)
    (Ϗ : ό ≠ 1) (ύ : ϋ ≠ 1)
    (ώ : ą ό ϋ ≠ 1)
    (ϊ : ℕ) (t : ℝ) :
    (∑ m ∈ ę ϊ,
        ŀ ό ϋ m * (t : ℂ) ^ m) =
      ũ ό ϋ ϊ t -
        ļ ό ϋ * ∑ m ∈ ę ϊ, (t : ℂ) ^ m := by
  rw [ũ]
  simp_rw [ť ό ϋ Ϗ ύ ώ]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring
def Ū
    (a : ℕ → ℂ) (ϊ : ℕ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, a (ϊ + k) * (t : ℂ) ^ (ϊ + k)
lemma ļ2
    (a : ℕ → ℂ) {A t : ℝ} (ϊ : ℕ)
    (ϑ : 0 ≤ A) (ώ : 0 ≤ t) (ϐ : t ≤ 9 / 8)
    (Ϗ : ∀ m, ‖a m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    ‖Ū a ϊ t‖ ≤
      4 * A * (3 / 4 : ℝ) ^ ϊ := by
  have ό (k : ℕ) :
      ‖a (ϊ + k) * (t : ℂ) ^ (ϊ + k)‖ ≤
        A * (3 / 4 : ℝ) ^ (ϊ + k) := by
    rw [ē, norm_pow, Ĭ, Ē, Ę ώ]
    calc
      ‖a (ϊ + k)‖ * t ^ (ϊ + k) ≤
          (A * (2 / 3 : ℝ) ^ (ϊ + k)) * t ^ (ϊ + k) :=
        Ą (Ϗ _) (pow_nonneg ώ _)
      _ = A * ((2 / 3 : ℝ) * t) ^ (ϊ + k) := by
        rw [mul_assoc, mul_pow]
      _ ≤ A * (3 / 4 : ℝ) ^ (ϊ + k) := by
        gcongr
        nlinarith
  have ύ : HasSum (λ k : ℕ ↦ (3 / 4 : ℝ) ^ k) 4 := by
    have h := hasSum_geometric_of_norm_lt_one (ξ := (3 / 4 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have ϋ : HasSum (λ k : ℕ ↦ A * (3 / 4 : ℝ) ^ (ϊ + k))
      (4 * A * (3 / 4 : ℝ) ^ ϊ) := by
    have h := ύ.mul_left (A * (3 / 4 : ℝ) ^ ϊ)
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h
  exact tsum_of_norm_bounded ϋ ό
def Ň {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M) (s : ℂ) : ℂ :=
  riemannZeta s * Ŕ ϋ ϊ s
lemma â {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    {s : ℂ} (ό : s ≠ 1) :
    Ň ϋ ϊ s =
      Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1) := by
  rw [ū ϋ ϊ ό]
  unfold Ň
  ring
lemma û {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ώ : Ā N) (ύ : Ā M)
    (ϕ : ώ ≠ 1) (ϓ : ύ ≠ 1)
    (ϔ : ą ώ ύ ≠ 1)
    (ϋ : ℕ) {ϊ : ℝ} (ϒ : 0 < ϊ) :
    Ň ώ ύ (1 - ϊ) =
      ũ ώ ύ ϋ (1 + ϊ) +
        Ū (ŀ ώ ύ) ϋ (1 + ϊ) -
          ļ ώ ύ * ((1 + ϊ : ℝ) : ℂ) ^ ϋ / ϊ := by
  let s : ℂ := (1 - ϊ : ℝ)
  let t : ℝ := 1 + ϊ
  have Ϛ : s ≠ 1 := by
    intro h
    have Ϗ := congrArg Complex.re h
    dsimp [s] at Ϗ
    norm_num at Ϗ
    linarith
  have ό := ļ0 ώ ύ ϕ ϓ ϔ s
  have ϑ : Ł ώ ύ s =
      (∑ m ∈ ę ϋ, ŀ ώ ύ m * (t : ℂ) ^ m) +
        Ū (ŀ ώ ύ) ϋ t := by
    have ϐ := ό.summable.sum_add_tsum_nat_add ϋ
    rw [ό.tsum_eq] at ϐ
    have Ϙ : (2 - s : ℂ) = t := by
      dsimp [s, t]
      push_cast
      ring
    rw [Ϙ] at ϐ
    simpa only [Ū, Nat.add_comm] using ϐ.symm
  have ϗ : (1 : ℂ) - ϊ = s := by
    dsimp [s]
    push_cast
    rfl
  have ϖ : 1 + ϊ = t := rfl
  rw [ϗ, ϖ]
  rw [â ώ ύ Ϛ, ϑ]
  rw [Þ ώ ύ ϕ ϓ ϔ]
  have ϙ : (t : ℂ) ≠ 1 := by
    intro h
    have Ϗ := congrArg Complex.re h
    dsimp [t] at Ϗ
    norm_num at Ϗ
    linarith
  rw [geom_sum_eq ϙ]
  dsimp [s, t]
  push_cast
  field_simp [Ĥ ϒ.ne']
  ring
lemma õ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϓ : ύ ^ 2 = 1) (ϒ : ό ^ 2 = 1)
    (ϟ : ύ ≠ 1) (ϝ : ό ≠ 1)
    (Ϟ : ą ύ ό ≠ 1)
    {A ϋ : ℝ} (ϡ : 0 ≤ A) (ϙ : 0 < ϋ) (ϛ : ϋ ≤ 1 / 8)
    {ϊ : ℕ} (ϖ : 0 < ϊ)
    (Ϛ : ∀ m, ‖ŀ ύ ό m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    1 - (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ -
        4 * A * (3 / 4 : ℝ) ^ ϊ ≤
      (Ň ύ ό (1 - ϋ)).re := by
  let partialSum := ũ ύ ό ϊ (1 + ϋ)
  let tail := Ū (ŀ ύ ό) ϊ (1 + ϋ)
  have ώ : (1 : ℂ) ≤ partialSum :=
    ļ5 ύ ό ϓ ϒ ϖ (by linarith)
  have Ϝ : 1 ≤ partialSum.re := (Complex.le_def.mp ώ).1
  have ϔ : ‖tail‖ ≤ 4 * A * (3 / 4 : ℝ) ^ ϊ :=
    ļ2 (ŀ ύ ό) ϊ ϡ
      (by linarith) (by linarith) Ϛ
  have Ϡ : -(4 * A * (3 / 4 : ℝ) ^ ϊ) ≤ tail.re := by
    exact (neg_le_neg ϔ).trans ((abs_le.mp (Complex.abs_re_le_norm tail)).1)
  have ϑ := congrArg Complex.re
    (û ύ ό ϟ ϝ Ϟ ϊ ϙ)
  have ϐ : (((1 + ϋ : ℝ) : ℂ) ^ ϊ) =
      (((1 + ϋ) ^ ϊ : ℝ) : ℂ) := by
    norm_cast
  have Ϗ : (1 : ℂ) + ϋ = ((1 + ϋ : ℝ) : ℂ) := by
    push_cast
    rfl
  have ϗ : ((1 + (ϋ : ℂ)) ^ ϊ).re = (1 + ϋ) ^ ϊ := by
    rw [Ϗ, ϐ]
    rfl
  have Ϙ : ((1 + (ϋ : ℂ)) ^ ϊ).im = 0 := by
    rw [Ϗ, ϐ]
    rfl
  have ϕ :
      (ļ ύ ό * (((1 + ϋ : ℝ) : ℂ) ^ ϊ) / ϋ).re =
        (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ := by
    simp
    rw [ϗ, Ϙ]
    ring
  rw [Complex.sub_re, Complex.add_re, ϕ] at ϑ
  change (Ň ύ ό (1 - ϋ)).re =
      partialSum.re + tail.re -
        (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ at ϑ
  linarith
lemma Û {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (ύ : ϋ ^ 2 = 1) (ό : ϊ ^ 2 = 1)
    (ϕ : ϋ ≠ 1) (ϓ : ϊ ≠ 1)
    (ϔ : ą ϋ ϊ ≠ 1) :
    0 ≤ ļ ϋ ϊ := by
  obtain ⟨C, _hC, K, ϒ⟩ := Î
  let A : ℝ := C * ((N : ℝ) * (M : ℝ)) ^ K
  have ώ : Tendsto (λ m ↦ ŀ ϋ ϊ m)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (λ m ↦ Ĕ (ŀ ϋ ϊ m))
      (λ m ↦ ϒ ϋ ϊ ϕ ϓ ϔ m) ?_
    have ϗ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(2 / 3 : ℝ)‖ < 1 by norm_num)
    have ϑ : Tendsto (λ _ : ℕ ↦ A) atTop (𝓝 A) := tendsto_const_nhds
    have Ϗ := ϑ.mul ϗ
    simpa [A] using Ϗ
  have ϐ : Tendsto (λ m ↦ ň ϋ ϊ m)
      atTop (𝓝 (ļ ϋ ϊ)) := by
    have ϖ : (λ m ↦ ň ϋ ϊ m) =
        λ m ↦ ŀ ϋ ϊ m + ļ ϋ ϊ := by
      funext m
      exact ť ϋ ϊ ϕ ϓ ϔ m
    rw [ϖ]
    simpa using ώ.add_const (ļ ϋ ϊ)
  exact ge_of_tendsto ϐ <| Ĝ λ m ↦
    Ó ϋ ϊ ύ ό m
def ŉ (B Q : ℝ) (K : ℕ) : ℕ :=
  ⌈4 * Ă (B * Q ^ K)⌉₊ + 1

lemma Ŀ3 {B Q : ℝ} {K : ℕ}
    (ύ : 1 ≤ B) (ϐ : 1 ≤ Q) :
    4 * Ă (B * Q ^ K) < ŉ B Q K := by
  have ό : 0 ≤ B := Į ύ
  have ϋ : 1 ≤ Q ^ K := one_le_pow₀ ϐ
  have Ϗ : 1 ≤ B * Q ^ K :=
    ύ.trans (by simpa only [mul_one] using ă ϋ ό)
  have ώ : 0 ≤ 4 * Ă (B * Q ^ K) :=
    ĕ (by norm_num) (Đ Ϗ)
  unfold ŉ
  rw [Nat.cast_add, Nat.cast_one]
  have ϊ := Nat.le_ceil (4 * Ă (B * Q ^ K))
  exact ϊ.trans_lt (lt_add_one _)
lemma Ŀ2 {B Q : ℝ} {K : ℕ}
    (ύ : 1 ≤ B) (Ϗ : 1 ≤ Q) :
    (ŉ B Q K : ℝ) <
      4 * Ă (B * Q ^ K) + 2 := by
  have ό : 0 ≤ B := Į ύ
  have ϊ : 1 ≤ Q ^ K := one_le_pow₀ Ϗ
  have ώ : 1 ≤ B * Q ^ K :=
    ύ.trans (by simpa only [mul_one] using ă ϊ ό)
  have ϋ : 0 ≤ 4 * Ă (B * Q ^ K) :=
    ĕ (by norm_num) (Đ ώ)
  unfold ŉ
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one ϋ]
lemma Ŀ7 {B Q ϊ : ℝ} {K : ℕ}
    (Ϛ : 1 ≤ B) (Ϝ : 1 ≤ Q) (ώ : 0 ≤ ϊ) (ϛ : ϊ ≤ 1 / 8) :
    (1 + ϊ) ^ ŉ B Q K ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by
  let ϋ := ŉ B Q K
  let X := B * Q ^ K
  have ϝ : 0 ≤ B := Į Ϛ
  have ϐ : 0 ≤ Q := Į Ϝ
  have ϖ : 0 < Q := ĭ Ϝ
  have ϕ : 0 < X := mul_pos (ĭ Ϛ) (pow_pos ϖ K)
  have Ϗ := Ŀ2 (K := K) Ϛ Ϝ
  have Ϙ : (ϋ : ℝ) * ϊ ≤
      (4 * Ă X + 2) * ϊ :=
    Ą Ϗ.le ώ
  have ό : (ϋ : ℝ) * ϊ ≤ 4 * ϊ * Ă X + 2 := by
    calc
      (ϋ : ℝ) * ϊ ≤ (4 * Ă X + 2) * ϊ := Ϙ
      _ ≤ 4 * ϊ * Ă X + 2 := by nlinarith
  have ϔ : 1 + ϊ ≤ Real.exp ϊ := by
    simpa only [add_comm] using Real.add_one_le_exp ϊ
  have ϑ : 0 ≤ 1 + ϊ := by linarith
  have ϗ : (1 + ϊ) ^ ϋ ≤ (Real.exp ϊ) ^ ϋ := by
    exact pow_le_pow_left₀ ϑ ϔ ϋ
  calc
    (1 + ϊ) ^ ϋ ≤ (Real.exp ϊ) ^ ϋ := ϗ
    _ = Real.exp ((ϋ : ℝ) * ϊ) := by
      rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (4 * ϊ * Ă X + 2) := Real.exp_le_exp.mpr ό
    _ = Real.exp 2 * X ^ (4 * ϊ) := by
      rw [Real.exp_add, Real.rpow_def_of_pos ϕ]
      have ϙ : 4 * ϊ * Ă X = Ă X * (4 * ϊ) := by ring
      rw [ϙ]
      ring
    _ ≤ Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by
      have ϓ : B ^ (4 * ϊ) ≤ B := by
        simpa only [Real.rpow_one] using
          Č Ϛ (by nlinarith : 4 * ϊ ≤ 1)
      have ϒ : (Q ^ K) ^ (4 * ϊ) = Q ^ ((4 * K : ℝ) * ϊ) := by
        calc
          (Q ^ K) ^ (4 * ϊ) = (Q ^ (4 * ϊ)) ^ K :=
            (Real.rpow_pow_comm ϐ (4 * ϊ) K).symm
          _ = Q ^ ((4 * ϊ) * K) :=
            (Real.rpow_mul_natCast ϐ (4 * ϊ) K).symm
          _ = Q ^ ((4 * K : ℝ) * ϊ) := by
            congr 1
            ring
      dsimp [X]
      rw [Real.mul_rpow ϝ (pow_nonneg ϐ K), ϒ]
      have ύ : 0 ≤ Q ^ ((4 * K : ℝ) * ϊ) := Ď ϐ _
      calc
        Real.exp 2 * (B ^ (4 * ϊ) * Q ^ ((4 * K : ℝ) * ϊ)) ≤
            Real.exp 2 * (B * Q ^ ((4 * K : ℝ) * ϊ)) :=
          ă
            (Ą ϓ ύ) (Real.exp_nonneg 2)
        _ = Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by ring
lemma Ŀ0 {A B Q : ℝ} {K : ℕ}
    (Ϙ : 0 ≤ A) (ϗ : 1 ≤ B) (ϙ : 8 * A ≤ B) (ϖ : 1 ≤ Q) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ ŉ B Q K < 1 / 2 := by
  let ϊ := ŉ B Q K
  let X := B * Q ^ K
  have ώ : 0 < B := ĭ ϗ
  have ϒ : 0 < Q := ĭ ϖ
  have ϋ : 0 < Q ^ K := pow_pos ϒ K
  have ϑ : 0 < X := mul_pos ώ ϋ
  have ϐ : Ă (3 / 4 : ℝ) ≤ -1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (3 / 4 : ℝ) by norm_num)
    norm_num at h ⊢
    exact h
  have ϕ : 4 * Ă X < (ϊ : ℝ) := by
    exact Ŀ3 ϗ ϖ
  have ύ : 0 ≤ (ϊ : ℝ) := by positivity
  have ό : Ă (3 / 4 : ℝ) * (ϊ : ℝ) < -Ă X := by
    calc
      Ă (3 / 4 : ℝ) * (ϊ : ℝ) ≤
          (-1 / 4 : ℝ) * (ϊ : ℝ) :=
        Ą ϐ ύ
      _ < -Ă X := by nlinarith
  have ϔ : (3 / 4 : ℝ) ^ ϊ < 1 / X := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have h := Real.exp_lt_exp.mpr ό
    rw [Real.exp_neg, Real.exp_log ϑ] at h
    simpa only [inv_eq_one_div] using h
  rcases Ϙ.eq_or_lt with rfl | ϓ
  · norm_num
  · have Ϗ : 0 < 4 * A * Q ^ K := mul_pos (mul_pos (by norm_num) ϓ) ϋ
    calc
      4 * A * Q ^ K * (3 / 4 : ℝ) ^ ϊ <
          4 * A * Q ^ K * (1 / X) := mul_lt_mul_of_pos_left ϔ Ϗ
      _ = 4 * A / B := by
        dsimp [X]
        field_simp
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ ώ]
        nlinarith
lemma Ŀ5 {A B Q ϊ : ℝ} {K : ℕ}
    (ϐ : 0 ≤ A) (Ϗ : 1 ≤ B) (ύ : 8 * A ≤ B) (ώ : 1 ≤ Q)
    (ϋ : 0 ≤ ϊ) (ό : ϊ ≤ 1 / 8) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ ŉ B Q K < 1 / 2 ∧
      (1 + ϊ) ^ ŉ B Q K ≤
        Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) :=
  ⟨Ŀ0 ϐ Ϗ ύ ώ,
    Ŀ7 Ϗ ώ ϋ ό⟩
lemma à {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϑ : ύ ^ 2 = 1) (ϐ : ό ^ 2 = 1)
    (Ϝ : ύ ≠ 1) (Ϛ : ό ≠ 1)
    (ϛ : ą ύ ό ≠ 1)
    {C B Q ϊ : ℝ} {K : ℕ}
    (Ϣ : 0 < C) (ϣ : 1 ≤ B) (Ϟ : 8 * C ≤ B) (ϡ : 1 ≤ Q)
    (ϓ : 0 < ϊ) (Ϗ : ϊ ≤ 1 / 8)
    (ϙ : ∀ m, ‖ŀ ύ ό m‖ ≤
      C * Q ^ K * (2 / 3 : ℝ) ^ m)
    (Ϙ : 2 * (Real.exp 2 * B) * (ļ ύ ό).re *
      Q ^ ((4 * K : ℝ) * ϊ) < ϊ) :
    0 < (Ň ύ ό (1 - ϊ)).re := by
  let ϋ := ŉ B Q K
  have ϗ : 0 < ϋ := by
    dsimp [ϋ, ŉ]
    omega
  have ϖ := Û ύ ό ϑ ϐ Ϝ Ϛ ϛ
  have ϕ : 0 ≤ (ļ ύ ό).re :=
    (Complex.le_def.mp ϖ).1
  have ώ := Ŀ5 (K := K)
    Ϣ.le ϣ Ϟ ϡ ϓ.le Ϗ
  have ϟ : 4 * (C * Q ^ K) * (3 / 4 : ℝ) ^ ϋ < 1 / 2 := by
    simpa only [mul_assoc] using ώ.1
  have ϔ : (1 + ϊ) ^ ϋ ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := ώ.2
  have ϒ :
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ ≤
        (ļ ύ ό).re *
          (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ)) :=
    ă ϔ ϕ
  have Ϡ :
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ / ϊ < 1 / 2 := by
    calc
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ / ϊ ≤
          (ļ ύ ό).re *
            (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ)) / ϊ :=
        Ķ ϒ ϓ.le
      _ < 1 / 2 := by
        rw [div_lt_iff₀ ϓ]
        ring_nf at Ϙ ⊢
        linarith
  have ϝ := õ ύ ό ϑ ϐ
    Ϝ Ϛ ϛ (ĕ Ϣ.le (pow_nonneg (Į ϡ) K))
    ϓ Ϗ ϗ ϙ
  linarith
lemma ŀ5 :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (ύ : Ā N) (ό : Ā M),
        ύ ^ 2 = 1 → ό ^ 2 = 1 → ύ ≠ 1 → ό ≠ 1 →
          ą ύ ό ≠ 1 →
          ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
            C * ‖ļ ύ ό‖ <
              (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
              0 < (Ň ύ ό s).re := by
  obtain ⟨C0, Ϥ, K, ϝ⟩ := Î
  let B : ℝ := max 1 (8 * C0)
  have Ϩ : 1 ≤ B := le_max_left _ _
  have Ϡ : 8 * C0 ≤ B := le_max_right _ _
  have ϟ : 0 < B := ĭ Ϩ
  refine ⟨2 * (Real.exp 2 * B), mul_pos (by norm_num) (mul_pos (Real.exp_pos 2) ϟ),
    4 * K, ?_⟩
  intro N M ϥ Ϧ ϡ ύ ό Ϗ ώ ϗ ϕ ϖ s Ϣ ϙ ϛ
  let Q : ℝ := (N : ℝ) * (M : ℝ)
  let ϊ : ℝ := 1 - s
  have Ϝ : 0 < ϊ := sub_pos.mpr ϙ
  have ϒ : ϊ ≤ 1 / 8 := by
    dsimp [ϊ]
    linarith
  have ϩ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have Ϫ : (1 : ℝ) ≤ M := by exact_mod_cast Ė M
  have ϧ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith [Ġ ϩ Ϫ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ N)]
  have Ϙ : 0 < Q := ĭ ϧ
  have ϣ : 0 ≤ Q := Ϙ.le
  have ϔ := Û ύ ό Ϗ ώ ϗ ϕ ϖ
  have ϋ := Complex.le_def.mp ϔ
  have ϑ : ‖ļ ύ ό‖ =
      (ļ ύ ό).re := by
    have Ϟ := Complex.abs_re_eq_norm.mpr ϋ.2.symm
    rw [Ę ϋ.1] at Ϟ
    exact Ϟ.symm
  have ϐ :
      2 * (Real.exp 2 * B) * (ļ ύ ό).re *
        Q ^ ((4 * K : ℝ) * ϊ) < ϊ := by
    have hsmall' : 2 * (Real.exp 2 * B) * (ļ ύ ό).re <
        ϊ * Q ^ (-((4 * K : ℝ) * ϊ)) := by
      simpa [Q, ϊ, ϑ] using ϛ
    have Ϛ : 0 < Q ^ ((4 * K : ℝ) * ϊ) := ċ Ϙ _
    calc
      2 * (Real.exp 2 * B) * (ļ ύ ό).re *
          Q ^ ((4 * K : ℝ) * ϊ) <
        (ϊ * Q ^ (-((4 * K : ℝ) * ϊ))) *
          Q ^ ((4 * K : ℝ) * ϊ) :=
        mul_lt_mul_of_pos_right hsmall' Ϛ
      _ = ϊ := by
        rw [Real.rpow_neg ϣ]
        field_simp
  have ϓ := à ύ ό Ϗ ώ
    ϗ ϕ ϖ Ϥ Ϩ Ϡ ϧ Ϝ ϒ
    (λ m ↦ by simpa [Q, mul_assoc] using ϝ ύ ό ϗ ϕ ϖ m) ϐ
  simpa [ϊ] using ϓ
def Á (C : ℝ) (D : ℕ) : Prop :=
  0 < C ∧
    ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
      (chi : Ā N) (psi : Ā M),
      chi ^ 2 = 1 → psi ^ 2 = 1 → chi ≠ 1 → psi ≠ 1 →
        ą chi psi ≠ 1 →
        ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
          C * ‖ļ chi psi‖ <
            (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
            0 < (Ň chi psi s).re

lemma Ľ6 :
    ∃ C : ℝ, ∃ D : ℕ, Á C D := by
  obtain ⟨C, ϋ, D, ϊ⟩ := ŀ5
  exact ⟨C, D, ϋ, ϊ⟩
lemma ì {C : ℝ} {D : ℕ}
    (ϑ : Á C D)
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1)
    (ϕ : ύ ≠ 1) (ϓ : ό ≠ 1)
    (ϔ : ą ύ ό ≠ 1)
    {s : ℝ} (Ϗ : 7 / 8 ≤ s) (ώ : s < 1)
    (ϖ : (Ň ύ ό s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * ‖ļ ύ ό‖ := by
  apply le_of_not_gt
  intro ϐ
  have ϒ := ϑ.2 ύ ό ϋ ϊ ϕ ϓ ϔ
    s Ϗ ώ ϐ
  linarith
lemma ü {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϊ : Ā M)
    (ϑ : ό ≠ 1) (ϐ : ą ό ϊ ≠ 1) :
    ‖ļ ό ϊ‖ ≤
      ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ϊ.LFunction 1‖ := by
  have ώ := æ ό ϑ
  have ύ := æ (ą ό ϊ) ϐ
  have ϒ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have Ϗ : 0 ≤ 1 + Ă N := by linarith [Đ ϒ]
  have ϋ : 0 ≤
      (ł * (1 + Ă N)) * ‖ϊ.LFunction 1‖ :=
    ĕ (ĕ ų.le Ϗ) (Ĕ _)
  rw [ļ, ē, ē]
  calc
    ‖ό.LFunction 1‖ * ‖ϊ.LFunction 1‖ *
        ‖(ą ό ϊ).LFunction 1‖ ≤
      (ł * (1 + Ă N)) *
        ‖ϊ.LFunction 1‖ *
          (ł * (1 + Ă (N.lcm M))) := by
      exact Ġ (Ą ώ (Ĕ _)) ύ
        (Ĕ _) ϋ
    _ = ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ϊ.LFunction 1‖ := by ring
lemma Ŀ4 {C : ℝ} {D : ℕ}
    (ώ : Á C D)
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1)
    (ϓ : ύ ≠ 1) (ϔ : ό ≠ 1)
    (ϒ : ą ύ ό ≠ 1)
    {s : ℝ} (ϐ : 7 / 8 ≤ s) (Ϗ : s < 1)
    (ϑ : (Ň ύ ό s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * (ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ό.LFunction 1‖) := by
  exact (ì ώ ύ ό ϋ ϊ
    ϓ ϔ ϒ ϐ Ϗ ϑ).trans
      (ă (ü ύ ό ϓ ϒ)
        ώ.1.le)
def Ŗ
    (C : ℝ) (N : ℕ) (ϊ : ℝ) : ℝ :=
  C * ł ^ 2 * (1 + Ă N) * (1 + ϊ⁻¹)
lemma Ï {C ϊ : ℝ} {N : ℕ}
    (ϐ : 0 < C) (Ϗ : 0 < N) (ό : 0 < ϊ) :
    0 < Ŗ C N ϊ := by
  have ύ : (1 : ℝ) ≤ N := by exact_mod_cast Ϗ
  have ώ : 0 < 1 + Ă N := by
    linarith [Đ ύ]
  have ϋ : 0 < 1 + ϊ⁻¹ := by
    have : 0 < ϊ⁻¹ := inv_pos.mpr ό
    linarith
  unfold Ŗ
  exact mul_pos (mul_pos (mul_pos ϐ (pow_pos ų 2)) ώ)
    ϋ
def Ř
    (C ϊ s : ℝ) (N : ℕ) : ℝ :=
  ((1 - s) / Ŗ C N (ϊ / 2)) *
    (N : ℝ) ^ (-ϊ)
lemma ļ9 {C ϊ s : ℝ} {N : ℕ}
    (Ϗ : 0 < C) (ό : 0 < ϊ) (ύ : 0 < N) (ώ : s < 1) :
    0 < Ř C ϊ s N := by
  have ϋ := Ï Ϗ ύ
    (div_pos ό zero_lt_two)
  unfold Ř
  exact mul_pos (div_pos (sub_pos.mpr ώ) ϋ)
    (ċ (by exact_mod_cast ύ) (-ϊ))
lemma ľ5 {x ϊ : ℝ}
    (ώ : 1 ≤ x) (ϋ : 0 < ϊ) :
    1 + Ă x ≤ (1 + ϊ⁻¹) * x ^ ϊ := by
  have ό : 1 ≤ x ^ ϊ := by
    simpa using ķ zero_le_one ώ ϋ.le
  have ύ := Real.log_le_rpow_div (Į ώ) ϋ
  calc
    1 + Ă x ≤ x ^ ϊ + x ^ ϊ / ϊ := add_le_add ό ύ
    _ = (1 + ϊ⁻¹) * x ^ ϊ := by
      rw [ė]
      ring
lemma Ľ5 {N M : ℕ}
    (ϑ : 0 < N) (ϒ : 0 < M) {ϊ : ℝ} (ώ : 0 < ϊ) :
    1 + Ă (N.lcm M) ≤
      (1 + ϊ⁻¹) * ((N : ℝ) * (M : ℝ)) ^ ϊ := by
  have Ϗ : 0 < N * M := Nat.mul_pos ϑ ϒ
  have ό : N.lcm M ≤ N * M :=
    Nat.le_of_dvd Ϗ (Nat.lcm_dvd_mul N M)
  have ϐ : (0 : ℝ) < N.lcm M := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero ϑ.ne' ϒ.ne')
  have ύ : (N.lcm M : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast ό
  have ϋ : (1 : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Ϗ.ne'
  calc
    1 + Ă (N.lcm M) ≤ 1 + Ă (N * M : ℕ) := by
      simpa [add_comm] using add_le_add_left (đ ϐ ύ) 1
    _ ≤ (1 + ϊ⁻¹) * (N * M : ℕ) ^ ϊ :=
      ľ5 ϋ ώ
    _ = (1 + ϊ⁻¹) * ((N : ℝ) * (M : ℝ)) ^ ϊ := by
      norm_num
lemma ľ9 {prefactor ό base ϊ ϋ ώ value : ℝ}
    (ϑ : 0 < prefactor) (ϔ : 0 < ό) (ϖ : 1 ≤ base)
    (Ϙ : ϊ + ϋ ≤ ώ)
    (ϒ : prefactor * base ^ (-ϊ) ≤
      ό * base ^ ϋ * value) :
    (prefactor / ό) * base ^ (-ώ) ≤ value := by
  have ύ : 0 < base := ĭ ϖ
  have ϐ : 0 < base ^ ϋ := ċ ύ ϋ
  have Ϗ : 0 < ό * base ^ ϋ := mul_pos ϔ ϐ
  have ϕ :
      (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) ≤ value := by
    rw [div_le_iff₀ Ϗ]
    simpa [mul_assoc, mul_comm, mul_left_comm] using ϒ
  have ϓ :
      (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) =
        (prefactor / ό) * base ^ (-(ϊ + ϋ)) := by
    rw [show -(ϊ + ϋ) = -ϊ + -ϋ by ring,
      ď ύ, Real.rpow_neg ύ.le]
    field_simp
    rw [← ď ύ]
    norm_num
  have ϗ : base ^ (-ώ) ≤ base ^ (-(ϊ + ϋ)) :=
    Č ϖ (by linarith)
  calc
    (prefactor / ό) * base ^ (-ώ) ≤
        (prefactor / ό) * base ^ (-(ϊ + ϋ)) :=
      ă ϗ (div_nonneg ϑ.le ϔ.le)
    _ = (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) :=
      ϓ.symm
    _ ≤ value := ϕ
lemma ļ7 (s : ℝ) : (riemannZeta s).im = 0 := by
  have ϊ := riemannZeta_conj (s : ℂ)
  have ϋ := congrArg Complex.im ϊ
  simp at ϋ
  linarith
lemma Ľ7 :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ s : ℝ, 1 - eta < s → s < 1 → (riemannZeta s).re < 0 := by
  have ώ : Tendsto (λ s : ℝ ↦ (s : ℂ))
      (nhdsWithin 1 (Iio 1)) (nhdsWithin 1 ({1}ᶜ : Set ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with s ϔ
      have ϑ : s ≠ 1 := ne_of_lt (Set.mem_Iio.mp ϔ)
      change (s : ℂ) ≠ 1
      exact_mod_cast ϑ
  have ό : Tendsto
      (λ s : ℝ ↦ (((s : ℂ) - 1) * riemannZeta s).re)
      (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_residue_one.comp ώ) using 1 <;>
        simp [Function.comp_def]
  have ϊ : ∀ᶠ s : ℝ in nhdsWithin 1 (Iio 1),
      0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    ό (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨eta, ϒ, ϐ⟩ := Metric.mem_nhdsWithin_iff.mp ϊ
  refine ⟨eta, ϒ, ?_⟩
  intro s ϓ ϋ
  have Ϗ : dist s 1 < eta := by
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr ϋ.le)]
    linarith
  have ύ : 0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    ϐ ⟨Ϗ, ϋ⟩
  have ϕ := ļ7 s
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.sub_im, Complex.ofReal_im, Complex.one_im, zero_mul,
    sub_zero] at ύ
  nlinarith
lemma Ľ2 {ϊ : ℝ}
    (Ϗ : 7 / 8 ≤ ϊ) (ώ : ϊ < 1) :
    ∃ s : ℝ, ϊ ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧ (riemannZeta s).re < 0 := by
  obtain ⟨eta, ϒ, ϐ⟩ := Ľ7
  let s := max ϊ (1 - eta / 2)
  have ό : ϊ ≤ s := le_max_left _ _
  have ύ : 7 / 8 ≤ s := Ϗ.trans ό
  have ϋ : s < 1 := by
    apply max_lt ώ
    linarith
  have ϑ : 1 - eta < s := by
    have : 1 - eta < 1 - eta / 2 := by linarith
    exact this.trans_le (le_max_right _ _)
  exact ⟨s, ό, ύ, ϋ, ϐ s ϑ ϋ⟩
lemma Œ {s : ℝ} (ϊ : 7 / 8 ≤ s)
    (ό : s ≤ 1) : (s : ℂ) ∈ Ō := by
  rw [Ō, Metric.mem_ball, Complex.dist_eq]
  have ϋ : s - 2 ≤ 0 := by linarith
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
    Ĭ, Ē,
    abs_of_nonpos ϋ]
  norm_num at ϊ ⊢
  linarith
lemma ý {N : ℕ} [Ć N]
    (ό : Ā N) (ϊ : ό ^ 2 = 1)
    (k : ℕ) (s : ℝ) : (Ö ό k s).im = 0 := by
  unfold Ö H.ņ
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j Ϗ
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr ϊ j with ϋ | ύ | ώ
  · simp [ϋ]
  · rw [ύ, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp
  · rw [ώ, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp
lemma œ {N : ℕ} [Ć N]
    (ϋ : Ā N) (ϊ : ϋ ^ 2 = 1) (ό : ϋ ≠ 1)
    {s : ℝ} (ώ : (s : ℂ) ∈ Ō) :
    (ϋ.LFunction s).im = 0 := by
  have ύ : Summable (λ k : ℕ ↦ Ö ϋ k s) := by
    apply Summable.of_norm
    exact (Ë N).of_nonneg_of_le
      (λ k ↦ Ĕ _) λ k ↦ Ñ ϋ ό k ώ
  rw [Æ ϋ ό ώ]
  unfold ÿ H.ō
  rw [Complex.im_tsum ύ]
  convert tsum_zero with k
  exact ý ϋ ϊ k s
lemma ţ {N : ℕ} [Ć N]
    (ό : Ā N) (ϊ : ό ^ 2 = 1) (Ϗ : ό ≠ 1)
    {s : ℝ} (ύ : 7 / 8 ≤ s) (ϋ : s < 1)
    (ώ : ∀ t : ℝ, s ≤ t → t ≤ 1 → ό.LFunction t ≠ 0) :
    0 < (ό.LFunction s).re := by
  let f : ℝ → ℝ := λ t ↦ (ό.LFunction t).re
  have ϓ : Continuous f := by
    exact Complex.continuous_re.comp
      ((ό.differentiable_LFunction Ϗ).continuous.comp Complex.continuous_ofReal)
  have ϔ : 0 < f 1 := Ţ ό ϊ Ϗ
  by_contra hnot
  have ϖ := œ ό ϊ Ϗ
    (Œ ύ ϋ.le)
  have ϑ : f s ≠ 0 := by
    intro ϙ
    apply ώ s le_rfl ϋ.le
    apply Complex.ext
    · simpa [f] using ϙ
    · simpa using ϖ
  have ϒ : f s < 0 := lt_of_le_of_ne (le_of_not_gt hnot) ϑ
  have ϐ : 0 ∈ Icc (f s) (f 1) := ⟨ϒ.le, ϔ.le⟩
  obtain ⟨t, ϗ, Ϙ⟩ := intermediate_value_Icc ϋ.le ϓ.continuousOn ϐ
  have ϕ := œ ό ϊ Ϗ
    (Œ (ύ.trans ϗ.1) ϗ.2)
  apply ώ t ϗ.1 ϗ.2
  apply Complex.ext
  · simpa [f] using Ϙ
  · simpa using ϕ
lemma Ð {N : ℕ} [Ć N]
    (ώ : Ā N) [Ć ώ.conductor]
    (ύ : ώ ^ 2 = 1) (ϕ : ώ ≠ 1)
    {s : ℝ} (ϓ : 7 / 8 ≤ s) (ϒ : s < 1)
    (ϔ : ∀ t : ℝ, s ≤ t → t ≤ 1 →
      ώ.primitiveCharacter.LFunction t ≠ 0) :
    0 < (ώ.LFunction s).re := by
  have ϋ := Ű ώ ϕ
  have ϊ := Ž ώ ύ
  have Ϗ := ţ ώ.primitiveCharacter
    ϊ ϋ ϓ ϒ ϔ
  have ϑ := Ľ3 ώ ύ
    (show 0 < s by linarith)
  have ό := Complex.lt_def.mp ϑ
  have ϐ := œ ώ.primitiveCharacter
    ϊ ϋ
    (Œ ϓ ϒ.le)
  rw [ë ώ ϕ, Complex.mul_re]
  rw [ϐ]
  norm_num
  exact mul_pos Ϗ (by simpa using ό.1)
lemma ú {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (Ϗ : Ā N) (ώ : Ā M)
    (ϋ : Ϗ ^ 2 = 1) (ϊ : ώ ^ 2 = 1)
    (ϗ : Ne Ϗ 1) (ϕ : Ne ώ 1)
    (ϖ : Ne (ą Ϗ ώ) 1)
    {s : ℝ} (ύ : 7 / 8 ≤ s) (ό : s < 1) :
    (Ň Ϗ ώ s).re =
      (riemannZeta s).re * (Ϗ.LFunction s).re * (ώ.LFunction s).re *
        ((ą Ϗ ώ).LFunction s).re := by
  have ϐ := ó Ϗ ώ ϋ ϊ
  have ϑ := ļ7 s
  have ϔ := œ Ϗ ϋ ϗ
    (Œ ύ ό.le)
  have ϒ := œ ώ ϊ ϕ
    (Œ ύ ό.le)
  have ϓ := œ (ą Ϗ ώ)
    ϐ ϖ (Œ ύ ό.le)
  simp only [Ň, Ŕ, Complex.mul_re, Complex.mul_im,
    ϑ, ϔ, ϒ, ϓ, mul_zero, zero_mul, add_zero, sub_zero]
  ring
def ő (s : ℝ) : Prop :=
  ∀ (N : ℕ) [Ć N] (chi : Ā N),
    DirichletCharacter.IsPrimitive chi → chi ^ 2 = 1 → Ne chi 1 ->
      ∀ t : ℝ, s ≤ t → t ≤ 1 → Ne (chi.LFunction t) 0

lemma ő.mono {ό s : ℝ}
    (ϋ : ő ό) (h : ό ≤ s) :
    ő s := by
  intro N _ ϐ ϊ ύ Ϗ t ώ ϑ
  exact ϋ N ϐ ϊ ύ Ϗ t (h.trans ώ) ϑ
lemma á {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ό : Ā M)
    {s : ℝ} (ϊ : ϋ.LFunction s = 0) :
    (Ň ϋ ό s).re ≤ 0 := by
  simp [Ň, Ŕ, ϊ]
lemma È {M : ℕ}
    [Ć M] [Ć ((4 : ℕ).lcm M)]
    (ϋ : Ā M)
    (ό : DirichletCharacter.IsPrimitive ϋ)
    (ϊ : ϋ ^ 2 = 1) (ϗ : Ne ϋ 1)
    (ϝ : 4 < M) {s : ℝ} (ϑ : 7 / 8 ≤ s) (ϐ : s < 1)
    (Ϝ : (riemannZeta s).re < 0)
    (Ϗ : ő s) :
    (Ň ľ ϋ s).re ≤ 0 := by
  have ϛ : Ne 4 M := Ne.symm (Nat.ne_of_gt ϝ)
  have Ϙ := ŵ ľ ϋ
    ŧ ό ϛ
  have ϓ := ó ľ ϋ
    Š ϊ
  have ϔ := Ϗ 4 ľ
    ŧ Š
      ŗ
  have ϖ := ţ ľ
    Š ŗ ϑ ϐ ϔ
  have ϕ := Ϗ M ϋ ό ϊ ϗ
  have ϙ := ţ ϋ ϊ ϗ
    ϑ ϐ ϕ
  let _ : Ć (ą ľ ϋ).conductor :=
    ⟨(ą ľ ϋ).conductor_ne_zero⟩
  have ύ := Ž
    (ą ľ ϋ) ϓ
  have ϒ := Ű
    (ą ľ ϋ) Ϙ
  have ώ := Ϗ
    (ą ľ ϋ).conductor
    (ą ľ ϋ).primitiveCharacter
    (ą ľ ϋ).primitiveCharacter_isPrimitive
    ύ ϒ
  have Ϛ := Ð
    (ą ľ ϋ) ϓ Ϙ
      ϑ ϐ ώ
  rw [ú ľ ϋ
    Š ϊ ŗ ϗ Ϙ
      ϑ ϐ]
  exact (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos Ϝ ϖ) ϙ)
      Ϛ).le
def ŀ4 (ϋ : ℝ) (N : ℕ) (ϊ : Ā N)
    (s : ℝ) : Prop :=
  0 < N ∧ DirichletCharacter.IsPrimitive ϊ ∧ ϊ ^ 2 = 1 ∧ Ne ϊ 1 ∧
    ϋ ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧
      ∀ (M : ℕ) [Ć N] [Ć M] [Ć (N.lcm M)]
        (psi : Ā M), N < M ->
          DirichletCharacter.IsPrimitive psi → psi ^ 2 = 1 → Ne psi 1 ->
            (Ň ϊ psi s).re ≤ 0
lemma ŀ6 {ώ : ℝ}
    (ϔ : 7 / 8 ≤ ώ) (ϗ : ώ < 1) :
    ∃ (N : ℕ) (ϕ : Ā N) (s : ℝ),
      ŀ4 ώ N ϕ s := by
  by_cases ϊ : ő ώ
  · obtain ⟨s, ϋ, Ϗ, ό, Ϛ⟩ :=
      Ľ2 ϔ ϗ
    have ϐ := ϊ.mono ϋ
    refine ⟨4, ľ, s, ?_⟩
    refine ⟨by norm_num, ŧ,
      Š, ŗ,
      ϋ, Ϗ, ό, ?_⟩
    intro M _ _ _ ϙ ϟ ύ ϑ Ϝ
    exact È ϙ ύ
      ϑ Ϝ ϟ Ϗ ό Ϛ ϐ
  · rw [ő] at ϊ
    push Not at ϊ
    obtain ⟨N, Ϟ, ϕ, ϒ, ϓ, Ϙ, s,
      ϋ, ϛ, ϖ⟩ := ϊ
    let _ : Ć N := Ϟ
    have ό : s < 1 := by
      apply lt_of_le_of_ne ϛ
      intro ϝ
      apply ϕ.LFunction_apply_one_ne_zero Ϙ
      simpa [ϝ] using ϖ
    refine ⟨N, ϕ, s, ?_⟩
    refine ⟨Ė N, ϒ, ϓ, Ϙ,
      ϋ, ϔ.trans ϋ, ό, ?_⟩
    intro M _ _ _ ϙ _ _ _ _
    exact á ϕ ϙ ϖ
lemma Ľ4 {C ϋ : ℝ} {D N : ℕ}
    {Ϥ : Ā N} {s : ℝ}
    (ϖ : Á C D) (Ϝ : 0 < ϋ)
    (ϥ : ŀ4 (Í ϋ D) N Ϥ s) :
    ∀ (M : ℕ) [Ć M] [Ć (N.lcm M)]
      (Ϗ : Ā M), N < M ->
        DirichletCharacter.IsPrimitive Ϗ → Ϗ ^ 2 = 1 → Ne Ϗ 1 ->
          Ř C ϋ s N * (M : ℝ) ^ (-ϋ) ≤
            (Ϗ.LFunction 1).re := by
  obtain ⟨Ϩ, ϐ, ϔ, Ϭ, Ϡ,
    ϝ, ϒ, ϑ⟩ := ϥ
  let _ : Ć N := ⟨Ϩ.ne'⟩
  intro M _ _ Ϗ ϩ ώ ό Ϛ
  have ϭ : 0 < M := Ė M
  have Ϫ := ŵ Ϥ Ϗ
    ϐ ώ (Ne.symm (Nat.ne_of_gt ϩ))
  have ϟ := ϑ M Ϗ ϩ ώ ό Ϛ
  have ϣ := Ŀ4 ϖ Ϥ Ϗ ϔ ό
    Ϭ Ϛ Ϫ ϝ ϒ ϟ
  have Ϧ := ù Ϗ ό Ϛ
  rw [Ϧ] at ϣ
  have Ϙ := Ţ Ϗ ό Ϛ
  let ϊ : ℝ := ϋ / 2
  let base : ℝ := (N : ℝ) * (M : ℝ)
  let ύ : ℝ := C * ł ^ 2 * (1 + Ă N)
  have ϛ : 0 < ϊ := by
    dsimp [ϊ]
    positivity
  have ϧ : 1 ≤ base := by
    dsimp [base]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Ϩ.ne' ϭ.ne')
  have ϡ : 0 < ύ := by
    have Ϣ : (1 : ℝ) ≤ N := by exact_mod_cast Ϩ
    have ϫ : 0 < 1 + Ă N := by
      linarith [Đ Ϣ]
    dsimp [ύ]
    exact mul_pos (mul_pos ϖ.1 (pow_pos ų 2)) ϫ
  have ϙ : 1 + Ă (N.lcm M) ≤
      (1 + ϊ⁻¹) * base ^ ϊ := by
    simpa [ϊ, base] using Ľ5 Ϩ ϭ ϛ
  have Ϟ : ύ * (1 + Ă (N.lcm M)) * (Ϗ.LFunction 1).re ≤
      ύ * ((1 + ϊ⁻¹) * base ^ ϊ) * (Ϗ.LFunction 1).re :=
    Ą
      (ă ϙ ϡ.le) Ϙ.le
  have ϗ :
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
        Ŗ C N ϊ * base ^ ϊ *
          (Ϗ.LFunction 1).re := by
    calc
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
          ύ * (1 + Ă (N.lcm M)) * (Ϗ.LFunction 1).re := by
        simpa [base, ύ, mul_assoc] using ϣ
      _ ≤ ύ * ((1 + ϊ⁻¹) * base ^ ϊ) *
          (Ϗ.LFunction 1).re := Ϟ
      _ = Ŗ C N ϊ * base ^ ϊ *
          (Ϗ.LFunction 1).re := by
        dsimp [ύ]
        unfold Ŗ
        ring
  have ϓ := ľ9 (sub_pos.mpr ϒ)
    (Ï ϖ.1 Ϩ ϛ) ϧ
      (ľ3 Ϝ D Ϡ) ϗ
  have ϕ : base ^ (-ϋ) =
      (N : ℝ) ^ (-ϋ) * (M : ℝ) ^ (-ϋ) := by
    dsimp [base]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [ϕ] at ϓ
  simpa [Ř, ϊ, mul_assoc] using ϓ
lemma Ł0 :
    ∀ ϊ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (M : ℕ) [Ć M] (ϑ : Ā M), 3 ≤ M ->
        DirichletCharacter.IsPrimitive ϑ → ϑ ^ 2 = 1 → Ne ϑ 1 ->
          c * (M : ℝ) ^ (-ϊ) ≤ (ϑ.LFunction 1).re := by
  intro ϊ ύ
  obtain ⟨C, D, ϓ⟩ := Ľ6
  obtain ⟨N, Ϛ, s, ϒ⟩ := ŀ6
    (í ϊ D)
    (Ľ8 ύ D)
  have ϗ : 0 < N := ϒ.1
  have ϔ : s < 1 := ϒ.2.2.2.2.2.2.1
  let _ : Ć N := ⟨ϗ.ne'⟩
  let c := min (ş ϊ N)
    (Ř C ϊ s N)
  have ϐ : 0 < c := by
    apply lt_min
    · exact ľ6 ϊ N
    · exact ļ9 ϓ.1 ύ ϗ ϔ
  refine ⟨c, ϐ, ?_⟩
  intro M _ ϑ ϙ Ϗ ώ ϕ
  have ό : 0 ≤ (M : ℝ) ^ (-ϊ) :=
    Ď (Nat.cast_nonneg M) (-ϊ)
  by_cases ϖ : M ≤ N
  · have ϋ : c ≤ ş ϊ N := min_le_left _ _
    exact (Ą ϋ ό).trans
      (Ľ1 ϖ ϙ ϑ ώ ϕ)
  · have Ϙ : N < M := Nat.lt_of_not_ge ϖ
    let _ : Ć (N.lcm M) :=
      ⟨Nat.lcm_ne_zero ϗ.ne' (NeZero.ne M)⟩
    have ϋ : c ≤ Ř C ϊ s N :=
      min_le_right _ _
    exact (Ą ϋ ό).trans
      (Ľ4 ϓ ύ ϒ M ϑ Ϙ
        Ϗ ώ ϕ)

end S
end

section
open Filter Real Complex Metric DirichletCharacter H
open scoped Topology
namespace B

lemma Ł8 {q : ℕ} [Ć q] (χ : Ā q)
    {x M t : ℝ} (ϊ : 0 < x) (ώ : 0 < M) (ϋ : 16*M^8*x < 1)
    (ό : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ύ : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M) :
    2*M*x < ‖χ.LFunction (1+x+I*t)‖ := by
  by_contra! h
  have H := χ.norm_LFunction_product_ge_one ϊ t
  simp only [ē,norm_pow] at H
  have H' : (1:ℝ) ≤ (M/x)^3*(2*M*x)^4*M := H.trans (by gcongr)
  have e : (M/x)^3*(2*M*x)^4*M = 16*M^8*x := by field_simp; ring
  linarith [e]
lemma ł0 {q : ℕ} [Ć q] (χ : Ā q) (ϐ : χ ≠ 1)
    {x M t : ℝ} (ϋ : 0 < x) (ύ : 0 < M) (ώ : 16*M^8*x < 1)
    (Ϗ : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ϒ : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M)
    (D : ∀ z ∈ Metric.closedBall (1+x+I*t) (3*x/2), ‖deriv χ.LFunction z‖ ≤ M)
    {z : ℂ} (ϊ : z ∈ Metric.closedBall (1+x+I*t) (3*x/2)) :
    M*x/2 < ‖χ.LFunction z‖ ∧ ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 2/x := by
  let c : ℂ := 1+x+I*t
  have ϓ : c ∈ Metric.closedBall c (3*x/2) := Metric.mem_closedBall_self (by positivity)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (λ z _ ↦ (differentiable_LFunction ϐ z)) D (convex_closedBall c _) ϊ ϓ
  have ϔ : ‖c-z‖ ≤ 3*x/2 := by rw [←dist_eq_norm,dist_comm]; exact ϊ
  have ϑ := Ł8 χ ϋ ύ ώ Ϗ ϒ
  change 2*M*x < ‖χ.LFunction c‖ at ϑ
  have ό : M*x/2 < ‖χ.LFunction z‖ := by
    linarith [norm_sub_norm_le (χ.LFunction c) (χ.LFunction z), ă ϔ ύ.le]
  refine ⟨ό, ?_⟩
  rw [ī, div_le_div_iff₀ (lt_trans (by positivity) ό) ϋ]
  nlinarith [Ą (D z ϊ) ϋ.le]
lemma ŀ8 {q : ℕ} [Ć q] {u : ℝ} (ϊ : 1 < u) :
    ‖LFunctionTrivChar q u‖ ≤ ‖riemannZeta u‖ := by
  have h : (u:ℂ) ≠ 1 := by exact_mod_cast ϊ.ne'
  rw [LFunctionTrivChar_eq_mul_riemannZeta h, ē, norm_prod]
  apply į (Ĕ _)
  apply Finset.prod_le_one (λ _ _ ↦ Ĕ _)
  intro p ϋ
  have ό : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors ϋ).one_le
  have ώ : 0 ≤ (p:ℝ)^(-u) := by positivity
  have ύ := Real.rpow_le_one_of_one_le_of_nonpos ό (show -u ≤ 0 by linarith)
  have e : (1:ℂ) - (p:ℂ)^(-(u:ℂ)) = ((1-(p:ℝ)^(-u):ℝ):ℂ) := by
    push_cast; rw [Complex.ofReal_cpow (by positivity)]; simp
  rw [e, Ĭ, Ē, Ę (by linarith)]; linarith
lemma ŀ7 : ∀ᶠ u : ℝ in 𝓝[>] 1, ∀ (q : ℕ) [Ć q],
    ‖LFunctionTrivChar q u‖ ≤ 2 / (u-1) := by
  have ώ : Tendsto (λ x : ℝ ↦ (x:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (by
      intro x ύ; change (x:ℂ) ≠ 1; exact_mod_cast (show 1 < x from ύ).ne')
  have Ϗ := (riemannZeta_residue_one.comp ώ).norm.eventually (gt_mem_nhds (show ‖(1:ℂ)‖ < 2 by norm_num))
  filter_upwards [Ϗ, eventually_mem_nhdsWithin] with u ϋ ό
  have ϊ : 1 < u := ό
  intro q _
  apply (ŀ8 ϊ).trans
  apply (le_div_iff₀ (sub_pos.mpr ϊ)).mpr
  change ‖((u:ℂ)-1)*riemannZeta u‖ < 2 at ϋ
  rw [ē, ←ofReal_one, ←ofReal_sub, norm_real, Ē, ĸ (sub_pos.mpr ϊ)] at ϋ
  simpa [mul_comm] using ϋ.le
lemma ŀ9 : 0 ≤ C := by unfold C; positivity

lemma Ł7 {q : ℕ} [Ć q] (χ : Ā q) (ϗ : χ ≠ 1)
    {x r T L D M : ℝ} (ϒ : 0 < x) (ϰ : x ≤ 1/4) (ϓ : 0 < r) (ϱ : r ≤ 1/2)
    (_hL : 0 < L) (Ϟ : 0 < D) (ϴ : 2 ≤ M) (Ϙ : D ≤ M)
    (ϊ : ∀ t : ℝ, |t| ≤ 2*|T|+2 → Ă (Q q t) ≤ L)
    (ϋ : 3*x ≤ 1/(52*L)) (ύ : 16*M^8*x < 1)
    (ϔ : 52*C*L^2 ≤ D) (ϕ : 2*C*L+1/r ≤ M)
    (Ϩ : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ϑ : χ^2 = 1 → 2*D*(x+r) ≤ ‖χ.LFunction 1‖)
    {s : ℂ} (ϖ : |s.re-1| ≤ x/2) (ϧ : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 2/x := by
  have ϩ := (abs_nonneg _).trans ϧ
  have H {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) :=
    Ń6 χ ϗ z (a.trans (ϋ.trans (ı
      (by have := ŀ0 (N:=q) z.im; positivity) (ă (ϊ _ b) (by norm_num)))))
  have ϐ {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) : ‖deriv χ.LFunction z‖ ≤ D := by
    apply (H a b).2.trans; apply le_trans _ ϔ; gcongr; exact ĕ (by norm_num) ŀ9; exact (ŀ0 (N:=q) z.im).trans' (by norm_num); exact ϊ _ b
  have Ϯ : |s.im| ≤ 2*|T|+2 := by rw [Ę ϩ]; linarith
  have Ϫ := ϐ (by linarith : |s.re-1| ≤ 3*x) Ϯ
  by_cases ό : χ^2 = 1 ∧ |s.im| ≤ r
  · let K := {z : ℂ | |z.re-1| ≤ x ∧ |z.im| ≤ r}
    have ϭ : Convex ℝ K := by
      intro a ϝ b Ϝ u v Ϧ ϥ Ϗ
      obtain ⟨ϝ,ϳ⟩ := ϝ; obtain ⟨Ϝ,ϲ⟩ := Ϝ
      change |(u • a + v • b).re-1| ≤ x ∧ |(u • a + v • b).im| ≤ r
      simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul]
      rw [show u*a.re+v*b.re-1=u*(a.re-1)+v*(b.re-1) by linear_combination Ϗ]
      constructor <;> apply (abs_add_le ..).trans <;> rw [abs_mul, abs_mul,Ę Ϧ,Ę ϥ]
      · calc _ ≤ u*x+v*x := by gcongr
             _ = x := by linear_combination x*Ϗ
      · calc _ ≤ u*r+v*r := by gcongr
             _ = r := by linear_combination r*Ϗ
    have Ϭ : ∀ z ∈ K, ‖deriv χ.LFunction z‖ ≤ D := λ z ώ ↦ ϐ (ώ.1.trans (by linarith)) (ώ.2.trans (by linarith [abs_nonneg T]))
    have oneK : (1:ℂ) ∈ K := by change |(1:ℂ).re-1| ≤ x ∧ |(1:ℂ).im| ≤ r; simpa using And.intro ϒ.le ϓ.le
    have ϣ : s ∈ K := ⟨ϖ.trans (by linarith),ό.2⟩
    have ϯ := Convex.norm_image_sub_le_of_norm_deriv_le (λ z _ ↦ (differentiable_LFunction ϗ z)) Ϭ ϭ ϣ oneK
    have d : ‖1-s‖ ≤ x+r := by
      apply (norm_le_abs_re_add_abs_im _).trans
      simp only [sub_re,one_re,sub_im,one_im,zero_sub,abs_neg,abs_sub_comm 1 s.re]; linarith [ό.2]
    have Ϥ : D*(x+r) ≤ ‖χ.LFunction s‖ := by linarith [norm_sub_norm_le (χ.LFunction 1) (χ.LFunction s),ă d Ϟ.le,ϑ ό.1]
    have pos : 0 < ‖χ.LFunction s‖ := Ĳ (by positivity) Ϥ
    refine ⟨norm_pos_iff.mp pos, ?_⟩
    rw [ī,div_le_div_iff₀ pos ϒ]; nlinarith [Ą Ϫ ϒ.le,mul_pos Ϟ ϓ]
  · let c : ℂ := 1+x+I*s.im
    have ϟ : c.re = 1+x := by simp [c,mul_re]
    have Ϡ : c.im = s.im := by simp [c,mul_im]
    have ϫ : ∀ z ∈ closedBall c (3*x/2), ‖deriv χ.LFunction z‖ ≤ M := by
      intro z ώ; rw [mem_closedBall,dist_eq_norm] at ώ
      have a := (abs_re_le_norm (z-c)).trans ώ; have b := (abs_im_le_norm (z-c)).trans ώ
      rw [sub_re,ϟ] at a; rw [sub_im,Ϡ] at b
      apply (ϐ _ _).trans Ϙ
      · rw [abs_le] at a ⊢; constructor <;> linarith [a.1,a.2]
      · have := abs_add_le (z.im-s.im) s.im; rw [sub_add_cancel] at this; linarith [le_abs_self T]
    have ώ : s ∈ closedBall c (3*x/2) := by
      rw [mem_closedBall,dist_eq_norm]; apply (norm_le_abs_re_add_abs_im _).trans; rw [sub_re,sub_im,ϟ,Ϡ,sub_self,abs_zero,add_zero,abs_le]; rw [abs_le] at ϖ; constructor <;> linarith [ϖ.1,ϖ.2]
    have ϙ : ‖(χ^2).LFunction (1+x+2*I*s.im)‖ ≤ M := by
      by_cases Ϛ : χ^2 = 1
      · have ϛ : r < |s.im| := lt_of_not_ge (λ h ↦ ό ⟨Ϛ,h⟩)
        apply (Ń4 s.im χ ϗ ϒ (by linarith) (abs_pos.mp (ϓ.trans ϛ))).trans
        apply le_trans _ ϕ; apply add_le_add
        · exact ă (ϊ _ (by rw [abs_mul]; norm_num; linarith [le_abs_self T])) (by positivity [ŀ9])
        · exact ı ϓ ϛ.le
      · let z : ℂ := 1+x+2*I*s.im
        have ϡ : z.re = 1+x := by simp [z,mul_re,mul_im]
        have Ϣ : z.im = 2*s.im := by simp [z,mul_re,mul_im]
        have B := ϊ z.im (by rw [Ϣ,abs_mul]; norm_num; linarith [le_abs_self T])
        have V := (Ń6 (χ^2) Ϛ z (by rw [ϡ,add_sub_cancel_left,ĸ ϒ]; apply le_trans (by linarith : x ≤ 1/(52*L)); apply ı (by have := ŀ0 (N:=q) z.im; positivity); gcongr)).1
        apply V.trans; nlinarith [ă B ŀ9, ĕ ŀ9 _hL.le,one_div_pos.mpr ϓ]
    obtain ⟨a,b⟩ := ł0 χ ϗ ϒ (by linarith) ύ Ϩ ϙ ϫ ώ
    exact ⟨norm_pos_iff.mp (lt_trans (by positivity) a), b⟩
def E (t a : ℝ) := Real.exp (a*t)
lemma ł5 (t a : ℝ) : 0 < E t a := exp_pos _
lemma ń7 (t a b : ℝ) : E t (a+b) = E t a * E t b := by simp [E, add_mul,Real.exp_add]
lemma ń9 (t a : ℝ) : E t (-a) = (E t a)⁻¹ := by simp [E,Real.exp_neg]
lemma ń3 (t a : ℝ) (n : ℕ) : E t a ^ n = E t (n*a) := by simp [E,mul_assoc,Real.exp_nat_mul]
lemma ľ8 (a b K k : ℝ) (ϊ : a < b) (ό : 0 < k) :
    ∀ᶠ t : ℝ in atTop, K*E t a < k*E t b := by
  have ύ := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr ϊ))).eventually (eventually_gt_atTop (K/k))
  filter_upwards [ύ] with t ϋ
  change K/k < E t (b-a) at ϋ
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ ό).mp ϋ) (ł5 t a)
  rwa [mul_right_comm,←ń7,sub_add_cancel,mul_comm (E t b)] at h
lemma ł2 (A B : ℝ) (ϒ : 0 < A) (ϑ : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : ℕ), (q:ℝ) ≤ E t B → ∀ y : ℝ,
    |y| ≤ 2*|E t A|+2 → Ă (Q q y) ≤ E t (1/256) := by
  have ύ := (isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0:ℝ)<1/256)).def (show 0 < 1/(A+B+8) by positivity)
  filter_upwards [ύ,ĳ (1:ℝ)] with t ϊ Ϗ
  have ώ : 1 ≤ E t A := Real.one_le_exp (by positivity)
  have ϐ : 1 ≤ E t B := Real.one_le_exp (by positivity)
  intro q ό y ϋ
  rw [ĸ (ł5 ..)] at ϋ
  have H : Q q y ≤ 8 * (E t A*E t B) := by unfold Q; nlinarith [Ą ό (by positivity : 0 ≤ 2+|y|),Ą ϋ (ł5 t B).le,Ą ώ (ł5 t B).le]
  have H' := đ (by unfold Q; positivity) H
  rw [← ń7, ĺ (by norm_num) (ł5 ..).ne', E,Real.log_exp] at H'
  simp only [pow_one] at ϊ
  change ‖t‖ ≤ (1/(A+B+8))*‖E t (1/256)‖ at ϊ
  rw [Ē,ĸ (by linarith),Ē,ĸ (ł5 ..),one_div_mul_eq_div] at ϊ
  have h := (le_div_iff₀ (by positivity)).mp ϊ
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
lemma ń8 (t : ℝ) : E t 0 = 1 := by simp [E]
lemma ń2 (A B : ℝ) (ϓ : 0 < A) (ϒ : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
      (q:ℝ) ≤ E t B → ∀ s : ℂ, |s.re-1| ≤ E t (-1/2) → |s.im| ≤ E t A →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ E t (1/2) := by
  have ύ : 0 < 1/(128*B) := by positivity
  obtain ⟨k,ϐ,ϑ⟩ := S.Ł0 _ ύ
  have p : Tendsto (λ t ↦ 1+E t (-1/3)) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · simpa [E] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1/3:ℝ)<0))).const_add 1
    · exact Ĝ (λ t ↦ show 1 < 1+E t (-1/3) by linarith [ł5 t (-1/3)])
  filter_upwards [p.eventually ŀ7,ł2 A B ϓ ϒ,
    ľ8 (-1/3) 0 1 (1/4) (by norm_num) (by norm_num), ľ8 (-1/32) 0 1 (1/2) (by norm_num) (by norm_num),
    ľ8 0 (1/28) 2 1 (by norm_num) (by norm_num), ľ8 (1/64) (1/28) 1 1 (by norm_num) (by norm_num),
    ľ8 (-1/3+1/256) 0 156 1 (by norm_num) (by norm_num),
    ľ8 (8*(1/28)-1/3) 0 16 1 (by norm_num) (by norm_num),
    ľ8 (2*(1/256)) (1/64) (52*C) 1 (by norm_num) (by norm_num),
    ľ8 (1/256) (1/28) (2*C) (1/2) (by norm_num) (by norm_num),
    ľ8 (1/32) (1/28) 1 (1/2) (by norm_num) (by norm_num),
    ľ8 (1/64-1/3) (-1/128) 2 (k/2) (by norm_num) (by positivity),
    ľ8 (1/64-1/32) (-1/128) 2 (k/2) (by norm_num) (by positivity),
    ľ8 (-1/2) (-1/3) 2 1 (by norm_num) (by norm_num), ľ8 (1/3) (1/2) 2 1 (by norm_num) (by norm_num)] with t hp hlog hx hr hM hDM hna hsm hd hdb1 hdb2 hs1 hs2 hw hfin
  simp only [ń8,one_mul,mul_one] at *
  intro q _ χ ϊ ϋ ό s ϔ Ϗ
  have IX (a : ℝ) : 1 / E t (-a) = E t a := by rw [ń9,one_div,inv_inv]
  obtain ⟨a,b⟩ := Ł7 χ ϊ (x:=E t (-1/3)) (r:=E t (-1/32)) (T:=E t A) (L:=E t (1/256)) (D:=E t (1/64)) (M:=E t (1/28)) (ł5 ..) hx.le (ł5 ..) hr.le (ł5 ..) (ł5 ..) hM.le hDM.le (hlog _ ό) (by
    apply (le_div_iff₀ (mul_pos (by norm_num) (ł5 ..))).mpr; rw [ń7] at hna; linarith) (by
    rw [ń3]; norm_num only [Nat.cast_ofNat]; rw [sub_eq_add_neg,ń7] at hsm; linarith) (by simpa only [ń3,Nat.cast_ofNat] using hd.le) (by
    rw [show (-1/32:ℝ) = -(1/32) by ring,IX]; linarith) (by
    have H := hp q; rw [add_sub_cancel_left] at H; push_cast at H; exact H.trans (Ķ hM.le (ł5 ..).le)) (by
    intro ώ; have h := ϑ q χ (S.î χ ϊ) ϋ ώ ϊ
    have pow := č (show 0 < (q:ℝ) by exact_mod_cast Ė q) ό (neg_nonpos.mpr ύ.le)
    have e : (E t B)^(-(1/(128*B))) = E t (-1/128) := by unfold E; rw [← Real.exp_mul]; congr 1; field_simp
    rw [e] at pow
    have z := le_trans (ă pow ϐ.le) (h.trans (re_le_norm _))
    rw [sub_eq_add_neg,ń7] at hs1 hs2
    norm_num only [neg_div] at *; nlinarith) (by linarith) Ϗ
  refine ⟨a,b.trans ?_⟩
  rw [div_eq_mul_one_div, show (-1/3:ℝ) = -(1/3) by ring, IX]; exact hfin.le
lemma ł1 (A B : ℝ) (ύ : 0 < A) (ό : 0 < B) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
      (q:ℝ) ≤ (Ă X)^B → ∀ s : ℂ, |s.re-1| ≤ 1/Real.sqrt (Ă X) → |s.im| ≤ (Ă X)^A →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.sqrt (Ă X) := by
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (ń2 A B ύ ό),eventually_gt_atTop (1:ℝ)] with X ϊ ϋ
  have e (a : ℝ) : E (Ă (Ă X)) a = (Ă X)^a := by rw [Real.rpow_def_of_pos (Ĺ ϋ),mul_comm]; rfl
  change ∀ (q : ℕ) [Ć q] (χ : Ā q), _ at ϊ
  simp only [Function.comp_apply, e] at ϊ
  rw [Real.sqrt_eq_rpow]; have en : (-1/2:ℝ) = -(1/2) := by ring
  simpa only [en,Real.rpow_neg (Ĺ ϋ).le,one_div] using ϊ

end B
end

section
open Complex Real MeasureTheory Set Filter DirichletCharacter FourierTransform
open scoped Topology
namespace P



abbrev ź (c t : ℝ) : ℂ := (c : ℂ) + I * t
abbrev κ (s : ℂ) : ℂ := (s * (s + 1))⁻¹
abbrev Ń5 {q : ℕ} (χ : Ā q) (Y : ℝ) : ℂ :=
  ∑ k ∈ Ě 1 ⌊Y⌋₊, (ā k : ℂ) * χ k * ((Y : ℂ) - k)
abbrev Ń7 {q : ℕ} [Ć q] (χ : Ā q) (s : ℂ) : ℂ := -deriv χ.LFunction s / χ.LFunction s

lemma Ń9 {c : ℝ} (ϊ : 0 < c) (t : ℝ) : ź c t ≠ 0 := λ e ↦ by
  have := congr_arg re e; simp [ź, mul_re] at this; linarith
lemma ł7 {c : ℝ} (ϊ : 0 < c) (t : ℝ) : ź c t + 1 ≠ 0 := λ e ↦ by
  have := congr_arg re e; simp [ź, mul_re] at this; linarith
lemma ń5 {c : ℝ} (ύ : 0 < c) (t : ℝ) : ‖κ (ź c t)‖ ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  rw [κ, norm_inv, ē]
  have ό : c ^ 2 + t ^ 2 = ‖ź c t‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp [ź, mul_re, mul_im, sq]
  have ϋ : ‖ź c t‖ ≤ ‖ź c t + 1‖ := by
    rw [← sq_le_sq₀ (Ĕ _) (Ĕ _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp [ź, mul_re, mul_im]; nlinarith
  have ϊ : 0 < ‖ź c t‖ := norm_pos_iff.mpr (Ń9 ύ t)
  rw [inv_le_inv₀ (mul_pos ϊ (ϊ.trans_le ϋ)) (by positivity), ό, sq]
  exact ă ϋ ϊ.le
lemma ł8 {c : ℝ} (ϊ : 0 < c) : Integrable (λ t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) :=
  ((integrable_inv_one_add_sq.comp_div ϊ.ne').const_mul (c ^ 2)⁻¹).congr
    (Ĝ λ _ ↦ by field_simp [ϊ.ne'])
lemma Ń8 {c : ℝ} (ϊ : 1 < c) : Summable (λ n : ℕ ↦ ā n / (n : ℝ) ^ c) := by
  refine ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa)).norm).congr λ n ↦ ?_
  rcases eq_or_ne n 0 with rfl | h
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero h, ī, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  simp [norm_real, Ę (Ĉ n)]
lemma ń4 {q : ℕ} (χ : Ā q) {c : ℝ} (t : ℝ) (n : ℕ) :
    ‖LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n‖ ≤
      ā n / (n : ℝ) ^ c := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero h, ī, ē, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  simp only [ź, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero,
    norm_real, Ē, Ę (Ĉ n)]
  gcongr; exact İ (Ĉ n) (χ.norm_le_one n)

lemma ń6 {c y : ℝ} (ώ : 0 < c) (ύ : 0 < y) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ ź c t * κ (ź c t) = if 1 ≤ y then 1 - (y : ℂ)⁻¹ else 0 := by
  let h : ℝ → ℂ := λ u ↦ if 0 ≤ u then cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u) else 0
  have Ϙ : Continuous h := Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id λ _ e ↦ by simp [← e]
  have ϖ : Integrable h := by
    rw [show h = (Ici (0 : ℝ)).indicator (λ u : ℝ ↦ cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u)) by ext; simp [h, indicator, mem_Ici],
      integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi (a := -(c : ℂ)) (by simpa) 0).sub
      (integrableOn_exp_mul_complex_Ioi (a := -((c : ℂ) + 1)) (by simp; linarith) 0)
  have ϐ : ∀ ξ : ℝ, 𝓕 h ξ = κ (ź c (2 * π * ξ)) := λ ξ ↦ by
    rw [Real.fourier_eq']
    have ϗ : (λ v : ℝ ↦ cexp (↑(-2 * π * inner ℝ v ξ) * I) • h v) =
        (Ici (0 : ℝ)).indicator (λ v : ℝ ↦ cexp (-ź c (2 * π * ξ) * v) - cexp (-(ź c (2 * π * ξ) + 1) * v)) := by
      ext v; by_cases Ϗ : 0 ≤ v
      · simp only [h, ź, Ϗ, ↓reduceIte, indicator_of_mem (mem_Ici.mpr Ϗ), smul_eq_mul,
          RCLike.inner_apply, conj_trivial, mul_sub, ← Complex.exp_add]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [h, Ϗ]
    have ϕ : (-ź c (2 * π * ξ)).re < 0 := by simp [ź, mul_re]; linarith
    have ϔ : (-(ź c (2 * π * ξ) + 1)).re < 0 := by simp [ź, mul_re]; linarith
    rw [ϗ, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_sub (integrableOn_exp_mul_complex_Ioi ϕ 0) (integrableOn_exp_mul_complex_Ioi ϔ 0),
      integral_exp_mul_complex_Ioi ϕ 0, integral_exp_mul_complex_Ioi ϔ 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg]
    rw [div_sub_div _ _ (Ń9 ώ _) (ł7 ώ _), one_mul, mul_one,
      show ź c (2 * π * ξ) + 1 - ź c (2 * π * ξ) = 1 by ring, one_div]
  have ϒ : Integrable (𝓕 h) :=
    ((ł8 ώ).comp_mul_left' (by positivity : (2 * π) ≠ 0)).mono'
      (show Continuous (𝓕 h) by rw [show 𝓕 h = _ from funext ϐ]; exact Continuous.inv₀ (by fun_prop) λ ξ ↦ mul_ne_zero (Ń9 ώ _) (ł7 ώ _)).aestronglyMeasurable
      (Ĝ λ ξ ↦ by rw [ϐ]; exact ń5 ώ _)
  have ϊ := congr_fun (Ϙ.fourierInv_fourier_eq ϖ ϒ) (Ă y)
  rw [Real.fourierInv_eq'] at ϊ
  simp_rw [ϐ, smul_eq_mul, RCLike.inner_apply, conj_trivial] at ϊ
  have ό := Measure.integral_comp_mul_left (g := λ t : ℝ ↦ cexp (↑(Ă y * t) * I) * κ (ź c t)) (a := 2 * π)
  rw [ĸ (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at ό
  rw [show (λ ξ : ℝ ↦ cexp (↑(2 * π * (Ă y * ξ)) * I) * κ (ź c (2 * π * ξ))) =
      λ ξ : ℝ ↦ cexp (↑(Ă y * (2 * π * ξ)) * I) * κ (ź c (2 * π * ξ)) by ext ξ; rw [show 2 * π * (Ă y * ξ) = Ă y * (2 * π * ξ) by ring], ό] at ϊ
  have ϓ := congr_arg ((y : ℂ) ^ (c : ℂ) * ·) ϊ
  have ϑ : (y : ℂ) ^ (c : ℂ) * ((2 * π)⁻¹ • ∫ t : ℝ, cexp (↑(Ă y * t) * I) * κ (ź c t)) =
      (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ ź c t * κ (ź c t) := by
    rw [real_smul, ← mul_assoc, mul_comm ((y : ℂ) ^ (c : ℂ)), mul_assoc, ← integral_const_mul]
    simp only [one_div, ofReal_inv, ofReal_mul, ofReal_ofNat]
    congr 1; refine integral_congr_ae (Ĝ λ t ↦ ?_)
    dsimp only; rw [← mul_assoc]; congr 1
    rw [cpow_def_of_ne_zero (Ĥ ύ.ne'), cpow_def_of_ne_zero (Ĥ ύ.ne'),
      ← Complex.exp_add, ← ofReal_log ύ.le]; congr 1; dsimp [ź]; ring
  rw [ϑ] at ϓ; rw [ϓ]; dsimp only [h]
  by_cases ϋ : 1 ≤ y
  · simp only [ϋ, Đ ϋ, ↓reduceIte, mul_sub]
    rw [cpow_def_of_ne_zero (Ĥ ύ.ne'), ← ofReal_log ύ.le, ← Complex.exp_add, ← Complex.exp_add,
      show (Ă y : ℂ) * c + -(c : ℂ) * Ă y = 0 by ring,
      show (Ă y : ℂ) * c + -((c : ℂ) + 1) * Ă y = -(Ă y : ℂ) by ring,
      Complex.exp_zero, Complex.exp_neg, ← ofReal_exp, Real.exp_log ύ]
  · simp [ϋ, not_le.mpr (Real.log_neg ύ (not_le.mp ϋ))]
lemma Ń1 {c : ℝ} (ύ : 1 < c) (ϗ : c ≤ 2) :
    (∑' n : ℕ, ā n / (n : ℝ) ^ c) ≤ 6 / (c - 1) ^ 2 := by
  set d := (c - 1) / 2
  have ϑ : 0 < d := by positivity
  have ϐ : ∀ n : ℕ, ā n / (n : ℝ) ^ c ≤ (1 / d) * ((n : ℝ) ^ (1 + d))⁻¹ := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ϕ
    · simp; positivity
    have ϋ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ϕ)
    have ϖ : Ă (n : ℝ) ≤ (n : ℝ) ^ d / d := by
      have := Real.log_le_sub_one_of_pos (ċ ϋ d)
      rw [Real.log_rpow ϋ] at this; rw [le_div_iff₀ ϑ]; linarith
    refine (Ķ (ArithmeticFunction.vonMangoldt_le_log.trans ϖ) (by positivity)).trans_eq ?_
    rw [show (n : ℝ) ^ c = (n : ℝ) ^ d * (n : ℝ) ^ (1 + d) by rw [← ď ϋ]; congr 1; dsimp [d]; ring]
    field_simp [ϑ.ne', (ċ ϋ d).ne', (ċ ϋ (1 + d)).ne']
  have ό : Summable (λ n : ℕ ↦ ((n : ℝ) ^ (1 + d))⁻¹) := Real.summable_nat_rpow_inv.mpr (by linarith)
  have ϒ : (∑' n : ℕ, ((n : ℝ) ^ (1 + d))⁻¹) ≤ 1 + 1 / d := by
    rw [ό.tsum_eq_zero_add, show ((0 : ℕ) : ℝ) ^ (1 + d) = 0 by simp [Real.zero_rpow (by linarith : 1 + d ≠ 0)],
      inv_zero, zero_add]
    let f : ℝ → ℝ := λ x ↦ (x + 1) ^ (-(1 + d))
    have ϊ : (Ioi (0 : ℝ)).indicator f = λ x ↦ (Ioi (1 : ℝ)).indicator (λ y : ℝ ↦ y ^ (-(1 + d))) (x + 1) := by
      ext x; by_cases Ϗ : 0 < x <;> simp [f, indicator, mem_Ioi, Ϗ, show 1 < x + 1 ↔ 0 < x by constructor <;> intro h <;> linarith]
    have ϓ := (show AntitoneOn f (Ici 0) from λ x Ϗ y _ hxy ↦
      č (by linarith [mem_Ici.mp Ϗ]) (by linarith) (by linarith)).tsum_le_integral
        (by rw [← integrable_indicator_iff measurableSet_Ioi, ϊ]
            exact ((integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)).comp_add_right 1)
        (λ _ ϐ ↦ Ď (by linarith [mem_Ioi.mp ϐ]) _)
    have ώ : ∫ x in Ioi (0 : ℝ), f x = 1 / d := by
      rw [← integral_indicator measurableSet_Ioi, ϊ, integral_add_right_eq_self,
        integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
        show -(1 + d) + 1 = -d by ring, Real.one_rpow]; field_simp [ϑ.ne']
    rw [show f 0 = 1 by simp [f], ώ] at ϓ
    rwa [show (λ n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 + d))⁻¹) = λ n : ℕ ↦ f n by
      ext n; dsimp [f]; rw [Real.rpow_neg (by positivity)]; push_cast; rfl]
  have ϔ : 0 < c - 1 := sub_pos.mpr ύ
  exact ((Ń8 ύ).tsum_le_tsum ϐ (ό.mul_left _)).trans <|
    (tsum_mul_left.le.trans (ă ϒ (by positivity))).trans <| by
      rw [show 1 / d * (1 + 1 / d) = 2 * (c + 1) / (c - 1) ^ 2 by dsimp [d]; field_simp [ϔ.ne']; ring]
      gcongr; linarith
lemma Ń2 {q : ℕ} [Ć q] (χ : Ā q) {X c : ℝ} (ϛ : 1 ≤ X) (ϓ : 1 < c) :
    Ń5 χ X = (1 / (2 * π : ℂ)) * ∫ t : ℝ, Ń7 χ (ź c t) * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) := by
  have ϊ : 0 < X := ĭ ϛ
  have ϋ : 0 < c := zero_lt_one.trans ϓ
  let F : ℕ → ℝ → ℂ := λ n t ↦
    LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n * (X : ℂ) ^ (ź c t + 1) * κ (ź c t)
  have Ϙ : ∀ n, AEStronglyMeasurable (F n) volume := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ό
    · simp [F, LSeries.term]; exact aestronglyMeasurable_const
    refine Continuous.aestronglyMeasurable ?_
    dsimp [F, κ]; simp only [LSeries.term_of_ne_zero ό]
    have ϐ : Continuous (λ t : ℝ ↦ (n : ℂ) ^ ź c t) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr ό))
    have Ϝ : Continuous (λ t : ℝ ↦ (X : ℂ) ^ (ź c t + 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Ĥ ϊ.ne'))
    exact ((continuous_const.div ϐ λ _ ↦ by rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr ό)]; exact Complex.exp_ne_zero _).mul Ϝ).mul
      (Continuous.inv₀ (by fun_prop) λ t ↦ mul_ne_zero (Ń9 ϋ t) (ł7 ϋ t))
  have ϙ : (∑' n : ℕ, ∫⁻ t, ‖F n t‖ₑ) ≠ ⊤ := by
    have ϖ : ∀ n, ∫⁻ t, ‖F n t‖ₑ ≤
        ENNReal.ofReal ((ā n / (n : ℝ) ^ c) * X ^ (c + 1)) * ∫⁻ t, ENNReal.ofReal ((c ^ 2 + t ^ 2)⁻¹) := λ n ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono λ t ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity [Ĉ n]), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [F]; rw [ē, ē, ě ϊ]
      simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
      exact Ġ (Ą (ń4 χ t n) (by positivity)) (ń5 ϋ t) (Ĕ _) (by positivity)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum ϖ)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_
      ((hasFiniteIntegral_iff_ofReal (Ĝ λ _ ↦ by positivity)).mp (ł8 ϋ).hasFiniteIntegral).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (λ n ↦ by positivity [Ĉ n]) ((Ń8 ϓ).mul_right _)]
    exact ENNReal.ofReal_ne_top
  have ϑ := (MeasureTheory.integral_tsum Ϙ ϙ).symm
  have ϕ : ∀ t : ℝ, (∑' n : ℕ, F n t) = Ń7 χ (ź c t) * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) := λ t ↦ by
    have ώ : 1 < (ź c t).re := by simp [ź, mul_re]; exact ϓ
    have ϗ : ∑' n : ℕ, LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n = Ń7 χ (ź c t) := by
      have ϐ := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ ώ
      rw [Ń7, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ ώ, Ċ χ ώ, ← ϐ]
      change LSeries _ _ = LSeries _ _; congr 1; funext k; simp [Pi.mul_apply, mul_comm]
    simp_rw [F, mul_assoc, tsum_mul_right, ϗ]
  simp_rw [ϕ] at ϑ
  rw [← ϑ, ← tsum_mul_left]
  have ϔ : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ t : ℝ, F n t =
      if n ∈ Ě 1 ⌊X⌋₊ then (ā n : ℂ) * χ n * ((X : ℂ) - n) else 0 := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ό
    · simp [F, LSeries.term]
    have Ϗ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ό)
    have Ϛ : (λ t : ℝ ↦ F n t) = λ t : ℝ ↦
        ((ā n : ℂ) * χ n * (X : ℂ)) * (((X / n : ℝ) : ℂ) ^ ź c t * κ (ź c t)) := by
      ext t; dsimp [F]; rw [LSeries.term_of_ne_zero ό]
      have hc' : (X : ℂ) ^ (ź c t + 1) / (n : ℂ) ^ ź c t = (X : ℂ) * ((X / n : ℝ) : ℂ) ^ ź c t := by
        rw [add_comm, cpow_add _ _ (Ĥ ϊ.ne'), cpow_one, mul_div_assoc]; congr 1
        rw [cpow_def_of_ne_zero (Ĥ ϊ.ne'), cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr ό),
          cpow_def_of_ne_zero (Ĥ (div_pos ϊ Ϗ).ne'), ← Complex.exp_sub,
          ← ofReal_log ϊ.le, ← ofReal_natCast, ← ofReal_log Ϗ.le,
          ← ofReal_log (div_pos ϊ Ϗ).le, Real.log_div ϊ.ne' Ϗ.ne']; congr 1; push_cast; ring
      rw [show (ā n : ℂ) * χ n / (n : ℂ) ^ ź c t * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) =
        (ā n : ℂ) * χ n * ((X : ℂ) ^ (ź c t + 1) / (n : ℂ) ^ ź c t) * κ (ź c t) by ring, hc']; ring
    rw [Ϛ, integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * π : ℂ)), mul_assoc, ń6 ϋ (div_pos ϊ Ϗ)]
    have ύ : 1 ≤ X / n ↔ n ∈ Ě 1 ⌊X⌋₊ := by
      rw [one_le_div Ϗ, Finset.mem_Icc, Nat.le_floor_iff ϊ.le]
      exact ⟨λ h ↦ ⟨Nat.one_le_iff_ne_zero.mpr ό, h⟩, λ h ↦ h.2⟩
    by_cases ϒ : n ∈ Ě 1 ⌊X⌋₊
    · simp only [ϒ, ύ.mpr ϒ, ↓reduceIte, ofReal_div, inv_div]; push_cast; field_simp [Ĥ ϊ.ne']
    · have ϐ : ¬ 1 ≤ X / n := λ h ↦ ϒ (ύ.mp h); simp [ϒ, ϐ]
  simp_rw [ϔ]
  rw [tsum_eq_sum (s := Ě 1 ⌊X⌋₊) (λ _ h ↦ if_neg h)]
  exact (Finset.sum_congr rfl λ _ h ↦ if_pos h).symm
lemma ń1 {q : ℕ} [Ć q] (χ : Ā q) (Ϣ : χ ≠ 1)
    {Y a c T M : ℝ} (ϛ : 1 ≤ Y) (Ϫ : 1 / 2 ≤ a) (Ϗ : a ≤ c) (ϊ : 1 < c) (ϟ : c ≤ 2)
    (Ϥ : 1 ≤ T) (ϥ : 0 ≤ M)
    (H : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖Ń5 χ Y‖ ≤ (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T + 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
  have ύ : 0 < Y := ĭ ϛ
  have ϋ : 0 < T := ĭ Ϥ
  have ϔ : 0 < c := zero_lt_one.trans ϊ
  let g : ℂ → ℂ := λ s ↦ Ń7 χ s * (Y : ℂ) ^ (s + 1) * κ s
  rw [Ń2 χ ϛ ϊ, ē]
  refine (į (Ĕ _) (by
    rw [one_div, norm_inv, ē, Complex.norm_ofNat, norm_real, Ē, ĸ pi_pos]
    exact inv_le_one_of_one_le₀ (by linarith [pi_gt_three]))).trans ?_
  have ϓ : ∀ t : ℝ, ‖g (ź c t)‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := λ t ↦ by
    have ϒ : 1 < (ź c t).re := by simp [ź, mul_re]; exact ϊ
    have Ϧ : ‖Ń7 χ (ź c t)‖ ≤ 6 / (c - 1) ^ 2 := by
      have ϖ := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ ϒ
      rw [Ń7, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ ϒ, Ċ χ ϒ,
        show -deriv (LSeries λ x ↦ χ ↑x) (ź c t) / LSeries (λ x ↦ χ ↑x) (ź c t) =
          ∑' n : ℕ, LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n by
            rw [← ϖ]; change LSeries _ _ = LSeries _ _; congr 1; funext k; simp [Pi.mul_apply, mul_comm]]
      have ϑ : Summable (λ n : ℕ ↦ ‖LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n‖) :=
        (Ń8 ϊ).of_norm_bounded λ n ↦ by rw [norm_norm]; exact ń4 χ t n
      exact (norm_tsum_le_tsum_norm ϑ).trans ((ϑ.tsum_le_tsum (ń4 χ t) (Ń8 ϊ)).trans (Ń1 ϊ ϟ))
    dsimp [g]; rw [ē, ē, ě ύ]
    simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
    exact Ġ (Ą Ϧ (by positivity)) (ń5 ϔ t) (Ĕ _) (by positivity)
  have ϙ : ∀ s : ℂ, 0 < s.re → χ.LFunction s ≠ 0 → DifferentiableAt ℂ g s := λ s hs hnz ↦ by
    have Ϛ := ĉ Ϣ
    change DifferentiableAt ℂ (λ z ↦ (-deriv χ.LFunction z / χ.LFunction z) * (Y : ℂ) ^ (z + 1) * (z * (z + 1))⁻¹) s
    exact (((Ϛ.deriv.differentiableAt.neg.div Ϛ.differentiableAt hnz).mul
      ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow (Or.inl (Ĥ ύ.ne')))).mul
      ((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).inv
        (mul_ne_zero (λ e ↦ by subst e; simp at hs) (λ e ↦ by have := congr_arg re e; simp at this; linarith))))
  have ό : Integrable (λ t : ℝ ↦ g (ź c t)) :=
    ((ł8 ϔ).const_mul _).mono'
      (continuous_iff_continuousAt.mpr λ t ↦ ContinuousAt.comp (f := ź c)
        (ϙ _ (by simp [ź, mul_re]; exact ϔ)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl Ϣ) (by simp [ź, mul_re]; exact ϊ.le))).continuousAt
        (by fun_prop)).aestronglyMeasurable (Ĝ ϓ)
  have ϗ : ∀ f : ℝ → ℂ, Integrable f → (∀ t : ℝ, ‖f t‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) →
      ‖∫ t in Ioi T, f t‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T := λ f hfi hfb ↦ by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hfi.norm.integrableOn
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ϋ).const_mul _) measurableSet_Ioi λ t ώ ↦
        (hfb t).trans (ă (by
          rw [Real.rpow_neg (ϋ.trans ώ).le, Real.rpow_two]
          exact inv_anti₀ (sq_pos_of_pos (ϋ.trans ώ)) (by nlinarith)) (by positivity))).trans_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ϋ, show -(2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring
  have ϝ : (∫ t : ℝ, g (ź c t)) =
      (∫ t in -T..T, g (ź c t)) + (∫ t in Iic (-T), g (ź c t)) + (∫ t in Ioi T, g (ź c t)) := by
    have ϖ := integral_add_compl measurableSet_Ioc ό (s := Ioc (-T) T)
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [show (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T by
        ext t; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]; constructor <;> intro h
        · by_cases ώ : t ≤ -T; exact Or.inl ώ; exact Or.inr (lt_of_not_ge λ ϕ ↦ h ⟨lt_of_not_ge ώ, ϕ⟩)
        · rcases h with h | h <;> intro ϕ <;> linarith [ϕ.1, ϕ.2],
      setIntegral_union (disjoint_left.mpr λ _ ϖ ϕ ↦ by simp only [mem_Iic, mem_Ioi] at ϖ ϕ; linarith)
        measurableSet_Ioi ό.integrableOn ό.integrableOn] at ϖ
    rw [← ϖ]; ring
  have ϐ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (⟨a, -T⟩ : ℂ) (⟨c, T⟩ : ℂ)
    (λ s hs ↦ by
      simp only [mem_reProdIm, uIcc_of_le Ϗ, uIcc_of_le (show -T ≤ T by linarith)] at hs
      exact (ϙ s (by linarith [hs.1.1]) (H s hs.1.1 hs.1.2 (abs_le.mpr hs.2)).1).differentiableWithinAt)
  simp only [smul_eq_mul, show ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I = ź c t by intro; dsimp [ź]; ring,
    show ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I = ź a t by intro; dsimp [ź]; ring] at ϐ
  have Ϟ : (∫ t in -T..T, g (ź c t)) = (∫ t in -T..T, g (ź a t)) +
      I * (∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)) - I * (∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)) := by
    have ϣ := congr_arg ((-I) * ·) ϐ
    simp only [mul_zero, mul_add, mul_sub, neg_mul, ← mul_assoc, I_mul_I, neg_neg, one_mul] at ϣ
    linear_combination ϣ
  have ϧ : ‖∫ t in -T..T, g (ź a t)‖ ≤ 4 * M * Y ^ (a + 1) * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * Y ^ (a + 1)) λ t ώ ↦ ?_).trans_eq
      (by rw [sub_neg_eq_add, ĸ (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)] at ώ
    have Ϝ := (H (ź a t) (by simp [ź, mul_re]) (by simp [ź, mul_re]; exact Ϗ)
      (by simp only [ź, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add]; exact abs_le.mpr ⟨ώ.1.le, ώ.2⟩)).2
    dsimp [g, Ń7, κ]; rw [ē, ē, norm_inv, ← ė, neg_div, norm_neg, ě ύ]
    simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
    have ϡ : 1 / 2 ≤ ‖ź a t‖ := by have := abs_re_le_norm (ź a t); simp [ź, mul_re] at this; linarith [le_abs_self a]
    have Ϡ : 1 ≤ ‖ź a t + 1‖ := by have := abs_re_le_norm (ź a t + 1); simp [ź, mul_re] at this; linarith [le_abs_self (a + 1)]
    exact (div_le_div₀ (by positivity) (Ą Ϝ (Ď ύ.le _)) (by norm_num : (0 : ℝ) < 1 / 2)
      (show 1 / 2 ≤ ‖ź a t * (ź a t + 1)‖ by rw [ē]; nlinarith)).trans_eq (by ring)
  have Ϙ : ∀ sgn : ℝ, |sgn| = T → ‖∫ x in a..c, g ((x : ℂ) + (sgn : ℂ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := λ sgn hsgn ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Y ^ (c + 1) / T ^ 2) λ x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le Ϗ] at hx
      have Ϝ := (H ((x : ℂ) + (sgn : ℂ) * I) (by simp [mul_re]; exact hx.1.le) (by simp [mul_re]; exact hx.2) (by simp [mul_im, hsgn])).2
      dsimp [g, Ń7, κ]; rw [ē, ē, norm_inv, ← ė, neg_div, norm_neg, ě ύ]
      simp only [add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
      have ϡ : T ≤ ‖(x : ℂ) + (sgn : ℂ) * I‖ := by simpa [mul_im, hsgn] using abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I)
      have Ϡ : T ≤ ‖(x : ℂ) + (sgn : ℂ) * I + 1‖ := by simpa [mul_im, hsgn] using abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I + 1)
      exact div_le_div₀ (by positivity) (Ġ Ϝ (Č ϛ (by linarith [hx.2])) (by positivity) ϥ)
        (by positivity) (by rw [ē, sq]; exact Ġ ϡ Ϡ ϋ.le (Ĕ _))
    · rw [Ę (sub_nonneg.mpr Ϗ)]
      exact (ă (show c - a ≤ 2 by linarith) (by positivity)).trans_eq (by ring)
  change ‖∫ t : ℝ, g (ź c t)‖ ≤ _; rw [ϝ]
  have Ϩ := ϗ _ ό ϓ
  have ϩ : ‖∫ t in Iic (-T), g (ź c t)‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T := by
    rw [show ∫ t in Iic (-T), g (ź c t) = ∫ t in Ioi T, g (ź c (-t)) by
      simpa using integral_comp_neg_Iic (-T) (λ t : ℝ ↦ g (ź c (-t)))]
    exact ϗ _ ό.comp_neg λ t ↦ by simpa [neg_sq] using ϓ (-t)
  have ϑ : ‖∫ t in -T..T, g (ź c t)‖ ≤ 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
    rw [Ϟ]
    have Ϭ : ‖I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by
      rw [ē, norm_I, one_mul]; simpa using Ϙ (-T) (by rw [abs_neg, ĸ ϋ])
    have ϫ : ‖I * ∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by
      rw [ē, norm_I, one_mul]; exact Ϙ T (ĸ ϋ)
    set H := M * Y ^ (c + 1) / T ^ 2
    linarith [Ī ((∫ t in -T..T, g (ź a t)) + I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I))
        (I * ∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)),
      ĩ (∫ t in -T..T, g (ź a t)) (I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)),
      show 4 * M * Y ^ (c + 1) / T ^ 2 = 4 * H by dsimp [H]; ring,
      show 2 * M * Y ^ (c + 1) / T ^ 2 = 2 * H by dsimp [H]; ring]
  set E := (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T
  linarith [ĩ ((∫ t in -T..T, g (ź c t)) + ∫ t in Iic (-T), g (ź c t)) (∫ t in Ioi T, g (ź c t)),
    ĩ (∫ t in -T..T, g (ź c t)) (∫ t in Iic (-T), g (ź c t)),
    show (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T = 2 * E by dsimp [E]; ring]
lemma Ŀ9
    (Ϗ : ∀ A B : ℝ, 0 < A → 0 < B →
      ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
        (q : ℝ) ≤ (Ă X) ^ B → ∀ s : ℂ, |s.re - 1| ≤ 1 / Real.sqrt (Ă X) →
        |s.im| ≤ (Ă X) ^ A →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.sqrt (Ă X)) :
    ∀ B A : ℝ, 0 < B → 0 < A → ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [Ć q] (χ : Ā q), χ.IsPrimitive → χ ≠ 1 →
        (q : ℝ) ≤ (Ă n) ^ B →
        ‖∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k‖ ≤ K * n / (Ă n) ^ A := by
  intro B A Ϫ ϶; refine ⟨1000, by norm_num, ?_⟩
  have ϥ : ∀ᶠ n : ℕ in atTop, 4 ≤ Ă (n : ℝ) :=
    (Real.tendsto_log_atTop.comp ğ).eventually (eventually_ge_atTop (4 : ℝ))
  have ϕ : ∀ᶠ n : ℕ in atTop, (Ă (n : ℝ)) ^ (A + 2) ≤ n := by
    filter_upwards [ğ.eventually
      (((isLittleO_log_rpow_rpow_atTop (A + 2) zero_lt_one).def zero_lt_one).and (ĳ (1 : ℝ)))] with n hn
    simpa [Real.norm_of_nonneg (Ď (Đ hn.2) _),
      Real.norm_of_nonneg (Į hn.2), Real.rpow_one] using hn.1
  have ύ : ∀ᶠ n : ℕ in atTop, (Ă (n : ℝ)) ^ (4 * A + 13) ≤ Real.exp (Real.sqrt (Ă (n : ℝ))) := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ğ)).eventually
        ((isLittleO_rpow_exp_atTop (8 * A + 26)).def zero_lt_one), ϥ] with n hu h4
    simp only [Function.comp_apply] at hu h4
    rw [Real.norm_of_nonneg (Ď (Real.sqrt_nonneg _) _), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hu
    rwa [show (Real.sqrt (Ă (n : ℝ))) ^ (8 * A + 26) = (Ă (n : ℝ)) ^ (4 * A + 13) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring] at hu
  filter_upwards [ğ.eventually (Ϗ (2 * A + 10) B (by linarith) Ϫ),
    ϥ, ϕ, ύ, eventually_ge_atTop 4] with n H hL4 ϕ ύ hn4
  intro q _ χ ϧ ϣ Ϧ
  set L := Ă (n : ℝ); set a := 1 - 1 / Real.sqrt L; set c := 1 + 1 / L
  set T := L ^ (2 * A + 10); set h := (n : ℝ) / L ^ (A + 2)
  set U := (n : ℝ) ^ 2 / L ^ (2 * A + 2); set V := (n : ℝ) / L ^ A
  have ϊ : 0 < L := by linarith
  have ϋ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ϴ : 0 ≤ U := by positivity
  have ϳ : 0 ≤ V := by positivity
  have ϛ : 2 ≤ Real.sqrt L := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have ϖ : Real.sqrt L ≤ L := by nlinarith [Real.sq_sqrt ϊ.le]
  have ϩ : 1 / 2 ≤ a := by dsimp [a]; linarith [ı (by norm_num) ϛ]
  have Ϡ : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr ϊ]
  have ϟ : c ≤ 2 := by dsimp [c]; linarith [(div_le_one ϊ).mpr (by linarith : 1 ≤ L)]
  have ϐ : 1 ≤ T := Real.one_le_rpow (by linarith) (by linarith)
  have ώ : 0 < h := by positivity
  have ϰ : 1 ≤ h := by dsimp [h]; rwa [one_le_div (by positivity)]
  have ϯ : h ≤ n := div_le_self ϋ.le (Real.one_le_rpow (by linarith) (by linarith))
  have Ϥ : ∀ Y : ℝ, (n : ℝ) ≤ Y → Y ≤ 2 * n → ‖Ń5 χ Y‖ ≤ 400 * U := λ Y hYn hY2 ↦ by
    have ϱ : 0 < Y := ϋ.trans_le hYn
    have ϵ := ń1 χ ϣ ((show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)).trans hYn) ϩ
      (by dsimp [a, c]; linarith [one_div_pos.mpr ϊ, one_div_pos.mpr (by linarith : 0 < Real.sqrt L)]) Ϡ ϟ ϐ
      (Real.sqrt_nonneg L) λ s ό ϔ Ϛ ↦
        H q χ ϣ ϧ Ϧ s (abs_le.mpr ⟨by linarith, by linarith [ı (by linarith) ϖ]⟩) Ϛ
    have ϡ : Y ^ (c + 1) ≤ 24 * (n : ℝ) ^ 2 := by
      have ό : Y ^ (c + 1) ≤ (2 : ℝ) ^ (c + 1) * (n : ℝ) ^ (c + 1) := by
        rw [← Real.mul_rpow (by norm_num) ϋ.le]; exact ķ (by positivity) hY2 (by linarith)
      have ϔ : (2 : ℝ) ^ (c + 1) ≤ 8 := (Č (by norm_num) (by linarith : c + 1 ≤ (3 : ℝ))).trans_eq (by norm_num)
      have Ϛ : (n : ℝ) ^ (c + 1) ≤ 3 * (n : ℝ) ^ 2 := by
        rw [show c + 1 = 2 + 1 / L by dsimp [c]; ring, ď ϋ, Real.rpow_two,
          Real.rpow_def_of_pos ϋ, mul_one_div_cancel ϊ.ne']
        nlinarith [Real.exp_one_lt_d9, sq_nonneg (n : ℝ)]
      exact ό.trans ((Ġ ϔ Ϛ (by positivity) (by norm_num)).trans_eq (by ring))
    have ϲ : Y ^ (a + 1) ≤ 4 * (n : ℝ) ^ 2 / Real.exp (Real.sqrt L) := by
      have ό : Y ^ (a + 1) ≤ (2 : ℝ) ^ (a + 1) * (n : ℝ) ^ (a + 1) := by
        rw [← Real.mul_rpow (by norm_num) ϋ.le]; exact ķ (by positivity) hY2 (by linarith)
      have ϔ : (2 : ℝ) ^ (a + 1) ≤ 4 := (Č (by norm_num)
        (by dsimp [a]; linarith [one_div_pos.mpr (by linarith : 0 < Real.sqrt L)] : a + 1 ≤ (2 : ℝ))).trans_eq (by norm_num)
      rw [show (n : ℝ) ^ (a + 1) = (n : ℝ) ^ 2 / Real.exp (Real.sqrt L) by
        rw [show a + 1 = 2 + -(1 / Real.sqrt L) by dsimp [a]; ring, ď ϋ, Real.rpow_two,
          Real.rpow_def_of_pos ϋ, show L * -(1 / Real.sqrt L) = -Real.sqrt L by
            field_simp [(by linarith : 0 < Real.sqrt L).ne']; linarith [Real.mul_self_sqrt ϊ.le],
          Real.exp_neg, ė]] at ό
      exact ό.trans ((Ą ϔ (by positivity)).trans_eq (by ring))
    have Ϯ : (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T ≤ 288 * U := by
      rw [show c - 1 = 1 / L by dsimp [c]; ring, one_div_pow, one_div, div_inv_eq_mul]
      have ό : L ^ (2 * A + 2) * L ^ 2 / T ≤ 1 := by
        rw [← Real.rpow_natCast L 2, ← ď ϊ, div_le_one (by positivity)]
        exact Č (by linarith) (by norm_num; linarith)
      refine ((Ķ (ă ϡ (by positivity)) (by positivity)).trans_eq ?_).trans
        ((ă ό (by positivity)).trans_eq (mul_one _))
      dsimp [U]; field_simp [(ċ ϊ (2 * A + 2)).ne', (ĭ ϐ).ne']; ring
    have ϭ : 4 * Real.sqrt L * Y ^ (a + 1) * T ≤ 16 * U := by
      have ϙ : L ^ (4 * A + 13) = L ^ (2 * A + 2) * L * L ^ (2 * A + 10) := by
        rw [show 4 * A + 13 = (2 * A + 2) + 1 + (2 * A + 10) by ring, ď ϊ, ď ϊ, Real.rpow_one]
      have ό : 4 * Real.sqrt L * Y ^ (a + 1) * T ≤ 4 * L * (4 * (n : ℝ) ^ 2 / Real.exp (Real.sqrt L)) * T := by gcongr
      refine (ό.trans_eq ?_).trans ((ă ((div_le_one (Real.exp_pos _)).mpr ύ) (by positivity)).trans_eq (mul_one _))
      dsimp [U, T]; rw [ϙ]; field_simp [(ċ ϊ (2 * A + 2)).ne', (Real.exp_pos _).ne']; ring
    have Ϭ : 4 * Real.sqrt L * Y ^ (c + 1) / T ^ 2 ≤ 48 * U := by
      have ό : L ^ (2 * A + 2) * L / T ^ 2 ≤ 1 / 2 := by
        dsimp [T]; rw [div_le_iff₀ (by positivity), ← Real.rpow_add_one ϊ.ne', ← Real.rpow_natCast _ 2, ← Real.rpow_mul ϊ.le]
        have ϸ : L ^ (2 * A + 2 + 1) * 2 ≤ L ^ (2 * A + 2 + 1 + 1) := by
          rw [Real.rpow_add_one ϊ.ne' (2 * A + 2 + 1)]; exact ă (by linarith) (Ď ϊ.le _)
        have Ϸ : L ^ (2 * A + 2 + 1 + 1) ≤ L ^ ((2 * A + 10) * (2 : ℝ)) :=
          Č (by linarith) (by linarith)
        rw [Nat.cast_ofNat]; linarith
      have ϔ : 4 * Real.sqrt L * Y ^ (c + 1) / T ^ 2 ≤ 4 * L * (24 * (n : ℝ) ^ 2) / T ^ 2 := by gcongr
      refine (ϔ.trans_eq ?_).trans ((ă ό (show 0 ≤ 96 * U by positivity)).trans_eq (by ring))
      dsimp [U]; field_simp [(ċ ϊ (2 * A + 2)).ne', (ĭ ϐ).ne']; ring
    linarith
  have Ϝ : n ≤ ⌊(n : ℝ) + h⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have Ϟ : (h : ℂ) * (∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k) =
      Ń5 χ ((n : ℝ) + h) - Ń5 χ (n : ℝ) -
      (∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)) := by
    dsimp [Ń5]; rw [Nat.floor_natCast,
      show Ě 1 ⌊(n : ℝ) + h⌋₊ = Ě 1 n ∪ Finset.Ioc n ⌊(n : ℝ) + h⌋₊ by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr λ _ a b ↦ by simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega),
      add_sub_right_comm, add_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl λ _ _ ↦ by push_cast; ring
  have Ϣ : ‖∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)‖ ≤
      h * ((h + 1) * Ă ((n : ℝ) + h)) := by
    refine (norm_sum_le _ _).trans ((Ļ (g := λ _ ↦ h * Ă ((n : ℝ) + h)) λ k hk ↦ ?_).trans ?_)
    · rw [Finset.mem_Ioc] at hk
      have ϝ : (k : ℝ) ≤ n + h := (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (by positivity))
      rw [ē, ē, norm_real, Ē, Ę (Ĉ k),
        show ((((n : ℝ) + h : ℝ) : ℂ) - k) = (((n : ℝ) + h - k : ℝ) : ℂ) by push_cast; ring,
        norm_real, Ē, Ę (by linarith)]
      have ό : ā k * ‖χ k‖ ≤ Ă ((n : ℝ) + h) :=
        (İ (Ĉ k) (χ.norm_le_one k)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (đ (Nat.cast_pos.mpr (by omega)) ϝ))
      exact (Ġ ό (show (n : ℝ) + h - k ≤ h by linarith [show (n : ℝ) < k from Nat.cast_lt.mpr hk.1])
        (by linarith) (Đ (by linarith))).trans_eq (mul_comm _ _)
    · rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      have Ϩ : ((⌊(n : ℝ) + h⌋₊ - n : ℕ) : ℝ) ≤ h + 1 := by rw [Nat.cast_sub Ϝ]; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ n + h)]
      exact (Ą Ϩ (ĕ ώ.le (Đ (by linarith)))).trans_eq (by ring)
  have ϑ := congr_arg norm Ϟ
  rw [ē, norm_real, Ē, ĸ ώ] at ϑ
  have ϓ : h * ‖∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k‖ ≤
      800 * U + h * ((h + 1) * Ă ((n : ℝ) + h)) := by
    linarith [Ϥ ((n : ℝ) + h) (by linarith) (by linarith), Ϥ (n : ℝ) le_rfl (by linarith),
      Ī (Ń5 χ ((n : ℝ) + h) - Ń5 χ (n : ℝ))
        (∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)),
      Ī (Ń5 χ ((n : ℝ) + h)) (Ń5 χ (n : ℝ))]
  have Ϙ : 800 * U / h = 800 * V := by
    dsimp [U, V, h]; rw [show L ^ (2 * A + 2) = L ^ A * L ^ (A + 2) by rw [← ď ϊ]; congr 1; ring]
    field_simp [ϋ.ne', (ċ ϊ A).ne', (ċ ϊ (A + 2)).ne']
  have ϫ : (h + 1) * Ă ((n : ℝ) + h) ≤ 4 * V := by
    have ό := đ (by positivity) (show (n : ℝ) + h ≤ 2 * n by linarith)
    rw [ĺ (by norm_num) ϋ.ne'] at ό
    have ϒ : Ă ((n : ℝ) + h) ≤ 2 * L := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine ((Ġ (show h + 1 ≤ 2 * h by linarith) ϒ (Đ (by linarith)) (by positivity)).trans_eq ?_).trans
      ((ă ((div_le_one ϊ).mpr (by linarith : 1 ≤ L)) (by positivity)).trans_eq (mul_one _))
    dsimp [h, V]; rw [show L ^ (A + 2) = L ^ A * L ^ 2 by rw [← Real.rpow_natCast L 2, ← ď ϊ]; push_cast; rfl]
    field_simp [(ċ ϊ A).ne', ϊ.ne']; ring
  have ϗ := (le_div_iff₀' ώ).mpr ϓ
  rw [add_div, mul_div_cancel_left₀ _ ώ.ne', Ϙ] at ϗ
  rw [show 1000 * (n : ℝ) / L ^ A = 1000 * V by dsimp [V]; ring]; linarith
end P
end

namespace V
open Filter Finset
open scoped Topology

lemma Ń0 (ϝ : ∀ B A : ℝ, 0 < B → 0 < A → ∃ K > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    ∀ (d : ℕ) [Ć d] (χ : Ā d), χ.IsPrimitive → χ ≠ 1 → (d : ℝ) ≤ Ă X ^ B →
    ‖∑ n ∈ Icc 1 X, (ā n : ℂ) * χ n‖ ≤ K * X / Ă X ^ A) :
    ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Ă x ^ B → ∀ χ : Ā d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
    ‖∑ n ∈ Icc 1 y, (ā n : ℂ) * χ n‖ ≤ C * x / Ă x ^ A := by
  intro A B Ϛ Ϣ
  obtain ⟨K, Ϩ, h⟩ := ϝ (B + 1) A (by linarith) Ϛ
  obtain ⟨T, Ϡ⟩ := eventually_atTop.mp h
  refine ⟨max 1 (K * (2 : ℝ) ^ A), ĭ (le_max_left _ _), ?_⟩
  have ϥ := ğ.eventually (Real.tendsto_sqrt_atTop.eventually (ĳ (max 3 (T : ℝ))))
  have Ϥ := ğ.eventually (Real.tendsto_log_atTop.eventually (ĳ (2 * (2 : ℝ) ^ B)))
  have ϣ := ğ.eventually ((((isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 1 / 2)).def zero_lt_one).and (ĳ (1 : ℝ))).mono λ X hX ↦ by
    simpa only [Real.norm_of_nonneg (Ď (Đ hX.2) _), Real.norm_of_nonneg (Ď (Į hX.2) _), one_mul] using hX.1)
  filter_upwards [ϥ, Ϥ, ϣ] with x ϙ ϒ ϐ
  intro d ϧ ϗ χ ϕ ϛ y Ϝ
  let _ : Ć d := ⟨by omega⟩
  rw [← Real.sqrt_eq_rpow] at ϐ
  have Ϙ : 3 ≤ Real.sqrt x := (le_max_left 3 _).trans ϙ
  have ϑ : 0 < Real.sqrt x := by linarith
  have ϊ : 0 < (x : ℝ) := Real.sqrt_pos.mp ϑ
  have ύ : 0 < Ă x := Ĳ (by positivity : 0 < 2 * (2 : ℝ) ^ B) ϒ
  have Ϗ : (y : ℝ) ≤ x := Nat.cast_le.mpr Ϝ
  by_cases ώ : (y : ℝ) ≤ Real.sqrt x
  · have ϖ : ‖∑ n ∈ Icc 1 y, (ā n : ℂ) * χ n‖ ≤ Real.sqrt x * Ă x := by
      have ϔ : (1 : ℝ) ≤ x := by nlinarith [Real.sq_sqrt ϊ.le]
      refine (norm_sum_le _ _).trans ((Ļ (g := λ _ ↦ Ă x) λ n hn ↦ ?_).trans ?_)
      · rw [ē, Ĭ, Ē, Ę (Ĉ n)]
        exact (İ (Ĉ n) (χ.norm_le_one n)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (đ (Nat.cast_pos.mpr (mem_Icc.mp hn).1) ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans Ϗ)))
      · simpa [Nat.card_Icc] using Ą ώ (Đ ϔ)
    refine ϖ.trans ?_
    calc Real.sqrt x * Ă x
        ≤ ((x : ℝ) / Ă x ^ (A + 1)) * Ă x := Ą ((le_div_iff₀ (ċ ύ _)).mpr
          ((ă ϐ (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt ϊ.le))) ύ.le
      _ = (x : ℝ) / Ă x ^ A := by rw [ď ύ, Real.rpow_one]; field_simp
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left ϊ.le (le_max_left _ _)
  · have ϓ : Real.sqrt x ≤ y := le_of_not_ge ώ
    have Ϧ : 3 ≤ (y : ℝ) := Ϙ.trans ϓ
    have ό : 0 < Ă y := Ĺ (by linarith)
    have ϋ : Ă x ≤ 2 * Ă y := by have h := đ ϑ ϓ; rw [Real.log_sqrt ϊ.le] at h; linarith
    have Ϟ : (d : ℝ) ≤ Ă y ^ (B + 1) := by
      calc (d : ℝ) ≤ Ă x ^ B := ϗ
        _ ≤ (2 * Ă y) ^ B := ķ ύ.le ϋ Ϣ.le
        _ = (2 : ℝ) ^ B * Ă y ^ B := Real.mul_rpow (by norm_num) ό.le
        _ ≤ Ă y * Ă y ^ B := Ą (by linarith) (by positivity)
        _ = Ă y ^ (B + 1) := by rw [ď ό, Real.rpow_one]; ring
    have ϡ := Ϡ y (by exact_mod_cast ((le_max_right 3 _).trans ϙ).trans ϓ) d χ ϕ ϛ Ϟ
    have ϟ : Ă x ^ A ≤ (2 : ℝ) ^ A * Ă y ^ A := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ό.le]; exact ķ ύ.le ϋ Ϛ.le
    refine ϡ.trans (le_trans (show K * y / Ă y ^ A ≤ K * (2 : ℝ) ^ A * x / Ă x ^ A from
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        calc K * y * Ă x ^ A ≤ K * y * ((2 : ℝ) ^ A * Ă y ^ A) := ă ϟ (by positivity)
          _ = (K * (2 : ℝ) ^ A * Ă y ^ A) * y := by ring
          _ ≤ (K * (2 : ℝ) ^ A * Ă y ^ A) * x := ă Ϗ (by positivity)
          _ = K * (2 : ℝ) ^ A * x * Ă y ^ A := by ring))
      (by gcongr; exact le_max_right (1 : ℝ) _))
end V

end
theorem OMA_SW5_H1.sol :
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0:ℝ), ∀ᶠ x : ℕ in Filter.atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (Real.log x)^B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤ C*x/(Real.log x)^A :=
  V.Ń0 (P.Ŀ9 B.ł1)

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA_SW5_H1.sol
