import OMAReductions.R_Green65_green_65_R1_H2_R1_H2_R1_H2_R1
/-! Port of openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (OAI.Combinatorics.SquareDifference, Apache-2.0), adapted to the pinned Mathlib. -/
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zls {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) : ‖gaussSum χ ψ‖ ^ 2 = Fintype.card F := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum_eq] at h
  have hr := congrArg Complex.re h
  simpa [Complex.mul_conj, Complex.sq_norm] using hr
lemma zhq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ a : F, ψ (a ^ 2) =
      gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ := by
  classical
  calc
    ∑ a : F, ψ (a ^ 2) =
        ∑ b : F, ∑ a ∈ (univ.filter fun a : F => a ^ 2 = b), ψ (a ^ 2) :=
      (sum_fiberwise univ (fun a : F => a ^ 2) (fun a => ψ (a ^ 2))).symm
    _ = ∑ b : F, ((quadraticChar F b : ℂ) + 1) * ψ b := by
      apply sum_congr rfl
      intro b _
      have hc : ((univ.filter fun a : F => a ^ 2 = b).card : ℂ) =
          (quadraticChar F b : ℂ) + 1 := by
        have hc' := quadraticChar_card_sqrts hF b
        simp only [Set.toFinset_ofPred] at hc'
        exact_mod_cast hc'
      simp_rw [sum_congr rfl (fun a ha => congrArg ψ (mem_filter.mp ha).2)]
      simp only [sum_const, nsmul_eq_mul, hc]
    _ = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ := by
      simp [add_mul, sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hψ, gaussSum]
lemma zlt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖∑ a : F, ψ (a ^ 2)‖ ^ 2 = Fintype.card F := by
  have hp : ψ ≠ 1 := by simpa using hψ (show (1 : F) ≠ 0 from one_ne_zero)
  rw [zhq hF hp]
  apply zls _ hψ
  exact (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr (quadraticChar_ne_one hF)
noncomputable def zJ {F : Type*} [Field F] (x : F) : ℝ :=
  by
  classical
  exact if x ≠ 0 ∧ IsSquare x then 1 else 0
lemma zhr {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x : F) : zJ x =
      ((quadraticChar F x : ℝ) + 1 - if x = 0 then 1 else 0) / 2 := by
  classical
  by_cases hx : x = 0
  · simp [hx, zJ]
  by_cases hs : IsSquare x
  · simp [zJ, hx, hs, (quadraticChar_one_iff_isSquare hx).mpr hs]
  · simp [zJ, hx, hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
lemma zcN {F : Type*} [Field F] (x : F) :
    0 ≤ zJ x := by
  classical
  unfold zJ
  split_ifs <;> norm_num
lemma zep {F : Type*} [Field F] (x : F) :
    zJ x ≤ 1 := by
  classical
  unfold zJ
  split_ifs <;> norm_num
lemma zlu {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    ∑ x : F, zJ x = (Fintype.card F - 1 : ℝ) / 2 := by
  classical
  simp_rw [zhr, sub_div, add_div, sum_sub_distrib, sum_add_distrib,
    ← sum_div]
  have hz : ∑ x : F, (quadraticChar F x : ℝ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hF
  rw [hz]
  simp only [zero_div, zero_add, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sum_ite_eq', mem_univ, ite_true]
lemma zlv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ x : F, (zJ x : ℂ) * ψ x =
      (∑ x : F, ψ (x ^ 2) - 1) / 2 := by
  classical
  rw [zhq hF hψ]
  simp_rw [zhr, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  simp_rw [sub_div, add_div, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
  have hcast (x : F) : ((if x = 0 then 1 else 0 : ℝ) : ℂ) =
      if x = 0 then 1 else 0 := by split_ifs <;> simp
  simp_rw [hcast, div_mul_eq_mul_div, ← sum_div]
  simp [AddChar.sum_eq_zero_of_ne_one hψ, gaussSum]
lemma zlw {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖∑ x : F, (zJ x : ℂ) * ψ x‖ ≤
      (Real.sqrt (Fintype.card F) + 1) / 2 := by
  have hp : ψ ≠ 1 := by simpa using hψ (show (1 : F) ≠ 0 from one_ne_zero)
  have hnorm : ‖∑ a : F, ψ (a ^ 2)‖ = Real.sqrt (Fintype.card F) := by
    rw [← zlt hF hψ, Real.sqrt_sq (norm_nonneg _)]
  rw [zlv hF hp, norm_div]
  norm_num only [Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  calc
    ‖(∑ a : F, ψ (a ^ 2)) - 1‖ ≤ ‖∑ a : F, ψ (a ^ 2)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = Real.sqrt (Fintype.card F) + 1 := by rw [hnorm, norm_one]
lemma zlx {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    ∑ k : ZMod N, star (ZMod.dft f k) * ZMod.dft g k =
      (N : ℂ) * ∑ x : ZMod N, star (f x) * g x := by
  classical
  have hs (x : ZMod N) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
    (AddChar.map_neg_eq_conj _ x).symm
  simp_rw [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul, hs, neg_neg,
    sum_mul, mul_sum]
  have hprod (k x y : ZMod N) :
      star (f x) * ZMod.stdAddChar (x * k) *
          (ZMod.stdAddChar (-(y * k)) * g y) =
      ZMod.stdAddChar (k * (x - y)) * (star (f x) * g y) := by
    rw [mul_comm (star (f x)), mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hprod]
  rw [sum_comm]
  simp_rw [sum_comm (f := fun k y : ZMod N =>
    ZMod.stdAddChar (k * ( _ - y)) * (star (f _) * g y))]
  simp_rw [← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  simp only [Nat.cast_ite, ZMod.card, Nat.cast_zero, ite_mul, zero_mul,
    sub_eq_zero, sum_ite_eq, mem_univ, ite_true]
lemma zhs {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.dft f k‖ ^ 2 =
      (N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have h := zlx f f
  simp_rw [← starRingEnd_apply, Complex.conj_mul'] at h
  exact_mod_cast h
lemma zly {N : ℕ} [NeZero N] (a b : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun x => ∑ y : ZMod N, a (x - y) * b y) k =
      ZMod.dft a k * ZMod.dft b k := by
  classical
  simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  have hshift (y : ZMod N) :
      ∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) * (a (x - y) * b y) =
        ∑ t : ZMod N, ZMod.stdAddChar (-((t + y) * k)) * (a t * b y) := by
    apply Fintype.sum_equiv (Equiv.subRight y)
    intro x
    simp
  simp_rw [hshift, add_mul, neg_add, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  ring
lemma zlz {N : ℕ} [NeZero N] (a b : ZMod N → ℂ)
    {M : ℝ} (ha : ∀ k, ‖ZMod.dft a k‖ ≤ M) :
    ∑ x : ZMod N, ‖∑ y : ZMod N, a (x - y) * b y‖ ^ 2 ≤
      M ^ 2 * ∑ y : ZMod N, ‖b y‖ ^ 2 := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (ha 0)
  have hbnd : ∑ k : ZMod N,
      ‖ZMod.dft (fun x => ∑ y : ZMod N, a (x - y) * b y) k‖ ^ 2 ≤
      M ^ 2 * ∑ k : ZMod N, ‖ZMod.dft b k‖ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [zly, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha k) 2)
      (sq_nonneg _)
  rw [zhs, zhs] at hbnd
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  nlinarith
lemma zlA {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ZMod p) :
    ‖ZMod.dft (fun x : ZMod p => (zJ x : ℂ) - 1 / 2) k‖ ≤
      (Real.sqrt p + 1) / 2 := by
  have hF : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  by_cases hk : k = 0
  · subst k
    rw [ZMod.dft_apply_zero, sum_sub_distrib]
    have hs : ∑ x : ZMod p, (zJ x : ℂ) = (p - 1 : ℂ) / 2 := by
      have hsum := zlu hF
      rw [ZMod.card] at hsum
      exact_mod_cast hsum
    rw [hs]
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have heq : (p - 1 : ℂ) / 2 - (p : ℂ) * (1 / 2) = -(1 / 2) := by ring
    rw [heq, norm_neg, norm_div, norm_one]
    norm_num only [Complex.norm_ofNat]
    linarith [Real.sqrt_nonneg (p : ℝ)]
  · let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar.mulShift (-k)
    have hn : ψ ≠ 1 := ZMod.isPrimitive_stdAddChar p (neg_ne_zero.mpr hk)
    have hψ : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hn
    have hdft : ZMod.dft (fun x : ZMod p => (zJ x : ℂ) - 1 / 2) k =
        ∑ x : ZMod p, (zJ x : ℂ) * ψ x := by
      simp only [ZMod.dft_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
      have heq (x : ZMod p) : ZMod.stdAddChar (-(x * k)) = ψ x := by
        simp [ψ, AddChar.mulShift_apply, mul_comm]
      simp_rw [heq]
      rw [← sum_mul, AddChar.sum_eq_zero_of_ne_one hn, zero_mul, sub_zero]
      apply sum_congr rfl
      intro x _
      exact mul_comm _ _
    rw [hdft]
    simpa only [ZMod.card] using zlw hF hψ
lemma zlB {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (f : ZMod p → ℝ) :
    ∑ x : ZMod p, (∑ y : ZMod p, (zJ (x - y) - 1 / 2) * f y) ^ 2 ≤
      ((Real.sqrt p + 1) / 2) ^ 2 * ∑ y : ZMod p, (f y) ^ 2 := by
  have h := zlz
    (fun x : ZMod p => (zJ x : ℂ) - 1 / 2)
    (fun x : ZMod p => (f x : ℂ)) (zlA hp)
  have hsum (x : ZMod p) :
      ∑ y : ZMod p, ((zJ (x - y) : ℂ) - 1 / 2) * (f y : ℂ) =
        ((∑ y : ZMod p, (zJ (x - y) - 1 / 2) * f y : ℝ) : ℂ) := by
    push_cast
    rfl
  simp_rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h
lemma zlC {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (f g : ZMod p → ℝ) :
    |∑ x : ZMod p, ∑ y : ZMod p,
        f x * g y * (zJ (y - x) - 1 / 2)| ≤
      ((Real.sqrt p + 1) / 2) * Real.sqrt (∑ x : ZMod p, (f x) ^ 2) *
        Real.sqrt (∑ y : ZMod p, (g y) ^ 2) := by
  let c (y : ZMod p) := ∑ x : ZMod p, (zJ (y - x) - 1 / 2) * f x
  have hc := zlB hp f
  have hcs := sum_mul_sq_le_sq_mul_sq univ g c
  have hf : 0 ≤ ∑ x : ZMod p, (f x) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hg : 0 ≤ ∑ y : ZMod p, (g y) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hM : 0 ≤ (Real.sqrt (p : ℝ) + 1) / 2 := by positivity
  have hbnd : (∑ y : ZMod p, g y * c y) ^ 2 ≤
      (((Real.sqrt p + 1) / 2) * Real.sqrt (∑ x : ZMod p, (f x) ^ 2) *
        Real.sqrt (∑ y : ZMod p, (g y) ^ 2)) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt hf, Real.sq_sqrt hg]
    calc
      _ ≤ (∑ y : ZMod p, (g y) ^ 2) * (∑ y : ZMod p, (c y) ^ 2) := hcs
      _ ≤ (∑ y : ZMod p, (g y) ^ 2) *
          (((Real.sqrt p + 1) / 2) ^ 2 * ∑ x : ZMod p, (f x) ^ 2) :=
        mul_le_mul_of_nonneg_left hc hg
      _ = _ := by ring
  have heq : (∑ x : ZMod p, ∑ y : ZMod p,
        f x * g y * (zJ (y - x) - 1 / 2)) =
      ∑ y : ZMod p, g y * c y := by
    rw [sum_comm]
    simp only [c, mul_sum]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    ring
  rw [heq]
  exact abs_le_of_sq_le_sq hbnd (mul_nonneg (mul_nonneg hM (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))
lemma zlD {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (f g : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |(∑ x : ZMod p, ∑ y : ZMod p,
        f x * g y * (zJ (y - x) - 1 / 2)) / (p : ℝ) ^ 2| ≤
      (Real.sqrt p + 1) / (2 * p) := by
  have hnp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hfp : ∑ x : ZMod p, (f x) ^ 2 ≤ (p : ℝ) := by
    calc
      _ ≤ ∑ _x : ZMod p, (1 : ℝ) := sum_le_sum (fun x _ => by
        have := (sq_le_sq₀ (abs_nonneg (f x)) zero_le_one).mpr (hf x)
        simpa only [sq_abs, one_pow] using this)
      _ = _ := by simp
  have hgp : ∑ x : ZMod p, (g x) ^ 2 ≤ (p : ℝ) := by
    calc
      _ ≤ ∑ _x : ZMod p, (1 : ℝ) := sum_le_sum (fun x _ => by
        have := (sq_le_sq₀ (abs_nonneg (g x)) zero_le_one).mpr (hg x)
        simpa only [sq_abs, one_pow] using this)
      _ = _ := by simp
  have h := zlC hp f g
  have hh : |∑ x : ZMod p, ∑ y : ZMod p,
        f x * g y * (zJ (y - x) - 1 / 2)| ≤
      ((Real.sqrt p + 1) / 2) * p := by
    calc
      _ ≤ _ := h
      _ ≤ ((Real.sqrt p + 1) / 2) * Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) := by
        gcongr
      _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hnp.le]
  rw [abs_div, abs_of_pos (pow_pos hnp 2)]
  calc
    _ ≤ (((Real.sqrt p + 1) / 2) * p) / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hh (by positivity)
    _ = _ := by field_simp
lemma zht {W X : Type*} [Fintype W] [Fintype X] [Nonempty X]
    [DecidableEq W] (u : W) (H : (W → X) → ℝ) :
    (𝔼 z : W → X, 𝔼 x : X, H (Function.update z u x)) = 𝔼 z : W → X, H z := by
  let e : ((W → X) × X) ≃ ((W → X) × X) :=
    { toFun := fun a => (Function.update a.1 u a.2, a.1 u)
      invFun := fun a => (Function.update a.1 u a.2, a.1 u)
      left_inv := by rintro ⟨z, x⟩; simp
      right_inv := by rintro ⟨z, x⟩; simp }
  have he := Fintype.expect_equiv e
    (fun a : (W → X) × X => H (Function.update a.1 u a.2))
    (fun a : (W → X) × X => H a.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [expect_const univ_nonempty] using he
lemma zlE {W X : Type*} [Fintype W] [Fintype X] [Nonempty X]
    [DecidableEq W] (u v : W) (H : (W → X) → ℝ) :
    (𝔼 z : W → X, 𝔼 x : X, 𝔼 y : X,
      H (Function.update (Function.update z u x) v y)) = 𝔼 z : W → X, H z := by
  calc
    _ = 𝔼 z : W → X, 𝔼 y : X, H (Function.update z v y) :=
      zht u (fun z => 𝔼 y : X, H (Function.update z v y))
    _ = _ := zht v H
lemma zlF {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (f g : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |𝔼 x : ZMod p, 𝔼 y : ZMod p,
        f x * g y * (zJ (y - x) - 1 / 2)| ≤
      (Real.sqrt p + 1) / (2 * p) := by
  have h := zlD hp f g hf hg
  simpa only [Fintype.expect_eq_sum_div_card, ZMod.card, ← sum_div, div_div,
    ← pow_two] using h
lemma zlG {W X : Type*} [DecidableEq W]
    (E : Finset (W × W)) (A : X → X → ℝ) {u v : W} (huv : u ≠ v)
    (he : ∀ e ∈ E, ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)))
    (z : W → X) (x y : X) :
    (∏ e ∈ E, A ((Function.update (Function.update z u x) v y) e.1)
        ((Function.update (Function.update z u x) v y) e.2)) =
      (∏ e ∈ E, if e.1 = v ∨ e.2 = v then 1 else
        A ((Function.update z u x) e.1) ((Function.update z u x) e.2)) *
      (∏ e ∈ E, if e.1 = v ∨ e.2 = v then
        A ((Function.update z v y) e.1) ((Function.update z v y) e.2) else 1) := by
  classical
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro e heE
  by_cases hv : e.1 = v ∨ e.2 = v
  · have hne1 : e.1 ≠ u := by
      have := he e heE
      aesop
    have hne2 : e.2 ≠ u := by
      have := he e heE
      aesop
    simp [hv, Function.update_apply, hne1, hne2]
  · have hv1 := (not_or.mp hv).1
    have hv2 := (not_or.mp hv).2
    simp [Function.update_apply, hv1, hv2]
lemma zlH {W X : Type*} [Fintype W] [Fintype X] [Nonempty X]
    [DecidableEq W] (E : Finset (W × W)) (A : X → X → ℝ)
    (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    {δ : ℝ} (hmix : ∀ f g : X → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |𝔼 x : X, 𝔼 y : X, f x * g y * (A x y - 1 / 2)| ≤ δ)
    {u v : W} (huv : u ≠ v)
    (he : ∀ e ∈ E, ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))) :
    |𝔼 z : W → X, (A (z u) (z v) - 1 / 2) * ∏ e ∈ E, A (z e.1) (z e.2)| ≤ δ := by
  classical
  let F (z : W → X) (x : X) := ∏ e ∈ E, if e.1 = v ∨ e.2 = v then 1 else
    A ((Function.update z u x) e.1) ((Function.update z u x) e.2)
  let G (z : W → X) (y : X) := ∏ e ∈ E, if e.1 = v ∨ e.2 = v then
    A ((Function.update z v y) e.1) ((Function.update z v y) e.2) else 1
  have hF (z : W → X) (x : X) : |F z x| ≤ 1 := by
    dsimp [F]
    rw [abs_prod]
    apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro e _
    split_ifs
    · norm_num
    · rw [abs_of_nonneg (hA0 _ _)]
      exact hA1 _ _
  have hG (z : W → X) (y : X) : |G z y| ≤ 1 := by
    dsimp [G]
    rw [abs_prod]
    apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro e _
    split_ifs
    · rw [abs_of_nonneg (hA0 _ _)]
      exact hA1 _ _
    · norm_num
  let H (z : W → X) := (A (z u) (z v) - 1 / 2) * ∏ e ∈ E, A (z e.1) (z e.2)
  have hH (z : W → X) (x y : X) :
      H (Function.update (Function.update z u x) v y) =
        F z x * G z y * (A x y - 1 / 2) := by
    dsimp [H, F, G]
    rw [zlG E A huv he]
    simp only [Function.update_of_ne huv, Function.update_self]
    ring
  change |𝔼 z : W → X, H z| ≤ δ
  rw [← zlE u v H]
  simp_rw [hH]
  calc
    _ ≤ 𝔼 z : W → X, |𝔼 x : X, 𝔼 y : X,
        F z x * G z y * (A x y - 1 / 2)| := abs_expect_le _ _
    _ ≤ δ := expect_le univ_nonempty (fun z _ => hmix (F z) (G z) (hF z) (hG z))
lemma zlI {W X : Type*} [Fintype W] [Fintype X] [Nonempty X]
    [DecidableEq W] (E : Finset (W × W)) (A : X → X → ℝ)
    (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hmix : ∀ f g : X → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |𝔼 x : X, 𝔼 y : X, f x * g y * (A x y - 1 / 2)| ≤ δ)
    (hnoloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hnoopp : ∀ e ∈ E, (e.2, e.1) ∉ E) :
    |(𝔼 z : W → X, ∏ e ∈ E, A (z e.1) (z e.2)) - (1 / 2 : ℝ) ^ E.card| ≤
      E.card * δ := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E hne ih =>
    have hloop := hnoloop e (mem_insert_self e E)
    have hcross : ∀ a ∈ E, ¬ ((a.1 = e.1 ∧ a.2 = e.2) ∨
        (a.1 = e.2 ∧ a.2 = e.1)) := by
      intro a ha h
      rcases h with h | h
      · have hae : a = e := Prod.ext h.1 h.2
        exact hne (hae ▸ ha)
      · have hae : a = (e.2, e.1) := Prod.ext h.1 h.2
        exact hnoopp e (mem_insert_self e E) (mem_insert_of_mem (hae ▸ ha))
    have herr := zlH E A hA0 hA1 hmix hloop hcross
    have hind := ih (fun a ha => hnoloop a (mem_insert_of_mem ha))
      (fun a ha hop => hnoopp a (mem_insert_of_mem ha) (mem_insert_of_mem hop))
    let S : ℝ := 𝔼 z : W → X, ∏ a ∈ E, A (z a.1) (z a.2)
    let R : ℝ := 𝔼 z : W → X,
      (A (z e.1) (z e.2) - 1 / 2) * ∏ a ∈ E, A (z a.1) (z a.2)
    have heq : (𝔼 z : W → X, ∏ a ∈ insert e E, A (z a.1) (z a.2)) =
        R + (1 / 2) * S := by
      dsimp [R, S]
      simp only [prod_insert hne, sub_mul, expect_sub_distrib, ← mul_expect]
      ring
    rw [heq, card_insert_of_notMem hne, pow_succ, Nat.cast_add, Nat.cast_one]
    have hrewrite : R + 1 / 2 * S - (1 / 2 : ℝ) ^ E.card * (1 / 2) =
        R + 1 / 2 * (S - (1 / 2 : ℝ) ^ E.card) := by ring
    rw [hrewrite]
    calc
      _ ≤ |R| + |1 / 2 * (S - (1 / 2 : ℝ) ^ E.card)| := abs_add_le _ _
      _ = |R| + 1 / 2 * |S - (1 / 2 : ℝ) ^ E.card| := by
        rw [abs_mul]
        norm_num
      _ ≤ δ + 1 / 2 * (E.card * δ) := add_le_add herr (mul_le_mul_of_nonneg_left hind (by norm_num))
      _ ≤ (E.card + 1) * δ := by nlinarith [mul_nonneg (Nat.cast_nonneg E.card) hδ]
lemma zhu {W : Type*} [Fintype W] [DecidableEq W]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (E : Finset (W × W))
    (hnoloop : ∀ e ∈ E, e.1 ≠ e.2) (hnoopp : ∀ e ∈ E, (e.2, e.1) ∉ E) :
    |(𝔼 z : W → ZMod p, ∏ e ∈ E, zJ (z e.2 - z e.1)) -
      (1 / 2 : ℝ) ^ E.card| ≤ E.card * ((Real.sqrt p + 1) / (2 * p)) := by
  exact zlI E (fun x y : ZMod p => zJ (y - x))
    (fun _ _ => zcN _) (fun _ _ => zep _)
    (by positivity) (zlF hp) hnoloop hnoopp
lemma zlJ {X Y : Type*} [Fintype X] [Fintype Y]
    (B : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    (𝔼 x : X, 𝔼 y : Y, f x * B x y * g y) ^ 4 ≤
      (𝔼 x : X, 𝔼 x' : X, 𝔼 y : Y, 𝔼 y' : Y,
        B x y * B x y' * B x' y * B x' y') *
      (𝔼 x : X, (f x) ^ 2) ^ 2 * (𝔼 y : Y, (g y) ^ 2) ^ 2 := by
  classical
  let T (x : X) := 𝔼 y : Y, B x y * g y
  let C (y y' : Y) := 𝔼 x : X, B x y * B x y'
  have h1 := expect_mul_sq_le_sq_mul_sq univ f T
  have h2 := expect_mul_sq_le_sq_mul_sq (univ : Finset (Y × Y))
    (fun yy => g yy.1 * g yy.2) (fun yy => C yy.1 yy.2)
  have hT : (𝔼 x : X, (T x) ^ 2) =
      𝔼 yy : Y × Y, (g yy.1 * g yy.2) * C yy.1 yy.2 := by
    rw [← univ_product_univ, expect_product]
    dsimp [T, C]
    simp_rw [sq, expect_mul, mul_expect]
    rw [expect_comm]
    congr 1
    ext y
    rw [expect_comm]
    congr 1
    ext y'
    apply expect_congr rfl
    intro x _
    ring
  have hgg : (𝔼 yy : Y × Y, (g yy.1 * g yy.2) ^ 2) =
      (𝔼 y : Y, (g y) ^ 2) ^ 2 := by
    rw [← univ_product_univ, expect_product]
    simp_rw [mul_pow, ← mul_expect, ← expect_mul]
    ring
  have hC : (𝔼 yy : Y × Y, (C yy.1 yy.2) ^ 2) =
      𝔼 x : X, 𝔼 x' : X, 𝔼 y : Y, 𝔼 y' : Y,
        B x y * B x y' * B x' y * B x' y' := by
    rw [← univ_product_univ, expect_product]
    dsimp [C]
    simp_rw [sq, expect_mul, mul_expect]
    rw [expect_comm]
    simp_rw [expect_comm (univ : Finset Y) (univ : Finset X)]
    rw [expect_comm]
    apply expect_congr rfl
    intro x _
    apply expect_congr rfl
    intro x' _
    apply expect_congr rfl
    intro y _
    apply expect_congr rfl
    intro y' _
    ring
  rw [hgg, hC, ← hT] at h2
  have hF : 0 ≤ 𝔼 x : X, (f x) ^ 2 := expect_nonneg (fun _ _ => sq_nonneg _)
  have hT0 : 0 ≤ 𝔼 x : X, (T x) ^ 2 := expect_nonneg (fun _ _ => sq_nonneg _)
  have hrewrite : (𝔼 x : X, 𝔼 y : Y, f x * B x y * g y) =
      𝔼 x : X, f x * T x := by
    dsimp [T]
    simp_rw [mul_expect, mul_assoc]
  rw [hrewrite, show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  calc
    _ ≤ ((𝔼 x : X, (f x) ^ 2) * (𝔼 x : X, (T x) ^ 2)) ^ 2 :=
      (sq_le_sq₀ (sq_nonneg _) (mul_nonneg hF hT0)).mpr h1
    _ = (𝔼 x : X, (f x) ^ 2) ^ 2 * (𝔼 x : X, (T x) ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (𝔼 x : X, (f x) ^ 2) ^ 2 *
        ((𝔼 y : Y, (g y) ^ 2) ^ 2 *
          (𝔼 x : X, 𝔼 x' : X, 𝔼 y : Y, 𝔼 y' : Y,
            B x y * B x y' * B x' y * B x' y')) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
def zck {I J A B : Type*} (dir : I → J → Bool)
    (e : (I × J) × (A × B)) : ((I × A) ⊕ (J × B)) × ((I × A) ⊕ (J × B)) :=
  if dir e.1.1 e.1.2 then
    (Sum.inl (e.1.1, e.2.1), Sum.inr (e.1.2, e.2.2))
  else (Sum.inr (e.1.2, e.2.2), Sum.inl (e.1.1, e.2.1))
lemma zhv {I J A B : Type*} (dir : I → J → Bool) :
    Function.Injective (zck (A := A) (B := B) dir) := by
  rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ ⟨⟨i',j'⟩,⟨a',b'⟩⟩ h
  dsimp [zck] at h
  split_ifs at h <;> simp_all only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, and_false]
lemma zlK {I J A B : Type*} (dir : I → J → Bool)
    (e : (I × J) × (A × B)) :
    (zck dir e).1 ≠ (zck dir e).2 := by
  dsimp [zck]
  split_ifs <;> simp
lemma zlL {I J A B : Type*} (dir : I → J → Bool)
    (e e' : (I × J) × (A × B)) :
    zck dir e' ≠ ((zck dir e).2, (zck dir e).1) := by
  rcases e with ⟨⟨i,j⟩,⟨a,b⟩⟩
  rcases e' with ⟨⟨i',j'⟩,⟨a',b'⟩⟩
  dsimp [zck]
  split_ifs <;> simp_all only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, not_false_eq_true]
  all_goals rintro ⟨⟨hi,ha⟩,⟨hj,hb⟩⟩; subst_vars; simp_all
noncomputable def zL {I J : Type*} {p : ℕ} [Fact p.Prime]
    (E : Finset (I × J)) (dir : I → J → Bool) (x : I → ZMod p) (y : J → ZMod p) : ℝ :=
  ∏ e ∈ E, if dir e.1 e.2 then zJ (y e.2 - x e.1)
    else zJ (x e.1 - y e.2)
lemma zlM {I J A B : Type*}
    [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (E : Finset (I × J)) (dir : I → J → Bool) (F : Finset (A × B)) :
    |(𝔼 z : (I × A) ⊕ (J × B) → ZMod p,
        ∏ ab ∈ F, zL E dir (fun i => z (Sum.inl (i, ab.1)))
          (fun j => z (Sum.inr (j, ab.2)))) - (1 / 2 : ℝ) ^ (E.card * F.card)| ≤
      (E.card * F.card : ℕ) * ((Real.sqrt p + 1) / (2 * p)) := by
  classical
  let G := (E ×ˢ F).image (zck dir)
  have hnoloop : ∀ e ∈ G, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact zlK dir a
  have hnoopp : ∀ e ∈ G, (e.2, e.1) ∉ G := by
    intro e he h
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    obtain ⟨a', _, ha'⟩ := mem_image.mp h
    exact zlL dir a a' ha'
  have hc : G.card = E.card * F.card := by
    rw [card_image_of_injective _ (zhv dir), card_product]
  have hprod (z : (I × A) ⊕ (J × B) → ZMod p) :
      (∏ e ∈ G, zJ (z e.2 - z e.1)) =
        ∏ ab ∈ F, zL E dir (fun i => z (Sum.inl (i, ab.1)))
          (fun j => z (Sum.inr (j, ab.2))) := by
    rw [prod_image (zhv dir).injOn, prod_product, prod_comm]
    apply prod_congr rfl
    intro ab _
    dsimp [zL]
    apply prod_congr rfl
    intro ij _
    dsimp [zck]
    split_ifs <;> rfl
  have h := zhu hp G hnoloop hnoopp
  simpa only [hc, hprod] using h
lemma zlN {T X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq T] (S : Finset T) (hS : S.Nonempty) (K : T → X → ℝ)
    {c δ : ℝ} (hc : |c| ≤ 1) (hδ : 0 ≤ δ)
    (hmom : ∀ F ⊆ S, |(𝔼 x : X, ∏ i ∈ F, K i x) - c ^ F.card| ≤ F.card * δ) :
    |𝔼 x : X, ∏ i ∈ S, (K i x - c)| ≤
      (∑ F ∈ S.powerset, (F.card : ℝ)) * δ := by
  classical
  have hmain : (∑ F ∈ S.powerset, c ^ F.card * (-c) ^ (S \ F).card) = 0 := by
    have h := prod_add (fun _ : T => c) (fun _ : T => -c) S
    simpa [hS.card_pos.ne'] using h.symm
  have hexpand : (𝔼 x : X, ∏ i ∈ S, (K i x - c)) =
      ∑ F ∈ S.powerset, (𝔼 x : X, ∏ i ∈ F, K i x) * (-c) ^ (S \ F).card := by
    simp_rw [sub_eq_add_neg, prod_add, prod_const, expect_sum_comm, ← expect_mul]
  rw [hexpand, ← sub_zero (∑ F ∈ S.powerset,
    (𝔼 x : X, ∏ i ∈ F, K i x) * (-c) ^ (S \ F).card), ← hmain, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ F ∈ S.powerset,
        |((𝔼 x : X, ∏ i ∈ F, K i x) - c ^ F.card) * (-c) ^ (S \ F).card| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ F ∈ S.powerset, (F.card : ℝ) * δ := by
      apply sum_le_sum
      intro F hF
      rw [abs_mul]
      have hpow : |(-c) ^ (S \ F).card| ≤ 1 := by
        rw [abs_pow, abs_neg]
        exact pow_le_one₀ (abs_nonneg _) hc
      calc
        _ ≤ (F.card * δ) * 1 :=
          mul_le_mul (hmom F (mem_powerset.mp hF)) hpow (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hδ)
        _ = _ := mul_one _
    _ = _ := (sum_mul _ _ _).symm
def zlO (I J X : Type*) :
    ((I × Bool) ⊕ (J × Bool) → X) ≃ ((I → X) × (I → X)) × ((J → X) × (J → X)) where
  toFun z := ((fun i => z (.inl (i, false)), fun i => z (.inl (i, true))),
    (fun j => z (.inr (j, false)), fun j => z (.inr (j, true))))
  invFun z := fun w => match w with
    | .inl (i, false) => z.1.1 i
    | .inl (i, true) => z.1.2 i
    | .inr (j, false) => z.2.1 j
    | .inr (j, true) => z.2.2 j
  left_inv z := by funext w; rcases w with ⟨i, b⟩ | ⟨j, b⟩ <;> cases b <;> rfl
  right_inv z := rfl
lemma zlP {I J X : Type*} [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq I] [DecidableEq J]
    (H : (I → X) → (I → X) → (J → X) → (J → X) → ℝ) :
    (𝔼 z : (I × Bool) ⊕ (J × Bool) → X,
      H (fun i => z (.inl (i, false))) (fun i => z (.inl (i, true)))
        (fun j => z (.inr (j, false))) (fun j => z (.inr (j, true)))) =
      𝔼 x : I → X, 𝔼 x' : I → X, 𝔼 y : J → X, 𝔼 y' : J → X, H x x' y y' := by
  classical
  calc
    _ = 𝔼 z : ((I → X) × (I → X)) × ((J → X) × (J → X)),
        H z.1.1 z.1.2 z.2.1 z.2.2 :=
      Fintype.expect_equiv (zlO I J X) _ _ (fun _ => rfl)
    _ = _ := by simp_rw [← univ_product_univ, expect_product]
lemma zlQ {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (E : Finset (I × J)) (dir : I → J → Bool) :
    |𝔼 x : I → ZMod p, 𝔼 x' : I → ZMod p,
      𝔼 y : J → ZMod p, 𝔼 y' : J → ZMod p,
        (zL E dir x y - (1 / 2 : ℝ) ^ E.card) *
        (zL E dir x y' - (1 / 2 : ℝ) ^ E.card) *
        (zL E dir x' y - (1 / 2 : ℝ) ^ E.card) *
        (zL E dir x' y' - (1 / 2 : ℝ) ^ E.card)| ≤
      32 * E.card * ((Real.sqrt p + 1) / (2 * p)) := by
  classical
  let S : Finset (Bool × Bool) := univ
  let K (ab : Bool × Bool) (z : (I × Bool) ⊕ (J × Bool) → ZMod p) :=
    zL E dir (fun i => z (.inl (i, ab.1))) (fun j => z (.inr (j, ab.2)))
  have h := zlN S univ_nonempty K
    (c := (1 / 2 : ℝ) ^ E.card) (δ := E.card * ((Real.sqrt p + 1) / (2 * p)))
    (by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num))
    (by positivity) (fun F _ => by
      have h := zlM hp E dir F
      simpa only [K, pow_mul, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h)
  have hsum : (∑ F ∈ S.powerset, (F.card : ℝ)) = 32 := by
    rw [sum_powerset_apply_card]
    norm_num [S, Fintype.card_prod, Fintype.card_bool, sum_range_succ, Nat.choose]
  rw [hsum] at h
  have heq : (𝔼 z : (I × Bool) ⊕ (J × Bool) → ZMod p,
      ∏ ab ∈ S, (K ab z - (1 / 2 : ℝ) ^ E.card)) =
      𝔼 x : I → ZMod p, 𝔼 x' : I → ZMod p,
        𝔼 y : J → ZMod p, 𝔼 y' : J → ZMod p,
          (zL E dir x y - (1 / 2 : ℝ) ^ E.card) *
          (zL E dir x y' - (1 / 2 : ℝ) ^ E.card) *
          (zL E dir x' y - (1 / 2 : ℝ) ^ E.card) *
          (zL E dir x' y' - (1 / 2 : ℝ) ^ E.card) := by
    rw [← zlP]
    apply expect_congr rfl
    intro z _
    simp only [S, K, Fintype.prod_prod_type, Fintype.prod_bool]
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h
lemma zhw {p : ℕ} [Fact p.Prime] :
    (Real.sqrt p + 1) / (2 * p) ≤ (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.Prime.one_lt Fact.out).le
  have hs : (1 : ℝ) ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp1
  rw [show -(1 : ℝ) / 2 = 1 / 2 - 1 by norm_num, Real.rpow_sub hp,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  apply (div_le_div_iff₀ (by positivity) hp).mpr
  nlinarith
lemma zhx {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (E : Finset (I × J)) (dir : I → J → Bool)
    (f : (I → ZMod p) → ℝ) (g : (J → ZMod p) → ℝ) :
    |𝔼 x : I → ZMod p, 𝔼 y : J → ZMod p,
      f x * (zL E dir x y - (1 / 2 : ℝ) ^ E.card) * g y| ≤
      (32 * E.card : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (-(1 : ℝ) / 8) *
        Real.sqrt (𝔼 x : I → ZMod p, (f x) ^ 2) *
        Real.sqrt (𝔼 y : J → ZMod p, (g y) ^ 2) := by
  let B (x : I → ZMod p) (y : J → ZMod p) :=
    zL E dir x y - (1 / 2 : ℝ) ^ E.card
  let C : ℝ := (32 * E.card : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (-(1 : ℝ) / 8)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCp : C ^ 4 = 32 * E.card * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
    dsimp [C]
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have ht := zlQ hp E dir
  have ht' : (𝔼 x : I → ZMod p, 𝔼 x' : I → ZMod p,
      𝔼 y : J → ZMod p, 𝔼 y' : J → ZMod p,
        B x y * B x y' * B x' y * B x' y') ≤ C ^ 4 := by
    calc
      _ ≤ |𝔼 x : I → ZMod p, 𝔼 x' : I → ZMod p,
        𝔼 y : J → ZMod p, 𝔼 y' : J → ZMod p,
          B x y * B x y' * B x' y * B x' y'| := le_abs_self _
      _ ≤ 32 * E.card * ((Real.sqrt p + 1) / (2 * p)) := ht
      _ ≤ 32 * E.card * (p : ℝ) ^ (-(1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left zhw (by positivity)
      _ = _ := hCp.symm
  have hF : 0 ≤ 𝔼 x : I → ZMod p, (f x) ^ 2 :=
    expect_nonneg (fun _ _ => sq_nonneg _)
  have hG : 0 ≤ 𝔼 y : J → ZMod p, (g y) ^ 2 :=
    expect_nonneg (fun _ _ => sq_nonneg _)
  have h4 : (𝔼 x : I → ZMod p, 𝔼 y : J → ZMod p, f x * B x y * g y) ^ 4 ≤
      (C * Real.sqrt (𝔼 x : I → ZMod p, (f x) ^ 2) *
        Real.sqrt (𝔼 y : J → ZMod p, (g y) ^ 2)) ^ 4 := by
    calc
      _ ≤ (𝔼 x : I → ZMod p, 𝔼 x' : I → ZMod p,
          𝔼 y : J → ZMod p, 𝔼 y' : J → ZMod p,
            B x y * B x y' * B x' y * B x' y') *
          (𝔼 x : I → ZMod p, (f x) ^ 2) ^ 2 *
          (𝔼 y : J → ZMod p, (g y) ^ 2) ^ 2 := zlJ B f g
      _ ≤ C ^ 4 * (𝔼 x : I → ZMod p, (f x) ^ 2) ^ 2 *
          (𝔼 y : J → ZMod p, (g y) ^ 2) ^ 2 := by gcongr
      _ = _ := by
        have hf4 : (Real.sqrt (𝔼 x : I → ZMod p, (f x) ^ 2)) ^ 4 =
            (𝔼 x : I → ZMod p, (f x) ^ 2) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hF]
        have hg4 : (Real.sqrt (𝔼 y : J → ZMod p, (g y) ^ 2)) ^ 4 =
            (𝔼 y : J → ZMod p, (g y) ^ 2) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hG]
        calc
          _ = C ^ 4 * (Real.sqrt (𝔼 x : I → ZMod p, (f x) ^ 2)) ^ 4 *
              (Real.sqrt (𝔼 y : J → ZMod p, (g y) ^ 2)) ^ 4 := by rw [hf4, hg4]
          _ = _ := by ring
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp
  have habs (a : ℝ) : |a| ^ 4 = a ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  simpa only [habs] using h4
lemma zlR {I : Type*} [Fintype I]
    {A : Matrix I I ℝ} (hA : A.PosSemidef) (k : ℕ) :
    (Matrix.of fun i j => A i j ^ k).PosSemidef := by
  induction k with
  | zero => simpa [Matrix.vecMulVec] using Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℝ))
  | succ k hk => simpa [Matrix.hadamard, pow_succ] using hk.hadamard hA
lemma zlS {I : Type*} [Fintype I]
    {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    (Matrix.of fun i j => Real.exp (A i j)).PosSemidef := by
  classical
  let T (n : ℕ) : Matrix I I ℝ :=
    ∑ k ∈ range n, (Nat.factorial k : ℝ)⁻¹ • (Matrix.of fun i j => A i j ^ k)
  have hT (n : ℕ) : (T n).PosSemidef := by
    exact Matrix.posSemidef_sum (range n) fun k _ =>
      (zlR hA k).smul (by positivity)
  have ht (i j : I) : Filter.Tendsto (fun n => T n i j)
      Filter.atTop (nhds (Real.exp (A i j))) := by
    simpa [T, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (A i j)).tendsto_sum_nat
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    rw [show A j i = A i j by simpa using hA.isHermitian.apply i j]
  · have ht' : Filter.Tendsto (fun n => star v ⬝ᵥ (T n).mulVec v)
        Filter.atTop (nhds (star v ⬝ᵥ (Matrix.of fun i j => Real.exp (A i j)).mulVec v)) := by
      simp only [dotProduct, Matrix.mulVec]
      apply tendsto_finsetSum
      intro i _
      apply Filter.Tendsto.const_mul
      apply tendsto_finsetSum
      intro j _
      exact (ht i j).mul_const _
    apply ge_of_tendsto ht'
    exact Filter.Eventually.of_forall fun n =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hT n)).2 v
lemma zlT {I L : Type*} [Fintype I]
    (s : Finset L) (A : L → Matrix I I ℝ) (hA : ∀ l ∈ s, (A l).PosSemidef) :
    (Matrix.of fun i j => ∏ l ∈ s, A l i j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Matrix.vecMulVec] using
      Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℝ))
  | @insert l s hl hs =>
    simpa [prod_insert hl, Matrix.hadamard] using
      (hA l (mem_insert_self _ _)).hadamard
        (hs fun k hk => hA k (mem_insert_of_mem hk))
lemma zlU {I L : Type*} [Fintype I]
    (s : Finset L) (a : L → ℝ) (A : L → Matrix I I ℝ)
    (ha : ∀ l ∈ s, 0 ≤ a l) (hA : ∀ l ∈ s, (A l).PosSemidef) :
    (Matrix.of fun i j => (∏ l ∈ s, (1 + a l * A l i j)) -
      (∏ l ∈ s, a l) * (∏ l ∈ s, A l i j)).PosSemidef := by
  classical
  have hOne : (Matrix.of fun _ _ : I => (1 : ℝ)).PosSemidef := by
    simpa [Matrix.vecMulVec] using Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℝ))
  induction s using Finset.induction_on with
  | empty =>
    convert (Matrix.PosSemidef.zero : (0 : Matrix I I ℝ).PosSemidef) using 1
    ext i j
    simp
  | @insert l s hl hs =>
    have hal := ha l (mem_insert_self _ _)
    have hAl := hA l (mem_insert_self _ _)
    have has : ∀ k ∈ s, 0 ≤ a k := fun k hk => ha k (mem_insert_of_mem hk)
    have hAs : ∀ k ∈ s, (A k).PosSemidef := fun k hk => hA k (mem_insert_of_mem hk)
    have hfactors (k : L) (hk : k ∈ s) :
        (Matrix.of fun i j => 1 + a k * A k i j).PosSemidef := by
      convert hOne.add ((hAs k hk).smul (has k hk)) using 1
      ext i j
      simp [Matrix.add_apply, Matrix.smul_apply]
    have hc := zlT s
      (fun k => Matrix.of fun i j => 1 + a k * A k i j) hfactors
    have hd := hc.add ((hAl.hadamard (hs has hAs)).smul hal)
    convert hd using 1
    ext i j
    simp only [Matrix.of_apply, prod_insert hl, Matrix.add_apply, Matrix.smul_apply,
      Matrix.hadamard_apply, smul_eq_mul]
    ring
lemma zlV {I J : Type*} [Fintype I] [DecidableEq J]
    (f : I → J) : (Matrix.of fun i j => if f i = f j then (1 : ℝ) else 0).PosSemidef := by
  have hd : (Matrix.diagonal (fun _ : J => (1 : ℝ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun _ => zero_le_one)
  simpa [Matrix.submatrix, Matrix.diagonal_apply] using hd.submatrix f
lemma zlW {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (κ : ℝ) (hκ : 0 ≤ κ) :
    (Matrix.of fun j k : I → J =>
      Real.exp (κ * ∑ x : I, if j x = k x then (1 : ℝ) else 0) -
      (Real.exp κ - 1) ^ Fintype.card I * (if j = k then 1 else 0)).PosSemidef := by
  classical
  have h := zlU (univ : Finset I) (fun _ => Real.exp κ - 1)
    (fun x => Matrix.of fun j k : I → J => if j x = k x then (1 : ℝ) else 0)
    (fun _ _ => sub_nonneg.mpr (Real.one_le_exp_iff.mpr hκ))
    (fun x _ => zlV (fun j : I → J => j x))
  convert h using 1
  ext j k
  simp only [Matrix.of_apply, prod_const, card_univ, prod_boole, mem_univ, forall_true_left]
  simp only [← funext_iff]
  congr 1
  rw [mul_sum, Real.exp_sum]
  apply prod_congr rfl
  intro x _
  split_ifs with hx <;> simp
lemma posSemidef_gram {I K : Type*} [Fintype I] [Fintype K]
    {A : Matrix I I ℝ} (hA : A.PosSemidef) (v : K → I → ℝ) :
    (Matrix.of fun j k => ∑ x : I, ∑ y : I, v j x * A x y * v k y).PosSemidef := by
  convert hA.mul_mul_conjTranspose_same (Matrix.of v) using 1
  ext j k
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    sum_mul]
  rw [sum_comm]
noncomputable def zap {I J : Type*} [Fintype I] [DecidableEq J]
    (A : Matrix I I ℝ) (j k : I → J) : ℝ :=
  ∑ x : I, ∑ y : I, A x y * (if j x = k y then 1 else 0)
lemma zlX {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    (Matrix.of (zap (J := J) A)).PosSemidef := by
  classical
  have h (a : J) := posSemidef_gram hA (fun j : I → J =>
    fun x => if j x = a then (1 : ℝ) else 0)
  convert Matrix.posSemidef_sum univ (fun a _ => h a) using 1
  ext j k
  simp only [Matrix.of_apply, Matrix.sum_apply, zap]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp [ite_mul, mul_ite, eq_comm]
lemma zlY {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℝ) (κ : ℝ) (j k : I → J) :
    zap (A - κ • 1) j k = zap A j k -
      κ * ∑ x : I, if j x = k x then (1 : ℝ) else 0 := by
  simp only [zap, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, sub_mul, sum_sub_distrib]
  congr 1
  have hxy (x y : I) : κ * (if x = y then (1 : ℝ) else 0) *
      (if j x = k y then 1 else 0) =
      if y = x then κ * (if j x = k x then 1 else 0) else 0 := by
    by_cases h : y = x
    · subst y; simp
    · simp [h, Ne.symm h]
  simp_rw [hxy]
  simp only [sum_ite_eq', mem_univ, ite_true]
  rw [mul_sum]
lemma zlZ {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hA : (A - κ • 1).PosSemidef) :
    (Matrix.of (fun j k : I → J => Real.exp (zap A j k)) -
      (Real.exp κ - 1) ^ Fintype.card I • 1).PosSemidef := by
  classical
  let lam := (Real.exp κ - 1) ^ Fintype.card I
  let D := Matrix.of (zap (J := J) (A - κ • 1))
  let R := Matrix.of (fun j k => Real.exp (D j k))
  have hD : D.PosSemidef := zlX hA
  have hR : R.PosSemidef := zlS hD
  have hlam : 0 ≤ lam := pow_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hκ)) _
  have hdiag : (Matrix.diagonal (fun j => lam * (R j j - 1))).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro j
    apply mul_nonneg hlam
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr hD.diag_nonneg)
  let E := Matrix.of fun j k : I → J =>
    Real.exp (κ * ∑ x : I, if j x = k x then (1 : ℝ) else 0) -
      lam * (if j = k then 1 else 0)
  have hE : E.PosSemidef := zlW κ hκ
  have hmat : (Matrix.of (fun j k : I → J => Real.exp (zap A j k)) -
      lam • 1) = E.hadamard R + Matrix.diagonal (fun j => lam * (R j j - 1)) := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.add_apply, Matrix.hadamard_apply, Matrix.diagonal_apply, smul_eq_mul]
    have he : Real.exp (zap A j k) =
        Real.exp (κ * ∑ x : I, if j x = k x then (1 : ℝ) else 0) * R j k := by
      dsimp [R, D]
      rw [zlY, Real.exp_sub]
      field_simp
    rw [he]
    dsimp only [E, Matrix.of_apply]
    by_cases hjk : j = k
    · subst k
      simp only [ite_true]
      ring
    · simp only [hjk, ite_false, mul_zero, sub_zero, add_zero]
  change (Matrix.of (fun j k : I → J => Real.exp (zap A j k)) -
    lam • (1 : Matrix (I → J) (I → J) ℝ)).PosSemidef
  rw [hmat]
  exact (hE.hadamard hR).add hdiag
lemma zma {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (hdom : ∀ i, ∑ j ∈ univ.erase i, |A i j| ≤ A i i) : A.PosSemidef := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have hμ : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i) := by
    apply Module.End.HasEigenvalue.of_mem_spectrum
    change hA.eigenvalues i ∈ spectrum ℝ (Matrix.toLinAlgEquiv' A)
    rw [AlgEquiv.spectrum_eq]
    exact hA.eigenvalues_mem_spectrum_real i
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  simp only [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs] at hk
  have ht := (abs_le.mp hk).1
  have hd := hdom k
  change 0 ≤ hA.eigenvalues i
  linarith
lemma zmb {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (κ : ℝ)
    (hdom : ∀ i, κ + ∑ j ∈ univ.erase i, |A i j| ≤ A i i) :
    (A - κ • 1).PosSemidef := by
  apply zma
    (hA.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])))
  intro i
  calc
    ∑ j ∈ univ.erase i, |(A - κ • 1) i j| = ∑ j ∈ univ.erase i, |A i j| := by
      apply sum_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      simp [Matrix.sub_apply, Matrix.smul_apply, Ne.symm hji]
    _ ≤ A i i - κ := by linarith [hdom i]
    _ = (A - κ • 1) i i := by simp
lemma zmc {I : Type*} [Fintype I] [DecidableEq I]
    {C : Matrix I I ℝ} {lam : ℝ} (hC : (C - lam • 1).PosSemidef) (v : I → ℝ) :
    lam * ∑ i, (v i) ^ 2 ≤ ∑ i, ∑ j, v i * C i j * v j := by
  have h := hC.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub] at h
  have hid : star v ⬝ᵥ (lam • (1 : Matrix I I ℝ)).mulVec v = lam * ∑ i, (v i) ^ 2 := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct,
      Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hc : star v ⬝ᵥ C.mulVec v = ∑ i, ∑ j, v i * C i j * v j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, mul_sum, mul_assoc]
  rw [hid, hc] at h
  linarith
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zmd {I : Type*} [Fintype I] [DecidableEq I]
    {C : Matrix I I ℝ} {lam : ℝ} (hC : (C - lam • 1).PosSemidef) (hlam : 0 ≤ lam)
    (a f : I → ℝ) (ha : ∀ i, 1 ≤ a i) :
    lam * ∑ i, (f i) ^ 2 ≤ ∑ i, ∑ j, (a i * f i) * C i j * (a j * f j) := by
  calc
    lam * ∑ i, (f i) ^ 2 ≤ lam * ∑ i, (a i * f i) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hlam
      apply sum_le_sum
      intro i _
      have ha2 : 0 ≤ (a i) ^ 2 - 1 := by nlinarith [ha i]
      nlinarith [mul_nonneg ha2 (sq_nonneg (f i))]
    _ ≤ _ := zmc hC _
lemma zme {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hA : (A - κ • 1).PosSemidef) (a f : (I → J) → ℝ) (ha : ∀ j, 1 ≤ a j) :
    ((Real.exp κ - 1) ^ Fintype.card I / (Fintype.card J : ℝ) ^ Fintype.card I) *
      (𝔼 j : I → J, (f j) ^ 2) ≤
      𝔼 j : I → J, 𝔼 k : I → J,
        (a j * f j) * Real.exp (zap A j k) * (a k * f k) := by
  classical
  have h := zmd (zlZ A κ hκ hA)
    (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hκ)) _) a f ha
  have hd := div_le_div_of_nonneg_right h
    (sq_nonneg (Fintype.card (I → J) : ℝ))
  simp only [Matrix.of_apply] at hd
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow, ← sum_div,
    div_div] at hd ⊢
  convert hd using 1 <;> first | rfl | ring
abbrev zu (B : Type*) (h : ℕ) := B → Equiv.Perm (Fin h)
abbrev zaU (h : ℕ) := {p : Fin h × Fin h // p.1 < p.2}
def zaF {B : Type*} [DecidableEq B] {h : ℕ}
    (v : zu B h) (b : B) (p : zaU h) : zu B h :=
  Function.update v b (v b * Equiv.swap p.1.1 p.1.2)
def reflect {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) (α β : Fin h) (v : zu B h) : zu B h :=
  Function.update v b (Equiv.swap α β * v b)
def zbo {B : Type*} {h : ℕ} (b : B) (α β : Fin h) (v : zu B h) : Prop :=
  (v b).symm α < (v b).symm β
instance zAE {B : Type*} {h : ℕ} (b : B) (α β : Fin h) :
    DecidablePred (zbo b α β) :=
  fun v => inferInstanceAs (Decidable ((v b).symm α < (v b).symm β))
lemma zhy {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) (p : zaU h) : Function.Involutive (fun v : zu B h => zaF v b p) := by
  intro v
  ext a
  by_cases hab : a = b
  · subst a
    simp [zaF, mul_assoc]
  · simp [zaF, hab]
lemma zcO {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) (α β : Fin h) : Function.Involutive (reflect b α β) := by
  intro v
  ext a
  by_cases hab : a = b
  · subst a
    simp [reflect, ← mul_assoc]
  · simp [reflect, hab]
lemma zmf {B : Type*} [DecidableEq B] {h : ℕ}
    (b c : B) (α β : Fin h) (p : zaU h) (v : zu B h) :
    reflect b α β (zaF v c p) = zaF (reflect b α β v) c p := by
  ext a
  by_cases hab : a = b <;> by_cases hac : a = c <;>
    simp_all [reflect, zaF, mul_assoc]
lemma zhz {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) (α β : Fin h) (v : zu B h) :
    zbo b α β (reflect b α β v) ↔ (v b).symm β < (v b).symm α := by
  simp [zbo, reflect, Equiv.Perm.mul_def]
lemma zmg {h : ℕ} (i j a b : Fin h) (hij : i < j) (hab : a < b)
    (hrev : Equiv.swap a b j < Equiv.swap a b i) (hnot : ¬ (a = i ∧ b = j)) :
    j.val - i.val + 1 ≤ b.val - a.val := by
  simp only [Equiv.swap_apply_def] at hrev
  split_ifs at hrev <;> subst_vars <;> simp_all <;> omega
lemma zhA {B : Type*} [DecidableEq B] {h : ℕ}
    (v : zu B h) (b : B) (p : zaU h) (α : Fin h) :
    (zaF v b p b).symm α = Equiv.swap p.1.1 p.1.2 ((v b).symm α) := by
  simp [zaF, Equiv.Perm.mul_def]
lemma zhB {B : Type*} [DecidableEq B] {h : ℕ}
    (v : zu B h) (b : B) (α β : Fin h) (hp : zbo b α β v) :
    reflect b α β v = zaF v b ⟨((v b).symm α, (v b).symm β), hp⟩ := by
  ext a x
  by_cases hab : a = b
  · subst a
    simp only [reflect, zaF, Function.update_self, Equiv.Perm.mul_apply]
    have hh := Equiv.trans_swap_trans_symm α β (v b)
    have hh' := congrArg (fun e : Fin h ≃ Fin h => (v b) (e x)) hh
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using congrArg Fin.val hh'
  · simp [reflect, zaF, hab]
noncomputable def zab {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) (δ : ℝ) (v w : zu B h) : ℝ :=
  ∑ b ∈ S, ∑ p : zaU h,
    if w = zaF v b p then δ ^ (p.1.2.val - p.1.1.val) else 0
lemma zeq {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) {δ : ℝ} (hδ : 0 ≤ δ) (v w : zu B h) :
    0 ≤ zab S δ v w := by
  unfold zab
  positivity
lemma zmh {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) (δ : ℝ) (v w : zu B h)
    (hw : ∀ b ∈ S, ∀ p : zaU h, w ≠ zaF v b p) :
    zab S δ v w = 0 := by
  classical
  apply sum_eq_zero
  intro b hb
  exact sum_eq_zero fun p _ => if_neg (hw b hb p)
lemma zfN {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) (δ : ℝ) (v w : zu B h) :
    zab S δ v w = zab S δ w v := by
  classical
  unfold zab
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro p _
  simp only [show (w = zaF v b p) ↔ (v = zaF w b p) from
    ⟨fun hh => ((congrArg (fun z => zaF z b p) hh).trans
      (zhy b p v)).symm,
     fun hh => ((congrArg (fun z => zaF z b p) hh).trans
      (zhy b p w)).symm⟩]
lemma zfb {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) (δ : ℝ) (b : B) (α β : Fin h) (v w : zu B h) :
    zab S δ (reflect b α β v) (reflect b α β w) = zab S δ v w := by
  classical
  unfold zab
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro p _
  simp only [← zmf, (zcO b α β).injective.eq_iff]
lemma zmi {B : Type*} [DecidableEq B] {h : ℕ}
    (b c : B) (α β : Fin h) (x y : zu B h)
    (hx : zbo b α β x) (hy : zbo b α β y) (hxy : y ≠ x)
    (p : zaU h) (heq : reflect b α β y = zaF x c p) :
    b = c ∧ ((x b).symm β).val - ((x b).symm α).val + 1 ≤ p.1.2.val - p.1.1.val := by
  have hrev : (zaF x c p b).symm β < (zaF x c p b).symm α := by
    rw [← heq]
    simpa [reflect, zbo, Equiv.Perm.mul_def] using hy
  have hbc : b = c := by
    by_contra hn
    simp only [zaF, Function.update_of_ne hn] at hrev
    exact lt_asymm hx hrev
  subst c
  refine ⟨rfl, ?_⟩
  rw [zhA, zhA] at hrev
  apply zmg _ _ _ _ hx p.2 hrev
  rintro ⟨ha, hb⟩
  apply hxy
  apply (zcO b α β).injective
  rw [heq, zhB x b α β hx]
  congr 1
  apply Subtype.ext
  exact Prod.ext ha hb
abbrev zo {B : Type*} {h : ℕ} (b : B) (α β : Fin h) :=
  {v : zu B h // zbo b α β v}
noncomputable def zcx {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) (δ : ℝ) (b : B) (α β : Fin h) :
    Matrix (zo b α β) (zo b α β) ℝ :=
  Matrix.of fun x y => zab S δ x.1 (reflect b α β y.1)
lemma zmj {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) (δ : ℝ) (b : B) (α β : Fin h) :
    (zcx S δ b α β).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, star_trivial, zcx, Matrix.of_apply]
  calc
    zab S δ y.1 (reflect b α β x.1) =
        zab S δ (reflect b α β y.1) x.1 := by
      rw [← zfb S δ b α β y.1 (reflect b α β x.1),
        zcO b α β x.1]
    _ = zab S δ x.1 (reflect b α β y.1) := zfN _ _ _ _
lemma zmk {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) {δ : ℝ} (hδ : 0 ≤ δ) (b : B) (hb : b ∈ S)
    (α β : Fin h) (x : zo b α β) :
    δ ^ (((x.1 b).symm β).val - ((x.1 b).symm α).val) ≤
      zcx S δ b α β x x := by
  classical
  let p : zaU h := ⟨((x.1 b).symm α, (x.1 b).symm β), x.2⟩
  let f (c : B) (q : zaU h) : ℝ :=
    if reflect b α β x.1 = zaF x.1 c q then δ ^ (q.1.2.val - q.1.1.val) else 0
  have hf (c : B) (q : zaU h) : 0 ≤ f c q :=
    ite_nonneg (pow_nonneg hδ _) le_rfl
  have hp : f b p ≤ ∑ q : zaU h, f b q :=
    single_le_sum (fun q _ => hf b q) (mem_univ p)
  have hb' : (∑ q : zaU h, f b q) ≤ ∑ c ∈ S, ∑ q : zaU h, f c q :=
    single_le_sum (fun c _ => sum_nonneg fun q _ => hf c q) hb
  change δ ^ _ ≤ ∑ c ∈ S, ∑ q : zaU h, f c q
  refine le_trans ?_ (hp.trans hb')
  dsimp [f]
  rw [if_pos (zhB x.1 b α β x.2)]
lemma zml {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (b c : B)
    (α β : Fin h) (x : zo b α β) (p : zaU h) :
    ∑ y ∈ univ.erase x, (if reflect b α β y.1 = zaF x.1 c p then
      δ ^ (p.1.2.val - p.1.1.val) else 0) ≤
    if c = b then δ ^ (((x.1 b).symm β).val - ((x.1 b).symm α).val + 1) else 0 := by
  classical
  by_cases hex : ∃ y ∈ (univ : Finset (zo b α β)).erase x,
      reflect b α β y.1 = zaF x.1 c p
  · obtain ⟨y, hy, heq⟩ := hex
    have hyx : y.1 ≠ x.1 := fun hh => (mem_erase.mp hy).1 (Subtype.ext hh)
    obtain ⟨hbc, hgap⟩ := zmi b c α β x.1 y.1 x.2 y.2 hyx p heq
    subst c
    rw [if_pos rfl]
    calc
      _ = δ ^ (p.1.2.val - p.1.1.val) := by
        rw [sum_eq_single y, if_pos heq]
        · intro z _ hzy
          rw [if_neg]
          intro hz
          apply hzy
          apply Subtype.ext
          exact (zcO b α β).injective (hz.trans heq.symm)
        · exact fun hn => False.elim (hn hy)
      _ ≤ _ := pow_le_pow_of_le_one hδ hδ1 hgap
  · have hz : ∀ y ∈ (univ : Finset (zo b α β)).erase x,
        reflect b α β y.1 ≠ zaF x.1 c p := by simpa using hex
    rw [sum_eq_zero (fun y hy => if_neg (hz y hy))]
    split_ifs <;> positivity
lemma zmm {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (b : B) (hb : b ∈ S)
    (α β : Fin h) (x : zo b α β) :
    ∑ y ∈ univ.erase x, |zcx S δ b α β x y| ≤
      (h : ℝ) ^ 2 * δ ^ (((x.1 b).symm β).val - ((x.1 b).symm α).val + 1) := by
  classical
  simp only [zcx, Matrix.of_apply]
  simp_rw [abs_of_nonneg (zeq S hδ _ _)]
  unfold zab
  rw [sum_comm]
  conv_lhs => arg 2; ext c; rw [sum_comm]
  calc
    _ ≤ ∑ c ∈ S, ∑ _p : zaU h,
        if c = b then δ ^ (((x.1 b).symm β).val - ((x.1 b).symm α).val + 1) else 0 := by
      apply sum_le_sum
      intro c hc
      apply sum_le_sum
      intro p hp
      exact zml hδ hδ1 b c α β x p
    _ = (Fintype.card (zaU h) : ℝ) *
        δ ^ (((x.1 b).symm β).val - ((x.1 b).symm α).val + 1) := by
      simp [sum_ite_eq', hb]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hδ _)
      have hc : Fintype.card (zaU h) ≤ h ^ 2 := by
        have hh := Fintype.card_subtype_le (fun p : Fin h × Fin h => p.1 < p.2)
        simpa [Fintype.card_prod, pow_two] using hh
      exact_mod_cast hc
lemma zmn {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hscale : (h : ℝ) ^ 2 * δ = 1 / 10) (b : B) (hb : b ∈ S)
    (α β : Fin h) (x : zo b α β) :
    (9 / 10 : ℝ) * δ ^ (h - 1) + ∑ y ∈ univ.erase x,
      |zcx S δ b α β x y| ≤ zcx S δ b α β x x := by
  classical
  let g := ((x.1 b).symm β).val - ((x.1 b).symm α).val
  have hg : g ≤ h - 1 := by
    have hh := ((x.1 b).symm β).isLt
    dsimp [g]
    omega
  have hpow : δ ^ (h - 1) ≤ δ ^ g := pow_le_pow_of_le_one hδ hδ1 hg
  have hoff := zmm S hδ hδ1 b hb α β x
  have hdiag := zmk S hδ b hb α β x
  have heq : (h : ℝ) ^ 2 * δ ^ (g + 1) = (1 / 10 : ℝ) * δ ^ g := by
    rw [pow_succ]
    calc
      (h : ℝ) ^ 2 * (δ ^ g * δ) = ((h : ℝ) ^ 2 * δ) * δ ^ g := by ring
      _ = _ := by rw [hscale]
  change _ ≤ (h : ℝ) ^ 2 * δ ^ (g + 1) at hoff
  rw [heq] at hoff
  linarith
def zn : ℕ := 24
def zx : ℕ := 80
def zc : ℕ := 2 * zx + 1
noncomputable def zam : ℝ := 1 / (10 * (zn : ℝ) ^ 2)
noncomputable def zcP : ℝ := (9 / 10) * zam ^ (zn - 1)
lemma zdf : 0 < zam := by norm_num [zam, zn]
lemma zhC : zam ≤ 1 := by norm_num [zam, zn]
lemma zmo : (zn : ℝ) ^ 2 * zam = 1 / 10 := by
  norm_num [zam, zn]
lemma zfO : 0 < zcP := by
  unfold zcP
  exact mul_pos (by norm_num) (pow_pos zdf _)
lemma zfc {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) {α β : Fin h} (hαβ : α ≠ β) (v : zu B h) :
    zbo b α β (reflect b α β v) ↔ ¬ zbo b α β v := by
  rw [zhz]
  have hne : (v b).symm α ≠ (v b).symm β := (v b).symm.injective.ne hαβ
  exact lt_iff_not_ge.trans (not_congr (le_iff_lt_or_eq.trans (or_iff_left hne)))
noncomputable def zaG {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) {α β : Fin h} (hαβ : α ≠ β) :
    zo b α β ⊕ zo b α β ≃ zu B h where
  toFun := Sum.elim Subtype.val (fun v => reflect b α β v.1)
  invFun := fun v => if hp : zbo b α β v then Sum.inl ⟨v, hp⟩ else
    Sum.inr ⟨reflect b α β v, (zfc b hαβ v).mpr hp⟩
  left_inv := by
    rintro (x | x)
    · simp [x.2]
    · have hn : ¬ zbo b α β (reflect b α β x.1) := by
        rw [zfc b hαβ]
        exact not_not.mpr x.2
      simp [hn]
      exact Subtype.ext (zcO b α β x.1)
  right_inv := by
    intro v
    by_cases hv : zbo b α β v
    · simp [hv]
    · simp only [dif_neg hv, Sum.elim_inr]
      exact zcO b α β v
lemma zhD {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (b : B) {α β : Fin h} (hαβ : α ≠ β) :
    2 * Fintype.card (zo b α β) = (Nat.factorial h) ^ Fintype.card B := by
  classical
  have hh := Fintype.card_congr (zaG b hαβ)
  simpa [Fintype.card_sum, Fintype.card_fun, Fintype.card_perm, two_mul] using hh
def zbS {B G : Type*} [Fintype B] [DecidableEq G] [Group G]
    (c : G) (T : ℕ) (u v : B → G) : Prop :=
  T ≤ (univ.filter fun b => v b = u b * c).card
lemma zmp {B G : Type*} [Fintype B] [DecidableEq G] [Group G]
    {c : G} (hc : c ≠ 1) {T : ℕ} (hT : 0 < T) (u : B → G) : ¬ zbS c T u u := by
  have hh (b : B) : u b ≠ u b * c := by
    intro hh
    apply hc
    exact (mul_left_cancel (show u b * c = u b * 1 by simpa using hh.symm))
  simp [zbS, hh, hT.not_ge]
lemma zmq {B G : Type*} [Fintype B] [DecidableEq G] [Group G]
    {c : G} (hc : c ^ 2 ≠ 1) {T : ℕ} (hT : Fintype.card B < 2 * T)
    {u v : B → G} (huv : zbS c T u v) : ¬ zbS c T v u := by
  classical
  intro hvu
  let s := univ.filter fun b : B => v b = u b * c
  let t := univ.filter fun b : B => u b = v b * c
  have hdis : Disjoint s t := by
    rw [disjoint_left]
    intro b hbs hbt
    have hs : v b = u b * c := (mem_filter.mp hbs).2
    have ht : u b = v b * c := (mem_filter.mp hbt).2
    apply hc
    apply mul_left_cancel (a := u b)
    calc
      u b * c ^ 2 = (u b * c) * c := by rw [pow_two, mul_assoc]
      _ = u b := by rw [← hs, ← ht]
      _ = u b * 1 := (mul_one _).symm
  have hcard : s.card + t.card ≤ Fintype.card B := by
    rw [← card_union_of_disjoint hdis]
    exact card_le_univ _
  change T ≤ s.card at huv
  change T ≤ t.card at hvu
  omega
lemma zmr {B G : Type*} [Fintype B] [DecidableEq G] [Group G]
    (c : G) (T : ℕ) (a u v : B → G) :
    zbS c T (fun b => a b * u b) (fun b => a b * v b) ↔ zbS c T u v := by
  simp only [zbS, mul_assoc, mul_right_inj]
lemma zms {B C G : Type*} [Fintype B] [Fintype C]
    [DecidableEq G] [Group G] (c : G) (T : ℕ) (f : B ↪ C) (u v : C → G)
    (hedge : zbS c T (u ∘ f) (v ∘ f)) : zbS c T u v := by
  classical
  apply le_trans hedge
  apply card_le_card_of_injOn f
  · intro b hb
    simpa using hb
  · exact f.injective.injOn
lemma zmu {B : Type*} [Fintype B] [DecidableEq B]
    (S : Finset B) (b : B) (hb : b ∈ S) (α β : Fin zn) :
    (zcx S zam b α β - zcP • 1).PosSemidef := by
  classical
  apply zmb (zmj S zam b α β)
  exact zmn S zdf.le zhC
    zmo b hb α β
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
noncomputable def zdg {I J : Type*} [Fintype I] [DecidableEq J]
    (H : Matrix I I ℝ) (j : I → J) : ℝ := (1 / 2) * zap H j j
noncomputable def zaJ {I J : Type*} [Fintype I] [DecidableEq J]
    (H : Matrix I I ℝ) (j : I → J) : ℝ := Real.exp (zdg H j)
lemma zmv {I J : Type*} [Fintype I] [DecidableEq J]
    (H : Matrix I I ℝ) (hH : ∀ x y, 0 ≤ H x y) (j : I → J) :
    0 ≤ zdg H j := by
  unfold zdg zap
  apply mul_nonneg (by norm_num)
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hH x y) (by positivity)
lemma zfP {I J : Type*} [Fintype I] [DecidableEq J]
    (H : Matrix I I ℝ) (hH : ∀ x y, 0 ≤ H x y) (j : I → J) :
    1 ≤ zaJ H j := Real.one_le_exp_iff.mpr (zmv H hH j)
lemma zmw {I K J : Type*} [Fintype I] [Fintype K] [DecidableEq J]
    (e : I ≃ K) (H : Matrix K K ℝ) (j k : K → J) :
    zap (H.submatrix e e) (j ∘ e) (k ∘ e) = zap H j k := by
  unfold zap
  apply Fintype.sum_equiv e
  intro x
  exact Fintype.sum_equiv e _ _ (fun y => rfl)
lemma zmx {I J : Type*} [Fintype I] [DecidableEq J]
    (H : Matrix I I ℝ) (j k : I → J) :
    zap H.transpose k j = zap H j k := by
  unfold zap
  rw [sum_comm]
  simp only [Matrix.transpose_apply, eq_comm]
lemma zmy {I J : Type*} [Fintype I] [DecidableEq J]
    (H : Matrix (I ⊕ I) (I ⊕ I) ℝ) (j k : I → J) :
    zap H (Sum.elim j k) (Sum.elim j k) =
      zap (H.submatrix Sum.inl Sum.inl) j j +
      zap (H.submatrix Sum.inl Sum.inr) j k +
      zap (H.submatrix Sum.inr Sum.inl) k j +
      zap (H.submatrix Sum.inr Sum.inr) k k := by
  simp only [zap, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.submatrix_apply, sum_add_distrib]
  simp only [add_assoc, add_left_comm]
  rfl
lemma zhE {I J : Type*} [Fintype I] [DecidableEq J]
    (H : Matrix (I ⊕ I) (I ⊕ I) ℝ)
    (hsym : ∀ x y, H (Sum.inr x) (Sum.inl y) = H (Sum.inl y) (Sum.inr x))
    (href : ∀ x y, H (Sum.inr x) (Sum.inr y) = H (Sum.inl x) (Sum.inl y))
    (j k : I → J) :
    zaJ H (Sum.elim j k) =
      zaJ (H.submatrix Sum.inl Sum.inl) j *
      Real.exp (zap (H.submatrix Sum.inl Sum.inr) j k) *
      zaJ (H.submatrix Sum.inl Sum.inl) k := by
  have hrl : H.submatrix Sum.inr Sum.inl = (H.submatrix Sum.inl Sum.inr).transpose := by
    ext x y
    exact hsym x y
  have hrr : H.submatrix Sum.inr Sum.inr = H.submatrix Sum.inl Sum.inl := by
    ext x y
    exact href x y
  simp only [zaJ, zdg, zmy, hrl, hrr, zmx]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring
lemma zfQ {I J M : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [AddCommMonoid M] [Module ℚ≥0 M] (f : (I ⊕ I → J) → M) :
    (𝔼 j : I ⊕ I → J, f j) = 𝔼 j : I → J, 𝔼 k : I → J, f (Sum.elim j k) := by
  calc
    _ = 𝔼 jk : (I → J) × (I → J), f (Sum.elim jk.1 jk.2) := by
      apply Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow I I J)
      intro j
      congr 1
      ext (i | i) <;> rfl
    _ = _ := by rw [← univ_product_univ, expect_product]
lemma zmz {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (H : Matrix (I ⊕ I) (I ⊕ I) ℝ)
    (hpos : ∀ x y, 0 ≤ H (Sum.inl x) (Sum.inl y))
    (hsym : ∀ x y, H (Sum.inr x) (Sum.inl y) = H (Sum.inl y) (Sum.inr x))
    (href : ∀ x y, H (Sum.inr x) (Sum.inr y) = H (Sum.inl x) (Sum.inl y))
    (κ : ℝ) (hκ : 0 ≤ κ) (hgap : (H.submatrix Sum.inl Sum.inr - κ • 1).PosSemidef)
    (f : (I → J) → ℝ) :
    ((Real.exp κ - 1) ^ Fintype.card I / (Fintype.card J : ℝ) ^ Fintype.card I) *
      (𝔼 j : I → J, (f j) ^ 2) ≤
      𝔼 j : I ⊕ I → J, zaJ H j * f (j ∘ Sum.inl) * f (j ∘ Sum.inr) := by
  rw [zfQ]
  simp only [zhE H hsym href]
  have hh := zme (H.submatrix Sum.inl Sum.inr) κ hκ hgap
    (zaJ (H.submatrix Sum.inl Sum.inl)) f (zfP _ hpos)
  convert hh using 1
  apply expect_congr rfl
  intro j _
  apply expect_congr rfl
  intro k _
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  ring
lemma zmA (h : ℕ) : Fintype.card (zaU h) = h.choose 2 := by
  simpa [Fintype.card_subtype] using (Fintype.card_product_filter_lt (α := Fin h))
lemma zmB {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) (δ : ℝ) (v : zu B h) :
    ∑ w : zu B h, zab S δ v w =
      ∑ _b ∈ S, ∑ p : zaU h, δ ^ (p.1.2.val - p.1.1.val) := by
  classical
  unfold zab
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  simp
lemma zmC {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (v : zu B h) :
    ∑ w : zu B h, zab S δ v w ≤ (S.card : ℝ) * (h.choose 2 : ℝ) * δ := by
  rw [zmB]
  calc
    _ ≤ ∑ _b ∈ S, ∑ _p : zaU h, δ := by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro p _
      have hg : 1 ≤ p.1.2.val - p.1.1.val := by have := p.2; omega
      simpa using pow_le_pow_of_le_one hδ hδ1 hg
    _ = _ := by simp [zmA, mul_assoc]
abbrev za := zu (Fin zc) zn
abbrev zbT (S : Finset (Fin zc)) :=
  {b : Fin zc // b ∉ S} → Equiv.Perm (Fin zn)
def zbK : ℕ := Nat.factorial zn / 2
abbrev zS (S : Finset (Fin zc)) := Fin (zbK ^ S.card)
abbrev zag (S : Finset (Fin zc)) := zbT S × zS S
def zax (S : Finset (Fin zc)) (v : za) : zbT S :=
  fun b => v b.1
def zbh : Equiv.Perm (Fin zn) := finRotate zn
def zf (j : ℕ) : za := fun _ => zbh ^ j
lemma zfR : zbh ≠ 1 := by decide
lemma zmD : zbh ^ 2 ≠ 1 := by decide
lemma zmF : Fintype.card za = (Nat.factorial zn) ^ zc := by
  simp [za, zu, Fintype.card_perm]
lemma zer : 0 < zbK := by norm_num [zbK, zn]
instance zAF (S : Finset (Fin zc)) : Nonempty (zS S) :=
  Fin.pos_iff_nonempty.mp (pow_pos zer _)
lemma zhF (S : Finset (Fin zc)) :
    Fintype.card {b : Fin zc // b ∉ S} = zc - S.card := by
  classical
  rw [Fintype.card_subtype]
  have heq : (univ.filter fun b : Fin zc => b ∉ S) = univ \ S := by ext; simp
  rw [heq, card_sdiff_of_subset (subset_univ S)]
  simp
lemma zmG (S : Finset (Fin zc)) :
    Fintype.card (zbT S) = (Nat.factorial zn) ^ (zc - S.card) := by
  simp [zbT, Fintype.card_perm]
noncomputable def zay (S : Finset (Fin zc)) :
    Finset (zag S × zag S) := by
  classical
  exact if S.card ≤ zx then
    univ.filter fun e => zbS zbh (zx + 1) e.1.1 e.2.1 else ∅
lemma zhG (S : Finset (Fin zc))
    (e : zag S × zag S) (he : e ∈ zay S) : e.1 ≠ e.2 := by
  classical
  unfold zay at he
  split_ifs at he with hs
  · intro heq
    have hh := (mem_filter.mp he).2
    rw [heq] at hh
    exact zmp zfR (by norm_num [zx]) e.2.1 hh
  · simp at he
lemma zfS (S : Finset (Fin zc))
    (e : zag S × zag S) (he : e ∈ zay S) :
    (e.2, e.1) ∉ zay S := by
  classical
  unfold zay at he ⊢
  split_ifs at he ⊢ with hs
  · intro hop
    apply zmq zmD _ (mem_filter.mp he).2 (mem_filter.mp hop).2
    rw [zhF]
    simp only [zc, zx]
    omega
  · simp at he
lemma zdv {I K J M : Type*} [Fintype I] [Fintype K] [Fintype J]
    [DecidableEq I] [DecidableEq K] [AddCommMonoid M] [Module ℚ≥0 M]
    (e : I ≃ K) (f : (I → J) → M) :
    (𝔼 j : I → J, f j) = 𝔼 j : K → J, f (j ∘ e) := by
  apply Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl J))
  intro j
  congr 1
  funext i
  simp
lemma zfd {I K J : Type*} [Fintype I] [Fintype K] [DecidableEq J]
    (e : I ≃ K) (H : Matrix K K ℝ) (j : K → J) :
    zaJ (H.submatrix e e) (j ∘ e) = zaJ H j := by
  simp only [zaJ, zdg, zmw]
lemma zmJ {B : Type*} [Fintype B] [DecidableEq B]
    {J : Type*} [Fintype J] [DecidableEq J]
    (S : Finset B) (b : B) (hb : b ∈ S) {α β : Fin zn} (hαβ : α ≠ β)
    (f : (zo b α β → J) → ℝ) :
    ((Real.exp zcP - 1) ^ Fintype.card (zo b α β) /
      (Fintype.card J : ℝ) ^ Fintype.card (zo b α β)) *
      (𝔼 j : zo b α β → J, (f j) ^ 2) ≤
      𝔼 j : zu B zn → J, zaJ (zab S zam) j *
        f (fun x => j x.1) * f (fun x => j (reflect b α β x.1)) := by
  classical
  let e := zaG b hαβ
  let H : Matrix (zo b α β ⊕ zo b α β) (zo b α β ⊕ zo b α β) ℝ :=
    Matrix.submatrix (zab S zam) e e
  have hp : ∀ x y, 0 ≤ H (Sum.inl x) (Sum.inl y) :=
    fun x y => zeq S zdf.le x.1 y.1
  have hs : ∀ x y, H (Sum.inr x) (Sum.inl y) = H (Sum.inl y) (Sum.inr x) :=
    fun x y => zfN S zam _ _
  have hr : ∀ x y, H (Sum.inr x) (Sum.inr y) = H (Sum.inl x) (Sum.inl y) :=
    fun x y => zfb S zam b α β x.1 y.1
  have hg : (H.submatrix Sum.inl Sum.inr - zcP • 1).PosSemidef :=
    zmu S b hb α β
  have hh := zmz H hp hs hr zcP zfO.le hg f
  rw [zdv e] at hh
  have hw (j : zu B zn → J) :
      zaJ H (j ∘ e) = zaJ (zab S zam) j :=
    zfd e _ j
  refine hh.trans_eq ?_
  apply expect_congr rfl
  intro j _
  rw [hw]
  rfl
noncomputable def zbu (S : Finset (Fin zc))
    (j : za → zS S) : ℝ := zaJ (zab S zam) j
noncomputable def zaz {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (Y : zag S → ZMod p) : ℝ :=
  ∏ e ∈ zay S, zJ (Y e.2 - Y e.1)
def zbv {p : ℕ} (S : Finset (Fin zc))
    (Y : zag S → ZMod p) (j : za → zS S) :
    za → ZMod p := fun v => Y (zax S v, j v)
noncomputable def zM {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (G : (za → ZMod p) → ℝ) : ℝ :=
  𝔼 Y : zag S → ZMod p, 𝔼 j : za → zS S,
    zaz S Y * zbu S j * G (zbv S Y j)
noncomputable def zce {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn) (F : (zo b α β → ZMod p) → ℝ) : ℝ :=
  zM S (fun z => F (fun x => z x.1) * F (fun x => z (reflect b α β x.1)))
lemma zfe {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (Y : zag S → ZMod p) : 0 ≤ zaz S Y := by
  unfold zaz
  exact prod_nonneg fun e _ => zcN _
lemma zmK {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (Y : zag S → ZMod p) : zaz S Y ≤ 1 := by
  unfold zaz
  exact Finset.prod_le_one (fun e _ => zcN _) (fun e _ => zep _)
lemma zmL (S : Finset (Fin zc)) (b : Fin zc)
    (hb : b ∈ S) (α β : Fin zn) (v : za) :
    zax S (reflect b α β v) = zax S v := by
  funext a
  have hab : a.1 ≠ b := by intro h; exact a.2 (h ▸ hb)
  simp [zax, reflect, hab]
lemma zmM {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∈ S) {α β : Fin zn} (hαβ : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    ((Real.exp zcP - 1) ^ Fintype.card (zo b α β) /
      (Fintype.card (zS S) : ℝ) ^ Fintype.card (zo b α β)) *
      (𝔼 Y : zag S → ZMod p, 𝔼 j : zo b α β → zS S,
        zaz S Y * (F (fun x => Y (zax S x.1, j x))) ^ 2) ≤
      zce S b α β F := by
  classical
  unfold zce zM
  rw [mul_expect]
  apply expect_le_expect
  intro Y _
  have hh := mul_le_mul_of_nonneg_left
    (zmJ S b hb hαβ
      (fun j : zo b α β → zS S =>
        F (fun x => Y (zax S x.1, j x)))) (zfe S Y)
  simp only [mul_expect] at hh ⊢
  convert hh using 1
  · apply expect_congr rfl
    intro j _
    ring
  · apply expect_congr rfl
    intro j _
    simp only [zbu, zbv, zmL S b hb α β]
    ring
lemma zmN {I J : Type*} [Fintype I] [DecidableEq J]
    (H : Matrix I I ℝ) (hH : ∀ x y, 0 ≤ H x y) (C : ℝ)
    (hC : ∀ x, ∑ y, H x y ≤ C) (j : I → J) :
    zdg H j ≤ (Fintype.card I : ℝ) * C / 2 := by
  unfold zdg zap
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ x, ∑ y, H x y := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      split_ifs <;> simp_all
    _ ≤ (1 / 2 : ℝ) * ∑ _x : I, C :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hC x) (by norm_num)
    _ = _ := by simp; ring
noncomputable def zaN : ℝ :=
  Real.exp ((Fintype.card za : ℝ) * (zx + 1) *
    (zn.choose 2 : ℝ) * zam / 2)
lemma zdL : 0 < zaN := Real.exp_pos _
lemma zhH (S : Finset (Fin zc))
    (j : za → zS S) : 1 ≤ zbu S j :=
  zfP _ (zeq S zdf.le) j
lemma zhI (S : Finset (Fin zc)) (hS : S.card ≤ zx + 1)
    (j : za → zS S) : zbu S j ≤ zaN := by
  unfold zbu zaN zaJ
  apply Real.exp_le_exp.mpr
  refine (zmN (zab S zam) (zeq S zdf.le)
    ((S.card : ℝ) * (zn.choose 2 : ℝ) * zam)
    (zmC S zdf.le zhC) j).trans ?_
  have hSc : (S.card : ℝ) ≤ (zx : ℝ) + 1 := by exact_mod_cast hS
  have hδ := zdf.le
  calc
    _ ≤ (Fintype.card za : ℝ) *
        (((zx : ℝ) + 1) * (zn.choose 2 : ℝ) * zam) / 2 := by gcongr
    _ = _ := by ring
lemma zdw {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (G : (za → ZMod p) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    0 ≤ zM S G := by
  apply expect_nonneg
  intro Y _
  apply expect_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (zfe S Y)
    (le_trans (by norm_num) (zhH S j))) (hG _)
lemma zhJ {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (hS : S.card ≤ zx + 1) : zM (p := p) S (fun _ => 1) ≤ zaN := by
  unfold zM
  calc
    _ ≤ 𝔼 _Y : zag S → ZMod p,
        𝔼 _j : za → zS S, zaN := by
      apply expect_le_expect
      intro Y _
      apply expect_le_expect
      intro j _
      rw [mul_one]
      calc
        zaz S Y * zbu S j ≤ 1 * zbu S j :=
          mul_le_mul_of_nonneg_right (zmK S Y)
            (le_trans (by norm_num) (zhH S j))
        _ ≤ zaN := by simpa using zhI S hS j
    _ = _ := by simp
lemma zhL (j : za → zS ∅) : zbu ∅ j = 1 := by
  simp [zbu, zaJ, zdg, zap, zab]
lemma zmR {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    |zM (p := p) ∅ (fun _ => 1) -
        (1 / 2 : ℝ) ^ (zay ∅).card| ≤
      ((zay ∅).card : ℝ) * ((Real.sqrt p + 1) / (2 * p)) := by
  have heq : zM (p := p) ∅ (fun _ => 1) =
      𝔼 Y : zag ∅ → ZMod p, zaz ∅ Y := by
    simp [zM, zhL]
  rw [heq]
  exact zhu hp (zay ∅) (zhG ∅) (zfS ∅)
noncomputable def zdM {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) (α β : Fin h) : Equiv.Perm (zu B h) :=
  Function.Involutive.toPerm (reflect b α β) (zcO b α β)
lemma zmS {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) (δ : ℝ) (b : B) (hb : b ∉ S) (v w : zu B h)
    (hvw : v b ≠ w b) : zab S δ v w = 0 := by
  classical
  apply zmh
  intro c hc p heq
  apply hvw
  have hcb : b ≠ c := by intro h; exact hb (h ▸ hc)
  have hh := congrArg (fun v : zu B h => v b) heq
  simpa [zaF, hcb] using hh.symm
lemma zmT {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (S : Finset B) (δ : ℝ) (b : B) (hb : b ∉ S) {α β : Fin h} (hne : α ≠ β) :
    zcx S δ b α β = 0 := by
  classical
  ext x y
  apply zmS S δ b hb
  intro heq
  have hn : ¬ zbo b α β (reflect b α β y.1) :=
    by
      rw [zfc b hne]
      exact not_not.mpr y.2
  apply hn
  change (reflect b α β y.1 b).symm α < (reflect b α β y.1 b).symm β
  rw [← heq]
  exact x.2
lemma zhM {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    {J : Type*} [DecidableEq J] (S : Finset B) (δ : ℝ) (b : B) (hb : b ∉ S)
    {α β : Fin h} (hne : α ≠ β) (j k : zo b α β → J) :
    zaJ (Matrix.submatrix (zab S δ) (zaG b hne) (zaG b hne))
      (Sum.elim j k) =
      zaJ (Matrix.submatrix (zab S δ) Subtype.val Subtype.val) j *
      zaJ (Matrix.submatrix (zab S δ) Subtype.val Subtype.val) k := by
  classical
  rw [zhE]
  · have hz := zmT S δ b hb hne
    change zaJ _ j * Real.exp (zap (zcx S δ b α β) j k) *
      zaJ _ k = _
    rw [hz]
    simp only [zap, Matrix.zero_apply, zero_mul, sum_const_zero, Real.exp_zero,
      mul_one]
    rfl
  · intro x y
    exact zfN S δ _ _
  · intro x y
    exact zfb S δ b α β x.1 y.1
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
noncomputable def zff (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn) : Equiv.Perm (zbT S) :=
  Function.Involutive.toPerm
    (fun u a => (if a.1 = b then Equiv.swap α β else 1) * u a)
    (by
      intro u
      funext a
      by_cases ha : a.1 = b <;> simp [ha, ← mul_assoc])
lemma zhN (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn) (v : za) :
    zax S (reflect b α β v) = zff S b α β (zax S v) := by
  funext a
  by_cases ha : a.1 = b <;> simp [zax, reflect, zff, ha]
noncomputable def zbU (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn) : Equiv.Perm (zag S) :=
  Equiv.prodCongr (zff S b α β) (Equiv.refl _)
lemma zhO (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn) (e : zag S × zag S) :
    (zbU S b α β e.1, zbU S b α β e.2) ∈ zay S ↔
      e ∈ zay S := by
  classical
  unfold zay
  split_ifs with hs
  · simp only [mem_filter, mem_univ, true_and]
    exact zmr zbh (zx + 1)
      (fun a : {a : Fin zc // a ∉ S} => if a.1 = b then Equiv.swap α β else 1)
      e.1.1 e.2.1
  · simp
lemma zmU {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn) (Y : zag S → ZMod p) :
    zaz S (Y ∘ zbU S b α β) = zaz S Y := by
  classical
  apply prod_equiv (Equiv.prodCongr (zbU S b α β) (zbU S b α β))
  · intro e
    exact (zhO S b α β e).symm
  · intro e _
    rfl
lemma zmV (S : Finset (Fin zc)) (b : Fin zc)
    (α β : Fin zn) (j : za → zS S) :
    zbu S (j ∘ reflect b α β) = zbu S j := by
  classical
  have heq : Matrix.submatrix (zab (h := zn) S zam)
      (zdM b α β) (zdM b α β) = zab S zam := by
    ext x y
    change zab S zam (reflect b α β x) (reflect b α β y) = _
    exact zfb S zam b α β x y
  have hh := zfd (zdM b α β) (zab S zam) j
  have hleft : zaJ (Matrix.submatrix (zab S zam)
      (zdM b α β) (zdM b α β)) (j ∘ reflect b α β) =
      zaJ (zab S zam) (j ∘ reflect b α β) := congrArg (fun H => zaJ H (j ∘ reflect b α β)) heq
  exact hleft.symm.trans hh
lemma zmW {p : ℕ} (S : Finset (Fin zc)) (b : Fin zc)
    (α β : Fin zn) (Y : zag S → ZMod p) (j : za → zS S) :
    zbv S (Y ∘ zbU S b α β) (j ∘ reflect b α β) =
      zbv S Y j ∘ reflect b α β := by
  funext v
  simp only [zbv, Function.comp_def, zhN,
    zbU, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
lemma zmX {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn) (G : (za → ZMod p) → ℝ) :
    zM S (fun z => G (z ∘ reflect b α β)) = zM S G := by
  classical
  symm
  unfold zM
  rw [zdv (zbU S b α β)
    (fun Y => 𝔼 j : za → zS S,
      zaz S Y * zbu S j * G (zbv S Y j))]
  apply expect_congr rfl
  intro Y _
  rw [zdv (zdM b α β)
    (fun j => zaz S (Y ∘ zbU S b α β) *
      zbu S j * G (zbv S (Y ∘ zbU S b α β) j))]
  apply expect_congr rfl
  intro j _
  change zaz S (Y ∘ zbU S b α β) *
      zbu S (j ∘ reflect b α β) *
      G (zbv S (Y ∘ zbU S b α β) (j ∘ reflect b α β)) = _
  rw [zmU, zmV, zmW]
lemma zmY {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn)
    (F G : (zo b α β → ZMod p) → ℝ) :
    zM S (fun z => F (fun x => z x.1) * G (fun x => z (reflect b α β x.1))) =
      zM S (fun z => G (fun x => z x.1) * F (fun x => z (reflect b α β x.1))) := by
  rw [← zmX (p := p) S b α β
    (fun z => G (fun x => z x.1) * F (fun x => z (reflect b α β x.1)))]
  apply congrArg (fun H : (za → ZMod p) → ℝ => zM S H)
  funext z
  change F (fun x => z x.1) * G (fun x => z (reflect b α β x.1)) =
    G (fun x => z (reflect b α β x.1)) *
      F (fun x => z (reflect b α β (reflect b α β x.1)))
  have hz : (fun x : zo b α β => z (reflect b α β (reflect b α β x.1))) =
      fun x : zo b α β => z x.1 := funext fun x => congrArg z (zcO b α β x.1)
  rw [hz, mul_comm]
def zfg {h : ℕ} (w : Equiv.Perm (Fin h)) : ℤ :=
  ∑ i : Fin h, (i.val : ℤ) * ((w.symm i).val : ℤ)
lemma zmZ {h : ℕ} (w : Equiv.Perm (Fin h))
    {α β : Fin h} (hne : α ≠ β) :
    zfg (Equiv.swap α β * w) - zfg w =
      ((β.val : ℤ) - α.val) * (((w.symm α).val : ℤ) - (w.symm β).val) := by
  unfold zfg
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i : Fin h, (
      (if i = α then (α.val : ℤ) * ((w.symm β).val : ℤ) - (α.val : ℤ) * (w.symm α).val else 0) +
      (if i = β then (β.val : ℤ) * ((w.symm α).val : ℤ) - (β.val : ℤ) * (w.symm β).val else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = α
      · subst i
        simp [Equiv.Perm.mul_def, hne]
      · by_cases hj : i = β
        · subst i
          simp [Equiv.Perm.mul_def, hne.symm]
        · simp [Equiv.Perm.mul_def, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      ring
def zcy {B : Type*} [Fintype B] {h : ℕ} (v : zu B h) : ℤ :=
  ∑ b : B, zfg (v b)
lemma zhP {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (b : B) {α β : Fin h} (hne : α ≠ β) (v : zu B h) :
    zcy (reflect b α β v) - zcy v =
      ((β.val : ℤ) - α.val) * (((v b).symm α).val - ((v b).symm β).val) := by
  unfold zcy
  rw [← sum_sub_distrib, sum_eq_single b]
  · simpa [reflect] using zmZ (v b) hne
  · intro c _ hcb
    simp [reflect, hcb]
  · simp
def zaV {B : Type*} [DecidableEq B] {h : ℕ} (b : B) (α β : Fin h)
    (v : zu B h) : zu B h :=
  if zbo b α β v then v else reflect b α β v
lemma zna {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (b : B) {α β : Fin h} (hab : α < β) (v : zu B h) :
    zcy v ≤ zcy (zaV b α β v) := by
  unfold zaV
  split_ifs with hv
  · exact le_rfl
  · have hgap := zhP b hab.ne v
    have h₁ : 0 ≤ (β.val : ℤ) - α.val := sub_nonneg.mpr (by exact_mod_cast hab.le)
    have h₂ : 0 ≤ (((v b).symm α).val : ℤ) - ((v b).symm β).val := by
      have hh : (v b).symm β ≤ (v b).symm α := le_of_not_gt hv
      exact sub_nonneg.mpr (by exact_mod_cast hh)
    have := mul_nonneg h₁ h₂
    omega
lemma znb {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (b : B) {α β : Fin h} (hab : α < β) (v : zu B h)
    (hv : ¬ zbo b α β v) :
    zcy v < zcy (zaV b α β v) := by
  rw [zaV, if_neg hv]
  have hgap := zhP b hab.ne v
  have h₁ : 0 < (β.val : ℤ) - α.val := sub_pos.mpr (by exact_mod_cast hab)
  have h₂ : 0 < (((v b).symm α).val : ℤ) - ((v b).symm β).val := by
    have hh : (v b).symm β < (v b).symm α :=
      lt_of_le_of_ne (le_of_not_gt hv) (by intro hh; exact hab.ne ((v b).symm.injective hh.symm))
    exact sub_pos.mpr (by exact_mod_cast hh)
  have := mul_pos h₁ h₂
  omega
lemma znc {B : Type*} [DecidableEq B] {h : ℕ}
    (v : zu B h) (hv : v ≠ fun _ => 1) :
    ∃ b : B, ∃ α β : Fin h, α < β ∧ ¬ zbo b α β v := by
  by_contra! hn
  apply hv
  funext b
  have hm : Monotone ((v b).symm) := by
    intro α β hab
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    · exact (hn b α β hab).le
  have heq : (v b).symm = 1 := (Equiv.Perm.monotone_iff _).mp hm
  exact inv_eq_one.mp heq
abbrev zes (B : Type*) (h : ℕ) := B × zaU h
def foldMap {B : Type*} [DecidableEq B] {h : ℕ} (cs : List (zes B h)) :
    zu B h → zu B h :=
  cs.foldr (fun c f => zaV c.1 c.2.1.1 c.2.1.2 ∘ f) id
lemma znd {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ} :
    ∃ cs : List (zes B h), ∀ v : zu B h, foldMap cs v = fun _ => 1 := by
  classical
  let R : Finset (zu B h → zu B h) :=
    univ.filter fun f => ∃ cs : List (zes B h), foldMap cs = f
  have hR : R.Nonempty := ⟨id, mem_filter.mpr ⟨mem_univ _, ⟨[], rfl⟩⟩⟩
  obtain ⟨f, hf, hmax⟩ := R.exists_max_image (fun f => ∑ v, zcy (f v)) hR
  obtain ⟨cs, rfl⟩ := (mem_filter.mp hf).2
  refine ⟨cs, fun v => ?_⟩
  by_contra hv
  obtain ⟨b, α, β, hab, hv⟩ := znc (foldMap cs v) hv
  let c : zes B h := (b, ⟨(α, β), hab⟩)
  have hmem : foldMap (c :: cs) ∈ R :=
    mem_filter.mpr ⟨mem_univ _, ⟨c :: cs, rfl⟩⟩
  have hlt : (∑ w : zu B h, zcy (foldMap cs w)) <
      ∑ w : zu B h, zcy (foldMap (c :: cs) w) := by
    apply sum_lt_sum
    · intro w _
      exact zna b hab (foldMap cs w)
    · exact ⟨v, mem_univ _, znb b hab (foldMap cs v) hv⟩
  exact (not_lt_of_ge (hmax _ hmem)) hlt
lemma zne {V A : Type*} [Fintype V] [Fintype A]
    (Λ : (V → A) → ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ a, |Λ a| ≤ M) (φ ψ : V → V)
    (hfold : ∀ a, |Λ a| ^ 2 ≤ Λ (a ∘ φ) * Λ (a ∘ ψ))
    (hpos : ∀ a, 0 ≤ Λ (a ∘ φ) ∧ 0 ≤ Λ (a ∘ ψ))
    (a : V → A) (ha : |Λ a| = M) : |Λ (a ∘ φ)| = M := by
  have hx := (hpos a).1
  have hy := (hpos a).2
  have hxy := hfold a
  have hxb := hbound (a ∘ φ)
  have hyb := hbound (a ∘ ψ)
  rw [ha] at hxy
  rw [abs_of_nonneg hx] at hxb ⊢
  rw [abs_of_nonneg hy] at hyb
  nlinarith [mul_le_mul_of_nonneg_left hyb hx,
    mul_le_mul_of_nonneg_left hxb hx, sq_nonneg (M - Λ (a ∘ φ))]
lemma znf {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [Nonempty A] {h : ℕ}
    (Λ : (zu B h → A) → ℝ)
    (hfold : ∀ b α β, α ≠ β → ∀ a,
      |Λ a| ^ 2 ≤ Λ (a ∘ zaV b α β) * Λ (a ∘ zaV b β α))
    (hpos : ∀ b α β, α ≠ β → ∀ a, 0 ≤ Λ (a ∘ zaV b α β)) :
    ∃ i : A, ∀ a : zu B h → A, |Λ a| ≤ |Λ (fun _ => i)| := by
  classical
  obtain ⟨a, _, hmax⟩ := univ.exists_max_image (fun a : zu B h → A => |Λ a|)
    univ_nonempty
  have hbnd : ∀ a', |Λ a'| ≤ |Λ a| := fun a' => hmax a' (mem_univ _)
  have hpres (b : B) (α β : Fin h) (hne : α ≠ β) (a' : zu B h → A)
      (ha' : |Λ a'| = |Λ a|) : |Λ (a' ∘ zaV b α β)| = |Λ a| :=
    zne Λ (abs_nonneg _) hbnd _ _ (hfold b α β hne)
      (fun a' => ⟨hpos b α β hne a', hpos b β α hne.symm a'⟩) a' ha'
  have hseq (cs : List (zes B h)) (a' : zu B h → A)
      (ha' : |Λ a'| = |Λ a|) : |Λ (a' ∘ foldMap cs)| = |Λ a| := by
    induction cs generalizing a' with
    | nil => exact ha'
    | cons c cs ih =>
      exact ih (a' ∘ zaV c.1 c.2.1.1 c.2.1.2)
        (hpres c.1 c.2.1.1 c.2.1.2 c.2.2.ne a' ha')
  obtain ⟨cs, hcs⟩ := znd (B := B) (h := h)
  have heq : a ∘ foldMap cs = fun _ => a (fun _ => 1) := funext fun v => congrArg a (hcs v)
  refine ⟨a (fun _ => 1), fun a' => ?_⟩
  have hs := hseq cs a rfl
  rw [heq] at hs
  exact (hbnd a').trans_eq hs.symm
noncomputable def zaq {I : Type*} {p : ℕ} [Fact p.Prime]
    (E : Finset (I × I)) (z : I → ZMod p) : ℝ :=
  ∏ e ∈ E, zJ (z e.2 - z e.1)
lemma zfh {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (E : Finset (I × I)) (z : I → ZMod p) :
    zaq E z = ∏ i, ∏ j, if (i,j) ∈ E then zJ (z j - z i) else 1 := by
  classical
  rw [zaq, ← Fintype.prod_ite_mem]
  rw [← univ_product_univ, prod_product]
noncomputable def zcl {I : Type*} [Fintype I]
    (E : Finset ((I ⊕ I) × (I ⊕ I))) : Finset (I × I) := by
  classical
  exact univ.filter fun e => (Sum.inl e.1, Sum.inl e.2) ∈ E
noncomputable def zcm {I : Type*} [Fintype I]
    (E : Finset ((I ⊕ I) × (I ⊕ I))) : Finset (I × I) := by
  classical
  exact univ.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∈ E ∨
    (Sum.inr e.2, Sum.inl e.1) ∈ E
noncomputable def zdN {I : Type*}
    (E : Finset ((I ⊕ I) × (I ⊕ I))) (i j : I) : Bool := by
  classical
  exact decide ((Sum.inl i, Sum.inr j) ∈ E)
lemma zng {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (E : Finset ((I ⊕ I) × (I ⊕ I)))
    (hnoopp : ∀ e ∈ E, (e.2,e.1) ∉ E) (x y : I → ZMod p) :
    zL (zcm E) (zdN E) x y =
      (∏ i, ∏ j, if (Sum.inl i, Sum.inr j) ∈ E then zJ (y j - x i) else 1) *
      (∏ j, ∏ i, if (Sum.inr j, Sum.inl i) ∈ E then zJ (x i - y j) else 1) := by
  classical
  rw [zL, ← Fintype.prod_ite_mem, ← univ_product_univ, prod_product]
  rw [prod_comm (f := fun j i => if (Sum.inr j, Sum.inl i) ∈ E then
    zJ (x i - y j) else 1)]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases hpm : (Sum.inl i, Sum.inr j) ∈ E
  · have hmp := hnoopp _ hpm
    simp [zcm, zdN, hpm, hmp]
  · by_cases hmp : (Sum.inr j, Sum.inl i) ∈ E <;>
      simp [zcm, zdN, hpm, hmp]
lemma znh {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (E : Finset ((I ⊕ I) × (I ⊕ I)))
    (hnoopp : ∀ e ∈ E, (e.2,e.1) ∉ E)
    (href : ∀ i j, (Sum.inr i, Sum.inr j) ∈ E ↔ (Sum.inl i, Sum.inl j) ∈ E)
    (x y : I → ZMod p) :
    zaq E (Sum.elim x y) =
      zaq (zcl E) x * zaq (zcl E) y *
        zL (zcm E) (zdN E) x y := by
  classical
  rw [zfh, Fintype.prod_sum_type]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib]
  rw [zng E hnoopp, zfh, zfh]
  simp only [zcl, mem_filter, mem_univ, true_and, href]
  ring
lemma zhQ {I : Type*} {p : ℕ} [Fact p.Prime]
    (E : Finset (I × I)) (z : I → ZMod p) : 0 ≤ zaq E z := by
  exact prod_nonneg fun e _ => zcN _
lemma zni {I : Type*} {p : ℕ} [Fact p.Prime]
    (E : Finset (I × I)) (z : I → ZMod p) : zaq E z ^ 2 = zaq E z := by
  classical
  unfold zaq
  rw [← prod_pow]
  apply prod_congr rfl
  intro e _
  unfold zJ
  split_ifs <;> norm_num
lemma znj {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (E : Finset (I × I))
    (dir : I → I → Bool) (f : (I → ZMod p) → ℝ) :
    -(32 * E.card : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (-(1 : ℝ) / 8) *
      (𝔼 x : I → ZMod p, (f x)^2) ≤
      𝔼 x : I → ZMod p, 𝔼 y : I → ZMod p, f x * zL E dir x y * f y := by
  have h := zhx hp E dir f f
  have hv : 0 ≤ 𝔼 x : I → ZMod p, (f x)^2 := expect_nonneg (fun _ _ => sq_nonneg _)
  have hs : Real.sqrt (𝔼 x : I → ZMod p, (f x)^2) *
      Real.sqrt (𝔼 x : I → ZMod p, (f x)^2) = 𝔼 x : I → ZMod p, (f x)^2 :=
    Real.mul_self_sqrt hv
  rw [mul_assoc, hs] at h
  have hex : (𝔼 x : I → ZMod p, 𝔼 y : I → ZMod p,
      f x * (zL E dir x y - (1/2:ℝ)^E.card) * f y) =
      (𝔼 x : I → ZMod p, 𝔼 y : I → ZMod p, f x * zL E dir x y * f y) -
        (1/2:ℝ)^E.card * (𝔼 x : I → ZMod p, f x)^2 := by
    simp only [sub_mul, mul_sub, expect_sub_distrib, ← expect_mul, ← mul_expect]
    ring
  rw [hex] at h
  have hc : 0 ≤ (1/2:ℝ)^E.card * (𝔼 x : I → ZMod p, f x)^2 := by positivity
  have hl := (abs_le.mp h).1
  nlinarith
open scoped Classical
noncomputable def zbi {I K : Type*} [Fintype I]
    (e : I ≃ K) (E : Finset (K × K)) : Finset (I × I) := by
  classical
  exact univ.filter fun ij => (e ij.1, e ij.2) ∈ E
lemma zfi {I K : Type*} [Fintype I] {p : ℕ} [Fact p.Prime]
    (e : I ≃ K) (E : Finset (K × K)) (z : K → ZMod p) :
    zaq (zbi e E) (z ∘ e) = zaq E z := by
  classical
  apply prod_equiv (Equiv.prodCongr e e)
  · intro ij
    simp only [zbi, mem_filter, mem_univ, true_and, Equiv.prodCongr_apply]
    rfl
  · intro ij _
    rfl
abbrev zet (S : Finset (Fin zc)) (b : Fin zc) (hb : b ∉ S)
    (α β : Fin zn) := zo (⟨b, hb⟩ : {c : Fin zc // c ∉ S}) α β
abbrev zbB (S : Finset (Fin zc)) (b : Fin zc) (hb : b ∉ S)
    (α β : Fin zn) := zet S b hb α β × zS S
noncomputable instance zAG (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) (α β : Fin zn) :
    Fintype (zbB S b hb α β) := by
  classical
  unfold zbB
  infer_instance
noncomputable def zbL (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β) :
    zbB S b hb α β ⊕ zbB S b hb α β ≃ zag S :=
  (Equiv.sumProdDistrib _ _ _).symm.trans
    (Equiv.prodCongr (zaG (⟨b, hb⟩ : {c : Fin zc // c ∉ S}) hne) (Equiv.refl _))
lemma zhR (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (a : zbB S b hb α β) :
    zbL S b hb hne (Sum.inl a) = (a.1.1, a.2) := rfl
lemma zhS (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (a : zbB S b hb α β) :
    zbL S b hb hne (Sum.inr a) =
      zbU S b α β (a.1.1, a.2) := by
  apply Prod.ext
  · funext c
    change reflect (⟨b,hb⟩ : {c : Fin zc // c ∉ S}) α β a.1.1 c =
      (if c.1 = b then Equiv.swap α β else 1) * a.1.1 c
    have he : c = ⟨b,hb⟩ ↔ c.1 = b := Subtype.ext_iff
    by_cases hc : c = ⟨b,hb⟩
    · subst c; simp [reflect]
    · have hc' : c.1 ≠ b := fun h => hc (he.mpr h)
      simp [reflect, hc, hc']
  · rfl
def zcz (S : Finset (Fin zc)) (b : Fin zc)
    (hb : b ∉ S) (α β : Fin zn) (x : zo b α β) : zet S b hb α β :=
  ⟨zax S x.1, x.2⟩
noncomputable def zcQ (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn) (j : zo b α β → zS S) : ℝ :=
  zaJ (Matrix.submatrix (zab S zam) Subtype.val Subtype.val) j
noncomputable def zaK (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β) :=
  zbi (zbL S b hb hne) (zay S)
lemma znk (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β) :
    ∀ e ∈ zaK S b hb hne, (e.2,e.1) ∉ zaK S b hb hne := by
  classical
  intro e he hh
  simp only [zaK, zbi, mem_filter, mem_univ, true_and] at he hh
  exact zfS S _ he hh
lemma znl (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (a c : zbB S b hb α β) :
    (Sum.inr a, Sum.inr c) ∈ zaK S b hb hne ↔
      (Sum.inl a, Sum.inl c) ∈ zaK S b hb hne := by
  classical
  simp only [zaK, zbi, mem_filter, mem_univ, true_and,
    zhR, zhS]
  exact zhO S b α β ((a.1.1,a.2),(c.1.1,c.2))
lemma znm (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    {p : ℕ} (x y : zbB S b hb α β → ZMod p)
    (j k : zo b α β → zS S) :
    zbv S ((Sum.elim x y) ∘ (zbL S b hb hne).symm)
      ((Sum.elim j k) ∘ (zaG b hne).symm) ∘ (zaG b hne) =
      Sum.elim (fun v => x (zcz S b hb α β v, j v))
        (fun v => y (zcz S b hb α β v, k v)) := by
  funext v
  rcases v with v | v
  · change (Sum.elim x y) ((zbL S b hb hne).symm
        (zax S v.1, (Sum.elim j k) ((zaG b hne).symm ((zaG b hne) (Sum.inl v))))) = _
    rw [Equiv.symm_apply_apply]
    change (Sum.elim x y) ((zbL S b hb hne).symm
      ((zbL S b hb hne) (Sum.inl (zcz S b hb α β v, j v)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change (Sum.elim x y) ((zbL S b hb hne).symm
        (zax S (reflect b α β v.1),
          (Sum.elim j k) ((zaG b hne).symm ((zaG b hne) (Sum.inr v))))) = _
    rw [Equiv.symm_apply_apply]
    change (Sum.elim x y) ((zbL S b hb hne).symm
      (zax S (reflect b α β v.1), k v)) = _
    rw [zhN]
    have he := zhS S b hb hne (zcz S b hb α β v, k v)
    change _ = (zff S b α β (zax S v.1), k v) at he
    rw [← he, Equiv.symm_apply_apply]
    rfl
lemma zhT (S : Finset (Fin zc))
    (b : Fin zc) (α β : Fin zn) (j : zo b α β → zS S) :
    1 ≤ zcQ S b α β j :=
  zfP _ (fun _ _ => zeq S zdf.le _ _) j
lemma znn (S : Finset (Fin zc)) (hS : S.card ≤ zx + 1)
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (j : zo b α β → zS S) : zcQ S b α β j ≤ zaN := by
  let J := (Sum.elim j j) ∘ (zaG b hne).symm
  have hW := zhI S hS J
  have he := zfd (zaG b hne) (zab S zam) J
  have hj : J ∘ zaG b hne = Sum.elim j j := by
    funext x
    exact congrArg (Sum.elim j j) ((zaG b hne).symm_apply_apply x)
  rw [hj, zhM S zam b hb hne] at he
  change zcQ S b α β j * zcQ S b α β j = zbu S J at he
  rw [← he] at hW
  have h1 := zhT S b α β j
  nlinarith
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
lemma zno {I L K V A J : Type*} [Fintype I] [Fintype L] [Fintype K]
    [Fintype V] [Fintype A] [Fintype J] [DecidableEq I] [DecidableEq L]
    [DecidableEq K] [DecidableEq V]
    (e : I ⊕ I ≃ K) (f : L ⊕ L ≃ V) (G : (K → A) → (V → J) → ℝ) :
    (𝔼 Y : K → A, 𝔼 j : V → J, G Y j) =
      𝔼 x : I → A, 𝔼 y : I → A, 𝔼 j : L → J, 𝔼 k : L → J,
        G ((Sum.elim x y) ∘ e.symm) ((Sum.elim j k) ∘ f.symm) := by
  rw [zdv e.symm, zfQ]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  rw [zdv f.symm, zfQ]
lemma znp {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (x y : zbB S b hb α β → ZMod p) :
    zaz S ((Sum.elim x y) ∘ (zbL S b hb hne).symm) =
      zaq (zcl (zaK S b hb hne)) x *
      zaq (zcl (zaK S b hb hne)) y *
      zL (zcm (zaK S b hb hne))
        (zdN (zaK S b hb hne)) x y := by
  let e := zbL S b hb hne
  have hh := zfi e (zay S) ((Sum.elim x y) ∘ e.symm)
  have he : ((Sum.elim x y) ∘ e.symm) ∘ e = Sum.elim x y := by
    funext z
    exact congrArg (Sum.elim x y) (e.symm_apply_apply z)
  rw [he] at hh
  change zaq (zaK S b hb hne) (Sum.elim x y) = _ at hh
  change zaq (zay S) _ = _
  rw [← hh]
  exact znh _ (znk S b hb hne)
    (znl S b hb hne) x y
lemma znq (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (j k : zo b α β → zS S) :
    zbu S ((Sum.elim j k) ∘ (zaG b hne).symm) =
      zcQ S b α β j * zcQ S b α β k := by
  have hh := zfd (zaG b hne) (zab S zam)
    ((Sum.elim j k) ∘ (zaG b hne).symm)
  have he : ((Sum.elim j k) ∘ (zaG b hne).symm) ∘ (zaG b hne) =
      Sum.elim j k := by
    funext z
    exact congrArg (Sum.elim j k) ((zaG b hne).symm_apply_apply z)
  rw [he, zhM S zam b hb hne] at hh
  exact hh.symm
lemma znr {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (b : Fin zc) (hb : b ∉ S)
    {α β : Fin zn} (hne : α ≠ β) (F : (zo b α β → ZMod p) → ℝ) :
    zce S b α β F =
      𝔼 x : zbB S b hb α β → ZMod p,
      𝔼 y : zbB S b hb α β → ZMod p,
      𝔼 j : zo b α β → zS S,
      𝔼 k : zo b α β → zS S,
        zaq (zcl (zaK S b hb hne)) x *
        zaq (zcl (zaK S b hb hne)) y *
        zL (zcm (zaK S b hb hne))
          (zdN (zaK S b hb hne)) x y *
        (zcQ S b α β j * zcQ S b α β k) *
        F (fun v => x (zcz S b hb α β v, j v)) *
        F (fun v => y (zcz S b hb α β v, k v)) := by
  classical
  unfold zce zM
  rw [zno (zbL S b hb hne) (zaG b hne)]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro j _
  apply expect_congr rfl
  intro k _
  rw [znp S b hb hne, znq S b hb hne]
  have hh := znm S b hb hne x y j k
  have hl : (fun v : zo b α β => zbv S
      ((Sum.elim x y) ∘ (zbL S b hb hne).symm)
      ((Sum.elim j k) ∘ (zaG b hne).symm) v.1) =
      fun v => x (zcz S b hb α β v, j v) := by
    funext v
    exact congrFun hh (Sum.inl v)
  have hr : (fun v : zo b α β => zbv S
      ((Sum.elim x y) ∘ (zbL S b hb hne).symm)
      ((Sum.elim j k) ∘ (zaG b hne).symm) (reflect b α β v.1)) =
      fun v => y (zcz S b hb α β v, k v) := by
    funext v
    exact congrFun hh (Sum.inr v)
  dsimp only
  rw [hl, hr]
  ring
lemma zns {J : Type*} [Fintype J] [Nonempty J]
    (W f : J → ℝ) {B : ℝ} (hW : ∀ j, 0 ≤ W j ∧ W j ≤ B) :
    (𝔼 j : J, W j * f j)^2 ≤ B^2 * (𝔼 j : J, (f j)^2) := by
  have hc := expect_mul_sq_le_sq_mul_sq univ W f
  have hw : (𝔼 j : J, (W j)^2) ≤ B^2 :=
    expect_le univ_nonempty (fun j _ => pow_le_pow_left₀ (hW j).1 (hW j).2 _)
  exact hc.trans (mul_le_mul_of_nonneg_right hw (expect_nonneg fun _ _ => sq_nonneg _))
lemma znt {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq L] [Nonempty J] {p : ℕ} [Fact p.Prime]
    (E : Finset (I × I)) (dir : I → I → Bool)
    (K : (I → ZMod p) → ℝ) (W : (L → J) → ℝ)
    (f : (I → ZMod p) → (L → J) → ℝ) :
    (𝔼 x : I → ZMod p, 𝔼 y : I → ZMod p, 𝔼 j : L → J, 𝔼 k : L → J,
      K x * K y * zL E dir x y * (W j * W k) * f x j * f y k) =
      𝔼 x : I → ZMod p, 𝔼 y : I → ZMod p,
        (K x * (𝔼 j : L → J, W j * f x j)) * zL E dir x y *
          (K y * (𝔼 k : L → J, W k * f y k)) := by
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  conv_lhs => arg 2; ext j; arg 2; ext k; rw [show
    K x * K y * zL E dir x y * (W j * W k) * f x j * f y k =
      (K x * zL E dir x y * K y) * ((W j * f x j) * (W k * f y k)) by ring]
  simp only [← mul_expect, ← expect_mul]
  ring
lemma znu {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq L] [Nonempty J] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (E : Finset (I × I)) (dir : I → I → Bool)
    (K : (I → ZMod p) → ℝ) (hK : ∀ x, 0 ≤ K x ∧ (K x)^2 = K x)
    (W : (L → J) → ℝ) {B : ℝ} (hW : ∀ j, 0 ≤ W j ∧ W j ≤ B)
    (f : (I → ZMod p) → (L → J) → ℝ) :
    -(32 * E.card : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (-(1 : ℝ) / 8) * B^2 *
      (𝔼 x : I → ZMod p, 𝔼 j : L → J, K x * (f x j)^2) ≤
      𝔼 x : I → ZMod p, 𝔼 y : I → ZMod p, 𝔼 j : L → J, 𝔼 k : L → J,
        K x * K y * zL E dir x y * (W j * W k) * f x j * f y k := by
  rw [znt]
  let G (x : I → ZMod p) := K x * (𝔼 j : L → J, W j * f x j)
  have h := znj hp E dir G
  have hg : (𝔼 x : I → ZMod p, (G x)^2) ≤
      B^2 * (𝔼 x : I → ZMod p, 𝔼 j : L → J, K x * (f x j)^2) := by
    rw [mul_expect]
    apply expect_le_expect
    intro x _
    dsimp [G]
    rw [mul_pow, (hK x).2, ← mul_expect]
    calc
      _ ≤ K x * (B^2 * (𝔼 j : L → J, (f x j)^2)) :=
        mul_le_mul_of_nonneg_left (zns W (f x) hW) (hK x).1
      _ = _ := by ring
  have hc : 0 ≤ (32 * E.card : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (-(1 : ℝ) / 8) := by positivity
  have hm := mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr hc)
  change _ ≤ 𝔼 x : I → ZMod p, 𝔼 y : I → ZMod p, G x * zL E dir x y * G y
  calc
    _ = -((32 * E.card : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (-(1 : ℝ) / 8)) *
      (B^2 * (𝔼 x : I → ZMod p, 𝔼 j : L → J, K x * (f x j)^2)) := by ring
    _ ≤ -((32 * E.card : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (-(1 : ℝ) / 8)) *
      (𝔼 x : I → ZMod p, (G x)^2) := hm
    _ ≤ _ := by simpa only [neg_mul] using h
noncomputable def zdx {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (b : Fin zc) (hb : b ∉ S)
    {α β : Fin zn} (hne : α ≠ β) (F : (zo b α β → ZMod p) → ℝ) : ℝ :=
  𝔼 x : zbB S b hb α β → ZMod p,
  𝔼 j : zo b α β → zS S,
    zaq (zcl (zaK S b hb hne)) x *
      (F (fun v => x (zcz S b hb α β v, j v))) ^ 2
lemma zhU {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (b : Fin zc) (hb : b ∉ S)
    {α β : Fin zn} (hne : α ≠ β) (F : (zo b α β → ZMod p) → ℝ) :
    0 ≤ zdx S b hb hne F :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg (zhQ _ _) (sq_nonneg _)
lemma zhV {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (S : Finset (Fin zc)) (hS : S.card ≤ zx + 1)
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    -(32 * (zcm (zaK S b hb hne)).card : ℝ) ^ ((1 : ℝ) / 4) *
      (p : ℝ) ^ (-(1 : ℝ) / 8) * zaN ^ 2 *
        zdx S b hb hne F ≤ zce S b α β F := by
  rw [znr S b hb hne]
  exact znu hp _ _ _ (fun x =>
    ⟨zhQ _ x, zni _ x⟩)
    (zcQ S b α β) (fun j =>
      ⟨(zhT S b α β j).trans' (by norm_num),
        znn S hS b hb hne j⟩) _
lemma znv (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) (α β : Fin zn) :
    Fintype.card (zbB S b hb α β) ≤ Fintype.card za := by
  classical
  have hsub : Fintype.card (zet S b hb α β) ≤
      (Nat.factorial zn) ^ (zc - S.card) := by
    rw [← zmG S]
    exact Fintype.card_subtype_le _
  have hS : S.card ≤ zc := by
    simpa using (card_le_card (subset_univ S))
  have hr : zbK ≤ Nat.factorial zn := Nat.div_le_self _ _
  rw [zmF]
  rw [show Fintype.card (zbB S b hb α β) =
      Fintype.card (zet S b hb α β) * (zbK ^ S.card) by
        simp only [zbB, Fintype.card_prod, zS, Fintype.card_fin]]
  calc
    _ ≤ (Nat.factorial zn) ^ (zc - S.card) *
        (Nat.factorial zn) ^ S.card := Nat.mul_le_mul hsub (Nat.pow_le_pow_left hr _)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hS]
lemma znw {I : Type*} [Fintype I] (E : Finset (I × I))
    {d : ℕ} (hd : Fintype.card I ≤ d) : E.card ≤ d^2 := by
  calc
    _ ≤ Fintype.card (I × I) := card_le_univ _
    _ = (Fintype.card I)^2 := by rw [Fintype.card_prod, sq]
    _ ≤ _ := Nat.pow_le_pow_left hd _
lemma znx (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β) :
    (zcm (zaK S b hb hne)).card ≤ (Fintype.card za)^2 :=
  znw _ (znv S b hb α β)
noncomputable def zdy : ℝ :=
  (32 * (Fintype.card za : ℝ)^2) ^ ((1 : ℝ) / 4) * zaN^2
lemma zny {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (S : Finset (Fin zc)) (hS : S.card ≤ zx + 1)
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    -zdy * (p : ℝ)^(-(1 : ℝ)/8) *
      zdx S b hb hne F ≤ zce S b α β F := by
  have hc : (32 * ((zcm (zaK S b hb hne)).card : ℝ)) ^ ((1:ℝ)/4) ≤
      (32 * (Fintype.card za : ℝ)^2) ^ ((1:ℝ)/4) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have ht : ((zcm (zaK S b hb hne)).card : ℝ) ≤
        (Fintype.card za : ℝ)^2 := by
      exact_mod_cast znx S b hb hne
    linarith
  have hm : 0 ≤ (p : ℝ)^(-(1:ℝ)/8) * zaN^2 *
      zdx S b hb hne F :=
    mul_nonneg (by positivity) (zhU S b hb hne F)
  have ht := mul_le_mul_of_nonneg_right hc hm
  have he := zhV hp S hS b hb hne F
  dsimp [zdy]
  nlinarith
lemma znz (S : Finset (Fin zc))
    (hs : S.card = zx + 1) (b : Fin zc) (hb : b ∉ S)
    {α β : Fin zn} (hne : α ≠ β) :
    zaK S b hb hne = ∅ := by
  have ht : ¬ S.card ≤ zx := by omega
  simp [zaK, zbi, zay, ht]
lemma znA {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (S : Finset (Fin zc)) (hs : S.card = zx + 1)
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    0 ≤ zce S b α β F := by
  have h := zhV hp S (by omega) b hb hne F
  simpa only [znz S hs b hb hne, zcm,
    notMem_empty, or_self, filter_false, card_empty, Nat.cast_zero, mul_zero,
    Real.zero_rpow (by norm_num : (1 : ℝ)/4 ≠ 0), neg_zero, zero_mul] using h
abbrev zdO (α β : Fin zn) :=
  {w : Equiv.Perm (Fin zn) // w.symm α < w.symm β}
noncomputable def znB {h : ℕ} (α β : Fin h) :
    {w : Equiv.Perm (Fin h) // w.symm α < w.symm β} ≃ (zo () α β : Type) where
  toFun w := ⟨fun _ => w.1, w.2⟩
  invFun w := ⟨w.1 (), w.2⟩
  left_inv _ := rfl
  right_inv w := by ext u; cases u; rfl
lemma znC {h : ℕ} {α β : Fin h} (hne : α ≠ β) :
    Fintype.card {w : Equiv.Perm (Fin h) // w.symm α < w.symm β} = Nat.factorial h / 2 := by
  have hh := zhD () hne
  rw [← Fintype.card_congr (znB α β), Fintype.card_unit, pow_one] at hh
  omega
lemma zhW {α β : Fin zn} (hne : α ≠ β) :
    Fintype.card (zdO α β) = zbK :=
  znC hne
def zeu (S : Finset (Fin zc)) (b : Fin zc)
    (a : zbT S) : zbT (insert b S) :=
  fun c => a ⟨c.1, fun hc => c.2 (mem_insert_of_mem hc)⟩
def zcA (S : Finset (Fin zc)) (b : Fin zc)
    (u : zbT (insert b S)) (w : Equiv.Perm (Fin zn)) : zbT S :=
  fun c => if hc : c.1 = b then w else u ⟨c.1, by simp [hc, c.2]⟩
lemma zhX (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S)
    (u : zbT (insert b S)) (w : Equiv.Perm (Fin zn)) :
    zcA S b u w ⟨b, hb⟩ = w := by
  simp [zcA]
lemma znD (S : Finset (Fin zc)) (b : Fin zc)
    (u : zbT (insert b S)) (w : Equiv.Perm (Fin zn)) :
    zeu S b (zcA S b u w) = u := by
  funext c
  have hb : c.1 ≠ b := by intro h; exact c.2 (by simp [h])
  simp [zeu, zcA, hb]
lemma znE (S : Finset (Fin zc)) (b : Fin zc)
    (hb : b ∉ S) (a : zbT S) :
    zcA S b (zeu S b a) (a ⟨b,hb⟩) = a := by
  funext c
  by_cases hc : c.1 = b
  · have he : c = ⟨b,hb⟩ := Subtype.ext hc
    subst c
    simp [zcA]
  · simp [zcA, zeu, hc]
noncomputable def znF (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) (α β : Fin zn) :
    zet S b hb α β ≃ zbT (insert b S) × zdO α β where
  toFun a := (zeu S b a.1, ⟨a.1 ⟨b,hb⟩, a.2⟩)
  invFun a := ⟨zcA S b a.1 a.2.1, by
    change (zcA S b a.1 a.2.1 ⟨b,hb⟩).symm α <
      (zcA S b a.1 a.2.1 ⟨b,hb⟩).symm β
    rw [zhX]
    exact a.2.2⟩
  left_inv a := Subtype.ext (znE S b hb a.1)
  right_inv a := by
    apply Prod.ext
    · exact znD S b a.1 a.2.1
    · apply Subtype.ext
      exact zhX S b hb a.1 a.2.1
noncomputable def zev (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β) :
    zS (insert b S) ≃ zdO α β × zS S :=
  Fintype.equivOfCardEq (by
    simp only [zS, Fintype.card_fin, Fintype.card_prod,
      zhW hne, card_insert_of_notMem hb, pow_succ, mul_comm])
noncomputable def zew (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β) :
    zbB S b hb α β ≃ zag (insert b S) :=
  ((Equiv.prodCongr (znF S b hb α β) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)).trans
      (Equiv.prodCongr (Equiv.refl _) (zev S b hb hne).symm)
lemma znG {I : Type*} [Fintype I] (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (i : I) :
    (Fintype.card I : ℝ)⁻¹ * f i ≤ 𝔼 j : I, f j := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  rw [mul_comm ((Fintype.card I : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => hf j) (mem_univ i))
    (inv_nonneg.mpr (Nat.cast_nonneg _))
lemma znH {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]
    [DecidableEq V] (f : (V → W × I) → ℝ) :
    (𝔼 j : V → W × I, f j) =
      𝔼 w : V → W, 𝔼 i : V → I, f (fun v => (w v, i v)) := by
  calc
    _ = 𝔼 j : (V → W) × (V → I), f (fun v => (j.1 v,j.2 v)) :=
      Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => W) (fun _ => I))
        _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ, expect_product]
lemma znI {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]
    [DecidableEq V] (f : (V → W × I) → ℝ) (hf : ∀ j, 0 ≤ f j) (w : V → W) :
    ((Fintype.card W : ℝ) ^ Fintype.card V)⁻¹ *
      (𝔼 i : V → I, f (fun v => (w v, i v))) ≤ 𝔼 j : V → W × I, f j := by
  rw [znH]
  simpa only [Fintype.card_fun, Nat.cast_pow] using
    znG (fun w : V → W => 𝔼 i : V → I, f (fun v => (w v,i v)))
      (fun w => expect_nonneg fun i _ => hf _) w
def zhY (b : Fin zc) (α β : Fin zn) (v : zo b α β) :
    zdO α β := ⟨v.1 b, v.2⟩
lemma znJ (S : Finset (Fin zc))
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (v : zo b α β) (i : zS S) :
    zew S b hb hne (zcz S b hb α β v, i) =
      (zax (insert b S) v.1,
        (zev S b hb hne).symm (zhY b α β v, i)) := by
  apply Prod.ext
  · rfl
  · rfl
lemma znK (S : Finset (Fin zc)) (hs : S.card ≤ zx)
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β) :
    zbi (zew S b hb hne) (zay (insert b S)) ⊆
      zcl (zaK S b hb hne) := by
  intro a ha
  simp only [zbi, mem_filter, mem_univ, true_and] at ha
  simp only [zcl, mem_filter, mem_univ, true_and, zaK,
    zbi, zhR, zay, if_pos hs]
  unfold zay at ha
  split_ifs at ha with hnew
  · have h := (mem_filter.mp ha).2
    let f : {c : Fin zc // c ∉ insert b S} ↪
        {c : Fin zc // c ∉ S} :=
      ⟨fun c => ⟨c.1, fun hc => c.2 (mem_insert_of_mem hc)⟩,
        fun c d he => Subtype.ext (congrArg (fun x : {c : Fin zc // c ∉ S} => x.val) he)⟩
    exact zms zbh (zx + 1) f a.1.1.1 a.2.1.1 h
  · simp at ha
lemma znL {I : Type*} {p : ℕ} [Fact p.Prime]
    {E E' : Finset (I × I)} (hE : E' ⊆ E) (z : I → ZMod p) :
    zaq E z ≤ zaq E' z :=
  prod_le_prod_of_subset_of_le_one hE (fun _ _ => zcN _)
    (fun _ _ _ => zep _)
lemma znM {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (hs : S.card ≤ zx)
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (Y : zag (insert b S) → ZMod p) :
    zaq (zcl (zaK S b hb hne))
      (Y ∘ zew S b hb hne) ≤ zaz (insert b S) Y := by
  have h := znL (znK S hs b hb hne)
    (Y ∘ zew S b hb hne)
  rw [zfi] at h
  exact h
lemma znN {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (hs : S.card ≤ zx)
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    ((zbK : ℝ)^Fintype.card (zo b α β))⁻¹ * zdx S b hb hne F ≤
      𝔼 Y : zag (insert b S) → ZMod p,
      𝔼 j : zo b α β → zS (insert b S),
        zaz (insert b S) Y *
          (F (fun v => Y (zax (insert b S) v.1, j v)))^2 := by
  unfold zdx
  rw [zdv (zew S b hb hne)]
  rw [mul_expect]
  apply expect_le_expect
  intro Y _
  have hV := znM S hs b hb hne Y
  have hrest := znI
    (fun j : zo b α β → zdO α β × zS S =>
      zaz (insert b S) Y * (F (fun v =>
        Y (zax (insert b S) v.1, (zev S b hb hne).symm (j v))))^2)
    (fun j => mul_nonneg (zfe _ _) (sq_nonneg _)) (zhY b α β)
  rw [zhW hne] at hrest
  have he : (𝔼 j : zo b α β → zS (insert b S),
      zaz (insert b S) Y * (F (fun v => Y (zax (insert b S) v.1,j v)))^2) =
      𝔼 j : zo b α β → zdO α β × zS S,
      zaz (insert b S) Y * (F (fun v =>
        Y (zax (insert b S) v.1, (zev S b hb hne).symm (j v))))^2 := by
    apply Fintype.expect_equiv
      (Equiv.arrowCongr (Equiv.refl _) (zev S b hb hne))
    intro j
    simp
  rw [he]
  refine le_trans ?_ hrest
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
  apply expect_le_expect
  intro j _
  dsimp only [Function.comp_apply]
  simp only [znJ]
  exact mul_le_mul_of_nonneg_right hV (sq_nonneg _)
lemma znO {B : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (b : B) {α β : Fin h} (hne : α ≠ β) :
    Fintype.card (zo b α β) = (Nat.factorial h)^Fintype.card B / 2 := by
  have hh := zhD b hne
  omega
def zcR : ℕ := (Nat.factorial zn)^zc / 2
lemma zhZ (b : Fin zc) {α β : Fin zn} (hne : α ≠ β) :
    Fintype.card (zo b α β) = zcR := by
  simpa only [zcR, Fintype.card_fin] using znO b hne
lemma znP : 1 ≤ (zbK : ℝ) := by exact_mod_cast zer
noncomputable def zdz : ℝ :=
  (Real.exp zcP - 1)^zcR /
    ((zbK : ℝ)^(zx + 1))^zcR
lemma zia : 0 < zdz := by
  exact div_pos (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zfO)) _)
    (pow_pos (pow_pos (Nat.cast_pos.mpr zer) _) _)
lemma znQ (S : Finset (Fin zc)) (hs : S.card ≤ zx + 1)
    (b : Fin zc) {α β : Fin zn} (hne : α ≠ β) :
    zdz ≤ (Real.exp zcP - 1)^Fintype.card (zo b α β) /
      (Fintype.card (zS S) : ℝ)^Fintype.card (zo b α β) := by
  rw [zhZ b hne]
  simp only [zS, Fintype.card_fin, Nat.cast_pow]
  apply div_le_div_of_nonneg_left
    (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp zfO.le)) _)
    (pow_pos (pow_pos (Nat.cast_pos.mpr zer) _) _)
  exact pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) _)
    (pow_le_pow_right₀ znP hs) _
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
lemma znR {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (hs : S.card ≤ zx + 1)
    (b : Fin zc) (hb : b ∈ S) {α β : Fin zn} (hne : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    zdz * (𝔼 Y : zag S → ZMod p,
      𝔼 j : zo b α β → zS S,
        zaz S Y * (F (fun v => Y (zax S v.1, j v)))^2) ≤
      zce S b α β F := by
  refine le_trans (mul_le_mul_of_nonneg_right (znQ S hs b hne) ?_)
    (zmM S b hb hne F)
  exact expect_nonneg fun Y _ => expect_nonneg fun j _ =>
    mul_nonneg (zfe _ _) (sq_nonneg _)
lemma znS {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (hs : S.card ≤ zx)
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    zdz * ((zbK : ℝ)^zcR)⁻¹ *
      zdx S b hb hne F ≤ zce (insert b S) b α β F := by
  have hr := znN S hs b hb hne F
  rw [zhZ b hne] at hr
  have hs' : (insert b S).card ≤ zx + 1 := by
    rw [card_insert_of_notMem hb]; omega
  have h := mul_le_mul_of_nonneg_left hr zia.le
  rw [← mul_assoc] at h
  exact h.trans (znR (insert b S) hs' b (mem_insert_self ..) hne F)
lemma znT {B : Type*} [Fintype B] [DecidableEq B]
    (b : B) (t : ℕ) (f : Finset B → ℝ)
    (hpair : ∀ S, b ∉ S → S.card ≤ t → 0 ≤ f S + f (insert b S))
    (hterm : ∀ S, b ∉ S → S.card = t + 1 → 0 ≤ f S) :
    0 ≤ ∑ S ∈ (univ : Finset B).powerset, if S.card ≤ t + 1 then f S else 0 := by
  classical
  rw [← insert_erase (mem_univ b), sum_powerset_insert (notMem_erase b univ), ← sum_add_distrib]
  apply sum_nonneg
  intro S hS
  have hb : b ∉ S := notMem_mono (mem_powerset.mp hS) (notMem_erase b univ)
  rw [card_insert_of_notMem hb]
  by_cases ht : S.card ≤ t
  · simp only [if_pos (by omega : S.card ≤ t + 1),
      if_pos (by omega : S.card + 1 ≤ t + 1)]
    exact hpair S hb ht
  · by_cases he : S.card = t + 1
    · simp only [he, le_refl, ite_true, if_neg (by omega : ¬ t + 1 + 1 ≤ t + 1), add_zero]
      exact hterm S hb he
    · simp [show ¬ S.card ≤ t + 1 by omega, show ¬ S.card + 1 ≤ t + 1 by omega]
lemma znU {C a p : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p)
    (hthreshold : (C / a)^16 ≤ p) :
    C * p^(-(1 : ℝ)/8) ≤ a * p^(-(1 : ℝ)/16) := by
  have hroot := Real.rpow_le_rpow (pow_nonneg (div_nonneg hC ha.le) 16) hthreshold
    (by norm_num : 0 ≤ (1 : ℝ)/16)
  have hx : ((C/a)^16)^((1 : ℝ)/16) = C/a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hC ha.le)]
    norm_num
  rw [hx] at hroot
  have hh := mul_le_mul_of_nonneg_right hroot
    (mul_nonneg ha.le (Real.rpow_nonneg hp.le (-(1 : ℝ)/8)))
  have hpow : p^((1 : ℝ)/16) * p^(-(1 : ℝ)/8) = p^(-(1 : ℝ)/16) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  calc
    C * p^(-(1 : ℝ)/8) = (C/a) * (a * p^(-(1 : ℝ)/8)) := by field_simp
    _ ≤ p^((1 : ℝ)/16) * (a * p^(-(1 : ℝ)/8)) := hh
    _ = a * p^(-(1 : ℝ)/16) := by rw [mul_left_comm, hpow]
lemma znV : 0 ≤ zdy :=
  mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) _)
    (sq_nonneg _)
noncomputable def zbj : ℝ :=
  max 3 ((zdy * (zbK : ℝ)^zcR /
    zdz)^16)
lemma znW {p : ℕ} [Fact p.Prime]
    (hp : zbj ≤ (p : ℝ))
    (S : Finset (Fin zc)) (hs : S.card ≤ zx)
    (b : Fin zc) (hb : b ∉ S) {α β : Fin zn} (hne : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    0 ≤ zce S b α β F + (p : ℝ)^(-(1 : ℝ)/16) *
      zce (insert b S) b α β F := by
  have hp3 : (3 : ℝ) ≤ p := (le_max_left _ _).trans hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp3
  have hp2 : p ≠ 2 := by intro h; subst p; norm_num at hp3
  let a := zdz * ((zbK : ℝ)^zcR)⁻¹
  have hr : 0 < (zbK : ℝ)^zcR := pow_pos (Nat.cast_pos.mpr zer) _
  have ha : 0 < a := mul_pos zia (inv_pos.mpr hr)
  have hC : zdy / a =
      zdy * (zbK : ℝ)^zcR / zdz := by
    dsimp [a]
    field_simp
  have hthreshold : (zdy / a)^16 ≤ (p : ℝ) := by
    rw [hC]
    exact (le_max_right _ _).trans hp
  have hc := znU znV ha hp0 hthreshold
  have hl := zny hp2 S (by omega) b hb hne F
  have hd := znS S hs b hb hne F
  have hd' := mul_le_mul_of_nonneg_left hd
    (Real.rpow_nonneg hp0.le (-(1 : ℝ)/16))
  have hD := zhU S b hb hne F
  have hcd := mul_le_mul_of_nonneg_right hc hD
  dsimp [a] at hcd
  nlinarith
noncomputable def zaW (p : ℕ) (S : Finset (Fin zc)) : ℝ :=
  (p : ℝ)^(-(S.card : ℝ)/16)
lemma zdh (p : ℕ) (S : Finset (Fin zc)) :
    0 ≤ zaW p S := Real.rpow_nonneg (Nat.cast_nonneg _) _
lemma znX {p : ℕ} (hp : 0 < p)
    (S : Finset (Fin zc)) (b : Fin zc) (hb : b ∉ S) :
    zaW p (insert b S) = zaW p S * (p : ℝ)^(-(1 : ℝ)/16) := by
  unfold zaW
  rw [card_insert_of_notMem hb, Nat.cast_add, Nat.cast_one]
  rw [show -((S.card : ℝ)+1)/16 = -(S.card : ℝ)/16 + -(1 : ℝ)/16 by ring]
  exact Real.rpow_add (Nat.cast_pos.mpr hp) _ _
noncomputable def zaP {p : ℕ} [Fact p.Prime]
    (G : (za → ZMod p) → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin zc)).powerset,
    if S.card ≤ zx + 1 then zaW p S * zM S G else 0
lemma znY {p : ℕ} [Fact p.Prime]
    (hp : zbj ≤ (p : ℝ))
    (b : Fin zc) {α β : Fin zn} (hne : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    0 ≤ zaP (fun z => F (fun v => z v.1) * F (fun v => z (reflect b α β v.1))) := by
  apply znT b zx
  · intro S hb hs
    have hh := mul_nonneg (zdh p S) (znW hp S hs b hb hne F)
    rw [znX (Fact.out : p.Prime).pos S b hb]
    simpa only [zce, mul_add, mul_assoc] using hh
  · intro S hb hs
    exact mul_nonneg (zdh p S)
      (znA (by
        have hc : (3 : ℝ) ≤ p := (le_max_left _ _).trans hp
        intro h; subst p; norm_num at hc) S hs b hb hne F)
lemma znZ {p : ℕ} [Fact p.Prime]
    (b : Fin zc) (α β : Fin zn)
    (F G : (zo b α β → ZMod p) → ℝ) :
    zaP (fun z => F (fun v => z v.1) * G (fun v => z (reflect b α β v.1))) =
    zaP (fun z => G (fun v => z v.1) * F (fun v => z (reflect b α β v.1))) := by
  apply sum_congr rfl
  intro S _
  split_ifs
  · rw [zmY]
  · rfl
noncomputable def zbC {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) : ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ where
  toFun := zM S
  map_add' F G := by simp [zM, mul_add, expect_add_distrib]
  map_smul' c F := by
    simp only [zM, Pi.smul_apply, smul_eq_mul]
    simp_rw [show ∀ a b d : ℝ, a * b * (c * d) = c * (a * b * d) by intros; ring]
    simp_rw [← mul_expect]
    rfl
noncomputable def zex {p : ℕ} [Fact p.Prime] :
    ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ where
  toFun := zaP
  map_add' F G := by
    unfold zaP
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    split_ifs with hs
    · change _ * zbC S (F+G) = _
      rw [map_add, mul_add]
      rfl
    · simp
  map_smul' c F := by
    change zaP (c • F) = c * zaP F
    unfold zaP
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    split_ifs with hs
    · change _ * zbC S (c • F) = _
      rw [map_smul, smul_eq_mul]
      change zaW p S * (c * zM S F) =
        c * (zaW p S * zM S F)
      ring
    · simp
lemma zdi {p : ℕ} [Fact p.Prime]
    (F : (za → ZMod p) → ℝ) : zex F = zaP F := by
  simp only [zex, LinearMap.coe_mk, AddHom.coe_mk]
lemma zfj {p : ℕ} [Fact p.Prime]
    (F : (za → ZMod p) → ℝ) (hF : ∀ z, 0 ≤ F z) :
    0 ≤ zaP F := by
  apply sum_nonneg
  intro S _
  split_ifs
  · exact mul_nonneg (zdh p S) (zdw S F hF)
  · exact le_rfl
noncomputable def zey : ℕ := (zay ∅).card
noncomputable def zdj : ℝ := (1/2 : ℝ)^(zey+1)
noncomputable def zG : ℝ :=
  max 3 (((2 : ℝ)^(zey+1) * zey)^2)
lemma zcn : 0 < zdj := pow_pos (by norm_num) _
lemma zoa {E c p : ℝ} (hE : 0 ≤ E) (hc : 0 < c)
    (hp : 0 < p) (h : (E/c)^2 ≤ p) : E * p^(-(1 : ℝ)/2) ≤ c := by
  have hh := Real.rpow_le_rpow (sq_nonneg (E/c)) h (by norm_num : 0 ≤ (1 : ℝ)/2)
  have he : ((E/c)^2)^((1 : ℝ)/2) = E/c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hE hc.le)]
    norm_num
  rw [he] at hh
  have hh' := mul_le_mul_of_nonneg_right hh
    (mul_nonneg hc.le (Real.rpow_nonneg hp.le (-(1 : ℝ)/2)))
  have hp' : p^((1 : ℝ)/2) * p^(-(1 : ℝ)/2) = 1 := by
    rw [← Real.rpow_add hp]
    norm_num
  calc
    _ = (E/c) * (c * p^(-(1 : ℝ)/2)) := by field_simp
    _ ≤ p^((1 : ℝ)/2) * (c * p^(-(1 : ℝ)/2)) := hh'
    _ = c := by rw [mul_left_comm, hp', mul_one]
lemma zob (e : ℕ) {m p : ℝ}
    (hp : max 3 (((2 : ℝ)^(e+1) * e)^2) ≤ p)
    (hcount : |m-(1/2 : ℝ)^e| ≤ (e : ℝ)*p^(-(1 : ℝ)/2)) :
    (1/2 : ℝ)^(e+1) ≤ m := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num : (0 : ℝ)<3) ((le_max_left _ _).trans hp)
  have hc0 : 0 < (1/2 : ℝ)^(e+1) := pow_pos (by norm_num) _
  have he : (e : ℝ) / (1/2 : ℝ)^(e+1) = (2 : ℝ)^(e+1)*e := by
    rw [one_div_pow]
    field_simp
  have hc := zoa (Nat.cast_nonneg e) hc0 hp0
    (by rw [he]; exact (le_max_right _ _).trans hp)
  have hc2 : (1/2 : ℝ)^e = 2*(1/2 : ℝ)^(e+1) := by rw [pow_succ]; ring
  have he' := hcount.trans hc
  rw [abs_le, hc2] at he'
  linarith [he'.1]
lemma zib {p : ℕ} [Fact p.Prime]
    (hp : zG ≤ (p : ℝ)) :
    zdj ≤ zM (p := p) ∅ (fun _ => 1) := by
  apply zob zey hp
  have hp3 : (3 : ℝ) ≤ p := (le_max_left _ _).trans hp
  have hp2 : p ≠ 2 := by intro h; subst p; norm_num at hp3
  exact (zmR hp2).trans (mul_le_mul_of_nonneg_left
    (zhw (p := p)) (Nat.cast_nonneg zey))
lemma zfk {p : ℕ} [Fact p.Prime]
    (hp : zG ≤ (p : ℝ)) :
    zdj ≤ zaP (p := p) (fun _ => 1) := by
  refine (zib hp).trans ?_
  have hterm : ∀ S : Finset (Fin zc), 0 ≤
      if S.card ≤ zx+1 then zaW p S * zM (p := p) S (fun _ => 1) else 0 := by
    intro S
    split_ifs
    · exact mul_nonneg (zdh p S)
        (zdw S _ (fun _ => by norm_num))
    · exact le_rfl
  have hh := single_le_sum (s := (univ : Finset (Fin zc)).powerset)
    (fun S _ => hterm S) (a := ∅) (mem_powerset.mpr (empty_subset _))
  simpa only [card_empty, Nat.zero_le, ite_true, zaW, Nat.cast_zero,
    neg_zero, zero_div, Real.rpow_zero, one_mul, zaP] using hh
noncomputable def zaj {p : ℕ} [Fact p.Prime] :
    ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ :=
  (zaP (p := p) (fun _ => 1))⁻¹ • zex
lemma zfl {p : ℕ} [Fact p.Prime]
    (hp : zG ≤ (p : ℝ)) : zaj (p := p) (fun _ => 1) = 1 := by
  have hm := lt_of_lt_of_le zcn (zfk hp)
  simp only [zaj, LinearMap.smul_apply, smul_eq_mul, zdi,
    inv_mul_cancel₀ hm.ne']
lemma zfm {p : ℕ} [Fact p.Prime] (F : (za → ZMod p) → ℝ)
    (hF : ∀ z, 0 ≤ F z) : 0 ≤ zaj F :=
  mul_nonneg (inv_nonneg.mpr (zfj _ (fun _ => by norm_num)))
    (by rw [zdi]; exact zfj F hF)
lemma zfT {p : ℕ} [Fact p.Prime]
    (hp : zbj ≤ (p : ℝ))
    (b : Fin zc) {α β : Fin zn} (hne : α ≠ β)
    (F : (zo b α β → ZMod p) → ℝ) :
    0 ≤ zaj (fun z => F (fun v => z v.1) * F (fun v => z (reflect b α β v.1))) := by
  apply mul_nonneg (inv_nonneg.mpr (zfj _ (fun _ => by norm_num)))
  rw [zdi]
  exact znY hp b hne F
lemma zfU {p : ℕ} [Fact p.Prime]
    (b : Fin zc) (α β : Fin zn)
    (F G : (zo b α β → ZMod p) → ℝ) :
    zaj (fun z => F (fun v => z v.1) * G (fun v => z (reflect b α β v.1))) =
    zaj (fun z => G (fun v => z v.1) * F (fun v => z (reflect b α β v.1))) := by
  simp only [zaj, LinearMap.smul_apply, smul_eq_mul, zdi,
    znZ b α β F G]
lemma zdk {X : Type*} [Fintype X] [DecidableEq X]
    (L : (X → ℝ) →ₗ[ℝ] ℝ) (f : X → ℝ) :
    L f = ∑ x, L (fun y => if y = x then 1 else 0) * f x := by
  classical
  have hf : f = ∑ x, f x • (fun y => if y = x then (1 : ℝ) else 0) := by
    ext y
    simp
  conv_lhs => rw [hf, map_sum]
  apply sum_congr rfl
  intro x _
  simp [mul_comm]
lemma zoc {X I : Type*}
    (L : (X → ℝ) →ₗ[ℝ] ℝ) (left right : X → I)
    (hsym : ∀ F G : I → ℝ,
      L (fun z => F (left z) * G (right z)) =
      L (fun z => G (left z) * F (right z)))
    (hpos : ∀ F : I → ℝ, 0 ≤ L (fun z => F (left z) * F (right z)))
    (F G : I → ℝ) :
    |L (fun z => F (left z) * G (right z))|^2 ≤
      L (fun z => F (left z) * F (right z)) *
      L (fun z => G (left z) * G (right z)) := by
  have hquad (t : ℝ) := hpos (fun x => t * F x + G x)
  have heq (t : ℝ) :
      (fun z => (t * F (left z) + G (left z)) *
        (t * F (right z) + G (right z))) =
      (t*t) • (fun z => F (left z) * F (right z)) +
      t • (fun z => F (left z) * G (right z)) +
      t • (fun z => G (left z) * F (right z)) +
      (fun z => G (left z) * G (right z)) := by
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [heq, map_add, map_smul, smul_eq_mul, ← hsym F G] at hquad
  have hq := discrim_le_zero (fun t => show 0 ≤
    L (fun z => F (left z) * F (right z)) * (t*t) +
      (2*L (fun z => F (left z) * G (right z))) * t +
      L (fun z => G (left z) * G (right z)) by nlinarith [hquad t])
  rw [discrim] at hq
  rw [sq_abs]
  nlinarith
noncomputable def zj {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (a : V → X → ℝ) : ℝ :=
  L (fun z => ∏ v, a v (z v))
noncomputable def zv {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (g : X → ℝ) : ℝ :=
  zj L (fun _ => g)
lemma zic {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (a : V → X → ℝ) (c : V → ℝ) :
    zj L (fun v x => a v x / c v) =
      zj L a / ∏ v, c v := by
  unfold zj
  simp_rw [prod_div_distrib]
  have he : (fun z : V → X => (∏ v, a v (z v)) / ∏ v, c v) =
      (∏ v, c v)⁻¹ • (fun z : V → X => ∏ v, a v (z v)) := by
    ext z
    simp [div_eq_mul_inv, mul_comm]
  rw [he, map_smul, smul_eq_mul]
  ring
lemma zod {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (g : X → ℝ) (c : ℝ) :
    zv L (fun x => g x / c) =
      zv L g / c^(Fintype.card V) := by
  unfold zv
  simpa only [prod_const, card_univ] using
    zic L (fun _ => g) (fun _ => c)
lemma zoe {V X : Type*} [Fintype V] [Nonempty V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ)
    (hdiag : ∀ g, 0 ≤ zv L g)
    (hmax : ∀ a : V → X → ℝ, ∃ i : V,
      |zj L a| ≤ zv L (a i))
    (a : V → X → ℝ) :
    |zj L a| ≤
      ∏ v, (zv L (a v))^((1 : ℝ)/(Fintype.card V : ℝ)) := by
  classical
  let d : ℝ := Fintype.card V
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hε (ε : ℝ) (hε : 0 < ε) :
      |zj L a| ≤ ∏ v, (zv L (a v)+ε)^((1 : ℝ)/d) := by
    let c (v : V) : ℝ := (zv L (a v)+ε)^((1 : ℝ)/d)
    have hc (v : V) : 0 < c v := Real.rpow_pos_of_pos (by linarith [hdiag (a v)]) _
    have hcp (v : V) : c v ^ Fintype.card V = zv L (a v)+ε := by
      dsimp [c]
      rw [← Real.rpow_mul_natCast (le_of_lt (by linarith [hdiag (a v)] :
        0 < zv L (a v)+ε))]
      change (zv L (a v)+ε)^((1/d)*d) = _
      rw [one_div_mul_cancel hd.ne', Real.rpow_one]
    obtain ⟨i, hi⟩ := hmax (fun v x => a v x / c v)
    rw [zic, zod, hcp] at hi
    have hle : zv L (a i) / (zv L (a i)+ε) ≤ 1 := by
      apply (div_le_one (by linarith [hdiag (a i)])).mpr
      linarith
    have hprod : 0 < ∏ v, c v := prod_pos fun v _ => hc v
    rw [abs_div, abs_of_pos hprod] at hi
    exact (div_le_one hprod).mp (hi.trans hle)
  have hc : Continuous (fun ε : ℝ =>
      ∏ v, (zv L (a v)+ε)^((1 : ℝ)/d)) := by
    apply continuous_finsetProd
    intro v _
    exact (Real.continuous_rpow_const (div_nonneg zero_le_one hd.le)).comp
      (continuous_const.add continuous_id)
  have ht := hc.continuousAt.tendsto.mono_left (show nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 by
    exact inf_le_left)
  have hevent : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |zj L a| ≤ ∏ v, (zv L (a v)+ε)^((1 : ℝ)/d) := by
    filter_upwards [self_mem_nhdsWithin] with ε hεpos
    exact hε ε hεpos
  have hh := ge_of_tendsto ht hevent
  simpa only [add_zero] using hh
lemma zfV {B M : Type*} [Fintype B] [DecidableEq B] [CommMonoid M]
    {h : ℕ} (b : B) {α β : Fin h} (hne : α ≠ β) (f : zu B h → M) :
    ∏ v, f v = (∏ v : zo b α β, f v.1) *
      ∏ v : zo b α β, f (reflect b α β v.1) := by
  classical
  rw [← Fintype.prod_equiv (zaG b hne) (fun v => f (zaG b hne v)) f
    (fun _ => rfl)]
  exact Fintype.prod_sum_type _
lemma zof {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) (α β : Fin h) (v : zo b α β) :
    zaV b α β v.1 = v.1 := if_pos v.2
lemma zog {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) {α β : Fin h} (hne : α ≠ β) (v : zo b α β) :
    zaV b α β (reflect b α β v.1) = v.1 := by
  have hn : ¬ zbo b α β (reflect b α β v.1) := by
    rw [zfc b hne]
    exact not_not.mpr v.2
  rw [zaV, if_neg hn, zcO]
lemma zid {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) (α β : Fin h) : reflect b α β = reflect b β α := by
  funext v
  simp only [reflect, Equiv.swap_comm α β]
lemma zoh {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) (α β : Fin h) (v : zo b α β) :
    zaV b β α v.1 = reflect b α β v.1 := by
  have hn : ¬ zbo b β α v.1 := not_lt_of_gt v.2
  rw [zaV, if_neg hn, zid b β α]
lemma zoi {B : Type*} [DecidableEq B] {h : ℕ}
    (b : B) (α β : Fin h) (v : zo b α β) :
    zaV b β α (reflect b α β v.1) = reflect b α β v.1 := by
  apply if_pos
  rw [zid b α β, zhz]
  exact v.2
noncomputable def zcB {B X : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (b : B) (α β : Fin h) (a : zu B h → X → ℝ)
    (x : zo b α β → X) : ℝ := ∏ v, a v.1 (x v)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
lemma zie {B X : Type*} [Fintype B] [DecidableEq B]
    {h : ℕ} (b : B) {α β : Fin h} (hne : α ≠ β)
    (a : zu B h → X → ℝ) (z : zu B h → X) :
    (∏ v, (a ∘ zaV b α β) v (z v)) =
      zcB b α β a (fun v => z v.1) *
      zcB b α β a (fun v => z (reflect b α β v.1)) := by
  classical
  rw [zfV b hne]
  simp only [Function.comp_apply, zof, zog b hne, zcB]
lemma zoj {B X : Type*} [Fintype B] [DecidableEq B]
    {h : ℕ} (b : B) {α β : Fin h} (hne : α ≠ β)
    (a : zu B h → X → ℝ) (z : zu B h → X) :
    (∏ v, (a ∘ zaV b β α) v (z v)) =
      zcB b α β (a ∘ reflect b α β) (fun v => z v.1) *
      zcB b α β (a ∘ reflect b α β) (fun v => z (reflect b α β v.1)) := by
  classical
  rw [zfV b hne]
  simp only [Function.comp_apply, zoh, zoi,
    zcB]
lemma zif {B X : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (L : ((zu B h → X) → ℝ) →ₗ[ℝ] ℝ)
    (b : B) {α β : Fin h} (hne : α ≠ β)
    (hsym : ∀ F G : (zo b α β → X) → ℝ,
      L (fun z => F (fun v => z v.1) * G (fun v => z (reflect b α β v.1))) =
      L (fun z => G (fun v => z v.1) * F (fun v => z (reflect b α β v.1))))
    (hpos : ∀ F : (zo b α β → X) → ℝ,
      0 ≤ L (fun z => F (fun v => z v.1) * F (fun v => z (reflect b α β v.1))))
    (a : zu B h → X → ℝ) :
    |zj L a|^2 ≤
      zj L (a ∘ zaV b α β) *
      zj L (a ∘ zaV b β α) ∧
      0 ≤ zj L (a ∘ zaV b α β) := by
  have hsplit : zj L a =
      L (fun z => zcB b α β a (fun v => z v.1) *
        zcB b α β (a ∘ reflect b α β) (fun v => z (reflect b α β v.1))) := by
    unfold zj
    apply congrArg L
    funext z
    exact zfV b hne (fun v => a v (z v))
  simp only [zj, zie b hne, zoj b hne]
  constructor
  · have hcs := zoc L (fun z v => z v.1)
      (fun z v => z (reflect b α β v.1)) hsym hpos
      (zcB b α β a) (zcB b α β (a ∘ reflect b α β))
    rw [← hsplit] at hcs
    exact hcs
  · exact hpos _
lemma zig {B X : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (L : ((zu B h → X) → ℝ) →ₗ[ℝ] ℝ)
    (b : B) {α β : Fin h} (hne : α ≠ β)
    (hpos : ∀ F : (zo b α β → X) → ℝ,
      0 ≤ L (fun z => F (fun v => z v.1) * F (fun v => z (reflect b α β v.1))))
    (g : X → ℝ) : 0 ≤ zv L g := by
  have hf : (fun _ : zu B h => g) ∘ zaV b α β = fun _ => g := rfl
  unfold zv zj
  rw [← hf]
  simp_rw [zie b hne]
  exact hpos _
lemma zok {B X : Type*} [Fintype B] [DecidableEq B] {h : ℕ}
    (L : ((zu B h → X) → ℝ) →ₗ[ℝ] ℝ)
    (b₀ : B) {α₀ β₀ : Fin h} (hne₀ : α₀ ≠ β₀)
    (hsym : ∀ b α β, ∀ F G : (zo b α β → X) → ℝ,
      L (fun z => F (fun v => z v.1) * G (fun v => z (reflect b α β v.1))) =
      L (fun z => G (fun v => z v.1) * F (fun v => z (reflect b α β v.1))))
    (hpos : ∀ b α β, α ≠ β → ∀ F : (zo b α β → X) → ℝ,
      0 ≤ L (fun z => F (fun v => z v.1) * F (fun v => z (reflect b α β v.1))))
    (a : zu B h → X → ℝ) :
    |zj L a| ≤
      ∏ v, (zv L (a v))^((1 : ℝ)/(Fintype.card (zu B h) : ℝ)) := by
  classical
  have hd := zig L b₀ hne₀ (hpos b₀ α₀ β₀ hne₀)
  apply zoe L hd ?_ a
  intro a
  obtain ⟨i, hi⟩ := znf
    (fun r : zu B h → zu B h => zj L (a ∘ r))
    (fun b α β hne r => (zif L b hne (hsym b α β)
      (hpos b α β hne) (a ∘ r)).1)
    (fun b α β hne r => (zif L b hne (hsym b α β)
      (hpos b α β hne) (a ∘ r)).2)
  refine ⟨i, ?_⟩
  have hh := hi id
  change |zj L a| ≤ |zv L (a i)| at hh
  rwa [abs_of_nonneg (hd (a i))] at hh
lemma zol {V X I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (a : V → I → X → ℝ) :
    zj L (fun v x => ∑ i, a v i x) =
      ∑ r : V → I, zj L (fun v => a v (r v)) := by
  classical
  unfold zj
  rw [← map_sum]
  apply congrArg L
  funext z
  simp only [Finset.sum_apply]
  exact Fintype.prod_sum fun v i => a v i (z v)
lemma zih {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (f : X → ℝ) :
    zv L (c • f) = c^(Fintype.card V) * zv L f := by
  unfold zv zj
  simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ]
  exact map_smul L (c^Fintype.card V) (fun z => ∏ _v, f (z _v))
noncomputable def zP {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (g : X → ℝ) : ℝ :=
  (zv L g)^((1 : ℝ)/(Fintype.card V : ℝ))
lemma zez {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ)
    (hdiag : ∀ g, 0 ≤ zv L g) (g : X → ℝ) :
    0 ≤ zP L g := Real.rpow_nonneg (hdiag g) _
lemma zfW {V X : Type*} [Fintype V] [Nonempty V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ)
    (hdiag : ∀ g, 0 ≤ zv L g) (g : X → ℝ) :
    (zP L g)^(Fintype.card V) = zv L g := by
  unfold zP
  rw [← Real.rpow_mul_natCast (hdiag g)]
  rw [one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.rpow_one]
lemma zom {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ)
    (hholder : ∀ a : V → X → ℝ,
      |zj L a| ≤ ∏ v, zP L (a v))
    (f g : X → ℝ) :
    zv L (f+g) ≤ (zP L f + zP L g)^(Fintype.card V) := by
  classical
  let a (v : V) (i : Bool) : X → ℝ := if i then g else f
  have he (x : X) (v : V) : ∑ i, a v i x = (f+g) x := by simp [a, add_comm]
  have heq : zv L (f+g) =
      ∑ r : V → Bool, zj L (fun v => a v (r v)) := by
    simpa only [he, zv] using zol L a
  rw [heq]
  calc
    _ ≤ ∑ r : V → Bool, ∏ v, zP L (a v (r v)) := by
      apply sum_le_sum
      intro r _
      exact (le_abs_self _).trans (hholder _)
    _ = ∏ v : V, ∑ i : Bool, zP L (a v i) := (Fintype.prod_sum (fun v i => zP L (a v i))).symm
    _ = _ := by simp [a, add_comm]
lemma zon {V X : Type*} [Fintype V] [Nonempty V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ)
    (hdiag : ∀ g, 0 ≤ zv L g)
    (hholder : ∀ a : V → X → ℝ,
      |zj L a| ≤ ∏ v, zP L (a v))
    (f g : X → ℝ) : zP L (f+g) ≤ zP L f + zP L g := by
  have h := Real.rpow_le_rpow (hdiag (f+g)) (zom L hholder f g)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg (Fintype.card V)))
  change zP L (f+g) ≤ _ at h
  have hn := add_nonneg (zez L hdiag f) (zez L hdiag g)
  rw [← Real.rpow_natCast_mul hn] at h
  rwa [mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.rpow_one] at h
noncomputable def zbM {Ω I : Type*} [DecidableEq I]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (left right : Ω → I) : Matrix I I ℝ :=
  fun x y => L (fun z => if left z = x ∧ right z = y then 1 else 0)
lemma zfn {Ω I : Type*} [Fintype I] [DecidableEq I]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (left right : Ω → I) (F G : I → ℝ) :
    L (fun z => F (left z) * G (right z)) =
      ∑ x, ∑ y, zbM L left right x y * F x * G y := by
  classical
  have he : (fun z => F (left z) * G (right z)) =
      ∑ x, ∑ y, (F x * G y) • (fun z => if left z = x ∧ right z = y then (1 : ℝ) else 0) := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_and]
    simp
  rw [he, map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_sum]
  apply sum_congr rfl
  intro y _
  rw [map_smul, smul_eq_mul]
  change (F x * G y) * zbM L left right x y = _
  ring
lemma zoo {Ω I : Type*} [Fintype I] [DecidableEq I]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (left right : Ω → I)
    (hsym : ∀ F G : I → ℝ,
      L (fun z => F (left z) * G (right z)) =
      L (fun z => G (left z) * F (right z)))
    (hpos : ∀ F : I → ℝ, 0 ≤ L (fun z => F (left z) * F (right z))) :
    (zbM L left right).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext x y
    have hs := hsym (fun z => if z=x then 1 else 0) (fun z => if z=y then 1 else 0)
    have he (x y : I) (z : Ω) :
        (if left z=x then (1 : ℝ) else 0) * (if right z=y then 1 else 0) =
          if left z=x ∧ right z=y then 1 else 0 := by split_ifs <;> simp_all
    simp_rw [he] at hs
    exact hs.symm
  · intro F
    have hh := hpos F
    rw [zfn] at hh
    simpa only [dotProduct, Matrix.mulVec, star_trivial, sum_mul, mul_sum,
      mul_left_comm, mul_comm, mul_assoc] using hh
lemma zii {J I : Type*} [Fintype J] [Fintype I]
    (K : J → Matrix I I ℝ) (hK : ∀ j, (K j).PosSemidef) :
    Matrix.PosSemidef (fun x y => ∏ j, K j x y) := by
  classical
  have hs (s : Finset J) : Matrix.PosSemidef (fun x y => ∏ j ∈ s, K j x y) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : (fun x y => ∏ j ∈ (∅ : Finset J), K j x y) =
          Matrix.vecMulVec (fun _ : I => (1 : ℝ)) (star (fun _ : I => (1 : ℝ))) := by
        ext x y
        simp [Matrix.vecMulVec]
      rw [he]
      exact Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℝ))
    | @insert j s hj ih =>
      have he : (fun x y => ∏ k ∈ insert j s, K k x y) =
          (K j).hadamard (fun x y => ∏ k ∈ s, K k x y) := by
        ext x y
        change (∏ k ∈ insert j s, K k x y) = K j x y * ∏ k ∈ s, K k x y
        exact prod_insert hj
      rw [he]
      exact (hK j).hadamard ih
  exact hs univ
lemma zop {Ω I : Type*} [Fintype I] [DecidableEq I]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (left right : Ω → I)
    (hK : (zbM L left right).PosSemidef) (F : I → ℝ) :
    0 ≤ L (fun z => F (left z) * F (right z)) := by
  rw [zfn]
  have hh := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK).2 F
  simpa only [dotProduct, Matrix.mulVec, star_trivial, sum_mul, mul_sum,
    mul_left_comm, mul_comm, mul_assoc] using hh
lemma zoq {Ω I : Type*} [Fintype I] [DecidableEq I]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (left right : Ω → I)
    (hK : (zbM L left right).PosSemidef) (F G : I → ℝ) :
    L (fun z => F (left z) * G (right z)) =
      L (fun z => G (left z) * F (right z)) := by
  rw [zfn, zfn, sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hs : zbM L left right x y = zbM L left right y x := by
    have h := congrFun (congrFun hK.isHermitian x) y
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h.symm
  rw [hs]
  ring
noncomputable def zy {Ω : Type*} [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (x : Ω) : ℝ :=
  L (fun y => if y=x then 1 else 0)
noncomputable def zm {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)]
    (L : ∀ j, ((V → X j) → ℝ) →ₗ[ℝ] ℝ) : ((V → ∀ j, X j) → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∑ z : ∀ j, V → X j, (∏ j, zy (L j) (z j)) * F (fun v j => z j v)
  map_add' F G := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c F := by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum, RingHom.id_apply]
lemma zcS {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)]
    (L : ∀ j, ((V → X j) → ℝ) →ₗ[ℝ] ℝ) (F : ∀ j, (V → X j) → ℝ) :
    zm L (fun z => ∏ j, F j (fun v => z v j)) = ∏ j, L j (F j) := by
  change (∑ z : ∀ j, V → X j, (∏ j, zy (L j) (z j)) * ∏ j, F j (z j)) = _
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j z => zy (L j) z * F j z)]
  apply prod_congr rfl
  intro j _
  exact (zdk (L j) (F j)).symm
lemma zdA {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)]
    (L : ∀ j, ((V → X j) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ j F, (∀ z, 0 ≤ F z) → 0 ≤ L j F)
    (F : (V → ∀ j, X j) → ℝ) (hF : ∀ z, 0 ≤ F z) :
    0 ≤ zm L F := by
  apply sum_nonneg
  intro z _
  apply mul_nonneg (prod_nonneg fun j _ => ?_) (hF _)
  exact hL j _ (fun _ => by split_ifs <;> norm_num)
lemma zdP {J : Type*} [Fintype J] (P : J → Prop) [DecidablePred P]
    [Decidable (∀ j, P j)] :
    (∏ j, if P j then (1 : ℝ) else 0) = if ∀ j, P j then 1 else 0 := by
  classical
  by_cases h : ∀ j, P j
  · simp [h]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ j) (if_neg hj)
lemma zos {J V W : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (L : ∀ j, ((V → X j) → ℝ) →ₗ[ℝ] ℝ) (l r : W → V)
    (x y : W → ∀ j, X j) :
    zbM (zm L) (fun z w => z (l w)) (fun z w => z (r w)) x y =
      ∏ j, zbM (L j) (fun z w => z (l w)) (fun z w => z (r w))
        (fun w => x w j) (fun w => y w j) := by
  classical
  unfold zbM
  have he (z : V → ∀ j, X j) :
      (if (fun w => z (l w))=x ∧ (fun w => z (r w))=y then (1 : ℝ) else 0) =
      ∏ j, if (fun w => z (l w) j)=(fun w => x w j) ∧
        (fun w => z (r w) j)=(fun w => y w j) then 1 else 0 := by
    rw [zdP]
    congr 1
    apply propext
    constructor
    · rintro ⟨hl, hr⟩ j
      exact ⟨funext fun w => congrFun (congrFun hl w) j,
        funext fun w => congrFun (congrFun hr w) j⟩
    · intro h
      exact ⟨funext fun w => funext fun j => congrFun (h j).1 w,
        funext fun w => funext fun j => congrFun (h j).2 w⟩
  simp_rw [he]
  exact zcS L (fun j z => if (fun w => z (l w))=(fun w => x w j) ∧
    (fun w => z (r w))=(fun w => y w j) then 1 else 0)
lemma zij {J V W : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (L : ∀ j, ((V → X j) → ℝ) →ₗ[ℝ] ℝ) (l r : W → V)
    (hsym : ∀ j, ∀ F G : (W → X j) → ℝ,
      L j (fun z => F (fun w => z (l w)) * G (fun w => z (r w))) =
      L j (fun z => G (fun w => z (l w)) * F (fun w => z (r w))))
    (hpos : ∀ j, ∀ F : (W → X j) → ℝ,
      0 ≤ L j (fun z => F (fun w => z (l w)) * F (fun w => z (r w)))) :
    (zbM (zm L) (fun z w => z (l w)) (fun z w => z (r w))).PosSemidef := by
  classical
  have he : zbM (zm L) (fun z w => z (l w)) (fun z w => z (r w)) =
      fun x y => ∏ j, zbM (L j) (fun z w => z (l w)) (fun z w => z (r w))
        (fun w => x w j) (fun w => y w j) := by
    funext x y
    exact zos L l r x y
  rw [he]
  let K (j : J) : Matrix (W → ∀ j, X j) (W → ∀ j, X j) ℝ :=
    (zbM (L j) (fun z w => z (l w)) (fun z w => z (r w))).submatrix
      (fun x w => x w j) (fun x w => x w j)
  have hK (j : J) : (K j).PosSemidef :=
    (zoo (L j) _ _ (hsym j) (hpos j)).submatrix _
  exact zii K hK
lemma zot {J B : Type*} [Fintype J] [DecidableEq J]
    [Fintype B] [DecidableEq B] {h : ℕ}
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (L : ∀ j, ((zu B h → X j) → ℝ) →ₗ[ℝ] ℝ)
    (hsym : ∀ j b α β, ∀ F G : (zo b α β → X j) → ℝ,
      L j (fun z => F (fun v => z v.1) * G (fun v => z (reflect b α β v.1))) =
      L j (fun z => G (fun v => z v.1) * F (fun v => z (reflect b α β v.1))))
    (hpos : ∀ j b α β, α ≠ β → ∀ F : (zo b α β → X j) → ℝ,
      0 ≤ L j (fun z => F (fun v => z v.1) * F (fun v => z (reflect b α β v.1))))
    (b : B) (α β : Fin h) (F G : (zo b α β → ∀ j, X j) → ℝ) :
    zm L (fun z => F (fun v => z v.1) * G (fun v => z (reflect b α β v.1))) =
      zm L (fun z => G (fun v => z v.1) * F (fun v => z (reflect b α β v.1))) := by
  classical
  by_cases hne : α = β
  · subst β
    have he (z : zu B h → ∀ j, X j) : (fun v : zo b α α =>
        z (reflect b α α v.1)) = fun v => z v.1 := by
      funext v
      exact False.elim (lt_irrefl _ v.2)
    simp_rw [he, mul_comm (F _) (G _)]
  · exact zoq (zm L) _ _
      (zij L (fun v : zo b α β => v.1)
        (fun v => reflect b α β v.1) (fun j => hsym j b α β)
        (fun j => hpos j b α β hne)) F G
lemma zik {J B : Type*} [Fintype J] [DecidableEq J]
    [Fintype B] [DecidableEq B] {h : ℕ}
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (L : ∀ j, ((zu B h → X j) → ℝ) →ₗ[ℝ] ℝ)
    (hsym : ∀ j b α β, ∀ F G : (zo b α β → X j) → ℝ,
      L j (fun z => F (fun v => z v.1) * G (fun v => z (reflect b α β v.1))) =
      L j (fun z => G (fun v => z v.1) * F (fun v => z (reflect b α β v.1))))
    (hpos : ∀ j b α β, α ≠ β → ∀ F : (zo b α β → X j) → ℝ,
      0 ≤ L j (fun z => F (fun v => z v.1) * F (fun v => z (reflect b α β v.1))))
    (b : B) {α β : Fin h} (hne : α ≠ β)
    (F : (zo b α β → ∀ j, X j) → ℝ) :
    0 ≤ zm L (fun z => F (fun v => z v.1) * F (fun v => z (reflect b α β v.1))) := by
  classical
  exact zop (zm L) _ _
    (zij L (fun v : zo b α β => v.1)
      (fun v => reflect b α β v.1) (fun j => hsym j b α β)
      (fun j => hpos j b α β hne)) F
noncomputable def zK {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀ j, Fact (p j).Prime] :
    ((za → ∀ j, ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ :=
  zm (fun j => zaj (p := p j))
lemma zdQ {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀ j, Fact (p j).Prime]
    (hp : ∀ j, zbj ≤ (p j : ℝ)) (g : (∀ j, ZMod (p j)) → ℝ) :
    0 ≤ zv (zK p) g := by
  exact zig (zK p) (⟨0, by decide⟩ : Fin zc)
    (show (⟨0, by decide⟩ : Fin zn) ≠ ⟨1, by decide⟩ by decide)
    (zik (fun j => zaj (p := p j))
      (fun _j => zfU)
      (fun j b _α _β hne => zfT (hp j) b hne)
      (⟨0, by decide⟩ : Fin zc) (by decide)) g
lemma zfo {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀ j, Fact (p j).Prime]
    (hp : ∀ j, zbj ≤ (p j : ℝ))
    (a : za → (∀ j, ZMod (p j)) → ℝ) :
    |zj (zK p) a| ≤
      ∏ v, zP (zK p) (a v) := by
  exact zok (zK p) (⟨0, by decide⟩ : Fin zc)
    (show (⟨0, by decide⟩ : Fin zn) ≠ ⟨1, by decide⟩ by decide)
    (zot (fun j => zaj (p := p j))
      (fun _j => zfU)
      (fun j b _α _β hne => zfT (hp j) b hne))
    (zik (fun j => zaj (p := p j))
      (fun _j => zfU)
      (fun j b _α _β hne => zfT (hp j) b hne)) a
lemma zou {F : Type*} [Field F] (q : F) (hq : q ≠ 0) (x : F) :
    zJ (q^2*x) = zJ x := by
  classical
  have hs : IsSquare (q^2*x) ↔ IsSquare x := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y/q, ?_⟩
      apply (mul_right_cancel₀ (pow_ne_zero 2 hq))
      calc
        x*q^2 = y*y := by rw [mul_comm]; exact hy
        _ = ((y/q)*(y/q))*q^2 := by field_simp
    · rintro ⟨y, rfl⟩
      exact ⟨q*y, by ring⟩
  unfold zJ
  rw [hs]
  have hn : q^2*x ≠ 0 ↔ x ≠ 0 := by
    rw [mul_ne_zero_iff]
    exact and_iff_right (pow_ne_zero 2 hq)
  simp only [hn]
lemma zov {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (q a : ZMod p) (hq : q ≠ 0) (Y : zag S → ZMod p) :
    zaz S (fun i => q^2 * Y i + a) = zaz S Y := by
  unfold zaz
  apply prod_congr rfl
  intro e _
  rw [show (q^2*Y e.2+a)-(q^2*Y e.1+a)=q^2*(Y e.2-Y e.1) by ring]
  exact zou q hq _
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
noncomputable def zil {F : Type*} [Field F] (q a : F) (hq : q ≠ 0) : F ≃ F where
  toFun x := q^2*x+a
  invFun y := (y-a)/q^2
  left_inv x := by field_simp; ring
  right_inv y := by field_simp; ring
lemma zfX {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc))
    (q a : ZMod p) (hq : q ≠ 0) (F : (za → ZMod p) → ℝ) :
    zM S (fun z => F (fun v => q^2*z v+a)) = zM S F := by
  classical
  let e : (zag S → ZMod p) ≃ (zag S → ZMod p) :=
    Equiv.piCongrRight fun _ => zil q a hq
  unfold zM
  let g := fun Y => 𝔼 j : za → zS S,
    zaz S Y * zbu S j * F (zbv S Y j)
  have hr : (𝔼 Y, g (e Y)) = 𝔼 Y, g Y :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  rw [← hr]
  apply expect_congr rfl
  intro Y _
  apply expect_congr rfl
  intro j _
  change _ = zaz S (fun i => q^2*Y i+a) * zbu S j *
    F (fun v => q^2 * zbv S Y j v + a)
  rw [zov S q a hq]
lemma zow {p : ℕ} [Fact p.Prime]
    (q a : ZMod p) (hq : q ≠ 0) (F : (za → ZMod p) → ℝ) :
    zaP (fun z => F (fun v => q^2*z v+a)) = zaP F := by
  unfold zaP
  simp_rw [zfX _ q a hq]
lemma zim {p : ℕ} [Fact p.Prime]
    (q a : ZMod p) (hq : q ≠ 0) (F : (za → ZMod p) → ℝ) :
    zaj (fun z => F (fun v => q^2*z v+a)) = zaj F := by
  simp only [zaj, LinearMap.smul_apply, smul_eq_mul, zdi]
  rw [zow q a hq]
lemma zfY {V G : Type*} [Nonempty G] [Fintype G] [AddGroup G]
    (L : ((V → G) → ℝ) →ₗ[ℝ] ℝ)
    (hinv : ∀ a F, L (fun z => F (fun v => z v+a))=L F)
    (v : V) (f : G → ℝ) : L (fun z => f (z v)) = L (fun _ => 1) * 𝔼 x, f x := by
  classical
  have he (z : V → G) : 𝔼 a : G, f (z v+a) = 𝔼 x, f x := by
    exact Fintype.expect_equiv (Equiv.addLeft (z v)) _ _ (fun _ => rfl)
  have hsum : (fun z : V → G => 𝔼 a : G, f (z v+a)) =
      (Fintype.card G : ℝ)⁻¹ • ∑ a : G, (fun z : V → G => f (z v+a)) := by
    ext z
    rw [Fintype.expect_eq_sum_div_card]
    simp [div_eq_mul_inv, mul_comm]
  have hlinear := congrArg L hsum
  simp only [he, map_smul, map_sum] at hlinear
  have hi (a : G) : L (fun z => f (z v+a)) = L (fun z => f (z v)) :=
    hinv a (fun z => f (z v))
  simp_rw [hi] at hlinear
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sum_const, card_univ, nsmul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ hcard] at hlinear
  rw [← hlinear]
  have hc : (fun _ : V → G => 𝔼 x : G, f x) = (𝔼 x : G, f x) • (fun _ => (1 : ℝ)) := by
    ext; simp
  rw [hc, map_smul]
  simp only [smul_eq_mul, mul_comm]
lemma zfp {p : ℕ} [Fact p.Prime]
    (hp : zG ≤ (p : ℝ)) (v : za) (f : ZMod p → ℝ) :
    zaj (fun z => f (z v)) = 𝔼 x, f x := by
  have hinv (a : ZMod p) (F : (za → ZMod p) → ℝ) :
      zaj (fun z => F (fun v => z v+a))=zaj F := by
    simpa only [one_pow, one_mul] using zim 1 a one_ne_zero F
  rw [zfY zaj hinv v f, zfl hp, one_mul]
lemma zoz {Ω : Type*} [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (e : Ω ≃ Ω)
    (hL : ∀ F, L (fun z => F (e z))=L F) (x : Ω) :
    zy L (e x)=zy L x := by
  unfold zy
  rw [← hL (fun y => if y=e x then 1 else 0)]
  simp only [Equiv.apply_eq_iff_eq]
lemma zoA {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] (L : ∀ j, ((V → X j) → ℝ) →ₗ[ℝ] ℝ)
    (e : ∀ j, X j ≃ X j)
    (hL : ∀ j F, L j (fun z => F (fun v => e j (z v)))=L j F)
    (F : (V → ∀ j, X j) → ℝ) :
    zm L (fun z => F (fun v j => e j (z v j)))=zm L F := by
  classical
  let ej (j : J) : (V → X j) ≃ (V → X j) := Equiv.piCongrRight fun _ => e j
  let E : (∀ j, V → X j) ≃ (∀ j, V → X j) := Equiv.piCongrRight ej
  have hinv (j : J) (z : V → X j) : zy (L j) (ej j z)=zy (L j) z :=
    zoz (L j) (ej j) (hL j) z
  unfold zm
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  apply Fintype.sum_equiv E _ _
  intro z
  change (∏ j, zy (L j) (z j))*F (fun v j => e j (z j v)) =
    (∏ j, zy (L j) (ej j (z j)))*F (fun v j => e j (z j v))
  simp only [hinv]
lemma zfZ {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀ j, Fact (p j).Prime]
    (q a : ∀ j, ZMod (p j)) (hq : ∀ j, q j ≠ 0)
    (F : (za → ∀ j, ZMod (p j)) → ℝ) :
    zK p (fun z => F (fun v j => q j^2*z v j+a j))=zK p F := by
  exact zoA (fun _ => zaj) (fun j => zil (q j) (a j) (hq j))
    (fun j => zim (q j) (a j) (hq j)) F
lemma zeA {X : Type*} [Fintype X] (f k : X → ℝ)
    (hk : ∀ x, 0 ≤ k x) :
    (𝔼 x, f x*k x)^2 ≤ (𝔼 x, k x)*(𝔼 x, f x^2*k x) := by
  have hh := expect_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (k x))
    (fun x => f x*Real.sqrt (k x))
  have he (x : X) : Real.sqrt (k x)*(f x*Real.sqrt (k x))=f x*k x := by
    rw [mul_left_comm, Real.mul_self_sqrt (hk x)]
  have he' (x : X) : (f x*Real.sqrt (k x))^2=f x^2*k x := by
    rw [mul_pow, Real.sq_sqrt (hk x)]
  simpa only [he, he', Real.sq_sqrt (hk _)] using hh
lemma zoD {X : Type*} [Fintype X] (f k : X → ℝ)
    (hk : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x ≤ 1) :
    (𝔼 x, f x*k x)^2 ≤ (𝔼 x, k x)*(𝔼 x, f x^2) := by
  apply (zeA f k hk).trans
  apply mul_le_mul_of_nonneg_left _ (expect_nonneg fun x _ => hk x)
  apply expect_le_expect
  intro x _
  exact mul_le_of_le_one_right (sq_nonneg _) (hk1 x)
lemma zoE (a b c F : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (hF : 0 ≤ F) (hb : b^2 ≤ a*F) :
    b^2/a ≤ (2/c)*b^2+(4/c^2)*(a-c)^2*F := by
  have hr : b^2/a ≤ F := by
    by_cases hz : a=0
    · simp [hz, hF]
    · exact (div_le_iff₀ (lt_of_le_of_ne ha (Ne.symm hz))).mpr (by nlinarith)
  by_cases hl : c/2 ≤ a
  · have hap : 0 < a := by linarith
    have hratio : b^2/a ≤ (2/c)*b^2 := by
      apply (div_le_iff₀ hap).mpr
      have hm := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2/c*b^2)
      have he : (2/c*b^2)*(c/2)=b^2 := by field_simp
      rw [he] at hm
      exact hm
    exact hratio.trans (le_add_of_nonneg_right (by positivity))
  · have hs : c^2 ≤ 4*(a-c)^2 := by nlinarith
    have hfrac : 1 ≤ (4/c^2)*(a-c)^2 := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by simpa using hs)
    exact hr.trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ 2/c) (sq_nonneg b)])
lemma zoF {Y : Type*} [Fintype Y] (a b L : Y → ℝ)
    (c δ F : ℝ) (hc : 0 < c) (hF : 0 ≤ F)
    (ha : ∀ y, 0 ≤ a y) (hL : ∀ y, L y ≤ 1)
    (hpoint : ∀ y, b y^2 ≤ a y*F)
    (hb : (𝔼 y, b y^2) ≤ δ^2*F)
    (herror : (𝔼 y, (a y-c)^2) ≤ δ^2) :
    (𝔼 y, L y*(b y^2/a y)) ≤ (2/c+4/c^2)*δ^2*F := by
  calc
    _ ≤ (𝔼 y, ((2/c)*b y^2+(4/c^2)*(a y-c)^2*F)) := by
      apply expect_le_expect
      intro y _
      exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (ha y)) (hL y)).trans
        (zoE (a y) (b y) c F (ha y) hc hF (hpoint y))
    _ = (2/c)*(𝔼 y, b y^2)+(4/c^2)*(𝔼 y, (a y-c)^2)*F := by
      rw [expect_add_distrib]
      congr 1
      · exact (mul_expect _ _ _).symm
      · rw [show (𝔼 y, 4/c^2*(a y-c)^2*F) = (𝔼 y, 4/c^2*(a y-c)^2)*F from (expect_mul _ _ _).symm, ← mul_expect]
    _ ≤ (2/c)*(δ^2*F)+(4/c^2)*δ^2*F := by gcongr
    _ = _ := by ring
noncomputable def zB {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (f : X → ℝ) : ℝ :=
  𝔼 y, (𝔼 x, f x*W x y)^2/(𝔼 x, W x y)
lemma zin {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (f : X → ℝ) (hW : ∀ x y, 0 ≤ W x y) :
    0 ≤ zB W f :=
  expect_nonneg fun y _ => div_nonneg (sq_nonneg _) (expect_nonneg fun x _ => hW x y)
lemma zoG {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (f : X → ℝ) (hW : ∀ x y, 0 ≤ W x y) :
    zB W f ≤ 𝔼 x, f x^2*(𝔼 y, W x y) := by
  calc
    _ ≤ 𝔼 y, 𝔼 x, f x^2*W x y := by
      apply expect_le_expect
      intro y _
      have ha : 0 ≤ 𝔼 x, W x y := expect_nonneg (fun x _ => hW x y)
      have hb := zeA f (fun x => W x y) (fun x => hW x y)
      by_cases hz : (𝔼 x, W x y)=0
      · simp only [hz, div_zero]
        exact expect_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hW x y)
      · exact (div_le_iff₀ (lt_of_le_of_ne ha (Ne.symm hz))).mpr (by nlinarith)
    _ = _ := by rw [expect_comm]; simp only [mul_expect]
lemma zoH {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (f : X → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (M : ℝ) (hM : ∀ x, (𝔼 y, W x y)=M) :
    zB W f ≤ M*(𝔼 x, f x^2) := by
  calc
    _ ≤ 𝔼 x, f x^2*(𝔼 y, W x y) := zoG W f hW
    _ = _ := by simp only [hM, ← expect_mul]; ring
lemma zoI (a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a=0 → b=0) (hcd : c=0 → d=0) :
    (b+d)^2/(a+c) ≤ b^2/a+d^2/c := by
  by_cases ha0 : a=0
  · simp [ha0, hab ha0]
  by_cases hc0 : c=0
  · simp [hc0, hcd hc0]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  apply (div_le_iff₀ (add_pos hap hcp)).mpr
  have he : (b^2/a+d^2/c)*(a+c)-(b+d)^2 = (b*c-d*a)^2/(a*c) := by
    field_simp
    ring
  have hnon : 0 ≤ (b*c-d*a)^2/(a*c) := by positivity
  linarith
lemma zoJ {X Y : Type*} [Fintype X] [Fintype Y]
    (W T : X → Y → ℝ) (f : X → ℝ)
    (hW : ∀ x y, 0 ≤ W x y) (hT : ∀ x y, 0 ≤ T x y) :
    zB (fun x y => W x y+T x y) f ≤
      zB W f+zB T f := by
  unfold zB
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro y _
  simp only [mul_add, expect_add_distrib]
  apply zoI
  · exact expect_nonneg fun x _ => hW x y
  · exact expect_nonneg fun x _ => hT x y
  · intro hz
    have hb := zeA f (fun x => W x y) (fun x => hW x y)
    rw [hz, zero_mul] at hb
    nlinarith [sq_nonneg (𝔼 x, f x*W x y)]
  · intro hz
    have hb := zeA f (fun x => T x y) (fun x => hT x y)
    rw [hz, zero_mul] at hb
    nlinarith [sq_nonneg (𝔼 x, f x*T x y)]
lemma zio {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (f : X → ℝ) (c : ℝ) :
    zB (fun x y => c*W x y) f = c*zB W f := by
  unfold zB
  rw [mul_expect]
  apply expect_congr rfl
  intro y _
  simp only [mul_left_comm (f _) c, ← mul_expect, mul_pow]
  by_cases hc : c=0
  · simp [hc]
  · field_simp
lemma zoK {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → Y → ℝ) (L : Y → ℝ) (f : X → ℝ)
    (c δ : ℝ) (hc : 0 < c) (hK : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x y, K x y ≤ 1) (hL : ∀ y, L y ≤ 1)
    (hb : (𝔼 y, (𝔼 x, f x*K x y)^2) ≤ δ^2*(𝔼 x, f x^2))
    (he : (𝔼 y, ((𝔼 x, K x y)-c)^2) ≤ δ^2) :
    zB (fun x y => L y*K x y) f ≤
      (2/c+4/c^2)*δ^2*(𝔼 x, f x^2) := by
  have hid : zB (fun x y => L y*K x y) f =
      𝔼 y, L y*((𝔼 x, f x*K x y)^2/(𝔼 x, K x y)) := by
    unfold zB
    apply expect_congr rfl
    intro y _
    simp only [mul_left_comm (f _) (L y), ← mul_expect, mul_pow]
    by_cases hz : L y=0
    · simp [hz]
    · field_simp
  rw [hid]
  apply zoF _ _ L c δ (𝔼 x, f x^2) hc
    (expect_nonneg fun x _ => sq_nonneg _) _ hL _ hb he
  · intro y; exact expect_nonneg fun x _ => hK x y
  · intro y; exact zoD f (fun x => K x y)
      (fun x => hK x y) (fun x => hK1 x y)
lemma zoL {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → Y → ℝ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (h : ∀ (f : X → ℝ) (g : Y → ℝ), |𝔼 x, 𝔼 y, f x*K x y*g y| ≤
      δ*Real.sqrt (𝔼 x, f x^2)*Real.sqrt (𝔼 y, g y^2)) (f : X → ℝ) :
    (𝔼 y, (𝔼 x, f x*K x y)^2) ≤ δ^2*(𝔼 x, f x^2) := by
  let g := fun y => 𝔼 x, f x*K x y
  let A := 𝔼 y, g y^2
  let F := 𝔼 x, f x^2
  have hA : 0 ≤ A := expect_nonneg fun y _ => sq_nonneg _
  have hF : 0 ≤ F := expect_nonneg fun x _ => sq_nonneg _
  have he : (𝔼 x, 𝔼 y, f x*K x y*g y)=A := by
    rw [expect_comm]
    dsimp only [A, g]
    simp only [← expect_mul, pow_two]
  have hh := h f g
  rw [he, abs_of_nonneg hA] at hh
  change A ≤ δ^2*F
  by_cases hA0 : A=0
  · rw [hA0]; positivity
  have hAp : 0 < Real.sqrt A := Real.sqrt_pos.mpr (lt_of_le_of_ne hA (Ne.symm hA0))
  have hs : Real.sqrt A ≤ δ*Real.sqrt F := by
    have hsq := Real.sq_sqrt hA
    nlinarith
  have hs' := mul_self_le_mul_self (Real.sqrt_nonneg A) hs
  rw [← sq, ← sq, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hF] at hs'
  exact hs'
lemma ziq {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (E : Finset (I × J)) (dir : I → J → Bool)
    (f : (I → ZMod p) → ℝ) :
    (𝔼 y : J → ZMod p, (𝔼 x : I → ZMod p,
      f x*(zL E dir x y-(1/2 : ℝ)^E.card))^2) ≤
      ((32*E.card : ℝ)^((1 : ℝ)/4)*(p : ℝ)^(-(1 : ℝ)/8))^2 *
      (𝔼 x, f x^2) := by
  apply zoL _ _ (by positivity)
  intro f g
  exact zhx hp E dir f g
lemma zoM {I J : Type*} {p : ℕ} [Fact p.Prime]
    (E : Finset (I × J)) (dir : I → J → Bool) (x : I → ZMod p) (y : J → ZMod p) :
    0 ≤ zL E dir x y := by
  apply prod_nonneg
  intro e _
  split <;> exact zcN _
lemma zoN {I J : Type*} {p : ℕ} [Fact p.Prime]
    (E : Finset (I × J)) (dir : I → J → Bool) (x : I → ZMod p) (y : J → ZMod p) :
    zL E dir x y ≤ 1 := by
  apply Finset.prod_le_one
  · intro e _; split <;> exact zcN _
  · intro e _; split <;> exact zep _
lemma zoO {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (E : Finset (I × J)) (dir : I → J → Bool)
    (L : (J → ZMod p) → ℝ) (hL : ∀ y, L y ≤ 1)
    (f : (I → ZMod p) → ℝ) (hf : (𝔼 x, f x)=0) :
    zB (fun x y => L y*zL E dir x y) f ≤
      (2/(1/2 : ℝ)^E.card+4/((1/2 : ℝ)^E.card)^2)*
      ((32*E.card : ℝ)^((1 : ℝ)/4)*(p : ℝ)^(-(1 : ℝ)/8))^2 *
      (𝔼 x, f x^2) := by
  apply zoK (zL E dir) L f _ _ (by positivity)
    (zoM E dir) (zoN E dir) hL
  · have he (y : J → ZMod p) :
        (𝔼 x : I → ZMod p, f x*(zL E dir x y-(1/2 : ℝ)^E.card)) =
        (𝔼 x, f x*zL E dir x y) := by
      simp only [mul_sub, expect_sub_distrib, ← expect_mul, hf, zero_mul, sub_zero]
    simpa only [he] using ziq hp E dir f
  · have he (y : J → ZMod p) :
        (𝔼 x : I → ZMod p, (1 : ℝ)*(zL E dir x y-(1/2 : ℝ)^E.card)) =
        (𝔼 x : I → ZMod p, zL E dir x y)-(1/2 : ℝ)^E.card := by
      simp only [one_mul, expect_sub_distrib, Fintype.expect_const]
    simpa only [he, one_pow, Fintype.expect_const, mul_one] using
      ziq hp E dir (fun _ => 1)
noncomputable def zH {Ω X Y : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (e : Ω ≃ X×Y) (x : X) (y : Y) : ℝ :=
  Fintype.card Ω * zy L (e.symm (x,y))
lemma zoP {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (F : Ω → ℝ) :
    L F = 𝔼 z, (Fintype.card Ω : ℝ)*zy L z*F z := by
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [mul_assoc]
  rw [← mul_sum]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact zdk L F
lemma zgb {Ω X Y : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [Fintype X] [Fintype Y] (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (e : Ω ≃ X×Y)
    (F : X → Y → ℝ) : L (fun z => F (e z).1 (e z).2) =
      𝔼 x, 𝔼 y, zH L e x y*F x y := by
  rw [zoP]
  have h := Fintype.expect_equiv e
    (fun z => (Fintype.card Ω : ℝ)*zy L z*F (e z).1 (e z).2)
    (fun xy => zH L e xy.1 xy.2*F xy.1 xy.2) (by intro z; simp [zH])
  rw [h, ← univ_product_univ, expect_product]
lemma zeB {Ω X Y : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (e : Ω ≃ X×Y)
    (hL : ∀F, (∀z, 0 ≤ F z) → 0 ≤ L F) (x : X) (y : Y) :
    0 ≤ zH L e x y := by
  apply mul_nonneg (Nat.cast_nonneg _) (hL _ _)
  intro z; split <;> norm_num
lemma zir {Ω X Y : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    [Fintype X] [Nonempty X] [Fintype Y]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (e : Ω ≃ X×Y) (m : ℝ)
    (hL : ∀f : X → ℝ, L (fun z => f (e z).1)=m*(𝔼 x, f x)) (x : X) :
    (𝔼 y, zH L e x y)=m := by
  classical
  have h := zgb L e (fun a _ => if a=x then 1 else 0)
  rw [hL (fun a => if a=x then 1 else 0)] at h
  simp only [mul_ite, mul_one, mul_zero] at h
  have he : (𝔼 a : X, if a=x then (1:ℝ) else 0)=(Fintype.card X : ℝ)⁻¹ := by
    simp
  rw [he] at h
  have he' : (𝔼 a, 𝔼 y, if a=x then zH L e a y else 0)=
      (𝔼 y, zH L e x y)/(Fintype.card X : ℝ) := by
    rw [expect_comm, Fintype.expect_eq_sum_div_card]
    simp only [Fintype.expect_eq_sum_div_card, sum_ite_eq', mem_univ, ite_true]
    rw [← sum_div]
    ring
  rw [he'] at h
  have hc : (Fintype.card X : ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp at h
  nlinarith
lemma zoQ {Ω X Y : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (e : Ω ≃ X×Y) (w : Ω → ℝ)
    (hL : ∀F, L F=𝔼 z, w z*F z) (x : X) (y : Y) :
    zH L e x y=w (e.symm (x,y)) := by
  unfold zH zy
  rw [hL, Fintype.expect_eq_sum_div_card]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
lemma zis {X X' Y Y' : Type*}
    [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    (e : X ≃ X') (d : Y ≃ Y') (W : X' → Y' → ℝ) (f : X' → ℝ) :
    zB (fun x y => W (e x) (d y)) (fun x => f (e x))=
      zB W f := by
  unfold zB
  have hb y : (𝔼 x, f (e x)*W (e x) y)=(𝔼 x, f x*W x y) :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  have ha y : (𝔼 x, W (e x) y)=(𝔼 x, W x y) :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  simp only [hb, ha]
  exact Fintype.expect_equiv d _ _ (fun _ => rfl)
noncomputable def zco {V : Type*} [DecidableEq V] (v : V) :
    Unit ⊕ {w : V // w≠v} ≃ V where
  toFun := Sum.elim (fun _ => v) Subtype.val
  invFun w := if h : w=v then Sum.inl () else Sum.inr ⟨w,h⟩
  left_inv i := by cases i with
    | inl i => cases i; simp
    | inr i => simp [i.property]
  right_inv w := by by_cases h : w=v <;> simp [h]
noncomputable def zdl {I J : Type*} [Fintype I] [Fintype J]
    (E : Finset ((I⊕J)×(I⊕J))) : Finset (I×J) :=
  univ.filter fun e => (Sum.inl e.1,Sum.inr e.2)∈E ∨ (Sum.inr e.2,Sum.inl e.1)∈E
noncomputable def zdB {I J : Type*} (E : Finset ((I⊕J)×(I⊕J)))
    (i : I) (j : J) : Bool := decide ((Sum.inl i,Sum.inr j)∈E)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
lemma zoR {I J : Type*} [Fintype I] [Fintype J]
    {p : ℕ} [Fact p.Prime] (E : Finset ((I⊕J)×(I⊕J)))
    (hnoopp : ∀e∈E, (e.2,e.1)∉E) (x : I → ZMod p) (y : J → ZMod p) :
    zL (zdl E) (zdB E) x y =
      (∏i, ∏j, if (Sum.inl i,Sum.inr j)∈E then zJ (y j-x i) else 1)*
      (∏j, ∏i, if (Sum.inr j,Sum.inl i)∈E then zJ (x i-y j) else 1) := by
  classical
  rw [zL, ← Fintype.prod_ite_mem, ← univ_product_univ, prod_product]
  rw [prod_comm (f := fun j i => if (Sum.inr j,Sum.inl i)∈E then zJ (x i-y j) else 1)]
  rw [← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [← prod_mul_distrib]
  apply prod_congr rfl; intro j _
  by_cases h : (Sum.inl i,Sum.inr j)∈E
  · have h' := hnoopp _ h
    simp [zdl, zdB, h, h']
  · by_cases h' : (Sum.inr j,Sum.inl i)∈E <;> simp [zdl, zdB, h, h']
lemma zoS {J : Type*} [Fintype J]
    {p : ℕ} [Fact p.Prime] (E : Finset ((Unit⊕J)×(Unit⊕J)))
    (hnoopp : ∀e∈E, (e.2,e.1)∉E) (hloop : (Sum.inl (),Sum.inl ())∉E)
    (x : Unit → ZMod p) (y : J → ZMod p) :
    zaq E (Sum.elim x y)=
      (∏i, ∏j, if (Sum.inr i,Sum.inr j)∈E then zJ (y j-y i) else 1)*
        zL (zdl E) (zdB E) x y := by
  classical
  rw [zfh, Fintype.prod_sum_type]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib]
  rw [zoR E hnoopp]
  simp only [Fintype.prod_unique, show (default : Unit)=() from rfl, if_neg hloop, one_mul]
  ring
noncomputable def zgc : zS ∅ :=
  ⟨0, by simp only [card_empty, pow_zero]; decide⟩
instance zAH : Subsingleton (zS ∅) where
  allEq i j := by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp only [card_empty, pow_zero] at hi hj
    omega
noncomputable def zcC : za ≃ zag ∅ where
  toFun v := (zax ∅ v, zgc)
  invFun u b := u.1 ⟨b, by simp⟩
  left_inv v := rfl
  right_inv u := by
    apply Prod.ext
    · rfl
    · exact Subsingleton.elim _ _
noncomputable def zbN : Finset (za×za) :=
  zbi zcC (zay ∅)
lemma zit {I K : Type*} [Fintype I] (e : I ≃ K)
    (E : Finset (K×K)) (hE : ∀u∈E, (u.2,u.1)∉E) :
    ∀u∈zbi e E, (u.2,u.1)∉zbi e E := by
  intro u hu hn
  have h1 : (e u.1,e u.2)∈E := (mem_filter.mp hu).2
  have h2 : (e u.2,e u.1)∈E := (mem_filter.mp hn).2
  exact hE (e u.1,e u.2) h1 h2
lemma zoT {I K : Type*} [Fintype I] (e : I ≃ K)
    (E : Finset (K×K)) (hE : ∀u∈E, u.1≠u.2) (v : I) :
    (v,v)∉zbi e E := by
  intro hv
  exact hE (e v,e v) (mem_filter.mp hv).2 rfl
lemma zoU : ∀e∈zbN, (e.2,e.1)∉zbN :=
  zit zcC (zay ∅) (zfS ∅)
lemma zoV (v : za) : (v,v)∉zbN :=
  zoT zcC (zay ∅) (zhG ∅) v
lemma zoW {p : ℕ} [Fact p.Prime]
    (F : (za → ZMod p) → ℝ) :
    zM ∅ F=𝔼 z, zaq zbN z*F z := by
  classical
  have ho (Y : zag ∅ → ZMod p) (j : za → zS ∅) :
      zbv ∅ Y j=Y ∘ zcC := by
    funext v
    change Y (zax ∅ v, j v)=Y (zax ∅ v,zgc)
    rw [Subsingleton.elim (j v) zgc]
  simp only [zM, zhL, mul_one, ho, Fintype.expect_const]
  rw [zdv zcC.symm]
  apply expect_congr rfl; intro z _
  have he : (z ∘ zcC.symm) ∘ zcC=z := by ext v; simp
  rw [he]
  change zaq (zay ∅) (z ∘ zcC.symm)*F z=_
  rw [← zfi zcC (zay ∅) (z ∘ zcC.symm)]
  rw [he]
  rfl
noncomputable def zdm {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V×V)) (v : V) : ℝ :=
  let m := (zdl (zbi (zco v) E)).card
  (2/(1/2 : ℝ)^m+4/((1/2 : ℝ)^m)^2)*((32*m : ℝ)^((1:ℝ)/4))^2
lemma zfq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V×V)) (v : V) : 0 ≤ zdm E v := by
  unfold zdm; positivity
lemma zoX {I K : Type*} [Fintype I] (e : I ≃ K)
    (E : Finset (K×K)) (u : I×I) : u∈zbi e E ↔ (e u.1,e u.2)∈E := by
  simp only [zbi, mem_filter, mem_univ, true_and]
noncomputable def zeC {J : Type*} [Fintype J] {p : ℕ} [Fact p.Prime]
    (E : Finset ((Unit⊕J)×(Unit⊕J))) (y : J → ZMod p) : ℝ :=
  ∏i, ∏j, if (Sum.inr i,Sum.inr j)∈E then zJ (y j-y i) else 1
lemma zoY {J : Type*} [Fintype J] {p : ℕ} [Fact p.Prime]
    (E : Finset ((Unit⊕J)×(Unit⊕J))) (y : J → ZMod p) : zeC E y≤1 := by
  unfold zeC
  apply Finset.prod_le_one
  · intro i _; apply prod_nonneg; intro j _; split <;> first | exact zcN _ | norm_num
  · intro i _; apply Finset.prod_le_one
    · intro j _; split <;> first | exact zcN _ | norm_num
    · intro j _; split <;> first | exact zep _ | norm_num
lemma zoZ {V X : Type*} [DecidableEq V] (v : V)
    (x : Unit → X) (y : {w : V // w≠v} → X) :
    ((Equiv.funSplitAt v X).symm (x (),y)) ∘ zco v=Sum.elim x y := by
  funext i
  cases i with
  | inl i => cases i; simp [Equiv.funSplitAt, Equiv.piSplitAt, zco]
  | inr i => simp [Equiv.funSplitAt, Equiv.piSplitAt, zco, i.property]
lemma zpa {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} [Fact p.Prime] (E : Finset (V×V)) (hE : ∀u∈E, (u.2,u.1)∉E)
    (hl : ∀v, (v,v)∉E) (v : V) (x : Unit → ZMod p) (y : {w : V // w≠v} → ZMod p) :
    zaq E ((Equiv.funSplitAt v (ZMod p)).symm (x (),y))=
      zeC (zbi (zco v) E) y*
        zL (zdl (zbi (zco v) E))
          (zdB (zbi (zco v) E)) x y := by
  rw [← zfi (zco v) E ((Equiv.funSplitAt v (ZMod p)).symm (x (),y)),
    zoZ]
  apply zoS
  · exact zit (zco v) E hE
  · intro h
    exact hl v ((zoX (zco v) E _).mp h)
lemma zpb {J : Type*} [Fintype J] [DecidableEq J]
    {p : ℕ} [Fact p.Prime] (hp : p≠2)
    (E : Finset (Unit × J)) (dir : Unit → J → Bool)
    (L : (J → ZMod p) → ℝ) (hL : ∀y, L y≤1)
    (f : ZMod p → ℝ) (hf : (𝔼 x, f x)=0) :
    zB (fun x y => L y*zL E dir (fun _ => x) y) f ≤
      ((2/(1/2 : ℝ)^E.card+4/((1/2 : ℝ)^E.card)^2)*
      ((32*E.card : ℝ)^((1:ℝ)/4))^2)*(p : ℝ)^(-(1:ℝ)/4)*(𝔼 x, f x^2) := by
  have hex (g : ZMod p → ℝ) : (𝔼 x : Unit → ZMod p, g (x ()))=𝔼 x, g x :=
    Fintype.expect_equiv (Equiv.funUnique Unit (ZMod p)) _ _ (fun _ => rfl)
  have hfun (x : Unit → ZMod p) : (fun _ : Unit => x ())=x := by ext i; cases i; rfl
  have hh := zoO hp E dir L hL (fun x => f (x ())) (by rw [hex, hf])
  have hpow : ((p : ℝ)^(-(1:ℝ)/8))^2=(p : ℝ)^(-(1:ℝ)/4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1; norm_num
  have hid := zis (Equiv.funUnique Unit (ZMod p))
    (Equiv.refl (J → ZMod p)) (fun x y => L y*zL E dir (fun _ => x) y) f
  simp only [Equiv.funUnique_apply, Equiv.refl_apply, hfun] at hid
  rw [← hid]
  have hx : (𝔼 x : Unit → ZMod p, f (x ())^2)=𝔼 x, f x^2 := hex (fun x => f x^2)
  simpa only [hx, mul_pow, hpow, mul_assoc] using hh
lemma zpc {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} [Fact p.Prime] (hp : p≠2)
    (E : Finset (V×V)) (hE : ∀u∈E, (u.2,u.1)∉E)
    (hl : ∀v, (v,v)∉E) (v : V) (f : ZMod p → ℝ) (hf : (𝔼 x, f x)=0) :
    zB (fun x y => zaq E ((Equiv.funSplitAt v (ZMod p)).symm (x,y))) f ≤
      zdm E v*(p : ℝ)^(-(1:ℝ)/4)*(𝔼 x, f x^2) := by
  classical
  let E' := zbi (zco v) E
  have hd (x : ZMod p) (y : {w : V // w≠v} → ZMod p) :
      zaq E ((Equiv.funSplitAt v (ZMod p)).symm (x,y))=
        zeC E' y*zL (zdl E') (zdB E') (fun _ => x) y :=
    zpa E hE hl v (fun _ => x) y
  simp only [hd]
  exact zpb hp (zdl E') (zdB E')
    (zeC E') (zoY E') f hf
lemma zpd {p : ℕ} [Fact p.Prime] (hp : p≠2)
    (v : za) (f : ZMod p → ℝ) (hf : (𝔼 x, f x)=0) :
    zB (zH (zbC ∅) (Equiv.funSplitAt v (ZMod p))) f ≤
      zdm zbN v*(p : ℝ)^(-(1:ℝ)/4)*(𝔼 x, f x^2) := by
  have he x y : zH (zbC (p := p) ∅) (Equiv.funSplitAt v (ZMod p)) x y=
      zaq zbN ((Equiv.funSplitAt v (ZMod p)).symm (x,y)) :=
    zoQ (zbC ∅) _ (zaq zbN)
      (zoW) x y
  rw [show zH (zbC (p := p) ∅) (Equiv.funSplitAt v (ZMod p))=
      (fun x y => zaq zbN ((Equiv.funSplitAt v (ZMod p)).symm (x,y)))
    from funext fun x => funext fun y => he x y]
  exact zpc hp zbN zoU
    zoV v f hf
lemma ziu {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (v : za) (f : ZMod p → ℝ) :
    zM S (fun z => f (z v))=zM (p := p) S (fun _ => 1)*(𝔼 x, f x) := by
  apply zfY (zbC S) _ v f
  intro a F
  change zM S (fun z => F (fun v => z v+a))=zM S F
  simpa only [one_pow, one_mul] using zfX S 1 a one_ne_zero F
lemma zpe {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (v : za) (f : ZMod p → ℝ) :
    zB (zH (zbC S) (Equiv.funSplitAt v (ZMod p))) f ≤
      zM (p := p) S (fun _ => 1)*(𝔼 x, f x^2) := by
  apply zoH _ f
    (zeB (zbC S) _ (zdw S))
  intro x
  apply zir
  intro g
  exact ziu S v g
lemma ziv {Ω X Y : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (e : Ω ≃ X×Y) (c : ℝ) :
    zH (c • L) e=fun x y => c*zH L e x y := by
  funext x y
  simp only [zH, zy, LinearMap.smul_apply, smul_eq_mul]
  ring
lemma zpf {Ω X Y I : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : I → (Ω → ℝ) →ₗ[ℝ] ℝ) (e : Ω ≃ X×Y) (s : Finset I) :
    zH (∑i∈s, L i) e=fun x y => ∑i∈s, zH (L i) e x y := by
  funext x y
  simp only [zH, zy, LinearMap.sum_apply, mul_sum]
lemma zpg {X Y I : Type*} [Fintype X] [Fintype Y]
    (s : Finset I) (W : I → X → Y → ℝ) (f : X → ℝ)
    (hW : ∀i∈s, ∀x y, 0≤W i x y) :
    zB (fun x y => ∑i∈s, W i x y) f ≤
      ∑i∈s, zB (W i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zB]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (zoJ _ _ f (hW i (mem_insert_self _ _))
      (fun x y => sum_nonneg fun j hj => hW j (mem_insert_of_mem hj) x y)).trans
      (add_le_add_right (ih fun j hj => hW j (mem_insert_of_mem hj)) _)
noncomputable def zaX {p : ℕ} [Fact p.Prime]
    (D : Finset (Finset (Fin zc))) : ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ :=
  ∑S∈D, zaW p S • zbC S
lemma zdC {p : ℕ} [Fact p.Prime]
    (D : Finset (Finset (Fin zc))) (F : (za → ZMod p) → ℝ) :
    zaX D F=∑S∈D, zaW p S*zM S F := by
  simp only [zaX, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl
lemma zgd {p : ℕ} [Fact p.Prime]
    (D : Finset (Finset (Fin zc))) (F : (za → ZMod p) → ℝ)
    (hF : ∀z, 0≤F z) : 0≤zaX D F := by
  rw [zdC]
  exact sum_nonneg fun S _ => mul_nonneg (zdh p S)
    (zdw S F hF)
lemma zdR {p : ℕ} [Fact p.Prime]
    (hp : zG≤(p : ℝ)) (D : Finset (Finset (Fin zc))) (hD : ∅∈D) :
    zdj≤zaX (p := p) D (fun _ => 1) := by
  refine (zib hp).trans ?_
  rw [zdC]
  have h := single_le_sum (s := D) (fun S _ => mul_nonneg (zdh p S)
    (zdw (p := p) S (fun _ => 1) (fun _ => by norm_num))) hD
  simpa [zaW] using h
lemma zph {p : ℕ} [Fact p.Prime]
    (D : Finset (Finset (Fin zc))) (v : za) (f : ZMod p → ℝ) :
    zaX D (fun z => f (z v))=zaX (p := p) D (fun _ => 1)*(𝔼 x, f x) := by
  simp only [zdC, ziu, sum_mul, mul_assoc]
noncomputable def zcf {p : ℕ} [Fact p.Prime]
    (D : Finset (Finset (Fin zc))) : ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ :=
  (zaX (p := p) D (fun _ => 1))⁻¹ • zaX D
lemma zpk {p : ℕ} [Fact p.Prime]
    (hp : zG≤(p : ℝ)) (D : Finset (Finset (Fin zc))) (hD : ∅∈D)
    (v : za) (f : ZMod p → ℝ) :
    zcf D (fun z => f (z v))=𝔼 x, f x := by
  have hm := lt_of_lt_of_le zcn (zdR hp D hD)
  simp only [zcf, LinearMap.smul_apply, smul_eq_mul, zph,
    ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
lemma zpl {p : ℕ} [Fact p.Prime]
    (S : Finset (Fin zc)) (hS : S≠∅) :
    zaW p S≤(p : ℝ)^(-(1:ℝ)/16) := by
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hc : (1 : ℝ)≤S.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS).card_ne_zero
  linarith
lemma zpm {I : Type*} [Fintype I] (f : I → ℝ)
    (hf : ∀i, 0≤f i) (i : I) : f i≤∑j, f j :=
  single_le_sum (fun j _ => hf j) (mem_univ i)
noncomputable def zdS : ℝ :=
  (∑v : za, zdm zbN v)+
    ((univ : Finset (Finset (Fin zc))).card : ℝ)*zaN
lemma ziw : 0≤zdS := by
  apply add_nonneg (sum_nonneg fun v _ => zfq _ _)
  exact mul_nonneg (Nat.cast_nonneg _) zdL.le
lemma zpn (p : ℕ) : zaW p ∅ = 1 := by
  simp only [zaW, card_empty, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero]
lemma zpo {p : ℕ} [Fact p.Prime] (hp : p≠2)
    (v : za) (f : ZMod p → ℝ) (hf : (𝔼 x, f x)=0) :
    zaW p ∅*zB (zH (zbC (p := p) ∅)
      (Equiv.funSplitAt v (ZMod p))) f ≤
      ((∑v : za, zdm zbN v)+zaN)*
        (p : ℝ)^(-(1:ℝ)/16)*(𝔼 x, f x^2) := by
  have hf2 : 0≤𝔼 x, f x^2 := expect_nonneg fun x _ => sq_nonneg _
  rw [zpn, one_mul]
  refine (zpd hp v f hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ hf2
  apply mul_le_mul _ _ (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (add_nonneg (sum_nonneg fun v _ => zfq _ _) zdL.le)
  · exact (zpm (zdm zbN)
      (zfq zbN) v).trans
      (le_add_of_nonneg_right zdL.le)
  · exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by norm_num)
lemma zpp {p : ℕ} [Fact p.Prime] (S : Finset (Fin zc)) (hs : S≠∅)
    (hS : S.card≤zx+1) (v : za) (f : ZMod p → ℝ) :
    zaW p S*zB (zH (zbC (p := p) S)
      (Equiv.funSplitAt v (ZMod p))) f ≤ zaN*(p : ℝ)^(-(1:ℝ)/16)*(𝔼 x, f x^2) := by
  have hf2 : 0≤𝔼 x, f x^2 := expect_nonneg fun x _ => sq_nonneg _
  have hR : 0≤(p : ℝ)^(-(1:ℝ)/16) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine (mul_le_mul_of_nonneg_left (zpe S v f)
    (zdh p S)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hf2
  rw [mul_comm zaN]
  exact mul_le_mul (zpl S hs) (zhJ S hS)
    (zdw S _ (fun _ => by norm_num)) hR
lemma zpq {p : ℕ} [Fact p.Prime] (hp : p≠2)
    (D : Finset (Finset (Fin zc))) (hD : ∀S∈D, S.card≤zx+1)
    (v : za) (f : ZMod p → ℝ) (hf : (𝔼 x, f x)=0) :
    zB (zH (zaX D) (Equiv.funSplitAt v (ZMod p))) f ≤
      zdS*(p : ℝ)^(-(1:ℝ)/16)*(𝔼 x, f x^2) := by
  let R := (p : ℝ)^(-(1:ℝ)/16)
  let A := ∑v : za, zdm zbN v
  let W := fun S => zH (zbC (p := p) S) (Equiv.funSplitAt v (ZMod p))
  have hR : 0≤R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA : 0≤A := sum_nonneg fun v _ => zfq _ _
  have hf2 : 0≤𝔼 x, f x^2 := expect_nonneg fun x _ => sq_nonneg _
  have hterm (S) (hS : S∈D) : zaW p S*zB (W S) f≤
      ((if S=∅ then A else 0)+zaN)*R*(𝔼 x, f x^2) := by
    by_cases hs : S=∅
    · subst S
      rw [if_pos rfl]
      exact zpo hp v f hf
    · rw [if_neg hs, zero_add]
      exact zpp S hs (hD S hS) v f
  have hsum : (∑S∈D, ((if S=∅ then A else 0)+zaN))≤zdS := by
    rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
    apply add_le_add
    · by_cases hd : (∅ : Finset (Fin zc))∈D
      · rw [if_pos hd]
      · rw [if_neg hd]; exact hA
    · apply mul_le_mul_of_nonneg_right _ zdL.le
      exact_mod_cast card_le_card (subset_univ D)
  unfold zaX
  rw [zpf]
  simp only [ziv]
  refine (zpg D (fun S x y => zaW p S*W S x y) f
    (fun S _ x y => mul_nonneg (zdh p S)
      (zeB _ _ (zdw S) x y))).trans ?_
  simp only [zio]
  calc
    _ ≤ ∑S∈D, ((if S=∅ then A else 0)+zaN)*R*(𝔼 x, f x^2) := sum_le_sum hterm
    _ = (∑S∈D, ((if S=∅ then A else 0)+zaN))*R*(𝔼 x, f x^2) := by rw [sum_mul, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hR) hf2
noncomputable def zge : ℝ := zdS/zdj
noncomputable def zaQ : ℝ :=
  max zG (max 3 (zge^32))
lemma zpr {C p : ℝ} (hC : 0≤C) (hp : 0<p) (h : C^32≤p) :
    C*p^(-(1:ℝ)/16)≤p^(-(1:ℝ)/32) := by
  have hh := Real.rpow_le_rpow (pow_nonneg hC 32) h (by norm_num : 0≤(1:ℝ)/32)
  have he : (C^32)^((1:ℝ)/32)=C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
    norm_num
  rw [he] at hh
  have hmul := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp.le (-(1:ℝ)/16))
  rw [← Real.rpow_add hp] at hmul
  norm_num only [show (1:ℝ)/32 + -(1:ℝ)/16=-(1:ℝ)/32 by norm_num] at hmul
  simpa only [neg_div] using hmul
lemma zix {p : ℕ} [Fact p.Prime]
    (hp : zaQ≤(p : ℝ))
    (D : Finset (Finset (Fin zc))) (hD0 : ∅∈D)
    (hD : ∀S∈D, S.card≤zx+1) (v : za) (f : ZMod p → ℝ) (hf : (𝔼 x, f x)=0) :
    zB (zH (zcf D) (Equiv.funSplitAt v (ZMod p))) f ≤
      (p : ℝ)^(-(1:ℝ)/32)*(𝔼 x, f x^2) := by
  have hm := lt_of_lt_of_le zcn
    (zdR ((le_max_left _ _).trans hp) D hD0)
  have hp3 : (3 : ℝ)≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp2 : p≠2 := by intro h; subst p; norm_num at hp3
  have hf2 : 0≤𝔼 x, f x^2 := expect_nonneg fun x _ => sq_nonneg _
  rw [zcf, ziv, zio]
  calc
    _ ≤ (zaX D (fun _ => 1))⁻¹*
        (zdS*(p : ℝ)^(-(1:ℝ)/16)*(𝔼 x, f x^2)) :=
      mul_le_mul_of_nonneg_left (zpq hp2 D hD v f hf) (inv_nonneg.mpr hm.le)
    _ ≤ zdj⁻¹*
        (zdS*(p : ℝ)^(-(1:ℝ)/16)*(𝔼 x, f x^2)) := by
      apply mul_le_mul_of_nonneg_right
      · exact inv_anti₀ zcn (zdR ((le_max_left _ _).trans hp) D hD0)
      · exact mul_nonneg (mul_nonneg ziw
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hf2
    _ = (zge*(p : ℝ)^(-(1:ℝ)/16))*(𝔼 x, f x^2) := by unfold zge; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (zpr
      (div_nonneg ziw zcn.le)
      (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hp))) hf2
lemma zgf {Ω I : Type*} [Fintype I]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (F : I → Ω → ℝ) :
    L (fun z => 𝔼 i, F i z)=𝔼 i, L (F i) := by
  rw [show (fun z => 𝔼 i, F i z)=(𝔼 i, F i) from (funext fun z =>
    (expect_apply univ F z).symm)]
  exact map_expect (L.restrictScalars ℚ≥0) F univ
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
lemma zpx {B M : Type*} [Fintype B] [DecidableEq B] [AddCommMonoid M]
    (n : ℕ) (f : Finset B → M) :
    (∑S∈(univ : Finset (Finset B)).filter (fun S => S.card≤n), f S)=
      ∑S∈(univ : Finset B).powerset, if S.card≤n then f S else 0 := by
  rw [sum_filter, powerset_univ]
lemma zpy {B M : Type*} [Fintype B] [DecidableEq B] [AddCommMonoid M]
    (n : ℕ) (f : Finset B → M) :
    (∑S∈(univ : Finset (Finset B)).filter (fun S => S.card≤n+1), f S)=
      (∑S∈(univ : Finset (Finset B)).filter (fun S => S.card≤n), f S)+
      (∑S∈(univ : Finset (Finset B)).filter (fun S => S.card=n+1), f S) := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases h : S.card≤n
  · simp only [if_pos h, if_pos (h.trans (Nat.le_succ _)), if_neg (by omega : S.card≠n+1), add_zero]
  · by_cases he : S.card=n+1
    · simp only [if_pos he, if_pos he.le, if_neg h, zero_add]
    · simp only [if_neg h, if_neg he, if_neg (by omega : ¬S.card≤n+1), add_zero]
noncomputable def zbV (n : ℕ) : Finset (Finset (Fin zc)) :=
  univ.filter (fun S => S.card≤n)
lemma zfr {n : ℕ} {S : Finset (Fin zc)} : S∈zbV n ↔ S.card≤n := by
  simp only [zbV, mem_filter, mem_univ, true_and]
lemma zdT (n : ℕ) : ∅∈zbV n :=
  zfr.mpr (by simp only [card_empty, Nat.zero_le])
lemma ziy {p : ℕ} [Fact p.Prime] :
    zaX (p := p) (zbV (zx+1))=zex := by
  apply LinearMap.ext
  intro F
  rw [zdC, zdi]
  exact zpx (zx+1) (fun S => zaW p S*zM S F)
lemma zpz {p : ℕ} [Fact p.Prime] :
    zcf (p := p) (zbV (zx+1))=zaj := by
  rw [zcf, ziy]
  simp only [zaj, zdi]
noncomputable def zac {p : ℕ} [Fact p.Prime] :
    ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ := zcf (zbV zx)
noncomputable def zcE : Finset (Finset (Fin zc)) :=
  univ.filter (fun S => S.card=zx+1)
lemma ziz {p : ℕ} [Fact p.Prime] :
    zex (p := p)=zaX (zbV zx)+zaX zcE := by
  rw [← ziy]
  apply LinearMap.ext
  intro F
  simp only [LinearMap.add_apply, zdC]
  exact zpy zx (fun S => zaW p S*zM S F)
noncomputable def zcp {p : ℕ} [Fact p.Prime] :
    ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ :=
  (zaP (p := p) (fun _ => 1))⁻¹ • zaX zcE
noncomputable def zbb (p : ℕ) [Fact p.Prime] : ℝ := zcp (p := p) (fun _ => 1)
lemma ziA {p : ℕ} [Fact p.Prime]
    (F : (za → ZMod p) → ℝ) (hF : ∀z, 0≤F z) :
    0≤zcp F :=
  mul_nonneg (inv_nonneg.mpr (zfj _ (fun _ => by norm_num)))
    (zgd _ F hF)
lemma zgg (p : ℕ) [Fact p.Prime] : 0≤zbb p :=
  ziA _ (fun _ => by norm_num)
lemma ziB {p : ℕ} [Fact p.Prime]
    (hp : zG≤(p : ℝ)) :
    zaj (p := p)=(1-zbb p) • zac+zcp := by
  have hm := lt_of_lt_of_le zcn (zfk hp)
  have hg := lt_of_lt_of_le zcn
    (zdR hp (zbV zx) (zdT _))
  have hs : zaP (p := p) (fun _ => 1)=
      zaX (p := p) (zbV zx) (fun _ => 1)+zaX (p := p) zcE (fun _ => 1) := by
    rw [← zdi, ziz, LinearMap.add_apply]
  have hc : 1-zbb p=(zaP (p := p) (fun _ => 1))⁻¹*
      zaX (p := p) (zbV zx) (fun _ => 1) := by
    unfold zbb zcp
    simp only [LinearMap.smul_apply, smul_eq_mul]
    calc
      _ = (zaP (p := p) (fun _ => 1))⁻¹*zaP (p := p) (fun _ => 1)-
          (zaP (p := p) (fun _ => 1))⁻¹*zaX (p := p) zcE (fun _ => 1) := by
        rw [inv_mul_cancel₀ hm.ne']
      _ = _ := by rw [hs]; ring
  rw [zaj, ziz, smul_add, hc]
  simp only [zac, zcf, smul_smul, mul_assoc, mul_inv_cancel₀ hg.ne', mul_one,
    zcp]
lemma zgh {p : ℕ} [Fact p.Prime]
    (hp : zG≤(p : ℝ)) (v : za) (f : ZMod p → ℝ) :
    zac (fun z => f (z v))=𝔼 x, f x :=
  zpk hp _ (zdT _) v f
lemma ziC {p : ℕ} [Fact p.Prime]
    (hp : zaQ≤(p : ℝ)) (v : za) (f : ZMod p → ℝ) (hf : (𝔼 x, f x)=0) :
    zB (zH zaj (Equiv.funSplitAt v (ZMod p))) f ≤
      (p : ℝ)^(-(1:ℝ)/32)*(𝔼 x, f x^2) := by
  rw [← zpz]
  exact zix hp _ (zdT _)
    (fun S hS => zfr.mp hS) v f hf
end SquareDifference
namespace SquareDifference
open Finset
noncomputable def zar {X : Type*} [Fintype X]
    (K : Matrix X X ℝ) (f g : X → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, f x*K x y*g y
noncomputable def zbD {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) : Matrix X X ℝ :=
  fun x x' => 𝔼 y, W x y*W x' y/(𝔼 z, W z y)
lemma zeE {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (f : X → ℝ) :
    zar (zbD W) f f = zB W f := by
  unfold zar zbD zB
  simp only [mul_expect, expect_mul]
  have hc : (𝔼 x, 𝔼 x', 𝔼 y, f x*(W x y*W x' y/(𝔼 z, W z y))*f x') =
      (𝔼 x, 𝔼 y, 𝔼 x', f x*(W x y*W x' y/(𝔼 z, W z y))*f x') := by
    apply expect_congr rfl
    intro x _
    rw [expect_comm]
  rw [hc, expect_comm]
  apply expect_congr rfl
  intro y _
  calc
    _ = (𝔼 x, f x*W x y)*(𝔼 x', f x'*W x' y)/(𝔼 z, W z y) := by
      simp only [mul_expect, expect_mul, expect_div]
      apply expect_congr rfl
      intro x _
      apply expect_congr rfl
      intro x' _
      ring
    _ = _ := by ring
lemma zfs {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (x x' : X) : zbD W x x'=zbD W x' x := by
  unfold zbD
  simp only [mul_comm (W x _) (W x' _)]
lemma zpF {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hrow : ∀ x, (𝔼 y, W x y)=1) (x : X) :
    (𝔼 x', zbD W x x')=1 := by
  unfold zbD
  rw [expect_comm]
  have he (y : Y) : (𝔼 x', W x y*W x' y/(𝔼 z, W z y))=W x y := by
    by_cases ha : (𝔼 z, W z y)=0
    · have hz := (Finset.expect_eq_zero_iff_of_nonneg (fun z _ => hW z y)).mp ha x (mem_univ _)
      simp [hz]
    · simp only [← expect_div, ← mul_expect]
      field_simp
  simp only [he, hrow]
lemma zgj {X : Type*} [Fintype X] [Nonempty X]
    (K : Matrix X X ℝ) (hs : ∀ x y, K x y=K y x) :
    Matrix.PosSemidef K ↔ ∀ f, 0 ≤ zar K f f := by
  have hn : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have he (f : X → ℝ) : zar K f f =
      (dotProduct (star f) (Matrix.mulVec K f))/(Fintype.card X : ℝ)^2 := by
    unfold zar
    simp only [expect_eq_sum_div_card, card_univ, dotProduct, Matrix.mulVec,
      Pi.star_apply, star_trivial, mul_sum, mul_assoc]
    rw [← sum_div]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h f
    rw [he]
    exact div_nonneg (h.2 f) (sq_nonneg _)
  · intro h
    constructor
    · ext x y
      exact hs y x
    · intro f
      have hp := h f
      rw [he] at hp
      have hh := mul_nonneg hp (le_of_lt (sq_pos_of_pos hn))
      simpa only [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hn))] using hh
lemma zpG {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) :
    Matrix.PosSemidef (zbD W) := by
  apply (zgj _ (zfs W)).mpr
  intro f
  rw [zeE]
  exact zin W f hW
lemma zpH {X : Type*} [Fintype X] (K : Matrix X X ℝ)
    (hs : ∀ x y, K x y=K y x) (f g : X → ℝ) :
    zar K f g=zar K g f := by
  unfold zar
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  rw [hs y x]
  ring
lemma ziD {X : Type*} [Fintype X]
    (K : Matrix X X ℝ) (hrow : ∀ x, (𝔼 y, K x y)=1)
    (f : X → ℝ) (c : ℝ) : zar K f (fun _ => c)=c*(𝔼 x, f x) := by
  unfold zar
  simp only [← expect_mul, ← mul_expect, hrow, mul_one]
  ring
lemma zpI {X : Type*} [Fintype X] [Nonempty X]
    (K : Matrix X X ℝ) (hs : ∀ x y, K x y=K y x)
    (hrow : ∀ x, (𝔼 y, K x y)=1) (f : X → ℝ) :
    zar K (fun x => f x-(𝔼 z, f z)) (fun x => f x-(𝔼 z, f z)) =
      zar K f f-(𝔼 z, f z)^2 := by
  let c := 𝔼 z, f z
  have he : zar K (fun x => f x-c) (fun x => f x-c) =
      zar K f f-zar K f (fun _ => c)-
      zar K (fun _ => c) f+zar K (fun _ => c) (fun _ => c) := by
    unfold zar
    simp only [sub_mul, mul_sub, expect_sub_distrib]
    ring
  rw [he, zpH K hs (fun _ => c) f,
    ziD K hrow, ziD K hrow,
    Fintype.expect_const]
  dsimp only [c]
  ring
noncomputable def zbw {X : Type*} [Fintype X] [DecidableEq X]
    (δ : ℝ) : Matrix X X ℝ :=
  fun x y => 1-δ^2+δ^2*(Fintype.card X : ℝ)*(if x=y then 1 else 0)
lemma zpJ {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (δ : ℝ) (f : X → ℝ) :
    zar (zbw δ) f f = (𝔼 x, f x)^2+
      δ^2*((𝔼 x, f x^2)-(𝔼 x, f x)^2) := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (x : X) : (𝔼 y, (if x=y then (1 : ℝ) else 0)*f y)=
      f x/(Fintype.card X : ℝ) := by
    simp [expect_eq_sum_div_card]
  have he' (x : X) : (𝔼 y, f x*zbw δ x y*f y) =
      (1-δ^2)*f x*(𝔼 y, f y)+δ^2*f x^2 := by
    unfold zbw
    simp only [mul_add, add_mul, expect_add_distrib, mul_assoc, ← mul_expect, he]
    field_simp
  unfold zar
  simp only [he', expect_add_distrib, ← expect_mul, ← mul_expect]
  ring
lemma zpK {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, (f x-(𝔼 y, f y))^2) = (𝔼 x, f x^2)-(𝔼 x, f x)^2 := by
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    ← expect_mul, Fintype.expect_const]
  ring
lemma zpL {X Y : Type*}
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hrow : ∀ x, (𝔼 y, W x y)=1) (δ : ℝ)
    (hmix : ∀ f : X → ℝ, (𝔼 x, f x)=0 →
      zB W f ≤ δ^2*(𝔼 x, f x^2)) :
    Matrix.PosSemidef (fun x y => zbw δ x y-zbD W x y) := by
  apply (zgj _ (by
    intro x y
    simp only [zbw, zfs W x y, eq_comm])).mpr
  intro f
  have hm := hmix (fun x => f x-(𝔼 z, f z)) (by
    simp only [expect_sub_distrib, Fintype.expect_const, sub_self])
  rw [← zeE, zpI _ (zfs W)
    (zpF W hW hrow), zpK] at hm
  have he : zar (fun x y => zbw δ x y-zbD W x y) f f =
      zar (zbw δ) f f-zar (zbD W) f f := by
    unfold zar
    simp only [mul_sub, sub_mul, expect_sub_distrib]
  rw [he, zpJ, zeE]
  rw [zeE] at hm
  linarith
lemma zpM {J I : Type*} [Fintype J] [Fintype I]
    (A B : J → Matrix I I ℝ) (hA : ∀ j, (A j).PosSemidef)
    (hD : ∀ j, (B j-A j).PosSemidef) :
    Matrix.PosSemidef (fun x y => (∏ j, B j x y)-(∏ j, A j x y)) := by
  classical
  have hB j : (B j).PosSemidef := by
    have hh := (hD j).add (hA j)
    simpa only [sub_add_cancel] using hh
  have hprod (s : Finset J) : Matrix.PosSemidef (fun x y => ∏ j ∈ s, A j x y) := by
    have hh := zii (fun j : s => A j) (fun j => hA j)
    have he : (fun x y => ∏ j : s, A j x y) = (fun x y => ∏ j∈s, A j x y) := by
      funext x y
      exact prod_coe_sort s (fun j => A j x y)
    rw [he] at hh
    exact hh
  have hd (s : Finset J) :
      Matrix.PosSemidef (fun x y => (∏ j ∈ s, B j x y)-(∏ j ∈ s, A j x y)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty, sub_self]
      change (0 : Matrix I I ℝ).PosSemidef
      exact Matrix.PosSemidef.zero
    | @insert j s hj ih =>
      have hh := ((hD j).hadamard (hprod s)).add ((hB j).hadamard ih)
      have he : ((fun x y => (∏ k∈insert j s, B k x y)-(∏ k∈insert j s, A k x y)) : Matrix I I ℝ) =
          (B j-A j).hadamard (fun x y => ∏ k∈s, A k x y) +
          (B j).hadamard (fun x y => (∏ k∈s, B k x y)-(∏ k∈s, A k x y)) := by
        ext x y
        simp only [prod_insert hj, Matrix.add_apply]
        change B j x y*(∏ k∈s, B k x y)-A j x y*(∏ k∈s, A k x y) =
          (B j x y-A j x y)*(∏ k∈s, A k x y)+
          B j x y*((∏ k∈s, B k x y)-(∏ k∈s, A k x y))
        ring
      rw [he]
      exact hh
  exact hd univ
lemma zpN {J : Type*} [Fintype J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (A B : ∀ j, Matrix (X j) (X j) ℝ) (hA : ∀ j, (A j).PosSemidef)
    (hD : ∀ j, (B j-A j).PosSemidef) :
    Matrix.PosSemidef (fun x y : ∀ j, X j =>
      (∏ j, B j (x j) (y j))-(∏ j, A j (x j) (y j))) := by
  classical
  apply zpM (fun j => (A j).submatrix (fun x : ∀ j, X j => x j) (fun x : ∀ j, X j => x j))
    (fun j => (B j).submatrix (fun x : ∀ j, X j => x j) (fun x : ∀ j, X j => x j))
  · intro j; exact (hA j).submatrix _
  · intro j
    exact (hD j).submatrix _
lemma zdU {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (j : J) (f : (∀ j, X j) → ℝ) :
    (𝔼 x : ∀ j, X j, 𝔼 t : X j, f (Function.update x j t))=𝔼 x, f x := by
  let e : ((∀ j, X j) × X j) ≃ ((∀ j, X j) × X j) :=
    { toFun := fun a => (Function.update a.1 j a.2, a.1 j)
      invFun := fun a => (Function.update a.1 j a.2, a.1 j)
      left_inv := by rintro ⟨x,t⟩; simp
      right_inv := by rintro ⟨x,t⟩; simp }
  have he := Fintype.expect_equiv e
    (fun a : (∀ j, X j) × X j => f (Function.update a.1 j a.2))
    (fun a : (∀ j, X j) × X j => f a.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Fintype.expect_const] using he
noncomputable def zdD {J : Type*} [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (K : ∀ j, Matrix (X j) (X j) ℝ) (j : J)
    (f : (∀ j, X j) → ℝ) (x : ∀ j, X j) : ℝ :=
  𝔼 t : X j, K j (x j) t*f (Function.update x j t)
def patch {J : Type*} [DecidableEq J] {X : J → Type*}
    (s : Finset J) (x y : ∀ j, X j) (j : J) : X j := if j∈s then y j else x j
lemma zgk {J : Type*} [DecidableEq J] {X : J → Type*} (x y : ∀ j, X j) :
    patch ∅ x y=x := by ext j; simp [patch]
lemma zgl {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} (x y : ∀ j, X j) : patch univ x y=y := by ext j; simp [patch]
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
lemma zpO {J : Type*} [DecidableEq J] {X : J → Type*}
    (s : Finset J) (j : J) (_hj : j∉s) (x y : ∀ j, X j) (t : X j) :
    patch (insert j s) x (Function.update y j t)=Function.update (patch s x y) j t := by
  ext k
  by_cases hk : k=j
  · subst k; simp [patch]
  · simp [patch, hk]
noncomputable def zcF {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (K : ∀ j, Matrix (X j) (X j) ℝ) (s : Finset J)
    (f : (∀ j, X j) → ℝ) (x : ∀ j, X j) : ℝ :=
  𝔼 y : ∀ j, X j, (∏ j ∈ s, K j (x j) (y j))*f (patch s x y)
lemma zpP {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (K : ∀ j, Matrix (X j) (X j) ℝ) (f : (∀ j, X j) → ℝ) (x : ∀ j, X j) :
    zcF K ∅ f x=f x := by simp [zcF, zgk]
lemma zpQ {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (K : ∀ j, Matrix (X j) (X j) ℝ) (s : Finset J)
    (f : (∀ j, X j) → ℝ) (c : ℝ) (x : ∀ j, X j) :
    zcF K s (fun y => c*f y) x=c*zcF K s f x := by
  simp only [zcF, mul_left_comm _ c, ← mul_expect]
lemma zpR {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (K : ∀ j, Matrix (X j) (X j) ℝ) (s : Finset J) (j : J) (hj : j∉s)
    (f : (∀ j, X j) → ℝ) (x : ∀ j, X j) :
    zcF K (insert j s) f x=zcF K s (zdD K j f) x := by
  unfold zcF
  rw [← zdU j (fun y : ∀ j, X j =>
    (∏ k ∈ insert j s, K k (x k) (y k))*f (patch (insert j s) x y))]
  apply expect_congr rfl
  intro y _
  unfold zdD
  rw [mul_expect]
  apply expect_congr rfl
  intro t _
  have hp : (∏ k ∈ s, K k (x k) (Function.update y j t k))=
      ∏ k ∈ s, K k (x k) (y k) := by
    apply prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hj)]
  simp only [prod_insert hj, Function.update_self, hp, zpO s j hj,
    patch, if_neg hj]
  ring
lemma zpS {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (K : ∀ j, Matrix (X j) (X j) ℝ) (lam : J → ℝ) (f : (∀ j, X j) → ℝ)
    (he : ∀ j, zdD K j f=fun x => lam j*f x) (s : Finset J) (x : ∀ j, X j) :
    zcF K s f x=(∏ j ∈ s, lam j)*f x := by
  induction s using Finset.induction_on with
  | empty => simp [zpP]
  | @insert j s hj ih =>
    rw [zpR K s j hj, he j, zpQ, ih, prod_insert hj, mul_assoc]
lemma zpT {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (K : ∀ j, Matrix (X j) (X j) ℝ) (lam : J → ℝ) (f : (∀ j, X j) → ℝ)
    (he : ∀ j, zdD K j f=fun x => lam j*f x) (x : ∀ j, X j) :
    (𝔼 y, (∏ j, K j (x j) (y j))*f y)=(∏ j, lam j)*f x := by
  simpa only [zcF, zgl] using zpS K lam f he univ x
def zak {J : Type*} [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] (U : Finset J)
    (f : (∀ j, X j) → ℝ) : Prop :=
  (∀ j∈U, ∀ x, (𝔼 t : X j, f (Function.update x j t))=0) ∧
  (∀ j∉U, ∀ x t, f (Function.update x j t)=f x)
lemma zpU {J : Type*} [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    [∀ j, DecidableEq (X j)] (d : J → ℝ) (j : J)
    (f : (∀ j, X j) → ℝ) (x : ∀ j, X j) :
    zdD (fun j => zbw (X := X j) (d j)) j f x =
      (1-(d j)^2)*(𝔼 t, f (Function.update x j t))+(d j)^2*f x := by
  have hn : (Fintype.card (X j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : (𝔼 t : X j, (if x j=t then (1 : ℝ) else 0)*f (Function.update x j t))=
      f x/(Fintype.card (X j) : ℝ) := by
    simp [expect_eq_sum_div_card]
  unfold zdD zbw
  simp only [add_mul, expect_add_distrib, ← mul_expect, mul_assoc, hh]
  field_simp
lemma zpV {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    [∀ j, DecidableEq (X j)] (d : J → ℝ) (U : Finset J)
    (f : (∀ j, X j) → ℝ) (hf : zak U f) (x : ∀ j, X j) :
    (𝔼 y, (∏ j, zbw (d j) (x j) (y j))*f y)=
      (∏ j∈U, (d j)^2)*f x := by
  have he j : zdD (fun j => zbw (X := X j) (d j)) j f =
      fun x => (if j∈U then (d j)^2 else 1)*f x := by
    funext x
    rw [zpU]
    by_cases hj : j∈U
    · rw [if_pos hj, hf.1 j hj x, mul_zero, zero_add]
    · simp only [if_neg hj, hf.2 j hj, Fintype.expect_const]
      ring
  have hh := zpT (fun j => zbw (X := X j) (d j))
    (fun j => if j∈U then (d j)^2 else 1) f he x
  simpa only [prod_ite_mem, univ_inter] using hh
lemma zpW {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    {U V : Finset J} (hUV : U≠V) (f g : (∀ j, X j) → ℝ)
    (hf : zak U f) (hg : zak V g) : (𝔼 x, f x*g x)=0 := by
  have hsep {U V : Finset J} (f g : (∀ j, X j) → ℝ)
      (hf : zak U f) (hg : zak V g) (j : J) (hju : j∈U) (hjv : j∉V) :
      (𝔼 x, f x*g x)=0 := by
    rw [← zdU j]
    simp only [hg.2 j hjv, ← expect_mul, hf.1 j hju, zero_mul, Fintype.expect_const]
  by_cases h : U⊆V
  · obtain ⟨j,hjv,hju⟩ := not_subset.mp (show ¬V⊆U from fun hh => hUV (Subset.antisymm h hh))
    simpa only [mul_comm] using hsep g f hg hf j hjv hju
  · obtain ⟨j,hju,hjv⟩ := not_subset.mp h
    exact hsep f g hf hg j hju hjv
lemma zpX {I X : Type*} [Fintype X] [DecidableEq I]
    (s : Finset I) (f : I → X → ℝ)
    (horth : ∀ i∈s, ∀ j∈s, i≠j → (𝔼 x, f i x*f j x)=0) :
    (𝔼 x, (∑ i∈s, f i x)^2)=∑ i∈s, (𝔼 x, f i x^2) := by
  simp only [pow_two, sum_mul, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · intro j hj hji
    exact horth j hj i hi hji
  · simp [hi]
lemma zpY {I X : Type*} [Fintype X] [DecidableEq I]
    (K : Matrix X X ℝ) (s : Finset I) (f : I → X → ℝ) (lam : I → ℝ)
    (heigen : ∀ i∈s, ∀ x, (𝔼 y, K x y*f i y)=lam i*f i x)
    (horth : ∀ i∈s, ∀ j∈s, i≠j → (𝔼 x, f i x*f j x)=0) :
    zar K (fun x => ∑ i∈s, f i x) (fun x => ∑ i∈s, f i x) =
      ∑ i∈s, lam i*(𝔼 x, f i x^2) := by
  have hm x : (𝔼 y, K x y*(∑ i∈s, f i y))=∑ i∈s, lam i*f i x := by
    rw [show (fun y => K x y*(∑ i∈s, f i y)) =
      (fun y => ∑ i∈s, K x y*f i y) from funext fun _ => mul_sum .., expect_sum_comm]
    exact sum_congr rfl fun i hi => heigen i hi x
  change (𝔼 x, 𝔼 y, (∑ i∈s, f i x)*K x y*(∑ i∈s, f i y))=_
  simp only [mul_assoc, ← mul_expect, hm]
  simp only [sum_mul, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single j]
  · simp only [mul_left_comm (f j _) (lam j), ← mul_expect, pow_two]
  · intro i hi hij
    simp only [mul_left_comm (f i _) (lam j), ← mul_expect, horth i hi j hj hij, mul_zero]
  · simp [hj]
lemma zpZ {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    [∀ j, DecidableEq (X j)] (d : J → ℝ) (s : Finset (Finset J))
    (f : Finset J → (∀ j, X j) → ℝ) (hf : ∀ U∈s, zak U (f U))
    (a : ℝ) (ha : ∀ U∈s, (∏ j∈U, (d j)^2) ≤ a) :
    zar (fun x y => ∏ j, zbw (d j) (x j) (y j))
      (fun x => ∑ U∈s, f U x) (fun x => ∑ U∈s, f U x) ≤
      a*(𝔼 x, (∑ U∈s, f U x)^2) := by
  have ho U hU V hV hUV := zpW hUV (f U) (f V) (hf U hU) (hf V hV)
  rw [zpY _ s f (fun U => ∏ j∈U, (d j)^2)
    (fun U hU x => zpV d U (f U) (hf U hU) x) ho,
    zpX s f ho, mul_sum]
  exact sum_le_sum fun U hU => mul_le_mul_of_nonneg_right (ha U hU)
    (expect_nonneg fun _ _ => sq_nonneg _)
lemma zdV {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] (f : ∀ j, X j → ℝ) :
    (𝔼 x : ∀ j, X j, ∏ j, f j (x j))=∏ j, (𝔼 t : X j, f j t) := by
  simp only [expect_eq_sum_div_card, card_univ, prod_div_distrib,
    Fintype.card_pi, Nat.cast_prod]
  rw [Fintype.prod_sum]
lemma zqa {J : Type*} [Fintype J] [DecidableEq J]
    {X Y : J → Type*} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
    (W : ∀ j, X j → Y j → ℝ) :
    zbD (fun (x : ∀ j, X j) (y : ∀ j, Y j) => ∏ j, W j (x j) (y j)) =
      fun (x : ∀ j, X j) (x' : ∀ j, X j) => ∏ j, zbD (W j) (x j) (x' j) := by
  funext x x'
  change (𝔼 y : ∀ j, Y j, (∏ j, W j (x j) (y j))*(∏ j, W j (x' j) (y j))/
    (𝔼 z : ∀ j, X j, ∏ j, W j (z j) (y j))) =
    ∏ j, (𝔼 t : Y j, W j (x j) t*W j (x' j) t/(𝔼 z : X j, W j z t))
  have hd (y : ∀ j, Y j) : (𝔼 z : ∀ j, X j, ∏ j, W j (z j) (y j)) =
      ∏ j, (𝔼 z : X j, W j z (y j)) := zdV (fun j z => W j z (y j))
  simp only [hd, ← prod_mul_distrib, ← prod_div_distrib]
  exact zdV (fun j t => W j (x j) t*W j (x' j) t/(𝔼 z : X j, W j z t))
lemma zqb {J : Type*} [Fintype J] [DecidableEq J]
    {X Y : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    [∀ j, DecidableEq (X j)] [∀ j, Fintype (Y j)]
    (W : ∀ j, X j → Y j → ℝ) (hW : ∀ j x y, 0 ≤ W j x y)
    (hrow : ∀ j x, (𝔼 y, W j x y)=1) (d : J → ℝ)
    (hmix : ∀ j, ∀ f : X j → ℝ, (𝔼 x, f x)=0 →
      zB (W j) f ≤ (d j)^2*(𝔼 x, f x^2))
    (s : Finset (Finset J)) (f : Finset J → (∀ j, X j) → ℝ)
    (hf : ∀ U∈s, zak U (f U)) (a : ℝ)
    (ha : ∀ U∈s, (∏ j∈U, (d j)^2) ≤ a) :
    zB (fun (x : ∀ j, X j) (y : ∀ j, Y j) => ∏ j, W j (x j) (y j)) (fun x => ∑ U∈s, f U x) ≤
      a*(𝔼 x, (∑ U∈s, f U x)^2) := by
  have hd := zpN
    (fun j => zbD (W j)) (fun j => zbw (X := X j) (d j))
    (fun j => zpG (W j) (hW j))
    (fun j => zpL (W j) (hW j) (hrow j) (d j) (hmix j))
  let g := fun x => ∑ U∈s, f U x
  have hd' : 0 ≤ zar (fun x y =>
      (∏ j, zbw (d j) (x j) (y j))-
      (∏ j, zbD (W j) (x j) (y j))) g g := by
    apply (zgj _ ?_).mp hd g
    intro x y
    simp only [zbw, eq_comm, zfs]
  have he : zar (fun x y =>
      (∏ j, zbw (d j) (x j) (y j))-
      (∏ j, zbD (W j) (x j) (y j))) g g =
      zar (fun x y => ∏ j, zbw (d j) (x j) (y j)) g g-
      zB (fun (x : ∀ j, X j) (y : ∀ j, Y j) => ∏ j, W j (x j) (y j)) g := by
    rw [← zeE, zqa]
    unfold zar
    simp only [mul_sub, sub_mul, expect_sub_distrib]
  rw [he] at hd'
  exact (sub_nonneg.mp hd').trans (zpZ d s f hf a ha)
end SquareDifference
namespace SquareDifference
open Finset
lemma zqc {X Y : Type*} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (hW : ∀x y,0≤W x y) (f : X → ℝ) (g : Y → ℝ) :
    (𝔼 x, 𝔼 y, W x y*f x*g y)^2≤
      zB W f*(𝔼 y, (𝔼 x, W x y)*g y^2) := by
  let A : Y → ℝ := fun y => 𝔼 x, W x y
  let B : Y → ℝ := fun y => 𝔼 x, f x*W x y
  have hA y : 0≤A y := expect_nonneg (fun x _ => hW x y)
  have hB y : A y=0 → B y=0 := by
    intro hz
    have hh := zeA f (fun x => W x y) (fun x => hW x y)
    change (B y)^2≤A y*(𝔼 x, f x^2*W x y) at hh
    rw [hz,zero_mul] at hh
    exact (sq_eq_zero_iff).mp (le_antisymm hh (sq_nonneg _))
  have he y : (B y/Real.sqrt (A y))*(g y*Real.sqrt (A y))=B y*g y := by
    by_cases hz : A y=0
    · rw [hB y hz]; ring
    · have hs : Real.sqrt (A y)≠0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hA y) (Ne.symm hz))).ne'
      field_simp
  have hsq y : (B y/Real.sqrt (A y))^2=(B y)^2/A y := by
    rw [div_pow, Real.sq_sqrt (hA y)]
  have hsq' y : (g y*Real.sqrt (A y))^2=A y*g y^2 := by
    rw [mul_pow, Real.sq_sqrt (hA y),mul_comm]
  have hh := expect_mul_sq_le_sq_mul_sq univ (fun y => B y/Real.sqrt (A y))
    (fun y => g y*Real.sqrt (A y))
  simp only [he,hsq,hsq'] at hh
  have hi : (𝔼 x, 𝔼 y, W x y*f x*g y)=𝔼 y, B y*g y := by
    rw [expect_comm]
    simp only [B,← expect_mul,mul_comm (W _ _) (f _)]
  rw [hi]
  exact hh
lemma zqd {V : Type*} [Fintype V] [Nonempty V]
    (f : V → ℝ) (hf : ∀v,0≤f v) :
    (∏v,f v)≤𝔼 v, (f v)^(Fintype.card V) := by
  have hc : (Fintype.card V:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hi v : ((f v)^(Fintype.card V))^((1:ℝ)/(Fintype.card V))=f v := by
    rw [← Real.rpow_natCast_mul (hf v),mul_one_div_cancel hc,Real.rpow_one]
  have h := Real.geom_mean_le_arith_mean_weighted univ
    (fun _ : V => (1:ℝ)/(Fintype.card V)) (fun v => (f v)^(Fintype.card V))
    (by intros; positivity) (by simp [hc]) (fun i _ => pow_nonneg (hf i) _)
  simp only [hi] at h
  convert h using 1
  rw [expect_eq_sum_div_card,card_univ,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intros
  ring
lemma zdW {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀F,(∀z,0≤F z) → 0≤L F) {f g : Ω → ℝ} (hfg : ∀z,f z≤g z) :
    L f≤L g := by
  have h := hL (g-f) (fun z => sub_nonneg.mpr (hfg z))
  rw [map_sub] at h
  exact sub_nonneg.mp h
lemma ziE {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀F,(∀z,0≤F z) → 0≤L F) (f : Ω → ℝ) : |L f|≤L (fun z => |f z|) := by
  rw [abs_le]
  constructor
  · have h := zdW L hL (f:=fun z => -|f z|) (g:=f) (fun z => neg_abs_le _)
    change L (-(fun z => |f z|))≤L f at h
    rwa [map_neg] at h
  · exact zdW L hL (fun z => le_abs_self _)
lemma zgm {Ω V : Type*} [Fintype V] [Nonempty V]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hL : ∀F,(∀z,0≤F z) → 0≤L F)
    (f : V → Ω → ℝ) (M : ℝ)
    (hm : ∀v,L (fun z => |f v z|^(Fintype.card V))≤M) :
    |L (fun z => ∏v,f v z)|≤M := by
  calc
    _ ≤ L (fun z => |∏v,f v z|) := ziE L hL _
    _ ≤ L (fun z => 𝔼 v, |f v z|^(Fintype.card V)) := by
      apply zdW L hL
      intro z
      rw [abs_prod]
      exact zqd _ (fun v => abs_nonneg _)
    _ = 𝔼 v, L (fun z => |f v z|^(Fintype.card V)) := by
      simp only [expect_eq_sum_div_card,card_univ]
      have he : (fun z => (∑v, |f v z|^(Fintype.card V))/(Fintype.card V:ℝ))=
          (Fintype.card V:ℝ)⁻¹ • ∑v,(fun z => |f v z|^(Fintype.card V)) := by
        funext z
        simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
        ring
      rw [he,map_smul,map_sum]
      simp only [smul_eq_mul]
      ring
    _ ≤ M := expect_le univ_nonempty (fun v _ => hm v)
end SquareDifference
namespace SquareDifference
open Finset
lemma ziF {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀j,Fintype (X j)]
    [∀j,DecidableEq (X j)] (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
    (z : V → ∀j,X j) : zy (zm L) z=∏j,zy (L j) (fun v => z v j) := by
  unfold zy
  have he (w : V → ∀j,X j) : (if w=z then (1:ℝ) else 0)=
      ∏j,if (fun v => w v j)=(fun v => z v j) then 1 else 0 := by
    rw [zdP]
    congr 1
    apply propext
    constructor
    · intro h; subst w; simp
    · intro h; funext v j; exact congrFun (h j) v
  rw [show (fun w => if w=z then (1:ℝ) else 0)=
      (fun w => ∏j,if (fun v => w v j)=(fun v => z v j) then 1 else 0) from funext he]
  exact zcS L (fun j w => if w=(fun v => z v j) then 1 else 0)
lemma zqe {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀j,Fintype (X j)]
    [∀j,DecidableEq (X j)] (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
    (v : V) (x : ∀j,X j) (y : {w : V // w≠v} → ∀j,X j) :
    zH (zm L) (Equiv.funSplitAt v _) x y=
      ∏j,zH (L j) (Equiv.funSplitAt v _) (x j) (fun w => y w j) := by
  simp only [zH,ziF]
  have hc : (Fintype.card (V → ∀j,X j):ℝ)=∏j,(Fintype.card (V → X j):ℝ) := by
    rw [Fintype.card_congr (Equiv.piComm (fun _ j => X j)), Fintype.card_pi,Nat.cast_prod]
  rw [hc,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  congr 2
  funext w
  simp only [Equiv.funSplitAt_symm_apply]
  split_ifs <;> rfl
lemma zqf {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀j,Fintype (X j)]
    [∀j,Nonempty (X j)] [∀j,DecidableEq (X j)]
    (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀j F,(∀z,0≤F z) → 0≤L j F)
    (hmarg : ∀j v (f : X j → ℝ),L j (fun z => f (z v))=𝔼 x,f x)
    (v : V) (d : J → ℝ)
    (hmix : ∀j (f : X j → ℝ),(𝔼 x,f x)=0 →
      zB (zH (L j) (Equiv.funSplitAt v _)) f≤
        (d j)^2*(𝔼 x,f x^2))
    (s : Finset (Finset J)) (f : Finset J → (∀j,X j) → ℝ)
    (hf : ∀U∈s,zak U (f U)) (a : ℝ)
    (ha : ∀U∈s,(∏j∈U,(d j)^2)≤a) :
    zB (zH (zm L) (Equiv.funSplitAt v _))
      (fun x => ∑U∈s,f U x)≤a*(𝔼 x,(∑U∈s,f U x)^2) := by
  let W := fun j => zH (L j) (Equiv.funSplitAt v (X j))
  have h := zqb W (fun j => zeB (L j) _ (hL j))
    (fun j x => zir (L j) _ 1
      (fun g => by simpa using hmarg j v g) x) d hmix s f hf a ha
  have he := zis (Equiv.refl (∀j,X j))
    (Equiv.piComm (fun (_ : {w : V // w≠v}) j => X j))
    (fun x y => ∏j,W j (x j) (y j)) (fun x => ∑U∈s,f U x)
  simp only [Equiv.refl_apply] at he
  rw [← he] at h
  convert h using 1
  congr 1
  funext x y
  exact zqe L v x y
end SquareDifference
namespace SquareDifference
open Finset
lemma zqg {Ω X Y : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] [Fintype X] [Fintype Y]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hL : ∀F,(∀z,0≤F z) → 0≤L F)
    (e : Ω ≃ X×Y) (f : X → ℝ) (g : Y → ℝ) :
    (L (fun z => f (e z).1*g (e z).2))^2≤
      zB (zH L e) f*L (fun z => g (e z).2^2) := by
  rw [zgb L e (fun x y => f x*g y),zgb L e (fun _ y => g y^2)]
  have he : (𝔼 x,𝔼 y,zH L e x y*g y^2)=
      𝔼 y,(𝔼 x,zH L e x y)*g y^2 := by
    rw [expect_comm]
    simp only [expect_mul]
  rw [he]
  simpa only [mul_assoc] using zqc (zH L e)
    (zeB L e hL) f g
lemma zqh {V X : Type*} [Fintype V] [DecidableEq V]
    [Fintype X] [Nonempty X] [DecidableEq X] (v : V)
    [Nonempty {w : V // w≠v}]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀F,(∀z,0≤F z) → 0≤L F) (f : X → ℝ) (F : V → X → ℝ) (M : ℝ)
    (hm : ∀w : {w : V // w≠v},L (fun z => |F w (z w)|^(2*Fintype.card {w : V // w≠v}))≤M) :
    (L (fun z => f (z v)*∏w : {w : V // w≠v},F w (z w)))^2≤
      zB (zH L (Equiv.funSplitAt v X)) f*M := by
  have hh := zqg L hL (Equiv.funSplitAt v X) f
    (fun z => ∏w : {w : V // w≠v},F w (z w))
  change (L (fun z => f (z v)*∏w : {w : V // w≠v},F w (z w)))^2≤
    zB (zH L (Equiv.funSplitAt v X)) f*
      L (fun z => (∏w : {w : V // w≠v},F w (z w))^2) at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (zin _ f (zeB L _ hL))
  have hp := zgm L hL
    (fun (w : {w : V // w≠v}) z => (F w (z w))^2) M
    (fun w => by simpa only [abs_pow,← pow_mul] using hm w)
  apply le_trans (le_abs_self _) _
  simpa only [prod_pow] using hp
end SquareDifference
namespace SquareDifference
open Finset
lemma ziG {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀j,Fintype (X j)]
    [∀j,DecidableEq (X j)]
    (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (v : V)
    (hm : ∀j (g : X j → ℝ),L j (fun z => g (z v))=𝔼 x,g x)
    (f : (∀j,X j) → ℝ) : zm L (fun z => f (z v))=𝔼 x,f x := by
  have hd (a : ∀j,X j) : zm L (fun z => if z v=a then 1 else 0)=
      (Fintype.card (∀j,X j) : ℝ)⁻¹ := by
    have he (z : V → ∀j,X j) : (if z v=a then (1:ℝ) else 0)=
        ∏j,if z v j=a j then 1 else 0 := by
      rw [zdP]
      congr 1
      exact propext (funext_iff)
    simp_rw [he]
    rw [zcS L (fun j z => if z v=a j then 1 else 0)]
    have hh (j : J) : L j (fun z => if z v=a j then (1:ℝ) else 0)=
        𝔼 x : X j, if x=a j then (1:ℝ) else 0 := hm j (fun x => if x=a j then 1 else 0)
    simp_rw [hh]
    simp only [expect_eq_sum_div_card,card_univ,sum_ite_eq',mem_univ,ite_true,
      one_div,← prod_inv_distrib,Fintype.card_pi,Nat.cast_prod]
  have hf : (fun z : V → ∀j,X j => f (z v))=
      ∑a : ∀j,X j, f a • (fun z => if z v=a then (1:ℝ) else 0) := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
  rw [hf,map_sum]
  simp only [map_smul,smul_eq_mul,hd,← sum_mul,expect_eq_sum_div_card,card_univ,div_eq_mul_inv]
lemma ziH {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] (p : J → ℕ) [∀j,Fact (p j).Prime]
    (L : ∀j,((V → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀j F,(∀z,0≤F z) → 0≤L j F)
    (hmarg : ∀j v (f : ZMod (p j) → ℝ),L j (fun z => f (z v))=𝔼 x,f x)
    (v : V)
    (hmix : ∀j (f : ZMod (p j) → ℝ),(𝔼 x,f x)=0 →
      zB (zH (L j) (Equiv.funSplitAt v _)) f≤
        (p j : ℝ)^(-(1:ℝ)/32)*(𝔼 x,f x^2))
    (s : Finset (Finset J)) (f : Finset J → (∀j,ZMod (p j)) → ℝ)
    (hf : ∀U∈s,zak U (f U)) (T : ℝ) (hT : 0<T)
    (hden : ∀U∈s,T≤(∏j∈U,p j : ℝ)) :
    zB (zH (zm L) (Equiv.funSplitAt v _))
      (fun x => ∑U∈s,f U x)≤T^(-(1:ℝ)/32)*(𝔼 x,(∑U∈s,f U x)^2) := by
  have hm' (j : J) (g : ZMod (p j) → ℝ) (hg : (𝔼 x,g x)=0) :
      zB (zH (L j) (Equiv.funSplitAt v _)) g≤
        (Real.sqrt ((p j : ℝ)^(-(1:ℝ)/32)))^2*(𝔼 x,g x^2) := by
    simpa only [Real.sq_sqrt (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hmix j g hg
  apply zqf L hL hmarg v
    (fun j => Real.sqrt ((p j : ℝ)^(-(1:ℝ)/32))) hm' s f hf
  intro U hU
  simp only [Real.sq_sqrt (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [Real.finsetProd_rpow U (fun j => (p j : ℝ)) (fun _ _ => Nat.cast_nonneg _) _]
  exact Real.rpow_le_rpow_of_nonpos hT (hden U hU) (by norm_num)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
lemma zqj (n : ℕ) (f : ℕ → ℝ) :
    (∑ k∈range (2*n), f k)=∑ k∈range n, (f (2*k)+f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    ring
lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2^n := by
  by_cases h : k ≤ n
  · rw [← Nat.sum_range_choose]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
lemma zqk (r : ℕ) (a b : ℝ) :
    ((a+b)^(2*r)+(a-b)^(2*r))/2 =
      ∑ k∈range (r+1), (↑((2*r).choose (2*k)) : ℝ)*(a^2)^(r-k)*(b^2)^k := by
  have he (x : ℝ) : (a+x)^(2*r) =
      ∑ i∈range (2*(r+1)), a^(2*r-i)*x^i*↑((2*r).choose i) := by
    rw [show 2*(r+1)=(2*r+1)+1 by omega, sum_range_succ]
    simp only [Nat.choose_eq_zero_of_lt (by omega : 2*r < 2*r+1), Nat.cast_zero,
      mul_zero, add_zero]
    calc
      _ = (x+a)^(2*r) := by rw [add_comm]
      _ = _ := add_pow x a (2*r)
      _ = _ := sum_congr rfl fun i _ => by ring
  rw [sub_eq_add_neg, he b, he (-b), ← sum_add_distrib, zqj]
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  have hodd : (-b)^(2*k+1) = -(b^(2*k+1)) := by
    have hv : (-b)^(2*k)=b^(2*k) := by rw [pow_mul, pow_mul, neg_sq]
    rw [pow_succ, pow_succ, hv]
    ring
  have heven : (-b)^(2*k)=b^(2*k) := by rw [pow_mul, pow_mul, neg_sq]
  have hpow : a^(2*r-2*k)=(a^2)^(r-k) := by
    rw [← pow_mul, Nat.mul_sub_left_distrib]
  rw [heven, hodd, hpow, pow_mul b 2 k]
  ring
lemma zql (r : ℕ) (_hr : 1 ≤ r) (a b : ℝ) :
    ((a+b)^(2*r)+(a-b)^(2*r))/2 ≤ (a^2+(2:ℝ)^(2*r)*b^2)^r := by
  rw [zqk]
  rw [add_comm (a^2), add_pow]
  apply sum_le_sum
  intro k hk
  have hkr : k ≤ r := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  have hcoef : (↑((2*r).choose (2*k)) : ℝ) ≤ (2:ℝ)^(2*r*k)*↑(r.choose k) := by
    by_cases hz : k=0
    · simp [hz]
    · have hk1 : 1 ≤ k := by omega
      have hb : (↑((2*r).choose (2*k)) : ℝ) ≤ (2:ℝ)^(2*r) := by
        exact_mod_cast choose_le_two_pow (2*r) (2*k)
      have hc : (1:ℝ) ≤ ↑(r.choose k) := by exact_mod_cast Nat.choose_pos hkr
      have hp : (2:ℝ)^(2*r) ≤ (2:ℝ)^(2*r*k) := by
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith
      exact hb.trans (hp.trans (le_mul_of_one_le_right (by positivity) hc))
  have ha2 := sq_nonneg a
  have hb2 := sq_nonneg b
  calc
    _ ≤ ((2:ℝ)^(2*r*k)*↑(r.choose k))*(a^2)^(r-k)*(b^2)^k := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring
lemma ziI {X : Type*} [Fintype X] (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (r : ℕ) (_hr : 1 ≤ r)
    (h : (𝔼 x, f x^r) ≤ 0) : ∀ x, f x=0 := by
  have hz : (𝔼 x, f x^r)=0 := le_antisymm h (expect_nonneg (fun x _ => pow_nonneg (hf x) _))
  have hh := (expect_eq_zero_iff_of_nonneg (fun x _ => pow_nonneg (hf x) r)).mp hz
  intro x
  by_contra hne
  exact pow_ne_zero r hne (hh x (mem_univ x))
lemma zqm {X : Type*} [Fintype X] [Nonempty X]
    (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (r : ℕ) (hr : 1 ≤ r) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : (𝔼 x, f x^r) ≤ A^r) (hb : (𝔼 x, g x^r) ≤ B^r) :
    (𝔼 x, (f x+g x)^r) ≤ (A+B)^r := by
  by_cases hAz : A=0
  · have hz : ∀ x, f x=0 := ziI f hf r hr (by rw [hAz, zero_pow (by omega : r≠0)] at ha; exact ha)
    simpa only [hz, hAz, zero_add] using hb
  by_cases hBz : B=0
  · have hz : ∀ x, g x=0 := ziI g hg r hr (by rw [hBz, zero_pow (by omega : r≠0)] at hb; exact hb)
    simpa only [hz, hBz, add_zero] using ha
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hBz)
  have hAB : 0 < A+B := add_pos hAp hBp
  have hpoint (x : X) : ((f x+g x)/(A+B))^r ≤
      (A/(A+B))*(f x/A)^r+(B/(A+B))*(g x/B)^r := by
    have hc := (convexOn_pow (𝕜 := ℝ) r).2
      (show f x/A∈Set.Ici 0 from div_nonneg (hf x) hA)
      (show g x/B∈Set.Ici 0 from div_nonneg (hg x) hB)
      (show 0 ≤ A/(A+B) from by positivity) (show 0 ≤ B/(A+B) from by positivity)
      (show A/(A+B)+B/(A+B)=1 from by field_simp)
    simp only [smul_eq_mul] at hc
    have he : A/(A+B)*(f x/A)+B/(A+B)*(g x/B)=(f x+g x)/(A+B) := by field_simp
    rwa [he] at hc
  have hmean : (𝔼 x, ((f x+g x)/(A+B))^r) ≤ 1 := by
    calc
      _ ≤ (𝔼 x, (A/(A+B)*(f x/A)^r+B/(A+B)*(g x/B)^r)) :=
        expect_le_expect fun x _ => hpoint x
      _ = A/(A+B)*((𝔼 x, f x^r)/A^r)+B/(A+B)*((𝔼 x, g x^r)/B^r) := by
        simp only [expect_add_distrib, div_pow]
        simp only [div_eq_mul_inv, ← mul_expect, ← expect_mul]
      _ ≤ A/(A+B)*(A^r/A^r)+B/(A+B)*(B^r/B^r) := by gcongr
      _ = 1 := by rw [div_self (pow_ne_zero _ hAz), div_self (pow_ne_zero _ hBz)]; field_simp
  have he : (𝔼 x, ((f x+g x)/(A+B))^r)=(𝔼 x, (f x+g x)^r)/(A+B)^r := by
    simp only [div_pow]
    simp only [div_eq_mul_inv, ← expect_mul]
  rw [he] at hmean
  exact (div_le_one (pow_pos hAB _)).mp hmean
lemma zqn {J : Type*} [Fintype J] [DecidableEq J]
    (j : J) (f : (J → Bool) → ℝ) :
    (𝔼 x : J → Bool, 𝔼 t : Bool, f (Function.update x j t))=𝔼 x, f x := by
  let e : ((J → Bool) × Bool) ≃ ((J → Bool) × Bool) :=
    { toFun := fun a => (Function.update a.1 j a.2, a.1 j)
      invFun := fun a => (Function.update a.1 j a.2, a.1 j)
      left_inv := by rintro ⟨x,t⟩; simp
      right_inv := by rintro ⟨x,t⟩; simp }
  have he := Fintype.expect_equiv e
    (fun a : (J → Bool) × Bool => f (Function.update a.1 j a.2))
    (fun a : (J → Bool) × Bool => f a.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Fintype.expect_const] using he
lemma zqo (f : Bool → ℝ) : (𝔼 b, f b)=(f true+f false)/2 := by
  simp [expect_eq_sum_div_card]
def zcq (b : Bool) : ℝ := if b then 1 else -1
noncomputable def zbF {J : Type*} [DecidableEq J] (s : Finset J)
    (c : Finset J → ℝ) (x : J → Bool) : ℝ :=
  ∑ U∈s.powerset, c U*∏ j∈U, zcq (x j)
noncomputable def zcg {J : Type*} [DecidableEq J] (s : Finset J)
    (C : ℝ) (c : Finset J → ℝ) : ℝ := ∑ U∈s.powerset, C^U.card*(c U)^2
lemma ziJ {J : Type*} [DecidableEq J] (s : Finset J) (c : Finset J → ℝ)
    (x : J → Bool) (j : J) (hj : j∉s) (t : Bool) :
    zbF s c (Function.update x j t)=zbF s c x := by
  apply sum_congr rfl
  intro U hU
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [Function.update_of_ne]
  intro h
  subst k
  exact hj ((mem_powerset.mp hU) hk)
lemma zqp {J : Type*} [DecidableEq J] (s : Finset J) (c : Finset J → ℝ)
    (x : J → Bool) (j : J) (hj : j∉s) :
    zbF (insert j s) c x=zbF s c x+zcq (x j)*zbF s (fun U => c (insert j U)) x := by
  unfold zbF
  rw [sum_powerset_insert hj, mul_sum]
  congr 1
  apply sum_congr rfl
  intro U hU
  have hjU : j∉U := fun h => hj ((mem_powerset.mp hU) h)
  rw [prod_insert hjU]
  ring
lemma zqq {J : Type*} [DecidableEq J] (s : Finset J)
    (C : ℝ) (c : Finset J → ℝ) (j : J) (hj : j∉s) :
    zcg (insert j s) C c=zcg s C c+C*zcg s C (fun U => c (insert j U)) := by
  unfold zcg
  rw [sum_powerset_insert hj, mul_sum]
  congr 1
  apply sum_congr rfl
  intro U hU
  have hjU : j∉U := fun h => hj ((mem_powerset.mp hU) h)
  rw [card_insert_of_notMem hjU, pow_succ]
  ring
lemma zgn {J : Type*} [DecidableEq J] (s : Finset J)
    (C : ℝ) (hC : 0 ≤ C) (c : Finset J → ℝ) : 0 ≤ zcg s C c :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hC _) (sq_nonneg _)
lemma zqr {J : Type*} [Fintype J] [DecidableEq J]
    (s : Finset J) (c : Finset J → ℝ) (r : ℕ) (hr : 1 ≤ r) :
    (𝔼 x : J → Bool, (zbF s c x)^(2*r)) ≤ (zcg s ((2:ℝ)^(2*r)) c)^r := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp [zbF, zcg, pow_mul]
  | @insert j s hj ih =>
    let C : ℝ := (2:ℝ)^(2*r)
    let a := zbF s c
    let b := zbF s (fun U => c (insert j U))
    let A := zcg s C c
    let B := zcg s C (fun U => c (insert j U))
    have hC : 0 ≤ C := by positivity
    have hA : 0 ≤ A := zgn _ _ hC _
    have hB : 0 ≤ B := zgn _ _ hC _
    have ha : (𝔼 x, (a x^2)^r) ≤ A^r := by
      simpa only [a, A, C, ← pow_mul] using ih c
    have hb : (𝔼 x, (C*b x^2)^r) ≤ (C*B)^r := by
      simp only [mul_pow, ← mul_expect]
      exact mul_le_mul_of_nonneg_left (by simpa only [b, B, C, ← pow_mul] using ih (fun U => c (insert j U))) (by positivity)
    have hm := zqm (fun x => a x^2) (fun x => C*b x^2)
      (fun x => sq_nonneg _) (fun x => mul_nonneg hC (sq_nonneg _)) r hr A (C*B)
      hA (mul_nonneg hC hB) ha hb
    rw [zqq s _ c j hj]
    change _ ≤ (A+C*B)^r
    apply le_trans _ hm
    rw [← zqn j]
    apply expect_le_expect
    intro x _
    rw [zqo]
    simp only [zqp s c _ j hj, ziJ s c x j hj,
      ziJ s (fun U => c (insert j U)) x j hj, Function.update_self]
    simp only [zcq, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
    simp only [← sub_eq_add_neg]
    exact zql r hr (a x) (b x)
lemma zdU {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (j : J) (f : (∀ j, X j) → ℝ) :
    (𝔼 x : ∀ j, X j, 𝔼 t : X j, f (Function.update x j t))=𝔼 x, f x := by
  let e : ((∀ j, X j) × X j) ≃ ((∀ j, X j) × X j) :=
    { toFun := fun a => (Function.update a.1 j a.2, a.1 j)
      invFun := fun a => (Function.update a.1 j a.2, a.1 j)
      left_inv := by rintro ⟨x,t⟩; simp
      right_inv := by rintro ⟨x,t⟩; simp }
  have he := Fintype.expect_equiv e
    (fun a : (∀ j, X j) × X j => f (Function.update a.1 j a.2))
    (fun a : (∀ j, X j) × X j => f a.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Fintype.expect_const] using he
def patch {J : Type*} [DecidableEq J] {X : J → Type*}
    (s : Finset J) (x y : ∀ j, X j) (j : J) : X j := if j∈s then y j else x j
lemma zgk {J : Type*} [DecidableEq J] {X : J → Type*} (x y : ∀ j, X j) :
    patch ∅ x y=x := by ext j; simp [patch]
lemma zgl {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} (x y : ∀ j, X j) : patch univ x y=y := by ext j; simp [patch]
def zak {J : Type*} [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] (U : Finset J)
    (f : (∀ j, X j) → ℝ) : Prop :=
  (∀ j∈U, ∀ x, (𝔼 t : X j, f (Function.update x j t))=0) ∧
  (∀ j∉U, ∀ x t, f (Function.update x j t)=f x)
lemma ziK {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (r : ℕ) :
    (𝔼 x, f x)^r ≤ 𝔼 x, f x^r := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh := (convexOn_pow (𝕜 := ℝ) r).map_sum_le
    (t := univ) (w := fun _ : X => (Fintype.card X : ℝ)⁻¹)
    (p := f) (fun _ _ => by positivity)
    (by simp [hn]) (fun x _ => hf x)
  simpa only [smul_eq_mul, ← mul_sum, expect_eq_sum_div_card, card_univ,
    div_eq_inv_mul] using hh
lemma zqs {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (r : ℕ) : (𝔼 x, f x)^(2*r) ≤ 𝔼 x, (f x)^(2*r) := by
  have hc := expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const] at hc
  rw [pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) hc r).trans
  simpa only [← pow_mul] using ziK (fun x => f x^2) (fun x => sq_nonneg _) r
lemma ziL {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] (U : Finset J)
    (f : (∀ j, X j) → ℝ) (hf : zak U f)
    (x y : ∀ j, X j) (hxy : ∀ j∈U, x j=y j) : f x=f y := by
  have hh (s : Finset J) : f (patch s x y)=f x := by
    induction s using Finset.induction_on with
    | empty => rw [zgk]
    | @insert j s hj ih =>
      have he : patch (insert j s) x y=Function.update (patch s x y) j (y j) := by
        ext a; by_cases ha : a=j
        · subst a; simp [patch]
        · simp [patch, ha]
      rw [he]
      by_cases hjU : j∈U
      · have hxj : (patch s x y) j = y j := by simp [patch, hj, hxy j hjU]
        rw [← hxj, Function.update_eq_self, ih]
      · rw [hf.2 j hjU, ih]
  simpa only [zgl] using (hh univ).symm
def zD {J : Type*} {X : J → Type*} (b : J → Bool) (x y : ∀j, X j) (j : J) : X j :=
  if b j then x j else y j
def zcr (a b : Bool) : Bool := if a then b else !b
lemma zgo (a b : Bool) : zcr a (zcr a b)=b := by cases a <;> cases b <;> rfl
lemma zqt (a b : Bool) : zcq (zcr a b)=zcq a*zcq b := by
  cases a <;> cases b <;> norm_num [zcr, zcq]
lemma zqu {J : Type*} {X : J → Type*} (b e : J → Bool) (x y : ∀j, X j) :
    zD b (zD e x y) (zD e y x)=zD (fun j => zcr (e j) (b j)) x y := by
  ext j
  cases hb : b j <;> cases he : e j <;> simp [zD, zcr, hb, he]
def zqv {J : Type*} {X : J → Type*} (e : J → Bool) :
    ((∀j, X j) × (∀j, X j)) ≃ ((∀j, X j) × (∀j, X j)) where
  toFun a := (zD e a.1 a.2, zD e a.2 a.1)
  invFun a := (zD e a.1 a.2, zD e a.2 a.1)
  left_inv a := by
    apply Prod.ext <;> funext j <;> cases he : e j <;> simp [zD, he]
  right_inv a := by
    apply Prod.ext <;> funext j <;> cases he : e j <;> simp [zD, he]
lemma ziM {J : Type*} [Fintype J] [DecidableEq J] {X : J → Type*} [∀j, Fintype (X j)]
    (e : J → Bool) (F : (∀j, X j) → (∀j, X j) → ℝ) :
    (𝔼 x, 𝔼 y, F (zD e x y) (zD e y x))=𝔼 x, 𝔼 y, F x y := by
  have hh := Fintype.expect_equiv (zqv (X:=X) e)
    (fun a => F (zD e a.1 a.2) (zD e a.2 a.1))
    (fun a => F a.1 a.2) (fun _ => rfl)
  simpa only [← univ_product_univ, expect_product] using hh
lemma ziN {J : Type*} [Fintype J] [DecidableEq J] {X : J → Type*}
    [∀j, Fintype (X j)] [∀j, Nonempty (X j)]
    (e : J → Bool) (F : (∀j, X j) → ℝ) :
    (𝔼 x, 𝔼 y, F (zD e x y))=𝔼 x, F x := by
  simpa only [Fintype.expect_const] using ziM e (fun x _ => F x)
def ziO {J : Type*} (e : J → Bool) : (J → Bool) ≃ (J → Bool) where
  toFun b j := zcr (e j) (b j)
  invFun b j := zcr (e j) (b j)
  left_inv b := by funext j; exact zgo _ _
  right_inv b := by funext j; exact zgo _ _
noncomputable def zbk {J : Type*} (U : Finset J) (b : J → Bool) : ℝ :=
  ∏ j∈U, zcq (b j)
lemma zqw {J : Type*} (U : Finset J) (e b : J → Bool) :
    zbk U (fun j => zcr (e j) (b j))=zbk U e*zbk U b := by
  simp only [zbk, zqt, prod_mul_distrib]
lemma zqx {J : Type*} (U : Finset J) (b : J → Bool) : zbk U b^2=1 := by
  have he j : zcq (b j)^2=1 := by cases hb : b j <;> norm_num [zcq, hb]
  simp only [zbk, ← prod_pow, he, prod_const_one]
lemma zqy {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀j, Fintype (X j)] [∀j, Nonempty (X j)]
    (U : Finset J) (f : (∀j, X j) → ℝ) (hf : zak U f)
    (x : ∀j, X j) (b : J → Bool) :
    (𝔼 y, f (zD b x y))=(if ∀ j∈U, b j=true then 1 else (0:ℝ))*f x := by
  classical
  by_cases hb : ∀j∈U, b j=true
  · rw [if_pos hb, one_mul]
    have he y : f (zD b x y)=f x := ziL U f hf _ _
      (fun j hj => by simp [zD, hb j hj])
    simp only [he, Fintype.expect_const]
  · rw [if_neg hb, zero_mul]
    push Not at hb
    obtain ⟨j,hj,hb⟩ := hb
    have hfalse : b j=false := by cases h : b j <;> simp_all
    rw [← zdU j]
    have he (y : ∀j, X j) (t : X j) :
        zD b x (Function.update y j t)=Function.update (zD b x y) j t := by
      ext a
      by_cases ha : a=j
      · subst a; simp [zD, hfalse]
      · simp [zD, Function.update_of_ne ha]
    simp only [he, hf.1 j hj, Fintype.expect_const]
lemma zdV {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] (f : ∀ j, X j → ℝ) :
    (𝔼 x : ∀ j, X j, ∏ j, f j (x j))=∏ j, (𝔼 t : X j, f j t) := by
  simp only [expect_eq_sum_div_card, card_univ, prod_div_distrib,
    Fintype.card_pi, Nat.cast_prod]
  rw [Fintype.prod_sum]
lemma zqz {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀j, Nonempty (X j)]
    (U : Finset J) (f : ∀ j, X j → ℝ) :
    (𝔼 x : ∀j, X j, ∏ j∈U, f j (x j))=∏ j∈U, (𝔼 t : X j, f j t) := by
  have he := zdV (fun j (t : X j) => if j∈U then f j t else 1)
  simp only [prod_ite_mem, univ_inter] at he
  have hp j : (𝔼 t : X j, if j∈U then f j t else 1)=
      if j∈U then (𝔼 t : X j, f j t) else 1 := by
    by_cases hj : j∈U <;> simp [hj]
  simpa only [hp, prod_ite_mem, univ_inter] using he
lemma zqA {J : Type*} [Fintype J] [DecidableEq J]
    (U : Finset J) :
    (𝔼 b : J → Bool, (if ∀j∈U, b j=true then 1 else (0:ℝ))*zbk U b)=(1/2:ℝ)^U.card := by
  classical
  have he (b : J → Bool) :
      (if ∀j∈U, b j=true then 1 else (0:ℝ))*zbk U b=
        ∏j∈U, (if b j then (1:ℝ) else 0) := by
    by_cases hb : ∀j∈U, b j=true
    · simp only [if_pos hb, one_mul, zbk]
      apply prod_congr rfl
      intro j hj
      simp [hb j hj, zcq]
    · rw [if_neg hb, zero_mul]
      push Not at hb
      obtain ⟨j,hj,hb⟩ := hb
      symm
      apply prod_eq_zero hj
      cases h : b j <;> simp_all
  simp only [he]
  rw [zqz U (fun _ (b : Bool) => if b then (1:ℝ) else 0)]
  simp
noncomputable def zcT {J : Type*} [Fintype J] [DecidableEq J] (U : Finset J)
    {X : J → Type*} (f : (∀j, X j) → ℝ) (x y : ∀j, X j) : ℝ :=
  (2:ℝ)^U.card*(𝔼 b : J → Bool, f (zD b x y)*zbk U b)
lemma zqB {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀j, Fintype (X j)] [∀j, Nonempty (X j)]
    (U : Finset J) (f : (∀j, X j) → ℝ) (hf : zak U f) (x : ∀j, X j) :
    (𝔼 y, zcT U f x y)=f x := by
  unfold zcT
  rw [← mul_expect, expect_comm]
  simp only [← expect_mul, zqy U f hf]
  have he b : (if ∀j∈U, b j=true then 1 else (0:ℝ))*f x*zbk U b=
      ((if ∀j∈U, b j=true then 1 else (0:ℝ))*zbk U b)*f x := by ring
  simp only [he, ← expect_mul, zqA]
  rw [← mul_assoc, ← mul_pow]
  norm_num
lemma zqC {J : Type*} [Fintype J] [DecidableEq J] {X : J → Type*}
    (U : Finset J) (f : (∀j, X j) → ℝ) (x y : ∀j, X j) (e : J → Bool) :
    zcT U f (zD e x y) (zD e y x)=zbk U e*zcT U f x y := by
  unfold zcT
  simp only [zqu]
  have he := Fintype.expect_equiv (ziO e)
    (fun b => f (zD (fun j => zcr (e j) (b j)) x y)*zbk U b)
    (fun b => f (zD b x y)*zbk U (fun j => zcr (e j) (b j)))
    (fun b => by simp only [ziO, Equiv.coe_fn_mk, zgo])
  rw [he]
  simp only [zqw, ← mul_left_comm (zbk U e), ← mul_expect]
lemma zqD {J : Type*} [Fintype J] [DecidableEq J] {X : J → Type*}
    (U : Finset J) (f : (∀j, X j) → ℝ) (x y : ∀j, X j) :
    (zcT U f x y)^2 ≤ (4:ℝ)^U.card*(𝔼 b : J → Bool, f (zD b x y)^2) := by
  have hc := expect_mul_sq_le_sq_mul_sq univ (fun b => f (zD b x y)) (zbk U)
  simp only [zqx, Fintype.expect_const, mul_one] at hc
  unfold zcT
  rw [mul_pow, pow_right_comm, show (2:ℝ)^2=4 by norm_num]
  exact mul_le_mul_of_nonneg_left hc (by positivity)
lemma ziP {J : Type*} [Fintype J] [DecidableEq J]
    (F : Finset (Finset J)) (a : Finset J → ℝ) :
    (∑U∈(univ : Finset J).powerset, if U∈F then a U else 0)=∑U∈F, a U := by
  classical
  symm
  calc
    _ = ∑U∈F, if U∈F then a U else 0 := by
      apply sum_congr rfl; intro U hU; rw [if_pos hU]
    _ = _ := sum_subset (fun U _ => mem_powerset.mpr (subset_univ U))
      (fun U _ hU => if_neg hU)
lemma zqE {J : Type*} [Fintype J] [DecidableEq J]
    (F : Finset (Finset J)) (a : Finset J → ℝ) (e : J → Bool) :
    zbF univ (fun U => if U∈F then a U else 0) e=∑U∈F, a U*zbk U e := by
  unfold zbF zbk
  simp only [ite_mul, zero_mul]
  exact ziP _ _
lemma zqF {J : Type*} [Fintype J] [DecidableEq J]
    (F : Finset (Finset J)) (a : Finset J → ℝ) (C : ℝ) :
    zcg univ C (fun U => if U∈F then a U else 0)=∑U∈F, C^U.card*(a U)^2 := by
  unfold zcg
  simp only [ite_pow, zero_pow (by omega : (2:ℕ)≠0), mul_ite, mul_zero]
  exact ziP _ _
lemma zqG {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} (F : Finset (Finset J)) (f : Finset J → (∀j, X j) → ℝ)
    (k : ℕ) (hk : ∀U∈F, U.card ≤ k) (C : ℝ) (hC : 1 ≤ C) (x y : ∀j, X j) :
    zcg univ C (fun U => if U∈F then zcT U (f U) x y else 0) ≤
      (4*C)^k*(𝔼 e : J → Bool, ∑U∈F, f U (zD e x y)^2) := by
  rw [zqF]
  calc
    _ ≤ ∑U∈F, (4*C)^k*(𝔼 e : J → Bool, f U (zD e x y)^2) := by
      apply sum_le_sum
      intro U hU
      calc
        _ ≤ C^U.card*((4:ℝ)^U.card*(𝔼 e : J → Bool, f U (zD e x y)^2)) :=
          mul_le_mul_of_nonneg_left (zqD U (f U) x y) (by positivity)
        _ = (4*C)^U.card*(𝔼 e : J → Bool, f U (zD e x y)^2) := by
          rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith : 1 ≤ 4*C) (hk U hU))
          (expect_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [← mul_sum, expect_sum_comm]
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
lemma zqH {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀j, Fintype (X j)] [∀j, Nonempty (X j)]
    (F : Finset (Finset J)) (f : Finset J → (∀j, X j) → ℝ)
    (hf : ∀U∈F, zak U (f U))
    (k : ℕ) (hk : ∀U∈F, U.card ≤ k) (r : ℕ) (hr : 1 ≤ r) :
    (𝔼 x, (∑U∈F, f U x)^(2*r)) ≤
      (((4:ℝ)*(2:ℝ)^(2*r))^k)^r*(𝔼 x, (∑U∈F, f U x^2)^r) := by
  classical
  let D := fun U x y => zcT U (f U) x y
  let S := fun x => ∑U∈F, f U x^2
  let C : ℝ := (2:ℝ)^(2*r)
  let B : ℝ := (4*C)^k
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have hB : 0 ≤ B := by positivity
  have hS : ∀x, 0 ≤ S x := fun x => sum_nonneg fun U _ => sq_nonneg (f U x)
  have hmean (x : ∀j, X j) : (𝔼 y, ∑U∈F, D U x y)=∑U∈F, f U x := by
    rw [expect_sum_comm]
    apply sum_congr rfl
    intro U hU
    exact zqB U (f U) (hf U hU) x
  have hsign :
      (𝔼 x, 𝔼 y, (∑U∈F, D U x y)^(2*r))=
        𝔼 x, 𝔼 y, 𝔼 e : J → Bool,
          (zbF univ (fun U => if U∈F then D U x y else 0) e)^(2*r) := by
    have he (e : J → Bool) :
        (𝔼 x, 𝔼 y, (zbF univ (fun U => if U∈F then D U x y else 0) e)^(2*r))=
          𝔼 x, 𝔼 y, (∑U∈F, D U x y)^(2*r) := by
      simp only [zqE]
      have hp x y U : D U x y*zbk U e=D U (zD e x y) (zD e y x) := by
        dsimp only [D]
        rw [zqC, mul_comm]
      simp only [hp]
      exact ziM e (fun x y => (∑U∈F, D U x y)^(2*r))
    conv_rhs => arg 2; ext x; rw [expect_comm]
    conv_rhs => rw [expect_comm]
    simp only [he, Fintype.expect_const]
  have hpoint (x y : ∀j, X j) :
      (𝔼 e : J → Bool, (zbF univ (fun U => if U∈F then D U x y else 0) e)^(2*r)) ≤
        B^r*(𝔼 e : J → Bool, (S (zD e x y))^r) := by
    apply (zqr univ _ r hr).trans
    have he := zqG F f k hk C hC x y
    calc
      _ ≤ (B*(𝔼 e : J → Bool, S (zD e x y)))^r :=
        pow_le_pow_left₀ (zgn _ _ (by positivity) _) he r
      _ = B^r*(𝔼 e : J → Bool, S (zD e x y))^r := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (ziK (fun e => S (zD e x y)) (fun e => hS _) r) (pow_nonneg hB _)
  change _ ≤ B^r*(𝔼 x, S x^r)
  calc
    _ ≤ (𝔼 x, 𝔼 y, (∑U∈F, D U x y)^(2*r)) := by
      apply expect_le_expect
      intro x _
      rw [← hmean x]
      exact zqs (fun y => ∑U∈F, D U x y) r
    _ = _ := hsign
    _ ≤ (𝔼 x, 𝔼 y, B^r*(𝔼 e : J → Bool, (S (zD e x y))^r)) := by
      apply expect_le_expect
      intro x _
      exact expect_le_expect fun y _ => hpoint x y
    _ = B^r*(𝔼 x, S x^r) := by
      simp only [← mul_expect]
      congr 1
      conv_lhs => arg 2; ext x; rw [expect_comm]
      rw [expect_comm]
      have he (e : J → Bool) : (𝔼 x, 𝔼 y, S (zD e x y)^r)=𝔼 x, S x^r :=
        ziN e (fun x => S x^r)
      simp only [he, Fintype.expect_const]
lemma zqI {I : Type*} [Fintype I] (a : I → ℝ) (r : ℕ) :
    (∑i, a i)^r=∑t : Fin r → I, ∏j, a (t j) := by
  have hh := Fintype.prod_sum (fun (_ : Fin r) (i : I) => a i)
  simpa only [prod_const, card_univ, Fintype.card_fin] using hh
lemma zqJ {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀j, Fintype (X j)] [∀j, Nonempty (X j)]
    (W : Finset J) (h g : (∀j, X j) → ℝ)
    (hh : ∀x y, (∀j∈W, x j=y j) → h x=h y) :
    (𝔼 x, h x*g x) = 𝔼 x, h x*(𝔼 y, g (zD (fun j => decide (j∈W)) x y)) := by
  have he x y : h (zD (fun j => decide (j∈W)) x y)=h x := by
    apply hh
    intro j hj
    simp [zD, hj]
  have hp := ziN (fun j => decide (j∈W)) (fun x => h x*g x)
  simp only [he, ← mul_expect] at hp
  exact hp.symm
lemma zqK {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    {X : J → Type*} [∀j, Fintype (X j)] [∀j, Nonempty (X j)]
    (U : I → Finset J) (f : I → (∀j, X j) → ℝ)
    (hf : ∀i, ∀x y, (∀j∈U i, x j=y j) → f i x=f i y)
    (k : ℕ) (hk : ∀i, (U i).card ≤ k)
    (A D : ℝ) (hA : 0 ≤ A) (hD : 1 ≤ D)
    (hcond : ∀ (W : Finset J) x,
      (𝔼 y, ∑i, f i (zD (fun j => decide (j∈W)) x y)^2) ≤ A*D^W.card)
    (r : ℕ) :
    (𝔼 x, (∑i, f i x^2)^(r+1)) ≤ (A*D^(r*k))*(𝔼 x, (∑i, f i x^2)^r) := by
  classical
  let S := fun x => ∑i, f i x^2
  let h := fun (t : Fin r → I) x => ∏j, f (t j) x^2
  have hh t x : 0 ≤ h t x := prod_nonneg fun j _ => sq_nonneg _
  have hpow x : S x^r=∑t : Fin r → I, h t x := zqI _ r
  have hbound (t : Fin r → I) :
      (𝔼 x, h t x*S x) ≤ (A*D^(r*k))*(𝔼 x, h t x) := by
    let W : Finset J := univ.biUnion (fun j => U (t j))
    have hw : W.card ≤ r*k := by
      calc
        _ ≤ ∑j : Fin r, (U (t j)).card := card_biUnion_le
        _ ≤ ∑_j : Fin r, k := sum_le_sum fun j _ => hk (t j)
        _ = _ := by simp
    have hdep x y (hxy : ∀j∈W, x j=y j) : h t x=h t y := by
      apply prod_congr rfl
      intro j _
      rw [hf (t j) x y (fun a ha => hxy a (mem_biUnion.mpr ⟨j,mem_univ j,ha⟩))]
    calc
      _ = (𝔼 x, h t x*(𝔼 y, S (zD (fun j => decide (j∈W)) x y))) :=
        zqJ W (h t) S hdep
      _ ≤ (𝔼 x, h t x*(A*D^(r*k))) := by
        apply expect_le_expect
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hh t x)
        exact (hcond W x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hw) hA)
      _ = _ := by rw [← expect_mul]; ring
  change (𝔼 x, S x^(r+1)) ≤ _*(𝔼 x, S x^r)
  calc
    _ = ∑t : Fin r → I, (𝔼 x, h t x*S x) := by
      simp only [pow_succ, hpow, sum_mul, expect_sum_comm]
    _ ≤ ∑t : Fin r → I, (A*D^(r*k))*(𝔼 x, h t x) :=
      sum_le_sum fun t _ => hbound t
    _ = (A*D^(r*k))*(𝔼 x, S x^r) := by
      rw [← mul_sum, ← expect_sum_comm]
      simp only [← hpow]
lemma zqL {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    {X : J → Type*} [∀j, Fintype (X j)] [∀j, Nonempty (X j)]
    (U : I → Finset J) (f : I → (∀j, X j) → ℝ)
    (hf : ∀i, ∀x y, (∀j∈U i, x j=y j) → f i x=f i y)
    (k : ℕ) (hk : ∀i, (U i).card ≤ k)
    (A D : ℝ) (hA : 0 ≤ A) (hD : 1 ≤ D)
    (hcond : ∀ (W : Finset J) x,
      (𝔼 y, ∑i, f i (zD (fun j => decide (j∈W)) x y)^2) ≤ A*D^W.card)
    (r : ℕ) :
    (𝔼 x, (∑i, f i x^2)^r) ≤ (A*D^(r*k))^r := by
  have hD0 : 0 ≤ D := by linarith
  have hbase : 0 ≤ A*D^(r*k) := mul_nonneg hA (pow_nonneg hD0 _)
  have hind (t : ℕ) (ht : t ≤ r) :
      (𝔼 x, (∑i, f i x^2)^t) ≤ (A*D^(r*k))^t := by
    induction t with
    | zero => simp only [pow_zero, Fintype.expect_const, le_refl]
    | succ t ih =>
      have ht' : t ≤ r := by omega
      have hi := ih ht'
      have he := zqK U f hf k hk A D hA hD hcond t
      apply he.trans
      calc
        _ ≤ (A*D^(r*k))*(A*D^(r*k))^t := by
          apply mul_le_mul _ hi
            (expect_nonneg fun x _ => pow_nonneg (sum_nonneg fun i _ => sq_nonneg _) _) hbase
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.mul_le_mul_right k ht')) hA
        _ = _ := by rw [pow_succ]; ring
  exact hind r le_rfl
lemma zqM {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : I → E) (D δ : ℝ) (hδ : 0 ≤ δ)
    (hgram : ∀ i j, ‖inner ℂ (v i) (v j)‖ ≤ (if i = j then D else 0) + δ)
    (a : I → ℂ) :
    ‖∑ i, a i • v i‖ ^ 2 ≤ (D + Fintype.card I * δ) * ∑ i, ‖a i‖ ^ 2 := by
  classical
  have hcs : (∑ i, ‖a i‖) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖a i‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I)
      (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
  calc
    ‖∑ i, a i • v i‖ ^ 2 =
        (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j * inner ℂ (v i) (v j)).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (inner ℂ _ _).re = _
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_sum]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      ring
    _ ≤ ∑ i, ∑ j, ‖a i‖ * ‖a j‖ * ‖inner ℂ (v i) (v j)‖ := by
      simp only [Complex.re_sum]
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      simpa only [norm_mul, Complex.norm_conj] using
        Complex.re_le_norm ((starRingEnd ℂ) (a i) * a j * inner ℂ (v i) (v j))
    _ ≤ ∑ i, ∑ j, ‖a i‖ * ‖a j‖ * ((if i = j then D else 0) + δ) := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (hgram i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = D * (∑ i, ‖a i‖ ^ 2) + δ * (∑ i, ‖a i‖) ^ 2 := by
      simp_rw [mul_add, sum_add_distrib]
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      simp only [← sum_mul, ← mul_sum]
      simp only [← sq]
      ring
    _ ≤ (D + Fintype.card I * δ) * ∑ i, ‖a i‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hcs hδ]
lemma zqN {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : I → E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ a : I → ℂ, ‖∑ i, a i • v i‖ ^ 2 ≤ C * ∑ i, ‖a i‖ ^ 2)
    (f : E) : ∑ i, ‖inner ℂ (v i) f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  classical
  let a : I → ℂ := fun i => inner ℂ (v i) f
  let S : E := ∑ i, a i • v i
  let t : ℝ := ∑ i, ‖a i‖ ^ 2
  have ht : 0 ≤ t := sum_nonneg fun _ _ => sq_nonneg _
  have heq : (inner ℂ S f).re = t := by
    simp only [S, sum_inner, inner_smul_left, Complex.re_sum, t]
    change (∑ i, ((starRingEnd ℂ) (a i) * a i).re) = _
    apply sum_congr rfl; intro i _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have htf : t ≤ ‖S‖ * ‖f‖ := by
    rw [← heq]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hs : ‖S‖ ^ 2 ≤ C * t := h a
  have hc : t ^ 2 ≤ C * t * ‖f‖ ^ 2 := by
    calc
      t ^ 2 ≤ (‖S‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ ht htf 2
      _ = ‖S‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _
      _ ≤ C * t * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  change t ≤ C * ‖f‖ ^ 2
  by_cases ht0 : t = 0
  · rw [ht0]
    exact mul_nonneg hC (sq_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith [hc]) (lt_of_le_of_ne ht (Ne.symm ht0))
noncomputable def zd (t : ℝ) : ℂ := Real.fourierChar t
noncomputable def zE (t : ℝ) : ℝ := |t - round t|
@[simp] lemma zqO : zd 0 = 1 := by simp [zd]
@[simp] lemma zbW (t : ℝ) : ‖zd t‖ = 1 := Circle.norm_coe _
lemma zbA (s t : ℝ) : zd (s+t) = zd s * zd t := by
  simp [zd, AddChar.map_add_eq_mul]
lemma zcU (t : ℝ) : zd (-t) = conj (zd t) := by
  simp only [zd, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
lemma zdE (s t : ℝ) : zd (s-t) = zd s * conj (zd t) := by
  rw [sub_eq_add_neg, zbA, zcU]
lemma zdn (t : ℝ) (n : ℕ) : zd (n*t) = zd t^n := by
  simpa only [zd, nsmul_eq_mul, Circle.coe_pow] using congrArg (fun z : Circle => (z : ℂ))
    (AddChar.map_nsmul_eq_pow Real.fourierChar n t)
lemma zdo (n : ℤ) : zd n = 1 := by
  change Complex.exp (↑(2 * Real.pi * (n : ℝ)) * Complex.I) = 1
  rw [show (↑(2 * Real.pi * (n : ℝ)) : ℂ) * Complex.I =
    (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n
lemma zgp (t : ℝ) (n : ℤ) : zd (t-n) = zd t := by
  rw [zdE, zdo, map_one, mul_one]
lemma zeF (t : ℝ) : 4*zE t ≤ ‖zd t-1‖ := by
  let u := t-(round t : ℝ)
  have hu : |u| ≤ 1/2 := abs_sub_round t
  have hp := Real.pi_pos
  have hs := Real.mul_abs_le_abs_sin (x := Real.pi*u)
    (by rw [abs_mul, abs_of_pos hp]; nlinarith)
  rw [abs_mul, abs_of_pos hp] at hs
  have hmul : 2/Real.pi*(Real.pi*|u|)=2*|u| := by field_simp
  rw [hmul] at hs
  rw [← zgp t (round t)]
  change 4*|u| ≤ ‖Complex.exp (↑(2*Real.pi*u)*Complex.I)-1‖
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*Real.pi*u/2=Real.pi*u by ring, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]
  linarith
lemma zft (t : ℝ) (L : ℕ) (ht : 0 < zE t) :
    ‖∑ m ∈ range L, zd (m*t)‖ ≤ 1 / (2*zE t) := by
  have hz : zd t ≠ 1 := by
    intro he
    have := zeF t
    rw [he, sub_self, norm_zero] at this
    linarith
  simp_rw [zdn]
  rw [geom_sum_eq hz, norm_div]
  have hn : ‖zd t ^ L - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖zd t^L‖+‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp; norm_num
  calc
    _ ≤ 2 / (4*zE t) :=
      div_le_div₀ (by positivity) hn (by positivity) (zeF t)
    _ = 1 / (2*zE t) := by ring
lemma zqP {I : Type*} [Fintype I] [DecidableEq I]
    (θ : I → ℝ) (L : ℕ) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ i j, i ≠ j → d ≤ zE (θ j-θ i))
    (f : Fin L → ℂ) :
    (∑ i, ‖∑ n : Fin L, f n * zd (-(n : ℝ)*θ i)‖ ^ 2) ≤
      ((L : ℝ) + Fintype.card I / (2*d)) * ∑ n, ‖f n‖ ^ 2 := by
  let v : I → EuclideanSpace ℂ (Fin L) := fun i => WithLp.toLp 2
    (fun n : Fin L => zd ((n : ℝ)*θ i))
  let f' : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 f
  have hinner (i j : I) : inner ℂ (v i) (v j) =
      ∑ n ∈ range L, zd ((n : ℝ)*(θ j-θ i)) := by
    rw [PiLp.inner_apply]
    simp only [v, RCLike.inner_apply]
    simp_rw [← zdE, ← mul_sub]
    exact Fin.sum_univ_eq_sum_range (fun n : ℕ => zd ((n : ℝ)*(θ j-θ i))) L
  have hg (i j : I) : ‖inner ℂ (v i) (v j)‖ ≤
      (if i=j then (L : ℝ) else 0) + 1/(2*d) := by
    rw [hinner]
    by_cases hij : i=j
    · subst j
      simp only [sub_self, mul_zero, zqO, sum_const, card_range,
        nsmul_eq_mul, mul_one, Complex.norm_natCast, ite_true]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg hij, zero_add]
      exact (zft _ L (hd.trans_le (hsep i j hij))).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith [hsep i j hij]))
  have hs : ∀ a : I → ℂ, ‖∑ i, a i • v i‖ ^ 2 ≤
      ((L : ℝ)+Fintype.card I*(1/(2*d))) * ∑ i, ‖a i‖ ^ 2 :=
    zqM v L (1/(2*d)) (by positivity) hg
  have h := zqN v _ (by positivity) hs f'
  have he (i : I) : inner ℂ (v i) f' =
      ∑ n : Fin L, f n * zd (-(n : ℝ)*θ i) := by
    simp only [PiLp.inner_apply, f', v, RCLike.inner_apply]
    simp_rw [← zcU, neg_mul]
  rw [PiLp.norm_sq_eq_of_L2] at h
  simp only [he, f'] at h
  simpa only [div_eq_mul_inv, one_mul] using h
lemma zeG {p : ℕ} [NeZero p] (a : ZMod p) :
    ZMod.stdAddChar a=zd ((a.val : ℝ)/p) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  change Complex.exp _ = Complex.exp _
  congr 1
  push_cast
  ring
lemma zqQ {I : Type*} (s : Finset I) (f : I → ℝ) :
    zd (∑ i∈s, f i)=∏ i∈s, zd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, zbA, ih]
variable {J : Type*} [Fintype J]
variable (p : J → ℕ) [∀ j, NeZero (p j)]
abbrev zb := ∀ j, ZMod (p j)
noncomputable def zq (a z : zb p) : ℂ :=
  ∏ j, ZMod.stdAddChar (a j*z j)
noncomputable def zad (a : zb p) : ℝ :=
  ∑ j, (a j).val/(p j : ℝ)
noncomputable def zT (a : zb p) : Finset J :=
  univ.filter fun j => a j ≠ 0
noncomputable def zk (a : zb p) : ℕ :=
  ∏ j∈zT p a, p j
@[simp] lemma zqR (z : zb p) : zq p 0 z=1 := by
  simp [zq, AddChar.map_zero_eq_one]
lemma ziQ (a b z : zb p) :
    zq p (a+b) z=zq p a z*zq p b z := by
  simp only [zq, Pi.add_apply, add_mul, AddChar.map_add_eq_mul, prod_mul_distrib]
lemma ziR (a z w : zb p) :
    zq p a (z+w)=zq p a z*zq p a w := by
  simp only [zq, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, prod_mul_distrib]
lemma zgq (a z : zb p) : zq p (-a) z=conj (zq p a z) := by
  simp only [zq, Pi.neg_apply, neg_mul, AddChar.map_neg_eq_conj, map_prod]
lemma ziS (a b z : zb p) :
    zq p (a-b) z=zq p a z*conj (zq p b z) := by
  rw [sub_eq_add_neg, ziQ, zgq]
lemma zgr (a z : zb p) : zq p a z=zq p z a := by
  simp only [zq, mul_comm]
lemma zfu (a : zb p) (n : ℕ) :
    zq p a (fun j => (n : ZMod (p j)))=zd (n*zad p a) := by
  simp only [zq, zad, mul_sum, zqQ]
  apply prod_congr rfl; intro j _
  rw [zdn, ← zeG]
  simpa only [nsmul_eq_mul, Nat.cast_comm, mul_comm] using
    AddChar.map_nsmul_eq_pow (ZMod.stdAddChar (N := p j)) n (a j)
lemma zgs (a : zb p) :
    zq p a (fun _ => 1)=zd (zad p a) := by
  simpa using zfu p a 1
lemma zqS (a : zb p) :
    (∀ z, zq p a z=1) ↔ a=0 := by
  classical
  constructor
  · intro h
    funext j
    have hj := h (Pi.single j 1)
    have he : zq p a (Pi.single j 1)=ZMod.stdAddChar (a j) := by
      unfold zq
      rw [prod_eq_single j]
      · simp only [Pi.single_eq_same, mul_one]
      · intro i _ hij
        simp only [Pi.single_eq_of_ne hij, mul_zero, AddChar.map_zero_eq_one]
      · simp
    rw [he, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p j))] at hj
    exact ZMod.injective_stdAddChar hj
  · rintro rfl z
    exact zqR p z
lemma ziU
    (hp : Pairwise fun i j => (p i).Coprime (p j)) (a b : zb p)
    (he : zd (zad p a-zad p b)=1) : a=b := by
  classical
  let : NeZero (∏ j, p j) := ⟨prod_ne_zero_iff.mpr (fun j _ => NeZero.ne (p j))⟩
  have h1 : zq p (a-b) (fun j => (1 : ZMod (p j)))=1 := by
    rw [ziS, zgs, zgs]
    simpa only [← zdE] using he
  apply sub_eq_zero.mp
  apply (zqS p (a-b)).mp
  intro z
  let e := ZMod.prodEquivPi p hp
  let n : ℕ := (e.symm z).val
  have hn : (fun j => (n : ZMod (p j)))=z := by
    have hz := e.apply_symm_apply z
    convert hz using 1
    funext j
    simp only [e, ZMod.prodEquivPi_apply]
    rw [← ZMod.natCast_zmod_val (e.symm z), map_natCast]
  rw [← hn, zfu]
  rw [zgs] at h1
  rw [zdn, h1, one_pow]
lemma zqT [DecidableEq J] {X : J → Type*} [∀ j, Fintype (X j)]
    (f : ∀ j, X j → ℂ) :
    (𝔼 x : ∀ j, X j, ∏ j, f j (x j))=∏ j, (𝔼 t : X j, f j t) := by
  classical
  simp only [expect_eq_sum_div_card, card_univ, prod_div_distrib,
    Fintype.card_pi, Nat.cast_prod]
  rw [Fintype.prod_sum]
omit [Fintype J] in
lemma zqU (j : J) (a : ZMod (p j)) :
    (𝔼 z : ZMod (p j), ZMod.stdAddChar (a*z))=if a=0 then 1 else 0 := by
  rw [expect_eq_sum_div_card]
  simp_rw [mul_comm a]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (p j))]
  simp only [card_univ, ZMod.card]
  split_ifs <;> simp_all
lemma zgt [DecidableEq J] (a : zb p) :
    (𝔼 z, zq p a z)=if a=0 then 1 else 0 := by
  classical
  unfold zq
  rw [zqT (fun j (z : ZMod (p j)) => ZMod.stdAddChar (a j*z))]
  simp_rw [zqU]
  by_cases ha : a=0
  · simp [ha]
  · rw [if_neg ha]
    have hex : ∃ j, a j ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨j, hj⟩ := hex
    exact prod_eq_zero (mem_univ j) (if_neg hj)
lemma ziV [DecidableEq J] (a b : zb p) :
    (𝔼 z, zq p a z*conj (zq p b z))=if a=b then 1 else 0 := by
  simp_rw [← ziS]
  rw [zgt]
  simp only [sub_eq_zero]
noncomputable def zbx (a : zb p) : ℕ := by
  classical
  exact ∑ j∈zT p a, (a j).val * ∏ i∈(zT p a).erase j, p i
lemma zbX (a : zb p) : 0 < zk p a := by
  unfold zk
  exact prod_pos fun j _ => Nat.pos_of_ne_zero (NeZero.ne (p j))
lemma zgu (a : zb p) :
    zad p a = (zbx p a : ℝ)/zk p a := by
  classical
  have hp0 (j : J) : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (p j))
  have hq : (zk p a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (zbX p a))
  apply (eq_div_iff hq).mpr
  have hs : zad p a = ∑ j∈zT p a, (a j).val/(p j : ℝ) := by
    unfold zad zT
    symm
    apply sum_filter_of_ne
    intro j _ hj
    contrapose! hj
    simp [hj]
  rw [hs, sum_mul]
  unfold zbx
  push_cast
  apply sum_congr rfl; intro j hj
  have he : zk p a = p j * ∏ i∈(zT p a).erase j, p i :=
    (mul_prod_erase _ _ hj).symm
  rw [he]
  push_cast
  field_simp [hp0 j]
lemma ziW (a b : zb p) :
    zad p a-zad p b =
      ((zbx p a : ℤ)*zk p b-
        zbx p b*zk p a : ℤ)/
        ((zk p a*zk p b : ℕ) : ℝ) := by
  rw [zgu, zgu]
  have ha : (zk p a : ℝ) ≠ 0 := by positivity [zbX p a]
  have hb : (zk p b : ℝ) ≠ 0 := by positivity [zbX p b]
  push_cast
  field_simp [ha, hb]
lemma zqV
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (a b : zb p) (hab : a ≠ b) :
    ¬ ((zk p a*zk p b : ℕ) : ℤ) ∣
      ((zbx p a : ℤ)*zk p b-
        zbx p b*zk p a) := by
  rintro ⟨k, hk⟩
  apply hab
  apply ziU p hp
  rw [ziW, hk]
  have hq : ((zk p a*zk p b : ℕ) : ℝ) ≠ 0 := by
    positivity [zbX p a, zbX p b]
  push_cast at hq ⊢
  rw [mul_div_cancel_left₀ _ hq]
  exact zdo k
lemma ziX (a : zb p) :
    zd (zad p a) =
      zd ((zbx p a % zk p a : ℕ)/
        (zk p a : ℝ)) := by
  rw [zgu]
  have hq : (zk p a : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (zbX p a))
  have he : (zbx p a : ℝ)/zk p a =
      (zbx p a % zk p a : ℕ)/(zk p a : ℝ)+
        (zbx p a / zk p a : ℕ) := by
    apply (div_eq_iff hq).mpr
    rw [add_mul, div_mul_cancel₀ _ hq]
    norm_cast
    simpa only [mul_comm] using (Nat.mod_add_div (zbx p a) (zk p a)).symm
  rw [he, zbA]
  have hi : zd ((zbx p a / zk p a : ℕ) : ℝ)=1 := by
    exact_mod_cast zdo (zbx p a / zk p a : ℕ)
  rw [hi, mul_one]
lemma ziY
    (hp : Pairwise fun i j => (p i).Coprime (p j)) (Q : ℕ)
    (F : Finset (zb p))
    (hF : ∀ a∈F, zk p a ≤ Q) : F.card ≤ Q^2 := by
  classical
  let e : F → Fin Q × Fin Q := fun a =>
    (⟨zk p a-1, by
      have := zbX p a
      have := hF a a.property
      omega⟩,
     ⟨zbx p a % zk p a,
      (Nat.mod_lt _ (zbX p a)).trans_le (hF a a.property)⟩)
  have he : Function.Injective e := by
    intro a b hab
    have hq : zk p a=zk p b := by
      have h := congrArg (fun t : Fin Q × Fin Q => t.1.val) hab
      have := zbX p a
      have := zbX p b
      change zk p a-1=zk p b-1 at h
      omega
    have hn : zbx p a % zk p a=
        zbx p b % zk p b :=
      congrArg (fun t : Fin Q × Fin Q => t.2.val) hab
    apply Subtype.ext
    apply ziU p hp
    rw [zdE, ziX, ziX, hn, hq]
    rw [Complex.mul_conj', zbW]
    norm_num
  have hcard := Fintype.card_le_of_injective e he
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, sq] using hcard
lemma zfv (k : ℤ) (q : ℕ) (hq : 0 < q)
    (hnd : ¬ (q : ℤ) ∣ k) : 1/(q : ℝ) ≤ zE ((k : ℝ)/q) := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  let n := round ((k : ℝ)/q)
  have hn : k-(q : ℤ)*n ≠ 0 := by
    intro he
    apply hnd
    exact ⟨n, by linarith⟩
  have hI : (1 : ℤ) ≤ |k-(q : ℤ)*n| := by
    have := abs_pos.mpr hn
    omega
  have hR : (1 : ℝ) ≤ |(k : ℝ)-(q : ℝ)*(n : ℝ)| := by exact_mod_cast hI
  have he : |(k : ℝ)-(q : ℝ)*(n : ℝ)| = (q : ℝ)*zE ((k : ℝ)/q) := by
    calc
      _ = |(q : ℝ)*((k : ℝ)/q-(n : ℝ))| := by congr 1; field_simp
      _ = _ := by rw [abs_mul, abs_of_pos hqR]; rfl
  rw [he] at hR
  exact (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using hR)
lemma zqW (hp : Pairwise fun i j => (p i).Coprime (p j))
    (a b : zb p) (hab : a ≠ b) (Q : ℕ)
    (ha : zk p a ≤ Q) (hb : zk p b ≤ Q)
    (m : ℕ) (hma : m.Coprime (zk p a))
    (hmb : m.Coprime (zk p b)) :
    1/(Q : ℝ)^2 ≤ zE (m*zad p a-m*zad p b) := by
  have hQ : 0 < Q := (zbX p a).trans_le ha
  let q := zk p a*zk p b
  let k : ℤ := (zbx p a : ℤ)*zk p b-
    zbx p b*zk p a
  have hq : 0 < q := Nat.mul_pos (zbX p a) (zbX p b)
  have hmk : ¬ (q : ℤ) ∣ (m : ℤ)*k := by
    intro h
    have hc : IsCoprime (q : ℤ) (m : ℤ) := (hma.mul_right hmb).symm.cast
    exact zqV p hp a b hab (hc.dvd_of_dvd_mul_left h)
  have hr := zfv ((m : ℤ)*k) q hq hmk
  have he : m*zad p a-m*zad p b=((m : ℤ)*k : ℤ)/(q : ℝ) := by
    rw [← mul_sub, ziW]
    dsimp only [k, q]
    push_cast
    ring
  rw [he]
  apply le_trans _ hr
  apply one_div_le_one_div_of_le (Nat.cast_pos.mpr hq)
  have hqq := Nat.mul_le_mul ha hb
  simpa only [q, sq, Nat.cast_mul] using (show (zk p a : ℝ)*(zk p b : ℝ) ≤ (Q : ℝ)*(Q : ℝ) by exact_mod_cast hqq)
lemma zqX {I : Type*} [Fintype I] [DecidableEq I]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (a : I → zb p) (hinj : Function.Injective a) (Q : ℕ) (hQ : 0 < Q)
    (ha : ∀ i, zk p (a i) ≤ Q)
    (m : ℕ) (hm : ∀ i, m.Coprime (zk p (a i)))
    (L : ℕ) (f : Fin L → ℂ) :
    (∑ i, ‖∑ n : Fin L, f n*zd (-(n : ℝ)*(m*zad p (a i)))‖^2) ≤
      (L+(Q : ℝ)^4/2)*∑n, ‖f n‖^2 := by
  have hc : Fintype.card I ≤ Q^2 := by
    have hh := ziY p hp Q (univ.image a) (by
      intro b hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact ha i)
    simpa only [card_image_of_injective _ hinj, card_univ] using hh
  have hs (i j : I) (hij : i ≠ j) :
      1/(Q : ℝ)^2 ≤ zE (m*zad p (a j)-m*zad p (a i)) :=
    zqW p hp (a j) (a i) (fun h => hij (hinj h).symm) Q (ha j) (ha i) m (hm j) (hm i)
  have hh := zqP (fun i => m*zad p (a i)) L (1/(Q : ℝ)^2)
    (by positivity) hs f
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  apply add_le_add_right
  have hQR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  calc
    (Fintype.card I : ℝ)/(2*(1/(Q : ℝ)^2)) ≤ (Q : ℝ)^2/(2*(1/(Q : ℝ)^2)) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = (Q : ℝ)^4/2 := by field_simp
noncomputable def zbc (q : ℕ) (x : ZMod q) : ℝ :=
  (if x=0 then (q : ℝ) else 0)-1
lemma zqY {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ a : ZMod q, if a≠0 then ZMod.stdAddChar (a*x) else 0)=
      (zbc q x : ℂ) := by
  classical
  have hs := AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q)
  have he : (∑ a : ZMod q, ZMod.stdAddChar (a*x))=
      (∑ a : ZMod q, if a≠0 then ZMod.stdAddChar (a*x) else 0)+1 := by
    calc
      _ = ∑ a : ZMod q, ((if a≠0 then ZMod.stdAddChar (a*x) else 0)+if a=0 then 1 else 0) := by
        apply sum_congr rfl; intro a _
        by_cases ha : a=0 <;> simp [ha, AddChar.map_zero_eq_one]
      _ = _ := by simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hs' : (∑ a : ZMod q, ZMod.stdAddChar (a*x))=if x=0 then (q : ℂ) else 0 := by
    simpa only [ZMod.card, apply_ite, Nat.cast_zero] using hs
  unfold zbc
  push_cast
  rw [hs'] at he
  split_ifs at * <;> push_cast <;> linear_combination -he
omit [∀ j, NeZero (p j)] in
lemma ziZ [DecidableEq J] (U : Finset J) (a : zb p) :
    zT p a=U ↔ ∀j, (a j≠0 ↔ j∈U) := by
  simp only [Finset.ext_iff, zT, mem_filter, mem_univ, true_and]
lemma zqZ [DecidableEq J] (U : Finset J) (z : zb p) :
    (∑ a : zb p, if zT p a=U then zq p a z else 0)=
      ∏ j∈U, (zbc (p j) (z j) : ℂ) := by
  classical
  let w := fun j (a : ZMod (p j)) =>
    if (if j∈U then a≠0 else a=0) then ZMod.stdAddChar (a*z j) else 0
  have he (a : zb p) : (if zT p a=U then zq p a z else 0)=∏j, w j (a j) := by
    by_cases ha : zT p a=U
    · rw [if_pos ha]
      apply prod_congr rfl; intro j _
      have hj := (ziZ p U a).mp ha j
      by_cases hU : j∈U <;> simp_all [w]
    · rw [if_neg ha]
      have hn : ∃j, ¬ (a j≠0 ↔ j∈U) := by
        simpa only [ziZ, not_forall] using ha
      obtain ⟨j,hj⟩ := hn
      symm
      apply prod_eq_zero (mem_univ j)
      by_cases hU : j∈U <;> simp_all [w]
  simp only [he]
  rw [← Fintype.prod_sum]
  have hj (j : J) : (∑ a : ZMod (p j), w j a)=if j∈U then (zbc (p j) (z j) : ℂ) else 1 := by
    by_cases hU : j∈U
    · simp only [w, hU, ite_true]
      exact zqY (z j)
    · simp only [w, hU, ite_false, sum_ite_eq', mem_univ, ite_true, zero_mul, AddChar.map_zero_eq_one]
  simp_rw [hj]
  rw [prod_ite_mem]
  simp
noncomputable def zz [DecidableEq J] (U : Finset J) (z : zb p) : ℝ :=
  ∏j∈U, zbc (p j) (z j)
lemma zra [DecidableEq J] (U : Finset J) (z : zb p) :
    (zz p U z : ℂ) = ∑a∈univ.filter (fun a => zT p a=U), zq p a z := by
  rw [sum_filter, zqZ]
  simp only [zz, Complex.ofReal_prod]
lemma zrb (a z : zb p) : zq p a (-z)=conj (zq p a z) := by
  rw [zgr, zgq, zgr]
lemma zja (a z w : zb p) :
    zq p a (z-w)=zq p a z*conj (zq p a w) := by
  rw [sub_eq_add_neg, ziR, zrb]
noncomputable def zaR [DecidableEq J] (c : zb p → ℂ) (z : zb p) : ℂ :=
  ∑a, c a*zq p a z
lemma zjb [DecidableEq J] (c : zb p → ℂ) :
    (𝔼 z, ‖zaR p c z‖^2)=∑a, ‖c a‖^2 := by
  have he : (𝔼 z, zaR p c z*conj (zaR p c z))=
      ∑a, c a*conj (c a) := by
    simp only [zaR, map_sum, sum_mul, mul_sum, map_mul]
    rw [expect_sum_comm]
    apply sum_congr rfl; intro a _
    rw [expect_sum_comm]
    have he a b z : c a*zq p a z*(conj (c b)*conj (zq p b z))=
        c a*conj (c b)*(zq p a z*conj (zq p b z)) := by ring
    simp only [he, ← mul_expect, ziV]
    simp
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_expect] using he
omit [Fintype J] in
lemma zjc [DecidableEq J]
    (hp : Pairwise fun i j => (p i).Coprime (p j)) (B : Finset J) (z : zb p) :
    ∃ a : ℕ, a < ∏j∈B, p j ∧ ∀n : ℕ,
      (∀j∈B, (n : ZMod (p j))=z j) ↔ n % (∏j∈B, p j)=a := by
  classical
  let q := ∏j : B, p j
  have hq : 0 < q := prod_pos fun j _ => Nat.pos_of_ne_zero (NeZero.ne (p j))
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hpB : Pairwise fun i j : B => (p i).Coprime (p j) := fun i j hij =>
    hp (Subtype.val_injective.ne hij)
  let e := ZMod.prodEquivPi (fun j : B => p j) hpB
  let w := e.symm (fun j : B => z j)
  have hval := ZMod.val_lt w
  have hqe : q=∏j∈B, p j := prod_coe_sort B p
  refine ⟨w.val, by simpa only [← hqe] using hval, ?_⟩
  intro n
  have he : (∀j∈B, (n : ZMod (p j))=z j) ↔ (n : ZMod q)=w := by
    constructor
    · intro h
      apply e.injective
      rw [e.apply_symm_apply]
      funext j
      simp only [e, ZMod.prodEquivPi_apply, map_natCast]
      exact h j j.property
    · intro h j hj
      have hh := congrArg (fun u => e u ⟨j,hj⟩) h
      have hw : e w=(fun j : B => z j) := e.apply_symm_apply _
      rw [hw] at hh
      simpa only [e, ZMod.prodEquivPi_apply, map_natCast] using hh
  rw [he, ← hqe]
  constructor
  · intro h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  · intro h
    apply ZMod.val_injective
    simpa only [ZMod.val_natCast] using h
omit [∀j, NeZero (p j)] in
lemma zrd [DecidableEq J]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (B : Finset J) (a : zb p) (hB : Disjoint B (zT p a)) :
    (∏j∈B, p j).Coprime (zk p a) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  apply Nat.coprime_prod_right_iff.mpr
  intro j hj
  exact hp (fun he => (disjoint_left.mp hB hi) (he ▸ hj))
omit [∀j, NeZero (p j)] in
lemma zre [DecidableEq J] (B : Finset J) (z : zb p) (n : ℕ) :
    (∏j∈B, (if (n : ZMod (p j))=z j then (p j : ℂ) else 0))=
      (∏j∈B, p j : ℕ)*(if ∀j∈B, (n : ZMod (p j))=z j then 1 else 0) := by
  classical
  by_cases h : ∀j∈B, (n : ZMod (p j))=z j
  · rw [if_pos h, mul_one]
    push_cast
    apply prod_congr rfl; intro j hj
    rw [if_pos (h j hj)]
  · rw [if_neg h, mul_zero]
    push Not at h
    obtain ⟨j,hj,he⟩ := h
    exact prod_eq_zero hj (if_neg he)
omit [∀j, NeZero (p j)] in
lemma zrf [DecidableEq J] (B : Finset J) (z : zb p) (n : ℕ) :
    (zz p B (z-fun j => (n : ZMod (p j))) : ℂ)=
      ∑S∈B.powerset, (-1 : ℂ)^(B\S).card*(∏j∈S, p j : ℕ)*
        (if ∀j∈S, (n : ZMod (p j))=z j then 1 else 0) := by
  classical
  simp only [zz, Complex.ofReal_prod]
  have he j : (zbc (p j) ((z-fun j => (n : ZMod (p j))) j) : ℂ)=
      (if (n : ZMod (p j))=z j then (p j : ℂ) else 0)+(-1) := by
    dsimp only [zbc, Pi.sub_apply]
    by_cases hn : (n : ZMod (p j))=z j
    · simp [hn, sub_eq_add_neg]
    · have hz : z j-(n : ZMod (p j))≠0 := fun h => hn (sub_eq_zero.mp h).symm
      simp [hn, hz]
  simp only [he]
  rw [prod_add]
  apply sum_congr rfl; intro S _
  rw [zre]
  simp only [prod_const]
  ring
lemma zrg {I T : Type*} [Fintype I] [DecidableEq I]
    (S : Finset T) (v : T → I → ℂ) (sgn : T → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hsgn : ∀t∈S, ‖sgn t‖ ≤ 1) (hv : ∀t∈S, (∑i, ‖v t i‖^2) ≤ C^2) :
    (∑i, ‖∑t∈S, sgn t*v t i‖^2) ≤ (S.card*C)^2 := by
  let w : T → EuclideanSpace ℂ I := fun t => sgn t • WithLp.toLp 2 (v t)
  have hw t (ht : t∈S) : ‖w t‖ ≤ C := by
    have hh : ‖(WithLp.toLp 2 (v t) : EuclideanSpace ℂ I)‖ ≤ C := by
      apply (sq_le_sq₀ (norm_nonneg _) hC).mp
      rw [PiLp.norm_sq_eq_of_L2]
      exact hv t ht
    exact (norm_smul_le _ _).trans (by nlinarith [hsgn t ht, norm_nonneg (sgn t)])
  have hh : ‖∑t∈S, w t‖ ≤ S.card*C := by
    calc
      _ ≤ ∑t∈S, ‖w t‖ := norm_sum_le _ _
      _ ≤ ∑_t∈S, C := sum_le_sum fun t ht => hw t ht
      _ = _ := by simp
  have he : (∑t∈S, w t)=(WithLp.toLp 2 (fun i => ∑t∈S, sgn t*v t i) : EuclideanSpace ℂ I) := by
    ext i
    simp only [w, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [he, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC), PiLp.norm_sq_eq_of_L2] at hh
  exact hh
lemma zrh {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (L q a : ℕ) (hq : 0 < q) (ha : a < q) :
    (∑ n ∈ range L, if n%q=a then f n else 0)=
      ∑ t ∈ range (L/q+1), if a+q*t<L then f (a+q*t) else 0 := by
  classical
  rw [← sum_filter, ← sum_filter]
  symm
  apply sum_bij (fun t _ => a+q*t)
  · intro t ht
    obtain ⟨_, ht⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr ht, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩
  · intro t ht u hu he
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  · intro n hn
    obtain ⟨hn, hnq⟩ := mem_filter.mp hn
    have hnL := mem_range.mp hn
    have he : a+q*(n/q)=n := by rw [← hnq]; exact Nat.mod_add_div n q
    refine ⟨n/q, mem_filter.mpr ⟨mem_range.mpr ?_, by rwa [he]⟩, he⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hnL))
  · intro t _
    rfl
lemma zri {I : Type*} [Fintype I] [DecidableEq I]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (b : I → zb p) (hinj : Function.Injective b) (Q : ℕ) (hQ : 0 < Q)
    (hb : ∀ i, zk p (b i) ≤ Q)
    (q : ℕ) (hq : 0 < q) (hcop : ∀ i, q.Coprime (zk p (b i)))
    (L a : ℕ) (ha : a < q) (f : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ n<L, ‖f n‖ ≤ M) :
    (∑ i, ‖∑ n∈range L, if n%q=a then f n*zd (-(n : ℝ)*zad p (b i)) else 0‖^2) ≤
      ((L/q+1 : ℕ)+(Q : ℝ)^4/2)*(L/q+1 : ℕ)*M^2 := by
  let K := L/q+1
  let g : Fin K → ℂ := fun t => if a+q*t.val<L then f (a+q*t.val) else 0
  have hg t : ‖g t‖ ≤ M := by
    dsimp only [g]
    split_ifs with ht
    · exact hf _ ht
    · simpa using hM
  have hsum : ∑t, ‖g t‖^2 ≤ (K : ℝ)*M^2 := by
    calc
      _ ≤ ∑_t : Fin K, M^2 := sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hg t) 2
      _ = _ := by simp
  have hh := zqX p hp b hinj Q hQ hb q hcop K g
  have he i : (∑ n∈range L, if n%q=a then f n*zd (-(n : ℝ)*zad p (b i)) else 0)=
      zd (-(a : ℝ)*zad p (b i))*
        ∑t : Fin K, g t*zd (-(t : ℝ)*(q*zad p (b i))) := by
    rw [zrh _ L q a hq ha, mul_sum]
    dsimp only [g]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => zd (-(a : ℝ)*zad p (b i))*
      ((if a+q*t<L then f (a+q*t) else 0)*zd (-(t : ℝ)*(q*zad p (b i))))) K]
    apply sum_congr rfl; intro t _
    by_cases hn : a+q*t<L
    · simp only [hn, ite_true]
      push_cast
      rw [show -(a+q*t)*zad p (b i) =
        -(a : ℝ)*zad p (b i)+(-(t : ℝ)*(q*zad p (b i))) by ring,
        zbA]
      ring
    · simp only [hn, ite_false, zero_mul, mul_zero]
  simp only [he, norm_mul, zbW, one_mul]
  exact hh.trans (by
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    calc
      _ ≤ ((K : ℝ)+(Q : ℝ)^4/2)*((K : ℝ)*M^2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring)
lemma zrj {I : Type*} [Fintype I] [DecidableEq I]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (b : I → zb p) (hinj : Function.Injective b) (Q : ℕ) (hQ : 0 < Q)
    (hb : ∀i, zk p (b i) ≤ Q)
    (q : ℕ) (hq : 0 < q) (hcop : ∀i, q.Coprime (zk p (b i)))
    (L : ℕ) (hL : 0 < L) (hsmall : 2*(q : ℝ) ≤ L)
    (hsmall' : (q : ℝ)*Q^4 ≤ L) (a : ℕ) (ha : a<q)
    (f : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀n<L, ‖f n‖ ≤ M) :
    (∑i, ‖((q : ℂ)/L)*∑n∈range L,
      if n%q=a then f n*zd (-(n : ℝ)*zad p (b i)) else 0‖^2) ≤ 4*M^2 := by
  have h := zri p hp b hinj Q hQ hb q hq hcop L a ha f M hM hf
  have hqR : (0 : ℝ)<q := Nat.cast_pos.mpr hq
  have hLR : (0 : ℝ)<L := Nat.cast_pos.mpr hL
  have hK : (q : ℝ)*(L/q+1 : ℕ) ≤ (3/2 : ℝ)*L := by
    push_cast
    have hd : ((L/q : ℕ) : ℝ) ≤ (L : ℝ)/q := Nat.cast_div_le
    have hh := mul_le_mul_of_nonneg_left hd (le_of_lt hqR)
    rw [mul_div_cancel₀ _ (ne_of_gt hqR)] at hh
    nlinarith
  have hQB : (q : ℝ)*((L/q+1 : ℕ)+(Q : ℝ)^4/2) ≤ 2*L := by nlinarith
  have hprod : (q : ℝ)^2*((L/q+1 : ℕ)+(Q : ℝ)^4/2)*(L/q+1 : ℕ) ≤ 4*(L : ℝ)^2 := by
    have hh := mul_le_mul hQB hK (by positivity : (0 : ℝ)≤(q : ℝ)*(L/q+1 : ℕ)) (by positivity : (0 : ℝ)≤2*L)
    nlinarith
  have hconst : ((q : ℝ)/L)^2*((L/q+1 : ℕ)+(Q : ℝ)^4/2)*(L/q+1 : ℕ) ≤ 4 := by
    rw [show ((q : ℝ)/L)^2*((L/q+1 : ℕ)+(Q : ℝ)^4/2)*(L/q+1 : ℕ) =
      ((q : ℝ)^2*((L/q+1 : ℕ)+(Q : ℝ)^4/2)*(L/q+1 : ℕ))/(L : ℝ)^2 by ring]
    exact (div_le_iff₀ (sq_pos_of_pos hLR)).mpr hprod
  simp only [norm_mul, norm_div, Complex.norm_natCast, mul_pow, ← mul_sum]
  calc
    _ ≤ ((q : ℝ)/L)^2*(((L/q+1 : ℕ)+(Q : ℝ)^4/2)*(L/q+1 : ℕ)*M^2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ 4*M^2 := by nlinarith [mul_le_mul_of_nonneg_right hconst (sq_nonneg M)]
noncomputable def zbG [DecidableEq J] (L : ℕ) (f : ℕ → ℂ)
    (B : Finset J) (z a : zb p) : ℂ :=
  (L : ℂ)⁻¹*∑n∈range L, f n*zd (-(n : ℝ)*zad p a)*
    (zz p B (z-fun j => (n : ZMod (p j))) : ℂ)
omit [∀j, NeZero (p j)] in
lemma zrk [DecidableEq J] (L : ℕ) (f : ℕ → ℂ)
    (B : Finset J) (z a : zb p) :
    zbG p L f B z a=
      ∑S∈B.powerset, (-1 : ℂ)^(B\S).card*
        (((∏j∈S, p j : ℕ) : ℂ)/L)*
          (∑n∈range L, if ∀j∈S, (n : ZMod (p j))=z j then
            f n*zd (-(n : ℝ)*zad p a) else 0) := by
  classical
  unfold zbG
  simp_rw [zrf, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro S _
  apply sum_congr rfl; intro n _
  split_ifs
  · simp only [mul_one]; ring
  · simp only [mul_zero]
lemma zrl [DecidableEq J] {I : Type*} [Fintype I] [DecidableEq I]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (a : I → zb p) (hinj : Function.Injective a) (Q : ℕ) (hQ : 0 < Q)
    (ha : ∀i, zk p (a i) ≤ Q)
    (B : Finset J) (hB : ∏j∈B, p j ≤ Q)
    (hdis : ∀i, Disjoint B (zT p (a i))) (z : zb p)
    (L : ℕ) (hL : 0 < L) (hsmall : 2*(Q : ℝ) ≤ L)
    (hsmall' : (Q : ℝ)^5 ≤ L) (f : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀n<L, ‖f n‖ ≤ M) :
    (∑i, ‖zbG p L f B z (a i)‖^2) ≤ 4*M^2*4^B.card := by
  classical
  let v := fun (S : Finset J) (i : I) => (((∏j∈S, p j : ℕ) : ℂ)/L)*
    ∑n∈range L, if ∀j∈S, (n : ZMod (p j))=z j then
      f n*zd (-(n : ℝ)*zad p (a i)) else 0
  let sgn := fun S : Finset J => (-1 : ℂ)^(B\S).card
  have hv S (hS : S∈B.powerset) : (∑i, ‖v S i‖^2) ≤ (2*M)^2 := by
    have hSB := mem_powerset.mp hS
    have hq : 0 < ∏j∈S, p j := prod_pos fun j _ => Nat.pos_of_ne_zero (NeZero.ne (p j))
    have hqB : 0 < ∏j∈B, p j := prod_pos fun j _ => Nat.pos_of_ne_zero (NeZero.ne (p j))
    have hqQ : ∏j∈S, p j ≤ Q := (Nat.le_of_dvd hqB (prod_dvd_prod_of_subset S B p hSB)).trans hB
    have hqR : ((∏j∈S, p j : ℕ) : ℝ) ≤ Q := Nat.cast_le.mpr hqQ
    obtain ⟨b,hb,he⟩ := zjc p hp S z
    have hcp i : (∏j∈S,p j).Coprime (zk p (a i)) :=
      zrd p hp S (a i) ((hdis i).mono_left hSB)
    have h := zrj p hp a hinj Q hQ ha (∏j∈S,p j) hq hcp L hL
      (by linarith) (by nlinarith [mul_le_mul_of_nonneg_right hqR (pow_nonneg (Nat.cast_nonneg Q) 4)])
      b hb f M hM hf
    dsimp only [v]
    simp only [he]
    exact h.trans_eq (by ring)
  have hsgn S (_hS : S∈B.powerset) : ‖sgn S‖ ≤ 1 := by simp [sgn]
  have hh := zrg B.powerset v sgn (2*M) (by positivity) hsgn hv
  have he i : zbG p L f B z (a i)=∑S∈B.powerset, sgn S*v S i := by
    rw [zrk]
    apply sum_congr rfl; intro S _
    dsimp only [sgn,v]
    ring
  simp only [he]
  apply hh.trans_eq
  rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm B.card 2, pow_mul]
  ring
noncomputable def zaO [DecidableEq J] (W : Finset J)
    (z x : zb p) : zb p := fun j => if j∈W then z j else x j
omit [Fintype J] [∀j, NeZero (p j)] in
lemma zrm [DecidableEq J] (U W : Finset J) (z x : zb p) :
    zz p U (zaO p W z x)=
      zz p (U∩W) z*zz p (U\W) x := by
  classical
  have he : U=(U∩W)∪(U\W) := by rw [union_comm, sdiff_union_inter]
  conv_lhs => rw [he]
  rw [zz, prod_union (disjoint_sdiff_inter U W).symm]
  congr 1
  · apply prod_congr rfl; intro j hj
    simp only [zaO, (mem_inter.mp hj).2, ite_true]
  · apply prod_congr rfl; intro j hj
    simp only [zaO, (mem_sdiff.mp hj).2, ite_false]
omit [Fintype J] [∀j, NeZero (p j)] in
lemma zjd [DecidableEq J] (W : Finset J) (z x t : zb p) :
    zaO p W z x-t=zaO p W (z-t) (x-t) := by
  ext j
  by_cases hj : j∈W <;> simp [zaO, hj]
noncomputable def zah [DecidableEq J] (L : ℕ) (f : ℕ → ℝ)
    (U : Finset J) (z : zb p) : ℝ :=
  (L : ℝ)⁻¹*∑n∈range L, f n*zz p U (z-fun j => (n : ZMod (p j)))
lemma zgv [DecidableEq J] (L : ℕ) (f : ℕ → ℝ)
    (U W : Finset J) (z x : zb p) :
    (zah p L f U (zaO p W z x) : ℂ)=
      zaR p (fun a => if zT p a=U\W then
        zbG p L (fun n => (f n : ℂ)) (U∩W) z a else 0) x := by
  classical
  have he (n : ℕ) : (zz p U (zaO p W z x-fun j => (n : ZMod (p j))) : ℂ)=
      (zz p (U∩W) (z-fun j => (n : ZMod (p j))) : ℂ)*
        ∑a∈univ.filter (fun a => zT p a=U\W),
          zq p a x*conj (zd ((n : ℝ)*zad p a)) := by
    rw [zjd, zrm, Complex.ofReal_mul,
      zra p (U\W)]
    simp only [zja, zfu]
  simp only [zah, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, he]
  simp only [zaR, zbG, ite_mul, zero_mul]
  rw [← sum_filter]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sum_mul]
  apply sum_congr rfl; intro n _
  rw [show zd (-(n : ℝ)*zad p a)=
      conj (zd ((n : ℝ)*zad p a)) by rw [neg_mul, zcU]]
  ring
lemma zrn [DecidableEq J] (L : ℕ) (f : ℕ → ℝ)
    (U W : Finset J) (z : zb p) :
    (𝔼 x, zah p L f U (zaO p W z x)^2)=
      ∑a∈univ.filter (fun a => zT p a=U\W),
        ‖zbG p L (fun n => (f n : ℂ)) (U∩W) z a‖^2 := by
  classical
  have hh := zjb p (fun a => if zT p a=U\W then
    zbG p L (fun n => (f n : ℂ)) (U∩W) z a else 0)
  simp_rw [← zgv p L f U W z, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hh
  rw [sum_filter]
  convert hh using 1
  apply sum_congr rfl
  intro a _
  split_ifs <;> simp
lemma zro [DecidableEq J]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (F : Finset (Finset J)) (W B : Finset J)
    (hF : ∀U∈F, U∩W=B) (Q : ℕ) (hQ : 0 < Q)
    (hden : ∀U∈F, ∏j∈U, p j ≤ Q) (z : zb p)
    (L : ℕ) (hL : 0 < L) (hsmall : 2*(Q : ℝ) ≤ L)
    (hsmall' : (Q : ℝ)^5 ≤ L) (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀n<L, |f n| ≤ M) :
    (∑U∈F, 𝔼 x, zah p L f U (zaO p W z x)^2) ≤
      4*M^2*4^B.card := by
  classical
  by_cases hne : F.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
    positivity
  obtain ⟨U₀,hU₀⟩ := hne
  have hBU : B⊆U₀ := (hF U₀ hU₀) ▸ inter_subset_left
  have hB : ∏j∈B, p j ≤ Q :=
    (prod_le_prod_of_subset_of_one_le hBU (fun _ _ => Nat.zero_le _)
      (fun j _ _ => Nat.pos_of_ne_zero (NeZero.ne (p j)))).trans (hden U₀ hU₀)
  let T := fun U : Finset J => univ.filter (fun a : zb p => zT p a=U\W)
  let Ω := F.biUnion T
  have memO (a : Ω) : ∃U∈F, zT p a.val=U\W := by
    obtain ⟨U,hU,ha⟩ := mem_biUnion.mp a.property
    exact ⟨U,hU,(mem_filter.mp ha).2⟩
  have ha (a : Ω) : zk p a.val ≤ Q := by
    obtain ⟨U,hU,he⟩ := memO a
    unfold zk
    rw [he]
    exact (prod_le_prod_of_subset_of_one_le sdiff_subset (fun _ _ => Nat.zero_le _)
      (fun j _ _ => Nat.pos_of_ne_zero (NeZero.ne (p j)))).trans (hden U hU)
  have hdis (a : Ω) : Disjoint B (zT p a.val) := by
    obtain ⟨U,hU,he⟩ := memO a
    rw [← hF U hU, he]
    exact (disjoint_sdiff_inter U W).symm
  have hpair : (↑F : Set (Finset J)).PairwiseDisjoint T := by
    intro U hU V hV hUV
    apply disjoint_left.mpr
    intro a ha hb
    have hUV' : U\W=V\W := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
    apply hUV
    calc
      U = (U\W)∪(U∩W) := (sdiff_union_inter U W).symm
      _ = (V\W)∪(V∩W) := by rw [hUV', hF U hU, hF V hV]
      _ = V := sdiff_union_inter V W
  have hh := zrl p hp (fun a : Ω => a.val) Subtype.val_injective Q hQ ha
    B hB hdis z L hL hsmall hsmall' (fun n => (f n : ℂ)) M hM
    (fun n hn => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf n hn)
  rw [sum_coe_sort Ω (fun a => ‖zbG p L (fun n => (f n : ℂ)) B z a‖^2)] at hh
  calc
    _ = ∑U∈F, ∑a∈T U, ‖zbG p L (fun n => (f n : ℂ)) B z a‖^2 := by
      apply sum_congr rfl; intro U hU
      rw [zrn, hF U hU]
    _ = ∑a∈Ω, ‖zbG p L (fun n => (f n : ℂ)) B z a‖^2 := (sum_biUnion hpair).symm
    _ ≤ _ := hh
lemma zrp [DecidableEq J]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (F : Finset (Finset J)) (Q : ℕ) (hQ : 0 < Q)
    (hden : ∀U∈F, ∏j∈U, p j ≤ Q)
    (L : ℕ) (hL : 0 < L) (hsmall : 2*(Q : ℝ) ≤ L)
    (hsmall' : (Q : ℝ)^5 ≤ L) (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀n<L, |f n| ≤ M) (W : Finset J) (z : zb p) :
    (𝔼 x, ∑U∈F, zah p L f U (zaO p W z x)^2) ≤
      4*M^2*5^W.card := by
  classical
  rw [expect_sum_comm]
  have hmap : ∀U∈F, U∩W∈W.powerset := fun U _ => mem_powerset.mpr inter_subset_right
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑B∈W.powerset, 4*M^2*4^B.card := by
      apply sum_le_sum; intro B _
      exact zro p hp (F.filter (fun U => U∩W=B)) W B
        (fun _ hU => (mem_filter.mp hU).2) Q hQ
        (fun U hU => hden U (mem_filter.mp hU).1) z L hL hsmall hsmall' f M hM hf
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simpa only [one_pow, mul_one, show (4:ℝ)+1=5 by norm_num] using
        sum_pow_mul_eq_add_pow (4:ℝ) 1 W
omit [Fintype J] in
lemma zrq (j : J) (c : ZMod (p j)) :
    (𝔼 t : ZMod (p j), zbc (p j) (t-c))=0 := by
  classical
  have he (t : ZMod (p j)) : zbc (p j) (t-c)=
      (if t=c then (p j : ℝ) else 0)-1 := by simp [zbc, sub_eq_zero]
  simp only [he, expect_eq_sum_div_card]
  simp [ZMod.card]
omit [Fintype J] in
lemma zje [DecidableEq J] (U : Finset J) (j : J) (hj : j∈U)
    (x c : zb p) :
    (𝔼 t : ZMod (p j), zz p U (Function.update x j t-c))=0 := by
  classical
  have he (t : ZMod (p j)) : zz p U (Function.update x j t-c)=
      zbc (p j) (t-c j)*zz p (U.erase j) (x-c) := by
    rw [zz, ← mul_prod_erase U (fun a => zbc (p a) ((Function.update x j t-c) a)) hj]
    simp only [Pi.sub_apply, Function.update_self]
    congr 1
    apply prod_congr rfl
    intro a ha
    rw [Function.update_of_ne (mem_erase.mp ha).1]
    rfl
  simp only [he, ← expect_mul, zrq, zero_mul]
omit [Fintype J] [∀j, NeZero (p j)] in
lemma zjf [DecidableEq J] (U : Finset J) (j : J) (hj : j∉U)
    (x c : zb p) (t : ZMod (p j)) :
    zz p U (Function.update x j t-c)=zz p U (x-c) := by
  apply prod_congr rfl
  intro a ha
  have haj : a≠j := fun h => hj (h ▸ ha)
  simp only [Pi.sub_apply, Function.update_of_ne haj]
omit [Fintype J] in
lemma zgw [DecidableEq J] (L : ℕ) (f : ℕ → ℝ) (U : Finset J) :
    zak U (zah p L f U) := by
  constructor
  · intro j hj x
    simp only [zah, ← mul_expect, expect_sum_comm, zje p U j hj,
      mul_zero, sum_const_zero]
  · intro j hj x t
    simp only [zah, zjf p U j hj]
lemma zrr [DecidableEq J]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (F : Finset (Finset J)) (Q : ℕ) (hQ : 0 < Q)
    (hden : ∀U∈F, ∏j∈U, p j ≤ Q)
    (L : ℕ) (hL : 0 < L) (hsmall : 2*(Q : ℝ) ≤ L)
    (hsmall' : (Q : ℝ)^5 ≤ L) (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀n<L, |f n| ≤ M) (k : ℕ) (hk : ∀U∈F, U.card ≤ k)
    (r : ℕ) (hr : 1 ≤ r) :
    (𝔼 x, (∑U∈F, zah p L f U x)^(2*r)) ≤
      (((4:ℝ)*(2:ℝ)^(2*r))^k)^r*(4*M^2*5^(r*k))^r := by
  classical
  apply (zqH F (zah p L f) (fun U _ => zgw p L f U)
    k hk r hr).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he x : (∑U∈F, zah p L f U x^2) = ∑U : F, zah p L f U.val x^2 :=
    (sum_coe_sort F _).symm
  simp only [he]
  apply zqL (fun U : F => U.val) (fun U => zah p L f U.val)
    (fun U x y hxy => ziL U.val _ (zgw p L f U.val) x y hxy)
    k (fun U => hk U.val U.property) (4*M^2) 5 (by positivity) (by norm_num)
  intro W x
  have h := zrp p hp F Q hQ hden L hL hsmall hsmall' f M hM hf W x
  have hh (y : zb p) : zaO p W x y =
      zD (fun j => decide (j∈W)) x y := by
    ext j
    simp [zaO, zD]
  simp_rw [hh] at h
  have hsum (y : zb p) :
      (∑U∈F, zah p L f U (zD (fun j => decide (j∈W)) x y)^2)=
      ∑U : F, zah p L f U.val (zD (fun j => decide (j∈W)) x y)^2 :=
    (sum_coe_sort F _).symm
  simp_rw [hsum] at h
  exact h
lemma zrs {I : Type*} [DecidableEq I]
    (U : Finset I) (p : I → ℕ) (hinj : Set.InjOn p (↑U : Set I))
    (hp : ∀i∈U, 1≤p i) (A : ℝ) (hA : 1≤A) (ε : ℝ) (hε : 0≤ε)
    (T : ℕ) (hT : ∀n : ℕ, T≤n → A≤(n : ℝ)^ε) :
    A^U.card ≤ A^T * (∏i∈U, (p i : ℝ))^ε := by
  classical
  let B := U.filter (fun i => p i<T)
  have hB : Set.InjOn p (↑B : Set I) := hinj.mono (filter_subset _ _)
  have hb : B.card≤T := by
    rw [← card_image_of_injOn hB]
    apply (card_le_card (show B.image p⊆range T from ?_)).trans_eq (card_range T)
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (mem_filter.mp hi).2
  have hpart : U.card=B.card+(U\B).card := by
    rw [card_sdiff_of_subset (filter_subset _ _)]
    exact (Nat.add_sub_of_le (card_le_card (filter_subset _ _))).symm
  calc
    A^U.card = A^B.card * A^(U\B).card := by rw [hpart,pow_add]
    _ ≤ A^T * ∏i∈U\B, (p i : ℝ)^ε := by
      apply mul_le_mul (pow_le_pow_right₀ hA hb) _ (by positivity) (by positivity)
      rw [← prod_const]
      apply prod_le_prod
      · intro i _; linarith
      · intro i hi
        apply hT
        have hni := (mem_sdiff.mp hi).2
        have hui := (mem_sdiff.mp hi).1
        have hn : ¬p i<T := by simpa only [B,mem_filter,hui,true_and] using hni
        omega
    _ ≤ A^T * ∏i∈U, (p i : ℝ)^ε := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply prod_le_prod_of_subset_of_one_le sdiff_subset
      · intro i hi; positivity
      · intro i hi _
        exact Real.one_le_rpow (by exact_mod_cast hp i hi) hε
    _ = _ := by rw [Real.finsetProd_rpow]; intro i _; positivity
lemma zrt (A ε : ℝ) (hε : 0<ε) :
    ∃ T : ℕ, ∀n : ℕ, T≤n → A≤(n : ℝ)^ε := by
  have ht := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop A))
lemma zru [DecidableEq J]
    (hp : Pairwise fun i j => (p i).Coprime (p j)) (hinj : Function.Injective p)
    (F : Finset (Finset J)) (Q : ℕ) (hQ : 0 < Q)
    (hden : ∀U∈F, ∏j∈U, p j ≤ Q)
    (L : ℕ) (hL : 0 < L) (hsmall : 2*(Q : ℝ) ≤ L)
    (hsmall' : (Q : ℝ)^5 ≤ L) (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀n<L, |f n| ≤ M) (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 ≤ ε)
    (T : ℕ) (hT : ∀n : ℕ, T≤n → (4:ℝ)*2^(2*r)*5^r≤(n : ℝ)^(2*ε)) :
    (𝔼 x, (∑U∈F, zah p L f U x)^(2*r)) ≤
      (2*M*((4:ℝ)*2^(2*r)*5^r)^T*(Q : ℝ)^ε)^(2*r) := by
  classical
  let A : ℝ := 4*2^(2*r)*5^r
  have hA : 1≤A := by
    dsimp [A]
    have htwo : (1 : ℝ)≤2^(2*r) := one_le_pow₀ (by norm_num)
    have hfive : (1 : ℝ)≤5^r := one_le_pow₀ (by norm_num)
    nlinarith
  by_cases hF : F.Nonempty
  · obtain ⟨U,hU,hk⟩ := exists_mem_eq_sup F hF Finset.card
    let k := F.sup Finset.card
    have hcard : ∀U∈F, U.card ≤ k := fun U hU => le_sup hU
    have hb : A^k ≤ A^T*(Q : ℝ)^(2*ε) := by
      rw [show k=U.card from hk]
      apply (zrs U p hinj.injOn (fun i _ => Nat.one_le_iff_ne_zero.mpr (NeZero.ne (p i)))
        A hA (2*ε) (by positivity) T hT).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact_mod_cast hden U hU
    have hh := zrr p hp F Q hQ hden L hL hsmall hsmall' f M hM hf k hcard r hr
    have hc : A^T ≤ (A^T)^2 := by nlinarith [one_le_pow₀ hA (n:=T)]
    calc
      _ ≤ (((4:ℝ)*2^(2*r))^k)^r*(4*M^2*5^(r*k))^r := hh
      _ = (2*M)^(2*r)*(A^k)^r := by
        dsimp [A]
        rw [show (4:ℝ)=2^2 by norm_num]
        simp only [mul_pow, ← pow_mul, Nat.mul_assoc]
        ring
      _ ≤ (2*M)^(2*r)*((A^T)^2*(Q : ℝ)^(2*ε))^r := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        exact hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))
      _ = _ := by
        change _=(2*M*A^T*(Q : ℝ)^ε)^(2*r)
        have hqr : (Q : ℝ)^(2*ε)=((Q : ℝ)^ε)^2 := by
          rw [←Real.rpow_natCast ((Q : ℝ)^ε) 2,
            ←Real.rpow_mul (by positivity : 0≤(Q : ℝ))]
          congr 1
          norm_num
          ring
        rw [hqr]
        simp only [mul_pow, ←pow_mul]
        ring
  · simp only [not_nonempty_iff_eq_empty.mp hF,sum_empty,zero_pow (by omega : 2*r≠0),
      Fintype.expect_const]
    positivity
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
lemma zdX {E : Type*} [AddCommMonoid E] (f : ℕ → E) (D L : ℕ) (hD : 0<D) :
    (∑n∈range (D*L), f n)=∑j∈range D, ∑t∈range L, f (j+D*t) := by
  classical
  rw [← sum_product' (range D) (range L) (fun j t => f (j+D*t))]
  symm
  apply sum_bij (fun x _ => x.1+D*x.2)
  · intro x hx
    obtain ⟨hj,ht⟩ := mem_product.mp hx
    simp only [mem_range] at hj ht ⊢
    nlinarith
  · intro x hx y hy he
    obtain ⟨hxj,hxt⟩ := mem_product.mp hx
    obtain ⟨hyj,hyt⟩ := mem_product.mp hy
    have hj : x.1=y.1 := by
      have hh := congrArg (fun n => n%D) he
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hxj),
        Nat.mod_eq_of_lt (mem_range.mp hyj)] using hh
    have ht : x.2=y.2 := by rw [hj] at he; exact (Nat.mul_left_cancel hD (Nat.add_left_cancel he))
    exact Prod.ext hj ht
  · intro n hn
    refine ⟨(n%D,n/D), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt n hD),mem_range.mpr ?_⟩,
      Nat.mod_add_div n D⟩
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    simpa only [mul_comm] using mem_range.mp hn
  · intro x _; rfl
lemma zrv {E : Type*} [AddCommMonoid E] (f : ℕ → E)
    (N D L a : ℕ) (hD : 0<D) (ha : a<D) (hNL : N≤D^2*L)
    (hf : ∀n, N≤n → f n=0) :
    (∑n∈range N, if n%D=a then f n else 0)=
      ∑j∈range D, ∑t∈range L, f (a+D*j+D^2*t) := by
  classical
  have hpad : (∑n∈range N, if n%D=a then f n else 0)=
      ∑n∈range (D^2*L), if n%D=a then f n else 0 := by
    apply sum_subset (range_mono hNL)
    intro n hn hnN
    rw [hf n (by simpa only [mem_range,not_lt] using hnN)]
    split_ifs <;> rfl
  rw [hpad,show D^2*L=D*(D*L) by ring,zdX _ D (D*L) hD]
  simp only [Nat.add_mul_mod_self_left]
  have hsel : (∑j∈range D, ∑t∈range (D*L), if j%D=a then f (j+D*t) else 0)=
      ∑t∈range (D*L), f (a+D*t) := by
    simp_rw [sum_ite_irrel,sum_const_zero]
    rw [sum_eq_single a]
    · rw [Nat.mod_eq_of_lt ha,if_pos rfl]
    · intro j hj hja
      rw [Nat.mod_eq_of_lt (mem_range.mp hj),if_neg hja]
    · intro h; exact (h (mem_range.mpr ha)).elim
  rw [hsel,zdX _ D L hD]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  congr 1
  ring
end SquareDifference
namespace SquareDifference
open Finset
section Fiber
variable {J : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J]
  (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
omit [Fintype J] [DecidableEq J] [∀j,NeZero (p j)] in
lemma zrw (j : J) (x : ZMod (p j)) :
    zbc (p j) x+1=if x=0 then (p j : ℝ) else 0 := by
  unfold zbc
  split_ifs <;> ring
omit [∀j,NeZero (p j)] in
lemma zrx (B : Finset J) (z : zb p) :
    (∑W∈B.powerset,zz p W z)=
      if ∀j∈B,z j=0 then (∏j∈B,p j : ℝ) else 0 := by
  classical
  have he : (∑W∈B.powerset,zz p W z)=∏j∈B,(zbc (p j) (z j)+1) := by
    simpa only [zz,prod_const_one,mul_one] using
      (prod_add (fun j => zbc (p j) (z j)) (fun _ => (1:ℝ)) B).symm
  rw [he]
  simp only [zrw]
  by_cases h : ∀j∈B,z j=0
  · rw [if_pos h]
    exact prod_congr rfl (fun j hj => if_pos (h j hj))
  · rw [if_neg h]
    push Not at h
    obtain ⟨j,hj,hz⟩ := h
    exact prod_eq_zero hj (if_neg hz)
omit [Fintype J] [∀j,NeZero (p j)] in
lemma zry (U W : Finset J) (hUW : Disjoint U W) (z : zb p) :
    zz p (U∪W) z=zz p U z*zz p W z := by
  exact prod_union hUW
lemma zrz {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (U B : Finset J) (hUB : Disjoint U B) (z x : zb p) :
    (∑W∈B.powerset,zz p (U∪W) (zaO p B z x))=
      zz p U x*(if ∀j∈B,z j=0 then (∏j∈B,p j : ℝ) else 0) := by
  have he (W : Finset J) (hW : W∈B.powerset) :
      zz p (U∪W) (zaO p B z x)=zz p U x*zz p W z := by
    have hWB := mem_powerset.mp hW
    rw [zry p U W (hUB.mono_right hWB)]
    congr 1
    · apply prod_congr rfl
      intro j hj
      simp only [zaO,if_neg (disjoint_left.mp hUB hj)]
    · apply prod_congr rfl
      intro j hj
      simp only [zaO,if_pos (hWB hj)]
  rw [sum_congr rfl he,← mul_sum,zrx]
lemma zrA (L : ℕ) (f : ℕ → ℝ) (U B : Finset J)
    (hUB : Disjoint U B) (z x : zb p) :
    (∑W∈B.powerset,zah p L f (U∪W) (zaO p B z x))=
      ((∏j∈B,p j : ℝ)/(L : ℝ))*∑n∈range L,
        if ∀j∈B,(n : ZMod (p j))=z j then
          f n*zz p U (x-fun j => (n : ZMod (p j))) else 0 := by
  simp only [zah,← mul_sum]
  rw [sum_comm]
  have he (n : ℕ) : (∑W∈B.powerset,f n*zz p (U∪W)
      (zaO p B z x-fun j => (n : ZMod (p j))))=
      (∏j∈B,p j : ℝ)*(if ∀j∈B,(n : ZMod (p j))=z j then
        f n*zz p U (x-fun j => (n : ZMod (p j))) else 0) := by
    rw [← mul_sum,zjd,zrz p U B hUB]
    simp only [Pi.sub_apply,sub_eq_zero,eq_comm (a:=z _) ]
    split_ifs <;> ring
  simp_rw [he]
  rw [← mul_sum]
  ring
lemma zrB {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (j : J) (u : (ZMod (p j))ˣ) (x : ZMod (p j)) :
    zbc (p j) ((u : ZMod (p j))*x)=zbc (p j) x := by
  unfold zbc
  simp only [Units.mul_right_eq_zero]
lemma zrC (U : Finset J) (u : ∀j,(ZMod (p j))ˣ)
    (z c t : zb p) :
    zz p U (z-(fun j => c j+(u j : ZMod (p j))*t j))=
      zz p U (fun j => ((u j)⁻¹ : (ZMod (p j))ˣ)*(z j-c j)-t j) := by
  apply prod_congr rfl
  intro j hj
  have he : z j-(c j+(u j : ZMod (p j))*t j)=
      (u j : ZMod (p j))*(((u j)⁻¹ : (ZMod (p j))ˣ)*(z j-c j)-t j) := by
    rw [mul_sub,← mul_assoc,Units.mul_inv,one_mul]
    ring
  change zbc (p j) (z j-(c j+(u j : ZMod (p j))*t j))=_
  rw [he,zrB]
end Fiber
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open Finset
section FrozenAnalysis
variable {J : Type*} [instFintypeJ : Fintype J] [DecidableEq J]
  {X : J → Type*} [instFintypeXj : ∀j,Fintype (X j)] [instNonemptyXj : ∀j,Nonempty (X j)] [instDecidableEqXj : ∀j,DecidableEq (X j)]
noncomputable def zs (B : Finset J) (z x : ∀j,X j) : ∀j,X j :=
  fun j => if j∈B then z j else x j
lemma zjg {J : Type*}
    [Fintype J]
    [DecidableEq J]
    {X : J → Type*}
    [(j : J) → Fintype (X j)]
    [∀ (j : J), Nonempty (X j)]
    [(j : J) → DecidableEq (X j)] (B : Finset J) (z x : ∀j,X j) (j : J) (hj : j∉B) (t : X j) :
    zs B z (Function.update x j t)=Function.update (zs B z x) j t := by
  ext i
  by_cases hi : i=j
  · subst i; simp [zs,hj]
  · simp [zs,hi]
lemma zrD {J : Type*}
    [Fintype J]
    [DecidableEq J]
    {X : J → Type*}
    [(j : J) → Fintype (X j)]
    [∀ (j : J), Nonempty (X j)]
    [(j : J) → DecidableEq (X j)] (B : Finset J) (z x : ∀j,X j) (j : J) (hj : j∈B) (t : X j) :
    zs B z (Function.update x j t)=zs B z x := by
  ext i
  by_cases hi : i=j
  · subst i; simp [zs,hj]
  · simp [zs,hi]
lemma zak.zrE (U B : Finset J) (f : (∀j,X j) → ℝ) (hf : zak U f)
    (z : ∀j,X j) : zak (U\B) (fun x => f (zs B z x)) := by
  constructor
  · intro j hj x
    rw [mem_sdiff] at hj
    simp only [zjg B z x j hj.2]
    exact hf.1 j hj.1 _
  · intro j hj x t
    change f (zs B z (Function.update x j t))=f (zs B z x)
    by_cases hjB : j∈B
    · rw [zrD B z x j hjB t]
    · rw [zjg B z x j hjB t]
      exact hf.2 j (fun h => hj (mem_sdiff.mpr ⟨h,hjB⟩)) _ t
lemma zak.finset_sum {J : Type*}
    [Fintype J]
    [DecidableEq J]
    {X : J → Type*}
    [(j : J) → Fintype (X j)]
    [∀ (j : J), Nonempty (X j)]
    [(j : J) → DecidableEq (X j)] {I : Type*} (s : Finset I) (U : Finset J)
    (f : I → (∀j,X j) → ℝ) (hf : ∀i∈s,zak U (f i)) :
    zak U (fun x => ∑i∈s,f i x) := by
  constructor
  · intro j hj x
    rw [expect_sum_comm]
    exact sum_eq_zero (fun i hi => (hf i hi).1 j hj x)
  · intro j hj x t
    exact sum_congr rfl (fun i hi => (hf i hi).2 j hj x t)
lemma zrF {J : Type*}
    [Fintype J]
    [DecidableEq J]
    {X : J → Type*}
    [(j : J) → Fintype (X j)]
    [∀ (j : J), Nonempty (X j)]
    [(j : J) → DecidableEq (X j)] (F : (∀j,X j) → ℝ) (hF : ∀x,0≤F x) (j : J) (t : X j) :
    (𝔼 x,F (Function.update x j t))≤(Fintype.card (X j) : ℝ)*(𝔼 x,F x) := by
  have hc : (Fintype.card (X j) : ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ 𝔼 x,(Fintype.card (X j) : ℝ)*(𝔼 u : X j,F (Function.update x j u)) := by
      apply expect_le_expect
      intro x _
      rw [expect_eq_sum_div_card,card_univ,mul_div_cancel₀ _ hc]
      exact single_le_sum (fun u _ => hF _) (mem_univ t)
    _ = _ := by rw [← mul_expect,zdU]
lemma zjh (F : (∀j,X j) → ℝ) (hF : ∀x,0≤F x) (B : Finset J) (z : ∀j,X j) :
    (𝔼 x,F (zs B z x))≤(∏j∈B,(Fintype.card (X j) : ℝ))*(𝔼 x,F x) := by
  induction B using Finset.induction_on with
  | empty =>
    have he (x : ∀j,X j) : zs ∅ z x=x := by ext j; simp [zs]
    simp only [he,prod_empty,one_mul,le_refl]
  | @insert j B hj ih =>
    have he (x : ∀j,X j) : zs (insert j B) z x=
        zs B z (Function.update x j (z j)) := by
      ext i
      by_cases hi : i=j
      · subst i; simp [zs,hj]
      · simp [zs,hi]
    simp_rw [he]
    apply (zrF (fun x => F (zs B z x)) (fun x => hF _) j (z j)).trans
    rw [prod_insert hj,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
end FrozenAnalysis
lemma zrG {J I V : Type*} [Fintype J] [DecidableEq J]
    [DecidableEq I] [Fintype V] [DecidableEq V]
    (p : J → ℕ) [∀j,Fact (p j).Prime]
    (L : ∀j,((V → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀j F,(∀z,0≤F z) → 0≤L j F)
    (hmarg : ∀j v (f : ZMod (p j) → ℝ),L j (fun z => f (z v))=𝔼 x,f x)
    (v : V)
    (hmix : ∀j (f : ZMod (p j) → ℝ),(𝔼 x,f x)=0 →
      zB (zH (L j) (Equiv.funSplitAt v _)) f≤
        (p j : ℝ)^(-(1:ℝ)/32)*(𝔼 x,f x^2))
    (s : Finset I) (σ : I → Finset J) (f : I → (∀j,ZMod (p j)) → ℝ)
    (hf : ∀i∈s,zak (σ i) (f i)) (T : ℝ) (hT : 0<T)
    (hden : ∀i∈s,T≤(∏j∈σ i,p j : ℝ)) :
    zB (zH (zm L) (Equiv.funSplitAt v _)) (fun x => ∑i∈s,f i x)≤
      T^(-(1:ℝ)/32)*(𝔼 x,(∑i∈s,f i x)^2) := by
  let g (U : Finset J) (x : ∀j,ZMod (p j)) := ∑i∈s.filter (fun i => σ i=U),f i x
  have hg (U : Finset J) (_hU : U∈s.image σ) : zak U (g U) := by
    apply zak.finset_sum
    intro i hi
    obtain ⟨his,hiU⟩ := mem_filter.mp hi
    simpa only [← hiU] using hf i his
  have he (x : ∀j,ZMod (p j)) : (∑U∈s.image σ,g U x)=∑i∈s,f i x := by
    exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem σ hi) (fun i => f i x)
  have hh := ziH p L hL hmarg v hmix (s.image σ) g hg T hT
    (fun U hU => by obtain ⟨i,hi,rfl⟩ := mem_image.mp hU; exact hden i hi)
  simpa only [he] using hh
end SquareDifference
namespace SquareDifference
open Finset
lemma zji {V X : Type*} [Fintype V] [DecidableEq V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (v : V) (F : V → X → ℝ) :
    zj L F=L (fun z => F v (z v)*∏w : {w : V // w≠v},F w (z w)) := by
  unfold zj
  congr 1; funext z
  rw [prod_eq_mul_prod_sdiff_singleton v _ (by simp)]
  congr 1
  exact prod_subtype (univ\{v}) (by intro w; simp) _
lemma zrH {V X : Type*} [Fintype V] [DecidableEq V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (v : V) (F : V → X → ℝ) (f g : X → ℝ) :
    zj L (Function.update F v f)-zj L (Function.update F v g)=
      L (fun z => (f (z v)-g (z v))*∏w : {w : V // w≠v},F w (z w)) := by
  rw [zji L v,zji L v,←map_sub]
  congr 1; funext z
  have hf (w : {w : V // w≠v}) : Function.update F v f (w:V)=F w := Function.update_of_ne w.property _ _
  have hg (w : {w : V // w≠v}) : Function.update F v g (w:V)=F w := Function.update_of_ne w.property _ _
  simp only [Function.update_self,hf,hg,Pi.sub_apply,sub_mul]
lemma zrI {V X : Type*} [Fintype V] [DecidableEq V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (F G : V → X → ℝ) (E : V → ℝ)
    (hslot : ∀v (A : V → X → ℝ),(∀w,A w=F w ∨ A w=G w) →
      |L (fun z => (F v (z v)-G v (z v))*∏w : {w : V // w≠v},A w (z w))|≤E v) :
    |zj L F-zj L G|≤∑v,E v := by
  have hb (S : Finset V) :
      |zj L (fun v => if v∈S then F v else G v)-zj L G|≤∑v∈S,E v := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      let A : V → X → ℝ := fun w => if w∈S then F w else G w
      have hA : ∀w,A w=F w ∨ A w=G w := by
        intro w
        dsimp [A]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hins : (fun w => if w∈insert v S then F w else G w)=Function.update A v (F v) := by
        funext w; by_cases hw : w=v
        · subst w; simp
        · simp [hw,A]
      have hbase : A=Function.update A v (G v) := by
        funext w; by_cases hw : w=v
        · subst w; simp [A,hv]
        · simp [hw]
      have hd : |zj L (fun w => if w∈insert v S then F w else G w)-
          zj L A|≤E v := by
        rw [hins]
        calc
          _ = |zj L (Function.update A v (F v))-
              zj L (Function.update A v (G v))| :=
            congrArg (fun t => |zj L (Function.update A v (F v))-t|)
              (congrArg (zj L) hbase)
          _ ≤ E v := by rw [zrH]; exact hslot v A hA
      rw [sum_insert hv]
      exact (abs_sub_le _ (zj L A) _).trans (add_le_add hd ih)
  simpa using hb univ
lemma zrJ {V X : Type*} [Fintype V] [Nonempty V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) : zP L (0 : X → ℝ)=0 := by
  have hn : Fintype.card V≠0 := Fintype.card_ne_zero
  unfold zP zv zj
  have he : (fun _z : V → X => ∏ _v : V, (0:ℝ))=(0 : (V → X) → ℝ) := by
    funext z; simp [hn]
  simp only [Pi.zero_apply,he,map_zero]
  exact Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hn))
lemma zrK {V X : Type*} [Fintype V] [Nonempty V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hd : ∀g,0≤zv L g)
    (c : ℝ) (hc : 0≤c) (f : X → ℝ) : zP L (c • f)=c*zP L f := by
  unfold zP
  rw [zih,Real.mul_rpow (pow_nonneg hc _) (hd f)]
  congr 1
  rw [←Real.rpow_natCast_mul hc,mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),Real.rpow_one]
lemma zrL {V X I : Type*} [Fintype V] [Nonempty V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hd : ∀g,0≤zv L g)
    (hh : ∀A : V → X → ℝ,|zj L A|≤∏v,zP L (A v))
    (S : Finset I) (f : I → X → ℝ) : zP L (∑i∈S,f i)≤∑i∈S,zP L (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,zrJ,le_refl]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (zon L hd hh _ _).trans (add_le_add_right ih _)
lemma zjj {V X I : Type*} [Fintype V] [Nonempty V]
    [Fintype I] [Nonempty I]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hd : ∀g,0≤zv L g)
    (hh : ∀A : V → X → ℝ,|zj L A|≤∏v,zP L (A v))
    (f : I → X → ℝ) : zP L (fun x => 𝔼 i,f i x)≤𝔼 i,zP L (f i) := by
  have he : (fun x => 𝔼 i,f i x)=(Fintype.card I : ℝ)⁻¹ • ∑i,f i := by
    funext x
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,expect_eq_sum_div_card,card_univ,div_eq_inv_mul]
  rw [he,zrK L hd _ (by positivity),expect_eq_sum_div_card,card_univ,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (zrL L hd hh univ f) (by positivity)
end SquareDifference
namespace SquareDifference
open Finset
lemma zjk {V X : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] [Fintype X] [Nonempty X] [DecidableEq X]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hL : ∀F,(∀z,0≤F z) → 0≤L F)
    (F G : V → X → ℝ) (H q M : ℝ) (hH : 0<H) (hq : 0≤q) (hM : 0≤M)
    (henergy : ∀v,zB (zH L (Equiv.funSplitAt v X)) (F v-G v)≤
      H^(-(1:ℝ)/32)*(q*M^2))
    (hm : ∀v w,L (fun z => |F w (z w)|^(2*Fintype.card {w : V // w≠v}))≤
        q*M^(2*Fintype.card {w : V // w≠v}) ∧
      L (fun z => |G w (z w)|^(2*Fintype.card {w : V // w≠v}))≤
        q*M^(2*Fintype.card {w : V // w≠v})) :
    |zj L F-zj L G|≤
      (Fintype.card V : ℝ)*H^(-(1:ℝ)/64)*q*M^(Fintype.card V) := by
  have hs (v : V) (A : V → X → ℝ) (hA : ∀w,A w=F w ∨ A w=G w) :
      |L (fun z => (F v (z v)-G v (z v))*∏w : {w : V // w≠v},A w (z w))|≤
        H^(-(1:ℝ)/64)*q*M^(Fintype.card V) := by
    obtain ⟨w,hw⟩ := exists_ne v
    let : Nonempty {w : V // w≠v} := ⟨⟨w,hw⟩⟩
    have hr : Fintype.card {w : V // w≠v}+1=Fintype.card V := by
      simp only [Fintype.card_subtype_compl,Fintype.card_unique]
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos)
    have hb := zqh v L hL (F v-G v) A
      (q*M^(2*Fintype.card {w : V // w≠v})) (fun w => by
        rcases hA w with h | h <;> rw [h]
        · exact (hm v w).1
        · exact (hm v w).2)
    have hc : (L (fun z => (F v (z v)-G v (z v))*∏w : {w : V // w≠v},A w (z w)))^2≤
        H^(-(1:ℝ)/32)*(q*M^2)*(q*M^(2*Fintype.card {w : V // w≠v})) :=
      hb.trans (mul_le_mul_of_nonneg_right (henergy v) (by positivity))
    have he : H^(-(1:ℝ)/32)*(q*M^2)*(q*M^(2*Fintype.card {w : V // w≠v}))=
        (H^(-(1:ℝ)/64)*q*M^(Fintype.card V))^2 := by
      rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hH.le]
      have hpow : M^2*M^(2*Fintype.card {w : V // w≠v})=(M^(Fintype.card V))^2 := by
        rw [←pow_add,←pow_mul]
        congr 1
        omega
      rw [show (-(1:ℝ)/64)*(2:ℕ)=-(1:ℝ)/32 by norm_num]
      calc
        _ = H^(-(1:ℝ)/32)*q^2*(M^2*M^(2*Fintype.card {w : V // w≠v})) := by ring
        _ = _ := by rw [hpow]
    rw [he] at hc
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hc)
  have ht := zrI L F G (fun _ => H^(-(1:ℝ)/64)*q*M^(Fintype.card V)) hs
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using ht
end SquareDifference
namespace LiftAnalysis
namespace SquareDifference
open Finset
lemma zjl (r : ℕ) (hr : 1≤r) (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ)
      [∀j,NeZero (p j)], (Pairwise fun i j => (p i).Coprime (p j)) → Function.Injective p →
      ∀(F : Finset (Finset J)) (Q : ℕ),0<Q → (∀U∈F,∏j∈U,p j≤Q) →
      ∀L : ℕ,0<L → 2*(Q : ℝ)≤L → (Q : ℝ)^5≤L →
      ∀(f : ℕ → ℝ) (M : ℝ),0≤M → (∀n<L,|f n|≤M) →
      (𝔼 x,(∑U∈F,zah p L f U x)^(2*r))≤(C*M*(Q : ℝ)^ε)^(2*r) := by
  obtain ⟨T,hT⟩ := zrt ((4:ℝ)*2^(2*r)*5^r) (2*ε) (by positivity)
  refine ⟨2*((4:ℝ)*2^(2*r)*5^r)^T,by positivity,?_⟩
  intro J _ _ p _ hp hinj F Q hQ hden L hL hs hs' f M hM hf
  convert zru p hp hinj F Q hQ hden L hL hs hs' f M hM hf r hr ε hε.le T hT using 1
  congr 1; ring
section ActualLift
variable {J : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
noncomputable def zcV (Q : ℕ) : Finset (Finset J) :=
  univ.filter (fun U => ∏j∈U,p j≤Q)
noncomputable def zjm (L Q : ℕ) (f : ℕ → ℝ) (x : zb p) : ℝ :=
  ∑U∈zcV p Q,zah p L f U x
noncomputable def zdp (B : Finset J) (H : ℕ) : Finset (Finset J) :=
  univ.filter (fun U => Disjoint U B ∧ ∏j∈U,p j≤H)
lemma zjn {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (U : Finset J) : 0<∏j∈U,p j :=
  prod_pos (fun _ _ => Nat.pos_of_ne_zero (NeZero.ne _))
lemma zrM {U W : Finset J} (h : U⊆W) : (∏j∈U,p j)≤∏j∈W,p j :=
  Nat.le_of_dvd (zjn p W) (prod_dvd_prod_of_subset U W p h)
lemma zrN {E : Type*} [AddCommMonoid E] (B : Finset J) (Q H : ℕ)
    (hHQ : H*(∏j∈B,p j)≤Q) (f : Finset J → E) :
    (∑T∈(zcV p Q).filter (fun T => ∏j∈T\B,p j≤H),f T)=
      ∑U∈zdp p B H,∑W∈B.powerset,f (U∪W) := by
  rw [←sum_product' (zdp p B H) B.powerset (fun U W => f (U∪W))]
  apply sum_bij (fun T _ => (T\B,T∩B))
  · intro T hT
    obtain ⟨_,hTH⟩ := mem_filter.mp hT
    apply mem_product.mpr
    refine ⟨?_,mem_powerset.mpr inter_subset_right⟩
    simp only [zdp,mem_filter,mem_univ,true_and]
    exact ⟨sdiff_disjoint,hTH⟩
  · intro T hT U hU he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp only at h1 h2
    have et : (T\B)∪(T∩B)=T := sdiff_union_inter T B
    have eu : (U\B)∪(U∩B)=U := sdiff_union_inter U B
    rw [←et,←eu,h1,h2]
  · rintro ⟨U,W⟩ hUW
    obtain ⟨hU,hW⟩ := mem_product.mp hUW
    obtain ⟨hUB,hUH⟩ : Disjoint U B ∧ ∏j∈U,p j≤H := by
      simpa only [zdp,mem_filter,mem_univ,true_and] using hU
    have hWB := mem_powerset.mp hW
    have hdiff : (U∪W)\B=U := by
      ext j; simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h,hB⟩; exact h.resolve_right (fun hW => hB (hWB hW))
      · intro hU; exact ⟨Or.inl hU,disjoint_left.mp hUB hU⟩
    have hinter : (U∪W)∩B=W := by
      ext j; simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h,hB⟩; exact h.resolve_left (fun hU => disjoint_left.mp hUB hU hB)
      · intro hW; exact ⟨Or.inr hW,hWB hW⟩
    refine ⟨U∪W,?_,Prod.ext hdiff hinter⟩
    simp only [mem_filter,zcV,mem_univ,true_and,hdiff]
    refine ⟨?_,hUH⟩
    rw [prod_union (hUB.mono_right hWB)]
    exact (Nat.mul_le_mul hUH (zrM p hWB)).trans hHQ
  · intro T _
    congr 1
    exact (sdiff_union_inter T B).symm
lemma zjo (L Q H : ℕ) (f : ℕ → ℝ) (B : Finset J)
    (hHQ : H*(∏j∈B,p j)≤Q) (z x : zb p) :
    (∑T∈(zcV p Q).filter (fun T => ∏j∈T\B,p j≤H),
      zah p L f T (zaO p B z x))=
      ((∏j∈B,p j : ℝ)/(L : ℝ))*∑U∈zdp p B H,∑n∈range L,
        if ∀j∈B,(n : ZMod (p j))=z j then
          f n*zz p U (x-fun j => (n : ZMod (p j))) else 0 := by
  rw [zrN p B Q H hHQ]
  simp only [mul_sum]
  apply sum_congr rfl
  intro U hU
  have hUB : Disjoint U B := (mem_filter.mp hU).2.1
  simpa only [mul_sum] using zrA p L f U B hUB z x
lemma zrO (U : Finset J) (u : ∀j,(ZMod (p j))ˣ)
    (D c t : ℕ) (hu : ∀j∈U,(u j : ZMod (p j))=(D : ZMod (p j))^2)
    (x : zb p) :
    zz p U (x-fun j => ((c+D^2*t : ℕ) : ZMod (p j)))=
      zz p U ((fun j => ((u j)⁻¹ : (ZMod (p j))ˣ)*(x j-(c : ZMod (p j))))-
        fun j => (t : ZMod (p j))) := by
  calc
    _ = zz p U (x-fun j => (c : ZMod (p j))+(u j : ZMod (p j))*(t : ZMod (p j))) := by
      apply prod_congr rfl
      intro j hj
      simp only [Pi.sub_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,hu j hj]
    _ = _ := zrC p U u x (fun j => (c : ZMod (p j))) (fun j => (t : ZMod (p j)))
lemma zrP (N D L a : ℕ) (hD : 0<D) (hL : 0<L) (ha : a<D)
    (hNL : N≤D^2*L) (f : ℕ → ℝ) (hf : ∀n,N≤n → f n=0)
    (U : Finset J) (u : ∀j,(ZMod (p j))ˣ)
    (hu : ∀j∈U,(u j : ZMod (p j))=(D : ZMod (p j))^2) (x : zb p) :
    ((D : ℝ)/(N : ℝ))*∑n∈range N,
      (if n%D=a then f n*zz p U (x-fun j => (n : ZMod (p j))) else 0)=
    ((D : ℝ)*(L : ℝ)/(N : ℝ))*∑j∈range D,
      zah p L (fun t => f (a+D*j+D^2*t)) U
        (fun k => ((u k)⁻¹ : (ZMod (p k))ˣ)*(x k-((a+D*j : ℕ) : ZMod (p k)))) := by
  rw [zrv (fun n => f n*zz p U (x-fun j => (n : ZMod (p j))))
    N D L a hD ha hNL (fun n hn => by rw [hf n hn,zero_mul])]
  simp only [zah,zrO p U u D _ _ hu,←mul_sum]
  have hL0 : (L : ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  field_simp
end ActualLift
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
section Projections
variable {J : Type*} [instFintypeJ : Fintype J] [DecidableEq J]
  {X : J → Type*} [∀j,Fintype (X j)] [instNonemptyXj : ∀j,Nonempty (X j)] [instDecidableEqXj : ∀j,DecidableEq (X j)]
lemma zak.zrQ {J : Type*}
    [Fintype J]
    [DecidableEq J]
    {X : J → Type*}
    [(j : J) → Fintype (X j)]
    [∀ (j : J), Nonempty (X j)]
    [(j : J) → DecidableEq (X j)] (U B : Finset J) (f : (∀j,X j) → ℝ)
    (hf : zak U f) (hUB : Disjoint U B) (z x : ∀j,X j) :
    f (zs B z x)=f x := by
  induction B using Finset.induction_on with
  | empty => rfl
  | @insert j B hj ih =>
    have hjU : j∉U := fun hjU => disjoint_left.mp hUB hjU (mem_insert_self _ _)
    have hUB' := hUB.mono_right (subset_insert j B)
    have he : zs (insert j B) z x=Function.update (zs B z x) j (z j) := by
      ext i
      by_cases hij : i=j
      · subst i; simp [zs]
      · simp [zs,hij]
    rw [he,hf.2 j hjU]
    exact ih hUB'
lemma zak.project (U B : Finset J) (f : (∀j,X j) → ℝ)
    (hf : zak U f) (x : ∀j,X j) :
    (𝔼 z,f (zs B z x))=if Disjoint U B then f x else 0 := by
  classical
  by_cases hUB : Disjoint U B
  · simp only [hUB,ite_true,hf.zrQ U B f hUB,Fintype.expect_const]
  · rw [if_neg hUB]
    obtain ⟨j,hjU,hjB⟩ := not_disjoint_iff.mp hUB
    rw [←zdU j (fun z => f (zs B z x))]
    have he (z : ∀j,X j) (t : X j) : zs B (Function.update z j t) x=
        Function.update (zs B z x) j t := by
      ext i
      by_cases hij : i=j
      · subst i; simp [zs,hjB]
      · simp [zs,hij]
    simp only [he,hf.1 j hjU,Fintype.expect_const]
end Projections
section GroupProjection
variable {J : Type*} [Fintype J] [DecidableEq J]
  {X : J → Type*} [∀j,Fintype (X j)] [∀j,AddCommGroup (X j)] [instDecidableEqXj : ∀j,DecidableEq (X j)]
noncomputable def zdY (B : Finset J) (f : (∀j,X j) → ℝ) (x : ∀j,X j) : ℝ :=
  𝔼 z,f (zs B z x)
def zdZ (B : Finset J) (z : ∀j,X j) : ∀j,X j := fun j => if j∈B then z j else 0
lemma zrR {J : Type*}
    [Fintype J]
    [DecidableEq J]
    {X : J → Type*}
    [(j : J) → Fintype (X j)]
    [(j : J) → AddCommGroup (X j)]
    [(j : J) → DecidableEq (X j)] (B : Finset J) (f : (∀j,X j) → ℝ) (x : ∀j,X j) :
    zdY B f x=𝔼 z,f (x+zdZ B z) := by
  unfold zdY
  have he (z : ∀j,X j) : zs B (x+z) x=x+zdZ B z := by
    ext j
    by_cases hj : j∈B <;> simp [zs,zdZ,hj]
  exact (Fintype.expect_equiv (Equiv.addLeft x)
    (fun z => f (x+zdZ B z)) (fun z => f (zs B z x))
    (fun z => congrArg f (he z).symm)).symm
lemma zrS {V : Type*} [Fintype V] [Nonempty V]
    (L : ((V → ∀j,X j) → ℝ) →ₗ[ℝ] ℝ) (hd : ∀g,0≤zv L g)
    (hh : ∀A : V → (∀j,X j) → ℝ,|zj L A|≤∏v,zP L (A v))
    (ht : ∀(a : ∀j,X j) F,L (fun z => F (fun v => z v+a))=L F)
    (B : Finset J) (f : (∀j,X j) → ℝ) :
    zP L (zdY B f)≤zP L f := by
  have he (a : ∀j,X j) : zP L (fun x => f (x+a))=zP L f := by
    unfold zP zv zj
    rw [ht a (fun z => ∏v,f (z v))]
  have hfun : zdY B f=(fun x => 𝔼 z,f (x+zdZ B z)) :=
    funext (zrR B f)
  rw [hfun]
  exact (zjj L hd hh (fun z x => f (x+zdZ B z))).trans_eq (by simp only [he,Fintype.expect_const])
end GroupProjection
end SquareDifference
namespace SquareDifference
open Finset
section FrozenFamily
variable {J : Type*} [instFintypeJ : Fintype J] [DecidableEq J]
  (p : J → ℕ) [instFactNatPrimepj : ∀j,Fact (p j).Prime]
noncomputable def zcW (B : Finset J) (z : ∀j,ZMod (p j))
    (s : Finset (Finset J)) (f : Finset J → (∀j,ZMod (p j)) → ℝ) (x : ∀j,ZMod (p j)) : ℝ :=
  ∑U∈s,f U (zs B z x)
lemma zgx (B : Finset J) (z : ∀j,ZMod (p j))
    (s : Finset (Finset J)) (f : Finset J → (∀j,ZMod (p j)) → ℝ)
    (r : ℕ) (M : ℝ) (hm : (𝔼 x,(∑U∈s,f U x)^(2*r))≤M^(2*r)) :
    (𝔼 x,zcW p B z s f x^(2*r))≤(∏j∈B,p j : ℝ)*M^(2*r) := by
  have hh := zjh (fun x => (∑U∈s,f U x)^(2*r))
    (fun x => Even.pow_nonneg (even_two_mul r) _) B z
  simp only [ZMod.card] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hm (prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
lemma zrT {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (B : Finset J) (z : ∀j,ZMod (p j))
    (s : Finset (Finset J)) (f : Finset J → (∀j,ZMod (p j)) → ℝ)
    (H : ℝ) :
    zcW p B z s f-zcW p B z (s.filter (fun U => (∏j∈U\B,p j : ℝ)≤H)) f=
      zcW p B z (s.filter (fun U => H<(∏j∈U\B,p j : ℝ))) f := by
  funext x
  have he := sum_filter_add_sum_filter_not s (fun U => (∏j∈U\B,p j : ℝ)≤H)
    (fun U => f U (zs B z x))
  simp only [not_le] at he
  change (∑U∈s,f U (zs B z x))-(∑U∈s.filter _,f U (zs B z x))=
    ∑U∈s.filter _,f U (zs B z x)
  linarith
lemma zjp {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (L : ∀j,((V → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀j F,(∀z,0≤F z) → 0≤L j F)
    (hmarg : ∀j v (f : ZMod (p j) → ℝ),L j (fun z => f (z v))=𝔼 x,f x)
    (hmix : ∀j v (f : ZMod (p j) → ℝ),(𝔼 x,f x)=0 →
      zB (zH (L j) (Equiv.funSplitAt v _)) f≤
        (p j : ℝ)^(-(1:ℝ)/32)*(𝔼 x,f x^2))
    (s : Finset (Finset J)) (f : V → Finset J → (∀j,ZMod (p j)) → ℝ)
    (hf : ∀v U, U∈s → zak U (f v U))
    (B : Finset J) (z : V → ∀j,ZMod (p j)) (H M : ℝ) (hH : 0<H) (hM : 0≤M)
    (hm : ∀v t,t⊆s → ∀r,r=1 ∨ r+1=Fintype.card V →
      (𝔼 x,(∑U∈t,f v U x)^(2*r))≤M^(2*r)) :
    |zj (zm L) (fun v => zcW p B (z v) s (f v))-
      zj (zm L) (fun v => zcW p B (z v)
        (s.filter (fun U => (∏j∈U\B,p j : ℝ)≤H)) (f v))|≤
      (Fintype.card V : ℝ)*H^(-(1:ℝ)/64)*(∏j∈B,p j : ℝ)*M^(Fintype.card V) := by
  apply zjk (zm L) (zdA L hL) _ _ H _ M hH
    (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hM
  · intro v
    rw [zrT]
    have he := zrG p L hL hmarg v (fun j => hmix j v)
      (s.filter (fun U => H<(∏j∈U\B,p j : ℝ))) (fun U => U\B)
      (fun U x => f v U (zs B (z v) x))
      (fun U hU => (hf v U (mem_filter.mp hU).1).zrE U B (f v U) (z v)) H hH
      (fun U hU => (mem_filter.mp hU).2.le)
    have hm' := zgx p B (z v) (s.filter (fun U => H<(∏j∈U\B,p j : ℝ)))
      (f v) 1 M (hm v _ (filter_subset _ _) 1 (Or.inl rfl))
    norm_num only [mul_one] at hm'
    exact he.trans (mul_le_mul_of_nonneg_left hm' (Real.rpow_nonneg hH.le _))
  · intro v w
    have hr : Fintype.card {w : V // w≠v}+1=Fintype.card V := by
      simp only [Fintype.card_subtype_compl,Fintype.card_unique]
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos)
    have he (t : Finset (Finset J)) :
        zm L (fun x => |zcW p B (z w) t (f w) (x w)|^(2*Fintype.card {w : V // w≠v}))=
        𝔼 x,zcW p B (z w) t (f w) x^(2*Fintype.card {w : V // w≠v}) := by
      have h := ziG L w (fun j => hmarg j w)
        (fun x => |zcW p B (z w) t (f w) x|^(2*Fintype.card {w : V // w≠v}))
      simpa only [(even_two_mul (Fintype.card {w : V // w≠v})).pow_abs] using h
    rw [he s,he (s.filter (fun U => (∏j∈U\B,p j : ℝ)≤H))]
    exact ⟨zgx p B (z w) s (f w) _ M (hm w s (Subset.refl _) _ (Or.inr hr)),
      zgx p B (z w) _ (f w) _ M (hm w _ (filter_subset _ _) _ (Or.inr hr))⟩
end FrozenFamily
end SquareDifference
namespace SquareDifference
open Finset
noncomputable abbrev zU {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) := LiftAnalysis.SquareDifference.zcV p
noncomputable abbrev zQ {J : Type*} [DecidableEq J] (p : J → ℕ) := LiftAnalysis.SquareDifference.zah p
noncomputable abbrev zN {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) := LiftAnalysis.SquareDifference.zjm p
noncomputable abbrev zbO {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) := LiftAnalysis.SquareDifference.zdp p
section LiftProjection
variable {J : Type*} [instFintypeJ : Fintype J] [DecidableEq J] (p : J → ℕ)
  [∀j,Fact (p j).Prime]
lemma zgy {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (L : ℕ) (f : ℕ → ℝ) (U : Finset J) :
    zak U (zQ p L f U) :=
  LiftAnalysis.SquareDifference.zgw p L f U
lemma zrU (L Q : ℕ) (f : ℕ → ℝ) (B : Finset J) :
    zdY B (zN p L Q f)=
      (fun x => ∑U∈zbO p B Q,zQ p L f U x) := by
  funext x
  unfold zdY
  change (𝔼 z,∑U∈zU p Q,zQ p L f U (zs B z x))=_
  rw [expect_sum_comm]
  simp only [(zgy p L f _).project _ B _ x]
  rw [←sum_filter]
  apply sum_congr
  · ext U
    simp only [Finset.mem_filter, LiftAnalysis.SquareDifference.zcV,
      LiftAnalysis.SquareDifference.zdp,mem_univ,true_and]
    exact and_comm
  · intro U hU; rfl
lemma zrV (hp : ∀j,zbj≤(p j : ℝ))
    (L Q : ℕ) (f : ℕ → ℝ) (B : Finset J) :
    zv (zK p)
      (fun x => ∑U∈zbO p B Q,zQ p L f U x)≤
      zv (zK p) (zN p L Q f) := by
  rw [←zrU]
  have hh := zrS (zK p) (zdQ p hp)
    (zfo p hp)
    (fun a F => by simpa only [one_pow,one_mul,Pi.add_def] using zfZ p (fun _ => 1) a (by intro j; exact one_ne_zero) F)
    B (zN p L Q f)
  have hpow := pow_le_pow_left₀ (zez _ (zdQ p hp) _) hh (Fintype.card za)
  simpa only [zfW _ (zdQ p hp)] using hpow
end LiftProjection
lemma zrW {V : Type} [Fintype V] [Nontrivial V]
    (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ)
      [∀j,NeZero (p j)], (Pairwise fun i j => (p i).Coprime (p j)) → Function.Injective p →
      ∀(s : Finset (Finset J)) (Q : ℕ),0<Q → (∀U∈s,∏j∈U,p j≤Q) →
      ∀L : ℕ,0<L → 2*(Q : ℝ)≤L → (Q : ℝ)^5≤L →
      ∀(f : ℕ → ℝ) (M : ℝ),0≤M → (∀n<L,|f n|≤M) →
      ∀r,r=1 ∨ r+1=Fintype.card V →
      (𝔼 x,(∑U∈s,zQ p L f U x)^(2*r))≤(C*M*(Q : ℝ)^ε)^(2*r) := by
  have hd : 1<Fintype.card V := Fintype.one_lt_card
  obtain ⟨C₁,hC₁,h₁⟩ := LiftAnalysis.SquareDifference.zjl 1 (by omega) ε hε
  obtain ⟨C₂,hC₂,h₂⟩ := LiftAnalysis.SquareDifference.zjl
    (Fintype.card V-1) (by omega) ε hε
  refine ⟨max C₁ C₂,lt_max_of_lt_left hC₁,?_⟩
  intro J _ _ p _ hp hinj s Q hQ hden L hL hs hs' f M hM hf r hr
  rcases hr with rfl | hr
  · apply (h₁ p hp hinj s Q hQ hden L hL hs hs' f M hM hf).trans
    gcongr
    exact le_max_left _ _
  · have he : r=Fintype.card V-1 := by omega
    subst r
    apply (h₂ p hp hinj s Q hQ hden L hL hs hs' f M hM hf).trans
    gcongr
    exact le_max_right _ _
end SquareDifference
namespace SquareDifference
open Finset
section LowFiber
variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,NeZero (p j)]
lemma zrX
    (N Q H D L a : ℕ) (B : Finset J) (z : ∀j,ZMod (p j))
    (hHQ : H*(∏j∈B,p j)≤Q) (hD : 0<D) (hL : 0<L) (ha : a<D)
    (hNL : N≤D^2*L) (f f₀ : ℕ → ℝ) (hf : ∀n,N≤n → f₀ n=0)
    (hres : ∀n,(∏j∈B,p j : ℝ)*(if ∀j∈B,(n:ZMod (p j))=z j then f n else 0)=
      (D:ℝ)*(if n%D=a then f₀ n else 0))
    (u : ∀j,(ZMod (p j))ˣ) (hu : ∀j,j∉B → (u j:ZMod (p j))=(D:ZMod (p j))^2)
    (x : ∀j,ZMod (p j)) :
    (∑T∈(zU p Q).filter (fun T => ∏j∈T\B,p j≤H),
      zQ p N f T (zs B z x))=
      ((D:ℝ)*(L:ℝ)/(N:ℝ))*∑j∈range D,
        ∑U∈zbO p B H,
          zQ p L (fun t => f₀ (a+D*j+D^2*t)) U
            (fun k => ((u k)⁻¹ : (ZMod (p k))ˣ)*(x k-((a+D*j:ℕ):ZMod (p k)))) := by
  change (∑T∈(LiftAnalysis.SquareDifference.zcV p Q).filter (fun T => ∏j∈T\B,p j≤H),
    LiftAnalysis.SquareDifference.zah p N f T
      (LiftAnalysis.SquareDifference.zaO p B z x))=_
  rw [LiftAnalysis.SquareDifference.zjo p N Q H f B hHQ z x]
  have he (U : Finset J) :
      ((∏j∈B,p j : ℝ)/(N:ℝ))*∑n∈range N,
        (if ∀j∈B,(n:ZMod (p j))=z j then f n*LiftAnalysis.SquareDifference.zz p U (x-fun j => (n:ZMod (p j))) else 0)=
      ((D:ℝ)/(N:ℝ))*∑n∈range N,
        (if n%D=a then f₀ n*LiftAnalysis.SquareDifference.zz p U (x-fun j => (n:ZMod (p j))) else 0) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro n _
    have hh := congrArg (fun y : ℝ => y*LiftAnalysis.SquareDifference.zz p U
      (x-fun j => (n:ZMod (p j)))/(N:ℝ)) (hres n)
    convert hh using 1 <;> split_ifs <;> ring
  rw [mul_sum]
  simp_rw [he]
  have he₂ (U : Finset J) (hU : U∈zbO p B H) :=
    LiftAnalysis.SquareDifference.zrP p N D L a hD hL ha hNL f₀ hf U u
      (fun j hj => hu j (Finset.disjoint_left.mp (Finset.mem_filter.mp hU).2.1 hj)) x
  simp_rw [sum_congr rfl he₂]
  rw [←mul_sum,sum_comm]
end LowFiber
end SquareDifference
namespace SquareDifference
open Finset
lemma zrY {V X I : Type*} [Fintype V] [Nonempty V]
    [Fintype I] [Nonempty I]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hd : ∀g,0≤zv L g)
    (hh : ∀A : V → X → ℝ,|zj L A|≤∏v,zP L (A v))
    (f : I → X → ℝ) (K : ℝ) (hK : 0≤K) (hf : ∀i,zv L (f i)≤K) :
    zv L (fun x => 𝔼 i,f i x)≤K := by
  have he : zP L (fun x => 𝔼 i,f i x)≤K^((1:ℝ)/(Fintype.card V:ℝ)) := by
    apply (zjj L hd hh f).trans
    apply le_trans (expect_le_expect (fun i _ => Real.rpow_le_rpow (hd (f i)) (hf i) (by positivity)))
    rw [Fintype.expect_const]
  have hp := pow_le_pow_left₀ (zez L hd _) he (Fintype.card V)
  rw [zfW L hd,←Real.rpow_mul_natCast hK,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),Real.rpow_one] at hp
  exact hp
lemma zrZ {V X : Type*} [Fintype V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (e : X → X)
    (he : ∀F,L (fun z => F (fun v => e (z v)))=L F) (f : X → ℝ) :
    zv L (fun x => f (e x))=zv L f := by
  exact he (fun z => ∏v,f (z v))
lemma zsa {V X I : Type*} [Fintype V] [Nonempty V]
    [Fintype I] [Nonempty I]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hd : ∀g,0≤zv L g)
    (hh : ∀A : V → X → ℝ,|zj L A|≤∏v,zP L (A v))
    (f : I → X → ℝ) (e : I → X → X) (he : ∀i F,L (fun z => F (fun v => e i (z v)))=L F)
    (K lam : ℝ) (hK : 0≤K) (hlam : 0≤lam) (hf : ∀i,zv L (f i)≤K) :
    zv L (fun x => lam*(𝔼 i,f i (e i x)))≤lam^(Fintype.card V)*K := by
  change zv L (lam • (fun x => 𝔼 i,f i (e i x)))≤_
  rw [zih]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hlam _)
  apply zrY L hd hh _ K hK
  intro i
  rw [zrZ L (e i) (he i)]
  exact hf i
end SquareDifference
namespace SquareDifference
open Finset
instance zAI : Nontrivial za := by
  refine ⟨⟨zf 0,zf 1,?_⟩⟩
  intro h
  apply zfR
  have he := congrFun h (⟨0,by decide⟩ : Fin zc)
  simpa only [zf,pow_zero,pow_one] using he.symm
section ActualTails
variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
lemma zsb (hp : ∀j,zaQ≤(p j:ℝ))
    (L Q H : ℕ) (hH : 0<H) (f : za → ℕ → ℝ) (B : Finset J)
    (z : za → ∀j,ZMod (p j)) (M : ℝ) (hM : 0≤M)
    (hm : ∀v t,t⊆zU p Q → ∀r,r=1 ∨ r+1=Fintype.card za →
      (𝔼 x,(∑U∈t,zQ p L (f v) U x)^(2*r))≤M^(2*r)) :
    |zj (zK p) (fun v x => zN p L Q (f v) (zs B (z v) x))-
      zj (zK p) (fun v x =>
        ∑U∈(zU p Q).filter (fun U => ∏j∈U\B,p j≤H),
          zQ p L (f v) U (zs B (z v) x))|≤
      (Fintype.card za:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*(∏j∈B,p j:ℝ)*M^(Fintype.card za) := by
  have hh := zjp p (fun j => (zaj (p:=p j)))
    (fun _ => zfm) (fun j => zfp ((le_max_left _ _).trans (hp j)))
    (fun j => ziC (hp j)) (zU p Q)
    (fun v U => zQ p L (f v) U)
    (fun v U _ => zgy p L (f v) U) B z (H:ℝ) M
    (by exact_mod_cast hH) hM hm
  convert hh using 1
  congr 3
  funext v x
  congr 1
  ext U
  simp only [mem_filter,←Nat.cast_prod,Nat.cast_le]
lemma zsc (hp : ∀j,zaQ≤(p j:ℝ))
    (L Q H : ℕ) (hH : 0<H) (hHQ : H≤Q) (f : ℕ → ℝ) (B : Finset J)
    (M : ℝ) (hM : 0≤M)
    (hm : ∀t,t⊆zU p Q → ∀r,r=1 ∨ r+1=Fintype.card za →
      (𝔼 x,(∑U∈t,zQ p L f U x)^(2*r))≤M^(2*r)) :
    |zv (zK p) (fun x => ∑U∈zbO p B H,zQ p L f U x)-
      zv (zK p) (fun x => ∑U∈zbO p B Q,zQ p L f U x)|≤
      (Fintype.card za:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*M^(Fintype.card za) := by
  have hsub : zbO p B Q⊆zU p Q := by
    intro U hU
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hU).2.2⟩
  have hh := zjp p (fun j => (zaj (p:=p j)))
    (fun _ => zfm) (fun j => zfp ((le_max_left _ _).trans (hp j)))
    (fun j => ziC (hp j)) (zbO p B Q)
    (fun (_v : za) U => zQ p L f U)
    (fun _ U _ => zgy p L f U) ∅ (fun _ => 0) (H:ℝ) M
    (by exact_mod_cast hH) hM (fun _ t ht => hm t (ht.trans hsub))
  have hfilt : (zbO p B Q).filter (fun U => (∏j∈U\∅,p j:ℝ)≤H)=zbO p B H := by
    ext U
    simp only [LiftAnalysis.SquareDifference.zdp,mem_filter,mem_univ,true_and,
      sdiff_empty,←Nat.cast_prod,Nat.cast_le]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩; exact ⟨h₁,h₃⟩
    · rintro ⟨h₁,h₂⟩; exact ⟨⟨h₁,h₂.trans hHQ⟩,h₂⟩
  rw [hfilt] at hh
  change |zv (zK p) (fun x => ∑U∈zbO p B Q,zQ p L f U x)-
    zv (zK p) (fun x => ∑U∈zbO p B H,zQ p L f U x)|≤
    (Fintype.card za:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*(∏j∈(∅:Finset J),p j:ℝ)*M^(Fintype.card za) at hh
  simp only [prod_empty,mul_one] at hh
  simpa only [zv,abs_sub_comm] using hh
lemma zsd (w : ∀j,(ZMod (p j))ˣ) (c : ∀j,ZMod (p j))
    (F : (za → ∀j,ZMod (p j)) → ℝ) :
    zK p (fun z => F (fun v j => (((w j)^2)⁻¹ : (ZMod (p j))ˣ)*(z v j-c j)))=
      zK p F := by
  have he := zfZ p (fun j => ((w j)⁻¹ : (ZMod (p j))ˣ))
    (fun j => -(((w j)⁻¹ : (ZMod (p j))ˣ):ZMod (p j))^2*c j)
    (fun j => Units.ne_zero _) F
  convert he using 1
  congr 1
  funext z
  congr 1
  funext v j
  simp only [mul_sub,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,inv_pow]
  ring
end ActualTails
end SquareDifference
namespace SquareDifference
open Finset
lemma zse {D : ℕ} (hD : 0<D) (L N : ℕ) (f : Fin D → ℝ) :
    ((D:ℝ)*L/N)*(∑j,f j)=((D:ℝ)^2*L/N)*(𝔼 j,f j) := by
  have hn : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  field_simp
lemma zjq {x y E K : ℝ} (h : |x-y|≤E) (hy : y≤K) : x≤K+E := by
  linarith [le_abs_self (x-y)]
section ActualTransfer
variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
lemma zsf
    (hp : ∀j,zaQ≤(p j:ℝ))
    (href : ∀j,zbj≤(p j:ℝ))
    (N Q H D L Qc a : ℕ) (B : Finset J) (z : ∀j,ZMod (p j))
    (hH : 0<H) (hHQ : H*(∏j∈B,p j)≤Q) (hHQc : H≤Qc)
    (hD : 0<D) (hL : 0<L) (ha : a<D) (hNL : N≤D^2*L)
    (f f₀ : ℕ → ℝ) (hf : ∀n,N≤n → f₀ n=0)
    (hres : ∀n,(∏j∈B,p j:ℝ)*(if ∀j∈B,(n:ZMod (p j))=z j then f n else 0)=
      (D:ℝ)*(if n%D=a then f₀ n else 0))
    (w : ∀j,(ZMod (p j))ˣ) (hw : ∀j,j∉B → (w j:ZMod (p j))=(D:ZMod (p j)))
    (K M₁ M₂ : ℝ) (hK : 0≤K) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂)
    (hm₁ : ∀t,t⊆zU p Q → ∀r,r=1 ∨ r+1=Fintype.card za →
      (𝔼 x,(∑U∈t,zQ p N f U x)^(2*r))≤M₁^(2*r))
    (hm₂ : ∀j<D,∀t,t⊆zU p Qc → ∀r,r=1 ∨ r+1=Fintype.card za →
      (𝔼 x,(∑U∈t,zQ p L (fun t => f₀ (a+D*j+D^2*t)) U x)^(2*r))≤M₂^(2*r))
    (hchild : ∀j<D,zv (zK p)
      (zN p L Qc (fun t => f₀ (a+D*j+D^2*t)))≤K) :
    zv (zK p)
      (fun x => zN p N Q f (zs B z x))≤
      ((D:ℝ)^2*L/N)^(Fintype.card za)*
        (K+(Fintype.card za:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*M₂^(Fintype.card za))+
      (Fintype.card za:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*(∏j∈B,p j:ℝ)*M₁^(Fintype.card za) := by
  let : NeZero D := ⟨hD.ne'⟩
  let E : ℝ := (Fintype.card za:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*M₂^(Fintype.card za)
  let g (j : Fin D) (x : ∀j,ZMod (p j)) : ℝ :=
    ∑U∈zbO p B H,zQ p L (fun t => f₀ (a+D*j.val+D^2*t)) U x
  let e (j : Fin D) (x : ∀j,ZMod (p j)) : ∀j,ZMod (p j) :=
    fun k => (((w k)^2)⁻¹ : (ZMod (p k))ˣ)*(x k-((a+D*j.val:ℕ):ZMod (p k)))
  have he (j : Fin D) (F : (za → ∀j,ZMod (p j)) → ℝ) :
      zK p (fun x => F (fun v => e j (x v)))=zK p F :=
    zsd p w (fun k => ((a+D*j.val:ℕ):ZMod (p k))) F
  have hg (j : Fin D) : zv (zK p) (g j)≤K+E := by
    have ht := zsc p hp L Qc H hH hHQc
      (fun t => f₀ (a+D*j.val+D^2*t)) B M₂ hM₂ (hm₂ j.val j.isLt)
    have hc := (zrV p href L Qc
      (fun t => f₀ (a+D*j.val+D^2*t)) B).trans (hchild j.val j.isLt)
    exact zjq ht hc
  have hE : 0≤E := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg H) _)) (pow_nonneg hM₂ _)
  have hcoef : 0≤(D:ℝ)^2*L/N := div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have havg := zsa (zK p)
    (zdQ p href) (zfo p href)
    g e he (K+E) ((D:ℝ)^2*L/N) (add_nonneg hK hE) hcoef hg
  have hid : (fun x => ∑T∈(zU p Q).filter (fun T => ∏j∈T\B,p j≤H),
      zQ p N f T (zs B z x))=
      (fun x => ((D:ℝ)^2*L/N)*(𝔼 j,g j (e j x))) := by
    funext x
    rw [zrX p N Q H D L a B z hHQ hD hL ha hNL f f₀ hf hres
      (fun j => (w j)^2) (fun j hj => by simp only [Units.val_pow_eq_pow_val,hw j hj])]
    rw [←Fin.sum_univ_eq_sum_range]
    exact zse hD L N (fun j => g j (e j x))
  have ht := zsb p hp N Q H hH (fun _ => f) B (fun _ => z) M₁ hM₁
    (fun _ => hm₁)
  rw [←hid] at havg
  dsimp only [E] at havg
  exact zjq ht havg
end ActualTransfer
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
def zae {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (w : R → ℂ) (C : ℝ) : Prop :=
  ∃ c : R → ℂ, (∀x, w x=∑a, c a*ψ (a*x)) ∧ (∑a, ‖c a‖)≤C
lemma zdG {R I : Type*} [CommRing R] [Fintype R] [Fintype I]
    (ψ : AddChar R ℂ) (w : R → ℂ) (b : I → R) (c : I → ℂ) (C : ℝ)
    (hw : ∀x, w x=∑i, c i*ψ (b i*x)) (hc : (∑i, ‖c i‖)≤C) :
    zae ψ w C := by
  classical
  refine ⟨fun a => ∑i, if b i=a then c i else 0, ?_, ?_⟩
  · intro x
    rw [hw]
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp
  · calc
      _ ≤ ∑a : R, ∑i : I, ‖if b i=a then c i else 0‖ := sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑i, ‖c i‖ := by
        simp only [apply_ite norm, norm_zero]
        rw [sum_comm]
        simp
      _ ≤ C := hc
lemma zae.mul {R : Type*} [CommRing R] [Fintype R]
    {ψ : AddChar R ℂ} {w v : R → ℂ} {C D : ℝ}
    (hw : zae ψ w C) (hv : zae ψ v D) :
    zae ψ (fun x => w x*v x) (C*D) := by
  rcases hw with ⟨c,hc,hC⟩
  rcases hv with ⟨d,hd,hD⟩
  have h0 : 0≤C := (sum_nonneg fun _ _ => norm_nonneg _).trans hC
  apply zdG ψ _ (fun a : R×R => a.1+a.2)
    (fun a => c a.1*d a.2)
  · intro x
    rw [hc, hd, ← univ_product_univ, sum_product, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    simp only [add_mul, AddChar.map_add_eq_mul]
    ring
  · rw [← univ_product_univ, sum_product]
    simp only [norm_mul, ← mul_sum, ← sum_mul]
    exact mul_le_mul hC hD (sum_nonneg fun _ _ => norm_nonneg _) h0
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
section RootSieve
variable {I : Type*} [DecidableEq I]
    (p m : I → ℕ) [∀i, Fact (p i).Prime] [∀i, NeZero (m i)]
    (hm : ∀i, p i∣m i) (R : Finset I) (c : ∀i, ZMod (p i))
    (ψ : ∀i, AddChar (ZMod (m i)) ℂ)
end RootSieve
section RootSieveComplete
variable {I : Type*} [DecidableEq I]
    (p m : I → ℕ) [∀i, Fact (p i).Prime] [∀i, NeZero (m i)]
    (hm : ∀i, p i∣m i) (R : Finset I) (c : ∀i, ZMod (p i))
    (ψ : ∀i, AddChar (ZMod (m i)) ℂ)
end RootSieveComplete
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
noncomputable def zi (q p : ℕ) : ℕ := p^(max 1 (q.factorization p))
noncomputable def zd (t : ℝ) : ℂ := Real.fourierChar t
section CRTRootSieve
variable {I : Type*} [Fintype I] [DecidableEq I]
    (p m : I → ℕ) [∀i, Fact (p i).Prime] [∀i, NeZero (m i)]
    (hm : ∀i, p i∣m i) (R : Finset I) (c : ∀i, ZMod (p i))
end CRTRootSieve
section PrimaryCoefficient
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i, Fact (p i).Prime] (hinj : Function.Injective p)
  (q : ℕ) [NeZero q]
  (hq : q∣∏i, zi q (p i))
end PrimaryCoefficient
section KernelCoefficient
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
  (b : ℚ) (hb : b.den ∣ ∏ i, zi b.den (p i))
  (R : Finset I) (c : ∀ i, ZMod (p i))
end KernelCoefficient
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zae.mono {R : Type*} [CommRing R] [Fintype R]
    {ψ : AddChar R ℂ} {w : R → ℂ} {C D : ℝ}
    (h : zae ψ w C) (hCD : C≤D) : zae ψ w D := by
  rcases h with ⟨a,ha,hb⟩
  exact ⟨a,ha,hb.trans hCD⟩
lemma zae.mul_left {R : Type*} [CommRing R] [Fintype R]
    {ψ : AddChar R ℂ} {w : R → ℂ} {C : ℝ}
    (h : zae ψ w C) (z : ℂ) : zae ψ (fun x => z*w x) (‖z‖*C) := by
  rcases h with ⟨a,ha,hb⟩
  refine ⟨fun i => z*a i, ?_, ?_⟩
  · intro x
    dsimp only
    rw [ha,mul_sum]
    simp only [mul_assoc]
  · simpa only [norm_mul,← mul_sum] using mul_le_mul_of_nonneg_left hb (norm_nonneg z)
section ActualWeight
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i, Fact (p i).Prime]
  (R : Finset I) (c : ∀i, ZMod (p i))
variable (q : ℕ) [NeZero q] (hpq : ∀i,p i∣q)
end ActualWeight
section CompleteWeight
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i, Fact (p i).Prime] (R : Finset I) (c : ∀i, ZMod (p i))
variable (hinj : Function.Injective p) (b : ℚ)
  (hb : b.den∣∏i,zi b.den (p i))
end CompleteWeight
noncomputable def ze (p : ℕ) : ℕ := if p=2 then 8 else p
lemma zeP {p : ℕ} (hp : p.Prime) : 0<ze p := by
  unfold ze
  split_ifs
  · norm_num
  · exact hp.pos
instance {p : ℕ} [Fact p.Prime] : NeZero (ze p) :=
  ⟨(zeP (Fact.out : p.Prime)).ne'⟩
section CompleteCRT
variable {I : Type*} [Fintype I] [DecidableEq I]
    (p m : I → ℕ) [∀i, Fact (p i).Prime] [∀i, NeZero (m i)]
    (hm : ∀i, p i∣m i) (R : Finset I) (c : ∀i, ZMod (p i))
end CompleteCRT
noncomputable def zE (t : ℝ) : ℝ := |t - round t|
@[simp] lemma zbW (t : ℝ) : ‖zd t‖ = 1 := Circle.norm_coe _
lemma zbA (s t : ℝ) : zd (s+t) = zd s * zd t := by
  simp [zd, AddChar.map_add_eq_mul]
lemma zcU (t : ℝ) : zd (-t) = conj (zd t) := by
  simp only [zd, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
lemma zdE (s t : ℝ) : zd (s-t) = zd s * conj (zd t) := by
  rw [sub_eq_add_neg, zbA, zcU]
lemma zdn (t : ℝ) (n : ℕ) : zd (n*t) = zd t^n := by
  simpa only [zd, nsmul_eq_mul, Circle.coe_pow] using congrArg (fun z : Circle => (z : ℂ))
    (AddChar.map_nsmul_eq_pow Real.fourierChar n t)
lemma zdo (n : ℤ) : zd n = 1 := by
  change Complex.exp (↑(2 * Real.pi * (n : ℝ)) * Complex.I) = 1
  rw [show (↑(2 * Real.pi * (n : ℝ)) : ℂ) * Complex.I =
    (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n
lemma zgp (t : ℝ) (n : ℤ) : zd (t-n) = zd t := by
  rw [zdE, zdo, map_one, mul_one]
lemma zeF (t : ℝ) : 4*zE t ≤ ‖zd t-1‖ := by
  let u := t-(round t : ℝ)
  have hu : |u| ≤ 1/2 := abs_sub_round t
  have hp := Real.pi_pos
  have hs := Real.mul_abs_le_abs_sin (x := Real.pi*u)
    (by rw [abs_mul, abs_of_pos hp]; nlinarith)
  rw [abs_mul, abs_of_pos hp] at hs
  have hmul : 2/Real.pi*(Real.pi*|u|)=2*|u| := by field_simp
  rw [hmul] at hs
  rw [← zgp t (round t)]
  change 4*|u| ≤ ‖Complex.exp (↑(2*Real.pi*u)*Complex.I)-1‖
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*Real.pi*u/2=Real.pi*u by ring, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]
  linarith
lemma zft (t : ℝ) (L : ℕ) (ht : 0 < zE t) :
    ‖∑ m ∈ range L, zd (m*t)‖ ≤ 1 / (2*zE t) := by
  have hz : zd t ≠ 1 := by
    intro he
    have := zeF t
    rw [he, sub_self, norm_zero] at this
    linarith
  simp_rw [zdn]
  rw [geom_sum_eq hz, norm_div]
  have hn : ‖zd t ^ L - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖zd t^L‖+‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp; norm_num
  calc
    _ ≤ 2 / (4*zE t) :=
      div_le_div₀ (by positivity) hn (by positivity) (zeF t)
    _ = 1 / (2*zE t) := by ring
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zfv (k : ℤ) (q : ℕ) (hq : 0 < q)
    (hnd : ¬ (q : ℤ) ∣ k) : 1/(q : ℝ) ≤ zE ((k : ℝ)/q) := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  let n := round ((k : ℝ)/q)
  have hn : k-(q : ℤ)*n ≠ 0 := by
    intro he
    apply hnd
    exact ⟨n, by linarith⟩
  have hI : (1 : ℤ) ≤ |k-(q : ℤ)*n| := by
    have := abs_pos.mpr hn
    omega
  have hR : (1 : ℝ) ≤ |(k : ℝ)-(q : ℝ)*(n : ℝ)| := by exact_mod_cast hI
  have he : |(k : ℝ)-(q : ℝ)*(n : ℝ)| = (q : ℝ)*zE ((k : ℝ)/q) := by
    calc
      _ = |(q : ℝ)*((k : ℝ)/q-(n : ℝ))| := by congr 1; field_simp
      _ = _ := by rw [abs_mul, abs_of_pos hqR]; rfl
  rw [he] at hR
  exact (div_le_iff₀ hqR).mpr (by simpa only [mul_comm] using hR)
lemma zdX {A : Type*} [AddCommMonoid A] (f : ℕ → A) (b k : ℕ) :
    ∑ n ∈ range (b*k), f n = ∑ i ∈ range k, ∑ j ∈ range b, f (b*i+j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
open scoped Classical
section ActualKernelCoefficient
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i, Fact (p i).Prime] (R : Finset I) (c : ∀i, ZMod (p i))
end ActualKernelCoefficient
lemma zeG {p : ℕ} [NeZero p] (a : ZMod p) :
    ZMod.stdAddChar a=zd ((a.val : ℝ)/p) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  change Complex.exp _ = Complex.exp _
  congr 1
  push_cast
  ring
section ActualKernelTerms
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i, Fact (p i).Prime] (R : Finset I) (c : ∀i, ZMod (p i))
end ActualKernelTerms
end SquareDifference
namespace SquareDifference
open Finset
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
open Finset
end SquareDifference
namespace SquareDifference
open Finset
section GridModel
variable {I : Type*} [Fintype I] [instDecidableEqI : DecidableEq I]
  (p : I → ℕ) [∀i, Fact (p i).Prime] (hinj : Function.Injective p)
include hinj
variable (R : Finset I) (c : ∀i,ZMod (p i))
end GridModel
end SquareDifference
namespace SquareDifference
open Finset
section SmallCoordinates
variable {I : Type*} [instFintypeI : Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i, Fact (p i).Prime] (hinj : Function.Injective p)
variable (R : Finset I) (c : ∀i,ZMod (p i))
end SmallCoordinates
end SquareDifference
open Filter
open scoped Topology
namespace SquareDifference
end SquareDifference
namespace SquareDifference
open Finset
section UniformFinal
variable {I : Type*} [instFintypeI : Fintype I] [instDecidableEqI : DecidableEq I]
  (p : I → ℕ) [instFactNatPrimepi : ∀i, Fact (p i).Prime]
  (R : Finset I) (c : ∀i,ZMod (p i))
end UniformFinal
end SquareDifference
open Finset Complex
open scoped BigOperators ComplexConjugate
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace SquareDifference
section CyclicFourier
variable {q : ℕ} [NeZero q]
end CyclicFourier
end SquareDifference
namespace SquareDifference
open Finset
section SequenceKernel
variable {q : ℕ} [instNeZeroq : NeZero q]
end SequenceKernel
end SquareDifference
namespace SquareDifference
open Finset
section OrderedModel
variable {q : ℕ} [NeZero q]
end OrderedModel
end SquareDifference
namespace SquareDifference
open Finset
section KernelTransforms
variable {q : ℕ} [NeZero q]
end KernelTransforms
end SquareDifference
namespace SquareDifference
open Finset
section ActualBilinear
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i,Fact (p i).Prime]
  (R : Finset I) (c : ∀i,ZMod (p i))
end ActualBilinear
end SquareDifference
namespace SquareDifference
open Finset
section DualCoordinates
variable {q : ℕ} [NeZero q]
end DualCoordinates
section ProductDual
variable {I : Type*} [Fintype I] [DecidableEq I]
  (m : I → ℕ) [∀i,NeZero (m i)] (hcop : Pairwise fun i j => (m i).Coprime (m j))
local instance zAL : NeZero (∏i,m i) :=
  ⟨prod_ne_zero_iff.mpr (fun _ _ => NeZero.ne _)⟩
end ProductDual
end SquareDifference
namespace SquareDifference
open Finset
section SmallDual
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i,Fact (p i).Prime] (hinj : Function.Injective p)
local instance zAM (i : I) : NeZero (ze (p i)) :=
  ⟨(zeP (Fact.out : (p i).Prime)).ne'⟩
end SmallDual
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
open Finset
section PairFourier
variable {J : Type*} [Fintype J] [DecidableEq J]
  (p : J → ℕ) [∀j,NeZero (p j)]
end PairFourier
end SquareDifference
namespace SquareDifference
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
def zae {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (w : R → ℂ) (C : ℝ) : Prop :=
  ∃ c : R → ℂ, (∀x, w x=∑a, c a*ψ (a*x)) ∧ (∑a, ‖c a‖)≤C
lemma zdG {R I : Type*} [CommRing R] [Fintype R] [Fintype I]
    (ψ : AddChar R ℂ) (w : R → ℂ) (b : I → R) (c : I → ℂ) (C : ℝ)
    (hw : ∀x, w x=∑i, c i*ψ (b i*x)) (hc : (∑i, ‖c i‖)≤C) :
    zae ψ w C := by
  classical
  refine ⟨fun a => ∑i, if b i=a then c i else 0, ?_, ?_⟩
  · intro x
    rw [hw]
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp
  · calc
      _ ≤ ∑a : R, ∑i : I, ‖if b i=a then c i else 0‖ := sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑i, ‖c i‖ := by
        simp only [apply_ite norm, norm_zero]
        rw [sum_comm]
        simp
      _ ≤ C := hc
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
end SquareDifference
namespace SquareDifference
open scoped ComplexConjugate
section PairTail
variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ)
  [∀j,Fact (p j).Prime]
end PairTail
end SquareDifference
namespace SquareDifference
open Finset
section RootModel
variable {I : Type*} [instFintypeI : Fintype I] [instDecidableEqI : DecidableEq I]
  (m : I → ℕ) [∀i,NeZero (m i)] (R : Finset I)
end RootModel
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open Finset
open scoped ComplexConjugate
section ModelPair
variable {I : Type*} [Fintype I] [DecidableEq I]
  (m : I → ℕ) [∀i,NeZero (m i)]
  (hcop : Pairwise fun i j => (m i).Coprime (m j))
local instance zAN : NeZero (∏i,m i) :=
  ⟨(prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (m i)))).ne'⟩
end ModelPair
end SquareDifference
namespace SquareDifference
open Finset
section RootCombination
variable {I : Type*} [Fintype I] [DecidableEq I]
  (m : I → ℕ) [instNeZeromi : ∀i,NeZero (m i)] (R : Finset I)
end RootCombination
section ActualRootCombination
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i,Fact (p i).Prime] (hinj : Function.Injective p)
end ActualRootCombination
end SquareDifference
namespace SquareDifference
open Finset
section BilinearGrid
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i,Fact (p i).Prime] (hinj : Function.Injective p)
include hinj
end BilinearGrid
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
namespace PairBridge
open LiftAnalysis.SquareDifference
section Fourier
variable {J : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ)
  [instNeZeropj : ∀j,NeZero (p j)]
end Fourier
end PairBridge
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
def zaT (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ m : ℕ, 1 ≤ m → b ≠ a + m^2
noncomputable def zaC (A : Finset ℕ) (n : ℕ) : ℝ := if n∈A then 1 else 0
lemma zgZ (A : Finset ℕ) (n : ℕ) : |zaC A n|≤1 := by
  unfold zaC
  split_ifs <;> norm_num
lemma zha (N : ℕ) (A : Finset ℕ) (hA : A⊆range N) (n : ℕ) (hn : N≤n) :
    zaC A n=0 := by
  exact if_neg (fun h => (Nat.not_lt.mpr hn) (mem_range.mp (hA h)))
noncomputable def zeh (A : Finset ℕ) (c D L : ℕ) : Finset ℕ :=
  (range L).filter (fun t => c+D^2*t∈A)
lemma zkA (A : Finset ℕ) (c D L : ℕ) : zeh A c D L⊆range L := filter_subset _ _
lemma zwX (A : Finset ℕ) (hA : zaT A) (c D L : ℕ) (hD : 0<D) :
    zaT (zeh A c D L) := by
  intro a ha b hb m hm he
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  apply hA _ ha' _ hb' (D*m) (by nlinarith)
  rw [he]
  ring
lemma zkB (N : ℕ) (A : Finset ℕ) (hA : A⊆range N)
    (c D L : ℕ) (hNL : N≤D^2*L) (t : ℕ) :
    zaC (zeh A c D L) t=zaC A (c+D^2*t) := by
  by_cases ht : t<L
  · simp only [zaC,zeh,mem_filter,mem_range,ht,true_and]
  · have hn : N≤c+D^2*t := hNL.trans (by nlinarith [Nat.le_of_not_gt ht])
    rw [zha N A hA _ hn]
    exact if_neg (fun h => ht (mem_range.mp ((mem_filter.mp h).1)))
section Functional
variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
noncomputable def zcK (N Q : ℕ) (A : Finset ℕ) : ℝ :=
  zv (zK p) (zN p N Q (zaC A))
end Functional
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section ResidueCombine
variable {J : Type*} [instDecidableEqJ : DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
  (hp : Pairwise fun i j => (p i).Coprime (p j))
  (M : ℕ) [instNeZeroM : NeZero M] (hM : ∀j,M.Coprime (p j))
include hp hM
lemma zwZ (B : Finset J) (s : ZMod M) (z : zb p) :
    ∃a : ℕ,a < M*(∏j∈B,p j) ∧ ∀n : ℕ,
      ((n:ZMod M)=s ∧ ∀j∈B,(n:ZMod (p j))=z j) ↔ n%(M*(∏j∈B,p j))=a := by
  let p' : Option J → ℕ := fun j => j.elim M p
  let : ∀j,NeZero (p' j) := fun j => by cases j <;> dsimp [p'] <;> infer_instance
  have hp' : Pairwise fun i j => (p' i).Coprime (p' j) := by
    intro i j hij
    cases i with
    | none => cases j with
      | none => exact False.elim (hij rfl)
      | some j => exact hM j
    | some i => cases j with
      | none => exact (hM i).symm
      | some j => exact hp (fun h => hij (congrArg some h))
  let B' : Finset (Option J) := insert none (B.image some)
  let z' : zb p' := fun j => by cases j with
    | none => exact s
    | some j => exact z j
  have hprod : (∏j∈B',p' j)=M*(∏j∈B,p j) := by
    rw [show B'=insert none (B.image some) by rfl,prod_insert (by simp),prod_image]
    · rfl
    · exact fun _ _ _ _ h => Option.some.inj h
  obtain ⟨a,ha,hres⟩ := zjc p' hp' B' z'
  refine ⟨a,by rwa [hprod] at ha,fun n => ?_⟩
  rw [←hprod,←hres]
  constructor
  · rintro ⟨hn,hj⟩ j hmem
    rcases mem_insert.mp hmem with rfl | hj'
    · exact hn
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
      exact hj i hi
  · intro h
    refine ⟨h none (mem_insert_self _ _),fun j hj => ?_⟩
    exact h (some j) (mem_insert_of_mem (mem_image.mpr ⟨j,hj,rfl⟩))
omit hp hM in
lemma zxa {J : Type*}
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (M : ℕ)
    [NeZero M]
    (hM : ∀ (j : J), M.Coprime (p j)) (B : Finset J) (j : J) (hj : j∉B) :
    (M*(∏i∈B,p i)).Coprime (p j) := by
  apply (hM j).mul_left
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  exact hp (fun he => hj (he ▸ hi))
lemma zxb (B : Finset J) :
    ∃w : ∀j,(ZMod (p j))ˣ,∀j,j∉B → (w j:ZMod (p j))=((M*(∏i∈B,p i):ℕ):ZMod (p j)) := by
  classical
  refine ⟨fun j => if hj : j∈B then 1 else ZMod.unitOfCoprime _ (zxa p hp M hM B j hj),?_⟩
  intro j hj
  simp only [dif_neg hj,ZMod.coe_unitOfCoprime]
end ResidueCombine
noncomputable def zF (M : ℕ) (A : Finset ℕ) (s : ZMod M) (n : ℕ) : ℝ :=
  (M:ℝ)*(if (n:ZMod M)=s then zaC A n else 0)
lemma zfG (M : ℕ) (A : Finset ℕ) (s : ZMod M) (n : ℕ) :
    |zF M A s n|≤M := by
  unfold zF
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  split_ifs
  · exact zgZ A n
  · norm_num
lemma zxc (M : ℕ) [NeZero M] (A : Finset ℕ) (n : ℕ) :
    (𝔼 s : ZMod M,zF M A s n)=zaC A n := by
  rw [expect_eq_sum_div_card]
  simp only [zF,←mul_sum,sum_ite_eq,mem_univ,ite_true,card_univ,ZMod.card]
  exact mul_div_cancel_left₀ (zaC A n) (show (M:ℝ)≠0 from Nat.cast_ne_zero.mpr (NeZero.ne M))
section ActualResidueTransfer
variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
  (hp : Pairwise fun i j => (p i).Coprime (p j))
  (M : ℕ) [NeZero M] (hM : ∀j,M.Coprime (p j))
include hp hM
lemma zxd (B : Finset J) (s : ZMod M) (z : zb p)
    (A : Finset ℕ) :
    ∃a : ℕ,a < M*(∏j∈B,p j) ∧ ∀n : ℕ,
      (∏j∈B,p j:ℝ)*(if ∀j∈B,(n:ZMod (p j))=z j then zF M A s n else 0)=
        ((M*(∏j∈B,p j):ℕ):ℝ)*(if n%(M*(∏j∈B,p j))=a then zaC A n else 0) := by
  obtain ⟨a,ha,hres⟩ := zwZ p hp M hM B s z
  refine ⟨a,ha,fun n => ?_⟩
  simp only [←hres]
  unfold zF
  push_cast
  split_ifs <;> simp_all ; ring
lemma zxe
    (hcond : ∀j,zaQ≤(p j:ℝ))
    (href : ∀j,zbj≤(p j:ℝ))
    (N Q H L Qc : ℕ) (B : Finset J) (s : ZMod M) (z : zb p)
    (hH : 0<H) (hHQ : H*(∏j∈B,p j)≤Q) (hHQc : H≤Qc)
    (hL : 0<L) (hNL : N≤(M*(∏j∈B,p j))^2*L)
    (A : Finset ℕ) (hA : A⊆range N) (hfree : zaT A)
    (K M₁ M₂ : ℝ) (hK : 0≤K) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂)
    (hm₁ : ∀t,t⊆zU p Q → ∀r,r=1 ∨ r+1=Fintype.card za →
      (𝔼 x,(∑U∈t,zQ p N (zF M A s) U x)^(2*r))≤M₁^(2*r))
    (hm₂ : ∀C : Finset ℕ,C⊆range L → ∀t,t⊆zU p Qc →
      ∀r,r=1 ∨ r+1=Fintype.card za →
      (𝔼 x,(∑U∈t,zQ p L (zaC C) U x)^(2*r))≤M₂^(2*r))
    (hchild : ∀C : Finset ℕ,C⊆range L → zaT C → zcK p L Qc C≤K) :
    zv (zK p)
      (fun x => zN p N Q (zF M A s) (zs B z x))≤
      (((M*(∏j∈B,p j):ℕ):ℝ)^2*L/N)^(Fintype.card za)*
        (K+(Fintype.card za:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*M₂^(Fintype.card za))+
      (Fintype.card za:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*(∏j∈B,p j:ℝ)*M₁^(Fintype.card za) := by
  let D := M*(∏j∈B,p j)
  have hD : 0<D := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne M))
    (prod_pos (fun j _ => (Fact.out : (p j).Prime).pos))
  obtain ⟨a,ha,hres⟩ := zxd p hp M hM B s z A
  obtain ⟨w,hw⟩ := zxb p hp M hM B
  apply zsf p hcond href N Q H D L Qc a B z hH hHQ hHQc
    hD hL ha hNL (zF M A s) (zaC A)
    (zha N A hA) hres w hw K M₁ M₂ hK hM₁ hM₂ hm₁
  · intro j hj t ht r hr
    have hid : (fun t => zaC A (a+D*j+D^2*t))=zaC (zeh A (a+D*j) D L) := by
      funext t
      exact (zkB N A hA (a+D*j) D L hNL t).symm
    rw [hid]
    exact hm₂ _ (zkA _ _ _ _) t ht r hr
  · intro j hj
    have hid : (fun t => zaC A (a+D*j+D^2*t))=zaC (zeh A (a+D*j) D L) := by
      funext t
      exact (zkB N A hA (a+D*j) D L hNL t).symm
    rw [hid]
    exact hchild _ (zkA _ _ _ _) (zwX A hfree _ _ _ hD)
end ActualResidueTransfer
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
def zdt (L Q : ℕ) : Prop :=
  0<L ∧ 0<Q ∧ 2*(Q:ℝ)≤L ∧ (Q:ℝ)^5≤L
lemma zhb (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ)
      [∀j,Fact (p j).Prime],Function.Injective p →
      ∀(L Q N : ℕ),zdt L Q → Q≤N →
      ∀(f : ℕ → ℝ) (M : ℝ),0≤M → (∀n<L,|f n|≤M) →
      ∀t,t⊆zU p Q → ∀r,r=1 ∨ r+1=Fintype.card za →
      (𝔼 x,(∑U∈t,zQ p L f U x)^(2*r))≤(C*M*(N:ℝ)^ε)^(2*r) := by
  obtain ⟨C,hC,hb⟩ := zrW (V:=za) ε hε
  refine ⟨C,hC,?_⟩
  intro J _ _ p _ hinj L Q N hs hQN f M hM hf t ht r hr
  have hp : Pairwise fun i j => (p i).Coprime (p j) := by
    intro i j hij
    exact ((Fact.out : (p i).Prime).coprime_iff_not_dvd.mpr
      (fun h => hij (hinj ((Nat.prime_dvd_prime_iff_eq (Fact.out : (p i).Prime) (Fact.out : (p j).Prime)).mp h))))
  apply (hb p hp hinj t Q hs.2.1 (fun U hU => (mem_filter.mp (ht hU)).2)
    L hs.1 hs.2.2.1 hs.2.2.2 f M hM hf r hr).trans
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hQN) hε.le)
    (mul_nonneg hC.le hM)
lemma zxf (l K H C t m q : ℝ) (d : ℕ) :
    l^d*(K+(d:ℝ)*H*(C*t)^d)+(d:ℝ)*H*q*(C*m*t)^d=
      l^d*K+(d:ℝ)*H*(C*t)^d*(l^d+q*m^d) := by
  rw [show C*m*t=(C*t)*m by ring,mul_pow]
  ring
lemma zxg (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ)
      [∀j,Fact (p j).Prime],Function.Injective p →
      (∀j,zaQ≤(p j:ℝ)) →
      (∀j,zbj≤(p j:ℝ)) →
      ∀(M : ℕ) [NeZero M],(∀j,M.Coprime (p j)) →
      ∀(N Q H L Qc : ℕ) (B : Finset J) (s : ZMod M) (z : zb p),
      zdt N Q → zdt L Qc → Q≤N → Qc≤N →
      0<H → H*(∏j∈B,p j)≤Q → H≤Qc → N≤(M*(∏j∈B,p j))^2*L →
      ∀(A : Finset ℕ),A⊆range N → zaT A →
      ∀K : ℝ,0≤K →
      (∀A' : Finset ℕ,A'⊆range L → zaT A' → zcK p L Qc A'≤K) →
      zv (zK p)
        (fun x => zN p N Q (zF M A s) (zs B z x))≤
      (((M*(∏j∈B,p j):ℕ):ℝ)^2*L/N)^(Fintype.card za)*K+
      (Fintype.card za:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*(C*(N:ℝ)^ε)^(Fintype.card za)*
        ((((M*(∏j∈B,p j):ℕ):ℝ)^2*L/N)^(Fintype.card za)+
          (∏j∈B,p j:ℝ)*(M:ℝ)^(Fintype.card za)) := by
  obtain ⟨C,hC,hb⟩ := zhb ε hε
  refine ⟨C,hC,?_⟩
  intro J _ _ p _ hinj hcond href M _ hM N Q H L Qc B s z hs hs' hQN hQcN hH hHQ hHQc hNL A hA hfree K hK hchild
  have hp : Pairwise fun i j => (p i).Coprime (p j) := by
    intro i j hij
    exact ((Fact.out : (p i).Prime).coprime_iff_not_dvd.mpr
      (fun h => hij (hinj ((Nat.prime_dvd_prime_iff_eq (Fact.out : (p i).Prime) (Fact.out : (p j).Prime)).mp h))))
  have hh := zxe p hp M hM hcond href N Q H L Qc B s z
    hH hHQ hHQc hs'.1 hNL A hA hfree K (C*M*(N:ℝ)^ε) (C*(N:ℝ)^ε)
    hK (by positivity) (by positivity)
    (fun t ht r hr => hb p hinj N Q N hs hQN _ M (Nat.cast_nonneg _)
      (fun n _ => zfG M A s n) t ht r hr)
    (by
      intro A' hA' t ht r hr
      simpa only [mul_one] using hb p hinj L Qc N hs' hQcN (zaC A') 1
        (by norm_num) (fun n _ => zgZ A' n) t ht r hr)
    hchild
  exact hh.trans_eq (zxf _ _ _ _ _ _ _ _)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Interval
variable {J : Type*} [instFintypeJ : Fintype J] [DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
end Interval
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
namespace SquareDifference
open Finset
section SupportCounting
variable {J : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ)
  [∀j,Fact (p j).Prime] (hinj : Function.Injective p)
include hinj
end SupportCounting
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Counting
variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
end Counting
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference.PairBridge
open LiftAnalysis.SquareDifference
section Outside
variable {J : Type*} [instFintypeJ : Fintype J] [DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)] (B : Finset J)
end Outside
end SquareDifference.PairBridge
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
section TensorExpansion
variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {X : J → Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
  (L E : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
noncomputable def zci (B : Finset J) : ((V → ∀j,X j) → ℝ) →ₗ[ℝ] ℝ :=
  zm (fun j => if j∈B then E j else L j)
lemma zkF : zci L E ∅=zm L := by
  simp only [zci,Finset.notMem_empty,ite_false]
lemma zxz (hL : ∀j F,(∀z,0≤F z) → 0≤L j F)
    (hE : ∀j F,(∀z,0≤F z) → 0≤E j F) (B : Finset J) (F : (V → ∀j,X j) → ℝ)
    (hF : ∀z,0≤F z) : 0 ≤ zci L E B F := by
  apply zdA _ _ F hF
  intro j G hG
  split_ifs
  · exact hE j G hG
  · exact hL j G hG
lemma zxA (c : J → ℝ) (F : (V → ∀j,X j) → ℝ) :
    zm (fun j => c j • L j) F=(∏j,c j)*zm L F := by
  change (∑z : ∀j,V → X j,(∏j,zy (c j • L j) (z j))*F (fun v j => z j v))=_
  simp only [zy,LinearMap.smul_apply,smul_eq_mul,prod_mul_distrib,mul_assoc,←mul_sum]
  rfl
lemma zxB (F : (V → ∀j,X j) → ℝ) :
    zm (fun j => L j-E j) F=
      ∑B : Finset J,(-1:ℝ)^B.card*zci L E B F := by
  change (∑z : ∀j,V → X j,(∏j,zy (L j-E j) (z j))*F (fun v j => z j v))=_
  simp only [zy,LinearMap.sub_apply]
  simp_rw [prod_sub]
  simp only [powerset_univ,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  change (∑x : ∀j,V → X j,_) = (-1:ℝ)^B.card*(∑x : ∀j,V → X j,_)
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  have he : (∏j,zy (if j∈B then E j else L j) (z j))=
      (∏j∈univ\B,zy (L j) (z j))*(∏j∈B,zy (E j) (z j)) := by
    rw [←prod_mul_prod_compl B (fun j => zy (if j∈B then E j else L j) (z j))]
    have h₁ : (∏j∈B,zy (if j∈B then E j else L j) (z j))=∏j∈B,zy (E j) (z j) := by
      apply prod_congr rfl
      intro j hj
      rw [if_pos hj]
    have h₂ : (∏j∈Bᶜ,zy (if j∈B then E j else L j) (z j))=∏j∈Bᶜ,zy (L j) (z j) := by
      apply prod_congr rfl
      intro j hj
      rw [if_neg (mem_compl.mp hj)]
    rw [h₁,h₂,mul_comm]
    rfl
  change (-1:ℝ)^B.card*(_)*(_)*_=(-1:ℝ)^B.card*((∏j,zy (if j∈B then E j else L j) (z j))*_)
  rw [he]
  simp only [zy]
  ring
lemma zxC (_ : ∀j,L j (fun _ => 1)=1)
    (G : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (eta : J → ℝ)
    (heta : ∀j,eta j∈Set.Icc (0:ℝ) 1)
    (hdec : ∀j,L j-E j=(1-eta j) • G j)
    (F : (V → ∀j,X j) → ℝ) :
    |zm L F|≤|zm G F|+
      ∑B∈(univ : Finset (Finset J)).erase ∅,|zci L E B F| := by
  have he := zxB L E F
  simp_rw [hdec] at he
  rw [zxA] at he
  rw [←sum_erase_add _ _ (mem_univ (∅ : Finset J))] at he
  simp only [card_empty,pow_zero,one_mul,zkF] at he
  have hc : 0≤∏j,(1-eta j) := prod_nonneg (fun j _ => sub_nonneg.mpr (heta j).2)
  have hc' : (∏j,(1-eta j))≤1 := Finset.prod_le_one (fun j _ => sub_nonneg.mpr (heta j).2)
    (fun j _ => sub_le_self _ (heta j).1)
  have ha : |(∏j,(1-eta j))*zm G F|≤|zm G F| := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_of_le_one_left (abs_nonneg _) hc'
  have hb : |∑B∈(univ : Finset (Finset J)).erase ∅,(-1:ℝ)^B.card*zci L E B F|≤
      ∑B∈(univ : Finset (Finset J)).erase ∅,|zci L E B F| := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun B _ => by simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,le_refl])
  have he' : zm L F=(∏j,(1-eta j))*zm G F-
      ∑B∈(univ : Finset (Finset J)).erase ∅,(-1:ℝ)^B.card*zci L E B F := by linarith
  rw [he']
  exact (abs_sub _ _).trans (add_le_add ha hb)
end TensorExpansion
end SquareDifference
namespace SquareDifference
open Finset
section TensorFreeze
variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {X : J → Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
  (M L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
noncomputable def zhe (B : Finset J) : ((V → ∀j,X j) → ℝ) →ₗ[ℝ] ℝ where
  toFun F := zm M (fun z => zm L (fun x => F (fun v j => if j∈B then z v j else x v j)))
  map_add' F G := by
    simp only [Pi.add_apply]
    simp only [←Pi.add_def,map_add]
  map_smul' c F := by
    simp only [Pi.smul_apply,←Pi.smul_def,map_smul,RingHom.id_apply]
lemma zkG (B : Finset J) (hL : ∀j,L j (fun _ => 1)=1)
    (hML : ∀j,j∉B → M j=L j) (F : (V → ∀j,X j) → ℝ) :
    zm M (fun z => zm L (fun x => F (fun v j => if j∈B then z v j else x v j)))=zm M F := by
  have hd (y : V → ∀j,X j) : zy (zhe M L B) y=zy (zm M) y := by
    change zm M (fun z => zm L (fun x => if (fun v j => if j∈B then z v j else x v j)=y then 1 else 0))=_
    have hind (z x : V → ∀j,X j) :
        (if (fun v j => if j∈B then z v j else x v j)=y then (1:ℝ) else 0)=
        ∏j,if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
          else (if (fun v => x v j)=(fun v => y v j) then 1 else 0) := by
      have he : (fun v j => if j∈B then z v j else x v j)=y ↔
          ∀j,(if j∈B then (fun v => z v j) else (fun v => x v j))=(fun v => y v j) := by
        constructor
        · intro h j; funext v; simpa only [ite_apply] using congrFun (congrFun h v) j
        · intro h; funext v j; simpa only [ite_apply] using congrFun (h j) v
      simp only [he]
      rw [←zdP]
      apply prod_congr rfl
      intro j _
      split_ifs <;> rfl
    simp_rw [hind]
    have hi (z : V → ∀j,X j) :
        zm L (fun x => ∏j,if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
          else (if (fun v => x v j)=(fun v => y v j) then 1 else 0))=
        ∏j,if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
          else zy (L j) (fun v => y v j) := by
      rw [zcS L (fun j w => if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
        else (if w=(fun v => y v j) then 1 else 0))]
      apply prod_congr rfl
      intro j _
      by_cases hj : j∈B
      · simp only [hj,ite_true]
        by_cases hz : (fun v => z v j)=(fun v => y v j)
        · simp only [hz,ite_true,hL]
        · simp only [hz,ite_false]
          exact (L j).map_zero
      · simp only [hj,ite_false,zy]
    simp_rw [hi]
    rw [zcS M (fun j w => if j∈B then (if w=(fun v => y v j) then 1 else 0)
      else zy (L j) (fun v => y v j)),ziF]
    apply prod_congr rfl
    intro j _
    by_cases hj : j∈B
    · simp only [hj,ite_true,zy]
    · simp only [hj,ite_false,hML j hj]
      simpa only [Pi.smul_def,smul_eq_mul,mul_one,hL] using
        (L j).map_smul (zy (L j) (fun v => y v j)) (fun _ => (1:ℝ))
  change zhe M L B F=zm M F
  rw [zdk (zhe M L B),zdk (zm M)]
  exact sum_congr rfl (fun y _ => congrArg (fun t => t*F y) (hd y))
end TensorFreeze
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section TensorPair
variable {J V : Type*} [Fintype J] [instDecidableEqJ : DecidableEq J] [Fintype V] [DecidableEq V]
  {X Ω : J → Type*} [instFintypeXj : ∀j,Fintype (X j)] [∀j,DecidableEq (X j)] [∀j,Fintype (Ω j)]
  (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (u v : V)
  (a b : ∀j,Ω j → X j)
end TensorPair
section PiProduct
variable {J : Type*} [Fintype J] [DecidableEq J] {X Y : J → Type*}
  [∀j,Fintype (X j)] [∀j,Fintype (Y j)]
end PiProduct
section FrozenPair
variable [Fintype za] [DecidableEq za]
open LiftAnalysis.SquareDifference PairBridge
variable {J : Type*} [Fintype J] [DecidableEq J]
  (p : J → ℕ) [∀j,Fact (p j).Prime] (hp : ∀j,zG ≤ (p j:ℝ))
end FrozenPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section Localized
variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {X : J → Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
  (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
  (hL : ∀j F,(∀z,0≤F z) → 0≤L j F) (hm : ∀j,L j (fun _ => 1)=1)
end Localized
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section PieceBound
variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  (p : J → ℕ) [∀j,Fact (p j).Prime]
end PieceBound
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Truncate
variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [instFactNatPrimepj : ∀j,Fact (p j).Prime]
end Truncate
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section KernelPair
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i,Fact (p i).Prime] (hinj : Function.Injective p)
  (R : Finset I) (c : ∀i,ZMod (p i))
end KernelPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Reindex
variable {J K : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] [instFintypeK : Fintype K] [instDecidableEqK : DecidableEq K]
  (p : J → ℕ) (m : K → ℕ) [instNeZeropj : ∀j,NeZero (p j)] [∀k,NeZero (m k)]
  (e : K ≃ J) (hm : m=fun k => p (e k))
end Reindex
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Indexed
variable {S J : Type*} [instFintypeS : Fintype S] [instDecidableEqS : DecidableEq S] [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ)
abbrev zI : S ⊕ J → ℕ := Sum.elim ps p
end Indexed
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Extended
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime]
end Extended
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Selected
variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
end Selected
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section Coefficient
variable {J : Type*} [Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
end Coefficient
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Small
variable {S : Type*} [Fintype S] [instDecidableEqS : DecidableEq S] (ps : S → ℕ)
noncomputable def zl : ℕ := ∏s,ze (ps s)
lemma zkY {S : Type*}
    [Fintype S]
    [DecidableEq S]
    (ps : S → ℕ) (s : S) : ze (ps s)∣zl ps := dvd_prod_of_mem _ (mem_univ s)
end Small
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Roots
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [instFactNatPrimepsi : ∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Roots
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section LowPair
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end LowPair
section PairTail
variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
end PairTail
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section FullPair
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end FullPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section GenericLow
variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  (p : J → ℕ) [∀j,Fact (p j).Prime]
end GenericLow
section Retained
variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [instFactNatPrimepj : ∀j,Fact (p j).Prime]
end Retained
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
end SquareDifference
namespace SquareDifference
lemma zyN {X : Type*} [Fintype X] [Nonempty X]
    (P : X → Prop) [DecidablePred P] (hP : ∃x,P x) :
    0<(𝔼 x,if P x then (1:ℝ) else 0) := by
  obtain ⟨x,hx⟩ := hP
  rw [expect_eq_sum_div_card]
  apply div_pos _ (by exact_mod_cast Fintype.card_pos)
  apply sum_pos' (fun _ _ => by positivity)
  exact ⟨x,mem_univ x,by rw [if_pos hx]; norm_num⟩
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zlb {V X I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [Nonempty I] (Llaw : ((V → X) → ℝ) →ₗ[ℝ] ℝ)
    (f : V → I → X → ℝ) (c : ℝ) :
    zj Llaw (fun v x => c*(𝔼 i,f v i x))=
      c^(Fintype.card V)*(𝔼 a : V → I,zj Llaw (fun v => f v (a v))) := by
  unfold zj
  have he (z : V → X) : (∏v,c*(𝔼 i,f v i (z v)))=
      c^(Fintype.card V)*(𝔼 a : V → I,∏v,f v (a v) (z v)) := by
    rw [prod_mul_distrib,prod_const,card_univ]
    congr 1
    exact (zdV (fun v i => f v i (z v))).symm
  simp_rw [he]
  rw [show (fun z : V → X => c^(Fintype.card V)*(𝔼 a : V → I,∏v,f v (a v) (z v)))=
    c^(Fintype.card V) • (fun z => 𝔼 a : V → I,∏v,f v (a v) (z v)) by rfl,
    map_smul,smul_eq_mul,zgf]
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Low
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Low
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zlc {x : ℝ} (hx : 0≤x) {m n : ℕ} (hmn : m≤n) :
    x^m≤1+x^n := by
  by_cases h : x≤1
  · exact (pow_le_one₀ hx h).trans (le_add_of_nonneg_right (pow_nonneg hx _))
  · exact (pow_le_pow_right₀ (le_of_not_ge h) hmn).trans (le_add_of_nonneg_left zero_le_one)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
noncomputable def zg : ℝ := 1/100000
noncomputable def zW : ℝ := 1/64
noncomputable def zh (d : ℕ) : ℝ := zg*zW/(1000*((d:ℝ)+1))
noncomputable def zav (d : ℕ) : ℝ := zW*zh d/4
noncomputable def zA (d : ℕ) : ℝ := zW*zh d/(100*((d:ℝ)+1))
noncomputable def zw (N : ℕ) (a : ℝ) : ℕ := ⌊(N:ℝ)^a⌋₊
noncomputable def zaw (N D : ℕ) : ℕ := ⌈(N:ℝ)/(D:ℝ)^2⌉₊
lemma zbJ : 0<zg := by norm_num [zg]
lemma zeV : zg≤1 := by norm_num [zg]
lemma zcL : 0<zW := by norm_num [zW]
lemma zcj (d : ℕ) : 0<zh d := by
  unfold zh
  exact div_pos (mul_pos zbJ zcL) (by positivity)
lemma zfI (d : ℕ) : zh d≤ zg*zW/1000 := by
  unfold zh
  apply div_le_div_of_nonneg_left (mul_nonneg zbJ.le zcL.le) (by norm_num)
  nlinarith [Nat.cast_nonneg (α:=ℝ) d]
lemma zeW (d : ℕ) : zh d<1/4 :=
  (zfI d).trans_lt (by norm_num [zg,zW])
lemma zyW (d : ℕ) : 0<zav d := by
  unfold zav; exact div_pos (mul_pos zcL (zcj d)) (by norm_num)
lemma zeX (d : ℕ) : 0<zA d := by
  unfold zA; exact div_pos (mul_pos zcL (zcj d)) (by positivity)
lemma zdd (C a b : ℝ) (hab : a<b) :
    ∀ᶠ N : ℕ in atTop,C*(N:ℝ)^a≤(N:ℝ)^b := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [h,eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  calc
    _ ≤ (N:ℝ)^(b-a)*(N:ℝ)^a := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [←Real.rpow_add hN0]; congr 1; ring
lemma zcv (N : ℕ) (a : ℝ) : (zw N a:ℝ)≤(N:ℝ)^a :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
lemma zyX (N L : ℕ) (a b : ℝ) (h : (N:ℝ)^a≤(L:ℝ)^b) :
    zw N a≤zw L b := Nat.floor_mono h
lemma zdK (N : ℕ) (hN : 1≤N) (a : ℝ) (ha : 0≤a) : 0<zw N a := by
  exact Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hN) ha)
lemma zek (N : ℕ) (hN : 1≤N) (a : ℝ) (ha : a≤1) : zw N a≤N := by
  have hh := (zcv N a).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ha)
  rw [Real.rpow_one] at hh
  exact_mod_cast hh
lemma zhi (N : ℕ) (a : ℝ) (h : 2≤(N:ℝ)^a) :
    (N:ℝ)^a/2≤(zw N a:ℝ) := by
  have hf := Nat.lt_floor_add_one ((N:ℝ)^a)
  change (N:ℝ)^a<(zw N a:ℝ)+1 at hf
  linarith
lemma zld (N D : ℕ) (hN : 0<N) (hD : 0<D) : 0<zaw N D := by
  apply Nat.ceil_pos.mpr
  exact div_pos (by exact_mod_cast hN) (pow_pos (by exact_mod_cast hD) _)
lemma zhj (N D : ℕ) : (N:ℝ)/(D:ℝ)^2≤(zaw N D:ℝ) := Nat.le_ceil _
lemma zle (N D : ℕ) (hD : 0<D) : N≤D^2*zaw N D := by
  have h := (div_le_iff₀ (pow_pos (show (0:ℝ)<D by exact_mod_cast hD) 2)).mp (zhj N D)
  have hh : (N:ℝ)≤(D:ℝ)^2*(zaw N D:ℝ) := by simpa only [mul_comm] using h
  exact_mod_cast hh
lemma zlf (N D : ℕ) (hN : 2≤N) (hD : 2≤D) : zaw N D<N := by
  have h0 : 0≤(N:ℝ)/(D:ℝ)^2 := by positivity
  have h := Nat.ceil_lt_add_one h0
  have hD4 : (4:ℝ)≤(D:ℝ)^2 := by
    have hd : (2:ℝ)≤D := by exact_mod_cast hD
    nlinarith
  have hd := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) N) (by norm_num : (0:ℝ)<4) hD4
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hh : (zaw N D:ℝ)<N := by dsimp only [zaw]; linarith
  exact_mod_cast hh
lemma zlg (N D : ℕ) (hN : 0<N) (hD : 0<D) :
    1≤(D:ℝ)^2*(zaw N D:ℝ)/N ∧
      (D:ℝ)^2*(zaw N D:ℝ)/N<1+(D:ℝ)^2/N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hd : (0:ℝ)<(D:ℝ)^2 := pow_pos (by exact_mod_cast hD) _
  constructor
  · apply (le_div_iff₀ hn).mpr
    simpa only [one_mul] using (show (N:ℝ)≤(D:ℝ)^2*(zaw N D:ℝ) by exact_mod_cast zle N D hD)
  · have hh := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (show 0≤(N:ℝ)/(D:ℝ)^2 by positivity)) hd
    change (D:ℝ)^2*(zaw N D:ℝ)<(D:ℝ)^2*((N:ℝ)/(D:ℝ)^2+1) at hh
    apply (div_lt_iff₀ hn).mpr
    convert hh using 1; field_simp
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
lemma zyY (d : ℕ) : zh d < zg/2 :=
  (zfI d).trans_lt (by norm_num [zg,zW])
lemma zlh (a : ℝ) (ha : 0<a) (ha5 : 5*a<1) :
    ∀ᶠ N : ℕ in atTop,zdt N (zw N a) := by
  have hh := zdd 2 a 1 (by linarith)
  filter_upwards [hh,eventually_ge_atTop 1] with N hN hN1
  refine ⟨by omega,zdK N hN1 a ha.le,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (zcv N a) (by norm_num)).trans (by simpa only [Real.rpow_one] using hN)
  · calc
      (zw N a:ℝ)^5 ≤ ((N:ℝ)^a)^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) (zcv N a) _
      _ = (N:ℝ)^(5*a) := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 1; ring
      _ ≤ N := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ha5.le
lemma zyZ (d M N q : ℕ) (hN : 1≤N)
    (hq : (q:ℝ)≤(N:ℝ)^(zh d)) (hD : 0<M*q)
    (hscale : (M:ℝ)^2*(N:ℝ)^(2*zh d+(1:ℝ)/2)≤N) :
    (N:ℝ)^((1:ℝ)/2)≤(zaw N (M*q):ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hd : (0:ℝ)<(M*q:ℕ) := by exact_mod_cast hD
  apply le_trans _ (zhj N (M*q))
  apply (le_div_iff₀ (pow_pos hd 2)).mpr
  calc
    _ = (M:ℝ)^2*(q:ℝ)^2*(N:ℝ)^((1:ℝ)/2) := by push_cast; ring
    _ ≤ (M:ℝ)^2*((N:ℝ)^(zh d))^2*(N:ℝ)^((1:ℝ)/2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (sq_nonneg _)) (by positivity)
    _ = (M:ℝ)^2*(N:ℝ)^(2*zh d+(1:ℝ)/2) := by
      rw [←Real.rpow_mul_natCast hn.le, mul_assoc,←Real.rpow_add hn]
      congr 2; ring
    _ ≤ N := hscale
lemma zza (N L : ℕ) (h : (N:ℝ)^((1:ℝ)/2)≤(L:ℝ)) :
    zw N (zg/2)≤zw L zg := by
  apply zyX
  calc
    _ = ((N:ℝ)^((1:ℝ)/2))^zg := by rw [←Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h zbJ.le
lemma zzb (d N q : ℕ) (hq : (q:ℝ)≤(N:ℝ)^(zh d))
    (hN : 1≤N) (hlower : 2≤(N:ℝ)^zg)
    (hscale : 2*(N:ℝ)^(zg/2+zh d)≤(N:ℝ)^zg) :
    zw N (zg/2)*q≤zw N zg := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh : (zw N (zg/2):ℝ)*(q:ℝ)≤(zw N zg:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(zg/2)*(N:ℝ)^(zh d) :=
        mul_le_mul (zcv N _) hq (Nat.cast_nonneg _) (by positivity)
      _ = (N:ℝ)^(zg/2+zh d) := (Real.rpow_add hn _ _).symm
      _ ≤ (N:ℝ)^zg/2 := by linarith
      _ ≤ _ := zhi N zg hlower
  exact_mod_cast hh
lemma zzc (d M : ℕ) (hM : 2≤M) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,0<q → (q:ℝ)≤(N:ℝ)^(zh d) →
      let L := zaw N (M*q)
      let Q := zw N zg
      let H := zw N (zg/2)
      let Qc := zw L zg
      0<L ∧ L<N ∧ (N:ℝ)^((1:ℝ)/2)≤L ∧
        zdt N Q ∧ zdt L Qc ∧ Q≤N ∧ Qc≤N ∧
        0<H ∧ H*q≤Q ∧ H≤Qc ∧ N≤(M*q)^2*L ∧
        1≤((M*q:ℕ):ℝ)^2*L/N ∧ ((M*q:ℕ):ℝ)^2*L/N≤2 := by
  have hsz := zlh zg zbJ (by norm_num [zg])
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hsz
  have hs := zdd ((M:ℝ)^2) (2*zh d+(1:ℝ)/2) 1 (by have := zeW d; linarith)
  have hcut := zdd 2 (zg/2+zh d) zg (by have := zyY d; linarith)
  have hl := ((tendsto_rpow_atTop zbJ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hchild := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop N₀
  have hfactor := zdd ((M:ℝ)^2) (2*zh d) 1 (by have := zeW d; linarith)
  filter_upwards [hs,hcut,hl,hchild,hfactor,hsz,eventually_ge_atTop 2] with N hs hcut hl hchild hfac hsz hN
  intro q hq hq'
  dsimp only
  have hd : 2≤M*q := (by simpa only [mul_one] using Nat.mul_le_mul hM (show 1≤q by omega))
  have hn : 0<N := by omega
  have hhalf := zyZ d M N q (by omega) hq' (by omega) (by simpa only [Real.rpow_one] using hs)
  have hL0 := zld N (M*q) hn (by omega)
  have hLle := zlf N (M*q) hN hd
  have hLc : N₀≤zaw N (M*q) := by exact_mod_cast hchild.trans hhalf
  have hF := zlg N (M*q) hn (by omega)
  refine ⟨hL0,hLle,hhalf,hsz,hN₀ _ hLc,
    zek N (by omega) _ zeV,
    (zek _ (by omega) _ zeV).trans hLle.le,
    zdK N (by omega) _ (by have := zbJ; linarith),
    zzb d N q hq' (by omega) hl hcut,zza N _ hhalf,
    zle N (M*q) (by omega),hF.1,?_⟩
  have hnorm : ((M*q:ℕ):ℝ)^2≤N := by
    calc
      _ = (M:ℝ)^2*(q:ℝ)^2 := by push_cast; ring
      _ ≤ (M:ℝ)^2*((N:ℝ)^(zh d))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _) (sq_nonneg _)
      _ = (M:ℝ)^2*(N:ℝ)^(2*zh d) := by
        rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 2; ring
      _ ≤ N := by simpa only [Real.rpow_one] using hfac
  have hr : ((M*q:ℕ):ℝ)^2/N≤1 := (div_le_one (by exact_mod_cast hn)).mpr hnorm
  linarith [hF.2]
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
lemma zzd (d : ℕ) :
    zh d+(d:ℝ)*zA d+zav d<zg*zW/3 := by
  have ht := zcj d
  have hd : 0≤(d:ℝ) := Nat.cast_nonneg _
  have hl : (d:ℝ)*zA d≤ zh d/100 := by
    unfold zA
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    rw [show (d:ℝ)*(zW*zh d/(100*((d:ℝ)+1)))*100=
        zW*zh d*((d:ℝ)/((d:ℝ)+1)) by field_simp]
    have hf : (d:ℝ)/((d:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      _ ≤ zW*zh d := mul_le_of_le_one_right (mul_nonneg zcL.le ht.le) hf
      _ ≤ zh d := by unfold zW; linarith
  have hs : zav d≤ zh d/4 := by unfold zav zW; linarith
  have hb := zfI d
  have hp : 0<zg*zW := mul_pos zbJ zcL
  linarith
lemma zhk (a b : ℝ) (hb : 0<b) (hba : b<a) :
    ∀ᶠ N : ℕ in atTop,(N:ℝ)^b≤(zw N a:ℝ) := by
  have ha : 0<a := hb.trans hba
  have hh := zdd 2 b a hba
  have htwo := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hh,htwo] with N hh htwo
  exact (by linarith : (N:ℝ)^b≤(N:ℝ)^a/2).trans (zhi N a htwo)
lemma zze (d M N H q : ℕ) (C l : ℝ) (hN : 1≤N) (hC : 0≤C)
    (hl : 0≤l) (hl2 : l≤2)
    (hH : (N:ℝ)^(zg/3)≤(H:ℝ)) (hq : (q:ℝ)≤(N:ℝ)^(zh d)) :
    (d:ℝ)*(H:ℝ)^(-zW)*(C*(N:ℝ)^(zA d))^d*
      (l^d+(q:ℝ)*(M:ℝ)^d)≤
      ((d:ℝ)*C^d*((2:ℝ)^d+(M:ℝ)^d))*(N:ℝ)^(-zav d) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hnp : (1:ℝ)≤N := by exact_mod_cast hN
  have hg : (H:ℝ)^(-zW)≤(N:ℝ)^(-(zg*zW/3)) := by
    calc
      _ ≤ ((N:ℝ)^(zg/3))^(-zW) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn _) hH (neg_nonpos.mpr zcL.le)
      _ = _ := by rw [←Real.rpow_mul hn.le]; congr 1; ring
  have hlq : l^d+(q:ℝ)*(M:ℝ)^d≤((2:ℝ)^d+(M:ℝ)^d)*(N:ℝ)^(zh d) := by
    have ht : 1≤(N:ℝ)^(zh d) := Real.one_le_rpow hnp (zcj d).le
    calc
      _ ≤ (2:ℝ)^d+(N:ℝ)^(zh d)*(M:ℝ)^d :=
        add_le_add (pow_le_pow_left₀ hl hl2 _) (mul_le_mul_of_nonneg_right hq (by positivity))
      _ ≤ _ := by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) d]
  calc
    _ ≤ (d:ℝ)*(N:ℝ)^(-(zg*zW/3))*(C*(N:ℝ)^(zA d))^d*
        (((2:ℝ)^d+(M:ℝ)^d)*(N:ℝ)^(zh d)) := by
      apply mul_le_mul _ hlq (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) (by positivity)
    _ = ((d:ℝ)*C^d*((2:ℝ)^d+(M:ℝ)^d))*
        (N:ℝ)^(-(zg*zW/3)+zA d*d+zh d) := by
      rw [mul_pow,←Real.rpow_mul_natCast hn.le]
      rw [Real.rpow_add hn,Real.rpow_add hn]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hnp
      have := zzd d
      nlinarith
noncomputable def zcd (d M N : ℕ) : ℝ :=
  (1+(M:ℝ)^2*(N:ℝ)^(2*zh d-1))^d
lemma zli (d M N : ℕ) : 0≤zcd d M N := by unfold zcd; positivity
lemma zzf (d M : ℕ) : Tendsto (fun N : ℕ => zcd d M N) atTop (𝓝 1) := by
  have ht : 0<1-2*zh d := by have := zeW d; linarith
  have hh := (tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop
  have he : -(1-2*zh d)=2*zh d-1 := by ring
  have hh' : Tendsto (fun N : ℕ => (N:ℝ)^(2*zh d-1)) atTop (𝓝 0) := by
    simpa only [he,Function.comp_def] using hh
  have h : Tendsto (fun N : ℕ => (1+(M:ℝ)^2*(N:ℝ)^(2*zh d-1))^d) atTop (𝓝 ((1+(M:ℝ)^2*0)^d)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hh')).pow d
  simpa only [mul_zero,add_zero,one_pow,zcd] using h
lemma zzg (d M N q : ℕ) (hN : 0<N) (hD : 0<M*q)
    (hq : (q:ℝ)≤(N:ℝ)^(zh d)) :
    (((M*q:ℕ):ℝ)^2*(zaw N (M*q):ℝ)/N)^d≤zcd d M N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  apply pow_le_pow_left₀ (by positivity)
  have hh := (zlg N (M*q) hN hD).2.le
  apply hh.trans
  apply add_le_add_right
  calc
    ((M*q:ℕ):ℝ)^2/(N:ℝ) ≤ ((M:ℝ)^2*((N:ℝ)^(zh d))^2)/N := by
      apply div_le_div_of_nonneg_right _ hn.le
      push_cast
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (sq_nonneg _)
    _ = (M:ℝ)^2*(N:ℝ)^(2*zh d-1) := by
      rw [←Real.rpow_mul_natCast hn.le,Real.rpow_sub hn,Real.rpow_one]
      ring_nf
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zzh (M : ℕ) [NeZero M] (hM2 : 2≤M) :
    ∃C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime],
      Function.Injective p → (∀j,zaQ≤(p j:ℝ)) →
      (∀j,zbj≤(p j:ℝ)) → (∀j,M.Coprime (p j)) →
      ∀(B : Finset J),(∏j∈B,p j:ℝ)≤(N:ℝ)^(zh (Fintype.card za)) →
      ∀(s : ZMod M) (z : zb p) (A : Finset ℕ),A⊆range N → zaT A →
      ∀K : ℝ,0≤K →
      (∀A' : Finset ℕ,A'⊆range (zaw N (M*(∏j∈B,p j))) → zaT A' →
        zcK p (zaw N (M*(∏j∈B,p j)))
          (zw (zaw N (M*(∏j∈B,p j))) zg) A'≤K) →
      zv (zK p)
        (fun x => zN p N (zw N zg)
          (zF M A s) (zs B z x))≤
      zcd (Fintype.card za) M N*K+C*(N:ℝ)^(-zav (Fintype.card za)) := by
  let d := Fintype.card za
  obtain ⟨C,hC,hb⟩ := zxg (zA d) (zeX d)
  let E : ℝ := (d:ℝ)*C^d*((2:ℝ)^d+(M:ℝ)^d)
  refine ⟨E+1,by dsimp [E]; positivity,?_⟩
  have he := zhk (zg/2) (zg/3)
    (by have := zbJ; linarith) (by have := zbJ; linarith)
  filter_upwards [zzc d M hM2,he,eventually_ge_atTop 1] with N hscale he hN
  intro J _ _ p _ hinj hcond href hM B hB s z A hA hfree K hK hchild
  let q := ∏j∈B,p j
  have hq : 0<q := prod_pos (fun j _ => (Fact.out : (p j).Prime).pos)
  have hq' : (q:ℝ)≤(N:ℝ)^(zh d) := by exact_mod_cast hB
  obtain ⟨hL,hLN,hhalf,hsize,hsize',hQN,hQcN,hH,hHQ,hHQc,hcover,hl1,hl2⟩ := hscale q hq hq'
  have ht := hb p hinj hcond href M hM N (zw N zg)
    (zw N (zg/2)) (zaw N (M*q))
    (zw (zaw N (M*q)) zg) B s z hsize hsize' hQN hQcN
    hH hHQ hHQc hcover A hA hfree K hK hchild
  have herr := zze d M N (zw N (zg/2)) q C
    (((M*q:ℕ):ℝ)^2*(zaw N (M*q):ℝ)/N) hN hC.le (by positivity) hl2 he hq'
  have hfactor := zzg d M N q (by omega) (Nat.mul_pos (by omega) hq) hq'
  have herr' := herr.trans (mul_le_mul_of_nonneg_right
    (show E≤E+1 from le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (Nat.cast_nonneg N) (-zav d)))
  have hb' := add_le_add (mul_le_mul_of_nonneg_right hfactor hK) herr'
  apply ht.trans
  simpa only [d,E,zW,Nat.cast_prod,q,neg_div] using hb'
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Ordered
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Ordered
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Global
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Global
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zzx {p : ℕ} [Fact p.Prime]
    (hp : zG≤(p:ℝ)) (v : za) (f : ZMod p → ℝ) :
    zcp (fun z => f (z v))=zbb p*(𝔼 x,f x) := by
  have h := congrArg (fun L : ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ => L (fun z => f (z v))) (ziB hp)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,zfp hp,zgh hp] at h
  linarith
lemma zzy {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X : J → Type*} [∀j,Fintype (X j)]
    [∀j,DecidableEq (X j)]
    (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (v : V) (c : J → ℝ)
    (hm : ∀j (g : X j → ℝ),L j (fun z => g (z v))=c j*(𝔼 x,g x))
    (f : (∀j,X j) → ℝ) : zm L (fun z => f (z v))=(∏j,c j)*(𝔼 x,f x) := by
  have hd (a : ∀j,X j) : zm L (fun z => if z v=a then 1 else 0)=
      (∏j,c j)*(Fintype.card (∀j,X j) : ℝ)⁻¹ := by
    have he (z : V → ∀j,X j) : (if z v=a then (1:ℝ) else 0)=
        ∏j,if z v j=a j then 1 else 0 := by
      rw [zdP]
      congr 1
      exact propext (funext_iff)
    simp_rw [he]
    rw [zcS L (fun j z => if z v=a j then 1 else 0)]
    have hh (j : J) : L j (fun z => if z v=a j then (1:ℝ) else 0)=
        c j*(𝔼 x : X j, if x=a j then (1:ℝ) else 0) := hm j (fun x => if x=a j then 1 else 0)
    simp_rw [hh]
    simp only [prod_mul_distrib,expect_eq_sum_div_card,card_univ,sum_ite_eq',mem_univ,ite_true,
      one_div,←prod_inv_distrib,Fintype.card_pi,Nat.cast_prod]
  have hf : (fun z : V → ∀j,X j => f (z v))=
      ∑a : ∀j,X j,f a • (fun z => if z v=a then (1:ℝ) else 0) := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
  rw [hf,map_sum]
  simp only [map_smul,smul_eq_mul,hd,←mul_assoc,←sum_mul,expect_eq_sum_div_card,card_univ,div_eq_mul_inv]
  ring
lemma zzz {V X : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] [Fintype X] [Nonempty X]
    (Llaw : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hpos : ∀F,(∀z,0≤F z) → 0≤Llaw F)
    (c : ℝ) (hc : 0≤c)
    (hmar : ∀(v : V) (g : X → ℝ),Llaw (fun z => g (z v))=c*(𝔼 x,g x))
    (F : V → X → ℝ) (R : ℝ) (hR : 1≤R)
    (hm : ∀v r,r+1=Fintype.card V → (𝔼 x,F v x^(2*r))≤R^(2*r)) :
    |zj Llaw F|≤c*(2*R^(2*Fintype.card V)) := by
  apply zgm Llaw hpos (fun v z => F v (z v)) _
  intro v
  rw [hmar v (fun x => |F v x|^(Fintype.card V))]
  apply mul_le_mul_of_nonneg_left _ hc
  have hd : 2≤Fintype.card V := Fintype.one_lt_card
  have hn : Fintype.card V≤2*(Fintype.card V-1) := by omega
  have hpow : R^(2*(Fintype.card V-1))≤R^(2*Fintype.card V) := pow_le_pow_right₀ hR (by omega)
  calc
    _ ≤ 𝔼 x : X,(1+|F v x|^(2*(Fintype.card V-1))) :=
      expect_le_expect (fun x _ => zlc (abs_nonneg _) hn)
    _ = 1+(𝔼 x : X,F v x^(2*(Fintype.card V-1))) := by
      rw [expect_add_distrib,Fintype.expect_const]
      simp only [(even_two_mul _).pow_abs]
    _ ≤ 1+R^(2*(Fintype.card V-1)) := add_le_add le_rfl (hm v (Fintype.card V-1) (by omega))
    _ ≤ _ := by have hp : 1≤R^(2*Fintype.card V) := one_le_pow₀ hR; linarith
section Mixed
variable {J : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
noncomputable def zba (B : Finset J) : ℝ := ∏j∈B,zbb (p j)
noncomputable def zbg (B : Finset J) : ((za → ∀j,ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ :=
  zci (fun j => zaj (p:=p j)) (fun j => zcp (p:=p j)) B
lemma zem {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (B : Finset J) : 0≤zba p B := prod_nonneg (fun _ _ => zgg _)
lemma zhn (B : Finset J) (F : (za → ∀j,ZMod (p j)) → ℝ) (hF : ∀z,0≤F z) :
    0≤zbg p B F := zxz _ _ (fun _ => zfm) (fun _ => ziA) B F hF
lemma zlm (hp : ∀j,zG≤(p j:ℝ)) (B : Finset J)
    (v : za) (g : (∀j,ZMod (p j)) → ℝ) :
    zbg p B (fun z => g (z v))=zba p B*(𝔼 x,g x) := by
  have h := zzy (fun j => if j∈B then zcp (p:=p j) else zaj (p:=p j))
    v (fun j => if j∈B then zbb (p j) else 1) (fun j f => by
      by_cases hj : j∈B
      · simp only [hj,ite_true]; exact zzx (hp j) v f
      · simp only [hj,ite_false,one_mul]; exact zfp (hp j) v f) g
  simpa only [prod_ite_mem,univ_inter,zbg,zci,zba] using h
lemma zzA (hp : ∀j,zG≤(p j:ℝ)) (B : Finset J) :
    zbg p B (fun _ : za → ∀j,ZMod (p j) => (1:ℝ))=zba p B := by
  have h := zlm p hp B (Classical.arbitrary za) (fun _ => (1:ℝ))
  simpa only [Fintype.expect_const,mul_one] using h
lemma zzB (hp : ∀j,zG≤(p j:ℝ)) (B : Finset J)
    (F : za → (∀j,ZMod (p j)) → ℝ) (R : ℝ) (hR : 1≤R)
    (hm : ∀v r,r+1=Fintype.card za → (𝔼 x,F v x^(2*r))≤R^(2*r)) :
    |zj (zbg p B) F|≤zba p B*(2*R^(2*Fintype.card za)) :=
  zzz _ (zhn p B) _ (zem p B)
    (zlm p hp B) F R hR hm
end Mixed
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zzC {V X : Type*} [Fintype V] [Nonempty V]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hd : ∀g,0≤zv L g)
    (hh : ∀F : V → X → ℝ,|zj L F|≤∏v,zP L (F v))
    (F : V → X → ℝ) (K : ℝ) (hK : 0≤K) (hF : ∀v,zv L (F v)≤K) :
    |zj L F|≤K := by
  apply (hh F).trans
  calc
    _ ≤ ∏_v : V,K^(1/(Fintype.card V:ℝ)) := by
      apply prod_le_prod (fun v _ => zez L hd (F v))
      intro v _
      exact Real.rpow_le_rpow (hd _) (hF v) (by positivity)
    _ = K := by
      rw [prod_const,card_univ,←Real.rpow_mul_natCast hK]
      rw [one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),Real.rpow_one]
lemma zln {X : Type*} (L : (X → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : L (fun _ => c)=c*L (fun _ => 1) := by
  rw [show (fun _ : X => c)=c • (fun _ : X => (1:ℝ)) by ext; simp]
  exact L.map_smul c (fun _ => (1:ℝ))
section Mixed
variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
lemma zzD (hp : ∀j,zG≤(p j:ℝ)) (B : Finset J)
    (F : (za → zb p) → ℝ) :
    zbg p B (fun z => zK p (fun x => F (fun v => zs B (z v) (x v))))=
      zbg p B F := by
  exact zkG (fun j => if j∈B then zcp (p:=p j) else zaj (p:=p j))
    (fun j => zaj (p:=p j)) B (fun j => zfl (hp j))
    (fun j hj => if_neg hj) F
lemma zzE (hp : ∀j,zG≤(p j:ℝ))
    (href : ∀j,zbj≤(p j:ℝ)) (B : Finset J)
    (F : za → zb p → ℝ) (K : ℝ) (hK : 0≤K)
    (hF : ∀(v : za) (z : zb p),
      zv (zK p) (fun x => F v (zs B z x))≤K) :
    |zj (zbg p B) F|≤zba p B*K := by
  unfold zj
  rw [←zzD p hp B]
  apply (ziE _ (zhn p B) _).trans
  calc
    _ ≤ zbg p B (fun _ => K) := by
      apply zdW _ (zhn p B)
      intro z
      exact zzC _ (zdQ p href)
        (zfo p href) (fun v x => F v (zs B (z v) x)) K hK
        (fun v => hF v (z v))
    _ = _ := by rw [zln,zzA p hp]; ring
end Mixed
lemma zzF (M : ℕ) [NeZero M] (hM2 : 2≤M) :
    ∃C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime],
      Function.Injective p → (∀j,max zG zaQ≤(p j:ℝ)) →
      (∀j,zbj≤(p j:ℝ)) → (∀j,M.Coprime (p j)) →
      ∀(B : Finset J),(∏j∈B,p j:ℝ)≤(N:ℝ)^(zh (Fintype.card za)) →
      ∀(s : za → ZMod M) (A : Finset ℕ),A⊆range N → zaT A →
      ∀K : ℝ,0≤K →
      (∀A' : Finset ℕ,A'⊆range (zaw N (M*(∏j∈B,p j))) → zaT A' →
        zcK p (zaw N (M*(∏j∈B,p j)))
          (zw (zaw N (M*(∏j∈B,p j))) zg) A'≤K) →
      |zj (zbg p B)
        (fun v => zN p N (zw N zg) (zF M A (s v)))|≤
      zba p B*(zcd (Fintype.card za) M N*K+C*(N:ℝ)^(-zav (Fintype.card za))) := by
  obtain ⟨C,hC,hb⟩ := zzh M hM2
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with N hb
  intro J _ _ p _ hinj hp href hcop B hB s A hA hfree K hK hchild
  exact zzE p (fun j => (le_max_left _ _).trans (hp j)) href B _ _
    (add_nonneg (mul_nonneg (zli _ _ _) hK) (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
    (fun v z => hb p hinj (fun j => (le_max_right _ _).trans (hp j)) href hcop B hB (s v) z A hA hfree K hK hchild)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section Small
variable {S : Type*} [Fintype S] [instDecidableEqS : DecidableEq S] (ps : S → ℕ) [∀s,Fact (ps s).Prime]
lemma zfK {S : Type*}
    [Fintype S]
    [DecidableEq S]
    (ps : S → ℕ)
    [∀ (s : S), Fact (Nat.Prime (ps s))] : 0<zl ps := prod_pos (fun s _ => zeP (Fact.out : (ps s).Prime))
end Small
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zzM {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    {X : J → Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
    (L E : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (hL : ∀j,L j (fun _ => 1)=1)
    (G : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (eta : J → ℝ)
    (heta : ∀j,eta j∈Set.Icc (0:ℝ) 1)
    (hdec : ∀j,L j-E j=(1-eta j) • G j) (F : V → (∀j,X j) → ℝ) :
    |zj (zm L) F|≤|zj (zm G) F|+
      ∑B∈(univ : Finset (Finset J)).erase ∅,|zj (zci L E B) F| :=
  zxC L E hL G eta heta hdec (fun z => ∏v,F v (z v))
lemma zzN {J : Type} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀j,Fact (p j).Prime]
    (L E : ∀j,((za → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀j,L j (fun _ => 1)=1)
    (G : ∀j,((za → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ) (eta : J → ℝ)
    (heta : ∀j,eta j∈Set.Icc (0:ℝ) 1)
    (hdec : ∀j,L j-E j=(1-eta j) • G j) (F : za → zb p → ℝ) :
    |zj (zm L) F|≤|zj (zm G) F|+
      ∑B∈(univ : Finset (Finset J)).erase ∅,|zj (zci L E B) F| :=
  zzM L E hL G eta heta hdec F
section Average
variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
lemma zzO {I : Type*} [Fintype I] (N Q : ℕ) (f : I → ℕ → ℝ) (x : zb p) :
    zN p N Q (fun n => 𝔼 i,f i n) x=(𝔼 i,zN p N Q (f i) x) := by
  change (∑U∈zU p Q,(N:ℝ)⁻¹*∑n∈range N,(𝔼 i,f i n)*LiftAnalysis.SquareDifference.zz p U (x-fun j => (n:ZMod (p j))))=_
  simp_rw [expect_mul]
  simp_rw [←expect_sum_comm,mul_expect]
  rw [←expect_sum_comm]
  rfl
lemma zzP (N Q M : ℕ) [NeZero M] (A : Finset ℕ) :
    zcK p N Q A=𝔼 s : za → ZMod M,
      zj (zK p) (fun v => zN p N Q (zF M A (s v))) := by
  have he (x : zb p) : zN p N Q (zaC A) x=
      𝔼 s : ZMod M,zN p N Q (zF M A s) x := by
    rw [←zzO]
    simp only [zxc]
  change zj (zK p) (fun _ => zN p N Q (zaC A))=_
  rw [show zN p N Q (zaC A)=(fun x => 𝔼 s : ZMod M,zN p N Q (zF M A s) x) from funext he]
  simpa only [one_mul,one_pow] using zlb
    (I:=ZMod M) (zK p) (fun (_v : za) (s : ZMod M) (x : zb p) => zN p N Q (zF M A s) x) 1
lemma zzQ : zbg p ∅=zK p := by
  rw [zbg,zkF]
  rfl
lemma zzR (hp : ∀j,zG≤(p j:ℝ))
    (heta : ∀j,zbb (p j)≤1) (F : za → zb p → ℝ) :
    |zj (zK p) F|≤
      |zj (zm (fun j => zac (p:=p j))) F|+
      ∑B∈(univ : Finset (Finset J)).erase ∅,|zj (zbg p B) F| := by
  exact zzN p (fun j => zaj (p:=p j)) (fun j => zcp (p:=p j))
    (fun j => zfl (p:=p j) (hp j)) (fun j => zac (p:=p j)) (fun j => zbb (p j))
    (fun j => ⟨zgg (p j),heta j⟩)
    (fun j => sub_eq_iff_eq_add.mpr (ziB (p:=p j) (hp j))) F
end Average
lemma zzS {I : Type*} [Fintype I] [Nonempty I] (P : I → Prop) [DecidablePred P]
    (F : I → ℝ) (G B : ℝ) (hg : ∀i,P i → |F i|≤G) (hb : ∀i,¬P i → |F i|≤B) :
    |𝔼 i,F i|≤(𝔼 i,if P i then (1:ℝ) else 0)*G+(1-(𝔼 i,if P i then (1:ℝ) else 0))*B := by
  apply (abs_expect_le _ _).trans
  calc
    _ ≤ 𝔼 i : I,((if P i then (1:ℝ) else 0)*G+(1-(if P i then (1:ℝ) else 0))*B) := by
      apply expect_le_expect
      intro i _
      split_ifs with hi
      · simpa only [one_mul,sub_self,zero_mul,add_zero] using hg i hi
      · simpa only [zero_mul,sub_zero,one_mul,zero_add] using hb i hi
    _ = _ := by rw [expect_add_distrib,←expect_mul,←expect_mul,expect_sub_distrib,Fintype.expect_const]
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
namespace SquareDifference
lemma zzT {x : ℝ} (hx : 2≤x) :
    ((x-1)/x)*(1+1/x^3)≤x/(x+1) := by
  have hx0 : 0<x := by linarith
  have hx1 : 0<x+1 := by linarith
  have he : ((x-1)/x)*(1+1/x^3)=((x-1)*(x^3+1))/(x*x^3) := by
    field_simp
  rw [he]
  apply (div_le_div_iff₀ (mul_pos hx0 (pow_pos hx0 3)) hx1).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0≤x-1 by linarith)]
lemma zzU (P L : ℕ) (hP : 2≤P) (hPL : P≤L) :
    (∏n∈Ico P L, (1+1/(n : ℝ)^3))≤
      ((P : ℝ)/(P-1))*(((L : ℝ)-1)/L) := by
  induction L, hPL using Nat.le_induction with
  | base =>
    simp only [Ico_self,prod_empty]
    have hP0 : (P : ℝ)≠0 := by exact_mod_cast (by omega : P≠0)
    have hP1 : (P : ℝ)-1≠0 := by
      have hpR : (2 : ℝ)≤P := by exact_mod_cast hP
      linarith
    field_simp
    norm_num
  | @succ L hPL ih =>
    rw [prod_Ico_succ_top hPL]
    have hL : (2 : ℝ)≤L := by exact_mod_cast hP.trans hPL
    have hC : 0≤(P : ℝ)/(P-1) := by
      have hpR : (2 : ℝ)≤P := by exact_mod_cast hP
      exact div_nonneg (by positivity) (by linarith)
    calc
      _ ≤ ((P : ℝ)/(P-1))*(((L : ℝ)-1)/L)*(1+1/(L : ℝ)^3) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ ((P : ℝ)/(P-1))*((L : ℝ)/(L+1)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (zzT hL) hC
      _ = _ := by push_cast; congr 1; ring
lemma zzV (S : Finset ℕ) (hS : ∀n∈S, 5≤n) :
    (∏n∈S, (1+1/(n : ℝ)^3))≤5/4 := by
  let L := max 5 (S.sup id+1)
  have hSL : S⊆Ico 5 L := by
    intro n hn
    apply mem_Ico.mpr
    refine ⟨hS n hn,?_⟩
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f:=id) hn)) (le_max_right _ _)
  have h1 : (∏n∈S, (1+1/(n : ℝ)^3))≤∏n∈Ico 5 L, (1+1/(n : ℝ)^3) := by
    apply prod_le_prod_of_subset_of_one_le hSL
    · intro n hn; positivity
    · intro n hn _; linarith [one_div_nonneg.mpr (show 0≤(n : ℝ)^3 by positivity)]
  apply h1.trans
  apply (zzU 5 L (by omega) (le_max_left _ _)).trans
  have hL : 0<(L : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0<5) (le_max_left _ _))
  norm_num
  have hq : ((L : ℝ)-1)/L≤1 := (div_le_one hL).mpr (by linarith)
  nlinarith
lemma zzW {I : Type*} [DecidableEq I]
    (S : Finset I) (p : I → ℕ) (hinj : Set.InjOn p (↑S : Set I))
    (hp : ∀i∈S, 5≤p i) (η : I → ℝ)
    (hη : ∀i∈S, 0≤η i) (hηp : ∀i∈S, η i≤1/(p i : ℝ)^3) :
    (∑B∈S.powerset.erase ∅, ∏i∈B, η i)≤1/4 := by
  classical
  have hprod : (∏i∈S, (1+η i))≤5/4 := by
    calc
      _ ≤ ∏i∈S, (1+1/(p i : ℝ)^3) := by
        apply prod_le_prod (fun i hi => by linarith [hη i hi])
        intro i hi
        linarith [hηp i hi]
      _ = ∏n∈S.image p, (1+1/(n : ℝ)^3) := (prod_image (f:=fun n : ℕ => (1 : ℝ)+1/(n : ℝ)^3) hinj).symm
      _ ≤ 5/4 := zzV (S.image p) (by
        intro n hn; obtain ⟨i,hi,rfl⟩ := mem_image.mp hn; exact hp i hi)
  have he : (∑B∈S.powerset.erase ∅, ∏i∈B, η i)+1=∏i∈S, (1+η i) := by
    rw [prod_one_add, ← sum_erase_add _ _ (empty_mem_powerset S)]
    simp only [prod_empty]
  linarith
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
section Budget
variable {J : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
lemma zzY {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (B : Finset J) : 1≤(∏j∈B,p j:ℝ) :=
  one_le_prod (fun j _ => by exact_mod_cast (Fact.out : (p j).Prime).one_lt.le)
lemma zzZ {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (h : ∀j,zbb (p j)≤1/(p j:ℝ)^4) (j : J) : zbb (p j)≤1 := by
  apply (h j).trans
  apply (div_le_one (pow_pos (by exact_mod_cast (Fact.out : (p j).Prime).pos) 4)).mpr
  exact one_le_pow₀ (by exact_mod_cast (Fact.out : (p j).Prime).one_lt.le)
lemma zlp (hinj : Function.Injective p) (hp : ∀j,5≤p j)
    (heta : ∀j,zbb (p j)≤1/(p j:ℝ)^4) :
    (∑B∈(univ : Finset (Finset J)).erase ∅,(∏j∈B,p j:ℝ)*zba p B)≤1/4 := by
  have hb := zzW (univ : Finset J) p hinj.injOn (fun j _ => hp j)
    (fun j => (p j:ℝ)*zbb (p j))
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (zgg _)) (fun j _ => ?_)
  · simpa only [powerset_univ,prod_mul_distrib,zba] using hb
  · have h0 : (p j:ℝ)≠0 := by exact_mod_cast (Fact.out : (p j).Prime).ne_zero
    calc
      _ ≤ (p j:ℝ)*(1/(p j:ℝ)^4) := mul_le_mul_of_nonneg_left (heta j) (Nat.cast_nonneg _)
      _ = _ := by field_simp
lemma zAa (hinj : Function.Injective p) (hp : ∀j,5≤p j)
    (heta : ∀j,zbb (p j)≤1/(p j:ℝ)^4) (N : ℕ) (hN : 0<N) (t : ℝ) :
    (∑B∈((univ : Finset (Finset J)).erase ∅).filter (fun B => (N:ℝ)^t<(∏j∈B,p j:ℝ)),zba p B)≤
      (N:ℝ)^(-t)/4 := by
  let S := ((univ : Finset (Finset J)).erase ∅).filter (fun B => (N:ℝ)^t<(∏j∈B,p j:ℝ))
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have he : (N:ℝ)^(-t)*(N:ℝ)^t=1 := by rw [←Real.rpow_add hn,neg_add_cancel,Real.rpow_zero]
  calc
    _ ≤ ∑B∈S,(N:ℝ)^(-t)*((∏j∈B,p j:ℝ)*zba p B) := by
      apply sum_le_sum
      intro B hB
      have hq := (mem_filter.mp hB).2.le
      have hh : 1≤(N:ℝ)^(-t)*(∏j∈B,p j:ℝ) := by
        rw [←he]; exact mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hn.le _)
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hh (zem p B)
    _ = (N:ℝ)^(-t)*∑B∈S,(∏j∈B,p j:ℝ)*zba p B := (mul_sum ..).symm
    _ ≤ (N:ℝ)^(-t)*(1/4) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn.le _)
      apply le_trans _ (zlp p hinj hp heta)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun B _ _ =>
        mul_nonneg (prod_nonneg (fun j _ => Nat.cast_nonneg _)) (zem p B))
    _ = _ := by ring
lemma zlq (hinj : Function.Injective p) (hp : ∀j,5≤p j)
    (heta : ∀j,zbb (p j)≤1/(p j:ℝ)^4) (S : Finset (Finset J))
    (hS : S⊆(univ : Finset (Finset J)).erase ∅) (a : ℝ) (ha : a≤1) :
    (∑B∈S,zba p B*(∏j∈B,p j:ℝ)^a)≤1/4 := by
  calc
    _ ≤ ∑B∈S,(∏j∈B,p j:ℝ)*zba p B := by
      apply sum_le_sum
      intro B _
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (zem p B)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (zzY p B) ha
    _ ≤ _ := le_trans (sum_le_sum_of_subset_of_nonneg hS (fun B _ _ =>
        mul_nonneg (prod_nonneg (fun j _ => Nat.cast_nonneg _)) (zem p B)))
      (zlp p hinj hp heta)
end Budget
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zAb (d N : ℕ) (C b η : ℝ) :
    η*(2*(C*(N:ℝ)^b)^(2*d))=η*((2*C^(2*d))*(N:ℝ)^(2*(d:ℝ)*b)) := by
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have he : b*((2*d:ℕ):ℝ)=2*(d:ℝ)*b := by push_cast; ring
  rw [he]
  ring
lemma zAc (M : ℕ) :
    ∃C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime],
      Function.Injective p → (∀j,zG≤(p j:ℝ)) →
      ∀(B : Finset J) (A : Finset ℕ) (s : za → ZMod M),
      |zj (zbg p B)
        (fun v => zN p N (zw N zg) (zF M A (s v)))|≤
      zba p B*(C*(N:ℝ)^(2*(Fintype.card za:ℝ)*zA (Fintype.card za))) := by
  let d := Fintype.card za
  obtain ⟨C,hC,hb⟩ := zhb (zA d) (zeX d)
  let C' := C*(M:ℝ)+1
  have hC' : 1≤C' := by dsimp [C']; nlinarith [Nat.cast_nonneg (α:=ℝ) M]
  refine ⟨2*C'^(2*d),mul_pos (by norm_num) (pow_pos (lt_of_lt_of_le zero_lt_one hC') _),?_⟩
  filter_upwards [zlh zg zbJ (by norm_num [zg]),eventually_ge_atTop 1] with N hsz hN
  intro J _ _ p _ hinj hp B A s
  have hR : 1≤C'*(N:ℝ)^(zA d) := one_le_mul_of_one_le_of_one_le hC'
    (Real.one_le_rpow (by exact_mod_cast hN) (zeX d).le)
  have hm (v : za) (r : ℕ) (hr : r+1=d) :
      (𝔼 x,zN p N (zw N zg) (zF M A (s v)) x^(2*r))≤
      (C'*(N:ℝ)^(zA d))^(2*r) := by
    apply (hb p hinj N (zw N zg) N hsz
      (zek N hN zg zeV) _ M (Nat.cast_nonneg _)
      (fun n _ => zfG M A (s v) n) _ (Subset.refl _) r (Or.inr hr)).trans
    apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    dsimp [C']; linarith
  have hh := zzB p hp B _ _ hR hm
  exact hh.trans_eq (zAb d N C' (zA d) (zba p B))
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
lemma zAd (N D : ℕ) (hN : 0<N) (hD : 0<D) (a : ℝ) (ha : 0≤a) :
    (zaw N D:ℝ)^(-a)≤(D:ℝ)^(2*a)*(N:ℝ)^(-a) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  calc
    _ ≤ ((N:ℝ)/(D:ℝ)^2)^(-a) := Real.rpow_le_rpow_of_nonpos (div_pos hn (pow_pos hd 2)) (zhj N D) (neg_nonpos.mpr ha)
    _ = _ := by
      rw [Real.div_rpow hn.le (sq_nonneg _),←Real.rpow_natCast_mul hd.le]
      norm_num only [Nat.cast_ofNat]
      rw [show (2:ℝ)*(-a)= -(2*a) by ring,Real.rpow_neg hd.le,div_inv_eq_mul,mul_comm]
lemma zAe (N M q : ℕ) (hN : 0<N) (hM : 0<M) (hq : 0<q) (a : ℝ) (ha : 0≤a) :
    (zaw N (M*q):ℝ)^(-a)≤(M:ℝ)^(2*a)*(N:ℝ)^(-a)*(q:ℝ)^(2*a) := by
  have hh := zAd N (M*q) hN (Nat.mul_pos hM hq) a ha
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hh
  exact hh.trans_eq (by ring)
lemma zAf (d : ℕ) :
    2*(d:ℝ)*zA d-zh d≤ -zav d := by
  have ht := zcj d
  have hd : (0:ℝ)<(d:ℝ)+1 := by positivity
  unfold zA zav
  unfold zW
  apply (sub_le_iff_le_add).mpr
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) ht.le]
lemma zAg (d N : ℕ) (hN : 1≤N) (C : ℝ) (hC : 0≤C) :
    ((N:ℝ)^(-zh d)/4)*(C*(N:ℝ)^(2*(d:ℝ)*zA d))≤
      C*(N:ℝ)^(-zav d) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : ((N:ℝ)^(-zh d)/4)*(C*(N:ℝ)^(2*(d:ℝ)*zA d))=
      (C/4)*(N:ℝ)^(2*(d:ℝ)*zA d-zh d) := by
    rw [show 2*(d:ℝ)*zA d-zh d= -zh d+2*(d:ℝ)*zA d by ring,Real.rpow_add hn]
    ring
  rw [he]
  apply mul_le_mul (by linarith : C/4≤C) _ (Real.rpow_nonneg hn.le _) hC
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (zAf d)
lemma zAh (M : ℕ) (hM : 0<M) (ρ σ : ℝ) (hρ : 0<ρ) (_ : ρ≤1) (hσ : 0<σ) :
    ∃a : ℝ,0<a ∧ a<σ ∧ 2*a≤1 ∧ (M:ℝ)^(2*a)*(1-3*ρ/4)<1 := by
  have hm : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  have hc : ContinuousAt (fun a : ℝ => (M:ℝ)^(2*a)*(1-3*ρ/4)) 0 :=
    ((Real.continuous_const_rpow hm).continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul_const _
  have hg : (M:ℝ)^(2*(0:ℝ))*(1-3*ρ/4)<1 := by simp only [mul_zero,Real.rpow_zero,one_mul]; linarith
  have he : ∀ᶠ a : ℝ in 𝓝 0,(M:ℝ)^(2*a)*(1-3*ρ/4)<1 ∧ a<σ ∧ a<(1:ℝ)/2 :=
    (hc.eventually (eventually_lt_nhds hg)).and ((eventually_lt_nhds hσ).and (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp he
  have hh := hb (show dist (δ/2) (0:ℝ)<δ by rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith)
  exact ⟨δ/2,by linarith,hh.2.1,by linarith [hh.2.2],hh.1⟩
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zAi {I : Type*} (S : Finset I) (w k : I → ℝ)
    (c e : ℝ) (hc : 0≤c) (he : 0≤e)
    (hwk : (∑i∈S,w i*k i)≤1/4) (hw : (∑i∈S,w i)≤1) :
    (∑i∈S,w i*(c*k i+e))≤c/4+e := by
  have heq : (∑i∈S,w i*(c*k i+e))=c*(∑i∈S,w i*k i)+e*(∑i∈S,w i) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [heq]
  nlinarith
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
namespace SquareDifference
structure zeZ {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    (ps : S → ℕ) (p : J → ℕ) [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime] (N : ℕ) : Prop where
  injective : Function.Injective (zI ps p)
  lower : ∀j,64≤p j
  mass : ∀j,max zG zaQ≤(p j:ℝ)
  reflection : ∀j,zbj≤(p j:ℝ)
  coprime : ∀j,(zl ps).Coprime (p j)
  zlr : ∀j,zbb (p j)≤1/(p j:ℝ)^4
  cover : ∀r : ℕ,r.Prime → r≤N → ∃i,zI ps p i=r
lemma zeZ.mono {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    {ps : S → ℕ} {p : J → ℕ} [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime]
    {N n : ℕ} (h : zeZ ps p N) (hn : n≤N) : zeZ ps p n :=
  ⟨h.injective,h.lower,h.mass,h.reflection,h.coprime,h.zlr,fun r hr hrn => h.cover r hr (hrn.trans hn)⟩
def zAk (P : ℕ) : Finset ℕ := (range P).filter Nat.Prime
abbrev zfL (P : ℕ) := ↥(zAk P)
def zbE (P : ℕ) : zfL P → ℕ := Subtype.val
instance zAP (P : ℕ) (s : zfL P) : Fact (zbE P s).Prime :=
  ⟨(mem_filter.mp s.property).2⟩
lemma zho (P : ℕ) (s : zfL P) : zbE P s<P := mem_range.mp (mem_filter.mp s.property).1
lemma zAp {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q≠p) :
    (ze q).Coprime p := by
  have hc := (Nat.coprime_primes hq hp).mpr hne
  by_cases h2 : q=2
  · subst q
    simpa only [ze,ite_true,show 2^3=8 by norm_num] using hc.pow_left 3
  · simpa only [ze,h2,ite_false] using hc
lemma zAr (P : ℕ) (hP : 3≤P) : 2 ≤ zl (zbE P) := by
  let s : zfL P := ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  have hd := zkY (zbE P) s
  have he : ze (zbE P s)=8 := by simp only [zbE,s,ze,ite_true]
  rw [he] at hd
  have hh := Nat.le_of_dvd (zfK (zbE P)) hd
  omega
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
lemma zAw (N : ℕ) (hN : 0<N) (E a σ κ D : ℝ)
    (hκ : 0≤κ) (hD : 1≤D) (he : E*(N:ℝ)^(a-σ)≤κ) :
    E*(N:ℝ)^(-σ)≤κ*(D*(N:ℝ)^(-a)) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  calc
    _ = (E*(N:ℝ)^(a-σ))*(N:ℝ)^(-a) := by
      rw [mul_assoc,←Real.rpow_add hn]
      congr 2
      ring
    _ ≤ κ*(N:ℝ)^(-a) := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hn.le _)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hD hκ
      rw [mul_one] at hh
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hn.le (-a))
end SquareDifference
end
end OAI
open OAI.SquareDifference Finset
lemma validity_expl (q:ℕ) [Fact q.Prime] (S:Finset (Fin zc)) (Y:zag S → ZMod q) :
   zaz S Y = (∏ e ∈ (by classical exact if S.card ≤ 80 then univ.filter fun e:zag S × zag S =>
         80+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate zn).card else ∅),
       (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) := by
 unfold zaz zay zbS zJ zbh zx
 congr!
lemma weight_expl (S:Finset (Fin zc)) (i:za → zS S):zbu S i = Real.exp (1/2 * ∑ v, ∑ w,(∑ b ∈ S, ∑ π:{π:Fin 24 × Fin 24 // π.1 < π.2},
         if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*((24:ℕ):ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
       if i v = i w then 1 else 0) := by
 unfold zbu zaJ zdg zap zab zaF zam
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma component_expl (q:ℕ) [Fact q.Prime] (S:Finset (Fin zc)) (G:(za → ZMod q) → ℝ) :
   zM S G = (let H := 24; let T := 80; let E := ({b // b ∉ S} → Equiv.Perm (Fin H)) × Fin ((H.factorial/2)^S.card)
     univ.expect fun Y:E → ZMod q => univ.expect fun i:(Fin (2*T+1) → Equiv.Perm (Fin H)) → Fin ((H.factorial/2)^S.card) =>
     (∏ e ∈ (by classical exact if S.card ≤ T then univ.filter fun e:E × E =>
         T+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate H).card else ∅),
       (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
     Real.exp (1/2 * ∑ v, ∑ w,(∑ b ∈ S, ∑ π:{π:Fin H × Fin H // π.1 < π.2},
         if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*(H:ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
       if i v = i w then 1 else 0) *
     G fun v => Y (fun b => v b.1,i v)) := by
 unfold zM
 simp only [validity_expl,weight_expl]
 rfl
lemma law_apply {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀ j,Fact (p j).Prime] (F:(za → ∀ j,ZMod (p j)) → ℝ) :
   zK p F = ∑ z : ∀ j,za → ZMod (p j),(∏ j,(zaP (p := p j) fun _ => 1)⁻¹ * zaP (p := p j) fun y => if y = z j then 1 else 0) * F (fun v j => z j v) := by
 unfold zK zm zy zaj
 simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,zdi]
open OAI.SquareDifference Finset Filter
namespace Adapter
lemma mass (q:ℕ) [Fact q.Prime] : zbb q = (zaP (p:=q) (fun _ => 1))⁻¹ * ∑ S ∈ (univ : Finset (Fin zc)).powerset,(if S.card ≤ zx+1 ∧ zx+1 ≤ S.card then zaW q S * zM (p:=q) S (fun _ => 1) else 0) := by
  unfold zbb zcp
  rw [LinearMap.smul_apply,smul_eq_mul,zdC]
  simp only [zcE, powerset_univ, sum_filter, ← le_antisymm_iff]
end Adapter
open OAI.LiftAnalysis.SquareDifference OAI.SquareDifference Finset Filter
open scoped BigOperators Topology
namespace Leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma transfer (M : ℕ) [NeZero M] (hM2 : 2≤M) (s0 : za → ZMod M) (τ : ℝ) :
   let ρ := (𝔼 s : za → ZMod M, if s=s0 then (1:ℝ) else 0)
   ∃E:ℝ,0<E ∧ ∀ᶠ N:ℕ in atTop,
     ∀{J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime],
     Function.Injective p → (∀j,64≤p j) →
     (∀j,max zG zaQ≤(p j:ℝ)) →
     (∀j,zbj≤(p j:ℝ)) → (∀j,M.Coprime (p j)) →
     (∀j,zbb (p j)≤1/(p j:ℝ)^4) →
     ∀a:ℝ,0≤a → 2*a≤1 → ∀D:ℝ,0≤D →
     (∀ n:ℕ,1≤n → n<N → ∀A' : Finset ℕ,A'⊆range n → zaT A' →
       zcK p n (zw n zg) A'≤D*(n:ℝ)^(-a)) →
     ∀A:Finset ℕ,A⊆range N → zaT A →
     |zj (zm (fun j => zac (p:=p j))) (fun v => zN p N (zw N zg) (zF M A (s0 v)))| ≤ (N:ℝ)^(-τ) →
     zcK p N (zw N zg) A≤E*(N:ℝ)^(-min τ (zav (Fintype.card za)))+
       zcd (Fintype.card za) M N*D*(N:ℝ)^(-a)*
         ((M:ℝ)^(2*a)*(1-3*ρ/4)) := by
 classical
 let d := Fintype.card za
 obtain ⟨Ct,hCt,ht⟩ := zzF M hM2
 obtain ⟨Cc,hCc,hc⟩ := zAc M
 let E := 1+Ct+Cc
 have hE:0<E := by dsimp [E]; linarith
 refine ⟨E,hE,?_⟩
 filter_upwards [ht,hc,eventually_ge_atTop 2] with N ht hc hN
 intro J _ _ p _ hinjp hp hmass href hcop heta a ha ha1 D hD hind A hA hfree hprincipal
 have hN1:1≤N := by omega
 have hN0:0<N := by omega
 have hmass' (j:J) := (le_max_left _ _).trans (hmass j)
 let q:Finset J → ℕ := fun B => ∏j∈B,p j
 have hq (B:Finset J):0<q B := prod_pos (fun j _ => (Fact.out:(p j).Prime).pos)
 let X := D*(M:ℝ)^(2*a)*(N:ℝ)^(-a)
 let T := zcd d M N
 let e := (N:ℝ)^(-zav d)
 have hX:0≤X := mul_nonneg (mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
 have hT:0≤T := zli _ _ _
 have he:0≤e := Real.rpow_nonneg (Nat.cast_nonneg _) _
 let F:(za → ZMod M) → za → zb p → ℝ :=
   fun s v => zN p N (zw N zg) (zF M A (s v))
 have hsmall (B:Finset J) (hB:(∏j∈B,p j:ℝ)≤(N:ℝ)^(zh d)) (s:za → ZMod M) :
     |zj (zbg p B) (F s)|≤zba p B*(T*(X*(∏j∈B,p j:ℝ)^(2*a))+Ct*e) := by
   have hL:0<zaw N (M*q B) := zld N _ hN0 (Nat.mul_pos (by omega) (hq B))
   have hLN:zaw N (M*q B)<N := zlf N _ hN (by nlinarith [hq B])
   have ht' := ht p hinjp hmass href hcop B hB s A hA hfree
     (D*(zaw N (M*q B):ℝ)^(-a))
     (mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _))
     (fun A' hA' hf => hind _ (by omega) hLN A' hA' hf)
   apply ht'.trans
   apply mul_le_mul_of_nonneg_left _ (zem p B)
   apply add_le_add _ le_rfl
   apply mul_le_mul_of_nonneg_left _ hT
   have hl := mul_le_mul_of_nonneg_left (zAe N M (q B) hN0 (by omega) (hq B) a ha) hD
   apply hl.trans_eq
   dsimp [X,q]
   rw [Nat.cast_prod]
   ring
 let f := (N:ℝ)^(-min τ (zav d))
 have hef : e ≤ f := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (neg_le_neg (min_le_right ..))
 have hpf : (N:ℝ)^(-τ) ≤ f := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (neg_le_neg (min_le_left ..))
 have hbad (s:za → ZMod M) :
     |zj (zK p) (F s)|≤T*X+E*f := by
   have hh := hsmall ∅ (by simpa only [prod_empty] using Real.one_le_rpow (by exact_mod_cast hN1) (zcj d).le) s
   simp only [zzQ,zba,prod_empty,Real.one_rpow,mul_one,one_mul] at hh
   apply hh.trans
   have hCtE:Ct≤E := by dsimp [E]; linarith
   exact add_le_add le_rfl (mul_le_mul hCtE hef he hE.le)
 have hgood (s:za → ZMod M) (hs:s=s0) :
     |zj (zK p) (F s)|≤T*X/4+E*f := by
   subst s
   let s := s0
   change |zj (zm (fun j => zac (p:=p j))) (F s)| ≤ _ at hprincipal
   have hi := zzR p hmass' (zzZ p heta) (F s)
   let U:Finset (Finset J) := univ.erase ∅
   let V := U.filter (fun B => (∏j∈B,p j:ℝ)≤(N:ℝ)^(zh d))
   let W := U.filter (fun B => (N:ℝ)^(zh d)<(∏j∈B,p j:ℝ))
   have hps (j:J):5≤p j := (by omega:5≤64).trans (hp j)
   have hsw := zlq p hinjp hps heta V (filter_subset _ _) (2*a) ha1
   have hw:(∑B∈V,zba p B)≤1 := by
     have hh := zlq p hinjp hps heta V (filter_subset _ _) 0 (by norm_num)
     simp only [Real.rpow_zero,mul_one] at hh
     linarith
   have hvs:(∑B∈V,|zj (zbg p B) (F s)|)≤T*X/4+Ct*e := by
     apply le_trans (sum_le_sum (fun B hB => hsmall B (mem_filter.mp hB).2 s))
     simpa only [mul_assoc] using zAi V (zba p) (fun B => (∏j∈B,p j:ℝ)^(2*a))
       (T*X) (Ct*e) (mul_nonneg hT hX) (mul_nonneg hCt.le he) hsw hw
   have hws:(∑B∈W,|zj (zbg p B) (F s)|)≤Cc*e := by
     have hh := zAa p hinjp hps heta N hN0 (zh d)
     calc
       _ ≤ ∑B∈W,zba p B*(Cc*(N:ℝ)^(2*(d:ℝ)*zA d)) :=
         sum_le_sum (fun B _ => hc p hinjp hmass' B A s)
       _ = (∑B∈W,zba p B)*(Cc*(N:ℝ)^(2*(d:ℝ)*zA d)) := (sum_mul ..).symm
       _ ≤ ((N:ℝ)^(-zh d)/4)*(Cc*(N:ℝ)^(2*(d:ℝ)*zA d)) :=
         mul_le_mul_of_nonneg_right hh (mul_nonneg hCc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
       _ ≤ _ := zAg d N hN1 Cc hCc.le
   have hu:(∑B∈U,|zj (zbg p B) (F s)|)=
       (∑B∈V,|zj (zbg p B) (F s)|)+(∑B∈W,|zj (zbg p B) (F s)|) := by
     simpa only [not_le] using (sum_filter_add_sum_filter_not U (fun B => (∏j∈B,p j:ℝ)≤(N:ℝ)^(zh d))
       (fun B => |zj (zbg p B) (F s)|)).symm
   rw [hu] at hi
   have hec := mul_le_mul_of_nonneg_left hef hCt.le
   have hec' := mul_le_mul_of_nonneg_left hef hCc.le
   dsimp [E]
   linarith
 rw [zzP p N (zw N zg) M A]
 apply (le_abs_self _).trans
 have hav := zzS (fun s : za → ZMod M => s=s0) (fun s => zj (zK p) (F s))
   (T*X/4+E*f) (T*X+E*f) hgood (fun s _ => hbad s)
 apply hav.trans_eq
 let ρ := (𝔼 s : za → ZMod M, if s=s0 then (1:ℝ) else 0)
 change ρ*(T*X/4+E*f)+(1-ρ)*(T*X+E*f)=_
 dsimp [X,T,f,d]
 ring
end Leaf
open OAI.SquareDifference Finset Filter
open scoped Topology BigOperators
namespace PrincipalLaw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma cutoff (q:ℕ) [Fact q.Prime] (k:ℕ) (G:(za→ZMod q)→ℝ) :
 zaX (zbV k) G = ∑ S∈(univ : Finset (Fin zc)).powerset, if S.card≤k ∧ 0≤S.card then zaW q S*zM (p:=q) S G else 0 := by
 rw [zdC]
 simp only [zbV, sum_filter, powerset_univ, Nat.zero_le,and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma mlaw {V J:Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
 {X:J→Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)] (L:∀ j,((V→X j)→ℝ)→ₗ[ℝ]ℝ)
 (F:(V→∀j,X j)→ℝ) : zm (fun j => (L j fun _=>1)⁻¹ • L j) F =
 ∑ z:∀j,V→X j,(∏j,(L j fun _=>1)⁻¹ * L j (fun y=>if y=z j then 1 else 0))*F (fun v j=>z j v) := by
 unfold zm zy
 simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma law_ac {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀ j,Fact (p j).Prime] (F:(za → ∀ j,ZMod (p j)) → ℝ) :
 zm (fun j => zac (p:=p j)) F = ∑ z : ∀ j,za → ZMod (p j),(∏ j,zy (zac (p:=p j)) (z j)) * F (fun v j => z j v) := by
 rfl
end PrincipalLaw
namespace Leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma exactLeaf : OMA.R_Green65_green_65_R1_H2_R1_H2_R1_H2_R1.H2 := by
  have he : ∀ᶠ P : ℕ in atTop, max (max zG zaQ) zbj ≤ (P:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [he,eventually_ge_atTop 64] with P hc hP
  have hM : 2 ≤ zl (zbE P) := zAr P (by omega)
  let d := Fintype.card za
  have hm : (∏ q∈(range P).filter Nat.Prime,if q=2 then 8 else q) = zl (zbE P) := by
    rw [zl, ← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl (fun x _ => by unfold ze zbE; split_ifs <;> rfl)
  dsimp only at ⊢
  rw [hm]
  have hcop : ∀ q:ℕ, q.Prime → P ≤ q → (zl (zbE P)).Coprime q := by
    intro q hq hPq
    unfold zl
    exact Nat.Coprime.prod_left (fun s _ => zAp (Fact.out : (zbE P s).Prime) hq (ne_of_lt ((zho P s).trans_le hPq)))
  generalize zl (zbE P) = M at hM hcop ⊢
  intro (s : za → ZMod M) τ hτ
  letI : NeZero M := ⟨by omega⟩
  let ρ := (𝔼 t : za → ZMod M, if t=s then (1:ℝ) else 0)
  let σ := min τ (zav d)
  have hρ : 0<ρ := zyN (X:=za → ZMod M) (fun t => t=s) ⟨s,rfl⟩
  have hρ1 : ρ≤1 := by
    dsimp [ρ]; exact (expect_le_expect (g:=fun _ => (1:ℝ)) (fun _ _ => by split_ifs <;> norm_num)).trans_eq (Fintype.expect_const 1)
  have hσ : 0<σ := lt_min hτ (zyW d)
  obtain ⟨a,ha,haσ,ha1,hθ⟩ := zAh M (by omega) ρ σ hρ hρ1 hσ
  let θ := (M:ℝ)^(2*a)*(1-3*ρ/4)
  change θ<1 at hθ
  let κ := (1-θ)/2
  have hκ : 0<κ := by dsimp [κ]; linarith
  have hgap : θ<1-κ := by dsimp [κ]; linarith
  obtain ⟨E,hE,hs⟩ := Leaf.transfer M hM s τ
  have htf : Tendsto (fun N : ℕ => zcd d M N*θ) atTop (𝓝 θ) := by
    simpa only [one_mul] using (zzf d M).mul_const θ
  have herr : Tendsto (fun N : ℕ => E*(N:ℝ)^(a-σ)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr haσ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have he : -(σ-a)=a-σ := by ring
    simpa only [he,Function.comp_def,mul_zero] using hh.const_mul E
  have ht : ∀ᶠ N : ℕ in atTop, zcd d M N*θ≤1-κ ∧ E*(N:ℝ)^(a-σ)≤κ := by
    filter_upwards [htf.eventually_lt_const hgap, herr.eventually_lt_const hκ] with N h1 h2
    exact ⟨h1.le,h2.le⟩
  refine ⟨a,ha,?_⟩
  filter_upwards [hs,ht,eventually_ge_atTop 2] with N hsN htN hN
  intro B hcover hb htail D hD ih A hAf hprincipal
  obtain ⟨hA,hf⟩ := hAf
  have hD0 : 0≤D := by linarith
  let p : B → ℕ := Subtype.val
  letI : ∀ j:B,Fact (p j).Prime := fun j => ⟨(hb j).2⟩
  have hlarge (j:B) : P ≤ p j := (hb j).1
  have hadm : zeZ (zbE P) p N := by
    constructor
    · intro i j hij
      cases i with
      | inl i => cases j with
        | inl j => exact congrArg Sum.inl (Subtype.ext hij)
        | inr j => change zbE P i = p j at hij; have := zho P i; have := hlarge j; omega
      | inr i => cases j with
        | inl j => change p i = zbE P j at hij; have := zho P j; have := hlarge i; omega
        | inr j => exact congrArg Sum.inr (Subtype.ext hij)
    · exact fun j => hP.trans (hlarge j)
    · exact fun j => (le_max_left ..).trans (hc.trans (by exact_mod_cast hlarge j))
    · exact fun j => (le_max_right ..).trans (hc.trans (by exact_mod_cast hlarge j))
    · intro j
      apply Nat.Coprime.prod_left
      intro s hs
      exact zAp (Fact.out : (zbE P s).Prime) (Fact.out : (p j).Prime) (ne_of_lt ((zho P s).trans_le (hlarge j)))
    · intro j
      rw [Adapter.mass]; unfold zaP zaW; simp only [component_expl]
      have ht := htail j
      simp only [Nat.zero_le,and_true] at ht
      exact ht
    · intro r hr hrN
      by_cases hrP : r<P
      · exact ⟨Sum.inl ⟨r,mem_filter.mpr ⟨mem_range.mpr hrP,hr⟩⟩,rfl⟩
      · exact ⟨Sum.inr ⟨r,hcover (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hrN⟩,hr⟩)⟩,rfl⟩
  have ihB (n:ℕ) (hn:1≤n) (hnN:n<N) (A1:Finset ℕ) (ha1:A1⊆range n) (hf1:zaT A1) : zcK p n (zw n zg) A1 ≤ D*(n:ℝ)^(-a) := by
    have hu := ih n hn hnN A1 ⟨ha1,hf1⟩
    unfold zcK zv zj
    rw [law_apply]
    unfold zaP zaW
    simp only [component_expl]
    unfold zN OAI.LiftAnalysis.SquareDifference.zjm OAI.LiftAnalysis.SquareDifference.zcV OAI.LiftAnalysis.SquareDifference.zah OAI.LiftAnalysis.SquareDifference.zz OAI.LiftAnalysis.SquareDifference.zbc zaC zw zg zc zx
    simp only [Nat.zero_le,and_true] at hu
    exact hu
  have hpr : |zj (zm (fun j => zac (p:=p j))) (fun v => zN p N (zw N zg) (zF M A (s v)))| ≤ (N:ℝ)^(-τ) := by
    unfold zj
    rw [PrincipalLaw.law_ac]
    unfold zy zac zcf
    simp only [LinearMap.smul_apply,smul_eq_mul,PrincipalLaw.cutoff]
    unfold zaW
    simp only [component_expl]
    unfold zF zN OAI.LiftAnalysis.SquareDifference.zjm OAI.LiftAnalysis.SquareDifference.zcV OAI.LiftAnalysis.SquareDifference.zah OAI.LiftAnalysis.SquareDifference.zz OAI.LiftAnalysis.SquareDifference.zbc zaC zw zg zc zx
    simp only [Nat.zero_le,and_true] at hprincipal ⊢
    exact hprincipal
  have hu : zcK p N (zw N zg) A ≤ D*(N:ℝ)^(-a) := by
    apply (hsN p Subtype.val_injective hadm.lower hadm.mass hadm.reflection (fun j => hcop (p j) (hb j).2 (hlarge j)) hadm.zlr a ha.le ha1 D hD0 ihB A hA hf hpr).trans
    have hr := zAw N (by omega) E a σ κ D hκ.le hD htN.2
    have hn : 0≤D*(N:ℝ)^(-a) := mul_nonneg hD0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hc := mul_le_mul_of_nonneg_right htN.1 hn
    change E*(N:ℝ)^(-σ)+zcd d M N*D*(N:ℝ)^(-a)*θ≤D*(N:ℝ)^(-a)
    calc
      _ = E*(N:ℝ)^(-σ)+(zcd d M N*θ)*(D*(N:ℝ)^(-a)) := by ring
      _ ≤ κ*(D*(N:ℝ)^(-a))+(1-κ)*(D*(N:ℝ)^(-a)) := add_le_add hr hc
      _ = _ := by ring
  unfold zcK zv zj at hu
  rw [law_apply] at hu
  unfold zaP zaW at hu
  simp only [component_expl] at hu
  unfold zN OAI.LiftAnalysis.SquareDifference.zjm OAI.LiftAnalysis.SquareDifference.zcV OAI.LiftAnalysis.SquareDifference.zah OAI.LiftAnalysis.SquareDifference.zz OAI.LiftAnalysis.SquareDifference.zbc zaC zw zg zc zx at hu
  simp only [Nat.zero_le,and_true]; exact hu
end Leaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Green65_green_65_R1_H2_R1_H2_R1_H2_R1.H2 := Leaf.exactLeaf
