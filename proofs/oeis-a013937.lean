import OMAStatements.S_oeis_a013937

open Asymptotics Filter Real Complex Finset MeasureTheory
open scoped Topology
open OMA.S_oeis_a013937

namespace OMA_oeis_a013937_proof

/-! ### Basic definitions -/

/-- Sawtooth function `ψ(x) = {x} - 1/2`. -/
noncomputable def psi (x : ℝ) : ℝ := Int.fract x - 1 / 2

/-- Additive character `e(x) = exp(2π i x)`. -/
noncomputable def eChar (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eChar_sub (x y : ℝ) : eChar (x - y) = eChar x * star (eChar y) := by
  unfold eChar
  have hstar : star (Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hstar, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma eChar_neg (x : ℝ) : eChar (-x) = star (eChar x) := by
  simpa [eChar] using eChar_sub 0 x

lemma abs_psi_le (x : ℝ) : |psi x| ≤ 1 / 2 := by
  unfold psi
  have h1 := Int.fract_nonneg x
  have h2 := Int.fract_lt_one x
  rw [abs_le]
  constructor <;> linarith

lemma natFloor_eq_sub_psi {x : ℝ} (hx : 0 ≤ x) :
    (Nat.floor x : ℝ) = x - 1 / 2 - psi x := by
  unfold psi
  rw [Int.fract]
  have hfl : (⌊x⌋ : ℝ) = (⌊x⌋₊ : ℝ) := by
    have : (⌊x⌋ : ℤ) = (⌊x⌋₊ : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hx,
      by exact_mod_cast Nat.lt_floor_add_one x⟩
    exact_mod_cast this
  linarith

/-! ### Section 1: Hyperbola identity & elementary approximations -/

lemma nat_le_floor_cube_root_iff {n u v : ℕ} (hu : 1 ≤ u) :
    v ≤ Nat.floor (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) ↔ v ^ 3 * u ≤ n := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hdiv_nonneg : 0 ≤ (n : ℝ) / (u : ℝ) := div_nonneg (Nat.cast_nonneg n) hu_pos.le
  rw [Nat.le_floor_iff (Real.rpow_nonneg hdiv_nonneg _)]
  have hpow : (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) / (u : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_nonneg]
    norm_num
  constructor
  · intro h
    have h3 : ((v : ℝ)) ^ (3 : ℕ) ≤ ((n : ℝ) / (u : ℝ)) := by
      calc (v : ℝ) ^ (3 : ℕ) ≤ (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg v) h 3
        _ = (n : ℝ) / (u : ℝ) := hpow
    have h4 : (v : ℝ) ^ 3 * (u : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hu_pos).mp h3
    exact_mod_cast h4
  · intro h
    have h4 : (v : ℝ) ^ 3 * (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have h3 : (v : ℝ) ^ (3 : ℕ) ≤ (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [hpow, le_div_iff₀ hu_pos]
      exact h4
    by_contra hlt
    push Not at hlt
    have hlt3 : (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (v : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hdiv_nonneg _) (by norm_num)
    linarith

lemma card_filter_prod_snd {A B : Finset ℕ} (P : ℕ → ℕ → Prop) [DecidablePred (fun p : ℕ × ℕ => P p.1 p.2)]
    [∀ v, DecidablePred (fun u => P u v)] :
    ((A ×ˢ B).filter (fun p => P p.1 p.2)).card = ∑ v ∈ B, (A.filter (fun u => P u v)).card := by
  have hEq : ((A ×ˢ B).filter (fun p => P p.1 p.2)) =
      B.biUnion (fun v => (A.filter (fun u => P u v)).image (fun u => (u, v))) := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, hP⟩
      exact ⟨v, hv, u, ⟨hu, hP⟩, rfl, rfl⟩
    · rintro ⟨v', hv', u', ⟨hu', hP⟩, rfl, rfl⟩
      exact ⟨⟨hu', hv'⟩, hP⟩
  rw [hEq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  · intro v1 _ v2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).2.symm

lemma card_filter_prod_fst {A B : Finset ℕ} (P : ℕ → ℕ → Prop) [DecidablePred (fun p : ℕ × ℕ => P p.1 p.2)]
    [∀ u, DecidablePred (fun v => P u v)] :
    ((A ×ˢ B).filter (fun p => P p.1 p.2)).card = ∑ u ∈ A, (B.filter (fun v => P u v)).card := by
  have hEq : ((A ×ˢ B).filter (fun p => P p.1 p.2)) =
      A.biUnion (fun u => (B.filter (fun v => P u v)).image (fun v => (u, v))) := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, hP⟩
      exact ⟨u, hu, v, ⟨hv, hP⟩, rfl, rfl⟩
    · rintro ⟨u', hu', v', ⟨hv', hP⟩, rfl, rfl⟩
      exact ⟨⟨hu', hv'⟩, hP⟩
  rw [hEq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro u1 _ u2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

lemma a_eq_hyperbola {n V : ℕ} (hV : 1 ≤ V) (hV3 : V ^ 3 ≤ n) :
    (a n : ℝ) = (∑ v ∈ Icc 1 V, ((n / v ^ 3 : ℕ) : ℝ)) +
      (∑ u ∈ Icc 1 (n / V ^ 3), (Nat.floor (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) : ℝ)) -
      ((n / V ^ 3 : ℕ) : ℝ) * (V : ℝ) := by
  set U := n / V ^ 3
  have hUV3 : U * V ^ 3 ≤ n := Nat.div_mul_le_self n (V ^ 3)
  have hV_le_n : V ≤ n := le_trans (Nat.le_self_pow (by norm_num) V) hV3
  have hU_le_n : U ≤ n := Nat.div_le_self n (V ^ 3)
  set S := ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun p : ℕ × ℕ => p.1 * p.2 ^ 3 ≤ n)
  set S1 := ((Icc 1 n) ×ˢ (Icc 1 V)).filter (fun p : ℕ × ℕ => p.1 * p.2 ^ 3 ≤ n)
  set S2 := ((Icc 1 U) ×ˢ (Icc 1 n)).filter (fun p : ℕ × ℕ => p.1 * p.2 ^ 3 ≤ n)
  have hS_union : S1 ∪ S2 = S := by
    ext ⟨u, v⟩
    simp only [S1, S2, S, mem_union, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro (⟨⟨hu, hv1, hvV⟩, hmul⟩ | ⟨⟨⟨hu1, huU⟩, hv⟩, hmul⟩)
      · exact ⟨⟨hu, hv1, le_trans hvV hV_le_n⟩, hmul⟩
      · exact ⟨⟨⟨hu1, le_trans huU hU_le_n⟩, hv⟩, hmul⟩
    · rintro ⟨⟨⟨hu1, hun⟩, ⟨hv1, hvn⟩⟩, hmul⟩
      by_cases hv : v ≤ V
      · exact Or.inl ⟨⟨⟨hu1, hun⟩, ⟨hv1, hv⟩⟩, hmul⟩
      · right
        have hVlt : V ≤ v := by omega
        have h1 : u * V ^ 3 ≤ u * v ^ 3 := Nat.mul_le_mul_left u (Nat.pow_le_pow_left hVlt 3)
        have h2 : u * V ^ 3 ≤ n := le_trans h1 hmul
        have huU : u ≤ U := (Nat.le_div_iff_mul_le (by positivity)).mpr h2
        exact ⟨⟨⟨hu1, huU⟩, ⟨hv1, hvn⟩⟩, hmul⟩
  have hS_inter : S1 ∩ S2 = Icc 1 U ×ˢ Icc 1 V := by
    ext ⟨u, v⟩
    simp only [S1, S2, mem_inter, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, hvV⟩⟩, _⟩, ⟨⟨⟨_, huU⟩, _⟩, _⟩⟩
      exact ⟨⟨hu1, huU⟩, ⟨hv1, hvV⟩⟩
    · rintro ⟨⟨hu1, huU⟩, ⟨hv1, hvV⟩⟩
      have hmul : u * v ^ 3 ≤ n :=
        le_trans (Nat.mul_le_mul huU (Nat.pow_le_pow_left hvV 3)) hUV3
      exact ⟨⟨⟨⟨hu1, le_trans huU hU_le_n⟩, ⟨hv1, hvV⟩⟩, hmul⟩,
        ⟨⟨⟨hu1, huU⟩, ⟨hv1, le_trans hvV hV_le_n⟩⟩, hmul⟩⟩
  have hfib_u : ∀ v, 1 ≤ v → ((Icc 1 n).filter (fun u => u * v ^ 3 ≤ n)).card = n / v ^ 3 := by
    intro v hv
    have hEq : (Icc 1 n).filter (fun u => u * v ^ 3 ≤ n) = Icc 1 (n / v ^ 3) := by
      ext u
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hu1, _⟩, hmul⟩
        exact ⟨hu1, (Nat.le_div_iff_mul_le (by positivity)).mpr hmul⟩
      · rintro ⟨hu1, hudiv⟩
        exact ⟨⟨hu1, le_trans hudiv (Nat.div_le_self n _)⟩,
          (Nat.le_div_iff_mul_le (by positivity)).mp hudiv⟩
    rw [hEq, Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
  have hfib_v : ∀ u, 1 ≤ u →
      ((Icc 1 n).filter (fun v => u * v ^ 3 ≤ n)).card =
        Nat.floor (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) := by
    intro u hu
    set M := Nat.floor (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3))
    have hEq : (Icc 1 n).filter (fun v => u * v ^ 3 ≤ n) = Icc 1 M := by
      ext v
      simp only [mem_filter, mem_Icc]
      have hiff := nat_le_floor_cube_root_iff (n := n) (u := u) (v := v) hu
      constructor
      · rintro ⟨⟨hv1, _⟩, hmul⟩
        exact ⟨hv1, hiff.mpr (by linarith)⟩
      · rintro ⟨hv1, hvM⟩
        have hmul : v ^ 3 * u ≤ n := hiff.mp hvM
        have hv_le_n : v ≤ n := by
          calc v ≤ v ^ 3 := Nat.le_self_pow (by norm_num) v
            _ = v ^ 3 * 1 := (Nat.mul_one _).symm
            _ ≤ v ^ 3 * u := Nat.mul_le_mul_left _ hu
            _ ≤ n := hmul
        exact ⟨⟨hv1, hv_le_n⟩, by linarith⟩
    rw [hEq, Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
  have hS_card : S.card = a n := by
    unfold a
    dsimp [S]
    rw [card_filter_prod_snd (fun u v => u * v ^ 3 ≤ n)]
    exact Finset.sum_congr rfl fun v hv => hfib_u v (mem_Icc.mp hv).1
  have hS1_card : S1.card = ∑ v ∈ Icc 1 V, n / v ^ 3 := by
    dsimp [S1]
    rw [card_filter_prod_snd (fun u v => u * v ^ 3 ≤ n)]
    exact Finset.sum_congr rfl fun v hv => hfib_u v (mem_Icc.mp hv).1
  have hS2_card : S2.card = ∑ u ∈ Icc 1 U, Nat.floor (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) := by
    dsimp [S2]
    rw [card_filter_prod_fst (fun u v => u * v ^ 3 ≤ n)]
    exact Finset.sum_congr rfl fun u hu => hfib_v u (mem_Icc.mp hu).1
  have hnat : a n + U * V =
      (∑ v ∈ Icc 1 V, n / v ^ 3) +
      (∑ u ∈ Icc 1 U, Nat.floor (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3))) := by
    have hcard := Finset.card_union_add_card_inter S1 S2
    rw [hS_union, hS_inter, hS_card, hS1_card, hS2_card, Finset.card_product,
      Nat.card_Icc, Nat.card_Icc] at hcard
    simp only [Nat.add_sub_cancel] at hcard
    exact hcard
  have hreal : (a n : ℝ) + (U : ℝ) * (V : ℝ) =
      (∑ v ∈ Icc 1 V, ((n / v ^ 3 : ℕ) : ℝ)) +
      (∑ u ∈ Icc 1 U, (Nat.floor (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) : ℝ)) := by
    exact_mod_cast hnat
  linarith

lemma rpow_two_thirds_approx {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |(3 / 2 : ℝ) * (1 - t) ^ ((2 : ℝ) / 3) - 3 / 2 + t| ≤ (3 / 2) * t ^ 2 := by
  have h1t : 0 ≤ 1 - t := by linarith
  set u := (1 - t) ^ ((1 : ℝ) / 3)
  have hu0 : 0 ≤ u := Real.rpow_nonneg h1t _
  have hu1 : u ≤ 1 := Real.rpow_le_one h1t (by linarith) (by norm_num)
  have hu3 : u ^ 3 = 1 - t := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1t]
    norm_num
  have hu2 : (1 - t) ^ ((2 : ℝ) / 3) = u ^ 2 := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1t]
    norm_num
  rw [hu2]
  have hid : (3 / 2 : ℝ) * u ^ 2 - 3 / 2 + t = -(1 / 2) * (1 - u) ^ 2 * (2 * u + 1) := by
    have ht_eq : t = 1 - u ^ 3 := by linarith
    rw [ht_eq]; ring
  rw [hid, abs_of_nonpos (by nlinarith [sq_nonneg (1 - u)])]
  have h1u : 1 - u ≤ t := by
    have : (1 - u) * (1 + u + u ^ 2) = t := by linarith
    nlinarith [sq_nonneg u]
  nlinarith [sq_nonneg (1 - u)]

lemma rpow_neg_one_third_approx {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |(1 - t) ^ (-(1 : ℝ) / 3) - 1| ≤ 2 * t := by
  have h1t : 0 < 1 - t := by linarith
  set u := (1 - t) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos h1t _
  have hu3 : u ^ 3 = 1 - t := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le]
    norm_num
  have hu1 : u ≤ 1 := Real.rpow_le_one h1t.le (by linarith) (by norm_num)
  have hu_half : 1 / 2 ≤ u := by
    by_contra hlt
    push Not at hlt
    have : u ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
    linarith
  have hinv : (1 - t) ^ (-(1 : ℝ) / 3) = u⁻¹ := by
    dsimp [u]
    rw [← Real.rpow_neg h1t.le]
    congr 1; ring
  rw [hinv]
  have h1u : 1 - u ≤ t := by
    have : (1 - u) * (1 + u + u ^ 2) = t := by linarith
    nlinarith [sq_nonneg u]
  have hge : 0 ≤ u⁻¹ - 1 := by
    rw [sub_nonneg]
    exact one_le_inv₀ hu_pos |>.mpr hu1
  rw [abs_of_nonneg hge]
  have hmul : (u⁻¹ - 1) * u = 1 - u := by field_simp
  nlinarith

lemma zeta3_tail_bound {V : ℕ} (hV : 1 ≤ V) :
    |(riemannZeta 3).re - (∑ v ∈ Icc 1 V, ((v : ℝ) ^ 3)⁻¹) - 1 / (2 * (V : ℝ) ^ 2)| ≤
      2 / (V : ℝ) ^ 3 := by
  have hsum_c : Summable (fun n : ℕ => ((n : ℂ) ^ (3 : ℕ))⁻¹) := by
    have := Complex.summable_one_div_nat_cpow.mpr (show (1 : ℝ) < (3 : ℂ).re by norm_num)
    simpa [Complex.cpow_natCast] using this
  have hsum_r : Summable (fun n : ℕ => ((n : ℝ) ^ (3 : ℕ))⁻¹) := by
    have := Real.summable_nat_pow_inv.mpr (show 1 < 3 by norm_num)
    exact this
  have hzeta3 : (riemannZeta 3).re = ∑' n : ℕ, ((n : ℝ) ^ (3 : ℕ))⁻¹ := by
    have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
    have h1 : riemannZeta 3 = ∑' n : ℕ, ((((n : ℝ) ^ (3 : ℕ))⁻¹ : ℝ) : ℂ) := by
      simpa only [one_div, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
        Nat.cast_ofNat] using h
    rw [h1, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hzeta3]
  have hsplit := hsum_r.sum_add_tsum_nat_add (V + 1)
  have hpart : ∑ k ∈ range (V + 1), ((k : ℝ) ^ (3 : ℕ))⁻¹ = ∑ v ∈ Icc 1 V, ((v : ℝ) ^ (3 : ℕ))⁻¹ := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos V)]
    have hI : Ico 1 (V + 1) = Icc 1 V := by ext x; simp only [mem_Ico, mem_Icc]; omega
    rw [hI]; simp
  rw [hpart] at hsplit
  have htail_eq : (∑' n : ℕ, ((n : ℝ) ^ (3 : ℕ))⁻¹) - ∑ v ∈ Icc 1 V, ((v : ℝ) ^ (3 : ℕ))⁻¹ =
      ∑' m : ℕ, (((m + (V + 1) : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ := by linarith
  rw [htail_eq]
  -- Elementary telescoping bounds:
  -- 1/(2(m+V+1)^2) - 1/(2(m+V+2)^2) ≤ 1/(m+V+1)^3 ≤ 1/(2(m+V)^2) - 1/(2(m+V+1)^2)
  have hup_term : ∀ m : ℕ, (((m + (V + 1) : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ ≤
      1 / (2 * ((m + V : ℕ) : ℝ) ^ 2) - 1 / (2 * ((m + V + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    have ha : (0 : ℝ) < ((m + V : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb : ((m + V + 1 : ℕ) : ℝ) = ((m + V : ℕ) : ℝ) + 1 := by push_cast; ring
    have hc : ((m + (V + 1) : ℕ) : ℝ) = ((m + V : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hb, hc]
    set x : ℝ := ((m + V : ℕ) : ℝ)
    have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ m + V by omega)
    rw [inv_eq_one_div, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlo_term : ∀ m : ℕ,
      1 / (2 * ((m + V + 1 : ℕ) : ℝ) ^ 2) - 1 / (2 * ((m + V + 2 : ℕ) : ℝ) ^ 2) ≤
      (((m + (V + 1) : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ := by
    intro m
    have ha : (0 : ℝ) < ((m + V + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb : ((m + V + 2 : ℕ) : ℝ) = ((m + V + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hc : ((m + (V + 1) : ℕ) : ℝ) = ((m + V + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hb, hc]
    set x : ℝ := ((m + V + 1 : ℕ) : ℝ)
    rw [inv_eq_one_div, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htail_sum : Summable (fun m : ℕ => (((m + (V + 1) : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) :=
    hsum_r.comp_injective (add_left_injective (V + 1))
  have htelesc : ∀ c : ℕ, 1 ≤ c →
      HasSum (fun m : ℕ => 1 / (2 * ((m + c : ℕ) : ℝ) ^ 2) - 1 / (2 * ((m + c + 1 : ℕ) : ℝ) ^ 2))
        (1 / (2 * (c : ℝ) ^ 2)) := by
    intro c hc
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart_tel : ∀ N : ℕ,
          ∑ m ∈ range N, (1 / (2 * ((m + c : ℕ) : ℝ) ^ 2) - 1 / (2 * ((m + c + 1 : ℕ) : ℝ) ^ 2)) =
          1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * ((N + c : ℕ) : ℝ) ^ 2) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hpart_tel]
      have h0 : Tendsto (fun N : ℕ => 1 / (2 * ((N + c : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ((N + c : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat c)
        have h2 : Tendsto (fun N : ℕ => 2 * ((N + c : ℕ) : ℝ) ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num) (h1.atTop_mul_atTop₀ h1 |>.congr fun N => (sq _).symm)
        have h3 : Tendsto (fun N : ℕ => (2 * ((N + c : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp h2
        exact h3.congr fun N => (one_div _).symm
      simpa using tendsto_const_nhds.sub h0
    · intro m
      rw [sub_nonneg]
      have ha : (0 : ℝ) < ((m + c : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      apply one_div_le_one_div_of_le (by positivity)
      have hle : ((m + c : ℕ) : ℝ) ≤ ((m + c + 1 : ℕ) : ℝ) := by exact_mod_cast (show m + c ≤ m + c + 1 by omega)
      nlinarith
  have hup : ∑' m : ℕ, (((m + (V + 1) : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ ≤ 1 / (2 * (V : ℝ) ^ 2) := by
    have hs := htelesc V hV
    rw [← hs.tsum_eq]
    exact htail_sum.tsum_le_tsum hup_term hs.summable
  have hlo : 1 / (2 * ((V + 1 : ℕ) : ℝ) ^ 2) ≤ ∑' m : ℕ, (((m + (V + 1) : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ := by
    have hs := htelesc (V + 1) (by omega)
    rw [← hs.tsum_eq]
    exact hs.summable.tsum_le_tsum hlo_term htail_sum
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr hV
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have hdiff : 1 / (2 * (V : ℝ) ^ 2) - 1 / (2 * ((V + 1 : ℕ) : ℝ) ^ 2) ≤ 2 / (V : ℝ) ^ 3 := by
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-! ### Section 2: Euler-Maclaurin & Analytic Continuation for ζ(1/3) -/

noncomputable def cTerm (m : ℕ) (s : ℂ) : ℂ :=
  (((m + 1 : ℂ) ^ (-s) + (m + 2 : ℂ) ^ (-s)) / 2) -
    (((m + 2 : ℂ) ^ (1 - s) - (m + 1 : ℂ) ^ (1 - s)) / (1 - s))

lemma hasDerivAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := by
  have hsp : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [ht])
  have h1 : HasDerivAt (fun z : ℂ => z ^ w) (w * (t : ℂ) ^ (w - 1)) (t : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const hsp).hasDerivAt
  simpa using h1.comp_ofReal

lemma cTerm_eq_integral (m : ℕ) {s : ℂ} (hs : s ≠ 1) :
    cTerm m s = -s * (s + 1) *
      ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ),
        ((((t - ((m + 1 : ℕ) : ℝ)) ^ 2 - (t - ((m + 1 : ℕ) : ℝ))) / 2 : ℝ) : ℂ) *
          (t : ℂ) ^ (-s - 2) := by
  set a : ℝ := ((m + 1 : ℕ) : ℝ)
  set b : ℝ := ((m + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hab : a ≤ b := by dsimp [a, b]; exact_mod_cast Nat.le_succ (m + 1)
  have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hpos_on : ∀ t ∈ Set.uIcc a b, 0 < t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
  -- Define Q(t) = t - a - 1/2 and P(t) = ((t - a)^2 - (t - a))/2
  set Q : ℝ → ℂ := fun t => ((t - a - 1 / 2 : ℝ) : ℂ)
  set P : ℝ → ℂ := fun t => ((((t - a) ^ 2 - (t - a)) / 2 : ℝ) : ℂ)
  have hQ_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt Q 1 t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => x - a - 1 / 2) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const a).sub_const (1 / 2 : ℝ)
    simpa [Q] using h1.ofReal_comp
  have hP_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt P (Q t) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => ((x - a) ^ 2 - (x - a)) / 2) (t - a - 1 / 2) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
      have hsq : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (t - a) ^ 1 * 1) t := hsub.pow 2
      have hdiff := hsq.sub hsub
      have hdiv := hdiff.div_const 2
      have hder : (2 * (t - a) ^ 1 * 1 - 1) / 2 = t - a - 1 / 2 := by ring
      rw [hder] at hdiv; exact hdiv
    simpa [P, Q] using h1.ofReal_comp
  -- First IBP: ∫ Q(t) * (-s * t^(-s-1)) = Q(b)*b^(-s) - Q(a)*a^(-s) - ∫ t^(-s)
  have hIBP1 : ∫ t in a..b, Q t * (-s * (t : ℂ) ^ (-s - 1)) =
      Q b * (b : ℂ) ^ (-s) - Q a * (a : ℂ) ^ (-s) - ∫ t in a..b, 1 * (t : ℂ) ^ (-s) := by
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := Q) (v := fun t : ℝ => (t : ℂ) ^ (-s))
      (u' := fun _ => (1 : ℂ)) (v' := fun t : ℝ => -s * (t : ℂ) ^ (-s - 1))
      hQ_deriv
      (fun t ht => hasDerivAt_ofReal_cpow (hpos_on t ht) (-s))
      continuousOn_const.intervalIntegrable
      (ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const fun t ht =>
        ((hasDerivAt_ofReal_cpow (hpos_on t ht) (-s - 1)).continuousAt).continuousWithinAt))
  -- Evaluate ∫ t^(-s) = (b^(1-s) - a^(1-s)) / (1-s)
  have hint0 : ∫ t in a..b, (1 : ℂ) * (t : ℂ) ^ (-s) =
      ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := by
    simp only [one_mul]
    rw [← div_sub_div_same]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) (f' := fun t : ℝ => (t : ℂ) ^ (-s))
      (fun t ht => by
        have hd := (hasDerivAt_ofReal_cpow (hpos_on t ht) (1 - s)).div_const (1 - s)
        have hder : (1 - s) * (t : ℂ) ^ (1 - s - 1) / (1 - s) = (t : ℂ) ^ (-s) := by
          rw [show (1 - s) - 1 = -s by ring, mul_div_cancel_left₀ _ h1s]
        rw [hder] at hd; exact hd)
      (ContinuousOn.intervalIntegrable fun t ht =>
        ((hasDerivAt_ofReal_cpow (hpos_on t ht) (-s)).continuousAt).continuousWithinAt)
  -- Second IBP: ∫ P(t) * ((-s-1) * t^(-s-2)) = P(b)*b^(-s-1) - P(a)*a^(-s-1) - ∫ Q(t)*t^(-s-1)
  have hIBP2 : ∫ t in a..b, P t * ((-s - 1) * (t : ℂ) ^ (-s - 2)) =
      P b * (b : ℂ) ^ (-s - 1) - P a * (a : ℂ) ^ (-s - 1) -
        ∫ t in a..b, Q t * (t : ℂ) ^ (-s - 1) := by
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := P) (v := fun t : ℝ => (t : ℂ) ^ (-s - 1))
      (u' := Q) (v' := fun t : ℝ => (-s - 1) * (t : ℂ) ^ (-s - 2))
      hP_deriv
      (fun t ht => by
        have hd := hasDerivAt_ofReal_cpow (hpos_on t ht) (-s - 1)
        rw [show (-s - 1) - 1 = -s - 2 by ring] at hd; exact hd)
      (ContinuousOn.intervalIntegrable fun t ht => (hQ_deriv t ht).continuousAt.continuousWithinAt)
      (ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const fun t ht =>
        ((hasDerivAt_ofReal_cpow (hpos_on t ht) (-s - 2)).continuousAt).continuousWithinAt))
  have hPa : P a = 0 := by simp [P]
  have hPb : P b = 0 := by
    dsimp [P]; rw [hba]; norm_num
  have hQa : Q a = -(1 / 2 : ℂ) := by dsimp [Q]; norm_num
  have hQb : Q b = (1 / 2 : ℂ) := by dsimp [Q]; rw [hba]; norm_num
  have hcTerm_eq : cTerm m s = ∫ t in a..b, Q t * (-s * (t : ℂ) ^ (-s - 1)) := by
    rw [hIBP1, hint0, hQa, hQb]
    dsimp [cTerm, a, b]
    push_cast
    ring
  have hpull1 : ∫ t in a..b, Q t * (-s * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in a..b, Q t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  have hpull2 : ∫ t in a..b, P t * ((-s - 1) * (t : ℂ) ^ (-s - 2)) =
      (-s - 1) * ∫ t in a..b, P t * (t : ℂ) ^ (-s - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [hcTerm_eq, hpull1]
  rw [hPa, hPb, zero_mul, zero_mul, sub_zero, zero_sub] at hIBP2
  rw [hpull2] at hIBP2
  have hQint : ∫ t in a..b, Q t * (t : ℂ) ^ (-s - 1) =
      (s + 1) * ∫ t in a..b, P t * (t : ℂ) ^ (-s - 2) := by
    linear_combination hIBP2
  rw [hQint]; ring

lemma norm_cTerm_le (m : ℕ) {s : ℂ} (hs_re : 0 < s.re) (hs1 : s ≠ 1) :
    ‖cTerm m s‖ ≤ (‖s‖ * ‖s + 1‖ / 8) * ((m + 1 : ℕ) : ℝ) ^ (-s.re - 2) := by
  rw [cTerm_eq_integral m hs1, norm_mul, norm_mul, norm_neg]
  set a : ℝ := ((m + 1 : ℕ) : ℝ)
  set b : ℝ := ((m + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hab : a ≤ b := by dsimp [a, b]; exact_mod_cast Nat.le_succ (m + 1)
  have hba : |b - a| = 1 := by
    have : b - a = 1 := by dsimp [a, b]; push_cast; ring
    rw [this, abs_one]
  have hint_le : ‖∫ t in a..b,
      ((((t - a) ^ 2 - (t - a)) / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 2)‖ ≤
      (1 / 8 * a ^ (-s.re - 2)) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hP : |((t - a) ^ 2 - (t - a)) / 2| ≤ 1 / 8 := by
      set u := t - a
      have hu0 : 0 ≤ u := by linarith [ht.1]
      have hu1 : u ≤ 1 := by
        have : b - a = 1 := by dsimp [a, b]; push_cast; ring
        linarith [ht.2]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (u - 1 / 2)]
    have hpow : ‖(t : ℂ) ^ (-s - 2)‖ ≤ a ^ (-s.re - 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-s - 2).re = -s.re - 2 := by simp
      rw [hre]
      exact Real.rpow_le_rpow_of_nonpos ha_pos ht.1.le (by linarith)
    exact mul_le_mul hP hpow (norm_nonneg _) (by norm_num)
  rw [hba, mul_one] at hint_le
  calc ‖s‖ * ‖s + 1‖ * ‖∫ t in a..b, _‖
      ≤ ‖s‖ * ‖s + 1‖ * (1 / 8 * a ^ (-s.re - 2)) := by
        exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (‖s‖ * ‖s + 1‖ / 8) * a ^ (-s.re - 2) := by ring

lemma summable_cTerm {s : ℂ} (hs_re : 0 < s.re) (hs1 : s ≠ 1) :
    Summable (fun m : ℕ => cTerm m s) := by
  have hsum_inv2 : Summable (fun m : ℕ => (‖s‖ * ‖s + 1‖ / 8) * (((m + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
    have h1 := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)).comp_injective (add_left_injective 1)
    exact h1.mul_left _
  refine Summable.of_norm_bounded hsum_inv2 fun m => ?_
  calc ‖cTerm m s‖ ≤ (‖s‖ * ‖s + 1‖ / 8) * ((m + 1 : ℕ) : ℝ) ^ (-s.re - 2) :=
        norm_cTerm_le m hs_re hs1
    _ ≤ (‖s‖ * ‖s + 1‖ / 8) * ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
        gcongr
        · exact_mod_cast (show 1 ≤ m + 1 by omega)
        · linarith
    _ = (‖s‖ * ‖s + 1‖ / 8) * (((m + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]

lemma differentiableOn_tsum_cTerm :
    DifferentiableOn ℂ (fun s => ∑' m : ℕ, cTerm m s) {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  intro z hz
  have hz_re : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set r : ℝ := min (z.re / 2) (‖z - 1‖ / 2)
  have hr : 0 < r := lt_min (by linarith) (by rw [div_pos_iff_of_pos_right (by norm_num)]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hz1))
  set B := Metric.ball z r
  set C : ℝ := (‖z‖ + r) * (‖z‖ + r + 1) / 8
  have hsum : Summable (fun m : ℕ => C * (((m + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
    ((Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)).comp_injective (add_left_injective 1)).mul_left C
  have hdiff_m : ∀ m : ℕ, DifferentiableOn ℂ (cTerm m) B := by
    intro m w hw
    have hw1 : w ≠ 1 := by
      intro heq
      rw [Metric.mem_ball, heq, dist_eq_norm, norm_sub_rev] at hw
      have : r ≤ ‖z - 1‖ / 2 := min_le_right _ _
      have : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
      linarith
    have hsp1 : ((m + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hsp2 : ((m + 2 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    have hd1 : DifferentiableAt ℂ (fun s : ℂ => (m + 1 : ℂ) ^ (-s)) w :=
      (differentiableAt_id.neg).const_cpow (Or.inl hsp1)
    have hd2 : DifferentiableAt ℂ (fun s : ℂ => (m + 2 : ℂ) ^ (-s)) w :=
      (differentiableAt_id.neg).const_cpow (Or.inl hsp2)
    have hd3 : DifferentiableAt ℂ (fun s : ℂ => (m + 2 : ℂ) ^ (1 - s)) w :=
      ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl hsp2)
    have hd4 : DifferentiableAt ℂ (fun s : ℂ => (m + 1 : ℂ) ^ (1 - s)) w :=
      ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl hsp1)
    have hd5 : DifferentiableAt ℂ (fun s : ℂ => (1 : ℂ) - s) w :=
      (differentiableAt_const 1).sub differentiableAt_id
    exact (((hd1.add hd2).div_const 2).sub ((hd3.sub hd4).div hd5 (sub_ne_zero.mpr hw1.symm))).differentiableWithinAt
  have hbound : ∀ (m : ℕ) (w : ℂ), w ∈ B → ‖cTerm m w‖ ≤ C * (((m + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
    intro m w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_re : 0 < w.re := by
      have hre : |w.re - z.re| ≤ ‖w - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
      have hr1 : r ≤ z.re / 2 := min_le_left _ _
      linarith [(abs_le.mp hre).1]
    have hw1 : w ≠ 1 := by
      intro heq
      rw [heq, norm_sub_rev] at hw
      have hr2 : r ≤ ‖z - 1‖ / 2 := min_le_right _ _
      have : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
      linarith
    have hwnorm : ‖w‖ ≤ ‖z‖ + r := by
      have := norm_sub_norm_le w z
      linarith
    have hw1norm : ‖w + 1‖ ≤ ‖z‖ + r + 1 := by
      calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le w 1
        _ = ‖w‖ + 1 := by simp
        _ ≤ ‖z‖ + r + 1 := by linarith
    calc ‖cTerm m w‖ ≤ (‖w‖ * ‖w + 1‖ / 8) * ((m + 1 : ℕ) : ℝ) ^ (-w.re - 2) :=
          norm_cTerm_le m hw_re hw1
      _ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
          apply mul_le_mul
          · dsimp [C]; gcongr
          · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)) (by linarith)
          · positivity
          · dsimp [C]; positivity
      _ = C * (((m + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
          rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have hB : DifferentiableOn ℂ (fun s => ∑' m : ℕ, cTerm m s) B :=
    differentiableOn_tsum_of_summable_norm hsum hdiff_m Metric.isOpen_ball hbound
  exact (hB.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

lemma sum_cTerm_telescope (N : ℕ) (s : ℂ) :
    ∑ m ∈ range N, cTerm m s =
      (∑ k ∈ range (N + 1), (k + 1 : ℂ) ^ (-s)) - 1 / 2 - ((N + 1 : ℂ) ^ (-s)) / 2 -
        (((N + 1 : ℂ) ^ (1 - s) - 1) / (1 - s)) := by
  induction N with
  | zero =>
    simp [cTerm]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : ∑ k ∈ range (N + 1 + 1), (k + 1 : ℂ) ^ (-s) =
        (∑ k ∈ range (N + 1), (k + 1 : ℂ) ^ (-s)) + ((N + 1 : ℕ) + 1 : ℂ) ^ (-s) :=
      Finset.sum_range_succ _ (N + 1)
    rw [hstep]
    unfold cTerm
    push_cast
    have hN2 : (N : ℂ) + 1 + 1 = (N : ℂ) + 2 := by ring
    rw [hN2]
    ring

lemma zeta_eq_euler_maclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / 2 - 1 / (1 - s) + ∑' m : ℕ, cTerm m s := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hs0 : 0 < s.re := by linarith
  have hsum_c := summable_cTerm hs0 hs1
  have hsum_z : Summable (fun k : ℕ => (k + 1 : ℂ) ^ (-s)) := by
    have h1 := Complex.summable_one_div_nat_cpow.mpr hs
    have h2 := h1.comp_injective (add_left_injective 1)
    refine h2.congr fun k => ?_
    dsimp only [Function.comp_apply]
    rw [one_div, ← Complex.cpow_neg]
    push_cast; rfl
  have htz : Tendsto (fun N : ℕ => ∑ k ∈ range (N + 1), (k + 1 : ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    have hz : riemannZeta s = ∑' k : ℕ, (k + 1 : ℂ) ^ (-s) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
      congr 1; ext k; rw [one_div, ← Complex.cpow_neg]
    rw [hz]
    exact hsum_z.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htc : Tendsto (fun N : ℕ => ∑ m ∈ range N, cTerm m s) atTop (𝓝 (∑' m : ℕ, cTerm m s)) :=
    hsum_c.hasSum.tendsto_sum_nat
  have ht1 : Tendsto (fun N : ℕ => (N + 1 : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hEq : (fun N : ℕ => ‖(N + 1 : ℂ) ^ (-s)‖) = fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-s.re) := by
      ext N
      have hpos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hcast : (N + 1 : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp
    rw [hEq]
    exact (tendsto_rpow_neg_atTop hs0).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht2 : Tendsto (fun N : ℕ => (N + 1 : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hEq : (fun N : ℕ => ‖(N + 1 : ℂ) ^ (1 - s)‖) = fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(s.re - 1)) := by
      ext N
      have hpos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hcast : (N + 1 : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      congr 1; simp only [Complex.sub_re, Complex.one_re]; ring
    rw [hEq]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have htRHS : Tendsto (fun N : ℕ =>
      (∑ k ∈ range (N + 1), (k + 1 : ℂ) ^ (-s)) - 1 / 2 - ((N + 1 : ℂ) ^ (-s)) / 2 -
        (((N + 1 : ℂ) ^ (1 - s) - 1) / (1 - s))) atTop
      (𝓝 (riemannZeta s - 1 / 2 - 0 / 2 - ((0 - 1) / (1 - s)))) :=
    (((htz.sub tendsto_const_nhds).sub (ht1.div_const 2)).sub
      ((ht2.sub tendsto_const_nhds).div_const (1 - s)))
  have hlim := tendsto_nhds_unique (htc.congr fun N => sum_cTerm_telescope N s) htRHS
  linear_combination -hlim

lemma zeta_one_third_eq :
    riemannZeta (1 / 3) = 1 / 2 - 1 / (1 - (1 / 3 : ℂ)) + ∑' m : ℕ, cTerm m (1 / 3) := by
  set U1 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  set U2 : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  set U3 : Set ℂ := {s : ℂ | 1 < s.re}
  set Ω : Set ℂ := U1 ∪ U2 ∪ U3
  have hU1_conv : Convex ℝ U1 := by
    intro x hx y hy a b ha hb hab
    simp only [U1, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have hU2_conv : Convex ℝ U2 := by
    intro x hx y hy a b ha hb hab
    simp only [U2, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have hU3_conv : Convex ℝ U3 := by
    intro x hx y hy a b ha hb hab
    simp only [U3, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hΩ_pre : IsPreconnected Ω := by
    have h12 : IsPreconnected (U1 ∪ U2) :=
      IsPreconnected.union ((1 / 2 : ℂ) + Complex.I)
        (by simp [U1]; norm_num) (by simp [U2])
        hU1_conv.isPreconnected hU2_conv.isPreconnected
    exact IsPreconnected.union ((2 : ℂ) + Complex.I)
      (Or.inr (by simp [U2])) (by simp [U3]) h12 hU3_conv.isPreconnected
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen U1 :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have h2 : IsOpen U2 :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have h3 : IsOpen U3 := isOpen_lt continuous_const Complex.continuous_re
    exact (h1.union h2).union h3
  have hΩ_sub : Ω ⊆ {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    intro s hs
    rcases hs with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h1
    · exact ⟨h1, fun heq => by rw [heq] at h2; simp at h2⟩
    · exact ⟨h1, fun heq => by rw [heq] at h2; simp at h2⟩
    · simp only [U3, Set.mem_ofPred_eq] at h1
      exact ⟨by linarith, fun heq => by rw [heq] at h1; simp at h1⟩
  have hΩ_sub_ne1 : Ω ⊆ ({1} : Set ℂ)ᶜ := fun s hs => (hΩ_sub hs).2
  have hf_ana : AnalyticOnNhd ℂ riemannZeta Ω := analyticOn_riemannZeta.mono hΩ_sub_ne1
  have hg_diff : DifferentiableOn ℂ (fun s => 1 / 2 - 1 / (1 - s) + ∑' m : ℕ, cTerm m s) Ω := by
    refine ((differentiableOn_const _).sub ?_).add (differentiableOn_tsum_cTerm.mono hΩ_sub)
    refine (differentiableOn_const _).div ((differentiableOn_const 1).sub differentiableOn_id) ?_
    intro s hs; exact sub_ne_zero.mpr (hΩ_sub hs).2.symm
  have hg_ana : AnalyticOnNhd ℂ (fun s => 1 / 2 - 1 / (1 - s) + ∑' m : ℕ, cTerm m s) Ω :=
    hg_diff.analyticOnNhd hΩ_open
  have h2_mem : (2 : ℂ) ∈ Ω := Or.inr (by simp [U3])
  have h13_mem : ((1 / 3 : ℂ)) ∈ Ω := Or.inl (Or.inl (by simp [U1]; norm_num))
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] (fun s => 1 / 2 - 1 / (1 - s) + ∑' m : ℕ, cTerm m s) := by
    have hU3_open : IsOpen U3 := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hU3_open.mem_nhds (by simp [U3] : (2 : ℂ) ∈ U3)] with s hs
    exact zeta_eq_euler_maclaurin_of_one_lt_re hs
  exact hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana hΩ_pre h2_mem hev h13_mem

lemma sum_rpow_neg_one_third_approx {U : ℕ} (hU : 1 ≤ U) :
    |(∑ u ∈ Icc 1 U, (u : ℝ) ^ (-(1 : ℝ) / 3)) -
      (3 / 2) * (U : ℝ) ^ ((2 : ℝ) / 3) -
      (1 / 2) * (U : ℝ) ^ (-(1 : ℝ) / 3) -
      (riemannZeta (1 / 3)).re| ≤ (U : ℝ) ^ (-(4 : ℝ) / 3) := by
  have hs_re : 0 < ((1 / 3 : ℂ)).re := by norm_num
  have hs1 : (1 / 3 : ℂ) ≠ 1 := by norm_num
  have hsum := summable_cTerm hs_re hs1
  have hsplit := hsum.sum_add_tsum_nat_add (U - 1)
  have htel := sum_cTerm_telescope (U - 1) (1 / 3)
  have hU1 : (U - 1 : ℕ) + 1 = U := Nat.sub_add_cancel hU
  rw [hU1] at htel
  have hz := zeta_one_third_eq
  rw [← hsplit, htel] at hz
  -- Take real parts of hz:
  -- Wait: rearrange hz first in ℂ!
  have hEqC : (∑ k ∈ range U, (k + 1 : ℂ) ^ (-(1 / 3 : ℂ))) -
      (3 / 2 : ℂ) * (U : ℂ) ^ ((2 / 3 : ℂ)) -
      (1 / 2 : ℂ) * (U : ℂ) ^ (-(1 / 3 : ℂ)) -
      riemannZeta (1 / 3) = -(∑' m : ℕ, cTerm (m + (U - 1)) (1 / 3)) := by
    have h1 : (1 : ℂ) - 1 / 3 = 2 / 3 := by norm_num
    have hUcast : ((U - 1 : ℕ) : ℂ) + 1 = (U : ℂ) := by exact_mod_cast hU1
    rw [hUcast, h1] at hz
    linear_combination -hz
  have hRe := congrArg Complex.re hEqC
  have hUpos : (0 : ℝ) < U := Nat.cast_pos.mpr hU
  have hsum_re : (∑ k ∈ range U, (k + 1 : ℂ) ^ (-(1 / 3 : ℂ))).re =
      ∑ u ∈ Icc 1 U, (u : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [Complex.re_sum]
    have hbij : ∑ k ∈ range U, ((k + 1 : ℂ) ^ (-(1 / 3 : ℂ))).re =
        ∑ k ∈ range U, ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hcast : (k + 1 : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, show (-(1 / 3 : ℂ)) = (((-(1 : ℝ) / 3 : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_cpow hpos.le, Complex.ofReal_re]
    rw [hbij]
    apply Finset.sum_bij (fun k _ => k + 1)
    · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
    · intro k1 _ k2 _ h; omega
    · intro u hu; simp only [mem_Icc] at hu; exact ⟨u - 1, mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hUcastR : (U : ℂ) = ((U : ℝ) : ℂ) := by push_cast; rfl
  have hU23_re : ((3 / 2 : ℂ) * (U : ℂ) ^ ((2 / 3 : ℂ))).re = (3 / 2) * (U : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hUcastR, show (2 / 3 : ℂ) = (((2 : ℝ) / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hUpos.le, show (3 / 2 : ℂ) = (((3 / 2 : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hU13_re : ((1 / 2 : ℂ) * (U : ℂ) ^ (-(1 / 3 : ℂ))).re = (1 / 2) * (U : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [hUcastR, show (-(1 / 3 : ℂ)) = (((-(1 : ℝ) / 3 : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_cpow hUpos.le, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Complex.sub_re, Complex.neg_re, hsum_re, hU23_re, hU13_re] at hRe
  rw [hRe, abs_neg]
  calc |(∑' m : ℕ, cTerm (m + (U - 1)) (1 / 3)).re|
      ≤ ‖∑' m : ℕ, cTerm (m + (U - 1)) (1 / 3)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' m : ℕ, ‖cTerm (m + (U - 1)) (1 / 3)‖ :=
        norm_tsum_le_tsum_norm (hsum.comp_injective (add_left_injective (U - 1))).norm
    _ ≤ (U : ℝ) ^ (-(4 : ℝ) / 3) := by
        -- Each term is bounded by (1/18) * (m + U)^(-7/3) ≤ (1/18) * (m + U)^(-2)... wait we need U^(-4/3)!
        -- Use telescoping: (m + U)^(-7/3) ≤ (3/4) * ((m + U - 1)^(-4/3) - (m + U)^(-4/3)) for m ≥ 1!
        have hterm : ∀ m : ℕ, ‖cTerm (m + (U - 1)) (1 / 3)‖ ≤
            (1 / 18 : ℝ) * ((m + U : ℕ) : ℝ) ^ (-(7 : ℝ) / 3) := by
          intro m
          have h1 := norm_cTerm_le (m + (U - 1)) hs_re hs1
          have hidx : m + (U - 1) + 1 = m + U := by omega
          rw [hidx] at h1
          have hnorm : ‖(1 / 3 : ℂ)‖ * ‖(1 / 3 : ℂ) + 1‖ / 8 = 1 / 18 := by
            have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
            have h43 : ‖(1 / 3 : ℂ) + 1‖ = 4 / 3 := by
              rw [show (1 / 3 : ℂ) + 1 = ((4 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
              norm_num
            rw [h13, h43]; norm_num
          have hre : -((1 / 3 : ℂ)).re - 2 = -(7 : ℝ) / 3 := by norm_num
          rw [hnorm, hre] at h1
          exact h1
        have hsum_r73 : Summable (fun m : ℕ => ((m + U : ℕ) : ℝ) ^ (-(7 : ℝ) / 3)) := by
          have h1 := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 7 / 3 by norm_num)).comp_injective (add_left_injective U)
          refine h1.congr fun m => ?_
          dsimp only [Function.comp_apply]
          rw [show (-(7 : ℝ) / 3) = -(7 / 3 : ℝ) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
        have hle1 : ∑' m : ℕ, ‖cTerm (m + (U - 1)) (1 / 3)‖ ≤
            (1 / 18) * ∑' m : ℕ, ((m + U : ℕ) : ℝ) ^ (-(7 : ℝ) / 3) := by
          rw [← tsum_mul_left]
          exact (hsum.comp_injective (add_left_injective (U - 1))).norm.tsum_le_tsum hterm (hsum_r73.mul_left _)
        -- Split m = 0 and m ≥ 1, and bound m ≥ 1 by telescoping (3/4)*(x^(-4/3) - (x+1)^(-4/3))
        have hsplit0 := hsum_r73.tsum_eq_zero_add
        -- For x > 0: (x + 1)^(-7/3) ≤ (3/4) * (x^(-4/3) - (x + 1)^(-4/3)) by MVT on t^(-4/3)
        have htel_step : ∀ m : ℕ, ((m + 1 + U : ℕ) : ℝ) ^ (-(7 : ℝ) / 3) ≤
            (3 / 4) * (((m + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3) - ((m + 1 + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3)) := by
          intro m
          set x : ℝ := ((m + U : ℕ) : ℝ)
          have hx : 0 < x := Nat.cast_pos.mpr (by omega)
          have hx1 : ((m + 1 + U : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
          rw [hx1]
          have hMVT : ∃ c ∈ Set.Ioo x (x + 1),
              (x + 1) ^ (-(4 : ℝ) / 3) - x ^ (-(4 : ℝ) / 3) =
                (-(4 : ℝ) / 3) * c ^ (-(7 : ℝ) / 3) * ((x + 1) - x) := by
            have hd := exists_deriv_eq_slope (f := fun t : ℝ => t ^ (-(4 : ℝ) / 3)) (by linarith : x < x + 1)
              (fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt (lt_of_lt_of_le hx ht.1)))).continuousWithinAt)
              (fun t ht => (Real.hasDerivAt_rpow_const (p := -(4 : ℝ) / 3) (Or.inl (ne_of_gt (lt_trans hx ht.1)))).differentiableAt.differentiableWithinAt)
            rcases hd with ⟨c, hc, hce⟩
            refine ⟨c, hc, ?_⟩
            have hderiv : deriv (fun t : ℝ => t ^ (-(4 : ℝ) / 3)) c = (-(4 : ℝ) / 3) * c ^ (-(7 : ℝ) / 3) := by
              have h1 := (Real.hasDerivAt_rpow_const (p := -(4 : ℝ) / 3) (Or.inl (ne_of_gt (lt_trans hx hc.1)))).deriv
              rw [h1]; congr 2; norm_num
            rw [hderiv] at hce
            field_simp at hce
            linarith
          rcases hMVT with ⟨c, hc, hce⟩
          have hc_le : (x + 1) ^ (-(7 : ℝ) / 3) ≤ c ^ (-(7 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_nonpos (by linarith [hc.1]) hc.2.le (by norm_num)
          nlinarith
        have htel_sum : HasSum (fun m : ℕ =>
            (3 / 4 : ℝ) * (((m + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3) - ((m + 1 + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3)))
            ((3 / 4 : ℝ) * (U : ℝ) ^ (-(4 : ℝ) / 3)) := by
          rw [hasSum_iff_tendsto_nat_of_nonneg]
          · have hpart : ∀ N : ℕ, ∑ m ∈ range N,
                (3 / 4 : ℝ) * (((m + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3) - ((m + 1 + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3)) =
                (3 / 4 : ℝ) * ((U : ℝ) ^ (-(4 : ℝ) / 3) - ((N + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3)) := by
              intro N
              induction N with
              | zero => simp
              | succ N ih =>
                rw [Finset.sum_range_succ, ih]
                have : N + 1 + U = (N + 1) + U := rfl
                ring
            simp_rw [hpart]
            have h0 : Tendsto (fun N : ℕ => ((N + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3)) atTop (𝓝 0) := by
              have hEq : (fun N : ℕ => ((N + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3)) =
                  fun N : ℕ => ((N + U : ℕ) : ℝ) ^ (-((4 : ℝ) / 3)) := by ext N; congr 1; ring
              rw [hEq]
              exact (tendsto_rpow_neg_atTop (by norm_num)).comp
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat U))
            simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
          · intro m
            have : ((m + 1 + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3) ≤ ((m + U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3) :=
              Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : m + U ≤ m + 1 + U)) (by norm_num)
            linarith
        have htail1 : ∑' m : ℕ, ((m + 1 + U : ℕ) : ℝ) ^ (-(7 : ℝ) / 3) ≤
            (3 / 4 : ℝ) * (U : ℝ) ^ (-(4 : ℝ) / 3) := by
          rw [← htel_sum.tsum_eq]
          exact (hsum_r73.comp_injective (add_left_injective 1)).tsum_le_tsum htel_step htel_sum.summable
        have hU73_le : (U : ℝ) ^ (-(7 : ℝ) / 3) ≤ (U : ℝ) ^ (-(4 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hU) (by norm_num)
        have h0_eq : ((0 + U : ℕ) : ℝ) ^ (-(7 : ℝ) / 3) = (U : ℝ) ^ (-(7 : ℝ) / 3) := by simp
        have hpos43 : 0 ≤ (U : ℝ) ^ (-(4 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg U) _
        calc ∑' m : ℕ, ‖cTerm (m + (U - 1)) (1 / 3)‖
            ≤ (1 / 18) * ((U : ℝ) ^ (-(7 : ℝ) / 3) + ∑' m : ℕ, ((m + 1 + U : ℕ) : ℝ) ^ (-(7 : ℝ) / 3)) := by
              rw [hsplit0, h0_eq] at hle1; exact hle1
          _ ≤ (1 / 18) * ((U : ℝ) ^ (-(4 : ℝ) / 3) + (3 / 4) * (U : ℝ) ^ (-(4 : ℝ) / 3)) := by
              nlinarith
          _ ≤ (U : ℝ) ^ (-(4 : ℝ) / 3) := by nlinarith

/-! ### Section 3: Sawtooth Fourier Approximation -/

noncomputable def psiPlusG (δ u : ℝ) : ℝ :=
  max (1 / 2 - (1 - δ) / δ * u) (u - 1 / 2)

noncomputable def psiPlusFun (δ x : ℝ) : ℝ :=
  psiPlusG δ (Int.fract x)

lemma psi_le_psiPlusFun (δ x : ℝ) : psi x ≤ psiPlusFun δ x := by
  unfold psi psiPlusFun psiPlusG
  exact le_max_right _ _

lemma neg_psiPlusFun_neg_le_psi {δ : ℝ} (_hδ0 : 0 < δ) (x : ℝ) :
    -psiPlusFun δ (-x) ≤ psi x := by
  by_cases hfx : Int.fract x = 0
  · have hfn : Int.fract (-x) = 0 := by
      rw [Int.fract_eq_zero_iff] at hfx ⊢
      rcases hfx with ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    unfold psi psiPlusFun psiPlusG
    rw [hfx, hfn]
    norm_num
  · have hfn : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg hfx
    have h1 : psi (-x) ≤ psiPlusFun δ (-x) := psi_le_psiPlusFun δ (-x)
    unfold psi at h1 ⊢
    rw [hfn] at h1
    linarith

lemma psiPlusG_zero_eq_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    psiPlusG δ 0 = psiPlusG δ 1 := by
  unfold psiPlusG
  have h1 : 1 / 2 - (1 - δ) / δ * 0 = 1 / 2 := by ring
  have h2 : 1 / 2 - (1 - δ) / δ * 1 ≤ 1 - 1 / 2 := by
    have : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith) hδ0.le
    linarith
  rw [h1, max_eq_left (by norm_num : (0 : ℝ) - 1 / 2 ≤ 1 / 2), max_eq_right h2]
  norm_num

lemma psiPlusG_eq_left {δ u : ℝ} (hδ0 : 0 < δ) (hu : u ≤ δ) :
    psiPlusG δ u = 1 / 2 - (1 - δ) / δ * u := by
  unfold psiPlusG
  apply max_eq_left
  have : u / δ ≤ 1 := (div_le_one hδ0).mpr hu
  have hdiff : (1 / 2 - (1 - δ) / δ * u) - (u - 1 / 2) = 1 - u / δ := by field_simp; ring
  linarith

lemma psiPlusG_eq_right {δ u : ℝ} (hδ0 : 0 < δ) (hu : δ ≤ u) :
    psiPlusG δ u = u - 1 / 2 := by
  unfold psiPlusG
  apply max_eq_right
  have : 1 ≤ u / δ := (one_le_div hδ0).mpr hu
  have hdiff : (1 / 2 - (1 - δ) / δ * u) - (u - 1 / 2) = 1 - u / δ := by field_simp; ring
  linarith

lemma integral_linear_mul_exp {a b : ℝ} {A B c : ℂ} (hc : c ≠ 0) :
    ∫ x in a..b, (A * (x : ℂ) + B) * Complex.exp (c * (x : ℂ)) =
      (((A * (b : ℂ) + B) / c - A / c ^ 2) * Complex.exp (c * (b : ℂ))) -
      (((A * (a : ℂ) + B) / c - A / c ^ 2) * Complex.exp (c * (a : ℂ))) := by
  let F : ℝ → ℂ := fun x => ((A * (x : ℂ) + B) / c - A / c ^ 2) * Complex.exp (c * (x : ℂ))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
  · intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (A * (t : ℂ) + B) / c - A / c ^ 2) (A / c) x := by
      have ha : HasDerivAt (fun t : ℝ => A * (t : ℂ) + B) (A * 1) x := (h1.const_mul A).add_const B
      have hb : HasDerivAt (fun t : ℝ => (A * (t : ℂ) + B) / c) (A * 1 / c) x := ha.div_const c
      simpa using hb.sub_const (A / c ^ 2)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ)) * (c * 1)) x :=
      (h1.const_mul c).cexp
    have hprod := hlin.mul hexp
    have hder : (A / c) * Complex.exp (c * (x : ℂ)) +
        ((A * (x : ℂ) + B) / c - A / c ^ 2) * (Complex.exp (c * (x : ℂ)) * (c * 1)) =
        (A * (x : ℂ) + B) * Complex.exp (c * (x : ℂ)) := by
      field_simp [hc]; ring
    rw [hder] at hprod
    exact hprod
  · refine Continuous.intervalIntegrable ?_ _ _
    exact ((continuous_const.mul Complex.continuous_ofReal).add continuous_const).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

lemma fourierCoeff_psiPlusCircle {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    let gC : ℝ → ℂ := fun u => (psiPlusG δ u : ℂ)
    let fCircle : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨AddCircle.liftIco (1 : ℝ) 0 gC,
        AddCircle.liftIco_zero_continuous (by dsimp [gC]; rw [psiPlusG_zero_eq_one hδ0 hδ1])
          (Complex.continuous_ofReal.comp (by
            unfold psiPlusG
            exact (continuous_const.sub (continuous_const.mul continuous_id)).max
              (continuous_id.sub continuous_const))).continuousOn⟩
    fourierCoeff fCircle 0 = (δ / 2 : ℂ) ∧
      ∀ n : ℤ, n ≠ 0 →
        fourierCoeff fCircle n =
          (1 - Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))) /
            (4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * (δ : ℂ)) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  dsimp only
  set gC : ℝ → ℂ := fun u => (psiPlusG δ u : ℂ)
  set fCircle : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 gC,
      AddCircle.liftIco_zero_continuous (by dsimp [gC]; rw [psiPlusG_zero_eq_one hδ0 hδ1])
        (Complex.continuous_ofReal.comp (by
          unfold psiPlusG
          exact (continuous_const.sub (continuous_const.mul continuous_id)).max
            (continuous_id.sub continuous_const))).continuousOn⟩
  have hfg_eq : ∀ n : ℤ,
      fourierCoeff fCircle n =
        ∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) * gC x := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral fCircle n 0]
    simp only [one_div, inv_one, one_smul, zero_add]
    have hae : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        @fourier (1 : ℝ) (-n) (x : AddCircle (1 : ℝ)) • fCircle (x : AddCircle (1 : ℝ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) * gC x := by
      intro x hx
      rw [smul_eq_mul, fourier_coe_apply]
      have hlift : fCircle (x : AddCircle (1 : ℝ)) = gC x := by
        change AddCircle.liftIco (1 : ℝ) 0 gC (x : AddCircle (1 : ℝ)) = gC x
        unfold AddCircle.liftIco
        simp only [Function.comp_apply, AddCircle.equivIco_coe_eq (show x ∈ Set.Ico (0 : ℝ) (0 + 1) from ⟨hx.1.le, by linarith [hx.2]⟩),
          Set.domRestrict_apply]
      rw [hlift]
      congr 1
      congr 1
      push_cast; ring
    exact intervalIntegral.integral_congr_ae (by
      have hmeas : MeasureTheory.volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [ae_iff.mpr (show volume {x : ℝ | ¬ (x ≠ 1)} = 0 by simpa using hmeas)] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      exact hae x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩)
  constructor
  · -- n = 0
    rw [hfg_eq 0]
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    have hcont : Continuous gC := Complex.continuous_ofReal.comp (by
      unfold psiPlusG
      exact (continuous_const.sub (continuous_const.mul continuous_id)).max
        (continuous_id.sub continuous_const))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ)
      (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ 1)]
    have hL : ∫ x in (0 : ℝ)..δ, gC x = ∫ x in (0 : ℝ)..δ, ((1 / 2 - (1 - δ) / δ * x : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hδ0.le] at hx
      dsimp [gC]; rw [psiPlusG_eq_left hδ0 hx.2]
    have hR : ∫ x in δ..(1 : ℝ), gC x = ∫ x in δ..(1 : ℝ), ((x - 1 / 2 : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp [gC]; rw [psiPlusG_eq_right hδ0 hx.1]
    rw [hL, hR, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hLval : ∫ x in (0 : ℝ)..δ, (1 / 2 - (1 - δ) / δ * x) = δ ^ 2 / 2 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) δ,
          HasDerivAt (fun t : ℝ => (1 / 2) * t - ((1 - δ) / (2 * δ)) * t ^ 2)
            (1 / 2 - (1 - δ) / δ * x) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * t) ((1 / 2) * 1) x := (hasDerivAt_id x).const_mul _
        have h2 := (hasDerivAt_pow 2 x).const_mul ((1 - δ) / (2 * δ))
        have h3 := h1.sub h2
        have hder : (1 / 2) * 1 - (1 - δ) / (2 * δ) * ((2 : ℕ) * x ^ (2 - 1)) = 1 / 2 - (1 - δ) / δ * x := by
          norm_num; field_simp [hδ0.ne']
        rw [hder] at h3; exact h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      field_simp [hδ0.ne']; ring
    have hRval : ∫ x in δ..(1 : ℝ), (x - 1 / 2) = δ / 2 - δ ^ 2 / 2 := by
      have hd : ∀ x ∈ Set.uIcc δ (1 : ℝ),
          HasDerivAt (fun t : ℝ => t ^ 2 / 2 - (1 / 2) * t) (x - 1 / 2) x := by
        intro x _
        have h1 := (hasDerivAt_pow 2 x).div_const 2
        have h2 : HasDerivAt (fun t : ℝ => (1 / 2) * t) ((1 / 2) * 1) x := (hasDerivAt_id x).const_mul _
        have h3 := h1.sub h2
        have hder : ((2 : ℕ) * x ^ (2 - 1)) / 2 - 1 / 2 * 1 = x - 1 / 2 := by norm_num
        rw [hder] at h3; exact h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
      ring
    rw [hLval, hRval]
    push_cast; ring
  · -- n ≠ 0
    intro n hn
    rw [hfg_eq n]
    set c : ℂ := -(2 * Real.pi * Complex.I * (n : ℂ))
    have hc : c ≠ 0 := by
      dsimp [c]
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hn]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
    have hexp_eq : ∀ x : ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) = Complex.exp (c * (x : ℂ)) := by
      intro x; congr 1; dsimp [c]; ring
    simp_rw [hexp_eq]
    have hcont : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ)) * gC x) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (by
          unfold psiPlusG
          exact (continuous_const.sub (continuous_const.mul continuous_id)).max
            (continuous_id.sub continuous_const)))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ)
      (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ 1)]
    have hL : ∫ x in (0 : ℝ)..δ, Complex.exp (c * (x : ℂ)) * gC x =
        ∫ x in (0 : ℝ)..δ, ((-((1 - (δ : ℂ)) / (δ : ℂ))) * (x : ℂ) + (1 / 2 : ℂ)) * Complex.exp (c * (x : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hδ0.le] at hx
      dsimp [gC]; rw [psiPlusG_eq_left hδ0 hx.2]
      push_cast; ring
    have hR : ∫ x in δ..(1 : ℝ), Complex.exp (c * (x : ℂ)) * gC x =
        ∫ x in δ..(1 : ℝ), ((1 : ℂ) * (x : ℂ) + (-(1 / 2 : ℂ))) * Complex.exp (c * (x : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp [gC]; rw [psiPlusG_eq_right hδ0 hx.1]
      push_cast; ring
    rw [hL, hR, integral_linear_mul_exp hc, integral_linear_mul_exp hc]
    have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      dsimp [c]
      have harg : -(2 * Real.pi * Complex.I * (n : ℂ)) * 1 = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp0, hexp1]
    have hc2 : c ^ 2 = -(4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2) := by
      dsimp [c]
      linear_combination (4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2) * Complex.I_sq
    have h4pi : (4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * (δ : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, hn, hδc]
    have hexpδ : Complex.exp (c * (δ : ℂ)) = Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ))) := by
      dsimp [c]; congr 1; ring
    rw [hexpδ]
    simp only [Complex.ofReal_zero, Complex.ofReal_one]
    field_simp [hc, hδc, h4pi]
    rw [hc2]
    ring

lemma norm_one_sub_exp_I_mul_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * (t : ℂ)) := by
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
    · intro t _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h := (h1.const_mul Complex.I).cexp
      have hder : Complex.exp (Complex.I * (t : ℂ)) * (Complex.I * 1) =
          Complex.I * Complex.exp (Complex.I * (t : ℂ)) := by ring
      rw [hder] at h; exact h
    · exact (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have h0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [h0] at h1
  rw [norm_sub_rev, h1]
  have hle : ‖∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 1 * |θ - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa using hle

lemma sum_psi_le_exp_sums (I : Finset ℕ) (f : ℕ → ℝ) {H : ℕ} (hH : 1 ≤ H) :
    |∑ v ∈ I, psi (f v)| ≤
      (I.card : ℝ) / (H : ℝ) +
      ∑ h ∈ Icc 1 (H ^ 2), (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * f v)‖ := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  set δ : ℝ := 1 / (2 * (H : ℝ))
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 / 2 := by dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- Construct fCircle as in fourierCoeff_psiPlusCircle
  set gC : ℝ → ℂ := fun u => (psiPlusG δ u : ℂ)
  set fCircle : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 gC,
      AddCircle.liftIco_zero_continuous (by dsimp [gC]; rw [psiPlusG_zero_eq_one hδ0 hδ1])
        (Complex.continuous_ofReal.comp (by
          unfold psiPlusG
          exact (continuous_const.sub (continuous_const.mul continuous_id)).max
            (continuous_id.sub continuous_const))).continuousOn⟩
  have ⟨hc0, hcn⟩ := fourierCoeff_psiPlusCircle hδ0 hδ1
  change fourierCoeff fCircle 0 = (δ / 2 : ℂ) at hc0
  change ∀ n : ℤ, n ≠ 0 → fourierCoeff fCircle n =
    (1 - Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))) /
      (4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * (δ : ℂ)) at hcn
  -- Norm bounds on fourierCoeff fCircle n for n ≠ 0:
  have hnorm_le_inv : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff fCircle n‖ ≤ 1 / (2 * Real.pi * |(n : ℝ)|) := by
    intro n hn
    rw [hcn n hn, norm_div]
    have hnum : ‖(1 : ℂ) - Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))‖ ≤
        2 * Real.pi * |(n : ℝ)| * δ := by
      have harg : -(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)) =
          Complex.I * ((-(2 * Real.pi * (n : ℝ) * δ) : ℝ) : ℂ) := by push_cast; ring
      rw [harg]
      calc ‖(1 : ℂ) - Complex.exp (Complex.I * ((-(2 * Real.pi * (n : ℝ) * δ) : ℝ) : ℂ))‖
          ≤ |-(2 * Real.pi * (n : ℝ) * δ)| := norm_one_sub_exp_I_mul_le _
        _ = 2 * Real.pi * |(n : ℝ)| * δ := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, abs_of_pos hδ0]
    have hden : ‖(4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * (δ : ℂ))‖ =
        4 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 * δ := by
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_intCast,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hδ0]
    rw [hden]
    have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    calc ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))‖ /
          (4 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 * δ)
        ≤ (2 * Real.pi * |(n : ℝ)| * δ) / (4 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 * δ) := by gcongr
      _ = 1 / (2 * Real.pi * |(n : ℝ)|) := by field_simp [Real.pi_ne_zero, hn_pos.ne', hδ0.ne']; ring
  have hnorm_le_sq : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff fCircle n‖ ≤ 1 / (2 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 * δ) := by
    intro n hn
    rw [hcn n hn, norm_div]
    have hnum : ‖(1 : ℂ) - Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))‖ ≤ 2 := by
      have harg : -(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)) =
          ((-(2 * Real.pi * (n : ℝ) * δ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      calc ‖(1 : ℂ) - Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_one, harg, Complex.norm_exp_ofReal_mul_I]
        _ = 2 := by norm_num
    have hden : ‖(4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * (δ : ℂ))‖ =
        4 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 * δ := by
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_intCast,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hδ0]
    rw [hden]
    have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    calc ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (δ : ℂ)))‖ /
          (4 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 * δ)
        ≤ 2 / (4 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 * δ) := by gcongr
      _ = 1 / (2 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 * δ) := by field_simp [Real.pi_ne_zero, hn_pos.ne', hδ0.ne']; ring
  -- Summability of fourierCoeff fCircle
  have hsum_coeff : Summable (fourierCoeff fCircle) := by
    have hnat : Summable (fun k : ℕ => 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * δ)) := by
      have h1 := Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)
      have h2 := h1.mul_left (1 / (2 * Real.pi ^ 2 * δ))
      refine h2.congr fun k => ?_
      by_cases hk : k = 0
      · simp [hk]
      · field_simp [Real.pi_ne_zero, hδ0.ne', Nat.cast_ne_zero.mpr hk]
    have hint : Summable (fun n : ℤ => 1 / (2 * Real.pi ^ 2 * |(n : ℝ)| ^ 2 * δ)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · refine hnat.congr fun k => ?_; simp
      · refine hnat.congr fun k => ?_; simp
    refine Summable.of_norm_bounded_eventually hint ?_
    filter_upwards [Filter.eventually_cofinite.mpr (show {n : ℤ | ¬ (n ≠ 0)}.Finite by
      simpa using Set.finite_singleton (0 : ℤ))] with n hn
    exact hnorm_le_sq n hn
  -- Evaluate fCircle at (x : AddCircle 1) = (psiPlusFun δ x : ℂ)
  have hfCircle_eval : ∀ x : ℝ, fCircle (x : AddCircle (1 : ℝ)) = (psiPlusFun δ x : ℂ) := by
    intro x
    have hmod : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq]
      refine ⟨-⌊x⌋, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.fract]
      ring
    rw [hmod]
    change AddCircle.liftIco (1 : ℝ) 0 gC ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (psiPlusFun δ x : ℂ)
    unfold AddCircle.liftIco
    simp only [Function.comp_apply,
      AddCircle.equivIco_coe_eq (show Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) from
        ⟨Int.fract_nonneg x, by linarith [Int.fract_lt_one x]⟩),
      Set.domRestrict_apply]
    rfl
  -- Bound ∑ v ∈ I, psiPlusFun δ (g v) for any g : ℕ → ℝ
  have hbound_plus : ∀ g : ℕ → ℝ,
      ∑ v ∈ I, psiPlusFun δ (g v) ≤
        (I.card : ℝ) / (H : ℝ) +
        ∑ h ∈ Icc 1 (H ^ 2), (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ := by
    intro g
    have hpt : ∀ v ∈ I, HasSum (fun n : ℤ => fourierCoeff fCircle n * eChar ((n : ℝ) * g v))
        (psiPlusFun δ (g v) : ℂ) := by
      intro v _
      have hs := has_pointwise_sum_fourier_series_of_summable hsum_coeff ((g v : ℝ) : AddCircle (1 : ℝ))
      rw [hfCircle_eval (g v)] at hs
      refine hs.congr_fun fun n => ?_
      rw [smul_eq_mul, fourier_coe_apply]
      unfold eChar; congr 2; push_cast; ring
    have hsum_I : HasSum (fun n : ℤ => fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v))
        ((∑ v ∈ I, psiPlusFun δ (g v) : ℝ) : ℂ) := by
      have h1 := hasSum_sum (s := I) (fun v hv => hpt v hv)
      push_cast
      refine h1.congr_fun fun n => ?_
      rw [Finset.mul_sum]
    -- Split ℤ into {0}, ±[1, H^2], and tail |n| > H^2
    have hsum_norm : Summable (fun n : ℤ => ‖fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsum_coeff.norm.mul_right (I.card : ℝ))
      rw [norm_mul]
      gcongr
      calc ‖∑ v ∈ I, eChar ((n : ℝ) * g v)‖ ≤ ∑ v ∈ I, ‖eChar ((n : ℝ) * g v)‖ := norm_sum_le _ _
        _ = (I.card : ℝ) := by simp [norm_eChar]
    set S_fin : Finset ℤ := Icc (-((H ^ 2 : ℕ) : ℤ)) ((H ^ 2 : ℕ) : ℤ)
    have hsplit := hsum_I.summable.sum_add_tsum_compl (s := S_fin)
    -- Real part of total = sum over S_fin + tail
    have htotal : (∑ v ∈ I, psiPlusFun δ (g v) : ℝ) =
        ((∑ n ∈ S_fin, fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)) +
         ∑' n : (S_finᶜ : Set ℤ), fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)).re := by
      rw [hsplit, hsum_I.tsum_eq, Complex.ofReal_re]
    rw [htotal, Complex.add_re]
    -- Bound S_fin part: n = 0 gives (δ/2)*I.card = I.card/(4*H); n = ±h gives ≤ (1/(π*h))*‖∑ eChar(h*g v)‖
    have hSfin_le : (∑ n ∈ S_fin, fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)).re ≤
        (I.card : ℝ) / (4 * (H : ℝ)) +
        ∑ h ∈ Icc 1 (H ^ 2), (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ := by
      have hSfin_eq : S_fin = insert (0 : ℤ)
          ((Icc 1 (H ^ 2)).image (fun h : ℕ => (h : ℤ)) ∪ (Icc 1 (H ^ 2)).image (fun h : ℕ => -(h : ℤ))) := by
        ext n; simp only [S_fin, mem_Icc, mem_insert, mem_union, mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · right
            by_cases hn_pos : 0 < n
            · left; exact ⟨n.toNat, ⟨by omega, by omega⟩, by omega⟩
            · right; exact ⟨(-n).toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨h, ⟨h1, h2⟩, rfl⟩ | ⟨h, ⟨h1, h2⟩, rfl⟩) <;> omega
      rw [hSfin_eq, Finset.sum_insert, Finset.sum_union, Complex.add_re, Complex.add_re]
      · have h0_re : (fourierCoeff fCircle 0 * ∑ v ∈ I, eChar (((0 : ℤ) : ℝ) * g v)).re =
            (I.card : ℝ) / (4 * (H : ℝ)) := by
          rw [hc0]
          simp only [Int.cast_zero, zero_mul, eChar, Complex.ofReal_zero, mul_zero,
            Complex.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : ((δ / 2 : ℂ) * (I.card : ℂ)) = (((δ / 2 * I.card : ℝ)) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]
          dsimp [δ]; ring
        have hpos_le : (∑ n ∈ (Icc 1 (H ^ 2)).image (fun h : ℕ => (h : ℤ)),
            fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)).re ≤
            ∑ h ∈ Icc 1 (H ^ 2), (1 / (2 * Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ := by
          rw [Finset.sum_image (f := fun n : ℤ => fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v))
            (g := fun h : ℕ => (h : ℤ)) (fun _ _ _ _ h => Nat.cast_inj.mp h)]
          calc (∑ h ∈ Icc 1 (H ^ 2), fourierCoeff fCircle (h : ℤ) * ∑ v ∈ I, eChar (((h : ℤ) : ℝ) * g v)).re
              ≤ ‖∑ h ∈ Icc 1 (H ^ 2), fourierCoeff fCircle (h : ℤ) * ∑ v ∈ I, eChar (((h : ℤ) : ℝ) * g v)‖ :=
                Complex.re_le_norm _
            _ ≤ ∑ h ∈ Icc 1 (H ^ 2), ‖fourierCoeff fCircle (h : ℤ) * ∑ v ∈ I, eChar (((h : ℤ) : ℝ) * g v)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ h ∈ Icc 1 (H ^ 2), (1 / (2 * Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ := by
                refine Finset.sum_le_sum fun h hh => ?_
                rw [mem_Icc] at hh
                rw [norm_mul, Int.cast_natCast]
                have hn0 : (h : ℤ) ≠ 0 := by omega
                have hbd := hnorm_le_inv (h : ℤ) hn0
                rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h)] at hbd
                gcongr
        have hneg_le : (∑ n ∈ (Icc 1 (H ^ 2)).image (fun h : ℕ => -(h : ℤ)),
            fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)).re ≤
            ∑ h ∈ Icc 1 (H ^ 2), (1 / (2 * Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ := by
          rw [Finset.sum_image (f := fun n : ℤ => fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v))
            (g := fun h : ℕ => -(h : ℤ)) (fun _ _ _ _ h => Nat.cast_inj.mp (neg_inj.mp h))]
          calc _
              ≤ ‖∑ h ∈ Icc 1 (H ^ 2), fourierCoeff fCircle (-(h : ℤ)) * ∑ v ∈ I, eChar (((-(h : ℤ) : ℤ) : ℝ) * g v)‖ :=
                Complex.re_le_norm _
            _ ≤ ∑ h ∈ Icc 1 (H ^ 2), ‖fourierCoeff fCircle (-(h : ℤ)) * ∑ v ∈ I, eChar (((-(h : ℤ) : ℤ) : ℝ) * g v)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ h ∈ Icc 1 (H ^ 2), (1 / (2 * Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ := by
                refine Finset.sum_le_sum fun h hh => ?_
                rw [mem_Icc] at hh
                rw [norm_mul]
                have hn0 : -(h : ℤ) ≠ 0 := by omega
                have hbd := hnorm_le_inv (-(h : ℤ)) hn0
                rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg h)] at hbd
                have hconj : ‖∑ v ∈ I, eChar (((-(h : ℤ) : ℤ) : ℝ) * g v)‖ = ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ := by
                  have : ∑ v ∈ I, eChar (((-(h : ℤ) : ℤ) : ℝ) * g v) = star (∑ v ∈ I, eChar ((h : ℝ) * g v)) := by
                    rw [star_sum]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    rw [Int.cast_neg, Int.cast_natCast, neg_mul, eChar_neg]
                  rw [this, norm_star]
                rw [hconj]
                gcongr
        have hcomb : ∑ h ∈ Icc 1 (H ^ 2), (1 / (2 * Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ +
            ∑ h ∈ Icc 1 (H ^ 2), (1 / (2 * Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ =
            ∑ h ∈ Icc 1 (H ^ 2), (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * g v)‖ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          ring
        linarith
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_image, mem_Icc] at hx1 hx2
        rcases hx1 with ⟨a, ⟨ha, _⟩, rfl⟩; rcases hx2 with ⟨b, ⟨hb, _⟩, heq⟩; omega
      · simp only [mem_union, mem_image, mem_Icc]; rintro (⟨a, ⟨ha, _⟩, heq⟩ | ⟨a, ⟨ha, _⟩, heq⟩) <;> omega
    -- Bound tail |n| > H^2 by I.card / (4 * H) (actually 2*I.card/(π^2*H) ≤ I.card/(2*H))
    have htail_le : (∑' n : (S_finᶜ : Set ℤ), fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)).re ≤
        (I.card : ℝ) / (2 * (H : ℝ)) := by
      have hsum_compl : Summable (fun n : (S_finᶜ : Set ℤ) => ‖fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)‖) :=
        hsum_norm.subtype _
      have htail_nat : ∑' k : ℕ, (((k + (H ^ 2 + 1) : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ ≤ 1 / ((H : ℝ) ^ 2) := by
        have hsum2 : Summable (fun k : ℕ => (((k + (H ^ 2 + 1) : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
          (Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)).comp_injective (add_left_injective (H ^ 2 + 1))
        have htelesc : HasSum (fun k : ℕ => 1 / ((k + H ^ 2 : ℕ) : ℝ) - 1 / ((k + H ^ 2 + 1 : ℕ) : ℝ))
            (1 / ((H ^ 2 : ℕ) : ℝ)) := by
          rw [hasSum_iff_tendsto_nat_of_nonneg]
          · have hpart : ∀ N : ℕ, ∑ k ∈ range N, (1 / ((k + H ^ 2 : ℕ) : ℝ) - 1 / ((k + H ^ 2 + 1 : ℕ) : ℝ)) =
                1 / ((H ^ 2 : ℕ) : ℝ) - 1 / ((N + H ^ 2 : ℕ) : ℝ) := by
              intro N; induction N with
              | zero => simp
              | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
            simp_rw [hpart]
            have h0 : Tendsto (fun N : ℕ => 1 / ((N + H ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
              have h1 := tendsto_inv_atTop_zero.comp
                ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat (H ^ 2)))
              exact h1.congr fun N => (one_div _).symm
            simpa using tendsto_const_nhds.sub h0
          · intro k
            rw [sub_nonneg]
            apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (by positivity))
            exact_mod_cast (show k + H ^ 2 ≤ k + H ^ 2 + 1 by omega)
        have hle_term : ∀ k : ℕ, (((k + (H ^ 2 + 1) : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ ≤
            1 / ((k + H ^ 2 : ℕ) : ℝ) - 1 / ((k + H ^ 2 + 1 : ℕ) : ℝ) := by
          intro k
          have ha : (0 : ℝ) < ((k + H ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
          have hb : ((k + H ^ 2 + 1 : ℕ) : ℝ) = ((k + H ^ 2 : ℕ) : ℝ) + 1 := by push_cast; ring
          have hc : ((k + (H ^ 2 + 1) : ℕ) : ℝ) = ((k + H ^ 2 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hb, hc, inv_eq_one_div, div_sub_div _ _ ha.ne' (by linarith),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc ∑' k : ℕ, (((k + (H ^ 2 + 1) : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
            ≤ ∑' k : ℕ, (1 / ((k + H ^ 2 : ℕ) : ℝ) - 1 / ((k + H ^ 2 + 1 : ℕ) : ℝ)) :=
              hsum2.tsum_le_tsum hle_term htelesc.summable
          _ = 1 / ((H ^ 2 : ℕ) : ℝ) := htelesc.tsum_eq
          _ = 1 / ((H : ℝ) ^ 2) := by push_cast; rfl
      -- Compare ∑'_{n ∈ S_finᶜ} ‖...‖ with 2 * (I.card / (2 π^2 δ)) * ∑' k, 1/(k + H^2 + 1)^2
      have hcompl_le : ∑' n : (S_finᶜ : Set ℤ), ‖fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)‖ ≤
          2 * ((I.card : ℝ) / (2 * Real.pi ^ 2 * δ)) * ∑' k : ℕ, (((k + (H ^ 2 + 1) : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
        set K : ℕ := H ^ 2
        let eBij : Bool × ℕ ≃ (S_finᶜ : Set ℤ) :=
          { toFun := fun p => ⟨if p.1 then ((p.2 + (K + 1) : ℕ) : ℤ) else -((p.2 + (K + 1) : ℕ) : ℤ), by
              simp only [Set.mem_compl_iff, SetLike.mem_coe, S_fin, mem_Icc]
              cases p.1
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [↓reduceIte]; omega⟩
            invFun := fun z => if 0 < z.1 then (true, z.1.toNat - (K + 1)) else (false, (-z.1).toNat - (K + 1))
            left_inv := fun ⟨b, k⟩ => by
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hnot : ¬ (0 < -((k + (K + 1) : ℕ) : ℤ)) := by omega
                rw [if_neg hnot]; ext <;> simp <;> omega
              · simp only [↓reduceIte]
                have hpos : (0 : ℤ) < ((k + (K + 1) : ℕ) : ℤ) := by omega
                rw [if_pos hpos]; ext <;> simp <;> omega
            right_inv := fun ⟨z, hz⟩ => by
              simp only [Set.mem_compl_iff, SetLike.mem_coe, S_fin, mem_Icc] at hz
              ext
              by_cases hpos : 0 < z
              · simp only [hpos, ↓reduceIte]; omega
              · simp only [hpos, ↓reduceIte, Bool.false_eq_true]; omega }
        rw [← eBij.tsum_eq]
        have hsum_prod : Summable (fun p : Bool × ℕ =>
            ‖fourierCoeff fCircle (eBij p) * ∑ v ∈ I, eChar (((eBij p : ℤ) : ℝ) * g v)‖) :=
          hsum_compl.comp_injective eBij.injective
        rw [hsum_prod.tsum_prod]
        simp only [tsum_fintype, Fintype.sum_bool]
        have hbranch : ∀ b : Bool,
            ∑' k : ℕ, ‖fourierCoeff fCircle (eBij (b, k)) * ∑ v ∈ I, eChar (((eBij (b, k) : ℤ) : ℝ) * g v)‖ ≤
              ((I.card : ℝ) / (2 * Real.pi ^ 2 * δ)) * ∑' k : ℕ, (((k + (K + 1) : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
          intro b
          rw [← tsum_mul_left]
          have hsum_rhs : Summable (fun k : ℕ =>
              ((I.card : ℝ) / (2 * Real.pi ^ 2 * δ)) * (((k + (K + 1) : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
            ((Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)).comp_injective (add_left_injective (K + 1))).mul_left _
          refine (hsum_prod.comp_injective (fun _ _ h => (Prod.mk.inj h).2)).tsum_le_tsum (fun k => ?_) hsum_rhs
          rw [norm_mul]
          have hne0 : (eBij (b, k) : ℤ) ≠ 0 := by cases b <;> simp [eBij] <;> omega
          have habs : |((eBij (b, k) : ℤ) : ℝ)| = ((k + (K + 1) : ℕ) : ℝ) := by
            cases b
            · simp only [eBij, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Int.cast_neg,
                Int.cast_natCast, abs_neg]
              exact abs_of_nonneg (Nat.cast_nonneg _)
            · simp only [eBij, Equiv.coe_fn_mk, ↓reduceIte, Int.cast_natCast]
              exact abs_of_nonneg (Nat.cast_nonneg _)
          have hc_le := hnorm_le_sq (eBij (b, k)) hne0
          rw [habs] at hc_le
          have he_le : ‖∑ v ∈ I, eChar (((eBij (b, k) : ℤ) : ℝ) * g v)‖ ≤ (I.card : ℝ) := by
            calc _ ≤ ∑ v ∈ I, ‖eChar (((eBij (b, k) : ℤ) : ℝ) * g v)‖ := norm_sum_le _ _
              _ = (I.card : ℝ) := by simp [norm_eChar]
          calc ‖fourierCoeff fCircle (eBij (b, k))‖ * ‖∑ v ∈ I, eChar (((eBij (b, k) : ℤ) : ℝ) * g v)‖
              ≤ (1 / (2 * Real.pi ^ 2 * ((k + (K + 1) : ℕ) : ℝ) ^ 2 * δ)) * (I.card : ℝ) :=
                mul_le_mul hc_le he_le (norm_nonneg _) (by positivity)
            _ = ((I.card : ℝ) / (2 * Real.pi ^ 2 * δ)) * (((k + (K + 1) : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
                have hkpos : (0 : ℝ) < ((k + (K + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
                field_simp [Real.pi_ne_zero, hδ0.ne', hkpos.ne']
        linarith [hbranch true, hbranch false]
      have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      calc (∑' n : (S_finᶜ : Set ℤ), fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)).re
          ≤ ‖∑' n : (S_finᶜ : Set ℤ), fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)‖ :=
            Complex.re_le_norm _
        _ ≤ ∑' n : (S_finᶜ : Set ℤ), ‖fourierCoeff fCircle n * ∑ v ∈ I, eChar ((n : ℝ) * g v)‖ :=
            norm_tsum_le_tsum_norm hsum_compl
        _ ≤ 2 * ((I.card : ℝ) / (2 * Real.pi ^ 2 * δ)) * (1 / ((H : ℝ) ^ 2)) := by
            exact le_trans hcompl_le (mul_le_mul_of_nonneg_left htail_nat (by positivity))
        _ = (2 * (I.card : ℝ)) / (Real.pi ^ 2 * (H : ℝ)) := by
            dsimp [δ]; field_simp [Real.pi_ne_zero, hH_pos.ne']
        _ ≤ (I.card : ℝ) / (2 * (H : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hIH : 0 ≤ (I.card : ℝ) * (H : ℝ) := by positivity
            nlinarith
    have h42 : (I.card : ℝ) / (4 * (H : ℝ)) + (I.card : ℝ) / (2 * (H : ℝ)) ≤ (I.card : ℝ) / (H : ℝ) := by
      have : (I.card : ℝ) / (4 * (H : ℝ)) + (I.card : ℝ) / (2 * (H : ℝ)) = (3 / 4) * ((I.card : ℝ) / (H : ℝ)) := by ring
      have hnn : 0 ≤ (I.card : ℝ) / (H : ℝ) := by positivity
      linarith
    linarith
  -- Apply hbound_plus to f and -f
  rw [abs_le]
  constructor
  · have hneg : -∑ v ∈ I, psi (f v) ≤ ∑ v ∈ I, psiPlusFun δ (-f v) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun v _ => by linarith [neg_psiPlusFun_neg_le_psi hδ0 (f v)]
    have hbd := hbound_plus (fun v => -f v)
    have hconj_sum : ∑ h ∈ Icc 1 (H ^ 2), (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * (-f v))‖ =
        ∑ h ∈ Icc 1 (H ^ 2), (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ I, eChar ((h : ℝ) * f v)‖ := by
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      have : ∑ v ∈ I, eChar ((h : ℝ) * (-f v)) = star (∑ v ∈ I, eChar ((h : ℝ) * f v)) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [mul_neg, eChar_neg]
      rw [this, norm_star]
    rw [hconj_sum] at hbd
    linarith
  · have hpos : ∑ v ∈ I, psi (f v) ≤ ∑ v ∈ I, psiPlusFun δ (f v) :=
      Finset.sum_le_sum fun v _ => psi_le_psiPlusFun δ (f v)
    exact le_trans hpos (hbound_plus f)

/-! ### Section 4: Kusmin–Landau & Weyl A-process -/

lemma cot_le_inv_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ≤ 1 / (2 * x) := by
  have hsin : 2 * x ≤ Real.sin (Real.pi * x) := by
    have h1 := Real.mul_le_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos] : Real.pi * x ≤ Real.pi / 2)
    have : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    linarith
  have hsin_pos : 0 < Real.sin (Real.pi * x) := by linarith
  have hcos : Real.cos (Real.pi * x) ≤ 1 := Real.cos_le_one _
  rw [div_le_div_iff₀ hsin_pos (by positivity)]
  nlinarith

lemma eChar_add_eq_neg_I_cot_mul_sub {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (z : ℂ) :
    z * eChar δ + z =
      -Complex.I * ((Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ) : ℝ) : ℂ) *
        (z * eChar δ - z) := by
  have hsin_ne : Real.sin (Real.pi * δ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hsin_c : (Real.sin (Real.pi * δ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  unfold eChar
  set w : ℂ := Complex.exp (Real.pi * Complex.I * δ)
  have hw2 : w * w = Complex.exp (2 * Real.pi * Complex.I * δ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hwinv : w * Complex.exp (-(Real.pi * Complex.I * δ)) = 1 := by
    rw [← Complex.exp_add]; simp
  set v : ℂ := Complex.exp (-(Real.pi * Complex.I * δ))
  have hcos : (Real.cos (Real.pi * δ) : ℂ) = (w + v) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : ((Real.pi * δ : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I * (δ : ℂ) := by push_cast; ring
    have h2 : -((Real.pi * δ : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I * (δ : ℂ)) := by push_cast; ring
    rw [h1, h2]
  have hsin : (Real.sin (Real.pi * δ) : ℂ) = (v - w) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : ((Real.pi * δ : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I * (δ : ℂ) := by push_cast; ring
    have h2 : -((Real.pi * δ : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I * (δ : ℂ)) := by push_cast; ring
    rw [h1, h2]
  have hwv : w - v ≠ 0 := by
    intro h0
    have : (Real.sin (Real.pi * δ) : ℂ) = 0 := by
      rw [hsin, show v - w = -(w - v) by ring, h0]; simp
    exact hsin_c this
  have hcot : -Complex.I * ((Real.cos (Real.pi * δ) : ℂ) / (Real.sin (Real.pi * δ) : ℂ)) =
      (w + v) / (w - v) := by
    rw [hcos, hsin]
    have hden : (v - w) * Complex.I / 2 ≠ 0 := by rwa [← hsin]
    have hvw : v - w ≠ 0 := by intro h0; apply hwv; linear_combination -h0
    field_simp [hden, hwv, hvw, Complex.I_ne_zero]
    ring
  rw [← hw2, Complex.ofReal_div, hcot]
  field_simp [hwv]
  linear_combination -2 * z * w * hwinv

lemma abel_sum_range (c : ℕ → ℝ) (z : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ range (m + 1), (c k : ℂ) * (z (k + 1) - z k) =
      (c m : ℂ) * z (m + 1) - (c 0 : ℂ) * z 0 -
        ∑ k ∈ range m, ((c (k + 1) - c k : ℝ) : ℂ) * z (k + 1) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast; ring

lemma kusmin_landau {a b : ℕ} {G : ℕ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hdiff : ∀ k, a ≤ k → k + 1 ≤ b → θ ≤ G (k + 1) - G k ∧ G (k + 1) - G k ≤ 1 / 2)
    (hmono : ∀ k, a ≤ k → k + 2 ≤ b → G (k + 2) - G (k + 1) ≤ G (k + 1) - G k) :
    ‖∑ k ∈ Icc a b, eChar (G k)‖ ≤ 1 + 1 / (2 * θ) := by
  by_cases hab : b ≤ a
  · by_cases heq : a = b
    · subst heq
      simp only [Icc_self, sum_singleton, norm_eChar]
      have : 0 ≤ 1 / (2 * θ) := by positivity
      linarith
    · have : Icc a b = ∅ := Icc_eq_empty (by omega)
      rw [this, sum_empty, norm_zero]
      positivity
  push Not at hab
  set m : ℕ := b - a - 1
  have hm : a + (m + 1) = b := by omega
  set z : ℕ → ℂ := fun j => eChar (G (a + j))
  set c : ℕ → ℝ := fun j => Real.cos (Real.pi * (G (a + j + 1) - G (a + j))) /
    Real.sin (Real.pi * (G (a + j + 1) - G (a + j)))
  have hsum_eq : ∑ k ∈ Icc a b, eChar (G k) = ∑ j ∈ range (m + 2), z j := by
    apply Finset.sum_bij (fun k _ => k - a)
    · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
    · intro k1 hk1 k2 hk2 h; rw [mem_Icc] at hk1 hk2; omega
    · intro j hj; rw [mem_range] at hj
      exact ⟨a + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [mem_Icc] at hk; dsimp [z]; congr 2; omega
  rw [hsum_eq]
  have hstep : ∀ j ∈ range (m + 1), z (j + 1) + z j = -Complex.I * (c j : ℂ) * (z (j + 1) - z j) := by
    intro j hj
    rw [mem_range] at hj
    have ⟨hlo, hhi⟩ := hdiff (a + j) (by omega) (by omega)
    have hzeq : z (j + 1) = z j * eChar (G (a + j + 1) - G (a + j)) := by
      dsimp [z]; rw [← eChar_add]; congr 1
      have : a + (j + 1) = a + j + 1 := by omega
      rw [this]; ring
    rw [hzeq]
    exact eChar_add_eq_neg_I_cot_mul_sub (lt_of_lt_of_le hθ hlo) hhi (z j)
  have hLHS : ∑ j ∈ range (m + 1), (z (j + 1) + z j) =
      2 * (∑ j ∈ range (m + 2), z j) - z 0 - z (m + 1) := by
    have h1 := Finset.sum_range_succ' z (m + 1)
    have h2 := Finset.sum_range_succ z (m + 1)
    rw [sum_add_distrib]
    linear_combination -h1 - h2
  have hRHS : ∑ j ∈ range (m + 1), (z (j + 1) + z j) =
      -Complex.I * ((c m : ℂ) * z (m + 1) - (c 0 : ℂ) * z 0 -
        ∑ j ∈ range m, ((c (j + 1) - c j : ℝ) : ℂ) * z (j + 1)) := by
    calc ∑ j ∈ range (m + 1), (z (j + 1) + z j)
        = ∑ j ∈ range (m + 1), (-Complex.I * ((c j : ℂ) * (z (j + 1) - z j))) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hstep j hj]; ring
      _ = -Complex.I * ∑ j ∈ range (m + 1), (c j : ℂ) * (z (j + 1) - z j) := by
          rw [← Finset.mul_sum]
      _ = _ := by rw [abel_sum_range]
  -- Properties of c: 0 ≤ c j, c j ≤ c (j + 1), c m ≤ 1 / (2 * θ)
  have hc_nonneg : ∀ j, j ≤ m → 0 ≤ c j := by
    intro j hj
    have ⟨hlo, hhi⟩ := hdiff (a + j) (by omega) (by omega)
    have hpos := lt_of_lt_of_le hθ hlo
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).le
  have hc_mono : ∀ j ∈ range m, c j ≤ c (j + 1) := by
    intro j hj
    rw [mem_range] at hj
    have ⟨hlo1, hhi1⟩ := hdiff (a + j) (by omega) (by omega)
    have ⟨hlo2, hhi2⟩ := hdiff (a + j + 1) (by omega) (by omega)
    have hdec := hmono (a + j) (by omega) (by omega)
    set x1 := Real.pi * (G (a + j + 1) - G (a + j))
    set x2 := Real.pi * (G (a + j + 2) - G (a + j + 1))
    have hx_le : x2 ≤ x1 := mul_le_mul_of_nonneg_left hdec Real.pi_pos.le
    have hsin1 : 0 < Real.sin x1 :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hsin2 : 0 < Real.sin x2 :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hcos_le : Real.cos x1 ≤ Real.cos x2 :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ hx_le
    have hsin_le : Real.sin x2 ≤ Real.sin x1 :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ hx_le
    dsimp [c]
    have hidx : a + (j + 1) = a + j + 1 := by omega
    have hidx2 : a + j + 1 + 1 = a + j + 2 := by omega
    rw [hidx, hidx2]
    rw [div_le_div_iff₀ hsin1 hsin2]
    have hcos2_nn : 0 ≤ Real.cos x2 :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    nlinarith
  have hcm_le : c m ≤ 1 / (2 * θ) := by
    have ⟨hlo, hhi⟩ := hdiff (a + m) (by omega) (by omega)
    calc c m ≤ 1 / (2 * (G (a + m + 1) - G (a + m))) :=
          cot_le_inv_two (lt_of_lt_of_le hθ hlo) hhi
      _ ≤ 1 / (2 * θ) := by gcongr
  have hRHS_norm : ‖∑ j ∈ range (m + 1), (z (j + 1) + z j)‖ ≤ 2 * c m := by
    rw [hRHS, norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc ‖(c m : ℂ) * z (m + 1) - (c 0 : ℂ) * z 0 -
            ∑ j ∈ range m, ((c (j + 1) - c j : ℝ) : ℂ) * z (j + 1)‖
        ≤ ‖(c m : ℂ) * z (m + 1)‖ + ‖(c 0 : ℂ) * z 0‖ +
            ‖∑ j ∈ range m, ((c (j + 1) - c j : ℝ) : ℂ) * z (j + 1)‖ := by
          calc _ ≤ ‖(c m : ℂ) * z (m + 1) - (c 0 : ℂ) * z 0‖ +
                ‖∑ j ∈ range m, ((c (j + 1) - c j : ℝ) : ℂ) * z (j + 1)‖ := norm_sub_le _ _
            _ ≤ _ := by gcongr; exact norm_sub_le _ _
      _ ≤ c m + c 0 + ∑ j ∈ range m, (c (j + 1) - c j) := by
          have h1 : ‖(c m : ℂ) * z (m + 1)‖ = c m := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nonneg m le_rfl),
              norm_eChar, mul_one]
          have h2 : ‖(c 0 : ℂ) * z 0‖ = c 0 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nonneg 0 (Nat.zero_le m)),
              norm_eChar, mul_one]
          have h3 : ‖∑ j ∈ range m, ((c (j + 1) - c j : ℝ) : ℂ) * z (j + 1)‖ ≤
              ∑ j ∈ range m, (c (j + 1) - c j) := by
            calc _ ≤ ∑ j ∈ range m, ‖((c (j + 1) - c j : ℝ) : ℂ) * z (j + 1)‖ := norm_sum_le _ _
              _ = ∑ j ∈ range m, (c (j + 1) - c j) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (sub_nonneg.mpr (hc_mono j hj)), norm_eChar, mul_one]
          linarith
      _ = 2 * c m := by
          rw [Finset.sum_range_sub]; ring
  have h2S : 2 * ‖∑ j ∈ range (m + 2), z j‖ ≤ 2 + 2 * c m := by
    have hEq : 2 * ∑ j ∈ range (m + 2), z j =
        (∑ j ∈ range (m + 1), (z (j + 1) + z j)) + z 0 + z (m + 1) := by
      rw [hLHS]; ring
    have hnorm : 2 * ‖∑ j ∈ range (m + 2), z j‖ = ‖2 * ∑ j ∈ range (m + 2), z j‖ := by
      rw [norm_mul]; norm_num
    rw [hnorm, hEq]
    calc ‖(∑ j ∈ range (m + 1), (z (j + 1) + z j)) + z 0 + z (m + 1)‖
        ≤ ‖∑ j ∈ range (m + 1), (z (j + 1) + z j)‖ + ‖z 0‖ + ‖z (m + 1)‖ := by
          calc _ ≤ ‖(∑ j ∈ range (m + 1), (z (j + 1) + z j)) + z 0‖ + ‖z (m + 1)‖ := norm_add_le _ _
            _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * c m + 1 + 1 := by
          rw [norm_eChar, norm_eChar]; linarith
      _ = 2 + 2 * c m := by ring
  linarith

lemma weyl_A_process {M M' R : ℕ} (hMM' : M ≤ M') (hR : 1 ≤ R) (F : ℕ → ℝ) :
    ‖∑ v ∈ Ioc M M', eChar (F v)‖ ^ 2 ≤
      (((M' - M + R : ℕ) : ℝ) / (R : ℝ)) * ((M' - M : ℕ) : ℝ) +
      (2 * ((M' - M + R : ℕ) : ℝ) / (R : ℝ)) *
        ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (F (v + r) - F v)‖ := by
  set S := ∑ v ∈ Ioc M M', eChar (F v)
  set aSeq : ℤ → ℂ := fun k => if (M : ℤ) < k ∧ k ≤ (M' : ℤ) then eChar (F k.toNat) else 0
  set K : Finset ℤ := Ioc ((M : ℤ) - (R : ℤ)) (M' : ℤ)
  have hK_card : (K.card : ℝ) = ((M' - M + R : ℕ) : ℝ) := by
    have hc : K.card = M' - M + R := by
      dsimp [K]
      rw [Int.card_Ioc]
      omega
    exact_mod_cast hc
  have hshift_sum : ∀ r ∈ range R, ∑ k ∈ K, aSeq (k + (r : ℤ)) = S := by
    intro r hr
    rw [mem_range] at hr
    have hfilt : ∑ k ∈ K, aSeq (k + (r : ℤ)) =
        ∑ k ∈ K.filter (fun k => (M : ℤ) < k + (r : ℤ) ∧ k + (r : ℤ) ≤ (M' : ℤ)),
          eChar (F (k + (r : ℤ)).toNat) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    dsimp [S]
    apply Finset.sum_bij (fun k _ => (k + (r : ℤ)).toNat)
    · intro k hk
      simp only [mem_filter, K, mem_Ioc] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [mem_filter, K, mem_Ioc] at hk1 hk2
      omega
    · intro v hv
      rw [mem_Ioc] at hv
      refine ⟨(v : ℤ) - (r : ℤ), ?_, by omega⟩
      simp only [mem_filter, K, mem_Ioc]
      omega
    · intro _ _; rfl
  have hRS : (R : ℂ) * S = ∑ k ∈ K, ∑ r ∈ range R, aSeq (k + (r : ℤ)) := by
    rw [Finset.sum_comm]
    calc (R : ℂ) * S = ∑ _r ∈ range R, S := by simp
      _ = ∑ r ∈ range R, ∑ k ∈ K, aSeq (k + (r : ℤ)) :=
          Finset.sum_congr rfl fun r hr => (hshift_sum r hr).symm
  -- Cauchy-Schwarz: ‖∑ k ∈ K, g k‖^2 ≤ K.card * ∑ k ∈ K, ‖g k‖^2
  have hCS : (R : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ (K.card : ℝ) * ∑ k ∈ K, ‖∑ r ∈ range R, aSeq (k + (r : ℤ))‖ ^ 2 := by
    have hnorm : (R : ℝ) ^ 2 * ‖S‖ ^ 2 = ‖(R : ℂ) * S‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [hnorm, hRS]
    have h1 : ‖∑ k ∈ K, ∑ r ∈ range R, aSeq (k + (r : ℤ))‖ ≤
        ∑ k ∈ K, ‖∑ r ∈ range R, aSeq (k + (r : ℤ))‖ := norm_sum_le _ _
    calc ‖∑ k ∈ K, ∑ r ∈ range R, aSeq (k + (r : ℤ))‖ ^ 2
        ≤ (∑ k ∈ K, ‖∑ r ∈ range R, aSeq (k + (r : ℤ))‖) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (K.card : ℝ) * ∑ k ∈ K, ‖∑ r ∈ range R, aSeq (k + (r : ℤ))‖ ^ 2 := by
          have := sq_sum_le_card_mul_sum_sq (s := K) (f := fun k => ‖∑ r ∈ range R, aSeq (k + (r : ℤ))‖)
          simpa using this
  -- Expand ∑ k ∈ K, ‖∑ r, aSeq(k+r)‖^2 as real part of double sum
  have hexpand : (∑ k ∈ K, ‖∑ r ∈ range R, aSeq (k + (r : ℤ))‖ ^ 2 : ℝ) =
      (∑ r1 ∈ range R, ∑ r2 ∈ range R, ∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))).re := by
    have hsq : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hsq]
    rw [← Complex.re_sum]
    congr 1
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.sum_comm]
  -- Evaluate inner sum for each (r1, r2)
  have hdiag : ∀ r ∈ range R, ∑ k ∈ K, aSeq (k + (r : ℤ)) * star (aSeq (k + (r : ℤ))) = ((M' - M : ℕ) : ℂ) := by
    intro r hr
    rw [mem_range] at hr
    have hterm : ∀ k ∈ K, aSeq (k + (r : ℤ)) * star (aSeq (k + (r : ℤ))) =
        if (M : ℤ) < k + (r : ℤ) ∧ k + (r : ℤ) ≤ (M' : ℤ) then (1 : ℂ) else 0 := by
      intro k _
      dsimp [aSeq]
      split_ifs
      · rw [← Complex.star_def, ← eChar_sub, sub_self]; simp [eChar]
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hEq : K.filter (fun k => (M : ℤ) < k + (r : ℤ) ∧ k + (r : ℤ) ≤ (M' : ℤ)) =
        Ioc ((M : ℤ) - (r : ℤ)) ((M' : ℤ) - (r : ℤ)) := by
      ext k; simp only [mem_filter, K, mem_Ioc]; omega
    rw [hEq, Int.card_Ioc]; omega
  have hoff_gt : ∀ r1 ∈ range R, ∀ r2 ∈ range R, r2 < r1 →
      ∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ))) =
        ∑ v ∈ Ioc M (M' - (r1 - r2)), eChar (F (v + (r1 - r2)) - F v) := by
    intro r1 hr1 r2 hr2 hlt
    rw [mem_range] at hr1 hr2
    have hterm : ∀ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ))) =
        if (M : ℤ) < k + (r2 : ℤ) ∧ k + (r1 : ℤ) ≤ (M' : ℤ) then
          eChar (F (k + (r1 : ℤ)).toNat - F (k + (r2 : ℤ)).toNat) else 0 := by
      intro k _
      dsimp [aSeq]
      by_cases h1 : (M : ℤ) < k + (r1 : ℤ) ∧ k + (r1 : ℤ) ≤ (M' : ℤ) <;>
      by_cases h2 : (M : ℤ) < k + (r2 : ℤ) ∧ k + (r2 : ℤ) ≤ (M' : ℤ)
      · rw [if_pos h1, if_pos h2, if_pos ⟨h2.1, h1.2⟩, ← Complex.star_def, eChar_sub]
      · rw [if_pos h1, if_neg h2, if_neg (fun ⟨a, b⟩ => h2 ⟨a, by omega⟩)]; simp
      · rw [if_neg h1, if_pos h2, if_neg (fun ⟨a, b⟩ => h1 ⟨by omega, b⟩)]; simp
      · rw [if_neg h1, if_neg h2, if_neg (fun ⟨a, b⟩ => h1 ⟨by omega, b⟩)]; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    apply Finset.sum_bij (fun k _ => (k + (r2 : ℤ)).toNat)
    · intro k hk; simp only [mem_filter, K, mem_Ioc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq; simp only [mem_filter, K, mem_Ioc] at hk1 hk2; omega
    · intro v hv; rw [mem_Ioc] at hv
      refine ⟨(v : ℤ) - (r2 : ℤ), ?_, by omega⟩
      simp only [mem_filter, K, mem_Ioc]; omega
    · intro k hk; simp only [mem_filter, K, mem_Ioc] at hk
      congr 2; congr 1; omega
  have hoff_lt : ∀ r1 ∈ range R, ∀ r2 ∈ range R, r1 < r2 →
      ‖∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))‖ =
        ‖∑ v ∈ Ioc M (M' - (r2 - r1)), eChar (F (v + (r2 - r1)) - F v)‖ := by
    intro r1 hr1 r2 hr2 hlt
    have hconj : ∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ))) =
        star (∑ k ∈ K, aSeq (k + (r2 : ℤ)) * star (aSeq (k + (r1 : ℤ)))) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, star_star, mul_comm]
    rw [hconj, norm_star, hoff_gt r2 hr2 r1 hr1 hlt]
  -- Bound the double sum
  have hdouble : (∑ k ∈ K, ‖∑ r ∈ range R, aSeq (k + (r : ℤ))‖ ^ 2 : ℝ) ≤
      (R : ℝ) * ((M' - M : ℕ) : ℝ) +
      2 * (R : ℝ) * ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (F (v + r) - F v)‖ := by
    rw [hexpand]
    calc (∑ r1 ∈ range R, ∑ r2 ∈ range R, ∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))).re
        ≤ ‖∑ r1 ∈ range R, ∑ r2 ∈ range R, ∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ r1 ∈ range R, ∑ r2 ∈ range R, ‖∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ (R : ℝ) * ((M' - M : ℕ) : ℝ) +
          2 * (R : ℝ) * ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (F (v + r) - F v)‖ := by
          -- Bound each row r1: r2 = r1 gives (M' - M), r2 < r1 gives sum over r = r1 - r2 ∈ Icc 1 (R-1),
          -- r2 > r1 gives sum over r = r2 - r1 ∈ Icc 1 (R-1).
          have hrow : ∀ r1 ∈ range R,
              ∑ r2 ∈ range R, ‖∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))‖ ≤
                ((M' - M : ℕ) : ℝ) +
                2 * ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (F (v + r) - F v)‖ := by
            intro r1 hr1
            have hr1_lt : r1 < R := mem_range.mp hr1
            set g : ℕ → ℝ := fun r => ‖∑ v ∈ Ioc M (M' - r), eChar (F (v + r) - F v)‖
            have hg_nn : ∀ r, 0 ≤ g r := fun _ => norm_nonneg _
            have hsplit : range R = {r1} ∪ (range R).filter (· < r1) ∪ (range R).filter (r1 < ·) := by
              ext r2; simp only [mem_union, mem_singleton, mem_filter, mem_range]; omega
            rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
            · have h0 : ‖∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r1 : ℤ)))‖ = ((M' - M : ℕ) : ℝ) := by
                rw [hdiag r1 hr1, Complex.norm_natCast]
              have hlt_le : ∑ r2 ∈ (range R).filter (· < r1),
                  ‖∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))‖ ≤ ∑ r ∈ Icc 1 (R - 1), g r := by
                calc ∑ r2 ∈ (range R).filter (· < r1), ‖∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))‖
                    = ∑ r2 ∈ (range R).filter (· < r1), g (r1 - r2) := by
                      refine Finset.sum_congr rfl fun r2 hr2 => ?_
                      rw [mem_filter] at hr2
                      rw [hoff_gt r1 hr1 r2 hr2.1 hr2.2]
                  _ = ∑ r ∈ ((range R).filter (· < r1)).image (fun r2 => r1 - r2), g r := by
                      rw [Finset.sum_image]
                      intro x hx y hy hxy
                      simp only [mem_coe, mem_filter, mem_range] at hx hy
                      dsimp only at hxy
                      omega
                  _ ≤ ∑ r ∈ Icc 1 (R - 1), g r := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => hg_nn r)
                      intro r hr
                      simp only [mem_image, mem_filter, mem_range] at hr
                      rcases hr with ⟨r2, ⟨hr2R, hr2lt⟩, rfl⟩
                      rw [mem_Icc]; omega
              have hgt_le : ∑ r2 ∈ (range R).filter (r1 < ·),
                  ‖∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))‖ ≤ ∑ r ∈ Icc 1 (R - 1), g r := by
                calc ∑ r2 ∈ (range R).filter (r1 < ·), ‖∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))‖
                    = ∑ r2 ∈ (range R).filter (r1 < ·), g (r2 - r1) := by
                      refine Finset.sum_congr rfl fun r2 hr2 => ?_
                      rw [mem_filter] at hr2
                      exact hoff_lt r1 hr1 r2 hr2.1 hr2.2
                  _ = ∑ r ∈ ((range R).filter (r1 < ·)).image (fun r2 => r2 - r1), g r := by
                      rw [Finset.sum_image]
                      intro x hx y hy hxy
                      simp only [mem_coe, mem_filter, mem_range] at hx hy
                      dsimp only at hxy
                      omega
                  _ ≤ ∑ r ∈ Icc 1 (R - 1), g r := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => hg_nn r)
                      intro r hr
                      simp only [mem_image, mem_filter, mem_range] at hr
                      rcases hr with ⟨r2, ⟨hr2R, hr2gt⟩, rfl⟩
                      rw [mem_Icc]; omega
              linarith
            · rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [mem_singleton, mem_filter] at hx1 hx2; omega
            · rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [mem_union, mem_singleton, mem_filter] at hx1 hx2; omega
          calc ∑ r1 ∈ range R, ∑ r2 ∈ range R, ‖∑ k ∈ K, aSeq (k + (r1 : ℤ)) * star (aSeq (k + (r2 : ℤ)))‖
              ≤ ∑ _r1 ∈ range R, (((M' - M : ℕ) : ℝ) +
                  2 * ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (F (v + r) - F v)‖) :=
                Finset.sum_le_sum hrow
            _ = (R : ℝ) * (((M' - M : ℕ) : ℝ) +
                  2 * ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (F (v + r) - F v)‖) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ = _ := by ring
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hfinal := le_trans hCS (mul_le_mul_of_nonneg_left hdouble (Nat.cast_nonneg _))
  rw [hK_card] at hfinal
  have hdiv : ‖S‖ ^ 2 ≤ (((M' - M + R : ℕ) : ℝ) * ((R : ℝ) * ((M' - M : ℕ) : ℝ) +
      2 * (R : ℝ) * ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (F (v + r) - F v)‖)) / (R : ℝ) ^ 2 :=
    (le_div_iff₀ (show (0 : ℝ) < (R : ℝ) ^ 2 by positivity)).mpr (by rw [mul_comm]; exact hfinal)
  calc ‖S‖ ^ 2 ≤ (((M' - M + R : ℕ) : ℝ) * ((R : ℝ) * ((M' - M : ℕ) : ℝ) +
          2 * (R : ℝ) * ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (F (v + r) - F v)‖)) / (R : ℝ) ^ 2 := hdiv
    _ = _ := by field_simp [hR_pos.ne']

lemma harmonic_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Icc 1 m, (1 / (r : ℝ)) ≤ 1 + Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hlog : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

lemma second_diff_inv_cube {A : ℝ} (hA : 0 < A) {r v : ℕ} (hr : 1 ≤ r) (hv : 1 ≤ v) :
    let F : ℕ → ℝ := fun k => A / (k : ℝ) ^ 3
    let G : ℕ → ℝ := fun k => F (k + r) - F k
    12 * (r : ℝ) * A / ((v + r + 1 : ℕ) : ℝ) ^ 5 ≤ G (v + 1) - G v ∧
      G (v + 1) - G v ≤ 12 * (r : ℝ) * A / (v : ℝ) ^ 5 ∧
      G (v + 2) - G (v + 1) ≤ G (v + 1) - G v := by
  dsimp only
  let φ : ℝ → ℝ := fun x => A / x ^ 3
  let φ' : ℝ → ℝ := fun x => -3 * A / x ^ 4
  let φ'' : ℝ → ℝ := fun x => 12 * A / x ^ 5
  have hφ_deriv : ∀ x : ℝ, 0 < x → HasDerivAt φ (φ' x) x := by
    intro x hx
    have h1 := hasDerivAt_pow 3 x
    have h2 := (hasDerivAt_const x A).div h1 (pow_ne_zero 3 hx.ne')
    have hder : (0 * x ^ 3 - A * ((3 : ℕ) * x ^ (3 - 1))) / (x ^ 3) ^ 2 = -3 * A / x ^ 4 := by
      norm_num; field_simp [hx.ne']
    rw [hder] at h2; exact h2
  have hφ'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt φ' (φ'' x) x := by
    intro x hx
    have h1 := hasDerivAt_pow 4 x
    have h2 := (hasDerivAt_const x (-3 * A)).div h1 (pow_ne_zero 4 hx.ne')
    have hder : (0 * x ^ 4 - -3 * A * ((4 : ℕ) * x ^ (4 - 1))) / (x ^ 4) ^ 2 = 12 * A / x ^ 5 := by
      norm_num; field_simp [hx.ne']; norm_num
    rw [hder] at h2; exact h2
  let g : ℝ → ℝ := fun x => φ (x + (r : ℝ)) - φ x
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (φ' (x + (r : ℝ)) - φ' x) x := by
    intro x hx
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h1 := (hφ_deriv (x + r) (by linarith)).comp x ((hasDerivAt_id x).add_const (r : ℝ))
    rw [mul_one] at h1
    exact h1.fun_sub (hφ_deriv x hx)
  have hφ'_mvt : ∀ a b : ℝ, 0 < a → a < b → ∃ η ∈ Set.Ioo a b, φ' b - φ' a = (b - a) * φ'' η := by
    intro a b ha hab
    have hd := exists_deriv_eq_slope (f := φ') hab
      (fun t ht => (hφ'_deriv t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hφ'_deriv t (lt_trans ha ht.1)).differentiableAt.differentiableWithinAt)
    rcases hd with ⟨η, hη, hηe⟩
    refine ⟨η, hη, ?_⟩
    rw [(hφ'_deriv η (lt_trans ha hη.1)).deriv] at hηe
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp [hba] at hηe
    linarith
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  -- First two bounds: MVT on g over [v, v+1] then MVT on φ' over [ξ, ξ+r]
  have hG_diff_eq : ∀ k : ℕ, (A / ((k + 1 + r : ℕ) : ℝ) ^ 3 - A / ((k + 1 : ℕ) : ℝ) ^ 3) -
      (A / ((k + r : ℕ) : ℝ) ^ 3 - A / (k : ℝ) ^ 3) = g ((k : ℝ) + 1) - g (k : ℝ) := by
    intro k; dsimp [g, φ]; push_cast; ring_nf
  have hMVT1 : ∃ ξ ∈ Set.Ioo (v : ℝ) ((v : ℝ) + 1),
      g ((v : ℝ) + 1) - g (v : ℝ) = φ' (ξ + (r : ℝ)) - φ' ξ := by
    have hd := exists_deriv_eq_slope (f := g) (by linarith : (v : ℝ) < (v : ℝ) + 1)
      (fun t ht => (hg_deriv t (lt_of_lt_of_le hv_pos ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (lt_trans hv_pos ht.1)).differentiableAt.differentiableWithinAt)
    rcases hd with ⟨ξ, hξ, hξe⟩
    refine ⟨ξ, hξ, ?_⟩
    rw [(hg_deriv ξ (lt_trans hv_pos hξ.1)).deriv] at hξe
    field_simp at hξe
    linarith
  rcases hMVT1 with ⟨ξ, hξ, hξe⟩
  rcases hφ'_mvt ξ (ξ + (r : ℝ)) (lt_trans hv_pos hξ.1) (by linarith) with ⟨η, hη, hηe⟩
  have hdiff_val : g ((v : ℝ) + 1) - g (v : ℝ) = 12 * (r : ℝ) * A / η ^ 5 := by
    rw [hξe, hηe]; dsimp [φ'']; ring
  have hη_lo : (v : ℝ) < η := lt_trans hξ.1 hη.1
  have hη_hi : η < ((v + r + 1 : ℕ) : ℝ) := by
    push_cast; linarith [hξ.2, hη.2]
  have hη_pos : 0 < η := lt_trans hv_pos hη_lo
  refine ⟨?_, ?_, ?_⟩
  · rw [hG_diff_eq v, hdiff_val]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hη_pos.le hη_hi.le 5)
  · rw [hG_diff_eq v, hdiff_val]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hv_pos.le hη_lo.le 5)
  · -- Monotonicity: MVT on h(x) = g(x + 1) - g(x) over [v, v + 1]
    let h : ℝ → ℝ := fun x => g (x + 1) - g x
    have hh_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt h ((φ' (x + 1 + (r : ℝ)) - φ' (x + 1)) - (φ' (x + (r : ℝ)) - φ' x)) x := by
      intro x hx
      have h1 := (hg_deriv (x + 1) (by linarith)).comp x ((hasDerivAt_id x).add_const 1)
      rw [mul_one] at h1
      exact h1.fun_sub (hg_deriv x hx)
    have hMVTh := exists_deriv_eq_slope (f := h) (by linarith : (v : ℝ) < (v : ℝ) + 1)
      (fun t ht => (hh_deriv t (lt_of_lt_of_le hv_pos ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hh_deriv t (lt_trans hv_pos ht.1)).differentiableAt.differentiableWithinAt)
    rcases hMVTh with ⟨ζ, hζ, hζe⟩
    rw [(hh_deriv ζ (lt_trans hv_pos hζ.1)).deriv] at hζe
    have hdiff_h : h ((v : ℝ) + 1) - h (v : ℝ) =
        (φ' (ζ + (r : ℝ) + 1) - φ' (ζ + (r : ℝ))) - (φ' (ζ + 1) - φ' ζ) := by
      have h1 : (ζ + 1 + (r : ℝ)) = ζ + (r : ℝ) + 1 := by ring
      rw [h1] at hζe
      have : ((v : ℝ) + 1) - (v : ℝ) = 1 := by ring
      rw [this, div_one] at hζe
      linarith
    have hζ_pos : 0 < ζ := lt_trans hv_pos hζ.1
    rcases hφ'_mvt (ζ + (r : ℝ)) (ζ + (r : ℝ) + 1) (by linarith) (by linarith) with ⟨η2, hη2, hη2e⟩
    rcases hφ'_mvt ζ (ζ + 1) hζ_pos (by linarith) with ⟨η1, hη1, hη1e⟩
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hη1_pos : 0 < η1 := lt_trans hζ_pos hη1.1
    have hη1_lt_η2 : η1 < η2 := by linarith [hη1.2, hη2.1]
    have hφ''_le : φ'' η2 ≤ φ'' η1 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hη1_pos.le hη1_lt_η2.le 5)
    have hle : h ((v : ℝ) + 1) ≤ h (v : ℝ) := by
      have : (ζ + (r : ℝ) + 1) - (ζ + (r : ℝ)) = 1 := by ring
      have : (ζ + 1) - ζ = 1 := by ring
      linarith
    have hG2 : (A / ((v + 2 + r : ℕ) : ℝ) ^ 3 - A / ((v + 2 : ℕ) : ℝ) ^ 3) -
        (A / ((v + 1 + r : ℕ) : ℝ) ^ 3 - A / ((v + 1 : ℕ) : ℝ) ^ 3) = h ((v : ℝ) + 1) := by
      dsimp [h, g, φ]; push_cast; ring_nf
    have hG1 : (A / ((v + 1 + r : ℕ) : ℝ) ^ 3 - A / ((v + 1 : ℕ) : ℝ) ^ 3) -
        (A / ((v + r : ℕ) : ℝ) ^ 3 - A / (v : ℝ) ^ 3) = h (v : ℝ) := by
      dsimp [h, g, φ]; push_cast; ring_nf
    linarith

lemma exp_sum_inv_cube_bound {M M' : ℕ} (hM : 1 ≤ M) (hMM' : M ≤ M') (hM'2M : M' ≤ 2 * M)
    {A : ℝ} (hA : 0 < A) (hlam : A / (M : ℝ) ^ 5 ≤ 1 / 24) :
    let lam := A / (M : ℝ) ^ 5
    ‖∑ v ∈ Ioc M M', eChar (A / (v : ℝ) ^ 3)‖ ≤
      10 * (M : ℝ) * lam ^ ((1 : ℝ) / 2) +
      3 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2) +
      20 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
  dsimp only
  set lam : ℝ := A / (M : ℝ) ^ 5
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlam_pos : 0 < lam := div_pos hA (by positivity)
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
  have h1log : 1 ≤ 1 + Real.log (M : ℝ) := by linarith
  set R : ℕ := min M (Nat.floor (1 / (24 * lam)))
  have hfl_ge1 : 1 ≤ Nat.floor (1 / (24 * lam)) := by
    rw [Nat.one_le_floor_iff]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hR_ge1 : 1 ≤ R := le_min hM hfl_ge1
  have hR_leM : R ≤ M := min_le_left _ _
  have hR_le_lam : (R : ℝ) ≤ 1 / (24 * lam) := by
    have h1 : (R : ℝ) ≤ (Nat.floor (1 / (24 * lam)) : ℝ) := by exact_mod_cast min_le_right M _
    exact le_trans h1 (Nat.floor_le (by positivity))
  have hinvR : 1 / (R : ℝ) ≤ 1 / (M : ℝ) + 48 * lam := by
    rcases min_cases M (Nat.floor (1 / (24 * lam))) with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · dsimp [R]; rw [hEq]; linarith [show 0 ≤ 48 * lam by positivity]
    · dsimp [R]; rw [hEq]
      have hfl_pos : (0 : ℝ) < Nat.floor (1 / (24 * lam)) := Nat.cast_pos.mpr hfl_ge1
      have hlt := Nat.lt_floor_add_one (1 / (24 * lam))
      have h2fl : 1 / (24 * lam) ≤ 2 * (Nat.floor (1 / (24 * lam)) : ℝ) := by
        have h1 : (1 : ℝ) ≤ Nat.floor (1 / (24 * lam)) := by exact_mod_cast hfl_ge1
        linarith
      have hinv : 1 / (Nat.floor (1 / (24 * lam)) : ℝ) ≤ 48 * lam := by
        rw [div_le_iff₀ hfl_pos]
        have : 1 ≤ 48 * lam * (Nat.floor (1 / (24 * lam)) : ℝ) := by
          have := (div_le_iff₀ (show (0 : ℝ) < 24 * lam by positivity)).mp h2fl
          linarith
        exact this
      linarith [show 0 ≤ 1 / (M : ℝ) by positivity]
  have hweyl := weyl_A_process hMM' hR_ge1 (fun v => A / (v : ℝ) ^ 3)
  -- Bound each shifted sum for r ∈ Icc 1 (R - 1) using Kusmin-Landau
  have hshift_bd : ∀ r ∈ Icc 1 (R - 1),
      ‖∑ v ∈ Ioc M (M' - r), eChar (A / ((v + r : ℕ) : ℝ) ^ 3 - A / (v : ℝ) ^ 3)‖ ≤
        1 + 4 / (3 * (r : ℝ) * lam) := by
    intro r hr
    rw [mem_Icc] at hr
    have hIoc_eq : Ioc M (M' - r) = Icc (M + 1) (M' - r) := by
      ext x; simp only [mem_Ioc, mem_Icc]; omega
    rw [hIoc_eq]
    have hθ_pos : 0 < (3 / 8 : ℝ) * (r : ℝ) * lam := by
      have : (0 : ℝ) < r := Nat.cast_pos.mpr hr.1
      positivity
    have hkl := kusmin_landau (a := M + 1) (b := M' - r)
      (G := fun v => A / ((v + r : ℕ) : ℝ) ^ 3 - A / (v : ℝ) ^ 3)
      (θ := (3 / 8 : ℝ) * (r : ℝ) * lam) hθ_pos
      (fun k hk1 hk2 => by
        have hsd := second_diff_inv_cube hA hr.1 (show 1 ≤ k by omega)
        have hkr1_le : ((k + r + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
          have : k + r + 1 ≤ 2 * M := by omega
          exact_mod_cast this
        have hM_le_k : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show M ≤ k by omega)
        constructor
        · calc (3 / 8 : ℝ) * (r : ℝ) * lam
              = 12 * (r : ℝ) * A / (2 * (M : ℝ)) ^ 5 := by dsimp [lam]; field_simp; ring
            _ ≤ 12 * (r : ℝ) * A / ((k + r + 1 : ℕ) : ℝ) ^ 5 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ (by positivity) hkr1_le 5)
            _ ≤ _ := hsd.1
        · calc _ ≤ 12 * (r : ℝ) * A / (k : ℝ) ^ 5 := hsd.2.1
            _ ≤ 12 * (r : ℝ) * A / (M : ℝ) ^ 5 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ hM_pos.le hM_le_k 5)
            _ = 12 * (r : ℝ) * lam := by dsimp [lam]; ring
            _ ≤ 12 * (R : ℝ) * lam := by
                have : (r : ℝ) ≤ R := by exact_mod_cast (show r ≤ R by omega)
                nlinarith
            _ ≤ 1 / 2 := by
                have := (le_div_iff₀ (show (0 : ℝ) < 24 * lam by positivity)).mp hR_le_lam
                linarith)
      (fun k hk1 _ => (second_diff_inv_cube hA hr.1 (show 1 ≤ k by omega)).2.2)
    calc _ ≤ 1 + 1 / (2 * ((3 / 8 : ℝ) * (r : ℝ) * lam)) := hkl
      _ = 1 + 4 / (3 * (r : ℝ) * lam) := by field_simp; ring
  -- Sum over r ∈ Icc 1 (R - 1)
  have hsum_r : ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (A / ((v + r : ℕ) : ℝ) ^ 3 - A / (v : ℝ) ^ 3)‖ ≤
      (R : ℝ) + (4 / (3 * lam)) * (1 + Real.log (M : ℝ)) := by
    calc ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (A / ((v + r : ℕ) : ℝ) ^ 3 - A / (v : ℝ) ^ 3)‖
        ≤ ∑ r ∈ Icc 1 (R - 1), (1 + 4 / (3 * (r : ℝ) * lam)) := Finset.sum_le_sum hshift_bd
      _ = ((Icc 1 (R - 1)).card : ℝ) + (4 / (3 * lam)) * ∑ r ∈ Icc 1 (R - 1), (1 / (r : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ (R : ℝ) + (4 / (3 * lam)) * (1 + Real.log (M : ℝ)) := by
          have hcard : ((Icc 1 (R - 1)).card : ℝ) ≤ (R : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (show R - 1 + 1 - 1 ≤ R by omega)
          have hharm : ∑ r ∈ Icc 1 (R - 1), (1 / (r : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
            by_cases hR1 : R = 1
            · rw [hR1]; simp; linarith
            · have hR2 : 1 ≤ R - 1 := by omega
              calc ∑ r ∈ Icc 1 (R - 1), (1 / (r : ℝ))
                  ≤ 1 + Real.log ((R - 1 : ℕ) : ℝ) := harmonic_le_one_add_log hR2
                _ ≤ 1 + Real.log (M : ℝ) := by
                    have hlog := Real.log_le_log (Nat.cast_pos.mpr hR2)
                      (show ((R - 1 : ℕ) : ℝ) ≤ (M : ℝ) by exact_mod_cast (show R - 1 ≤ M by omega))
                    linarith
          have h43 : 0 ≤ 4 / (3 * lam) := by positivity
          nlinarith
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR_ge1
  have hL_le : ((M' - M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show M' - M ≤ M by omega)
  have hLR_le : ((M' - M + R : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
    exact_mod_cast (show M' - M + R ≤ 2 * M by omega)
  have hS2 : ‖∑ v ∈ Ioc M M', eChar (A / (v : ℝ) ^ 3)‖ ^ 2 ≤
      96 * (M : ℝ) ^ 2 * lam +
      (16 / 3) * (1 + Real.log (M : ℝ)) / lam +
      (6 + 256 * (1 + Real.log (M : ℝ))) * (M : ℝ) := by
    have h1 : (((M' - M + R : ℕ) : ℝ) / (R : ℝ)) * ((M' - M : ℕ) : ℝ) ≤
        2 * (M : ℝ) ^ 2 * (1 / (R : ℝ)) := by
      have : (((M' - M + R : ℕ) : ℝ) / (R : ℝ)) * ((M' - M : ℕ) : ℝ) =
          ((M' - M + R : ℕ) : ℝ) * ((M' - M : ℕ) : ℝ) * (1 / (R : ℝ)) := by ring
      rw [this]
      have hmul : ((M' - M + R : ℕ) : ℝ) * ((M' - M : ℕ) : ℝ) ≤ 2 * (M : ℝ) * (M : ℝ) :=
        mul_le_mul hLR_le hL_le (Nat.cast_nonneg _) (by positivity)
      nlinarith [show 0 ≤ 1 / (R : ℝ) by positivity]
    have h2 : (2 * ((M' - M + R : ℕ) : ℝ) / (R : ℝ)) *
        ∑ r ∈ Icc 1 (R - 1), ‖∑ v ∈ Ioc M (M' - r), eChar (A / ((v + r : ℕ) : ℝ) ^ 3 - A / (v : ℝ) ^ 3)‖ ≤
        4 * (M : ℝ) * (1 / (R : ℝ)) * ((R : ℝ) + (4 / (3 * lam)) * (1 + Real.log (M : ℝ))) := by
      have hcoef : 2 * ((M' - M + R : ℕ) : ℝ) / (R : ℝ) ≤ 4 * (M : ℝ) * (1 / (R : ℝ)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hR_pos.le
      exact mul_le_mul hcoef hsum_r (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    have hstep1 : ‖∑ v ∈ Ioc M M', eChar (A / (v : ℝ) ^ 3)‖ ^ 2 ≤
        2 * (M : ℝ) ^ 2 * (1 / (M : ℝ) + 48 * lam) +
        4 * (M : ℝ) +
        (16 / 3) * (M : ℝ) * (1 + Real.log (M : ℝ)) * (1 / (M : ℝ) + 48 * lam) / lam := by
      have hsimp : 4 * (M : ℝ) * (1 / (R : ℝ)) * ((R : ℝ) + (4 / (3 * lam)) * (1 + Real.log (M : ℝ))) =
          4 * (M : ℝ) + (16 / 3) * (M : ℝ) * (1 + Real.log (M : ℝ)) * (1 / (R : ℝ)) / lam := by
        field_simp [hR_pos.ne', hlam_pos.ne']; ring
      rw [hsimp] at h2
      have hinv1 : 2 * (M : ℝ) ^ 2 * (1 / (R : ℝ)) ≤ 2 * (M : ℝ) ^ 2 * (1 / (M : ℝ) + 48 * lam) :=
        mul_le_mul_of_nonneg_left hinvR (by positivity)
      have hinv2 : (16 / 3) * (M : ℝ) * (1 + Real.log (M : ℝ)) * (1 / (R : ℝ)) / lam ≤
          (16 / 3) * (M : ℝ) * (1 + Real.log (M : ℝ)) * (1 / (M : ℝ) + 48 * lam) / lam := by
        gcongr
      linarith
    have hident : 2 * (M : ℝ) ^ 2 * (1 / (M : ℝ) + 48 * lam) +
        4 * (M : ℝ) +
        (16 / 3) * (M : ℝ) * (1 + Real.log (M : ℝ)) * (1 / (M : ℝ) + 48 * lam) / lam =
        96 * (M : ℝ) ^ 2 * lam +
        (16 / 3) * (1 + Real.log (M : ℝ)) / lam +
        (6 + 256 * (1 + Real.log (M : ℝ))) * (M : ℝ) := by
      field_simp [hM_pos.ne', hlam_pos.ne']; ring
    linarith
  -- Deduce bound on ‖S‖ from ‖S‖^2 ≤ (a + b + c)^2
  set a := 10 * (M : ℝ) * lam ^ ((1 : ℝ) / 2)
  set b := 3 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)
  set c := 20 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hsq_half : ∀ x : ℝ, 0 ≤ x → (x ^ ((1 : ℝ) / 2)) ^ 2 = x := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hsq_nhalf : ∀ x : ℝ, 0 < x → (x ^ (-(1 : ℝ) / 2)) ^ 2 = x⁻¹ := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have : (-(1 : ℝ) / 2) * (2 : ℕ) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
  have ha2 : a ^ 2 = 100 * (M : ℝ) ^ 2 * lam := by
    dsimp [a]; rw [mul_pow, mul_pow, hsq_half lam hlam_pos.le]; ring
  have hb2 : b ^ 2 = 9 * (1 + Real.log (M : ℝ)) / lam := by
    dsimp [b]; rw [mul_pow, mul_pow, hsq_half _ (by linarith), hsq_nhalf lam hlam_pos]; ring
  have hc2 : c ^ 2 = 400 * (1 + Real.log (M : ℝ)) * (M : ℝ) := by
    dsimp [c]; rw [mul_pow, mul_pow, hsq_half _ (by linarith), hsq_half _ hM_pos.le]; ring
  have hsq_le : ‖∑ v ∈ Ioc M M', eChar (A / (v : ℝ) ^ 3)‖ ^ 2 ≤ (a + b + c) ^ 2 := by
    have h1 : 96 * (M : ℝ) ^ 2 * lam ≤ a ^ 2 := by
      rw [ha2]; have : 0 ≤ (M : ℝ) ^ 2 * lam := by positivity
      linarith
    have h2 : (16 / 3) * (1 + Real.log (M : ℝ)) / lam ≤ b ^ 2 := by
      rw [hb2]; have : 0 ≤ (1 + Real.log (M : ℝ)) / lam := by positivity
      linarith [show (16 / 3) * (1 + Real.log (M : ℝ)) / lam = (16 / 3) * ((1 + Real.log (M : ℝ)) / lam) by ring,
        show 9 * (1 + Real.log (M : ℝ)) / lam = 9 * ((1 + Real.log (M : ℝ)) / lam) by ring]
    have h3 : (6 + 256 * (1 + Real.log (M : ℝ))) * (M : ℝ) ≤ c ^ 2 := by
      rw [hc2]; nlinarith only [h1log, hM_pos]
    have habc : a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by nlinarith only [ha0, hb0, hc0]
    linarith only [hS2, h1, h2, h3, habc]
  have hnorm_nn := norm_nonneg (∑ v ∈ Ioc M M', eChar (A / (v : ℝ) ^ 3))
  nlinarith only [hsq_le, hnorm_nn, ha0, hb0, hc0]

/-! ### Section 5: Dyadic Sum Bound -/

lemma sum_rpow_neg_half_le (K : ℕ) :
    ∑ h ∈ Icc 1 K, (h : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (K : ℝ) ^ ((1 : ℝ) / 2) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    set a : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
    set b : ℝ := (k : ℝ) ^ ((1 : ℝ) / 2)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) _
    have hb_nn : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have ha2 : a ^ 2 = ((k + 1 : ℕ) : ℝ) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hb2 : b ^ 2 = (k : ℝ) := by
      dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hdiff : a ^ 2 - b ^ 2 = 1 := by rw [ha2, hb2]; push_cast; ring
    have hba : b ≤ a := by nlinarith
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * a - 2 * b := by
      have hinv : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = a⁻¹ := by
        dsimp [a]; rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
      rw [hinv]
      have hmul : (2 * a - 2 * b) * a ≥ 1 := by nlinarith
      have := (inv_le_iff_one_le_mul₀' ha_pos).mpr (by linarith : 1 ≤ a * (2 * a - 2 * b))
      exact this
    linarith

lemma sum_rpow_neg_three_halves_le (K : ℕ) :
    ∑ h ∈ Icc 1 K, (h : ℝ) ^ (-(3 : ℝ) / 2) ≤ 3 := by
  by_cases hK0 : K = 0
  · subst hK0; simp
  have hK1 : 1 ≤ K := by omega
  have haux : ∀ m : ℕ, 1 ≤ m → ∑ h ∈ Icc 1 m, (h : ℝ) ^ (-(3 : ℝ) / 2) ≤ 3 - 2 * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      set a : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
      set b : ℝ := (k : ℝ) ^ ((1 : ℝ) / 2)
      have ha_pos : 0 < a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) _
      have hb_pos : 0 < b := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _
      have ha2 : a ^ 2 = ((k + 1 : ℕ) : ℝ) := by
        dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hb2 : b ^ 2 = (k : ℝ) := by
        dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hdiff : a ^ 2 - b ^ 2 = 1 := by rw [ha2, hb2]; push_cast; ring
      have hba : b ≤ a := by nlinarith
      have hinv_a : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = a⁻¹ := by
        dsimp [a]; rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
      have hinv_b : (k : ℝ) ^ (-(1 : ℝ) / 2) = b⁻¹ := by
        dsimp [b]; rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
      have hinv_a3 : ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) = (a ^ 3)⁻¹ := by
        dsimp [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_neg (Nat.cast_nonneg _)]
        congr 1; norm_num
      rw [hinv_a, hinv_a3]
      rw [hinv_b] at ih
      have hstep : (a ^ 3)⁻¹ ≤ 2 * b⁻¹ - 2 * a⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
        have h1 : 2 * (1 / b) - 2 * (1 / a) = 2 * (a - b) / (a * b) := by field_simp [ha_pos.ne', hb_pos.ne']
        rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : a * b ≤ a ^ 2 := by nlinarith
        have h3 : 2 * (a - b) * a ^ 3 ≥ 2 * (a - b) * (a + b) * (a ^ 2 / 2) := by nlinarith
        nlinarith
      linarith
  have h1 := haux K hK1
  have hnn : 0 ≤ (K : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg K) _
  linarith

lemma dyadic_psi_bound {n M M' : ℕ} (hn : 2 ≤ n)
    (hM_lo : (n : ℝ) ^ ((4 : ℝ) / 19) ≤ (M : ℝ))
    (hM_hi : (M : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 19))
    (hMM' : M ≤ M') (hM'2M : M' ≤ 2 * M)
    (hn_large : 4 * (n : ℝ) ^ (-(1 : ℝ) / 19) ≤ 1 / 24) :
    |∑ v ∈ Ioc M M', psi ((n : ℝ) / (v : ℝ) ^ 3)| ≤
      110 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn419_pos : 0 < (n : ℝ) ^ ((4 : ℝ) / 19) := Real.rpow_pos_of_pos hn_pos _
  have hn419_ge1 : 1 ≤ (n : ℝ) ^ ((4 : ℝ) / 19) := Real.one_le_rpow hn1 (by norm_num)
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := le_trans hn419_ge1 hM_lo
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
  set H : ℕ := Nat.ceil ((M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19))
  have hratio_ge1 : 1 ≤ (M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19) := (one_le_div hn419_pos).mpr hM_lo
  have hH_ge1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH_ge1
  have hH_lo : (M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19) ≤ (H : ℝ) := Nat.le_ceil _
  have hH_hi : (H : ℝ) ≤ 2 * (M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19) := by
    have hlt : (H : ℝ) < (M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : 2 * (M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19) = 2 * ((M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19)) := by ring
    linarith
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have h1logn : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hM_le_n : (M : ℝ) ≤ (n : ℝ) :=
    le_trans hM_hi (by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (5 : ℝ) / 19 ≤ 1))
  have hlogM_le : 1 + Real.log (M : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    gcongr
  have hlogH2 : 1 + Real.log ((H ^ 2 : ℕ) : ℝ) ≤ 3 * (1 + Real.log (n : ℝ)) := by
    have hH_le_2n : (H : ℝ) ≤ 2 * (n : ℝ) := by
      have : (M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19) ≤ (n : ℝ) := by
        rw [div_le_iff₀ hn419_pos]; nlinarith
      have h2 : 2 * (M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19) = 2 * ((M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19)) := by ring
      linarith
    have hH2_le : ((H ^ 2 : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ 2 := by
      push_cast; exact pow_le_pow_left₀ hH_pos.le hH_le_2n 2
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc 1 + Real.log ((H ^ 2 : ℕ) : ℝ)
        ≤ 1 + Real.log ((2 * (n : ℝ)) ^ 2) := by
          have := Real.log_le_log (Nat.cast_pos.mpr (by positivity : 0 < H ^ 2)) hH2_le
          linarith
      _ = 1 + 2 * (Real.log 2 + Real.log (n : ℝ)) := by
          rw [Real.log_pow, Real.log_mul (by norm_num) hn_pos.ne']; push_cast; ring
      _ ≤ 3 * (1 + Real.log (n : ℝ)) := by linarith
  have hET := sum_psi_le_exp_sums (Ioc M M') (fun v => (n : ℝ) / (v : ℝ) ^ 3) hH_ge1
  -- First term: (Ioc M M').card / H ≤ n^(4/19)
  have hterm0 : ((Ioc M M').card : ℝ) / (H : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 19) := by
    rw [Nat.card_Ioc]
    have hcard : ((M' - M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show M' - M ≤ M by omega)
    rw [div_le_iff₀ hH_pos]
    have h1 := (div_le_iff₀ hn419_pos).mp hH_lo
    linarith
  -- Bound each exponential sum term h ∈ Icc 1 (H^2)
  have hpi_inv : ∀ h : ℕ, 1 ≤ h → 1 / (Real.pi * (h : ℝ)) ≤ 1 / (h : ℝ) := by
    intro h hh
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
    rw [div_le_div_iff₀ (by positivity) hh_pos]
    nlinarith [Real.pi_gt_three]
  have hsum_h : ∑ h ∈ Icc 1 (H ^ 2),
      (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ Ioc M M', eChar ((h : ℝ) * ((n : ℝ) / (v : ℝ) ^ 3))‖ ≤
      109 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
    have hterm_h : ∀ h ∈ Icc 1 (H ^ 2),
        (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ Ioc M M', eChar ((h : ℝ) * ((n : ℝ) / (v : ℝ) ^ 3))‖ ≤
          10 * (n : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(3 : ℝ) / 2) * (h : ℝ) ^ (-(1 : ℝ) / 2) +
          3 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2) * (h : ℝ) ^ (-(3 : ℝ) / 2) +
          20 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * (1 / (h : ℝ)) := by
      intro h hh
      rw [mem_Icc] at hh
      have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
      set A : ℝ := (h : ℝ) * (n : ℝ)
      have hA_pos : 0 < A := mul_pos hh_pos hn_pos
      have hlam_le : A / (M : ℝ) ^ 5 ≤ 1 / 24 := by
        have hh_le : (h : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hh.2
        have hH2_le : (H : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 / (n : ℝ) ^ ((8 : ℝ) / 19) := by
          calc (H : ℝ) ^ 2 ≤ (2 * (M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19)) ^ 2 :=
                pow_le_pow_left₀ hH_pos.le hH_hi 2
            _ = 4 * (M : ℝ) ^ 2 / ((n : ℝ) ^ ((4 : ℝ) / 19)) ^ 2 := by ring
            _ = 4 * (M : ℝ) ^ 2 / (n : ℝ) ^ ((8 : ℝ) / 19) := by
                congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hM3_lo : (n : ℝ) ^ ((12 : ℝ) / 19) ≤ (M : ℝ) ^ 3 := by
          calc (n : ℝ) ^ ((12 : ℝ) / 19) = ((n : ℝ) ^ ((4 : ℝ) / 19)) ^ 3 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            _ ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ hn419_pos.le hM_lo 3
        calc A / (M : ℝ) ^ 5
            ≤ (4 * (M : ℝ) ^ 2 / (n : ℝ) ^ ((8 : ℝ) / 19)) * (n : ℝ) / (M : ℝ) ^ 5 := by
              dsimp [A]; gcongr; exact le_trans hh_le hH2_le
          _ = 4 * (n : ℝ) ^ ((11 : ℝ) / 19) / (M : ℝ) ^ 3 := by
              have h11 : (n : ℝ) / (n : ℝ) ^ ((8 : ℝ) / 19) = (n : ℝ) ^ ((11 : ℝ) / 19) := by
                have h := Real.rpow_sub hn_pos 1 ((8 : ℝ) / 19)
                rw [Real.rpow_one] at h; rw [← h]; congr 1; norm_num
              have : (4 * (M : ℝ) ^ 2 / (n : ℝ) ^ ((8 : ℝ) / 19)) * (n : ℝ) / (M : ℝ) ^ 5 =
                  4 * ((n : ℝ) / (n : ℝ) ^ ((8 : ℝ) / 19)) / (M : ℝ) ^ 3 := by
                field_simp [hM_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']
              rw [this, h11]
          _ ≤ 4 * (n : ℝ) ^ ((11 : ℝ) / 19) / (n : ℝ) ^ ((12 : ℝ) / 19) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hM3_lo
          _ = 4 * (n : ℝ) ^ (-(1 : ℝ) / 19) := by
              rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; norm_num
          _ ≤ 1 / 24 := hn_large
      have hexp := exp_sum_inv_cube_bound hM_ge1 hMM' hM'2M hA_pos hlam_le
      have harg_eq : ∑ v ∈ Ioc M M', eChar ((h : ℝ) * ((n : ℝ) / (v : ℝ) ^ 3)) =
          ∑ v ∈ Ioc M M', eChar (A / (v : ℝ) ^ 3) := by
        refine Finset.sum_congr rfl fun v _ => by congr 1; dsimp [A]; ring
      rw [harg_eq]
      -- Simplify (1/h) * each of the 3 terms in hexp
      have hlam_half : (A / (M : ℝ) ^ 5) ^ ((1 : ℝ) / 2) =
          (h : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(5 : ℝ) / 2) := by
        dsimp [A]
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hh_pos.le hn_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hM_pos.le]
        congr 2; norm_num
      have hlam_nhalf : (A / (M : ℝ) ^ 5) ^ (-(1 : ℝ) / 2) =
          (h : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2) := by
        dsimp [A]
        rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
          Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hh_pos.le hn_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, inv_div, div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg hh_pos.le, ← Real.rpow_neg hn_pos.le]
        have : ((5 : ℕ) : ℝ) * (1 / 2) = 5 / 2 := by norm_num
        rw [this]; ring
      have h1_simp : (1 / (h : ℝ)) * (10 * (M : ℝ) * (A / (M : ℝ) ^ 5) ^ ((1 : ℝ) / 2)) =
          10 * (n : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(3 : ℝ) / 2) * (h : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [hlam_half]
        have hh1 : (1 / (h : ℝ)) * (h : ℝ) ^ ((1 : ℝ) / 2) = (h : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hh_pos]; congr 1; norm_num
        have hM1' : (M : ℝ) * (M : ℝ) ^ (-(5 : ℝ) / 2) = (M : ℝ) ^ (-(3 : ℝ) / 2) := by
          have h := Real.rpow_add hM_pos 1 (-(5 : ℝ) / 2)
          rw [Real.rpow_one] at h; rw [← h]; congr 1; norm_num
        calc (1 / (h : ℝ)) * (10 * (M : ℝ) * ((h : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(5 : ℝ) / 2)))
            = 10 * (n : ℝ) ^ ((1 : ℝ) / 2) * ((M : ℝ) * (M : ℝ) ^ (-(5 : ℝ) / 2)) * ((1 / (h : ℝ)) * (h : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = _ := by rw [hM1', hh1]
      have h2_simp : (1 / (h : ℝ)) * (3 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (A / (M : ℝ) ^ 5) ^ (-(1 : ℝ) / 2)) ≤
          3 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2) * (h : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [hlam_nhalf]
        have hh2 : (1 / (h : ℝ)) * (h : ℝ) ^ (-(1 : ℝ) / 2) = (h : ℝ) ^ (-(3 : ℝ) / 2) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hh_pos]; congr 1; norm_num
        have hEq : (1 / (h : ℝ)) * (3 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) *
            ((h : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2))) =
            3 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2) * (h : ℝ) ^ (-(3 : ℝ) / 2) := by
          calc _ = 3 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2) *
                ((1 / (h : ℝ)) * (h : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
            _ = _ := by rw [hh2]
        rw [hEq]
        gcongr
      have h3_simp : (1 / (h : ℝ)) * (20 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) ≤
          20 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * (1 / (h : ℝ)) := by
        have : (1 / (h : ℝ)) * (20 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) =
            20 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * (1 / (h : ℝ)) := by ring
        rw [this]; gcongr
      calc (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ Ioc M M', eChar (A / (v : ℝ) ^ 3)‖
          ≤ (1 / (h : ℝ)) * (10 * (M : ℝ) * (A / (M : ℝ) ^ 5) ^ ((1 : ℝ) / 2) +
              3 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (A / (M : ℝ) ^ 5) ^ (-(1 : ℝ) / 2) +
              20 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul (hpi_inv h hh.1) hexp (norm_nonneg _) (by positivity)
        _ = (1 / (h : ℝ)) * (10 * (M : ℝ) * (A / (M : ℝ) ^ 5) ^ ((1 : ℝ) / 2)) +
            (1 / (h : ℝ)) * (3 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (A / (M : ℝ) ^ 5) ^ (-(1 : ℝ) / 2)) +
            (1 / (h : ℝ)) * (20 * (1 + Real.log (M : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ _ := by linarith
    calc ∑ h ∈ Icc 1 (H ^ 2), (1 / (Real.pi * (h : ℝ))) * ‖∑ v ∈ Ioc M M', eChar ((h : ℝ) * ((n : ℝ) / (v : ℝ) ^ 3))‖
        ≤ ∑ h ∈ Icc 1 (H ^ 2), (10 * (n : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(3 : ℝ) / 2) * (h : ℝ) ^ (-(1 : ℝ) / 2) +
            3 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2) * (h : ℝ) ^ (-(3 : ℝ) / 2) +
            20 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * (1 / (h : ℝ))) :=
          Finset.sum_le_sum hterm_h
      _ = 10 * (n : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(3 : ℝ) / 2) * (∑ h ∈ Icc 1 (H ^ 2), (h : ℝ) ^ (-(1 : ℝ) / 2)) +
          3 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2) * (∑ h ∈ Icc 1 (H ^ 2), (h : ℝ) ^ (-(3 : ℝ) / 2)) +
          20 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * (∑ h ∈ Icc 1 (H ^ 2), (1 / (h : ℝ))) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 40 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) +
          9 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) +
          60 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
          have hlog32_ge1 : 1 ≤ (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := Real.one_le_rpow h1logn (by norm_num)
          have hlog_half_le : (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le h1logn (by norm_num)
          have hS1 : 10 * (n : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(3 : ℝ) / 2) * (∑ h ∈ Icc 1 (H ^ 2), (h : ℝ) ^ (-(1 : ℝ) / 2)) ≤
              40 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
            have hsum1 := sum_rpow_neg_half_le (H ^ 2)
            have hH2_half : ((H ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = (H : ℝ) := by
              push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
            rw [hH2_half] at hsum1
            have hM_half_le : (M : ℝ) ^ (-(1 : ℝ) / 2) ≤ (n : ℝ) ^ (-(2 : ℝ) / 19) := by
              calc (M : ℝ) ^ (-(1 : ℝ) / 2) ≤ ((n : ℝ) ^ ((4 : ℝ) / 19)) ^ (-(1 : ℝ) / 2) :=
                    Real.rpow_le_rpow_of_nonpos hn419_pos hM_lo (by norm_num)
                _ = (n : ℝ) ^ (-(2 : ℝ) / 19) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
            calc 10 * (n : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(3 : ℝ) / 2) * (∑ h ∈ Icc 1 (H ^ 2), (h : ℝ) ^ (-(1 : ℝ) / 2))
                ≤ 10 * (n : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ (-(3 : ℝ) / 2) * (2 * (2 * (M : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 19))) := by
                  gcongr; exact le_trans hsum1 (by linarith)
              _ = 40 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ ((4 : ℝ) / 19)) * ((M : ℝ) ^ (-(3 : ℝ) / 2) * (M : ℝ)) := by ring
              _ = 40 * (n : ℝ) ^ ((11 : ℝ) / 38) * (M : ℝ) ^ (-(1 : ℝ) / 2) := by
                  rw [← Real.rpow_sub hn_pos]
                  have hM' : (M : ℝ) ^ (-(3 : ℝ) / 2) * (M : ℝ) = (M : ℝ) ^ (-(1 : ℝ) / 2) := by
                    have h := Real.rpow_add hM_pos (-(3 : ℝ) / 2) 1
                    rw [Real.rpow_one] at h; rw [← h]; congr 1; norm_num
                  rw [hM']; congr 2; norm_num
              _ ≤ 40 * (n : ℝ) ^ ((11 : ℝ) / 38) * (n : ℝ) ^ (-(2 : ℝ) / 19) := by gcongr
              _ = 40 * (n : ℝ) ^ ((7 : ℝ) / 38) := by
                  rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; norm_num
              _ ≤ 40 * (n : ℝ) ^ ((4 : ℝ) / 19) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
              _ ≤ 40 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
                  nlinarith [show 0 ≤ 40 * (n : ℝ) ^ ((4 : ℝ) / 19) by positivity]
          have hS2 : 3 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2) *
                (∑ h ∈ Icc 1 (H ^ 2), (h : ℝ) ^ (-(3 : ℝ) / 2)) ≤
              9 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
            have hsum2 := sum_rpow_neg_three_halves_le (H ^ 2)
            have hM52 : (M : ℝ) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ ((25 : ℝ) / 38) := by
              calc (M : ℝ) ^ ((5 : ℝ) / 2) ≤ ((n : ℝ) ^ ((5 : ℝ) / 19)) ^ ((5 : ℝ) / 2) :=
                    Real.rpow_le_rpow hM_pos.le hM_hi (by norm_num)
                _ = (n : ℝ) ^ ((25 : ℝ) / 38) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
            calc 3 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (M : ℝ) ^ ((5 : ℝ) / 2) *
                  (∑ h ∈ Icc 1 (H ^ 2), (h : ℝ) ^ (-(3 : ℝ) / 2))
                ≤ 3 * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((25 : ℝ) / 38) * 3 := by
                  gcongr
              _ = 9 * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((25 : ℝ) / 38)) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by ring
              _ = 9 * (n : ℝ) ^ ((3 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
                  rw [← Real.rpow_add hn_pos]; congr 3; norm_num
              _ ≤ 9 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
                    (by positivity)
          have hS3 : 20 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                (∑ h ∈ Icc 1 (H ^ 2), (1 / (h : ℝ))) ≤
              60 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
            have hsum3 : ∑ h ∈ Icc 1 (H ^ 2), (1 / (h : ℝ)) ≤ 3 * (1 + Real.log (n : ℝ)) :=
              le_trans (harmonic_le_one_add_log (show 1 ≤ H ^ 2 by nlinarith)) hlogH2
            have hM12 : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((5 : ℝ) / 38) := by
              calc (M : ℝ) ^ ((1 : ℝ) / 2) ≤ ((n : ℝ) ^ ((5 : ℝ) / 19)) ^ ((1 : ℝ) / 2) :=
                    Real.rpow_le_rpow hM_pos.le hM_hi (by norm_num)
                _ = (n : ℝ) ^ ((5 : ℝ) / 38) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
            have hlog_prod : (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (1 + Real.log (n : ℝ)) =
                (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
              have h := Real.rpow_add (show 0 < 1 + Real.log (n : ℝ) by linarith) ((1 : ℝ) / 2) 1
              rw [Real.rpow_one] at h; rw [← h]; congr 1; norm_num
            calc 20 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) * (∑ h ∈ Icc 1 (H ^ 2), (1 / (h : ℝ)))
                ≤ 20 * (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 38) * (3 * (1 + Real.log (n : ℝ))) := by
                  gcongr
              _ = 60 * (n : ℝ) ^ ((5 : ℝ) / 38) * ((1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (1 + Real.log (n : ℝ))) := by ring
              _ = 60 * (n : ℝ) ^ ((5 : ℝ) / 38) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by rw [hlog_prod]
              _ ≤ 60 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
                    (by positivity)
          linarith
      _ = 109 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by ring
  have hlog32_ge1 : 1 ≤ (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := Real.one_le_rpow h1logn (by norm_num)
  have h0' : (n : ℝ) ^ ((4 : ℝ) / 19) ≤ (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
    nlinarith
  linarith

lemma sum_Ioc_dyadic_split (f : ℕ → ℝ) (V0 V : ℕ) (J : ℕ) (hV0 : V0 ≤ V) (hJ : V ≤ V0 * 2 ^ J) :
    ∑ v ∈ Ioc V0 V, f v =
      ∑ j ∈ range J, ∑ v ∈ Ioc (min (V0 * 2 ^ j) V) (min (V0 * 2 ^ (j + 1)) V), f v := by
  have haux : ∀ k : ℕ, ∑ j ∈ range k, ∑ v ∈ Ioc (min (V0 * 2 ^ j) V) (min (V0 * 2 ^ (j + 1)) V), f v =
      ∑ v ∈ Ioc V0 (min (V0 * 2 ^ k) V), f v := by
    intro k
    induction k with
    | zero => simp [hV0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      set a := V0
      set b := min (V0 * 2 ^ k) V
      set c := min (V0 * 2 ^ (k + 1)) V
      have hab : a ≤ b := le_min (Nat.le_mul_of_pos_right V0 (by positivity)) hV0
      have hbc : b ≤ c := min_le_min_right V (Nat.mul_le_mul_left V0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
      have hunion : Ioc a b ∪ Ioc b c = Ioc a c := by
        ext x; simp only [mem_union, mem_Ioc]; omega
      have hdisj : Disjoint (Ioc a b) (Ioc b c) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ioc] at hx1 hx2; omega
      rw [← Finset.sum_union hdisj, hunion]
  rw [haux J, min_eq_right hJ]

lemma sum_psi_inv_cube_bound {n : ℕ} (hn : 2 ≤ n)
    (hn_large : 4 * (n : ℝ) ^ (-(1 : ℝ) / 19) ≤ 1 / 24)
    (hV0_le_V : Nat.ceil ((n : ℝ) ^ ((4 : ℝ) / 19)) ≤ Nat.floor ((n : ℝ) ^ ((5 : ℝ) / 19))) :
    |∑ v ∈ Icc 1 (Nat.floor ((n : ℝ) ^ ((5 : ℝ) / 19))), psi ((n : ℝ) / (v : ℝ) ^ 3)| ≤
      222 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
  set V := Nat.floor ((n : ℝ) ^ ((5 : ℝ) / 19))
  set V0 := Nat.ceil ((n : ℝ) ^ ((4 : ℝ) / 19))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h1logn : 1 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
  have hV0_ge1 : 1 ≤ V0 := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne'
  have hV_le_rpow : (V : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 19) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  -- Split Icc 1 V = Icc 1 V0 ∪ Ioc V0 V
  have hsplit : Icc 1 V = Icc 1 V0 ∪ Ioc V0 V := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 V0) (Ioc V0 V) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc, mem_Ioc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart1 : |∑ v ∈ Icc 1 V0, psi ((n : ℝ) / (v : ℝ) ^ 3)| ≤ 2 * (n : ℝ) ^ ((4 : ℝ) / 19) := by
    calc |∑ v ∈ Icc 1 V0, psi ((n : ℝ) / (v : ℝ) ^ 3)|
        ≤ ∑ v ∈ Icc 1 V0, |psi ((n : ℝ) / (v : ℝ) ^ 3)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ Icc 1 V0, (1 / 2 : ℝ) := Finset.sum_le_sum fun v _ => abs_psi_le _
      _ = ((Icc 1 V0).card : ℝ) * (1 / 2) := by simp
      _ ≤ (V0 : ℝ) := by rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]; linarith [Nat.cast_nonneg (α := ℝ) V0]
      _ ≤ (n : ℝ) ^ ((4 : ℝ) / 19) + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le _)).le
      _ ≤ 2 * (n : ℝ) ^ ((4 : ℝ) / 19) := by linarith [Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 4 / 19)]
  set J : ℕ := Nat.log 2 V + 1
  have hJ_bound : V ≤ V0 * 2 ^ J := by
    have h1 : V < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) V
    have h2 : 2 ^ J ≤ V0 * 2 ^ J := Nat.le_mul_of_pos_left _ hV0_ge1
    omega
  rw [sum_Ioc_dyadic_split (fun v => psi ((n : ℝ) / (v : ℝ) ^ 3)) V0 V J hV0_le_V hJ_bound]
  have hpart2 : |∑ j ∈ range J, ∑ v ∈ Ioc (min (V0 * 2 ^ j) V) (min (V0 * 2 ^ (j + 1)) V), psi ((n : ℝ) / (v : ℝ) ^ 3)| ≤
      (J : ℝ) * (110 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by
    calc _ ≤ ∑ j ∈ range J, |∑ v ∈ Ioc (min (V0 * 2 ^ j) V) (min (V0 * 2 ^ (j + 1)) V), psi ((n : ℝ) / (v : ℝ) ^ 3)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range J, (110 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hlt : V0 * 2 ^ j < V
          · have hmin1 : min (V0 * 2 ^ j) V = V0 * 2 ^ j := min_eq_left hlt.le
            rw [hmin1]
            apply dyadic_psi_bound hn
            · calc (n : ℝ) ^ ((4 : ℝ) / 19) ≤ (V0 : ℝ) := Nat.le_ceil _
                _ ≤ ((V0 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right V0 (by positivity)
            · exact le_trans (by exact_mod_cast hlt.le) hV_le_rpow
            · exact le_min (Nat.mul_le_mul_left V0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))) hlt.le
            · calc min (V0 * 2 ^ (j + 1)) V ≤ V0 * 2 ^ (j + 1) := min_le_left _ _
                _ = 2 * (V0 * 2 ^ j) := by ring
            · exact hn_large
          · push Not at hlt
            have h1 : min (V0 * 2 ^ j) V = V := min_eq_right hlt
            have h2 : min (V0 * 2 ^ (j + 1)) V = V := min_eq_right (le_trans hlt (Nat.mul_le_mul_left V0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))))
            rw [h1, h2, Ioc_self, Finset.sum_empty, abs_zero]
            positivity
      _ = _ := by simp
  have hJ_le : (J : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by
    have hV_pos : 0 < V := lt_of_lt_of_le hV0_ge1 hV0_le_V
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 V) ≤ (n : ℝ) := by
      have h1 : 2 ^ Nat.log 2 V ≤ V := Nat.pow_log_le_self 2 hV_pos.ne'
      have h2 : (V : ℝ) ≤ (n : ℝ) :=
        le_trans hV_le_rpow (by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (5 : ℝ) / 19 ≤ 1))
      exact le_trans (by exact_mod_cast h1) h2
    have hlog_le : (Nat.log 2 V : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 V)) hpow_le
      rwa [Real.log_pow] at this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hnat_log : (Nat.log 2 V : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 V)]
    dsimp [J]; push_cast; linarith
  have hlog_prod : (1 + Real.log (n : ℝ)) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) =
      (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
    have h := Real.rpow_add (show 0 < 1 + Real.log (n : ℝ) by linarith) 1 ((3 : ℝ) / 2)
    rw [Real.rpow_one] at h; rw [← h]; congr 1; norm_num
  have hlog52_ge1 : 1 ≤ (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := Real.one_le_rpow h1logn (by norm_num)
  calc |∑ v ∈ Icc 1 V0, psi ((n : ℝ) / (v : ℝ) ^ 3) +
          ∑ j ∈ range J, ∑ v ∈ Ioc (min (V0 * 2 ^ j) V) (min (V0 * 2 ^ (j + 1)) V), psi ((n : ℝ) / (v : ℝ) ^ 3)|
      ≤ |∑ v ∈ Icc 1 V0, psi ((n : ℝ) / (v : ℝ) ^ 3)| +
        |∑ j ∈ range J, ∑ v ∈ Ioc (min (V0 * 2 ^ j) V) (min (V0 * 2 ^ (j + 1)) V), psi ((n : ℝ) / (v : ℝ) ^ 3)| :=
        abs_add_le _ _
    _ ≤ 2 * (n : ℝ) ^ ((4 : ℝ) / 19) +
        (2 * (1 + Real.log (n : ℝ))) * (110 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) :=
        add_le_add hpart1 (le_trans hpart2 (mul_le_mul_of_nonneg_right hJ_le (by positivity)))
    _ = 2 * (n : ℝ) ^ ((4 : ℝ) / 19) + 220 * (n : ℝ) ^ ((4 : ℝ) / 19) *
          ((1 + Real.log (n : ℝ)) * (1 + Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by ring
    _ = 2 * (n : ℝ) ^ ((4 : ℝ) / 19) + 220 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
        rw [hlog_prod]
    _ ≤ 222 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
        nlinarith [show 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 19) by positivity]

/-! ### Section 6: Final Assembly & Disproof -/

lemma hyperbola_sum1 (n V : ℕ) :
    ∑ v ∈ Icc 1 V, ((n / v ^ 3 : ℕ) : ℝ) =
      (n : ℝ) * (∑ v ∈ Icc 1 V, ((v : ℝ) ^ 3)⁻¹) - (V : ℝ) / 2 -
      ∑ v ∈ Icc 1 V, psi ((n : ℝ) / (v : ℝ) ^ 3) := by
  have hterm : ∀ v ∈ Icc 1 V, ((n / v ^ 3 : ℕ) : ℝ) =
      (n : ℝ) * ((v : ℝ) ^ 3)⁻¹ - 1 / 2 - psi ((n : ℝ) / (v : ℝ) ^ 3) := by
    intro v hv
    have hv_pos_nat : 0 < v := (mem_Icc.mp hv).1
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv_pos_nat
    have hfl : n / v ^ 3 = Nat.floor ((n : ℝ) / (v : ℝ) ^ 3) := by
      symm; rw [Nat.floor_eq_iff (by positivity)]
      have h1 : (n / v ^ 3) * v ^ 3 ≤ n := Nat.div_mul_le_self n (v ^ 3)
      have h2 : n < (n / v ^ 3 + 1) * v ^ 3 := by
        have := Nat.lt_mul_div_succ n (show 0 < v ^ 3 by positivity)
        linarith
      exact ⟨(le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h1),
        (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast h2)⟩
    rw [hfl, natFloor_eq_sub_psi (by positivity), div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  ring

lemma hyperbola_sum2 (n U : ℕ) :
    ∑ u ∈ Icc 1 U, (Nat.floor (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) : ℝ) =
      (n : ℝ) ^ ((1 : ℝ) / 3) * (∑ u ∈ Icc 1 U, (u : ℝ) ^ (-(1 : ℝ) / 3)) - (U : ℝ) / 2 -
      ∑ u ∈ Icc 1 U, psi (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) := by
  have hterm : ∀ u ∈ Icc 1 U, (Nat.floor (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) : ℝ) =
      (n : ℝ) ^ ((1 : ℝ) / 3) * (u : ℝ) ^ (-(1 : ℝ) / 3) - 1 / 2 -
      psi (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) := by
    intro u hu
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (mem_Icc.mp hu).1
    rw [natFloor_eq_sub_psi (Real.rpow_nonneg (by positivity) _)]
    congr 2
    rw [Real.div_rpow (Nat.cast_nonneg n) hu_pos.le, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
    congr 2; ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  ring

lemma E_rpow_errors {n V U : ℕ} (hn : 2 ≤ n) (hV_ge1 : 1 ≤ V)
    (hV_le : (V : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 19))
    (hX_ge4 : 4 ≤ (n : ℝ) / (V : ℝ) ^ 3)
    (hU_le_X : (U : ℝ) ≤ (n : ℝ) / (V : ℝ) ^ 3)
    (hU_gt : (n : ℝ) / (V : ℝ) ^ 3 - 1 < (U : ℝ)) :
    let θ := (n : ℝ) / (V : ℝ) ^ 3 - (U : ℝ)
    |(3 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) * (U : ℝ) ^ ((2 : ℝ) / 3) -
        (3 / 2) * ((n : ℝ) / (V : ℝ) ^ 2) + θ * (V : ℝ)| ≤ 2 * (n : ℝ) ^ ((4 : ℝ) / 19) ∧
    |(1 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) * (U : ℝ) ^ (-(1 : ℝ) / 3) - (V : ℝ) / 2| ≤
        (n : ℝ) ^ ((4 : ℝ) / 19) := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr hV_ge1
  set X : ℝ := (n : ℝ) / (V : ℝ) ^ 3
  set θ : ℝ := X - (U : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  set t : ℝ := θ / X
  have ht0 : 0 ≤ t := div_nonneg hθ0 (by linarith)
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; rw [div_le_iff₀ (by linarith)]; linarith
  have hU_eq_X1t : (U : ℝ) = X * (1 - t) := by
    dsimp [t, θ]; field_simp [show X ≠ 0 by linarith]; ring
  have hX23 : (n : ℝ) ^ ((1 : ℝ) / 3) * X ^ ((2 : ℝ) / 3) = (n : ℝ) / (V : ℝ) ^ 2 := by
    dsimp [X]
    rw [Real.div_rpow hn_pos.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le]
    have h32 : ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = 2 := by norm_num
    rw [h32, Real.rpow_two, ← mul_div_assoc, ← Real.rpow_add hn_pos]
    norm_num
  have hXm13 : (n : ℝ) ^ ((1 : ℝ) / 3) * X ^ (-(1 : ℝ) / 3) = (V : ℝ) := by
    dsimp [X]
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg (by positivity),
      Real.div_rpow hn_pos.le (by positivity), inv_div, ← Real.rpow_natCast,
      ← Real.rpow_mul hV_pos.le]
    have h33 : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 := by norm_num
    rw [h33, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
  have hV4n : (V : ℝ) ^ 4 / (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 19) := by
    calc (V : ℝ) ^ 4 / (n : ℝ) ≤ ((n : ℝ) ^ ((5 : ℝ) / 19)) ^ 4 / (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ ((20 : ℝ) / 19) / (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.rpow_one]; norm_num
      _ = (n : ℝ) ^ ((1 : ℝ) / 19) := by rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
  constructor
  · rw [hU_eq_X1t, Real.mul_rpow (by linarith) (by linarith)]
    have hEq : (3 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) * (X ^ ((2 : ℝ) / 3) * (1 - t) ^ ((2 : ℝ) / 3)) -
        (3 / 2) * ((n : ℝ) / (V : ℝ) ^ 2) + θ * (V : ℝ) =
        ((n : ℝ) / (V : ℝ) ^ 2) * ((3 / 2) * (1 - t) ^ ((2 : ℝ) / 3) - 3 / 2 + t) := by
      have h2 : ((n : ℝ) / (V : ℝ) ^ 2) * t = θ * (V : ℝ) := by
        dsimp [t, X]; field_simp [hn_pos.ne', hV_pos.ne']
      linear_combination (3 / 2) * (1 - t) ^ ((2 : ℝ) / 3) * hX23 - h2
    rw [hEq, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) / (V : ℝ) ^ 2)]
    calc ((n : ℝ) / (V : ℝ) ^ 2) * |(3 / 2) * (1 - t) ^ ((2 : ℝ) / 3) - 3 / 2 + t|
        ≤ ((n : ℝ) / (V : ℝ) ^ 2) * ((3 / 2) * t ^ 2) :=
          mul_le_mul_of_nonneg_left (rpow_two_thirds_approx ht0 ht1) (by positivity)
      _ = (3 / 2) * θ ^ 2 * ((V : ℝ) ^ 4 / (n : ℝ)) := by
          dsimp [t, X]; field_simp [hn_pos.ne', hV_pos.ne']
      _ ≤ (3 / 2) * 1 ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 19) := by gcongr
      _ ≤ 2 * (n : ℝ) ^ ((4 : ℝ) / 19) := by
          have h14 : (n : ℝ) ^ ((1 : ℝ) / 19) ≤ (n : ℝ) ^ ((4 : ℝ) / 19) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          have hnn : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 19) := Real.rpow_nonneg hn_pos.le _
          linarith only [h14, hnn]
  · rw [hU_eq_X1t, Real.mul_rpow (by linarith) (by linarith)]
    have hEq : (1 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) * (X ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(1 : ℝ) / 3)) - (V : ℝ) / 2 =
        ((V : ℝ) / 2) * ((1 - t) ^ (-(1 : ℝ) / 3) - 1) := by
      linear_combination (1 / 2) * (1 - t) ^ (-(1 : ℝ) / 3) * hXm13
    rw [hEq, abs_mul, abs_of_pos (by positivity : 0 < (V : ℝ) / 2)]
    calc ((V : ℝ) / 2) * |(1 - t) ^ (-(1 : ℝ) / 3) - 1|
        ≤ ((V : ℝ) / 2) * (2 * t) :=
          mul_le_mul_of_nonneg_left (rpow_neg_one_third_approx ht0 ht1) (by positivity)
      _ = θ * ((V : ℝ) ^ 4 / (n : ℝ)) := by dsimp [t, X]; field_simp [hn_pos.ne', hV_pos.ne']
      _ ≤ 1 * (n : ℝ) ^ ((1 : ℝ) / 19) := mul_le_mul hθ1 hV4n (by positivity) (by norm_num)
      _ ≤ (n : ℝ) ^ ((4 : ℝ) / 19) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

lemma E_bound_of_large {n : ℕ} (hn : 2 ≤ n)
    (hn_large : 4 * (n : ℝ) ^ (-(1 : ℝ) / 19) ≤ 1 / 24)
    (hn19 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 19))
    (hlog_bd : (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 100)) :
    |E n| ≤ 300 * (n : ℝ) ^ ((23 : ℝ) / 100) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn419_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 19) :=
    le_trans hn19 (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hn519_ge16 : (16 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 19) := by
    have hmul : (n : ℝ) ^ ((4 : ℝ) / 19) * (n : ℝ) ^ ((1 : ℝ) / 19) = (n : ℝ) ^ ((5 : ℝ) / 19) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    nlinarith only [hn419_ge4, hn19, hmul]
  set V : ℕ := Nat.floor ((n : ℝ) ^ ((5 : ℝ) / 19))
  set U : ℕ := n / V ^ 3
  have hV_le : (V : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 19) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hV_gt : (n : ℝ) ^ ((5 : ℝ) / 19) - 1 < (V : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ ((5 : ℝ) / 19))]
  have hV_lo : (n : ℝ) ^ ((5 : ℝ) / 19) / 2 ≤ (V : ℝ) := by linarith only [hV_gt, hn519_ge16]
  have hV_ge1 : 1 ≤ V := by
    have : (1 : ℝ) ≤ (V : ℝ) := by linarith only [hV_lo, hn519_ge16]
    exact_mod_cast this
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr hV_ge1
  have hV3_le_n : V ^ 3 ≤ n := by
    have h1 : (V : ℝ) ^ 3 ≤ (n : ℝ) := by
      calc (V : ℝ) ^ 3 ≤ ((n : ℝ) ^ ((5 : ℝ) / 19)) ^ 3 := pow_le_pow_left₀ hV_pos.le hV_le 3
        _ = (n : ℝ) ^ ((15 : ℝ) / 19) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  set X : ℝ := (n : ℝ) / (V : ℝ) ^ 3
  have hX_lo : (n : ℝ) ^ ((4 : ℝ) / 19) ≤ X := by
    have hV3 : (V : ℝ) ^ 3 ≤ (n : ℝ) ^ ((15 : ℝ) / 19) := by
      calc (V : ℝ) ^ 3 ≤ ((n : ℝ) ^ ((5 : ℝ) / 19)) ^ 3 := pow_le_pow_left₀ hV_pos.le hV_le 3
        _ = (n : ℝ) ^ ((15 : ℝ) / 19) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    calc (n : ℝ) ^ ((4 : ℝ) / 19) = (n : ℝ) / (n : ℝ) ^ ((15 : ℝ) / 19) := by
          have h := Real.rpow_sub hn_pos 1 ((15 : ℝ) / 19)
          rw [Real.rpow_one] at h; rw [← h]; congr 1; norm_num
      _ ≤ (n : ℝ) / (V : ℝ) ^ 3 := div_le_div_of_nonneg_left hn_pos.le (by positivity) hV3
  have hX_hi : X ≤ 8 * (n : ℝ) ^ ((4 : ℝ) / 19) := by
    have hV3_lo : (n : ℝ) ^ ((15 : ℝ) / 19) / 8 ≤ (V : ℝ) ^ 3 := by
      calc (n : ℝ) ^ ((15 : ℝ) / 19) / 8 = ((n : ℝ) ^ ((5 : ℝ) / 19) / 2) ^ 3 := by
            rw [div_pow]
            have h3 : ((n : ℝ) ^ ((5 : ℝ) / 19)) ^ (3 : ℕ) = (n : ℝ) ^ ((15 : ℝ) / 19) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
            rw [h3]; norm_num
        _ ≤ (V : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hV_lo 3
    calc (n : ℝ) / (V : ℝ) ^ 3 ≤ (n : ℝ) / ((n : ℝ) ^ ((15 : ℝ) / 19) / 8) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) hV3_lo
      _ = 8 * ((n : ℝ) / (n : ℝ) ^ ((15 : ℝ) / 19)) := by ring
      _ = 8 * (n : ℝ) ^ ((4 : ℝ) / 19) := by
          have h := Real.rpow_sub hn_pos 1 ((15 : ℝ) / 19)
          rw [Real.rpow_one] at h; rw [← h]; congr 2; norm_num
  have hX_ge4 : 4 ≤ X := le_trans hn419_ge4 hX_lo
  have hU_eq_floor : U = Nat.floor X := by
    dsimp [U, X]
    symm; rw [Nat.floor_eq_iff (by positivity)]
    have h1 : (n / V ^ 3) * V ^ 3 ≤ n := Nat.div_mul_le_self n (V ^ 3)
    have h2 : n < (n / V ^ 3 + 1) * V ^ 3 := by
      have := Nat.lt_mul_div_succ n (show 0 < V ^ 3 by positivity)
      linarith
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h1),
      (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast h2)⟩
  have hU_le_X : (U : ℝ) ≤ X := by rw [hU_eq_floor]; exact Nat.floor_le (by linarith only [hX_ge4])
  have hU_gt : X - 1 < (U : ℝ) := by rw [hU_eq_floor]; linarith [Nat.lt_floor_add_one X]
  have hU_lo : (n : ℝ) ^ ((4 : ℝ) / 19) / 2 ≤ (U : ℝ) := by linarith only [hU_gt, hX_lo, hn419_ge4]
  have hU_ge1 : 1 ≤ U := by
    have : (1 : ℝ) ≤ (U : ℝ) := by linarith only [hU_lo, hn419_ge4]
    exact_mod_cast this
  have hV0_le_V : Nat.ceil ((n : ℝ) ^ ((4 : ℝ) / 19)) ≤ V := by
    have h1 : (Nat.ceil ((n : ℝ) ^ ((4 : ℝ) / 19)) : ℝ) < (n : ℝ) ^ ((4 : ℝ) / 19) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le _)
    have h2 : (n : ℝ) ^ ((4 : ℝ) / 19) + 1 ≤ (V : ℝ) := by
      have hmul : (n : ℝ) ^ ((4 : ℝ) / 19) * (n : ℝ) ^ ((1 : ℝ) / 19) = (n : ℝ) ^ ((5 : ℝ) / 19) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      nlinarith only [hn419_ge4, hn19, hmul, hV_lo]
    exact_mod_cast le_trans h1.le h2
  set θ : ℝ := X - (U : ℝ)
  have ⟨herr3, herr4⟩ := E_rpow_errors hn hV_ge1 hV_le hX_ge4 hU_le_X hU_gt
  have herr1 : |(n : ℝ) * ((∑ v ∈ Icc 1 V, ((v : ℝ) ^ 3)⁻¹) - (riemannZeta 3).re + 1 / (2 * (V : ℝ) ^ 2))| ≤
      16 * (n : ℝ) ^ ((4 : ℝ) / 19) := by
    have h1 := zeta3_tail_bound hV_ge1
    have hneg : |(∑ v ∈ Icc 1 V, ((v : ℝ) ^ 3)⁻¹) - (riemannZeta 3).re + 1 / (2 * (V : ℝ) ^ 2)| ≤ 2 / (V : ℝ) ^ 3 := by
      have : (∑ v ∈ Icc 1 V, ((v : ℝ) ^ 3)⁻¹) - (riemannZeta 3).re + 1 / (2 * (V : ℝ) ^ 2) =
          -((riemannZeta 3).re - (∑ v ∈ Icc 1 V, ((v : ℝ) ^ 3)⁻¹) - 1 / (2 * (V : ℝ) ^ 2)) := by ring
      rw [this, abs_neg]; exact h1
    rw [abs_mul, abs_of_pos hn_pos]
    calc (n : ℝ) * |(∑ v ∈ Icc 1 V, ((v : ℝ) ^ 3)⁻¹) - (riemannZeta 3).re + 1 / (2 * (V : ℝ) ^ 2)|
        ≤ (n : ℝ) * (2 / (V : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hneg hn_pos.le
      _ = 2 * X := by dsimp [X]; ring
      _ ≤ 16 * (n : ℝ) ^ ((4 : ℝ) / 19) := by linarith only [hX_hi]
  have herr2 : |(n : ℝ) ^ ((1 : ℝ) / 3) * ((∑ u ∈ Icc 1 U, (u : ℝ) ^ (-(1 : ℝ) / 3)) -
      (3 / 2) * (U : ℝ) ^ ((2 : ℝ) / 3) - (1 / 2) * (U : ℝ) ^ (-(1 : ℝ) / 3) - (riemannZeta (1 / 3)).re)| ≤
      4 * (n : ℝ) ^ ((4 : ℝ) / 19) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    have h1 := sum_rpow_neg_one_third_approx hU_ge1
    have hU43 : (U : ℝ) ^ (-(4 : ℝ) / 3) ≤ 4 * (n : ℝ) ^ (-(16 : ℝ) / 57) := by
      calc (U : ℝ) ^ (-(4 : ℝ) / 3) ≤ ((n : ℝ) ^ ((4 : ℝ) / 19) / 2) ^ (-(4 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hU_lo (by norm_num)
        _ = (2 : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ (-(16 : ℝ) / 57) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hn_pos.le, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num)]
            have h1' : (4 : ℝ) / 19 * (-4 / 3) = -16 / 57 := by norm_num
            have h2' : -(-((4 : ℝ) / 3)) = 4 / 3 := by norm_num
            rw [h1', show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, h2']; ring
        _ ≤ 4 * (n : ℝ) ^ (-(16 : ℝ) / 57) := by
            have h243 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
              calc (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by norm_num
            gcongr
    calc (n : ℝ) ^ ((1 : ℝ) / 3) * |_|
        ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (4 * (n : ℝ) ^ (-(16 : ℝ) / 57)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 hU43) (by positivity)
      _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(16 : ℝ) / 57)) := by ring
      _ = 4 * (n : ℝ) ^ ((1 : ℝ) / 19) := by rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ 4 * (n : ℝ) ^ ((4 : ℝ) / 19) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
  have herr5 : |(U : ℝ) / 2| ≤ 4 * (n : ℝ) ^ ((4 : ℝ) / 19) := by
    rw [abs_of_nonneg (by positivity)]; linarith only [hU_le_X, hX_hi]
  have herr6 : |∑ u ∈ Icc 1 U, psi (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3))| ≤ 4 * (n : ℝ) ^ ((4 : ℝ) / 19) := by
    calc |∑ u ∈ Icc 1 U, psi (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3))|
        ≤ ∑ u ∈ Icc 1 U, |psi (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ Icc 1 U, (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ => abs_psi_le _
      _ = (U : ℝ) / 2 := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ ≤ 4 * (n : ℝ) ^ ((4 : ℝ) / 19) := by linarith only [hU_le_X, hX_hi]
  have herr7 : |∑ v ∈ Icc 1 V, psi ((n : ℝ) / (v : ℝ) ^ 3)| ≤ 222 * (n : ℝ) ^ ((23 : ℝ) / 100) := by
    calc |∑ v ∈ Icc 1 V, psi ((n : ℝ) / (v : ℝ) ^ 3)|
        ≤ 222 * (n : ℝ) ^ ((4 : ℝ) / 19) * (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) :=
          sum_psi_inv_cube_bound hn hn_large hV0_le_V
      _ ≤ 222 * (n : ℝ) ^ ((4 : ℝ) / 19) * (n : ℝ) ^ ((1 : ℝ) / 100) := by gcongr
      _ = 222 * (n : ℝ) ^ ((419 : ℝ) / 1900) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ 222 * (n : ℝ) ^ ((23 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
  have hUV : (U : ℝ) * (V : ℝ) = (n : ℝ) / (V : ℝ) ^ 2 - θ * (V : ℝ) := by
    have : (U : ℝ) = X - θ := by dsimp [θ]; ring
    rw [this]; dsimp [X]; field_simp [hV_pos.ne']
  have hE_eq : E n =
      (n : ℝ) * ((∑ v ∈ Icc 1 V, ((v : ℝ) ^ 3)⁻¹) - (riemannZeta 3).re + 1 / (2 * (V : ℝ) ^ 2)) +
      (n : ℝ) ^ ((1 : ℝ) / 3) * ((∑ u ∈ Icc 1 U, (u : ℝ) ^ (-(1 : ℝ) / 3)) -
        (3 / 2) * (U : ℝ) ^ ((2 : ℝ) / 3) - (1 / 2) * (U : ℝ) ^ (-(1 : ℝ) / 3) - (riemannZeta (1 / 3)).re) +
      ((3 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) * (U : ℝ) ^ ((2 : ℝ) / 3) -
        (3 / 2) * ((n : ℝ) / (V : ℝ) ^ 2) + θ * (V : ℝ)) +
      ((1 / 2) * (n : ℝ) ^ ((1 : ℝ) / 3) * (U : ℝ) ^ (-(1 : ℝ) / 3) - (V : ℝ) / 2) -
      (U : ℝ) / 2 -
      ∑ u ∈ Icc 1 U, psi (((n : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 3)) -
      ∑ v ∈ Icc 1 V, psi ((n : ℝ) / (v : ℝ) ^ 3) := by
    unfold E
    rw [a_eq_hyperbola hV_ge1 hV3_le_n, hyperbola_sum1, hyperbola_sum2, hUV]
    ring
  rw [hE_eq]
  have hn419_le_23 : (n : ℝ) ^ ((4 : ℝ) / 19) ≤ (n : ℝ) ^ ((23 : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have htri : ∀ a b c d e f g : ℝ, |a + b + c + d - e - f - g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
    intro a b c d e f g
    calc |a + b + c + d - e - f - g|
        ≤ |a + b + c + d - e - f| + |g| := abs_sub _ _
      _ ≤ |a + b + c + d - e| + |f| + |g| := by linarith only [abs_sub (a + b + c + d - e) f]
      _ ≤ |a + b + c + d| + |e| + |f| + |g| := by linarith only [abs_sub (a + b + c + d) e]
      _ ≤ |a + b + c| + |d| + |e| + |f| + |g| := by linarith only [abs_add_le (a + b + c) d]
      _ ≤ |a + b| + |c| + |d| + |e| + |f| + |g| := by linarith only [abs_add_le (a + b) c]
      _ ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by linarith only [abs_add_le a b]
  calc _ ≤ _ := htri _ _ _ _ _ _ _
    _ ≤ 16 * (n : ℝ) ^ ((4 : ℝ) / 19) + 4 * (n : ℝ) ^ ((4 : ℝ) / 19) +
        2 * (n : ℝ) ^ ((4 : ℝ) / 19) + (n : ℝ) ^ ((4 : ℝ) / 19) +
        4 * (n : ℝ) ^ ((4 : ℝ) / 19) + 4 * (n : ℝ) ^ ((4 : ℝ) / 19) +
        222 * (n : ℝ) ^ ((23 : ℝ) / 100) := by
        linarith only [herr1, herr2, herr3, herr4, herr5, herr6, herr7]
    _ ≤ 300 * (n : ℝ) ^ ((23 : ℝ) / 100) := by
        have h23_nn : 0 ≤ (n : ℝ) ^ ((23 : ℝ) / 100) := Real.rpow_nonneg hn_pos.le _
        linarith only [hn419_le_23, h23_nn]

lemma E_isBigO : E =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((23 : ℝ) / 100)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨300, ?_⟩
  have hev1 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  have hev2 : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ (-(1 : ℝ) / 19) ≤ 1 / 24 := by
    have ht : Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ (-((1 : ℝ) / 19))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 19)).comp tendsto_natCast_atTop_atTop |>.const_mul 4
    have h1 := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24))
    filter_upwards [h1] with n hn
    rw [show (-(1 : ℝ) / 19) = -((1 : ℝ) / 19) by ring]
    exact hn.le
  have hev3 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 19) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 19)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 19)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop 4)
  have hev4 : ∀ᶠ n : ℕ in atTop, (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
    have ho : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 250)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h1 := tendsto_natCast_atTop_atTop.eventually (ho.bound (by norm_num : (0 : ℝ) < 1 / 2))
    have h2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 250) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 250)).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
    filter_upwards [hev1, h1, h2] with n hn hlog hn250
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hlog
    have hsum : 1 + Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 250) := by linarith
    calc (1 + Real.log (n : ℝ)) ^ ((5 : ℝ) / 2)
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 250)) ^ ((5 : ℝ) / 2) :=
          Real.rpow_le_rpow (by linarith [Real.log_nonneg hn1]) hsum (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
  filter_upwards [hev1, hev2, hev3, hev4] with n hn hn_large hn19 hlog_bd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact E_bound_of_large hn hn_large hn19 hlog_bd

end OMA_oeis_a013937_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a013937.main) := by
  intro hmain
  exact hmain.2 ((23 : ℝ) / 100) (by norm_num) OMA_oeis_a013937_proof.E_isBigO
