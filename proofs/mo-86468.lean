import OMAStatements.S_mo_86468

open Filter Topology
open scoped BigOperators

namespace Mo86468Disproof

open OMA.S_mo_86468

/-! ### Step 1: The countable amenable affine group `AffQ = ℚ ⋊ ℤ` -/

private structure AffQ where
  d : ℚ
  k : ℤ
deriving DecidableEq

private lemma AffQ.ext {x y : AffQ} (hd : x.d = y.d) (hk : x.k = y.k) : x = y := by
  cases x; cases y; simp only at hd hk; subst hd; subst hk; rfl

private instance : Countable AffQ :=
  Function.Injective.countable (f := fun x : AffQ => (x.d, x.k)) fun x y h => by
    cases x; cases y; cases h; rfl

private instance : Group AffQ where
  mul x y := ⟨x.d + (2 : ℚ) ^ x.k * y.d, x.k + y.k⟩
  one := ⟨0, 0⟩
  inv x := ⟨-((2 : ℚ) ^ (-x.k)) * x.d, -x.k⟩
  mul_assoc x y z := by
    apply AffQ.ext
    · change x.d + (2 : ℚ) ^ x.k * y.d + (2 : ℚ) ^ (x.k + y.k) * z.d =
        x.d + (2 : ℚ) ^ x.k * (y.d + (2 : ℚ) ^ y.k * z.d)
      rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring
    · exact add_assoc x.k y.k z.k
  one_mul x := by
    apply AffQ.ext
    · change 0 + (2 : ℚ) ^ (0 : ℤ) * x.d = x.d
      simp
    · exact zero_add x.k
  mul_one x := by
    apply AffQ.ext
    · change x.d + (2 : ℚ) ^ x.k * 0 = x.d
      simp
    · exact add_zero x.k
  inv_mul_cancel x := by
    apply AffQ.ext
    · change -((2 : ℚ) ^ (-x.k)) * x.d + (2 : ℚ) ^ (-x.k) * x.d = 0
      ring
    · exact neg_add_cancel x.k

private lemma mul_d (x y : AffQ) : (x * y).d = x.d + (2 : ℚ) ^ x.k * y.d := rfl
private lemma mul_k (x y : AffQ) : (x * y).k = x.k + y.k := rfl
private lemma one_d : (1 : AffQ).d = 0 := rfl
private lemma one_k : (1 : AffQ).k = 0 := rfl

/-! ### Step 2: The bounded indicator function `f` and right-invariant means -/

private def f (x : AffQ) : ℝ :=
  if ⌊x.d / (2 : ℚ) ^ x.k⌋ % 2 = 0 then 1 else 0

private lemma f_bdd : Bdd f := by
  refine ⟨1, fun x => ?_⟩
  unfold f
  split_ifs <;> norm_num

private lemma bdd_one : Bdd (1 : AffQ → ℝ) :=
  ⟨1, fun _ => by norm_num⟩

private lemma bdd_comp_mul_right {g : AffQ → ℝ} (hg : Bdd g) (a : AffQ) :
    Bdd (fun x => g (x * a)) := by
  rcases hg with ⟨C, hC⟩
  exact ⟨C, fun x => hC (x * a)⟩

private lemma bdd_comp_mul_left {g : AffQ → ℝ} (hg : Bdd g) (a : AffQ) :
    Bdd (fun x => g (a * x)) := by
  rcases hg with ⟨C, hC⟩
  exact ⟨C, fun x => hC (a * x)⟩

private lemma f_add_right_shift (x : AffQ) : f x + f (x * ⟨1, 0⟩) = 1 := by
  unfold f
  have h2ne : (2 : ℚ) ^ x.k ≠ 0 := zpow_ne_zero x.k (by norm_num)
  have hdiv : (x * ⟨1, 0⟩).d / (2 : ℚ) ^ (x * ⟨1, 0⟩).k = x.d / (2 : ℚ) ^ x.k + 1 := by
    rw [mul_d, mul_k, mul_one, add_zero, add_div, div_self h2ne]
  rw [hdiv, Int.floor_add_one]
  split_ifs with h1 h2
  · omega
  · norm_num
  · norm_num
  · omega

private lemma right_inv_mean_f {ρ : (AffQ → ℝ) → ℝ}
    (hρ : IsMean ρ) (hρR : IsRightInv ρ) : ρ f = 1 / 2 := by
  let f1 : AffQ → ℝ := fun x => f (x * ⟨1, 0⟩)
  have hf1_bdd : Bdd f1 := bdd_comp_mul_right f_bdd ⟨1, 0⟩
  have hsum_eq : f + f1 = (1 : AffQ → ℝ) := by
    ext x
    exact f_add_right_shift x
  have hadd : ρ (f + f1) = ρ f + ρ f1 := hρ.1 f f1 f_bdd hf1_bdd
  have h1 : ρ (1 : AffQ → ℝ) = 1 := hρ.2.2.2
  have hinv : ρ f1 = ρ f := hρR ⟨1, 0⟩ f f_bdd
  rw [hsum_eq, h1, hinv] at hadd
  linarith

private lemma phi_right_inv {lam ρ : (AffQ → ℝ) → ℝ}
    (hlam : IsMean lam) (hρ : IsMean ρ) (hρR : IsRightInv ρ) :
    Phi f lam ρ = 1 / 2 := by
  have hconst : (fun y : AffQ => ρ (fun x => f (x * y))) = (1 / 2 : ℝ) • (1 : AffQ → ℝ) := by
    ext y
    change ρ (fun x => f (x * y)) = (1 / 2 : ℝ) * 1
    rw [hρR y f f_bdd, right_inv_mean_f hρ hρR, mul_one]
  unfold Phi
  rw [hconst, hlam.2.1 (1 / 2) 1 bdd_one, hlam.2.2.2, mul_one]

/-! ### Step 3: Left-Følner sets `F n` and shifts `y n` -/

private def D (n : ℕ) : ℕ := (n + 1).factorial * 2 ^ (2 * (n + 1))

private def M (n : ℕ) : ℕ := D n * D n

private lemma D_pos (n : ℕ) : 0 < D n := by
  unfold D
  positivity

private lemma le_D (n : ℕ) : n + 1 ≤ D n := by
  unfold D
  have h1 : n + 1 ≤ (n + 1).factorial := Nat.self_le_factorial (n + 1)
  have h2 : 1 ≤ 2 ^ (2 * (n + 1)) := Nat.one_le_pow _ _ (by norm_num)
  calc
    n + 1 = (n + 1) * 1 := (mul_one _).symm
    _ ≤ (n + 1).factorial * 2 ^ (2 * (n + 1)) := Nat.mul_le_mul h1 h2

private lemma M_pos (n : ℕ) : 0 < M n :=
  Nat.mul_pos (D_pos n) (D_pos n)

private def phi (n : ℕ) (p : ℕ × ℕ) : AffQ :=
  ⟨(2 : ℚ) ^ (p.2 : ℤ) * ((p.1 : ℚ) / (D n : ℚ)), (p.2 : ℤ)⟩

private lemma phi_injective (n : ℕ) : Function.Injective (phi n) := by
  rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h
  have hk : (k₁ : ℤ) = (k₂ : ℤ) := congrArg AffQ.k h
  have hk' : k₁ = k₂ := Int.ofNat.inj hk
  subst hk'
  have hd : (2 : ℚ) ^ (k₁ : ℤ) * ((m₁ : ℚ) / (D n : ℚ)) =
      (2 : ℚ) ^ (k₁ : ℤ) * ((m₂ : ℚ) / (D n : ℚ)) := congrArg AffQ.d h
  have h2ne : (2 : ℚ) ^ (k₁ : ℤ) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hDne : (D n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (D_pos n))
  have hdiv : (m₁ : ℚ) / (D n : ℚ) = (m₂ : ℚ) / (D n : ℚ) := mul_left_cancel₀ h2ne hd
  have hm : (m₁ : ℚ) = (m₂ : ℚ) := by
    field_simp [hDne] at hdiv
    exact hdiv
  exact Prod.ext (Nat.cast_injective hm) rfl

private def Idx (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (M n) ×ˢ Finset.range (n + 1)

private def F (n : ℕ) : Finset AffQ :=
  (Idx n).image (phi n)

private lemma card_F (n : ℕ) : (F n).card = M n * (n + 1) := by
  rw [F, Finset.card_image_of_injective _ (phi_injective n), Idx, Finset.card_product,
    Finset.card_range, Finset.card_range]

private lemma card_F_pos (n : ℕ) : 0 < (F n).card := by
  rw [card_F]
  exact Nat.mul_pos (M_pos n) (Nat.succ_pos n)

private def yShift (n : ℕ) : AffQ :=
  ⟨(2 : ℚ) ^ (D n : ℤ), (D n : ℤ) + 1⟩

private lemma f_mul_yShift {n : ℕ} {h : AffQ} (hh : h ∈ F n) :
    f (h * yShift n) = 1 := by
  rw [F, Finset.mem_image] at hh
  rcases hh with ⟨⟨m, k⟩, hmk, rfl⟩
  rw [Idx, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmk
  rcases hmk with ⟨hm, _⟩
  unfold f
  have hDpos : (0 : ℚ) < (D n : ℚ) := Nat.cast_pos.mpr (D_pos n)
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ (k : ℤ) := zpow_pos (by norm_num) _
  have h2D_pos : (0 : ℚ) < (2 : ℚ) ^ (D n : ℤ) := zpow_pos (by norm_num) _
  have hpow : (2 : ℚ) ^ ((k : ℤ) + ((D n : ℤ) + 1)) =
      (2 : ℚ) ^ (k : ℤ) * (2 : ℚ) ^ (D n : ℤ) * 2 := by
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      zpow_one, mul_assoc]
  have hratio : (phi n (m, k) * yShift n).d / (2 : ℚ) ^ (phi n (m, k) * yShift n).k =
      ((m : ℚ) / (D n : ℚ)) / ((2 : ℚ) ^ (D n : ℤ) * 2) + 1 / 2 := by
    rw [mul_d, mul_k]
    dsimp [phi, yShift]
    rw [hpow]
    have h2k_ne : (2 : ℚ) ^ (k : ℤ) ≠ 0 := ne_of_gt h2k_pos
    have h2D_ne : (2 : ℚ) ^ (D n : ℤ) ≠ 0 := ne_of_gt h2D_pos
    field_simp [h2k_ne, h2D_ne]
  have hnonneg : 0 ≤ (phi n (m, k) * yShift n).d / (2 : ℚ) ^ (phi n (m, k) * yShift n).k := by
    rw [hratio]
    positivity
  have hlt1 : (phi n (m, k) * yShift n).d / (2 : ℚ) ^ (phi n (m, k) * yShift n).k < 1 := by
    rw [hratio]
    have hm_lt : (m : ℚ) / (D n : ℚ) < (D n : ℚ) := by
      rw [div_lt_iff₀ hDpos]
      have hm' : (m : ℚ) < (M n : ℚ) := Nat.cast_lt.mpr hm
      simpa [M] using hm'
    have hD_lt_pow : (D n : ℚ) < (2 : ℚ) ^ (D n : ℤ) := by
      rw [zpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self (n := D n)
    have hfrac_lt : ((m : ℚ) / (D n : ℚ)) / ((2 : ℚ) ^ (D n : ℤ) * 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 2)]
      nlinarith
    linarith
  have hfloor : ⌊(phi n (m, k) * yShift n).d / (2 : ℚ) ^ (phi n (m, k) * yShift n).k⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨hnonneg, hlt1⟩
  rw [hfloor]
  simp

/-! ### Step 4: Left-Følner property of `F n` -/

private def Good (n : ℕ) (a : AffQ) : Finset (ℕ × ℕ) :=
  let B := a.d.num.natAbs * D n
  let K := a.k.natAbs
  Finset.Ico B (M n - B) ×ˢ Finset.Ico K (n + 1 - K)

private lemma good_subset_Idx (n : ℕ) (a : AffQ) : Good n a ⊆ Idx n := by
  intro p hp
  simp only [Good, Finset.mem_product, Finset.mem_Ico] at hp
  simp only [Idx, Finset.mem_product, Finset.mem_range]
  exact ⟨lt_of_lt_of_le hp.1.2 (Nat.sub_le _ _), lt_of_lt_of_le hp.2.2 (Nat.sub_le _ _)⟩

private lemma mul_phi_mem_F_of_mem_Good {n : ℕ} {a : AffQ} {p : ℕ × ℕ}
    (hden : a.d.den ≤ n + 1)
    (hp : p ∈ Good n a) :
    a * phi n p ∈ F n := by
  rcases p with ⟨m, k⟩
  simp only [Good, Finset.mem_product, Finset.mem_Ico] at hp
  set B := a.d.num.natAbs * D n
  set K := a.k.natAbs
  have hm_ge : B ≤ m := hp.1.1
  have hm_lt : m + B < M n := by omega
  have hk_ge : K ≤ k := hp.2.1
  have hk_lt : k + K < n + 1 := by omega
  have hk'_nonneg : 0 ≤ a.k + (k : ℤ) := by
    rcases Int.natAbs_eq a.k with h | h <;> omega
  have hk'_lt : a.k + (k : ℤ) < (n + 1 : ℤ) := by
    rcases Int.natAbs_eq a.k with h | h <;> omega
  let k' : ℕ := (a.k + (k : ℤ)).toNat
  have hk'_cast : (k' : ℤ) = a.k + (k : ℤ) := Int.toNat_of_nonneg hk'_nonneg
  have hk'_nat_lt : k' < n + 1 := by omega
  have hdvd : a.d.den ∣ (n + 1).factorial := Nat.dvd_factorial a.d.pos hden
  let qden : ℕ := (n + 1).factorial / a.d.den
  have hqden_mul : a.d.den * qden = (n + 1).factorial := Nat.mul_div_cancel' hdvd
  let Δ : ℤ := a.d.num * (qden : ℤ) * (2 : ℤ) ^ (2 * (n + 1) - k')
  have hΔ_natAbs : Δ.natAbs ≤ B := by
    have h1 : Δ.natAbs = a.d.num.natAbs * qden * 2 ^ (2 * (n + 1) - k') := by
      dsimp [Δ]
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
      rfl
    have hq_le : qden ≤ (n + 1).factorial := Nat.div_le_self _ _
    have hpow_le : 2 ^ (2 * (n + 1) - k') ≤ 2 ^ (2 * (n + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    rw [h1, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_le hpow_le)
  have hm'_nonneg : 0 ≤ (m : ℤ) + Δ := by
    rcases Int.natAbs_eq Δ with h | h <;> omega
  have hm'_lt : (m : ℤ) + Δ < (M n : ℤ) := by
    rcases Int.natAbs_eq Δ with h | h <;> omega
  let m' : ℕ := ((m : ℤ) + Δ).toNat
  have hm'_cast : (m' : ℤ) = (m : ℤ) + Δ := Int.toNat_of_nonneg hm'_nonneg
  have hm'_nat_lt : m' < M n := by omega
  have hΔ_rat : (Δ : ℚ) = a.d * (2 : ℚ) ^ (-(k' : ℤ)) * (D n : ℚ) := by
    have hden_ne : (a.d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt a.d.pos)
    have hpow_split : (2 : ℚ) ^ (2 * (n + 1)) = (2 : ℚ) ^ k' * (2 : ℚ) ^ (2 * (n + 1) - k') := by
      rw [← pow_add]
      congr 1
      omega
    have hD_eq : (D n : ℚ) =
        ((a.d.den : ℚ) * (qden : ℚ)) * ((2 : ℚ) ^ k' * (2 : ℚ) ^ (2 * (n + 1) - k')) := by
      rw [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hqden_mul, Nat.cast_mul, hpow_split]
    have h2ne : (2 : ℚ) ^ k' ≠ 0 := pow_ne_zero _ (by norm_num)
    calc
      (Δ : ℚ) = (a.d.num : ℚ) * (qden : ℚ) * (2 : ℚ) ^ (2 * (n + 1) - k') := by
        dsimp [Δ]
        push_cast
        rfl
      _ = ((a.d.num : ℚ) / (a.d.den : ℚ)) * (2 : ℚ) ^ (-(k' : ℤ)) *
            (((a.d.den : ℚ) * (qden : ℚ)) * ((2 : ℚ) ^ k' * (2 : ℚ) ^ (2 * (n + 1) - k'))) := by
        rw [zpow_neg, zpow_natCast]
        field_simp [hden_ne, h2ne]
      _ = a.d * (2 : ℚ) ^ (-(k' : ℤ)) * (D n : ℚ) := by
        rw [a.d.num_div_den, ← hD_eq]
  have heq : a * phi n (m, k) = phi n (m', k') := by
    apply AffQ.ext
    · rw [mul_d]
      dsimp [phi]
      have h2k' : (2 : ℚ) ^ a.k * (2 : ℚ) ^ (k : ℤ) = (2 : ℚ) ^ (k' : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), hk'_cast]
      have h2ne : (2 : ℚ) ^ (k' : ℤ) ≠ 0 := zpow_ne_zero _ (by norm_num)
      have hDne : (D n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (D_pos n))
      have hm'_rat : (m' : ℚ) = (m : ℚ) + (Δ : ℚ) := by
        exact_mod_cast hm'_cast
      have ha_d : a.d = (2 : ℚ) ^ (k' : ℤ) * ((Δ : ℚ) / (D n : ℚ)) := by
        rw [hΔ_rat, zpow_neg]
        field_simp [h2ne, hDne]
      rw [← mul_assoc, h2k', hm'_rat, add_div, mul_add, ha_d]
      ring
    · rw [mul_k]
      exact hk'_cast.symm
  rw [heq, F, Finset.mem_image]
  exact ⟨(m', k'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm'_nat_lt,
    Finset.mem_range.mpr hk'_nat_lt⟩, rfl⟩

private lemma card_sdiff_left_mul_le (n : ℕ) (a : AffQ)
    (hden : a.d.den ≤ n + 1) :
    (((F n).image (a * ·)) \ F n).card ≤ (F n).card - (Good n a).card ∧
    (F n \ ((F n).image (a * ·))).card ≤ (F n).card - (Good n a).card := by
  let S₁ : Finset AffQ := (F n).image (a * ·)
  let S₂ : Finset AffQ := F n
  have hcard1 : S₁.card = S₂.card :=
    Finset.card_image_of_injective _ (mul_right_injective a)
  have hsub : (Good n a).image (fun p => a * phi n p) ⊆ S₁ ∩ S₂ := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨p, hp, rfl⟩
    refine Finset.mem_inter.mpr ⟨?_, mul_phi_mem_F_of_mem_Good hden hp⟩
    exact Finset.mem_image.mpr ⟨phi n p, Finset.mem_image.mpr ⟨p, good_subset_Idx n a hp, rfl⟩, rfl⟩
  have hinj : Function.Injective (fun p => a * phi n p) :=
    (mul_right_injective a).comp (phi_injective n)
  have hinter : (Good n a).card ≤ (S₁ ∩ S₂).card := by
    rw [← Finset.card_image_of_injective (Good n a) hinj]
    exact Finset.card_le_card hsub
  have h1 : (S₁ \ S₂).card + (S₁ ∩ S₂).card = S₁.card := Finset.card_sdiff_add_card_inter S₁ S₂
  have h2 : (S₂ \ S₁).card + (S₂ ∩ S₁).card = S₂.card := Finset.card_sdiff_add_card_inter S₂ S₁
  rw [Finset.inter_comm] at h2
  change (S₁ \ S₂).card ≤ S₂.card - (Good n a).card ∧ (S₂ \ S₁).card ≤ S₂.card - (Good n a).card
  constructor <;> omega

/-! ### Step 5: Finite averages `lamN n` and the ultrafilter mean `lam` -/

private noncomputable def lamN (n : ℕ) (g : AffQ → ℝ) : ℝ :=
  (1 / ((F n).card : ℝ)) * ∑ h ∈ F n, g (h * yShift n)

private lemma lamN_add (n : ℕ) (g h : AffQ → ℝ) :
    lamN n (g + h) = lamN n g + lamN n h := by
  unfold lamN
  simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]

private lemma lamN_smul (n : ℕ) (c : ℝ) (g : AffQ → ℝ) :
    lamN n (c • g) = c * lamN n g := by
  unfold lamN
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma lamN_nonneg (n : ℕ) {g : AffQ → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ lamN n g := by
  unfold lamN
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ => hg (h * yShift n))

private lemma lamN_one (n : ℕ) : lamN n (1 : AffQ → ℝ) = 1 := by
  unfold lamN
  have hpos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (card_F_pos n)
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, one_div]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma lamN_f (n : ℕ) : lamN n f = 1 := by
  unfold lamN
  have hpos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (card_F_pos n)
  have hsum : ∑ h ∈ F n, f (h * yShift n) = ((F n).card : ℝ) := by
    calc
      ∑ h ∈ F n, f (h * yShift n) = ∑ _h ∈ F n, (1 : ℝ) :=
        Finset.sum_congr rfl fun h hh => f_mul_yShift hh
      _ = ((F n).card : ℝ) := by simp
  rw [hsum, one_div]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma abs_lamN_le (n : ℕ) {g : AffQ → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |lamN n g| ≤ C := by
  unfold lamN
  have hpos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (card_F_pos n)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ((F n).card : ℝ))]
  calc
    (1 / ((F n).card : ℝ)) * |∑ h ∈ F n, g (h * yShift n)|
        ≤ (1 / ((F n).card : ℝ)) * ∑ h ∈ F n, |g (h * yShift n)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / ((F n).card : ℝ)) * ∑ _h ∈ F n, C := by
          gcongr with h
          exact hC (h * yShift n)
    _ = C := by
          rw [Finset.sum_const, nsmul_eq_mul, one_div, ← mul_assoc,
            inv_mul_cancel₀ (ne_of_gt hpos), one_mul]

private lemma frac_bad_le (n : ℕ) (a : AffQ)
    (h2K : 2 * a.k.natAbs ≤ n + 1)
    (h2B_aux : 2 * a.d.num.natAbs ≤ n + 1) :
    (((F n).card - (Good n a).card : ℕ) : ℝ) / ((F n).card : ℝ) ≤
      (2 * (a.d.num.natAbs : ℝ) + 2 * (a.k.natAbs : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
  have h2B_D : 2 * a.d.num.natAbs ≤ D n := le_trans h2B_aux (le_D n)
  have h2B : 2 * (a.d.num.natAbs * D n) ≤ M n := by
    calc
      2 * (a.d.num.natAbs * D n) = (2 * a.d.num.natAbs) * D n := by ring
      _ ≤ D n * D n := Nat.mul_le_mul_right (D n) h2B_D
      _ = M n := rfl
  have hcard_good : (Good n a).card =
      (M n - 2 * (a.d.num.natAbs * D n)) * (n + 1 - 2 * a.k.natAbs) := by
    unfold Good
    rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico]
    congr 1 <;> omega
  have hgood_le : (Good n a).card ≤ (F n).card := by
    rw [hcard_good, card_F]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  set dR : ℝ := (D n : ℝ)
  set mR : ℝ := (M n : ℝ)
  set nR : ℝ := ((n + 1 : ℕ) : ℝ)
  set u : ℝ := 2 * (a.d.num.natAbs : ℝ)
  set v : ℝ := 2 * (a.k.natAbs : ℝ)
  have hdR_pos : 0 < dR := Nat.cast_pos.mpr (D_pos n)
  have hmR_pos : 0 < mR := Nat.cast_pos.mpr (M_pos n)
  have hnR_pos : 0 < nR := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hnR_le_dR : nR ≤ dR := Nat.cast_le.mpr (le_D n)
  have hmR_eq : mR = dR * dR := by simp [mR, dR, M]
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hF_cast : ((F n).card : ℝ) = mR * nR := by
    rw [card_F, Nat.cast_mul]
  have hGood_cast : ((Good n a).card : ℝ) = (mR - u * dR) * (nR - v) := by
    rw [hcard_good, Nat.cast_mul, Nat.cast_sub h2B, Nat.cast_sub h2K]
    have h1 : ((2 * (a.d.num.natAbs * D n) : ℕ) : ℝ) = u * dR := by
      simp [u, dR]; ring
    have h2 : ((2 * a.k.natAbs : ℕ) : ℝ) = v := by
      simp [v]
    rw [h1, h2]
  have hstep1 : (((F n).card - (Good n a).card : ℕ) : ℝ) / ((F n).card : ℝ) =
      (mR * nR - (mR - u * dR) * (nR - v)) / (mR * nR) := by
    rw [Nat.cast_sub hgood_le, hF_cast, hGood_cast]
  have hstep2 : (mR * nR - (mR - u * dR) * (nR - v)) / (mR * nR) ≤
      (u * dR * nR + v * mR) / (mR * nR) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hmR_pos hnR_pos))
    have huvd : 0 ≤ u * dR * v := mul_nonneg (mul_nonneg hu0 (le_of_lt hdR_pos)) hv0
    linarith
  have hstep3 : (u * dR * nR + v * mR) / (mR * nR) = u / dR + v / nR := by
    rw [hmR_eq]
    have hdR_ne : dR ≠ 0 := ne_of_gt hdR_pos
    have hnR_ne : nR ≠ 0 := ne_of_gt hnR_pos
    field_simp [hdR_ne, hnR_ne]
  have hstep4 : u / dR + v / nR ≤ (u + v) / nR := by
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left hu0 hnR_pos hnR_le_dR) le_rfl
  calc
    (((F n).card - (Good n a).card : ℕ) : ℝ) / ((F n).card : ℝ)
        = (mR * nR - (mR - u * dR) * (nR - v)) / (mR * nR) := hstep1
    _ ≤ (u * dR * nR + v * mR) / (mR * nR) := hstep2
    _ = u / dR + v / nR := hstep3
    _ ≤ (u + v) / nR := hstep4

private lemma tendsto_lamN_left_diff (a : AffQ) {g : AffQ → ℝ} (hg : Bdd g) :
    Tendsto (fun n => lamN n (fun x => g (a * x)) - lamN n g) atTop (𝓝 0) := by
  rcases hg with ⟨C, hC⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 1)
  let N₀ : ℕ := max a.d.den (max (2 * a.k.natAbs) (2 * a.d.num.natAbs))
  let Kconst : ℝ := 2 * C * (2 * (a.d.num.natAbs : ℝ) + 2 * (a.k.natAbs : ℝ))
  have hbound : ∀ n ≥ N₀,
      |lamN n (fun x => g (a * x)) - lamN n g| ≤ Kconst / ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hden : a.d.den ≤ n + 1 := by omega
    have h2K : 2 * a.k.natAbs ≤ n + 1 := by omega
    have h2B_aux : 2 * a.d.num.natAbs ≤ n + 1 := by omega
    let H : AffQ → ℝ := fun x => g (x * yShift n)
    let S₁ : Finset AffQ := (F n).image (a * ·)
    let S₂ : Finset AffQ := F n
    have hsum1 : ∑ h ∈ F n, g (a * (h * yShift n)) = ∑ h ∈ S₁, H h := by
      rw [Finset.sum_image (fun x _ y _ hxy => mul_right_injective a hxy)]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp [H]
      rw [mul_assoc]
    have hdiff_sum : ∑ h ∈ S₁, H h - ∑ h ∈ S₂, H h =
        ∑ h ∈ S₁ \ S₂, H h - ∑ h ∈ S₂ \ S₁, H h := by
      have h1 : ∑ h ∈ S₁ \ S₂, H h + ∑ h ∈ S₁ ∩ S₂, H h = ∑ h ∈ S₁, H h := by
        have hs : S₁ \ (S₁ ∩ S₂) = S₁ \ S₂ := by ext x; simp
        rw [← hs]
        exact Finset.sum_sdiff Finset.inter_subset_left
      have h2 : ∑ h ∈ S₂ \ S₁, H h + ∑ h ∈ S₂ ∩ S₁, H h = ∑ h ∈ S₂, H h := by
        have hs : S₂ \ (S₂ ∩ S₁) = S₂ \ S₁ := by ext x; simp
        rw [← hs]
        exact Finset.sum_sdiff Finset.inter_subset_left
      rw [Finset.inter_comm] at h2
      linarith
    have hcards := card_sdiff_left_mul_le n a hden
    have habs_diff : |∑ h ∈ S₁, H h - ∑ h ∈ S₂, H h| ≤
        2 * C * (((F n).card - (Good n a).card : ℕ) : ℝ) := by
      rw [hdiff_sum]
      have hA : |∑ h ∈ S₁ \ S₂, H h| ≤ (((F n).card - (Good n a).card : ℕ) : ℝ) * C := by
        calc
          |∑ h ∈ S₁ \ S₂, H h| ≤ ∑ h ∈ S₁ \ S₂, |H h| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _h ∈ S₁ \ S₂, C := Finset.sum_le_sum fun h _ => hC (h * yShift n)
          _ = ((S₁ \ S₂).card : ℝ) * C := by simp
          _ ≤ (((F n).card - (Good n a).card : ℕ) : ℝ) * C := by
            gcongr
            exact_mod_cast hcards.1
      have hB : |∑ h ∈ S₂ \ S₁, H h| ≤ (((F n).card - (Good n a).card : ℕ) : ℝ) * C := by
        calc
          |∑ h ∈ S₂ \ S₁, H h| ≤ ∑ h ∈ S₂ \ S₁, |H h| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _h ∈ S₂ \ S₁, C := Finset.sum_le_sum fun h _ => hC (h * yShift n)
          _ = ((S₂ \ S₁).card : ℝ) * C := by simp
          _ ≤ (((F n).card - (Good n a).card : ℕ) : ℝ) * C := by
            gcongr
            exact_mod_cast hcards.2
      calc
        |∑ h ∈ S₁ \ S₂, H h - ∑ h ∈ S₂ \ S₁, H h|
            ≤ |∑ h ∈ S₁ \ S₂, H h| + |∑ h ∈ S₂ \ S₁, H h| := abs_sub _ _
        _ ≤ (((F n).card - (Good n a).card : ℕ) : ℝ) * C +
              (((F n).card - (Good n a).card : ℕ) : ℝ) * C := add_le_add hA hB
        _ = 2 * C * (((F n).card - (Good n a).card : ℕ) : ℝ) := by ring
    have hFpos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (card_F_pos n)
    have hfrac := frac_bad_le n a h2K h2B_aux
    have hlam_eq : lamN n (fun x => g (a * x)) - lamN n g =
        (1 / ((F n).card : ℝ)) * (∑ h ∈ S₁, H h - ∑ h ∈ S₂, H h) := by
      unfold lamN
      rw [hsum1, ← mul_sub]
    rw [hlam_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((F n).card : ℝ))]
    calc
      (1 / ((F n).card : ℝ)) * |∑ h ∈ S₁, H h - ∑ h ∈ S₂, H h|
          ≤ (1 / ((F n).card : ℝ)) * (2 * C * (((F n).card - (Good n a).card : ℕ) : ℝ)) := by
            gcongr
      _ = 2 * C * ((((F n).card - (Good n a).card : ℕ) : ℝ) / ((F n).card : ℝ)) := by ring
      _ ≤ 2 * C * ((2 * (a.d.num.natAbs : ℝ) + 2 * (a.k.natAbs : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by
            gcongr
      _ = Kconst / ((n + 1 : ℕ) : ℝ) := by
            dsimp [Kconst]; ring
  have hzero : Tendsto (fun n : ℕ => Kconst / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Nat.cast_add, Nat.cast_one] using hnat
    simpa [div_eq_mul_inv] using h1.const_mul Kconst
  refine squeeze_zero_norm' ?_ hzero
  rw [eventually_atTop]
  exact ⟨N₀, fun n hn => by simpa [Real.norm_eq_abs] using hbound n hn⟩

private noncomputable def lam (g : AffQ → ℝ) : ℝ :=
  limUnder (Filter.hyperfilter ℕ) (fun n => lamN n g)

private lemma tendsto_lam {g : AffQ → ℝ} (hg : Bdd g) :
    Tendsto (fun n => lamN n g) (Filter.hyperfilter ℕ) (𝓝 (lam g)) := by
  rcases hg with ⟨C, hC⟩
  have hmem : ∀ n, lamN n g ∈ Set.Icc (-C) C := fun n => abs_le.mp (abs_lamN_le n hC)
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hle : ((U.map (fun n => lamN n g) : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall hmem
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (fun n => lamN n g)) hle
  have hLim : Tendsto (fun n => lamN n g) (Filter.hyperfilter ℕ) (𝓝 L) := by
    simpa [U, Ultrafilter.coe_map, Filter.Tendsto] using hL
  exact tendsto_nhds_limUnder ⟨L, hLim⟩

private lemma lam_isMean : IsMean lam := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    have h1 := tendsto_lam hg
    have h2 := tendsto_lam hh
    have hgh : Bdd (g + h) := by
      rcases hg with ⟨C₁, hC₁⟩
      rcases hh with ⟨C₂, hC₂⟩
      refine ⟨C₁ + C₂, fun x => (abs_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩
    have h3 := tendsto_lam hgh
    have hsum : Tendsto (fun n => lamN n (g + h)) (Filter.hyperfilter ℕ) (𝓝 (lam g + lam h)) := by
      simpa only [lamN_add] using h1.add h2
    exact tendsto_nhds_unique h3 hsum
  · intro c g hg
    have h1 := tendsto_lam hg
    have hcg : Bdd (c • g) := by
      rcases hg with ⟨C, hC⟩
      refine ⟨|c| * C, fun x => ?_⟩
      change |c * g x| ≤ |c| * C
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)
    have h2 := tendsto_lam hcg
    have hsmul : Tendsto (fun n => lamN n (c • g)) (Filter.hyperfilter ℕ) (𝓝 (c * lam g)) := by
      simpa only [lamN_smul] using h1.const_mul c
    exact tendsto_nhds_unique h2 hsmul
  · intro g hg hnonneg
    exact ge_of_tendsto (tendsto_lam hg) (Eventually.of_forall fun n => lamN_nonneg n hnonneg)
  · have h1 := tendsto_lam bdd_one
    have hconst : Tendsto (fun n => lamN n (1 : AffQ → ℝ)) (Filter.hyperfilter ℕ) (𝓝 1) := by
      simpa only [lamN_one] using tendsto_const_nhds
    exact tendsto_nhds_unique h1 hconst

private lemma lam_isLeftInv : IsLeftInv lam := by
  intro a g hg
  have h1 := tendsto_lam (bdd_comp_mul_left hg a)
  have h2 := tendsto_lam hg
  have hsub := h1.sub h2
  have hle : (Filter.hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  have h0 : Tendsto (fun n => lamN n (fun x => g (a * x)) - lamN n g)
      (Filter.hyperfilter ℕ) (𝓝 0) :=
    (tendsto_lamN_left_diff a hg).mono_left hle
  have heq : lam (fun x => g (a * x)) - lam g = 0 := tendsto_nhds_unique hsub h0
  linarith

private lemma lam_f : lam f = 1 := by
  have h1 := tendsto_lam f_bdd
  have hconst : Tendsto (fun n => lamN n f) (Filter.hyperfilter ℕ) (𝓝 1) := by
    simpa only [lamN_f] using tendsto_const_nhds
  exact tendsto_nhds_unique h1 hconst

/-! ### Step 6: Point-mass mean `μ` and final contradiction -/

private def evalOne (g : AffQ → ℝ) : ℝ := g 1

private lemma evalOne_isMean : IsMean evalOne := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h _ _; rfl
  · intro c g _; rfl
  · intro g _ hg; exact hg 1
  · rfl

private lemma phi_evalOne : Phi f lam evalOne = 1 := by
  unfold Phi evalOne
  have h : (fun y : AffQ => f (1 * y)) = f := by
    ext y
    rw [one_mul]
  rw [h, lam_f]

private lemma refute_main : ¬ (type_of% @OMA.S_mo_86468.main) := by
  intro hmain
  obtain ⟨ρ, hρ_mean, hρ_right, hρ_max⟩ :=
    hmain AffQ ⟨lam, lam_isMean, lam_isLeftInv⟩ f f_bdd lam lam_isMean lam_isLeftInv
  have hle : Phi f lam evalOne ≤ Phi f lam ρ := hρ_max evalOne evalOne_isMean
  rw [phi_evalOne, phi_right_inv lam_isMean hρ_mean hρ_right] at hle
  linarith

end Mo86468Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86468.main) :=
  Mo86468Disproof.refute_main
