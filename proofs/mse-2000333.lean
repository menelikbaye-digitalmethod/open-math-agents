import OMAStatements.S_mse_2000333

open scoped Classical

namespace MSE2000333

/-! ### Section 1: Rickard's bounded-sequence group A -/

private abbrev S2 := Zsqrtd 2

private lemma s2_zsmul_re (c : ℤ) (x : S2) : (c • x).re = c * x.re := by simp

private lemma s2_zsmul_im (c : ℤ) (x : S2) : (c • x).im = c * x.im := by simp

private lemma s2_zsmul_eq_zero {c : ℤ} {x : S2} (hc : c ≠ 0) (h : c • x = 0) : x = 0 := by
  have h1 := congr_arg Zsqrtd.re h
  have h2 := congr_arg Zsqrtd.im h
  simp only [s2_zsmul_re, s2_zsmul_im] at h1 h2
  ext <;> simp_all

private lemma sq_eq_two_mul_sq_zero {a b : ℤ} (h : a ^ 2 = 2 * b ^ 2) : a = 0 ∧ b = 0 :=
  @Zsqrtd.divides_sq_eq_zero_z 2 ⟨fun n h => by
    rcases Nat.lt_or_ge n 2 with h1 | h1 <;> nlinarith⟩ a b (by push_cast; linarith)

private lemma sq_ne_two_pow_odd (d : ℤ) (k : ℕ) : d ^ 2 ≠ 2 ^ (2 * k + 1) := by
  intro h
  have h' : d ^ 2 = 2 * (2 ^ k : ℤ) ^ 2 := by
    rw [h, pow_succ, ← pow_mul, mul_comm 2 k, pow_mul]
    ring
  have ⟨_, h2⟩ := sq_eq_two_mul_sq_zero h'
  exact absurd h2 (by positivity)

private noncomputable def toReal : S2 →+* ℝ := Zsqrtd.lift ⟨√2, by norm_num⟩

private noncomputable def toRealConj : S2 →+* ℝ := Zsqrtd.lift ⟨-√2, by norm_num⟩

private lemma toReal_injective : Function.Injective toReal :=
  Zsqrtd.lift_injective _ fun n h => by rcases Int.lt_or_le n.natAbs 2 with h1 | h1 <;> nlinarith [Int.natAbs_mul_self' n]

private lemma sqrt_two_bounds : (1 : ℝ) < √2 ∧ √2 < 3 / 2 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private def uUnit : S2 := ⟨-1, 1⟩
private def uUnitInv : S2 := ⟨1, 1⟩

private lemma uUnit_mul_inv : uUnit * uUnitInv = 1 := by
  ext <;> decide

private lemma toReal_uUnit_pos : (0 : ℝ) < toReal uUnit ∧ toReal uUnit < 1 / 2 := by
  simp [toReal, uUnit]
  constructor <;> linarith [sqrt_two_bounds]

private lemma abs_toReal_uUnit_pow_le (j : ℕ) :
    |toReal (uUnit ^ j)| ≤ (1 / 2 : ℝ) ^ j := by
  rw [map_pow, abs_pow, abs_of_pos toReal_uUnit_pos.1]
  exact pow_le_pow_left₀ toReal_uUnit_pos.1.le toReal_uUnit_pos.2.le j

private lemma abs_toRealConj_uUnit_gt_two : (2 : ℝ) < |toRealConj uUnit| := by
  have h : toRealConj uUnit = -1 - √2 := by simp [toRealConj, uUnit]; ring
  rw [h, abs_of_neg (by linarith [sqrt_two_bounds])]
  linarith [sqrt_two_bounds]

private lemma two_pow_le_abs_toRealConj_uUnit_pow (j : ℕ) :
    (2 : ℝ) ^ j ≤ |toRealConj (uUnit ^ j)| := by
  rw [map_pow, abs_pow]
  exact pow_le_pow_left₀ (by norm_num) (le_of_lt abs_toRealConj_uUnit_gt_two) j

private lemma exists_small_div_pow_two (ψ : S2 →+ S2) (hψ : ψ ≠ 0) (R : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ z : S2, |toReal ((2 ^ R : ℤ) • z)| < ε ∧ ψ ((2 ^ R : ℤ) • z) ≠ 0 := by
  have h2Rpos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hε h2Rpos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hlt : (2 : ℝ) ^ R * (1 / 2 : ℝ) ^ j < ε := by
    rwa [lt_div_iff₀' h2Rpos] at hj
  have hne : ψ (uUnit ^ j) ≠ 0 ∨ ψ (uUnit ^ (j + 1)) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hψ
    refine AddMonoidHom.ext fun x => ?_
    have hx : x = ((uUnitInv ^ j * x).re + (uUnitInv ^ j * x).im) • (uUnit ^ j) +
        (uUnitInv ^ j * x).im • (uUnit ^ (j + 1)) := by
      set w := uUnitInv ^ j * x
      have hw : w = (w.re + w.im) • (1 : S2) + w.im • uUnit := by
        ext
        · change w.re = ((w.re + w.im) • (1 : S2)).re + (w.im • uUnit).re
          rw [s2_zsmul_re, s2_zsmul_re]; simp [uUnit]
        · change w.im = ((w.re + w.im) • (1 : S2)).im + (w.im • uUnit).im
          rw [s2_zsmul_im, s2_zsmul_im]; simp [uUnit]
      calc x = 1 * x := (one_mul x).symm
        _ = (uUnit * uUnitInv) ^ j * x := by rw [uUnit_mul_inv, one_pow]
        _ = uUnit ^ j * (uUnitInv ^ j * x) := by rw [mul_pow, mul_assoc]
        _ = uUnit ^ j * ((w.re + w.im) • (1 : S2) + w.im • uUnit) := by rw [← hw]
        _ = (w.re + w.im) • (uUnit ^ j) + w.im • (uUnit ^ (j + 1)) := by
            rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
    rw [hx, map_add, map_zsmul, map_zsmul, hboth.1, hboth.2]
    simp
  have hcheck : ∀ z : S2, ψ z ≠ 0 → |toReal z| ≤ (1 / 2 : ℝ) ^ j →
      |toReal ((2 ^ R : ℤ) • z)| < ε ∧ ψ ((2 ^ R : ℤ) • z) ≠ 0 := by
    intro z hzp hzb
    constructor
    · rw [zsmul_eq_mul, map_mul, abs_mul]
      have h2eq : |toReal ((2 ^ R : ℤ) : S2)| = (2 : ℝ) ^ R := by
        rw [map_intCast, Int.cast_pow, Int.cast_ofNat, abs_of_pos h2Rpos]
      rw [h2eq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hzb (le_of_lt h2Rpos)) hlt
    · rw [map_zsmul]
      intro hz0
      exact hzp (s2_zsmul_eq_zero (by positivity : (2 ^ R : ℤ) ≠ 0) hz0)
  rcases hne with h1 | h2
  · exact ⟨uUnit ^ j, hcheck _ h1 (abs_toReal_uUnit_pow_le j)⟩
  · refine ⟨uUnit ^ (j + 1), hcheck _ h2 ?_⟩
    exact le_trans (abs_toReal_uUnit_pow_le (j + 1))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j))

private def RapidSubgroup : AddSubgroup (ℕ → S2) where
  carrier := { f | ∃ C : ℝ, ∀ n : ℕ, |toReal (f n)| ≤ C * (1 / 2 : ℝ) ^ n }
  add_mem' := by
    rintro f g ⟨Cf, hf⟩ ⟨Cg, hg⟩
    refine ⟨Cf + Cg, fun n => ?_⟩
    calc |toReal (f n + g n)| = |toReal (f n) + toReal (g n)| := by rw [map_add]
      _ ≤ |toReal (f n)| + |toReal (g n)| := abs_add_le _ _
      _ ≤ Cf * (1 / 2 : ℝ) ^ n + Cg * (1 / 2 : ℝ) ^ n := add_le_add (hf n) (hg n)
      _ = (Cf + Cg) * (1 / 2 : ℝ) ^ n := by ring
  zero_mem' := ⟨0, fun n => by simp⟩
  neg_mem' := by
    rintro f ⟨Cf, hf⟩
    refine ⟨Cf, fun n => ?_⟩
    simpa [map_neg, abs_neg] using hf n

private def singleSeq (n : ℕ) (x : S2) : ℕ → S2 := fun m => if m = n then x else 0

private def rapidSingle (n : ℕ) : S2 →+ RapidSubgroup where
  toFun x := ⟨singleSeq n x, ⟨|toReal x| * 2 ^ n, fun m => by
    unfold singleSeq
    split_ifs with h
    · subst h
      rw [mul_assoc, ← mul_pow]
      norm_num
    · rw [map_zero, abs_zero]
      positivity⟩⟩
  map_zero' := Subtype.ext (funext fun m => by simp [singleSeq])
  map_add' x y := Subtype.ext (funext fun m => by
    change singleSeq n (x + y) m = singleSeq n x m + singleSeq n y m
    unfold singleSeq; split_ifs <;> simp)

private def zBound (z : S2) : ℕ := z.re.natAbs + z.im.natAbs + 1

private lemma not_two_pow_zsmul_of_ge_zBound {z w : S2} (hz : z ≠ 0) {r : ℕ}
    (hr : zBound z ≤ r) : (2 ^ r : ℤ) • w ≠ z := by
  intro heq
  have hre : (2 ^ r : ℤ) * w.re = z.re := by rw [← s2_zsmul_re, heq]
  have him : (2 ^ r : ℤ) * w.im = z.im := by rw [← s2_zsmul_im, heq]
  have h2r_gt_re : z.re.natAbs < 2 ^ r :=
    lt_of_lt_of_le (lt_of_le_of_lt (by unfold zBound; omega) (Nat.lt_two_pow_self))
      (Nat.pow_le_pow_right (by norm_num) hr)
  have h2r_gt_im : z.im.natAbs < 2 ^ r :=
    lt_of_lt_of_le (lt_of_le_of_lt (by unfold zBound; omega) (Nat.lt_two_pow_self))
      (Nat.pow_le_pow_right (by norm_num) hr)
  have hre0 : z.re = 0 := by
    by_contra hne
    have hdvd : 2 ^ r ∣ z.re.natAbs := ⟨w.re.natAbs, by
      have := congr_arg Int.natAbs hre
      simpa [Int.natAbs_mul] using this.symm⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd
    omega
  have him0 : z.im = 0 := by
    by_contra hne
    have hdvd : 2 ^ r ∣ z.im.natAbs := ⟨w.im.natAbs, by
      have := congr_arg Int.natAbs him
      simpa [Int.natAbs_mul] using this.symm⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd
    omega
  exact hz (by ext <;> assumption)

private lemma s2_countable : Countable S2 :=
  Function.Injective.countable (f := fun x : S2 => (x.re, x.im)) fun x y h => by
    ext
    · exact congr_arg Prod.fst h
    · exact congr_arg Prod.snd h

private lemma rapid_hom_eventually_zero (φ : RapidSubgroup →+ S2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : S2, φ (rapidSingle n x) = 0 := by
  by_contra h
  push Not at h
  have hstep : ∀ K : ℕ, ∃ n ≥ K, φ.comp (rapidSingle n) ≠ 0 := by
    intro K
    obtain ⟨n, hn, x, hx⟩ := h K
    exact ⟨n, hn, fun h0 => hx (by simpa using congr_arg (fun f => f x) h0)⟩
  let idx : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    (fun _ prev => Classical.choose (hstep (prev + 1)))
  have hidx_mono : ∀ k, idx k < idx (k + 1) := fun k => by
    have hspec := Classical.choose_spec (hstep (idx k + 1))
    exact Nat.lt_of_succ_le hspec.1
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ hidx_mono
  have hidx_ne : ∀ k, φ.comp (rapidSingle (idx k)) ≠ 0 := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ k => exact (Classical.choose_spec (hstep (idx k + 1))).2
  let pick (k R : ℕ) : S2 :=
    Classical.choose (exists_small_div_pow_two (φ.comp (rapidSingle (idx k))) (hidx_ne k) R
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ idx k))
  have hpick_spec : ∀ k R,
      |toReal ((2 ^ R : ℤ) • pick k R)| < (1 / 2 : ℝ) ^ idx k ∧
      φ (rapidSingle (idx k) ((2 ^ R : ℤ) • pick k R)) ≠ 0 :=
    fun k R => Classical.choose_spec (exists_small_div_pow_two
      (φ.comp (rapidSingle (idx k))) (hidx_ne k) R (by positivity))
  let Rseq : ℕ → ℕ := Nat.rec 0 fun k prev =>
    max prev (zBound (φ (rapidSingle (idx k) ((2 ^ prev : ℤ) • pick k prev)))) + 1
  have hR_succ : ∀ k,
      Rseq (k + 1) = max (Rseq k) (zBound (φ (rapidSingle (idx k) ((2 ^ Rseq k : ℤ) • pick k (Rseq k))))) + 1 :=
    fun _ => rfl
  have hR_mono : Monotone Rseq := monotone_nat_of_le_succ fun k => by
    rw [hR_succ k]; omega
  have hR_bound : ∀ k,
      zBound (φ (rapidSingle (idx k) ((2 ^ Rseq k : ℤ) • pick k (Rseq k)))) ≤ Rseq (k + 1) := by
    intro k; rw [hR_succ k]; omega
  let zseq (k : ℕ) : S2 := pick k (Rseq k)
  let yseq (k : ℕ) : S2 := (2 ^ Rseq k : ℤ) • zseq k
  have hy_small : ∀ k, |toReal (yseq k)| < (1 / 2 : ℝ) ^ idx k :=
    fun k => (hpick_spec k (Rseq k)).1
  have hy_ne : ∀ k, φ (rapidSingle (idx k) (yseq k)) ≠ 0 :=
    fun k => (hpick_spec k (Rseq k)).2
  let : ∀ m : ℕ, Decidable (∃ k, idx k = m) := fun _ => Classical.propDecidable _
  let mkSeq (s : ℕ → Bool) : RapidSubgroup :=
    ⟨fun m => if hm : ∃ k, idx k = m then
        if s (Classical.choose hm) then yseq (Classical.choose hm) else 0
      else 0,
     ⟨1, fun m => by
        dsimp only
        rw [one_mul]
        by_cases hm : ∃ k, idx k = m
        · rw [dif_pos hm]
          have hkm := Classical.choose_spec hm
          split_ifs
          · simpa [hkm] using le_of_lt (hy_small (Classical.choose hm))
          · rw [map_zero, abs_zero]; positivity
        · rw [dif_neg hm, map_zero, abs_zero]; positivity⟩⟩
  have hnot_inj : ¬ Function.Injective (fun s : ℕ → Bool => φ (mkSeq s)) := by
    intro hinj
    have : Countable S2 := s2_countable
    have hcount : Countable (ℕ → Bool) := Function.Injective.countable hinj
    have hcard : Cardinal.mk (ℕ → Bool) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hlt : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) := by
      have h1 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
        rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
        simp [Cardinal.two_power_aleph0]
      rw [h1]
      exact Cardinal.aleph0_lt_continuum
    exact not_lt_of_ge hcard hlt
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨s₁, s₂, hφeq, hsne⟩ := hnot_inj
  have hex : ∃ k, s₁ k ≠ s₂ k := Function.ne_iff.mp hsne
  let k₀ := Nat.find hex
  have hk₀_ne : s₁ k₀ ≠ s₂ k₀ := Nat.find_spec hex
  have hk₀_min : ∀ j < k₀, s₁ j = s₂ j := fun j hj => not_not.mp (Nat.find_min hex hj)
  let sgn : ℤ := if s₁ k₀ then 1 else -1
  have hsgn_mul : ∀ x : S2,
      (if s₁ k₀ then x else 0) - (if s₂ k₀ then x else 0) = sgn • x := by
    intro x
    cases h1 : s₁ k₀ <;> cases h2 : s₂ k₀ <;> simp_all [sgn]
  let diffCoeff (k : ℕ) : ℤ := (if s₁ k then 1 else 0) - (if s₂ k then 1 else 0)
  have hdiffCoeff_abs : ∀ k, |(diffCoeff k : ℝ)| ≤ 1 := by
    intro k; dsimp only [diffCoeff]; cases s₁ k <;> cases s₂ k <;> norm_num
  have hdiffCoeff_smul : ∀ k (x : S2),
      (if s₁ k then x else 0) - (if s₂ k then x else 0) = diffCoeff k • x := by
    intro k x; dsimp only [diffCoeff]; cases s₁ k <;> cases s₂ k <;> simp
  let dSeq : RapidSubgroup :=
    ⟨fun m => if hm : ∃ k, idx k = m then
        let k := Classical.choose hm
        if hk : k₀ < k then
          let r := Rseq k - Rseq (k₀ + 1)
          diffCoeff k • ((2 ^ r : ℤ) • zseq k)
        else 0
      else 0,
     ⟨1, fun m => by
        dsimp only
        rw [one_mul]
        by_cases hm : ∃ k, idx k = m
        · simp only [hm, ↓reduceDIte]
          set k := Classical.choose hm
          have hkm : idx k = m := Classical.choose_spec hm
          by_cases hk : k₀ < k
          · simp only [hk, ↓reduceDIte]
            have hRle : Rseq (k₀ + 1) ≤ Rseq k := hR_mono (Nat.succ_le_of_lt hk)
            set r := Rseq k - Rseq (k₀ + 1)
            have hsub : r + Rseq (k₀ + 1) = Rseq k := Nat.sub_add_cancel hRle
            have h2le : (1 : ℝ) ≤ (2 : ℝ) ^ Rseq (k₀ + 1) := one_le_pow₀ (by norm_num)
            have htoReal_pow : ∀ n : ℕ, |toReal ((2 ^ n : ℤ) • zseq k)| =
                (2 : ℝ) ^ n * |toReal (zseq k)| := fun n => by
              rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_pow, Int.cast_ofNat, abs_mul,
                abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
            have hprod : (2 : ℝ) ^ Rseq (k₀ + 1) * |toReal ((2 ^ r : ℤ) • zseq k)| =
                |toReal (yseq k)| := by
              change (2 : ℝ) ^ Rseq (k₀ + 1) * |toReal ((2 ^ r : ℤ) • zseq k)| =
                |toReal ((2 ^ Rseq k : ℤ) • zseq k)|
              rw [htoReal_pow r, htoReal_pow (Rseq k), ← mul_assoc, ← pow_add, add_comm, hsub]
            have hsmall : |toReal ((2 ^ r : ℤ) • zseq k)| ≤ (1 / 2 : ℝ) ^ idx k := by
              have h1 : |toReal ((2 ^ r : ℤ) • zseq k)| ≤ |toReal (yseq k)| := by
                rw [← hprod]
                exact le_mul_of_one_le_left (abs_nonneg _) h2le
              exact le_trans h1 (le_of_lt (hy_small k))
            rw [zsmul_eq_mul, map_mul, map_intCast, abs_mul]
            calc |(diffCoeff k : ℝ)| * |toReal ((2 ^ r : ℤ) • zseq k)|
                ≤ 1 * (1 / 2 : ℝ) ^ idx k :=
                  mul_le_mul (hdiffCoeff_abs k) hsmall (abs_nonneg _) (by norm_num)
              _ = (1 / 2 : ℝ) ^ m := by rw [one_mul, hkm]
          · simp only [hk, ↓reduceDIte, map_zero, abs_zero]; positivity
        · simp only [hm, ↓reduceDIte, map_zero, abs_zero]; positivity⟩⟩
  have hdecomp : mkSeq s₁ - mkSeq s₂ =
      sgn • rapidSingle (idx k₀) (yseq k₀) + (2 ^ Rseq (k₀ + 1) : ℤ) • dSeq := by
    refine Subtype.ext (funext fun m => ?_)
    change (mkSeq s₁).1 m - (mkSeq s₂).1 m =
      sgn • singleSeq (idx k₀) (yseq k₀) m + (2 ^ Rseq (k₀ + 1) : ℤ) • dSeq.1 m
    by_cases hm : ∃ k, idx k = m
    · set k := Classical.choose hm
      have hkm : idx k = m := Classical.choose_spec hm
      have hmk1 : (mkSeq s₁).1 m = if s₁ k then yseq k else 0 := dif_pos hm
      have hmk2 : (mkSeq s₂).1 m = if s₂ k then yseq k else 0 := dif_pos hm
      have hd : dSeq.1 m = if hk : k₀ < k then
          diffCoeff k • ((2 ^ (Rseq k - Rseq (k₀ + 1)) : ℤ) • zseq k) else 0 := dif_pos hm
      rw [hmk1, hmk2, hd]
      rcases lt_trichotomy k k₀ with hlt | heq | hgt
      · have hne : m ≠ idx k₀ := by rw [← hkm]; exact ne_of_lt (hidx_strict hlt)
        have hnotgt : ¬ k₀ < k := not_lt_of_gt hlt
        simp [singleSeq, hne, hnotgt, hk₀_min k hlt]
      · have heqm : m = idx k₀ := by rw [← hkm, heq]
        have hnotgt : ¬ k₀ < k := by rw [heq]; exact lt_irrefl k₀
        rw [dif_neg hnotgt, smul_zero, add_zero, singleSeq, if_pos heqm, heq]
        exact hsgn_mul (yseq k₀)
      · have hne : m ≠ idx k₀ := by rw [← hkm]; exact ne_of_gt (hidx_strict hgt)
        have hRle : Rseq (k₀ + 1) ≤ Rseq k := hR_mono (Nat.succ_le_of_lt hgt)
        have hsub : Rseq (k₀ + 1) + (Rseq k - Rseq (k₀ + 1)) = Rseq k := Nat.add_sub_of_le hRle
        rw [singleSeq, if_neg hne, smul_zero, zero_add, dif_pos hgt,
          smul_comm (2 ^ Rseq (k₀ + 1) : ℤ) (diffCoeff k),
          ← mul_smul (2 ^ Rseq (k₀ + 1) : ℤ) (2 ^ (Rseq k - Rseq (k₀ + 1)) : ℤ),
          ← pow_add, hsub]
        exact hdiffCoeff_smul k (yseq k)
    · have hne : m ≠ idx k₀ := fun h => hm ⟨k₀, h.symm⟩
      have hmk1 : (mkSeq s₁).1 m = 0 := dif_neg hm
      have hmk2 : (mkSeq s₂).1 m = 0 := dif_neg hm
      have hd : dSeq.1 m = 0 := dif_neg hm
      rw [hmk1, hmk2, hd]
      simp [singleSeq, hne]
  have h0 : φ (mkSeq s₁ - mkSeq s₂) = 0 := by rw [map_sub, hφeq, sub_self]
  rw [hdecomp, map_add, map_zsmul φ sgn, map_zsmul φ (2 ^ Rseq (k₀ + 1) : ℤ)] at h0
  have hmul : (2 ^ Rseq (k₀ + 1) : ℤ) • ((-sgn) • φ dSeq) = φ (rapidSingle (idx k₀) (yseq k₀)) := by
    have hsgn2 : sgn * sgn = 1 := by unfold sgn; split_ifs <;> norm_num
    have h1 : sgn • φ (rapidSingle (idx k₀) (yseq k₀)) = -((2 ^ Rseq (k₀ + 1) : ℤ) • φ dSeq) :=
      eq_neg_of_add_eq_zero_left h0
    calc (2 ^ Rseq (k₀ + 1) : ℤ) • ((-sgn) • φ dSeq)
        = (-sgn) • ((2 ^ Rseq (k₀ + 1) : ℤ) • φ dSeq) := smul_comm _ _ _
      _ = sgn • (-((2 ^ Rseq (k₀ + 1) : ℤ) • φ dSeq)) := by rw [neg_smul, smul_neg]
      _ = sgn • (sgn • φ (rapidSingle (idx k₀) (yseq k₀))) := by rw [h1]
      _ = (sgn * sgn) • φ (rapidSingle (idx k₀) (yseq k₀)) := by rw [mul_smul]
      _ = φ (rapidSingle (idx k₀) (yseq k₀)) := by rw [hsgn2, one_zsmul]
  exact not_two_pow_zsmul_of_ge_zBound (hy_ne k₀) (hR_bound k₀) hmul

private def RickardSubmod : Submodule S2 (ℕ → S2) where
  carrier := { f | ∃ M : ℝ, ∀ n : ℕ, |toReal (f n)| ≤ M }
  add_mem' := by
    rintro f g ⟨Mf, hf⟩ ⟨Mg, hg⟩
    refine ⟨Mf + Mg, fun n => ?_⟩
    calc |toReal (f n + g n)| = |toReal (f n) + toReal (g n)| := by rw [map_add]
      _ ≤ |toReal (f n)| + |toReal (g n)| := abs_add_le _ _
      _ ≤ Mf + Mg := add_le_add (hf n) (hg n)
  zero_mem' := ⟨0, fun n => by simp⟩
  smul_mem' := by
    rintro r f ⟨M, hf⟩
    refine ⟨|toReal r| * max M 0, fun n => ?_⟩
    change |toReal (r * f n)| ≤ _
    rw [map_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (hf n) (le_max_left M 0)) (abs_nonneg _)

private abbrev RickardA : Type := ↥RickardSubmod

private def rickardSingle (n : ℕ) : S2 →+ RickardA where
  toFun x := ⟨singleSeq n x, ⟨|toReal x|, fun m => by
    unfold singleSeq; split_ifs <;> simp⟩⟩
  map_zero' := Subtype.ext (funext fun m => by simp [singleSeq])
  map_add' x y := Subtype.ext (funext fun m => by
    change singleSeq n (x + y) m = singleSeq n x m + singleSeq n y m
    unfold singleSeq; split_ifs <;> simp)

private def rapidToRickard : RapidSubgroup →+ RickardA where
  toFun f := ⟨f.1, by
    obtain ⟨C, hC⟩ := f.2
    refine ⟨max C 0, fun n => ?_⟩
    calc |toReal (f.1 n)| ≤ C * (1 / 2 : ℝ) ^ n := hC n
      _ ≤ max C 0 * 1 := mul_le_mul (le_max_left _ _)
          (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (le_max_right _ _)
      _ = max C 0 := mul_one _⟩
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)

private lemma geom_sum_half_le_two (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (n + 1)
  rw [h]
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hden : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hden]
  linarith

private lemma rickard_hom_zero_of_vanish_single (φ : RickardA →+ S2)
    (hvan : ∀ n x, φ (rickardSingle n x) = 0) : φ = 0 := by
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨M, hM⟩ := a.2
  have hM0 : ∀ n, |toReal (a.1 n)| ≤ max M 0 := fun n => le_trans (hM n) (le_max_left _ _)
  let Φ : RapidSubgroup →+ RickardA :=
    { toFun := fun c => ⟨fun n => a.1 n * ∑ k ∈ Finset.range (n + 1), c.1 k, by
        obtain ⟨C, hC⟩ := c.2
        refine ⟨max M 0 * (max C 0 * 2), fun n => ?_⟩
        rw [map_mul, abs_mul, map_sum]
        have hsum : |∑ k ∈ Finset.range (n + 1), toReal (c.1 k)| ≤ max C 0 * 2 := by
          calc |∑ k ∈ Finset.range (n + 1), toReal (c.1 k)|
              ≤ ∑ k ∈ Finset.range (n + 1), |toReal (c.1 k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range (n + 1), max C 0 * (1 / 2 : ℝ) ^ k :=
                Finset.sum_le_sum fun k _ => le_trans (hC k)
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            _ = max C 0 * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
            _ ≤ max C 0 * 2 := mul_le_mul_of_nonneg_left (geom_sum_half_le_two n) (le_max_right _ _)
        exact mul_le_mul (hM0 n) hsum (abs_nonneg _) (le_max_right _ _)⟩
      map_zero' := Subtype.ext (funext fun n => by simp)
      map_add' := fun c₁ c₂ => Subtype.ext (funext fun n => by
        change a.1 n * ∑ k ∈ Finset.range (n + 1), (c₁.1 k + c₂.1 k) =
          a.1 n * ∑ k ∈ Finset.range (n + 1), c₁.1 k + a.1 n * ∑ k ∈ Finset.range (n + 1), c₂.1 k
        rw [Finset.sum_add_distrib, mul_add]) }
  obtain ⟨N, hN⟩ := rapid_hom_eventually_zero (φ.comp Φ)
  have hdiff : a - Φ (rapidSingle N 1) = ∑ j ∈ Finset.range N, rickardSingle j (a.1 j) := by
    refine Subtype.ext (funext fun n => ?_)
    have hsum1 : ∑ k ∈ Finset.range (n + 1), singleSeq N (1 : S2) k = if N ≤ n then 1 else 0 := by
      unfold singleSeq
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
    have hsum2 : (∑ j ∈ Finset.range N, rickardSingle j (a.1 j)).1 n =
        if n < N then a.1 n else 0 := by
      have hcoe : (∑ j ∈ Finset.range N, rickardSingle j (a.1 j)).1 =
          ∑ j ∈ Finset.range N, (rickardSingle j (a.1 j)).1 :=
        map_sum (Submodule.subtype RickardSubmod) _ _
      rw [hcoe, Finset.sum_apply]
      change ∑ j ∈ Finset.range N, (if n = j then a.1 j else 0) = _
      simp only [eq_comm (a := n)]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
    change a.1 n - a.1 n * ∑ k ∈ Finset.range (n + 1), singleSeq N (1 : S2) k = _
    rw [hsum1, hsum2]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · omega
  have hφdiff : φ (a - Φ (rapidSingle N 1)) = 0 := by
    rw [hdiff, map_sum]
    exact Finset.sum_eq_zero fun j _ => hvan j (a.1 j)
  rw [map_sub] at hφdiff
  have hφN : φ (Φ (rapidSingle N 1)) = 0 := hN N le_rfl 1
  simp only [AddMonoidHom.zero_apply]
  rw [hφN, sub_zero] at hφdiff
  exact hφdiff

private lemma rickard_hom_finite_coords (φ : RickardA →+ S2) :
    ∃ N : ℕ, (∀ n ≥ N, ∀ x : S2, φ (rickardSingle n x) = 0) ∧
      ∀ a : RickardA, φ a = ∑ n ∈ Finset.range N, φ (rickardSingle n (a.1 n)) := by
  obtain ⟨N, hN⟩ := rapid_hom_eventually_zero (φ.comp rapidToRickard)
  have hvanN : ∀ n ≥ N, ∀ x : S2, φ (rickardSingle n x) = 0 := by
    intro n hn x
    have heq : rapidToRickard (rapidSingle n x) = rickardSingle n x :=
      Subtype.ext (funext fun _ => rfl)
    rw [← heq]
    exact hN n hn x
  refine ⟨N, hvanN, fun a => ?_⟩
  let ψ : RickardA →+ S2 :=
    { toFun := fun b => φ b - ∑ n ∈ Finset.range N, φ (rickardSingle n (b.1 n))
      map_zero' := by simp
      map_add' := fun b₁ b₂ => by
        simp only [map_add, Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        abel }
  have hψ0 : ψ = 0 := by
    apply rickard_hom_zero_of_vanish_single
    intro m x
    change φ (rickardSingle m x) -
      ∑ n ∈ Finset.range N, φ (rickardSingle n (singleSeq m x n)) = 0
    have hsum : ∑ n ∈ Finset.range N, φ (rickardSingle n (singleSeq m x n)) =
        if m < N then φ (rickardSingle m x) else 0 := by
      have hterm : ∀ n ∈ Finset.range N,
          φ (rickardSingle n (singleSeq m x n)) =
          if n = m then φ (rickardSingle m x) else 0 := by
        intro n _
        unfold singleSeq
        split_ifs with h
        · subst h; rfl
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_range]
    rw [hsum]
    split_ifs with hm
    · exact sub_self _
    · rw [sub_zero]
      exact hvanN m (Nat.le_of_not_lt hm) x
  have hψa : ψ a = 0 := by rw [hψ0]; rfl
  exact sub_eq_zero.mp hψa

private def IsS2Linear (θ : S2 →+ S2) : Prop :=
  ∀ r x : S2, θ (r * x) = r * θ x

private lemma isS2Linear_iff (θ : S2 →+ S2) :
    IsS2Linear θ ↔ θ ⟨0, 1⟩ = ⟨0, 1⟩ * θ 1 := by
  constructor
  · intro h
    simpa using h ⟨0, 1⟩ 1
  · intro h r x
    have hlin : ∀ z : S2, θ z = z * θ 1 := by
      intro z
      have hz : z = z.re • (1 : S2) + z.im • ⟨0, 1⟩ := by
        ext
        · change z.re = (z.re • (1 : S2)).re + (z.im • (⟨0, 1⟩ : S2)).re
          rw [s2_zsmul_re, s2_zsmul_re]; simp
        · change z.im = (z.re • (1 : S2)).im + (z.im • (⟨0, 1⟩ : S2)).im
          rw [s2_zsmul_im, s2_zsmul_im]; simp
      conv_lhs => rw [hz]
      rw [map_add, map_zsmul, map_zsmul, h, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← add_mul]
      congr 1
      ext
      · change ((z.re : S2) + (z.im : S2) * ⟨0, 1⟩).re = z.re
        simp
      · change ((z.re : S2) + (z.im : S2) * ⟨0, 1⟩).im = z.im
        simp
    rw [hlin (r * x), hlin x, mul_assoc]

private lemma not_s2linear_unbounded (θ : S2 →+ S2) (hθ : ¬ IsS2Linear θ)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ x : S2, |toReal x| < ε ∧ M < |toReal (θ x)| := by
  have hne : θ ⟨0, 1⟩ ≠ ⟨0, 1⟩ * θ 1 := fun h => hθ ((isS2Linear_iff θ).mpr h)
  set u₁ : ℝ := toReal (θ 1)
  set v₁ : ℝ := toReal (θ ⟨0, 1⟩)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hv_ne : v₁ ≠ Real.sqrt 2 * u₁ := by
    intro heq
    apply hne
    apply toReal_injective
    have h01 : toReal ⟨0, 1⟩ = Real.sqrt 2 := by
      change ((0 : ℤ) : ℝ) + (1 : ℤ) * Real.sqrt 2 = Real.sqrt 2
      simp
    rw [map_mul, h01]
    exact heq
  set α : ℝ := (u₁ * Real.sqrt 2 + v₁) / (2 * Real.sqrt 2)
  set γ : ℝ := (u₁ * Real.sqrt 2 - v₁) / (2 * Real.sqrt 2)
  have hγ_ne : γ ≠ 0 := by
    intro h0
    apply hv_ne
    have hnum : u₁ * Real.sqrt 2 - v₁ = 0 := (div_eq_zero_iff.mp h0).resolve_right (by positivity)
    linarith
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ_ne
  have hformula : ∀ x : S2, toReal (θ x) = α * toReal x + γ * toRealConj x := by
    intro x
    have hx : x = x.re • (1 : S2) + x.im • ⟨0, 1⟩ := by
      ext
      · change x.re = (x.re • (1 : S2)).re + (x.im • (⟨0, 1⟩ : S2)).re
        rw [s2_zsmul_re, s2_zsmul_re]; simp
      · change x.im = (x.re • (1 : S2)).im + (x.im • (⟨0, 1⟩ : S2)).im
        rw [s2_zsmul_im, s2_zsmul_im]; simp
    have hθx : toReal (θ x) = (x.re : ℝ) * u₁ + (x.im : ℝ) * v₁ := by
      conv_lhs => rw [hx]
      rw [map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul]
      simp [u₁, v₁]
    rw [hθx]
    simp only [toReal, toRealConj, Zsqrtd.lift_apply_apply, α, γ]
    field_simp [hsqrt_ne]
    ring
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((max M 0 + |α| + 1) / |γ|)
  let k := max k₁ k₂
  refine ⟨uUnit ^ k, ?_, ?_⟩
  · calc |toReal (uUnit ^ k)| ≤ (1 / 2 : ℝ) ^ k := abs_toReal_uUnit_pow_le k
      _ ≤ (1 / 2 : ℝ) ^ k₁ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
      _ < ε := hk₁
  · have htri : |γ| * |toRealConj (uUnit ^ k)| - |α| * |toReal (uUnit ^ k)| ≤
        |toReal (θ (uUnit ^ k))| := by
      rw [hformula, ← abs_mul, ← abs_mul]
      have := abs_sub_abs_le_abs_sub (γ * toRealConj (uUnit ^ k)) (-(α * toReal (uUnit ^ k)))
      simpa [sub_neg_eq_add, add_comm] using this
    have h1 : |α| * |toReal (uUnit ^ k)| ≤ |α| := by
      calc |α| * |toReal (uUnit ^ k)| ≤ |α| * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (abs_toReal_uUnit_pow_le k) (abs_nonneg _)
        _ ≤ |α| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (abs_nonneg _)
        _ = |α| := mul_one _
    have h2 : (max M 0 + |α| + 1) < |γ| * |toRealConj (uUnit ^ k)| := by
      have hk2 : (max M 0 + |α| + 1) / |γ| < (2 : ℝ) ^ k := by
        have hklt : (k₂ : ℝ) < (2 : ℝ) ^ k := by
          have : k₂ < 2 ^ k := lt_of_le_of_lt (le_max_right k₁ k₂) Nat.lt_two_pow_self
          exact_mod_cast this
        exact lt_trans hk₂ hklt
      have hmul := (div_lt_iff₀ hγ_pos).mp hk2
      calc max M 0 + |α| + 1 < (2 : ℝ) ^ k * |γ| := hmul
        _ = |γ| * (2 : ℝ) ^ k := mul_comm _ _
        _ ≤ |γ| * |toRealConj (uUnit ^ k)| :=
            mul_le_mul_of_nonneg_left (two_pow_le_abs_toRealConj_uUnit_pow k) (le_of_lt hγ_pos)
    linarith [le_max_left M 0]

private def rickardProj (m : ℕ) : RickardA →+ S2 :=
  (Pi.evalAddMonoidHom (fun _ : ℕ => S2) m).comp (Submodule.subtype RickardSubmod).toAddMonoidHom

private lemma eventually_s2linear (β : RickardA →+ RickardA) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      IsS2Linear ((rickardProj m).comp (β.comp (rickardSingle n))) := by
  let comp (m n : ℕ) : S2 →+ S2 := (rickardProj m).comp (β.comp (rickardSingle n))
  have hrow : ∀ m, ∃ N : ℕ, (∀ n ≥ N, comp m n = 0) ∧
      ∀ a : RickardA, (β a).1 m = ∑ n ∈ Finset.range N, comp m n (a.1 n) := by
    intro m
    obtain ⟨N, hvan, hsum⟩ := rickard_hom_finite_coords ((rickardProj m).comp β)
    refine ⟨N, fun n hn => AddMonoidHom.ext fun x => hvan n hn x, fun a => hsum a⟩
  let Nrow (m : ℕ) : ℕ := Classical.choose (hrow m)
  have hNrow_van : ∀ m n, Nrow m ≤ n → comp m n = 0 :=
    fun m => (Classical.choose_spec (hrow m)).1
  have hNrow_sum : ∀ m (a : RickardA),
      (β a).1 m = ∑ n ∈ Finset.range (Nrow m), comp m n (a.1 n) :=
    fun m => (Classical.choose_spec (hrow m)).2
  by_contra h
  push Not at h
  let step (B : ℕ) : ℕ × ℕ × ℕ :=
    let n := Classical.choose (h B)
    let m := Classical.choose (Classical.choose_spec (h B)).2
    (m, n, max B (max (n + 1) (Nrow m)))
  have hstep_n : ∀ B, B ≤ (step B).2.1 := fun B => (Classical.choose_spec (h B)).1
  have hstep_nonlin : ∀ B, ¬ IsS2Linear (comp (step B).1 (step B).2.1) :=
    fun B => Classical.choose_spec (Classical.choose_spec (h B)).2
  have hstep_B : ∀ B, B ≤ (step B).2.2 ∧ (step B).2.1 + 1 ≤ (step B).2.2 ∧
      Nrow (step B).1 ≤ (step B).2.2 := by
    intro B
    dsimp only [step]
    omega
  let seq : ℕ → ℕ × ℕ × ℕ := Nat.rec (step 0) (fun _ prev => step prev.2.2)
  let mseq (k : ℕ) : ℕ := (seq k).1
  let nseq (k : ℕ) : ℕ := (seq k).2.1
  let Bseq (k : ℕ) : ℕ := (seq k).2.2
  have hB_mono : Monotone Bseq := monotone_nat_of_le_succ fun k => (hstep_B (Bseq k)).1
  have hn_lt_B : ∀ k, nseq k < Bseq k := by
    intro k
    cases k with
    | zero => exact (hstep_B 0).2.1
    | succ k => exact (hstep_B (Bseq k)).2.1
  have hN_le_B : ∀ k, Nrow (mseq k) ≤ Bseq k := by
    intro k
    cases k with
    | zero => exact (hstep_B 0).2.2
    | succ k => exact (hstep_B (Bseq k)).2.2
  have hB_le_n : ∀ k, Bseq k ≤ nseq (k + 1) := fun k => hstep_n (Bseq k)
  have hn_strict : StrictMono nseq := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (hn_lt_B k) (hB_le_n k)
  have hN_le_n_of_lt : ∀ {j k}, j < k → Nrow (mseq j) ≤ nseq k := by
    intro j k hjk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    calc Nrow (mseq j) ≤ Bseq j := hN_le_B j
      _ ≤ Bseq (j + d) := hB_mono (Nat.le_add_right j d)
      _ ≤ nseq (j + d + 1) := hB_le_n (j + d)
  have hnonlin : ∀ k, ¬ IsS2Linear (comp (mseq k) (nseq k)) := by
    intro k
    cases k with
    | zero => exact hstep_nonlin 0
    | succ k => exact hstep_nonlin (Bseq k)
  have hn_lt_N : ∀ k, nseq k < Nrow (mseq k) := by
    intro k
    by_contra hge
    push Not at hge
    have h0 : comp (mseq k) (nseq k) = 0 := hNrow_van (mseq k) (nseq k) hge
    apply hnonlin k
    rw [h0]
    intro r x; simp
  let vals : ℕ → S2 := WellFounded.fix Nat.lt_wfRel.wf fun k ih =>
    let sk : S2 := ∑ j : Fin k, comp (mseq k) (nseq j.1) (ih j.1 j.2)
    Classical.choose (not_s2linear_unbounded (comp (mseq k) (nseq k)) (hnonlin k)
      (by norm_num : (0 : ℝ) < 1) ((k : ℝ) + |toReal sk|))
  have hvals_spec : ∀ k,
      |toReal (vals k)| < 1 ∧
      (k : ℝ) + |toReal (∑ j ∈ Finset.range k, comp (mseq k) (nseq j) (vals j))| <
        |toReal (comp (mseq k) (nseq k) (vals k))| := by
    intro k
    have hval_eq : vals k = Classical.choose (not_s2linear_unbounded
        (comp (mseq k) (nseq k)) (hnonlin k) (by norm_num : (0 : ℝ) < 1)
        ((k : ℝ) + |toReal (∑ j : Fin k, comp (mseq k) (nseq j.1) (vals j.1))|)) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf _ k
    rw [hval_eq]
    have hspec := Classical.choose_spec (not_s2linear_unbounded
      (comp (mseq k) (nseq k)) (hnonlin k) (by norm_num : (0 : ℝ) < 1)
      ((k : ℝ) + |toReal (∑ j : Fin k, comp (mseq k) (nseq j.1) (vals j.1))|))
    have hsum_eq : (∑ j : Fin k, comp (mseq k) (nseq j.1) (vals j.1)) =
        ∑ j ∈ Finset.range k, comp (mseq k) (nseq j) (vals j) :=
      Fin.sum_univ_eq_sum_range (fun j => comp (mseq k) (nseq j) (vals j)) k
    exact ⟨hspec.1, by simpa only [hsum_eq] using hspec.2⟩
  let a : RickardA :=
    ⟨fun i => if hi : ∃ k, nseq k = i then vals (Classical.choose hi) else 0,
     ⟨1, fun i => by
        dsimp only
        split_ifs with hi
        · exact le_of_lt (hvals_spec _).1
        · rw [map_zero, abs_zero]; norm_num⟩⟩
  have ha_at : ∀ j, a.1 (nseq j) = vals j := by
    intro j
    have hex : ∃ k, nseq k = nseq j := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := hn_strict.injective (Classical.choose_spec hex)
    change (if hi : ∃ k, nseq k = nseq j then vals (Classical.choose hi) else 0) = vals j
    rw [dif_pos hex, hch]
  obtain ⟨M, hM⟩ := (β a).2
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hβk : (β a).1 (mseq k) =
      (∑ j ∈ Finset.range k, comp (mseq k) (nseq j) (vals j)) +
      comp (mseq k) (nseq k) (vals k) := by
    rw [hNrow_sum (mseq k) a, ← Finset.sum_range_succ (fun j => comp (mseq k) (nseq j) (vals j)) k]
    have hsub : (Finset.range (k + 1)).image nseq ⊆ Finset.range (Nrow (mseq k)) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢
      exact lt_of_le_of_lt (hn_strict.monotone (Nat.lt_succ_iff.mp hj)) (hn_lt_N k)
    symm
    calc ∑ j ∈ Finset.range (k + 1), comp (mseq k) (nseq j) (vals j)
        = ∑ j ∈ Finset.range (k + 1), comp (mseq k) (nseq j) (a.1 (nseq j)) :=
          Finset.sum_congr rfl fun j _ => by rw [ha_at j]
      _ = ∑ i ∈ (Finset.range (k + 1)).image nseq, comp (mseq k) i (a.1 i) :=
          (Finset.sum_image (f := fun i => comp (mseq k) i (a.1 i))
            (fun j₁ _ j₂ _ heq => hn_strict.injective heq)).symm
      _ = ∑ i ∈ Finset.range (Nrow (mseq k)), comp (mseq k) i (a.1 i) := by
          refine Finset.sum_subset hsub fun i hi hnot => ?_
          rw [Finset.mem_range] at hi
          have ha0 : a.1 i = 0 := by
            by_cases h' : ∃ j, nseq j = i
            · exfalso
              set j := Classical.choose h'
              have hji : nseq j = i := Classical.choose_spec h'
              by_cases hjk : j < k + 1
              · exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjk, hji⟩)
              · have hkj : k < j := by omega
                have hle := hN_le_n_of_lt hkj
                omega
            · exact dif_neg h'
          rw [ha0, map_zero]
  have hbig : (k : ℝ) < |toReal ((β a).1 (mseq k))| := by
    rw [hβk, map_add]
    have htri := abs_sub_abs_le_abs_sub
      (toReal (comp (mseq k) (nseq k) (vals k)))
      (-(toReal (∑ j ∈ Finset.range k, comp (mseq k) (nseq j) (vals j))))
    rw [abs_neg, sub_neg_eq_add, add_comm] at htri
    linarith [(hvals_spec k).2]
  have hleM := hM (mseq k)
  linarith

private def rickardShiftEquiv : RickardA ≃+ (RickardA × ℤ) × ℤ where
  toFun a :=
    ((⟨fun n => a.1 (n + 1), by
        obtain ⟨M, hM⟩ := a.2
        exact ⟨M, fun n => hM (n + 1)⟩⟩,
      (a.1 0).re),
     (a.1 0).im)
  invFun p :=
    ⟨fun n => match n with | 0 => ⟨p.1.2, p.2⟩ | k + 1 => p.1.1.1 k, by
      obtain ⟨M, hM⟩ := p.1.1.2
      refine ⟨max M |toReal ⟨p.1.2, p.2⟩|, fun n => ?_⟩
      cases n with
      | zero => exact le_max_right _ _
      | succ k => exact le_trans (hM k) (le_max_left _ _)⟩
  left_inv a := Subtype.ext (funext fun n => by
    cases n with
    | zero => ext <;> rfl
    | succ k => rfl)
  right_inv p := by
    rcases p with ⟨⟨a, r⟩, i⟩
    refine Prod.ext (Prod.ext (Subtype.ext (funext fun _ => rfl)) rfl) rfl
  map_add' a b :=
    Prod.ext (Prod.ext (Subtype.ext (funext fun _ => rfl)) rfl) rfl

private lemma rickard_not_iso_prod_int : IsEmpty (RickardA ≃+ RickardA × ℤ) := by
  refine ⟨fun e => ?_⟩
  let β : RickardA →+ RickardA := e.symm.toAddMonoidHom.comp (AddMonoidHom.inl RickardA ℤ)
  obtain ⟨N, hN⟩ := eventually_s2linear β
  let tail : Submodule S2 RickardA :=
    { carrier := { a | ∀ n < N, a.1 n = 0 }
      add_mem' := fun {a b} ha hb n hn => by
        change a.1 n + b.1 n = 0
        rw [ha n hn, hb n hn, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r {a} ha n hn => by
        change r * a.1 n = 0
        rw [ha n hn, mul_zero] }
  have hβ_lin_tail : ∀ r : S2, ∀ a ∈ tail, β (r • a) = r • β a := by
    intro r a ha
    refine Subtype.ext (funext fun m => ?_)
    obtain ⟨K, _, hsum⟩ := rickard_hom_finite_coords ((rickardProj m).comp β)
    have h1 := hsum (r • a)
    have h2 := hsum a
    change ((rickardProj m).comp β) (r • a) = r * ((rickardProj m).comp β) a
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n < N
    · have ha0 : a.1 n = 0 := ha n hn
      change ((rickardProj m).comp β) (rickardSingle n (r * a.1 n)) =
        r * ((rickardProj m).comp β) (rickardSingle n (a.1 n))
      rw [ha0, mul_zero, map_zero, map_zero, mul_zero]
    · exact hN n (Nat.le_of_not_lt hn) m r (a.1 n)
  let K : Submodule S2 RickardA :=
    { carrier := { b | ∃ a ∈ tail, β a = b }
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
        exact ⟨a₁ + a₂, tail.add_mem ha₁ ha₂, map_add β a₁ a₂⟩
      zero_mem' := ⟨0, tail.zero_mem, map_zero β⟩
      smul_mem' := by
        rintro r _ ⟨a, ha, rfl⟩
        exact ⟨r • a, tail.smul_mem r ha, hβ_lin_tail r a ha⟩ }
  let π : RickardA →+ (Fin N → S2) × ℤ :=
    { toFun := fun b => (fun i => (e b).1.1 i.1, (e b).2)
      map_zero' := Prod.ext (funext fun _ => by simp) (by simp)
      map_add' := fun b₁ b₂ => Prod.ext (funext fun _ => by simp) (by simp) }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨f, z⟩
    let a : RickardA :=
      ⟨fun n => if h : n < N then f ⟨n, h⟩ else 0,
       ⟨∑ i : Fin N, |toReal (f i)|, fun n => by
          dsimp only
          split_ifs with h
          · exact Finset.single_le_sum (f := fun i : Fin N => |toReal (f i)|)
              (fun i _ => abs_nonneg _) (Finset.mem_univ (⟨n, h⟩ : Fin N))
          · rw [map_zero, abs_zero]
            exact Finset.sum_nonneg fun i _ => abs_nonneg _⟩⟩
    refine ⟨e.symm (a, z), Prod.ext (funext fun i => ?_) ?_⟩
    · change (e (e.symm (a, z))).1.1 i.1 = f i
      rw [e.apply_symm_apply]
      change (if h : i.1 < N then f ⟨i.1, h⟩ else 0) = f i
      rw [dif_pos i.2]
    · change (e (e.symm (a, z))).2 = z
      rw [e.apply_symm_apply]
  have hπ_ker : ∀ b : RickardA, π b = 0 ↔ b ∈ K := by
    intro b
    constructor
    · intro h0
      have h1 : ∀ i : Fin N, (e b).1.1 i.1 = 0 := fun i => congr_fun (congr_arg Prod.fst h0) i
      have h2 : (e b).2 = 0 := congr_arg Prod.snd h0
      refine ⟨(e b).1, fun n hn => h1 ⟨n, hn⟩, ?_⟩
      change e.symm ((e b).1, 0) = b
      rw [← h2, Prod.mk.eta, e.symm_apply_apply]
    · rintro ⟨a, ha, rfl⟩
      refine Prod.ext (funext fun i => ?_) ?_
      · change (e (e.symm (a, 0))).1.1 i.1 = 0
        rw [e.apply_symm_apply]
        exact ha i.1 i.2
      · change (e (e.symm (a, 0))).2 = 0
        rw [e.apply_symm_apply]
  have hK_eq : K.toAddSubgroup = π.ker := by
    ext b; exact (hπ_ker b).symm
  let qEquiv : (RickardA ⧸ K) ≃+ (Fin N → S2) × ℤ :=
    (QuotientAddGroup.quotientAddEquivOfEq hK_eq).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj)
  let coordEquiv : ((Fin N → S2) × ℤ) ≃+ (Fin (2 * N + 1) → ℤ) :=
    { toFun := fun p j =>
        if h : j.1 < N then (p.1 ⟨j.1, h⟩).re
        else if h2 : j.1 < 2 * N then (p.1 ⟨j.1 - N, by omega⟩).im
        else p.2
      invFun := fun v =>
        (fun i => ⟨v ⟨i.1, by omega⟩, v ⟨i.1 + N, by omega⟩⟩, v ⟨2 * N, by omega⟩)
      left_inv := fun ⟨f, z⟩ => Prod.ext (funext fun i => by
        ext
        · change (if h : i.1 < N then (f ⟨i.1, h⟩).re else _) = (f i).re
          rw [dif_pos i.2]
        · have hnot : ¬ (i.1 + N < N) := by omega
          have hlt : i.1 + N < 2 * N := by omega
          change (if h : i.1 + N < N then _ else if h2 : i.1 + N < 2 * N then
            (f ⟨i.1 + N - N, by omega⟩).im else _) = (f i).im
          rw [dif_neg hnot, dif_pos hlt]
          congr 2; ext; dsimp; omega) (by
        have h1 : ¬ (2 * N < N) := by omega
        have h2 : ¬ (2 * N < 2 * N) := by omega
        change (if h : 2 * N < N then _ else if h' : 2 * N < 2 * N then _ else z) = z
        rw [dif_neg h1, dif_neg h2])
      right_inv := fun v => funext fun j => by
        change (if h : j.1 < N then v ⟨j.1, by omega⟩
          else if h2 : j.1 < 2 * N then v ⟨j.1 - N + N, by omega⟩
          else v ⟨2 * N, by omega⟩) = v j
        split_ifs with h1 h2
        · rfl
        · congr 1; ext; dsimp; omega
        · congr 1; ext; dsimp; omega
      map_add' := fun p₁ p₂ => funext fun j => by
        change (if h : j.1 < N then (p₁.1 ⟨j.1, h⟩ + p₂.1 ⟨j.1, h⟩).re
          else if h2 : j.1 < 2 * N then (p₁.1 ⟨j.1 - N, by omega⟩ + p₂.1 ⟨j.1 - N, by omega⟩).im
          else p₁.2 + p₂.2) =
          (if h : j.1 < N then (p₁.1 ⟨j.1, h⟩).re
          else if h2 : j.1 < 2 * N then (p₁.1 ⟨j.1 - N, by omega⟩).im
          else p₁.2) +
          (if h : j.1 < N then (p₂.1 ⟨j.1, h⟩).re
          else if h2 : j.1 < 2 * N then (p₂.1 ⟨j.1 - N, by omega⟩).im
          else p₂.2)
        split_ifs <;> rfl }
  let totalEquiv : (RickardA ⧸ K) ≃+ (Fin (2 * N + 1) → ℤ) := qEquiv.trans coordEquiv
  let T : (RickardA ⧸ K) →+ (RickardA ⧸ K) :=
    { toFun := fun q => (⟨0, 1⟩ : S2) • q
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have hT2 : ∀ q, T (T q) = (2 : ℤ) • q := by
    intro q
    change (⟨0, 1⟩ : S2) • ((⟨0, 1⟩ : S2) • q) = (2 : ℤ) • q
    rw [← mul_smul]
    have hsq : (⟨0, 1⟩ : S2) * ⟨0, 1⟩ = (2 : S2) := by ext <;> decide
    rw [hsq]
    have h2 : (2 : S2) = (2 : ℤ) • (1 : S2) := by ext <;> decide
    rw [h2, smul_assoc, one_smul]
  let L_add : (Fin (2 * N + 1) → ℤ) →+ (Fin (2 * N + 1) → ℤ) :=
    totalEquiv.toAddMonoidHom.comp (T.comp totalEquiv.symm.toAddMonoidHom)
  let L : (Fin (2 * N + 1) → ℤ) →ₗ[ℤ] (Fin (2 * N + 1) → ℤ) := L_add.toIntLinearMap
  have hL2 : L.comp L = (2 : ℤ) • LinearMap.id := by
    refine LinearMap.ext fun v => funext fun j => ?_
    change totalEquiv (T (totalEquiv.symm (totalEquiv (T (totalEquiv.symm v))))) j = _
    rw [totalEquiv.symm_apply_apply, hT2, map_zsmul]
    simp
  let M : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℤ := LinearMap.toMatrix' L
  have hM2 : M * M = (2 : ℤ) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℤ) := by
    rw [← LinearMap.toMatrix'_comp, hL2, map_smul, LinearMap.toMatrix'_id]
  have hdet : M.det ^ 2 = 2 ^ (2 * N + 1) := by
    calc M.det ^ 2 = M.det * M.det := sq M.det
      _ = (M * M).det := (Matrix.det_mul M M).symm
      _ = ((2 : ℤ) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℤ)).det := by rw [hM2]
      _ = (2 : ℤ) ^ Fintype.card (Fin (2 * N + 1)) * (1 : Matrix _ _ ℤ).det := Matrix.det_smul _ _
      _ = 2 ^ (2 * N + 1) := by simp
  exact sq_ne_two_pow_odd M.det N hdet

private def rickardEmbed : RickardA →+ (ℕ → ℤ) where
  toFun a n := if n % 2 = 0 then (a.1 (n / 2)).re else (a.1 (n / 2)).im
  map_zero' := funext fun n => by
    change (if n % 2 = 0 then (0 : S2).re else (0 : S2).im) = 0
    split_ifs <;> rfl
  map_add' a b := funext fun n => by
    change (if n % 2 = 0 then (a.1 (n / 2) + b.1 (n / 2)).re else (a.1 (n / 2) + b.1 (n / 2)).im) =
      (if n % 2 = 0 then (a.1 (n / 2)).re else (a.1 (n / 2)).im) +
      (if n % 2 = 0 then (b.1 (n / 2)).re else (b.1 (n / 2)).im)
    split_ifs <;> rfl

private lemma rickardEmbed_injective : Function.Injective rickardEmbed := by
  intro a b h
  refine Subtype.ext (funext fun k => ?_)
  ext
  · have h0 := congr_fun h (2 * k)
    change (if (2 * k) % 2 = 0 then _ else _) = (if (2 * k) % 2 = 0 then _ else _) at h0
    simp at h0
    exact h0
  · have h1 := congr_fun h (2 * k + 1)
    change (if (2 * k + 1) % 2 = 0 then _ else _) = (if (2 * k + 1) % 2 = 0 then _ else _) at h1
    have hd : (2 * k + 1) / 2 = k := by omega
    simp [hd] at h1
    exact h1

private def rickardProdIntEmbed : (RickardA × ℤ) →+ (ℕ → ℤ) where
  toFun p n := match n with | 0 => p.2 | k + 1 => rickardEmbed p.1 k
  map_zero' := funext fun n => by cases n <;> simp
  map_add' p q := funext fun n => by cases n <;> simp

private lemma rickardProdIntEmbed_injective : Function.Injective rickardProdIntEmbed := by
  intro p q h
  refine Prod.ext ?_ (congr_fun h 0)
  apply rickardEmbed_injective
  exact funext fun k => congr_fun h (k + 1)

/-! ### Section 2: UFD property and monomial defect for subgroups of ℕ → ℤ -/

private lemma twoUniqueSums_of_embed {G : Type} [AddCommGroup G]
    (ι : G →+ (ℕ → ℤ)) (hι : Function.Injective ι) : TwoUniqueSums G :=
  TwoUniqueSums.of_injective_addHom ι.toAddHom hι inferInstance

private lemma isUnit_addMonoidAlgebra_iff {R G : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup G] [TwoUniqueSums G] {f : AddMonoidAlgebra R G} :
    IsUnit f ↔ ∃ (u : R) (g : G), IsUnit u ∧ f = AddMonoidAlgebra.single g u := by
  constructor
  · rintro ⟨⟨f, f', hff', hf'f⟩, rfl⟩
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hff'
      have := congr_arg (fun x : AddMonoidAlgebra R G => x.coeff 0) hff'
      simp at this
    have hf'0 : f' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hff'
      have := congr_arg (fun x : AddMonoidAlgebra R G => x.coeff 0) hff'
      simp at this
    have hsf_ne : f.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hf0 (AddMonoidAlgebra.coeffEquiv.injective h0)
    have hsf'_ne : f'.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hf'0 (AddMonoidAlgebra.coeffEquiv.injective h0)
    have hcard_le : f.coeff.support.card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hprod_gt : 1 < f.coeff.support.card * f'.coeff.support.card := by
        have h1 : 1 ≤ f'.coeff.support.card := Finset.Nonempty.card_pos hsf'_ne
        nlinarith
      obtain ⟨p₁, hp₁, p₂, hp₂, hpne, hu₁, hu₂⟩ :=
        TwoUniqueSums.uniqueAdd_of_one_lt_card hprod_gt
      have hc₁ : (f * f').coeff (p₁.1 + p₁.2) ≠ 0 := by
        rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu₁]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp₁).1)
          (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp₁).2)
      have hc₂ : (f * f').coeff (p₂.1 + p₂.2) ≠ 0 := by
        rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu₂]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp₂).1)
          (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp₂).2)
      rw [hff'] at hc₁ hc₂
      have h10 : p₁.1 + p₁.2 = 0 := by
        by_contra hne
        apply hc₁
        change (AddMonoidAlgebra.single (0 : G) (1 : R)).coeff (p₁.1 + p₁.2) = 0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)]
      have h20 : p₂.1 + p₂.2 = 0 := by
        by_contra hne
        apply hc₂
        change (AddMonoidAlgebra.single (0 : G) (1 : R)).coeff (p₂.1 + p₂.2) = 0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)]
      have heq := hu₁ (Finset.mem_product.mp hp₂).1 (Finset.mem_product.mp hp₂).2 (h20.trans h10.symm)
      exact hpne (Prod.ext heq.1.symm heq.2.symm)
    obtain ⟨g, hg⟩ := hsf_ne
    have hsupp : f.coeff.support = {g} := by
      rw [Finset.card_le_one_iff] at hcard_le
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => hcard_le hx hg, fun hx => hx ▸ hg⟩
    have hf_eq : f = AddMonoidAlgebra.single g (f.coeff g) := by
      apply AddMonoidAlgebra.coeffEquiv.injective
      ext x
      change f.coeff x = (AddMonoidAlgebra.single g (f.coeff g)).coeff x
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h; rfl
      · exact Finsupp.notMem_support_iff.mp (by rw [hsupp, Finset.mem_singleton]; exact Ne.symm h)
    have hcoeff_unit : IsUnit (f.coeff g) := by
      refine isUnit_iff_exists_inv.mpr ⟨f'.coeff (-g), ?_⟩
      have h1 : (f * f').coeff 0 = 1 := by rw [hff']; simp
      have h2 : (f * f').coeff 0 = f.coeff g * f'.coeff (-g) := by
        have hmul_eq : (AddMonoidAlgebra.single g (f.coeff g) * f').coeff (g + -g) =
            (AddMonoidAlgebra.single g (f.coeff g)).coeff g * f'.coeff (-g) :=
          AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun a b ha _ hab => by
            have ha' : a = g := by
              rw [AddMonoidAlgebra.coeff_single] at ha
              by_contra hne
              simp [Finsupp.mem_support_iff, Ne.symm hne] at ha
            subst ha'
            exact ⟨rfl, add_left_cancel hab⟩
        rw [add_neg_cancel, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hmul_eq
        conv_lhs => rw [hf_eq]
        exact hmul_eq
      rw [← h2, h1]
    exact ⟨f.coeff g, g, hcoeff_unit, hf_eq⟩
  · rintro ⟨u, g, ⟨⟨u, v, huv, hvu⟩, rfl⟩, rfl⟩
    refine ⟨⟨AddMonoidAlgebra.single g u, AddMonoidAlgebra.single (-g) v, ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, huv]; rfl
    · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, hvu]; rfl

private lemma exists_finset_inj_on_finDim (V : Submodule ℚ (ℕ → ℚ)) [Module.Finite ℚ V] :
    ∃ T : Finset ℕ, ∀ v ∈ V, (∀ i ∈ T, v i = 0) → v = 0 := by
  have haux : ∀ n : ℕ, ∀ W : Submodule ℚ (ℕ → ℚ), [Module.Finite ℚ W] →
      Module.finrank ℚ W ≤ n → ∃ T : Finset ℕ, ∀ v ∈ W, (∀ i ∈ T, v i = 0) → v = 0 := by
    intro n
    induction n with
    | zero =>
      intro W _ hle
      refine ⟨∅, fun v hv _ => ?_⟩
      have h0 : Module.finrank ℚ W = 0 := Nat.eq_zero_of_le_zero hle
      have hsub : Subsingleton W := Module.finrank_zero_iff.mp h0
      exact congr_arg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : W) 0)
    | succ n ih =>
      intro W _ hle
      by_cases hbot : W = ⊥
      · exact ⟨∅, fun v hv _ => by rw [hbot] at hv; exact hv⟩
      · have hne : ∃ v ∈ W, v ≠ 0 := by
          by_contra h
          push Not at h
          apply hbot
          ext v
          exact ⟨fun hv => h v hv, fun hv => hv ▸ W.zero_mem⟩
        obtain ⟨v₀, hv₀W, hv₀ne⟩ := hne
        have hex_i : ∃ i : ℕ, v₀ i ≠ 0 := by
          by_contra h
          push Not at h
          exact hv₀ne (funext h)
        obtain ⟨i, hi⟩ := hex_i
        let W' : Submodule ℚ (ℕ → ℚ) := W ⊓ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : ℕ => ℚ) i)
        have hlt : W' < W := by
          refine lt_of_le_of_ne inf_le_left fun heq => hi ?_
          have hv₀W' : v₀ ∈ W' := heq.symm ▸ hv₀W
          exact hv₀W'.2
        have hfinW' : Module.Finite ℚ W' :=
          Module.Finite.of_injective (Submodule.inclusion inf_le_left)
            (Submodule.inclusion_injective inf_le_left)
        have hr_lt : Module.finrank ℚ W' < Module.finrank ℚ W :=
          Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨T', hT'⟩ := ih W' (by omega)
        refine ⟨insert i T', fun v hvW hvT => ?_⟩
        have hvi : v i = 0 := hvT i (Finset.mem_insert_self i T')
        have hvW' : v ∈ W' := ⟨hvW, hvi⟩
        exact hT' v hvW' fun j hj => hvT j (Finset.mem_insert_of_mem hj)
  exact haux (Module.finrank ℚ V) V le_rfl

private def pureHull {G : Type} [AddCommGroup G] (S : Finset G) : AddSubgroup G where
  carrier := { x | ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ AddSubgroup.closure (S : Set G) }
  add_mem' := by
    rintro x y ⟨m₁, hm₁, hx⟩ ⟨m₂, hm₂, hy⟩
    refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, ?_⟩
    rw [smul_add, mul_comm m₁ m₂, mul_smul m₂ m₁ x, mul_comm m₂ m₁, mul_smul m₁ m₂ y]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hx m₂) (AddSubgroup.zsmul_mem _ hy m₁)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨m, hm, hx⟩
    exact ⟨m, hm, by rw [smul_neg]; exact AddSubgroup.neg_mem _ hx⟩

private lemma pureHull_pure {G : Type} [AddCommGroup G] (S : Finset G)
    {m : ℤ} (hm : m ≠ 0) {x : G} (hx : m • x ∈ pureHull S) : x ∈ pureHull S := by
  obtain ⟨k, hk, hkx⟩ := hx
  exact ⟨k * m, mul_ne_zero hk hm, by rwa [mul_smul]⟩

private lemma subset_pureHull {G : Type} [AddCommGroup G] (S : Finset G) :
    (S : Set G) ⊆ pureHull S := fun x hx =>
  ⟨1, one_ne_zero, by simpa using AddSubgroup.subset_closure hx⟩

private lemma pureHull_equiv_fin {G : Type} [AddCommGroup G]
    (ι : G →+ (ℕ → ℤ)) (hι : Function.Injective ι) (S : Finset G) :
    ∃ r : ℕ, Nonempty (pureHull S ≃+ (Fin r → ℤ)) := by
  let j : G →+ (ℕ → ℚ) :=
    { toFun := fun g n => (ι g n : ℚ)
      map_zero' := funext fun n => by simp
      map_add' := fun a b => funext fun n => by simp }
  have hj_inj : Function.Injective j := by
    intro a b h
    apply hι
    ext n
    have hn : (ι a n : ℚ) = (ι b n : ℚ) := congr_fun h n
    exact_mod_cast hn
  let V : Submodule ℚ (ℕ → ℚ) := Submodule.span ℚ (j '' (S : Set G))
  have : Module.Finite ℚ V :=
    Module.Finite.span_of_finite ℚ ((Finset.finite_toSet S).image j)
  have hmemV : ∀ x ∈ pureHull S, j x ∈ V := by
    intro x ⟨m, hm, hmx⟩
    have hcl : ∀ y ∈ AddSubgroup.closure (S : Set G), j y ∈ V := by
      intro y hy
      refine AddSubgroup.closure_induction (p := fun y _ => j y ∈ V)
        (fun s hs => Submodule.subset_span ⟨s, hs, rfl⟩)
        (by rw [map_zero]; exact V.zero_mem)
        (fun _ _ _ _ ha hb => by rw [map_add]; exact V.add_mem ha hb)
        (fun _ _ ha => by rw [map_neg]; exact V.neg_mem ha) hy
    have hjm : j (m • x) ∈ V := hcl (m • x) hmx
    have hsm : (m : ℚ) • j x = j (m • x) := by
      ext n; simp [j]
    rw [← hsm] at hjm
    have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have := V.smul_mem ((m : ℚ)⁻¹) hjm
    rwa [inv_smul_smul₀ hmQ] at this
  obtain ⟨T, hT⟩ := exists_finset_inj_on_finDim V
  let π : pureHull S →ₗ[ℤ] (T → ℤ) :=
    { toFun := fun x i => ι x.1 i.1
      map_add' := fun a b => funext fun i => by simp
      map_smul' := fun c a => funext fun i => by simp }
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    apply hj_inj
    change j x.1 = j 0
    rw [map_zero]
    refine hT (j x.1) (hmemV x.1 x.2) fun i hi => ?_
    have h0 : π x ⟨i, hi⟩ = 0 := congr_fun hx ⟨i, hi⟩
    change (ι x.1 i : ℚ) = 0
    exact_mod_cast h0
  let Rng : Submodule ℤ (T → ℤ) := LinearMap.range π
  have : Module.Finite ℤ Rng := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Rng)
  have : Module.IsTorsionFree ℤ Rng := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun {c x} hcx => ?_
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      apply Subtype.ext
      funext i
      have hi : c * x.1 i = 0 := congr_fun (congr_arg Subtype.val hcx) i
      exact (mul_eq_zero.mp hi).resolve_left hc
  have : Module.Free ℤ Rng := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ Rng
  have : Fintype (Module.Free.ChooseBasisIndex ℤ Rng) := Module.Free.ChooseBasisIndex.fintype ℤ Rng
  let eqFin := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ Rng)
  let bFin : Module.Basis (Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ Rng))) ℤ Rng :=
    b.reindex eqFin
  let e1 : pureHull S ≃ₗ[ℤ] Rng := LinearEquiv.ofInjective π hπ_inj
  let e2 : Rng ≃ₗ[ℤ] (Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ Rng)) → ℤ) :=
    bFin.equivFun
  exact ⟨_, ⟨(e1.trans e2).toAddEquiv⟩⟩

private lemma pure_subgroup_split {G : Type} [AddCommGroup G]
    {H₁ H₂ : AddSubgroup G} (hle : H₁ ≤ H₂)
    (hpure : ∀ (m : ℤ) (x : G), m ≠ 0 → m • x ∈ H₁ → x ∈ H₁)
    {r₂ : ℕ} (e₂ : H₂ ≃+ (Fin r₂ → ℤ)) :
    ∃ (d : ℕ) (e : H₂ ≃+ H₁ × (Fin d → ℤ)), ∀ x : H₁, e ⟨x.1, hle x.2⟩ = (x, 0) := by
  let H₁' : Submodule ℤ H₂ :=
    { carrier := { y | y.1 ∈ H₁ }
      add_mem' := fun ha hb => H₁.add_mem ha hb
      zero_mem' := H₁.zero_mem
      smul_mem' := fun c _ ha => H₁.zsmul_mem ha c }
  let Q := H₂ ⧸ H₁'
  have : Module.Finite ℤ H₂ :=
    Module.Finite.equiv e₂.symm.toIntLinearEquiv
  have : Module.Finite ℤ Q := Module.Finite.of_surjective H₁'.mkQ (Submodule.mkQ_surjective H₁')
  have : Module.IsTorsionFree ℤ Q := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun {c q} hcq => ?_
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective H₁' q
      rw [← map_zsmul] at hcq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hcq ⊢
      exact hpure c y.1 hc hcq
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ Q
  have : Fintype (Module.Free.ChooseBasisIndex ℤ Q) := Module.Free.ChooseBasisIndex.fintype ℤ Q
  let d := Fintype.card (Module.Free.ChooseBasisIndex ℤ Q)
  let bFin : Module.Basis (Fin d) ℤ Q := b.reindex (Fintype.equivFin _)
  let qMap : H₂ →ₗ[ℤ] (Fin d → ℤ) := bFin.equivFun.toLinearMap.comp H₁'.mkQ
  have hq_surj : Function.Surjective qMap :=
    bFin.equivFun.surjective.comp (Submodule.mkQ_surjective H₁')
  have hq_ker : ∀ y : H₂, qMap y = 0 ↔ y.1 ∈ H₁ := by
    intro y
    change bFin.equivFun (H₁'.mkQ y) = 0 ↔ y.1 ∈ H₁
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  let liftVec (i : Fin d) : H₂ := Classical.choose (hq_surj (Pi.single i (1 : ℤ)))
  have hliftVec : ∀ i : Fin d, qMap (liftVec i) = Pi.single i (1 : ℤ) :=
    fun i => Classical.choose_spec (hq_surj (Pi.single i (1 : ℤ)))
  let sec : (Fin d → ℤ) →+ H₂ :=
    { toFun := fun v => ∑ i : Fin d, v i • liftVec i
      map_zero' := by simp
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib] }
  have hq_sec : ∀ v : Fin d → ℤ, qMap (sec v) = v := by
    intro v
    change qMap (∑ i : Fin d, v i • liftVec i) = v
    rw [map_sum]
    ext j
    simp only [map_zsmul, hliftVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let e : H₂ ≃+ H₁ × (Fin d → ℤ) :=
    { toFun := fun y =>
        (⟨(y - sec (qMap y)).1, (hq_ker _).mp (by rw [map_sub, hq_sec, sub_self])⟩, qMap y)
      invFun := fun p => ⟨p.1.1, hle p.1.2⟩ + sec p.2
      left_inv := fun y => by
        change (y - sec (qMap y)) + sec (qMap y) = y
        exact sub_add_cancel y _
      right_inv := fun ⟨x, v⟩ => by
        have hqx : qMap ⟨x.1, hle x.2⟩ = 0 := (hq_ker _).mpr x.2
        have hq : qMap (⟨x.1, hle x.2⟩ + sec v) = v := by
          rw [map_add, hqx, zero_add, hq_sec]
        refine Prod.ext ?_ hq
        apply Subtype.ext
        change ((⟨x.1, hle x.2⟩ + sec v) - sec (qMap (⟨x.1, hle x.2⟩ + sec v))).1 = x.1
        rw [hq, add_sub_cancel_right]
      map_add' := fun y₁ y₂ => by
        refine Prod.ext ?_ (map_add qMap y₁ y₂)
        apply Subtype.ext
        change (y₁ + y₂ - sec (qMap (y₁ + y₂))).1 = (y₁ - sec (qMap y₁)).1 + (y₂ - sec (qMap y₂)).1
        rw [map_add qMap, map_add sec]
        simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub]
        abel }
  refine ⟨d, e, fun x => ?_⟩
  have hqx : qMap ⟨x.1, hle x.2⟩ = 0 := (hq_ker _).mpr x.2
  refine Prod.ext ?_ hqx
  apply Subtype.ext
  change (⟨x.1, hle x.2⟩ - sec (qMap ⟨x.1, hle x.2⟩)).1 = x.1
  rw [hqx, map_zero, sub_zero]

private lemma ufd_laurent_fin : ∀ r : ℕ, UniqueFactorizationMonoid (AddMonoidAlgebra ℚ (Fin r → ℤ))
  | 0 => (AddMonoidAlgebra.uniqueRingEquiv _).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  | r + 1 => by
    have : UniqueFactorizationMonoid (AddMonoidAlgebra ℚ (Fin r → ℤ)) := ufd_laurent_fin r
    let R := AddMonoidAlgebra ℚ (Fin r → ℤ)
    have : UniqueFactorizationMonoid (Polynomial R) := Polynomial.uniqueFactorizationMonoid
    have : UniqueFactorizationMonoid (LaurentPolynomial R) :=
      UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R))
        (LaurentPolynomial R)
    let splitEquiv : (Fin (r + 1) → ℤ) ≃+ ℤ × (Fin r → ℤ) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by ext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun ⟨a, w⟩ => Prod.ext rfl (funext fun j => rfl)
        map_add' := fun _ _ => Prod.ext rfl (funext fun _ => rfl) }
    let e1 : AddMonoidAlgebra ℚ (Fin (r + 1) → ℤ) ≃+* AddMonoidAlgebra ℚ (ℤ × (Fin r → ℤ)) :=
      AddMonoidAlgebra.mapDomainRingEquiv ℚ splitEquiv
    let e2 : AddMonoidAlgebra ℚ (ℤ × (Fin r → ℤ)) ≃+* LaurentPolynomial R :=
      AddMonoidAlgebra.curryRingEquiv
    exact (e1.trans e2).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

private lemma prime_single_zero_addMonoidAlgebra {R L : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup L] [TwoUniqueSums L] {p : R} (hp : Prime p) :
    Prime (AddMonoidAlgebra.single (0 : L) p : AddMonoidAlgebra R L) := by
  let I : Ideal R := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let Q := R ⧸ I
  have : IsDomain Q := Ideal.Quotient.isDomain I
  let ψ : AddMonoidAlgebra R L →+* AddMonoidAlgebra Q L :=
    AddMonoidAlgebra.mapRingHom L (Ideal.Quotient.mk I)
  have hdvd_iff : ∀ f : AddMonoidAlgebra R L,
      AddMonoidAlgebra.single (0 : L) p ∣ f ↔ ψ f = 0 := by
    intro f
    constructor
    · rintro ⟨g, rfl⟩
      rw [map_mul]
      have hp0 : ψ (AddMonoidAlgebra.single (0 : L) p) = 0 := by
        apply AddMonoidAlgebra.coeffEquiv.injective
        ext m
        change (ψ (AddMonoidAlgebra.single (0 : L) p)).coeff m = 0
        rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs
        · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        · exact map_zero _
      rw [hp0, zero_mul]
    · intro h0
      have hdiv : ∀ m : L, p ∣ f.coeff m := fun m => by
        have hm : Ideal.Quotient.mk I (f.coeff m) = 0 := by
          have := congr_arg (fun x : AddMonoidAlgebra Q L => x.coeff m) h0
          rwa [AddMonoidAlgebra.coeff_mapRingHom] at this
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
      let qFinsupp : L →₀ R :=
        Finsupp.onFinset f.coeff.support
          (fun m => if f.coeff m = 0 then 0 else Classical.choose (hdiv m))
          (fun m hm => by
            by_contra hnot
            apply hm
            rw [if_pos (Finsupp.notMem_support_iff.mp hnot)])
      refine ⟨AddMonoidAlgebra.ofCoeff qFinsupp, ?_⟩
      apply AddMonoidAlgebra.coeffEquiv.injective
      ext m
      change f.coeff m = (AddMonoidAlgebra.single (0 : L) p * AddMonoidAlgebra.ofCoeff qFinsupp).coeff m
      have hmul : (AddMonoidAlgebra.single (0 : L) p * AddMonoidAlgebra.ofCoeff qFinsupp).coeff m =
          p * qFinsupp m := by
        have hu : UniqueAdd (AddMonoidAlgebra.single (0 : L) p).coeff.support
            (AddMonoidAlgebra.ofCoeff qFinsupp).coeff.support 0 m := by
          intro a b ha _ hab
          have ha0 : a = 0 := by
            by_contra hne
            simp [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Ne.symm hne] at ha
          subst ha0
          exact ⟨rfl, by simpa using hab⟩
        have h := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu
        rw [zero_add, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
          AddMonoidAlgebra.coeff_ofCoeff] at h
        exact h
      rw [hmul]
      change f.coeff m = p * (if f.coeff m = 0 then 0 else Classical.choose (hdiv m))
      split_ifs with hf0
      · rw [hf0, mul_zero]
      · exact Classical.choose_spec (hdiv m)
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congr_arg (fun x : AddMonoidAlgebra R L => x.coeff 0) h0
    simp [hp.ne_zero] at this
  · intro hu
    have h1 : AddMonoidAlgebra.single (0 : L) p ∣ 1 := hu.dvd
    have hψ1 : ψ 1 = 0 := (hdvd_iff 1).mp h1
    rw [map_one] at hψ1
    exact one_ne_zero hψ1
  · intro a b hab
    simp only [hdvd_iff] at hab ⊢
    rw [map_mul] at hab
    exact mul_eq_zero.mp hab

private lemma ufd_addMonoidAlgebra_of_embed {G : Type} [AddCommGroup G]
    (ι : G →+ (ℕ → ℤ)) (hι : Function.Injective ι) :
    UniqueFactorizationMonoid (AddMonoidAlgebra ℚ G) := by
  have : TwoUniqueSums G := twoUniqueSums_of_embed ι hι
  rw [UniqueFactorizationMonoid.iff_exists_prime_factors]
  intro f hf
  let S₀ : Finset G := f.coeff.support
  let H₁ : AddSubgroup G := pureHull S₀
  obtain ⟨r₁, ⟨e₁⟩⟩ := pureHull_equiv_fin ι hι S₀
  have : TwoUniqueSums H₁ :=
    twoUniqueSums_of_embed (ι.comp H₁.subtype) (hι.comp H₁.subtype_injective)
  have : UniqueFactorizationMonoid (AddMonoidAlgebra ℚ (Fin r₁ → ℤ)) := ufd_laurent_fin r₁
  have : UniqueFactorizationMonoid (AddMonoidAlgebra ℚ H₁) :=
    (AddMonoidAlgebra.mapDomainRingEquiv ℚ e₁).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let liftH₁ : AddMonoidAlgebra ℚ H₁ →+* AddMonoidAlgebra ℚ G :=
    AddMonoidAlgebra.mapDomainRingHom ℚ H₁.subtype
  have hliftH₁_inj : Function.Injective liftH₁ := by
    intro a b hab
    apply AddMonoidAlgebra.coeffEquiv.injective
    ext x
    have := congr_arg (fun z : AddMonoidAlgebra ℚ G => z.coeff x.1) hab
    simpa [liftH₁, AddMonoidAlgebra.mapDomainRingHom, Finsupp.mapDomain_apply H₁.subtype_injective] using this
  have hmem_lift : ∀ (H : AddSubgroup G) (g : AddMonoidAlgebra ℚ G),
      (∀ x ∈ g.coeff.support, x ∈ H) →
      ∃ g' : AddMonoidAlgebra ℚ H, AddMonoidAlgebra.mapDomainRingHom ℚ H.subtype g' = g := by
    intro H g hg
    let suppH : Finset H := g.coeff.support.attach.map
      ⟨fun x : { y // y ∈ g.coeff.support } => (⟨x.1, hg x.1 x.2⟩ : H),
       fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (Subtype.mk.inj h)⟩
    let g'F : H →₀ ℚ := Finsupp.onFinset suppH (fun x => g.coeff x.1) fun x hx => by
      refine Finset.mem_map.mpr ⟨⟨x.1, Finsupp.mem_support_iff.mpr hx⟩, Finset.mem_attach _ _, ?_⟩
      exact Subtype.ext rfl
    refine ⟨AddMonoidAlgebra.ofCoeff g'F, ?_⟩
    apply AddMonoidAlgebra.coeffEquiv.injective
    ext y
    change (AddMonoidAlgebra.mapDomainRingHom ℚ H.subtype (AddMonoidAlgebra.ofCoeff g'F)).coeff y = g.coeff y
    by_cases hy : y ∈ H
    · have := Finsupp.mapDomain_apply H.subtype_injective g'F ⟨y, hy⟩
      simpa [AddMonoidAlgebra.mapDomainRingHom, g'F] using this
    · have h0 : g.coeff y = 0 := by
        by_contra hne
        exact hy (hg y (Finsupp.mem_support_iff.mpr hne))
      rw [h0]
      change Finsupp.mapDomain H.subtype g'F y = 0
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, rfl⟩
      exact hy x.2
  have hprime_lift : ∀ p : AddMonoidAlgebra ℚ H₁, Prime p → Prime (liftH₁ p) := by
    intro p hp
    have hextend : ∀ (T : Finset G) (hST : S₀ ⊆ T),
        let H₂ := pureHull T
        let h12 : H₁ ≤ H₂ := fun x ⟨m, hm, hmx⟩ =>
          ⟨m, hm, AddSubgroup.closure_mono (Finset.coe_subset.mpr hST) hmx⟩
        Prime (AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12) p) := by
      intro T hST H₂ h12
      obtain ⟨r₂, ⟨e₂⟩⟩ := pureHull_equiv_fin ι hι T
      obtain ⟨d, eSplit, heSplit⟩ := pure_subgroup_split h12 (fun m x hm hx => pureHull_pure S₀ hm hx) e₂
      let eProd : AddMonoidAlgebra ℚ H₂ ≃+* AddMonoidAlgebra (AddMonoidAlgebra ℚ H₁) (Fin d → ℤ) :=
        (AddMonoidAlgebra.mapDomainRingEquiv ℚ (eSplit.trans (AddEquiv.prodComm (M := H₁) (N := Fin d → ℤ)))).trans
          AddMonoidAlgebra.curryRingEquiv
      have hcomm : ∀ q : AddMonoidAlgebra ℚ H₁,
          eProd (AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12) q) =
          AddMonoidAlgebra.single (0 : Fin d → ℤ) q := by
        intro q
        induction q using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | single x c =>
          simp only [eProd, RingEquiv.trans_apply]
          have h1 : AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12)
              (AddMonoidAlgebra.single x c) = AddMonoidAlgebra.single (⟨x.1, h12 x.2⟩ : H₂) c := by
            simp [AddMonoidAlgebra.mapDomainRingHom]; rfl
          rw [h1]
          have h2 : AddMonoidAlgebra.mapDomainRingEquiv ℚ
              (eSplit.trans (AddEquiv.prodComm (M := H₁) (N := Fin d → ℤ)))
              (AddMonoidAlgebra.single (⟨x.1, h12 x.2⟩ : H₂) c) =
              AddMonoidAlgebra.single ((0 : Fin d → ℤ), x) c := by
            simp [AddMonoidAlgebra.mapDomainRingEquiv, heSplit x]
          rw [h2]
          exact AddMonoidAlgebra.curryRingEquiv_single (0 : Fin d → ℤ) x c
        | add a b ha hb =>
          rw [map_add, map_add, ha, hb, AddMonoidAlgebra.single_add]
      have hprime_prod : Prime (AddMonoidAlgebra.single (0 : Fin d → ℤ) p) :=
        prime_single_zero_addMonoidAlgebra hp
      rw [← hcomm p] at hprime_prod
      have := (MulEquiv.prime_iff eProd.symm).2 hprime_prod
      rwa [eProd.symm_apply_apply] at this
    refine ⟨fun h0 => hp.ne_zero (hliftH₁_inj (h0.trans (map_zero _).symm)), ?_, ?_⟩
    · rintro ⟨⟨_, g, hpg, _⟩, hg_eq⟩
      let T := S₀ ∪ g.coeff.support
      let H₂ := pureHull T
      have h12 : H₁ ≤ H₂ := fun x ⟨m, hm, hmx⟩ =>
        ⟨m, hm, AddSubgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left) hmx⟩
      have hp₂ : Prime (AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12) p) :=
        hextend T Finset.subset_union_left
      let liftH₂ : AddMonoidAlgebra ℚ H₂ →+* AddMonoidAlgebra ℚ G :=
        AddMonoidAlgebra.mapDomainRingHom ℚ H₂.subtype
      have hliftH₂_inj : Function.Injective liftH₂ := by
        intro a b hab
        apply AddMonoidAlgebra.coeffEquiv.injective
        ext x
        have := congr_arg (fun z : AddMonoidAlgebra ℚ G => z.coeff x.1) hab
        simpa [liftH₂, AddMonoidAlgebra.mapDomainRingHom, Finsupp.mapDomain_apply H₂.subtype_injective] using this
      obtain ⟨g', hg'_eq⟩ := hmem_lift H₂ g fun x hx =>
        subset_pureHull T (Finset.mem_coe.mpr (Finset.mem_union_right S₀ hx))
      have hcomp : liftH₂ (AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12) p) =
          liftH₁ p := by
        change (AddMonoidAlgebra.mapDomainRingHom ℚ H₂.subtype).comp
          (AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12)) p = liftH₁ p
        rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
        rfl
      have hmul1 : AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12) p * g' = 1 := by
        apply hliftH₂_inj
        rw [map_mul, hcomp, hg'_eq, map_one, ← hg_eq]
        exact hpg
      exact hp₂.not_isUnit (isUnit_iff_exists_inv.mpr ⟨g', hmul1⟩)
    · rintro a b ⟨c, habc⟩
      let T := S₀ ∪ a.coeff.support ∪ b.coeff.support ∪ c.coeff.support
      let H₂ := pureHull T
      have hST : S₀ ⊆ T :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have h12 : H₁ ≤ H₂ := fun x ⟨m, hm, hmx⟩ =>
        ⟨m, hm, AddSubgroup.closure_mono (Finset.coe_subset.mpr hST) hmx⟩
      have hp₂ : Prime (AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12) p) :=
        hextend T hST
      let liftH₂ : AddMonoidAlgebra ℚ H₂ →+* AddMonoidAlgebra ℚ G :=
        AddMonoidAlgebra.mapDomainRingHom ℚ H₂.subtype
      have hliftH₂_inj : Function.Injective liftH₂ := by
        intro x y hxy
        apply AddMonoidAlgebra.coeffEquiv.injective
        ext z
        have := congr_arg (fun w : AddMonoidAlgebra ℚ G => w.coeff z.1) hxy
        simpa [liftH₂, AddMonoidAlgebra.mapDomainRingHom, Finsupp.mapDomain_apply H₂.subtype_injective] using this
      obtain ⟨a', ha'⟩ := hmem_lift H₂ a fun x hx =>
        subset_pureHull T (Finset.mem_coe.mpr (Finset.subset_union_left
          (Finset.subset_union_left (Finset.mem_union_right S₀ hx))))
      obtain ⟨b', hb'⟩ := hmem_lift H₂ b fun x hx =>
        subset_pureHull T (Finset.mem_coe.mpr (Finset.subset_union_left (Finset.mem_union_right _ hx)))
      obtain ⟨c', hc'⟩ := hmem_lift H₂ c fun x hx =>
        subset_pureHull T (Finset.mem_coe.mpr (Finset.mem_union_right _ hx))
      have hcomp : liftH₂ (AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12) p) =
          liftH₁ p := by
        change (AddMonoidAlgebra.mapDomainRingHom ℚ H₂.subtype).comp
          (AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12)) p = liftH₁ p
        rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
        rfl
      have heq₂ : a' * b' = AddMonoidAlgebra.mapDomainRingHom ℚ (AddSubgroup.inclusion h12) p * c' := by
        apply hliftH₂_inj
        rw [map_mul, map_mul, ha', hb', hc', hcomp, habc]
      rcases hp₂.dvd_or_dvd ⟨c', heq₂⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
      · left
        refine ⟨liftH₂ q, ?_⟩
        rw [← ha', hq, map_mul, hcomp]
      · right
        refine ⟨liftH₂ q, ?_⟩
        rw [← hb', hq, map_mul, hcomp]
  obtain ⟨f₁, hf₁⟩ := hmem_lift H₁ f fun x hx => subset_pureHull S₀ (Finset.mem_coe.mpr hx)
  have hf₁_ne : f₁ ≠ 0 := fun h0 => hf (by rw [← hf₁, h0, map_zero])
  obtain ⟨facs, hfacs_prime, hfacs_ass⟩ :=
    UniqueFactorizationMonoid.iff_exists_prime_factors.mp
      (inferInstance : UniqueFactorizationMonoid (AddMonoidAlgebra ℚ H₁)) f₁ hf₁_ne
  refine ⟨facs.map liftH₁, ?_, ?_⟩
  · intro q hq
    rcases Multiset.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact hprime_lift p (hfacs_prime p hp)
  · rw [← map_multiset_prod liftH₁, ← hf₁]
    exact hfacs_ass.map liftH₁.toMonoidHom

private lemma ufd_factorMap {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    ∃ v : Additive (FractionRing R)ˣ →+ ({ a : Associates R // Irreducible a } →₀ ℤ),
      ∀ x : Additive (FractionRing R)ˣ,
        v x = 0 ↔ ∃ u : Rˣ, algebraMap R (FractionRing R) (u : R) =
          ((Additive.toMul x : (FractionRing R)ˣ) : FractionRing R) := by
  let F := FractionRing R
  let Irr := { a : Associates R // Irreducible a }
  have hfac_ne_top : ∀ r : R, r ≠ 0 → (Associates.mk r).factors ≠ ⊤ := fun r hr => by
    rw [ne_eq, Associates.factors_eq_top_iff_zero, Associates.mk_eq_zero]
    exact hr
  let facM (r : R) (hr : r ≠ 0) : Multiset Irr :=
    (Associates.mk r).factors.untop (hfac_ne_top r hr)
  have hfacM_coe : ∀ (r : R) (hr : r ≠ 0), (facM r hr : Associates.FactorSet R) = (Associates.mk r).factors :=
    fun r hr => WithTop.coe_untop _ (hfac_ne_top r hr)
  let facZ (r : R) (hr : r ≠ 0) : Irr →₀ ℤ :=
    (facM r hr).toFinsupp.mapRange (Nat.cast : ℕ → ℤ) (Nat.cast_zero)
  have hfacZ_mul : ∀ {r₁ r₂ : R} (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0),
      facZ (r₁ * r₂) (mul_ne_zero h₁ h₂) = facZ r₁ h₁ + facZ r₂ h₂ := by
    intro r₁ r₂ h₁ h₂
    have hm : facM (r₁ * r₂) (mul_ne_zero h₁ h₂) = facM r₁ h₁ + facM r₂ h₂ := by
      apply WithTop.coe_injective
      rw [hfacM_coe (r₁ * r₂) (mul_ne_zero h₁ h₂), Associates.FactorSet.coe_add,
        hfacM_coe r₁ h₁, hfacM_coe r₂ h₂, ← Associates.mk_mul_mk, Associates.factors_mul]
    simp only [facZ, hm, Multiset.toFinsupp_add]
    ext i
    simp
  have hfacZ_eq_iff : ∀ {r₁ r₂ : R} (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0),
      facZ r₁ h₁ = facZ r₂ h₂ ↔ Associated r₁ r₂ := by
    intro r₁ r₂ h₁ h₂
    constructor
    · intro heq
      have hfin : (facM r₁ h₁).toFinsupp = (facM r₂ h₂).toFinsupp := by
        ext i
        have := congr_fun (congr_arg DFunLike.coe heq) i
        simp only [facZ, Finsupp.mapRange_apply] at this
        exact_mod_cast this
      have hm : facM r₁ h₁ = facM r₂ h₂ := Multiset.toFinsupp.injective hfin
      have hfs : (Associates.mk r₁).factors = (Associates.mk r₂).factors := by
        rw [← hfacM_coe r₁ h₁, ← hfacM_coe r₂ h₂, hm]
      have hass : Associates.mk r₁ = Associates.mk r₂ := by
        rw [← Associates.factors_prod (Associates.mk r₁), ← Associates.factors_prod (Associates.mk r₂), hfs]
      exact Associates.mk_eq_mk_iff_associated.mp hass
    · intro hass
      have hmk : Associates.mk r₁ = Associates.mk r₂ := Associates.mk_eq_mk_iff_associated.mpr hass
      have hm : facM r₁ h₁ = facM r₂ h₂ := by
        apply WithTop.coe_injective
        rw [hfacM_coe r₁ h₁, hfacM_coe r₂ h₂, hmk]
      simp [facZ, hm]
  have hrep : ∀ x : Fˣ, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧
      algebraMap R F a = (x : F) * algebraMap R F b := by
    intro x
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (x : F)
    have hb : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have ha : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hab
      have hx0 : (x : F) ≠ 0 := Units.ne_zero x
      have hbF : algebraMap R F (b : R) ≠ 0 :=
        (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hb
      exact mul_ne_zero hx0 hbF hab
    exact ⟨a, b.1, ha, hb, hab.symm⟩
  have hwell : ∀ {x : Fˣ} {a₁ b₁ a₂ b₂ : R} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
      (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0),
      algebraMap R F a₁ = (x : F) * algebraMap R F b₁ →
      algebraMap R F a₂ = (x : F) * algebraMap R F b₂ →
      facZ a₁ ha₁ - facZ b₁ hb₁ = facZ a₂ ha₂ - facZ b₂ hb₂ := by
    intro x a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h₁ h₂
    have hmul : a₁ * b₂ = a₂ * b₁ := by
      apply IsFractionRing.injective R F
      rw [map_mul, map_mul, h₁, h₂]
      ring
    have hsum : facZ a₁ ha₁ + facZ b₂ hb₂ = facZ a₂ ha₂ + facZ b₁ hb₁ := by
      rw [← hfacZ_mul ha₁ hb₂, ← hfacZ_mul ha₂ hb₁]
      simp only [facZ, facM, hmul]
    exact sub_eq_sub_iff_add_eq_add.mpr hsum
  let vFun (x : Fˣ) : Irr →₀ ℤ :=
    let a := Classical.choose (hrep x)
    let b := Classical.choose (Classical.choose_spec (hrep x))
    let hspec := Classical.choose_spec (Classical.choose_spec (hrep x))
    facZ a hspec.1 - facZ b hspec.2.1
  have hvFun_eq : ∀ {x : Fˣ} {a b : R} (ha : a ≠ 0) (hb : b ≠ 0),
      algebraMap R F a = (x : F) * algebraMap R F b →
      vFun x = facZ a ha - facZ b hb := by
    intro x a b ha hb h
    let hspec := Classical.choose_spec (Classical.choose_spec (hrep x))
    exact hwell hspec.1 hspec.2.1 ha hb hspec.2.2 h
  let v : Additive Fˣ →+ (Irr →₀ ℤ) :=
    { toFun := fun x => vFun (Additive.toMul x)
      map_zero' := by
        change vFun 1 = 0
        rw [hvFun_eq one_ne_zero one_ne_zero (by simp), sub_self]
      map_add' := fun x y => by
        change vFun (Additive.toMul x * Additive.toMul y) =
          vFun (Additive.toMul x) + vFun (Additive.toMul y)
        obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ := hrep (Additive.toMul x)
        obtain ⟨a₂, b₂, ha₂, hb₂, h₂⟩ := hrep (Additive.toMul y)
        have hxy : algebraMap R F (a₁ * a₂) =
            ((Additive.toMul x * Additive.toMul y : Fˣ) : F) * algebraMap R F (b₁ * b₂) := by
          rw [map_mul, map_mul, h₁, h₂, Units.val_mul]
          ring
        rw [hvFun_eq (mul_ne_zero ha₁ ha₂) (mul_ne_zero hb₁ hb₂) hxy,
          hvFun_eq ha₁ hb₁ h₁, hvFun_eq ha₂ hb₂ h₂,
          hfacZ_mul ha₁ ha₂, hfacZ_mul hb₁ hb₂]
        abel }
  refine ⟨v, fun x => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hrep (Additive.toMul x)
  change vFun (Additive.toMul x) = 0 ↔ _
  rw [hvFun_eq ha hb hab, sub_eq_zero, hfacZ_eq_iff ha hb]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    have hbu : a * (u : R) = b := hu
    have hmul : algebraMap R F b * algebraMap R F ((u⁻¹ : Rˣ) : R) = algebraMap R F a := by
      rw [← hbu, map_mul, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    have hbF : algebraMap R F b ≠ 0 :=
      (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hb
    apply mul_right_cancel₀ hbF
    rw [mul_comm, hmul, hab]
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    apply IsFractionRing.injective R F
    rw [map_mul, hab, ← hu, mul_comm (algebraMap R F (u : R)), mul_assoc, ← map_mul,
      Units.mul_inv, map_one, mul_one]

/-! ### Section 3: Free subgroups of free abelian groups and the Reconstruction Theorem -/

private lemma subgroup_of_finsupp_int_free {I : Type} (S : AddSubgroup (I →₀ ℤ)) :
    ∃ (J : Type), Nonempty (S ≃+ (J →₀ ℤ)) := by
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have hwf : WellFounded ((· < ·) : I → I → Prop) := WellOrderingRel.isWellOrder.wf
  let S_le (α : I) : Set S := { x | ∀ β ∈ x.1.support, β ≤ α }
  let posVal (α : I) : Set ℕ := { d | 0 < d ∧ ∃ x ∈ S_le α, x.1 α = (d : ℤ) }
  let J : Type := { α : I // (posVal α).Nonempty }
  let d (j : J) : ℕ := Nat.find j.2
  have hd_spec : ∀ j : J, 0 < d j ∧ ∃ x ∈ S_le j.1, x.1 j.1 = (d j : ℤ) :=
    fun j => Nat.find_spec j.2
  have hd_min : ∀ (j : J) (n : ℕ), n < d j → ¬ (0 < n ∧ ∃ x ∈ S_le j.1, x.1 j.1 = (n : ℤ)) :=
    fun j n hn => Nat.find_min j.2 hn
  let b (j : J) : S := Classical.choose (hd_spec j).2
  have hb_le : ∀ j : J, b j ∈ S_le j.1 := fun j => (Classical.choose_spec (hd_spec j).2).1
  have hb_val : ∀ j : J, (b j).1 j.1 = (d j : ℤ) := fun j => (Classical.choose_spec (hd_spec j).2).2
  have hdiv : ∀ (j : J) (x : S), x ∈ S_le j.1 → ∃ q : ℤ, x.1 j.1 = q * (d j : ℤ) := by
    intro j x hx
    have hdpos : (0 : ℤ) < (d j : ℤ) := Int.natCast_pos.mpr (hd_spec j).1
    let q : ℤ := x.1 j.1 / (d j : ℤ)
    let rem : ℤ := x.1 j.1 % (d j : ℤ)
    have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg _ (ne_of_gt hdpos)
    have hrem_lt : rem < (d j : ℤ) := Int.emod_lt_of_pos _ hdpos
    have hrem_eq : x.1 j.1 - q * (d j : ℤ) = rem := by
      have := Int.mul_ediv_add_emod (x.1 j.1) (d j : ℤ)
      linarith
    have hrem0 : rem = 0 := by
      by_contra hne
      have hrem_pos : 0 < rem := lt_of_le_of_ne hrem_nonneg (Ne.symm hne)
      let y : S := x - q • b j
      have hy_le : y ∈ S_le j.1 := by
        intro β hβ
        have hmem : β ∈ x.1.support ∨ β ∈ (b j).1.support := by
          by_contra hneither
          push Not at hneither
          have h1 : x.1 β = 0 := Finsupp.notMem_support_iff.mp hneither.1
          have h2 : (b j).1 β = 0 := Finsupp.notMem_support_iff.mp hneither.2
          apply Finsupp.mem_support_iff.mp hβ
          change x.1 β - q * (b j).1 β = 0
          rw [h1, h2, mul_zero, sub_zero]
        rcases hmem with h1 | h2
        · exact hx β h1
        · exact hb_le j β h2
      have hy_val : y.1 j.1 = (rem.toNat : ℤ) := by
        change x.1 j.1 - q * (b j).1 j.1 = (rem.toNat : ℤ)
        rw [hb_val j, hrem_eq, Int.toNat_of_nonneg hrem_nonneg]
      have hlt_nat : rem.toNat < d j := by omega
      have hpos_nat : 0 < rem.toNat := by omega
      exact hd_min j rem.toNat hlt_nat ⟨hpos_nat, y, hy_le, hy_val⟩
    exact ⟨q, by linarith⟩
  let Φ : (J →₀ ℤ) →+ S := Finsupp.liftAddHom fun j =>
    { toFun := fun c : ℤ => c • b j
      map_zero' := zero_zsmul _
      map_add' := fun c₁ c₂ => add_zsmul (b j) c₁ c₂ }
  have hΦ_apply : ∀ f : J →₀ ℤ, Φ f = f.sum fun j c => c • b j := fun f => rfl
  have hΦ_coeff : ∀ (f : J →₀ ℤ) (α : I),
      (Φ f).1 α = ∑ j ∈ f.support, f j * (b j).1 α := by
    intro f α
    rw [hΦ_apply, Finsupp.sum]
    have hcoe : (∑ j ∈ f.support, f j • b j).1 = ∑ j ∈ f.support, (f j • b j).1 :=
      map_sum S.subtype _ _
    rw [hcoe]
    change (∑ j ∈ f.support, f j • (b j).1) α = _
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hfne
    have hsupp_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hfne
    let img : Finset I := f.support.image Subtype.val
    have himg_ne : img.Nonempty := hsupp_ne.image Subtype.val
    let αmax : I := img.max' himg_ne
    have hαmax_mem : αmax ∈ img := Finset.max'_mem img himg_ne
    rcases Finset.mem_image.mp hαmax_mem with ⟨jmax, hjmax_mem, hjmax_eq⟩
    have hcoeff0 : (Φ f).1 αmax = 0 := by rw [hf]; rfl
    rw [hΦ_coeff] at hcoeff0
    have hsum : ∑ j ∈ f.support, f j * (b j).1 αmax = f jmax * (b jmax).1 αmax := by
      refine Finset.sum_eq_single jmax (fun j hj hjne => ?_) (fun hnot => absurd hjmax_mem hnot)
      have hle : j.1 ≤ αmax := Finset.le_max' img j.1 (Finset.mem_image_of_mem Subtype.val hj)
      have hlt : j.1 < αmax := lt_of_le_of_ne hle fun heq =>
        hjne (Subtype.ext (heq.trans hjmax_eq.symm))
      have hnot_supp : αmax ∉ (b j).1.support := fun hmem =>
        not_le_of_gt hlt (hb_le j αmax hmem)
      rw [Finsupp.notMem_support_iff.mp hnot_supp, mul_zero]
    rw [hsum, ← hjmax_eq, hb_val jmax] at hcoeff0
    have hfmax_ne : f jmax ≠ 0 := Finsupp.mem_support_iff.mp hjmax_mem
    have hd_ne : (d jmax : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt (hd_spec jmax).1)
    exact mul_ne_zero hfmax_ne hd_ne hcoeff0
  have hΦ_surj : Function.Surjective Φ := by
    have hrec : ∀ α : I, ∀ x : S, x ∈ S_le α → x ∈ Φ.range := by
      intro α
      refine hwf.induction (C := fun α => ∀ x : S, x ∈ S_le α → x ∈ Φ.range) α fun α ih x hx => ?_
      have hzero_at_α : ∀ y : S, y ∈ S_le α → y.1 α = 0 → y ∈ Φ.range := by
        intro y hy hyα
        by_cases hy0 : y = 0
        · rw [hy0]; exact Φ.range.zero_mem
        · have hsupp_ne : y.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr
            fun h0 => hy0 (Subtype.ext h0)
          let β : I := y.1.support.max' hsupp_ne
          have hβ_mem : β ∈ y.1.support := Finset.max'_mem _ hsupp_ne
          have hβ_le : β ≤ α := hy β hβ_mem
          have hβ_ne : β ≠ α := fun heq =>
            Finsupp.mem_support_iff.mp hβ_mem (heq.symm ▸ hyα)
          have hβ_lt : β < α := lt_of_le_of_ne hβ_le hβ_ne
          exact ih β hβ_lt y fun γ hγ => Finset.le_max' _ γ hγ
      by_cases hxα : x.1 α = 0
      · exact hzero_at_α x hx hxα
      · have hpos : (posVal α).Nonempty := by
          rcases lt_or_gt_of_ne hxα with hlt | hgt
          · refine ⟨(-x.1 α).toNat, by omega, -x, fun β hβ => ?_, ?_⟩
            · have hmem : β ∈ x.1.support := by
                rw [Finsupp.mem_support_iff] at hβ ⊢
                intro h0; apply hβ; change -(x.1 β) = 0; rw [h0, neg_zero]
              exact hx β hmem
            · change -(x.1 α) = ((-x.1 α).toNat : ℤ)
              omega
          · refine ⟨(x.1 α).toNat, by omega, x, hx, by omega⟩
        let j : J := ⟨α, hpos⟩
        obtain ⟨q, hq⟩ := hdiv j x hx
        let x' : S := x - q • b j
        have hx'_le : x' ∈ S_le α := by
          intro β hβ
          have hmem : β ∈ x.1.support ∨ β ∈ (b j).1.support := by
            by_contra hneither
            push Not at hneither
            apply Finsupp.mem_support_iff.mp hβ
            change x.1 β - q * (b j).1 β = 0
            rw [Finsupp.notMem_support_iff.mp hneither.1,
              Finsupp.notMem_support_iff.mp hneither.2, mul_zero, sub_zero]
          rcases hmem with h1 | h2
          · exact hx β h1
          · exact hb_le j β h2
        have hx'_α : x'.1 α = 0 := by
          change x.1 α - q * (b j).1 α = 0
          rw [hb_val j, hq, sub_self]
        have hx'_mem : x' ∈ Φ.range := hzero_at_α x' hx'_le hx'_α
        have hqb_mem : q • b j ∈ Φ.range := ⟨Finsupp.single j q, by
          rw [hΦ_apply, Finsupp.sum_single_index (zero_zsmul _)]⟩
        have hxeq : x = x' + q • b j := (sub_add_cancel x _).symm
        rw [hxeq]
        exact Φ.range.add_mem hx'_mem hqb_mem
    intro x
    by_cases hx0 : x = 0
    · exact ⟨0, by rw [map_zero, hx0]⟩
    · have hsupp_ne : x.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr
        fun h0 => hx0 (Subtype.ext h0)
      let α : I := x.1.support.max' hsupp_ne
      exact hrec α x fun β hβ => Finset.le_max' _ β hβ
  exact ⟨J, ⟨(AddEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm⟩⟩

private lemma addGroup_split_of_free_quotient {G I : Type} [AddCommGroup G]
    (M : AddSubgroup G) (ψ : G →+ (I →₀ ℤ)) (hker : ∀ g : G, ψ g = 0 ↔ g ∈ M) :
    ∃ (J : Type) (s : J → G) (e : G ≃+ M × (J →₀ ℤ)),
      ∀ (m : M) (f : J →₀ ℤ), e.symm (m, f) = m.1 + f.sum (fun j c => c • s j) := by
  obtain ⟨J, ⟨eRng⟩⟩ := subgroup_of_finsupp_int_free ψ.range
  let q : G →+ (J →₀ ℤ) := eRng.toAddMonoidHom.comp ψ.rangeRestrict
  have hq_surj : Function.Surjective q := eRng.surjective.comp ψ.rangeRestrict_surjective
  have hq_ker : ∀ g : G, q g = 0 ↔ g ∈ M := by
    intro g
    change eRng ⟨ψ g, g, rfl⟩ = 0 ↔ g ∈ M
    rw [map_eq_zero_iff eRng eRng.injective, ← hker g]
    exact Subtype.ext_iff
  let s (j : J) : G := Classical.choose (hq_surj (Finsupp.single j (1 : ℤ)))
  have hs : ∀ j : J, q (s j) = Finsupp.single j (1 : ℤ) :=
    fun j => Classical.choose_spec (hq_surj (Finsupp.single j (1 : ℤ)))
  let sec : (J →₀ ℤ) →+ G := Finsupp.liftAddHom fun j =>
    { toFun := fun c : ℤ => c • s j
      map_zero' := zero_zsmul _
      map_add' := fun c₁ c₂ => add_zsmul (s j) c₁ c₂ }
  have hq_sec : ∀ f : J →₀ ℤ, q (sec f) = f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single j c =>
      have h1 : sec (Finsupp.single j c) = c • s j :=
        Finsupp.sum_single_index (zero_zsmul _)
      rw [h1, map_zsmul, hs j, Finsupp.smul_single, smul_eq_mul, mul_one]
  let e : G ≃+ M × (J →₀ ℤ) :=
    { toFun := fun g =>
        (⟨g - sec (q g), (hq_ker _).mp (by rw [map_sub, hq_sec, sub_self])⟩, q g)
      invFun := fun p => p.1.1 + sec p.2
      left_inv := fun g => sub_add_cancel g _
      right_inv := fun ⟨m, f⟩ => by
        have hqm : q m.1 = 0 := (hq_ker m.1).mpr m.2
        have hqmf : q (m.1 + sec f) = f := by rw [map_add, hqm, zero_add, hq_sec]
        refine Prod.ext ?_ hqmf
        apply Subtype.ext
        change (m.1 + sec f) - sec (q (m.1 + sec f)) = m.1
        rw [hqmf, add_sub_cancel_right]
      map_add' := fun g₁ g₂ => by
        refine Prod.ext ?_ (map_add q g₁ g₂)
        apply Subtype.ext
        change g₁ + g₂ - sec (q (g₁ + g₂)) = (g₁ - sec (q g₁)) + (g₂ - sec (q g₂))
        rw [map_add q, map_add sec]
        abel }
  exact ⟨J, s, e, fun m f => rfl⟩

private lemma charZero_of_rat_hom {K : Type*} [Ring K] [Nontrivial K] (f : ℚ →+* K) :
    CharZero K :=
  ⟨fun m n h => Nat.cast_injective (f.injective (by simpa only [map_natCast] using h))⟩

private lemma rat_hom_eq_ratCast {K : Type*} [DivisionRing K] [CharZero K] (f : ℚ →+* K) (q : ℚ) :
    f q = (q : K) := by
  have h := map_ratCast f q
  rwa [Rat.cast_id] at h

private lemma subfield_ratCast_mem {K : Type*} [Field K] (S : Subfield K) (q : ℚ) : (q : K) ∈ S := by
  rw [Rat.cast_def]
  exact S.div_mem (S.intCast_mem q.num) (by
    have h := S.intCast_mem (q.den : ℤ)
    rwa [Int.cast_natCast] at h)

private lemma isTranscendenceBasis_of_split {G F : Type} [AddCommGroup G] [Field F]
    [IsDomain (AddMonoidAlgebra ℚ G)]
    (φ : FractionRing (AddMonoidAlgebra ℚ G) ≃+* F)
    (M : AddSubgroup G) (J : Type) (s : J → G) (eSplit : G ≃+ M × (J →₀ ℤ))
    (heSplit : ∀ (m : M) (f : J →₀ ℤ), eSplit.symm (m, f) = m.1 + f.sum (fun j c => c • s j)) :
    let mon : G → F := fun g => φ (algebraMap (AddMonoidAlgebra ℚ G) _ (AddMonoidAlgebra.single g 1))
    let K₀ : Subfield F := Subfield.closure (mon '' (M : Set G))
    IsTranscendenceBasis K₀ (fun j : J => mon (s j)) := by
  intro mon K₀
  let R := AddMonoidAlgebra ℚ G
  let FG := FractionRing R
  have : CharZero FG := charZero_of_rat_hom (algebraMap ℚ FG)
  have : CharZero F := charZero_of_rat_hom (φ.toRingHom.comp (algebraMap ℚ FG))
  let embed : R →+* F := φ.toRingHom.comp (algebraMap R FG)
  have hembed_inj : Function.Injective embed :=
    φ.injective.comp (IsFractionRing.injective R FG)
  have hmon_eq : ∀ g : G, mon g = embed (AddMonoidAlgebra.single g 1) := fun _ => rfl
  have hmon_zero : mon 0 = 1 := by
    rw [hmon_eq]; exact map_one embed
  have hmon_add : ∀ a b : G, mon (a + b) = mon a * mon b := fun a b => by
    rw [hmon_eq, hmon_eq, hmon_eq, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hmon_ne : ∀ g : G, mon g ≠ 0 := fun g => by
    intro h0
    have h1 : AddMonoidAlgebra.single g (1 : ℚ) = 0 :=
      hembed_inj (h0.trans (map_zero embed).symm)
    have := congr_arg (fun x : R => x.coeff g) h1
    simp at this
  have hmon_neg : ∀ g : G, mon (-g) = (mon g)⁻¹ := fun g => by
    apply mul_right_cancel₀ (hmon_ne g)
    rw [← hmon_add, neg_add_cancel, hmon_zero, inv_mul_cancel₀ (hmon_ne g)]
  let RM : Subring R :=
    { carrier := { r | ∀ g ∈ r.coeff.support, g ∈ M }
      mul_mem' := fun {a b} ha hb g hg => by
        rw [Finsupp.mem_support_iff] at hg
        have hsum : (a * b).coeff g =
            a.coeff.sum fun x cx => b.coeff.sum fun y cy => if x + y = g then cx * cy else 0 := by
          rw [AddMonoidAlgebra.coeff_mul]
        rw [hsum] at hg
        by_contra hnot
        apply hg
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [if_neg]
        intro hxy
        exact hnot (hxy ▸ M.add_mem (ha x hx) (hb y hy))
      one_mem' := fun g hg => by
        change g ∈ (AddMonoidAlgebra.single (0 : G) (1 : ℚ)).coeff.support at hg
        rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_apply] at hg
        by_contra hne
        have h0 : g ≠ 0 := fun h0 => hne (h0 ▸ M.zero_mem)
        exact hg (if_neg (Ne.symm h0))
      add_mem' := fun {a b} ha hb g hg => by
        rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
        · exact ha g h
        · exact hb g h
      zero_mem' := fun g hg => by simp at hg
      neg_mem' := fun {a} ha g hg => by
        apply ha g
        rw [Finsupp.mem_support_iff] at hg ⊢
        intro h0
        apply hg
        rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h0, neg_zero] }
  have hK₀_frac : ∀ k : K₀, ∃ a b : R, a ∈ RM ∧ b ∈ RM ∧ b ≠ 0 ∧ (k : F) * embed b = embed a := by
    let T : Subfield F :=
      { carrier := { z | ∃ a b : R, a ∈ RM ∧ b ∈ RM ∧ b ≠ 0 ∧ z * embed b = embed a }
        mul_mem' := by
          rintro z₁ z₂ ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, RM.mul_mem ha₁ ha₂, RM.mul_mem hb₁ hb₂,
            mul_ne_zero hb₁0 hb₂0, ?_⟩
          rw [map_mul, map_mul, ← h₁, ← h₂]; ring
        one_mem' := ⟨1, 1, RM.one_mem, RM.one_mem, one_ne_zero, by simp⟩
        add_mem' := by
          rintro z₁ z₂ ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
            RM.add_mem (RM.mul_mem ha₁ hb₂) (RM.mul_mem ha₂ hb₁),
            RM.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
          rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring
        zero_mem' := ⟨0, 1, RM.zero_mem, RM.one_mem, one_ne_zero, by simp⟩
        neg_mem' := by
          rintro z ⟨a, b, ha, hb, hb0, h⟩
          exact ⟨-a, b, RM.neg_mem ha, hb, hb0, by rw [map_neg, neg_mul, h]⟩
        inv_mem' := by
          rintro z ⟨a, b, ha, hb, hb0, h⟩
          by_cases ha0 : a = 0
          · rw [ha0, map_zero] at h
            have hbF : embed b ≠ 0 := (map_ne_zero_iff embed hembed_inj).mpr hb0
            have hz0 : z = 0 := (mul_eq_zero.mp h).resolve_right hbF
            rw [hz0, inv_zero]
            exact ⟨0, 1, RM.zero_mem, RM.one_mem, one_ne_zero, by simp⟩
          · refine ⟨b, a, hb, ha, ha0, ?_⟩
            have haF : embed a ≠ 0 := (map_ne_zero_iff embed hembed_inj).mpr ha0
            have hz0 : z ≠ 0 := fun hz => haF (by rw [← h, hz, zero_mul])
            rw [← h, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul] }
    have hle : K₀ ≤ T := Subfield.closure_le.mpr <| by
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨AddMonoidAlgebra.single m 1, 1, ?_, RM.one_mem, one_ne_zero, by simp [hmon_eq]⟩
      intro g hg
      rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_apply] at hg
      by_cases hmg : m = g
      · exact hmg ▸ hm
      · exact absurd (if_neg hmg) hg
    intro k
    exact hle k.2
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  constructor
  · rw [algebraicIndependent_iff]
    intro P hP
    by_contra hPne
    have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
    let aC (d : J →₀ ℕ) : R := Classical.choose (hK₀_frac (P.coeff d))
    let bC (d : J →₀ ℕ) : R := Classical.choose (Classical.choose_spec (hK₀_frac (P.coeff d)))
    have hC_spec : ∀ d : J →₀ ℕ, aC d ∈ RM ∧ bC d ∈ RM ∧ bC d ≠ 0 ∧
        ((P.coeff d : K₀) : F) * embed (bC d) = embed (aC d) :=
      fun d => Classical.choose_spec (Classical.choose_spec (hK₀_frac (P.coeff d)))
    let B : R := ∏ d ∈ P.support, bC d
    have hB_mem : B ∈ RM := RM.prod_mem fun d _ => (hC_spec d).2.1
    have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => (hC_spec d).2.2.1
    let A (d : J →₀ ℕ) : R := aC d * ∏ d' ∈ P.support.erase d, bC d'
    have hA_mem : ∀ d ∈ P.support, A d ∈ RM := fun d _ =>
      RM.mul_mem (hC_spec d).1 (RM.prod_mem fun d' _ => (hC_spec d').2.1)
    have hAB : ∀ d ∈ P.support, ((P.coeff d : K₀) : F) * embed B = embed (A d) := by
      intro d hd
      have hBsplit : B = bC d * ∏ d' ∈ P.support.erase d, bC d' :=
        (Finset.mul_prod_erase P.support bC hd).symm
      rw [hBsplit, map_mul, ← mul_assoc, (hC_spec d).2.2.2, ← map_mul]
    let expOf (d : J →₀ ℕ) : G := d.sum fun j n => (n : ℤ) • s j
    have hmon_prod : ∀ d : J →₀ ℕ,
        ∏ j ∈ d.support, (mon (s j)) ^ (d j) = mon (expOf d) := by
      intro d
      have hpow : ∀ (j : J) (n : ℕ), (mon (s j)) ^ n = mon ((n : ℤ) • s j) := by
        intro j n
        induction n with
        | zero => simp [hmon_zero]
        | succ n ih =>
          rw [pow_succ, ih, ← hmon_add, Nat.cast_succ, add_smul, one_zsmul]
      simp_rw [hpow]
      change ∏ j ∈ d.support, mon ((d j : ℤ) • s j) = mon (∑ j ∈ d.support, (d j : ℤ) • s j)
      induction d.support using Finset.induction_on with
      | empty => simp [hmon_zero]
      | insert j t hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, hmon_add]
    have haeval : embed (∑ d ∈ P.support, A d * AddMonoidAlgebra.single (expOf d) 1) = 0 := by
      rw [map_sum]
      have heq : ∑ d ∈ P.support, embed (A d * AddMonoidAlgebra.single (expOf d) 1) =
          embed B * MvPolynomial.aeval (fun j : J => mon (s j)) P := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [map_mul, ← hmon_eq, ← hmon_prod d, ← hAB d hd]
        change ((P.coeff d : K₀) : F) * embed B * _ = embed B * (((P.coeff d : K₀) : F) * _)
        ring
      rw [heq, hP, mul_zero]
    have hR0 : ∑ d ∈ P.support, A d * AddMonoidAlgebra.single (expOf d) 1 = 0 :=
      hembed_inj (haeval.trans (map_zero embed).symm)
    obtain ⟨d₀, hd₀⟩ := hsupp_ne
    have hAd₀ : A d₀ = 0 := by
      apply AddMonoidAlgebra.coeffEquiv.injective
      ext g
      change (A d₀).coeff g = 0
      by_cases hgM : g ∈ M
      · have h0 : (AddMonoidAlgebra.coeff (∑ d ∈ P.support, A d * AddMonoidAlgebra.single (expOf d) 1))
            (g + expOf d₀) = 0 := by
          rw [hR0]; rfl
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h0
        have hsingle_mul : ∀ (r : AddMonoidAlgebra ℚ G) (e x : G),
            (r * AddMonoidAlgebra.single e 1).coeff (x + e) = r.coeff x := by
          intro r e x
          have hu : UniqueAdd r.coeff.support (AddMonoidAlgebra.single e (1 : ℚ)).coeff.support x e := by
            intro a b _ hb hab
            have hb' : b = e := by
              rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_apply] at hb
              by_contra hne; exact hb (if_neg (Ne.symm hne))
            subst hb'
            exact ⟨add_right_cancel hab, rfl⟩
          have h := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one] at h
          exact h
        have hterm0 : ∀ d ∈ P.support, d ≠ d₀ →
            (AddMonoidAlgebra.coeff (A d * AddMonoidAlgebra.single (expOf d) 1)) (g + expOf d₀) = 0 := by
          intro d hd hne
          have hsub : g + expOf d₀ = (g + expOf d₀ - expOf d) + expOf d := by abel
          rw [hsub, hsingle_mul]
          by_contra hnz
          have hmemM : g + expOf d₀ - expOf d ∈ M := hA_mem d hd _ (Finsupp.mem_support_iff.mpr hnz)
          have hdiffM : expOf d₀ - expOf d ∈ M := by
            have := M.sub_mem hmemM hgM
            convert this using 1
            abel
          have hcast : ∀ e : J →₀ ℕ,
              eSplit (expOf e) = (0, e.mapRange (Nat.cast : ℕ → ℤ) (Nat.cast_zero)) := by
            intro e
            apply eSplit.symm.injective
            rw [eSplit.symm_apply_apply, heSplit 0 _]
            change expOf e = 0 + (e.mapRange (Nat.cast : ℕ → ℤ) (Nat.cast_zero)).sum fun j c => c • s j
            rw [zero_add]
            unfold expOf
            rw [Finsupp.sum_mapRange_index (fun _ => zero_zsmul _)]
          have hsub_snd : (eSplit (expOf d₀ - expOf d)).2 = 0 := by
            have h0M := heSplit ⟨expOf d₀ - expOf d, hdiffM⟩ 0
            simp only [Finsupp.sum_zero_index, add_zero] at h0M
            have := congr_arg (fun z => (eSplit z).2) h0M
            simpa using this.symm
          rw [map_sub, Prod.snd_sub, hcast d₀, hcast d, sub_eq_zero] at hsub_snd
          apply hne
          ext j
          have := congr_fun (congr_arg DFunLike.coe hsub_snd) j
          simp only [Finsupp.mapRange_apply] at this
          exact_mod_cast this.symm
        rw [Finset.sum_eq_single d₀ hterm0 (fun h => absurd hd₀ h), hsingle_mul] at h0
        exact h0
      · by_contra hnz
        exact hgM (hA_mem d₀ hd₀ g (Finsupp.mem_support_iff.mpr hnz))
    have hcoeff0 : ((P.coeff d₀ : K₀) : F) = 0 := by
      have h := hAB d₀ hd₀
      rw [hAd₀, map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero_iff embed hembed_inj).mpr hB_ne)
    exact (MvPolynomial.mem_support_iff.mp hd₀) (Subtype.ext hcoeff0)
  · let S : Subalgebra K₀ F := Algebra.adjoin K₀ (Set.range fun j : J => mon (s j))
    let T : Subfield F :=
      { carrier := { z | ∃ p q : S, (q : F) ≠ 0 ∧ (q : F) * z = (p : F) }
        mul_mem' := by
          rintro z₁ z₂ ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
          refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
          push_cast; rw [← h₁, ← h₂]; ring
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro z₁ z₂ ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
          refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
          push_cast; rw [← h₁, ← h₂]; ring
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        neg_mem' := by
          rintro z ⟨p, q, hq, h⟩
          exact ⟨-p, q, hq, by push_cast; rw [mul_neg, h]⟩
        inv_mem' := by
          rintro z ⟨p, q, hq, h⟩
          by_cases hp0 : (p : F) = 0
          · rw [hp0] at h
            have hz0 : z = 0 := (mul_eq_zero.mp h).resolve_left hq
            rw [hz0, inv_zero]
            exact ⟨0, 1, one_ne_zero, by simp⟩
          · refine ⟨q, p, hp0, ?_⟩
            have hz0 : z ≠ 0 := fun hz => hp0 (by rw [← h, hz, mul_zero])
            rw [← h, mul_assoc, mul_inv_cancel₀ hz0, mul_one] }
    have hK₀_le_T : K₀ ≤ T := fun k hk =>
      ⟨algebraMap K₀ S ⟨k, hk⟩, 1, one_ne_zero, by simp; rfl⟩
    have hmon_mem_T : ∀ g : G, mon g ∈ T := by
      intro g
      rcases hmf : eSplit g with ⟨m, f⟩
      have hg_eq : g = m.1 + f.sum fun j c => c • s j := by
        rw [← heSplit m f, ← hmf, eSplit.symm_apply_apply]
      rw [hg_eq, hmon_add]
      refine T.mul_mem (hK₀_le_T (Subfield.subset_closure ⟨m.1, m.2, rfl⟩)) ?_
      have hsj_mem : ∀ j : J, mon (s j) ∈ T := fun j =>
        ⟨⟨mon (s j), Algebra.subset_adjoin ⟨j, rfl⟩⟩, 1, one_ne_zero, by simp⟩
      have hsmul_mem : ∀ (j : J) (c : ℤ), mon (c • s j) ∈ T := by
        intro j c
        have hzpow : mon (c • s j) = (mon (s j)) ^ c := by
          induction c with
          | zero => simp [hmon_zero]
          | succ n ih =>
            rw [add_smul, one_zsmul, hmon_add, ih, zpow_add_one₀ (hmon_ne (s j))]
          | pred n ih =>
            rw [sub_smul, one_zsmul, sub_eq_add_neg, hmon_add, hmon_neg, ih,
              zpow_sub_one₀ (hmon_ne (s j))]
        rw [hzpow]
        exact T.zpow_mem (hsj_mem j) c
      change mon (∑ j ∈ f.support, f j • s j) ∈ T
      induction f.support using Finset.induction_on with
      | empty => simp [hmon_zero, T.one_mem]
      | insert j t hj ih =>
        rw [Finset.sum_insert hj, hmon_add]
        exact T.mul_mem (hsmul_mem j (f j)) ih
    have hembed_mem_T : ∀ r : R, embed r ∈ T := by
      intro r
      induction r using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact T.zero_mem
      | add a b ha hb => rw [map_add]; exact T.add_mem ha hb
      | single g c =>
        have hsc : AddMonoidAlgebra.single g c =
            AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single g 1 := by
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [hsc, map_mul]
        have hc : embed (AddMonoidAlgebra.single 0 c) = (c : F) := by
          change φ (algebraMap R FG (algebraMap ℚ R c)) = (c : F)
          rw [← IsScalarTower.algebraMap_apply ℚ R FG, rat_hom_eq_ratCast (algebraMap ℚ FG),
            map_ratCast]
        rw [hc]
        exact T.mul_mem (subfield_ratCast_mem T c) (hmon_mem_T g)
    have hT_top : ∀ z : F, z ∈ T := by
      intro z
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (φ.symm z)
      have hb : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
      have hbF : embed (b : R) ≠ 0 := (map_ne_zero_iff embed hembed_inj).mpr hb
      have hz_eq : z = embed a * (embed (b : R))⁻¹ := by
        have h1 : z * embed (b : R) = embed a := by
          have := congr_arg φ hab
          simpa [embed, map_mul] using this
        apply mul_right_cancel₀ hbF
        rw [mul_assoc, inv_mul_cancel₀ hbF, mul_one, h1]
      rw [hz_eq]
      exact T.mul_mem (hembed_mem_T a) (T.inv_mem (hembed_mem_T b.1))
    refine ⟨fun z => ?_⟩
    obtain ⟨p, q, hq, hqz⟩ := hT_top z
    refine ⟨Polynomial.C q * Polynomial.X - Polynomial.C p, ?_, ?_⟩
    · intro h0
      have hc1 := congr_arg (fun f : Polynomial S => f.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc1
      exact hq (congr_arg Subtype.val hc1)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change (q : F) * z - (p : F) = 0
      exact sub_eq_zero.mpr hqz

private lemma group_reconstruction {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (ιG : G →+ (ℕ → ℤ)) (hιG : Function.Injective ιG)
    (ιH : H →+ (ℕ → ℤ)) (hιH : Function.Injective ιH)
    [IsDomain (AddMonoidAlgebra ℚ G)] [IsDomain (AddMonoidAlgebra ℚ H)]
    (e : FractionRing (AddMonoidAlgebra ℚ G) ≃+* FractionRing (AddMonoidAlgebra ℚ H)) :
    Nonempty (G ≃+ H) := by
  have : TwoUniqueSums G := twoUniqueSums_of_embed ιG hιG
  have : TwoUniqueSums H := twoUniqueSums_of_embed ιH hιH
  have : UniqueFactorizationMonoid (AddMonoidAlgebra ℚ G) := ufd_addMonoidAlgebra_of_embed ιG hιG
  have : UniqueFactorizationMonoid (AddMonoidAlgebra ℚ H) := ufd_addMonoidAlgebra_of_embed ιH hιH
  let RG := AddMonoidAlgebra ℚ G
  let RH := AddMonoidAlgebra ℚ H
  let FG := FractionRing RG
  let FH := FractionRing RH
  have : CharZero FG := charZero_of_rat_hom (algebraMap ℚ FG)
  have : CharZero FH := charZero_of_rat_hom (algebraMap ℚ FH)
  let monG (g : G) : FG := algebraMap RG FG (AddMonoidAlgebra.single g 1)
  let monH (h : H) : FG := e.symm (algebraMap RH FH (AddMonoidAlgebra.single h 1))
  have hmonG_ne : ∀ g : G, monG g ≠ 0 := fun g h0 => by
    have h1 : AddMonoidAlgebra.single g (1 : ℚ) = 0 :=
      IsFractionRing.injective RG FG (h0.trans (map_zero (algebraMap RG FG)).symm)
    have := congr_arg (fun x : RG => x.coeff g) h1
    simp at this
  have hmonH_ne : ∀ h : H, monH h ≠ 0 := fun h h0 => by
    have h1 : AddMonoidAlgebra.single h (1 : ℚ) = 0 :=
      IsFractionRing.injective RH FH (e.symm.injective
        (h0.trans (map_zero (e.symm.toRingHom.comp (algebraMap RH FH))).symm))
    have := congr_arg (fun x : RH => x.coeff h) h1
    simp at this
  have hmonG_zero : monG 0 = 1 := map_one (algebraMap RG FG)
  have hmonH_zero : monH 0 = 1 := map_one (e.symm.toRingHom.comp (algebraMap RH FH))
  have hmonG_add : ∀ a b : G, monG (a + b) = monG a * monG b := fun a b => by
    change algebraMap RG FG (AddMonoidAlgebra.single (a + b) 1) = _
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hmonH_add : ∀ a b : H, monH (a + b) = monH a * monH b := fun a b => by
    change e.symm (algebraMap RH FH (AddMonoidAlgebra.single (a + b) 1)) = _
    rw [← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hmonG_neg : ∀ g : G, monG (-g) = (monG g)⁻¹ := fun g => by
    apply mul_right_cancel₀ (hmonG_ne g)
    rw [← hmonG_add, neg_add_cancel, hmonG_zero, inv_mul_cancel₀ (hmonG_ne g)]
  have hmonH_neg : ∀ h : H, monH (-h) = (monH h)⁻¹ := fun h => by
    apply mul_right_cancel₀ (hmonH_ne h)
    rw [← hmonH_add, neg_add_cancel, hmonH_zero, inv_mul_cancel₀ (hmonH_ne h)]
  have hrat_singleG : ∀ (c : ℚ) (g : G),
      algebraMap RG FG (AddMonoidAlgebra.single g c) = (c : FG) * monG g := by
    intro c g
    have h1 : AddMonoidAlgebra.single g c =
        AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single g 1 := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [h1, map_mul]
    congr 1
    change algebraMap RG FG (algebraMap ℚ RG c) = (c : FG)
    rw [← IsScalarTower.algebraMap_apply ℚ RG FG, rat_hom_eq_ratCast (algebraMap ℚ FG)]
  have hrat_singleH : ∀ (c : ℚ) (h : H),
      e.symm (algebraMap RH FH (AddMonoidAlgebra.single h c)) = (c : FG) * monH h := by
    intro c h
    have h1 : AddMonoidAlgebra.single h c =
        AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single h 1 := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [h1, map_mul, map_mul]
    congr 1
    have h2 : algebraMap RH FH (AddMonoidAlgebra.single 0 c) = (c : FH) := by
      change algebraMap RH FH (algebraMap ℚ RH c) = (c : FH)
      rw [← IsScalarTower.algebraMap_apply ℚ RH FH, rat_hom_eq_ratCast (algebraMap ℚ FH)]
    rw [h2, map_ratCast]
  let UG : Set FG := { x | ∃ (c : ℚ) (g : G), c ≠ 0 ∧ x = (c : FG) * monG g }
  let UH : Set FG := { x | ∃ (c : ℚ) (h : H), c ≠ 0 ∧ x = (c : FG) * monH h }
  have hUG_iff : ∀ x : FG, x ∈ UG ↔ ∃ u : RGˣ, algebraMap RG FG (u : RG) = x := by
    intro x
    constructor
    · rintro ⟨c, g, hc, rfl⟩
      have hu : IsUnit (AddMonoidAlgebra.single g c : RG) :=
        isUnit_addMonoidAlgebra_iff.mpr ⟨c, g, isUnit_iff_ne_zero.mpr hc, rfl⟩
      exact ⟨hu.unit, by rw [IsUnit.unit_spec, hrat_singleG]⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨c, g, hcu, hu_eq⟩ := isUnit_addMonoidAlgebra_iff.mp u.isUnit
      exact ⟨c, g, isUnit_iff_ne_zero.mp hcu, by rw [hu_eq, hrat_singleG]⟩
  have hUH_iff : ∀ x : FG, x ∈ UH ↔ ∃ u : RHˣ, e.symm (algebraMap RH FH (u : RH)) = x := by
    intro x
    constructor
    · rintro ⟨c, h, hc, rfl⟩
      have hu : IsUnit (AddMonoidAlgebra.single h c : RH) :=
        isUnit_addMonoidAlgebra_iff.mpr ⟨c, h, isUnit_iff_ne_zero.mpr hc, rfl⟩
      exact ⟨hu.unit, by rw [IsUnit.unit_spec, hrat_singleH]⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨c, h, hcu, hu_eq⟩ := isUnit_addMonoidAlgebra_iff.mp u.isUnit
      exact ⟨c, h, isUnit_iff_ne_zero.mp hcu, by rw [hu_eq, hrat_singleH]⟩
  have hUG_mul : ∀ {x y : FG}, x ∈ UG → y ∈ UG → x * y ∈ UG := by
    rintro _ _ ⟨c₁, g₁, hc₁, rfl⟩ ⟨c₂, g₂, hc₂, rfl⟩
    refine ⟨c₁ * c₂, g₁ + g₂, mul_ne_zero hc₁ hc₂, ?_⟩
    rw [Rat.cast_mul, hmonG_add]; ring
  have hUH_mul : ∀ {x y : FG}, x ∈ UH → y ∈ UH → x * y ∈ UH := by
    rintro _ _ ⟨c₁, h₁, hc₁, rfl⟩ ⟨c₂, h₂, hc₂, rfl⟩
    refine ⟨c₁ * c₂, h₁ + h₂, mul_ne_zero hc₁ hc₂, ?_⟩
    rw [Rat.cast_mul, hmonH_add]; ring
  have hUG_inv : ∀ {x : FG}, x ∈ UG → x⁻¹ ∈ UG := by
    rintro _ ⟨c, g, hc, rfl⟩
    refine ⟨c⁻¹, -g, inv_ne_zero hc, ?_⟩
    rw [mul_inv, Rat.cast_inv, hmonG_neg]
  have hUH_inv : ∀ {x : FG}, x ∈ UH → x⁻¹ ∈ UH := by
    rintro _ ⟨c, h, hc, rfl⟩
    refine ⟨c⁻¹, -h, inv_ne_zero hc, ?_⟩
    rw [mul_inv, Rat.cast_inv, hmonH_neg]
  have hUG_uniq : ∀ {c₁ c₂ : ℚ} {g₁ g₂ : G}, c₁ ≠ 0 → c₂ ≠ 0 →
      (c₁ : FG) * monG g₁ = (c₂ : FG) * monG g₂ → g₁ = g₂ := by
    intro c₁ c₂ g₁ g₂ hc₁ _ heq
    rw [← hrat_singleG, ← hrat_singleG] at heq
    have hR := IsFractionRing.injective RG FG heq
    have hc := congr_arg (fun x : RG => x.coeff g₁) hR
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, Finsupp.single_apply] at hc
    by_contra hne
    exact hc₁ (hc.trans (if_neg (Ne.symm hne)))
  have hUH_uniq : ∀ {c₁ c₂ : ℚ} {h₁ h₂ : H}, c₁ ≠ 0 → c₂ ≠ 0 →
      (c₁ : FG) * monH h₁ = (c₂ : FG) * monH h₂ → h₁ = h₂ := by
    intro c₁ c₂ h₁ h₂ hc₁ _ heq
    rw [← hrat_singleH, ← hrat_singleH] at heq
    have hR := IsFractionRing.injective RH FH (e.symm.injective heq)
    have hc := congr_arg (fun x : RH => x.coeff h₁) hR
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, Finsupp.single_apply] at hc
    by_contra hne
    exact hc₁ (hc.trans (if_neg (Ne.symm hne)))
  let W : Set FG := UG ∩ UH
  let MG : AddSubgroup G :=
    { carrier := { g | monG g ∈ W }
      add_mem' := fun {a b} ha hb => by
        change monG (a + b) ∈ W
        rw [hmonG_add]; exact ⟨hUG_mul ha.1 hb.1, hUH_mul ha.2 hb.2⟩
      zero_mem' := by
        change monG 0 ∈ W
        rw [hmonG_zero]
        exact ⟨⟨1, 0, one_ne_zero, by simp [hmonG_zero]⟩, ⟨1, 0, one_ne_zero, by simp [hmonH_zero]⟩⟩
      neg_mem' := fun {a} ha => by
        change monG (-a) ∈ W
        rw [hmonG_neg]; exact ⟨hUG_inv ha.1, hUH_inv ha.2⟩ }
  let MH : AddSubgroup H :=
    { carrier := { h | monH h ∈ W }
      add_mem' := fun {a b} ha hb => by
        change monH (a + b) ∈ W
        rw [hmonH_add]; exact ⟨hUG_mul ha.1 hb.1, hUH_mul ha.2 hb.2⟩
      zero_mem' := by
        change monH 0 ∈ W
        rw [hmonH_zero]
        exact ⟨⟨1, 0, one_ne_zero, by simp [hmonG_zero]⟩, ⟨1, 0, one_ne_zero, by simp [hmonH_zero]⟩⟩
      neg_mem' := fun {a} ha => by
        change monH (-a) ∈ W
        rw [hmonH_neg]; exact ⟨hUG_inv ha.1, hUH_inv ha.2⟩ }
  have hMG_to_MH : ∀ g : MG, ∃ h : MH, ∃ c : ℚ, c ≠ 0 ∧ monG g.1 = (c : FG) * monH h.1 := by
    intro g
    obtain ⟨c, h, hc, hgh⟩ := g.2.2
    have hhW : monH h ∈ W := by
      refine ⟨⟨c⁻¹, g.1, inv_ne_zero hc, ?_⟩, ⟨1, h, one_ne_zero, by simp⟩⟩
      have hcF : (c : FG) ≠ 0 := Rat.cast_ne_zero.mpr hc
      rw [hgh, Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hcF, one_mul]
    exact ⟨⟨h, hhW⟩, c, hc, hgh⟩
  have hMH_to_MG : ∀ h : MH, ∃ g : MG, ∃ c : ℚ, c ≠ 0 ∧ monH h.1 = (c : FG) * monG g.1 := by
    intro h
    obtain ⟨c, g, hc, hhg⟩ := h.2.1
    have hgW : monG g ∈ W := by
      refine ⟨⟨1, g, one_ne_zero, by simp⟩, ⟨c⁻¹, h.1, inv_ne_zero hc, ?_⟩⟩
      have hcF : (c : FG) ≠ 0 := Rat.cast_ne_zero.mpr hc
      rw [hhg, Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hcF, one_mul]
    exact ⟨⟨g, hgW⟩, c, hc, hhg⟩
  let fMG (g : MG) : MH := Classical.choose (hMG_to_MH g)
  let fMH (h : MH) : MG := Classical.choose (hMH_to_MG h)
  have hfMG_spec : ∀ g : MG, ∃ c : ℚ, c ≠ 0 ∧ monG g.1 = (c : FG) * monH (fMG g).1 :=
    fun g => Classical.choose_spec (hMG_to_MH g)
  have hfMH_spec : ∀ h : MH, ∃ c : ℚ, c ≠ 0 ∧ monH h.1 = (c : FG) * monG (fMH h).1 :=
    fun h => Classical.choose_spec (hMH_to_MG h)
  let eMG_MH : MG ≃+ MH :=
    { toFun := fMG
      invFun := fMH
      left_inv := fun g => by
        obtain ⟨c₁, hc₁, h₁⟩ := hfMG_spec g
        obtain ⟨c₂, hc₂, h₂⟩ := hfMH_spec (fMG g)
        apply Subtype.ext
        have hEq : ((1 : ℚ) : FG) * monG g.1 = ((c₁ * c₂ : ℚ) : FG) * monG (fMH (fMG g)).1 := by
          rw [Rat.cast_one, one_mul, h₁, h₂, Rat.cast_mul, mul_assoc]
        exact (hUG_uniq one_ne_zero (mul_ne_zero hc₁ hc₂) hEq).symm
      right_inv := fun h => by
        obtain ⟨c₁, hc₁, h₁⟩ := hfMH_spec h
        obtain ⟨c₂, hc₂, h₂⟩ := hfMG_spec (fMH h)
        apply Subtype.ext
        have hEq : ((1 : ℚ) : FG) * monH h.1 = ((c₁ * c₂ : ℚ) : FG) * monH (fMG (fMH h)).1 := by
          rw [Rat.cast_one, one_mul, h₁, h₂, Rat.cast_mul, mul_assoc]
        exact (hUH_uniq one_ne_zero (mul_ne_zero hc₁ hc₂) hEq).symm
      map_add' := fun g₁ g₂ => by
        obtain ⟨c₁, hc₁, h₁⟩ := hfMG_spec g₁
        obtain ⟨c₂, hc₂, h₂⟩ := hfMG_spec g₂
        obtain ⟨c₃, hc₃, h₃⟩ := hfMG_spec (g₁ + g₂)
        apply Subtype.ext
        have hEq : (c₃ : FG) * monH (fMG (g₁ + g₂)).1 =
            ((c₁ * c₂ : ℚ) : FG) * monH ((fMG g₁).1 + (fMG g₂).1) := by
          rw [← h₃, AddSubgroup.coe_add, hmonG_add, h₁, h₂, Rat.cast_mul, hmonH_add]
          ring
        exact hUH_uniq hc₃ (mul_ne_zero hc₁ hc₂) hEq }
  obtain ⟨vH, hvH⟩ := ufd_factorMap (R := RH)
  obtain ⟨vG, hvG⟩ := ufd_factorMap (R := RG)
  let monG_unit (g : G) : FGˣ := Units.mk0 (monG g) (hmonG_ne g)
  let monH_unit (h : H) : FGˣ := Units.mk0 (monH h) (hmonH_ne h)
  let ψG : G →+ ({ a : Associates RH // Irreducible a } →₀ ℤ) :=
    { toFun := fun g => vH (Additive.ofMul (Units.map e.toMonoidHom (monG_unit g)))
      map_zero' := by
        have h1 : Units.map e.toMonoidHom (monG_unit 0) = 1 := by
          ext; simp [monG_unit, hmonG_zero]
        rw [h1]; exact map_zero vH
      map_add' := fun a b => by
        have hmul : Units.map e.toMonoidHom (monG_unit (a + b)) =
            Units.map e.toMonoidHom (monG_unit a) * Units.map e.toMonoidHom (monG_unit b) := by
          ext; simp [monG_unit, hmonG_add]
        rw [hmul]; exact map_add vH _ _ }
  have hψG_ker : ∀ g : G, ψG g = 0 ↔ g ∈ MG := by
    intro g
    change vH (Additive.ofMul (Units.map e.toMonoidHom (monG_unit g))) = 0 ↔ monG g ∈ W
    rw [hvH]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨⟨1, g, one_ne_zero, by simp⟩, (hUH_iff _).mpr ⟨u, ?_⟩⟩
      have hu' : algebraMap RH FH (u : RH) = e (monG g) := hu
      rw [hu', e.symm_apply_apply]
    · intro hW
      obtain ⟨u, hu⟩ := (hUH_iff _).mp hW.2
      exact ⟨u, by change algebraMap RH FH (u : RH) = e (monG g); rw [← hu, e.apply_symm_apply]⟩
  let ψH : H →+ ({ a : Associates RG // Irreducible a } →₀ ℤ) :=
    { toFun := fun h => vG (Additive.ofMul (monH_unit h))
      map_zero' := by
        have h1 : monH_unit 0 = 1 := by ext; simp [monH_unit, hmonH_zero]
        rw [h1]; exact map_zero vG
      map_add' := fun a b => by
        have hmul : monH_unit (a + b) = monH_unit a * monH_unit b := by
          ext; simp [monH_unit, hmonH_add]
        rw [hmul]; exact map_add vG _ _ }
  have hψH_ker : ∀ h : H, ψH h = 0 ↔ h ∈ MH := by
    intro h
    change vG (Additive.ofMul (monH_unit h)) = 0 ↔ monH h ∈ W
    rw [hvG]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(hUG_iff _).mpr ⟨u, hu⟩, ⟨1, h, one_ne_zero, by simp⟩⟩
    · intro hW
      exact (hUG_iff _).mp hW.1
  obtain ⟨JG, sG, eSplitG, heSplitG⟩ := addGroup_split_of_free_quotient MG ψG hψG_ker
  obtain ⟨JH, sH, eSplitH, heSplitH⟩ := addGroup_split_of_free_quotient MH ψH hψH_ker
  have hK₀G_eq : Subfield.closure (monG '' (MG : Set G)) = Subfield.closure W := by
    apply le_antisymm
    · refine Subfield.closure_le.mpr ?_
      rintro _ ⟨g, hg, rfl⟩
      exact Subfield.subset_closure hg
    · refine Subfield.closure_le.mpr ?_
      rintro w hw
      obtain ⟨c, g, hc, rfl⟩ := hw.1
      have hgMG : g ∈ MG := by
        change monG g ∈ W
        have h1 : monG g = ((c⁻¹ : ℚ) : FG) * ((c : FG) * monG g) := by
          rw [← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hc, Rat.cast_one, one_mul]
        rw [h1]
        have hcinv_UG : ((c⁻¹ : ℚ) : FG) ∈ UG := ⟨c⁻¹, 0, inv_ne_zero hc, by simp [hmonG_zero]⟩
        have hcinv_UH : ((c⁻¹ : ℚ) : FG) ∈ UH := ⟨c⁻¹, 0, inv_ne_zero hc, by simp [hmonH_zero]⟩
        exact ⟨hUG_mul hcinv_UG hw.1, hUH_mul hcinv_UH hw.2⟩
      exact Subfield.mul_mem _ (subfield_ratCast_mem _ c)
        (Subfield.subset_closure ⟨g, hgMG, rfl⟩)
  have hK₀H_eq : Subfield.closure (monH '' (MH : Set H)) = Subfield.closure W := by
    apply le_antisymm
    · refine Subfield.closure_le.mpr ?_
      rintro _ ⟨h, hh, rfl⟩
      exact Subfield.subset_closure hh
    · refine Subfield.closure_le.mpr ?_
      rintro w hw
      obtain ⟨c, h, hc, rfl⟩ := hw.2
      have hhMH : h ∈ MH := by
        change monH h ∈ W
        have h1 : monH h = ((c⁻¹ : ℚ) : FG) * ((c : FG) * monH h) := by
          rw [← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hc, Rat.cast_one, one_mul]
        rw [h1]
        have hcinv_UG : ((c⁻¹ : ℚ) : FG) ∈ UG := ⟨c⁻¹, 0, inv_ne_zero hc, by simp [hmonG_zero]⟩
        have hcinv_UH : ((c⁻¹ : ℚ) : FG) ∈ UH := ⟨c⁻¹, 0, inv_ne_zero hc, by simp [hmonH_zero]⟩
        exact ⟨hUG_mul hcinv_UG hw.1, hUH_mul hcinv_UH hw.2⟩
      exact Subfield.mul_mem _ (subfield_ratCast_mem _ c)
        (Subfield.subset_closure ⟨h, hhMH, rfl⟩)
  have hBG : IsTranscendenceBasis (Subfield.closure (monG '' (MG : Set G)))
      (fun j : JG => monG (sG j)) :=
    isTranscendenceBasis_of_split (RingEquiv.refl FG) MG JG sG eSplitG heSplitG
  have hBH : IsTranscendenceBasis (Subfield.closure (monH '' (MH : Set H)))
      (fun j : JH => monH (sH j)) :=
    isTranscendenceBasis_of_split e.symm MH JH sH eSplitH heSplitH
  rw [hK₀G_eq] at hBG
  rw [hK₀H_eq] at hBH
  have hcard : Cardinal.mk JG = Cardinal.mk JH := hBG.cardinalMk_eq hBH
  obtain ⟨eIdx⟩ := Cardinal.eq.mp hcard
  let eFinsupp : (JG →₀ ℤ) ≃+ (JH →₀ ℤ) :=
    { toFun := Finsupp.equivMapDomain eIdx
      invFun := Finsupp.equivMapDomain eIdx.symm
      left_inv := fun f => by ext j; simp [Finsupp.equivMapDomain_apply]
      right_inv := fun f => by ext j; simp [Finsupp.equivMapDomain_apply]
      map_add' := fun f g => by ext j; simp [Finsupp.equivMapDomain_apply] }
  exact ⟨eSplitG.trans ((eMG_MH.prodCongr eFinsupp).trans eSplitH.symm)⟩

/-! ### Section 4: Rational function fields and final theorem -/

open Polynomial in
private noncomputable def fractionRing_laurent_equiv_ratFunc {R : Type} [CommRing R] [IsDomain R] :
    FractionRing (LaurentPolynomial R) ≃+* RatFunc (FractionRing R) := by
  let K := FractionRing R
  letI := Polynomial.algebra R K
  have := Polynomial.isLocalization (nonZeroDivisors R) K
  have hi := (IsFractionRing.injective K[X] (RatFunc K)).comp (map_injective _ (IsFractionRing.injective R K))
  have : IsFractionRing R[X] (RatFunc K) := by
    have : FaithfulSMul R[X] (RatFunc K) := (faithfulSMul_iff_algebraMap_injective ..).2 hi
    refine .of_field _ _ fun z => ?_
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective K[X] z
    obtain ⟨⟨p, a⟩, rfl⟩ := IsLocalization.mk'_surjective ((nonZeroDivisors R).map C) p
    obtain ⟨⟨q, b⟩, rfl⟩ := IsLocalization.mk'_surjective ((nonZeroDivisors R).map C) q
    refine ⟨p * b, q * a, ?_⟩
    simp only [IsScalarTower.algebraMap_apply R[X] K[X] (RatFunc K), map_mul]
    have h1 := congr_arg (algebraMap K[X] (RatFunc K)) (IsLocalization.mk'_spec K[X] p a)
    have h2 := congr_arg (algebraMap K[X] (RatFunc K)) (IsLocalization.mk'_spec K[X] q b)
    have ha := ((IsLocalization.map_units K[X] a).map (algebraMap K[X] (RatFunc K))).ne_zero
    have hb := ((IsLocalization.map_units K[X] b).map (algebraMap K[X] (RatFunc K))).ne_zero
    simp only [map_mul] at h1 h2
    rw [← h1, ← h2]
    field_simp
  letI : Algebra (LaurentPolynomial R) (RatFunc K) := (IsLocalization.Away.lift (S := LaurentPolynomial R)
    (X : R[X]) (g := algebraMap R[X] (RatFunc K)) (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hi).2 X_ne_zero))).toAlgebra
  have : IsScalarTower R[X] (LaurentPolynomial R) (RatFunc K) :=
    .of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq _ _ x).symm
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (X : R[X]))
    (LaurentPolynomial R) (RatFunc K)
  exact (FractionRing.algEquiv _ _).toRingEquiv

private noncomputable def fractionRing_prod_int_equiv_ratFunc {G : Type} [AddCommGroup G]
    [TwoUniqueSums G] :
    FractionRing (AddMonoidAlgebra ℚ (G × ℤ)) ≃+* RatFunc (FractionRing (AddMonoidAlgebra ℚ G)) :=
  (IsFractionRing.ringEquivOfRingEquiv (((AddMonoidAlgebra.mapDomainRingEquiv ℚ
    (AddEquiv.prodComm (M := G) (N := ℤ))).trans AddMonoidAlgebra.curryRingEquiv :
      AddMonoidAlgebra ℚ (G × ℤ) ≃+* LaurentPolynomial (AddMonoidAlgebra ℚ G)))).trans
    fractionRing_laurent_equiv_ratFunc

end MSE2000333

theorem OMA.solution : type_of% @OMA.S_mse_2000333.main := by
  open MSE2000333 in
  have : TwoUniqueSums RickardA := twoUniqueSums_of_embed rickardEmbed rickardEmbed_injective
  have : TwoUniqueSums (RickardA × ℤ) :=
    twoUniqueSums_of_embed rickardProdIntEmbed rickardProdIntEmbed_injective
  let F := FractionRing (AddMonoidAlgebra ℚ RickardA)
  refine ⟨F, inferInstance, ⟨(IsFractionRing.ringEquivOfRingEquiv (AddMonoidAlgebra.mapDomainRingEquiv ℚ
    rickardShiftEquiv)).trans ((fractionRing_prod_int_equiv_ratFunc (G := RickardA × ℤ)).trans
      (IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (fractionRing_prod_int_equiv_ratFunc (G := RickardA)))))⟩,
    ⟨fun e => ?_⟩⟩
  obtain ⟨eGrp⟩ := group_reconstruction rickardEmbed rickardEmbed_injective
    rickardProdIntEmbed rickardProdIntEmbed_injective (e.trans fractionRing_prod_int_equiv_ratFunc.symm)
  exact rickard_not_iso_prod_int.false eGrp
