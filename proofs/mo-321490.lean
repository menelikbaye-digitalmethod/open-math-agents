import OMAStatements.S_mo_321490

/-!
# Index of the congruence subgroups of PGL2 over the p-adic integers

Proof of `OMA.S_mo_321490.main`.
For a prime `p` and `n > 0`, let `Γ k := congruence p k` be the `k`-th principal congruence
subgroup of `GL2(Z_p)`.
1. We characterize `Γ k` entrywise (`g - 1` has entries divisible by `p^k`) and prove
   `Γ (n + 1) ≤ Γ n`.
2. Using unipotent test matrices in `Γ k`, we prove that `Subgroup.center ↥(Γ k)` consists
   precisely of the scalar matrices in `Γ k`, which immediately yields
   `f.ker = Subgroup.center ↥(Γ (n + 1))`.
3. Taking the `(n)`-adic logarithm `(g - 1) / p^n mod p` of the upper-right, lower-left, and
   difference of diagonal entries gives a surjective homomorphism from `Γ n / Z(Γ n)` onto
   `(ZMod (p ^ 1))^3` whose kernel is exactly `f.range`, whence `f.range.index = p ^ 3`.
-/

namespace OMA.Proof_mo_321490

open OMA.S_mo_321490

private lemma p_ne_zero (p : ℕ) [Fact p.Prime] : (p : PadicInt p) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma toZModPow_eq_zero_iff (p : ℕ) [Fact p.Prime] (k : ℕ) (x : PadicInt p) :
    PadicInt.toZModPow k x = 0 ↔ (p : PadicInt p) ^ k ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private lemma toZModPow_one_p_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    PadicInt.toZModPow 1 ((p : PadicInt p) ^ n) = 0 := by
  rw [toZModPow_eq_zero_iff, pow_one]
  exact dvd_pow_self _ hn.ne'

private lemma isUnit_one_add_p_pow_mul (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)
    (y : PadicInt p) : IsUnit (1 + (p : PadicInt p) ^ n * y) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  have h1 : PadicInt.toZMod (1 + (p : PadicInt p) ^ n * y) = 1 := by
    simp [map_add, map_one, map_mul, map_pow, map_natCast, zero_pow hn.ne']
  rw [h1]
  exact one_ne_zero

private lemma mem_congruence_iff (p : ℕ) [Fact p.Prime] (k : ℕ)
    (g : (Matrix (Fin 2) (Fin 2) (PadicInt p))ˣ) :
    g ∈ congruence p k ↔
      ∀ i j : Fin 2, (p : PadicInt p) ^ k ∣
        (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) i j) := by
  simp only [congruence, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  constructor
  · intro h i j
    rw [← toZModPow_eq_zero_iff, map_sub, sub_eq_zero]
    have hij := congr_fun (congr_fun h i) j
    fin_cases i <;> fin_cases j <;> simpa using hij
  · intro h
    ext i j
    have hij := (toZModPow_eq_zero_iff p k _).mpr (h i j)
    rw [map_sub, sub_eq_zero] at hij
    fin_cases i <;> fin_cases j <;> simpa using hij

private lemma congruence_le (p : ℕ) [Fact p.Prime] (n : ℕ) :
    congruence p (n + 1) ≤ congruence p n := by
  intro g hg
  rw [mem_congruence_iff] at hg ⊢
  intro i j
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) (hg i j)

private noncomputable def unipotentUpper (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Matrix (Fin 2) (Fin 2) (PadicInt p))ˣ where
  val := !![1, (p : PadicInt p) ^ k; 0, 1]
  inv := !![1, -((p : PadicInt p) ^ k); 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def unipotentLower (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Matrix (Fin 2) (Fin 2) (PadicInt p))ˣ where
  val := !![1, 0; (p : PadicInt p) ^ k, 1]
  inv := !![1, 0; -((p : PadicInt p) ^ k), 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma unipotentUpper_mem (p : ℕ) [Fact p.Prime] (k : ℕ) :
    unipotentUpper p k ∈ congruence p k := by
  rw [mem_congruence_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [unipotentUpper]

private lemma unipotentLower_mem (p : ℕ) [Fact p.Prime] (k : ℕ) :
    unipotentLower p k ∈ congruence p k := by
  rw [mem_congruence_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [unipotentLower]

private lemma mem_center_iff (p : ℕ) [Fact p.Prime] (k : ℕ) (g : ↥(congruence p k)) :
    g ∈ Subgroup.center ↥(congruence p k) ↔
      g.1.val 0 1 = 0 ∧ g.1.val 1 0 = 0 ∧ g.1.val 0 0 = g.1.val 1 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hcomm
    have h1 := hcomm ⟨unipotentUpper p k, unipotentUpper_mem p k⟩
    have h2 := hcomm ⟨unipotentLower p k, unipotentLower_mem p k⟩
    have hc1 : ∀ i j,
        ((⟨unipotentUpper p k, unipotentUpper_mem p k⟩ : ↥(congruence p k)) * g).1.val i j =
        (g * ⟨unipotentUpper p k, unipotentUpper_mem p k⟩).1.val i j :=
      fun i j => by rw [h1]
    have hc2 : ∀ i j,
        ((⟨unipotentLower p k, unipotentLower_mem p k⟩ : ↥(congruence p k)) * g).1.val i j =
        (g * ⟨unipotentLower p k, unipotentLower_mem p k⟩).1.val i j :=
      fun i j => by rw [h2]
    have hpow : (p : PadicInt p) ^ k ≠ 0 := pow_ne_zero k (p_ne_zero p)
    have e10 : g.1.val 1 0 = 0 := by
      have h00 := hc1 0 0
      simp [unipotentUpper, Matrix.mul_apply, Fin.sum_univ_two, hpow] at h00
      exact h00
    have e01 : g.1.val 0 1 = 0 := by
      have h00 := hc2 0 0
      simp [unipotentLower, Matrix.mul_apply, Fin.sum_univ_two, hpow] at h00
      exact h00
    have e0011 : g.1.val 0 0 = g.1.val 1 1 := by
      have h01 := hc1 0 1
      simp [unipotentUpper, Matrix.mul_apply, Fin.sum_univ_two] at h01
      have h01' : (p : PadicInt p) ^ k * g.1.val 0 0 = (p : PadicInt p) ^ k * g.1.val 1 1 := by
        linear_combination -h01
      exact mul_left_cancel₀ hpow h01'
    exact ⟨e01, e10, e0011⟩
  · rintro ⟨e01, e10, e0011⟩ h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e01, e10, e0011] <;> ring

private noncomputable def matOf {p n : ℕ} [Fact p.Prime] (g : ↥(congruence p n))
    (i j : Fin 2) : PadicInt p :=
  ((mem_congruence_iff p n g.1).mp g.2 i j).choose

private lemma matOf_spec {p n : ℕ} [Fact p.Prime] (g : ↥(congruence p n)) (i j : Fin 2) :
    g.1.val i j = (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) i j +
      (p : PadicInt p) ^ n * matOf g i j := by
  have hs := ((mem_congruence_iff p n g.1).mp g.2 i j).choose_spec
  change g.1.val i j - (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) i j =
    (p : PadicInt p) ^ n * matOf g i j at hs
  rw [← hs]
  ring

private lemma matOf_eq_of_eq {p n : ℕ} [Fact p.Prime] (g : ↥(congruence p n))
    (i j : Fin 2) {c : PadicInt p}
    (hc : g.1.val i j = (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) i j +
      (p : PadicInt p) ^ n * c) :
    matOf g i j = c := by
  apply mul_left_cancel₀ (pow_ne_zero n (p_ne_zero p))
  have hs := matOf_spec g i j
  rw [hs] at hc
  exact add_left_cancel hc

private lemma matOf_one {p n : ℕ} [Fact p.Prime] (i j : Fin 2) :
    matOf (1 : ↥(congruence p n)) i j = 0 := by
  apply matOf_eq_of_eq
  simp

private lemma toZModPow_one_matOf_mul {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (g h : ↥(congruence p n)) (i j : Fin 2) :
    PadicInt.toZModPow 1 (matOf (g * h) i j) =
      PadicInt.toZModPow 1 (matOf g i j) + PadicInt.toZModPow 1 (matOf h i j) := by
  have heq : (g * h).1.val i j = (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) i j +
      (p : PadicInt p) ^ n * (matOf g i j + matOf h i j +
        (p : PadicInt p) ^ n * (matOf g i 0 * matOf h 0 j + matOf g i 1 * matOf h 1 j)) := by
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, matOf_spec] <;> ring
  rw [matOf_eq_of_eq (g * h) i j heq]
  simp [map_add, map_mul, toZModPow_one_p_pow p hn]

private noncomputable def logHom (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ↥(congruence p n) →* Multiplicative (ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1)) where
  toFun g := Multiplicative.ofAdd
    (PadicInt.toZModPow 1 (matOf g 0 1),
     PadicInt.toZModPow 1 (matOf g 1 0),
     PadicInt.toZModPow 1 (matOf g 0 0) - PadicInt.toZModPow 1 (matOf g 1 1))
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp [matOf_one]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    ext <;> (simp [toZModPow_one_matOf_mul hn]; try ring)

private lemma logHom_center (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)
    (z : ↥(congruence p n)) (hz : z ∈ Subgroup.center ↥(congruence p n)) :
    logHom p hn z = 1 := by
  obtain ⟨e01, e10, e0011⟩ := (mem_center_iff p n z).mp hz
  have m01 : matOf z 0 1 = 0 := matOf_eq_of_eq z 0 1 (by simp [e01])
  have m10 : matOf z 1 0 = 0 := matOf_eq_of_eq z 1 0 (by simp [e10])
  have m0011 : matOf z 0 0 = matOf z 1 1 := by
    apply matOf_eq_of_eq
    simpa [e0011] using matOf_spec z 1 1
  apply Multiplicative.toAdd.injective
  simp [logHom, m01, m10, m0011]

private noncomputable def barLog (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    (↥(congruence p n) ⧸ Subgroup.center ↥(congruence p n)) →*
      Multiplicative (ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1)) :=
  QuotientGroup.lift (Subgroup.center ↥(congruence p n)) (logHom p hn) (logHom_center p hn)

private lemma ker_barLog_eq_range (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    (barLog p hn).ker =
      ((QuotientGroup.mk' (Subgroup.center ↥(congruence p n))).comp
        (Subgroup.inclusion (congruence_le p n))).range := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, barLog]
    constructor
    · intro hlog
      have htuple := congr_arg Multiplicative.toAdd hlog
      simp only [logHom, toAdd_one] at htuple
      have h01 : PadicInt.toZModPow 1 (matOf g 0 1) = 0 := congr_arg Prod.fst htuple
      have h10 : PadicInt.toZModPow 1 (matOf g 1 0) = 0 :=
        congr_arg (fun t => t.2.1) htuple
      have hdiag : PadicInt.toZModPow 1 (matOf g 0 0) - PadicInt.toZModPow 1 (matOf g 1 1) = 0 :=
        congr_arg (fun t => t.2.2) htuple
      rw [sub_eq_zero, ← sub_eq_zero (b := PadicInt.toZModPow 1 (matOf g 1 1)), ← map_sub] at hdiag
      rw [toZModPow_eq_zero_iff, pow_one] at h01 h10 hdiag
      set a : PadicInt p := g.1.val 0 0 with ha_def
      have ha_eq : a = 1 + (p : PadicInt p) ^ n * matOf g 0 0 := by
        simpa [ha_def] using matOf_spec g 0 0
      have ha_unit : IsUnit a := ha_eq ▸ isUnit_one_add_p_pow_mul p hn (matOf g 0 0)
      let b : PadicInt p := ↑(ha_unit.unit⁻¹)
      have hab : a * b = 1 := ha_unit.mul_val_inv
      have hba : b * a = 1 := ha_unit.val_inv_mul
      let zU : (Matrix (Fin 2) (Fin 2) (PadicInt p))ˣ :=
        { val := a • (1 : Matrix (Fin 2) (Fin 2) (PadicInt p))
          inv := b • (1 : Matrix (Fin 2) (Fin 2) (PadicInt p))
          val_inv := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, hab]
          inv_val := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, hba] }
      have hz_mem : zU ∈ congruence p n := by
        rw [mem_congruence_iff]
        intro i j
        fin_cases i <;> fin_cases j <;> simp [zU, ha_eq]
      let zG : ↥(congruence p n) := ⟨zU, hz_mem⟩
      have hz_center : zG ∈ Subgroup.center ↥(congruence p n) := by
        rw [mem_center_iff]
        refine ⟨by simp [zG, zU], by simp [zG, zU], by simp [zG, zU]⟩
      have hg'_mem : zU⁻¹ * g.1 ∈ congruence p (n + 1) := by
        rw [mem_congruence_iff]
        intro i j
        have hmul : (zU⁻¹ * g.1).val i j -
            (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) i j =
            b * (g.1.val i j - a * (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) i j) := by
          fin_cases i <;> fin_cases j <;>
            simp [zU, Matrix.mul_apply, Fin.sum_univ_two, mul_sub, hba]
        rw [hmul]
        apply dvd_mul_of_dvd_right
        rw [pow_succ]
        fin_cases i <;> fin_cases j
        · simp [ha_def, sub_self]
        · obtain ⟨c, hc⟩ := h01
          refine ⟨c, ?_⟩
          have hs := matOf_spec g 0 1
          simp only [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add] at hs
          change g.1.val 0 1 - a * (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) 0 1 =
            (p : PadicInt p) ^ n * (p : PadicInt p) * c
          simp [hs, hc, mul_assoc]
        · obtain ⟨c, hc⟩ := h10
          refine ⟨c, ?_⟩
          have hs := matOf_spec g 1 0
          simp only [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at hs
          change g.1.val 1 0 - a * (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) 1 0 =
            (p : PadicInt p) ^ n * (p : PadicInt p) * c
          simp [hs, hc, mul_assoc]
        · obtain ⟨c, hc⟩ := hdiag
          refine ⟨-c, ?_⟩
          have hs0 := matOf_spec g 0 0
          have hs1 := matOf_spec g 1 1
          simp only [Matrix.one_apply_eq] at hs0 hs1
          change g.1.val 1 1 - a * (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) 1 1 =
            (p : PadicInt p) ^ n * (p : PadicInt p) * -c
          have hsub : g.1.val 1 1 - a * (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) 1 1 =
              (p : PadicInt p) ^ n * (-(matOf g 0 0 - matOf g 1 1)) := by
            simp only [Matrix.one_apply_eq, mul_one, hs1, ha_def, hs0]
            ring
          rw [hsub, hc]
          simp [mul_neg, mul_assoc]
      refine ⟨⟨zU⁻¹ * g.1, hg'_mem⟩, ?_⟩
      change (QuotientGroup.mk (zG⁻¹ * g) : ↥(congruence p n) ⧸ Subgroup.center _) =
        QuotientGroup.mk g
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        (QuotientGroup.eq_one_iff _).mpr hz_center, inv_one, one_mul]
    · rintro ⟨⟨y, hy⟩, hyq⟩
      let y' : ↥(congruence p n) := ⟨y, congruence_le p n hy⟩
      have hbar : barLog p hn (QuotientGroup.mk y') = barLog p hn (QuotientGroup.mk g) :=
        congr_arg (barLog p hn) hyq
      simp only [barLog] at hbar
      rw [← hbar]
      have hdvd : ∀ i j : Fin 2, (p : PadicInt p) ∣ matOf y' i j := by
        intro i j
        have hyn := (mem_congruence_iff p (n + 1) y).mp hy i j
        obtain ⟨c, hc⟩ := hyn
        refine ⟨c, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero n (p_ne_zero p))
        have hspec := matOf_spec y' i j
        have heq : (y.val i j - (1 : Matrix (Fin 2) (Fin 2) (PadicInt p)) i j) =
            (p : PadicInt p) ^ n * matOf y' i j := by
          rw [hspec]
          ring
        rw [← heq, hc, pow_succ]
        ring
      have hz01 : PadicInt.toZModPow 1 (matOf y' 0 1) = 0 := by
        rw [toZModPow_eq_zero_iff, pow_one]
        exact hdvd 0 1
      have hz10 : PadicInt.toZModPow 1 (matOf y' 1 0) = 0 := by
        rw [toZModPow_eq_zero_iff, pow_one]
        exact hdvd 1 0
      have hz00 : PadicInt.toZModPow 1 (matOf y' 0 0) = 0 := by
        rw [toZModPow_eq_zero_iff, pow_one]
        exact hdvd 0 0
      have hz11 : PadicInt.toZModPow 1 (matOf y' 1 1) = 0 := by
        rw [toZModPow_eq_zero_iff, pow_one]
        exact hdvd 1 1
      apply Multiplicative.toAdd.injective
      simp [logHom, hz01, hz10, hz00, hz11]

private lemma surjective_barLog (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    Function.Surjective (barLog p hn) := by
  intro w
  obtain ⟨⟨x, y, z⟩, hw⟩ := Multiplicative.toAdd.surjective w
  let X : PadicInt p := (x.val : PadicInt p)
  let Y : PadicInt p := (y.val : PadicInt p)
  let Z : PadicInt p := (z.val : PadicInt p)
  let M : Matrix (Fin 2) (Fin 2) (PadicInt p) :=
    !![1 + (p : PadicInt p) ^ n * Z, (p : PadicInt p) ^ n * X; (p : PadicInt p) ^ n * Y, 1]
  have hdet : M.det = 1 + (p : PadicInt p) ^ n * (Z - (p : PadicInt p) ^ n * X * Y) := by
    simp [M, Matrix.det_fin_two]
    ring
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
    (hdet ▸ isUnit_one_add_p_pow_mul p hn (Z - (p : PadicInt p) ^ n * X * Y))
  let u := hM.unit
  have hu_val : u.val = M := hM.unit_spec
  have hu : u ∈ congruence p n := by
    rw [mem_congruence_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu_val, M]
  let g : ↥(congruence p n) := ⟨u, hu⟩
  refine ⟨QuotientGroup.mk g, ?_⟩
  simp only [barLog]
  have m01 : matOf g 0 1 = X := by
    apply matOf_eq_of_eq
    simp [g, hu_val, M]
  have m10 : matOf g 1 0 = Y := by
    apply matOf_eq_of_eq
    simp [g, hu_val, M]
  have m00 : matOf g 0 0 = Z := by
    apply matOf_eq_of_eq
    simp [g, hu_val, M]
  have m11 : matOf g 1 1 = 0 := by
    apply matOf_eq_of_eq
    simp [g, hu_val, M]
  have hx : PadicInt.toZModPow 1 X = x := by
    simp only [X, map_natCast, ZMod.natCast_zmod_val]
  have hy : PadicInt.toZModPow 1 Y = y := by
    simp only [Y, map_natCast, ZMod.natCast_zmod_val]
  have hz : PadicInt.toZModPow 1 Z = z := by
    simp only [Z, map_natCast, ZMod.natCast_zmod_val]
  rw [← hw]
  apply Multiplicative.toAdd.injective
  change (PadicInt.toZModPow 1 (matOf g 0 1), PadicInt.toZModPow 1 (matOf g 1 0),
    PadicInt.toZModPow 1 (matOf g 0 0) - PadicInt.toZModPow 1 (matOf g 1 1)) = (x, y, z)
  rw [m01, m10, m00, m11, map_zero, sub_zero, hx, hy, hz]

theorem main_proof : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n →
    ∃ h : congruence p (n + 1) ≤ congruence p n,
      let f := (QuotientGroup.mk' (Subgroup.center ↥(congruence p n))).comp (Subgroup.inclusion h)
      f.ker = Subgroup.center ↥(congruence p (n + 1)) ∧ f.range.index = p ^ 3 := by
  intro p _ n hn
  refine ⟨congruence_le p n, ?_, ?_⟩
  · ext g
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_inclusion,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_center_iff]
  · rw [Subgroup.index_eq_card, ← ker_barLog_eq_range p hn]
    rw [Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective (barLog p hn) (surjective_barLog p hn)).toEquiv]
    rw [Nat.card_congr Multiplicative.toAdd]
    simp only [Nat.card_prod, Nat.card_zmod, pow_one]
    ring

end OMA.Proof_mo_321490

theorem OMA.solution : type_of% @OMA.S_mo_321490.main := OMA.Proof_mo_321490.main_proof
