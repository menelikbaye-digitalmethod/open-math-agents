import OMAStatements.S_mo_434128

namespace OMA.P434128

open OMA.S_mo_434128
open scoped commutatorElement

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ_[2]

private noncomputable abbrev ui (u : ℤ_[2]ˣ) : ℤ_[2] := ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])

private lemma ker_toZModPow_iff (r : ℕ) (z : ℤ_[2]) :
    PadicInt.toZModPow r z = 0 ↔ (2 : ℤ_[2]) ^ r ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  norm_cast

private lemma toZModPow_eq_one_iff (r : ℕ) (z : ℤ_[2]) :
    PadicInt.toZModPow r z = 1 ↔ (2 : ℤ_[2]) ^ r ∣ z - 1 := by
  rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow r), ← map_sub, ker_toZModPow_iff]

lemma mem_Gamma_iff (r : ℕ) (M : SL2) :
    M ∈ Gamma r ↔
      (2 : ℤ_[2]) ^ r ∣ (M 0 0 - 1) ∧
      (2 : ℤ_[2]) ^ r ∣ M 0 1 ∧
      (2 : ℤ_[2]) ^ r ∣ M 1 0 ∧
      (2 : ℤ_[2]) ^ r ∣ (M 1 1 - 1) := by
  dsimp only [Gamma]
  rw [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.ext_iff]
  simp [Fin.forall_fin_two, toZModPow_eq_one_iff, ker_toZModPow_iff, and_assoc]

lemma sl2_det (M : SL2) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.det_coe
  rwa [Matrix.det_fin_two] at h

lemma sl2_inv_entries (M : SL2) :
    (M⁻¹) 0 0 = M 1 1 ∧ (M⁻¹) 0 1 = -M 0 1 ∧ (M⁻¹) 1 0 = -M 1 0 ∧ (M⁻¹) 1 1 = M 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma isUnit_of_two_dvd_sub_one {a : ℤ_[2]} (ha : (2 : ℤ_[2]) ∣ a - 1) : IsUnit a := by
  rw [PadicInt.isUnit_iff]
  by_contra h
  have hlt : ‖a‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one a) h
  have hd : (2 : ℤ_[2]) ∣ a := (PadicInt.norm_lt_one_iff_dvd a).mp hlt
  have h1 : (2 : ℤ_[2]) ∣ 1 := by simpa using dvd_sub hd ha
  exact PadicInt.p_nonunit (p := 2) (isUnit_of_dvd_one h1)

noncomputable def E12 (t : ℤ_[2]) : SL2 :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def E21 (t : ℤ_[2]) : SL2 :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def D (u : ℤ_[2]ˣ) : SL2 :=
  ⟨!![(u : ℤ_[2]), 0; 0, ui u], by simp [Matrix.det_fin_two, ui]⟩

@[simp] lemma E12_apply (t : ℤ_[2]) : (E12 t : Matrix (Fin 2) (Fin 2) ℤ_[2]) = !![1, t; 0, 1] := rfl
@[simp] lemma E21_apply (t : ℤ_[2]) : (E21 t : Matrix (Fin 2) (Fin 2) ℤ_[2]) = !![1, 0; t, 1] := rfl
@[simp] lemma D_apply (u : ℤ_[2]ˣ) :
    (D u : Matrix (Fin 2) (Fin 2) ℤ_[2]) = !![(u : ℤ_[2]), 0; 0, ui u] := rfl

lemma E12_mem_Gamma {r : ℕ} {t : ℤ_[2]} (ht : (2 : ℤ_[2]) ^ r ∣ t) : E12 t ∈ Gamma r := by
  rw [mem_Gamma_iff]
  simp [ht]

lemma E21_mem_Gamma {r : ℕ} {t : ℤ_[2]} (ht : (2 : ℤ_[2]) ^ r ∣ t) : E21 t ∈ Gamma r := by
  rw [mem_Gamma_iff]
  simp [ht]

lemma D_mem_Gamma {r : ℕ} {u : ℤ_[2]ˣ} (hu : (2 : ℤ_[2]) ^ r ∣ ((u : ℤ_[2]) - 1)) :
    D u ∈ Gamma r := by
  rw [mem_Gamma_iff]
  refine ⟨by simpa using hu, by simp, by simp, ?_⟩
  have hinv : ui u - 1 = -(ui u) * ((u : ℤ_[2]) - 1) := by
    rw [mul_sub, neg_mul, neg_mul, Units.inv_mul]
    ring
  simpa [hinv] using dvd_mul_of_dvd_right hu (-ui u)

lemma E12_comm (v : ℤ_[2]ˣ) (s : ℤ_[2]) :
    ⁅D v, E12 s⁆ = E12 (((v : ℤ_[2]) ^ 2 - 1) * s) := by
  apply Subtype.ext
  rw [commutatorElement_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ui]; try ring)

lemma E21_comm (v : ℤ_[2]ˣ) (s : ℤ_[2]) :
    ⁅D v, E21 s⁆ = E21 ((ui v ^ 2 - 1) * s) := by
  apply Subtype.ext
  rw [commutatorElement_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ui]; try ring)

lemma comm_E12_E21 (α β : ℤ_[2]) :
    ((⁅E12 α, E21 β⁆ : SL2) : Matrix (Fin 2) (Fin 2) ℤ_[2]) =
      !![1 + α * β + α ^ 2 * β ^ 2, -(α ^ 2 * β); α * β ^ 2, 1 - α * β] := by
  rw [commutatorElement_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

lemma gauss_factor (M : SL2) (u : ℤ_[2]ˣ) (hu : (u : ℤ_[2]) = M 0 0) :
    M = E21 (M 1 0 * ui u) * D u * E12 (ui u * M 0 1) := by
  apply Subtype.ext
  ext i j
  have hdet := sl2_det M
  have hmul : M 0 0 * ui u = 1 := by rw [← hu, Units.mul_inv]
  have hmul' : ui u * M 0 0 = 1 := by rw [← hu, Units.inv_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hu]
  · calc M 0 1 = (M 0 0 * ui u) * M 0 1 := by rw [hmul, one_mul]
      _ = M 0 0 * (ui u * M 0 1) := by ring
  · calc M 1 0 = M 1 0 * (ui u * M 0 0) := by rw [hmul', mul_one]
      _ = M 1 0 * ui u * M 0 0 := by ring
  · calc M 1 1 = M 1 1 * (M 0 0 * ui u) := by rw [hmul, mul_one]
      _ = (M 0 0 * M 1 1) * ui u := by ring
      _ = (M 0 1 * M 1 0 + 1) * ui u := by linear_combination ui u * hdet
      _ = M 1 0 * (ui u * M 0 0) * (ui u * M 0 1) + ui u := by rw [hmul']; ring
      _ = M 1 0 * ui u * M 0 0 * (ui u * M 0 1) + ui u := by ring

private lemma two_mul_sq_zmod4 (u : ZMod 4) : (2 : ZMod 4) * u ^ 2 = 2 * u := by
  fin_cases u <;> decide

private lemma two_mul_neg_zmod4 (u : ZMod 4) : (2 : ZMod 4) * (-u) = 2 * u := by
  fin_cases u <;> decide

private lemma two_mul_add_self_zmod4 (u : ZMod 4) : (2 : ZMod 4) * (u + u) = 0 := by
  fin_cases u <;> decide

private lemma sixteen_dvd_four_mul_iff (z : ℤ_[2]) :
    (16 : ℤ_[2]) ∣ 4 * z ↔ (4 : ℤ_[2]) ∣ z := by
  have h16 : (16 : ℤ_[2]) = 4 * 4 := by norm_num
  rw [h16, mul_dvd_mul_iff_left (by norm_num)]

private lemma four_dvd_iff_toZModPow (z : ℤ_[2]) :
    (4 : ℤ_[2]) ∣ z ↔ PadicInt.toZModPow 2 z = 0 := by
  rw [show (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 by norm_num, ker_toZModPow_iff 2 z]

private lemma det_sub_one_div {r : ℕ} (_hr : 1 ≤ r) (M : SL2) (hM : M ∈ Gamma r) :
    ∃ x00 x01 x10 x11 : ℤ_[2],
      M 0 0 = 1 + (2 : ℤ_[2]) ^ r * x00 ∧
      M 0 1 = (2 : ℤ_[2]) ^ r * x01 ∧
      M 1 0 = (2 : ℤ_[2]) ^ r * x10 ∧
      M 1 1 = 1 + (2 : ℤ_[2]) ^ r * x11 ∧
      x00 + x11 + (2 : ℤ_[2]) ^ r * (x00 * x11 - x01 * x10) = 0 := by
  rw [mem_Gamma_iff] at hM
  obtain ⟨⟨x00, h00⟩, ⟨x01, h01⟩, ⟨x10, h10⟩, ⟨x11, h11⟩⟩ := hM
  have hm00 : M 0 0 = 1 + (2 : ℤ_[2]) ^ r * x00 := eq_add_of_sub_eq' h00
  have hm11 : M 1 1 = 1 + (2 : ℤ_[2]) ^ r * x11 := eq_add_of_sub_eq' h11
  refine ⟨x00, x01, x10, x11, hm00, h01, h10, hm11, ?_⟩
  have hdet := sl2_det M
  rw [hm00, hm11, h01, h10] at hdet
  have hpow : (2 : ℤ_[2]) ^ r * (x00 + x11 + (2 : ℤ_[2]) ^ r * (x00 * x11 - x01 * x10)) = 0 := by
    linear_combination hdet
  exact mul_eq_zero.mp hpow |>.resolve_left (pow_ne_zero r (by norm_num))

private lemma H_one_mem (r : ℕ) : (1 : SL2) ∈ H r := by
  unfold H
  by_cases hr1 : r = 1
  · rw [if_pos hr1]; simp
  · rw [if_neg hr1]; simp

private lemma H_mul_mem (r : ℕ) (_hr : 1 ≤ r) {A B : SL2} (hA : A ∈ H r) (hB : B ∈ H r) :
    A * B ∈ H r := by
  unfold H at hA hB ⊢
  by_cases hr1 : r = 1
  · rw [if_pos hr1] at hA hB ⊢
    rcases hA with ⟨hAg, hA01, hA10⟩
    rcases hB with ⟨hBg, hB01, hB10⟩
    refine ⟨Subgroup.mul_mem _ hAg hBg, ?_, ?_⟩
    · have hA' := (mem_Gamma_iff 2 A).mp hAg
      have hB' := (mem_Gamma_iff 2 B).mp hBg
      have h16 : (16 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 * (2 : ℤ_[2]) ^ 2 := by norm_num
      have hd00 : (16 : ℤ_[2]) ∣ (A 0 0 - 1) * (B 0 0 - 1) := h16 ▸ mul_dvd_mul hA'.1 hB'.1
      have hd01 : (16 : ℤ_[2]) ∣ A 0 1 * B 1 0 := h16 ▸ mul_dvd_mul hA'.2.1 hB'.2.2.1
      have hdA01B11 : (16 : ℤ_[2]) ∣ A 0 1 * (B 1 1 - 1) := h16 ▸ mul_dvd_mul hA'.2.1 hB'.2.2.2
      have hdA00B01 : (16 : ℤ_[2]) ∣ (A 0 0 - 1) * B 0 1 := h16 ▸ mul_dvd_mul hA'.1 hB'.2.1
      have hid : (A * B) 0 1 - 2 * ((A * B) 0 0 - 1) =
          (A 0 1 - 2 * (A 0 0 - 1)) + (B 0 1 - 2 * (B 0 0 - 1)) +
          (A 0 0 - 1) * B 0 1 + A 0 1 * (B 1 1 - 1) -
          2 * ((A 0 0 - 1) * (B 0 0 - 1) + A 0 1 * B 1 0) := by
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hid]
      exact dvd_sub (dvd_add (dvd_add (dvd_add hA01 hB01) hdA00B01) hdA01B11)
        (dvd_mul_of_dvd_right (dvd_add hd00 hd01) 2)
    · have hA' := (mem_Gamma_iff 2 A).mp hAg
      have hB' := (mem_Gamma_iff 2 B).mp hBg
      have h16 : (16 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 * (2 : ℤ_[2]) ^ 2 := by norm_num
      have hd00 : (16 : ℤ_[2]) ∣ (A 0 0 - 1) * (B 0 0 - 1) := h16 ▸ mul_dvd_mul hA'.1 hB'.1
      have hd01 : (16 : ℤ_[2]) ∣ A 0 1 * B 1 0 := h16 ▸ mul_dvd_mul hA'.2.1 hB'.2.2.1
      have hdA10B00 : (16 : ℤ_[2]) ∣ A 1 0 * (B 0 0 - 1) := h16 ▸ mul_dvd_mul hA'.2.2.1 hB'.1
      have hdA11B10 : (16 : ℤ_[2]) ∣ (A 1 1 - 1) * B 1 0 := h16 ▸ mul_dvd_mul hA'.2.2.2 hB'.2.2.1
      have hid : (A * B) 1 0 - 2 * ((A * B) 0 0 - 1) =
          (A 1 0 - 2 * (A 0 0 - 1)) + (B 1 0 - 2 * (B 0 0 - 1)) +
          A 1 0 * (B 0 0 - 1) + (A 1 1 - 1) * B 1 0 -
          2 * ((A 0 0 - 1) * (B 0 0 - 1) + A 0 1 * B 1 0) := by
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hid]
      exact dvd_sub (dvd_add (dvd_add (dvd_add hA10 hB10) hdA10B00) hdA11B10)
        (dvd_mul_of_dvd_right (dvd_add hd00 hd01) 2)
  · rw [if_neg hr1] at hA hB ⊢
    rcases hA with ⟨hAg, hA01, hA10⟩
    rcases hB with ⟨hBg, hB01, hB10⟩
    refine ⟨Subgroup.mul_mem _ hAg hBg, ?_, ?_⟩
    · have hA' := (mem_Gamma_iff (2 * r) A).mp hAg
      have hB' := (mem_Gamma_iff (2 * r) B).mp hBg
      have h1 : (2 : ℤ_[2]) ^ (2 * r + 1) ∣ (A 0 0 - 1) * B 0 1 :=
        dvd_mul_of_dvd_right hB01 _
      have h2 : (2 : ℤ_[2]) ^ (2 * r + 1) ∣ A 0 1 * (B 1 1 - 1) :=
        dvd_mul_of_dvd_left hA01 _
      have hid : (A * B) 0 1 = A 0 1 + B 0 1 + (A 0 0 - 1) * B 0 1 + A 0 1 * (B 1 1 - 1) := by
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hid]
      exact dvd_add (dvd_add (dvd_add hA01 hB01) h1) h2
    · have hA' := (mem_Gamma_iff (2 * r) A).mp hAg
      have hB' := (mem_Gamma_iff (2 * r) B).mp hBg
      have h1 : (2 : ℤ_[2]) ^ (2 * r + 1) ∣ A 1 0 * (B 0 0 - 1) :=
        dvd_mul_of_dvd_left hA10 _
      have h2 : (2 : ℤ_[2]) ^ (2 * r + 1) ∣ (A 1 1 - 1) * B 1 0 :=
        dvd_mul_of_dvd_right hB10 _
      have hid : (A * B) 1 0 = A 1 0 + B 1 0 + A 1 0 * (B 0 0 - 1) + (A 1 1 - 1) * B 1 0 := by
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hid]
      exact dvd_add (dvd_add (dvd_add hA10 hB10) h1) h2

private lemma H_inv_mem (r : ℕ) {A : SL2} (hA : A ∈ H r) : A⁻¹ ∈ H r := by
  unfold H at hA ⊢
  by_cases hr1 : r = 1
  · rw [if_pos hr1] at hA ⊢
    rcases hA with ⟨hAg, hA01, hA10⟩
    refine ⟨Subgroup.inv_mem _ hAg, ?_, ?_⟩
    · have hA' := (mem_Gamma_iff 2 A).mp hAg
      have h16 : (16 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 * (2 : ℤ_[2]) ^ 2 := by norm_num
      have hd1 : (16 : ℤ_[2]) ∣ (A 0 0 - 1) * (A 1 1 - 1) := h16 ▸ mul_dvd_mul hA'.1 hA'.2.2.2
      have hd2 : (16 : ℤ_[2]) ∣ A 0 1 * A 1 0 := h16 ▸ mul_dvd_mul hA'.2.1 hA'.2.2.1
      have hdet : (A 0 0 - 1) + (A 1 1 - 1) = -((A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0) := by
        have := sl2_det A; linear_combination this
      have hd_sum : (16 : ℤ_[2]) ∣ (A 0 0 - 1) + (A 1 1 - 1) := by
        rw [hdet]; exact dvd_neg.mpr (dvd_sub hd1 hd2)
      have hinv := sl2_inv_entries A
      rw [hinv.1, hinv.2.1]
      have hid : -A 0 1 - 2 * (A 1 1 - 1) =
          -(A 0 1 - 2 * (A 0 0 - 1)) - 2 * ((A 0 0 - 1) + (A 1 1 - 1)) := by ring
      rw [hid]
      exact dvd_sub (dvd_neg.mpr hA01) (dvd_mul_of_dvd_right hd_sum 2)
    · have hA' := (mem_Gamma_iff 2 A).mp hAg
      have h16 : (16 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 * (2 : ℤ_[2]) ^ 2 := by norm_num
      have hd1 : (16 : ℤ_[2]) ∣ (A 0 0 - 1) * (A 1 1 - 1) := h16 ▸ mul_dvd_mul hA'.1 hA'.2.2.2
      have hd2 : (16 : ℤ_[2]) ∣ A 0 1 * A 1 0 := h16 ▸ mul_dvd_mul hA'.2.1 hA'.2.2.1
      have hdet : (A 0 0 - 1) + (A 1 1 - 1) = -((A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0) := by
        have := sl2_det A; linear_combination this
      have hd_sum : (16 : ℤ_[2]) ∣ (A 0 0 - 1) + (A 1 1 - 1) := by
        rw [hdet]; exact dvd_neg.mpr (dvd_sub hd1 hd2)
      have hinv := sl2_inv_entries A
      rw [hinv.1, hinv.2.2.1]
      have hid : -A 1 0 - 2 * (A 1 1 - 1) =
          -(A 1 0 - 2 * (A 0 0 - 1)) - 2 * ((A 0 0 - 1) + (A 1 1 - 1)) := by ring
      rw [hid]
      exact dvd_sub (dvd_neg.mpr hA10) (dvd_mul_of_dvd_right hd_sum 2)
  · rw [if_neg hr1] at hA ⊢
    rcases hA with ⟨hAg, hA01, hA10⟩
    refine ⟨Subgroup.inv_mem _ hAg, ?_, ?_⟩
    · rw [(sl2_inv_entries A).2.1]; exact dvd_neg.mpr hA01
    · rw [(sl2_inv_entries A).2.2.1]; exact dvd_neg.mpr hA10

private noncomputable def HSub (r : ℕ) (hr : 1 ≤ r) : Subgroup SL2 where
  carrier := H r
  one_mem' := H_one_mem r
  mul_mem' hA hB := H_mul_mem r hr hA hB
  inv_mem' hA := H_inv_mem r hA

private lemma comm_mem_H (r : ℕ) (hr : 1 ≤ r) {A B : SL2} (hA : A ∈ Gamma r) (hB : B ∈ Gamma r) :
    ⁅A, B⁆ ∈ H r := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hdetA⟩ := det_sub_one_div hr A hA
  obtain ⟨e, f, g, h, he, hf, hg, hh, hdetB⟩ := det_sub_one_div hr B hB
  let C : SL2 := A⁻¹ * B⁻¹
  have hC : C ∈ Gamma r := Subgroup.mul_mem _ (Subgroup.inv_mem _ hA) (Subgroup.inv_mem _ hB)
  obtain ⟨c00, c01, c10, c11, hc00, hc01, hc10, hc11, _⟩ := det_sub_one_div hr C hC
  have hcomm_eq : ⁅A, B⁆ = A * B * C := by rw [commutatorElement_def, mul_assoc]
  have hdiff_00 : ⁅A, B⁆ 0 0 - 1 = (2 : ℤ_[2]) ^ (2 * r) *
      ((b * g - f * c) * C 0 0 + (b * (h - e) + f * (a - d)) * C 1 0) := by
    rw [hcomm_eq]
    have hBAC : (B * A * C : SL2) = 1 := by simp [C, mul_assoc]
    have hBAC00 : ((B : Matrix (Fin 2) (Fin 2) ℤ_[2]) * A * C) 0 0 = 1 := by
      have := congrArg (fun M : SL2 => M 0 0) hBAC; simpa using this
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd, he, hf] at hBAC00
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ha, hb, he, hf, hg, hh]
    rw [show (2 : ℤ_[2]) ^ (2 * r) = (2 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r by rw [← pow_add]; ring_nf]
    linear_combination hBAC00
  have hdiff_11 : ⁅A, B⁆ 1 1 - 1 = (2 : ℤ_[2]) ^ (2 * r) *
      ((c * (e - h) + g * (d - a)) * C 0 1 + (c * f - g * b) * C 1 1) := by
    rw [hcomm_eq]
    have hBAC : (B * A * C : SL2) = 1 := by simp [C, mul_assoc]
    have hBAC11 : ((B : Matrix (Fin 2) (Fin 2) ℤ_[2]) * A * C) 1 1 = 1 := by
      have := congrArg (fun M : SL2 => M 1 1) hBAC; simpa using this
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd, hg, hh] at hBAC11
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hc, hd, he, hf, hg, hh]
    rw [show (2 : ℤ_[2]) ^ (2 * r) = (2 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r by rw [← pow_add]; ring_nf]
    linear_combination hBAC11
  have hdiff_01 : ⁅A, B⁆ 0 1 = (2 : ℤ_[2]) ^ (2 * r) *
      ((b * g - f * c) * C 0 1 + (b * (h - e) + f * (a - d)) * C 1 1) := by
    rw [hcomm_eq]
    have hBAC : (B * A * C : SL2) = 1 := by simp [C, mul_assoc]
    have hBAC01 : ((B : Matrix (Fin 2) (Fin 2) ℤ_[2]) * A * C) 0 1 = 0 := by
      have := congrArg (fun M : SL2 => M 0 1) hBAC; simpa using this
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd, he, hf] at hBAC01
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ha, hb, he, hf, hg, hh]
    rw [show (2 : ℤ_[2]) ^ (2 * r) = (2 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r by rw [← pow_add]; ring_nf]
    linear_combination hBAC01
  have hdiff_10 : ⁅A, B⁆ 1 0 = (2 : ℤ_[2]) ^ (2 * r) *
      ((c * (e - h) + g * (d - a)) * C 0 0 + (c * f - g * b) * C 1 0) := by
    rw [hcomm_eq]
    have hBAC : (B * A * C : SL2) = 1 := by simp [C, mul_assoc]
    have hBAC10 : ((B : Matrix (Fin 2) (Fin 2) ℤ_[2]) * A * C) 1 0 = 0 := by
      have := congrArg (fun M : SL2 => M 1 0) hBAC; simpa using this
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd, hg, hh] at hBAC10
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hc, hd, he, hf, hg, hh]
    rw [show (2 : ℤ_[2]) ^ (2 * r) = (2 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r by rw [← pow_add]; ring_nf]
    linear_combination hBAC10
  have hGamma2r : ⁅A, B⁆ ∈ Gamma (2 * r) := by
    rw [mem_Gamma_iff]
    refine ⟨⟨_, hdiff_00⟩, ⟨_, hdiff_01⟩, ⟨_, hdiff_10⟩, ⟨_, hdiff_11⟩⟩
  have h2ad : (2 : ℤ_[2]) ∣ a - d := by
    have : a - d = -(2 : ℤ_[2]) ^ r * (a * d - b * c) - 2 * d := by linear_combination hdetA
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow (2 : ℤ_[2]) hr)) _) (dvd_mul_right 2 d)
  have h2eh : (2 : ℤ_[2]) ∣ e - h := by
    have : e - h = -(2 : ℤ_[2]) ^ r * (e * h - f * g) - 2 * h := by linear_combination hdetB
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow (2 : ℤ_[2]) hr)) _) (dvd_mul_right 2 h)
  unfold H
  by_cases hr1 : r = 1
  · rw [if_pos hr1]
    subst hr1
    refine ⟨by simpa using hGamma2r, ?_, ?_⟩
    · rw [hdiff_01, hdiff_00]
      norm_num only
      rw [mul_left_comm 2 4 _, ← mul_sub, sixteen_dvd_four_mul_iff, four_dvd_iff_toZModPow]
      have hC01 : PadicInt.toZModPow 2 (C 0 1) = -2 * PadicInt.toZModPow 2 (b + f) := by
        have hC_def : C 0 1 = -(A 1 1 * B 0 1 + A 0 1 * B 0 0) := by
          simp [C, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
            Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [hC_def, hd, hf, hb, he]
        simp only [map_neg, map_add, map_mul, map_one, map_ofNat, pow_one]
        have h4 : (4 : ZMod (2 ^ 2)) = 0 := by decide
        ring_nf
        simp [h4]
      have hC00 : PadicInt.toZModPow 2 (C 0 0) = 1 + 2 * PadicInt.toZModPow 2 c00 := by
        rw [hc00]; simp only [pow_one, map_add, map_mul, map_one, map_ofNat]
      have hC11 : PadicInt.toZModPow 2 (C 1 1) = 1 + 2 * PadicInt.toZModPow 2 c11 := by
        rw [hc11]; simp only [pow_one, map_add, map_mul, map_one, map_ofNat]
      have had4 : PadicInt.toZModPow 2 a - PadicInt.toZModPow 2 d =
          2 * PadicInt.toZModPow 2 (b * c - a * d - d) := by
        have : a - d = 2 * (b * c - a * d - d) := by
          simp only [pow_one] at hdetA; linear_combination hdetA
        simpa [map_sub, map_mul, map_ofNat] using congrArg (PadicInt.toZModPow 2) this
      have heh4 : PadicInt.toZModPow 2 h - PadicInt.toZModPow 2 e =
          2 * PadicInt.toZModPow 2 (f * g - e * h - e) := by
        have : h - e = 2 * (f * g - e * h - e) := by
          simp only [pow_one] at hdetB; linear_combination hdetB
        simpa [map_sub, map_mul, map_ofNat] using congrArg (PadicInt.toZModPow 2) this
      have h2ad_id : (2 : ZMod 4) * PadicInt.toZModPow 2 (a - d) = 0 := by
        obtain ⟨k, hk⟩ := h2ad
        rw [hk]
        simp only [map_mul, map_ofNat, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 from by decide, zero_mul]
      have h2eh_id : (2 : ZMod 4) * PadicInt.toZModPow 2 (h - e) = 0 := by
        obtain ⟨k, hk⟩ := h2eh
        rw [show h - e = -(2 * k) by linear_combination -hk]
        simp only [map_neg, map_mul, map_ofNat, mul_neg, ← mul_assoc,
          show (2 : ZMod 4) * 2 = 0 from by decide, zero_mul, neg_zero]
      have ha_eq_d : (2 : ZMod 4) * PadicInt.toZModPow 2 a = (2 : ZMod 4) * PadicInt.toZModPow 2 d := by
        have : (2 : ZMod 4) * (PadicInt.toZModPow 2 a - PadicInt.toZModPow 2 d) = 0 := by
          simpa [map_sub] using h2ad_id
        linear_combination this
      have he_eq_h : (2 : ZMod 4) * PadicInt.toZModPow 2 e = (2 : ZMod 4) * PadicInt.toZModPow 2 h := by
        have : (2 : ZMod 4) * (PadicInt.toZModPow 2 h - PadicInt.toZModPow 2 e) = 0 := by
          simpa [map_sub] using h2eh_id
        linear_combination -this
      simp only [map_sub, map_add, map_mul, map_ofNat]
      rw [hC01, hC11, hC00, hc10, had4, heh4]
      simp only [pow_one, map_add, map_sub, map_mul, map_ofNat]
      set a' := PadicInt.toZModPow 2 a
      set b' := PadicInt.toZModPow 2 b
      set c' := PadicInt.toZModPow 2 c
      set d' := PadicInt.toZModPow 2 d
      set e' := PadicInt.toZModPow 2 e
      set f' := PadicInt.toZModPow 2 f
      set g' := PadicInt.toZModPow 2 g
      set h' := PadicInt.toZModPow 2 h
      set c10' := PadicInt.toZModPow 2 c10
      set c00' := PadicInt.toZModPow 2 c00
      set c11' := PadicInt.toZModPow 2 c11
      have hsq_b : 2 * b' ^ 2 = 2 * b' := two_mul_sq_zmod4 b'
      have hsq_f : 2 * f' ^ 2 = 2 * f' := two_mul_sq_zmod4 f'
      have had_e : 2 * (a' * d') = 2 * d' := by
        calc 2 * (a' * d') = (2 * a') * d' := by ring
          _ = (2 * d') * d' := by rw [ha_eq_d]
          _ = 2 * d' ^ 2 := by ring
          _ = 2 * d' := two_mul_sq_zmod4 d'
      have heh_e : 2 * (e' * h') = 2 * e' := by
        calc 2 * (e' * h') = (2 * h') * e' := by ring
          _ = (2 * e') * e' := by rw [← he_eq_h]
          _ = 2 * e' ^ 2 := by ring
          _ = 2 * e' := two_mul_sq_zmod4 e'
      have h_mul4 : ∀ u : ZMod 4, u * 4 = 0 := fun u => by fin_cases u <;> decide
      have h_mul8 : ∀ u : ZMod 4, u * 8 = 0 := fun u => by fin_cases u <;> decide
      calc ((b' * g' - f' * c') * (-2 * (b' + f')) +
              (b' * (2 * (f' * g' - e' * h' - e')) + f' * (2 * (b' * c' - a' * d' - d'))) *
                (1 + 2 * c11')) -
            2 * ((b' * g' - f' * c') * (1 + 2 * c00') +
              (b' * (2 * (f' * g' - e' * h' - e')) + f' * (2 * (b' * c' - a' * d' - d'))) *
                (2 * c10'))
          = -2 * b' ^ 2 * g' + 2 * f' ^ 2 * c' - 2 * b' * g' + 2 * f' * c'
              - b' * (2 * (e' * h') + 2 * e') - f' * (2 * (a' * d') + 2 * d') := by
              ring_nf
              simp only [h_mul4, h_mul8, add_zero, sub_zero]
        _ = -(2 * b' ^ 2) * g' + (2 * f' ^ 2) * c' - 2 * b' * g' + 2 * f' * c'
              - b' * (2 * (e' + e')) - f' * (2 * (d' + d')) := by
              rw [had_e, heh_e]; ring
        _ = -(2 * b') * g' + (2 * f') * c' - 2 * b' * g' + 2 * f' * c' := by
              rw [hsq_b, hsq_f, two_mul_add_self_zmod4 e', two_mul_add_self_zmod4 d']; ring
        _ = (2 * (b' + b')) * (-g') + (2 * (f' + f')) * c' := by ring
        _ = 0 := by rw [two_mul_add_self_zmod4 b', two_mul_add_self_zmod4 f']; ring
    · rw [hdiff_10, hdiff_00]
      norm_num only
      rw [mul_left_comm 2 4 _, ← mul_sub, sixteen_dvd_four_mul_iff, four_dvd_iff_toZModPow]
      have hC00 : PadicInt.toZModPow 2 (C 0 0) = 1 + 2 * PadicInt.toZModPow 2 c00 := by
        rw [hc00]; simp only [pow_one, map_add, map_mul, map_one, map_ofNat]
      have had4 : PadicInt.toZModPow 2 d - PadicInt.toZModPow 2 a =
          2 * PadicInt.toZModPow 2 (a * d - b * c + d) := by
        have : d - a = 2 * (a * d - b * c + d) := by
          simp only [pow_one] at hdetA; linear_combination -hdetA
        simpa [map_sub, map_mul, map_ofNat] using congrArg (PadicInt.toZModPow 2) this
      have heh4 : PadicInt.toZModPow 2 e - PadicInt.toZModPow 2 h =
          2 * PadicInt.toZModPow 2 (e * h - f * g + e) := by
        have : e - h = 2 * (e * h - f * g + e) := by
          simp only [pow_one] at hdetB; linear_combination -hdetB
        simpa [map_sub, map_mul, map_ofNat] using congrArg (PadicInt.toZModPow 2) this
      have h2ad_id : (2 : ZMod 4) * PadicInt.toZModPow 2 (a - d) = 0 := by
        obtain ⟨k, hk⟩ := h2ad
        rw [hk]
        simp only [map_mul, map_ofNat, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 from by decide, zero_mul]
      have h2eh_id : (2 : ZMod 4) * PadicInt.toZModPow 2 (h - e) = 0 := by
        obtain ⟨k, hk⟩ := h2eh
        rw [show h - e = -(2 * k) by linear_combination -hk]
        simp only [map_neg, map_mul, map_ofNat, mul_neg, ← mul_assoc,
          show (2 : ZMod 4) * 2 = 0 from by decide, zero_mul, neg_zero]
      have ha_eq_d : (2 : ZMod 4) * PadicInt.toZModPow 2 a = (2 : ZMod 4) * PadicInt.toZModPow 2 d := by
        have : (2 : ZMod 4) * (PadicInt.toZModPow 2 a - PadicInt.toZModPow 2 d) = 0 := by
          simpa [map_sub] using h2ad_id
        linear_combination this
      have he_eq_h : (2 : ZMod 4) * PadicInt.toZModPow 2 e = (2 : ZMod 4) * PadicInt.toZModPow 2 h := by
        have : (2 : ZMod 4) * (PadicInt.toZModPow 2 h - PadicInt.toZModPow 2 e) = 0 := by
          simpa [map_sub] using h2eh_id
        linear_combination -this
      have hC10_val : PadicInt.toZModPow 2 (C 1 0) = -2 * PadicInt.toZModPow 2 (c + g) := by
        have hC_def : C 1 0 = -(A 1 0 * B 1 1 + A 0 0 * B 1 0) := by
          simp [C, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
            Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [hC_def, hc, hh, ha, hg]
        simp only [map_neg, map_add, map_mul, map_one, map_ofNat, pow_one]
        ring_nf
        simp [show (4 : ZMod 4) = 0 from by decide]
      simp only [map_sub, map_add, map_mul, map_ofNat]
      rw [hC10_val, hC00, had4, heh4]
      simp only [map_add, map_sub, map_mul]
      set a' := PadicInt.toZModPow 2 a
      set b' := PadicInt.toZModPow 2 b
      set c' := PadicInt.toZModPow 2 c
      set d' := PadicInt.toZModPow 2 d
      set e' := PadicInt.toZModPow 2 e
      set f' := PadicInt.toZModPow 2 f
      set g' := PadicInt.toZModPow 2 g
      set h' := PadicInt.toZModPow 2 h
      set c00' := PadicInt.toZModPow 2 c00
      have hsq_c : 2 * c' ^ 2 = 2 * c' := two_mul_sq_zmod4 c'
      have hsq_g : 2 * g' ^ 2 = 2 * g' := two_mul_sq_zmod4 g'
      have had_e : 2 * (a' * d') = 2 * d' := by
        calc 2 * (a' * d') = (2 * a') * d' := by ring
          _ = (2 * d') * d' := by rw [ha_eq_d]
          _ = 2 * d' ^ 2 := by ring
          _ = 2 * d' := two_mul_sq_zmod4 d'
      have heh_e : 2 * (e' * h') = 2 * e' := by
        calc 2 * (e' * h') = (2 * h') * e' := by ring
          _ = (2 * e') * e' := by rw [← he_eq_h]
          _ = 2 * e' ^ 2 := by ring
          _ = 2 * e' := two_mul_sq_zmod4 e'
      have h_mul4 : ∀ u : ZMod 4, u * 4 = 0 := fun u => by fin_cases u <;> decide
      have h2bh_be : 2 * (b' * (h' - e')) = 0 := by
        have hhe : (2 : ZMod 4) * (h' - e') = 0 := by simpa [map_sub] using h2eh_id
        calc 2 * (b' * (h' - e')) = b' * (2 * (h' - e')) := by ring
          _ = b' * 0 := by rw [hhe]
          _ = 0 := mul_zero _
      have h2fa_fd : 2 * (f' * (a' - d')) = 0 := by
        have had' : (2 : ZMod 4) * (a' - d') = 0 := by simpa [map_sub] using h2ad_id
        calc 2 * (f' * (a' - d')) = f' * (2 * (a' - d')) := by ring
          _ = f' * 0 := by rw [had']
          _ = 0 := mul_zero _
      calc ((c' * (2 * (e' * h' - f' * g' + e')) + g' * (2 * (a' * d' - b' * c' + d'))) *
              (1 + 2 * c00') +
            (c' * f' - g' * b') * (-2 * (c' + g'))) -
            2 * ((b' * g' - f' * c') * (1 + 2 * c00') +
              (b' * (h' - e') + f' * (a' - d')) * (-2 * (c' + g')))
          = -2 * c' ^ 2 * f' + 2 * g' ^ 2 * b' - 2 * b' * g' + 2 * f' * c'
              + c' * (2 * (e' * h') + 2 * e') + g' * (2 * (a' * d') + 2 * d') := by
              have hzero : 2 * ((b' * (h' - e') + f' * (a' - d')) * (-2 * (c' + g'))) = 0 := by
                calc 2 * ((b' * (h' - e') + f' * (a' - d')) * (-2 * (c' + g')))
                    = (2 * (b' * (h' - e')) + 2 * (f' * (a' - d'))) * (-2 * (c' + g')) := by ring
                  _ = 0 := by rw [h2bh_be, h2fa_fd, add_zero, zero_mul]
              rw [show 2 * ((b' * g' - f' * c') * (1 + 2 * c00') +
                    (b' * (h' - e') + f' * (a' - d')) * (-2 * (c' + g'))) =
                  2 * ((b' * g' - f' * c') * (1 + 2 * c00')) from by
                    rw [mul_add, hzero, add_zero]]
              rw [← sub_eq_zero]
              ring_nf
              simp only [h_mul4, add_zero, sub_zero]
        _ = -(2 * c' ^ 2) * f' + (2 * g' ^ 2) * b' - 2 * b' * g' + 2 * f' * c'
              + c' * (2 * (e' + e')) + g' * (2 * (d' + d')) := by
              rw [had_e, heh_e]; ring
        _ = 0 := by
              rw [hsq_c, hsq_g, two_mul_add_self_zmod4 e', two_mul_add_self_zmod4 d']; ring
  · rw [if_neg hr1]
    refine ⟨hGamma2r, ?_, ?_⟩
    · rw [hdiff_01, pow_succ]
      refine mul_dvd_mul_left ((2 : ℤ_[2]) ^ (2 * r)) ?_
      have hc01' : (2 : ℤ_[2]) ∣ C 0 1 := dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hr) (by rw [hc01]; exact dvd_mul_right _ _)
      have hk01 : (2 : ℤ_[2]) ∣ b * (h - e) + f * (a - d) :=
        dvd_add (dvd_mul_of_dvd_right (by simpa using dvd_neg.mpr h2eh) b)
          (dvd_mul_of_dvd_right h2ad f)
      exact dvd_add (dvd_mul_of_dvd_right hc01' _) (dvd_mul_of_dvd_left hk01 _)
    · rw [hdiff_10, pow_succ]
      refine mul_dvd_mul_left ((2 : ℤ_[2]) ^ (2 * r)) ?_
      have hc10' : (2 : ℤ_[2]) ∣ C 1 0 := dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hr) (by rw [hc10]; exact dvd_mul_right _ _)
      have hk10 : (2 : ℤ_[2]) ∣ c * (e - h) + g * (d - a) :=
        dvd_add (dvd_mul_of_dvd_right h2eh c)
          (dvd_mul_of_dvd_right (by simpa using dvd_neg.mpr h2ad) g)
      exact dvd_add (dvd_mul_of_dvd_left hk10 _) (dvd_mul_of_dvd_right hc10' _)

private lemma hensel_quad (m : ℕ) (hm : 1 ≤ m) (w : ℤ_[2]) :
    ∃ z : ℤ_[2], z + (2 : ℤ_[2]) ^ m * z ^ 2 = w := by
  let F : Polynomial ℤ_[2] := Polynomial.C ((2 : ℤ_[2]) ^ m) * Polynomial.X ^ 2 + Polynomial.X - Polynomial.C w
  have hderiv : F.derivative = Polynomial.C (2 * (2 : ℤ_[2]) ^ m) * Polynomial.X + 1 := by
    simp only [F, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat,
      Polynomial.derivative_X, sub_zero, map_mul]
    ring
  have hderiv_unit : IsUnit (F.derivative.aeval w) := by
    apply isUnit_of_two_dvd_sub_one
    rw [hderiv]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
      add_sub_cancel_right]
    change (2 : ℤ_[2]) ∣ 2 * (2 : ℤ_[2]) ^ m * w
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) w
  have hderiv_norm : ‖F.derivative.aeval w‖ = 1 := PadicInt.isUnit_iff.mp hderiv_unit
  have hval_norm : ‖F.aeval w‖ < ‖F.derivative.aeval w‖ ^ 2 := by
    rw [hderiv_norm, one_pow]
    have haev : F.aeval w = (2 : ℤ_[2]) ^ m * w ^ 2 := by
      simp [F]
    have h2norm : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
      simpa using PadicInt.norm_p (p := 2)
    rw [haev, norm_mul, norm_pow, norm_pow, h2norm]
    have h1 : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) (PadicInt.norm_le_one w)
    calc (2 : ℝ)⁻¹ ^ m * ‖w‖ ^ 2 ≤ (2 : ℝ)⁻¹ * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ < 1 := by norm_num
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hval_norm
  refine ⟨z, ?_⟩
  have hzeq : (2 : ℤ_[2]) ^ m * z ^ 2 + z - w = 0 := by simpa [F] using hz
  linear_combination hzeq

private lemma H_subset_comm_ge2 (r : ℕ) (hr : 2 ≤ r) {M : SL2} (hM : M ∈ H r) :
    M ∈ ⁅Gamma r, Gamma r⁆ := by
  have hr_ne : r ≠ 1 := by omega
  have hr1 : 1 ≤ r := by omega
  unfold H at hM
  rw [if_neg hr_ne] at hM
  rcases hM with ⟨hMg, hM01, hM10⟩
  have hMg' := (mem_Gamma_iff (2 * r) M).mp hMg
  obtain ⟨w, hw⟩ := hMg'.1
  have hm00 : M 0 0 = 1 + (2 : ℤ_[2]) ^ (2 * r) * w := eq_add_of_sub_eq' hw
  have hu_isUnit : IsUnit (M 0 0) := by
    apply isUnit_of_two_dvd_sub_one
    exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (by omega : 1 ≤ 2 * r)) hMg'.1
  let u : ℤ_[2]ˣ := hu_isUnit.unit
  have hu_eq : (u : ℤ_[2]) = M 0 0 := IsUnit.unit_spec hu_isUnit
  let hv_isUnit : IsUnit (1 + (2 : ℤ_[2]) ^ r) := isUnit_of_two_dvd_sub_one (by
    simpa using pow_dvd_pow (2 : ℤ_[2]) hr1)
  let v : ℤ_[2]ˣ := hv_isUnit.unit
  have hv_eq : (v : ℤ_[2]) = 1 + (2 : ℤ_[2]) ^ r := IsUnit.unit_spec hv_isUnit
  have hv_mem : D v ∈ Gamma r := D_mem_Gamma (by simp [hv_eq])
  let hw₀_isUnit : IsUnit (1 + (2 : ℤ_[2]) ^ (r - 1)) := isUnit_of_two_dvd_sub_one (by
    simpa using pow_dvd_pow (2 : ℤ_[2]) (by omega : 1 ≤ r - 1))
  let w₀_unit : ℤ_[2]ˣ := hw₀_isUnit.unit
  have hw₀_eq : (w₀_unit : ℤ_[2]) = 1 + (2 : ℤ_[2]) ^ (r - 1) := IsUnit.unit_spec hw₀_isUnit
  have hv2_sub : (v : ℤ_[2]) ^ 2 - 1 = (2 : ℤ_[2]) ^ (r + 1) * (w₀_unit : ℤ_[2]) := by
    rw [hv_eq, hw₀_eq]
    have hpow : (2 : ℤ_[2]) ^ r = 2 * (2 : ℤ_[2]) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr1]
    calc (1 + (2 : ℤ_[2]) ^ r) ^ 2 - 1 = (2 : ℤ_[2]) ^ (r + 1) + (2 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ r := by
          rw [pow_succ']; ring
      _ = (2 : ℤ_[2]) ^ (r + 1) + (2 : ℤ_[2]) ^ (r + 1) * (2 : ℤ_[2]) ^ (r - 1) := by
          congr 1; rw [pow_succ', hpow]; ring
      _ = (2 : ℤ_[2]) ^ (r + 1) * (1 + (2 : ℤ_[2]) ^ (r - 1)) := by ring
  have hE12_hit : ∀ t : ℤ_[2], E12 ((2 : ℤ_[2]) ^ (2 * r + 1) * t) ∈ ⁅Gamma r, Gamma r⁆ := by
    intro t
    let s := (2 : ℤ_[2]) ^ r * ui w₀_unit * t
    have hs_mem : E12 s ∈ Gamma r := E12_mem_Gamma (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hcomm : ⁅D v, E12 s⁆ = E12 ((2 : ℤ_[2]) ^ (2 * r + 1) * t) := by
      rw [E12_comm, hv2_sub]
      refine congrArg E12 ?_
      calc (2 : ℤ_[2]) ^ (r + 1) * (w₀_unit : ℤ_[2]) * ((2 : ℤ_[2]) ^ r * ui w₀_unit * t)
          = ((2 : ℤ_[2]) ^ (r + 1) * (2 : ℤ_[2]) ^ r) * ((w₀_unit : ℤ_[2]) * ui w₀_unit) * t := by ring
        _ = (2 : ℤ_[2]) ^ (2 * r + 1) * t := by
            rw [Units.mul_inv, mul_one, ← pow_add, show r + 1 + r = 2 * r + 1 by omega]
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator hv_mem hs_mem
  have hE21_hit : ∀ t : ℤ_[2], E21 ((2 : ℤ_[2]) ^ (2 * r + 1) * t) ∈ ⁅Gamma r, Gamma r⁆ := by
    intro t
    let s := -(2 : ℤ_[2]) ^ r * (v : ℤ_[2]) ^ 2 * ui w₀_unit * t
    have hs_mem : E21 s ∈ Gamma r :=
      E21_mem_Gamma (by
        dsimp [s]
        rw [show -(2 : ℤ_[2]) ^ r * (v : ℤ_[2]) ^ 2 * ui w₀_unit * t =
          (2 : ℤ_[2]) ^ r * (-(v : ℤ_[2]) ^ 2 * ui w₀_unit * t) by ring]
        exact dvd_mul_right _ _)
    have hcomm : ⁅D v, E21 s⁆ = E21 ((2 : ℤ_[2]) ^ (2 * r + 1) * t) := by
      rw [E21_comm]
      refine congrArg E21 ?_
      have hv_inv : (ui v ^ 2 - 1) = -((v : ℤ_[2]) ^ 2 - 1) * ui v ^ 2 := by
        rw [neg_mul, sub_mul, one_mul, ← mul_pow, Units.mul_inv, one_pow, neg_sub]
      rw [hv_inv, hv2_sub]
      dsimp [s]
      calc -((2 : ℤ_[2]) ^ (r + 1) * (w₀_unit : ℤ_[2])) * ui v ^ 2 *
              (-(2 : ℤ_[2]) ^ r * (v : ℤ_[2]) ^ 2 * ui w₀_unit * t)
          = ((2 : ℤ_[2]) ^ (r + 1) * (2 : ℤ_[2]) ^ r) *
              ((w₀_unit : ℤ_[2]) * ui w₀_unit) *
              (ui v * (v : ℤ_[2])) ^ 2 * t := by ring
        _ = (2 : ℤ_[2]) ^ (2 * r + 1) * t := by
            rw [Units.mul_inv, Units.inv_mul, one_pow, mul_one, mul_one, ← pow_add,
              show r + 1 + r = 2 * r + 1 by omega]
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator hv_mem hs_mem
  obtain ⟨z, hz⟩ := hensel_quad (2 * r) (by omega) w
  let C₀ := ⁅E12 ((2 : ℤ_[2]) ^ r), E21 ((2 : ℤ_[2]) ^ r * z)⁆
  have hC₀_mem : C₀ ∈ ⁅Gamma r, Gamma r⁆ :=
    Subgroup.commutator_mem_commutator (E12_mem_Gamma (r := r) dvd_rfl)
      (E21_mem_Gamma (r := r) (dvd_mul_right _ z))
  have hC₀_00 : C₀ 0 0 = (u : ℤ_[2]) := by
    have hce := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 0 0)
      (comm_E12_E21 ((2 : ℤ_[2]) ^ r) ((2 : ℤ_[2]) ^ r * z))
    dsimp [C₀] at hce ⊢
    rw [hce, hu_eq, hm00, ← hz]
    have hpow2 : (2 : ℤ_[2]) ^ r * ((2 : ℤ_[2]) ^ r * z) = (2 : ℤ_[2]) ^ (2 * r) * z := by
      rw [← mul_assoc, ← pow_add, show r + r = 2 * r by omega]
    have hpow4 : ((2 : ℤ_[2]) ^ r) ^ 2 * ((2 : ℤ_[2]) ^ r * z) ^ 2 =
        (2 : ℤ_[2]) ^ (2 * r) * ((2 : ℤ_[2]) ^ (2 * r) * z ^ 2) := by
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
      ring_nf
    rw [hpow2, hpow4]
    ring
  have hC₀_01 : (2 : ℤ_[2]) ^ (2 * r + 1) ∣ C₀ 0 1 := by
    have hce := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 0 1)
      (comm_E12_E21 ((2 : ℤ_[2]) ^ r) ((2 : ℤ_[2]) ^ r * z))
    dsimp [C₀] at hce ⊢
    rw [hce]
    have : -(((2 : ℤ_[2]) ^ r) ^ 2 * ((2 : ℤ_[2]) ^ r * z)) =
        (2 : ℤ_[2]) ^ (3 * r) * (-z) := by
      rw [← pow_mul, mul_comm r 2, ← mul_assoc, ← pow_add, show 2 * r + r = 3 * r by omega]; ring
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ_[2]) (by omega : 2 * r + 1 ≤ 3 * r)) (-z)
  have hC₀_10 : (2 : ℤ_[2]) ^ (2 * r + 1) ∣ C₀ 1 0 := by
    have hce := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 1 0)
      (comm_E12_E21 ((2 : ℤ_[2]) ^ r) ((2 : ℤ_[2]) ^ r * z))
    dsimp [C₀] at hce ⊢
    rw [hce]
    have : (2 : ℤ_[2]) ^ r * ((2 : ℤ_[2]) ^ r * z) ^ 2 = (2 : ℤ_[2]) ^ (3 * r) * z ^ 2 := by
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, show r + r * 2 = 3 * r by omega]
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ_[2]) (by omega : 2 * r + 1 ≤ 3 * r)) (z ^ 2)
  have hC₀_gf := gauss_factor C₀ u hC₀_00.symm
  obtain ⟨t1, ht1⟩ := hC₀_10
  obtain ⟨t2, ht2⟩ := hC₀_01
  have hE21_C₀ : E21 (C₀ 1 0 * ui u) ∈ ⁅Gamma r, Gamma r⁆ := by
    rw [ht1, mul_assoc]
    exact hE21_hit _
  have hE12_C₀ : E12 (ui u * C₀ 0 1) ∈ ⁅Gamma r, Gamma r⁆ := by
    rw [ht2, mul_left_comm]
    exact hE12_hit _
  have hDu_mem : D u ∈ ⁅Gamma r, Gamma r⁆ := by
    have hDu_eq : D u = (E21 (C₀ 1 0 * ui u))⁻¹ * C₀ * (E12 (ui u * C₀ 0 1))⁻¹ := by
      nth_rw 2 [hC₀_gf]
      group
    rw [hDu_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hE21_C₀) hC₀_mem)
      (Subgroup.inv_mem _ hE12_C₀)
  obtain ⟨m1, hm1⟩ := hM10
  obtain ⟨m2, hm2⟩ := hM01
  have hE21_M : E21 (M 1 0 * ui u) ∈ ⁅Gamma r, Gamma r⁆ := by
    rw [hm1, mul_assoc]; exact hE21_hit _
  have hE12_M : E12 (ui u * M 0 1) ∈ ⁅Gamma r, Gamma r⁆ := by
    rw [hm2, mul_left_comm]; exact hE12_hit _
  rw [gauss_factor M u hu_eq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hE21_M hDu_mem) hE12_M

private lemma H_subset_comm_eq1 {M : SL2} (hM : M ∈ H 1) :
    M ∈ ⁅Gamma 1, Gamma 1⁆ := by
  have hE12_hit : ∀ t : ℤ_[2], E12 (16 * t) ∈ ⁅Gamma 1, Gamma 1⁆ := by
    intro t
    let hv_isUnit : IsUnit (3 : ℤ_[2]) := isUnit_of_two_dvd_sub_one (by norm_num)
    let v : ℤ_[2]ˣ := hv_isUnit.unit
    have hv_eq : (v : ℤ_[2]) = 3 := IsUnit.unit_spec hv_isUnit
    have hv_mem : D v ∈ Gamma 1 := D_mem_Gamma (by norm_num [hv_eq])
    have hs_mem : E12 (2 * t) ∈ Gamma 1 := E12_mem_Gamma (by simp)
    have hcomm : ⁅D v, E12 (2 * t)⁆ = E12 (16 * t) := by
      rw [E12_comm, hv_eq]
      refine congrArg E12 ?_
      ring
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator hv_mem hs_mem
  have hE21_hit : ∀ t : ℤ_[2], E21 (16 * t) ∈ ⁅Gamma 1, Gamma 1⁆ := by
    intro t
    let hv_isUnit : IsUnit (3 : ℤ_[2]) := isUnit_of_two_dvd_sub_one (by norm_num)
    let v : ℤ_[2]ˣ := hv_isUnit.unit
    have hv_eq : (v : ℤ_[2]) = 3 := IsUnit.unit_spec hv_isUnit
    have hv_mem : D v ∈ Gamma 1 := D_mem_Gamma (by norm_num [hv_eq])
    have hs_mem : E21 (-18 * t) ∈ Gamma 1 :=
      E21_mem_Gamma (by rw [show (-18 : ℤ_[2]) * t = 2 ^ 1 * (-9 * t) by ring]; exact dvd_mul_right _ _)
    have hcomm : ⁅D v, E21 (-18 * t)⁆ = E21 (16 * t) := by
      rw [E21_comm]
      refine congrArg E21 ?_
      have hv_inv : ui v * 3 = 1 := by rw [← hv_eq, Units.inv_mul]
      calc (ui v ^ 2 - 1) * (-18 * t)
          = -2 * ((ui v * 3) ^ 2 - 9) * t := by ring
        _ = 16 * t := by rw [hv_inv]; ring
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator hv_mem hs_mem
  have hred : ∀ M' : SL2, M' ∈ H 1 → (8 : ℤ_[2]) ∣ (M' 0 0 - 1) →
      M' ∈ ⁅Gamma 1, Gamma 1⁆ := by
    intro M' hM' h8
    unfold H at hM'
    rw [if_pos rfl] at hM'
    rcases hM' with ⟨hMg, hM01, hM10⟩
    have hu_isUnit : IsUnit (M' 0 0) :=
      isUnit_of_two_dvd_sub_one (dvd_trans ⟨4, by norm_num⟩ h8)
    let u : ℤ_[2]ˣ := hu_isUnit.unit
    have hu_eq : (u : ℤ_[2]) = M' 0 0 := IsUnit.unit_spec hu_isUnit
    obtain ⟨w, hw⟩ := h8
    have hm00 : M' 0 0 = 1 + 8 * w := eq_add_of_sub_eq' hw
    have h16_2 : (16 : ℤ_[2]) ∣ 2 * (M' 0 0 - 1) := by
      rw [hw, show 2 * (8 * w) = 16 * w by ring]; exact dvd_mul_right 16 w
    have h16_01 : (16 : ℤ_[2]) ∣ M' 0 1 := by
      simpa using dvd_add hM01 h16_2
    have h16_10 : (16 : ℤ_[2]) ∣ M' 1 0 := by
      simpa using dvd_add hM10 h16_2
    obtain ⟨z, hz⟩ := hensel_quad 3 (by omega) w
    let C₀ := ⁅E12 (2 : ℤ_[2]), E21 (4 * z)⁆
    have hC₀_mem : C₀ ∈ ⁅Gamma 1, Gamma 1⁆ :=
      Subgroup.commutator_mem_commutator (E12_mem_Gamma (r := 1) (by simp))
        (E21_mem_Gamma (r := 1) (by rw [show (4 : ℤ_[2]) * z = 2 ^ 1 * (2 * z) by ring]; exact dvd_mul_right _ _))
    have hC₀_00 : C₀ 0 0 = (u : ℤ_[2]) := by
      have hce := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 0 0) (comm_E12_E21 2 (4 * z))
      dsimp [C₀] at hce ⊢
      rw [hce, hu_eq, hm00, ← hz]
      ring
    have hC₀_01 : (16 : ℤ_[2]) ∣ C₀ 0 1 := by
      have hce := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 0 1) (comm_E12_E21 2 (4 * z))
      dsimp [C₀] at hce ⊢
      rw [hce, show -((2 : ℤ_[2]) ^ 2 * (4 * z)) = 16 * (-z) by ring]
      exact dvd_mul_right 16 (-z)
    have hC₀_10 : (16 : ℤ_[2]) ∣ C₀ 1 0 := by
      have hce := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 1 0) (comm_E12_E21 2 (4 * z))
      dsimp [C₀] at hce ⊢
      rw [hce, show (2 : ℤ_[2]) * (4 * z) ^ 2 = 16 * (2 * z ^ 2) by ring]
      exact dvd_mul_right 16 (2 * z ^ 2)
    have hC₀_gf := gauss_factor C₀ u hC₀_00.symm
    obtain ⟨t1, ht1⟩ := hC₀_10
    obtain ⟨t2, ht2⟩ := hC₀_01
    have hE21_C₀ : E21 (C₀ 1 0 * ui u) ∈ ⁅Gamma 1, Gamma 1⁆ := by
      rw [ht1, mul_assoc]; exact hE21_hit _
    have hE12_C₀ : E12 (ui u * C₀ 0 1) ∈ ⁅Gamma 1, Gamma 1⁆ := by
      rw [ht2, mul_left_comm]; exact hE12_hit _
    have hDu_mem : D u ∈ ⁅Gamma 1, Gamma 1⁆ := by
      have hDu_eq : D u = (E21 (C₀ 1 0 * ui u))⁻¹ * C₀ * (E12 (ui u * C₀ 0 1))⁻¹ := by
        nth_rw 2 [hC₀_gf]
        group
      rw [hDu_eq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hE21_C₀) hC₀_mem)
        (Subgroup.inv_mem _ hE12_C₀)
    obtain ⟨m1, hm1⟩ := h16_10
    obtain ⟨m2, hm2⟩ := h16_01
    have hE21_M : E21 (M' 1 0 * ui u) ∈ ⁅Gamma 1, Gamma 1⁆ := by
      rw [hm1, mul_assoc]; exact hE21_hit _
    have hE12_M : E12 (ui u * M' 0 1) ∈ ⁅Gamma 1, Gamma 1⁆ := by
      rw [hm2, mul_left_comm]; exact hE12_hit _
    rw [gauss_factor M' u hu_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hE21_M hDu_mem) hE12_M
  have hM_copy := hM
  unfold H at hM_copy
  rw [if_pos rfl] at hM_copy
  rcases hM_copy with ⟨hMg, _, _⟩
  obtain ⟨k, hk⟩ := ((mem_Gamma_iff 2 M).mp hMg).1
  by_cases hk2 : (2 : ℤ_[2]) ∣ k
  · obtain ⟨w, hw⟩ := hk2
    apply hred M hM
    rw [hk, hw, show (2 : ℤ_[2]) ^ 2 * (2 * w) = 8 * w by ring]
    exact dvd_mul_right 8 w
  · have hk_sub : (2 : ℤ_[2]) ∣ k - 1 := by
      rw [← pow_one (2 : ℤ_[2]), ← ker_toZModPow_iff 1 (k - 1), map_sub, map_one]
      have hne : PadicInt.toZModPow 1 k ≠ 0 := by
        rwa [ne_eq, ker_toZModPow_iff 1 k, pow_one]
      have hz2 : PadicInt.toZModPow 1 k = 1 := by
        have : ∀ z : ZMod (2 ^ 1), z ≠ 0 → z = 1 := by decide
        exact this _ hne
      rw [hz2, sub_self]
    let K₀ : SL2 := ⁅E12 2, E21 2⁆
    have hK₀_mem : K₀ ∈ ⁅Gamma 1, Gamma 1⁆ :=
      Subgroup.commutator_mem_commutator (E12_mem_Gamma (r := 1) (by simp))
        (E21_mem_Gamma (r := 1) (by simp))
    have hK₀_H : K₀ ∈ H 1 := comm_mem_H 1 (le_refl 1)
      (E12_mem_Gamma (r := 1) (by simp)) (E21_mem_Gamma (r := 1) (by simp))
    have hM'_H : M * K₀⁻¹ ∈ H 1 := H_mul_mem 1 (le_refl 1) hM (H_inv_mem 1 hK₀_H)
    have hK₀_entries : K₀ 0 0 = 21 ∧ K₀ 0 1 = -8 ∧ K₀ 1 0 = 8 ∧ K₀ 1 1 = -3 := by
      have hce := comm_E12_E21 2 2
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 0 0) hce
        simpa [K₀] using this.trans (by norm_num)
      · have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 0 1) hce
        simpa [K₀] using this.trans (by norm_num)
      · have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 1 0) hce
        simpa [K₀] using this.trans (by norm_num)
      · have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[2] => X 1 1) hce
        simpa [K₀] using this.trans (by norm_num)
    have hM'_8 : (8 : ℤ_[2]) ∣ ((M * K₀⁻¹) 0 0 - 1) := by
      have hinvK := sl2_inv_entries K₀
      have hM00 : M 0 0 = 1 + 4 * k := by
        have h' : M 0 0 - 1 = 4 * k := by simpa [show (2 : ℤ_[2]) ^ 2 = 4 by norm_num] using hk
        exact eq_add_of_sub_eq' h'
      have hMK : (M * K₀⁻¹) 0 0 - 1 = -12 * k - 4 - 8 * M 0 1 := by
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          hinvK.1, hinvK.2.2.1, hK₀_entries.2.2.2, hK₀_entries.2.2.1, hM00]
        ring
      rw [hMK]
      obtain ⟨t, ht⟩ := hk_sub
      have hk1 : k = 1 + 2 * t := eq_add_of_sub_eq' ht
      rw [hk1, show -12 * (1 + 2 * t) - 4 - 8 * M 0 1 = 8 * (-2 - 3 * t - M 0 1) by ring]
      exact dvd_mul_right 8 _
    have hM'_comm := hred (M * K₀⁻¹) hM'_H hM'_8
    have hMeq : M = (M * K₀⁻¹) * K₀ := by group
    rw [hMeq]
    exact Subgroup.mul_mem _ hM'_comm hK₀_mem

end OMA.P434128

open OMA.P434128 OMA.S_mo_434128 in
theorem OMA.solution : type_of% @OMA.S_mo_434128.main := by
  intro r hr
  apply Set.Subset.antisymm
  · intro M hM
    exact (Subgroup.commutator_le.mpr fun A hA B hB => comm_mem_H r hr hA hB :
      ⁅Gamma r, Gamma r⁆ ≤ HSub r hr) hM
  · intro M hM
    rcases eq_or_lt_of_le hr with rfl | hr2
    · exact H_subset_comm_eq1 hM
    · exact H_subset_comm_ge2 r hr2 hM
