import OMAStatements.S_mo_372068
import Mathlib

open OMA.S_mo_372068

namespace MO372068

section RepTheory

/-- An idempotent linear endomorphism on a finite-dimensional vector space over `ℂ` has trace
equal to the dimension of its range. -/
private lemma trace_eq_finrank_range_of_idempotent {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxR hxK
      rcases hxR with ⟨y, rfl⟩
      rw [LinearMap.mem_ker] at hxK
      have h1 : P (P y) = P y := by
        simpa [LinearMap.comp_apply] using congrArg (fun f : V →ₗ[ℂ] V => f y) hP
      rw [← h1, hxK]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = P v + (v - P v) := by abel
      rw [hv]
      apply Submodule.add_mem_sup
      · exact LinearMap.mem_range_self P v
      · rw [LinearMap.mem_ker, map_sub]
        have h1 : P (P v) = P v := by
          simpa [LinearMap.comp_apply] using congrArg (fun f : V →ₗ[ℂ] V => f v) hP
        rw [h1, sub_self]
  let bR := Module.finBasis ℂ (LinearMap.range P)
  let bK := Module.finBasis ℂ (LinearMap.ker P)
  let e : (LinearMap.range P × LinearMap.ker P) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range P)) ⊕
      Fin (Module.finrank ℂ (LinearMap.ker P))) ℂ V :=
    (bR.prod bK).map e
  rw [LinearMap.trace_eq_matrix_trace ℂ b P]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  have he_apply : ∀ (x : LinearMap.range P) (y : LinearMap.ker P),
      e (x, y) = (x : V) + (y : V) := by
    intro x y
    have hcoe := Submodule.coe_prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
    change (e : (LinearMap.range P × LinearMap.ker P) →ₗ[ℂ] V) (x, y) = (x : V) + (y : V)
    rw [hcoe]
    simp
  have hL : ∀ i, LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hbi : b (Sum.inl i) = ((bR i : LinearMap.range P) : V) := by
      simp [b, Module.Basis.prod_apply, he_apply]
    have hPbi : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi]
      rcases (bR i).2 with ⟨y, hy⟩
      rw [← hy]
      simpa [LinearMap.comp_apply] using congrArg (fun f : V →ₗ[ℂ] V => f y) hP
    rw [hPbi, b.repr_self, Finsupp.single_eq_same]
  have hR : ∀ j, LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hbj : b (Sum.inr j) = ((bK j : LinearMap.ker P) : V) := by
      simp [b, Module.Basis.prod_apply, he_apply]
    have hPbj : P (b (Sum.inr j)) = 0 := by
      rw [hbj]
      exact (bK j).2
    rw [hPbj, map_zero, Finsupp.zero_apply]
  simp [hL, hR]

/-- Averaging `χ h • ρ h` over a subgroup `H` produces a nonnegative integer. -/
private lemma exists_nat_eq_avg_char_mul {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup G) [Fintype H] (χ : H →* ℂ) (ρ : Representation ℂ G V) :
    ∃ k : ℕ, ((Fintype.card H : ℂ)⁻¹) * ∑ h : H, χ h * ρ.character h = (k : ℂ) := by
  let S : V →ₗ[ℂ] V := ∑ h : H, χ h • ρ (h : G)
  let P : V →ₗ[ℂ] V := ((Fintype.card H : ℂ)⁻¹) • S
  have hHne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS : S ∘ₗ S = (Fintype.card H : ℂ) • S := by
    ext v
    change S (S v) = (Fintype.card H : ℂ) • S v
    have h1 : S (S v) = ∑ h₁ : H, ∑ h₂ : H, χ (h₂ * h₁) • ρ ((h₂ * h₁ : H) : G) v := by
      dsimp only [S]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [smul_smul, mul_comm (χ h₁) (χ h₂), ← map_mul, Subgroup.coe_mul, ρ.map_mul]
      rfl
    rw [h1]
    have hinner : ∀ h₁ : H,
        ∑ h₂ : H, χ (h₂ * h₁) • ρ ((h₂ * h₁ : H) : G) v = S v := by
      intro h₁
      dsimp only [S]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      exact Fintype.sum_equiv (Equiv.mulRight h₁) _ _ (fun _ => rfl)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hP : P ∘ₗ P = P := by
    dsimp only [P]
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hS, smul_smul]
    congr 1
    field_simp [hHne]
  refine ⟨Module.finrank ℂ (LinearMap.range P), ?_⟩
  rw [← trace_eq_finrank_range_of_idempotent P hP]
  dsimp only [P, S]
  rw [map_smul, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  rfl

private lemma character_conj {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g x : G) :
    ρ.character (g * x * g⁻¹) = ρ.character x := by
  change LinearMap.trace ℂ V (ρ (g * x * g⁻¹)) = LinearMap.trace ℂ V (ρ x)
  rw [ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm]
  rw [← mul_assoc, ← ρ.map_mul, inv_mul_cancel, ρ.map_one, one_mul]

/-- If the Frobenius-Schur sum for every class function is represented by a sum of two
1-dimensional induced characters from subgroups `H₁, H₂`, then `fsIndicator ρ ≠ -1`. -/
private lemma fsIndicator_ne_neg_one_of_model {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H₁ H₂ : Subgroup G) [Fintype H₁] [Fintype H₂]
    (χ₁ : H₁ →* ℂ) (χ₂ : H₂ →* ℂ)
    (hmodel : ∀ f : G → ℂ, (∀ g x : G, f (g * x * g⁻¹) = f x) →
      ∑ g : G, f (g ^ 2) =
        (H₁.index : ℂ) * ∑ h : H₁, χ₁ h * f h +
        (H₂.index : ℂ) * ∑ h : H₂, χ₂ h * f h)
    (ρ : Representation ℂ G V) :
    fsIndicator ρ ≠ -1 := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_eq_avg_char_mul H₁ χ₁ ρ
  obtain ⟨k₂, hk₂⟩ := exists_nat_eq_avg_char_mul H₂ χ₂ ρ
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH₁ne : (Fintype.card H₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH₂ne : (Fintype.card H₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hidx₁ : (H₁.index : ℂ) * (Fintype.card H₁ : ℂ) = (Fintype.card G : ℂ) := by
    have h := H₁.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hidx₂ : (H₂.index : ℂ) * (Fintype.card H₂ : ℂ) = (Fintype.card G : ℂ) := by
    have h := H₂.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hfs : fsIndicator ρ = ((k₁ + k₂ : ℕ) : ℂ) := by
    unfold fsIndicator
    rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
    rw [hmodel ρ.character (character_conj ρ)]
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    have h1 : (Fintype.card G : ℂ)⁻¹ * (H₁.index : ℂ) = (Fintype.card H₁ : ℂ)⁻¹ := by
      field_simp [hGne, hH₁ne]
      exact hidx₁
    have h2 : (Fintype.card G : ℂ)⁻¹ * (H₂.index : ℂ) = (Fintype.card H₂ : ℂ)⁻¹ := by
      field_simp [hGne, hH₂ne]
      exact hidx₂
    rw [h1, h2, hk₁, hk₂, Nat.cast_add]
  intro hneg
  rw [hfs] at hneg
  have hre := congrArg Complex.re hneg
  simp at hre
  linarith

end RepTheory

section SL2General

abbrev SL2 (F : Type) [CommRing F] := Matrix.SpecialLinearGroup (Fin 2) F

section SL2Basic

variable {F : Type} [Field F]

/-- Underlying `2 × 2` matrix of an element of `SL(2, F)` with clean domain type `SL2 F`. -/
private def sl2Mat (A : SL2 F) : Matrix (Fin 2) (Fin 2) F := A.1

/-- Construct an element of `SL(2, F)` from its 4 entries and determinant condition. -/
private def mkSL2 (a b c d : F) (h : a * d - b * c = 1) : SL2 F :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

private lemma sl2_ext {A B : SL2 F} (h : sl2Mat A = sl2Mat B) : A = B :=
  Subtype.ext h

private lemma sl2_ext_entries {A B : SL2 F}
    (h00 : sl2Mat A 0 0 = sl2Mat B 0 0) (h01 : sl2Mat A 0 1 = sl2Mat B 0 1)
    (h10 : sl2Mat A 1 0 = sl2Mat B 1 0) (h11 : sl2Mat A 1 1 = sl2Mat B 1 1) : A = B := by
  apply sl2_ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

@[simp] private lemma sl2Mat_mkSL2 (a b c d : F) (h : a * d - b * c = 1) :
    sl2Mat (mkSL2 a b c d h) = !![a, b; c, d] := rfl

@[simp] private lemma sl2Mat_one : sl2Mat (1 : SL2 F) = 1 := rfl

@[simp] private lemma sl2Mat_mul (A B : SL2 F) :
    sl2Mat (A * B) = sl2Mat A * sl2Mat B := rfl

@[simp] private lemma sl2Mat_sq (A : SL2 F) :
    sl2Mat (A ^ 2) = sl2Mat A * sl2Mat A := by
  rw [sq, sl2Mat_mul]

private lemma sl2_det (A : SL2 F) :
    sl2Mat A 0 0 * sl2Mat A 1 1 - sl2Mat A 0 1 * sl2Mat A 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

private lemma sl2Mat_inv (A : SL2 F) :
    sl2Mat A⁻¹ = !![sl2Mat A 1 1, -sl2Mat A 0 1; -sl2Mat A 1 0, sl2Mat A 0 0] := by
  have hdet := sl2_det A
  let B : SL2 F := mkSL2 (sl2Mat A 1 1) (-sl2Mat A 0 1) (-sl2Mat A 1 0) (sl2Mat A 0 0)
    (by linear_combination hdet)
  have hAB : A * B = 1 := by
    apply sl2_ext_entries <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hinv : A⁻¹ = B := (eq_inv_of_mul_eq_one_right hAB).symm
  rw [hinv]
  rfl

/-- Trace of an element of `SL(2, F)`. -/
private def trSL2 (A : SL2 F) : F := Matrix.trace (sl2Mat A)

private lemma trSL2_eq (A : SL2 F) : trSL2 A = sl2Mat A 0 0 + sl2Mat A 1 1 := by
  simp [trSL2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- The element `-I` in `SL(2, F)`. -/
private def negOne : SL2 F :=
  mkSL2 (-1) 0 0 (-1) (by ring)

@[simp] private lemma sl2Mat_negOne : sl2Mat (negOne : SL2 F) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negOne]

private lemma negOne_sq : (negOne : SL2 F) ^ 2 = 1 := by
  apply sl2_ext
  simp

private lemma negOne_mul_comm (A : SL2 F) : (negOne : SL2 F) * A = A * negOne := by
  apply sl2_ext
  simp

private lemma sl2Mat_negOne_mul (A : SL2 F) : sl2Mat (negOne * A) = -sl2Mat A := by
  simp

private lemma trSL2_negOne_mul (A : SL2 F) : trSL2 (negOne * A) = -trSL2 A := by
  simp [trSL2]

private lemma sl2_cayley_hamilton (A : SL2 F) :
    sl2Mat A * sl2Mat A = trSL2 A • sl2Mat A - 1 := by
  have hdet := sl2_det A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trSL2_eq]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma trSL2_sq (A : SL2 F) : trSL2 (A ^ 2) = trSL2 A ^ 2 - 2 := by
  unfold trSL2
  rw [sl2Mat_sq, sl2_cayley_hamilton, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have htr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) F) = 2 := by
    simp [Matrix.trace]
  rw [htr1, trSL2, sq]

private lemma mem_center_sl2_iff (A : SL2 F) :
    A ∈ Subgroup.center (SL2 F) ↔ A = 1 ∨ A = negOne := by
  constructor
  · intro hA
    rw [Subgroup.mem_center_iff] at hA
    let E12 : SL2 F := mkSL2 1 1 0 1 (by ring)
    let E21 : SL2 F := mkSL2 1 0 1 1 (by ring)
    have h1 : sl2Mat E12 * sl2Mat A = sl2Mat A * sl2Mat E12 := by
      simpa [sl2Mat_mul] using congrArg sl2Mat (hA E12)
    have h2 : sl2Mat E21 * sl2Mat A = sl2Mat A * sl2Mat E21 := by
      simpa [sl2Mat_mul] using congrArg sl2Mat (hA E21)
    have h10 : sl2Mat A 1 0 = 0 := by
      have := congrFun (congrFun h1 0) 0
      simp [E12, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have h01 : sl2Mat A 0 1 = 0 := by
      have := congrFun (congrFun h2 0) 0
      simp [E21, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have hdiag : sl2Mat A 0 0 = sl2Mat A 1 1 := by
      have := congrFun (congrFun h1 0) 1
      simp [E12, Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination -this
    have hsq : sl2Mat A 0 0 ^ 2 = 1 := by
      have hdet := sl2_det A
      rw [h10, h01, ← hdiag] at hdet
      simpa [sq] using hdet
    rcases sq_eq_one_iff.mp hsq with h | h
    · left
      apply sl2_ext_entries <;> simp [h, ← hdiag, h01, h10]
    · right
      apply sl2_ext_entries <;> simp [h, ← hdiag, h01, h10]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro g
      exact (negOne_mul_comm g).symm

/-- Diagonal matrix `diag(a, a⁻¹)` in `SL(2, F)`. -/
private def diagSL (a : F) (ha : a ≠ 0) : SL2 F :=
  mkSL2 a 0 0 a⁻¹ (by simp [ha])

/-- Any matrix in `SL(2, F)` with trace `a + a⁻¹` where `a ≠ 0` and `a^2 ≠ 1` is conjugate
in `SL(2, F)` to `diag(a, a⁻¹)`. Works in all characteristics! -/
private lemma sl2_conj_diag_of_split (A : SL2 F) (a : F) (ha : a ≠ 0) (ha2 : a ^ 2 ≠ 1)
    (htr : trSL2 A = a + a⁻¹) :
    ∃ P : SL2 F, P * A * P⁻¹ = diagSL a ha := by
  have ha_ne_inv : a ≠ a⁻¹ := by
    intro h
    apply ha2
    calc a ^ 2 = a * a := sq a
      _ = a * a⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ ha
  have eigvec : ∀ r : F, r ^ 2 - (sl2Mat A 0 0 + sl2Mat A 1 1) * r + 1 = 0 →
      ∃ v₀ v₁ : F, (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧
        sl2Mat A 0 0 * v₀ + sl2Mat A 0 1 * v₁ = r * v₀ ∧
        sl2Mat A 1 0 * v₀ + sl2Mat A 1 1 * v₁ = r * v₁ := by
    intro r hr
    have hdet := sl2_det A
    by_cases h01 : sl2Mat A 0 1 ≠ 0
    · refine ⟨sl2Mat A 0 1, r - sl2Mat A 0 0, Or.inl h01, by ring, ?_⟩
      linear_combination -hr - hdet
    · push Not at h01
      by_cases h00 : sl2Mat A 0 0 = r
      · by_cases h11 : sl2Mat A 1 1 = r
        · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h01], by simp [h11]⟩
        · refine ⟨r - sl2Mat A 1 1, sl2Mat A 1 0, Or.inl (sub_ne_zero.mpr (Ne.symm h11)),
            ?_, by ring⟩
          rw [h01, h00]; ring
      · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h01], by
          have hfact : (sl2Mat A 0 0 - r) * (sl2Mat A 1 1 - r) = 0 := by
            rw [h01] at hdet
            linear_combination hr + hdet
          rcases mul_eq_zero.mp hfact with h | h
          · exact absurd (sub_eq_zero.mp h) h00
          · simp [sub_eq_zero.mp h]⟩
  have htr' : sl2Mat A 0 0 + sl2Mat A 1 1 = a + a⁻¹ := by rw [← trSL2_eq A, htr]
  have hra : a ^ 2 - (sl2Mat A 0 0 + sl2Mat A 1 1) * a + 1 = 0 := by
    rw [htr']; field_simp [ha]; ring
  have hrai : (a⁻¹) ^ 2 - (sl2Mat A 0 0 + sl2Mat A 1 1) * a⁻¹ + 1 = 0 := by
    rw [htr']; field_simp [ha]; ring
  obtain ⟨u₀, u₁, hu_nz, hu0, hu1⟩ := eigvec a hra
  obtain ⟨w₀, w₁, hw_nz, hw0, hw1⟩ := eigvec a⁻¹ hrai
  let d : F := u₀ * w₁ - u₁ * w₀
  have hd : d ≠ 0 := by
    intro hd0
    have h1 : (a - a⁻¹) * (u₀ * w₀) = 0 := by
      have eq1 : (sl2Mat A 0 0 * u₀ + sl2Mat A 0 1 * u₁) * w₀ -
          (sl2Mat A 0 0 * w₀ + sl2Mat A 0 1 * w₁) * u₀ =
          sl2Mat A 0 1 * (u₁ * w₀ - u₀ * w₁) := by ring
      rw [hu0, hw0] at eq1
      have : u₁ * w₀ - u₀ * w₁ = -d := by dsimp [d]; ring
      rw [this, hd0, neg_zero, mul_zero] at eq1
      linear_combination eq1
    have h2 : (a - a⁻¹) * (u₁ * w₁) = 0 := by
      have eq2 : (sl2Mat A 1 0 * u₀ + sl2Mat A 1 1 * u₁) * w₁ -
          (sl2Mat A 1 0 * w₀ + sl2Mat A 1 1 * w₁) * u₁ =
          sl2Mat A 1 0 * (u₀ * w₁ - u₁ * w₀) := by ring
      rw [hu1, hw1] at eq2
      change a * u₁ * w₁ - a⁻¹ * w₁ * u₁ = sl2Mat A 1 0 * d at eq2
      rw [hd0, mul_zero] at eq2
      linear_combination eq2
    have hsub : a - a⁻¹ ≠ 0 := sub_ne_zero.mpr ha_ne_inv
    have huw0 : u₀ * w₀ = 0 := (mul_eq_zero.mp h1).resolve_left hsub
    have huw1 : u₁ * w₁ = 0 := (mul_eq_zero.mp h2).resolve_left hsub
    dsimp [d] at hd0
    rcases hu_nz with hu0_nz | hu1_nz
    · have hw0_z : w₀ = 0 := (mul_eq_zero.mp huw0).resolve_left hu0_nz
      have hw1_z : w₁ = 0 := by
        have : u₀ * w₁ = 0 := by rw [hw0_z, mul_zero, sub_zero] at hd0; exact hd0
        exact (mul_eq_zero.mp this).resolve_left hu0_nz
      rcases hw_nz with h | h <;> exact h (by assumption)
    · have hw1_z : w₁ = 0 := (mul_eq_zero.mp huw1).resolve_left hu1_nz
      have hw0_z : w₀ = 0 := by
        have : -(u₁ * w₀) = 0 := by rw [hw1_z, mul_zero, zero_sub] at hd0; exact hd0
        exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hu1_nz
      rcases hw_nz with h | h <;> exact h (by assumption)
  let Q : SL2 F := mkSL2 (d⁻¹ * u₀) w₀ (d⁻¹ * u₁) w₁ (by
    have : d⁻¹ * u₀ * w₁ - w₀ * (d⁻¹ * u₁) = d⁻¹ * d := by dsimp [d]; ring
    rw [this, inv_mul_cancel₀ hd])
  have hAQ : A * Q = Q * diagSL a ha := by
    apply sl2_ext_entries <;>
      simp [Q, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination d⁻¹ * hu0
    · linear_combination hw0
    · linear_combination d⁻¹ * hu1
    · linear_combination hw1
  refine ⟨Q⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, hAQ, ← mul_assoc, inv_mul_cancel, one_mul]

end SL2Basic

section SL2Counting

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `|SL(2, F)| = q * (q - 1) * (q + 1)` where `q = |F|`. -/
private lemma card_sl2 :
    Fintype.card (SL2 F) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let cols : Finset (F × F) := Finset.univ.filter (fun p : F × F => p ≠ (0, 0))
  have hcols_card : cols.card = q * q - 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F × F)))
      (p := fun p : F × F => p ≠ (0, 0))
    have hnot : (Finset.univ.filter (fun p : F × F => ¬ p ≠ (0, 0))).card = 1 := by
      have : Finset.univ.filter (fun p : F × F => ¬ p ≠ (0, 0)) = {(0, 0)} := by
        ext p; simp
      rw [this, Finset.card_singleton]
    rw [hnot, Finset.card_univ, Fintype.card_prod] at h
    dsimp [cols, q] at *
    omega
  let f : SL2 F → {p : F × F // p ∈ cols} × F := fun A =>
    (⟨(sl2Mat A 0 0, sl2Mat A 1 0), by
      simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq, not_and]
      intro h0 h1
      have hdet := sl2_det A
      rw [h0, h1] at hdet
      simp at hdet⟩,
     if sl2Mat A 0 0 ≠ 0 then sl2Mat A 0 1 else sl2Mat A 1 1)
  let g : {p : F × F // p ∈ cols} × F → SL2 F := fun ⟨⟨(a, c), hp⟩, t⟩ =>
    if ha : a ≠ 0 then
      mkSL2 a t c ((1 + t * c) / a) (by field_simp [ha]; ring)
    else
      have hc : c ≠ 0 := by
        simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq,
          not_and] at hp
        push Not at ha
        exact hp ha
      mkSL2 0 (-(1 / c)) c t (by field_simp [hc]; ring)
  have hfg : Function.LeftInverse g f := by
    intro A
    dsimp only [f, g]
    have hdet := sl2_det A
    by_cases ha : sl2Mat A 0 0 ≠ 0
    · rw [dif_pos ha, if_pos ha]
      apply sl2_ext_entries <;> simp
      field_simp [ha]
      linear_combination -hdet
    · rw [dif_neg ha, if_neg ha]
      push Not at ha
      have hc : sl2Mat A 1 0 ≠ 0 := by
        intro hc
        rw [ha, hc] at hdet
        simp at hdet
      apply sl2_ext_entries <;> simp [ha]
      field_simp [hc]
      rw [ha] at hdet
      linear_combination hdet
  have hgf : Function.RightInverse g f := by
    rintro ⟨⟨⟨a, c⟩, hp⟩, t⟩
    dsimp only [f, g]
    by_cases ha : a ≠ 0
    · rw [dif_pos ha]
      ext <;> simp [ha]
    · rw [dif_neg ha]
      push Not at ha
      ext <;> simp [ha]
  have hcard : Fintype.card (SL2 F) = cols.card * q := by
    rw [Fintype.card_congr ⟨f, g, hfg, hgf⟩, Fintype.card_prod, Fintype.card_coe]
  rw [hcard, hcols_card]
  have hmul : (q - 1) * (q + 1) = q * q - 1 := by
    have hq1 : 1 ≤ q := by omega
    have h1 : 1 ≤ q * q := by nlinarith
    zify [hq1, h1]
    ring
  rw [← hmul]
  ring

/-- Unified count of matrices in `SL(2, F)` with a given trace `t`. -/
private lemma card_sl2_trace_eq (t : F) :
    (Finset.univ.filter (fun A : SL2 F => trSL2 A = t)).card =
      Fintype.card F * (Fintype.card F - 1) +
        (Finset.univ.filter (fun x : F => x ^ 2 - t * x + 1 = 0)).card * Fintype.card F := by
  let q := Fintype.card F
  have hq1 : 1 ≤ q := Fintype.card_pos
  let S := Finset.univ.filter (fun A : SL2 F => trSL2 A = t)
  have hpart : S.card = ∑ x : F, (S.filter (fun A : SL2 F => sl2Mat A 0 0 = x)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext A
      simp
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A hx hy
      simp only [Finset.mem_filter] at hx hy
      exact hxy (hx.2.symm.trans hy.2)
  rw [hpart]
  have hfiber : ∀ x : F,
      (S.filter (fun A : SL2 F => sl2Mat A 0 0 = x)).card =
        if x ^ 2 - t * x + 1 = 0 then 2 * q - 1 else q - 1 := by
    intro x
    let c : F := x * (t - x) - 1
    have hc_eq : c = -(x ^ 2 - t * x + 1) := by dsimp [c]; ring
    let P := Finset.univ.filter (fun p : F × F => p.1 * p.2 = c)
    have hbij : (S.filter (fun A : SL2 F => sl2Mat A 0 0 = x)).card = P.card := by
      apply Finset.card_bij (fun A _ => (sl2Mat A 0 1, sl2Mat A 1 0))
      · intro A hA
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdet := sl2_det A
        have htr := trSL2_eq A
        rw [hA.1, hA.2] at htr
        have h11 : sl2Mat A 1 1 = t - x := by linear_combination -htr
        rw [hA.2, h11] at hdet
        dsimp [c]
        linear_combination -hdet
      · intro A hA B hB hEq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
        simp only [Prod.mk.injEq] at hEq
        have htrA := trSL2_eq A
        have htrB := trSL2_eq B
        rw [hA.1, hA.2] at htrA
        rw [hB.1, hB.2] at htrB
        apply sl2_ext_entries
        · exact hA.2.trans hB.2.symm
        · exact hEq.1
        · exact hEq.2
        · linear_combination htrB - htrA
      · intro ⟨y, z⟩ hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨mkSL2 x y z (t - x) (by dsimp [c] at hp; linear_combination -hp), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, trSL2_eq, sl2Mat_mkSL2]
        exact ⟨by simp, by simp⟩
    rw [hbij]
    by_cases h0 : x ^ 2 - t * x + 1 = 0
    · rw [if_pos h0]
      have hc0 : c = 0 := by rw [hc_eq, h0, neg_zero]
      have hP : P = (Finset.univ.filter (fun p : F × F => p.1 = 0)) ∪
          (Finset.univ.filter (fun p : F × F => p.2 = 0)) := by
        ext ⟨y, z⟩
        simp [P, hc0, mul_eq_zero]
      rw [hP]
      have hU := Finset.card_union_add_card_inter
        (Finset.univ.filter (fun p : F × F => p.1 = 0))
        (Finset.univ.filter (fun p : F × F => p.2 = 0))
      have hA : (Finset.univ.filter (fun p : F × F => p.1 = 0)).card = q := by
        have : Finset.univ.filter (fun p : F × F => p.1 = 0) =
            Finset.univ.image (fun z : F => ((0 : F), z)) := by
          ext ⟨y, z⟩; simp [eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ]
      have hB : (Finset.univ.filter (fun p : F × F => p.2 = 0)).card = q := by
        have : Finset.univ.filter (fun p : F × F => p.2 = 0) =
            Finset.univ.image (fun y : F => (y, (0 : F))) := by
          ext ⟨y, z⟩; simp [eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_univ]
      have hI : ((Finset.univ.filter (fun p : F × F => p.1 = 0)) ∩
          (Finset.univ.filter (fun p : F × F => p.2 = 0))).card = 1 := by
        have : (Finset.univ.filter (fun p : F × F => p.1 = 0)) ∩
            (Finset.univ.filter (fun p : F × F => p.2 = 0)) = {(0, 0)} := by
          ext ⟨y, z⟩; simp
        rw [this, Finset.card_singleton]
      omega
    · rw [if_neg h0]
      have hcne : c ≠ 0 := by
        rw [hc_eq, neg_ne_zero]
        exact h0
      have hP : P = (Finset.univ.filter (fun y : F => y ≠ 0)).image (fun y => (y, c / y)) := by
        ext ⟨y, z⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · intro hyz
          have hy : y ≠ 0 := by
            intro h; rw [h, zero_mul] at hyz; exact hcne hyz.symm
          exact ⟨y, hy, rfl, by rw [← hyz, mul_div_cancel_left₀ z hy]⟩
        · rintro ⟨y', hy', rfl, rfl⟩
          exact mul_div_cancel₀ c hy'
      rw [hP, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      have hnz : (Finset.univ.filter (fun y : F => y ≠ 0)).card = q - 1 := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
          (p := fun y : F => y ≠ 0)
        have h0c : (Finset.univ.filter (fun y : F => ¬ y ≠ 0)).card = 1 := by
          have : Finset.univ.filter (fun y : F => ¬ y ≠ 0) = {0} := by ext y; simp
          rw [this, Finset.card_singleton]
        rw [h0c, Finset.card_univ] at h
        dsimp [q] at *
        omega
      exact hnz
  simp_rw [hfiber]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hcomp : (Finset.univ.filter (fun x : F => ¬ x ^ 2 - t * x + 1 = 0)).card =
      q - (Finset.univ.filter (fun x : F => x ^ 2 - t * x + 1 = 0)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (p := fun x : F => x ^ 2 - t * x + 1 = 0)
    rw [Finset.card_univ] at h
    dsimp [q] at *
    omega
  rw [hcomp]
  have hRle : (Finset.univ.filter (fun x : F => x ^ 2 - t * x + 1 = 0)).card ≤ q := by
    have := Finset.card_filter_le (Finset.univ : Finset F) (fun x : F => x ^ 2 - t * x + 1 = 0)
    simpa [q] using this
  generalize (Finset.univ.filter (fun x : F => x ^ 2 - t * x + 1 = 0)).card = r at hRle ⊢
  change r * (2 * q - 1) + (q - r) * (q - 1) = q * (q - 1) + r * q
  zify [hq1, hRle]
  have h2q : 1 ≤ 2 * q := by omega
  zify [h2q]
  ring

end SL2Counting

end SL2General

section Char2Case

open scoped Classical

section Char2Basic

variable {F : Type} [Field F]

private lemma add_self_char2 (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by grind

private lemma neg_eq_self_char2 (h2 : (2 : F) = 0) (x : F) : -x = x := by grind

private lemma sub_eq_add_char2 (h2 : (2 : F) = 0) (x y : F) : x - y = x + y := by grind

private lemma add_sq_char2 (h2 : (2 : F) = 0) (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by grind

private lemma sq_injective_char2 (h2 : (2 : F) = 0) : Function.Injective (fun x : F => x ^ 2) := by
  intro x y hxy
  dsimp only at hxy
  have h0 : (x + y) ^ 2 = 0 := by grind
  have h1 : x + y = 0 := sq_eq_zero_iff.mp h0
  grind

end Char2Basic

variable {F : Type} [Field F] [Fintype F]

private lemma sq_bijective_char2 (h2 : (2 : F) = 0) : Function.Bijective (fun x : F => x ^ 2) :=
  Finite.injective_iff_bijective.mp (sq_injective_char2 h2)

private lemma exists_sq_eq_char2 (h2 : (2 : F) = 0) (x : F) : ∃ y : F, y ^ 2 = x :=
  (sq_bijective_char2 h2).2 x

/-- In a finite field of characteristic 2, the Artin-Schreier image `{x^2 + x}` has size `q/2`,
so there exists `α` not in the image, and any two non-images sum to an image. -/
private lemma exists_artin_schreier_nonimage (h2 : (2 : F) = 0) :
    ∃ α : F, (∀ x : F, x ^ 2 + x ≠ α) ∧
      (∀ β : F, (∀ x : F, x ^ 2 + x ≠ β) → ∃ x : F, x ^ 2 + x = α + β) ∧
      2 ∣ Fintype.card F := by
  let φ : F → F := fun x => x ^ 2 + x
  have hφ_add : ∀ x y : F, φ (x + y) = φ x + φ y := by
    intro x y; dsimp [φ]; grind
  have hφ_eq : ∀ x y : F, φ x = φ y ↔ y = x ∨ y = x + 1 := by
    intro x y
    constructor
    · intro h
      have h0 : (y + x) * (y + x + 1) = 0 := by dsimp [φ] at h; grind
      rcases mul_eq_zero.mp h0 with h1 | h1
      · left; grind
      · right; grind
    · rintro (rfl | rfl)
      · rfl
      · dsimp [φ]; grind
  let im : Finset F := Finset.univ.image φ
  have him_card : 2 * im.card = Fintype.card F := by
    have hfiber : ∀ y ∈ im, (Finset.univ.filter (fun x : F => φ x = y)).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      have hset : Finset.univ.filter (fun z : F => φ z = φ x) = {x, x + 1} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [eq_comm, hφ_eq]
      rw [hset, Finset.card_pair]
      intro h
      have : (1 : F) = 0 := by linear_combination -h
      exact one_ne_zero this
    have hsum : ∑ y ∈ im, (Finset.univ.filter (fun x : F => φ x = y)).card = Fintype.card F := by
      rw [← Finset.card_biUnion]
      · convert Finset.card_univ (α := F)
        ext x
        simp [im]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z ha hb
        simp only [Finset.mem_filter] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hlt : im.card < Fintype.card F := by
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    omega
  have hne : im ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ] at hlt; omega
  obtain ⟨α, hα_not_mem⟩ : ∃ α : F, α ∉ im := by
    by_contra hall
    push Not at hall
    apply hne
    ext x; simp [hall x]
  have hα : ∀ x : F, x ^ 2 + x ≠ α := by
    intro x hx
    exact hα_not_mem (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
  refine ⟨α, hα, ?_, ⟨im.card, by omega⟩⟩
  intro β hβ
  have hβ_not_mem : β ∉ im := by
    intro h
    rcases Finset.mem_image.mp h with ⟨x, _, hx⟩
    exact hβ x hx
  let im2 : Finset F := im.image (fun y => y + α)
  have hdisj : Disjoint im im2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, hyz⟩
    rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩
    apply hα (x + w)
    dsimp [φ] at hyz
    grind
  have him2_card : im2.card = im.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact add_right_cancel hab
  have hunion : im ∪ im2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, him2_card]
    omega
  have hβ_in : β ∈ im ∪ im2 := by rw [hunion]; exact Finset.mem_univ β
  rcases Finset.mem_union.mp hβ_in with h1 | h2'
  · exact absurd h1 hβ_not_mem
  · rcases Finset.mem_image.mp h2' with ⟨y, hy, hyβ⟩
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    refine ⟨x, ?_⟩
    dsimp [φ] at hyβ
    grind

/-- Monomial subgroup `H₁` of `SL(2, F)` in characteristic 2 (order `2(q - 1)`). -/
private def H1Char2 (F : Type) [Field F] : Subgroup (SL2 F) where
  carrier := {A | (sl2Mat A 0 1 = 0 ∧ sl2Mat A 1 0 = 0) ∨ (sl2Mat A 0 0 = 0 ∧ sl2Mat A 1 1 = 0)}
  one_mem' := Or.inl ⟨rfl, rfl⟩
  mul_mem' := by
    intro A B hA hB
    rcases hA with ⟨hA01, hA10⟩ | ⟨hA00, hA11⟩ <;> rcases hB with ⟨hB01, hB10⟩ | ⟨hB00, hB11⟩
    · left; simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA10, hB01, hB10]
    · right; simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA10, hB00, hB11]
    · right; simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA11, hB01, hB10]
    · left; simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA11, hB00, hB11]
  inv_mem' := by
    intro A hA
    rcases hA with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · left; simp [sl2Mat_inv, h01, h10]
    · right; simp [sl2Mat_inv, h00, h11]

private lemma card_H1Char2 (h2 : (2 : F) = 0) :
    Fintype.card (H1Char2 F) = 2 * (Fintype.card F - 1) := by
  let S : Finset (SL2 F) := Finset.univ.filter (fun A => A ∈ H1Char2 F)
  have hcard : Fintype.card (H1Char2 F) = S.card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  let S₁ : Finset (SL2 F) := (Finset.univ.filter (fun a : F => a ≠ 0)).image
    (fun a => if ha : a ≠ 0 then diagSL a ha else 1)
  let S₂ : Finset (SL2 F) := (Finset.univ.filter (fun a : F => a ≠ 0)).image
    (fun a => if ha : a ≠ 0 then mkSL2 0 a a⁻¹ 0 (by
      have : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
      grind) else 1)
  have hS : S = S₁ ∪ S₂ := by
    ext A
    simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    change ((sl2Mat A 0 1 = 0 ∧ sl2Mat A 1 0 = 0) ∨ (sl2Mat A 0 0 = 0 ∧ sl2Mat A 1 1 = 0)) ↔ _
    constructor
    · rintro (⟨h01, h10⟩ | ⟨h00, h11⟩)
      · left
        have hdet := sl2_det A
        rw [h01, h10, mul_zero, sub_zero] at hdet
        have ha : sl2Mat A 0 0 ≠ 0 := by
          intro h; rw [h, zero_mul] at hdet; exact zero_ne_one hdet
        refine ⟨sl2Mat A 0 0, ha, ?_⟩
        rw [dif_pos ha]
        apply sl2_ext_entries <;> simp [diagSL, h01, h10]
        field_simp [ha]
        exact hdet.symm
      · right
        have hdet := sl2_det A
        rw [h00, h11, zero_mul, zero_sub] at hdet
        have ha : sl2Mat A 0 1 ≠ 0 := by
          intro h; rw [h, zero_mul, neg_zero] at hdet; exact zero_ne_one hdet
        refine ⟨sl2Mat A 0 1, ha, ?_⟩
        rw [dif_pos ha]
        apply sl2_ext_entries <;> simp [h00, h11]
        have hmul : sl2Mat A 0 1 * sl2Mat A 1 0 = 1 := by grind
        field_simp [ha]
        exact hmul.symm
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · rw [dif_pos ha]; left; simp [diagSL]
      · rw [dif_pos ha]; right; simp
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro A h1 h2'
    rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp h2' with ⟨b, hb, hEq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [dif_pos ha, dif_pos hb] at hEq
    have := congrArg (fun M : SL2 F => sl2Mat M 0 0) hEq
    simp [diagSL] at this
    exact ha this.symm
  have hS₁ : S₁.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injOn]
    · have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
        (p := fun a : F => a ≠ 0)
      have h0 : (Finset.univ.filter (fun a : F => ¬ a ≠ 0)).card = 1 := by
        have : Finset.univ.filter (fun a : F => ¬ a ≠ 0) = {0} := by ext a; simp
        rw [this, Finset.card_singleton]
      rw [h0, Finset.card_univ] at h
      omega
    · intro a ha b hb hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      dsimp only at hEq
      rw [dif_pos ha, dif_pos hb] at hEq
      have := congrArg (fun M : SL2 F => sl2Mat M 0 0) hEq
      simpa [diagSL] using this
  have hS₂ : S₂.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injOn]
    · have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
        (p := fun a : F => a ≠ 0)
      have h0 : (Finset.univ.filter (fun a : F => ¬ a ≠ 0)).card = 1 := by
        have : Finset.univ.filter (fun a : F => ¬ a ≠ 0) = {0} := by ext a; simp
        rw [this, Finset.card_singleton]
      rw [h0, Finset.card_univ] at h
      omega
    · intro a ha b hb hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      dsimp only at hEq
      rw [dif_pos ha, dif_pos hb] at hEq
      have := congrArg (fun M : SL2 F => sl2Mat M 0 1) hEq
      simpa using this
  rw [hS, Finset.card_union_of_disjoint hdisj, hS₁, hS₂]
  omega

/-- The non-split torus normalizer `H₂` of `SL(2, F)` in characteristic 2 (order `2(q + 1)`),
defined using an Artin-Schreier non-image `α`. -/
private def isTnsChar2 (α : F) (A : SL2 F) : Prop :=
  sl2Mat A 0 1 = α * sl2Mat A 1 0 ∧ sl2Mat A 1 1 = sl2Mat A 0 0 + sl2Mat A 1 0

private def isJTnsChar2 (α : F) (A : SL2 F) : Prop :=
  sl2Mat A 0 0 = sl2Mat A 1 1 ∧ sl2Mat A 0 1 = α * sl2Mat A 1 0 + sl2Mat A 1 1

private def H2Char2 (α : F) (h2 : (2 : F) = 0) : Subgroup (SL2 F) where
  carrier := {A | isTnsChar2 α A ∨ isJTnsChar2 α A}
  one_mem' := Or.inl ⟨by simp, by simp⟩
  mul_mem' := by
    intro A B hA hB
    rcases hA with ⟨hA01, hA11⟩ | ⟨hA00, hA01⟩ <;>
      rcases hB with ⟨hB01, hB11⟩ | ⟨hB00, hB01⟩
    · left
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA11, hB01, hB11] <;> grind
    · right
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA11, hB00, hB01] <;> grind
    · right
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hB01, hB11] <;> grind
    · left
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hB00, hB01] <;> grind
  inv_mem' := by
    intro A hA
    rcases hA with ⟨h01, h11⟩ | ⟨h00, h01⟩
    · left
      refine ⟨by simp [sl2Mat_inv, h01, h11], by simp [sl2Mat_inv, h01, h11]⟩
    · right
      refine ⟨by simp [sl2Mat_inv, h00, h01], by simp [sl2Mat_inv, h00, h01]; grind⟩

omit [Fintype F] in
private lemma not_both_Tns_JTns (α : F) (h2 : (2 : F) = 0) (A : SL2 F) :
    ¬ (isTnsChar2 α A ∧ isJTnsChar2 α A) := by
  rintro ⟨⟨h1, h2'⟩, ⟨h3, h4⟩⟩
  have h10 : sl2Mat A 1 0 = 0 := by grind
  have h11 : sl2Mat A 1 1 = 0 := by grind
  have hdet := sl2_det A
  rw [h10, h11, mul_zero, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

/-- The sign character `χ₂ : H₂ →* ℂ` (`+1` on `T_ns`, `-1` on `J * T_ns`). -/
private noncomputable def chi2Char2 (α : F) (h2 : (2 : F) = 0) : H2Char2 α h2 →* ℂ where
  toFun A := if isTnsChar2 α A.1 then 1 else -1
  map_one' := by
    change (if isTnsChar2 α 1 then (1 : ℂ) else -1) = 1
    rw [if_pos ⟨by simp, by simp⟩]
  map_mul' := by
    intro A B
    have hmul_tt : isTnsChar2 α A.1 → isTnsChar2 α B.1 → isTnsChar2 α (A.1 * B.1) := by
      rintro ⟨hA01, hA11⟩ ⟨hB01, hB11⟩
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA11, hB01, hB11] <;> grind
    have hmul_tj : isTnsChar2 α A.1 → isJTnsChar2 α B.1 → isJTnsChar2 α (A.1 * B.1) := by
      rintro ⟨hA01, hA11⟩ ⟨hB00, hB01⟩
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA11, hB00, hB01] <;> grind
    have hmul_jt : isJTnsChar2 α A.1 → isTnsChar2 α B.1 → isJTnsChar2 α (A.1 * B.1) := by
      rintro ⟨hA00, hA01⟩ ⟨hB01, hB11⟩
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hB01, hB11] <;> grind
    have hmul_jj : isJTnsChar2 α A.1 → isJTnsChar2 α B.1 → isTnsChar2 α (A.1 * B.1) := by
      rintro ⟨hA00, hA01⟩ ⟨hB00, hB01⟩
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hB00, hB01] <;> grind
    rcases A.2 with hA | hA <;> rcases B.2 with hB | hB
    · have hAB := hmul_tt hA hB
      simp [hA, hB, hAB]
    · have hAB := hmul_tj hA hB
      have hnB : ¬ isTnsChar2 α B.1 := fun h => not_both_Tns_JTns α h2 B.1 ⟨h, hB⟩
      have hnAB : ¬ isTnsChar2 α (A.1 * B.1) := fun h => not_both_Tns_JTns α h2 _ ⟨h, hAB⟩
      simp [hA, hnB, hnAB]
    · have hAB := hmul_jt hA hB
      have hnA : ¬ isTnsChar2 α A.1 := fun h => not_both_Tns_JTns α h2 A.1 ⟨h, hA⟩
      have hnAB : ¬ isTnsChar2 α (A.1 * B.1) := fun h => not_both_Tns_JTns α h2 _ ⟨h, hAB⟩
      simp [hnA, hB, hnAB]
    · have hAB := hmul_jj hA hB
      have hnA : ¬ isTnsChar2 α A.1 := fun h => not_both_Tns_JTns α h2 A.1 ⟨h, hA⟩
      have hnB : ¬ isTnsChar2 α B.1 := fun h => not_both_Tns_JTns α h2 B.1 ⟨h, hB⟩
      simp [hnA, hnB, hAB]

private lemma card_TnsChar2 (α : F) (h2 : (2 : F) = 0) (hα : ∀ x : F, x ^ 2 + x ≠ α) :
    (Finset.univ.filter (fun A : SL2 F => isTnsChar2 α A)).card = Fintype.card F + 1 := by
  let S := Finset.univ.filter (fun A : SL2 F => isTnsChar2 α A)
  have hnz : ∀ u : F, u ^ 2 + u + α ≠ 0 := by
    intro u hu; apply hα u; grind
  let getB : F → F := fun u => (exists_sq_eq_char2 h2 (u ^ 2 + u + α)⁻¹).choose
  have hgetB : ∀ u : F, getB u ^ 2 = (u ^ 2 + u + α)⁻¹ := fun u =>
    (exists_sq_eq_char2 h2 (u ^ 2 + u + α)⁻¹).choose_spec
  let f : {A : SL2 F // A ∈ S} → Option F := fun ⟨A, _⟩ =>
    if sl2Mat A 1 0 = 0 then none else some (sl2Mat A 0 0 / sl2Mat A 1 0)
  let g : Option F → {A : SL2 F // A ∈ S} := fun o =>
    match o with
    | none => ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp⟩⟩⟩
    | some u =>
      let b : F := getB u
      let a : F := u * b
      have hdet : a * (a + b) - (α * b) * b = 1 := by
        have h1 : a * (a + b) - (α * b) * b = b ^ 2 * (u ^ 2 + u + α) := by
          dsimp [a]; grind
        rw [h1, hgetB u, inv_mul_cancel₀ (hnz u)]
      ⟨mkSL2 a (α * b) b (a + b) hdet,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp⟩⟩⟩
  have hfg : Function.LeftInverse g f := by
    rintro ⟨A, hA⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rcases hA with ⟨h01, h11⟩
    dsimp only [f]
    by_cases hb0 : sl2Mat A 1 0 = 0
    · rw [if_pos hb0]
      dsimp only [g]
      apply Subtype.ext
      have hdet := sl2_det A
      rw [h01, h11, hb0] at hdet
      have ha1 : sl2Mat A 0 0 = 1 := by
        have hsq : sl2Mat A 0 0 ^ 2 = 1 := by linear_combination hdet
        exact sq_injective_char2 h2 (by simpa using hsq)
      apply sl2_ext_entries <;> simp [ha1, h01, h11, hb0]
    · rw [if_neg hb0]
      dsimp only [g]
      apply Subtype.ext
      set u : F := sl2Mat A 0 0 / sl2Mat A 1 0
      have hb_eq : getB u = sl2Mat A 1 0 := by
        apply sq_injective_char2 h2
        change getB u ^ 2 = sl2Mat A 1 0 ^ 2
        rw [hgetB u]
        have hdet := sl2_det A
        rw [h01, h11] at hdet
        have ha : sl2Mat A 0 0 = u * sl2Mat A 1 0 := (div_mul_cancel₀ _ hb0).symm
        have hmul : sl2Mat A 1 0 ^ 2 * (u ^ 2 + u + α) = 1 := by
          rw [ha] at hdet; grind
        exact (eq_inv_of_mul_eq_one_right (by rw [mul_comm]; exact hmul)).symm
      have ha_eq : u * getB u = sl2Mat A 0 0 := by
        rw [hb_eq]; exact div_mul_cancel₀ _ hb0
      apply sl2_ext_entries
      · simp [ha_eq]
      · simp [hb_eq, h01]
      · simp [hb_eq]
      · change u * getB u + getB u = sl2Mat A 1 1
        rw [ha_eq, hb_eq, h11]
  have hgf : Function.RightInverse g f := by
    rintro (_ | u)
    · simp [f, g]
    · dsimp only [f, g]
      have hbne : getB u ≠ 0 := by
        intro hb0
        have hb2 := hgetB u
        rw [hb0, zero_pow two_ne_zero] at hb2
        exact inv_ne_zero (hnz u) hb2.symm
      simp [hbne]
  have hcard : S.card = Fintype.card (Option F) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨f, g, hfg, hgf⟩
  rw [hcard, Fintype.card_option]

private lemma card_JTnsChar2 (α : F) (h2 : (2 : F) = 0) (hα : ∀ x : F, x ^ 2 + x ≠ α) :
    (Finset.univ.filter (fun A : SL2 F => isJTnsChar2 α A)).card = Fintype.card F + 1 := by
  let J : SL2 F := mkSL2 1 1 0 1 (by ring)
  have hJ2 : J * J = 1 := by
    apply sl2_ext_entries <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two, add_self_char2 h2]
  have hbij : (Finset.univ.filter (fun A : SL2 F => isJTnsChar2 α A)).card =
      (Finset.univ.filter (fun A : SL2 F => isTnsChar2 α A)).card := by
    apply Finset.card_bij (fun A _ => J * A)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      rcases hA with ⟨h00, h01⟩
      refine ⟨?_, ?_⟩ <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two, h00, h01] <;> grind
    · intro A _ B _ hEq
      have := congrArg (fun M => J * M) hEq
      simpa [← mul_assoc, hJ2] using this
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rcases hB with ⟨h01, h11⟩
      refine ⟨J * B, ?_, by rw [← mul_assoc, hJ2, one_mul]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp [J, Matrix.mul_apply, Fin.sum_univ_two, h01, h11],
        by simp [J, Matrix.mul_apply, Fin.sum_univ_two, h01, h11]⟩
  rw [hbij, card_TnsChar2 α h2 hα]

private lemma card_H2Char2 (α : F) (h2 : (2 : F) = 0) (hα : ∀ x : F, x ^ 2 + x ≠ α) :
    Fintype.card (H2Char2 α h2) = 2 * (Fintype.card F + 1) := by
  rw [Fintype.card_subtype]
  have hunion : Finset.univ.filter (fun A : SL2 F => A ∈ H2Char2 α h2) =
      Finset.univ.filter (fun A : SL2 F => isTnsChar2 α A) ∪
      Finset.univ.filter (fun A : SL2 F => isJTnsChar2 α A) := by
    ext A; simp [H2Char2]
  have hdisj : Disjoint
      (Finset.univ.filter (fun A : SL2 F => isTnsChar2 α A))
      (Finset.univ.filter (fun A : SL2 F => isJTnsChar2 α A)) := by
    rw [Finset.disjoint_left]
    intro A h1 h2'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
    exact not_both_Tns_JTns α h2 A ⟨h1, h2'⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_TnsChar2 α h2 hα, card_JTnsChar2 α h2 hα]
  omega

/-- Every non-identity trace-0 matrix in `SL(2, F)` (`char F = 2`) is conjugate to `[[1, 1], [0, 1]]`. -/
private lemma sl2_conj_unipotent_char2 (h2 : (2 : F) = 0) (A : SL2 F)
    (hne : A ≠ 1) (htr : trSL2 A = 0) :
    ∃ P : SL2 F, P * A * P⁻¹ = mkSL2 1 1 0 1 (by ring) := by
  let J : SL2 F := mkSL2 1 1 0 1 (by ring)
  have hdiag : sl2Mat A 1 1 = sl2Mat A 0 0 := by
    rw [trSL2_eq] at htr; grind
  have hdet := sl2_det A
  rw [hdiag] at hdet
  by_cases hb : sl2Mat A 0 1 ≠ 0
  · obtain ⟨s, hs⟩ := exists_sq_eq_char2 h2 (sl2Mat A 0 1)⁻¹
    let Q : SL2 F := mkSL2 (s * sl2Mat A 0 1) 0 (s * (sl2Mat A 0 0 + 1)) s (by
      have : s * sl2Mat A 0 1 * s - 0 * (s * (sl2Mat A 0 0 + 1)) = s ^ 2 * sl2Mat A 0 1 := by ring
      rw [this, hs, inv_mul_cancel₀ hb])
    have hAQ : A * Q = Q * J := by
      apply sl2_ext_entries <;>
        simp [Q, J, Matrix.mul_apply, Fin.sum_univ_two, hdiag] <;> grind
    refine ⟨Q⁻¹, ?_⟩
    rw [inv_inv, mul_assoc, hAQ, ← mul_assoc, inv_mul_cancel, one_mul]
  · push Not at hb
    rw [hb, zero_mul, sub_zero] at hdet
    have ha : sl2Mat A 0 0 = 1 := sq_injective_char2 h2 (by simpa [sq] using hdet)
    have hc : sl2Mat A 1 0 ≠ 0 := by
      intro hc0
      apply hne
      apply sl2_ext_entries <;> simp [ha, hdiag, hb, hc0]
    obtain ⟨s, hs⟩ := exists_sq_eq_char2 h2 (sl2Mat A 1 0)⁻¹
    let Q : SL2 F := mkSL2 0 s (s * sl2Mat A 1 0) 0 (by
      have : 0 * 0 - s * (s * sl2Mat A 1 0) = -(s ^ 2 * sl2Mat A 1 0) := by ring
      rw [this, hs, inv_mul_cancel₀ hc, neg_eq_self_char2 h2])
    have hAQ : A * Q = Q * J := by
      apply sl2_ext_entries <;>
        (simp [Q, J, Matrix.mul_apply, Fin.sum_univ_two, ha, hdiag, hb]; try grind)
    refine ⟨Q⁻¹, ?_⟩
    rw [inv_inv, mul_assoc, hAQ, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Every non-split matrix in `SL(2, F)` (`char F = 2`) with trace `t ≠ 0` is conjugate to
`M_ns(x₀, t) = [[x₀, α t], [t, x₀ + t]]`. -/
private lemma sl2_conj_nonsplit_char2 (α : F) (h2 : (2 : F) = 0) (t : F) (ht : t ≠ 0)
    (hns : ∀ x : F, x ^ 2 + t * x + 1 ≠ 0) (A : SL2 F) (htr : trSL2 A = t)
    (x₀ : F) (hx₀ : x₀ ^ 2 + t * x₀ + α * t ^ 2 = 1) :
    ∃ P : SL2 F, P * A * P⁻¹ = mkSL2 x₀ (α * t) t (x₀ + t) (by grind) := by
  let R : SL2 F := mkSL2 x₀ (α * t) t (x₀ + t) (by grind)
  have h11 : sl2Mat A 1 1 = sl2Mat A 0 0 + t := by
    rw [trSL2_eq] at htr; grind
  have hdet := sl2_det A
  rw [h11] at hdet
  have hs : sl2Mat A 1 0 ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero, sub_zero] at hdet
    apply hns (sl2Mat A 0 0)
    grind
  obtain ⟨μ, hμ⟩ := exists_sq_eq_char2 h2 (t / sl2Mat A 1 0)
  let Q : SL2 F := mkSL2 μ (μ * t⁻¹ * (sl2Mat A 0 0 + x₀)) 0 (μ * t⁻¹ * sl2Mat A 1 0) (by
    have : μ * (μ * t⁻¹ * sl2Mat A 1 0) - μ * t⁻¹ * (sl2Mat A 0 0 + x₀) * 0 =
        μ ^ 2 * t⁻¹ * sl2Mat A 1 0 := by ring
    rw [this, hμ]
    field_simp [ht, hs])
  have hAQ : A * Q = Q * R := by
    apply sl2_ext_entries <;>
      simp [Q, R, Matrix.mul_apply, Fin.sum_univ_two, h11]
    · field_simp [ht]; grind
    · field_simp [ht]; grind
    · field_simp [ht]
    · field_simp [ht]; grind
  refine ⟨Q⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, hAQ, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma sl2_model_char2_tr0 (α : F) (h2 : (2 : F) = 0)
    (hα : ∀ x : F, x ^ 2 + x ≠ α)
    (f : SL2 F → ℂ) (hf : ∀ g x : SL2 F, f (g * x * g⁻¹) = f x) :
    let q := Fintype.card F
    let H₁ := H1Char2 F
    let H₂ := H2Char2 α h2
    ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = 0), f (g ^ 2) =
      ((q : ℂ) * ((q : ℂ) + 1) / 2) *
        ∑ h ∈ Finset.univ.filter (fun h : H₁ => trSL2 h.1 = 0), (1 : H₁ →* ℂ) h * f h +
      ((q : ℂ) * ((q : ℂ) - 1) / 2) *
        ∑ h ∈ Finset.univ.filter (fun h : H₂ => trSL2 h.1 = 0), chi2Char2 α h2 h * f h := by
  intro q H₁ H₂
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have htr_sq : ∀ g : SL2 F, trSL2 (g ^ 2) = trSL2 g ^ 2 := by
    intro g; rw [trSL2_sq, h2, sub_zero]
  have hsq_one : ∀ g : SL2 F, trSL2 (g ^ 2) = 0 ↔ trSL2 g = 0 := by
    intro g; rw [htr_sq, sq_eq_zero_iff]
  have hg2_eq_one : ∀ g : SL2 F, trSL2 g = 0 → g ^ 2 = 1 := by
    intro g hg
    apply sl2_ext
    rw [sl2Mat_sq, sl2_cayley_hamilton, hg, zero_smul, zero_sub, sl2Mat_one]
    ext i j; simp [neg_eq_self_char2 h2]
  have hlhs0 : ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = 0), f (g ^ 2) =
      ((Finset.univ.filter (fun g : SL2 F => trSL2 g = 0)).card : ℂ) * f 1 := by
    have hfilt : Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = 0) =
        Finset.univ.filter (fun g : SL2 F => trSL2 g = 0) := by
      ext g; simp [hsq_one]
    rw [hfilt]
    calc ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 g = 0), f (g ^ 2)
        = ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 g = 0), f 1 := by
          refine Finset.sum_congr rfl fun g hg => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          rw [hg2_eq_one g hg]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_tr0 : (Finset.univ.filter (fun g : SL2 F => trSL2 g = 0)).card = q * q := by
    rw [card_sl2_trace_eq 0]
    have hroots : Finset.univ.filter (fun x : F => x ^ 2 - 0 * x + 1 = 0) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, zero_mul,
        sub_zero]
      constructor
      · intro hx
        have : x ^ 2 = 1 := by linear_combination hx - h2
        exact sq_injective_char2 h2 (by simpa using this)
      · rintro rfl; linear_combination h2
    rw [hroots, Finset.card_singleton, one_mul]
    change q * (q - 1) + q = q * q
    have hq1 : 1 ≤ q := by omega
    zify [hq1]; ring
  rw [hlhs0, hcard_tr0]
  let J : SL2 F := mkSL2 1 1 0 1 (by ring)
  have hH₁_tr0 : ∑ h ∈ Finset.univ.filter (fun h : H₁ => trSL2 h.1 = 0),
      (1 : H₁ →* ℂ) h * f h = f 1 + ((q - 1 : ℕ) : ℂ) * f J := by
    let T1 := Finset.univ.filter (fun h : H₁ => trSL2 h.1 = 0)
    have hsplit : T1 = {1} ∪ (T1.filter (fun h : H₁ => h ≠ 1)) := by
      ext h
      simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · intro hh
        by_cases h1 : h = 1
        · exact Or.inl h1
        · exact Or.inr ⟨hh, h1⟩
      · rintro (rfl | ⟨hh, _⟩)
        · change trSL2 (1 : SL2 F) = 0
          rw [trSL2_eq]; simpa using add_self_char2 h2 1
        · exact hh
    have hdisj : Disjoint ({1} : Finset H₁) (T1.filter (fun h : H₁ => h ≠ 1)) := by simp
    change ∑ h ∈ T1, (1 : H₁ →* ℂ) h * f h = _
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
    have hχ₁ : ∀ h : H₁, (1 : H₁ →* ℂ) h = 1 := fun _ => rfl
    simp_rw [hχ₁, one_mul]
    rw [OneMemClass.coe_one]
    apply congrArg (f 1 + ·)
    have hval : ∀ h ∈ T1.filter (fun h : H₁ => h ≠ 1), f h = f J := by
      intro h hh
      simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      have hne1 : h.1 ≠ 1 := fun h0 => hh.2 (Subtype.ext h0)
      obtain ⟨P, hP⟩ := sl2_conj_unipotent_char2 h2 h.1 hne1 hh.1
      rw [← hf P h.1, hP]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    apply congrArg (· * f J)
    have hcnt : (T1.filter (fun h : H₁ => h ≠ 1)).card = q - 1 := by
      have hbij : (T1.filter (fun h : H₁ => h ≠ 1)).card =
          (Finset.univ.filter (fun a : F => a ≠ 0)).card := by
        apply Finset.card_bij (fun h _ => sl2Mat h.1 0 1)
        · intro h hh
          simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          rcases h.2 with ⟨h01, h10⟩ | ⟨h00, h11⟩
          · exfalso
            have htr := trSL2_eq h.1
            rw [hh.1] at htr
            have hdiag : sl2Mat h.1 1 1 = sl2Mat h.1 0 0 := by
              linear_combination -htr - sl2Mat h.1 0 0 * h2
            have hdet := sl2_det h.1
            rw [h01, h10, hdiag, mul_zero, sub_zero] at hdet
            have ha1 : sl2Mat h.1 0 0 = 1 := sq_injective_char2 h2 (by simpa [sq] using hdet)
            apply hh.2
            apply Subtype.ext
            apply sl2_ext_entries <;> simp [ha1, hdiag, h01, h10]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro h01
            have hdet := sl2_det h.1
            rw [h00, h01] at hdet; simp at hdet
        · intro h₁ hh₁ h₂ hh₂ hEq
          simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
          have hanti : ∀ h : H₁, trSL2 h.1 = 0 → h ≠ 1 →
              sl2Mat h.1 0 0 = 0 ∧ sl2Mat h.1 1 1 = 0 := by
            intro h htr hne
            rcases h.2 with ⟨h01, h10⟩ | ⟨h00, h11⟩
            · exfalso
              have htr' := trSL2_eq h.1; rw [htr] at htr'
              have hdiag : sl2Mat h.1 1 1 = sl2Mat h.1 0 0 := by
                linear_combination -htr' - sl2Mat h.1 0 0 * h2
              have hdet := sl2_det h.1
              rw [h01, h10, hdiag, mul_zero, sub_zero] at hdet
              have ha1 : sl2Mat h.1 0 0 = 1 := sq_injective_char2 h2 (by simpa [sq] using hdet)
              exact hne (Subtype.ext (sl2_ext_entries (by simp [ha1]) (by simp [h01])
                (by simp [h10]) (by simp [hdiag, ha1])))
            · exact ⟨h00, h11⟩
          obtain ⟨h₁00, h₁11⟩ := hanti h₁ hh₁.1 hh₁.2
          obtain ⟨h₂00, h₂11⟩ := hanti h₂ hh₂.1 hh₂.2
          have hd₁ := sl2_det h₁.1; rw [h₁00, h₁11, zero_mul, zero_sub, neg_eq_self_char2 h2] at hd₁
          have hd₂ := sl2_det h₂.1; rw [h₂00, h₂11, zero_mul, zero_sub, neg_eq_self_char2 h2] at hd₂
          have hne0 : sl2Mat h₁.1 0 1 ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hd₁; exact zero_ne_one hd₁
          have h10 : sl2Mat h₁.1 1 0 = sl2Mat h₂.1 1 0 := by
            apply mul_left_cancel₀ hne0
            rw [hd₁, hEq, hd₂]
          exact Subtype.ext (sl2_ext_entries (by rw [h₁00, h₂00]) hEq h10 (by rw [h₁11, h₂11]))
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          let M : SL2 F := mkSL2 0 a a⁻¹ 0 (by
            have : -(a * a⁻¹) = 1 := by rw [mul_inv_cancel₀ ha, neg_eq_self_char2 h2]
            linear_combination this)
          refine ⟨⟨M, Or.inr ⟨rfl, rfl⟩⟩, ?_, rfl⟩
          simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [M, trSL2_eq], ?_⟩
          intro h1
          have := congrArg (fun x : H₁ => sl2Mat x.1 0 0) h1
          simp [M] at this
      rw [hbij]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
        (p := fun a : F => a ≠ 0)
      have h0 : (Finset.univ.filter (fun a : F => ¬ a ≠ 0)).card = 1 := by
        have : Finset.univ.filter (fun a : F => ¬ a ≠ 0) = {0} := by ext a; simp
        rw [this, Finset.card_singleton]
      rw [h0, Finset.card_univ] at h
      omega
    rw [hcnt]
  have hH₂_tr0 : ∑ h ∈ Finset.univ.filter (fun h : H₂ => trSL2 h.1 = 0),
      chi2Char2 α h2 h * f h = f 1 - ((q + 1 : ℕ) : ℂ) * f J := by
    let T2 := Finset.univ.filter (fun h : H₂ => trSL2 h.1 = 0)
    have hsplit : T2 = {1} ∪ (T2.filter (fun h : H₂ => h ≠ 1)) := by
      ext h
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · intro hh
        by_cases h1 : h = 1
        · exact Or.inl h1
        · exact Or.inr ⟨hh, h1⟩
      · rintro (rfl | ⟨hh, _⟩)
        · change trSL2 (1 : SL2 F) = 0
          rw [trSL2_eq]; simpa using add_self_char2 h2 1
        · exact hh
    have hdisj : Disjoint ({1} : Finset H₂) (T2.filter (fun h : H₂ => h ≠ 1)) := by simp
    change ∑ h ∈ T2, chi2Char2 α h2 h * f h = _
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, map_one, one_mul,
      OneMemClass.coe_one]
    have hmem_JTns : ∀ h : H₂, (trSL2 h.1 = 0 ∧ h ≠ 1) ↔ isJTnsChar2 α h.1 := by
      intro h
      constructor
      · rintro ⟨htr, hne⟩
        rcases h.2 with hT | hJT
        · exfalso
          rcases hT with ⟨h01, h11⟩
          have htr' := trSL2_eq h.1; rw [htr, h11] at htr'
          have h10 : sl2Mat h.1 1 0 = 0 := by grind
          have h01' : sl2Mat h.1 0 1 = 0 := by rw [h01, h10, mul_zero]
          have h11' : sl2Mat h.1 1 1 = sl2Mat h.1 0 0 := by rw [h11, h10, add_zero]
          have hdet := sl2_det h.1
          rw [h01', h10, h11', mul_zero, sub_zero] at hdet
          have h00 : sl2Mat h.1 0 0 = 1 := sq_injective_char2 h2 (by simpa [sq] using hdet)
          exact hne (Subtype.ext (sl2_ext_entries (by simp [h00]) (by simp [h01'])
            (by simp [h10]) (by simp [h11', h00])))
        · exact hJT
      · intro hJT
        refine ⟨?_, ?_⟩
        · rw [trSL2_eq, hJT.1]; exact add_self_char2 h2 _
        · intro h1
          have h1T : isTnsChar2 α h.1 := by rw [h1]; exact ⟨by simp, by simp⟩
          exact not_both_Tns_JTns α h2 h.1 ⟨h1T, hJT⟩
    have hval : ∀ h ∈ T2.filter (fun h : H₂ => h ≠ 1), chi2Char2 α h2 h * f h = -f J := by
      intro h hh
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      have hJT := (hmem_JTns h).mp hh
      have hnT : ¬ isTnsChar2 α h.1 := fun hT => not_both_Tns_JTns α h2 h.1 ⟨hT, hJT⟩
      have hχ : chi2Char2 α h2 h = -1 := if_neg hnT
      have hne1 : h.1 ≠ 1 := fun h0 => hh.2 (Subtype.ext h0)
      obtain ⟨P, hP⟩ := sl2_conj_unipotent_char2 h2 h.1 hne1 hh.1
      rw [hχ, ← hf P h.1, hP]
      ring
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (T2.filter (fun h : H₂ => h ≠ 1)).card = q + 1 := by
      have hbij : (T2.filter (fun h : H₂ => h ≠ 1)).card =
          (Finset.univ.filter (fun A : SL2 F => isJTnsChar2 α A)).card := by
        apply Finset.card_bij (fun h _ => h.1)
        · intro h hh
          simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hmem_JTns h).mp hh
        · intro a _ b _ hEq; exact Subtype.ext hEq
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
          refine ⟨⟨A, Or.inr hA⟩, ?_, rfl⟩
          simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hmem_JTns ⟨A, Or.inr hA⟩).mpr hA
      rw [hbij, card_JTnsChar2 α h2 hα]
    rw [hcnt]
    ring
  rw [hH₁_tr0, hH₂_tr0]
  have hq1 : 1 ≤ q := by omega
  rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_add, Nat.cast_one]
  ring

private lemma sl2_model_char2_split (α : F) (h2 : (2 : F) = 0)
    (hα : ∀ x : F, x ^ 2 + x ≠ α)
    (f : SL2 F → ℂ) (hf : ∀ g x : SL2 F, f (g * x * g⁻¹) = f x)
    (t : F) (ht : t ≠ 0) (a : F) (ha_eq : a ^ 2 + t * a + 1 = 0) :
    let q := Fintype.card F
    let H₁ := H1Char2 F
    let H₂ := H2Char2 α h2
    ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t), f (g ^ 2) =
      ((q : ℂ) * ((q : ℂ) + 1) / 2) *
        ∑ h ∈ Finset.univ.filter (fun h : H₁ => trSL2 h.1 = t), (1 : H₁ →* ℂ) h * f h +
      ((q : ℂ) * ((q : ℂ) - 1) / 2) *
        ∑ h ∈ Finset.univ.filter (fun h : H₂ => trSL2 h.1 = t), chi2Char2 α h2 h * f h := by
  intro q H₁ H₂
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have htr_sq : ∀ g : SL2 F, trSL2 (g ^ 2) = trSL2 g ^ 2 := by
    intro g; rw [trSL2_sq, h2, sub_zero]
  obtain ⟨t₀, ht₀⟩ := exists_sq_eq_char2 h2 t
  have hfilt_sq : Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t) =
      Finset.univ.filter (fun g : SL2 F => trSL2 g = t₀) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htr_sq, ← ht₀]
    exact ⟨fun h => sq_injective_char2 h2 h, fun h => by rw [h]⟩
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0] at ha_eq; simp at ha_eq
  have htr_a : a + a⁻¹ = t := by
    field_simp [ha_ne]; grind
  have ha2_ne : a ^ 2 ≠ 1 := by
    intro h1
    have ha1 : a = 1 := sq_injective_char2 h2 (by simpa using h1)
    rw [ha1, inv_one, add_self_char2 h2] at htr_a
    exact ht htr_a.symm
  have hconj_t : ∀ A : SL2 F, trSL2 A = t → f A = f (diagSL a ha_ne) := by
    intro A htrA
    obtain ⟨P, hP⟩ := sl2_conj_diag_of_split A a ha_ne ha2_ne (by rw [htrA, htr_a])
    rw [← hf P A, hP]
  have hlhs_t : ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t), f (g ^ 2) =
      ((Finset.univ.filter (fun g : SL2 F => trSL2 g = t₀)).card : ℂ) * f (diagSL a ha_ne) := by
    calc ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t), f (g ^ 2)
        = ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t), f (diagSL a ha_ne) := by
          refine Finset.sum_congr rfl fun g hg => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          exact hconj_t (g ^ 2) hg
      _ = _ := by rw [hfilt_sq, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨a₀, ha₀⟩ := exists_sq_eq_char2 h2 a
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at ha₀; exact ha_ne ha₀.symm
  have ha₀_root : a₀ ^ 2 - t₀ * a₀ + 1 = 0 := by
    apply sq_injective_char2 h2
    dsimp only
    rw [zero_pow two_ne_zero]
    have hsq : (a₀ ^ 2 - t₀ * a₀ + 1) ^ 2 = a ^ 2 + t * a + 1 := by
      rw [sub_eq_add_char2 h2, add_sq_char2 h2, add_sq_char2 h2, mul_pow, ← pow_mul,
        show 2 * 2 = 2 * 2 from rfl, pow_mul, ha₀, ht₀, one_pow]
    rw [hsq, ha_eq]
  have ha₀_ne_inv : a₀ ≠ a₀⁻¹ := by
    intro h
    have h1 : a₀ ^ 2 = 1 := by calc a₀ ^ 2 = a₀ * a₀ := sq a₀
      _ = a₀ * a₀⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ ha₀_ne
    rw [ha₀] at h1
    apply ha2_ne; rw [h1, one_pow]
  have hroots_t₀ : Finset.univ.filter (fun x : F => x ^ 2 - t₀ * x + 1 = 0) = {a₀, a₀⁻¹} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have ht₀_eq : t₀ = a₀ + a₀⁻¹ := by
      field_simp [ha₀_ne]
      linear_combination -ha₀_root
    rw [ht₀_eq]
    have hfact : x ^ 2 - (a₀ + a₀⁻¹) * x + 1 = (x - a₀) * (x - a₀⁻¹) := by
      field_simp [ha₀_ne]; ring
    rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hcard_t₀ : (Finset.univ.filter (fun g : SL2 F => trSL2 g = t₀)).card = q * (q + 1) := by
    rw [card_sl2_trace_eq t₀, hroots_t₀, Finset.card_pair ha₀_ne_inv]
    change q * (q - 1) + 2 * q = q * (q + 1)
    have hq1 : 1 ≤ q := by omega
    zify [hq1]; ring
  have hH₁_t : ∑ h ∈ Finset.univ.filter (fun h : H₁ => trSL2 h.1 = t),
      (1 : H₁ →* ℂ) h * f h = 2 * f (diagSL a ha_ne) := by
    have hχ₁ : ∀ h : H₁, (1 : H₁ →* ℂ) h = 1 := fun _ => rfl
    simp_rw [hχ₁, one_mul]
    have hval : ∀ h ∈ Finset.univ.filter (fun h : H₁ => trSL2 h.1 = t),
        f h = f (diagSL a ha_ne) := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      exact hconj_t h.1 hh
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hpair : Finset.univ.filter (fun h : H₁ => trSL2 h.1 = t) =
        {⟨diagSL a ha_ne, Or.inl ⟨rfl, rfl⟩⟩,
         ⟨diagSL a⁻¹ (inv_ne_zero ha_ne), Or.inl ⟨rfl, rfl⟩⟩} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro htr
        rcases h.2 with ⟨h01, h10⟩ | ⟨h00, h11⟩
        · have hdet := sl2_det h.1; rw [h01, h10, mul_zero, sub_zero] at hdet
          have h00_ne : sl2Mat h.1 0 0 ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
          have h11_eq : sl2Mat h.1 1 1 = (sl2Mat h.1 0 0)⁻¹ := by
            field_simp [h00_ne]; linear_combination hdet
          have htr' := trSL2_eq h.1; rw [htr, h11_eq, ← htr_a] at htr'
          have hfact : (sl2Mat h.1 0 0 - a) * (sl2Mat h.1 0 0 - a⁻¹) = 0 := by
            field_simp [ha_ne, h00_ne] at htr' ⊢; grind
          rcases mul_eq_zero.mp hfact with h1 | h1
          · left
            have h00 : sl2Mat h.1 0 0 = a := sub_eq_zero.mp h1
            exact Subtype.ext (sl2_ext_entries (by simp [diagSL, h00]) (by simp [diagSL, h01])
              (by simp [diagSL, h10]) (by simp [diagSL, h11_eq, h00]))
          · right
            have h00 : sl2Mat h.1 0 0 = a⁻¹ := sub_eq_zero.mp h1
            exact Subtype.ext (sl2_ext_entries (by simp [diagSL, h00]) (by simp [diagSL, h01])
              (by simp [diagSL, h10]) (by simp [diagSL, h11_eq, h00]))
        · exfalso
          rw [trSL2_eq, h00, h11, add_zero] at htr
          exact ht htr.symm
      · rintro (rfl | rfl)
        · simp [diagSL, trSL2_eq, htr_a]
        · simp [diagSL, trSL2_eq, add_comm, htr_a]
    have hne_pair : (⟨diagSL a ha_ne, Or.inl ⟨rfl, rfl⟩⟩ : H₁) ≠
        ⟨diagSL a⁻¹ (inv_ne_zero ha_ne), Or.inl ⟨rfl, rfl⟩⟩ := by
      intro hEq
      have := congrArg (fun x : H₁ => sl2Mat x.1 0 0) hEq
      simp [diagSL] at this
      apply ha2_ne
      calc a ^ 2 = a * a := sq a
        _ = a * a⁻¹ := by rw [← this]
        _ = 1 := mul_inv_cancel₀ ha_ne
    rw [hpair, Finset.card_pair hne_pair]
    norm_num
  have hH₂_t : ∑ h ∈ Finset.univ.filter (fun h : H₂ => trSL2 h.1 = t),
      chi2Char2 α h2 h * f h = 0 := by
    have hempty : Finset.univ.filter (fun h : H₂ => trSL2 h.1 = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro h _ htr
      rcases h.2 with ⟨h01, h11⟩ | ⟨h00, h01⟩
      · have h10 : sl2Mat h.1 1 0 = t := by
          have htr' := trSL2_eq h.1; rw [htr, h11] at htr'; grind
        have hdet := sl2_det h.1
        rw [h01, h11, h10] at hdet
        apply hα ((sl2Mat h.1 0 0 + a) / t)
        have h1 : (sl2Mat h.1 0 0 / t) ^ 2 + sl2Mat h.1 0 0 / t + α = 1 / t ^ 2 := by
          field_simp [ht]; grind
        have h2' : (a / t) ^ 2 + a / t = 1 / t ^ 2 := by
          field_simp [ht]; grind
        have h3 : (sl2Mat h.1 0 0 + a) / t = sl2Mat h.1 0 0 / t + a / t := add_div _ _ _
        rw [h3, add_sq_char2 h2]
        grind
      · rw [trSL2_eq, h00, add_self_char2 h2] at htr
        exact ht htr.symm
    rw [hempty, Finset.sum_empty]
  rw [hlhs_t, hcard_t₀, hH₁_t, hH₂_t]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma sl2_model_char2_nonsplit (α : F) (h2 : (2 : F) = 0)
    (hα_sum : ∀ β : F, (∀ x : F, x ^ 2 + x ≠ β) → ∃ x : F, x ^ 2 + x = α + β)
    (f : SL2 F → ℂ) (hf : ∀ g x : SL2 F, f (g * x * g⁻¹) = f x)
    (t : F) (ht : t ≠ 0) (hsplit : ∀ a : F, a ^ 2 + t * a + 1 ≠ 0) :
    let q := Fintype.card F
    let H₁ := H1Char2 F
    let H₂ := H2Char2 α h2
    ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t), f (g ^ 2) =
      ((q : ℂ) * ((q : ℂ) + 1) / 2) *
        ∑ h ∈ Finset.univ.filter (fun h : H₁ => trSL2 h.1 = t), (1 : H₁ →* ℂ) h * f h +
      ((q : ℂ) * ((q : ℂ) - 1) / 2) *
        ∑ h ∈ Finset.univ.filter (fun h : H₂ => trSL2 h.1 = t), chi2Char2 α h2 h * f h := by
  intro q H₁ H₂
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have htr_sq : ∀ g : SL2 F, trSL2 (g ^ 2) = trSL2 g ^ 2 := by
    intro g; rw [trSL2_sq, h2, sub_zero]
  obtain ⟨t₀, ht₀⟩ := exists_sq_eq_char2 h2 t
  have hfilt_sq : Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t) =
      Finset.univ.filter (fun g : SL2 F => trSL2 g = t₀) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htr_sq, ← ht₀]
    exact ⟨fun h => sq_injective_char2 h2 h, fun h => by rw [h]⟩
  have hbeta : ∀ u : F, u ^ 2 + u ≠ 1 / t ^ 2 := by
    intro u hu
    apply hsplit (u * t)
    have : (u * t) ^ 2 + t * (u * t) + 1 = t ^ 2 * (u ^ 2 + u) + 1 := by ring
    rw [this, hu, mul_one_div_cancel (pow_ne_zero 2 ht)]
    exact add_self_char2 h2 1
  obtain ⟨u₀, hu₀⟩ := hα_sum (1 / t ^ 2) hbeta
  let x₀ : F := u₀ * t
  have hx₀ : x₀ ^ 2 + t * x₀ + α * t ^ 2 = 1 := by
    dsimp [x₀]
    have : (u₀ * t) ^ 2 + t * (u₀ * t) + α * t ^ 2 = t ^ 2 * (u₀ ^ 2 + u₀ + α) := by ring
    rw [this, hu₀]
    have : α + 1 / t ^ 2 + α = 1 / t ^ 2 := by grind
    rw [this, mul_one_div_cancel (pow_ne_zero 2 ht)]
  let R₀ : SL2 F := mkSL2 x₀ (α * t) t (x₀ + t) (by grind)
  have hconj_t : ∀ A : SL2 F, trSL2 A = t → f A = f R₀ := by
    intro A htrA
    obtain ⟨P, hP⟩ := sl2_conj_nonsplit_char2 α h2 t ht hsplit A htrA x₀ hx₀
    rw [← hf P A, hP]
  have hlhs_t : ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t), f (g ^ 2) =
      ((Finset.univ.filter (fun g : SL2 F => trSL2 g = t₀)).card : ℂ) * f R₀ := by
    calc ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t), f (g ^ 2)
        = ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t), f R₀ := by
          refine Finset.sum_congr rfl fun g hg => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          exact hconj_t (g ^ 2) hg
      _ = _ := by rw [hfilt_sq, Finset.sum_const, nsmul_eq_mul]
  have hroots_t₀ : Finset.univ.filter (fun x : F => x ^ 2 - t₀ * x + 1 = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    apply hsplit (x ^ 2)
    have hsq : (x ^ 2 - t₀ * x + 1) ^ 2 = (x ^ 2) ^ 2 + t * x ^ 2 + 1 := by
      rw [sub_eq_add_char2 h2, add_sq_char2 h2, add_sq_char2 h2, mul_pow, ht₀, one_pow]
    rw [← hsq, hx, zero_pow two_ne_zero]
  have hcard_t₀ : (Finset.univ.filter (fun g : SL2 F => trSL2 g = t₀)).card = q * (q - 1) := by
    rw [card_sl2_trace_eq t₀, hroots_t₀, Finset.card_empty, zero_mul, add_zero]
  have hH₁_t : ∑ h ∈ Finset.univ.filter (fun h : H₁ => trSL2 h.1 = t),
      (1 : H₁ →* ℂ) h * f h = 0 := by
    have hempty : Finset.univ.filter (fun h : H₁ => trSL2 h.1 = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro h _ htr
      rcases h.2 with ⟨h01, h10⟩ | ⟨h00, h11⟩
      · have hdet := sl2_det h.1; rw [h01, h10, mul_zero, sub_zero] at hdet
        have htr' := trSL2_eq h.1; rw [htr] at htr'
        apply hsplit (sl2Mat h.1 0 0); grind
      · rw [trSL2_eq, h00, h11, add_zero] at htr
        exact ht htr.symm
    rw [hempty, Finset.sum_empty]
  let R₁ : SL2 F := mkSL2 (x₀ + t) (α * t) t x₀ (by grind)
  have hR₀_mem : isTnsChar2 α R₀ := ⟨rfl, rfl⟩
  have hR₁_mem : isTnsChar2 α R₁ := ⟨rfl, by simp [R₁]; grind⟩
  have hH₂_t : ∑ h ∈ Finset.univ.filter (fun h : H₂ => trSL2 h.1 = t),
      chi2Char2 α h2 h * f h = 2 * f R₀ := by
    have hpair : Finset.univ.filter (fun h : H₂ => trSL2 h.1 = t) =
        {⟨R₀, Or.inl hR₀_mem⟩, ⟨R₁, Or.inl hR₁_mem⟩} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro htr
        rcases h.2 with ⟨h01, h11⟩ | ⟨h00, h01⟩
        · have h10 : sl2Mat h.1 1 0 = t := by
            have htr' := trSL2_eq h.1; rw [htr, h11] at htr'; grind
          have hdet := sl2_det h.1; rw [h01, h11, h10] at hdet
          have hfact : (sl2Mat h.1 0 0 + x₀) * (sl2Mat h.1 0 0 + x₀ + t) = 0 := by grind
          rcases mul_eq_zero.mp hfact with h1 | h1
          · left
            have h00 : sl2Mat h.1 0 0 = x₀ := by grind
            exact Subtype.ext (sl2_ext_entries (by simp [R₀, h00])
              (by simp [R₀, h01, h10]) (by simp [R₀, h10]) (by simp [R₀, h11, h00, h10]))
          · right
            have h00 : sl2Mat h.1 0 0 = x₀ + t := by grind
            exact Subtype.ext (sl2_ext_entries (by simp [R₁, h00])
              (by simp [R₁, h01, h10]) (by simp [R₁, h10])
              (by simp [R₁, h11, h00, h10]; grind))
        · exfalso
          rw [trSL2_eq, h00, add_self_char2 h2] at htr
          exact ht htr.symm
      · rintro (rfl | rfl)
        · simp [R₀, trSL2_eq]; grind
        · simp [R₁, trSL2_eq]; grind
    have hne_pair : (⟨R₀, Or.inl hR₀_mem⟩ : H₂) ≠ ⟨R₁, Or.inl hR₁_mem⟩ := by
      intro hEq
      have := congrArg (fun x : H₂ => sl2Mat x.1 0 0) hEq
      simp [R₀, R₁] at this
      exact ht this
    rw [hpair, Finset.sum_pair hne_pair]
    have hχ₀ : chi2Char2 α h2 ⟨R₀, Or.inl hR₀_mem⟩ = 1 := if_pos hR₀_mem
    have hχ₁ : chi2Char2 α h2 ⟨R₁, Or.inl hR₁_mem⟩ = 1 := if_pos hR₁_mem
    have hf₁ : f R₁ = f R₀ := hconj_t R₁ (by simp [R₁, trSL2_eq]; grind)
    rw [hχ₀, hχ₁, one_mul, one_mul, hf₁]
    ring
  rw [hlhs_t, hcard_t₀, hH₁_t, hH₂_t]
  have hq1 : 1 ≤ q := by omega
  rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
  ring

/-- The Frobenius-Schur class-function model holds for `SL(2, F)` when `char F = 2`. -/
private lemma sl2_model_char2 (h2 : (2 : F) = 0) :
    ∃ (H₁ H₂ : Subgroup (SL2 F)) (χ₁ : H₁ →* ℂ) (χ₂ : H₂ →* ℂ),
      ∀ f : SL2 F → ℂ, (∀ g x : SL2 F, f (g * x * g⁻¹) = f x) →
        ∑ g : SL2 F, f (g ^ 2) =
          (H₁.index : ℂ) * ∑ h : H₁, χ₁ h * f h +
          (H₂.index : ℂ) * ∑ h : H₂, χ₂ h * f h := by
  obtain ⟨α, hα, hα_sum, _⟩ := exists_artin_schreier_nonimage h2
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let H₁ := H1Char2 F
  let H₂ := H2Char2 α h2
  let χ₁ : H₁ →* ℂ := 1
  let χ₂ : H₂ →* ℂ := chi2Char2 α h2
  refine ⟨H₁, H₂, χ₁, χ₂, ?_⟩
  intro f hf
  have hSL : Fintype.card (SL2 F) = q * (q - 1) * (q + 1) := card_sl2
  have hH₁_card : Fintype.card H₁ = 2 * (q - 1) := card_H1Char2 h2
  have hH₂_card : Fintype.card H₂ = 2 * (q + 1) := card_H2Char2 α h2 hα
  have hidx₁ : 2 * H₁.index = q * (q + 1) := by
    have h := H₁.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hSL, hH₁_card] at h
    have hq1_pos : 0 < q - 1 := by omega
    nlinarith
  have hidx₂ : 2 * H₂.index = q * (q - 1) := by
    have h := H₂.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hSL, hH₂_card] at h
    have hq1_pos : 0 < q + 1 := by omega
    nlinarith
  have hidx₁_c : (H₁.index : ℂ) = (q : ℂ) * ((q : ℂ) + 1) / 2 := by
    have : (2 : ℂ) * (H₁.index : ℂ) = (q : ℂ) * ((q : ℂ) + 1) := by exact_mod_cast hidx₁
    linear_combination this / 2
  have hidx₂_c : (H₂.index : ℂ) = (q : ℂ) * ((q : ℂ) - 1) / 2 := by
    have hq1 : 1 ≤ q := by omega
    have : (2 : ℂ) * (H₂.index : ℂ) = (q : ℂ) * ((q : ℂ) - 1) := by
      have h' : ((2 * H₂.index : ℕ) : ℂ) = ((q * (q - 1) : ℕ) : ℂ) := congrArg Nat.cast hidx₂
      push_cast [hq1] at h'
      exact h'
    linear_combination this / 2
  have hlhs_part : ∑ g : SL2 F, f (g ^ 2) =
      ∑ t : F, ∑ g ∈ Finset.univ.filter (fun g : SL2 F => trSL2 (g ^ 2) = t), f (g ^ 2) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext g; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  have hH₁_part : ∑ h : H₁, χ₁ h * f h =
      ∑ t : F, ∑ h ∈ Finset.univ.filter (fun h : H₁ => trSL2 h.1 = t), χ₁ h * f h := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext h; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro h ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  have hH₂_part : ∑ h : H₂, χ₂ h * f h =
      ∑ t : F, ∑ h ∈ Finset.univ.filter (fun h : H₂ => trSL2 h.1 = t), χ₂ h * f h := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext h; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro h ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hlhs_part, hH₁_part, hH₂_part, hidx₁_c, hidx₂_c,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · subst ht
    exact sl2_model_char2_tr0 α h2 hα f hf
  · by_cases hsplit : ∃ a : F, a ^ 2 + t * a + 1 = 0
    · obtain ⟨a, ha_eq⟩ := hsplit
      exact sl2_model_char2_split α h2 hα f hf t ht a ha_eq
    · push Not at hsplit
      exact sl2_model_char2_nonsplit α h2 hα_sum f hf t ht hsplit

/-- Transporting the char-2 model from `SL(2, F)` to `PSL(2, F) = SL(2, F) ⧸ center`. -/
private lemma psl2_ne_neg_one_char2 (h2 : (2 : F) = 0)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (SL2 F ⧸ Subgroup.center (SL2 F)) V) :
    fsIndicator ρ ≠ -1 := by
  have hcenter : Subgroup.center (SL2 F) = ⊥ := by
    ext A
    rw [mem_center_sl2_iff, Subgroup.mem_bot]
    have hneg : (negOne : SL2 F) = 1 := by
      apply sl2_ext_entries <;> simp [neg_eq_self_char2 h2]
    rw [hneg, or_self]
  let e : (SL2 F ⧸ Subgroup.center (SL2 F)) ≃* SL2 F :=
    (QuotientGroup.quotientMulEquivOfEq hcenter).trans QuotientGroup.quotientBot
  obtain ⟨H₁, H₂, χ₁, χ₂, hmodel⟩ := sl2_model_char2 (F := F) h2
  let K₁ : Subgroup (SL2 F ⧸ Subgroup.center (SL2 F)) := H₁.comap e.toMonoidHom
  let K₂ : Subgroup (SL2 F ⧸ Subgroup.center (SL2 F)) := H₂.comap e.toMonoidHom
  let e₁ : K₁ ≃* H₁ :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simp [K₁, y.2]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1) }
  let e₂ : K₂ ≃* H₂ :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simp [K₂, y.2]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1) }
  apply fsIndicator_ne_neg_one_of_model K₁ K₂ (χ₁.comp e₁.toMonoidHom) (χ₂.comp e₂.toMonoidHom)
  intro f hf
  have hidx₁ : K₁.index = H₁.index := by
    have h1 := K₁.index_mul_card
    have h2' := H₁.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 h2'
    have hG : Fintype.card (SL2 F ⧸ Subgroup.center (SL2 F)) = Fintype.card (SL2 F) :=
      Fintype.card_congr e.toEquiv
    have hK : Fintype.card K₁ = Fintype.card H₁ := Fintype.card_congr e₁.toEquiv
    rw [hG, hK] at h1
    have hpos : 0 < Fintype.card H₁ := Fintype.card_pos
    nlinarith
  have hidx₂ : K₂.index = H₂.index := by
    have h1 := K₂.index_mul_card
    have h2' := H₂.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 h2'
    have hG : Fintype.card (SL2 F ⧸ Subgroup.center (SL2 F)) = Fintype.card (SL2 F) :=
      Fintype.card_congr e.toEquiv
    have hK : Fintype.card K₂ = Fintype.card H₂ := Fintype.card_congr e₂.toEquiv
    rw [hG, hK] at h1
    have hpos : 0 < Fintype.card H₂ := Fintype.card_pos
    nlinarith
  rw [hidx₁, hidx₂]
  have hL : ∑ g : SL2 F ⧸ Subgroup.center (SL2 F), f (g ^ 2) =
      ∑ g : SL2 F, (f ∘ e.symm) (g ^ 2) := by
    refine Fintype.sum_equiv e.toEquiv _ _ fun g => ?_
    simp [Function.comp_apply, map_pow]
  have hR₁ : ∑ h : K₁, (χ₁.comp e₁.toMonoidHom) h * f h =
      ∑ h : H₁, χ₁ h * (f ∘ e.symm) h := by
    refine Fintype.sum_equiv e₁.toEquiv _ _ fun h => ?_
    simp [e₁, Function.comp_apply]
  have hR₂ : ∑ h : K₂, (χ₂.comp e₂.toMonoidHom) h * f h =
      ∑ h : H₂, χ₂ h * (f ∘ e.symm) h := by
    refine Fintype.sum_equiv e₂.toEquiv _ _ fun h => ?_
    simp [e₂, Function.comp_apply]
  rw [hL, hR₁, hR₂]
  apply hmodel (f ∘ e.symm)
  intro g x
  simp only [Function.comp_apply, map_mul, map_inv]
  exact hf (e.symm g) (e.symm x)

end Char2Case

section OddCharGeneral

variable {F : Type} [Field F] [Fintype F]
open scoped Classical

abbrev PSL (F : Type) [Field F] := SL2 F ⧸ Subgroup.center (SL2 F)

omit [Fintype F] in
@[simp] private lemma negOne_mul_negOne : (negOne : SL2 F) * negOne = 1 := by
  apply sl2_ext_entries <;> simp [negOne, Matrix.mul_apply, Fin.sum_univ_two]

omit [Fintype F] in
private lemma negOne_ne_one (h2 : (2 : F) ≠ 0) : (negOne : SL2 F) ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : SL2 F => sl2Mat M 0 0) h
  simp [negOne] at h00
  apply h2
  linear_combination -h00

omit [Fintype F] in
private lemma negOne_mul_ne_self (h2 : (2 : F) ≠ 0) (A : SL2 F) : (negOne : SL2 F) * A ≠ A := by
  intro h
  have : (negOne : SL2 F) = 1 := by
    calc (negOne : SL2 F) = negOne * A * A⁻¹ := by rw [mul_inv_cancel_right]
      _ = A * A⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel A
  exact negOne_ne_one h2 this

omit [Fintype F] in
private lemma ringChar_ne_two (h2 : (2 : F) ≠ 0) : ringChar F ≠ 2 := by
  intro hc
  apply h2
  have h0 : ((ringChar F : ℕ) : F) = 0 := CharP.cast_eq_zero F (ringChar F)
  rw [hc] at h0
  simpa using h0

private lemma odd_card_of_two_ne_zero (h2 : (2 : F) ≠ 0) : Odd (Fintype.card F) := by
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card F (ringChar F)
  rw [hcard]
  exact (hprime.odd_of_ne_two (ringChar_ne_two h2)).pow

private lemma isSquare_mul_iff (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  have hrc : ringChar F ≠ 2 := ringChar_ne_two h2
  have hodd := odd_card_of_two_ne_zero (F := F) h2
  obtain ⟨k, hk⟩ := hodd
  have h2e : 2 * (Fintype.card F / 2) = Fintype.card F - 1 := by omega
  have hpm : ∀ x : F, x ≠ 0 → x ^ (Fintype.card F / 2) = 1 ∨ x ^ (Fintype.card F / 2) = -1 := by
    intro x hx
    have hsq : (x ^ (Fintype.card F / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2e]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    have hfact : (x ^ (Fintype.card F / 2) - 1) * (x ^ (Fintype.card F / 2) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfact with h | h
    · left; linear_combination h
    · right; linear_combination h
  have h1ne : (-1 : F) ≠ 1 := by
    intro h; apply h2; linear_combination -h
  rw [FiniteField.isSquare_iff hrc (mul_ne_zero ha hb),
    FiniteField.isSquare_iff hrc ha, FiniteField.isSquare_iff hrc hb, mul_pow]
  rcases hpm a ha with ha1 | ha1 <;> rcases hpm b hb with hb1 | hb1 <;>
    simp [ha1, hb1, h1ne]

/-- Quadratic character (Legendre symbol) on a finite field, valued in `{±1} ⊂ ℂ`. -/
private noncomputable def legendre (a : F) : ℂ :=
  if IsSquare a then 1 else -1

private lemma legendre_one : legendre (1 : F) = 1 := by
  simp [legendre]

private lemma legendre_sq (a : F) : legendre (a ^ 2) = 1 := by
  simp [legendre, sq]

private lemma legendre_mul (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    legendre (a * b) = legendre a * legendre b := by
  simp only [legendre, isSquare_mul_iff h2 ha hb]
  by_cases hsa : IsSquare a <;> by_cases hsb : IsSquare b <;> simp [hsa, hsb]

private lemma legendre_inv (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    legendre a⁻¹ = legendre a := by
  have h := legendre_mul h2 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, legendre_one] at h
  have hsq : legendre a * legendre a = 1 := by
    simp only [legendre]; split_ifs <;> ring
  grind

private lemma exists_not_isSquare (h2 : (2 : F) ≠ 0) : ∃ u : F, u ≠ 0 ∧ ¬ IsSquare u := by
  have hnotinj : ¬ Function.Injective (fun x : Fˣ => x ^ 2) := by
    intro hinj
    have h1 : ((-1 : Fˣ) ^ 2) = (1 : Fˣ) ^ 2 := by simp
    have h2' := hinj h1
    have h3 : (-1 : F) = 1 := congrArg Units.val h2'
    apply h2; linear_combination -h3
  have hnotsurj : ¬ Function.Surjective (fun x : Fˣ => x ^ 2) := fun hsurj =>
    hnotinj ((Finite.injective_iff_surjective).mpr hsurj)
  rw [Function.Surjective] at hnotsurj
  push Not at hnotsurj
  obtain ⟨u, hu⟩ := hnotsurj
  refine ⟨u.val, u.ne_zero, ?_⟩
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact u.ne_zero hr
  apply hu (Units.mk0 r hr0)
  ext
  simpa [sq] using hr.symm

private lemma sum_legendre_units (h2 : (2 : F) ≠ 0) :
    ∑ a ∈ Finset.univ.filter (fun a : F => a ≠ 0), legendre a = 0 := by
  obtain ⟨u, hu0, huns⟩ := exists_not_isSquare (F := F) h2
  have hlu : legendre u = -1 := if_neg huns
  let U := Finset.univ.filter (fun a : F => a ≠ 0)
  have hreindex : ∑ a ∈ U, legendre (u * a) = ∑ b ∈ U, legendre b := by
    refine Finset.sum_bij (fun a _ => u * a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact mul_ne_zero hu0 ha
    · intro a _ b _ hEq; exact mul_left_cancel₀ hu0 hEq
    · intro b hb
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨u⁻¹ * b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero hu0) hb⟩,
        mul_inv_cancel_left₀ hu0 b⟩
    · intro a _; rfl
  have hmul : ∑ a ∈ U, legendre (u * a) = -∑ a ∈ U, legendre a := by
    calc ∑ a ∈ U, legendre (u * a)
        = ∑ a ∈ U, (-1 : ℂ) * legendre a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rw [legendre_mul h2 hu0 ha, hlu]
      _ = -∑ a ∈ U, legendre a := by rw [← Finset.mul_sum]; ring
  have hS : ∑ a ∈ U, legendre a = -∑ a ∈ U, legendre a := hreindex.symm.trans hmul
  linear_combination hS / 2

private lemma exists_add_sq_eq (h2 : (2 : F) ≠ 0) (c : F) :
    ∃ x y : F, x ^ 2 + y ^ 2 = c := by
  let S₁ : Finset F := Finset.univ.image (fun x : F => x ^ 2)
  let S₂ : Finset F := S₁.image (fun s : F => c - s)
  have hS₁_card : 2 * S₁.card = Fintype.card F + 1 := by
    have hpart : Fintype.card F =
        ∑ s ∈ S₁, (Finset.univ.filter (fun x : F => x ^ 2 = s)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext x; simp [S₁]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x ha hb
        simp only [Finset.mem_filter] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    have h0mem : (0 : F) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
    rw [← Finset.add_sum_erase _ _ h0mem] at hpart
    have hfib0 : (Finset.univ.filter (fun x : F => x ^ 2 = 0)).card = 1 := by
      have : Finset.univ.filter (fun x : F => x ^ 2 = 0) = {0} := by
        ext x; simp
      rw [this, Finset.card_singleton]
    have hfib_nz : ∀ s ∈ S₁.erase 0, (Finset.univ.filter (fun x : F => x ^ 2 = s)).card = 2 := by
      intro s hs
      have hsne : s ≠ 0 := (Finset.mem_erase.mp hs).1
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).2
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hr; exact hsne hr.symm
      have hne : r ≠ -r := by
        intro h; apply h2
        have : 2 * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_right hr0
      have hpair : Finset.univ.filter (fun x : F => x ^ 2 = s) = {r, -r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hr]
        constructor
        · intro hx
          have : (x - r) * (x + r) = 0 := by linear_combination hx
          rcases mul_eq_zero.mp this with h | h
          · left; linear_combination h
          · right; linear_combination h
        · rintro (rfl | rfl) <;> ring
      rw [hpair, Finset.card_pair hne]
    rw [hfib0, Finset.sum_congr rfl hfib_nz, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem h0mem] at hpart
    have hS₁_pos : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨0, h0mem⟩
    omega
  have hS₂_card : S₂.card = S₁.card := by
    apply Finset.card_image_of_injective
    intro a b hab; linear_combination -hab
  have hnonempty : (S₁ ∩ S₂).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card F := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hS₂_card] at hle
    omega
  obtain ⟨s, hs⟩ := hnonempty
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_inter.mp hs
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hs₁
  obtain ⟨s', hs'₁, hs'⟩ := Finset.mem_image.mp hs₂
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hs'₁
  refine ⟨x, y, ?_⟩
  linear_combination hx + hy - hs'

private lemma card_center_odd (h2 : (2 : F) ≠ 0) :
    Fintype.card (Subgroup.center (SL2 F)) = 2 := by
  rw [Fintype.card_subtype]
  have hpair : Finset.univ.filter (fun A : SL2 F => A ∈ Subgroup.center (SL2 F)) = {1, negOne} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mem_center_sl2_iff]
  rw [hpair, Finset.card_pair (negOne_ne_one h2).symm]

private lemma card_psl_odd (h2 : (2 : F) ≠ 0) :
    2 * Fintype.card (PSL F) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL2 F))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_sl2, card_center_odd h2] at h
  linarith

omit [Fintype F] in
private lemma mkPSL_eq_iff (A B : SL2 F) :
    (QuotientGroup.mk A : PSL F) = QuotientGroup.mk B ↔ A = B ∨ A = negOne * B := by
  rw [QuotientGroup.eq, mem_center_sl2_iff]
  constructor
  · rintro (h | h)
    · left; exact (inv_mul_eq_one.mp h)
    · right
      have hB : B = A * negOne := eq_mul_of_inv_mul_eq h
      calc A = A * (negOne * negOne) := by rw [negOne_mul_negOne, mul_one]
        _ = (A * negOne) * negOne := by rw [mul_assoc]
        _ = B * negOne := by rw [← hB]
        _ = negOne * B := (negOne_mul_comm B).symm
  · rintro (rfl | rfl)
    · left; exact inv_mul_cancel A
    · right
      have hinv : (negOne : SL2 F)⁻¹ = negOne := inv_eq_of_mul_eq_one_right negOne_mul_negOne
      rw [mul_inv_rev, hinv, mul_assoc, negOne_mul_comm B, ← mul_assoc, inv_mul_cancel, one_mul]

omit [Fintype F] in
private lemma mkPSL_negOne_mul (A : SL2 F) :
    (QuotientGroup.mk ((negOne : SL2 F) * A) : PSL F) = QuotientGroup.mk A :=
  (mkPSL_eq_iff _ _).mpr (Or.inr rfl)

private lemma quotient_lift_sum_psl (h2 : (2 : F) ≠ 0) (φ : PSL F → ℂ) :
    2 * ∑ x : PSL F, φ x = ∑ A : SL2 F, φ (QuotientGroup.mk A) := by
  have hpart : ∑ A : SL2 F, φ (QuotientGroup.mk A) =
      ∑ x : PSL F, ∑ A ∈ Finset.univ.filter (fun A : SL2 F => (QuotientGroup.mk A : PSL F) = x),
        φ (QuotientGroup.mk A) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext A; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨A₀, rfl⟩ := QuotientGroup.mk_surjective x
  have hfib : Finset.univ.filter (fun A : SL2 F => (QuotientGroup.mk A : PSL F) = QuotientGroup.mk A₀) =
      {A₀, negOne * A₀} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mkPSL_eq_iff]
  rw [hfib, Finset.sum_pair (negOne_mul_ne_self h2 A₀).symm, mkPSL_negOne_mul]
  ring

private lemma sum_map_psl_odd (h2 : (2 : F) ≠ 0)
    (M : Subgroup (SL2 F)) (hZ : Subgroup.center (SL2 F) ≤ M)
    (φ : M.map (QuotientGroup.mk' (Subgroup.center (SL2 F))) → ℂ) :
    2 * ∑ h : M.map (QuotientGroup.mk' (Subgroup.center (SL2 F))), φ h =
      ∑ m : M, φ ⟨QuotientGroup.mk m.1, Subgroup.mem_map_of_mem _ m.2⟩ := by
  let H := M.map (QuotientGroup.mk' (Subgroup.center (SL2 F)))
  let π : M → H := fun m => ⟨QuotientGroup.mk m.1, Subgroup.mem_map_of_mem _ m.2⟩
  have hnegM : (negOne : SL2 F) ∈ M := hZ ((mem_center_sl2_iff negOne).mpr (Or.inr rfl))
  have hpart : ∑ m : M, φ (π m) =
      ∑ h : H, ∑ m ∈ Finset.univ.filter (fun m : M => π m = h), φ (π m) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext m; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro m ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := h.2
  have hfib : Finset.univ.filter (fun m : M => π m = h) =
      {⟨m₀, hm₀⟩, ⟨negOne * m₀, M.mul_mem hnegM hm₀⟩} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff, π, ← hm₀_eq, QuotientGroup.mk'_apply, mkPSL_eq_iff]
  have hne : (⟨m₀, hm₀⟩ : M) ≠ ⟨negOne * m₀, M.mul_mem hnegM hm₀⟩ := fun heq =>
    (negOne_mul_ne_self h2 m₀).symm (congrArg Subtype.val heq)
  rw [hfib, Finset.sum_pair hne]
  have h1 : π ⟨m₀, hm₀⟩ = h := Subtype.ext hm₀_eq
  have h2' : π ⟨negOne * m₀, M.mul_mem hnegM hm₀⟩ = h := by
    apply Subtype.ext; change (QuotientGroup.mk (negOne * m₀) : PSL F) = h.1
    rw [mkPSL_negOne_mul]; exact hm₀_eq
  rw [h1, h2']
  ring

private lemma index_map_psl_odd (h2 : (2 : F) ≠ 0)
    (M : Subgroup (SL2 F)) (hZ : Subgroup.center (SL2 F) ≤ M) :
    (M.map (QuotientGroup.mk' (Subgroup.center (SL2 F)))).index = M.index := by
  let H := M.map (QuotientGroup.mk' (Subgroup.center (SL2 F)))
  have hcardH : 2 * Fintype.card H = Fintype.card M := by
    have h := sum_map_psl_odd h2 M hZ (fun _ => (1 : ℂ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hcardG : 2 * Fintype.card (PSL F) = Fintype.card (SL2 F) := by
    rw [card_psl_odd h2, card_sl2]
  have hM := M.index_mul_card
  have hH := H.index_mul_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hM hH
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  nlinarith

private lemma card_sq_eq_one_odd (h2 : (2 : F) ≠ 0) :
    2 * (Finset.univ.filter (fun g : PSL F => g ^ 2 = 1)).card =
      2 + (Finset.univ.filter (fun B : SL2 F => trSL2 B = 0)).card := by
  have hlift := quotient_lift_sum_psl h2 (fun g : PSL F => if g ^ 2 = 1 then (1 : ℂ) else 0)
  simp only [Finset.sum_boole] at hlift
  have hnat : 2 * (Finset.univ.filter (fun g : PSL F => g ^ 2 = 1)).card =
      (Finset.univ.filter (fun B : SL2 F => (QuotientGroup.mk B : PSL F) ^ 2 = 1)).card := by
    exact_mod_cast hlift
  rw [hnat]
  have hsq1 : ∀ B : SL2 F, B ^ 2 = 1 ↔ B = 1 ∨ B = negOne := by
    intro B
    constructor
    · intro hB
      have hch := sl2_cayley_hamilton B
      rw [← sl2Mat_sq, hB, sl2Mat_one] at hch
      have h2B : (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) = trSL2 B • sl2Mat B := by
        ext i j
        have hij := congrFun (congrFun hch i) j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij ⊢
        linear_combination hij
      have htr_ne : trSL2 B ≠ 0 := by
        intro h0
        have h00 := congrFun (congrFun h2B 0) 0
        simp [h0] at h00
        exact h2 h00
      have hB_sc : sl2Mat B = (2 / trSL2 B) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        ext i j
        have hij := congrFun (congrFun h2B i) j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij ⊢
        field_simp [htr_ne]
        grind
      have hdet := sl2_det B
      have h00 : sl2Mat B 0 0 = 2 / trSL2 B := by simpa using congrFun (congrFun hB_sc 0) 0
      have h01 : sl2Mat B 0 1 = 0 := by simpa using congrFun (congrFun hB_sc 0) 1
      have h10 : sl2Mat B 1 0 = 0 := by simpa using congrFun (congrFun hB_sc 1) 0
      have h11 : sl2Mat B 1 1 = 2 / trSL2 B := by simpa using congrFun (congrFun hB_sc 1) 1
      rw [h00, h01, h10, h11] at hdet
      have hfact : (2 / trSL2 B - 1) * (2 / trSL2 B + 1) = 0 := by linear_combination hdet
      rcases mul_eq_zero.mp hfact with h | h
      · left
        have hval : 2 / trSL2 B = 1 := sub_eq_zero.mp h
        apply sl2_ext_entries <;> simp [h00, h01, h10, h11, hval]
      · right
        have hval : 2 / trSL2 B = -1 := by linear_combination h
        apply sl2_ext_entries <;> simp [negOne, h00, h01, h10, h11, hval]
    · rintro (rfl | rfl)
      · simp
      · simp [sq]
  have hsq_neg : ∀ B : SL2 F, B ^ 2 = negOne ↔ trSL2 B = 0 := by
    intro B
    constructor
    · intro hB
      have hch := sl2_cayley_hamilton B
      rw [← sl2Mat_sq, hB] at hch
      have hzero : trSL2 B • sl2Mat B = 0 := by
        ext i j
        have hij := congrFun (congrFun hch i) j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          Matrix.zero_apply] at hij ⊢
        fin_cases i <;> fin_cases j <;> simp [negOne] at hij <;> grind
      by_contra htr
      have hB0 : sl2Mat B = 0 := by
        ext i j
        have hij := congrFun (congrFun hzero i) j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
        exact (mul_eq_zero.mp hij).resolve_left htr
      have hdet := sl2_det B
      simp [hB0] at hdet
    · intro htr
      apply sl2_ext
      rw [sl2Mat_sq, sl2_cayley_hamilton, htr, zero_smul, zero_sub]
      ext i j; fin_cases i <;> fin_cases j <;> simp [negOne]
  have hunion : Finset.univ.filter (fun B : SL2 F => (QuotientGroup.mk B : PSL F) ^ 2 = 1) =
      {1, negOne} ∪ Finset.univ.filter (fun B : SL2 F => trSL2 B = 0) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    have hq : (QuotientGroup.mk B : PSL F) ^ 2 = 1 ↔ B ^ 2 = 1 ∨ B ^ 2 = negOne := by
      change (QuotientGroup.mk (B ^ 2) : PSL F) = QuotientGroup.mk 1 ↔ _
      rw [mkPSL_eq_iff, mul_one]
    rw [hq, hsq1, hsq_neg, or_assoc]
  have hdisj : Disjoint ({1, negOne} : Finset (SL2 F))
      (Finset.univ.filter (fun B : SL2 F => trSL2 B = 0)) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB2
    rcases hB1 with rfl | rfl
    · rw [trSL2_eq] at hB2; simp at hB2; apply h2; linear_combination hB2
    · rw [trSL2_eq] at hB2; simp [negOne] at hB2; apply h2; linear_combination -hB2
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_pair (negOne_ne_one h2).symm]

private lemma card_sl2_sq_eq (h2 : (2 : F) ≠ 0) (A : SL2 F) (hAn1 : A ≠ negOne) :
    (Finset.univ.filter (fun B : SL2 F => B ^ 2 = A)).card =
      if trSL2 A ≠ -2 ∧ IsSquare (trSL2 A + 2) then 2 else 0 := by
  by_cases hcond : trSL2 A ≠ -2 ∧ IsSquare (trSL2 A + 2)
  · rw [if_pos hcond]
    obtain ⟨htne, ⟨r, hr⟩⟩ := hcond
    have hr2 : r ^ 2 = trSL2 A + 2 := by rw [sq, ← hr]
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hr2
      apply htne; linear_combination -hr2
    have hdetB : (r⁻¹ * (sl2Mat A 0 0 + 1)) * (r⁻¹ * (sl2Mat A 1 1 + 1)) -
        (r⁻¹ * sl2Mat A 0 1) * (r⁻¹ * sl2Mat A 1 0) = 1 := by
      have hdetA := sl2_det A
      have htrA := trSL2_eq A
      field_simp [hr0]
      grind
    let B₀ : SL2 F := mkSL2 (r⁻¹ * (sl2Mat A 0 0 + 1)) (r⁻¹ * sl2Mat A 0 1)
      (r⁻¹ * sl2Mat A 1 0) (r⁻¹ * (sl2Mat A 1 1 + 1)) hdetB
    have hB₀_mat : sl2Mat B₀ = r⁻¹ • (sl2Mat A + 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₀]
    have hB₀_sq : B₀ ^ 2 = A := by
      apply sl2_ext
      rw [sl2Mat_sq, hB₀_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, sl2_cayley_hamilton A]
      have hsum : (trSL2 A • sl2Mat A - 1) + sl2Mat A + (sl2Mat A + 1) = (r ^ 2) • sl2Mat A := by
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -sl2Mat A i j * hr2
      rw [hsum, smul_smul]
      have hcoef : r⁻¹ * r⁻¹ * r ^ 2 = 1 := by field_simp [hr0]
      rw [hcoef, one_smul]
    have hpair : Finset.univ.filter (fun B : SL2 F => B ^ 2 = A) = {B₀, negOne * B₀} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hB
        have htrB2 : trSL2 B ^ 2 = r ^ 2 := by
          have := trSL2_sq B
          rw [hB] at this
          grind
        have hfact : (trSL2 B - r) * (trSL2 B + r) = 0 := by linear_combination htrB2
        have hch := sl2_cayley_hamilton B
        rw [← sl2Mat_sq, hB] at hch
        rcases mul_eq_zero.mp hfact with h | h
        · left
          have htrB : trSL2 B = r := sub_eq_zero.mp h
          apply sl2_ext
          rw [hB₀_mat]
          ext i j
          have hij := congrFun (congrFun hch i) j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
            smul_eq_mul] at hij ⊢
          rw [htrB] at hij
          field_simp [hr0]
          grind
        · right
          have htrB : trSL2 B = -r := by linear_combination h
          apply sl2_ext
          ext i j
          rw [sl2Mat_negOne_mul, hB₀_mat]
          have hij := congrFun (congrFun hch i) j
          simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.one_apply, smul_eq_mul] at hij ⊢
          rw [htrB] at hij
          field_simp [hr0]
          grind
      · rintro (rfl | rfl)
        · exact hB₀_sq
        · calc (negOne * B₀) ^ 2 = negOne * B₀ * (negOne * B₀) := sq _
            _ = (negOne * negOne) * (B₀ * B₀) := by
              rw [mul_assoc negOne B₀, ← mul_assoc B₀ negOne B₀, ← negOne_mul_comm B₀,
                mul_assoc negOne B₀ B₀, ← mul_assoc]
            _ = B₀ ^ 2 := by rw [negOne_mul_negOne, one_mul, sq]
            _ = A := hB₀_sq
    rw [hpair, Finset.card_pair (negOne_mul_ne_self h2 B₀).symm]
  · rw [if_neg hcond]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ hB
    apply hcond
    have htrB2 : trSL2 B ^ 2 = trSL2 A + 2 := by
      have := trSL2_sq B; rw [hB] at this; linear_combination -this
    refine ⟨?_, ⟨trSL2 B, by linear_combination -htrB2⟩⟩
    intro ht2
    have htrB0 : trSL2 B = 0 := by
      have : trSL2 B ^ 2 = 0 := by linear_combination htrB2 + ht2
      exact sq_eq_zero_iff.mp this
    apply hAn1
    rw [← hB]
    apply sl2_ext
    rw [sl2Mat_sq, sl2_cayley_hamilton, htrB0, zero_smul, zero_sub]
    ext i j; fin_cases i <;> fin_cases j <;> simp [negOne]

private lemma card_sq_eq_of_ne_one_odd (h2 : (2 : F) ≠ 0) (A : SL2 F)
    (hA1 : A ≠ 1) (hAn1 : A ≠ negOne) :
    (Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card =
      (if trSL2 A ≠ -2 ∧ IsSquare (trSL2 A + 2) then 1 else 0) +
      (if trSL2 A ≠ 2 ∧ IsSquare (2 - trSL2 A) then 1 else 0) := by
  have hlift := quotient_lift_sum_psl h2
    (fun g : PSL F => if g ^ 2 = QuotientGroup.mk A then (1 : ℂ) else 0)
  simp only [Finset.sum_boole] at hlift
  have hnat : 2 * (Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card =
      (Finset.univ.filter (fun B : SL2 F =>
        (QuotientGroup.mk B : PSL F) ^ 2 = QuotientGroup.mk A)).card := by
    exact_mod_cast hlift
  have hunion : Finset.univ.filter (fun B : SL2 F =>
        (QuotientGroup.mk B : PSL F) ^ 2 = QuotientGroup.mk A) =
      Finset.univ.filter (fun B : SL2 F => B ^ 2 = A) ∪
      Finset.univ.filter (fun B : SL2 F => B ^ 2 = negOne * A) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change (QuotientGroup.mk (B ^ 2) : PSL F) = QuotientGroup.mk A ↔ _
    exact mkPSL_eq_iff (B ^ 2) A
  have hdisj : Disjoint
      (Finset.univ.filter (fun B : SL2 F => B ^ 2 = A))
      (Finset.univ.filter (fun B : SL2 F => B ^ 2 = negOne * A)) := by
    rw [Finset.disjoint_left]
    intro B h1 h2'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
    exact (negOne_mul_ne_self h2 A).symm (h1.symm.trans h2')
  have hnegA_ne : negOne * A ≠ negOne := by
    intro h
    apply hA1
    calc A = negOne * (negOne * A) := by rw [← mul_assoc, negOne_mul_negOne, one_mul]
      _ = negOne * negOne := by rw [h]
      _ = 1 := negOne_mul_negOne
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_sl2_sq_eq h2 A hAn1, card_sl2_sq_eq h2 (negOne * A) hnegA_ne] at hnat
  have htr_neg : trSL2 (negOne * A) = -trSL2 A := trSL2_negOne_mul A
  have hiff : (trSL2 (negOne * A) ≠ -2 ∧ IsSquare (trSL2 (negOne * A) + 2)) ↔
      (trSL2 A ≠ 2 ∧ IsSquare (2 - trSL2 A)) := by
    rw [htr_neg, show -trSL2 A + 2 = 2 - trSL2 A by ring]
    constructor <;> rintro ⟨h1, h2'⟩ <;> refine ⟨fun hc => h1 ?_, h2'⟩ <;> linear_combination -hc
  simp only [hiff] at hnat
  split_ifs at hnat ⊢ <;> omega

/-- Unified odd-characteristic reduction: to prove `fsIndicator ρ ≠ -1` for every finite-dimensional
complex representation of `PSL(2, F)`, it suffices to exhibit a subgroup `M ≤ SL(2, F)` containing
`±1` and a 1D character `ψ : M →* ℂ` with `ψ (-1) = 1` matching the trace-by-trace formula. -/
private lemma psl2_ne_neg_one_of_odd_trace_model (h2 : (2 : F) ≠ 0)
    (M : Subgroup (SL2 F)) (hZ : Subgroup.center (SL2 F) ≤ M)
    (ψ : M →* ℂ)
    (hψ_neg : ψ ⟨negOne, hZ ((mem_center_sl2_iff negOne).mpr (Or.inr rfl))⟩ = 1)
    (hcenter_cnt : (Finset.univ.filter (fun B : SL2 F => trSL2 B = 0)).card = 2 * M.index)
    (hno_unip : ∀ m : M, m.1 ≠ 1 → m.1 ≠ negOne → trSL2 m.1 ≠ 2 ∧ trSL2 m.1 ≠ -2)
    (hno_nonsq : ∀ t : F, t ≠ 2 → t ≠ -2 → ¬ IsSquare (4 - t ^ 2) → ∀ m : M, trSL2 m.1 ≠ t)
    (hmatch : ∀ (f : SL2 F → ℂ), (∀ g x : SL2 F, f (g * x * g⁻¹) = f x) →
      (∀ x : SL2 F, f (negOne * x) = f x) →
      ∀ t : F, t ≠ 2 → t ≠ -2 → IsSquare (4 - t ^ 2) →
        legendre (t + 2) * ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t), f A =
        (M.index : ℂ) * ∑ m ∈ Finset.univ.filter (fun m : M => trSL2 m.1 = t), ψ m * f m.1)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (PSL F) V) :
    fsIndicator ρ ≠ -1 := by
  let H₂ : Subgroup (PSL F) := M.map (QuotientGroup.mk' (Subgroup.center (SL2 F)))
  have hnegM : (negOne : SL2 F) ∈ M := hZ ((mem_center_sl2_iff negOne).mpr (Or.inr rfl))
  -- Descend `ψ : M →* ℂ` to `χ₂ : H₂ →* ℂ`
  have hψ_well : ∀ m₁ m₂ : M, (QuotientGroup.mk m₁.1 : PSL F) = QuotientGroup.mk m₂.1 →
      ψ m₁ = ψ m₂ := by
    intro m₁ m₂ heq
    rcases (mkPSL_eq_iff m₁.1 m₂.1).mp heq with h | h
    · exact congrArg ψ (Subtype.ext h)
    · have hm : m₁ = ⟨negOne, hnegM⟩ * m₂ := Subtype.ext h
      rw [hm, map_mul, hψ_neg, one_mul]
  let χ₂ : H₂ →* ℂ :=
    { toFun := fun h => ψ ⟨h.2.choose, h.2.choose_spec.1⟩
      map_one' := by
        have h1 : (QuotientGroup.mk ((1 : H₂).2.choose) : PSL F) = QuotientGroup.mk (1 : SL2 F) :=
          (1 : H₂).2.choose_spec.2
        rw [hψ_well ⟨(1 : H₂).2.choose, (1 : H₂).2.choose_spec.1⟩ 1 h1, map_one]
      map_mul' := by
        intro a b
        have ha : (QuotientGroup.mk a.2.choose : PSL F) = a.1 := a.2.choose_spec.2
        have hb : (QuotientGroup.mk b.2.choose : PSL F) = b.1 := b.2.choose_spec.2
        have hab : (QuotientGroup.mk (a * b).2.choose : PSL F) = (a * b).1 :=
          (a * b).2.choose_spec.2
        have heq : (QuotientGroup.mk ((a * b).2.choose) : PSL F) =
            QuotientGroup.mk (a.2.choose * b.2.choose) := by
          change (QuotientGroup.mk ((a * b).2.choose) : PSL F) =
            QuotientGroup.mk a.2.choose * QuotientGroup.mk b.2.choose
          rw [hab, ha, hb]; rfl
        rw [hψ_well ⟨(a * b).2.choose, (a * b).2.choose_spec.1⟩
          (⟨a.2.choose, a.2.choose_spec.1⟩ * ⟨b.2.choose, b.2.choose_spec.1⟩) heq, map_mul] }
  have hχ₂_mk : ∀ m : M, χ₂ ⟨QuotientGroup.mk m.1, Subgroup.mem_map_of_mem _ m.2⟩ = ψ m := by
    intro m
    let h : H₂ := ⟨QuotientGroup.mk m.1, Subgroup.mem_map_of_mem _ m.2⟩
    exact hψ_well ⟨h.2.choose, h.2.choose_spec.1⟩ m h.2.choose_spec.2
  apply fsIndicator_ne_neg_one_of_model (⊤ : Subgroup (PSL F)) H₂ (1 : (⊤ : Subgroup (PSL F)) →* ℂ) χ₂
  intro f hf
  -- Rewrite the `⊤` term as `∑ g : PSL F, f g`
  have htop_sum : ((⊤ : Subgroup (PSL F)).index : ℂ) *
      ∑ h : (⊤ : Subgroup (PSL F)), (1 : (⊤ : Subgroup (PSL F)) →* ℂ) h * f h =
      ∑ g : PSL F, f g := by
    rw [Subgroup.index_top, Nat.cast_one, one_mul]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _) _ _ fun h => ?_
    simp
  rw [htop_sum]
  -- Move `∑ g, f g` to LHS and multiply both sides by 2
  suffices h2eq : 2 * (∑ g : PSL F, f (g ^ 2) - ∑ g : PSL F, f g) =
      2 * ((H₂.index : ℂ) * ∑ h : H₂, χ₂ h * f h) by
    linear_combination h2eq / 2
  -- Rewrite LHS as `∑ A : SL2 F, (#{g | g^2 = mk A} - 1) * f (mk A)`
  have hlhs_fiber : ∑ g : PSL F, f (g ^ 2) - ∑ g : PSL F, f g =
      ∑ x : PSL F, (((Finset.univ.filter (fun g : PSL F => g ^ 2 = x)).card : ℂ) - 1) * f x := by
    have h1 : ∑ g : PSL F, f (g ^ 2) =
        ∑ x : PSL F, ((Finset.univ.filter (fun g : PSL F => g ^ 2 = x)).card : ℂ) * f x := by
      have hpart : ∑ g : PSL F, f (g ^ 2) =
          ∑ x : PSL F, ∑ g ∈ Finset.univ.filter (fun g : PSL F => g ^ 2 = x), f (g ^ 2) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext g; simp
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro g ha hb
          simp only [Finset.mem_filter] at ha hb
          exact hab (ha.2.symm.trans hb.2)
      rw [hpart]
      refine Finset.sum_congr rfl fun x _ => ?_
      calc ∑ g ∈ Finset.univ.filter (fun g : PSL F => g ^ 2 = x), f (g ^ 2)
          = ∑ g ∈ Finset.univ.filter (fun g : PSL F => g ^ 2 = x), f x := by
            refine Finset.sum_congr rfl fun g hg => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
            rw [hg]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hlhs_fiber, quotient_lift_sum_psl h2]
  -- Rewrite RHS using `index_map_psl_odd` and `sum_map_psl_odd`
  have hrhs_lift : 2 * ((H₂.index : ℂ) * ∑ h : H₂, χ₂ h * f h) =
      (M.index : ℂ) * ∑ m : M, ψ m * f (QuotientGroup.mk m.1) := by
    rw [show 2 * ((H₂.index : ℂ) * ∑ h : H₂, χ₂ h * f h) =
        (H₂.index : ℂ) * (2 * ∑ h : H₂, χ₂ h * f h) by ring,
      index_map_psl_odd h2 M hZ, sum_map_psl_odd h2 M hZ]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hχ₂_mk m]
  rw [hrhs_lift]
  -- Define lifted class function `F_sl` on `SL2 F`
  let F_sl : SL2 F → ℂ := fun A => f (QuotientGroup.mk A)
  have hF_conj : ∀ g x : SL2 F, F_sl (g * x * g⁻¹) = F_sl x := by
    intro g x
    change f (QuotientGroup.mk (g * x * g⁻¹)) = f (QuotientGroup.mk x)
    have hq : (QuotientGroup.mk (g * x * g⁻¹) : PSL F) =
        QuotientGroup.mk g * QuotientGroup.mk x * (QuotientGroup.mk g)⁻¹ := rfl
    rw [hq]
    exact hf (QuotientGroup.mk g) (QuotientGroup.mk x)
  have hF_even : ∀ x : SL2 F, F_sl (negOne * x) = F_sl x := by
    intro x; change f (QuotientGroup.mk (negOne * x)) = f (QuotientGroup.mk x)
    rw [mkPSL_negOne_mul]
  -- Split both sums into central `{1, negOne}` and non-central `A ≠ 1 ∧ A ≠ negOne`
  let C_sl : Finset (SL2 F) := {1, negOne}
  let NC_sl : Finset (SL2 F) := Finset.univ.filter (fun A : SL2 F => A ≠ 1 ∧ A ≠ negOne)
  have hSL_split : (Finset.univ : Finset (SL2 F)) = C_sl ∪ NC_sl := by
    ext A
    simp only [C_sl, NC_sl, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
    tauto
  have hSL_disj : Disjoint C_sl NC_sl := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    simp only [C_sl, Finset.mem_insert, Finset.mem_singleton] at hA1
    simp only [NC_sl, Finset.mem_filter, Finset.mem_univ, true_and] at hA2
    rcases hA1 with rfl | rfl
    · exact hA2.1 rfl
    · exact hA2.2 rfl
  let C_m : Finset M := {1, ⟨negOne, hnegM⟩}
  let NC_m : Finset M := Finset.univ.filter (fun m : M => m.1 ≠ 1 ∧ m.1 ≠ negOne)
  have hM_split : (Finset.univ : Finset M) = C_m ∪ NC_m := by
    ext m
    simp only [C_m, NC_m, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, true_and, true_iff, Subtype.ext_iff,
      OneMemClass.coe_one]
    tauto
  have hM_disj : Disjoint C_m NC_m := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [C_m, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      OneMemClass.coe_one] at hm1
    simp only [NC_m, Finset.mem_filter, Finset.mem_univ, true_and] at hm2
    rcases hm1 with h | h
    · exact hm2.1 h
    · exact hm2.2 h
  rw [show ∑ A : SL2 F, (((Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card : ℂ) - 1) * F_sl A =
        (∑ A ∈ C_sl, (((Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card : ℂ) - 1) * F_sl A) +
        (∑ A ∈ NC_sl, (((Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card : ℂ) - 1) * F_sl A) by
      rw [← Finset.sum_union hSL_disj, ← hSL_split]]
  rw [show ∑ m : M, ψ m * F_sl m.1 =
        (∑ m ∈ C_m, ψ m * F_sl m.1) + (∑ m ∈ NC_m, ψ m * F_sl m.1) by
      rw [← Finset.sum_union hM_disj, ← hM_split],
    mul_add]
  -- Match central part `{1, negOne}`
  have hcentral_eq :
      ∑ A ∈ C_sl, (((Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card : ℂ) - 1) * F_sl A =
      (M.index : ℂ) * ∑ m ∈ C_m, ψ m * F_sl m.1 := by
    have hneM : (1 : M) ≠ ⟨negOne, hnegM⟩ := fun h =>
      (negOne_ne_one h2).symm (congrArg Subtype.val h)
    rw [Finset.sum_pair (negOne_ne_one h2).symm, Finset.sum_pair hneM,
      map_one, hψ_neg, one_mul, one_mul, OneMemClass.coe_one]
    have hq_neg : (QuotientGroup.mk (negOne : SL2 F) : PSL F) = 1 := by
      have := mkPSL_negOne_mul (1 : SL2 F); rw [mul_one] at this; exact this
    have hq_one : (QuotientGroup.mk (1 : SL2 F) : PSL F) = 1 := rfl
    have hF_neg : F_sl negOne = F_sl 1 := by
      have := hF_even 1; rwa [mul_one] at this
    rw [hq_one, hq_neg, hF_neg]
    have hcnt_c : (2 : ℂ) * ((Finset.univ.filter (fun g : PSL F => g ^ 2 = 1)).card : ℂ) =
        2 + 2 * (M.index : ℂ) := by
      have h := card_sq_eq_one_odd h2
      rw [hcenter_cnt] at h
      exact_mod_cast h
    linear_combination (hcnt_c) * F_sl 1
  rw [hcentral_eq]
  refine congrArg (fun x => (M.index : ℂ) * ∑ m ∈ C_m, ψ m * F_sl m.1 + x) ?_
  -- Partition `NC_sl` and `NC_m` by trace `t : F`
  have hNC_sl_part :
      ∑ A ∈ NC_sl, (((Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card : ℂ) - 1) * F_sl A =
      ∑ t : F, ∑ A ∈ NC_sl.filter (fun A : SL2 F => trSL2 A = t),
        (((Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card : ℂ) - 1) * F_sl A := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext A; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  have hNC_m_part :
      ∑ m ∈ NC_m, ψ m * F_sl m.1 =
      ∑ t : F, ∑ m ∈ NC_m.filter (fun m : M => trSL2 m.1 = t), ψ m * F_sl m.1 := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext m; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro m ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hNC_sl_part, hNC_m_part, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht2 : t = 2 ∨ t = -2
  · -- Unipotent trace `t = ±2`: LHS coeff is 0 and `NC_m ∩ {tr = t} = ∅`
    have hlhs0 : ∑ A ∈ NC_sl.filter (fun A : SL2 F => trSL2 A = t),
        (((Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card : ℂ) - 1) * F_sl A = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      simp only [NC_sl, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rw [card_sq_eq_of_ne_one_odd h2 A hA.1.1 hA.1.2, hA.2]
      have hsq4 : IsSquare ((2 : F) + 2) := ⟨2, by ring⟩
      rcases ht2 with rfl | rfl
      · have h2ne : (2 : F) ≠ -2 := by
          intro h; apply h2
          have : (2 : F) * 2 = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).elim id id
        simp [h2ne, hsq4]
      · have h2ne : (-2 : F) ≠ 2 := by
          intro h; apply h2
          have : (2 : F) * 2 = 0 := by linear_combination -h
          exact (mul_eq_zero.mp this).elim id id
        simp [h2ne, hsq4]
    have hrhs0 : NC_m.filter (fun m : M => trSL2 m.1 = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm htr
      simp only [NC_m, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hnu := hno_unip m hm.1 hm.2
      rcases ht2 with rfl | rfl
      · exact hnu.1 htr
      · exact hnu.2 htr
    rw [hlhs0, hrhs0, Finset.sum_empty, mul_zero]
  · -- Non-unipotent trace `t ≠ 2 ∧ t ≠ -2`
    push Not at ht2
    obtain ⟨htne2, htnem2⟩ := ht2
    -- Note `trSL2 A = t` automatically implies `A ∈ NC_sl` and `m ∈ NC_m`
    have hNC_sl_eq : NC_sl.filter (fun A : SL2 F => trSL2 A = t) =
        Finset.univ.filter (fun A : SL2 F => trSL2 A = t) := by
      ext A
      simp only [NC_sl, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro htr
      refine ⟨?_, ?_⟩
      · rintro rfl; rw [trSL2_eq] at htr; simp at htr; exact htne2 (by linear_combination -htr)
      · rintro rfl; rw [trSL2_eq] at htr; simp [negOne] at htr
        exact htnem2 (by linear_combination -htr)
    have hNC_m_eq : NC_m.filter (fun m : M => trSL2 m.1 = t) =
        Finset.univ.filter (fun m : M => trSL2 m.1 = t) := by
      ext m
      simp only [NC_m, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro htr
      refine ⟨?_, ?_⟩
      · intro h1; rw [h1, trSL2_eq] at htr; simp at htr; exact htne2 (by linear_combination -htr)
      · intro h1; rw [h1, trSL2_eq] at htr; simp [negOne] at htr
        exact htnem2 (by linear_combination -htr)
    rw [hNC_sl_eq, hNC_m_eq]
    have ht_add_ne : t + 2 ≠ 0 := fun h => htnem2 (by linear_combination h)
    have ht_sub_ne : 2 - t ≠ 0 := fun h => htne2 (by linear_combination -h)
    have hprod : (t + 2) * (2 - t) = 4 - t ^ 2 := by ring
    have hsq_iff : IsSquare (4 - t ^ 2) ↔ (IsSquare (t + 2) ↔ IsSquare (2 - t)) := by
      rw [← hprod]; exact isSquare_mul_iff h2 ht_add_ne ht_sub_ne
    by_cases hsq4 : IsSquare (4 - t ^ 2)
    · -- `4 - t^2` is a square: LHS coeff is `legendre (t + 2)`
      have hiff_sq : IsSquare (t + 2) ↔ IsSquare (2 - t) := hsq_iff.mp hsq4
      have hcoeff : ∀ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t),
          (((Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card : ℂ) - 1) * F_sl A =
          legendre (t + 2) * F_sl A := by
        intro A hA
        have hA_nc : A ∈ NC_sl.filter (fun A : SL2 F => trSL2 A = t) := by rwa [hNC_sl_eq]
        simp only [NC_sl, Finset.mem_filter, Finset.mem_univ, true_and] at hA_nc
        rw [card_sq_eq_of_ne_one_odd h2 A hA_nc.1.1 hA_nc.1.2, hA_nc.2]
        simp only [htne2, htnem2, ne_eq, not_false_eq_true, true_and, legendre, ← hiff_sq]
        by_cases hs : IsSquare (t + 2)
        · simp [hs]; ring
        · simp [hs]
      rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum]
      exact hmatch F_sl hF_conj hF_even t htne2 htnem2 hsq4
    · -- `4 - t^2` is NOT a square: LHS coeff is `0` and `M ∩ {tr = t} = ∅`
      have hiff_nsq : ¬ (IsSquare (t + 2) ↔ IsSquare (2 - t)) := fun h => hsq4 (hsq_iff.mpr h)
      have hlhs0 : ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t),
          (((Finset.univ.filter (fun g : PSL F => g ^ 2 = QuotientGroup.mk A)).card : ℂ) - 1) * F_sl A = 0 := by
        refine Finset.sum_eq_zero fun A hA => ?_
        have hA_nc : A ∈ NC_sl.filter (fun A : SL2 F => trSL2 A = t) := by rwa [hNC_sl_eq]
        simp only [NC_sl, Finset.mem_filter, Finset.mem_univ, true_and] at hA_nc
        rw [card_sq_eq_of_ne_one_odd h2 A hA_nc.1.1 hA_nc.1.2, hA_nc.2]
        simp only [htne2, htnem2, ne_eq, not_false_eq_true, true_and]
        by_cases hs1 : IsSquare (t + 2) <;> by_cases hs2 : IsSquare (2 - t)
        · exfalso; exact hiff_nsq ⟨fun _ => hs2, fun _ => hs1⟩
        · simp [hs1, hs2]
        · simp [hs1, hs2]
        · exfalso; exact hiff_nsq ⟨fun h => (hs1 h).elim, fun h => (hs2 h).elim⟩
      have hrhs0 : Finset.univ.filter (fun m : M => trSL2 m.1 = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _ htr
        exact hno_nonsq t htne2 htnem2 hsq4 m htr
      rw [hlhs0, hrhs0, Finset.sum_empty, mul_zero]

end OddCharGeneral

/-! ## Section 5: Odd characteristic with `-1` a square (`q ≡ 1 mod 4`) -/

section OddCharCase1Mod4

open scoped Classical

section OddCharCase1Mod4Basic

variable {F : Type} [Field F]

private def isDiagSL (A : SL2 F) : Prop :=
  sl2Mat A 0 1 = 0 ∧ sl2Mat A 1 0 = 0

private def isAntiSL (A : SL2 F) : Prop :=
  sl2Mat A 0 0 = 0 ∧ sl2Mat A 1 1 = 0

private lemma not_both_diag_anti (A : SL2 F) : ¬ (isDiagSL A ∧ isAntiSL A) := by
  rintro ⟨⟨h01, h10⟩, ⟨h00, h11⟩⟩
  have hdet := sl2_det A
  rw [h00, h01, h10, h11] at hdet
  simp at hdet

private lemma isDiagSL_entries {A : SL2 F} (hA : isDiagSL A) :
    sl2Mat A 0 0 ≠ 0 ∧ sl2Mat A 1 1 = (sl2Mat A 0 0)⁻¹ := by
  have hdet := sl2_det A
  rw [hA.1, hA.2] at hdet
  have hmul : sl2Mat A 0 0 * sl2Mat A 1 1 = 1 := by linear_combination hdet
  have h00 : sl2Mat A 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  exact ⟨h00, eq_inv_of_mul_eq_one_right hmul⟩

private lemma isAntiSL_entries {A : SL2 F} (hA : isAntiSL A) :
    sl2Mat A 0 1 ≠ 0 ∧ sl2Mat A 1 0 = -(sl2Mat A 0 1)⁻¹ := by
  have hdet := sl2_det A
  rw [hA.1, hA.2] at hdet
  have hmul : sl2Mat A 0 1 * (-sl2Mat A 1 0) = 1 := by linear_combination hdet
  have h01 : sl2Mat A 0 1 ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  have hneg : -sl2Mat A 1 0 = (sl2Mat A 0 1)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  exact ⟨h01, by linear_combination -hneg⟩

/-- Monomial subgroup `N_{SL(2, F)}(T_split)` of diagonal and anti-diagonal matrices. -/
private def MMod4Eq1 (F : Type) [Field F] : Subgroup (SL2 F) where
  carrier := {A : SL2 F | isDiagSL A ∨ isAntiSL A}
  one_mem' := Or.inl ⟨by simp, by simp⟩
  mul_mem' := by
    intro A B hA hB
    rcases hA with ⟨hA01, hA10⟩ | ⟨hA00, hA11⟩ <;> rcases hB with ⟨hB01, hB10⟩ | ⟨hB00, hB11⟩
    · left; refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA10, hB01, hB10]
    · right; refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA10, hB00, hB11]
    · right; refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA11, hB01, hB10]
    · left; refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA11, hB00, hB11]
  inv_mem' := by
    intro A hA
    rcases hA with ⟨hA01, hA10⟩ | ⟨hA00, hA11⟩
    · left; refine ⟨?_, ?_⟩ <;> simp [sl2Mat_inv, hA01, hA10]
    · right; refine ⟨?_, ?_⟩ <;> simp [sl2Mat_inv, hA00, hA11]

private lemma center_le_MMod4Eq1 : Subgroup.center (SL2 F) ≤ MMod4Eq1 F := by
  intro A hA
  rcases (mem_center_sl2_iff A).mp hA with rfl | rfl
  · exact Or.inl ⟨by simp, by simp⟩
  · exact Or.inl ⟨by simp [negOne], by simp [negOne]⟩

end OddCharCase1Mod4Basic

variable {F : Type} [Field F] [Fintype F]

private lemma card_MMod4Eq1 :
    Fintype.card (MMod4Eq1 F) = 2 * (Fintype.card F - 1) := by
  let U : Finset F := Finset.univ.filter (fun a : F => a ≠ 0)
  have hU_card : U.card = Fintype.card F - 1 := by
    have hU_eq : U = Finset.univ.erase 0 := by ext a; simp [U]
    rw [hU_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hdiag_card : (Finset.univ.filter (fun A : SL2 F => isDiagSL A)).card = U.card := by
    apply Finset.card_bij (fun A _ => sl2Mat A 0 0)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isDiagSL_entries hA).1⟩
    · intro A hA B hB hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      have hA11 := (isDiagSL_entries hA).2
      have hB11 := (isDiagSL_entries hB).2
      apply sl2_ext_entries
      · exact hEq
      · exact hA.1.trans hB.1.symm
      · exact hA.2.trans hB.2.symm
      · rw [hA11, hB11, hEq]
    · intro a ha
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨diagSL a ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [diagSL]⟩
      exact ⟨by simp [diagSL], by simp [diagSL]⟩
  have hanti_card : (Finset.univ.filter (fun A : SL2 F => isAntiSL A)).card = U.card := by
    apply Finset.card_bij (fun A _ => sl2Mat A 0 1)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isAntiSL_entries hA).1⟩
    · intro A hA B hB hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      have hA10 := (isAntiSL_entries hA).2
      have hB10 := (isAntiSL_entries hB).2
      apply sl2_ext_entries
      · exact hA.1.trans hB.1.symm
      · exact hEq
      · rw [hA10, hB10, hEq]
      · exact hA.2.trans hB.2.symm
    · intro b hb
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨mkSL2 0 b (-b⁻¹) 0 (by simp [hb]),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      exact ⟨by simp, by simp⟩
  rw [Fintype.card_subtype]
  have hunion : Finset.univ.filter (fun A : SL2 F => A ∈ MMod4Eq1 F) =
      Finset.univ.filter (fun A : SL2 F => isDiagSL A) ∪
      Finset.univ.filter (fun A : SL2 F => isAntiSL A) := by
    ext A; simp [MMod4Eq1]
  have hdisj : Disjoint
      (Finset.univ.filter (fun A : SL2 F => isDiagSL A))
      (Finset.univ.filter (fun A : SL2 F => isAntiSL A)) := by
    rw [Finset.disjoint_left]
    intro A h1 h2'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
    exact not_both_diag_anti A ⟨h1, h2'⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag_card, hanti_card, hU_card]
  omega

private lemma two_mul_index_MMod4Eq1 :
    2 * (MMod4Eq1 F).index = Fintype.card F * (Fintype.card F + 1) := by
  have hlag := Subgroup.card_mul_index (MMod4Eq1 F)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_MMod4Eq1, card_sl2] at hlag
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1_pos : 0 < Fintype.card F - 1 := by omega
  have hmul : (Fintype.card F - 1) * (2 * (MMod4Eq1 F).index) =
      (Fintype.card F - 1) * (Fintype.card F * (Fintype.card F + 1)) := by
    calc (Fintype.card F - 1) * (2 * (MMod4Eq1 F).index)
        = 2 * (Fintype.card F - 1) * (MMod4Eq1 F).index := by ring
      _ = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := hlag
      _ = (Fintype.card F - 1) * (Fintype.card F * (Fintype.card F + 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hq1_pos hmul

/-- The 1D quadratic character `ψ : MMod4Eq1 F →* ℂ` when `-1` is a square in `F`. -/
private noncomputable def psiMod4Eq1 (h2 : (2 : F) ≠ 0) (hsq : IsSquare (-1 : F)) :
    MMod4Eq1 F →* ℂ where
  toFun m := if sl2Mat m.1 0 1 = 0 then legendre (sl2Mat m.1 0 0) else legendre (sl2Mat m.1 0 1)
  map_one' := by simp [legendre_one]
  map_mul' := by
    intro a b
    have hneg1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hleg_neg1 : legendre (-1 : F) = 1 := if_pos hsq
    rcases a.2 with hAd | hAa <;> rcases b.2 with hBd | hBa
    · -- diag * diag
      obtain ⟨ha0, _⟩ := isDiagSL_entries hAd
      obtain ⟨hb0, _⟩ := isDiagSL_entries hBd
      have hab01 : sl2Mat (a.1 * b.1) 0 1 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hAd.1, hBd.1]
      have hab00 : sl2Mat (a.1 * b.1) 0 0 = sl2Mat a.1 0 0 * sl2Mat b.1 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hAd.1, hBd.2]
      change (if sl2Mat (a.1 * b.1) 0 1 = 0 then legendre (sl2Mat (a.1 * b.1) 0 0)
        else legendre (sl2Mat (a.1 * b.1) 0 1)) =
        (if sl2Mat a.1 0 1 = 0 then legendre (sl2Mat a.1 0 0) else legendre (sl2Mat a.1 0 1)) *
        (if sl2Mat b.1 0 1 = 0 then legendre (sl2Mat b.1 0 0) else legendre (sl2Mat b.1 0 1))
      rw [if_pos hab01, if_pos hAd.1, if_pos hBd.1, hab00, legendre_mul h2 ha0 hb0]
    · -- diag * anti
      obtain ⟨ha0, _⟩ := isDiagSL_entries hAd
      obtain ⟨hb01, _⟩ := isAntiSL_entries hBa
      have hab01 : sl2Mat (a.1 * b.1) 0 1 = sl2Mat a.1 0 0 * sl2Mat b.1 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hAd.1, hBa.2]
      have hab01_ne : sl2Mat (a.1 * b.1) 0 1 ≠ 0 := by rw [hab01]; exact mul_ne_zero ha0 hb01
      change (if sl2Mat (a.1 * b.1) 0 1 = 0 then legendre (sl2Mat (a.1 * b.1) 0 0)
        else legendre (sl2Mat (a.1 * b.1) 0 1)) =
        (if sl2Mat a.1 0 1 = 0 then legendre (sl2Mat a.1 0 0) else legendre (sl2Mat a.1 0 1)) *
        (if sl2Mat b.1 0 1 = 0 then legendre (sl2Mat b.1 0 0) else legendre (sl2Mat b.1 0 1))
      rw [if_neg hab01_ne, if_pos hAd.1, if_neg hb01, hab01, legendre_mul h2 ha0 hb01]
    · -- anti * diag
      obtain ⟨ha01, _⟩ := isAntiSL_entries hAa
      obtain ⟨hb0, hb11⟩ := isDiagSL_entries hBd
      have hab01 : sl2Mat (a.1 * b.1) 0 1 = sl2Mat a.1 0 1 * (sl2Mat b.1 0 0)⁻¹ := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hAa.1, hBd.1, hb11]
      have hab01_ne : sl2Mat (a.1 * b.1) 0 1 ≠ 0 := by
        rw [hab01]; exact mul_ne_zero ha01 (inv_ne_zero hb0)
      change (if sl2Mat (a.1 * b.1) 0 1 = 0 then legendre (sl2Mat (a.1 * b.1) 0 0)
        else legendre (sl2Mat (a.1 * b.1) 0 1)) =
        (if sl2Mat a.1 0 1 = 0 then legendre (sl2Mat a.1 0 0) else legendre (sl2Mat a.1 0 1)) *
        (if sl2Mat b.1 0 1 = 0 then legendre (sl2Mat b.1 0 0) else legendre (sl2Mat b.1 0 1))
      rw [if_neg hab01_ne, if_neg ha01, if_pos hBd.1, hab01,
        legendre_mul h2 ha01 (inv_ne_zero hb0), legendre_inv h2 hb0]
    · -- anti * anti
      obtain ⟨ha01, _⟩ := isAntiSL_entries hAa
      obtain ⟨hb01, hb10⟩ := isAntiSL_entries hBa
      have hab01 : sl2Mat (a.1 * b.1) 0 1 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hAa.1, hBa.2]
      have hab00 : sl2Mat (a.1 * b.1) 0 0 = (-1) * (sl2Mat a.1 0 1 * (sl2Mat b.1 0 1)⁻¹) := by
        simp only [sl2Mat_mul, Matrix.mul_apply, Fin.sum_univ_two, hAa.1, hb10]; ring
      change (if sl2Mat (a.1 * b.1) 0 1 = 0 then legendre (sl2Mat (a.1 * b.1) 0 0)
        else legendre (sl2Mat (a.1 * b.1) 0 1)) =
        (if sl2Mat a.1 0 1 = 0 then legendre (sl2Mat a.1 0 0) else legendre (sl2Mat a.1 0 1)) *
        (if sl2Mat b.1 0 1 = 0 then legendre (sl2Mat b.1 0 0) else legendre (sl2Mat b.1 0 1))
      rw [if_pos hab01, if_neg ha01, if_neg hb01, hab00,
        legendre_mul h2 hneg1 (mul_ne_zero ha01 (inv_ne_zero hb01)), hleg_neg1, one_mul,
        legendre_mul h2 ha01 (inv_ne_zero hb01), legendre_inv h2 hb01]

/-- Case 2 (`q ≡ 1 mod 4`): no irreducible representation of `PSL(2, F)` has `ν₂ = -1`. -/
private lemma psl2_ne_neg_one_odd_sq_neg_one (h2 : (2 : F) ≠ 0) (hsq : IsSquare (-1 : F))
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (PSL F) V) :
    fsIndicator ρ ≠ -1 := by
  have ⟨i, hi⟩ := hsq
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
  have hi0 : i ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hi2
    exact zero_ne_one (by linear_combination -hi2)
  have hi_ne_neg : i ≠ -i := by
    intro h; apply h2
    have : 2 * i = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_right hi0
  refine psl2_ne_neg_one_of_odd_trace_model h2 (MMod4Eq1 F) center_le_MMod4Eq1
    (psiMod4Eq1 h2 hsq) ?_ ?_ ?_ ?_ ?_ ρ
  · -- `ψ (-1) = 1`
    change (if sl2Mat negOne 0 1 = 0 then legendre (sl2Mat negOne 0 0) else legendre (sl2Mat negOne 0 1)) = 1
    simp [negOne, legendre, hsq]
  · -- `#{tr = 0} = 2 * M.index`
    rw [card_sl2_trace_eq 0, two_mul_index_MMod4Eq1]
    have hroots : Finset.univ.filter (fun x : F => x ^ 2 - 0 * x + 1 = 0) = {i, -i} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have hfact : (x - i) * (x + i) = 0 := by linear_combination hx - hi2
        rcases mul_eq_zero.mp hfact with h | h
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl) <;> linear_combination hi2
    rw [hroots, Finset.card_pair hi_ne_neg]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    zify [hq1]; ring
  · -- `hno_unip`: no non-central element of `M` has trace `±2`
    intro m hm1 hmn1
    rcases m.2 with hmd | hma
    · obtain ⟨ha0, ha11⟩ := isDiagSL_entries hmd
      have htr : trSL2 m.1 = sl2Mat m.1 0 0 + (sl2Mat m.1 0 0)⁻¹ := by
        rw [trSL2_eq, ha11]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [htr] at h
        have hsq0 : (sl2Mat m.1 0 0 - 1) ^ 2 = 0 := by
          have : sl2Mat m.1 0 0 * (sl2Mat m.1 0 0 + (sl2Mat m.1 0 0)⁻¹) = sl2Mat m.1 0 0 * 2 :=
            congrArg (sl2Mat m.1 0 0 * ·) h
          field_simp [ha0] at this
          linear_combination this
        have ha1 : sl2Mat m.1 0 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        apply hm1
        apply sl2_ext_entries <;> simp [ha1, ha11, hmd.1, hmd.2]
      · rw [htr] at h
        have hsq0 : (sl2Mat m.1 0 0 + 1) ^ 2 = 0 := by
          have : sl2Mat m.1 0 0 * (sl2Mat m.1 0 0 + (sl2Mat m.1 0 0)⁻¹) = sl2Mat m.1 0 0 * (-2) :=
            congrArg (sl2Mat m.1 0 0 * ·) h
          field_simp [ha0] at this
          linear_combination this
        have ha1 : sl2Mat m.1 0 0 = -1 := by
          have := sq_eq_zero_iff.mp hsq0; linear_combination this
        apply hmn1
        apply sl2_ext_entries <;> simp [negOne, ha1, ha11, hmd.1, hmd.2]
    · have htr : trSL2 m.1 = 0 := by rw [trSL2_eq, hma.1, hma.2, add_zero]
      rw [htr]
      exact ⟨Ne.symm h2, Ne.symm (neg_ne_zero.mpr h2)⟩
  · -- `hno_nonsq`: no element of `M` has trace `t` with `¬ IsSquare (4 - t^2)`
    intro t _ _ hnsq m htr
    rcases m.2 with hmd | hma
    · obtain ⟨ha0, ha11⟩ := isDiagSL_entries hmd
      have ht_eq : t = sl2Mat m.1 0 0 + (sl2Mat m.1 0 0)⁻¹ := by
        rw [← htr, trSL2_eq, ha11]
      apply hnsq
      refine ⟨i * (sl2Mat m.1 0 0 - (sl2Mat m.1 0 0)⁻¹), ?_⟩
      rw [ht_eq]
      have hmul : sl2Mat m.1 0 0 * (sl2Mat m.1 0 0)⁻¹ = 1 := mul_inv_cancel₀ ha0
      grind
    · have ht0 : t = 0 := by rw [← htr, trSL2_eq, hma.1, hma.2, add_zero]
      apply hnsq
      rw [ht0]
      exact ⟨2, by ring⟩
  · -- `hmatch`: trace-by-trace identity for `t ≠ ±2`, `IsSquare (4 - t^2)`
    intro f hf_conj _ t ht2 htm2 hsq4
    obtain ⟨w, hw⟩ := hsq4
    let d : F := i * w
    have hd2 : d ^ 2 = t ^ 2 - 4 := by
      dsimp [d]
      calc (i * w) ^ 2 = i ^ 2 * (w * w) := by ring
        _ = (-1) * (4 - t ^ 2) := by rw [hi2, ← hw]
        _ = t ^ 2 - 4 := by ring
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hd2
      have hfact : (t - 2) * (t + 2) = 0 := by linear_combination -hd2
      rcases mul_eq_zero.mp hfact with h | h
      · exact ht2 (sub_eq_zero.mp h)
      · exact htm2 (by linear_combination h)
    let a : F := (t + d) / 2
    have ha_mul : a * ((t - d) / 2) = 1 := by
      dsimp [a]; field_simp [h2]; linear_combination -hd2
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at ha_mul; exact zero_ne_one ha_mul
    have ha_inv : a⁻¹ = (t - d) / 2 := (eq_inv_of_mul_eq_one_right ha_mul).symm
    have ha_sum : a + a⁻¹ = t := by
      rw [ha_inv]; dsimp [a]; field_simp [h2]; ring
    have ha_ne_inv : a ≠ a⁻¹ := by
      intro h
      rw [ha_inv] at h
      dsimp [a] at h
      apply hd0
      have : (t + d) = (t - d) := by
        have := congrArg (· * 2) h
        field_simp [h2] at this
        exact this
      have h2d : 2 * d = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2d).resolve_left h2
    have ha2_ne : a ^ 2 ≠ 1 := by
      intro h
      apply ha_ne_inv
      exact eq_inv_of_mul_eq_one_right (by rw [← sq]; exact h)
    have hconj_val : ∀ A : SL2 F, trSL2 A = t → f A = f (diagSL a ha0) := by
      intro A htrA
      obtain ⟨P, hP⟩ := sl2_conj_diag_of_split A a ha0 ha2_ne (htrA.trans ha_sum.symm)
      rw [← hP, hf_conj]
    -- Count `{A : SL2 F | trSL2 A = t}`
    have hcard_tr : (Finset.univ.filter (fun A : SL2 F => trSL2 A = t)).card =
        2 * (MMod4Eq1 F).index := by
      rw [card_sl2_trace_eq t, two_mul_index_MMod4Eq1]
      have hroots : Finset.univ.filter (fun x : F => x ^ 2 - t * x + 1 = 0) = {a, a⁻¹} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hfact : (x - a) * (x - a⁻¹) = 0 := by
            have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
            linear_combination hx - x * ha_sum + hmul
          rcases mul_eq_zero.mp hfact with h | h
          · left; exact sub_eq_zero.mp h
          · right; exact sub_eq_zero.mp h
        · rintro (rfl | rfl)
          · have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
            linear_combination a * ha_sum - hmul
          · have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
            linear_combination a⁻¹ * ha_sum - hmul
      rw [hroots, Finset.card_pair ha_ne_inv]
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
      zify [hq1]; ring
    -- Compute LHS
    have hlhs : legendre (t + 2) * ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t), f A =
        legendre a * (2 * ((MMod4Eq1 F).index : ℂ)) * f (diagSL a ha0) := by
      have hsum_eq : ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t), f A =
          (2 * ((MMod4Eq1 F).index : ℂ)) * f (diagSL a ha0) := by
        calc ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t), f A
            = ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t), f (diagSL a ha0) := by
              refine Finset.sum_congr rfl fun A hA => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
              exact hconj_val A hA
          _ = ((Finset.univ.filter (fun A : SL2 F => trSL2 A = t)).card : ℂ) * f (diagSL a ha0) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (2 * ((MMod4Eq1 F).index : ℂ)) * f (diagSL a ha0) := by
              rw [hcard_tr]; push_cast; ring
      have hleg_eq : legendre (t + 2) = legendre a := by
        have ha_add1 : a + 1 ≠ 0 := by
          intro h; apply ha2_ne
          have ha_eq : a = -1 := by linear_combination h
          rw [ha_eq]; ring
        have ht2_eq : t + 2 = a⁻¹ * (a + 1) ^ 2 := by
          rw [← ha_sum]; field_simp [ha0]; ring
        rw [ht2_eq, legendre_mul h2 (inv_ne_zero ha0) (pow_ne_zero 2 ha_add1),
          legendre_inv h2 ha0]
        have hsq_a1 : legendre ((a + 1) ^ 2) = 1 := if_pos ⟨a + 1, sq _⟩
        rw [hsq_a1, mul_one]
      rw [hsum_eq, hleg_eq]; ring
    rw [hlhs]
    -- Compute RHS by splitting `M ∩ {tr = t}` into diagonal (`{D₁, D₂}`) and anti-diagonal
    let D₁ : MMod4Eq1 F := ⟨diagSL a ha0, Or.inl ⟨by simp [diagSL], by simp [diagSL]⟩⟩
    let D₂ : MMod4Eq1 F := ⟨diagSL a⁻¹ (inv_ne_zero ha0), Or.inl ⟨by simp [diagSL], by simp [diagSL]⟩⟩
    have hD_ne : D₁ ≠ D₂ := by
      intro h
      have h00 := congrArg (fun m : MMod4Eq1 F => sl2Mat m.1 0 0) h
      simp [D₁, D₂, diagSL] at h00
      exact ha_ne_inv h00
    have hD_diag : Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t ∧ isDiagSL m.1) =
        {D₁, D₂} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨htr, hmd⟩
        obtain ⟨hm0, hm11⟩ := isDiagSL_entries hmd
        have hx : sl2Mat m.1 0 0 ^ 2 - t * sl2Mat m.1 0 0 + 1 = 0 := by
          have htrm : sl2Mat m.1 0 0 + (sl2Mat m.1 0 0)⁻¹ = t := by
            rw [← htr, trSL2_eq, hm11]
          have := congrArg (sl2Mat m.1 0 0 * ·) htrm
          field_simp [hm0] at this
          linear_combination this
        have hfact : (sl2Mat m.1 0 0 - a) * (sl2Mat m.1 0 0 - a⁻¹) = 0 := by
          have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
          linear_combination hx - sl2Mat m.1 0 0 * ha_sum + hmul
        rcases mul_eq_zero.mp hfact with h | h
        · left
          have h00 : sl2Mat m.1 0 0 = a := sub_eq_zero.mp h
          apply Subtype.ext; apply sl2_ext_entries <;> simp [D₁, diagSL, h00, hm11, hmd.1, hmd.2]
        · right
          have h00 : sl2Mat m.1 0 0 = a⁻¹ := sub_eq_zero.mp h
          apply Subtype.ext; apply sl2_ext_entries <;> simp [D₂, diagSL, h00, hm11, hmd.1, hmd.2]
      · rintro (rfl | rfl)
        · refine ⟨?_, by simp [D₁, isDiagSL, diagSL]⟩
          rw [trSL2_eq]; simp [D₁, diagSL, ha_sum]
        · refine ⟨?_, by simp [D₂, isDiagSL, diagSL]⟩
          rw [trSL2_eq]; simp [D₂, diagSL, add_comm, ha_sum]
    have hsplit_M : Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t) =
        Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t ∧ isDiagSL m.1) ∪
        Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t ∧ isAntiSL m.1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro htr
        rcases m.2 with hmd | hma
        · exact Or.inl ⟨htr, hmd⟩
        · exact Or.inr ⟨htr, hma⟩
      · rintro (⟨htr, _⟩ | ⟨htr, _⟩) <;> exact htr
    have hdisj_M : Disjoint
        (Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t ∧ isDiagSL m.1))
        (Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t ∧ isAntiSL m.1)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
      exact not_both_diag_anti m.1 ⟨h1.2, h2'.2⟩
    rw [hsplit_M, Finset.sum_union hdisj_M, hD_diag, Finset.sum_pair hD_ne]
    -- Value of diagonal pair `{D₁, D₂}`
    have hD1_psi : psiMod4Eq1 h2 hsq D₁ = legendre a := by
      change (if sl2Mat D₁.1 0 1 = 0 then legendre (sl2Mat D₁.1 0 0) else legendre (sl2Mat D₁.1 0 1)) =
        legendre a
      simp [D₁, diagSL]
    have hD2_psi : psiMod4Eq1 h2 hsq D₂ = legendre a := by
      change (if sl2Mat D₂.1 0 1 = 0 then legendre (sl2Mat D₂.1 0 0) else legendre (sl2Mat D₂.1 0 1)) =
        legendre a
      simp [D₂, diagSL, legendre_inv h2 ha0]
    have hD1_f : f D₁.1 = f (diagSL a ha0) := rfl
    have hD2_f : f D₂.1 = f (diagSL a ha0) := hconj_val D₂.1 (by
      rw [trSL2_eq]; simp [D₂, diagSL, add_comm, ha_sum])
    -- Anti-diagonal sum is ALWAYS 0 (empty if `t ≠ 0`, `∑_{b ≠ 0} legendre b = 0` if `t = 0`)
    have hanti_zero : ∑ m ∈ Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t ∧ isAntiSL m.1),
        psiMod4Eq1 h2 hsq m * f m.1 = 0 := by
      by_cases ht0 : t = 0
      · have hconst : ∀ m ∈ Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t ∧ isAntiSL m.1),
            psiMod4Eq1 h2 hsq m * f m.1 = psiMod4Eq1 h2 hsq m * f (diagSL a ha0) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rw [hconj_val m.1 hm.1]
        rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
        have hsum_leg : ∑ m ∈ Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t ∧ isAntiSL m.1),
            psiMod4Eq1 h2 hsq m =
            ∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0), legendre b := by
          refine Finset.sum_bij (fun m _ => sl2Mat m.1 0 1) ?_ ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact (isAntiSL_entries hm.2).1
          · intro m₁ hm₁ m₂ hm₂ hEq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
            have h1 := (isAntiSL_entries hm₁.2).2
            have h2' := (isAntiSL_entries hm₂.2).2
            apply Subtype.ext; apply sl2_ext_entries
            · exact hm₁.2.1.trans hm₂.2.1.symm
            · exact hEq
            · rw [h1, h2', hEq]
            · exact hm₁.2.2.trans hm₂.2.2.symm
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            let mb : MMod4Eq1 F := ⟨mkSL2 0 b (-b⁻¹) 0 (by simp [hb]),
              Or.inr ⟨by simp, by simp⟩⟩
            refine ⟨mb, ?_, by simp [mb]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht0]
            exact ⟨by rw [trSL2_eq]; simp [mb], ⟨by simp [mb], by simp [mb]⟩⟩
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            have h01 := (isAntiSL_entries hm.2).1
            change (if sl2Mat m.1 0 1 = 0 then legendre (sl2Mat m.1 0 0) else legendre (sl2Mat m.1 0 1)) =
              legendre (sl2Mat m.1 0 1)
            rw [if_neg h01]
        rw [hsum_leg, sum_legendre_units h2, zero_mul]
      · have hempty : Finset.univ.filter (fun m : MMod4Eq1 F => trSL2 m.1 = t ∧ isAntiSL m.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro m _ ⟨htr, hma⟩
          apply ht0
          rw [← htr, trSL2_eq, hma.1, hma.2, add_zero]
        rw [hempty, Finset.sum_empty]
    rw [hD1_psi, hD2_psi, hD1_f, hD2_f, hanti_zero]
    ring

end OddCharCase1Mod4

/-! ## Section 6: Odd characteristic with `-1` a non-square (`q ≡ 3 mod 4`) -/

section OddCharCase3Mod4

open scoped Classical

section OddCharCase3Mod4Basic

variable {F : Type} [Field F]

private def isRot (A : SL2 F) : Prop :=
  sl2Mat A 0 0 = sl2Mat A 1 1 ∧ sl2Mat A 0 1 = -sl2Mat A 1 0

private def isRefl (A : SL2 F) : Prop :=
  sl2Mat A 0 0 = -sl2Mat A 1 1 ∧ sl2Mat A 0 1 = sl2Mat A 1 0

private def rotSL (a b : F) (h : a ^ 2 + b ^ 2 = 1) : SL2 F :=
  mkSL2 a (-b) b a (by linear_combination h)

private lemma isRot_rotSL (a b : F) (h : a ^ 2 + b ^ 2 = 1) : isRot (rotSL a b h) :=
  ⟨by simp [rotSL], by simp [rotSL]⟩

private lemma not_both_rot_refl (h2 : (2 : F) ≠ 0) (A : SL2 F) :
    ¬ (isRot A ∧ isRefl A) := by
  rintro ⟨⟨h00, h01⟩, ⟨h00', h01'⟩⟩
  have h2a : 2 * sl2Mat A 0 0 = 0 := by linear_combination h00 + h00'
  have ha0 : sl2Mat A 0 0 = 0 := (mul_eq_zero.mp h2a).resolve_left h2
  have h2b : 2 * sl2Mat A 0 1 = 0 := by linear_combination h01 + h01'
  have hb0 : sl2Mat A 0 1 = 0 := (mul_eq_zero.mp h2b).resolve_left h2
  have h11 : sl2Mat A 1 1 = 0 := by rw [← h00, ha0]
  have h10 : sl2Mat A 1 0 = 0 := by linear_combination hb0 - h01'
  have hdet := sl2_det A
  rw [ha0, hb0, h10, h11] at hdet
  simp at hdet

private lemma isRot_sq_add_sq {A : SL2 F} (hA : isRot A) :
    sl2Mat A 0 0 ^ 2 + sl2Mat A 1 0 ^ 2 = 1 := by
  have hdet := sl2_det A
  rw [← hA.1, hA.2] at hdet
  linear_combination hdet

private lemma isRot_eq_one_of_entry_one {A : SL2 F} (hA : isRot A) (h00 : sl2Mat A 0 0 = 1) :
    A = 1 := by
  have hsq := isRot_sq_add_sq hA
  rw [h00] at hsq
  have hb2 : sl2Mat A 1 0 ^ 2 = 0 := by linear_combination hsq
  have hb0 : sl2Mat A 1 0 = 0 := sq_eq_zero_iff.mp hb2
  apply sl2_ext_entries
  · simp [h00]
  · simp [hA.2, hb0]
  · simp [hb0]
  · simp [← hA.1, h00]

private lemma isRot_eq_negOne_of_entry_neg_one {A : SL2 F} (hA : isRot A)
    (h00 : sl2Mat A 0 0 = -1) : A = negOne := by
  have hsq := isRot_sq_add_sq hA
  rw [h00] at hsq
  have hb2 : sl2Mat A 1 0 ^ 2 = 0 := by linear_combination hsq
  have hb0 : sl2Mat A 1 0 = 0 := sq_eq_zero_iff.mp hb2
  apply sl2_ext_entries
  · simp [negOne, h00]
  · simp [negOne, hA.2, hb0]
  · simp [negOne, hb0]
  · simp [negOne, ← hA.1, h00]

private lemma isRot_mul {A B : SL2 F} (hA : isRot A) (hB : isRot B) : isRot (A * B) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [sl2Mat_mul, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2] <;> ring

private lemma isRot_inv {A : SL2 F} (hA : isRot A) : isRot A⁻¹ := by
  refine ⟨?_, ?_⟩ <;> simp [sl2Mat_inv, hA.1, hA.2]

private lemma isRefl_mul_isRot_mem {J A : SL2 F} (hJ : isRefl J) (hA : isRot A) :
    isRefl (J * A) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [sl2Mat_mul, Matrix.mul_apply, Fin.sum_univ_two, hJ.1, hJ.2, hA.1, hA.2] <;> ring

private lemma isRot_mul_isRefl_mem {A J : SL2 F} (hA : isRot A) (hJ : isRefl J) :
    isRefl (A * J) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [sl2Mat_mul, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hJ.1, hJ.2] <;> ring

private lemma isRefl_mul_isRefl {J₁ J₂ : SL2 F} (h1 : isRefl J₁) (h2' : isRefl J₂) :
    isRot (J₁ * J₂) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [sl2Mat_mul, Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2, h2'.1, h2'.2] <;> ring

private lemma isRefl_inv {J : SL2 F} (hJ : isRefl J) : isRefl J⁻¹ := by
  refine ⟨?_, ?_⟩ <;> simp [sl2Mat_inv, hJ.1, hJ.2]

private lemma isRefl_sq_eq_negOne {J : SL2 F} (hJ : isRefl J) : J * J = negOne := by
  have hdet := sl2_det J
  rw [hJ.1, hJ.2] at hdet
  apply sl2_ext_entries <;>
    simp only [sl2Mat_mul, Matrix.mul_apply, Fin.sum_univ_two, negOne, sl2Mat_mkSL2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hJ.1, hJ.2]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma isRefl_mul_isRot_eq {J A : SL2 F} (hJ : isRefl J) (hA : isRot A) :
    J * A = A⁻¹ * J := by
  apply sl2_ext_entries <;>
    simp only [sl2Mat_mul, Matrix.mul_apply, Fin.sum_univ_two, sl2Mat_inv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hJ.1, hJ.2, hA.1, hA.2] <;> ring

/-- Normalizer `N_{SL(2, F)}(T_nonsplit)` of the rotation torus `{a^2 + b^2 = 1}`. -/
private def MMod4Eq3 (F : Type) [Field F] : Subgroup (SL2 F) where
  carrier := {A : SL2 F | isRot A ∨ isRefl A}
  one_mem' := Or.inl ⟨by simp, by simp⟩
  mul_mem' := by
    intro A B hA hB
    rcases hA with hAr | hAf <;> rcases hB with hBr | hBf
    · exact Or.inl (isRot_mul hAr hBr)
    · exact Or.inr (isRot_mul_isRefl_mem hAr hBf)
    · exact Or.inr (isRefl_mul_isRot_mem hAf hBr)
    · exact Or.inl (isRefl_mul_isRefl hAf hBf)
  inv_mem' := by
    intro A hA
    rcases hA with hAr | hAf
    · exact Or.inl (isRot_inv hAr)
    · exact Or.inr (isRefl_inv hAf)

private lemma center_le_MMod4Eq3 : Subgroup.center (SL2 F) ≤ MMod4Eq3 F := by
  intro A hA
  rcases (mem_center_sl2_iff A).mp hA with rfl | rfl
  · exact Or.inl ⟨by simp, by simp⟩
  · exact Or.inl ⟨by simp [negOne], by simp [negOne]⟩

end OddCharCase3Mod4Basic

variable {F : Type} [Field F] [Fintype F]

private lemma exists_isRefl (h2 : (2 : F) ≠ 0) : ∃ J : SL2 F, isRefl J := by
  obtain ⟨u, v, huv⟩ := exists_add_sq_eq h2 (-1 : F)
  refine ⟨mkSL2 u v v (-u) (by linear_combination -huv), ?_⟩
  exact ⟨by simp, by simp⟩

private lemma card_isRot (h2 : (2 : F) ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) :
    (Finset.univ.filter (fun A : SL2 F => isRot A)).card = Fintype.card F + 1 := by
  have h1u : ∀ u : F, 1 + u ^ 2 ≠ 0 := by
    intro u h0
    apply hnsq
    exact ⟨u, by linear_combination -h0⟩
  let S := Finset.univ.filter (fun A : SL2 F => isRot A)
  let f : {A : SL2 F // A ∈ S} → Option F := fun A =>
    if sl2Mat A.1 0 0 = -1 then none else some (sl2Mat A.1 1 0 / (1 + sl2Mat A.1 0 0))
  let g : Option F → {A : SL2 F // A ∈ S} := fun x =>
    match x with
    | none => ⟨negOne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isRot, negOne]⟩⟩
    | some u =>
      ⟨rotSL ((1 - u ^ 2) / (1 + u ^ 2)) (2 * u / (1 + u ^ 2)) (by
          field_simp [h1u u]; ring),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, isRot_rotSL _ _ _⟩⟩
  have hfg : Function.LeftInverse g f := by
    rintro ⟨A, hA⟩
    have hrot : isRot A := (Finset.mem_filter.mp hA).2
    have hsq := isRot_sq_add_sq hrot
    dsimp only [f]
    by_cases hneg : sl2Mat A 0 0 = -1
    · rw [if_pos hneg]
      apply Subtype.ext
      exact (isRot_eq_negOne_of_entry_neg_one hrot hneg).symm
    · rw [if_neg hneg]
      dsimp only [g]
      have ha1 : 1 + sl2Mat A 0 0 ≠ 0 := fun h => hneg (by linear_combination h)
      let u := sl2Mat A 1 0 / (1 + sl2Mat A 0 0)
      have hu_denom : 1 + u ^ 2 = 2 / (1 + sl2Mat A 0 0) := by
        dsimp [u]; field_simp [ha1]; linear_combination hsq
      have ha_eq : (1 - u ^ 2) / (1 + u ^ 2) = sl2Mat A 0 0 := by
        rw [hu_denom]; dsimp [u]; field_simp [h2, ha1]; linear_combination -hsq
      have hb_eq : 2 * u / (1 + u ^ 2) = sl2Mat A 1 0 := by
        rw [hu_denom]; dsimp [u]; field_simp [h2, ha1]
      apply Subtype.ext
      apply sl2_ext_entries
      · simpa [rotSL, u] using ha_eq
      · rw [hrot.2]; simpa [rotSL, u] using hb_eq
      · simpa [rotSL, u] using hb_eq
      · rw [← hrot.1]; simpa [rotSL, u] using ha_eq
  have hgf : Function.RightInverse g f := by
    rintro (_ | u)
    · simp [f, g, negOne]
    · have hne : (1 - u ^ 2) / (1 + u ^ 2) ≠ -1 := by
        intro h
        have h' : 1 - u ^ 2 = -(1 + u ^ 2) := by
          have := congrArg (· * (1 + u ^ 2)) h
          field_simp [h1u u] at this
          linear_combination this
        apply h2; linear_combination h'
      have hval : 2 * u / (1 + u ^ 2) / (1 + (1 - u ^ 2) / (1 + u ^ 2)) = u := by
        have hdenom : 1 + (1 - u ^ 2) / (1 + u ^ 2) = 2 / (1 + u ^ 2) := by
          field_simp [h1u u]; ring
        rw [hdenom]
        field_simp [h2, h1u u]
      have h00 : sl2Mat (g (some u)).1 0 0 = (1 - u ^ 2) / (1 + u ^ 2) := by simp [g, rotSL]
      have h10 : sl2Mat (g (some u)).1 1 0 = 2 * u / (1 + u ^ 2) := by simp [g, rotSL]
      change (if sl2Mat (g (some u)).1 0 0 = -1 then none
        else some (sl2Mat (g (some u)).1 1 0 / (1 + sl2Mat (g (some u)).1 0 0))) = some u
      rw [h00, h10, if_neg hne, hval]
  have hcard : S.card = Fintype.card (Option F) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨f, g, hfg, hgf⟩
  rw [hcard, Fintype.card_option]

private lemma card_MMod4Eq3 (h2 : (2 : F) ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) :
    Fintype.card (MMod4Eq3 F) = 2 * (Fintype.card F + 1) := by
  obtain ⟨J₀, hJ₀⟩ := exists_isRefl (F := F) h2
  have hJ₀_sq : J₀ * J₀ = negOne := isRefl_sq_eq_negOne hJ₀
  have hrefl_card : (Finset.univ.filter (fun A : SL2 F => isRefl A)).card =
      (Finset.univ.filter (fun A : SL2 F => isRot A)).card := by
    apply Finset.card_bij (fun A _ => J₀ * A)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact isRefl_mul_isRefl hJ₀ hA
    · intro A _ B _ hEq
      have := congrArg (fun M => negOne * (J₀ * M)) hEq
      simpa [← mul_assoc, hJ₀_sq, negOne_mul_negOne] using this
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨negOne * (J₀ * B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hJB : isRefl (J₀ * B) := isRefl_mul_isRot_mem hJ₀ hB
        have hneg : isRot (negOne : SL2 F) := ⟨by simp [negOne], by simp [negOne]⟩
        exact isRot_mul_isRefl_mem hneg hJB
      · rw [← mul_assoc, ← negOne_mul_comm J₀, mul_assoc, ← mul_assoc J₀ J₀ B, hJ₀_sq,
          ← mul_assoc, negOne_mul_negOne, one_mul]
  rw [Fintype.card_subtype]
  have hunion : Finset.univ.filter (fun A : SL2 F => A ∈ MMod4Eq3 F) =
      Finset.univ.filter (fun A : SL2 F => isRot A) ∪
      Finset.univ.filter (fun A : SL2 F => isRefl A) := by
    ext A; simp [MMod4Eq3]
  have hdisj : Disjoint
      (Finset.univ.filter (fun A : SL2 F => isRot A))
      (Finset.univ.filter (fun A : SL2 F => isRefl A)) := by
    rw [Finset.disjoint_left]
    intro A h1 h2'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
    exact not_both_rot_refl h2 A ⟨h1, h2'⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hrefl_card, card_isRot h2 hnsq]
  omega

private lemma two_mul_index_MMod4Eq3 (h2 : (2 : F) ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) :
    2 * (MMod4Eq3 F).index = Fintype.card F * (Fintype.card F - 1) := by
  have hlag := Subgroup.card_mul_index (MMod4Eq3 F)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_MMod4Eq3 h2 hnsq, card_sl2] at hlag
  have hqp : 0 < Fintype.card F + 1 := Nat.succ_pos _
  have hmul : (Fintype.card F + 1) * (2 * (MMod4Eq3 F).index) =
      (Fintype.card F + 1) * (Fintype.card F * (Fintype.card F - 1)) := by
    calc (Fintype.card F + 1) * (2 * (MMod4Eq3 F).index)
        = 2 * (Fintype.card F + 1) * (MMod4Eq3 F).index := by ring
      _ = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := hlag
      _ = (Fintype.card F + 1) * (Fintype.card F * (Fintype.card F - 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hqp hmul

/-- The quadratic character `η` on the rotation subgroup `U₁(F)`. -/
private noncomputable def etaRot (A : SL2 F) : ℂ :=
  if sl2Mat A 0 0 = -1 then 1 else legendre (2 * (1 + sl2Mat A 0 0))

private lemma etaRot_sq (A : SL2 F) : etaRot A * etaRot A = 1 := by
  simp only [etaRot, legendre]
  split_ifs <;> ring

private lemma etaRot_one : etaRot (1 : SL2 F) = 1 := by
  simp only [etaRot, sl2Mat_one, Matrix.one_apply_eq]
  split_ifs
  · rfl
  · exact if_pos ⟨2, by ring⟩

private lemma etaRot_inv {A : SL2 F} (hA : isRot A) : etaRot A⁻¹ = etaRot A := by
  simp only [etaRot, sl2Mat_inv, Matrix.of_apply, Matrix.cons_val_zero, ← hA.1]

private lemma etaRot_negOne_mul (h2 : (2 : F) ≠ 0) {A : SL2 F} (hA : isRot A) :
    etaRot (negOne * A) = etaRot A := by
  have h00 : sl2Mat (negOne * A) 0 0 = -sl2Mat A 0 0 := by simp
  by_cases ha_neg : sl2Mat A 0 0 = -1
  · have hAeq : A = negOne := isRot_eq_negOne_of_entry_neg_one hA ha_neg
    rw [hAeq, negOne_mul_negOne, etaRot_one]
    simp [etaRot, negOne]
  · by_cases ha_one : sl2Mat A 0 0 = 1
    · have hAeq : A = 1 := isRot_eq_one_of_entry_one hA ha_one
      rw [hAeq, mul_one, etaRot_one]
      simp [etaRot, negOne]
    · have hneg_ne : -sl2Mat A 0 0 ≠ -1 := fun h => ha_one (by linear_combination -h)
      simp only [etaRot, h00, if_neg hneg_ne, if_neg ha_neg]
      have h1a : 2 * (1 + sl2Mat A 0 0) ≠ 0 :=
        mul_ne_zero h2 (fun h => ha_neg (by linear_combination h))
      have h1na : 2 * (1 + -sl2Mat A 0 0) ≠ 0 :=
        mul_ne_zero h2 (fun h => ha_one (by linear_combination -h))
      have hprod : 2 * (1 + sl2Mat A 0 0) * (2 * (1 + -sl2Mat A 0 0)) =
          (2 * sl2Mat A 1 0) ^ 2 := by
        have hsq := isRot_sq_add_sq hA
        linear_combination -4 * hsq
      have hmul := legendre_mul h2 h1a h1na
      rw [hprod] at hmul
      have hleg_sq : legendre ((2 * sl2Mat A 1 0) ^ 2) = 1 := if_pos ⟨2 * sl2Mat A 1 0, sq _⟩
      rw [hleg_sq] at hmul
      have hlsq : legendre (2 * (1 + sl2Mat A 0 0)) * legendre (2 * (1 + sl2Mat A 0 0)) = 1 := by
        simp only [legendre]; split_ifs <;> ring
      grind

private lemma etaRot_mul (h2 : (2 : F) ≠ 0) {A B : SL2 F} (hA : isRot A) (hB : isRot B) :
    etaRot (A * B) = etaRot A * etaRot B := by
  by_cases ha_neg : sl2Mat A 0 0 = -1
  · have hAeq : A = negOne := isRot_eq_negOne_of_entry_neg_one hA ha_neg
    rw [hAeq, etaRot_negOne_mul h2 hB]
    simp [etaRot, negOne]
  · by_cases hb_neg : sl2Mat B 0 0 = -1
    · have hBeq : B = negOne := isRot_eq_negOne_of_entry_neg_one hB hb_neg
      rw [hBeq, ← negOne_mul_comm, etaRot_negOne_mul h2 hA]
      simp [etaRot, negOne]
    · by_cases hab_neg : sl2Mat (A * B) 0 0 = -1
      · have hABeq : A * B = negOne := isRot_eq_negOne_of_entry_neg_one (isRot_mul hA hB) hab_neg
        have hBeq : B = negOne * A⁻¹ := by
          calc B = A⁻¹ * (A * B) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
            _ = A⁻¹ * negOne := by rw [hABeq]
            _ = negOne * A⁻¹ := (negOne_mul_comm A⁻¹).symm
        rw [hABeq, hBeq, etaRot_negOne_mul h2 (isRot_inv hA), etaRot_inv hA, etaRot_sq]
        simp [etaRot, negOne]
      · simp only [etaRot, if_neg hab_neg, if_neg ha_neg, if_neg hb_neg]
        have hu1 : 2 * (1 + sl2Mat A 0 0) ≠ 0 :=
          mul_ne_zero h2 (fun h => ha_neg (by linear_combination h))
        have hu2 : 2 * (1 + sl2Mat B 0 0) ≠ 0 :=
          mul_ne_zero h2 (fun h => hb_neg (by linear_combination h))
        have hu3 : 2 * (1 + sl2Mat (A * B) 0 0) ≠ 0 :=
          mul_ne_zero h2 (fun h => hab_neg (by linear_combination h))
        have hAB00 : sl2Mat (A * B) 0 0 =
            sl2Mat A 0 0 * sl2Mat B 0 0 - sl2Mat A 1 0 * sl2Mat B 1 0 := by
          simp only [sl2Mat_mul, Matrix.mul_apply, Fin.sum_univ_two, hA.2]; ring
        have hsqA := isRot_sq_add_sq hA
        have hsqB := isRot_sq_add_sq hB
        have hprod : 2 * (1 + sl2Mat A 0 0) * (2 * (1 + sl2Mat B 0 0)) *
            (2 * (1 + sl2Mat (A * B) 0 0)) =
            (2 * ((1 + sl2Mat A 0 0) * (1 + sl2Mat B 0 0) - sl2Mat A 1 0 * sl2Mat B 1 0)) ^ 2 := by
          rw [hAB00]
          linear_combination -4 * (1 - sl2Mat B 0 0 ^ 2) * hsqA - 4 * sl2Mat A 1 0 ^ 2 * hsqB
        have hleg1 : legendre (2 * (1 + sl2Mat A 0 0) * (2 * (1 + sl2Mat B 0 0)) *
            (2 * (1 + sl2Mat (A * B) 0 0))) = 1 := by
          rw [hprod]; exact if_pos ⟨_, sq _⟩
        rw [legendre_mul h2 (mul_ne_zero hu1 hu2) hu3, legendre_mul h2 hu1 hu2] at hleg1
        have hsq1 : legendre (2 * (1 + sl2Mat A 0 0)) * legendre (2 * (1 + sl2Mat A 0 0)) = 1 := by
          simp only [legendre]; split_ifs <;> ring
        have hsq2 : legendre (2 * (1 + sl2Mat B 0 0)) * legendre (2 * (1 + sl2Mat B 0 0)) = 1 := by
          simp only [legendre]; split_ifs <;> ring
        linear_combination
          legendre (2 * (1 + sl2Mat A 0 0)) * legendre (2 * (1 + sl2Mat B 0 0)) * hleg1 -
          legendre (2 * (1 + sl2Mat (A * B) 0 0)) * legendre (2 * (1 + sl2Mat B 0 0)) ^ 2 * hsq1 -
          legendre (2 * (1 + sl2Mat (A * B) 0 0)) * hsq2

/-- Extend `etaRot` from `U₁(F)` to the full normalizer `MMod4Eq3 F` using any fixed reflection `J₀`. -/
private noncomputable def psiMod4Eq3 (h2 : (2 : F) ≠ 0) (J₀ : SL2 F) (hJ₀ : isRefl J₀) :
    MMod4Eq3 F →* ℂ where
  toFun m := if isRot m.1 then etaRot m.1 else etaRot (J₀ * m.1)
  map_one' := by
    have h1 : isRot (1 : SL2 F) := ⟨by simp, by simp⟩
    change (if isRot (1 : SL2 F) then etaRot (1 : SL2 F) else etaRot (J₀ * 1)) = 1
    rw [if_pos h1, etaRot_one]
  map_mul' := by
    intro a b
    have hJ₀_sq : J₀ * J₀ = negOne := isRefl_sq_eq_negOne hJ₀
    rcases a.2 with hAr | hAf <;> rcases b.2 with hBr | hBf
    · -- rot * rot
      have hab : isRot (a.1 * b.1) := isRot_mul hAr hBr
      change (if isRot (a.1 * b.1) then etaRot (a.1 * b.1) else etaRot (J₀ * (a.1 * b.1))) =
        (if isRot a.1 then etaRot a.1 else etaRot (J₀ * a.1)) *
        (if isRot b.1 then etaRot b.1 else etaRot (J₀ * b.1))
      rw [if_pos hab, if_pos hAr, if_pos hBr, etaRot_mul h2 hAr hBr]
    · -- rot * refl
      have hab : isRefl (a.1 * b.1) := isRot_mul_isRefl_mem hAr hBf
      have hnb : ¬ isRot b.1 := fun h => not_both_rot_refl h2 b.1 ⟨h, hBf⟩
      have hnab : ¬ isRot (a.1 * b.1) := fun h => not_both_rot_refl h2 (a.1 * b.1) ⟨h, hab⟩
      have hcomm : J₀ * (a.1 * b.1) = a.1⁻¹ * (J₀ * b.1) := by
        rw [← mul_assoc, isRefl_mul_isRot_eq hJ₀ hAr, mul_assoc]
      change (if isRot (a.1 * b.1) then etaRot (a.1 * b.1) else etaRot (J₀ * (a.1 * b.1))) =
        (if isRot a.1 then etaRot a.1 else etaRot (J₀ * a.1)) *
        (if isRot b.1 then etaRot b.1 else etaRot (J₀ * b.1))
      rw [if_neg hnab, if_pos hAr, if_neg hnb, hcomm,
        etaRot_mul h2 (isRot_inv hAr) (isRefl_mul_isRefl hJ₀ hBf), etaRot_inv hAr]
    · -- refl * rot
      have hab : isRefl (a.1 * b.1) := isRefl_mul_isRot_mem hAf hBr
      have hna : ¬ isRot a.1 := fun h => not_both_rot_refl h2 a.1 ⟨h, hAf⟩
      have hnab : ¬ isRot (a.1 * b.1) := fun h => not_both_rot_refl h2 (a.1 * b.1) ⟨h, hab⟩
      change (if isRot (a.1 * b.1) then etaRot (a.1 * b.1) else etaRot (J₀ * (a.1 * b.1))) =
        (if isRot a.1 then etaRot a.1 else etaRot (J₀ * a.1)) *
        (if isRot b.1 then etaRot b.1 else etaRot (J₀ * b.1))
      rw [if_neg hnab, if_neg hna, if_pos hBr, ← mul_assoc,
        etaRot_mul h2 (isRefl_mul_isRefl hJ₀ hAf) hBr]
    · -- refl * refl
      have hab : isRot (a.1 * b.1) := isRefl_mul_isRefl hAf hBf
      have hna : ¬ isRot a.1 := fun h => not_both_rot_refl h2 a.1 ⟨h, hAf⟩
      have hnb : ¬ isRot b.1 := fun h => not_both_rot_refl h2 b.1 ⟨h, hBf⟩
      have hJa : isRot (J₀ * a.1) := isRefl_mul_isRefl hJ₀ hAf
      have hJb : isRot (J₀ * b.1) := isRefl_mul_isRefl hJ₀ hBf
      have hab_eq : a.1 * b.1 = negOne * ((J₀ * a.1)⁻¹ * (J₀ * b.1)) := by
        have hstep1 : J₀ * (J₀ * a.1) = (J₀ * a.1)⁻¹ * J₀ := isRefl_mul_isRot_eq hJ₀ hJa
        have hstep2 : negOne * (J₀ * (J₀ * a.1)) = a.1 := by
          rw [← mul_assoc J₀ J₀ a.1, hJ₀_sq, ← mul_assoc, negOne_mul_negOne, one_mul]
        calc a.1 * b.1
            = negOne * (J₀ * (J₀ * a.1)) * b.1 := by rw [hstep2]
          _ = negOne * ((J₀ * a.1)⁻¹ * J₀) * b.1 := by rw [hstep1]
          _ = negOne * ((J₀ * a.1)⁻¹ * (J₀ * b.1)) := by simp [mul_assoc]
      change (if isRot (a.1 * b.1) then etaRot (a.1 * b.1) else etaRot (J₀ * (a.1 * b.1))) =
        (if isRot a.1 then etaRot a.1 else etaRot (J₀ * a.1)) *
        (if isRot b.1 then etaRot b.1 else etaRot (J₀ * b.1))
      rw [if_pos hab, if_neg hna, if_neg hnb, hab_eq,
        etaRot_negOne_mul h2 (isRot_mul (isRot_inv hJa) hJb),
        etaRot_mul h2 (isRot_inv hJa) hJb, etaRot_inv hJa]

private lemma sum_etaRot_eq_zero (h2 : (2 : F) ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) :
    ∑ A ∈ Finset.univ.filter (fun A : SL2 F => isRot A), etaRot A = 0 := by
  -- First show `∃ u : F, ¬ IsSquare (1 + u ^ 2)`
  have hex_u : ∃ u : F, ¬ IsSquare (1 + u ^ 2) := by
    by_contra hall
    push Not at hall
    have hall_nat : ∀ k : ℕ, IsSquare (k : F) := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨r, hr⟩ := ih
        rw [Nat.cast_add, Nat.cast_one, add_comm, hr, ← sq]
        exact hall r
    obtain ⟨n, hp, _⟩ := FiniteField.card F (ringChar F)
    have hpos : 1 ≤ ringChar F := hp.one_lt.le
    have hcast0 : ((ringChar F : ℕ) : F) = 0 := CharP.cast_eq_zero F (ringChar F)
    have hneg1 : (((ringChar F - 1 : ℕ) : F)) = -1 := by
      have hadd : ((ringChar F - 1 : ℕ) : F) + ((1 : ℕ) : F) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hpos, hcast0]
      rw [Nat.cast_one] at hadd
      linear_combination hadd
    apply hnsq
    rw [← hneg1]
    exact hall_nat (ringChar F - 1)
  obtain ⟨u, hu_nsq⟩ := hex_u
  have h1u : 1 + u ^ 2 ≠ 0 := by
    intro h0; apply hnsq; exact ⟨u, by linear_combination -h0⟩
  let U₀ : SL2 F := rotSL ((1 - u ^ 2) / (1 + u ^ 2)) (2 * u / (1 + u ^ 2)) (by
    field_simp [h1u]; ring)
  have hU₀_rot : isRot U₀ := isRot_rotSL _ _ _
  have hU₀_eta : etaRot U₀ = -1 := by
    have hne : sl2Mat U₀ 0 0 ≠ -1 := by
      simp only [U₀, rotSL, sl2Mat_mkSL2, Matrix.of_apply, Matrix.cons_val_zero]
      intro h
      have h' : 1 - u ^ 2 = -(1 + u ^ 2) := by
        have := congrArg (· * (1 + u ^ 2)) h
        field_simp [h1u] at this
        linear_combination this
      apply h2; linear_combination h'
    simp only [etaRot, if_neg hne]
    have hval : 2 * (1 + sl2Mat U₀ 0 0) = (2 * (1 + u ^ 2)⁻¹) ^ 2 * (1 + u ^ 2) := by
      simp only [U₀, rotSL, sl2Mat_mkSL2, Matrix.of_apply, Matrix.cons_val_zero]
      field_simp [h1u]; ring
    rw [hval, legendre_mul h2 (pow_ne_zero 2 (mul_ne_zero h2 (inv_ne_zero h1u))) h1u]
    have hsq1 : legendre ((2 * (1 + u ^ 2)⁻¹) ^ 2) = 1 := if_pos ⟨_, sq _⟩
    have hnsq1 : legendre (1 + u ^ 2) = -1 := if_neg hu_nsq
    rw [hsq1, hnsq1, one_mul]
  let S := Finset.univ.filter (fun A : SL2 F => isRot A)
  have hreindex : ∑ A ∈ S, etaRot (U₀ * A) = ∑ B ∈ S, etaRot B := by
    refine Finset.sum_bij (fun A _ => U₀ * A) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact isRot_mul hU₀_rot hA
    · intro A _ B _ hEq; exact mul_left_cancel hEq
    · intro B hB
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨U₀⁻¹ * B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isRot_mul (isRot_inv hU₀_rot) hB⟩, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
    · intro A _; rfl
  have hmul : ∑ A ∈ S, etaRot (U₀ * A) = -∑ A ∈ S, etaRot A := by
    calc ∑ A ∈ S, etaRot (U₀ * A)
        = ∑ A ∈ S, (-1 : ℂ) * etaRot A := by
          refine Finset.sum_congr rfl fun A hA => ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hA
          rw [etaRot_mul h2 hU₀_rot hA, hU₀_eta]
      _ = -∑ A ∈ S, etaRot A := by rw [← Finset.mul_sum]; ring
  have hS : ∑ A ∈ S, etaRot A = -∑ A ∈ S, etaRot A := hreindex.symm.trans hmul
  linear_combination hS / 2

/-- Every matrix in `SL(2, F)` with non-split trace `t` (`t^2 - 4` non-square, `4 - t^2 = (2b)^2`)
is conjugate in `SL(2, F)` to the rotation `rotSL (t/2) b`. -/
private lemma sl2_conj_rot_of_nonsplit (h2 : (2 : F) ≠ 0) (A : SL2 F) (b : F) (hb : b ≠ 0)
    (hb2 : (trSL2 A / 2) ^ 2 + b ^ 2 = 1) (hnsq : ¬ IsSquare (trSL2 A ^ 2 - 4)) :
    ∃ P : SL2 F, P * A * P⁻¹ = rotSL (trSL2 A / 2) b hb2 := by
  let a : F := trSL2 A / 2
  let z : F := sl2Mat A 1 0
  have hdetA := sl2_det A
  have htrA := trSL2_eq A
  have hz : z ≠ 0 := by
    intro hz0
    apply hnsq
    refine ⟨sl2Mat A 0 0 - sl2Mat A 1 1, ?_⟩
    dsimp [z] at hz0
    rw [hz0] at hdetA
    rw [htrA]
    linear_combination 4 * hdetA
  obtain ⟨X, Y, hXY⟩ := exists_add_sq_eq h2 (4 * z * b)
  let v₁ : F := Y / (2 * b)
  let v₀ : F := (X - (sl2Mat A 1 1 - sl2Mat A 0 0) * v₁) / (2 * z)
  let w₀ : F := (sl2Mat A 0 0 * v₀ + sl2Mat A 0 1 * v₁ - a * v₀) / b
  let w₁ : F := (sl2Mat A 1 0 * v₀ + sl2Mat A 1 1 * v₁ - a * v₁) / b
  have hdetQ : v₀ * w₁ - w₀ * v₁ = 1 := by
    dsimp only [v₀, v₁, w₀, w₁, a, z]
    field_simp [h2, hb, hz]
    grind
  let Q : SL2 F := mkSL2 v₀ w₀ v₁ w₁ hdetQ
  have hAQ : A * Q = Q * rotSL a b hb2 := by
    apply sl2_ext_entries <;>
      simp only [sl2Mat_mul, Matrix.mul_apply, Fin.sum_univ_two, Q, rotSL, sl2Mat_mkSL2,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      dsimp only [v₀, v₁, w₀, w₁, a, z] <;>
      field_simp [h2, hb, hz] <;>
      grind
  refine ⟨Q⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, hAQ, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Case 3 (`q ≡ 3 mod 4`): no irreducible representation of `PSL(2, F)` has `ν₂ = -1`. -/
private lemma psl2_ne_neg_one_odd_not_sq_neg_one (h2 : (2 : F) ≠ 0) (hnsq : ¬ IsSquare (-1 : F))
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (PSL F) V) :
    fsIndicator ρ ≠ -1 := by
  obtain ⟨J₀, hJ₀⟩ := exists_isRefl (F := F) h2
  have hJ₀_sq : J₀ * J₀ = negOne := isRefl_sq_eq_negOne hJ₀
  let ψ : MMod4Eq3 F →* ℂ := psiMod4Eq3 h2 J₀ hJ₀
  refine psl2_ne_neg_one_of_odd_trace_model h2 (MMod4Eq3 F) center_le_MMod4Eq3 ψ ?_ ?_ ?_ ?_ ?_ ρ
  · -- `ψ (-1) = 1`
    have hneg_rot : isRot (negOne : SL2 F) := ⟨by simp [negOne], by simp [negOne]⟩
    change (if isRot (negOne : SL2 F) then etaRot negOne else etaRot (J₀ * negOne)) = 1
    rw [if_pos hneg_rot]
    simp [etaRot, negOne]
  · -- `#{tr = 0} = 2 * M.index`
    rw [card_sl2_trace_eq 0, two_mul_index_MMod4Eq3 h2 hnsq]
    have hroots : Finset.univ.filter (fun x : F => x ^ 2 - 0 * x + 1 = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hnsq
      exact ⟨x, by linear_combination -hx⟩
    rw [hroots, Finset.card_empty, zero_mul, add_zero]
  · -- `hno_unip`: no non-central element of `M` has trace `±2`
    intro m hm1 hmn1
    rcases m.2 with hmr | hmf
    · have htr : trSL2 m.1 = 2 * sl2Mat m.1 0 0 := by
        rw [trSL2_eq, ← hmr.1]; ring
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [htr] at h
        have ha1 : sl2Mat m.1 0 0 = 1 := by
          have : 2 * (sl2Mat m.1 0 0 - 1) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
        exact hm1 (isRot_eq_one_of_entry_one hmr ha1)
      · rw [htr] at h
        have ha1 : sl2Mat m.1 0 0 = -1 := by
          have : 2 * (sl2Mat m.1 0 0 + 1) = 0 := by linear_combination h
          have h0 := (mul_eq_zero.mp this).resolve_left h2
          linear_combination h0
        exact hmn1 (isRot_eq_negOne_of_entry_neg_one hmr ha1)
    · have htr : trSL2 m.1 = 0 := by rw [trSL2_eq, hmf.1]; ring
      rw [htr]
      exact ⟨Ne.symm h2, Ne.symm (neg_ne_zero.mpr h2)⟩
  · -- `hno_nonsq`: no element of `M` has trace `t` with `¬ IsSquare (4 - t^2)`
    intro t _ _ hnsq4 m htr
    rcases m.2 with hmr | hmf
    · have ht_eq : t = 2 * sl2Mat m.1 0 0 := by
        rw [← htr, trSL2_eq, ← hmr.1]; ring
      have hsq := isRot_sq_add_sq hmr
      apply hnsq4
      refine ⟨2 * sl2Mat m.1 1 0, ?_⟩
      rw [ht_eq]; linear_combination -4 * hsq
    · have ht0 : t = 0 := by rw [← htr, trSL2_eq, hmf.1]; ring
      apply hnsq4
      rw [ht0]
      exact ⟨2, by ring⟩
  · -- `hmatch`: trace-by-trace identity for `t ≠ ±2`, `IsSquare (4 - t^2)`
    intro f hf_conj _ t ht2 htm2 hsq4
    have h4mt2_ne : 4 - t ^ 2 ≠ 0 := by
      intro h0
      have hfact : (2 - t) * (2 + t) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfact with h | h
      · exact ht2 (by linear_combination -h)
      · exact htm2 (by linear_combination h)
    have hnsq_t2m4 : ¬ IsSquare (t ^ 2 - 4) := by
      have hprod : (-1 : F) * (4 - t ^ 2) = t ^ 2 - 4 := by ring
      rw [← hprod, isSquare_mul_iff h2 (neg_ne_zero.mpr one_ne_zero) h4mt2_ne]
      intro hiff
      exact hnsq (hiff.mpr hsq4)
    obtain ⟨w, hw⟩ := hsq4
    let a : F := t / 2
    let b : F := w / 2
    have ha2b2 : a ^ 2 + b ^ 2 = 1 := by
      dsimp [a, b]; field_simp [h2]; linear_combination -hw
    have ha2nb2 : a ^ 2 + (-b) ^ 2 = 1 := by linear_combination ha2b2
    have hb0 : b ≠ 0 := by
      intro h0
      have hw0 : w = 0 := by
        have := congrArg (· * 2) h0
        dsimp [b] at this
        field_simp [h2] at this
        simpa using this
      apply h4mt2_ne
      rw [hw, hw0, mul_zero]
    have hb_ne_neg : b ≠ -b := by
      intro h; apply h2
      have : 2 * b = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_right hb0
    have hconj_val : ∀ A : SL2 F, trSL2 A = t → f A = f (rotSL a b ha2b2) := by
      intro A htrA
      have ha2b2' : (trSL2 A / 2) ^ 2 + b ^ 2 = 1 := by rw [htrA]; exact ha2b2
      have hnsq' : ¬ IsSquare (trSL2 A ^ 2 - 4) := by rw [htrA]; exact hnsq_t2m4
      obtain ⟨P, hP⟩ := sl2_conj_rot_of_nonsplit h2 A b hb0 ha2b2' hnsq'
      have hrot_eq : rotSL (trSL2 A / 2) b ha2b2' = rotSL a b ha2b2 := by
        apply sl2_ext_entries <;> simp [rotSL, a, htrA]
      rw [hrot_eq] at hP
      rw [← hP, hf_conj]
    -- Count `{A : SL2 F | trSL2 A = t}`
    have hcard_tr : (Finset.univ.filter (fun A : SL2 F => trSL2 A = t)).card =
        2 * (MMod4Eq3 F).index := by
      rw [card_sl2_trace_eq t, two_mul_index_MMod4Eq3 h2 hnsq]
      have hroots : Finset.univ.filter (fun x : F => x ^ 2 - t * x + 1 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        apply hnsq_t2m4
        exact ⟨2 * x - t, by linear_combination -4 * hx⟩
      rw [hroots, Finset.card_empty, zero_mul, add_zero]
    -- Compute LHS
    have hlhs : legendre (t + 2) * ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t), f A =
        legendre (t + 2) * (2 * ((MMod4Eq3 F).index : ℂ)) * f (rotSL a b ha2b2) := by
      have hsum_eq : ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t), f A =
          (2 * ((MMod4Eq3 F).index : ℂ)) * f (rotSL a b ha2b2) := by
        calc ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t), f A
            = ∑ A ∈ Finset.univ.filter (fun A : SL2 F => trSL2 A = t), f (rotSL a b ha2b2) := by
              refine Finset.sum_congr rfl fun A hA => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
              exact hconj_val A hA
          _ = ((Finset.univ.filter (fun A : SL2 F => trSL2 A = t)).card : ℂ) * f (rotSL a b ha2b2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (2 * ((MMod4Eq3 F).index : ℂ)) * f (rotSL a b ha2b2) := by
              rw [hcard_tr]; push_cast; ring
      rw [hsum_eq]; ring
    rw [hlhs]
    -- Compute RHS by splitting `M ∩ {tr = t}` into rotations (`{R₁, R₂}`) and reflections
    let R₁ : MMod4Eq3 F := ⟨rotSL a b ha2b2, Or.inl (isRot_rotSL a b ha2b2)⟩
    let R₂ : MMod4Eq3 F := ⟨rotSL a (-b) ha2nb2, Or.inl (isRot_rotSL a (-b) ha2nb2)⟩
    have hR_ne : R₁ ≠ R₂ := by
      intro h
      have h10 := congrArg (fun m : MMod4Eq3 F => sl2Mat m.1 1 0) h
      simp [R₁, R₂, rotSL] at h10
      exact hb_ne_neg h10
    have hR_rot : Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t ∧ isRot m.1) =
        {R₁, R₂} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨htr, hmr⟩
        have h00 : sl2Mat m.1 0 0 = a := by
          have h2m : 2 * sl2Mat m.1 0 0 = t := by rw [← htr, trSL2_eq, ← hmr.1]; ring
          dsimp [a]; field_simp [h2]; rw [mul_comm]; exact h2m
        have hb_sq : sl2Mat m.1 1 0 ^ 2 = b ^ 2 := by
          have hsq := isRot_sq_add_sq hmr
          rw [h00] at hsq
          linear_combination hsq - ha2b2
        have hfact : (sl2Mat m.1 1 0 - b) * (sl2Mat m.1 1 0 + b) = 0 := by
          linear_combination hb_sq
        rcases mul_eq_zero.mp hfact with h | h
        · left
          have h10 : sl2Mat m.1 1 0 = b := sub_eq_zero.mp h
          apply Subtype.ext; apply sl2_ext_entries <;>
            simp [R₁, rotSL, h00, h10, ← hmr.1, hmr.2]
        · right
          have h10 : sl2Mat m.1 1 0 = -b := by linear_combination h
          apply Subtype.ext; apply sl2_ext_entries <;>
            simp [R₂, rotSL, h00, h10, ← hmr.1, hmr.2]
      · rintro (rfl | rfl)
        · refine ⟨?_, isRot_rotSL a b ha2b2⟩
          rw [trSL2_eq]; simp only [R₁, rotSL, sl2Mat_mkSL2, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, a]; field_simp [h2]; ring
        · refine ⟨?_, isRot_rotSL a (-b) ha2nb2⟩
          rw [trSL2_eq]; simp only [R₂, rotSL, sl2Mat_mkSL2, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, a]; field_simp [h2]; ring
    have hsplit_M : Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t) =
        Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t ∧ isRot m.1) ∪
        Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t ∧ isRefl m.1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro htr
        rcases m.2 with hmr | hmf
        · exact Or.inl ⟨htr, hmr⟩
        · exact Or.inr ⟨htr, hmf⟩
      · rintro (⟨htr, _⟩ | ⟨htr, _⟩) <;> exact htr
    have hdisj_M : Disjoint
        (Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t ∧ isRot m.1))
        (Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t ∧ isRefl m.1)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
      exact not_both_rot_refl h2 m.1 ⟨h1.2, h2'.2⟩
    rw [hsplit_M, Finset.sum_union hdisj_M, hR_rot, Finset.sum_pair hR_ne]
    -- Value of rotation pair `{R₁, R₂}`
    have ha_ne_neg1 : a ≠ -1 := by
      intro h; apply htm2
      have := congrArg (· * 2) h
      dsimp [a] at this
      field_simp [h2] at this
      linear_combination this
    have h2_1a : 2 * (1 + a) = t + 2 := by
      dsimp [a]; field_simp [h2]; ring
    have hR1_psi : ψ R₁ = legendre (t + 2) := by
      change (if isRot R₁.1 then etaRot R₁.1 else etaRot (J₀ * R₁.1)) = legendre (t + 2)
      rw [if_pos (isRot_rotSL a b ha2b2)]
      simp only [etaRot, R₁, rotSL, sl2Mat_mkSL2, Matrix.of_apply, Matrix.cons_val_zero,
        if_neg ha_ne_neg1, h2_1a]
    have hR2_psi : ψ R₂ = legendre (t + 2) := by
      change (if isRot R₂.1 then etaRot R₂.1 else etaRot (J₀ * R₂.1)) = legendre (t + 2)
      rw [if_pos (isRot_rotSL a (-b) ha2nb2)]
      simp only [etaRot, R₂, rotSL, sl2Mat_mkSL2, Matrix.of_apply, Matrix.cons_val_zero,
        if_neg ha_ne_neg1, h2_1a]
    have hR1_f : f R₁.1 = f (rotSL a b ha2b2) := rfl
    have hR2_f : f R₂.1 = f (rotSL a b ha2b2) := hconj_val R₂.1 (by
      rw [trSL2_eq]; simp only [R₂, rotSL, sl2Mat_mkSL2, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, a]; field_simp [h2]; ring)
    -- Reflection sum is ALWAYS 0 (empty if `t ≠ 0`, `∑_{isRot} etaRot = 0` if `t = 0`)
    have hrefl_zero : ∑ m ∈ Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t ∧ isRefl m.1),
        ψ m * f m.1 = 0 := by
      by_cases ht0 : t = 0
      · have hconst : ∀ m ∈ Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t ∧ isRefl m.1),
            ψ m * f m.1 = ψ m * f (rotSL a b ha2b2) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rw [hconj_val m.1 hm.1]
        rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
        have hsum_eta : ∑ m ∈ Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t ∧ isRefl m.1),
            ψ m = ∑ A ∈ Finset.univ.filter (fun A : SL2 F => isRot A), etaRot A := by
          refine Finset.sum_bij (fun m _ => J₀ * m.1) ?_ ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact isRefl_mul_isRefl hJ₀ hm.2
          · intro m₁ _ m₂ _ hEq
            apply Subtype.ext
            have := congrArg (fun M => negOne * (J₀ * M)) hEq
            simpa [← mul_assoc, hJ₀_sq, negOne_mul_negOne] using this
          · intro A hA
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
            have hJA_refl : isRefl (negOne * (J₀ * A)) :=
              isRot_mul_isRefl_mem ⟨by simp [negOne], by simp [negOne]⟩
                (isRefl_mul_isRot_mem hJ₀ hA)
            let mA : MMod4Eq3 F := ⟨negOne * (J₀ * A), Or.inr hJA_refl⟩
            refine ⟨mA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hJA_refl⟩, ?_⟩
            · rw [ht0, trSL2_eq, hJA_refl.1]; ring
            · change J₀ * (negOne * (J₀ * A)) = A
              rw [← mul_assoc, ← negOne_mul_comm J₀, mul_assoc, ← mul_assoc J₀ J₀ A, hJ₀_sq,
                ← mul_assoc, negOne_mul_negOne, one_mul]
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            have hnm : ¬ isRot m.1 := fun h => not_both_rot_refl h2 m.1 ⟨h, hm.2⟩
            change (if isRot m.1 then etaRot m.1 else etaRot (J₀ * m.1)) = etaRot (J₀ * m.1)
            rw [if_neg hnm]
        rw [hsum_eta, sum_etaRot_eq_zero h2 hnsq, zero_mul]
      · have hempty : Finset.univ.filter (fun m : MMod4Eq3 F => trSL2 m.1 = t ∧ isRefl m.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro m _ ⟨htr, hmf⟩
          apply ht0
          rw [← htr, trSL2_eq, hmf.1]; ring
        rw [hempty, Finset.sum_empty]
    rw [hR1_psi, hR2_psi, hR1_f, hR2_f, hrefl_zero]
    ring

end OddCharCase3Mod4

end MO372068

/-! ## Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_372068.main := by
  intro p _ n hn V _ _ _ ρ _
  have : NeZero n := ⟨by omega⟩
  have : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  by_cases h2 : (2 : GaloisField p n) = 0
  · exact MO372068.psl2_ne_neg_one_char2 h2 ρ
  · by_cases hsq : IsSquare (-1 : GaloisField p n)
    · exact MO372068.psl2_ne_neg_one_odd_sq_neg_one h2 hsq ρ
    · exact MO372068.psl2_ne_neg_one_odd_not_sq_neg_one h2 hsq ρ
