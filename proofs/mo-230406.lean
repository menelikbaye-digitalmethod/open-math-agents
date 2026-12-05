import OMAStatements.S_mo_230406
import Mathlib

namespace OMA.P_mo_230406

open OMA.S_mo_230406 Matrix
open scoped commutatorElement

variable {R : Type*} [CommRing R]

/-- first family: multiplication by `a + b sqrt ε` -/
def MM (ε a b : R) : Matrix (Fin 2) (Fin 2) R := !![a, b * ε; b, a]

/-- second family -/
def NN (ε a b : R) : Matrix (Fin 2) (Fin 2) R := !![a, b * ε; -b, -a]

/-- the claimed shape of a commutator -/
def CC (ε a b u : R) : Matrix (Fin 2) (Fin 2) R :=
  !![u * (a ^ 2 + ε * b ^ 2), u * (2 * a * b) * ε;
     u * (2 * a * b), u * (a ^ 2 + ε * b ^ 2)]

lemma CC_eq (ε a b u : R) : CC ε a b u = u • MM ε (a ^ 2 + ε * b ^ 2) (2 * a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM, CC] <;> ring

lemma MM_mul_MM (ε a b x y : R) :
    MM ε a b * MM ε x y = MM ε (a * x + ε * b * y) (a * y + b * x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma MM_mul_NN (ε a b x y : R) :
    MM ε a b * NN ε x y = NN ε (a * x - ε * b * y) (a * y - b * x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM, NN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma NN_mul_MM (ε a b x y : R) :
    NN ε a b * MM ε x y = NN ε (a * x + ε * b * y) (a * y + b * x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM, NN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma NN_mul_NN (ε a b x y : R) :
    NN ε a b * NN ε x y = MM ε (a * x - ε * b * y) (a * y - b * x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM, NN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma MM_one (ε : R) : MM ε 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM]

lemma MM_unit (ε a b u : R) (h : (a ^ 2 - ε * b ^ 2) * u = 1) :
    MM ε (a * (a * u) - ε * b * (b * u)) (a * (b * u) - b * (a * u)) = 1 := by
  rw [← MM_one ε]
  congr 1
  · linear_combination h
  · ring

lemma pure_MM (ε a b x y : R) :
    CC ε 1 0 1 * MM ε x y * MM ε a b = MM ε a b * MM ε x y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM, CC, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma pure_MN (ε a b x y : R) :
    MM ε (a ^ 2 + ε * b ^ 2) (2 * a * b) * NN ε x y * MM ε a b =
      (a ^ 2 - ε * b ^ 2) • (MM ε a b * NN ε x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM, NN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma pure_NM (ε a b x y : R) :
    MM ε (x ^ 2 + ε * (-y) ^ 2) (2 * x * (-y)) * MM ε x y * NN ε a b =
      (x ^ 2 - ε * (-y) ^ 2) • (NN ε a b * MM ε x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM, NN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma pure_NN (ε a b x y : R) :
    MM ε ((a * x - ε * b * y) ^ 2 + ε * (a * y - b * x) ^ 2)
        (2 * (a * x - ε * b * y) * (a * y - b * x)) * NN ε x y * NN ε a b =
      ((a ^ 2 - ε * b ^ 2) * (x ^ 2 - ε * y ^ 2)) • (NN ε a b * NN ε x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM, NN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma case_gen (ε A B u d : R) (X Y : Matrix (Fin 2) (Fin 2) R)
    (hp : MM ε (A ^ 2 + ε * B ^ 2) (2 * A * B) * X * Y = d • (Y * X)) (hu : u * d = 1) :
    CC ε A B u * X * Y = Y * X := by
  rw [CC_eq, Matrix.smul_mul, Matrix.smul_mul, hp, smul_smul, hu, one_smul]

lemma CC_mul (ε a b u x y v : R) :
    CC ε a b u * CC ε x y v = CC ε (a * x + ε * b * y) (a * y + b * x) (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CC, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma CC_inv (ε a b u : R) (h : (a ^ 2 - ε * b ^ 2) * u = 1) :
    CC ε a b u * CC ε a (-b) u = 1 := by
  rw [CC_mul, ← MM_one ε, CC_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MM] <;>
    first
      | ring1
      | linear_combination ((a ^ 2 - ε * b ^ 2) * u + 1) * h

lemma comm_val (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) R) (c : Matrix (Fin 2) (Fin 2) R)
    (h : c * g₂.val * g₁.val = g₁.val * g₂.val) :
    (⁅g₁, g₂⁆ : Matrix.GeneralLinearGroup (Fin 2) R).val = c := by
  have e : ⁅g₁, g₂⁆ * (g₂ * g₁) = g₁ * g₂ := by
    rw [commutatorElement_def]; group
  have e' : (⁅g₁, g₂⁆ : Matrix.GeneralLinearGroup (Fin 2) R).val * (g₂.val * g₁.val) =
      g₁.val * g₂.val := congrArg Units.val e
  calc (⁅g₁, g₂⁆ : Matrix.GeneralLinearGroup (Fin 2) R).val
      = (⁅g₁, g₂⁆ : Matrix.GeneralLinearGroup (Fin 2) R).val *
          ((g₂ * g₁).val * (g₂ * g₁)⁻¹.val) := by rw [Units.mul_inv, mul_one]
    _ = ((⁅g₁, g₂⁆ : Matrix.GeneralLinearGroup (Fin 2) R).val * (g₂.val * g₁.val)) *
          (g₂ * g₁)⁻¹.val := by simp only [Units.val_mul, mul_assoc]
    _ = (c * (g₂.val * g₁.val)) * (g₂ * g₁)⁻¹.val := by rw [e', ← mul_assoc c, h]
    _ = c := by rw [← Units.val_mul, mul_assoc, Units.mul_inv, mul_one]

lemma inv_val (g : Matrix.GeneralLinearGroup (Fin 2) R) (X : Matrix (Fin 2) (Fin 2) R)
    (h : g.val * X = 1) : g⁻¹.val = X := by
  calc g⁻¹.val = g⁻¹.val * (g.val * X) := by rw [h, mul_one]
    _ = X := by rw [← mul_assoc, Units.inv_mul, one_mul]

lemma unit_M (g : Matrix.GeneralLinearGroup (Fin 2) R) (ε a b : R) (h : g.val = MM ε a b) :
    ∃ u, (a ^ 2 - ε * b ^ 2) * u = 1 := by
  have hd : IsUnit (g.val).det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  rw [h, MM, Matrix.det_fin_two_of] at hd
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 hd
  exact ⟨u, by linear_combination hu⟩

lemma unit_N (g : Matrix.GeneralLinearGroup (Fin 2) R) (ε a b : R) (h : g.val = NN ε a b) :
    ∃ u, (a ^ 2 - ε * b ^ 2) * u = 1 := by
  have hd : IsUnit (g.val).det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  rw [h, NN, Matrix.det_fin_two_of] at hd
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 hd
  exact ⟨-u, by linear_combination hu⟩

/-- membership in one of the two families -/
def InS (ε : R) (g : Matrix.GeneralLinearGroup (Fin 2) R) : Prop :=
  ∃ a b : R, g.val = MM ε a b ∨ g.val = NN ε a b

/-- the claimed description of the commutator subgroup -/
def InK (ε : R) (g : Matrix.GeneralLinearGroup (Fin 2) R) : Prop :=
  ∃ a b u : R, (a ^ 2 - ε * b ^ 2) * u = 1 ∧ g.val = CC ε a b u

lemma H_sub (ε : R) (g : Matrix.GeneralLinearGroup (Fin 2) R) (hg : g ∈ H ε) : InS ε g := by
  unfold H at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, 0, Or.inl (by rw [MM_one]; rfl)⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, b, h1 | h1⟩ := ihx <;> obtain ⟨c, d, h2 | h2⟩ := ihy
    · exact ⟨_, _, Or.inl (by rw [Units.val_mul, h1, h2, MM_mul_MM])⟩
    · exact ⟨_, _, Or.inr (by rw [Units.val_mul, h1, h2, MM_mul_NN])⟩
    · exact ⟨_, _, Or.inr (by rw [Units.val_mul, h1, h2, NN_mul_MM])⟩
    · exact ⟨_, _, Or.inl (by rw [Units.val_mul, h1, h2, NN_mul_NN])⟩
  | inv x _ ih =>
    obtain ⟨a, b, h1 | h1⟩ := ih
    · obtain ⟨u, hu⟩ := unit_M x ε a b h1
      refine ⟨a * u, -(b * u), Or.inl (inv_val x _ ?_)⟩
      rw [h1, MM_mul_MM, ← MM_one ε]
      congr 1
      · linear_combination hu
      · ring
    · obtain ⟨u, hu⟩ := unit_N x ε a b h1
      refine ⟨a * u, b * u, Or.inr (inv_val x _ ?_)⟩
      rw [h1, NN_mul_NN]
      exact MM_unit ε a b u hu

lemma comm_InK (ε : R) (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) R)
    (h₁ : InS ε g₁) (h₂ : InS ε g₂) : InK ε ⁅g₁, g₂⁆ := by
  obtain ⟨a, b, h1 | h1⟩ := h₁ <;> obtain ⟨x, y, h2 | h2⟩ := h₂
  · refine ⟨1, 0, 1, by ring, comm_val g₁ g₂ _ ?_⟩
    rw [h1, h2, pure_MM]
  · obtain ⟨u, hu⟩ := unit_M g₁ ε a b h1
    refine ⟨a, b, u, hu, comm_val g₁ g₂ _ ?_⟩
    rw [h1, h2]
    exact case_gen ε a b u _ _ _ (pure_MN ε a b x y) (by linear_combination hu)
  · obtain ⟨u, hu⟩ := unit_M g₂ ε x y h2
    refine ⟨x, -y, u, by linear_combination hu, comm_val g₁ g₂ _ ?_⟩
    rw [h1, h2]
    exact case_gen ε x (-y) u _ _ _ (pure_NM ε a b x y) (by linear_combination hu)
  · obtain ⟨u, hu⟩ := unit_N g₁ ε a b h1
    obtain ⟨v, hv⟩ := unit_N g₂ ε x y h2
    refine ⟨a * x - ε * b * y, a * y - b * x, u * v, ?_, comm_val g₁ g₂ _ ?_⟩
    · linear_combination ((x ^ 2 - ε * y ^ 2) * v) * hu + hv
    · rw [h1, h2]
      exact case_gen ε _ _ (u * v) _ _ _ (pure_NN ε a b x y)
        (by linear_combination ((x ^ 2 - ε * y ^ 2) * v) * hu + hv)

lemma K_of_comm (ε : R) (g : Matrix.GeneralLinearGroup (Fin 2) R) (hg : g ∈ ⁅H ε, H ε⁆) :
    InK ε g := by
  rw [Subgroup.commutator_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hx
    exact comm_InK ε g₁ g₂ (H_sub ε g₁ hg₁) (H_sub ε g₂ hg₂)
  | one => exact ⟨1, 0, 1, by ring, by rw [CC_eq, MM, one_smul]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, b, u, hu, h1⟩ := ihx
    obtain ⟨c, d, v, hv, h2⟩ := ihy
    refine ⟨_, _, u * v, ?_, by rw [Units.val_mul, h1, h2, CC_mul]⟩
    linear_combination ((c ^ 2 - ε * d ^ 2) * v) * hu + hv
  | inv x _ ih =>
    obtain ⟨a, b, u, hu, h1⟩ := ih
    refine ⟨a, -b, u, by linear_combination hu, inv_val x _ ?_⟩
    rw [h1, CC_inv ε a b u hu]

lemma comm_of_K (ε : R) (g : Matrix.GeneralLinearGroup (Fin 2) R) (hg : InK ε g) :
    g ∈ ⁅H ε, H ε⁆ := by
  obtain ⟨a, b, u, hu, hg⟩ := hg
  let t : Matrix.GeneralLinearGroup (Fin 2) R :=
    ⟨MM ε a b, MM ε (a * u) (-(b * u)),
      by
        rw [MM_mul_MM, ← MM_one ε]
        congr 1
        · linear_combination hu
        · ring,
      by
        rw [MM_mul_MM, ← MM_one ε]
        congr 1
        · linear_combination hu
        · ring⟩
  let s : Matrix.GeneralLinearGroup (Fin 2) R :=
    ⟨NN ε 1 0, NN ε 1 0,
      by rw [NN_mul_NN, ← MM_one ε]; congr 1 <;> ring,
      by rw [NN_mul_NN, ← MM_one ε]; congr 1 <;> ring⟩
  have ht : t ∈ H ε := Subgroup.subset_closure ⟨a, b, Or.inl rfl⟩
  have hs : s ∈ H ε := Subgroup.subset_closure ⟨1, 0, Or.inr rfl⟩
  have hc : (⁅t, s⁆ : Matrix.GeneralLinearGroup (Fin 2) R).val = g.val := by
    refine comm_val t s _ ?_
    rw [hg]
    exact case_gen ε a b u _ _ _ (pure_MN ε a b 1 0) (by linear_combination hu)
  have : g = ⁅t, s⁆ := Units.ext hc.symm
  rw [this]
  exact Subgroup.commutator_mem_commutator ht hs

end OMA.P_mo_230406

open OMA.S_mo_230406 OMA.P_mo_230406 in
theorem OMA.solution : type_of% @OMA.S_mo_230406.main := by
  intro p n _ ε g
  exact ⟨fun h => K_of_comm ε g h, fun h => comm_of_K ε g h⟩
