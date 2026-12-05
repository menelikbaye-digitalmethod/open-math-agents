import OMAStatements.S_mo_144258
import Mathlib

namespace MO144258

open Matrix OMA.S_mo_144258

abbrev O := PowerSeries ℂ

noncomputable def c : ℂ →+* O := algebraMap ℂ O

lemma c_inj {a b : ℂ} (h : c a = c b) : a = b := c.injective h

noncomputable def D (a : ℂ) : Matrix (Fin 2) (Fin 2) O := diagonal ![c a, c a⁻¹]

lemma D_det {a : ℂ} (ha : a ≠ 0) : (D a).det = 1 := by
  simp [D, det_diagonal, Fin.prod_univ_two, ← map_mul, mul_inv_cancel₀ ha]

lemma D_RS (a : ℂ) (h : (a + a⁻¹) ^ 2 - 4 ≠ 0) (ha : a ≠ 0) : RS (D a) := by
  unfold RS
  rw [D_det ha]
  intro h0
  apply h
  apply c_inj
  rw [map_zero, ← h0]
  simp [D, trace_diagonal, Fin.sum_univ_two, c, map_ofNat]

lemma no_conj {a b : ℂ} (h : ∀ i j : Fin 2, ![a, a⁻¹] j ≠ ![b, b⁻¹] i)
    (P : Matrix (Fin 2) (Fin 2) O) (hP : P * D a = D b * P) : P = 0 := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun hP i) j
  simp only [D, mul_diagonal, diagonal_mul] at this
  have hne : ![c a, c a⁻¹] j - ![c b, c b⁻¹] i ≠ 0 := by
    intro h0
    apply h i j
    apply c_inj
    fin_cases i <;> fin_cases j <;> simpa [sub_eq_zero] using h0
  have : P i j * (![c a, c a⁻¹] j - ![c b, c b⁻¹] i) = 0 := by
    rw [mul_sub, this]; ring
  simpa [hne] using this

noncomputable def σ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) O := fromBlocks 0 1 1 0

lemma σσ : σ * σ = 1 := by
  simp [σ, fromBlocks_multiply, ← fromBlocks_one]

lemma σconj (X Y : Matrix (Fin 2) (Fin 2) O) : σ * fromBlocks X 0 0 Y * σ = fromBlocks Y 0 0 X := by
  simp [σ, fromBlocks_multiply]

theorem disproof : ¬ (type_of% @OMA.S_mo_144258.main) := by
  intro h
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  obtain ⟨P, Q, hP, -, hPX, -⟩ := h ℂ (D 2) (D 3) (D 3) (D 2) (D_det h2) (D_det h3) (D_det h3) (D_det h2)
    (D_RS 2 (by norm_num) h2) (D_RS 3 (by norm_num) h3) (D_RS 3 (by norm_num) h3) (D_RS 2 (by norm_num) h2)
    ⟨σ, σ, σσ, σσ, σconj _ _⟩
  have := no_conj (a := 2) (b := 3) (by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num) P hPX
  simp [this] at hP

end MO144258

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144258.main) := MO144258.disproof
