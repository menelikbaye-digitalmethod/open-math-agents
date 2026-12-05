import OMAStatements.S_mo_303848

namespace OMA.P303848

open Matrix

theorem invol {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : ∃ v : Fin n → K, v ⬝ᵥ v = 1 ∧ A = 1 - (2 : K) • vecMulVec v v) : A * A = 1 := by
  obtain ⟨v, hv, rfl⟩ := h
  have hV : vecMulVec v v * vecMulVec v v = vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, hv, one_smul]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, hV]
  module

theorem refl2 (v : Fin 2 → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ 1 - (2 : ℝ) • vecMulVec v v = !![x, y; y, -x] := by
  have h : v 0 ^ 2 + v 1 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hv
  refine ⟨1 - 2 * v 0 ^ 2, -2 * v 0 * v 1, by linear_combination (4 * v 0 ^ 2) * h, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, one_apply] <;>
    first | linear_combination (-2) * h | ring

theorem sq_refl (X Y : ℝ) (h : X ^ 2 + Y ^ 2 = 1) :
    !![X, Y; Y, -X] * !![X, Y; Y, -X] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, one_apply] <;>
    first | linear_combination h | ring

theorem prod3 (x1 y1 x2 y2 x3 y3 : ℝ) :
    !![x1, y1; y1, -x1] * !![x2, y2; y2, -x2] * !![x3, y3; y3, -x3] =
      !![(x1 * x2 + y1 * y2) * x3 - (y1 * x2 - x1 * y2) * y3,
          (x1 * x2 + y1 * y2) * y3 + (y1 * x2 - x1 * y2) * x3;
         (x1 * x2 + y1 * y2) * y3 + (y1 * x2 - x1 * y2) * x3,
          -((x1 * x2 + y1 * y2) * x3 - (y1 * x2 - x1 * y2) * y3)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> ring

theorem part1 (a b c : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : ∃ v : Fin 2 → ℝ, v ⬝ᵥ v = 1 ∧ a = 1 - (2 : ℝ) • vecMulVec v v)
    (hb : ∃ v : Fin 2 → ℝ, v ⬝ᵥ v = 1 ∧ b = 1 - (2 : ℝ) • vecMulVec v v)
    (hc : ∃ v : Fin 2 → ℝ, v ⬝ᵥ v = 1 ∧ c = 1 - (2 : ℝ) • vecMulVec v v) :
    a * b * c * a * b * c = 1 := by
  obtain ⟨v1, hv1, rfl⟩ := ha
  obtain ⟨v2, hv2, rfl⟩ := hb
  obtain ⟨v3, hv3, rfl⟩ := hc
  obtain ⟨x1, y1, h1, e1⟩ := refl2 v1 hv1
  obtain ⟨x2, y2, h2, e2⟩ := refl2 v2 hv2
  obtain ⟨x3, y3, h3, e3⟩ := refl2 v3 hv3
  have hassoc : ∀ M N P : Matrix (Fin 2) (Fin 2) ℝ, M * N * P * M * N * P = (M * N * P) * (M * N * P) := by
    intro M N P
    simp only [mul_assoc]
  rw [e1, e2, e3, hassoc, prod3]
  apply sq_refl
  linear_combination (x2 ^ 2 + y2 ^ 2) * (x3 ^ 2 + y3 ^ 2) * h1 + (x3 ^ 2 + y3 ^ 2) * h2 + h3

theorem part2 (p : ℕ) [hp : Fact p.Prime] (n : ℕ) : ∃ N : ℕ, 0 < N ∧
    ∀ a b : Matrix (Fin n) (Fin n) (ZMod p),
      (∃ v : Fin n → ZMod p, v ⬝ᵥ v = 1 ∧ a = 1 - (2 : ZMod p) • vecMulVec v v) →
      (∃ v : Fin n → ZMod p, v ⬝ᵥ v = 1 ∧ b = 1 - (2 : ZMod p) • vecMulVec v v) →
      (a * b) ^ N = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨Fintype.card (Matrix (Fin n) (Fin n) (ZMod p))ˣ, Fintype.card_pos, ?_⟩
  intro a b ha hb
  have h2a := invol a ha
  have h2b := invol b hb
  let u : (Matrix (Fin n) (Fin n) (ZMod p))ˣ :=
    ⟨a * b, b * a, by rw [mul_assoc, ← mul_assoc b, h2b, one_mul, h2a],
      by rw [mul_assoc, ← mul_assoc a, h2a, one_mul, h2b]⟩
  have hu : u ^ Fintype.card (Matrix (Fin n) (Fin n) (ZMod p))ˣ = 1 := pow_card_eq_one
  have h2 := congrArg Units.val hu
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
  exact h2

end OMA.P303848

theorem OMA.solution : type_of% @OMA.S_mo_303848.main :=
  ⟨fun a b c ha hb hc => OMA.P303848.part1 a b c ha hb hc,
    fun p _ n => OMA.P303848.part2 p n⟩
