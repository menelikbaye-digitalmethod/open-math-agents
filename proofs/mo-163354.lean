import OMAStatements.S_mo_163354
import Mathlib

namespace OMA.MO163354

open Polynomial OMA.S_mo_163354

/-- The companion matrix of `t^2 - z t - 1`, as a unit. -/
noncomputable def Tu : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ where
  val := !![0, 1; 1, X]
  inv := !![-X, 1; 1, 0]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- Every Artin generator is sent to `Tu`. -/
noncomputable def ρ (n : ℕ) : B n →* (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ :=
  PresentedGroup.toGroup (f := fun _ => Tu) (by
    intro r hr
    rcases hr with ⟨i, j, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp)

theorem ρ_σ (n : ℕ) (i : Fin (n - 1)) : ρ n (σ i) = Tu := by
  simp [ρ, σ]

/-- The matrix of a braid. -/
noncomputable def M (n : ℕ) (β : B n) : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  ((ρ n β : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) : Matrix (Fin 2) (Fin 2) ℝ[X])

theorem M_one (n : ℕ) : M n 1 = 1 := by simp [M]

theorem M_σ (n : ℕ) (i : Fin (n - 1)) : M n (σ i) = !![0, 1; 1, X] := by
  simp [M, ρ_σ, Tu]

theorem M_skein (n : ℕ) (u v : B n) (i : Fin (n - 1)) :
    M n (u * σ i * v) - M n (u * (σ i)⁻¹ * v) = (X : ℝ[X]) • M n (u * v) := by
  have h1 : M n (u * σ i * v) = M n u * !![0, 1; 1, X] * M n v := by
    simp [M, ρ_σ, Tu]
  have h2 : M n (u * (σ i)⁻¹ * v) = M n u * !![-X, 1; 1, 0] * M n v := by
    simp [M, ρ_σ, Tu]
  have h3 : M n (u * v) = M n u * M n v := by simp [M]
  have h4 : (!![0, 1; 1, X] : Matrix (Fin 2) (Fin 2) ℝ[X]) - !![-X, 1; 1, 0] =
      (X : ℝ[X]) • 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [h1, h2, h3, ← Matrix.sub_mul, ← Matrix.mul_sub, h4]
  simp

/-- First solution of the corrected skein relation. -/
noncomputable def f1 (n : ℕ) (β : B n) : ℝ[X] := M n β 0 0

/-- Second solution of the corrected skein relation. -/
noncomputable def f2 (n : ℕ) (β : B n) : ℝ[X] := M n β 0 0 + M n β 0 1

theorem f1_ok (n : ℕ) : f1 n 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
    f1 n (u * σ i * v) - f1 n (u * (σ i)⁻¹ * v) = X * f1 n (u * v) := by
  refine ⟨by simp [f1, M_one], ?_⟩
  intro u v i
  have h := congrFun (congrFun (M_skein n u v i) 0) 0
  simpa [f1] using h

theorem f2_ok (n : ℕ) : f2 n 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
    f2 n (u * σ i * v) - f2 n (u * (σ i)⁻¹ * v) = X * f2 n (u * v) := by
  refine ⟨by simp [f2, M_one], ?_⟩
  intro u v i
  have h0 := congrFun (congrFun (M_skein n u v i) 0) 0
  have h1 := congrFun (congrFun (M_skein n u v i) 0) 1
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h0 h1
  simp only [f2]
  linear_combination h0 + h1

end OMA.MO163354

open Polynomial OMA.S_mo_163354 OMA.MO163354 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163354.main) := by
  rintro ⟨n, hn, h | h⟩
  · obtain ⟨f, ⟨hf1, hf⟩, -⟩ := h
    have h1 := hf 1 1 ⟨0, by omega⟩
    rw [mul_one, hf1] at h1
    have h2 := congrArg (Polynomial.eval 0) h1
    simp at h2
  · obtain ⟨f, -, huniq⟩ := h
    have e1 := huniq (f1 n) (f1_ok n)
    have e2 := huniq (f2 n) (f2_ok n)
    have e3 : f1 n (σ ⟨0, by omega⟩) = f2 n (σ ⟨0, by omega⟩) := by rw [e1, e2]
    simp [f1, f2, M_σ] at e3
