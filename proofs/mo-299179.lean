import OMAStatements.S_mo_299179
import Mathlib

namespace FRFPProof

open Module

/-- Every integer matrix factors through its column module. -/
lemma factor_k (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ X : Matrix (Fin n) (Fin (finrank ℤ (LinearMap.range A.mulVecLin))) ℤ,
    ∃ Y : Matrix (Fin (finrank ℤ (LinearMap.range A.mulVecLin))) (Fin n) ℤ, A = X * Y := by
  set M := LinearMap.range A.mulVecLin
  let b := Module.finBasis ℤ M
  have hmem : ∀ j : Fin n, A.col j ∈ M := fun j =>
    ⟨Pi.single j 1, by simp⟩
  refine ⟨Matrix.of fun i l => (b l : Fin n → ℤ) i,
    Matrix.of fun l j => b.repr ⟨A.col j, hmem j⟩ l, ?_⟩
  ext i j
  have h := congrArg (fun x : M => (x : Fin n → ℤ) i) (b.sum_repr ⟨A.col j, hmem j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [show A i j = A.col j i from rfl, ← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma k_le (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    finrank ℤ (LinearMap.range A.mulVecLin) ≤ (A.map (Int.cast : ℤ → ℚ)).rank := by
  set M := LinearMap.range A.mulVecLin
  set k := finrank ℤ M
  let b := Module.finBasis ℤ M
  let N := LinearMap.range (A.map (Int.cast : ℤ → ℚ)).mulVecLin
  let w : Fin k → (Fin n → ℚ) := fun l i => ((b l : Fin n → ℤ) i : ℚ)
  have hwmem : ∀ l, w l ∈ N := by
    intro l
    obtain ⟨x, hx⟩ := (b l).2
    refine ⟨fun i => (x i : ℚ), ?_⟩
    funext i
    have := RingHom.map_mulVec (Int.castRingHom ℚ) A x i
    simp only [Matrix.mulVecLin_apply] at hx ⊢
    simp only [w, ← hx]
    exact this.symm
  let f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) :=
    LinearMap.compLeft (Int.castAddHom ℚ).toIntLinearMap (Fin n)
  have hf : Function.Injective f := by
    intro x y hxy
    funext i
    have := congrFun hxy i
    simpa [f] using this
  have hb : LinearIndependent ℤ (fun l => (b l : Fin n → ℤ)) :=
    b.linearIndependent.map' M.subtype (by simp)
  have hw : LinearIndependent ℤ w := by
    have := hb.map' f (LinearMap.ker_eq_bot.mpr hf)
    have heq : (f ∘ fun l => (b l : Fin n → ℤ)) = w := by
      funext l i
      rfl
    rwa [heq] at this
  have hwQ : LinearIndependent ℚ w := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hw
  let w' : Fin k → N := fun l => ⟨w l, hwmem l⟩
  have hw' : LinearIndependent ℚ w' := by
    apply LinearIndependent.of_comp N.subtype
    exact hwQ
  have := hw'.fintype_card_le_finrank
  simpa [Matrix.rank] using this

end FRFPProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299179.main) := by
  rintro ⟨n, r, -, A, hr, hA⟩
  apply hA
  obtain ⟨X, Y, hXY⟩ := FRFPProof.factor_k n A
  have hk := FRFPProof.k_le n A
  rw [hr] at hk
  revert X Y hXY hk
  generalize Module.finrank ℤ (LinearMap.range A.mulVecLin) = k
  intro X Y hXY hk
  let P : Matrix (Fin k) (Fin r) ℤ := Matrix.of fun i l => if Fin.castLE hk i = l then 1 else 0
  let Q : Matrix (Fin r) (Fin k) ℤ := Matrix.of fun l i => if Fin.castLE hk i = l then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i i'
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    simp [Fin.castLE_inj]
  refine ⟨X * P, Q * Y, ?_⟩
  rw [hXY, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPQ, Matrix.one_mul]
