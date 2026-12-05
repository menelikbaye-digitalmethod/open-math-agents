import OMAStatements.S_mo_348142

open OMA.S_mo_348142

namespace BoundaryMatrix

theorem positive {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hc : IsCompletelyPositive Φ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (Φ A).PosSemidef := by
  have h := hc 1 (A.submatrix Prod.snd Prod.snd) (hA.submatrix _)
  exact h.submatrix (fun a => ((0 : Fin 1), a))

def projection {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun k => if k = i then 1 else 0)

theorem projection_psd {n : ℕ} (i : Fin n) : (projection i).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun k => by change (0 : ℝ) ≤ if k = i then 1 else 0; split <;> norm_num)

theorem entry_pos {A : Matrix (Fin 1) (Fin 1) ℝ} (h : A.PosSemidef) (hn : A ≠ 0) :
    0 < A 0 0 := by
  refine lt_of_le_of_ne h.diag_nonneg ?_
  intro hz
  apply hn
  ext i j
  fin_cases i
  fin_cases j
  exact hz.symm

end BoundaryMatrix

open BoundaryMatrix

theorem OMA.solution : type_of% @OMA.S_mo_348142.main := by
  intro n
  constructor
  · rintro ⟨L, hcont, hmap, hid⟩
    by_contra hn
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
    let E := projection i
    let F := projection j
    let A (t : ℝ) := E + t ^ 2 • F
    have hE : E.PosSemidef := projection_psd i
    have hF : F.PosSemidef := projection_psd j
    have hE0 : E ≠ 0 := by
      intro h
      have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i i) h
      simp [E, projection] at he
    have admissible (t : ℝ) : (A t, E) ∈ Adm n := by
      refine ⟨hE.add (hF.smul (sq_nonneg t)), ?_, hE, hE0⟩
      intro h
      have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i i) h
      simp [A, E, F, projection, hij] at he
    let g (t : ℝ) := L (A t) E F j j
    have hc : Continuous g := by
      have path : Continuous (fun t : ℝ => (A t, E)) := by dsimp [A]; fun_prop
      have hc' : Continuous (fun t : ℝ => L (A t) E F) := (hcont F).comp_continuous path admissible
      exact hc'.matrix_elem j j
    have zeros : Set.EqOn g (fun _ => 0) (Set.Ioi 0) := by
      intro t ht
      have hpos : 0 < t := ht
      obtain ⟨cp, he⟩ := hmap _ (admissible t)
      have h₁ : 0 ≤ L (A t) E E j j := (positive cp hE).diag_nonneg
      have h₂ : 0 ≤ L (A t) E F j j := (positive cp hF).diag_nonneg
      change L (A t) E (E + t ^ 2 • F) = E at he
      rw [map_add, map_smul] at he
      have value := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j j) he
      change L (A t) E E j j + t ^ 2 * L (A t) E F j j = E j j at value
      have z : E j j = 0 := by simp [E, projection, hij.symm]
      rw [z] at value
      change L (A t) E F j j = 0
      exact le_antisymm (le_of_not_gt (fun hp => by nlinarith [mul_pos (sq_pos_of_pos hpos) hp])) h₂
    have at_zero : g 0 = 0 := zeros.closure hc continuous_const (by simp [closure_Ioi])
    have one : g 0 = 1 := by simp [g, A, hid E hE hE0, F, projection]
    linarith
  · intro hn
    interval_cases n
    · refine ⟨fun _ _ => 0, fun _ => continuousOn_const, ?_, ?_⟩
      · intro p hp
        exact (hp.2.1 (Subsingleton.elim _ _)).elim
      · intro A _ h
        exact (h (Subsingleton.elim _ _)).elim
    · let L (A B : Matrix (Fin 1) (Fin 1) ℝ) :=
        (B 0 0 / A 0 0) • (LinearMap.id : Matrix (Fin 1) (Fin 1) ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ)
      refine ⟨L, ?_, ?_, ?_⟩
      · intro Y
        change ContinuousOn (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ =>
          (p.2 0 0 / p.1 0 0) • Y) (Adm 1)
        have hc : ContinuousOn (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ =>
            p.2 0 0 / p.1 0 0) (Adm 1) := ((continuous_snd.matrix_elem 0 0).continuousOn.div
          (continuous_fst.matrix_elem 0 0).continuousOn fun p hp => (entry_pos hp.1 hp.2.1).ne')
        exact hc.smul (continuousOn_const (c := Y))
      · rintro ⟨A,B⟩ ⟨hA, hA0, hB, _⟩
        constructor
        · intro k M hM
          exact hM.smul (div_nonneg (hB.diag_nonneg (i := 0)) (hA.diag_nonneg (i := 0)))
        · ext i j
          fin_cases i
          fin_cases j
          change B 0 0 / A 0 0 * A 0 0 = B 0 0
          exact div_mul_cancel₀ _ (entry_pos hA hA0).ne'
      · intro A hA hA0
        simp [L, div_self (entry_pos hA hA0).ne']
