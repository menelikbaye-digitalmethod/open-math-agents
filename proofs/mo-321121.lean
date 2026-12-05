import OMAStatements.S_mo_321121
import Mathlib

open Filter OMA.S_mo_321121

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321121.main) := by
  intro h
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, -2; 1, 1, 1; 2, 2, 1]
  let X : ℕ → Fin 3 → ℝ := fun k => ![2 ^ k, -2 ^ k, 0]
  obtain ⟨y, hy⟩ := h 3 A 0 1 (fun i => by fin_cases i <;> simp [A]) (fun x hx => ⟨0, by
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨3, fun k hk => ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h00 := hx m 0; have h01 := hx m 1; have h02 := hx m 2
    have h10 := hx (m + 1) 0; have h11 := hx (m + 1) 1; have h12 := hx (m + 1) 2
    have h20 := hx (m + 2) 0; have h21 := hx (m + 2) 1; have h22 := hx (m + 2) 2
    simp [A, Finset.sum_filter, Fin.sum_univ_three, Nat.add_assoc] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    funext i; fin_cases i
    · change x (m + 3) 0 = 0; linarith
    · change x (m + 3) 1 = 0; linarith
    · change x (m + 3) 2 = 0; linarith⟩) X (fun k i => by
      fin_cases i <;> simp [A, X, Finset.sum_filter, Fin.sum_univ_three, pow_succ] <;> ring)
  exact not_tendsto_nhds_of_tendsto_atTop
    (show Tendsto (fun k => X k 0) atTop atTop by
      simpa [X] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    (y 0) (((continuous_apply 0).tendsto y).comp hy)
