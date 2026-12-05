import OMAStatements.S_mo_445566
import Mathlib

open OMA.S_mo_445566

private lemma evalLaurent_add {k : ℕ} (x : Fin k → ℂˣ)
    (a b : AddMonoidAlgebra ℂ (Fin k → ℤ)) :
    evalLaurent x (a + b) = evalLaurent x a + evalLaurent x b := by
  unfold evalLaurent
  change (a.coeff + b.coeff).sum (fun m c => c * ∏ j, (x j : ℂ) ^ m j) = _
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma evalLaurent_single {k : ℕ} (x : Fin k → ℂˣ)
    (m : Fin k → ℤ) (c : ℂ) :
    evalLaurent x (AddMonoidAlgebra.single m c) = c * ∏ j, (x j : ℂ) ^ m j := by
  unfold evalLaurent
  change (Finsupp.single m c).sum (fun m' c' => c' * ∏ j, (x j : ℂ) ^ m' j) = _
  exact Finsupp.sum_single_index (zero_mul _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445566.main) := by
  intro h
  let e0 : Fin 2 → ℤ := ![1, 0]
  let e1 : Fin 2 → ℤ := ![0, 1]
  let eZ : Fin 2 → ℤ := 0
  let f0 : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
    AddMonoidAlgebra.single e0 1 + AddMonoidAlgebra.single e1 1 + AddMonoidAlgebra.single eZ 1
  let f1 : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
    AddMonoidAlgebra.single e0 1 + AddMonoidAlgebra.single e1 1 + AddMonoidAlgebra.single eZ 2
  let f : Fin 2 → AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ![f0, f1]
  have hno : ¬ ∃ x : Fin 2 → ℂˣ, ∀ i, evalLaurent x (f i) = 0 := by
    rintro ⟨x, hx⟩
    have h0 := hx 0
    have h1 := hx 1
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      f0, f1, evalLaurent_add, evalLaurent_single] at h0 h1
    have heZ : (∏ j : Fin 2, (x j : ℂ) ^ eZ j) = 1 := by simp [eZ]
    rw [heZ] at h0 h1
    have : (1 : ℂ) = 0 := by linear_combination h1 - h0
    exact one_ne_zero this
  have hvol := h 2 (by norm_num) f hno
  have h0_mem : ∀ m : Fin 2 → ℤ, m ∈ ({e0, e1, eZ} : Finset (Fin 2 → ℤ)) →
      (fun j => (m j : ℝ)) ∈ newtonPolytope f0 := by
    intro m hm
    apply subset_convexHull ℝ
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    have hne01 : e0 ≠ e1 := by decide
    have hne0Z : e0 ≠ eZ := by decide
    have hne1Z : e1 ≠ eZ := by decide
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simp [f0, AddMonoidAlgebra.coeff_add, hne01, hne0Z]
    · rcases Finset.mem_insert.mp hm' with rfl | hm''
      · simp [f0, AddMonoidAlgebra.coeff_add, hne01.symm, hne1Z]
      · rw [Finset.mem_singleton] at hm''
        subst hm''
        simp [f0, AddMonoidAlgebra.coeff_add, hne0Z.symm, hne1Z.symm]
  have h1_mem : ∀ m : Fin 2 → ℤ, m ∈ ({e0, e1, eZ} : Finset (Fin 2 → ℤ)) →
      (fun j => (m j : ℝ)) ∈ newtonPolytope f1 := by
    intro m hm
    apply subset_convexHull ℝ
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    have hne01 : e0 ≠ e1 := by decide
    have hne0Z : e0 ≠ eZ := by decide
    have hne1Z : e1 ≠ eZ := by decide
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simp [f1, AddMonoidAlgebra.coeff_add, hne01, hne0Z]
    · rcases Finset.mem_insert.mp hm' with rfl | hm''
      · simp [f1, AddMonoidAlgebra.coeff_add, hne01.symm, hne1Z]
      · rw [Finset.mem_singleton] at hm''
        subst hm''
        simp [f1, AddMonoidAlgebra.coeff_add, hne0Z.symm, hne1Z.symm]
  have hbox : Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) ⊆
      minkowskiSum (fun i => newtonPolytope (f i)) := by
    intro x hx
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 (Set.mem_univ 0)
    have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx 1 (Set.mem_univ 1)
    let p0 : Fin 2 → ℝ := ![x 0, 0]
    let p1 : Fin 2 → ℝ := ![0, x 1]
    refine ⟨![p0, p1], ?_, ?_⟩
    · intro i
      fin_cases i
      · have hp0 : p0 = (1 - x 0) • (fun j => (eZ j : ℝ)) + x 0 • (fun j => (e0 j : ℝ)) := by
          ext j
          fin_cases j <;> simp [p0, eZ, e0]
        rw [hp0]
        exact convex_convexHull ℝ _
          (h0_mem eZ (by simp)) (h0_mem e0 (by simp))
          (sub_nonneg.mpr hx0.2) hx0.1 (sub_add_cancel 1 (x 0))
      · have hp1 : p1 = (1 - x 1) • (fun j => (eZ j : ℝ)) + x 1 • (fun j => (e1 j : ℝ)) := by
          ext j
          fin_cases j <;> simp [p1, eZ, e1]
        rw [hp1]
        exact convex_convexHull ℝ _
          (h1_mem eZ (by simp)) (h1_mem e1 (by simp))
          (sub_nonneg.mpr hx1.2) hx1.1 (sub_add_cancel 1 (x 1))
    · ext j
      fin_cases j <;> simp [p0, p1, Fin.sum_univ_two]
  have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hbox
  rw [hvol, MeasureTheory.volume_pi_pi] at hle
  simp [Real.volume_Icc] at hle
