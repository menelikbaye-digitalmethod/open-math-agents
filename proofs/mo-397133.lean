import OMAStatements.S_mo_397133
import Mathlib

namespace OMA.P_mo_397133

open OMA.S_mo_397133

private lemma continuous_entry {n : ℕ} (c : Coord n) : Continuous (entry c) := by
  unfold entry
  cases c.2.2
  · exact Complex.continuous_re.comp ((continuous_apply c.2.1).comp (continuous_apply c.1))
  · exact Complex.continuous_im.comp ((continuous_apply c.2.1).comp (continuous_apply c.1))

private lemma isCompact_unitaryGroup (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) := by
  let box : Set (Mat n) :=
    Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  refine hbox.of_isClosed_subset ?_ ?_
  · have hEq : (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) = {U : Mat n | U * star U = 1} := by
      ext U
      exact Matrix.mem_unitaryGroup_iff
    rw [hEq]
    exact isClosed_eq (f := fun U : Mat n => U * star U) (g := fun _ => (1 : Mat n))
      (continuous_id.mul continuous_star) continuous_const
  · intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hii : (U * star U) i i = 1 := by rw [hmul]; simp
    have hre : ((U * star U) i i).re = 1 := by rw [hii]; simp
    rw [Matrix.mul_apply] at hre
    have hsum : ∑ k : Fin n, ‖U i k‖ ^ 2 = 1 := by
      rw [← hre, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hle : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)
    nlinarith [norm_nonneg (U i j)]

private lemma isCompact_orbit {n : ℕ} (A : Mat n) : IsCompact (orbit A) := by
  have hcont : Continuous (fun U : Mat n => U * A * star U) :=
    (continuous_id.mul continuous_const).mul continuous_star
  exact (isCompact_unitaryGroup n).image hcont

private lemma mem_orbit_self {n : ℕ} (A : Mat n) : A ∈ orbit A :=
  ⟨1, Submonoid.one_mem _, by simp⟩

private lemma orbit_eq_of_mem {n : ℕ} {A B : Mat n} (hB : B ∈ orbit A) :
    orbit B = orbit A := by
  rcases hB with ⟨U, hU, rfl⟩
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  ext X
  constructor
  · rintro ⟨V, hV, rfl⟩
    refine ⟨V * U, Submonoid.mul_mem _ hV hU, ?_⟩
    simp only [star_mul, Matrix.mul_assoc]
  · rintro ⟨V, hV, rfl⟩
    have hUs : star U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa using hU2
    refine ⟨V * star U, Submonoid.mul_mem _ hV hUs, ?_⟩
    simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU2, Matrix.one_mul,
      ← Matrix.mul_assoc (star U) U, hU2, Matrix.one_mul]

private lemma minima_subset {n : ℕ} (cs : List (Coord n)) (s : Set (Mat n)) :
    minima cs s ⊆ s := by
  induction cs generalizing s with
  | nil => exact Set.Subset.rfl
  | cons c cs ih =>
    exact (ih _).trans (fun _ h => h.1)

private lemma minima_compact_nonempty {n : ℕ} (cs : List (Coord n)) {s : Set (Mat n)}
    (hs_comp : IsCompact s) (hs_ne : s.Nonempty) :
    IsCompact (minima cs s) ∧ (minima cs s).Nonempty := by
  induction cs generalizing s with
  | nil => exact ⟨hs_comp, hs_ne⟩
  | cons c cs ih =>
    obtain ⟨M, hM_mem, hM_min⟩ := hs_comp.exists_isMinOn hs_ne (continuous_entry c).continuousOn
    let s' : Set (Mat n) := {A ∈ s | ∀ B ∈ s, entry c A ≤ entry c B}
    have hs'_eq : s' = s ∩ {A | entry c A = entry c M} := by
      ext A
      simp only [s', Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hA, hmin⟩
        exact ⟨hA, le_antisymm (hmin M hM_mem) (hM_min hA)⟩
      · rintro ⟨hA, heq⟩
        exact ⟨hA, fun B hB => heq ▸ hM_min hB⟩
    have hs'_comp : IsCompact s' := by
      rw [hs'_eq]
      exact hs_comp.inter_right (isClosed_eq (continuous_entry c) continuous_const)
    have hs'_ne : s'.Nonempty := ⟨M, hM_mem, fun B hB => hM_min hB⟩
    exact ih hs'_comp hs'_ne

private lemma minima_eq_entry {n : ℕ} (cs : List (Coord n)) {s : Set (Mat n)}
    {N₁ N₂ : Mat n} (h₁ : N₁ ∈ minima cs s) (h₂ : N₂ ∈ minima cs s) :
    ∀ c ∈ cs, entry c N₁ = entry c N₂ := by
  induction cs generalizing s with
  | nil => intro c hc; simp at hc
  | cons c cs ih =>
    intro c' hc'
    simp only [minima] at h₁ h₂
    let s' : Set (Mat n) := {A ∈ s | ∀ B ∈ s, entry c A ≤ entry c B}
    rcases List.mem_cons.mp hc' with rfl | hmem
    · have h₁' : N₁ ∈ s' := minima_subset cs s' h₁
      have h₂' : N₂ ∈ s' := minima_subset cs s' h₂
      exact le_antisymm (h₁'.2 N₂ h₂'.1) (h₂'.2 N₁ h₁'.1)
    · exact ih h₁ h₂ c' hmem

private lemma mem_coords {n : ℕ} (i j : Fin n) (b : Bool) : (i, j, b) ∈ coords n := by
  simp only [coords, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨i, j, ?_⟩
  cases b <;> simp

end OMA.P_mo_397133

open OMA.S_mo_397133 OMA.P_mo_397133 in
theorem OMA.solution : type_of% @OMA.S_mo_397133.main := by
  intro n A _
  obtain ⟨_, ⟨N, hN⟩⟩ :=
    minima_compact_nonempty (coords n) (isCompact_orbit A) ⟨A, mem_orbit_self A⟩
  refine ⟨N, ⟨minima_subset (coords n) (orbit A) hN, fun B hB => ?_⟩, ?_⟩
  · rw [orbit_eq_of_mem hB]
    exact hN
  · rintro N' ⟨_, hN'⟩
    have hN'_mem : N' ∈ minima (coords n) (orbit A) := hN' A (mem_orbit_self A)
    ext i j
    apply Complex.ext
    · exact minima_eq_entry (coords n) hN'_mem hN (i, j, false) (mem_coords i j false)
    · exact minima_eq_entry (coords n) hN'_mem hN (i, j, true) (mem_coords i j true)
