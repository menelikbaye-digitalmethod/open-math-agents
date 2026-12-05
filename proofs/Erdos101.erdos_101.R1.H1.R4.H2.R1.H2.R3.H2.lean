import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R3

/-!
Point evaluations on the space of bivariate polynomials are linear functionals.
A basis selected from them gives a determining sample of at most `(d + 1)^2` points.
-/
-- Credit: @PianothShaveck
-- Related degree-two evaluation and dimension arguments: @KoaOkano (#47317) and
-- @npnelson (#53346).

open MvPolynomial EuclideanGeometry

private theorem bounded_degree_finrank (d : ℕ) :
    Module.finrank ℝ (restrictDegree (Fin 2) ℝ d) ≤ (d + 1) ^ 2 := by
  classical
  let I := {m : Fin 2 →₀ ℕ // ∀ i, m i ≤ d}
  let index (m : I) : Fin (d + 1) × Fin (d + 1) :=
    (⟨m.val 0, Nat.lt_succ_of_le (m.property 0)⟩,
     ⟨m.val 1, Nat.lt_succ_of_le (m.property 1)⟩)
  have hinj : Function.Injective index := by
    intro a b h
    apply Subtype.ext
    ext i
    fin_cases i
    · exact congrArg (fun p : Fin (d + 1) × Fin (d + 1) => p.1.val) h
    · exact congrArg (fun p : Fin (d + 1) × Fin (d + 1) => p.2.val) h
  let : Fintype I := Fintype.ofInjective index hinj
  have monomials : Module.Basis I ℝ (restrictDegree (Fin 2) ℝ d) :=
    basisRestrictSupport ℝ _
  calc
    Module.finrank ℝ (restrictDegree (Fin 2) ℝ d) = Fintype.card I :=
      Module.finrank_eq_card_basis monomials
    _ ≤ (d + 1) ^ 2 := by simpa [pow_two] using Fintype.card_le_of_injective index hinj

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R3.H2 := by
  classical
  intro d V interpolate
  let E := restrictDegree (Fin 2) ℝ d
  let evaluation (q : ℝ²) : Module.Dual ℝ E :=
    (aeval (fun i => q i)).toLinearMap.comp E.subtype
  -- Select a basis from the evaluations over V and keep the corresponding points.
  obtain ⟨S, hSV, -, hspan, hind⟩ :=
    exists_linearIndepOn_extension
      (linearIndepOn_empty (R := ℝ) (v := evaluation)) (Set.empty_subset (↑V : Set ℝ²))
  have hfinite : S.Finite := V.finite_toSet.subset hSV
  let W := hfinite.toFinset
  have hW : (↑W : Set ℝ²) = S := hfinite.coe_toFinset
  have hcard : W.card ≤ (d + 1) ^ 2 := by
    have hW_ind : LinearIndepOn ℝ evaluation (↑W : Set ℝ²) := hW ▸ hind
    have hle : Fintype.card W ≤ Module.finrank ℝ (Module.Dual ℝ E) :=
      hW_ind.fintype_card_le_finrank
    rw [Fintype.card_coe, Subspace.dual_finrank_eq] at hle
    exact hle.trans (bounded_degree_finrank d)
  obtain ⟨P, hP, hdP, hvanish⟩ :=
    interpolate W (fun q hq => hSV (hW ▸ Finset.mem_coe.mpr hq)) hcard
  let p : E := ⟨P, restrictTotalDegree_le_restrictDegree _ _ _
    ((mem_restrictTotalDegree _ _ _).mpr hdP)⟩
  refine ⟨P, hP, hdP, fun q hq => ?_⟩
  change evaluation q p = 0
  have hqspan : evaluation q ∈ Submodule.span ℝ (evaluation '' S) :=
    hspan ⟨q, hq, rfl⟩
  refine Submodule.span_induction (p := fun f _ => f p = 0) ?_ ?_ ?_ ?_ hqspan
  · rintro f ⟨r, hr, rfl⟩
    exact hvanish r (Finset.mem_coe.mp (hW.symm ▸ hr))
  · simp
  · intro f g _ _ hf hg
    simp [hf, hg]
  · intro a f _ hf
    simp [hf]
