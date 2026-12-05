import FormalConjectures.Wikipedia.MultivariableMahlerMeasure

-- Reduction MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture.R1 of Boyd's Strict Hierarchy Conjecture
-- Credit: @timursafiullin

namespace OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1

open MvPolynomial MultivariableMahlerMeasure MeasureTheory

/-- Appending an unused circle coordinate preserves a polynomial's logarithmic measure. -/
theorem rename_logMahlerMeasure {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    logMahlerMeasure (rename (Fin.succAbove (0 : Fin (n + 1))) P) =
      logMahlerMeasure P := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let s := Set.Icc (0 : ℝ) 1
  let u := Set.Icc (0 : Fin n → ℝ) 1
  let f (x : Fin n → ℝ) := Real.log ‖eval (torusPoint x) P‖
  have hpre : e ⁻¹' (s ×ˢ u) = Set.Icc (0 : Fin (n + 1) → ℝ) 1 := by
    ext x
    change ((0 ≤ x 0 ∧ x 0 ≤ 1) ∧
      (∀ j, 0 ≤ x ((0 : Fin (n + 1)).succAbove j)) ∧
      (∀ j, x ((0 : Fin (n + 1)).succAbove j) ≤ 1)) ↔
      (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1)
    rw [(0 : Fin (n + 1)).forall_iff_succAbove (P := fun j => 0 ≤ x j),
      (0 : Fin (n + 1)).forall_iff_succAbove (P := fun j => x j ≤ 1)]
    tauto
  unfold logMahlerMeasure
  simp_rw [eval_rename]
  change (∫ x in Set.Icc (0 : Fin (n + 1) → ℝ) 1, f (e x).2) = ∫ x in u, f x
  rw [← hpre, (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).setIntegral_preimage_emb
    e.measurableEmbedding (fun z => f z.2) (s ×ˢ u)]
  change (∫ z in s ×ˢ u, f z.2 ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict, integral_fun_snd]
  simp [s, Measure.real]

theorem ambient_inclusion (n : ℕ) : intLogMahlerSet n ⊆ intLogMahlerSet (n + 1) := by
  rintro m ⟨P, hP, rfl⟩
  let i := (0 : Fin (n + 1)).succAbove
  refine ⟨rename i P, ?_, ?_⟩
  · intro h
    apply hP
    exact (rename_injective i Fin.succAbove_right_injective) (h.trans (map_zero _).symm)
  · rw [map_rename]
    exact (rename_logMahlerMeasure _).symm

/-- Effective logarithmic integration by finite rational moments. B bounds the
coefficient length, D bounds the total degree, and the cutoff is t^(4D). -/
def H1 : Prop :=
  let approx (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (B K : ℕ) : ℚ :=
    ∑ j ∈ Finset.range K, (1 / (j + 1 : ℚ)) *
      ∑ h ∈ Finset.range (j + 2),
        ((j + 1).choose h : ℚ) * (-1 : ℚ) ^ h / (B : ℚ) ^ (2 * h) *
          ∑ a ∈ (P ^ h).support, (((P ^ h).coeff a : ℤ) : ℚ) ^ 2
  ∀ (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (B D t : ℕ), P ≠ 0 →
    (∑ a ∈ P.support, (P.coeff a).natAbs) ≤ B → 0 < B →
    P.totalDegree ≤ D → 0 < D → 0 < t →
    |(approx d P B (t ^ (4 * D)) : ℝ) -
      2 * (Real.log B - logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P))| ≤
      ((4 * D * 2 ^ d * B : ℚ) / t : ℚ)

/-- For each dimension find one polynomial that admits a finite rational
certificate against each lower-dimensional comparator. The cutoff may depend on the comparator. -/
def H2 : Prop :=
  let approx (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (B K : ℕ) : ℚ :=
    ∑ j ∈ Finset.range K, (1 / (j + 1 : ℚ)) *
      ∑ h ∈ Finset.range (j + 2),
        ((j + 1).choose h : ℚ) * (-1 : ℚ) ^ h / (B : ℚ) ^ (2 * h) *
          ∑ a ∈ (P ^ h).support, (((P ^ h).coeff a : ℤ) : ℚ) ^ 2
  ∀ n : ℕ, 1 ≤ n → ∃ P : MvPolynomial (Fin (n + 1)) ℤ, P ≠ 0 ∧
    ∀ Q : MvPolynomial (Fin n) ℤ, Q ≠ 0 → ∃ B D t : ℕ,
      (∑ a ∈ P.support, (P.coeff a).natAbs) ≤ B ∧
      (∑ a ∈ Q.support, (Q.coeff a).natAbs) ≤ B ∧ 0 < B ∧
      P.totalDegree ≤ D ∧ Q.totalDegree ≤ D ∧ 0 < D ∧ 0 < t ∧
      (4 * D * 2 ^ (n + 1) * B : ℚ) / t + (4 * D * 2 ^ n * B : ℚ) / t <
        |approx (n + 1) P B (t ^ (4 * D)) - approx n Q B (t ^ (4 * D))|

theorem main : H1 → H2 → type_of% @MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture := by
  intro hApprox hCert n hn
  obtain ⟨P, hP, distinguish⟩ := hCert n hn
  refine ⟨ambient_inclusion n, ?_⟩
  intro reverse
  obtain ⟨Q, hQ, heq⟩ := reverse (show _ ∈ intLogMahlerSet (n + 1) from ⟨P, hP, rfl⟩)
  obtain ⟨B, D, t, hBP, hBQ, hB, hDP, hDQ, hD, ht, gap⟩ := distinguish Q hQ
  have hp := hApprox (n + 1) P B D t hP hBP hB hDP hD ht
  have hq := hApprox n Q B D t hQ hBQ hB hDQ hD ht
  rw [heq] at hp
  rw [abs_sub_comm] at hq
  have bound := (abs_sub_le _ _ _).trans (add_le_add hp hq)
  exact (not_lt_of_ge (by exact_mod_cast bound)) gap

end OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1
