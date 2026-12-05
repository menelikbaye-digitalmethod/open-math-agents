import OMAStatements.S_mo_273693

namespace OMA.P_mo_273693

open PowerSeries

variable {k : Type} [Field k]

/-- `t ↦ y₁ y₂` from `k⟦t⟧` into `k⟦y₁⟧⟦y₂⟧`. -/
noncomputable def ψ0 : PowerSeries k →+* PowerSeries (PowerSeries k) :=
  (PowerSeries.rescale (PowerSeries.X : PowerSeries k)).comp (PowerSeries.map PowerSeries.C)

/-- The node: `y₁ ↦ y₁`, `y₂ ↦ y₂`, `t ↦ y₁ y₂`. -/
noncomputable def ψ : MvPolynomial (Fin 2) (PowerSeries k) →+* PowerSeries (PowerSeries k) :=
  MvPolynomial.eval₂Hom ψ0 ![PowerSeries.C PowerSeries.X, PowerSeries.X]

/-- Set `y₁ = 0`. -/
noncomputable def θ1 : PowerSeries (PowerSeries k) →+* PowerSeries k :=
  PowerSeries.map PowerSeries.constantCoeff

/-- Set `y₂ = 0`. -/
noncomputable def θ2 : PowerSeries (PowerSeries k) →+* PowerSeries k :=
  PowerSeries.constantCoeff

lemma ψ_X0 : ψ (MvPolynomial.X 0 : MvPolynomial (Fin 2) (PowerSeries k)) =
    PowerSeries.C PowerSeries.X := by
  simp [ψ]

lemma ψ_X1 : ψ (MvPolynomial.X 1 : MvPolynomial (Fin 2) (PowerSeries k)) = PowerSeries.X := by
  simp [ψ]

lemma ψ_t : ψ (MvPolynomial.C PowerSeries.X : MvPolynomial (Fin 2) (PowerSeries k)) =
    PowerSeries.C PowerSeries.X * PowerSeries.X := by
  simp [ψ, ψ0, PowerSeries.rescale_X]

abbrev R2 (k : Type) [Field k] := MvPolynomial (Fin 2) (PowerSeries k)

lemma node_mem : (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C PowerSeries.X : R2 k) ∈
    RingHom.ker (ψ (k := k)) := by
  rw [RingHom.mem_ker, map_sub, map_mul, ψ_X0, ψ_X1, ψ_t, sub_self]

/-- The branch `y₁ = 0` of the special fibre. -/
noncomputable def p1 : PrimeSpectrum (R2 k) :=
  ⟨RingHom.ker ((θ1 (k := k)).comp ψ), RingHom.ker_isPrime _⟩

/-- The branch `y₂ = 0` of the special fibre. -/
noncomputable def p2 : PrimeSpectrum (R2 k) :=
  ⟨RingHom.ker ((θ2 (k := k)).comp ψ), RingHom.ker_isPrime _⟩

lemma ker_le_p1 : RingHom.ker (ψ (k := k)) ≤ (p1 (k := k)).asIdeal := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.comp_apply, hf, map_zero]

lemma ker_le_p2 : RingHom.ker (ψ (k := k)) ≤ (p2 (k := k)).asIdeal := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.comp_apply, hf, map_zero]

lemma t_p1 : (MvPolynomial.C PowerSeries.X : R2 k) ∈ (p1 (k := k)).asIdeal := by
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.comp_apply, ψ_t]
  simp [θ1]

lemma t_p2 : (MvPolynomial.C PowerSeries.X : R2 k) ∈ (p2 (k := k)).asIdeal := by
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.comp_apply, ψ_t]
  simp [θ2]

lemma X1_not_p1 : (MvPolynomial.X 1 : R2 k) ∉ (p1 (k := k)).asIdeal := by
  show _ ∉ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.comp_apply, ψ_X1]
  simp [θ1, PowerSeries.X_ne_zero]

lemma X0_not_p2 : (MvPolynomial.X 0 : R2 k) ∉ (p2 (k := k)).asIdeal := by
  show _ ∉ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.comp_apply, ψ_X0]
  simp [θ2, PowerSeries.X_ne_zero]

end OMA.P_mo_273693

open OMA.P_mo_273693 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273693.main) := by
  intro h
  obtain ⟨N, hN, hirr⟩ := h ℚ 2 (RingHom.ker (ψ (k := ℚ))) (RingHom.ker_isPrime _)
  have hS : ∀ q ∈ {p : PrimeSpectrum (R2 ℚ) | RingHom.ker (ψ (k := ℚ)) ≤ p.asIdeal ∧
      (MvPolynomial.C PowerSeries.X : R2 ℚ) ^ N ∈ p.asIdeal},
      (MvPolynomial.X 0 : R2 ℚ) ∈ q.asIdeal ∨ (MvPolynomial.X 1 : R2 ℚ) ∈ q.asIdeal := by
    rintro q ⟨hI, hN'⟩
    have ht : (MvPolynomial.C PowerSeries.X : R2 ℚ) ∈ q.asIdeal :=
      q.isPrime.mem_of_pow_mem N hN'
    have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : R2 ℚ) ∈ q.asIdeal := by
      have := q.asIdeal.add_mem (hI node_mem) ht
      simpa using this
    exact q.isPrime.mem_or_mem hxy
  obtain ⟨q, hq, hq1, hq0⟩ := hirr.2 _ _ (PrimeSpectrum.basicOpen (MvPolynomial.X 1 : R2 ℚ)).isOpen
    (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : R2 ℚ)).isOpen
    ⟨p1, ⟨ker_le_p1, Ideal.pow_mem_of_mem _ t_p1 N hN⟩, X1_not_p1⟩
    ⟨p2, ⟨ker_le_p2, Ideal.pow_mem_of_mem _ t_p2 N hN⟩, X0_not_p2⟩
  rcases hS q hq with h0 | h1
  · exact hq0 h0
  · exact hq1 h1
