import OMAStatements.S_wp_manin_conjecture

-- Problem: Manin conjecture
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: degenerate counterexample n=1, d=1, F = X 0: the zero set is one point of P^1, so the count stays bounded while c B (log B)^(rho-1) tends to infinity.

open MvPolynomial Finset Filter Asymptotics

namespace OMA.S_wp_manin_conjecture

theorem key {S : Type*} [CommRing S] (f : ℚ →+* S) (P : MvPolynomial (Fin 2) ℚ) (e : ℕ)
    (hP : P.IsHomogeneous e) (z : Fin 2 → S) (hz : z 0 = 0) :
    MvPolynomial.eval₂ f z P = f (MvPolynomial.coeff (Finsupp.single 1 e) P) * z 1 ^ e := by
  rw [MvPolynomial.eval₂_eq', Finset.sum_eq_single (Finsupp.single (1 : Fin 2) e)]
  · simp [Fin.prod_univ_two, hz]
  · intro d hd hne
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hd)
    have h01 : d 0 + d 1 = e := by
      rw [← hdeg]
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
    have h0 : d 0 ≠ 0 := by
      intro h0
      apply hne
      ext i
      fin_cases i <;> simp [h0, ← h01]
    simp [Fin.prod_univ_two, hz, zero_pow h0]
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

theorem huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  ext i; fin_cases i <;> simp

theorem prim2 (v : Fin 2 → ℤ) (h : Primitive v) (h0 : v 0 = 0) : (v 1).natAbs = 1 := by
  unfold Primitive at h
  rw [huniv] at h
  simpa [h0] using h

theorem disproof_aux : ¬ (∀ (n d : ℕ), 1 ≤ d → d ≤ n →
      ∀ F : MvPolynomial (Fin (n + 1)) ℚ, F.IsHomogeneous d →
        (∀ z : Fin (n + 1) → ℂ, z ≠ 0 → evalC F z = 0 →
          ∃ i, evalC (MvPolynomial.pderiv i F) z ≠ 0) →
        (∀ G : MvPolynomial (Fin (n + 1)) ℚ, (∃ e : ℕ, G.IsHomogeneous e) →
          (∀ v : Fin (n + 1) → ℤ, Primitive v → evalQ F v = 0 → evalQ G v = 0) →
          (∀ z : Fin (n + 1) → ℂ, z ≠ 0 → evalC F z = 0 → evalC G z = 0)) →
        ∃ ρ : ℕ, ∃ Gs : Set (MvPolynomial (Fin (n + 1)) ℚ),
          (∀ g ∈ Gs, ∃ e : ℕ, g.IsHomogeneous e) ∧
          (∃ v : Fin (n + 1) → ℤ, Primitive v ∧ evalQ F v = 0 ∧ (∀ g ∈ Gs, evalQ g v ≠ 0)) ∧
          ∃ c : ℝ, 0 < c ∧
            Asymptotics.IsEquivalent Filter.atTop (countFn F Gs (n + 1 - d))
              (fun B : ℝ => c * B * (Real.log B) ^ (ρ - 1))) := by
  intro h
  have hsmooth : ∀ z : Fin 2 → ℂ, z ≠ 0 → evalC (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) z = 0 →
      ∃ i, evalC (MvPolynomial.pderiv i (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)) z ≠ 0 := by
    intro z _ _
    exact ⟨0, by simp [evalC]⟩
  have hdense : ∀ G : MvPolynomial (Fin 2) ℚ, (∃ e : ℕ, G.IsHomogeneous e) →
      (∀ v : Fin 2 → ℤ, Primitive v → evalQ (MvPolynomial.X 0) v = 0 → evalQ G v = 0) →
      (∀ z : Fin 2 → ℂ, z ≠ 0 → evalC (MvPolynomial.X 0) z = 0 → evalC G z = 0) := by
    rintro G ⟨e, hG⟩ hv z _ hFz
    have hz0 : z 0 = 0 := by simpa [evalC] using hFz
    have hp : Primitive (![0, 1] : Fin 2 → ℤ) := by
      unfold Primitive
      rw [huniv]
      simp
    have h1 := hv ![0, 1] hp (by simp [evalQ])
    have h2 : evalQ G ![0, 1] = MvPolynomial.coeff (Finsupp.single 1 e) G := by
      have := key (RingHom.id ℚ) G e hG (fun i => ((![0, 1] i : ℤ) : ℚ)) (by simp)
      simpa [evalQ] using this
    rw [h2] at h1
    unfold evalC
    rw [MvPolynomial.eval_map, key (algebraMap ℚ ℂ) G e hG z hz0, h1]
    simp
  obtain ⟨ρ, Gs, _, _, c, hc, hequiv⟩ :=
    h 1 1 le_rfl le_rfl (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℚ 0) hsmooth hdense
  have hbound : ∀ B, countFn (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) Gs (1 + 1 - 1) B ≤ 1 := by
    intro B
    unfold countFn
    have hcard : Nat.card {v : Fin (1 + 1) → ℤ // Primitive v ∧
        evalQ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) v = 0 ∧
        (∀ g ∈ Gs, evalQ g v ≠ 0) ∧ ((maxNorm v : ℝ) ^ (1 + 1 - 1) ≤ B)} ≤ 2 := by
      have := Nat.card_le_card_of_injective (β := Bool)
        (fun v : {v : Fin (1 + 1) → ℤ // Primitive v ∧
          evalQ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) v = 0 ∧
          (∀ g ∈ Gs, evalQ g v ≠ 0) ∧ ((maxNorm v : ℝ) ^ (1 + 1 - 1) ≤ B)} =>
            decide (v.1 1 = 1)) (by
        rintro ⟨v, hv1, hv2, _, _⟩ ⟨w, hw1, hw2, _, _⟩ hvw
        have hv0 : v 0 = 0 := by simpa [evalQ] using hv2
        have hw0 : w 0 = 0 := by simpa [evalQ] using hw2
        have hva := prim2 v hv1 hv0
        have hwa := prim2 w hw1 hw0
        have hvw' : (v 1 = 1 ↔ w 1 = 1) := by simpa using hvw
        have e1 : v 1 = w 1 := by omega
        apply Subtype.ext
        funext i
        fin_cases i
        · simp [hv0, hw0]
        · exact e1)
      simpa using this
    rw [div_le_one two_pos]
    exact_mod_cast hcard
  have htend : Filter.Tendsto (fun B : ℝ => c * B * Real.log B ^ (ρ - 1))
      Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono' Filter.atTop _
      (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id)
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with B hB
    have hlog : 1 ≤ Real.log B := by
      have := Real.log_le_log (Real.exp_pos 1) hB
      rwa [Real.log_exp] at this
    have hpow : 1 ≤ Real.log B ^ (ρ - 1) := one_le_pow₀ hlog
    have hB0 : 0 ≤ B := le_trans (Real.exp_pos 1).le hB
    have hcB : 0 ≤ c * B := mul_nonneg hc.le hB0
    calc c * id B = c * B * 1 := by simp
      _ ≤ c * B * Real.log B ^ (ρ - 1) := mul_le_mul_of_nonneg_left hpow hcB
  have hu := hequiv.symm.tendsto_atTop htend
  obtain ⟨B, hB⟩ := (hu.eventually_ge_atTop 2).exists
  have := hbound B
  linarith

end OMA.S_wp_manin_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_manin_conjecture.main) := OMA.S_wp_manin_conjecture.disproof_aux
