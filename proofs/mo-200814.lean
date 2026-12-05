import OMAStatements.S_mo_200814
import Mathlib

namespace OMA_mo_200814

open Polynomial

private noncomputable def P2 : ℚ[X] := X ^ 2 - C 2

private lemma P2_monic : P2.Monic := by
  unfold P2
  monicity!

private lemma P2_deg : P2.natDegree = 2 := by
  unfold P2
  compute_degree!

private lemma P2_irreducible : Irreducible P2 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [P2_deg]; decide) ?_
  intro r hr
  simp only [Polynomial.IsRoot, P2, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hr
  have hsq : r ^ 2 = 2 := sub_eq_zero.mp hr
  have hirr := irrational_sqrt_two
  rw [Irrational, Set.mem_range] at hirr
  apply hirr
  refine ⟨|r|, ?_⟩
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
  have hcast : ((|r| : ℚ) : ℝ) ^ 2 = ((r ^ 2 : ℚ) : ℝ) := by
    push_cast; rw [sq_abs]
  rw [hcast, hsq]
  norm_num

private abbrev K2 : Type := AdjoinRoot P2

private instance : Fact (Irreducible P2) := ⟨P2_irreducible⟩

private lemma K2_finrank : Module.finrank ℚ K2 = 2 := by
  let pb := AdjoinRoot.powerBasis P2_monic.ne_zero
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, P2_deg]

private instance : NumberField K2 where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K2).injective
  to_finiteDimensional :=
    (AdjoinRoot.powerBasis P2_monic.ne_zero).finite

private instance : NumberField.IsTotallyReal K2 := by
  constructor
  intro v
  rw [← NumberField.InfinitePlace.mk_embedding v, NumberField.InfinitePlace.isReal_mk_iff]
  let φ : K2 →+* ℂ := v.embedding
  rw [NumberField.ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih q =>
    have hroot : φ (AdjoinRoot.root P2) ^ 2 = 2 := by
      have h0 : Polynomial.eval₂ (AdjoinRoot.of P2) (AdjoinRoot.root P2) (X ^ 2 - C 2) = 0 :=
        AdjoinRoot.eval₂_root P2
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h0
      have h0' : AdjoinRoot.root P2 ^ 2 - (2 : K2) = 0 := by
        simpa [map_ofNat] using h0
      have hmap := congrArg φ h0'
      simp only [map_sub, map_pow, map_ofNat, map_zero] at hmap
      exact sub_eq_zero.mp hmap
    have hconj_root : starRingEnd ℂ (φ (AdjoinRoot.root P2)) = φ (AdjoinRoot.root P2) := by
      have hsq : (φ (AdjoinRoot.root P2) - (Real.sqrt 2 : ℂ)) *
          (φ (AdjoinRoot.root P2) + (Real.sqrt 2 : ℂ)) = 0 := by
        have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          norm_cast; exact Real.sq_sqrt (by norm_num)
        linear_combination hroot - hs2
      rcases mul_eq_zero.mp hsq with h1 | h2
      · have heq : φ (AdjoinRoot.root P2) = (Real.sqrt 2 : ℝ) := sub_eq_zero.mp h1
        rw [heq, Complex.conj_ofReal]
      · have heq : φ (AdjoinRoot.root P2) = ((-Real.sqrt 2 : ℝ) : ℂ) := by
          push_cast; linear_combination h2
        rw [heq, Complex.conj_ofReal]
    change starRingEnd ℂ (φ (AdjoinRoot.mk P2 q)) = φ (AdjoinRoot.mk P2 q)
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      have hof : AdjoinRoot.of P2 a = (a : K2) := map_ratCast (AdjoinRoot.of P2) a
      rw [hof]
      simp only [map_mul, map_pow, map_ratCast, hconj_root]

private lemma descent_mod3 : ∀ (A B C : ℤ), A ^ 2 + 3 * B ^ 2 = 2 * C ^ 2 → C = 0 := by
  intro A B C
  induction hN : C.natAbs using Nat.strong_induction_on generalizing A B C with
  | h n ih =>
    intro heq
    by_cases hC : C = 0
    · exact hC
    · have hA3 : 3 ∣ A := by
        have hmod : (A ^ 2 + 3 * B ^ 2) % 3 = (2 * C ^ 2) % 3 := congrArg (· % 3) heq
        have h1 : A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2 := by omega
        have h2 : C % 3 = 0 ∨ C % 3 = 1 ∨ C % 3 = 2 := by omega
        have hA0 : A % 3 = 0 := by
          rcases h1 with hA | hA | hA <;> rcases h2 with hC' | hC' | hC' <;>
            simp [pow_two, Int.add_emod, Int.mul_emod, hA, hC'] at hmod ⊢
        exact Int.dvd_of_emod_eq_zero hA0
      have hC3 : 3 ∣ C := by
        have hmod : (A ^ 2 + 3 * B ^ 2) % 3 = (2 * C ^ 2) % 3 := congrArg (· % 3) heq
        have h1 : A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2 := by omega
        have h2 : C % 3 = 0 ∨ C % 3 = 1 ∨ C % 3 = 2 := by omega
        have hC0 : C % 3 = 0 := by
          rcases h1 with hA | hA | hA <;> rcases h2 with hC' | hC' | hC' <;>
            simp [pow_two, Int.add_emod, Int.mul_emod, hA, hC'] at hmod ⊢
        exact Int.dvd_of_emod_eq_zero hC0
      obtain ⟨a, rfl⟩ := hA3
      obtain ⟨c, rfl⟩ := hC3
      have hB3 : 3 ∣ B := by
        have h3B : 3 ∣ B ^ 2 := ⟨2 * c ^ 2 - a ^ 2, by
          have h1 : 3 * B ^ 2 = 3 * (3 * (2 * c ^ 2 - a ^ 2)) := by linear_combination heq
          exact mul_left_cancel₀ (by norm_num) h1⟩
        have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
        exact hp.dvd_of_dvd_pow h3B
      obtain ⟨b, rfl⟩ := hB3
      have heq' : a ^ 2 + 3 * b ^ 2 = 2 * c ^ 2 := by
        have h1 : 9 * (a ^ 2 + 3 * b ^ 2) = 9 * (2 * c ^ 2) := by linear_combination heq
        exact mul_left_cancel₀ (by norm_num) h1
      have hlt : c.natAbs < n := by
        rw [← hN, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl]
        have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr (by intro hc0; apply hC; simp [hc0])
        omega
      have hc0 := ih c.natAbs hlt a b c rfl heq'
      simp [hc0]

private lemma rat_no_sol (u v w : ℚ) (hw : w ≠ 0) (heq : u ^ 2 + 3 * v ^ 2 = 2 * w ^ 2) : False := by
  let D : ℤ := (u.den : ℤ) * (v.den : ℤ) * (w.den : ℤ)
  have hD : D ≠ 0 := by positivity
  let A : ℤ := u.num * (v.den : ℤ) * (w.den : ℤ)
  let B : ℤ := v.num * (u.den : ℤ) * (w.den : ℤ)
  let C : ℤ := w.num * (u.den : ℤ) * (v.den : ℤ)
  have hA : (A : ℚ) = (D : ℚ) * u := by
    dsimp only [A, D]
    have hu : (u.num : ℚ) = u * (u.den : ℚ) := (Rat.mul_den_eq_num u).symm
    push_cast; rw [hu]; ring
  have hB : (B : ℚ) = (D : ℚ) * v := by
    dsimp only [B, D]
    have hv : (v.num : ℚ) = v * (v.den : ℚ) := (Rat.mul_den_eq_num v).symm
    push_cast; rw [hv]; ring
  have hC : (C : ℚ) = (D : ℚ) * w := by
    dsimp only [C, D]
    have hw' : (w.num : ℚ) = w * (w.den : ℚ) := (Rat.mul_den_eq_num w).symm
    push_cast; rw [hw']; ring
  have hint : (A : ℚ) ^ 2 + 3 * (B : ℚ) ^ 2 = 2 * (C : ℚ) ^ 2 := by
    rw [hA, hB, hC]; linear_combination (D : ℚ) ^ 2 * heq
  have hint' : A ^ 2 + 3 * B ^ 2 = 2 * C ^ 2 := by exact_mod_cast hint
  have hC0 : C = 0 := descent_mod3 A B C hint'
  have hDw : (D : ℚ) * w = 0 := by rw [← hC, hC0]; simp
  rcases mul_eq_zero.mp hDw with hD0 | hw0
  · exact hD (by exact_mod_cast hD0)
  · exact hw hw0

private lemma exists_xy_of_K2 (α : K2) : ∃ x y : ℚ, α = algebraMap ℚ K2 x + algebraMap ℚ K2 y * AdjoinRoot.root P2 := by
  let pb := AdjoinRoot.powerBasis P2_monic.ne_zero
  have hdim : pb.dim = 2 := P2_deg
  let f := pb.basis.repr α
  have hsum := pb.basis.sum_repr α
  have h2 : ∑ i : Fin pb.dim, f i • pb.basis i =
      f ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ + f ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := by
    let e : Fin 2 ≃ Fin pb.dim := finCongr hdim.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    rfl
  rw [h2] at hsum
  refine ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, ?_⟩
  rw [← hsum]
  simp only [pb, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen, pow_zero, pow_one,
    Algebra.smul_def, mul_one]
  rfl

end OMA_mo_200814

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200814.main) := by
  intro hmain
  obtain ⟨α, hprim, F, hFderiv, hFsplits⟩ := hmain OMA_mo_200814.K2
  obtain ⟨x, y, hα⟩ := OMA_mo_200814.exists_xy_of_K2 α
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hα_rat : α = algebraMap ℚ OMA_mo_200814.K2 x := by rw [hα, hy0, map_zero, zero_mul, add_zero]
    have hmem : α ∈ (⊥ : IntermediateField ℚ OMA_mo_200814.K2) := ⟨x, hα_rat.symm⟩
    have hle : IntermediateField.adjoin ℚ {α} ≤ ⊥ :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)
    rw [hprim] at hle
    have hfr1 : Module.finrank ℚ (⊥ : IntermediateField ℚ OMA_mo_200814.K2) = 1 :=
      IntermediateField.finrank_bot
    have hfr2 : Module.finrank ℚ (⊤ : IntermediateField ℚ OMA_mo_200814.K2) = 2 := by
      rw [(IntermediateField.topEquiv (F := ℚ) (E := OMA_mo_200814.K2)).toLinearEquiv.finrank_eq,
        OMA_mo_200814.K2_finrank]
    have htop_eq : (⊤ : IntermediateField ℚ OMA_mo_200814.K2) = ⊥ := le_antisymm hle bot_le
    rw [htop_eq] at hfr2
    omega
  let Q : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (2 * x) * Polynomial.X + Polynomial.C (x ^ 2 - 2 * y ^ 2)
  have hQ_mon : Q.Monic := by unfold Q; monicity!
  have hQ_deg : Q.natDegree = 2 := by unfold Q; compute_degree!
  have hQ_eval : Polynomial.aeval α Q = 0 := by
    have hr2 : AdjoinRoot.root OMA_mo_200814.P2 ^ 2 = algebraMap ℚ OMA_mo_200814.K2 2 := by
      have h0 : Polynomial.eval₂ (AdjoinRoot.of OMA_mo_200814.P2) (AdjoinRoot.root OMA_mo_200814.P2)
          (Polynomial.X ^ 2 - Polynomial.C 2) = 0 :=
        AdjoinRoot.eval₂_root OMA_mo_200814.P2
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h0
      exact sub_eq_zero.mp h0
    simp only [Q, hα, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    ring_nf
    rw [hr2]
    simp only [← map_mul, ← map_pow, map_ofNat]
    ring
  have hmin_eq : minpoly ℚ α = Q := by
    have hdvd : minpoly ℚ α ∣ Q := minpoly.dvd ℚ α hQ_eval
    have hdeg_le : (minpoly ℚ α).natDegree ≤ 2 := by
      rw [← hQ_deg]; exact Polynomial.natDegree_le_of_dvd hdvd hQ_mon.ne_zero
    have hdeg_ge : 2 ≤ (minpoly ℚ α).natDegree := by
      have hint : IsIntegral ℚ α := ⟨Q, hQ_mon, hQ_eval⟩
      have hfr := IntermediateField.adjoin.finrank hint
      rw [hprim] at hfr
      have htop : Module.finrank ℚ (⊤ : IntermediateField ℚ OMA_mo_200814.K2) = 2 := by
        rw [(IntermediateField.topEquiv (F := ℚ) (E := OMA_mo_200814.K2)).toLinearEquiv.finrank_eq,
          OMA_mo_200814.K2_finrank]
      omega
    obtain ⟨r, hr⟩ := hdvd
    have hmin_mon : (minpoly ℚ α).Monic := minpoly.monic ⟨Q, hQ_mon, hQ_eval⟩
    have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hQ_mon.ne_zero hr
    have hr_deg : r.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul hmin_mon.ne_zero hr_ne
      rw [← hr, hQ_deg] at hmul
      omega
    have hr_mon : r.Monic := by
      have hlc : Q.leadingCoeff = (minpoly ℚ α).leadingCoeff * r.leadingCoeff := by
        rw [hr, Polynomial.leadingCoeff_mul]
      rw [hQ_mon.leadingCoeff, hmin_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [Polynomial.eq_one_of_monic_natDegree_zero hr_mon hr_deg, mul_one] at hr
    exact hr.symm
  rw [hmin_eq] at hFderiv
  have hF_ne : F ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero] at hFderiv
    exact hQ_mon.ne_zero hFderiv.symm
  have hF_deg : F.natDegree = 3 := by
    have hle1 : Q.natDegree ≤ F.natDegree - 1 := by
      rw [← hFderiv]; exact Polynomial.natDegree_derivative_le F
    have hge1 : F.natDegree - 1 ≤ Q.natDegree := by
      by_cases h0 : F.natDegree = 0
      · omega
      · have hc : (Polynomial.derivative F).coeff (F.natDegree - 1) ≠ 0 := by
          rw [Polynomial.coeff_derivative]
          have hsub : F.natDegree - 1 + 1 = F.natDegree := by omega
          rw [hsub]
          have hcast_ne : ((F.natDegree - 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
          exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hF_ne) hcast_ne
        rw [hFderiv] at hc
        exact Polynomial.le_natDegree_of_ne_zero hc
    rw [hQ_deg] at hle1 hge1
    omega
  have hcard : F.roots.card = 3 := by
    rw [← hFsplits.natDegree_eq_card_roots, hF_deg]
  obtain ⟨r₁, r₂, r₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  set c : ℚ := F.leadingCoeff
  have hF_fac : F = Polynomial.C c *
      ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃)) := by
    have hprod := hFsplits.eq_prod_roots
    rw [hroots] at hprod
    simpa [c, mul_assoc] using hprod
  have hderiv_eq : Polynomial.derivative F =
      Polynomial.C c *
        (Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.C (2 * (r₁ + r₂ + r₃)) * Polynomial.X +
          Polynomial.C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) := by
    rw [hF_fac]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, one_mul, mul_one]
    simp only [map_add, map_mul, map_ofNat]
    ring
  rw [hFderiv] at hderiv_eq
  have hc2 := congrArg (fun p : Polynomial ℚ => p.coeff 2) hderiv_eq
  have hc1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hderiv_eq
  have hc0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hderiv_eq
  simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  have hlc : c = 1 / 3 := by linarith
  rw [hlc] at hc1 hc0
  have hx : x = (r₁ + r₂ + r₃) / 3 := by linarith
  rw [hx] at hc0
  apply OMA_mo_200814.rat_no_sol ((2 * r₁ - r₂ - r₃) / 3) ((r₂ - r₃) / 3) (2 * y)
    (by exact mul_ne_zero (by norm_num) hy_ne)
  linear_combination 4 * hc0
