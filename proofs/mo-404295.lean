import OMAStatements.S_mo_404295

open OMA.S_mo_404295 Set Polynomial
open scoped BigOperators

private theorem gaussian_span (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Dense ((Submodule.span ℝ (Set.range (gaussianSample a c))) : Set Tests) := by
  let V := Submodule.span ℝ (Set.range (gaussianSample a c))
  let G : Tests := ⟨fun y => Real.exp (-c*(y : ℝ)^2), by fun_prop⟩
  let B : Tests := ⟨fun y => Real.exp (c*(y : ℝ)^2), by fun_prop⟩
  let M : Tests := ⟨fun y => Real.exp (2*c*a*(y : ℝ)), by fun_prop⟩
  have hpowers (n : ℕ) : G * M^n ∈ V := by
    have he : Real.exp (c*(a*(n : ℝ))^2) • gaussianSample a c n = G * M^n := by
      ext y
      change Real.exp (c*(a*(n : ℝ))^2) * Real.exp (-c*(a*(n : ℝ)-(y : ℝ))^2) =
        Real.exp (-c*(y : ℝ)^2) * Real.exp (2*c*a*(y : ℝ))^n
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← he]
    apply V.smul_mem
    exact Submodule.subset_span (mem_range_self n)
  let A : Subalgebra ℝ Tests := (Polynomial.aeval M).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨(M : Segment → ℝ), ⟨M,⟨X,Polynomial.aeval_X M⟩,rfl⟩,?_⟩
    change Real.exp (2*c*a*(x : ℝ)) ≠ Real.exp (2*c*a*(y : ℝ))
    intro he
    have := Real.exp_injective he
    have hpos : 0 < 2*c*a := by positivity
    exact hxy (Subtype.ext (mul_left_cancel₀ hpos.ne' this))
  have hdense : Dense (A : Set Tests) := by
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe,
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    rfl
  have hpoly (p : Polynomial ℝ) : G * Polynomial.aeval M p ∈ V := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add, mul_add] using V.add_mem hp hq
    | monomial n t =>
      rw [Polynomial.aeval_monomial]
      simpa only [Algebra.smul_def, mul_left_comm] using V.smul_mem t (hpowers n)
  have hsub : (A : Set Tests) ⊆ (fun u : Tests => G*u) ⁻¹' closure (V : Set Tests) := by
    rintro u ⟨p,rfl⟩
    exact subset_closure (hpoly p)
  intro f
  have hf : B*f ∈ (fun u : Tests => G*u) ⁻¹' closure (V : Set Tests) :=
    closure_minimal hsub (isClosed_closure.preimage (continuous_const.mul continuous_id)) (hdense _)
  have hGB : G * B = 1 := by
    ext x
    change Real.exp (-c*(x : ℝ)^2) * Real.exp (c*(x : ℝ)^2) = 1
    rw [← Real.exp_add, show -c*(x : ℝ)^2+c*(x : ℝ)^2=0 by ring, Real.exp_zero]
  change G*(B*f) ∈ closure (V : Set Tests) at hf
  simpa only [← mul_assoc, hGB, one_mul] using hf

private theorem finite_samples (a R : ℝ) (k : ℝ → ℝ) (ha : 0 < a)
    (hk : ∀ t, R < |t| → k t = 0) :
    ∃ S : Finset ℤ, ∀ n : ℤ, n ∉ S → ∀ x : Segment, k (a*(n : ℝ)-(x : ℝ)) = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((R+1)/a)
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨S, ?_⟩
  intro n hn x
  have hlarge : (N : ℝ) < |(n : ℝ)| := by
    apply lt_of_not_ge
    intro habs
    obtain ⟨hl,hu⟩ := abs_le.mp habs
    apply hn
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hx : |(x : ℝ)| ≤ 1 := by simpa only [abs_of_nonneg x.property.1] using x.property.2
  have hbound : a*|(n : ℝ)| ≤ |a*(n : ℝ)-(x : ℝ)|+1 := by
    calc
      _ = |a*(n : ℝ)| := by rw [abs_mul, abs_of_pos ha]
      _ = |(a*(n : ℝ)-(x : ℝ))+(x : ℝ)| := by rw [sub_add_cancel]
      _ ≤ |a*(n : ℝ)-(x : ℝ)|+|(x : ℝ)| := abs_add_le _ _
      _ ≤ _ := add_le_add_right hx _
  apply hk
  have hN' := (div_lt_iff₀ ha).mp hN
  have hn' := mul_lt_mul_of_pos_left hlarge ha
  linarith

private theorem finite_constraints (S : Finset ℤ) (L : ℤ → Tests →ₗ[ℝ] ℝ)
    (hL : ∀ n ∉ S, L n = 0) : ∃ u : Tests, u ≠ 0 ∧ ∀ n, L n u = 0 := by
  classical
  let m := Fintype.card S
  let P : (Fin (m+1) → ℝ) →ₗ[ℝ] Polynomial ℝ :=
    ∑ i : Fin (m+1), (Polynomial.monomial i.val).comp (LinearMap.proj i)
  let Q : (Fin (m+1) → ℝ) →ₗ[ℝ] Tests :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1)).toLinearMap.comp P
  have hcoeff (v : Fin (m+1) → ℝ) (i : Fin (m+1)) : (P v).coeff i.val = v i := by
    simp only [P, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [show j.val ≠ i.val from fun he => hj (Fin.ext he)]
    · simp
  have hQ (v : Fin (m+1) → ℝ) (hv : Q v = 0) : v = 0 := by
    have hroot : P v = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
      (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).mono (fun x hx => by
        have h := ContinuousMap.congr_fun hv ⟨x,hx⟩
        exact h)
    funext i
    rw [← hcoeff v i, hroot, Polynomial.coeff_zero]
    rfl
  let T : Tests →ₗ[ℝ] (S → ℝ) := LinearMap.pi (fun i : S => L i.val)
  have hx : ∃ v, v ≠ 0 ∧ (T.comp Q) v = 0 := by
    by_contra! h
    have hi : Function.Injective (T.comp Q) := by
      intro x y he
      by_contra hn
      have hzero : (T.comp Q) (x-y) = 0 := by rw [map_sub, he, sub_self]
      exact h (x-y) (sub_ne_zero.mpr hn) hzero
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    exact (Nat.not_succ_le_self m) hd
  obtain ⟨v,hv,hh⟩ := hx
  refine ⟨Q v, fun he => hv (hQ v he), fun n => ?_⟩
  by_cases hn : n ∈ S
  · exact congrFun hh (⟨n,hn⟩ : S)
  · rw [hL n hn]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_404295.main :=
  ⟨gaussian_span, finite_samples, finite_constraints⟩
