import OMAStatements.S_mo_483771

open OMA.S_mo_483771
open scoped BigOperators

-- The orbit interpolation argument follows Etingof et al., Introduction to
-- Representation Theory, Problem 3.26, as cited at https://mathoverflow.net/a/192103.
theorem OMA.solution : type_of% @OMA.S_mo_483771.main := by
  intro G V W _ _ _ _ _ _ ρ hρ σ _
  classical
  letI : Fintype G := Fintype.ofFinite G
  -- Choose a vector moved by every nonidentity element.
  let difference (g : {g : G // g ≠ 1}) : V →ₗ[ℂ] V := ρ 1 - ρ g
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun g => LinearMap.ker (difference g)) (by
      intro g hg
      exact g.property ((hρ (sub_eq_zero.mp (LinearMap.ker_eq_top.mp hg))).symm))
  -- One linear functional separates this vector from the rest of its orbit.
  let separation (g : {g : G // g ≠ 1}) := Module.Dual.eval ℂ V (difference g v)
  obtain ⟨φ, hφ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists separation (by
    intro g
    exact Module.Projective.exists_dual_ne_zero ℂ (hv g))
  let c (g : G) := φ (ρ g v)
  have hc (g : G) (hg : g ≠ 1) : c 1 - c g ≠ 0 := by
    simpa only [separation, difference, Module.Dual.eval_apply, LinearMap.sub_apply, map_sub, c]
      using hφ ⟨g, hg⟩

  haveI : Nontrivial W := by
    letI : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) σ.asModule
    exact σ.asModuleEquiv.injective.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℂ hw

  -- Average a rank-one map into each degree to obtain an intertwining map.
  let tensor (n : ℕ) := SymmetricPower.tprod ℂ (fun _ : Fin n => v)
  let averageLinear (n : ℕ) : W →ₗ[ℂ] SymmetricPower ℂ (Fin n) V :=
    ∑ g : G, (ψ.comp (σ g⁻¹)).smulRight (symmetricPower ρ n g (tensor n))
  have havg (n : ℕ) (u : W) :
      averageLinear n u = ∑ g : G, ψ (σ g⁻¹ u) • symmetricPower ρ n g (tensor n) := by
    simp only [averageLinear, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply]
  let average (n : ℕ) : Representation.IntertwiningMap σ (symmetricPower ρ n) :=
    (averageLinear n).intertwiningMap_of_isIntertwiningMap σ (symmetricPower ρ n) (by
      intro h u
      rw [havg, havg, map_sum]
      symm
      apply Fintype.sum_equiv (Equiv.mulLeft h)
      intro g
      have hσ : σ (h * g)⁻¹ (σ h u) = σ g⁻¹ u := by
        rw [← Module.End.mul_apply, ← map_mul]
        simp [mul_inv_rev, mul_assoc]
      have hρ' : symmetricPower ρ n (h * g) (tensor n) =
          symmetricPower ρ n h (symmetricPower ρ n g (tensor n)) := by
        rw [map_mul, Module.End.mul_apply]
      rw [map_smul]
      change ψ (σ g⁻¹ u) • symmetricPower ρ n h (symmetricPower ρ n g (tensor n)) =
        ψ (σ (h * g)⁻¹ (σ h u)) • symmetricPower ρ n (h * g) (tensor n)
      rw [hσ, hρ'])

  -- On a pure symmetric tensor, evaluation multiplies the evaluations of its factors.
  let products (n : ℕ) :=
    (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap (fun _ => φ)
  let evaluate (n : ℕ) := liftSymmetric (products n) (by
    intro e u
    change (∏ i, φ (u (e i))) = ∏ i, φ (u i)
    exact Fintype.prod_equiv e _ _ (fun _ => rfl))
  have hevaluate (n : ℕ) (g : G) :
      evaluate n (symmetricPower ρ n g (tensor n)) = c g ^ n := by
    have ha : symmetricPower ρ n g (tensor n) =
        SymmetricPower.tprod ℂ (fun _ : Fin n => ρ g v) :=
      PiTensorProduct.lift.tprod
        (φ := (SymmetricPower.tprod ℂ).compLinearMap (fun _ : Fin n => ρ g))
        (fun _ => v)
    rw [ha]
    calc
      _ = products n (fun _ : Fin n => ρ g v) :=
        PiTensorProduct.lift.tprod (φ := products n) (fun _ => ρ g v)
      _ = c g ^ n := by
        simp [products, MultilinearMap.mkPiAlgebra_apply, c]

  by_contra h
  have hzero (n : ℕ) : average n = 0 := by
    rcases Representation.IsIrreducible.injective_or_eq_zero (average n) with hi | hz
    · exact (h ⟨n, average n, hi⟩).elim
    · exact hz
  let weight (g : G) := ψ (σ g⁻¹ w)
  have hweight : weight 1 = 1 := by simpa [weight] using hψ
  have hpowers (n : ℕ) : ∑ g : G, weight g * c g ^ n = 0 := by
    have ht : averageLinear n w = 0 :=
      congrArg (fun f : Representation.IntertwiningMap σ (symmetricPower ρ n) => f w) (hzero n)
    have he := congrArg (evaluate n) ht
    rw [havg, map_sum, map_zero] at he
    simpa only [map_smul, hevaluate, smul_eq_mul, weight] using he

  -- A polynomial vanishing at each other orbit value isolates the identity.
  have hpolynomial (p : Polynomial ℂ) :
      ∑ g : G, weight g * p.eval (c g) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      calc
        _ = ∑ g : G, a * (weight g * c g ^ n) :=
          Finset.sum_congr rfl fun g _ => mul_left_comm (weight g) a (c g ^ n)
        _ = 0 := by rw [← Finset.mul_sum, hpowers, mul_zero]
  let others : Finset G := Finset.univ.erase 1
  let p : Polynomial ℂ := ∏ g ∈ others, (Polynomial.X - Polynomial.C (c g))
  have hp (g : G) : p.eval (c g) = ∏ h ∈ others, (c g - c h) := by
    simp [p, Polynomial.eval_prod]
  have hvanish (g : G) (hg : g ≠ 1) : p.eval (c g) = 0 := by
    rw [hp]
    exact Finset.prod_eq_zero (by simp [others, hg]) (sub_self _)
  have hnonzero : p.eval (c 1) ≠ 0 := by
    rw [hp]
    exact Finset.prod_ne_zero_iff.mpr fun g hg => hc g (Finset.ne_of_mem_erase hg)
  apply hnonzero
  have hsum := hpolynomial p
  rw [Finset.sum_eq_single (1 : G) (fun g _ hg => by rw [hvanish g hg, mul_zero])
    (by simp), hweight, one_mul] at hsum
  exact hsum
