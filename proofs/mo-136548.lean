import OMAStatements.S_mo_136548

/-!
# Proof of mo-136548

Let `W₀ = WittVector p (ZMod p)`, `W₁ = WittVector p k₁`, `W = WittVector p k`, and
`WL i = WittVector p (l i)`.
1. Every finite extension `E` of a perfect field `F` of characteristic `p` satisfies
   `PerfectRing E p` (proved via `F`-linear independence of `b i ↦ (b i) ^ p`).
2. Lifting an `F`-basis `b : Basis ι F E` via `WittVector.teichmuller p (b i)` gives a
   `W(F)`-linear equivalence `(ι → W(F)) ≃ₗ[W(F)] W(E)` (`wittBasisEquiv`), proved via
   valuation factoring (`WittVector.exists_eq_pow_p_mul`) for injectivity and `p`-adic
   completeness (`WittVector.isAdicCompleteIdealSpanP`) for surjectivity.
3. Lifting `k₁ →+* l i` and `k →+* l i` via `WittVector.map` yields a `W`-linear ring
   homomorphism `Φ : W₁ ⊗[W₀] W →+* Π i, WL i`. In the lifted bases of common finite rank,
   the matrix `M` of `Φ` reduces under `WittVector.constantCoeff` to the invertible matrix of
   `e : k₁ ⊗[ZMod p] k ≃+* Π i, l i`. Thus `constantCoeff M.det ≠ 0`, hence `IsUnit M.det`
   by `WittVector.isUnit_of_coeff_zero_ne_zero`, so `M` and `Φ` are bijective.
4. Base-changing along `WittVector.equiv p : W₀ ≃+* ℤ_[p]` yields `W₁ ⊗[ℤ_[p]] W ≃+* Π i, WL i`.
-/

open scoped TensorProduct

namespace OMA.Mo136548

section PerfectExt

private lemma perfectRing_of_finite_ext (p : ℕ) [Fact p.Prime]
    (F E : Type) [Field F] [CharP F p] [PerfectRing F p]
    [Field E] [Algebra F E] [Module.Finite F E] :
    PerfectRing E p := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  refine PerfectRing.ofSurjective E p fun y => ?_
  let b := Module.Free.chooseBasis F E
  let f : Module.Free.ChooseBasisIndex F E → E := fun i => (b i) ^ p
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let c' : Module.Free.ChooseBasisIndex F E → F := fun j => (frobeniusEquiv F p).symm (c j)
    have hpow : (∑ j, c' j • b j) ^ p = 0 := by
      rw [← frobenius_def, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc
      rw [frobenius_def, smul_pow, Algebra.smul_def, Algebra.smul_def, frobeniusEquiv_symm_pow_p]
    have hsum0 : ∑ j, c' j • b j = 0 := eq_zero_of_pow_eq_zero hpow
    have hcj' : c' i = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) c' hsum0 i
    simpa [c'] using congr_arg (frobenius F p) hcj'
  have hspan : Submodule.span F (Set.range f) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank
    rw [Module.finrank_eq_card_basis b]
  have hy_mem : y ∈ Submodule.span F (Set.range f) := by rw [hspan]; trivial
  have hspan_eq : Submodule.span F (Set.range f) =
      LinearMap.range (Fintype.linearCombination F f) :=
    (Fintype.range_linearCombination F f).symm
  rw [hspan_eq] at hy_mem
  obtain ⟨c, hc⟩ := hy_mem
  refine ⟨∑ j, ((frobeniusEquiv F p).symm (c j)) • b j, ?_⟩
  rw [frobenius_def, ← hc, Fintype.linearCombination_apply]
  change (∑ j, ((frobeniusEquiv F p).symm (c j)) • b j) ^ p = ∑ j, c j • (b j) ^ p
  rw [← frobenius_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frobenius_def, smul_pow, Algebra.smul_def, Algebra.smul_def, frobeniusEquiv_symm_pow_p]

end PerfectExt

section WittBasis

private lemma map_mem_span_p_pow {p : ℕ} [Fact p.Prime] {F E : Type}
    [CommRing F] [CommRing E] (φ : F →+* E) {n : ℕ} {x : WittVector p F}
    (hx : x ∈ Ideal.span {(p : WittVector p F) ^ n}) :
    WittVector.map φ x ∈ Ideal.span {(p : WittVector p E) ^ n} := by
  rw [Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨u, rfl⟩ := hx
  exact ⟨WittVector.map φ u, by simp⟩

private lemma constantCoeff_map {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : WittVector p R) :
    WittVector.constantCoeff (WittVector.map φ x) = φ (WittVector.constantCoeff x) := by
  rw [WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, WittVector.map_coeff]

private noncomputable def witt_linear_equiv (p : ℕ) [Fact p.Prime]
    (F E : Type) [Field F] [CharP F p] [PerfectRing F p]
    [Field E] [CharP E p] [PerfectRing E p] [Algebra F E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) :
    letI : Algebra (WittVector p F) (WittVector p E) :=
      (WittVector.map (algebraMap F E)).toAlgebra
    (ι → WittVector p F) ≃ₗ[WittVector p F] WittVector p E := by
  classical
  letI : Algebra (WittVector p F) (WittVector p E) :=
    (WittVector.map (algebraMap F E)).toAlgebra
  let e : ι → WittVector p E := fun i => WittVector.teichmuller p (b i)
  let S : (ι → WittVector p F) →ₗ[WittVector p F] WittVector p E :=
    { toFun := fun c => ∑ i, c i • e i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hInj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    have hs : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
      rw [Finset.filter_nonempty_iff]
      by_contra h
      push Not at h
      exact hc0 (funext fun i => by simpa using h i)
    let s := Finset.univ.filter fun i => c i ≠ 0
    have hfac : ∀ i : ι, ∃ (n : ℕ) (u : WittVector p F),
        (c i ≠ 0 → u.coeff 0 ≠ 0) ∧ c i = (p : WittVector p F) ^ n * u := fun i => by
      by_cases hi : c i = 0
      · exact ⟨0, 0, fun h => (h hi).elim, by simp [hi]⟩
      · obtain ⟨n, u, hu, hcu⟩ := WittVector.exists_eq_pow_p_mul (c i) hi
        exact ⟨n, u, fun _ => hu, hcu⟩
    choose v u hu hc_eq using hfac
    let m := s.inf' hs v
    obtain ⟨i₀, hi₀s, hi₀m⟩ := Finset.exists_mem_eq_inf' hs v
    have hi₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀s).2
    let c' : ι → WittVector p F := fun i =>
      if c i ≠ 0 then (p : WittVector p F) ^ (v i - m) * u i else 0
    have hc_mul : ∀ i, c i = (p : WittVector p F) ^ m * c' i := fun i => by
      by_cases hi : c i = 0
      · simp [c', hi]
      · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hm_le : m ≤ v i := Finset.inf'_le v his
        simp only [c', if_pos hi, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm_le]
        exact hc_eq i
    have hp_mul : (p : WittVector p E) ^ m * S c' = 0 := by
      calc
        (p : WittVector p E) ^ m * S c'
          = ∑ i, ((p : WittVector p E) ^ m * (WittVector.map (algebraMap F E) (c' i) * e i)) := by
            simp only [S, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Algebra.smul_def,
              RingHom.algebraMap_toAlgebra]
        _ = ∑ i, WittVector.map (algebraMap F E) (c i) * e i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hc_mul i, map_mul, map_pow, map_natCast, mul_assoc]
        _ = S c := by
          simp only [S, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def,
            RingHom.algebraMap_toAlgebra]
        _ = 0 := hc
    have hp_ne : (p : WittVector p E) ^ m ≠ 0 := pow_ne_zero m (fun h => by
      have := WittVector.coeff_p_one p E
      rw [h, WittVector.zero_coeff] at this
      exact one_ne_zero this.symm)
    have hSc' : S c' = 0 := (mul_eq_zero.mp hp_mul).resolve_left hp_ne
    have hcc := congr_arg WittVector.constantCoeff hSc'
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_sum, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra, map_mul, constantCoeff_map] at hcc
    have hlin : ∑ i, (c' i).coeff 0 • b i = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hcc
      rw [Algebra.smul_def, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero]
    have hc'i₀ : (c' i₀).coeff 0 = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i => (c' i).coeff 0) hlin i₀
    have hu₀ : (c' i₀).coeff 0 = (u i₀).coeff 0 := by
      simp only [c', if_pos hi₀_ne, m, s, hi₀m, Nat.sub_self, pow_zero, one_mul]
    exact hu i₀ hi₀_ne (hu₀ ▸ hc'i₀)
  have hSurj : Function.Surjective S := fun y => by
    have hex_step : ∀ w : WittVector p E,
        ∃ (r : ι → WittVector p F) (w' : WittVector p E),
          w - S r = (p : WittVector p E) * w' := fun w => by
      let r : ι → WittVector p F := fun i =>
        WittVector.teichmuller p (b.repr (WittVector.constantCoeff w) i)
      have hsub0 : (w - S r).coeff 0 = 0 := by
        have hcc : WittVector.constantCoeff (w - S r) = 0 := by
          rw [map_sub, sub_eq_zero]
          have hSr : WittVector.constantCoeff (S r) =
              ∑ i, b.repr (WittVector.constantCoeff w) i • b i := by
            simp only [S, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Algebra.smul_def,
              RingHom.algebraMap_toAlgebra, map_mul, constantCoeff_map]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
              WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
          rw [hSr, b.sum_repr]
        exact hcc
      obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton.mp
        ((WittVector.mem_span_p_iff_coeff_zero_eq_zero (w - S r)).mpr hsub0)
      exact ⟨r, w', hw'⟩
    choose stepR stepW hstep using hex_step
    let seq : ℕ → (ι → WittVector p F) × WittVector p E :=
      Nat.rec (0, y) fun _ prev => (stepR prev.2, stepW prev.2)
    let rSeq : ℕ → ι → WittVector p F := fun n => (seq (n + 1)).1
    let ySeq : ℕ → WittVector p E := fun n => (seq n).2
    have hySeq : ∀ n : ℕ, ySeq n - S (rSeq n) = (p : WittVector p E) * ySeq (n + 1) :=
      fun n => hstep (ySeq n)
    let sSeq : ℕ → ι → WittVector p F := fun n i =>
      ∑ k ∈ Finset.range n, (p : WittVector p F) ^ k * rSeq k i
    have hcauchy : ∀ i : ι, ∀ ⦃m n : ℕ⦄, m ≤ n →
        sSeq m i ≡ sSeq n i [SMOD (Ideal.span {(p : WittVector p F)} ^ m)] := by
      intro i m n hmn
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have hdiff : sSeq m i - sSeq n i =
          -(∑ k ∈ Finset.Ico m n, (p : WittVector p F) ^ k * rSeq k i) := by
        simp only [sSeq, ← Finset.sum_range_add_sum_Ico _ hmn]
        ring
      rw [hdiff, dvd_neg]
      refine Finset.dvd_sum fun k hk => ?_
      have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hmk) _
    have hex_c : ∀ i : ι, ∃ cᵢ : WittVector p F, ∀ n : ℕ,
        cᵢ - sSeq n i ∈ Ideal.span {(p : WittVector p F) ^ n} := fun i => by
      obtain ⟨cᵢ, hcᵢ⟩ := WittVector.isAdicCompleteIdealSpanP.prec' (fun n => sSeq n i)
        (fun {m n} hmn => by rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact hcauchy i hmn)
      refine ⟨cᵢ, fun n => ?_⟩
      have h := hcᵢ n
      rw [Ideal.smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow] at h
      simpa [neg_sub] using (Ideal.span {(p : WittVector p F) ^ n}).neg_mem h
    choose c hc_mod using hex_c
    refine ⟨c, ?_⟩
    have hy_sum : ∀ n : ℕ, y - S (sSeq n) = (p : WittVector p E) ^ n * ySeq n := fun n => by
      induction n with
      | zero =>
        have hs0 : sSeq 0 = 0 := by ext i; simp [sSeq]
        simp [hs0, ySeq, seq]
      | succ k ih =>
        have hs_succ : sSeq (k + 1) = sSeq k + (p : WittVector p F) ^ k • rSeq k := by
          ext i
          simp [sSeq, Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hs_succ, map_add, map_smul, ← sub_sub, ih]
        have hmul : (p : WittVector p F) ^ k • S (rSeq k) =
            (p : WittVector p E) ^ k * S (rSeq k) := by
          simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        rw [hmul, ← mul_sub, hySeq k, pow_succ']
        ring
    have hdiff_mod : ∀ n : ℕ, S c - y ∈ Ideal.span {(p : WittVector p E)} ^ n := fun n => by
      rw [Ideal.span_singleton_pow]
      have h1 : S c - S (sSeq n) ∈ Ideal.span {(p : WittVector p E) ^ n} := by
        rw [← map_sub]
        simp only [S, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def,
          RingHom.algebraMap_toAlgebra]
        refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
        exact map_mem_span_p_pow (algebraMap F E) (hc_mod i n)
      have h2 : y - S (sSeq n) ∈ Ideal.span {(p : WittVector p E) ^ n} := by
        rw [hy_sum n, Ideal.mem_span_singleton]
        exact ⟨ySeq n, rfl⟩
      have heq : S c - y = (S c - S (sSeq n)) - (y - S (sSeq n)) := by ring
      rw [heq]
      exact Ideal.sub_mem _ h1 h2
    have := WittVector.isAdicCompleteIdealSpanP.haus' (S c - y) (fun n => by
      simpa [Ideal.mul_top, SModEq.zero] using hdiff_mod n)
    exact sub_eq_zero.mp this
  exact LinearEquiv.ofBijective S ⟨hInj, hSurj⟩

private lemma constantCoeff_witt_linear_equiv (p : ℕ) [Fact p.Prime]
    (F E : Type) [Field F] [CharP F p] [PerfectRing F p]
    [Field E] [CharP E p] [PerfectRing E p] [Algebra F E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (c : ι → WittVector p F) :
    letI : Algebra (WittVector p F) (WittVector p E) :=
      (WittVector.map (algebraMap F E)).toAlgebra
    WittVector.constantCoeff (witt_linear_equiv p F E b c) =
      b.equivFun.symm (fun i => WittVector.constantCoeff (c i)) := by
  let _instA : Algebra (WittVector p F) (WittVector p E) :=
    (WittVector.map (algebraMap F E)).toAlgebra
  change WittVector.constantCoeff (∑ i, c i • WittVector.teichmuller p (b i)) = _
  simp only [map_sum, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
    Module.Basis.equivFun_symm_apply]
  rfl

end WittBasis

section MainProof

private noncomputable def baseChange_tensor (p : ℕ) [Fact p.Prime]
    (k₁ k : Type) [Field k₁] [CharP k₁ p] [Algebra (ZMod p) k₁]
    [Field k] [CharP k p] [Algebra (ZMod p) k] :
    letI := ((WittVector.map (algebraMap (ZMod p) k₁)).comp
      (WittVector.equiv p).symm.toRingHom).toAlgebra
    letI := ((WittVector.map (algebraMap (ZMod p) k)).comp
      (WittVector.equiv p).symm.toRingHom).toAlgebra
    letI : Algebra (WittVector p (ZMod p)) (WittVector p k₁) :=
      (WittVector.map (algebraMap (ZMod p) k₁)).toAlgebra
    letI : Algebra (WittVector p (ZMod p)) (WittVector p k) :=
      (WittVector.map (algebraMap (ZMod p) k)).toAlgebra
    WittVector p k₁ ⊗[ℤ_[p]] WittVector p k ≃+*
      WittVector p k₁ ⊗[WittVector p (ZMod p)] WittVector p k := by
  letI := ((WittVector.map (algebraMap (ZMod p) k₁)).comp
    (WittVector.equiv p).symm.toRingHom).toAlgebra
  letI := ((WittVector.map (algebraMap (ZMod p) k)).comp
    (WittVector.equiv p).symm.toRingHom).toAlgebra
  letI : Algebra (WittVector p (ZMod p)) (WittVector p k₁) :=
    (WittVector.map (algebraMap (ZMod p) k₁)).toAlgebra
  letI : Algebra (WittVector p (ZMod p)) (WittVector p k) :=
    (WittVector.map (algebraMap (ZMod p) k)).toAlgebra
  let σ : ℤ_[p] ≃+* WittVector p (ZMod p) := (WittVector.equiv p).symm
  let T₁ := WittVector p k₁ ⊗[ℤ_[p]] WittVector p k
  let T₂ := WittVector p k₁ ⊗[WittVector p (ZMod p)] WittVector p k
  let bilin₁ : WittVector p k₁ →ₗ[ℤ_[p]] (WittVector p k →ₗ[ℤ_[p]] T₂) :=
    { toFun := fun x =>
        { toFun := fun y => x ⊗ₜ[WittVector p (ZMod p)] y
          map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
          map_smul' := fun r y => by
            rw [RingHom.id_apply]
            change x ⊗ₜ[WittVector p (ZMod p)] (r • y) = r • (x ⊗ₜ[WittVector p (ZMod p)] y)
            rw [TensorProduct.smul_tmul']
            have hx : r • x = (σ r) • x := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
            have hy : r • y = (σ r) • y := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
            rw [hx, hy, TensorProduct.smul_tmul] }
      map_add' := fun _ _ => by ext y; exact TensorProduct.add_tmul _ _ _
      map_smul' := fun r x => by
        ext y
        rw [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.smul_tmul'] }
  let ψ₁_lin : T₁ →ₗ[ℤ_[p]] T₂ := TensorProduct.lift bilin₁
  have hψ₁ : ∀ x y, ψ₁_lin (x ⊗ₜ[ℤ_[p]] y) = x ⊗ₜ[WittVector p (ZMod p)] y :=
    fun x y => TensorProduct.lift.tmul x y
  let ψ₁ : T₁ →+* T₂ :=
    { toFun := ψ₁_lin
      map_one' := hψ₁ 1 1
      map_mul' := fun a b => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul x₁ y₁ =>
          induction b using TensorProduct.induction_on with
          | zero => simp
          | tmul x₂ y₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, hψ₁, hψ₁, hψ₁,
              Algebra.TensorProduct.tmul_mul_tmul]
          | add b₁ b₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | add a₁ a₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
      map_zero' := ψ₁_lin.map_zero
      map_add' := ψ₁_lin.map_add }
  let bilin₂ : WittVector p k₁ →ₗ[WittVector p (ZMod p)] (WittVector p k →ₗ[WittVector p (ZMod p)] T₁) :=
    { toFun := fun x =>
        { toFun := fun y => x ⊗ₜ[ℤ_[p]] y
          map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
          map_smul' := fun r y => by
            rw [RingHom.id_apply]
            change x ⊗ₜ[ℤ_[p]] (r • y) = r • (x ⊗ₜ[ℤ_[p]] y)
            rw [TensorProduct.smul_tmul']
            have hx : r • x = (σ.symm r) • x := by
              rw [Algebra.smul_def, Algebra.smul_def]
              change WittVector.map (algebraMap (ZMod p) k₁) r * x =
                WittVector.map (algebraMap (ZMod p) k₁) (σ (σ.symm r)) * x
              simp [σ]
            have hy : r • y = (σ.symm r) • y := by
              rw [Algebra.smul_def, Algebra.smul_def]
              change WittVector.map (algebraMap (ZMod p) k) r * y =
                WittVector.map (algebraMap (ZMod p) k) (σ (σ.symm r)) * y
              simp [σ]
            rw [hx, hy, TensorProduct.smul_tmul] }
      map_add' := fun _ _ => by ext y; exact TensorProduct.add_tmul _ _ _
      map_smul' := fun r x => by
        ext y
        rw [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.smul_tmul'] }
  let ψ₂_lin : T₂ →ₗ[WittVector p (ZMod p)] T₁ := TensorProduct.lift bilin₂
  have hψ₂ : ∀ x y, ψ₂_lin (x ⊗ₜ[WittVector p (ZMod p)] y) = x ⊗ₜ[ℤ_[p]] y :=
    fun x y => TensorProduct.lift.tmul x y
  let ψ₂ : T₂ →+* T₁ :=
    { toFun := ψ₂_lin
      map_one' := hψ₂ 1 1
      map_mul' := fun a b => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul x₁ y₁ =>
          induction b using TensorProduct.induction_on with
          | zero => simp
          | tmul x₂ y₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, hψ₂, hψ₂, hψ₂,
              Algebra.TensorProduct.tmul_mul_tmul]
          | add b₁ b₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | add a₁ a₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
      map_zero' := ψ₂_lin.map_zero
      map_add' := ψ₂_lin.map_add }
  exact {
    toFun := ψ₁
    invFun := ψ₂
    left_inv := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        show ψ₂_lin (ψ₁_lin (x ⊗ₜ[ℤ_[p]] y)) = x ⊗ₜ[ℤ_[p]] y
        rw [hψ₁, hψ₂]
      | add x y hx hy => simp [map_add, hx, hy]
    right_inv := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        show ψ₁_lin (ψ₂_lin (x ⊗ₜ[WittVector p (ZMod p)] y)) = x ⊗ₜ[WittVector p (ZMod p)] y
        rw [hψ₂, hψ₁]
      | add x y hx hy => simp [map_add, hx, hy]
    map_mul' := ψ₁.map_mul
    map_add' := ψ₁.map_add }

private noncomputable def tensorFunEquiv
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing M] [Algebra R M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (eM : (ι → R) ≃ₗ[R] M) :
    letI : Algebra S (M ⊗[R] S) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
    (ι → S) ≃ₗ[S] (M ⊗[R] S) := by
  letI : Algebra S (M ⊗[R] S) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  let fwd : (ι → S) →ₗ[S] (M ⊗[R] S) :=
    { toFun := fun c => ∑ i, (eM (Pi.single i 1)) ⊗ₜ[R] (c i)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (eM (Pi.single i 1)) ⊗ₜ[R] (s * c i) =
          (1 ⊗ₜ[R] s) * ((eM (Pi.single i 1)) ⊗ₜ[R] (c i))
        simp [Algebra.TensorProduct.tmul_mul_tmul] }
  let bwd_bilin : M →ₗ[R] (S →ₗ[R] (ι → S)) :=
    { toFun := fun m =>
        { toFun := fun s i => algebraMap R S (eM.symm m i) * s
          map_add' := fun s₁ s₂ => by ext i; simp [mul_add]
          map_smul' := fun r s => by ext i; simp [Algebra.smul_def, mul_left_comm] }
      map_add' := fun m₁ m₂ => by ext s i; simp [add_mul]
      map_smul' := fun r m => by
        ext s i
        rw [LinearMap.coe_mk, AddHom.coe_mk, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
        simp [Algebra.smul_def, mul_assoc] }
  let bwd : (M ⊗[R] S) →ₗ[S] (ι → S) :=
    { toFun := TensorProduct.lift bwd_bilin
      map_add' := (TensorProduct.lift bwd_bilin).map_add
      map_smul' := fun s x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul m s' =>
          change TensorProduct.lift bwd_bilin ((1 ⊗ₜ[R] s) * (m ⊗ₜ[R] s')) =
            s • TensorProduct.lift bwd_bilin (m ⊗ₜ[R] s')
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          ext i
          simp [bwd_bilin, mul_left_comm]
        | add x y hx hy => simp [smul_add, map_add, hx, hy] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m s =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, LinearMap.coe_mk, AddHom.coe_mk,
        bwd, TensorProduct.lift.tmul, bwd_bilin]
      have hm : m = ∑ j, eM.symm m j • eM (Pi.single j 1) := by
        have hvec : eM.symm m = ∑ j, eM.symm m j • (Pi.single j 1 : ι → R) := by
          ext a; simp [Pi.single_apply]
        conv_lhs => rw [← eM.apply_symm_apply m, hvec, map_sum]
        simp_rw [map_smul]
      conv_rhs => rw [hm]
      simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Algebra.smul_def]
    | add x y hx hy => simp [map_add, hx, hy]
  · ext c i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
      fwd, map_sum, TensorProduct.lift.tmul, bwd_bilin, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [eM.symm_apply_apply]
    · intro j _ hji
      simp [eM.symm_apply_apply, Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private noncomputable def mainEquiv (p : ℕ) [Fact p.Prime]
    (k₁ k : Type) [Field k₁] [Finite k₁] [CharP k₁ p] [Algebra (ZMod p) k₁]
    [Field k] [PerfectField k] [CharP k p] [Algebra (ZMod p) k]
    (n : ℕ) (l : Fin n → Type) [∀ i, Field (l i)] [∀ i, Algebra k (l i)]
    [∀ i, Module.Finite k (l i)]
    (e : k₁ ⊗[ZMod p] k ≃+* Π i : Fin n, l i)
    (he : ∀ (c : k) (i : Fin n), (e (1 ⊗ₜ[ZMod p] c)) i = algebraMap k (l i) c) :
    letI := ((WittVector.map (algebraMap (ZMod p) k₁)).comp
      (WittVector.equiv p).symm.toRingHom).toAlgebra
    letI := ((WittVector.map (algebraMap (ZMod p) k)).comp
      (WittVector.equiv p).symm.toRingHom).toAlgebra
    WittVector p k₁ ⊗[ℤ_[p]] WittVector p k ≃+* Π i : Fin n, WittVector p (l i) := by
  letI := ((WittVector.map (algebraMap (ZMod p) k₁)).comp
    (WittVector.equiv p).symm.toRingHom).toAlgebra
  letI := ((WittVector.map (algebraMap (ZMod p) k)).comp
    (WittVector.equiv p).symm.toRingHom).toAlgebra
  letI : Algebra (WittVector p (ZMod p)) (WittVector p k₁) :=
    (WittVector.map (algebraMap (ZMod p) k₁)).toAlgebra
  letI : Algebra (WittVector p (ZMod p)) (WittVector p k) :=
    (WittVector.map (algebraMap (ZMod p) k)).toAlgebra
  let eBC := baseChange_tensor p k₁ k
  haveI : PerfectField k₁ := PerfectField.ofFinite
  haveI : PerfectRing k₁ p := PerfectField.toPerfectRing p
  haveI : PerfectRing k p := PerfectField.toPerfectRing p
  haveI : PerfectField (ZMod p) := PerfectField.ofFinite
  haveI : PerfectRing (ZMod p) p := PerfectField.toPerfectRing p
  haveI : ∀ i, CharP (l i) p := fun i =>
    charP_of_injective_algebraMap (algebraMap k (l i)).injective p
  haveI : ∀ i, PerfectRing (l i) p := fun i => perfectRing_of_finite_ext p k (l i)
  classical
  let b₁ := Module.Free.chooseBasis (ZMod p) k₁
  let ι₁ := Module.Free.ChooseBasisIndex (ZMod p) k₁
  let bL := fun i => Module.Free.chooseBasis k (l i)
  let ιL := fun i => Module.Free.ChooseBasisIndex k (l i)
  let e₁ : (ι₁ → WittVector p (ZMod p)) ≃ₗ[WittVector p (ZMod p)] WittVector p k₁ :=
    witt_linear_equiv p (ZMod p) k₁ b₁
  letI : ∀ i, Algebra (WittVector p k) (WittVector p (l i)) := fun i =>
    (WittVector.map (algebraMap k (l i))).toAlgebra
  let eL : ∀ i, (ιL i → WittVector p k) ≃ₗ[WittVector p k] WittVector p (l i) := fun i =>
    witt_linear_equiv p k (l i) (bL i)
  letI : Algebra (WittVector p k) (WittVector p k₁ ⊗[WittVector p (ZMod p)] WittVector p k) :=
    Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  letI : Algebra k (k₁ ⊗[ZMod p] k) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  let e_dom : (ι₁ → WittVector p k) ≃ₗ[WittVector p k]
      (WittVector p k₁ ⊗[WittVector p (ZMod p)] WittVector p k) :=
    tensorFunEquiv e₁
  let e_dom_k : (ι₁ → k) ≃ₗ[k] (k₁ ⊗[ZMod p] k) :=
    tensorFunEquiv b₁.equivFun.symm
  let eAlg : (k₁ ⊗[ZMod p] k) ≃ₐ[k] (Π i : Fin n, l i) :=
    { e with
      commutes' := fun c => by
        ext i
        exact he c i }
  let e_pi_k : ((Σ i, ιL i) → k) ≃ₗ[k] (Π i : Fin n, l i) :=
    (LinearEquiv.piCurry k (fun _ _ => k)).trans
      (LinearEquiv.piCongrRight fun i => (bL i).equivFun.symm)
  let e_pi_W : ((Σ i, ιL i) → WittVector p k) ≃ₗ[WittVector p k] (Π i : Fin n, WittVector p (l i)) :=
    (LinearEquiv.piCurry (WittVector p k) (fun _ _ => WittVector p k)).trans
      (LinearEquiv.piCongrRight eL)
  have hcard : Fintype.card ι₁ = Fintype.card (Σ i, ιL i) := by
    have hfin := (e_dom_k.trans (eAlg.toLinearEquiv.trans e_pi_k.symm)).finrank_eq
    simpa [Module.finrank_fintype_fun_eq_card] using hfin
  let idxEquiv : ι₁ ≃ Σ i, ιL i := Fintype.equivOfCardEq hcard
  let e_cod : (ι₁ → WittVector p k) ≃ₗ[WittVector p k] (Π i : Fin n, WittVector p (l i)) :=
    (LinearEquiv.funCongrLeft (WittVector p k) (WittVector p k) idxEquiv.symm).trans e_pi_W
  let e_cod_k : (ι₁ → k) ≃ₗ[k] (Π i : Fin n, l i) :=
    (LinearEquiv.funCongrLeft k k idxEquiv.symm).trans e_pi_k
  -- Construct `Φ : W₁ ⊗[W₀] W →+* Π i, WL i`
  let φ_left : k₁ →+* (Π i : Fin n, l i) :=
    e.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom
  letI : Algebra (WittVector p (ZMod p)) (Π i : Fin n, WittVector p (l i)) :=
    (RingHom.pi fun i => WittVector.map ((algebraMap k (l i)).comp (algebraMap (ZMod p) k))).toAlgebra
  let w_left : WittVector p k₁ →ₐ[WittVector p (ZMod p)] (Π i : Fin n, WittVector p (l i)) :=
    { toFun := fun x i => WittVector.map (RingHom.comp (Pi.evalRingHom l i) φ_left) x
      map_one' := by funext i; simp
      map_mul' := fun x y => by funext i; simp [map_mul]
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [map_add]
      commutes' := fun r => by
        funext i
        change WittVector.map _ (WittVector.map (algebraMap (ZMod p) k₁) r) =
          WittVector.map ((algebraMap k (l i)).comp (algebraMap (ZMod p) k)) r
        have hcomp : ((Pi.evalRingHom l i).comp φ_left).comp (algebraMap (ZMod p) k₁) =
            (algebraMap k (l i)).comp (algebraMap (ZMod p) k) := by
          ext z
          simp only [RingHom.comp_apply, Pi.evalRingHom_apply, φ_left,
            RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            Algebra.TensorProduct.includeLeftRingHom_apply]
          have he1 : (algebraMap (ZMod p) k₁ z) ⊗ₜ[ZMod p] (1 : k) =
              (1 : k₁) ⊗ₜ[ZMod p] (algebraMap (ZMod p) k z) :=
            Algebra.TensorProduct.tmul_one_eq_one_tmul z
          rw [he1, he]
        ext m
        simp [WittVector.map_coeff, ← hcomp] }
  let w_right : WittVector p k →ₐ[WittVector p (ZMod p)] (Π i : Fin n, WittVector p (l i)) :=
    { toFun := fun y i => WittVector.map (algebraMap k (l i)) y
      map_one' := by funext i; simp
      map_mul' := fun x y => by funext i; simp [map_mul]
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [map_add]
      commutes' := fun r => by
        funext i
        change WittVector.map (algebraMap k (l i)) (WittVector.map (algebraMap (ZMod p) k) r) =
          WittVector.map ((algebraMap k (l i)).comp (algebraMap (ZMod p) k)) r
        ext m
        simp [WittVector.map_coeff] }
  let Φ : (WittVector p k₁ ⊗[WittVector p (ZMod p)] WittVector p k) →ₐ[WittVector p (ZMod p)]
      (Π i : Fin n, WittVector p (l i)) :=
    Algebra.TensorProduct.lift w_left w_right (fun x y => Commute.all _ _)
  let Φ_lin : (WittVector p k₁ ⊗[WittVector p (ZMod p)] WittVector p k) →ₗ[WittVector p k]
      (Π i : Fin n, WittVector p (l i)) :=
    { toFun := Φ
      map_add' := Φ.map_add
      map_smul' := fun s x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          change Φ ((1 ⊗ₜ[WittVector p (ZMod p)] s) * (a ⊗ₜ[WittVector p (ZMod p)] b)) =
            s • Φ (a ⊗ₜ[WittVector p (ZMod p)] b)
          rw [map_mul]
          funext i
          dsimp only [Φ]
          rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
          simp [w_left, w_right, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        | add x y hx hy => simp [smul_add, map_add, hx, hy] }
  let L : (ι₁ → WittVector p k) →ₗ[WittVector p k] (ι₁ → WittVector p k) :=
    e_cod.symm.toLinearMap ∘ₗ Φ_lin ∘ₗ e_dom.toLinearMap
  let L_k : (ι₁ → k) →ₗ[k] (ι₁ → k) :=
    e_cod_k.symm.toLinearMap ∘ₗ eAlg.toLinearEquiv.toLinearMap ∘ₗ e_dom_k.toLinearMap
  let M : Matrix ι₁ ι₁ (WittVector p k) :=
    LinearMap.toMatrix (Pi.basisFun (WittVector p k) ι₁) (Pi.basisFun (WittVector p k) ι₁) L
  let M_k : Matrix ι₁ ι₁ k :=
    LinearMap.toMatrix (Pi.basisFun k ι₁) (Pi.basisFun k ι₁) L_k
  have hM_eq : M.map WittVector.constantCoeff = M_k := by
    ext j a
    simp only [M, M_k, Matrix.map_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply,
      Pi.basisFun_repr]
    -- Show `constantCoeff ((L (Pi.single a 1)) j) = (L_k (Pi.single a 1)) j`
    have hdom_a : e_dom (Pi.single a 1) =
        (WittVector.teichmuller p (b₁ a)) ⊗ₜ[WittVector p (ZMod p)] 1 := by
      simp only [e_dom, tensorFunEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.single_apply]
      change (∑ x, e₁ (Pi.single x 1) ⊗ₜ[WittVector p (ZMod p)] (if x = a then 1 else 0)) = _
      rw [Finset.sum_eq_single a]
      · simp [e₁, witt_linear_equiv, Pi.single_apply]
      · intro x _ hxa; simp [hxa]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hPhi_a : Φ_lin (e_dom (Pi.single a 1)) =
        fun i => WittVector.teichmuller p ((e (b₁ a ⊗ₜ[ZMod p] 1)) i) := by
      rw [hdom_a]
      funext i
      dsimp only [Φ_lin, LinearMap.coe_mk, AddHom.coe_mk, Φ]
      rw [Algebra.TensorProduct.lift_tmul]
      simp [w_left, w_right, WittVector.map_teichmuller, φ_left]
    have hdom_k_a : e_dom_k (Pi.single a 1) = (b₁ a) ⊗ₜ[ZMod p] 1 := by
      dsimp only [e_dom_k, tensorFunEquiv]
      rw [LinearEquiv.coe_ofLinearMap]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa; simp [hxa]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hLk_a : L_k (Pi.single a 1) = e_cod_k.symm (e (b₁ a ⊗ₜ[ZMod p] 1)) := by
      simp [L_k, hdom_k_a, eAlg]
    rw [show L (Pi.single a 1) = e_cod.symm (Φ_lin (e_dom (Pi.single a 1))) from rfl, hPhi_a,
      hLk_a]
    -- Compare `constantCoeff ((e_cod.symm v) j)` and `(e_cod_k.symm (fun i => constantCoeff (v i))) j`
    let v : Π i : Fin n, WittVector p (l i) :=
      fun i => WittVector.teichmuller p ((e (b₁ a ⊗ₜ[ZMod p] 1)) i)
    have hcc_cod : ∀ w : Π i : Fin n, WittVector p (l i),
        (fun idx => WittVector.constantCoeff (e_cod.symm w idx)) =
          e_cod_k.symm (fun i => WittVector.constantCoeff (w i)) := fun w => by
      apply e_cod_k.injective
      ext i
      rw [e_cod_k.apply_symm_apply]
      have hw : w i = (e_cod (e_cod.symm w)) i := by rw [e_cod.apply_symm_apply]
      have hcc := congr_arg WittVector.constantCoeff hw
      rw [hcc]
      dsimp only [e_cod, e_cod_k, e_pi_W, e_pi_k, eL]
      simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
        LinearEquiv.piCurry_apply, LinearEquiv.funCongrLeft_apply, constantCoeff_witt_linear_equiv]
      rfl
    exact congr_fun (hcc_cod v) j
  have hMk_unit : IsUnit M_k.det := by
    let e_L_k : (ι₁ → k) ≃ₗ[k] (ι₁ → k) :=
      e_dom_k.trans (eAlg.toLinearEquiv.trans e_cod_k.symm)
    have hunit_L : IsUnit L_k := by
      change IsUnit e_L_k.toLinearMap
      rw [Module.End.isUnit_iff]
      exact e_L_k.bijective
    have hunit_M : IsUnit M_k :=
      RingHom.isUnit_map (LinearMap.toMatrixAlgEquiv (Pi.basisFun k ι₁)).toRingHom hunit_L
    exact (Matrix.isUnit_iff_isUnit_det M_k).mp hunit_M
  have hdet_ne : WittVector.constantCoeff M.det ≠ 0 := by
    have hmap : WittVector.constantCoeff M.det = M_k.det := by
      rw [← hM_eq, RingHom.map_det, RingHom.mapMatrix_apply]
    rw [hmap]
    exact hMk_unit.ne_zero
  have hM_unit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (WittVector.isUnit_of_coeff_zero_ne_zero M.det hdet_ne)
  have hL_unit : IsUnit L := by
    have h := RingHom.isUnit_map
      (LinearMap.toMatrixAlgEquiv (Pi.basisFun (WittVector p k) ι₁)).symm.toRingHom hM_unit
    simpa [M] using h
  have hL_bij : Function.Bijective L := (Module.End.isUnit_iff L).mp hL_unit
  have hPhi_bij : Function.Bijective Φ := by
    have h1 : Function.Bijective (e_cod.symm.toLinearMap ∘ₗ Φ_lin) := by
      have hcomp := hL_bij
      change Function.Bijective ((e_cod.symm.toLinearMap ∘ₗ Φ_lin) ∘ e_dom) at hcomp
      exact (Function.Bijective.of_comp_iff _ e_dom.bijective).mp hcomp
    have h2 : Function.Bijective Φ_lin :=
      (Function.Bijective.of_comp_iff' e_cod.symm.bijective _).mp h1
    exact h2
  exact eBC.trans (RingEquiv.ofBijective Φ.toRingHom hPhi_bij)

end MainProof

end OMA.Mo136548

open OMA.Mo136548 in
theorem OMA.solution : type_of% @OMA.S_mo_136548.main :=
  fun p _ k₁ k _ _ _ _ _ _ _ _ n l _ _ _ e he => ⟨mainEquiv p k₁ k n l e he⟩
