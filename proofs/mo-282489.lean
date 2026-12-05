import OMAStatements.S_mo_282489

open Polynomial IntermediateField OMA.S_mo_282489

namespace MO282489Proof

/-- Polynomial Taylor expansion of `f (a + z)` when `z ^ 2 = 0`. -/
lemma aeval_add_of_sq_eq_zero {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (a z : R) (hz : z ^ 2 = 0) (f : k[X]) :
    aeval (a + z) f = aeval a f + aeval a (derivative f) * z := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [map_add, derivative_add, map_add, map_add, ihp, ihq]
      ring
  | monomial n c =>
      induction n with
      | zero => simp
      | succ m ih =>
          have hm : monomial (m + 1) c = monomial m c * X := by
            ext d
            cases d <;> simp [coeff_monomial]
          rw [hm, map_mul, aeval_X, derivative_mul, derivative_X, mul_one, ih]
          simp only [map_add, map_mul, aeval_X]
          linear_combination aeval a (derivative (monomial m c)) * hz

/-- If `g : A →ₐ[k] B`, then `minpoly k (g a) ∣ minpoly k a`. -/
lemma minpoly_map_dvd {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (g : A →ₐ[k] B) (a : A) : minpoly k (g a) ∣ minpoly k a :=
  minpoly.dvd_iff.mpr (by rw [aeval_algHom_apply, minpoly.aeval, map_zero])

/-- Shifting an element by a scalar `t : k` shifts `minpoly` by `X - C t`, preserving `natDegree`. -/
lemma minpoly_add_algebraMap {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Nontrivial A]
    (a : A) (ha : IsIntegral k a) (t : k) :
    minpoly k (a + algebraMap k A t) = (minpoly k a).comp (X - C t) := by
  have hat : IsIntegral k (a + algebraMap k A t) := ha.add isIntegral_algebraMap
  have hm_sub : ((minpoly k a).comp (X - C t)).Monic :=
    (minpoly.monic ha).comp (monic_X_sub_C t) (by simp)
  have hdvd1 : minpoly k (a + algebraMap k A t) ∣ (minpoly k a).comp (X - C t) :=
    minpoly.dvd_iff.mpr (by simp [aeval_comp, minpoly.aeval])
  have hdvd2 : minpoly k a ∣ (minpoly k (a + algebraMap k A t)).comp (X + C t) :=
    minpoly.dvd_iff.mpr (by simp [aeval_comp, minpoly.aeval])
  have hdeg : ((minpoly k a).comp (X - C t)).natDegree ≤
      (minpoly k (a + algebraMap k A t)).natDegree := by
    have hle := natDegree_le_of_dvd hdvd2 (by
      have hm_add : ((minpoly k (a + algebraMap k A t)).comp (X + C t)).Monic :=
        (minpoly.monic hat).comp (monic_X_add_C t) (by simp)
      exact hm_add.ne_zero)
    simpa [natDegree_comp] using hle
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hat) hm_sub hdvd1 hdeg).symm

/-- In a finite extension `E / k` over an infinite field `k`, there exists an element whose minimal
polynomial has degree at least `[E : k]_s`, and strictly greater if `E / k` is not separable. -/
lemma field_elem_finSepDegree {k E : Type} [Field k] [Infinite k] [Field E] [Algebra k E]
    [FiniteDimensional k E] :
    (∃ α : E, Field.finSepDegree k E ≤ (minpoly k α).natDegree) ∧
      (¬ Algebra.IsSeparable k E → ∃ b : E, Field.finSepDegree k E < (minpoly k b).natDegree) := by
  classical
  let L : IntermediateField k E := separableClosure k E
  have : Algebra.IsSeparable k L := separableClosure.isSeparable k E
  have : FiniteDimensional k L :=
    Module.Finite.of_injective L.toSubalgebra.val.toLinearMap Subtype.val_injective
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element k L
  let α : E := α₀
  have hL_rank : Module.finrank k L = Field.finSepDegree k E := by
    have : IsPurelyInseparable L E := separableClosure.isPurelyInseparable k E
    have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k L E
    rw [IsPurelyInseparable.finSepDegree_eq_one L E, mul_one,
      (Field.finSepDegree_eq_finrank_iff k L).mpr inferInstance] at hmul
    exact hmul
  have hα_deg : (minpoly k α).natDegree = Field.finSepDegree k E := by
    have h1 : (minpoly k α₀).natDegree = Module.finrank k k⟮α₀⟯ :=
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α₀)).symm
    rw [hα₀, IntermediateField.finrank_top'] at h1
    rw [← IntermediateField.minpoly_eq α₀, h1, hL_rank]
  refine ⟨⟨α, hα_deg.ge⟩, fun hns => ?_⟩
  have hL_ne : L ≠ ⊤ := mt (separableClosure.eq_top_iff k E).mp hns
  obtain ⟨β, hβ⟩ : ∃ β : E, β ∉ L := by
    by_contra! hall
    exact hL_ne (top_unique fun x _ => hall x)
  have hemb_inj : Function.Injective (fun σ : Field.Emb k E => σ α) := by
    intro σ τ hστ
    let S : IntermediateField k L :=
      { carrier := { z : L | σ.domRestrict L z = τ.domRestrict L z }
        add_mem' := fun hx hy => by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [map_add, hx, hy, map_add]
        zero_mem' := by simp
        mul_mem' := fun hx hy => by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [map_mul, hx, hy, map_mul]
        one_mem' := by simp
        inv_mem' := fun _ hx => by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [map_inv₀, hx, map_inv₀]
        algebraMap_mem' := fun c => by simp }
    have htop : (⊤ : IntermediateField k L) ≤ S := by
      rw [← hα₀, IntermediateField.adjoin_le_iff]
      intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact hστ
    have hdom : σ.domRestrict L = τ.domRestrict L := by
      ext z
      exact htop (IntermediateField.mem_top)
    have : IsPurelyInseparable L E := separableClosure.isPurelyInseparable k E
    exact IsPurelyInseparable.injective_restrictDomain L E k (AlgebraicClosure E) hdom
  have : Finite (Field.Emb k E) := Fintype.finite (minpoly.AlgHom.fintype k E (AlgebraicClosure E))
  let bad : Field.Emb k E × Field.Emb k E → Set k := fun p =>
    if p.1 = p.2 then ∅
    else { t : k | p.1 (α + algebraMap k E t * β) = p.2 (α + algebraMap k E t * β) }
  have hbad_fin : (({(0 : k)} ∪ ⋃ p : Field.Emb k E × Field.Emb k E, bad p) : Set k).Finite := by
    refine (Set.finite_singleton 0).union (Set.finite_iUnion fun p => ?_)
    dsimp [bad]
    split_ifs with hp
    · exact Set.finite_empty
    · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
      simp only [Set.mem_ofPred_eq, map_add, map_mul, AlgHom.commutes] at ht₁ ht₂
      have hdiff_ne : p.1 α - p.2 α ≠ 0 := sub_ne_zero.mpr fun heq => hp (hemb_inj heq)
      have hsub1 : (p.2 β - p.1 β) * algebraMap k (AlgebraicClosure E) t₁ = p.1 α - p.2 α := by
        linear_combination -ht₁
      have hsub2 : (p.2 β - p.1 β) * algebraMap k (AlgebraicClosure E) t₂ = p.1 α - p.2 α := by
        linear_combination -ht₂
      have hbne : p.2 β - p.1 β ≠ 0 := by
        intro hb0
        rw [hb0, zero_mul] at hsub1
        exact hdiff_ne hsub1.symm
      have heq_alg : algebraMap k (AlgebraicClosure E) t₁ = algebraMap k (AlgebraicClosure E) t₂ :=
        mul_left_cancel₀ hbne (hsub1.trans hsub2.symm)
      exact (algebraMap k (AlgebraicClosure E)).injective heq_alg
  obtain ⟨t, ht_univ, ht_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have ht0 : t ≠ 0 := fun h0 => ht_not (Or.inl (Set.mem_singleton_iff.mpr h0))
  let b : E := α + algebraMap k E t * β
  have hb_inj : Function.Injective (fun σ : Field.Emb k E => σ b) := by
    intro σ τ hστ
    by_contra hne
    exact ht_not (Or.inr (Set.mem_iUnion.mpr ⟨(σ, τ), by simpa [bad, hne, b] using hστ⟩))
  have hb_not_sep : ¬ IsSeparable k b := by
    rw [← mem_separableClosure_iff (F := k)]
    intro hbL
    have hβL : β ∈ L := by
      have h1 : b - α ∈ L := L.sub_mem hbL α₀.2
      have h2 : algebraMap k E t⁻¹ * (b - α) ∈ L := L.mul_mem (L.algebraMap_mem t⁻¹) h1
      have h3 : algebraMap k E t⁻¹ * (b - α) = β := by
        simp only [b, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ht0, map_one,
          one_mul]
      rwa [h3] at h2
    exact hβ hβL
  have hb_ne0 : minpoly k b ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral b)
  have hsep_lt : (minpoly k b).natSepDegree < (minpoly k b).natDegree := by
    have hle := (minpoly k b).natSepDegree_le_natDegree
    have hne : (minpoly k b).natSepDegree ≠ (minpoly k b).natDegree :=
      mt (Polynomial.natSepDegree_eq_natDegree_iff _ hb_ne0).mp hb_not_sep
    exact lt_of_le_of_ne hle hne
  have hcard_le : Field.finSepDegree k E ≤ (minpoly k b).natSepDegree := by
    rw [Field.finSepDegree, Polynomial.natSepDegree_eq_of_isAlgClosed (AlgebraicClosure E)]
    let : Fintype (Field.Emb k E) := Fintype.ofFinite (Field.Emb k E)
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_le_card_of_injOn (fun σ => σ b) (fun σ _ => ?_) (fun σ _ τ _ h => hb_inj h)
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots]
    exact ⟨hb_ne0, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  refine ⟨b, lt_of_le_of_lt hcard_le hsep_lt⟩

/-- Lifting a non-zero element of `B ⧸ m` to `B ⧸ m ^ N` gives a unit when `N ≥ 1`. -/
lemma isUnit_of_factor_ne_zero {k B : Type} [Field k] [CommRing B] [Algebra k B]
    (m : MaximalSpectrum B) (N : ℕ) (hN : 1 ≤ N)
    {r : B ⧸ m.asIdeal ^ N}
    (hr : Ideal.Quotient.factorₐ k (Ideal.pow_le_self (by omega : N ≠ 0)) r ≠ 0) :
    IsUnit r := by
  obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hr₀ : r₀ ∉ m.asIdeal := by
    intro hm
    apply hr
    change Ideal.Quotient.mk m.asIdeal r₀ = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have htop : Ideal.span {r₀} ⊔ m.asIdeal = ⊤ := by
    by_contra hne
    have heq := m.isMaximal.eq_of_le hne le_sup_right
    exact hr₀ (by rw [heq]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton r₀)))
  have h1 : (1 : B) ∈ Ideal.span {r₀} ⊔ m.asIdeal := htop.symm ▸ Submodule.mem_top
  obtain ⟨a, ha, v, hv, hav⟩ := Submodule.mem_sup.mp h1
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha
  let mk : B →+* B ⧸ m.asIdeal ^ N := Ideal.Quotient.mk (m.asIdeal ^ N)
  have hmul : mk u * mk r₀ = 1 - mk v := by
    have hcalc : u * r₀ = 1 - v := by linear_combination hav - hu
    rw [← map_mul, hcalc, map_sub, map_one]
  have hnil : IsNilpotent (mk v) := ⟨N, by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hv N⟩
  exact isUnit_of_mul_isUnit_right (hmul ▸ hnil.isUnit_one_sub)

/-- Local algebra construction on `R = B ⧸ m ^ N`: yields an element with minimal polynomial degree
at least `finSepDegree k (B ⧸ m)`, and strictly greater if `m ^ N ≠ m` or `B ⧸ m` is not separable. -/
lemma local_elem_minpoly {k B : Type} [Field k] [Infinite k] [CommRing B] [Algebra k B]
    [Module.Finite k B] (m : MaximalSpectrum B) (N : ℕ) (hN : 1 ≤ N) :
    letI : Field (B ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    (∃ a : B ⧸ m.asIdeal ^ N, Field.finSepDegree k (B ⧸ m.asIdeal) ≤ (minpoly k a).natDegree) ∧
      ((m.asIdeal ^ N ≠ m.asIdeal ∨ ¬ Algebra.IsSeparable k (B ⧸ m.asIdeal)) →
        ∃ b : B ⧸ m.asIdeal ^ N, Field.finSepDegree k (B ⧸ m.asIdeal) < (minpoly k b).natDegree) := by
  classical
  let : Field (B ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let π : B ⧸ m.asIdeal ^ N →ₐ[k] B ⧸ m.asIdeal :=
    Ideal.Quotient.factorₐ k (Ideal.pow_le_self (by omega : N ≠ 0))
  have hπ_surj : Function.Surjective π := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have : Nontrivial (B ⧸ m.asIdeal ^ N) := Ideal.Quotient.nontrivial_iff.mpr fun htop =>
    m.isMaximal.ne_top (top_unique (htop ▸ Ideal.pow_le_self (by omega : N ≠ 0)))
  have : Module.Finite k (B ⧸ m.asIdeal ^ N) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (m.asIdeal ^ N)).toLinearMap
      Ideal.Quotient.mk_surjective
  have : FiniteDimensional k (B ⧸ m.asIdeal) :=
    Module.Finite.of_surjective π.toLinearMap hπ_surj
  obtain ⟨⟨α, hα⟩, hfield_ns⟩ := field_elem_finSepDegree (k := k) (E := B ⧸ m.asIdeal)
  have hdeg_lift : ∀ r : B ⧸ m.asIdeal ^ N, (minpoly k (π r)).natDegree ≤ (minpoly k r).natDegree :=
    fun r => natDegree_le_of_dvd (minpoly_map_dvd π r)
      (minpoly.ne_zero (Algebra.IsIntegral.isIntegral r))
  obtain ⟨a₀, ha₀⟩ := hπ_surj α
  refine ⟨⟨a₀, hα.trans (ha₀ ▸ hdeg_lift a₀)⟩, ?_⟩
  rintro (hm_ne | hns)
  · by_cases hsep : Algebra.IsSeparable k (B ⧸ m.asIdeal)
    · obtain ⟨γ, hγ⟩ := Field.exists_primitive_element k (B ⧸ m.asIdeal)
      let f : k[X] := minpoly k γ
      have hf_sep : f.Separable := Algebra.IsSeparable.isSeparable k γ
      have hf_deg : f.natDegree = Field.finSepDegree k (B ⧸ m.asIdeal) := by
        have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := k) γ)
        rw [hγ, IntermediateField.finrank_top'] at h1
        exact h1.symm.trans ((Field.finSepDegree_eq_finrank_iff k (B ⧸ m.asIdeal)).mpr hsep).symm
      obtain ⟨a, ha⟩ := hπ_surj γ
      by_cases hgt : f.natDegree < (minpoly k a).natDegree
      · exact ⟨a, hf_deg ▸ hgt⟩
      · have ha_min : minpoly k a = f := by
          have hdvd : f ∣ minpoly k a := by
            change minpoly k γ ∣ minpoly k a
            rw [← ha]
            exact minpoly_map_dvd π a
          have hle : (minpoly k a).natDegree ≤ f.natDegree := not_lt.mp hgt
          exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral γ))
            (minpoly.monic (Algebra.IsIntegral.isIntegral a)) hdvd hle
        obtain ⟨w, hw_mem, hw_not⟩ : ∃ w ∈ m.asIdeal, w ∉ m.asIdeal ^ N := by
          by_contra! hall
          exact hm_ne (le_antisymm (Ideal.pow_le_self (by omega)) hall)
        let w₀ : B ⧸ m.asIdeal ^ N := Ideal.Quotient.mk (m.asIdeal ^ N) w
        have hw₀_ne : w₀ ≠ 0 := fun h0 => hw_not (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        have hw₀_nil : ∃ d : ℕ, w₀ ^ (d + 1) = 0 := ⟨N - 1, by
          have hpow : N - 1 + 1 = N := by omega
          rw [hpow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.pow_mem_pow hw_mem N⟩
        let d : ℕ := Nat.find hw₀_nil
        have hd_spec : w₀ ^ (d + 1) = 0 := Nat.find_spec hw₀_nil
        have hd_pos : 1 ≤ d := by
          by_contra hd0
          have hd_zero : d = 0 := by omega
          rw [hd_zero, zero_add, pow_one] at hd_spec
          exact hw₀_ne hd_spec
        let z : B ⧸ m.asIdeal ^ N := w₀ ^ d
        have hz_ne : z ≠ 0 := by
          have hz_eq : z = w₀ ^ ((d - 1) + 1) := by
            dsimp [z]
            congr 1
            omega
          rw [hz_eq]
          exact Nat.find_min hw₀_nil (by omega)
        have hz_sq : z ^ 2 = 0 := by
          have hexp : 2 * d = (d + 1) + (d - 1) := by omega
          calc z ^ 2 = w₀ ^ (d * 2) := (pow_mul w₀ d 2).symm
            _ = w₀ ^ (2 * d) := by rw [mul_comm]
            _ = w₀ ^ (d + 1) * w₀ ^ (d - 1) := by rw [hexp, pow_add]
            _ = 0 := by rw [hd_spec, zero_mul]
        have hπz : π z = 0 := by
          have hπw₀ : π w₀ = 0 := by
            change Ideal.Quotient.mk m.asIdeal w = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hw_mem
          change π (w₀ ^ d) = 0
          rw [map_pow, hπw₀, zero_pow (by omega)]
        let b : B ⧸ m.asIdeal ^ N := a + z
        have hπb : π b = γ := by simp [b, ha, hπz]
        have hdvd_b : f ∣ minpoly k b := by
          change minpoly k γ ∣ minpoly k b
          rw [← hπb]
          exact minpoly_map_dvd π b
        have haeval_b_f : aeval b f ≠ 0 := by
          rw [aeval_add_of_sq_eq_zero a z hz_sq f]
          have hfa : aeval a f = 0 := ha_min ▸ minpoly.aeval k a
          rw [hfa, zero_add]
          have hπ_deriv : π (aeval a (derivative f)) ≠ 0 := by
            rw [← aeval_algHom_apply, ha]
            exact hf_sep.aeval_derivative_ne_zero (minpoly.aeval k γ)
          have hunit : IsUnit (aeval a (derivative f)) := isUnit_of_factor_ne_zero m N hN hπ_deriv
          exact fun h0 => hz_ne (hunit.mul_right_eq_zero.mp h0)
        have hne_b : minpoly k b ≠ f := fun heq => haeval_b_f (heq ▸ minpoly.aeval k b)
        have hle_b : f.natDegree ≤ (minpoly k b).natDegree :=
          natDegree_le_of_dvd hdvd_b (minpoly.ne_zero (Algebra.IsIntegral.isIntegral b))
        have hne_deg : (minpoly k b).natDegree ≠ f.natDegree := fun hdeg =>
          hne_b (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral γ))
            (minpoly.monic (Algebra.IsIntegral.isIntegral b)) hdvd_b hdeg.le)
        exact ⟨b, hf_deg ▸ lt_of_le_of_ne hle_b hne_deg.symm⟩
    · obtain ⟨β, hβ⟩ := hfield_ns hsep
      obtain ⟨b, hb⟩ := hπ_surj β
      exact ⟨b, hβ.trans_le (hb ▸ hdeg_lift b)⟩
  · obtain ⟨β, hβ⟩ := hfield_ns hns
    obtain ⟨b, hb⟩ := hπ_surj β
    exact ⟨b, hβ.trans_le (hb ▸ hdeg_lift b)⟩

/-- Over an infinite field `k`, elements of finite `k`-algebras `A i` can be shifted by scalars
`c i : k` so that their minimal polynomials over `k` are pairwise coprime on any finset `s`. -/
lemma prod_shift_coprime {k ι : Type} [Field k] [Infinite k] [DecidableEq ι]
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Module.Finite k (A i)] [∀ i, Nontrivial (A i)]
    (b₀ : ∀ i, A i) (s : Finset ι) :
    ∃ c : ι → k,
      (∀ i, (minpoly k (b₀ i + algebraMap k (A i) (c i))).natDegree = (minpoly k (b₀ i)).natDegree) ∧
      ((s : Set ι).Pairwise (Function.onFun IsCoprime
        (fun i => minpoly k (b₀ i + algebraMap k (A i) (c i))))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 0, fun i => ?_, by simp⟩
      simp
  | @insert i s hi ih =>
      obtain ⟨c', hc'_deg, hc'_pair⟩ := ih
      let q' : ι → k[X] := fun j => minpoly k (b₀ j + algebraMap k (A j) (c' j))
      let p : k[X] := minpoly k (b₀ i)
      let Q : k[X] := ∏ j ∈ s, q' j
      have hp_ne : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (b₀ i))
      have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
        minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
      let Kbar := AlgebraicClosure k
      let e : k →+* Kbar := algebraMap k Kbar
      have hp_map_ne : p.map e ≠ 0 := map_ne_zero hp_ne
      have hQ_map_ne : Q.map e ≠ 0 := map_ne_zero hQ_ne
      let diffSet : Finset Kbar :=
        ((p.map e).aroots Kbar).toFinset.biUnion fun α =>
          ((Q.map e).aroots Kbar).toFinset.image fun β => β - α
      let bad : Set k := e ⁻¹' (diffSet : Set Kbar)
      have hbad_fin : bad.Finite :=
        diffSet.finite_toSet.preimage e.injective.injOn
      obtain ⟨t, -, ht_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
      let c : ι → k := Function.update c' i t
      have hpi_eq : minpoly k (b₀ i + algebraMap k (A i) t) = p.comp (X - C t) :=
        minpoly_add_algebraMap (b₀ i) (Algebra.IsIntegral.isIntegral (b₀ i)) t
      have hcop_Q : IsCoprime (minpoly k (b₀ i + algebraMap k (A i) t)) Q := by
        rw [← Polynomial.isCoprime_map e, hpi_eq]
        refine EuclideanDomain.isCoprime_of_dvd (fun ⟨_, h0⟩ => hQ_map_ne h0) fun z hz hzne hzp hzQ => ?_
        have hdeg : z.degree ≠ 0 := fun hd => hz (Polynomial.isUnit_iff_degree_eq_zero.mpr hd)
        obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root z hdeg
        have hβp : ((p.comp (X - C t)).map e).IsRoot β := by
          rcases hzp with ⟨u, hu⟩
          simp [Polynomial.IsRoot, hu, hβ.eq_zero]
        have hβQ : (Q.map e).IsRoot β := by
          rcases hzQ with ⟨v, hv⟩
          simp [Polynomial.IsRoot, hv, hβ.eq_zero]
        have hα_root : (p.map e).IsRoot (β - e t) := by
          rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_comp, Polynomial.eval₂_sub,
            Polynomial.eval₂_X, Polynomial.eval₂_C] at hβp
          simpa [Polynomial.IsRoot, Polynomial.eval_map] using hβp
        have hmem_p : β - e t ∈ ((p.map e).aroots Kbar).toFinset := by
          rw [Multiset.mem_toFinset, mem_aroots]
          exact ⟨hp_map_ne, by simpa [Polynomial.IsRoot] using hα_root⟩
        have hmem_Q : β ∈ ((Q.map e).aroots Kbar).toFinset := by
          rw [Multiset.mem_toFinset, mem_aroots]
          exact ⟨hQ_map_ne, by simpa [Polynomial.IsRoot] using hβQ⟩
        apply ht_not
        rw [Set.mem_preimage, Finset.mem_coe]
        refine Finset.mem_biUnion.mpr ⟨β - e t, hmem_p, Finset.mem_image.mpr ⟨β, hmem_Q, ?_⟩⟩
        ring
      have hcop_each : ∀ j ∈ s, IsCoprime (minpoly k (b₀ i + algebraMap k (A i) t)) (q' j) :=
        fun j hj => IsCoprime.of_isCoprime_of_dvd_right hcop_Q (Finset.dvd_prod_of_mem q' hj)
      refine ⟨c, fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj
          simp [c, hpi_eq, natDegree_comp, p]
        · simp [c, Function.update_of_ne hj, hc'_deg j]
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨?_, fun j hj _ => ?_⟩
        · intro x hx y hy hxy
          have hxi : x ≠ i := fun hxe => hi (hxe ▸ hx)
          have hyi : y ≠ i := fun hye => hi (hye ▸ hy)
          simpa [Function.onFun, c, Function.update_of_ne hxi, Function.update_of_ne hyi] using
            hc'_pair hx hy hxy
        · have hji : j ≠ i := fun hje => hi (hje ▸ hj)
          have hcp := hcop_each j hj
          refine ⟨?_, ?_⟩ <;>
            simpa [Function.onFun, c, Function.update_of_ne hji] using
              (by first | exact hcp | exact hcp.symm)

theorem main_proof :
    ∀ (k B : Type) [Field k] [Infinite k] [CommRing B] [Algebra k B] [Module.Finite k B],
      ¬ IsProdSeparableFields k B →
      ∃ b : B, algebraSepDegree k B < (minpoly k b).natDegree := by
  classical
  intro k B _ _ _ _ _ hnot
  have hnt : Nontrivial B := by
    by_contra hnot_nt
    rw [not_nontrivial_iff_subsingleton] at hnot_nt
    refine hnot ⟨0, fun _ => k, inferInstance, inferInstance, fun _ => inferInstance, ⟨{
        toFun := fun _ _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }⟩⟩
  have hArt : IsArtinianRing B := IsArtinianRing.of_finite k B
  obtain ⟨N₀, hN₀⟩ := IsArtinianRing.isNilpotent_nilradical (R := B)
  let N : ℕ := N₀ + 1
  have hN : 1 ≤ N := by omega
  have hbot : nilradical B ^ N = ⊥ := by
    change nilradical B ^ (N₀ + 1) = ⊥
    rw [pow_succ]
    exact eq_bot_iff.mpr (hN₀ ▸ Ideal.mul_le_left)
  let e₀ : (B ⧸ nilradical B ^ N) ≃ₐ[k] ∀ m : MaximalSpectrum B, B ⧸ m.asIdeal ^ N :=
    (IsArtinianRing.quotNilradicalPowEquivPi B N).restrictScalars k
  let eB : B ≃ₐ[k] ∀ m : MaximalSpectrum B, B ⧸ m.asIdeal ^ N :=
    (AlgEquiv.quotientBot k B).symm.trans ((Ideal.quotientEquivAlgOfEq k hbot.symm).trans e₀)
  let : Fintype (MaximalSpectrum B) := Fintype.ofFinite (MaximalSpectrum B)
  have hm₀_ex : ∃ m₀ : MaximalSpectrum B,
      m₀.asIdeal ^ N ≠ m₀.asIdeal ∨
        ¬ (letI : Field (B ⧸ m₀.asIdeal) := Ideal.Quotient.field m₀.asIdeal
           Algebra.IsSeparable k (B ⧸ m₀.asIdeal)) := by
    by_contra! hall
    let n : ℕ := Fintype.card (MaximalSpectrum B)
    let ef : MaximalSpectrum B ≃ Fin n := Fintype.equivFin (MaximalSpectrum B)
    let F : Fin n → Type := fun i => B ⧸ (ef.symm i).asIdeal
    let : ∀ i, Field (F i) := fun i => Ideal.Quotient.field (ef.symm i).asIdeal
    have hsep : ∀ i, Algebra.IsSeparable k (F i) := fun i => (hall (ef.symm i)).2
    let e₁ : (∀ m : MaximalSpectrum B, B ⧸ m.asIdeal ^ N) ≃ₐ[k]
        ∀ m : MaximalSpectrum B, B ⧸ m.asIdeal :=
      AlgEquiv.piCongrRight fun m => Ideal.quotientEquivAlgOfEq k (hall m).1
    let e₂ : (∀ m : MaximalSpectrum B, B ⧸ m.asIdeal) ≃ₐ[k] ∀ i : Fin n, F i :=
      (AlgEquiv.piCongrLeft k (fun m => B ⧸ m.asIdeal) ef.symm).symm
    exact hnot ⟨n, F, inferInstance, inferInstance, hsep, ⟨eB.trans (e₁.trans e₂)⟩⟩
  obtain ⟨m₀, hm₀⟩ := hm₀_ex
  have hloc : ∀ m : MaximalSpectrum B,
      ∃ a : B ⧸ m.asIdeal ^ N,
        (letI : Field (B ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
         Field.finSepDegree k (B ⧸ m.asIdeal)) ≤ (minpoly k a).natDegree :=
    fun m => (local_elem_minpoly m N hN).1
  choose b_all hb_all using hloc
  obtain ⟨b₀', hb₀'⟩ := (local_elem_minpoly m₀ N hN).2 hm₀
  let b₁ : ∀ m : MaximalSpectrum B, B ⧸ m.asIdeal ^ N := Function.update b_all m₀ b₀'
  have : ∀ m : MaximalSpectrum B, Module.Finite k (B ⧸ m.asIdeal ^ N) := fun m =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (m.asIdeal ^ N)).toLinearMap
      Ideal.Quotient.mk_surjective
  have : ∀ m : MaximalSpectrum B, Nontrivial (B ⧸ m.asIdeal ^ N) := fun m =>
    Ideal.Quotient.nontrivial_iff.mpr fun htop =>
      m.isMaximal.ne_top (top_unique (htop ▸ Ideal.pow_le_self (by omega : N ≠ 0)))
  obtain ⟨c, hc_deg, hc_pair⟩ :=
    prod_shift_coprime (k := k) (fun m : MaximalSpectrum B => B ⧸ m.asIdeal ^ N) b₁ Finset.univ
  let y : ∀ m : MaximalSpectrum B, B ⧸ m.asIdeal ^ N := fun m => b₁ m + algebraMap k _ (c m)
  let b : B := eB.symm y
  have hy_eq : eB b = y := eB.apply_symm_apply y
  have hb_int : IsIntegral k b := Algebra.IsIntegral.isIntegral b
  have hb_ne0 : minpoly k b ≠ 0 := minpoly.ne_zero hb_int
  let q : MaximalSpectrum B → k[X] := fun m => minpoly k (y m)
  have hq_monic : ∀ m, (q m).Monic := fun m => minpoly.monic (Algebra.IsIntegral.isIntegral (y m))
  have hq_dvd : ∀ m, q m ∣ minpoly k b := fun m => by
    have hev : (Pi.evalAlgHom k (fun m : MaximalSpectrum B => B ⧸ m.asIdeal ^ N) m).comp
        eB.toAlgHom b = y m := by
      simp [hy_eq]
    simpa [hev] using minpoly_map_dvd
      ((Pi.evalAlgHom k (fun m : MaximalSpectrum B => B ⧸ m.asIdeal ^ N) m).comp eB.toAlgHom) b
  have hprod_dvd : (∏ m : MaximalSpectrum B, q m) ∣ minpoly k b :=
    Finset.prod_dvd_of_coprime (by simpa [q, y] using hc_pair) (fun m _ => hq_dvd m)
  have hdeg_ge : ∑ m : MaximalSpectrum B, (q m).natDegree ≤ (minpoly k b).natDegree := by
    rw [← Polynomial.natDegree_prod_of_monic Finset.univ q (fun m _ => hq_monic m)]
    exact natDegree_le_of_dvd hprod_dvd hb_ne0
  have hdeg_sum_lt : algebraSepDegree k B < ∑ m : MaximalSpectrum B, (q m).natDegree := by
    rw [algebraSepDegree, finsum_eq_sum_of_fintype]
    refine Finset.sum_lt_sum (fun m _ => ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
    · rw [show (q m).natDegree = (minpoly k (b₁ m)).natDegree from hc_deg m]
      by_cases hm : m = m₀
      · subst hm
        simpa [b₁] using hb₀'.le
      · simpa [b₁, Function.update_of_ne hm] using hb_all m
    · rw [show (q m₀).natDegree = (minpoly k (b₁ m₀)).natDegree from hc_deg m₀]
      simpa [b₁] using hb₀'
  exact ⟨b, lt_of_lt_of_le hdeg_sum_lt hdeg_ge⟩

end MO282489Proof

theorem OMA.solution : type_of% @OMA.S_mo_282489.main :=
  MO282489Proof.main_proof
