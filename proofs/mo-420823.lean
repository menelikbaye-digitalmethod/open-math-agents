import OMAStatements.S_mo_420823

namespace SolPB420823

open Module Set OMA.S_mo_420823
open scoped TensorProduct

private lemma scale_basis {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    scale a (Pi.basisFun ℂ (Fin n) i) = a i • Pi.basisFun ℂ (Fin n) i := by
  funext j
  change a j * (Pi.basisFun ℂ (Fin n) i) j = a i * (Pi.basisFun ℂ (Fin n) i) j
  by_cases h : j = i
  · subst j
    rfl
  · simp [Pi.basisFun_apply, h]

private lemma wedge_weight {n k : ℕ} (a : Fin n → ℂ) (s : powersetCard (Fin n) k) :
    exteriorPower.map k (scale a) ((Pi.basisFun ℂ (Fin n)).exteriorPower k s) =
      (∏ i ∈ s.val, a i) • ((Pi.basisFun ℂ (Fin n)).exteriorPower k s) := by
  let p := powersetCard.ofFinEmbEquiv.symm s
  have himg : Finset.univ.map p.toEmbedding = s.val := by
    ext i
    rw [powersetCard.mem_coe_iff]
    simpa [p, Set.mem_range, powersetCard.mem_coe_iff] using
      powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i
  let b := Pi.basisFun ℂ (Fin n)
  have he : (scale a : Coordinates n → Coordinates n) ∘ (b ∘ p) =
      (fun i => a (p i) • b (p i)) := by
    funext i
    exact scale_basis a (p i)
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  change exteriorPower.ιMulti ℂ k (scale a ∘ (b ∘ p)) =
    (∏ i ∈ s.val, a i) • exteriorPower.ιMulti ℂ k (b ∘ p)
  rw [he, AlternatingMap.map_smul_univ, ← himg, Finset.prod_map]
  rfl

private abbrev WeightIndex (d e f : ℕ) :=
  powersetCard (Fin (d + e)) d × powersetCard (Fin (d + e + f)) (d + e)

private noncomputable def tensorBasis (d e f : ℕ) : Basis (WeightIndex d e f) ℂ (W d e f) :=
  ((Pi.basisFun ℂ (Fin (d + e))).exteriorPower d).tensorProduct
    ((Pi.basisFun ℂ (Fin (d + e + f))).exteriorPower (d + e))

private noncomputable def weight {d e f : ℕ} (z w : ℂ) (s : WeightIndex d e f) : ℂ :=
  (∏ i ∈ s.1.val, pairWeights d e z i) * (∏ i ∈ s.2.val, tripleWeights d e f z w i)

private lemma phase_eigen {d e f : ℕ} (z w : ℂ) (s : WeightIndex d e f) :
    phases d e f z w (tensorBasis d e f s) = weight z w s • tensorBasis d e f s := by
  rw [phases, tensorBasis, Basis.tensorProduct_apply', weight, TensorProduct.map_tmul,
    wedge_weight, wedge_weight]
  exact TensorProduct.smul_tmul_smul _ _ _ _

private def initialSegment (k n : ℕ) (h : k ≤ n) : powersetCard (Fin n) k :=
  ⟨(Finset.univ : Finset (Fin k)).map (Fin.castLEEmb h), by simp⟩

private lemma mem_prefix {k n : ℕ} (h : k ≤ n) (i : Fin n) :
    i ∈ (initialSegment k n h).val ↔ i.val < k := by
  change i ∈ (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb h) ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact j.isLt
  · intro hi
    exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

private noncomputable def maxIndex (d e f : ℕ) : WeightIndex d e f :=
  (initialSegment d (d + e) (by omega), initialSegment (d + e) (d + e + f) (by omega))

private lemma max_weight (d e f : ℕ) (z : ℂ) :
    weight z 1 (maxIndex d e f) = z ^ (2 * d) := by
  have h₁ : ∏ i ∈ (maxIndex d e f).1.val, pairWeights d e z i = z ^ d := by
    calc
      _ = ∏ _i ∈ (maxIndex d e f).1.val, z := by
        apply Finset.prod_congr rfl
        intro i hi
        exact if_pos ((mem_prefix _ _).mp hi)
      _ = _ := by rw [Finset.prod_const, (maxIndex d e f).1.prop]
  have h₂ : (∏ i ∈ (maxIndex d e f).2.val, tripleWeights d e f z 1 i) = z ^ d := by
    simp only [tripleWeights, ite_self]
    rw [← Finset.prod_filter]
    have he : ((maxIndex d e f).2.val.filter fun i => i.val < d) =
        (initialSegment d (d + e + f) (by omega)).val := by
      ext i
      simp only [maxIndex, Finset.mem_filter, mem_prefix]
      omega
    rw [he, Finset.prod_const, (initialSegment d (d + e + f) (by omega)).prop]
  rw [weight, h₁, h₂, ← pow_add, two_mul]

private lemma tail_count_le {d e f : ℕ} (s : Finset (Fin (d + e + f))) :
    (s.filter fun i => d + e ≤ i.val).card ≤ f := by
  let tail : Fin f ↪ Fin (d + e + f) :=
    ⟨fun i => ⟨d + e + i.val, by have := i.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have := congrArg Fin.val h
      dsimp at this
      omega⟩
  have hsub : (s.filter fun i => d + e ≤ i.val) ⊆ (Finset.univ : Finset (Fin f)).map tail := by
    intro i hi
    have hl := (Finset.mem_filter.mp hi).2
    have hu := i.isLt
    refine Finset.mem_map.mpr ⟨⟨i.val - (d + e), by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    change d + e + (i.val - (d + e)) = i.val
    omega
  exact (Finset.card_le_card hsub).trans_eq (by simp)

private lemma last_weight {d e f : ℕ} (z : ℂ) (s : WeightIndex d e f) :
    ∃ k ≤ f, weight 1 z s = z ^ k := by
  have ht (i : Fin (d + e + f)) : tripleWeights d e f 1 z i = if d + e ≤ i.val then z else 1 := by
    unfold tripleWeights
    split_ifs <;> first | rfl | omega
  let T := s.2.val.filter fun i => d + e ≤ i.val
  refine ⟨T.card, tail_count_le s.2.val, ?_⟩
  simp only [weight, pairWeights, ite_self, Finset.prod_const_one, one_mul, ht]
  rw [← Finset.prod_filter, Finset.prod_const]

private lemma basis_coord_of_diagonal {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis ι ℂ V) (L : V →ₗ[ℂ] V) (a : ι → ℂ) (h : ∀ i, L (b i) = a i • b i)
    (v : V) (i : ι) : b.repr (L v) i = a i * b.repr v i := by
  classical
  have H : (b.coord i).comp L = a i • b.coord i := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split_ifs with hji
    · subst j
      rfl
    · simp
  exact LinearMap.congr_fun H v

private lemma positive_endpoint {d e f : ℕ} {T : W d e f ≃ₗ[ℂ] W f e d}
    (hT : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∀ v : W d e f,
      T (phases d e f z w v) = phases f e d w z (T v)) : d = 0 := by
  by_contra hd
  let m := 2 * d + 1
  have hm : m ≠ 0 := by dsimp [m]; omega
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm
  let p := maxIndex d e f
  let v := tensorBasis d e f p
  let b := tensorBasis f e d
  have hv : T v ≠ 0 := T.map_ne_zero_iff.mpr ((tensorBasis d e f).ne_zero p)
  have hrep : b.repr (T v) ≠ 0 := b.repr.map_ne_zero_iff.mpr hv
  have hne : ∃ i : WeightIndex f e d, b.repr (T v) i ≠ 0 := by
    by_contra! h
    apply hrep
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := hne
  have he := hT z 1 (hz.norm'_eq_one hm) (by simp) v
  have hL : phases d e f z 1 v = z ^ (2 * d) • v := by
    rw [show v = tensorBasis d e f (maxIndex d e f) from rfl, phase_eigen, max_weight]
  rw [hL, map_smul] at he
  have hR := basis_coord_of_diagonal b (phases f e d 1 z) (weight 1 z)
    (phase_eigen 1 z) (T v) i
  rw [← he, map_smul] at hR
  change z ^ (2 * d) * b.repr (T v) i = weight 1 z i * b.repr (T v) i at hR
  obtain ⟨k, hk, hpow⟩ := last_weight z i
  rw [hpow] at hR
  have hdk : 2 * d = k := hz.pow_inj (by dsimp [m]; omega) (by dsimp [m]; omega)
    (mul_right_cancel₀ hi hR)
  omega

private lemma phases_zero (e : ℕ) (z w : ℂ) : phases 0 e 0 z w = LinearMap.id := by
  have h₁ : scale (pairWeights 0 e z) = LinearMap.id := by
    ext v i
    simp [pairWeights, scale]
  have h₂ : scale (tripleWeights 0 e 0 z w) = LinearMap.id := by
    ext v i
    have hi : i.val < e := by simpa using i.isLt
    simp [tripleWeights, scale, hi]
  rw [phases, h₁, h₂, exteriorPower.map_id, exteriorPower.map_id, TensorProduct.map_id]

end SolPB420823

namespace SolPB420823

open OMA.S_mo_420823
open scoped TensorProduct

private noncomputable def wedgeEquiv {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (k : ℕ) (h : V ≃ₗ[ℂ] U) : ⋀[ℂ]^k V ≃ₗ[ℂ] ⋀[ℂ]^k U :=
  LinearEquiv.ofLinearMap (exteriorPower.map k h.toLinearMap) (exteriorPower.map k h.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

private lemma wedgeEquiv_apply {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (k : ℕ) (h : V ≃ₗ[ℂ] U) (v : Fin k → V) :
    wedgeEquiv k h (exteriorPower.ιMulti ℂ k v) = exteriorPower.ιMulti ℂ k (h ∘ v) := by
  exact exteriorPower.map_apply_ιMulti h.toLinearMap v

private lemma reverse_naturally (V₁ V₂ V₃ : Type*) [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] (d e : ℕ) (h : V₁ ≃ₗ[ℂ] V₃) :
    ∃ E : ExteriorTensor V₁ V₂ V₃ d e ≃ₗ[ℂ] ExteriorTensor V₃ V₂ V₁ d e,
      ∀ (v : Fin d → V₁ × V₂) (w : Fin (d + e) → V₁ × (V₂ × V₃)),
        E ((exteriorPower.ιMulti ℂ d v) ⊗ₜ[ℂ] (exteriorPower.ιMulti ℂ (d + e) w)) =
          (exteriorPower.ιMulti ℂ d (fun i => (h (v i).1, (v i).2))) ⊗ₜ[ℂ]
            (exteriorPower.ιMulti ℂ (d + e) (fun i => (h (w i).1, (w i).2.1, h.symm (w i).2.2))) := by
  let E₂ := h.prodCongr (LinearEquiv.refl ℂ V₂)
  let E₃ := h.prodCongr ((LinearEquiv.refl ℂ V₂).prodCongr h.symm)
  refine ⟨TensorProduct.congr (wedgeEquiv d E₂) (wedgeEquiv (d + e) E₃), ?_⟩
  intro v w
  rw [TensorProduct.congr_tmul, wedgeEquiv_apply, wedgeEquiv_apply]
  rfl

end SolPB420823

open OMA.S_mo_420823
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_420823.main := by
  refine ⟨?_, SolPB420823.reverse_naturally⟩
  intro d e f
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨SolPB420823.positive_endpoint hT, SolPB420823.positive_endpoint (T := T.symm) ?_⟩
    intro z w hz hw v
    apply T.injective
    rw [T.apply_symm_apply, hT w z hw hz, T.apply_symm_apply]
  · rintro ⟨rfl, rfl⟩
    refine ⟨LinearEquiv.refl _ _, ?_⟩
    intro z w _ _ v
    rw [SolPB420823.phases_zero, SolPB420823.phases_zero]
    rfl
