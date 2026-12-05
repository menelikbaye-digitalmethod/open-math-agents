import OMAStatements.S_mo_215294

/- References:
MathOverflow user78172, When is a polynomial ring free over a graded subalgebra?, 2015,
https://mathoverflow.net/questions/215294/when-is-a-polynomial-ring-free-over-a-graded-subalgebra
The homogeneous-component multiplication lemma is adapted from
proofs/EisenbudGreenHarris.eisenbud_green_harris.variants.caviglia_deStefani.lean.
The Stacks Project Authors, Nakayama lemma, Tag 00DV, https://stacks.math.columbia.edu/tag/00DV
-/

open MvPolynomial
open scoped TensorProduct DirectSum

namespace OMA.Mo215294
variable {k : Type} [Field k] {n : ℕ}
abbrev Poly (k : Type) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

lemma homogeneousComponent_mul_of_isHomogeneous {g p : MvPolynomial (Fin n) k} {d m : ℕ}
    (hg : g.IsHomogeneous d) :
    homogeneousComponent m (g * p) =
      if d ≤ m then g * homogeneousComponent (m - d) p else 0 := by
  apply MvPolynomial.ext
  intro u
  rw [coeff_homogeneousComponent]
  by_cases hdeg : u.degree = m
  · rw [if_pos hdeg]
    split_ifs with hdm
    · rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      by_cases h1 : xy.1.degree = d
      · have h2 : xy.2.degree = m - d := by
          have := congrArg Finsupp.degree hxy
          rw [map_add, hdeg, h1] at this; omega
        rw [coeff_homogeneousComponent, if_pos h2]
      · rw [hg.coeff_eq_zero h1, zero_mul, zero_mul]
    · rw [coeff_mul, coeff_zero]
      refine Finset.sum_eq_zero fun xy hxy => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      have hne : xy.1.degree ≠ d := by
        intro h1
        have := congrArg Finsupp.degree hxy
        rw [map_add, hdeg, h1] at this; omega
      rw [hg.coeff_eq_zero hne, zero_mul]
  · rw [if_neg hdeg]
    split_ifs with hdm
    · symm
      have hhom : (g * homogeneousComponent (m - d) p).IsHomogeneous m := by
        have h := hg.mul (homogeneousComponent_isHomogeneous (m - d) p)
        rwa [Nat.add_sub_of_le hdm] at h
      exact hhom.coeff_eq_zero hdeg
    · rw [coeff_zero]

def positive (A : Subalgebra k (Poly k n)) : Set (Poly k n) :=
  {a | a ∈ A ∧ ∃ d : ℕ, 0 < d ∧ a.IsHomogeneous d}

lemma span_positive (A : Subalgebra k (Poly k n))
    (hA : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A) :
    Ideal.span (positive A) = Ideal.span {a : (Poly k n) | a ∈ A ∧ homogeneousComponent 0 a = 0} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a ⟨ha, d, hd, hh⟩
    apply Ideal.subset_span
    refine ⟨ha, ?_⟩
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule d a).mpr hh)]
    simp [Nat.ne_of_lt hd]
  · apply Ideal.span_le.mpr
    rintro a ⟨ha, hzero⟩
    rw [← sum_homogeneousComponent a]
    apply Submodule.sum_mem
    intro d _
    by_cases hd : d = 0
    · subst d
      rw [hzero]
      exact Submodule.zero_mem _
    · apply Ideal.subset_span
      exact ⟨hA a ha d, d, Nat.pos_of_ne_zero hd, homogeneousComponent_isHomogeneous d a⟩

lemma surj_of_products (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n)) (I : Ideal (Poly k n))
    (hspan : I = Ideal.span (positive A))
    (hH : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hIH : IsCompl (I.restrictScalars k) H)
    (W : Submodule k (Poly k n)) (hHW : H ≤ W)
    (hmul : ∀ a ∈ A, ∀ p ∈ W, a * p ∈ W) : W = ⊤ := by
  have hall (d : ℕ) (p : (Poly k n)) (hp : p.IsHomogeneous d) : p ∈ W := by
    induction d using Nat.strong_induction_on generalizing p with
    | h d ih =>
      have hmem : p ∈ I.restrictScalars k ⊔ H := by rw [hIH.sup_eq_top]; trivial
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
      have hx' : x ∈ Ideal.span (positive A) := by
        rw [← hspan]
        exact hx
      have hh (z r : (Poly k n)) (hz : z ∈ positive A) :
          homogeneousComponent d (r * z) ∈ W := by
        obtain ⟨hzA, i, hi, hzi⟩ := hz
        rw [mul_comm r z, homogeneousComponent_mul_of_isHomogeneous hzi]
        split_ifs with hid
        · apply hmul z hzA
          exact ih (d-i) (by omega) _ (homogeneousComponent_isHomogeneous _ _)
        · exact W.zero_mem
      have hW : homogeneousComponent d x ∈ W := by
        have hs (u : (Poly k n)) (hu : u ∈ Ideal.span (positive A)) :
            ∀ r : (Poly k n), homogeneousComponent d (r * u) ∈ W := by
          induction hu using Submodule.span_induction with
          | mem z hz => exact fun r => hh z r hz
          | zero => simp
          | add z t _ _ hz ht =>
            intro r
            rw [mul_add, map_add]
            exact W.add_mem (hz r) (ht r)
          | smul b z _ hz =>
            intro r
            change homogeneousComponent d (r * (b * z)) ∈ W
            rw [← mul_assoc]
            exact hz (r * b)
        simpa using hs x hx' 1
      rw [← homogeneousComponent_eq_self hp, map_add]
      exact W.add_mem hW (hHW (hH y hy d))
  apply Submodule.eq_top_iff'.mpr
  intro p
  rw [← sum_homogeneousComponent p]
  exact W.sum_mem fun d _ => hall d _ (homogeneousComponent_isHomogeneous d p)



lemma fixed_eq_zero {D : Type*} [CommRing D] [IsDomain D] {ι : Type*}
    (J : Ideal D) (hJ : (1 : D) ∉ J)
    (E : (ι →₀ D) →ₗ[D] (ι →₀ D))
    (hE : ∀ x i, E x i ∈ J) (x : ι →₀ D) (hx : E x = x) : x = 0 := by
  classical
  let S := x.support.image fun i => x i
  let N : Submodule D D := Submodule.span D (↑S : Set D)
  have hgen (i : ι) (hi : i ∈ x.support) : x i ∈ N :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hsum (i : ι) : x i = ∑ j ∈ x.support, x j * E (Finsupp.single j 1) i := by
    have h : x = ∑ j ∈ x.support, Finsupp.single j (x j) := (Finsupp.sum_single x).symm
    calc
      x i = E x i := by rw [hx]
      _ = E (∑ j ∈ x.support, Finsupp.single j (x j)) i :=
        congrArg (fun y => E y i) h
      _ = _ := by
        rw [map_sum, Finsupp.finsetSum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [← show x j • Finsupp.single j (1 : D) = Finsupp.single j (x j) by simp,
          map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hN : N ≤ J • N := by
    apply Submodule.span_le.mpr
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    rw [hsum i]
    apply Submodule.sum_mem
    intro j hj
    rw [mul_comm, ← smul_eq_mul]
    exact Submodule.smul_mem_smul (hE _ _) (hgen j hj)
  obtain ⟨r, hr, hann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J N
      (Submodule.fg_span S.finite_toSet) hN
  have hr0 : r ≠ 0 := by
    intro h
    apply hJ
    simpa [h] using J.neg_mem hr
  ext i
  by_cases hi : i ∈ x.support
  · exact (mul_eq_zero.mp (hann _ (hgen i hi))).resolve_left hr0
  · simpa using Finsupp.notMem_support_iff.mp hi

open OMA.S_mo_215294

lemma map_tmul (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n)) (a : A) (h : H) :
    mulTensorMap A H (a ⊗ₜ[k] h) = (a : (Poly k n)) * (h : (Poly k n)) := by
  rfl

noncomputable def freeCoords (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n))
    {ι : Type} (b : Module.Basis ι k H) :
    A ⊗[k] H ≃ₗ[A] (ι →₀ A) := by
  classical
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) b.repr).trans
    ((TensorProduct.finsuppRight k A A k ι).trans
      (Finsupp.mapRange.linearEquiv (TensorProduct.AlgebraTensorModule.rid k A A)))

lemma freeCoords_tmul (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n))
    {ι : Type} (b : Module.Basis ι k H) (i : ι) (a : A) :
    freeCoords A H b (a ⊗ₜ[k] b i) = Finsupp.single i a := by
  classical
  simp [freeCoords, TensorProduct.finsuppRight_tmul_single]

lemma combination_eq (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n))
    {ι : Type} (b : Module.Basis ι k H) :
    (Finsupp.linearCombination A (fun i => (b i : (Poly k n)))).restrictScalars k =
      (mulTensorMap A H).comp ((freeCoords A H b).symm.toLinearMap.restrictScalars k) := by
  apply Finsupp.lhom_ext
  intro i a
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Finsupp.linearCombination_single, LinearEquiv.coe_coe]
  rw [← freeCoords_tmul A H b i a, LinearEquiv.symm_apply_apply, map_tmul]
  rfl

lemma free_iff (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n)) (I : Ideal (Poly k n))
    (hA : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (hI : I = Ideal.span {a : (Poly k n) | a ∈ A ∧ homogeneousComponent 0 a = 0})
    (hH : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hIH : IsCompl (I.restrictScalars k) H) :
    (Module.Free A (Poly k n) ↔ Function.Bijective (mulTensorMap A H)) ∧
      Function.Surjective (mulTensorMap A H) := by
  classical
  let b := Module.Free.chooseBasis k H
  let ι := Module.Free.ChooseBasisIndex k H
  let e := freeCoords A H b
  let f : (ι →₀ A) →ₗ[A] (Poly k n) := Finsupp.linearCombination A fun i => (b i : (Poly k n))
  have hf (x : ι →₀ A) : f x = mulTensorMap A H (e.symm x) :=
    LinearMap.congr_fun (combination_eq A H b) x
  have hrange : f.range.restrictScalars k = ⊤ := by
    apply surj_of_products A H I (hI.trans (span_positive A hA).symm) hH hIH
    · intro p hp
      exact ⟨e (1 ⊗ₜ[k] (⟨p, hp⟩ : H)), by rw [hf, e.symm_apply_apply, map_tmul]; simp⟩
    · intro a ha p hp
      obtain ⟨x, rfl⟩ := hp
      exact ⟨(⟨a, ha⟩ : A) • x, by rw [map_smul]; rfl⟩
  have hfs : Function.Surjective f := by
    intro p
    have hp : p ∈ f.range.restrictScalars k := by rw [hrange]; trivial
    exact hp
  have hs : Function.Surjective (mulTensorMap A H) := by
    intro p
    obtain ⟨x, rfl⟩ := hfs p
    exact ⟨e.symm x, (hf x).symm⟩
  refine ⟨⟨?_, ?_⟩, hs⟩
  · intro hfree
    letI := hfree
    let aug : A →ₗ[k] k := (lcoeff k (0 : Fin n →₀ ℕ)).comp A.val.toLinearMap
    let J := RingHom.ker (MvPolynomial.constantCoeff.comp A.val.toRingHom)
    have hJ : (1 : A) ∉ J := by
      change ¬ _ = 0
      rw [map_one]
      exact one_ne_zero
    let q := (I.restrictScalars k).mkQ
    let c : (ι →₀ A) →ₗ[k] (ι →₀ k) := Finsupp.mapRange.linearMap aug
    have hmod :
        q.comp (f.restrictScalars k) =
          q.comp (H.subtype.comp (b.repr.symm.toLinearMap.comp c)) := by
      apply Finsupp.lhom_ext
      intro i a
      change q (f (Finsupp.single i a)) = q ((b.repr.symm (c (Finsupp.single i a)) : H) : (Poly k n))
      have hc : c (Finsupp.single i a) = Finsupp.single i (aug a) :=
        Finsupp.mapRange_single (hf := map_zero aug)
      rw [hc, Module.Basis.repr_symm_apply]
      change q (Finsupp.linearCombination A _ (Finsupp.single i a)) = _
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
      apply (Submodule.Quotient.eq _).mpr
      change (a : (Poly k n)) * (b i : (Poly k n)) - (aug a) • (b i : (Poly k n)) ∈ I
      rw [smul_eq_C_mul, ← sub_mul]
      apply Ideal.mul_mem_right
      rw [hI]
      apply Ideal.subset_span
      refine ⟨A.sub_mem a.prop (A.algebraMap_mem (aug a)), ?_⟩
      rw [homogeneousComponent_zero, coeff_sub, coeff_C, if_pos rfl]
      change C (coeff 0 (a : (Poly k n)) - coeff 0 (a : (Poly k n))) = 0
      simp
    have hker (x : ι →₀ A) (hx : f x = 0) (i : ι) : x i ∈ J := by
      have hh := LinearMap.congr_fun hmod x
      change q (f x) = q ((b.repr.symm (c x) : H) : (Poly k n)) at hh
      rw [hx, map_zero] at hh
      have hmem := (Submodule.Quotient.mk_eq_zero _).mp hh.symm
      have hz := Submodule.disjoint_def.mp hIH.disjoint _ hmem (b.repr.symm (c x)).prop
      have hcx : c x = 0 := b.repr.symm.injective (Subtype.ext (by simpa using hz))
      have hi := congrArg (fun y : ι →₀ k => y i) hcx
      exact hi
    obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hfs)
    let E : (ι →₀ A) →ₗ[A] (ι →₀ A) :=
      { toFun := fun x => x + (-1 : A) • g (f x)
        map_add' := fun x y => by
          rw [f.map_add, g.map_add, smul_add]
          ac_rfl
        map_smul' := fun a x => by
          change a • x + (-1 : A) • g (f (a • x)) = a • (x + (-1 : A) • g (f x))
          rw [f.map_smul, g.map_smul, smul_add, smul_smul, smul_smul, mul_comm a] }
    have hE (x : ι →₀ A) : f (E x) = 0 := by
      have hh : f (g (f x)) = f x := LinearMap.congr_fun hg (f x)
      change f (x + (-1 : A) • g (f x)) = 0
      rw [f.map_add, f.map_smul, hh]
      simp
    have hfi (x : ι →₀ A) (hx : f x = 0) : x = 0 := by
      apply fixed_eq_zero J hJ E (fun y i => hker (E y) (hE y) i)
      change x + (-1 : A) • g (f x) = x
      simp [hx]
    have hfinj : Function.Injective f := by
      intro x y hxy
      have hz := hfi (x + (-1 : A) • y) (by rw [f.map_add, f.map_smul, hxy]; simp)
      apply Finsupp.ext
      intro i
      apply Subtype.ext
      have hh := congrArg (fun z : ι →₀ A => (z i : (Poly k n))) hz
      change ((x + (-1 : A) • y) i : (Poly k n)) = 0 at hh
      rw [Finsupp.add_apply, Finsupp.smul_apply] at hh
      change (x i : (Poly k n)) + (-1 : (Poly k n)) * (y i : (Poly k n)) = 0 at hh
      linear_combination hh
    refine ⟨?_, hs⟩
    intro x y hxy
    apply e.injective
    apply hfinj
    simpa [hf] using hxy
  · intro hb
    have hfinj : Function.Injective f := by
      intro x y hxy
      apply e.symm.injective
      apply hb.1
      simpa only [hf] using hxy
    exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨hfinj, hfs⟩)
open OMA.S_mo_215294

abbrev hom (k : Type) [Field k] (n d : ℕ) := homogeneousSubmodule (Fin n) k d

noncomputable abbrev piece (S : Submodule k (Poly k n)) (d : ℕ) := S ⊓ hom k n d

noncomputable def pack (S : Submodule k (Poly k n)) : (⨁ d, piece S d) →ₗ[k] S :=
  DirectSum.toModule k ℕ S fun _ => Submodule.inclusion inf_le_left

noncomputable def project (S : Submodule k (Poly k n))
    (hS : ∀ p ∈ S, ∀ d, homogeneousComponent d p ∈ S) (d : ℕ) :
    S →ₗ[k] piece S d :=
  LinearMap.codRestrict (piece S d) ((homogeneousComponent d).comp S.subtype) (by
    intro p
    exact ⟨hS (p : (Poly k n)) p.prop d, homogeneousComponent_mem d (p : (Poly k n))⟩)

lemma project_pack (S : Submodule k (Poly k n))
    (hS : ∀ p ∈ S, ∀ d, homogeneousComponent d p ∈ S) (d : ℕ) :
    (project S hS d).comp (pack S) = DirectSum.component k ℕ (fun d => piece S d) d := by
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, pack, DirectSum.toModule_lof, DirectSum.component.of]
  by_cases hj : j = d
  · subst j
    simp only [dite_true]
    apply Subtype.ext
    exact homogeneousComponent_eq_self ((mem_homogeneousSubmodule d _).mp p.prop.2)
  · simp only [dif_neg hj]
    apply Subtype.ext
    change homogeneousComponent d (p : (Poly k n)) = 0
    rw [homogeneousComponent_of_mem p.prop.2, if_neg (Ne.symm hj)]

noncomputable def packEquiv (S : Submodule k (Poly k n))
    (hS : ∀ p ∈ S, ∀ d, homogeneousComponent d p ∈ S) :
    (⨁ d, piece S d) ≃ₗ[k] S :=
  LinearEquiv.ofBijective (pack S) (by
    constructor
    · intro x y hxy
      apply DFinsupp.ext
      intro d
      have hd := LinearMap.congr_fun (project_pack S hS d)
      exact (hd x).symm.trans ((congrArg (project S hS d) hxy).trans (hd y))
    · intro p
      refine ⟨∑ d ∈ Finset.range ((p : (Poly k n)).totalDegree + 1),
        DirectSum.lof k ℕ (fun d => piece S d) d (project S hS d p), ?_⟩
      apply Subtype.ext
      simp only [map_sum, pack, DirectSum.toModule_lof, Submodule.coe_sum]
      exact sum_homogeneousComponent (p : (Poly k n)))

noncomputable def polyPack : (⨁ d, hom k n d) ≃ₗ[k] (Poly k n) := by
  letI : GradedAlgebra (homogeneousSubmodule (Fin n) k) := MvPolynomial.gradedAlgebra
  exact (DirectSum.decomposeLinearEquiv (homogeneousSubmodule (Fin n) k)).symm

lemma polyPack_lof (d : ℕ) (p : hom k n d) :
    polyPack (DirectSum.lof k ℕ (fun d => hom k n d) d p) = (p : (Poly k n)) := by
  letI : GradedAlgebra (homogeneousSubmodule (Fin n) k) := MvPolynomial.gradedAlgebra
  exact DirectSum.decomposeLinearEquiv_symm_lof _ _ _

instance finiteHom (d : ℕ) : FiniteDimensional k (hom k n d) := by
  classical
  let S : Set (Fin n →₀ ℕ) := {x | x.degree = d}
  haveI : Finite S := by
    let f : S → Fin n → Fin (d+1) := fun x i =>
      ⟨x.val i, Nat.lt_succ_of_le (by
        have hd : x.val.degree = d := x.prop
        rw [Finsupp.degree_eq_sum] at hd
        rw [← hd]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j)) (Finset.mem_univ i))⟩
    exact Finite.of_injective f fun x y h => Subtype.ext
      (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  let f : (hom k n d) →ₗ[k] (S → k) :=
    LinearMap.pi fun m => (lcoeff k m.val).comp (hom k n d).subtype
  refine FiniteDimensional.of_injective f ?_
  intro x y hxy
  apply Subtype.ext
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree = d
  · exact congrFun hxy ⟨m, hm⟩
  · exact (((mem_homogeneousSubmodule _ _).mp x.prop).coeff_eq_zero hm).trans
      (((mem_homogeneousSubmodule _ _).mp y.prop).coeff_eq_zero hm).symm

instance finitePiece (S : Submodule k (Poly k n)) (d : ℕ) : FiniteDimensional k (piece S d) :=
  FiniteDimensional.of_injective (Submodule.inclusion inf_le_right)
    fun x y h => Subtype.ext (congrArg (fun z : hom k n d => (z : (Poly k n))) h)

abbrev sumIndices : (Σ i : ℕ, ℕ) ≃ (Σ d : ℕ, Fin (d+1)) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  invFun p := ⟨p.2.val, p.1 - p.2.val⟩
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by
    rintro ⟨d,i⟩
    have h : i.val + (d - i.val) = d := by omega
    apply Sigma.ext h
    exact (Fin.heq_ext_iff (congrArg (· + 1) h)).mpr rfl

noncomputable abbrev tb (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n)) (i j : ℕ) :=
  (piece A.toSubmodule i) ⊗[k] (piece H j)

noncomputable abbrev td (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n)) (d : ℕ) :=
  ⨁ i : Fin (d+1), tb A H i (d-i)

noncomputable def ungroup (T : ℕ → ℕ → Type) [∀ i j, AddCommGroup (T i j)]
    [∀ i j, Module k (T i j)] :
    (⨁ d, ⨁ i : Fin (d+1), T i (d-i)) ≃ₗ[k] (⨁ i : ℕ, ⨁ j : ℕ, T i j) :=
  (DFinsupp.sigmaCurryLEquiv (R := k)).symm.trans
    ((DirectSum.lequivCongrLeft k (M := fun p : Σ i : ℕ, ℕ => T p.1 p.2) sumIndices).symm.trans
      DFinsupp.sigmaCurryLEquiv)

lemma ungroup_lof (T : ℕ → ℕ → Type) [∀ i j, AddCommGroup (T i j)]
    [∀ i j, Module k (T i j)]
    (d : ℕ) (i : Fin (d+1)) (t : T i (d-i)) :
    ungroup (k := k) T
      (DirectSum.lof k ℕ (fun d => ⨁ i : Fin (d+1), T i (d-i)) d
        (DirectSum.lof k (Fin (d+1)) (fun i => T i (d-i)) i t)) =
      DirectSum.lof k ℕ (fun i => ⨁ j : ℕ, T i j) (i : ℕ)
        (DirectSum.lof k ℕ (T i) (d-i) t) := by
  let M := fun p : Σ i : ℕ, ℕ => T p.1 p.2
  let p : Σ d : ℕ, Fin (d+1) := ⟨d, i⟩
  let z := DirectSum.lequivCongrLeft k (M := M) sumIndices
  have one :
      (DFinsupp.sigmaCurryLEquiv (R := k)
          (M := fun d (i : Fin (d+1)) => T i (d-i))).symm
        (DirectSum.lof k ℕ (fun d => ⨁ i : Fin (d+1), T i (d-i)) d
          (DirectSum.lof k (Fin (d+1)) (fun i => T i (d-i)) i t)) =
        DirectSum.lof k _ (fun p => M (sumIndices.symm p)) p t :=
    DFinsupp.sigmaUncurry_single (α := fun d => Fin (d+1))
      (δ := fun d i => T i (d-i)) d i t
  have two : z.symm (DirectSum.lof k _ (fun p => M (sumIndices.symm p)) p t) =
      DirectSum.lof k _ M (sumIndices.symm p) t := by
    apply z.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.lequivCongrLeft_lof k rfl _ _ rfl).symm
  simp only [ungroup, LinearEquiv.trans_apply]
  rw [one, two]
  exact DFinsupp.sigmaCurry_single (sumIndices.symm p) t

noncomputable def tensorPack (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n))
    (hA : ∀ a ∈ A, ∀ d, homogeneousComponent d a ∈ A)
    (hH : ∀ a ∈ H, ∀ d, homogeneousComponent d a ∈ H) :
    (⨁ d, td A H d) ≃ₗ[k] A ⊗[k] H :=
  (ungroup (tb A H)).trans
    ((DFinsupp.mapRange.linearEquiv fun i =>
        (TensorProduct.directSumRight k k (piece A.toSubmodule i) (fun j => piece H j)).symm).trans
      ((TensorProduct.directSumLeft k k (fun i => piece A.toSubmodule i)
        (⨁ j : ℕ, piece H j)).symm.trans
          (TensorProduct.congr (packEquiv A.toSubmodule hA) (packEquiv H hH))))

lemma tensorPack_lof (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n))
    (hA : ∀ a ∈ A, ∀ d, homogeneousComponent d a ∈ A)
    (hH : ∀ a ∈ H, ∀ d, homogeneousComponent d a ∈ H)
    (d : ℕ) (i : Fin (d+1)) (a : piece A.toSubmodule i) (h : piece H (d-i)) :
    tensorPack A H hA hH
      (DirectSum.lof k ℕ (td A H) d
        (DirectSum.lof k (Fin (d+1)) (fun i => tb A H i (d-i)) i
          (a ⊗ₜ[k] h))) =
      (⟨a, a.prop.1⟩ : A) ⊗ₜ[k] (⟨h, h.prop.1⟩ : H) := by
  let f := fun i => (TensorProduct.directSumRight k k (piece A.toSubmodule i)
    (fun j => piece H j)).symm
  have hof (z : ⨁ j : ℕ, tb A H i j) :
      DFinsupp.mapRange.linearEquiv f (DirectSum.lof k ℕ (fun i => ⨁ j, tb A H i j) i z) =
        DirectSum.lof k ℕ (fun i => (piece A.toSubmodule i) ⊗[k] (⨁ j, piece H j)) i (f i z) :=
    DFinsupp.mapRange_single (hf := fun j => map_zero (f j))
  simp only [tensorPack, LinearEquiv.trans_apply, ungroup_lof]
  rw [hof]
  simp only [f, TensorProduct.directSumRight_symm_lof_tmul]
  have hleft := TensorProduct.directSumLeft_symm_lof_tmul k k
    (M₁ := fun j : ℕ => (piece A.toSubmodule j : Type)) (M₂' := ⨁ j : ℕ, piece H j)
    (i : ℕ) a (DirectSum.lof k ℕ (fun j => piece H j) (d-i) h)
  rw [hleft, TensorProduct.congr_tmul]
  change pack A.toSubmodule (DirectSum.lof k ℕ (fun j => piece A.toSubmodule j) i a) ⊗ₜ[k]
      pack H (DirectSum.lof k ℕ (fun j => piece H j) (d-i) h) = _
  rw [pack, pack, DirectSum.toModule_lof, DirectSum.toModule_lof]
  rfl

noncomputable def gradeTensor (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n))
    (d : ℕ) (i : Fin (d+1)) : tb A H i (d-i) →ₗ[k] hom k n d := by
  let f : tb A H i (d-i) →ₗ[k] (Poly k n) := (mulTensorMap A H).comp (TensorProduct.map
    (Submodule.inclusion (p' := A.toSubmodule) inf_le_left)
    (Submodule.inclusion (p' := H) inf_le_left))
  refine f.codRestrict _ (fun t => ?_)
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
    change mulTensorMap A H (TensorProduct.map _ _ (a ⊗ₜ[k] h)) ∈ hom k n d
    rw [TensorProduct.map_tmul, map_tmul]
    apply (mem_homogeneousSubmodule _ _).mpr
    have hp := ((mem_homogeneousSubmodule _ _).mp a.prop.2).mul
      ((mem_homogeneousSubmodule _ _).mp h.prop.2)
    rwa [Nat.add_sub_of_le (by omega : (i : ℕ) ≤ d)] at hp
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

lemma gradeTensor_tmul (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n))
    (d : ℕ) (i : Fin (d+1)) (a : piece A.toSubmodule i) (h : piece H (d-i)) :
    (gradeTensor A H d i (a ⊗ₜ[k] h) : (Poly k n)) = (a : (Poly k n)) * (h : (Poly k n)) := by
  simp only [gradeTensor, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, map_tmul]
  rfl

noncomputable def gradeMap (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n))
    (d : ℕ) : td A H d →ₗ[k] hom k n d :=
  DirectSum.toModule k (Fin (d+1)) (hom k n d) (gradeTensor A H d)

lemma graded_comm (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n))
    (hA : ∀ a ∈ A, ∀ d, homogeneousComponent d a ∈ A)
    (hH : ∀ a ∈ H, ∀ d, homogeneousComponent d a ∈ H) :
    (mulTensorMap A H).comp (tensorPack A H hA hH).toLinearMap =
      (polyPack (k := k) (n := n)).toLinearMap.comp (DirectSum.lmap (gradeMap A H)) := by
  apply DirectSum.linearMap_ext
  intro d
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro t
  refine TensorProduct.induction_on t (by simp) (fun a h => ?_) (fun x y hx hy => ?_)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorPack_lof, map_tmul,
      DirectSum.lmap_lof, polyPack_lof, gradeMap, DirectSum.toModule_lof, gradeTensor_tmul]
  · simpa only [map_add] using congrArg₂ (· + ·) hx hy

lemma graded_coord {U V : ℕ → Type} [∀ i, AddCommMonoid (U i)] [∀ i, AddCommMonoid (V i)]
    [∀ i, Module k (U i)] [∀ i, Module k (V i)]
    (g : ∀ i, U i →ₗ[k] V i) (x : ⨁ i, U i) (d : ℕ) :
    DirectSum.lmap g x d = g d (x d) := by
  have hh : (DirectSum.component k ℕ V d).comp (DirectSum.lmap g) =
      (g d).comp (DirectSum.component k ℕ U d) := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro y
    by_cases h : i = d
    · subst i
      simp [LinearMap.comp_apply, DirectSum.component.of]
    · simp [LinearMap.comp_apply, DirectSum.component.of, h]
  exact LinearMap.congr_fun hh x

lemma quotient_rank (I : Ideal (Poly k n)) (H : Submodule k (Poly k n))
    (hH : ∀ h ∈ H, ∀ d, homogeneousComponent d h ∈ H)
    (hIH : IsCompl (I.restrictScalars k) H)
    (hIG : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (d : ℕ) :
    Module.finrank k (piece H d) =
      Module.finrank k ((hom k n d) ⧸ ((I.restrictScalars k).comap (hom k n d).subtype)) := by
  let J := (I.restrictScalars k).comap (hom k n d).subtype
  let i : piece H d →ₗ[k] hom k n d := Submodule.inclusion inf_le_right
  let q := J.mkQ.comp i
  apply LinearEquiv.finrank_eq (LinearEquiv.ofBijective q ?_)
  constructor
  · intro a b hab
    have he := (Submodule.Quotient.eq J).mp hab
    have hh : (a : (Poly k n)) - (b : (Poly k n)) ∈ H := H.sub_mem a.prop.1 b.prop.1
    have hz := Submodule.disjoint_def.mp hIH.disjoint _ he hh
    exact Subtype.ext (sub_eq_zero.mp hz)
  · intro z
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective J z
    have hp : (p : (Poly k n)) ∈ I.restrictScalars k ⊔ H := by rw [hIH.sup_eq_top]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hp
    refine ⟨⟨homogeneousComponent d y, hH y hy d, homogeneousComponent_mem d y⟩, ?_⟩
    apply (Submodule.Quotient.eq J).mpr
    have hh := congrArg (homogeneousComponent d) hxy
    rw [map_add, homogeneousComponent_eq_self ((mem_homogeneousSubmodule d _).mp p.prop)] at hh
    change homogeneousComponent d y - (p : (Poly k n)) ∈ I
    rw [← hh, show homogeneousComponent d y -
      (homogeneousComponent d x + homogeneousComponent d y) =
        -homogeneousComponent d x by ring]
    exact I.neg_mem (hIG x hx d)

lemma finite_bijective_iff {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] [FiniteDimensional k U] [FiniteDimensional k V]
    (g : U →ₗ[k] V) (hs : Function.Surjective g) :
    Function.Injective g ↔ Module.finrank k V = Module.finrank k U := by
  constructor
  · intro hi
    exact (LinearEquiv.ofBijective g ⟨hi, hs⟩).finrank_eq.symm
  · intro he
    have hr := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hr
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

lemma graded_series (A : Subalgebra k (Poly k n)) (H : Submodule k (Poly k n)) (I : Ideal (Poly k n))
    (hA : ∀ a ∈ A, ∀ d, homogeneousComponent d a ∈ A)
    (hH : ∀ a ∈ H, ∀ d, homogeneousComponent d a ∈ H)
    (hIH : IsCompl (I.restrictScalars k) H)
    (hIG : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (hs : Function.Surjective (mulTensorMap A H)) :
    Function.Bijective (mulTensorMap A H) ↔ ∀ d : ℕ,
      Module.finrank k (hom k n d) =
        ∑ i ∈ Finset.range (d+1), Module.finrank k (piece A.toSubmodule i) *
          Module.finrank k ((hom k n (d-i)) ⧸
            ((I.restrictScalars k).comap (hom k n (d-i)).subtype)) := by
  let e := tensorPack A H hA hH
  let g := DirectSum.lmap (gradeMap A H)
  have hcomm (x : ⨁ d, td A H d) : mulTensorMap A H (e x) = polyPack (g x) :=
    LinearMap.congr_fun (graded_comm A H hA hH) x
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ := hs (polyPack x)
    refine ⟨e.symm y, polyPack.injective ?_⟩
    rw [← hcomm, e.apply_symm_apply, hy]
  have hds (d : ℕ) : Function.Surjective (gradeMap A H d) := by
    intro y
    obtain ⟨x, hx⟩ := hgs (DirectSum.lof k ℕ (fun d => hom k n d) d y)
    refine ⟨x d, ?_⟩
    have hh := congrArg (fun z : ⨁ d, hom k n d => z d) hx
    exact (graded_coord (k := k) (U := td A H) (V := fun d => hom k n d)
      (gradeMap A H) x d).symm.trans (hh.trans DFinsupp.single_eq_same)
  have hinj : Function.Injective (mulTensorMap A H) ↔
      ∀ d, Function.Injective (gradeMap A H d) := by
    constructor
    · intro hf d x y hxy
      have hg : Function.Injective g := fun a b hab =>
        e.injective (hf ((hcomm a).trans ((congrArg polyPack hab).trans (hcomm b).symm)))
      have hab := hg (show g (DirectSum.lof k ℕ (td A H) d x) =
          g (DirectSum.lof k ℕ (td A H) d y) by simp [g, hxy])
      have hh := congrArg (fun z : ⨁ d, td A H d => z d) hab
      exact DFinsupp.single_eq_same.symm.trans (hh.trans DFinsupp.single_eq_same)
    · intro hd x y hxy
      apply e.symm.injective
      have hh : g (e.symm x) = g (e.symm y) := by
        apply polyPack.injective
        rw [← hcomm, ← hcomm, e.apply_symm_apply, e.apply_symm_apply, hxy]
      apply DFinsupp.ext
      intro d
      apply hd d
      exact (graded_coord (gradeMap A H) _ d).symm.trans
        ((congrArg (fun z : ⨁ d, hom k n d => z d) hh).trans
          (graded_coord (gradeMap A H) _ d))
  have hrank (d : ℕ) : Module.finrank k (td A H d) =
      ∑ i ∈ Finset.range (d+1), Module.finrank k (piece A.toSubmodule i) *
        Module.finrank k ((hom k n (d-i)) ⧸
          ((I.restrictScalars k).comap (hom k n (d-i)).subtype)) := by
    rw [Module.finrank_directSum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.finrank_tensorProduct, quotient_rank I H hH hIH hIG]
  rw [show Function.Bijective (mulTensorMap A H) ↔
    Function.Injective (mulTensorMap A H) from ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩, hinj]
  apply forall_congr'
  intro d
  rw [← hrank d]
  letI pieceGroup (S : Submodule k (Poly k n)) (j : ℕ) : AddCommGroup (piece S j) :=
    Submodule.addCommGroup _
  letI blockGroup (i : Fin (d+1)) : AddCommGroup (tb A H i (d-i)) :=
    TensorProduct.addCommGroup
  letI : AddCommGroup (td A H d) := DirectSum.instAddCommGroup
  exact finite_bijective_iff (k := k) (U := td A H d) (V := hom k n d)
    (gradeMap A H d) (hds d)

end OMA.Mo215294

open OMA.Mo215294 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_215294.main := by
  intro k _ n A hA I hI H hH hIH
  have hfree := free_iff A H I hA hI hH hIH
  refine ⟨hfree.1, graded_series A H I hA hH hIH ?_ hfree.2⟩
  letI : GradedAlgebra (homogeneousSubmodule (Fin n) k) := MvPolynomial.gradedAlgebra
  have hhom : I.IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
    rw [hI, ← span_positive A hA]
    apply Ideal.homogeneous_span
    rintro p ⟨_, j, _, hp⟩
    exact ⟨j, (mem_homogeneousSubmodule j p).mpr hp⟩
  exact fun p hp d => homogeneousComponent_mem_of_mem hhom hp d
