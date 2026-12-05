import OMAStatements.S_mo_289366

namespace OMA.X_mo_289366

open OMA.S_mo_289366
open scoped TensorProduct

variable {G : Type*} [Group G]

private lemma delta_one : delta (1 : G) = 0 := Subtype.ext (sub_self _)

private lemma trans_delta (k g : G) : translate k (delta g) = delta (k*g) - delta k := by
  apply Subtype.ext
  simp only [OMA.S_mo_289366.translate,LinearMap.codRestrict_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    Submodule.coe_sub,delta,map_sub,leftShift,Finsupp.linearCombination_single,one_smul,mul_one,
    sub_sub_sub_cancel_right]

private noncomputable def term (g : G) : Index G →₀ ℤ := by
  classical
  exact if h : g ≠ 1 then Finsupp.single ⟨g,h⟩ 1 else 0

private noncomputable def project : (G →₀ ℤ) →ₗ[ℤ] (Index G →₀ ℤ) :=
  Finsupp.linearCombination ℤ term

private noncomputable def build : (Index G →₀ ℤ) →ₗ[ℤ] I G :=
  Finsupp.linearCombination ℤ (fun i => delta i.val)

private lemma project_delta (g : G) : project (delta g).val = term g := by
  change project (Finsupp.single g 1 - Finsupp.single 1 1) = term g
  simp [project,term]

private lemma build_project (x : G →₀ ℤ) :
    (build (project x)).val = x - (aug G x) • Finsupp.single 1 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add,Submodule.coe_add,add_smul,hf,hg]
    abel
  | single i c =>
    by_cases hi : i = 1
    · subst i
      simp [build,project,term,aug]
    · simp [build,project,term,hi,aug,delta,smul_sub]

private noncomputable def diffBasis (G : Type*) [Group G] : Module.Basis (Index G) ℤ (I G) := by
  let r := project.comp (I G).subtype
  have h1 : r.comp build = LinearMap.id := by
    apply (Finsupp.basisSingleOne (R := ℤ)).ext
    intro i
    change project (build (Finsupp.single i 1)).val = _
    simp [build,project_delta,term,i.property]
  have h2 : build.comp r = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (build (project x.val)).val = x.val
    rw [build_project,show aug G x.val = 0 from x.property,zero_smul,sub_zero]
  exact ⟨LinearEquiv.ofLinearMap r build h1 h2⟩

private lemma diffBasis_apply (i : Index G) : diffBasis G i = delta i.val := by
  change build (Finsupp.single i 1) = _
  simp [build]

private noncomputable def forwardMap : Pairs G →ₗ[ℤ] (I G ⊗[ℤ] I G) :=
  Finsupp.linearCombination ℤ fun i : Index G × Index G =>
    delta i.1.val ⊗ₜ[ℤ] (delta (i.1.val*i.2.val) - delta i.1.val)

private lemma forward_symbol (g h : G) :
    forwardMap (symbol g h) = delta g ⊗ₜ[ℤ] (delta (g*h) - delta g) := by
  classical
  by_cases hg : g = 1
  · simp [hg,symbol,delta_one]
  · by_cases hh : h = 1
    · simp [hh,symbol]
    · simp [forwardMap,symbol,hg,hh]

private noncomputable def backMap : (I G ⊗[ℤ] I G) →ₗ[ℤ] Pairs G :=
  ((diffBasis G).tensorProduct (diffBasis G)).constr ℤ fun i : Index G × Index G =>
    symbol i.1.val (i.1.val⁻¹*i.2.val) - symbol i.1.val i.1.val⁻¹

private lemma back_delta (g h : G) : backMap (delta g ⊗ₜ[ℤ] delta h) =
    symbol g (g⁻¹*h) - symbol g g⁻¹ := by
  classical
  by_cases hg : g = 1
  · simp [hg,symbol,delta_one]
  · by_cases hh : h = 1
    · simp [hh,delta_one]
    · let i : Index G × Index G := (⟨g,hg⟩,⟨h,hh⟩)
      have hi : ((diffBasis G).tensorProduct (diffBasis G)) i = delta g ⊗ₜ[ℤ] delta h := by
        simp [i,diffBasis_apply]
      rw [← hi]
      exact ((diffBasis G).tensorProduct (diffBasis G)).constr_basis ℤ
        (fun j : Index G × Index G => symbol j.1.val (j.1.val⁻¹*j.2.val) - symbol j.1.val j.1.val⁻¹) i

private lemma forward_back : (forwardMap (G := G)).comp backMap = LinearMap.id := by
  apply ((diffBasis G).tensorProduct (diffBasis G)).ext
  rintro ⟨i,j⟩
  change forwardMap (backMap _) = _
  simp [Module.Basis.tensorProduct_apply,diffBasis_apply,back_delta,forward_symbol,
    TensorProduct.tmul_sub,TensorProduct.tmul_neg,delta_one]
  rfl

private lemma back_forward : (backMap (G := G)).comp forwardMap = LinearMap.id := by
  apply (Finsupp.basisSingleOne (R := ℤ)).ext
  rintro ⟨i,j⟩
  change backMap (forwardMap (Finsupp.single (i,j) 1)) = Finsupp.single _ 1
  simp [forwardMap,TensorProduct.tmul_sub,back_delta,symbol,i.property,j.property]

private lemma intertwines (k : G) : forwardMap.comp (act k) =
    (TensorProduct.map (translate k) (translate k)).comp forwardMap := by
  apply (Finsupp.basisSingleOne (R := ℤ)).ext
  rintro ⟨i,j⟩
  change forwardMap (act k (Finsupp.single (i,j) 1)) = TensorProduct.map _ _ (forwardMap _)
  simp only [act,Finsupp.linearCombination_single,one_smul,
    map_add,map_sub,forward_symbol]
  change _ = TensorProduct.map (translate k) (translate k)
    (forwardMap (Finsupp.single (i,j) 1))
  simp only [forwardMap,Finsupp.linearCombination_single,one_smul,TensorProduct.map_tmul,
    map_sub,trans_delta,TensorProduct.sub_tmul,TensorProduct.tmul_sub,mul_assoc]
  abel

end OMA.X_mo_289366

open OMA.S_mo_289366 OMA.X_mo_289366 in
theorem OMA.solution : type_of% @OMA.S_mo_289366.main := by
  intro G _ _
  exact ⟨LinearEquiv.ofLinearMap forwardMap backMap forward_back back_forward,
    forward_symbol, fun k x => LinearMap.congr_fun (intertwines k) x⟩

