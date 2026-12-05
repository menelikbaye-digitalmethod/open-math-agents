import OMAStatements.S_mo_338208

open OMA.S_mo_338208 LinearMap

private lemma row_range {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    (rowStep P a).range = P.range ⊓ a.ker := by
  classical
  unfold rowStep
  split
  next h =>
    let u := P (Pi.basisFun ℝ (Fin n) h.choose)
    have hu : a u ≠ 0 := h.choose_spec
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨P.range.sub_mem (mem_range_self _ _) (P.range.smul_mem _ (mem_range_self _ _)),?_⟩
      change a (P x - ((a u)⁻¹ * a (P x)) • u) = 0
      rw [map_sub,map_smul,smul_eq_mul]; field_simp; ring
    · rintro ⟨⟨x,rfl⟩,hx⟩
      refine ⟨x,?_⟩
      change a (P x) = 0 at hx
      change P x - ((a u)⁻¹ * a (P x)) • u = P x
      simp [hx]
  next h =>
    have ha : a.comp P = 0 := by
      apply (Pi.basisFun ℝ (Fin n)).ext
      intro i
      exact not_ne_iff.mp (fun hn => h ⟨i,hn⟩)
    apply (inf_eq_left.mpr ?_).symm
    rintro _ ⟨x,rfl⟩
    exact congrArg (fun f : V n →ₗ[ℝ] ℝ => f x) ha

theorem OMA.solution : type_of% @OMA.S_mo_338208.main := by
  intro n rows
  have fold (l : List (V n →ₗ[ℝ] ℝ)) (P : V n →ₗ[ℝ] V n) (x : V n) :
      x ∈ (l.foldl rowStep P).range ↔ x ∈ P.range ∧ ∀ a ∈ l, a x = 0 := by
    induction l generalizing P with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons,ih,row_range]
      simp [Submodule.mem_inf,mem_ker,and_assoc]
  let f := kernelColumns rows
  have span : Submodule.span ℝ (Set.range (fun i : Fin n => f (Pi.basisFun ℝ (Fin n) i))) = f.range := by
    rw [show Set.range (fun i : Fin n => f (Pi.basisFun ℝ (Fin n) i)) =
      f '' Set.range (Pi.basisFun ℝ (Fin n)) by ext; simp]
    rw [← Submodule.map_span,(Pi.basisFun ℝ (Fin n)).span_eq,Submodule.map_top]
  rw [span]
  ext x
  change x ∈ (rows.foldl rowStep LinearMap.id).range ↔ _
  rw [fold]
  simp [Submodule.mem_iInf,mem_ker]

