import OMAStatements.S_mo_480118

open OMA.S_mo_480118 Submodule WithLp
open scoped RealInnerProductSpace

private abbrev V := E 3

private def vector (x y z : ℝ) : V := WithLp.toLp 2 ![x, y, z]

private theorem vector_nonzero {x y z : ℝ} (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    vector x y z ≠ 0 := by
  intro hv
  have hx : x = 0 := congrArg (fun u : V => u 0) hv
  have hy : y = 0 := congrArg (fun u : V => u 1) hv
  have hz : z = 0 := congrArg (fun u : V => u 2) hv
  exact h.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))

private noncomputable def direction (x y z : ℝ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : Line 3 :=
  ⟨ℝ ∙ vector x y z, finrank_span_singleton (vector_nonzero h)⟩

private noncomputable def X₁ : Line 3 := direction 1 0 0 (by norm_num)
private noncomputable def X₂ : Line 3 := direction 1 1 (-1) (by norm_num)
private noncomputable def X₃ : Line 3 := direction 3 2 13 (by norm_num)
private noncomputable def C : Line 3 := direction 0 0 1 (by norm_num)
private noncomputable def D : Line 3 := direction 1 0 1 (by norm_num)
private noncomputable def Y₁ : Line 3 := direction 1 0 (-1) (by norm_num)
private noncomputable def U : Line 3 := direction 3 2 (-1) (by norm_num)
private noncomputable def Y₂ : Line 3 := direction 2 (-1) 4 (by norm_num)
private noncomputable def Y₃ : Line 3 := direction 3 2 0 (by norm_num)

private theorem inner_vector (x y z a b c : ℝ) :
    inner ℝ (vector x y z) (vector a b c) = x * a + y * b + z * c := by
  simp [PiLp.inner_apply, vector, Fin.sum_univ_succ, add_assoc, mul_comm]

private theorem vector_combination (r s x y z a b c : ℝ) :
    r • vector x y z + s • vector a b c = vector (r * x + s * a) (r * y + s * b) (r * z + s * c) := by
  ext i
  fin_cases i <;> rfl

private theorem span_orthogonal (x y : V) :
    (ℝ ∙ x) ⟂ (ℝ ∙ y) ↔ inner ℝ x y = 0 := by
  rw [Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_orthogonal_singleton_iff_inner_left]

private theorem combination_in_span (x y : V) (r s : ℝ) :
    r • x + s • y ∈ (ℝ ∙ x) ⊔ (ℝ ∙ y) :=
  Submodule.add_mem _ (Submodule.smul_mem _ r (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
    (Submodule.smul_mem _ s (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))

private theorem same_span (x y u v : V)
    (hx : ∃ r s : ℝ, x = r • u + s • v) (hy : ∃ r s : ℝ, y = r • u + s • v)
    (hu : ∃ r s : ℝ, u = r • x + s • y) (hv : ∃ r s : ℝ, v = r • x + s • y) :
    (ℝ ∙ x) ⊔ (ℝ ∙ y) = (ℝ ∙ u) ⊔ (ℝ ∙ v) := by
  have h (a b c : V) (ha : ∃ r s : ℝ, a = r • b + s • c) :
      ℝ ∙ a ≤ (ℝ ∙ b) ⊔ (ℝ ∙ c) := by
    rcases ha with ⟨r, s, rfl⟩
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (combination_in_span _ _ _ _)
  exact le_antisymm (sup_le (h _ _ _ hx) (h _ _ _ hy)) (sup_le (h _ _ _ hu) (h _ _ _ hv))

private theorem first_change_span : X₁.1 ⊔ C.1 = D.1 ⊔ Y₁.1 := by
  change (ℝ ∙ vector 1 0 0) ⊔ (ℝ ∙ vector 0 0 1) =
    (ℝ ∙ vector 1 0 1) ⊔ (ℝ ∙ vector 1 0 (-1))
  apply same_span
  · exact ⟨1 / 2, 1 / 2, by rw [vector_combination]; norm_num⟩
  · exact ⟨1 / 2, -1 / 2, by rw [vector_combination]; norm_num⟩
  · exact ⟨1, 1, by rw [vector_combination]; norm_num⟩
  · exact ⟨1, -1, by rw [vector_combination]; norm_num⟩

private theorem second_change_span : D.1 ⊔ X₂.1 = U.1 ⊔ Y₂.1 := by
  change (ℝ ∙ vector 1 0 1) ⊔ (ℝ ∙ vector 1 1 (-1)) =
    (ℝ ∙ vector 3 2 (-1)) ⊔ (ℝ ∙ vector 2 (-1) 4)
  apply same_span
  · exact ⟨1 / 7, 2 / 7, by rw [vector_combination]; norm_num⟩
  · exact ⟨3 / 7, -1 / 7, by rw [vector_combination]; norm_num⟩
  · exact ⟨1, 2, by rw [vector_combination]; norm_num⟩
  · exact ⟨3, -1, by rw [vector_combination]; norm_num⟩

private theorem third_change_span : U.1 ⊔ X₃.1 = Y₃.1 ⊔ C.1 := by
  change (ℝ ∙ vector 3 2 (-1)) ⊔ (ℝ ∙ vector 3 2 13) =
    (ℝ ∙ vector 3 2 0) ⊔ (ℝ ∙ vector 0 0 1)
  apply same_span
  · exact ⟨1, -1, by rw [vector_combination]; norm_num⟩
  · exact ⟨1, 13, by rw [vector_combination]; norm_num⟩
  · exact ⟨13 / 14, 1 / 14, by rw [vector_combination]; norm_num⟩
  · exact ⟨-1 / 14, 1 / 14, by rw [vector_combination]; norm_num⟩

private abbrev Config := Line 3 →₀ ℕ

private noncomputable def token (l : Line 3) : Config := Finsupp.single l 1

private theorem elementary_change (a b c d : Line 3)
    (hab : a.1 ⟂ b.1) (hcd : c.1 ⟂ d.1) (hSpan : a.1 ⊔ b.1 = c.1 ⊔ d.1) :
    M 3 (token a + token b) (token c + token d) :=
  AddConGen.Rel.of _ _ ⟨a, b, c, d, hab, hcd, hSpan, rfl, rfl⟩

private noncomputable def initial : Config := token X₁ + token X₂ + token X₃
private noncomputable def final : Config := token Y₁ + token Y₂ + token Y₃

private theorem becomes_equal : M 3 (initial + token C) (final + token C) := by
  have h₁ := elementary_change X₁ C D Y₁
    (by norm_num [X₁, C, direction, span_orthogonal, inner_vector])
    (by norm_num [D, Y₁, direction, span_orthogonal, inner_vector])
    first_change_span
  have h₂ := elementary_change D X₂ U Y₂
    (by norm_num [D, X₂, direction, span_orthogonal, inner_vector])
    (by norm_num [U, Y₂, direction, span_orthogonal, inner_vector])
    second_change_span
  have h₃ := elementary_change U X₃ Y₃ C
    (by norm_num [U, X₃, direction, span_orthogonal, inner_vector])
    (by norm_num [Y₃, C, direction, span_orthogonal, inner_vector])
    third_change_span
  have h₁' := (M 3).add h₁ ((M 3).refl (token X₂ + token X₃))
  have h₂' := (M 3).add h₂ ((M 3).refl (token Y₁ + token X₃))
  have h₃' := (M 3).add h₃ ((M 3).refl (token Y₁ + token Y₂))
  apply (M 3).trans
    (y := token D + token Y₁ + (token X₂ + token X₃))
  · simpa only [initial, add_assoc, add_comm, add_left_comm] using h₁'
  apply (M 3).trans
    (y := token U + token Y₂ + (token Y₁ + token X₃))
  · simpa only [add_assoc, add_comm, add_left_comm] using h₂'
  · simpa only [final, add_assoc, add_comm, add_left_comm] using h₃'

private def HasOrthogonalPair (a : Config) : Prop :=
  ∃ l k : Line 3, 0 < a l ∧ 0 < a k ∧ l.1 ⟂ k.1

private theorem pair_preserved_left {a : Config} (h : HasOrthogonalPair a) (b : Config) :
    HasOrthogonalPair (a + b) := by
  obtain ⟨l, k, hl, hk, ho⟩ := h
  refine ⟨l, k, ?_, ?_, ho⟩ <;> simp only [Finsupp.add_apply] <;> omega

private theorem pair_preserved_right {b : Config} (h : HasOrthogonalPair b) (a : Config) :
    HasOrthogonalPair (a + b) := by
  rw [add_comm]
  exact pair_preserved_left h a

private def invariant : AddCon Config where
  r a b := a = b ∨ (HasOrthogonalPair a ∧ HasOrthogonalPair b)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
    trans := by
      intro a b c hab hbc
      rcases hab with rfl | ⟨ha, hb⟩
      · exact hbc
      rcases hbc with rfl | ⟨_, hc⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩
  }
  add' := by
    intro w x y z h₁ h₂
    rcases h₁ with rfl | ⟨hw, hx⟩
    · rcases h₂ with rfl | ⟨hy, hz⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨pair_preserved_right hy _, pair_preserved_right hz _⟩
    · exact Or.inr ⟨pair_preserved_left hw _, pair_preserved_left hx _⟩

private theorem defining_pair (l k : Line 3) (h : l.1 ⟂ k.1) :
    HasOrthogonalPair (token l + token k) := by
  classical
  refine ⟨l, k, ?_, ?_, h⟩ <;>
    simp only [token, Finsupp.add_apply, Finsupp.single_apply, eq_self, if_true] <;> omega

private theorem invariant_of_relation : M 3 ≤ invariant := by
  apply AddCon.addConGen_le.mpr
  rintro a b ⟨l₁, l₂, l₃, l₄, h₁, h₂, _, rfl, rfl⟩
  exact Or.inr ⟨defining_pair l₁ l₂ h₁, defining_pair l₃ l₄ h₂⟩

private theorem initial_membership {l : Line 3} (h : 0 < initial l) :
    l = X₁ ∨ l = X₂ ∨ l = X₃ := by
  classical
  by_contra! hn
  have he : initial l = 0 := by
    simp [initial, token, Finsupp.add_apply, hn.1, hn.2.1, hn.2.2]
  omega

private theorem initial_pairless : ¬ HasOrthogonalPair initial := by
  rintro ⟨l, k, hl, hk, ho⟩
  rcases initial_membership hl with rfl | rfl | rfl <;>
    rcases initial_membership hk with rfl | rfl | rfl <;>
    norm_num [X₁, X₂, X₃, direction, span_orthogonal, inner_vector] at ho
  all_goals exact vector_nonzero (by norm_num) ho

private theorem unequal_coordinate {a b c x y z : ℝ} (h₁ : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h₂ : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (i : Fin 3)
    (hval : vector a b c i ≠ 0) (hzero : vector x y z i = 0) :
    direction a b c h₁ ≠ direction x y z h₂ := by
  intro hl
  have he : ℝ ∙ vector a b c = ℝ ∙ vector x y z := congrArg Subtype.val hl
  have hmem : vector a b c ∈ ℝ ∙ vector x y z := he ▸ Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  have hcoord := congrArg (fun u : V => u i) hr
  apply hval
  simpa only [PiLp.smul_apply, smul_eq_mul, hzero, mul_zero] using hcoord.symm

private theorem not_initial_eq_final : initial ≠ final := by
  classical
  have h₁ : Y₁ ≠ X₁ := unequal_coordinate _ _ 2 (by change (-1 : ℝ) ≠ 0; norm_num) rfl
  have h₂ : Y₂ ≠ X₁ := unequal_coordinate _ _ 1 (by norm_num [vector]) rfl
  have h₃ : Y₃ ≠ X₁ := unequal_coordinate _ _ 1 (by norm_num [vector]) rfl
  intro h
  have he : initial X₁ = final X₁ := congrArg (fun a : Config => a X₁) h
  have hleft : 0 < initial X₁ := by
    simp only [initial, token, Finsupp.add_apply, Finsupp.single_apply, eq_self, if_true]
    omega
  have hright : final X₁ = 0 := by
    simp [final, token, Finsupp.add_apply, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480118.main) := by
  intro main
  have hcan : M 3 initial final := (main 3).1 initial final (token C) becomes_equal
  have h : initial = final ∨ (HasOrthogonalPair initial ∧ HasOrthogonalPair final) :=
    invariant_of_relation hcan
  exact h.elim not_initial_eq_final (fun h => initial_pairless h.1)
