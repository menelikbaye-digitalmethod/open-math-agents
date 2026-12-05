import OMAStatements.S_wp_zeeman_conjecture

-- Reduction wp-zeeman-conjecture.R1 of Zeeman's Conjecture

/-!
Vertex Lower Bound, Explicit 2-Simplex Collapse, and Collapsibility Split for Zeeman's Conjecture

Proves unconditionally:
1. Vertex-Count Lower Bound (`three_le_of_exists_three_face`): any `K : Complex n` possessing a
   `2`-simplex (`s.card = 3`) satisfies `3 ≤ n` (`s.card ≤ Fintype.card (Fin n) = n`).
2. General Free-Pair Collapse Constructor (`exists_elementaryCollapse`): whenever `s ⊂ t` in
   `K.faces` satisfies `t.card = s.card + 1` and `t` is the unique strict coface of `s` in `K`,
   `K.faces \ {s, t}` automatically satisfies `IsRelLowerSet _ Finset.Nonempty`, yielding a valid
   `L : Complex n` with `ElementaryCollapse K L`.
3. Complete Collapsibility of All `3`-Vertex `2`-Complexes (`zeeman_three_collapsible`,
   `four_le_of_not_collapsible`): every `K : Complex 3` containing a `3`-element face equals the
   full `2`-simplex `{s : Finset (Fin 3) | s.Nonempty}` and collapses to `{{0}}` in three explicit
   elementary collapses (`{1, 2} ⊂ {0, 1, 2}`, `{1} ⊂ {0, 1}`, `{2} ⊂ {0, 2}`), forcing `4 ≤ n` for
   every non-collapsible `2`-complex.

Splits into:
* `H1`: Collapsible `2`-complexes (`3 ≤ n` and `K` collapses to a single vertex — proved theorem by
  E. C. Zeeman 1964: if `K` is collapsible, `K × I` is collapsible).
* `H2`: Non-collapsible contractible `2`-complexes (`4 ≤ n`, e.g. Zeeman's dunce hat — the open
  core of Zeeman's Conjecture).
-/

namespace OMA.R_wp_zeeman_conjecture_R1

open OMA.S_wp_zeeman_conjecture

/-- Any simplicial complex on `Fin n` containing a face of cardinality `3` satisfies `3 ≤ n`. -/
private lemma three_le_of_exists_three_face {n : ℕ} {K : Complex n}
    (h3 : ∃ s ∈ K.faces, s.card = 3) : 3 ≤ n := by
  obtain ⟨s, -, hs⟩ := h3
  have hle : s.card ≤ n := by
    calc
      s.card ≤ Fintype.card (Fin n) := Finset.card_le_univ s
      _ = n := Fintype.card_fin n
  omega

/-- Removing a free face `s` and its unique strict coface `t` (`t.card = s.card + 1`) from any
`Complex n` preserves `IsRelLowerSet _ Finset.Nonempty` and gives an `ElementaryCollapse` step. -/
private lemma exists_elementaryCollapse {n : ℕ} (K : Complex n) {s t : Finset (Fin n)}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊂ t) (hcard : t.card = s.card + 1)
    (huniq : ∀ u ∈ K.faces, s ⊂ u → u = t) :
    ∃ L : Complex n, ElementaryCollapse K L ∧ L.faces = K.faces \ {s, t} := by
  have hrel : IsRelLowerSet (K.faces \ {s, t}) Finset.Nonempty := by
    intro u hu
    obtain ⟨huK, hnot_st⟩ := hu
    have hus : u ≠ s := fun h => hnot_st (by rw [h]; exact Set.mem_insert s {t})
    have hut : u ≠ t :=
      fun h => hnot_st (by rw [h]; exact Set.mem_insert_of_mem s (Set.mem_singleton t))
    refine ⟨(K.isRelLowerSet_faces huK).1, fun v hvu hv_ne => ?_⟩
    refine ⟨(K.isRelLowerSet_faces huK).2 hvu hv_ne, fun hv_st => ?_⟩
    rcases Set.mem_insert_iff.mp hv_st with rfl | hvt_sing
    · exact hut (huniq u huK (lt_of_le_of_ne hvu hus.symm))
    · rw [Set.mem_singleton_iff.mp hvt_sing] at hvu
      exact hut (huniq u huK (lt_of_lt_of_le hst hvu))
  refine ⟨⟨K.faces \ {s, t}, hrel⟩, ⟨s, hs, t, ht, hst, hcard, huniq, rfl⟩, rfl⟩

/-- Every `Complex 3` possessing a `3`-element face has `faces = {s | s.Nonempty}` (the full
`2`-simplex on `Fin 3`). -/
private lemma faces_eq_nonempty_of_card_three {K : Complex 3}
    (h3 : ∃ s ∈ K.faces, s.card = 3) :
    K.faces = {s : Finset (Fin 3) | s.Nonempty} := by
  obtain ⟨s₀, hs₀K, hs₀_card⟩ := h3
  have hs₀_univ : s₀ = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ s₀)
      (by rw [Finset.card_univ, Fintype.card_fin, hs₀_card])
  rw [hs₀_univ] at hs₀K
  ext s
  exact ⟨fun hs => (K.isRelLowerSet_faces hs).1,
    fun hs => (K.isRelLowerSet_faces hs₀K).2 (Finset.subset_univ s) hs⟩

/-- Every `Complex 3` containing a `3`-element face collapses to `{{0}}` in `3` elementary
collapses. -/
private lemma zeeman_three_collapsible (K : Complex 3)
    (h3 : ∃ s ∈ K.faces, s.card = 3) :
    ∃ (P₀ : Complex 3) (v₀ : Fin 3),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}} := by
  let F₀ : Finset (Finset (Fin 3)) :=
    (Finset.univ : Finset (Finset (Fin 3))).filter Finset.Nonempty
  let F₁ : Finset (Finset (Fin 3)) := F₀ \ {{1, 2}, {0, 1, 2}}
  let F₂ : Finset (Finset (Fin 3)) := F₁ \ {{1}, {0, 1}}
  let F₃ : Finset (Finset (Fin 3)) := F₂ \ {{2}, {0, 2}}
  have h1_mem : ({1, 2} : Finset (Fin 3)) ∈ F₀ ∧ ({0, 1, 2} : Finset (Fin 3)) ∈ F₀ := by decide
  have h1_rel : ({1, 2} : Finset (Fin 3)) ⊂ {0, 1, 2} ∧
      ({0, 1, 2} : Finset (Fin 3)).card = ({1, 2} : Finset (Fin 3)).card + 1 := by decide
  have h1_uniq : ∀ u ∈ F₀, ({1, 2} : Finset (Fin 3)) ⊂ u → u = {0, 1, 2} := by decide
  have h2_mem : ({1} : Finset (Fin 3)) ∈ F₁ ∧ ({0, 1} : Finset (Fin 3)) ∈ F₁ := by decide
  have h2_rel : ({1} : Finset (Fin 3)) ⊂ {0, 1} ∧
      ({0, 1} : Finset (Fin 3)).card = ({1} : Finset (Fin 3)).card + 1 := by decide
  have h2_uniq : ∀ u ∈ F₁, ({1} : Finset (Fin 3)) ⊂ u → u = {0, 1} := by decide
  have h3_mem : ({2} : Finset (Fin 3)) ∈ F₂ ∧ ({0, 2} : Finset (Fin 3)) ∈ F₂ := by decide
  have h3_rel : ({2} : Finset (Fin 3)) ⊂ {0, 2} ∧
      ({0, 2} : Finset (Fin 3)).card = ({2} : Finset (Fin 3)).card + 1 := by decide
  have h3_uniq : ∀ u ∈ F₂, ({2} : Finset (Fin 3)) ⊂ u → u = {0, 2} := by decide
  have hF₃_eq : F₃ = {{(0 : Fin 3)}} := by decide
  have hK_F₀ : K.faces = (F₀ : Set (Finset (Fin 3))) := by
    rw [faces_eq_nonempty_of_card_three h3]
    ext s
    simp [F₀]
  have hsdiff_coe : ∀ (A : Finset (Finset (Fin 3))) (a b : Finset (Fin 3)),
      (A : Set (Finset (Fin 3))) \ {a, b} = ((A \ {a, b} : Finset _) : Set _) := by
    intro A a b
    ext x
    simp
  obtain ⟨K₁, hstep1, hK₁_faces⟩ := exists_elementaryCollapse K
    (hK_F₀ ▸ Finset.mem_coe.mpr h1_mem.1)
    (hK_F₀ ▸ Finset.mem_coe.mpr h1_mem.2)
    h1_rel.1 h1_rel.2
    (fun u hu => h1_uniq u (Finset.mem_coe.mp (hK_F₀ ▸ hu)))
  have hK₁_F₁ : K₁.faces = (F₁ : Set (Finset (Fin 3))) := by
    rw [hK₁_faces, hK_F₀, hsdiff_coe]
  obtain ⟨K₂, hstep2, hK₂_faces⟩ := exists_elementaryCollapse K₁
    (hK₁_F₁ ▸ Finset.mem_coe.mpr h2_mem.1)
    (hK₁_F₁ ▸ Finset.mem_coe.mpr h2_mem.2)
    h2_rel.1 h2_rel.2
    (fun u hu => h2_uniq u (Finset.mem_coe.mp (hK₁_F₁ ▸ hu)))
  have hK₂_F₂ : K₂.faces = (F₂ : Set (Finset (Fin 3))) := by
    rw [hK₂_faces, hK₁_F₁, hsdiff_coe]
  obtain ⟨K₃, hstep3, hK₃_faces⟩ := exists_elementaryCollapse K₂
    (hK₂_F₂ ▸ Finset.mem_coe.mpr h3_mem.1)
    (hK₂_F₂ ▸ Finset.mem_coe.mpr h3_mem.2)
    h3_rel.1 h3_rel.2
    (fun u hu => h3_uniq u (Finset.mem_coe.mp (hK₂_F₂ ▸ hu)))
  have hK₃_end : K₃.faces = {{(0 : Fin 3)}} := by
    rw [hK₃_faces, hK₂_F₂, hsdiff_coe]
    change ((F₃ : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) = {{(0 : Fin 3)}}
    rw [hF₃_eq]
    ext x
    simp
  exact ⟨K₃, 0, ((Relation.ReflTransGen.single hstep1).tail hstep2).tail hstep3, hK₃_end⟩

/-- Every non-collapsible `K : Complex n` possessing a `3`-element face has `4 ≤ n`. -/
private lemma four_le_of_not_collapsible {n : ℕ} {K : Complex n}
    (h3 : ∃ s ∈ K.faces, s.card = 3)
    (hnot : ¬ ∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}) :
    4 ≤ n := by
  have hn3 : 3 ≤ n := three_le_of_exists_three_face h3
  by_cases heq : n = 3
  · subst heq
    exact absurd (zeeman_three_collapsible K h3) hnot
  · omega

/-- Zeeman's 1964 Theorem for collapsible `2`-complexes: if `K` collapses to a point, then `K × I`
admits a piecewise-affine triangulation collapsing to a point. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Complex n), 3 ≤ n →
    (∀ s ∈ K.faces, s.card ≤ 3) → (∃ s ∈ K.faces, s.card = 3) →
    ContractibleSpace ↥(realization K) →
    (∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}) →
    ∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism K)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism K) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}

/-- Open core of Zeeman's Conjecture: non-collapsible contractible `2`-complexes on `4 ≤ n`
vertices (such as triangulations of Zeeman's dunce hat). -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Complex n), 4 ≤ n →
    (∀ s ∈ K.faces, s.card ≤ 3) → (∃ s ∈ K.faces, s.card = 3) →
    ContractibleSpace ↥(realization K) →
    (¬ ∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}) →
    ∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism K)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism K) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}

theorem main : H1 → H2 → type_of% @OMA.S_wp_zeeman_conjecture.main := by
  intro h1 h2 n K hle3 hex3 hcontr
  by_cases hcoll : ∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}
  · exact h1 n K (three_le_of_exists_three_face hex3) hle3 hex3 hcontr hcoll
  · exact h2 n K (four_le_of_not_collapsible hex3 hcoll) hle3 hex3 hcontr hcoll

end OMA.R_wp_zeeman_conjecture_R1
