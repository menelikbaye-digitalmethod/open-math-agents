import OMAStatements.S_mo_232208

namespace OMA.X_mo_232208

open OMA.S_mo_232208

variable {P : Type*} [Fintype P]

private lemma inner_ray (x : E P) (i j : P) :
    inner ℝ x (ray i j) = x (Sum.inl i) - x (Sum.inr j) := by
  classical
  simp [ray, inner_sub_right, EuclideanSpace.inner_single_right]

private lemma span_dimension (R : P → P → Prop) :
    Module.finrank ℝ (Submodule.span ℝ (rays R)) + Nat.card (graph R).ConnectedComponent =
      Module.finrank ℝ (E P) := by
  classical
  let S := Submodule.span ℝ (rays R)
  let e := WithLp.linearEquiv 2 ℝ (P ⊕ P → ℝ)
  let G := graph R
  have horth (x : E P) : x ∈ Sᗮ ↔ ∀ i j, R i j → x (Sum.inl i) = x (Sum.inr j) := by
    rw [Submodule.mem_orthogonal']
    constructor
    · intro h i j hij
      exact sub_eq_zero.mp ((inner_ray x i j).symm.trans
        (h _ (Submodule.subset_span (show ray i j ∈ rays R from ⟨i,j,hij,rfl⟩))))
    · intro h
      change S ≤ (innerSL ℝ x).toLinearMap.ker
      apply Submodule.span_le.mpr
      rintro _ ⟨i,j,hij,rfl⟩
      change inner ℝ x (ray i j) = 0
      rw [inner_ray, h i j hij, sub_self]
  have hmap : Sᗮ.map e.toLinearMap = (G.lapMatrix ℝ).toLin'.ker := by
    ext f
    rw [Submodule.mem_map_equiv, horth, LinearMap.mem_ker, Matrix.toLin'_apply,
      SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj]
    change (∀ i j, R i j → f (Sum.inl i) = f (Sum.inr j)) ↔
      ∀ x y, G.Adj x y → f x = f y
    constructor
    · intro h x y hg
      rcases hg.2 with ⟨i,j,rfl,rfl,hij⟩ | ⟨i,j,rfl,rfl,hij⟩
      · exact h i j hij
      · exact (h i j hij).symm
    · intro h i j hij
      exact h _ _ ⟨Sum.inl_ne_inr, Or.inl ⟨i,j,rfl,rfl,hij⟩⟩
  have hk := G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix
  rw [← hmap, e.finrank_map_eq] at hk
  rw [Nat.card_eq_fintype_card, hk]
  exact S.finrank_add_finrank_orthogonal

private lemma cut_ray [PartialOrder P] (A : Set P) {i j : P} (hij : i < j) :
    0 ≤ inner ℝ (cut A) (ray i j) ∧
    (inner ℝ (cut A) (ray i j) = 0 ↔ tight A i j) := by
  classical
  have hmark : marked A (Sum.inr j) → marked A (Sum.inl i) := by
    rintro ⟨a, ha, hj⟩
    exact ⟨a, ha, hij.trans_le hj⟩
  rw [inner_ray]
  change 0 ≤ (if marked A (Sum.inl i) then (1:ℝ) else 0) -
      (if marked A (Sum.inr j) then 1 else 0) ∧ _
  by_cases hl : marked A (Sum.inl i) <;> by_cases hr : marked A (Sum.inr j) <;>
    simp_all [tight, cut]

end OMA.X_mo_232208

open OMA.S_mo_232208 OMA.X_mo_232208 in
theorem OMA.solution : type_of% @OMA.S_mo_232208.main := by
  classical
  intro P _ _ A _
  let R := fun i j : P => i < j
  let C := (PointedCone.hull ℝ (rays R) : Set (E P))
  let φ := fun x : E P => inner ℝ (cut A) x
  let S := Submodule.span ℝ (rays (tight A))
  let F := {x ∈ C | φ x = 0}
  have generator (i j : P) (ht : tight A i j) : ray i j ∈ S :=
    Submodule.subset_span (show ray i j ∈ rays (tight A) from ⟨i,j,ht,rfl⟩)
  have hface (x : E P) (hx : x ∈ C) : 0 ≤ φ x ∧ (φ x = 0 → x ∈ S) := by
    change x ∈ Submodule.span {r : ℝ // 0 ≤ r} (rays R) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,j,hij,rfl⟩ := hx
      have h := cut_ray A hij
      exact ⟨h.1, fun he => generator i j (h.2.mp he)⟩
    | zero => simp [φ]
    | add x y _ _ hx hy =>
      change 0 ≤ inner ℝ (cut A) (x+y) ∧ (inner ℝ (cut A) (x+y) = 0 → _)
      rw [inner_add_right]
      refine ⟨add_nonneg hx.1 hy.1, fun he => ?_⟩
      change φ x + φ y = 0 at he
      exact S.add_mem (hx.2 (le_antisymm (by linarith [hy.1]) hx.1))
        (hy.2 (le_antisymm (by linarith [hx.1]) hy.1))
    | smul r x _ hx =>
      change 0 ≤ inner ℝ (cut A) ((r : ℝ) • x) ∧ (inner ℝ (cut A) ((r : ℝ) • x) = 0 → _)
      rw [real_inner_smul_right]
      refine ⟨mul_nonneg r.2 hx.1, fun he => ?_⟩
      change (r : ℝ) • x ∈ S
      rcases mul_eq_zero.mp he with hr | hz
      · simp [hr]
      · exact S.smul_mem _ (hx.2 hz)
  have hs : Submodule.span ℝ F = S := by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun x hx => (hface x hx.1).2 hx.2
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,j,ht,rfl⟩
      exact Submodule.subset_span (show ray i j ∈ F from
        ⟨PointedCone.subset_hull ⟨i,j,ht.1,rfl⟩, (cut_ray A ht.1).2.mpr ht⟩)
  have hc : Submodule.span ℝ C = Submodule.span ℝ (rays R) :=
    le_antisymm (Submodule.span_le.mpr (PointedCone.hull_le_span ℝ _))
      (Submodule.span_mono PointedCone.subset_hull)
  change ((∀ x ∈ C, 0 ≤ φ x) ∧
    Module.finrank ℝ (Submodule.span ℝ F) + 1 = Module.finrank ℝ (Submodule.span ℝ C)) ↔ _
  rw [and_iff_right (fun x hx => (hface x hx).1), hs, hc]
  have h1 := span_dimension R
  have h2 := span_dimension (tight A)
  dsimp only [S, R] at *
  omega

