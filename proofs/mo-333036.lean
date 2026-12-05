import OMAStatements.S_mo_333036

namespace OMA.S_mo_333036

open Matrix NumberField
open scoped Pointwise nonZeroDivisors

variable {K : Type*} [Field K] {n d r : ℕ}

private theorem additiveBasis [NumberField K] (M : Submodule (𝓞 K) (Fin n → K))
    [M.IsLattice K] :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) ℚ (Fin n → K)),
      Submodule.span ℤ (Set.range b) = M.restrictScalars ℤ := by
  let N := M.restrictScalars ℤ
  have : N.IsLattice ℚ := by
    refine ⟨Submodule.FG.restrictScalars (Submodule.IsLattice.fg (A := K) (M := M)), ?_⟩
    apply top_unique
    intro x _
    have hx : x ∈ Submodule.span K (M : Set (Fin n → K)) := by
      rw [Submodule.IsLattice.span_eq_top]
      trivial
    obtain ⟨⟨_, z, hz, rfl⟩, hzx⟩ := multiple_mem_span_of_mem_localization_span
      (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) K _ x hx
    simp only [Submonoid.smul_def, algebraMap_smul, Submodule.span_eq] at hzx
    have hz0 : (z : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hz)
    have hmem : (z : ℚ) • x ∈ Submodule.span ℚ (N : Set (Fin n → K)) := by
      rw [Int.cast_smul_eq_zsmul]
      exact Submodule.subset_span hzx
    simpa [smul_smul, hz0] using
      (Submodule.span ℚ (N : Set (Fin n → K))).smul_mem (z : ℚ)⁻¹ hmem
  let b := Module.finBasis ℤ N
  refine ⟨_, b.extendOfIsLattice ℚ, ?_⟩
  have hr : Set.range (b.extendOfIsLattice ℚ) = N.subtype '' Set.range b := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact b.extendOfIsLattice_apply ℚ i
  rw [hr, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

variable [CharZero K]
variable (a : Module.Basis (Fin d) ℚ K) (b : Module.Basis (Fin r) ℚ (Fin n → K))

private abbrev carrier (b : Module.Basis (Fin r) ℚ (Fin n → K)) : Set (Fin n → K) :=
  (Submodule.span ℤ (Set.range b) : Submodule ℤ (Fin n → K))

private theorem integral_iff (g : SL n K) :
    integralEntries b g ↔ g • carrier b ⊆ carrier b := by
  let T := Submodule.span ℤ (Set.range b)
  have den_iff (q : ℚ) : q.den = 1 ↔ q ∈ Set.range (algebraMap ℤ ℚ) := by
    constructor
    · intro h
      exact ⟨q.num, (Rat.den_eq_one_iff q).mp h⟩
    · rintro ⟨z, rfl⟩
      simp
  have mem_iff (x : Fin n → K) : x ∈ T ↔ ∀ j, (b.repr x j).den = 1 := by
    simp only [T, b.mem_span_iff_repr_mem ℤ, den_iff]
  let f := (SpecialLinearGroup.toLin' g).toLinearMap.restrictScalars ℤ
  change integralEntries b g ↔ Submodule.map f T ≤ T
  rw [show T.map f = Submodule.span ℤ (f '' Set.range b) by exact Submodule.map_span _ _,
    Submodule.span_le]
  constructor
  · rintro h _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (mem_iff _).mpr (h i)
  · intro h i
    exact (mem_iff _).mp (h ⟨_, ⟨i, rfl⟩, rfl⟩)

private theorem same_iff (g h : SL n K) :
    sameLattice b g h ↔ g • carrier b = h • carrier b := by
  have inc (u v : SL n K) :
      integralEntries b (u⁻¹ * v) ↔ v • carrier b ⊆ u • carrier b := by
    rw [integral_iff]
    constructor
    · intro h'
      simpa only [mul_smul, smul_inv_smul] using Set.smul_set_mono (a := u) h'
    · intro h'
      simpa only [mul_smul, inv_smul_smul] using Set.smul_set_mono (a := u⁻¹) h'
  rw [sameLattice, inc, inc]
  exact ⟨fun h' => Set.Subset.antisymm h'.2 h'.1, fun e => ⟨e.ge, e.le⟩⟩

private theorem rep_image (w : List (Move n d)) :
    representative a b w • carrier b = wordMatrix a w • carrier b := by
  apply (same_iff b _ _).mp
  unfold representative
  exact Nat.find_spec (p := fun k =>
    sameLattice b (wordMatrix a (wordAt n d k)) (wordMatrix a w)) (by
      refine ⟨Encodable.encode w + 1, (same_iff b _ _).mpr ?_⟩
      simp [wordAt])

private theorem rep_of_loop (w : List (Move n d))
    (h : wordMatrix a w • carrier b = carrier b) : representative a b w = 1 := by
  unfold representative
  have h0 : sameLattice b (wordMatrix a (wordAt n d 0)) (wordMatrix a w) := by
    apply (same_iff b _ _).mpr
    simpa [wordAt, wordMatrix] using h.symm
  rw [(Nat.find_eq_zero _).mpr h0]
  simp [wordMatrix, wordAt]

private theorem word_surjective (g : SL n K) :
    ∃ w : List (Move n d), wordMatrix a w = g := by
  classical
  obtain ⟨u, v, D, hD, h⟩ := SpecialLinearGroup.exists_list_transvec_mul_diagonal_mul_list_transvec g
  let enc (t : TransvectionStruct (Fin n) K) : Move n d :=
    Sum.inl (t.i, t.j, a.equivFun t.c)
  let diag : Move n d := Sum.inr (fun i => a.equivFun (D i))
  have he (t : TransvectionStruct (Fin n) K) : moveMatrix a (enc t) = t.toSpecialLinearGroup := by
    simp [enc, moveMatrix, t.hij, TransvectionStruct.toSpecialLinearGroup_def]
  have hd : moveMatrix a diag = ⟨diagonal D, hD⟩ := by
    simp [diag, moveMatrix, hD]
    rfl
  refine ⟨u.map enc ++ [diag] ++ v.map enc, ?_⟩
  simp [wordMatrix, List.map_map, Function.comp_def, he, hd, h]
  exact (mul_assoc (u.map TransvectionStruct.toSpecialLinearGroup).prod
    (⟨diagonal D, hD⟩ : SL n K) (v.map TransvectionStruct.toSpecialLinearGroup).prod).symm

private theorem generate_lattice :
    Subgroup.closure (generators a b) = MulAction.stabilizer (SL n K) (carrier b) := by
  let H := Subgroup.closure (generators a b)
  have step (s : Move n d) (w : List (Move n d)) :
      wordMatrix a (s :: w) = moveMatrix a s * wordMatrix a w := rfl
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨w, s, rfl⟩
    change ((representative a b (s :: w))⁻¹ * moveMatrix a s * representative a b w) •
      carrier b = carrier b
    rw [mul_smul, mul_smul, rep_image, ← mul_smul (moveMatrix a s) (wordMatrix a w),
      ← step, ← rep_image a b (s :: w), inv_smul_smul]
  · intro g hg
    obtain ⟨w, rfl⟩ := word_surjective a g
    have telescopes (l : List (Move n d)) :
        (representative a b l)⁻¹ * wordMatrix a l ∈ H := by
      induction l with
      | nil =>
        rw [rep_of_loop a b [] (by simp [wordMatrix])]
        simp [wordMatrix]
      | cons s l ih =>
        have he : (representative a b (s :: l))⁻¹ * moveMatrix a s * representative a b l ∈ H :=
          Subgroup.subset_closure ⟨l, s, rfl⟩
        simpa only [mul_assoc, mul_inv_cancel_left, step] using H.mul_mem he ih
    simpa only [rep_of_loop a b w (MulAction.mem_stabilizer_iff.mp hg), inv_one, one_mul]
      using telescopes w

end OMA.S_mo_333036

open OMA.S_mo_333036 in
theorem OMA.solution : type_of% @OMA.S_mo_333036.main := by
  intro K _ _ n M _
  refine ⟨additiveBasis M, ?_⟩
  intro d r a b hb
  have h : carrier b = (M : Set (Fin n → K)) :=
    congrArg (fun T : Submodule ℤ (Fin n → K) => (T : Set (Fin n → K))) hb
  rw [← h]
  exact generate_lattice a b
