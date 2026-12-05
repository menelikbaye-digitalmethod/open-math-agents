import OMAStatements.S_mo_80072

namespace OMA.S_mo_80072

open MvPolynomial Submodule

variable {k : Type*} [Field k] {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}

private abbrev A (k : Type*) [Field k] {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :=
  ↥(invariants k H)

private theorem inv_fg :
    (⊤ : Subalgebra k (A k H)).FG := by
  let P := MvPolynomial (Fin n) k
  let : MulSemiringAction H P := {
    smul g p := rename (g.val : Fin n → Fin n) p
    one_smul := rename_id_apply
    mul_smul g h p := (rename_rename (h.val : Fin n → Fin n) (g.val : Fin n → Fin n) p).symm
    smul_zero g := map_zero (rename (R := k) (g.val : Fin n → Fin n))
    smul_one g := map_one (rename (R := k) (g.val : Fin n → Fin n))
    smul_add g := map_add (rename (R := k) (g.val : Fin n → Fin n))
    smul_mul g := map_mul (rename (R := k) (g.val : Fin n → Fin n)) }
  let : Algebra.IsInvariant (A k H) P H :=
    ⟨fun p hp => ⟨⟨p, hp⟩, rfl⟩⟩
  have hi := Algebra.IsInvariant.isIntegral (A k H) P H
  have ht : Algebra.FiniteType (A k H) P :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (A k H) P
  have hf := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨hi, ht⟩
  exact fg_of_fg_of_fg k (A k H) P Algebra.FiniteType.out hf.1 Subtype.val_injective

private lemma spanning_of_generating (s : Set (A k H))
    (hs : Algebra.adjoin k (symmetricElements k H ∪ s) = ⊤) :
    relations k H ⊔ span k s = ⊤ := by
  let L := relations k H ⊔ span k s
  have sym {p : A k H} (hp : p ∈ symmetricElements k H) : p ∈ L :=
    show p ∈ relations k H ⊔ span k s from
      (le_sup_left : relations k H ≤ L) (subset_span (Or.inl hp) : p ∈ relations k H)
  have scal (c : k) : algebraMap k (A k H) c ∈ L :=
    sym (IsSymmetric.C c)
  apply top_unique
  intro p hpTop
  clear hpTop
  have hp : p ∈ Algebra.adjoin k (symmetricElements k H ∪ s) := by rw [hs]; trivial
  change p ∈ L
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact sym hx
    · exact (le_sup_right : span k s ≤ L) (subset_span hx)
  | algebraMap r => exact scal r
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | mul x y _ _ hx hy =>
    let cx := constantCoeff x.val
    let cy := constantCoeff y.val
    let C' := algebraMap k (A k H)
    have hx0 : constantCoeff (x - C' cx).val = 0 := by
      change constantCoeff (x.val - C cx) = 0
      simp [cx]
    have hy0 : constantCoeff (y - C' cy).val = 0 := by
      change constantCoeff (y.val - C cy) = 0
      simp [cy]
    have hprod : (x - C' cx) * (y - C' cy) ∈ relations k H :=
      subset_span (Or.inr ⟨_, _, hx0, hy0, rfl⟩)
    have he : x * y = (x - C' cx) * (y - C' cy) + cx • y + cy • x - C' (cx * cy) := by
      simp only [Algebra.smul_def, C', map_mul]
      ring
    rw [he]
    exact L.sub_mem (L.add_mem (L.add_mem
      ((le_sup_left : relations k H ≤ L) hprod) (L.smul_mem cx hy)) (L.smul_mem cy hx)) (scal _)

private lemma span_image_of_generating (s : Finset (A k H))
    (hs : Algebra.adjoin k (symmetricElements k H ∪ (s : Set (A k H))) = ⊤) :
    span k ((relations k H).mkQ '' (s : Set (A k H))) = ⊤ := by
  classical
  rw [← Submodule.map_span, Submodule.map_mkQ_eq_top]
  exact spanning_of_generating _ hs

private noncomputable def part (d : ℕ) : A k H →ₗ[k] A k H :=
  ((homogeneousComponent d).comp (invariants k H).val.toLinearMap).codRestrict
    (invariants k H).toSubmodule (fun x g => by
      change rename _ (homogeneousComponent d x.val) = homogeneousComponent d x.val
      rw [rename_homogeneousComponent, x.property g])

private lemma part_val (d : ℕ) (x : A k H) :
    (part d x).val = homogeneousComponent d x.val := rfl

private lemma parts_sum (x : A k H) :
    ∑ i ∈ Finset.range (x.val.totalDegree + 1), part i x = x := by
  apply Subtype.ext
  change (invariants k H).val (∑ i ∈ Finset.range (x.val.totalDegree + 1), part i x) = x.val
  rw [map_sum]
  exact sum_homogeneousComponent x.val

private lemma part_pure {i d : ℕ} {p : A k H} (hp : p.val.IsHomogeneous i) :
    part d p = if d = i then p else 0 := by
  apply Subtype.ext
  split_ifs with h
  · subst d
    exact homogeneousComponent_eq_self hp
  · simp [part_val, homogeneousComponent_of_mem hp, h]

private lemma part_zero_of_aug {p : A k H} (hp : constantCoeff p.val = 0) :
    part 0 p = 0 := by
  apply Subtype.ext
  change homogeneousComponent 0 p.val = 0
  simp only [homogeneousComponent_zero, ← constantCoeff_eq, hp, map_zero]

private lemma prod_parts {d : ℕ} {T : Subalgebra k (A k H)}
    (lower : ∀ i < d, ∀ p : A k H, part i p ∈ T)
    {a b : A k H} (ha : constantCoeff a.val = 0) (hb : constantCoeff b.val = 0) :
    part d (a * b) ∈ T := by
  rw [congrArg₂ (fun u v : A k H => part d (u * v)) (parts_sum a).symm (parts_sum b).symm]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  apply T.sum_mem
  intro j _
  apply T.sum_mem
  intro i _
  have hh : ((part i a * part j b).val).IsHomogeneous (i + j) :=
    (homogeneousComponent_isHomogeneous i a.val).mul (homogeneousComponent_isHomogeneous j b.val)
  rw [part_pure hh]
  split_ifs with e
  · by_cases hi : i = 0
    · simp [hi, part_zero_of_aug ha]
    by_cases hj : j = 0
    · simp [hj, part_zero_of_aug hb]
    exact T.mul_mem (lower i (by omega) a) (lower j (by omega) b)
  · exact T.zero_mem

private lemma generating_of_homogeneous_span {s : Set (A k H)}
    (hom : ∀ p ∈ s, ∃ i, p.val.IsHomogeneous i)
    (hs : relations k H ⊔ span k s = ⊤) :
    Algebra.adjoin k (symmetricElements k H ∪ s) = ⊤ := by
  let T := Algebra.adjoin k (symmetricElements k H ∪ s)
  have hd (d : ℕ) : ∀ x : A k H, part d x ∈ T := by
    induction d using Nat.strong_induction_on with
    | h d lower =>
      let U := T.toSubmodule.comap (part d)
      have hrel : relations k H ≤ U := by
        apply Submodule.span_le.mpr
        intro p hp
        rcases hp with hsym | ⟨a, b, ha, hb, rfl⟩
        · apply Algebra.subset_adjoin (Set.mem_union_left _ ?_)
          intro g
          change rename g (homogeneousComponent d p.val) = homogeneousComponent d p.val
          rw [rename_homogeneousComponent, (hsym : p.val.IsSymmetric) g]
        · exact prod_parts lower ha hb
      have hgen : span k s ≤ U := by
        apply Submodule.span_le.mpr
        intro p hp
        obtain ⟨i, hi⟩ := hom p hp
        change part d p ∈ T
        rw [part_pure hi]
        split_ifs
        · exact Algebra.subset_adjoin (Or.inr hp)
        · exact T.zero_mem
      have ht : ⊤ ≤ U := hs ▸ sup_le hrel hgen
      exact fun x => ht (Submodule.mem_top : x ∈ ⊤)
  apply top_unique
  intro x _
  rw [← parts_sum x]
  exact T.sum_mem fun i _ => hd i x

private lemma homogeneous_span :
    span k {p : A k H | ∃ i, p.val.IsHomogeneous i} = ⊤ := by
  apply top_unique
  intro x _
  rw [← parts_sum x]
  exact Submodule.sum_mem _ fun i _ =>
    subset_span ⟨i, homogeneousComponent_isHomogeneous i x.val⟩

private lemma quotient_finite : Module.Finite k (A k H ⧸ relations k H) := by
  classical
  obtain ⟨s, hs⟩ := inv_fg (k := k) (H := H)
  have hgen : Algebra.adjoin k (symmetricElements k H ∪ (s : Set _)) = ⊤ := by
    apply top_unique
    rw [← hs]
    exact Algebra.adjoin_mono Set.subset_union_right
  refine ⟨s.image (relations k H).mkQ, ?_⟩
  rw [Finset.coe_image]
  exact span_image_of_generating s hgen

private lemma generator_count (m : ℕ) :
    (∃ s : Finset (invariants k H), s.card ≤ m ∧
      Algebra.adjoin k (symmetricElements k H ∪ (s : Set (invariants k H))) = ⊤) ↔
    Module.finrank k (invariants k H ⧸ relations k H) ≤ m := by
  classical
  let Q := A k H ⧸ relations k H
  let q := (relations k H).mkQ
  let : Module.Finite k Q := quotient_finite
  constructor
  · rintro ⟨s, hcard, hs⟩
    have hsp : span k (↑(s.image q) : Set Q) = ⊤ := by
      rw [Finset.coe_image]
      exact span_image_of_generating s hs
    have hle := finrank_span_finset_le_card (R := k) (s.image q)
    rw [Set.finrank, hsp, finrank_top] at hle
    exact hle.trans (Finset.card_image_le.trans hcard)
  · intro hdim
    let pure : Set (A k H) := {p | ∃ i, p.val.IsHomogeneous i}
    have hsp : span k (q '' pure) = ⊤ := by
      rw [← Submodule.map_span, show span k pure = ⊤ from homogeneous_span,
        Submodule.map_top, Submodule.range_mkQ]
    obtain ⟨t, hsub, hst, hli⟩ := exists_linearIndependent k (q '' pure)
    have ht : span k t = ⊤ := hst.trans hsp
    let bas : Module.Basis t k Q := Module.Basis.mk hli (by simpa using ht.ge)
    let : Fintype t := FiniteDimensional.fintypeBasisIndex bas
    choose f hp hf using fun j : t => hsub j.property
    let s := Finset.univ.image f
    refine ⟨s, ?_, generating_of_homogeneous_span ?_ ?_⟩
    · calc
        s.card ≤ Finset.univ.card := Finset.card_image_le
        _ = Module.finrank k Q := by rw [Finset.card_univ, Module.finrank_eq_card_basis bas]
        _ ≤ m := hdim
    · intro p h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact hp j
    · apply (Submodule.map_mkQ_eq_top _ _).mp
      rw [Submodule.map_span]
      apply top_unique
      rw [← ht]
      apply Submodule.span_mono
      intro x hx
      exact ⟨f ⟨x, hx⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hf ⟨x, hx⟩⟩

end OMA.S_mo_80072

theorem OMA.solution : type_of% @OMA.S_mo_80072.main := by
  intro k _ n _ H m
  exact OMA.S_mo_80072.generator_count m
