import FormalConjectures.ErdosProblems.«503»

/-!
Blokhuis bound: a signed weight on a finite isosceles set killed by all quadratic moments
vanishes (distance polynomial for two distances; otherwise a Gallai block, projected onto
its affine span, which fixes the block and collapses its complement to one point), so the
moment map into functions on unordered pairs of affine basis functions is injective.
The whole argument, all lemmas (trace_zero, two_dist, chain/Gallai lemmas, independent,
bound) and the final reduction are reused from the incumbent proof; this version only
streamlines it: trace_zero takes an affine map, the bound uses linear independence via
Fintype.linearIndependent_iff, and several steps are merged into single simp calls.
-/

namespace Blokhuis

open Module Finset EuclideanGeometry AffineSubspace
open scoped RealInnerProductSpace

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Moment (s : Finset ι) (p : ι → E) (w : ι → ℝ) :=
  ∀ f g : E →ᵃ[ℝ] ℝ, ∑ i ∈ s, w i * (f (p i) * g (p i)) = 0

private lemma trace_zero {s : Finset ι} {p : ι → E} {w : ι → ℝ} (h : Moment s p w)
    (φ : E →ᵃ[ℝ] E) : ∑ i ∈ s, w i * ‖φ (p i)‖ ^ 2 = 0 := by
  let e := stdOrthonormalBasis ℝ E
  have parseval i := (e.sum_inner_mul_inner (φ (p i)) (φ (p i))).symm
  simp_rw [← real_inner_self_eq_norm_sq, parseval, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun k _ ↦ by
    let v := (innerSL ℝ (e k)).toLinearMap.toAffineMap.comp φ
    simpa [v, real_inner_comm (e k)] using h v v

private lemma two_dist {s : Finset ι} {p : ι → E} {w : ι → ℝ} (hw : Moment s p w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b) :
    ∀ i ∈ s, w i = 0 := by
  classical
  let u i := ‖p i‖ ^ 2
  let h i j := ⟪p i, p j⟫
  let one := AffineMap.const ℝ E (1 : ℝ)
  let dot i := (innerSL ℝ (p i)).toLinearMap.toAffineMap
  have mass : ∑ i ∈ s, w i = 0 := by simpa [one] using hw one one
  have lin i : ∑ j ∈ s, w j * h i j = 0 := by simpa [one, dot, h] using hw one (dot i)
  have quad i : ∑ j ∈ s, w j * (h i j) ^ 2 = 0 := by simpa [dot, h, sq] using hw (dot i) (dot i)
  let H i j := (u i) ^ 2 - (a ^ 2 + b ^ 2) * u i + a ^ 2 * b ^ 2 / 2 + u i * u j +
      (a ^ 2 + b ^ 2 - 4 * u i) * h i j + 2 * (h i j) ^ 2
  have rows i : ∑ j ∈ s, w j * H i j = 0 := by
    simp only [H, mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (w _), ← mul_sum,
      mass, show ∑ j ∈ s, w j * u j = 0 from trace_zero hw (.id ℝ E), lin, quad, zero_mul, mul_zero, add_zero]
  have diag i (hi : i ∈ s) j (hj : j ∈ s) :
      H i j + H j i = if i = j then a ^ 2 * b ^ 2 else 0 := by
    rw [show H i j + H j i = (dist (p i) (p j) ^ 2 - a ^ 2) * (dist (p i) (p j) ^ 2 - b ^ 2) by
      simp only [H, h, real_inner_comm (p j) (p i), dist_eq_norm, norm_sub_sq_real, u]; ring]
    split_ifs with hij
    · simp [hij]
    · rcases hd i hi j hj hij with d | d <;> simp [d]
  have transpose : ∑ i ∈ s, ∑ j ∈ s, w i * (w j * H j i) = 0 := by
    rw [sum_comm]
    simp_rw [mul_left_comm (w _) (w _), ← mul_sum, rows, mul_zero, sum_const_zero]
  have hz : ∑ i ∈ s, w i ^ 2 * (a ^ 2 * b ^ 2) = 0 := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, w i * (w j * (H i j + H j i)) := by
        simp +contextual [diag, mul_ite, sq, mul_assoc]
      _ = 0 := by
        simp only [mul_add, sum_add_distrib, transpose, add_zero]
        simp_rw [← mul_sum, rows, mul_zero, sum_const_zero]
  exact fun i hi ↦ by
    simpa [ha.ne', hb.ne'] using (sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).1 hz i hi

section Colors

variable {f : ι → ι → ℝ} {s : Finset ι} {c : ℝ} {x y z v : ι}

private abbrev Chain (f : ι → ι → ℝ) (s : Finset ι) (c : ℝ) :=
  Relation.ReflTransGen fun x y ↦ x ∈ s ∧ y ∈ s ∧ f x y = c

private abbrev Spans (f : ι → ι → ℝ) (s : Finset ι) (c : ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, Chain f s c x y

variable (hs : ∀ i j, f i j = f j i)
variable (ht : ∀ i j k, f i j = f j k ∨ f j k = f k i ∨ f k i = f i j)

include hs in
private theorem chain_rev (h : Chain f s c x y) : Chain f s c y x := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.head ⟨e.2.1, e.1, (hs ..).trans e.2.2⟩

include hs ht in
private theorem chain_color (hz : z ∈ s) (h : Chain f s c x y) (sep : ¬ Chain f s c x z) :
    f x z = f y z := by
  induction h with
  | refl => rfl
  | @tail i j hi e ih =>
    have : f i z ≠ c := fun he ↦ sep (hi.tail ⟨e.1, hz, he⟩)
    have : f j z ≠ c := fun he ↦ sep ((hi.tail e).tail ⟨e.2.1, hz, he⟩)
    grind only [ht i j z, hs z i, e.2.2]

variable [DecidableEq ι]

private theorem touches (hv : v ∉ s) (hx : x ∈ s) (h : Spans f (insert v s) c) :
    ∃ u ∈ s, f v u = c ∧ Chain f s c u x := by
  have path := h v (by simp) x (by simp [hx])
  induction path with
  | refl => contradiction
  | @tail i j _ e ih =>
    rcases mem_insert.mp e.1 with rfl | hi
    · exact ⟨j, hx, e.2.2, .refl⟩
    · obtain ⟨u, hu, he, p⟩ := ih hi
      exact ⟨u, hu, he, p.tail ⟨hi, hx, e.2.2⟩⟩

include hs ht in
private theorem keep_color (hv : v ∉ s) (hc : Spans f (insert v s) c) (hx : x ∈ s) (hy : y ∈ s)
    (cols : f v x ≠ c ∧ f v y ≠ c ∧ f v x ≠ f v y) : Spans f s c := by
  have rev {i j} (p : Chain f s c i j) := chain_rev hs p
  have cross {i j} (hi : i ∈ s) (hj : j ∈ s) (sep : ¬ Chain f s c j i) :
      f v i = c ∨ f v i = f j i := by
    obtain ⟨u, hu, he, p⟩ := touches hv hj hc
    have far : ¬ Chain f s c u i := fun q ↦ sep ((rev p).trans q)
    have := chain_color hs ht hi p far
    have : f u i ≠ c := fun e ↦ far (.single ⟨hu, hi, e⟩)
    grind only [ht v u i, hs i v]
  have xy : Chain f s c x y := by
    by_contra h
    grind only [cross hy hx h, cross hx hy (mt rev h), hs x y]
  have all (i) (hi : i ∈ s) : Chain f s c x i := by
    by_contra h
    have := cross hy hi (fun p ↦ h (xy.trans (rev p)))
    grind only [cross hx hi (mt rev h), chain_color hs ht hi xy h, hs i x, hs i y]
  exact fun i hi j hj ↦ (rev (all i hi)).trans (all j hj)

include hs ht in
private theorem no_three {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (sz : 1 < #s) :
    ¬ (Spans f s a ∧ Spans f s b ∧ Spans f s c) := by
  induction s using Finset.induction_on with
  | empty => simp at sz
  | @insert v s hv ih =>
    rintro ⟨ha, hb, hc⟩
    obtain ⟨w, hw⟩ := card_pos.mp (by simpa [hv] using sz)
    obtain ⟨x, hx, ex, _⟩ := touches hv hw ha
    obtain ⟨y, hy, ey, _⟩ := touches hv hw hb
    obtain ⟨z, hz, ez, _⟩ := touches hv hw hc
    apply ih (one_lt_card.mpr ⟨x, hx, y, hy, by grind only⟩)
    exact ⟨keep_color hs ht hv ha hy hz (by grind only), keep_color hs ht hv hb hx hz (by grind only),
      keep_color hs ht hv hc hx hy (by grind only)⟩

variable (f) in
include hs ht in
private theorem gallai (pos : ∀ i j, i ≠ j → 0 < f i j) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = a ∨ f i j = b) ∨
    ∃ B : Finset ι, (∃ i ∈ B, ∃ j ∈ B, i ≠ j) ∧ B ⊂ s ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ s, k ∉ B → f i k = f j k := by
  classical
  by_contra! h
  have conn (x) (hx : x ∈ s) (y) (hy : y ∈ s) (ne : x ≠ y) : Spans f s (f x y) := by
    let B := s.filter (Chain f s (f x y) x)
    have mem {i} (hi : i ∈ s) : i ∈ B ↔ Chain f s (f x y) x i := by simp [B, hi]
    by_cases full : B = s
    · have all i (hi : i ∈ s) := (mem hi).1 (full.symm ▸ hi)
      exact fun i hi j hj ↦ (chain_rev hs (all i hi)).trans (all j hj)
    obtain ⟨i, hi, j, hj, k, hk, hkB, H⟩ := h.2 B ⟨x, (mem hx).2 .refl, y, (mem hy).2 (.single ⟨hx, hy, rfl⟩), ne⟩
      (ssubset_of_subset_of_ne (filter_subset ..) full)
    have col u (hu : u ∈ B) := chain_color hs ht hk (mem_filter.mp hu).2 (mt (mem hk).2 hkB)
    exact (H ((col i hi).symm.trans (col j hj))).elim
  obtain ⟨x, hx, y, hy, hxy, _, _⟩ := h.1 1 1 one_pos one_pos
  have ha := pos x y hxy
  obtain ⟨z, hz, w, hw, hzw, h₁, _⟩ := h.1 _ _ ha ha
  obtain ⟨u, hu, t, ht', hut, h₂, h₃⟩ := h.1 _ _ ha (pos z w hzw)
  exact no_three hs ht h₁.symm h₃.symm h₂.symm (one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩)
    ⟨conn x hx y hy hxy, conn z hz w hw hzw, conn u hu t ht' hut⟩

end Colors

private theorem independent (s : Finset ι) (p : ι → E) (hp : Function.Injective p)
    (ht : ∀ i j k, IsIsosceles (p i) (p j) (p k)) (w : ι → ℝ) (hw : Moment s p w) :
    ∀ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases gallai (s := s) (fun i j ↦ dist (p i) (p j)) (fun _ _ ↦ dist_comm ..) ht
      (fun _ _ h ↦ dist_pos.mpr (hp.ne h)) with ⟨a, b, ha, hb, hd⟩ | ⟨B, hsize, hsub, cross⟩
  · exact two_dist hw ha hb hd
  obtain ⟨i, hi, j, hj, hij⟩ := hsize
  obtain ⟨o, ho, hout⟩ := exists_of_ssubset hsub
  let S := affineSpan ℝ (p '' B)
  have mem {k} (hk : k ∈ B) : p k ∈ S := mem_affineSpan _ ⟨k, hk, rfl⟩
  let : Nonempty S := ⟨⟨p i, mem hi⟩⟩
  let q := S.subtype.comp (orthogonalProjection S).toAffineMap
  let c := q (p o)
  have fixed k (hk : k ∈ B) : q (p k) = p k := orthogonalProjection_eq_self_iff.mpr (mem hk)
  have collapse k (hk : k ∈ s \ B) : q (p k) = c := by
    rw [mem_sdiff] at hk
    apply congrArg Subtype.val
    apply orthogonalProjection_eq_orthogonalProjection_iff_vsub_mem.mpr
    rw [show S.direction = _ from direction_affineSpan .., vectorSpan_def, Submodule.mem_orthogonal']
    suffices h : Submodule.span ℝ (p '' B -ᵥ p '' B) ≤
        (innerSL ℝ (p k - p o)).ker from fun _ hx ↦ h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact inner_vsub_vsub_of_dist_eq_of_dist_eq (cross b hb a ha o ho hout)
      (cross b hb a ha k hk.1 hk.2)
  have radius k (hk : k ∈ B) : dist (p k) c = dist (p i) c :=
    (dist_eq_iff_dist_orthogonalProjection_eq (p o) (mem hk) (mem hi)).mp (cross k hk i hi o ho hout)
  have nonzero : dist (p i) c ≠ 0 := fun h ↦
    hij (hp ((dist_eq_zero.1 h).trans (dist_eq_zero.1 ((radius j hj).trans h)).symm))
  have massB : ∑ k ∈ B, w k = 0 := by
    simpa +contextual [← sum_sdiff hsub.subset, collapse, fixed, ← dist_eq_norm, radius, ← sum_mul,
      nonzero] using trace_zero hw (q - .const ℝ E c)
  have massOut : ∑ k ∈ s \ B, w k = 0 := by
    simpa [← sum_sdiff hsub.subset, massB] using hw (.const ℝ E 1) (.const ℝ E 1)
  have block := ih B hsub (show Moment B p w from fun f g ↦ by
    simpa +contextual [← sum_sdiff hsub.subset, collapse, fixed, ← sum_mul, massOut] using
      hw (f.comp q) (g.comp q))
  have rest := ih _ (sdiff_ssubset hsub.subset ⟨i, hi⟩) (show Moment (s \ B) p w from fun f g ↦ by
 simpa +contextual [← sum_sdiff hsub.subset, block] using hw f g)
  exact fun k hk ↦ if h : k ∈ B then block k h else rest k (mem_sdiff.2 ⟨hk, h⟩)

private lemma bound [Fintype ι] (p : ι → E) (hp : Function.Injective p)
    (ht : ∀ i j k, IsIsosceles (p i) (p j) (p k)) :
    Fintype.card ι ≤ (finrank ℝ E + 2).choose 2 := by
  classical
  let A := E →ᵃ[ℝ] ℝ
  let e := finBasis ℝ A
  have : LinearIndependent ℝ fun i (t : Sym2 (Fin (finrank ℝ A))) ↦
      Sym2.lift ⟨fun k l ↦ e k (p i) * e l (p i), fun _ _ ↦ mul_comm ..⟩ t := by
    refine Fintype.linearIndependent_iff.2 fun w hw ↦ ?_
    suffices h : Moment univ p w from fun i ↦ independent univ p hp ht w h i (mem_univ _)
    let ev (x : E) : A →ₗ[ℝ] ℝ := ⟨⟨fun f ↦ f x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let Q := ∑ i, w i • LinearMap.BilinForm.linMulLin (ev (p i)) (ev (p i))
    have zero : Q = 0 := by
      apply LinearMap.BilinForm.ext_basis e
      intro k l
      simpa [Q, ev, mul_comm] using congrFun hw s(k,l)
    intro f g
    simpa [Q, ev] using LinearMap.congr_fun (LinearMap.congr_fun zero f) g
  simpa [A, Sym2.card, AffineMap.finrank_eq] using this.fintype_card_le_finrank

end Blokhuis

theorem OMA.solution : type_of% @Erdos503.erdos_503.variants.upper_bound := by
  rintro n _ ⟨A, hA, rfl⟩
  by_cases h : A.Finite
  · let := h.fintype
    simpa using Blokhuis.bound (Subtype.val : A → _) Subtype.val_injective fun i j k ↦ by
      have := hA.2 i.2 j.2 k.2
      unfold IsIsosceles at *
      grind only [dist_comm]
  · simp [Set.Infinite.ncard h]
