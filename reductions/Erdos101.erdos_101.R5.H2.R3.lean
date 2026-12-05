import OMAReductions.R_Erdos101_erdos_101_R5

/-!
# Affine-frame normalization and complete-quadrangle injective four-web reduction for `Erdos101.erdos_101.R5.H2`

Starting from a focal-triangle three-web configuration `(V, W, q1, q2, q3)` of `Erdos101.erdos_101.R5.H2`,
we unconditionally prove inside `main`:

1. **Affine frame normalization**: Any non-collinear focal triangle `(q1, q2, q3)` in `ℝ²` has
   nonzero orientation determinant and admits an explicit affine equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²`
   sending `(q1, q2, q3) ↦ (!₂[0, 0], !₂[1, 0], !₂[0, 1])`.
2. **Full affine invariance**: `e` preserves five-point non-collinearity `NonCollinearFor 5`,
   four-point lines `linesWithPointsFor 4`, line incidences, and four-point-line degrees, and maps
   the three triangle side-line avoidance conditions onto the explicit coordinate inequalities
   `p 0 ≠ 0`, `p 1 ≠ 0`, and `p 0 + p 1 ≠ 1`.
3. **Complete-quadrangle four-web geometry and focus excision**: Given any fourth general-position
   focus `q4 ∈ V'` (`q4 0 ≠ 0`, `q4 1 ≠ 0`, `q4 0 + q4 1 ≠ 1`) and a subset `W' ⊆ W` off all six
   side lines of `{!₂[0, 0], !₂[1, 0], !₂[0, 1], q4}` on which all four focal ray maps are
   injective, all four focal triples are non-collinear, all six pairs of focal pencils are
   pairwise disjoint, all four focal pencils have exact size `W'.card`, and excising the at most
   four focal rays through each `p ∈ W'` preserves a linear family of four-point lines completely
   disjoint from all four foci.

This splits `OMA.R_Erdos101_erdos_101_R5.H2` into:
- `H1`: Complete-quadrangle injective four-web extraction in the canonical affine frame
  (unconditionally provable by double-counting incident pairs `(p, q4) ∈ W × V` and taking a
  greedy independent set on the degree-at-most-8 focal-ray conflict graph).
- `H2`: Normalized complete-quadrangle bijective four-web sparsity with four pairwise-disjoint
  bijective focal pencils and linear focus-disjoint four-point-line degree on `W`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R3

open EuclideanGeometry
open scoped Classical Finset

/-- Complete-quadrangle injective four-web extraction in the canonical affine frame:
given a dense focal-triangle three-web around `(!₂[0, 0], !₂[1, 0], !₂[0, 1])` with linear
four-point-line degree on `W`, there exist a fourth general-position focus `q4 ∈ V` off all three
triangle side lines and a linear-sized subset `W' ⊆ W` off the three new side lines, joined to `q4`
by four-point lines of `V`, on which all four focal ray maps `p ↦ line[ℝ, q, p]` are injective. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      (!₂[0, 0] : ℝ²) ∈ V → (!₂[1, 0] : ℝ²) ∈ V → (!₂[0, 1] : ℝ²) ∈ V →
      η * (V.card : ℝ) ≤ W.card →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        line[ℝ, (!₂[0, 0] : ℝ²), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, (!₂[1, 0] : ℝ²), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, (!₂[0, 1] : ℝ²), p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      ∃ q4 : ℝ², q4 ∈ V ∧ q4 0 ≠ 0 ∧ q4 1 ≠ 0 ∧ q4 0 + q4 1 ≠ 1 ∧
        ∃ W' : Finset ℝ², W' ⊆ W ∧ δ * (V.card : ℝ) ≤ W'.card ∧
          (∀ p ∈ W', p ∉ line[ℝ, (!₂[0, 0] : ℝ²), q4] ∧
            p ∉ line[ℝ, (!₂[1, 0] : ℝ²), q4] ∧
            p ∉ line[ℝ, (!₂[0, 1] : ℝ²), q4] ∧
            line[ℝ, q4, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) ∧
          Set.InjOn (fun p : ℝ² => line[ℝ, (!₂[0, 0] : ℝ²), p]) (W' : Set ℝ²) ∧
          Set.InjOn (fun p : ℝ² => line[ℝ, (!₂[1, 0] : ℝ²), p]) (W' : Set ℝ²) ∧
          Set.InjOn (fun p : ℝ² => line[ℝ, (!₂[0, 1] : ℝ²), p]) (W' : Set ℝ²) ∧
          Set.InjOn (fun p : ℝ² => line[ℝ, q4, p]) (W' : Set ℝ²)

/-- Normalized complete-quadrangle bijective four-web sparsity: no sufficiently large point set
without five collinear points supports a linear-sized subset `W ⊆ V` off all six side lines of a
normalized complete quadrangle `{!₂[0, 0], !₂[1, 0], !₂[0, 1], q4}` whose four focal pencils of
four-point rays are pairwise disjoint and bijective (each of size `W.card`) while every `p ∈ W`
lies on linearly many four-point lines disjoint from all four foci. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      ∀ q : Fin 4 → ℝ²,
        q 0 = !₂[0, 0] → q 1 = !₂[1, 0] → q 2 = !₂[0, 1] →
        (q 3) 0 ≠ 0 → (q 3) 1 ≠ 0 → (q 3) 0 + (q 3) 1 ≠ 1 →
        (∀ i : Fin 4, q i ∈ V) →
        (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
          ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²)) →
        (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
          (∀ i j : Fin 4, i ≠ j → p ∉ line[ℝ, q i, q j]) ∧
          (∀ i : Fin 4, line[ℝ, q i, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))) →
        (∀ i j : Fin 4, i ≠ j →
          Disjoint (W.image (fun p => line[ℝ, q i, p]))
            (W.image (fun p => line[ℝ, q j, p]))) →
        (∀ i : Fin 4, (W.image (fun p => line[ℝ, q i, p])).card = W.card) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (V.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            ∀ i : Fin 4, q i ∉ L) →
        (W.card : ℝ) < δ * (V.card : ℝ)

/-- Three non-collinear points in `ℝ²` have nonzero orientation determinant. -/
lemma det_ne_zero_of_not_collinear {q1 q2 q3 : ℝ²}
    (hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0) ≠ 0 := by
  intro hd
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hu0 : q2 0 - q1 0 ≠ 0
  · refine ⟨q1, q2 - q1, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨0, ?_⟩
      ext i; simp
    · refine ⟨1, ?_⟩
      ext i; simp
    · refine ⟨(p 0 - q1 0) / (q2 0 - q1 0), ?_⟩
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          Fin.zero_eta, Fin.isValue]
        field_simp [hu0]
        ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          Fin.mk_one, Fin.isValue]
        have hmul : (p 0 - q1 0) * (q2 1 - q1 1) = (q2 0 - q1 0) * (p 1 - q1 1) := by linarith
        field_simp [hu0]
        linarith
  · push Not at hu0
    by_cases hu1 : q2 1 - q1 1 ≠ 0
    · have hw0 : q3 0 - q1 0 = 0 := by
        have hzero : (q2 1 - q1 1) * (q3 0 - q1 0) = 0 := by rw [hu0] at hd; linarith
        exact (mul_eq_zero.mp hzero).resolve_left hu1
      refine ⟨q1, q2 - q1, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · refine ⟨0, ?_⟩; ext i; simp
      · refine ⟨1, ?_⟩; ext i; simp
      · refine ⟨(p 1 - q1 1) / (q2 1 - q1 1), ?_⟩
        ext i
        fin_cases i
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
            Fin.zero_eta, Fin.isValue]
          rw [hu0]; linarith
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
            Fin.mk_one, Fin.isValue]
          field_simp [hu1]
          ring
    · push Not at hu1
      refine ⟨q1, q3 - q1, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · refine ⟨0, ?_⟩; ext i; simp
      · refine ⟨0, ?_⟩
        ext i
        fin_cases i
        · simp only [zero_smul, zero_vadd, Fin.zero_eta, Fin.isValue]; linarith
        · simp only [zero_smul, zero_vadd, Fin.mk_one, Fin.isValue]; linarith
      · refine ⟨1, ?_⟩; ext i; simp

/-- Nonzero orientation determinant implies three points in `ℝ²` are non-collinear. -/
lemma not_collinear_of_det_ne_zero {a b c : ℝ²}
    (hd : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨r1, hr1⟩ := hv a (by simp)
  obtain ⟨r2, hr2⟩ := hv b (by simp)
  obtain ⟨r3, hr3⟩ := hv c (by simp)
  have ha0 : a 0 = r1 * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (fun x : ℝ² => x 0) hr1
  have ha1 : a 1 = r1 * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (fun x : ℝ² => x 1) hr1
  have hb0 : b 0 = r2 * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (fun x : ℝ² => x 0) hr2
  have hb1 : b 1 = r2 * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (fun x : ℝ² => x 1) hr2
  have hc0 : c 0 = r3 * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (fun x : ℝ² => x 0) hr3
  have hc1 : c 1 = r3 * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (fun x : ℝ² => x 1) hr3
  apply hd
  rw [ha0, ha1, hb0, hb1, hc0, hc1]
  ring

/-- Any non-collinear triangle `(q1, q2, q3)` in `ℝ²` can be mapped by an affine equivalence
onto the canonical frame `(!₂[0, 0], !₂[1, 0], !₂[0, 1])`. -/
lemma affine_frame_of_noncollinear {q1 q2 q3 : ℝ²}
    (hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    ∃ e : ℝ² ≃ᵃ[ℝ] ℝ²,
      e q1 = !₂[0, 0] ∧ e q2 = !₂[1, 0] ∧ e q3 = !₂[0, 1] := by
  let u : ℝ² := q2 - q1
  let w : ℝ² := q3 - q1
  let d : ℝ := u 0 * w 1 - u 1 * w 0
  have hd : d ≠ 0 := det_ne_zero_of_not_collinear hnc
  let L : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := fun x => !₂[(w 1 * x 0 - w 0 * x 1) / d, (u 0 * x 1 - u 1 * x 0) / d]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp <;> ring
      invFun := fun y => !₂[u 0 * y 0 + w 0 * y 1, u 1 * y 0 + w 1 * y 1]
      left_inv := fun x => by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hd]
          dsimp only [d]; ring
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hd]
          dsimp only [d]; ring
      right_inv := fun y => by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hd]
          dsimp only [d]; ring
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hd]
          dsimp only [d]; ring }
  let e : ℝ² ≃ᵃ[ℝ] ℝ² := (AffineEquiv.constVAdd ℝ ℝ² (-q1)).trans L.toAffineEquiv
  refine ⟨e, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [e, L, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add]
  · ext i
    fin_cases i
    · simp only [e, L, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, WithLp.ofLp_toLp]
      field_simp [hd]
      dsimp only [d, u, w]; simp; ring
    · simp only [e, L, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      field_simp [hd]
      dsimp only [d, u, w]; simp; ring
  · ext i
    fin_cases i
    · simp only [e, L, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, WithLp.ofLp_toLp]
      field_simp [hd]
      dsimp only [d, u, w]; simp; ring
    · simp only [e, L, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      field_simp [hd]
      dsimp only [d, u, w]; simp; ring

/-- Affine equivalences preserve collinearity of subsets of `ℝ²`. -/
lemma collinear_image_of_collinear (e : ℝ² ≃ᵃ[ℝ] ℝ²) {s : Set ℝ²} (hs : Collinear ℝ s) :
    Collinear ℝ (e '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  obtain ⟨p₀, v, hv⟩ := hs
  refine ⟨e p₀, e.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  refine ⟨r, ?_⟩
  rw [e.map_vadd, map_smul]

/-- Affine equivalences preserve `NonCollinearFor n`. -/
lemma nonCollinearFor_image (e : ℝ² ≃ᵃ[ℝ] ℝ²) {n : ℕ} {S : Set ℝ²}
    (hS : NonCollinearFor n S) : NonCollinearFor n (e '' S) := by
  intro A hA hFin hCard hCol
  let B : Set ℝ² := e.symm '' A
  have hBS : B ⊆ S := by
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨y, hyS, rfl⟩ := hA hxA
    simpa using hyS
  have hBFin : B.Finite := hFin.image _
  have hBCard : B.ncard = n := by
    rw [Set.ncard_image_of_injective _ e.symm.injective, hCard]
  have hBCol : Collinear ℝ B := collinear_image_of_collinear e.symm hCol
  exact hS B hBS hBFin hBCard hBCol

/-- Mapping an affine line by an affine equivalence yields the line through the image endpoints. -/
lemma map_line (e : ℝ² ≃ᵃ[ℝ] ℝ²) (a b : ℝ²) :
    (line[ℝ, a, b]).map e.toAffineMap = line[ℝ, e a, e b] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

/-- Point membership is preserved by pushing an affine subspace forward along an affine equivalence. -/
lemma mem_map_iff (e : ℝ² ≃ᵃ[ℝ] ℝ²) (L : AffineSubspace ℝ ℝ²) (p : ℝ²) :
    e p ∈ L.map e.toAffineMap ↔ p ∈ L := by
  constructor
  · intro h
    obtain ⟨q, hq, hqp⟩ := AffineSubspace.mem_map.mp h
    have heq : q = p := e.injective hqp
    exact heq ▸ hq
  · intro hp
    exact AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩

/-- Pushing affine subspaces forward along an affine equivalence is injective. -/
lemma map_subspace_injective (e : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toAffineMap) := by
  intro L1 L2 hEq
  dsimp only at hEq
  ext p
  rw [← mem_map_iff e L1 p, hEq, mem_map_iff e L2 p]

/-- Affine equivalences preserve `linesWithPointsFor k`. -/
lemma line_map_mem_linesWithPointsFor (e : ℝ² ≃ᵃ[ℝ] ℝ²) {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S) :
    L.map e.toAffineMap ∈ linesWithPointsFor k (e '' S) := by
  obtain ⟨⟨p, hp, q, hq, hne, rfl⟩, hcard⟩ := hL
  refine ⟨⟨e p, ⟨p, hp, rfl⟩, e q, ⟨q, hq, rfl⟩, e.injective.ne hne, (map_line e p q).symm⟩, ?_⟩
  have hinter : ((line[ℝ, p, q].map e.toAffineMap : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (e '' S) =
      e '' (((line[ℝ, p, q] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S) := by
    ext x
    constructor
    · rintro ⟨hxL, y, hyS, rfl⟩
      exact ⟨y, ⟨(mem_map_iff e _ y).mp hxL, hyS⟩, rfl⟩
    · rintro ⟨y, ⟨hyL, hyS⟩, rfl⟩
      exact ⟨(mem_map_iff e _ y).mpr hyL, y, hyS, rfl⟩
  rw [hinter, Set.ncard_image_of_injective _ e.injective, hcard]

/-- Coordinate characterization of the `x`-axis `line[ℝ, !₂[0, 0], !₂[1, 0]]`. -/
lemma mem_line_origin_e1 (p : ℝ²) :
    p ∈ line[ℝ, (!₂[0, 0] : ℝ²), (!₂[1, 0] : ℝ²)] ↔ p 1 = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply]
  · intro hp1
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]
    · simp [AffineMap.lineMap_apply, hp1]

/-- Coordinate characterization of the `y`-axis `line[ℝ, !₂[0, 0], !₂[0, 1]]`. -/
lemma mem_line_origin_e2 (p : ℝ²) :
    p ∈ line[ℝ, (!₂[0, 0] : ℝ²), (!₂[0, 1] : ℝ²)] ↔ p 0 = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply]
  · intro hp0
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply, hp0]
    · simp [AffineMap.lineMap_apply]

/-- Coordinate characterization of the hypotenuse `line[ℝ, !₂[1, 0], !₂[0, 1]]`. -/
lemma mem_line_e1_e2 (p : ℝ²) :
    p ∈ line[ℝ, (!₂[1, 0] : ℝ²), (!₂[0, 1] : ℝ²)] ↔ p 0 + p 1 = 1 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply]
  · intro hsum
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      linarith
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith

/-- Any fourth point `q4` off the three sides of the standard triangle forms a complete
quadrangle with `(!₂[0, 0], !₂[1, 0], !₂[0, 1])`: no three of the four foci are collinear. -/
lemma quadrangle_noncollinear {q4 : ℝ²}
    (hq0 : q4 0 ≠ 0) (hq1 : q4 1 ≠ 0) (hq01 : q4 0 + q4 1 ≠ 1) :
    let q : Fin 4 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[0, 1], q4]
    ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²) := by
  intro q i j k hij hjk hik
  apply not_collinear_of_det_ne_zero
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [q] <;>
    intro h <;>
    first
    | exact hq0 (by linarith)
    | exact hq1 (by linarith)
    | exact hq01 (by linarith)

/-- Distinct indices in a general-position complete quadrangle give distinct points. -/
lemma quadrangle_pairwise_ne {q : Fin 4 → ℝ²}
    (hnc : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²))
    {i j : Fin 4} (hij : i ≠ j) : q i ≠ q j := by
  have hex : ∀ a b : Fin 4, a ≠ b → ∃ k : Fin 4, k ≠ a ∧ k ≠ b := by decide
  obtain ⟨k, hki, hkj⟩ := hex i j hij
  exact (OMA.R_Erdos101_erdos_101_R5.focal_vertices_pairwise_ne
    (hnc i j k hij hkj.symm hki.symm)).1

/-- Excising the at most four focal rays through a point `p ∈ W` off all four foci removes at
most four lines from any family `A` of four-point lines through `p`. -/
lemma excise_four_foci {V : Finset ℝ²} {q : Fin 4 → ℝ²} {p : ℝ²}
    (hpq : ∀ i : Fin 4, q i ≠ p)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    A.card ≤ (A.filter (fun L => ∀ i : Fin 4, q i ∉ L)).card + 4 := by
  let A' := A.filter (fun L => ∀ i : Fin 4, q i ∉ L)
  let B := A.filter (fun L => ¬ ∀ i : Fin 4, q i ∉ L)
  have hBsub : B ⊆ (Finset.univ : Finset (Fin 4)).image (fun i => line[ℝ, q i, p]) := by
    intro L hL
    obtain ⟨hLA, hnot⟩ := Finset.mem_filter.mp hL
    push Not at hnot
    obtain ⟨i, hiL⟩ := hnot
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    exact OMA.R_Erdos101_erdos_101_R5.line_through (hA L hLA).2 hiL (hA L hLA).1 (hpq i)
  have hBcard : B.card ≤ 4 := by
    calc
      B.card ≤ ((Finset.univ : Finset (Fin 4)).image (fun i => line[ℝ, q i, p])).card :=
        Finset.card_le_card hBsub
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  have hdisj : Disjoint A' B := by
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    exact (Finset.mem_filter.mp hL2).2 (Finset.mem_filter.mp hL1).2
  have hunion : A' ∪ B = A := by
    ext L
    simp only [A', B, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsplit : A.card = A'.card + B.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  dsimp only [A'] at hsplit
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5.H2 := by
  intro h1 h2 η hη
  obtain ⟨δ, hδ, N1, hextract⟩ := h1 η hη
  let δ' : ℝ := min δ (η / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos hη)
  obtain ⟨N2, hsparse⟩ := h2 δ' hδ'
  obtain ⟨N3, hN3⟩ := exists_nat_gt (8 / η)
  refine ⟨max (max N1 N2) N3, ?_⟩
  intro V W hVN hWV hVnc q1 q2 q3 hq1V hq2V hq3V hnc hWweb _ _ _ _ _ _ hWdeg
  by_contra! hWge
  obtain ⟨e, he1, he2, he3⟩ := affine_frame_of_noncollinear hnc
  let V' : Finset ℝ² := V.image e
  let W' : Finset ℝ² := W.image e
  have hV'card : V'.card = V.card := Finset.card_image_of_injective V e.injective
  have hW'card : W'.card = W.card := Finset.card_image_of_injective W e.injective
  have hW'V' : W' ⊆ V' := Finset.image_subset_image hWV
  have hV'coe : (V' : Set ℝ²) = e '' (V : Set ℝ²) := Finset.coe_image
  have hV'nc : NonCollinearFor 5 (V' : Set ℝ²) := hV'coe ▸ nonCollinearFor_image e hVnc
  have h00V' : (!₂[0, 0] : ℝ²) ∈ V' := Finset.mem_image.mpr ⟨q1, hq1V, he1⟩
  have h10V' : (!₂[1, 0] : ℝ²) ∈ V' := Finset.mem_image.mpr ⟨q2, hq2V, he2⟩
  have h01V' : (!₂[0, 1] : ℝ²) ∈ V' := Finset.mem_image.mpr ⟨q3, hq3V, he3⟩
  have hW'ge : η * (V'.card : ℝ) ≤ W'.card := by rw [hV'card, hW'card]; exact hWge
  have hW'web : ∀ p ∈ W', p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
      line[ℝ, (!₂[0, 0] : ℝ²), p] ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧
      line[ℝ, (!₂[1, 0] : ℝ²), p] ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧
      line[ℝ, (!₂[0, 1] : ℝ²), p] ∈ linesWithPointsFor 4 (V' : Set ℝ²) := by
    intro p' hp'
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨h12, h23, h31, hL1, hL2, hL3⟩ := hWweb p hpW
    have hnot12 : e p ∉ line[ℝ, (!₂[0, 0] : ℝ²), (!₂[1, 0] : ℝ²)] := by
      rw [← he1, ← he2, ← map_line e q1 q2, mem_map_iff e]
      exact h12
    have hnot23 : e p ∉ line[ℝ, (!₂[1, 0] : ℝ²), (!₂[0, 1] : ℝ²)] := by
      rw [← he2, ← he3, ← map_line e q2 q3, mem_map_iff e]
      exact h23
    have hnot31 : e p ∉ line[ℝ, (!₂[0, 0] : ℝ²), (!₂[0, 1] : ℝ²)] := by
      rw [← he1, ← he3, Set.pair_comm, ← map_line e q3 q1, mem_map_iff e]
      exact h31
    have hF1 : line[ℝ, (!₂[0, 0] : ℝ²), e p] ∈ linesWithPointsFor 4 (V' : Set ℝ²) := by
      rw [← he1, ← map_line e q1 p, hV'coe]
      exact line_map_mem_linesWithPointsFor e hL1
    have hF2 : line[ℝ, (!₂[1, 0] : ℝ²), e p] ∈ linesWithPointsFor 4 (V' : Set ℝ²) := by
      rw [← he2, ← map_line e q2 p, hV'coe]
      exact line_map_mem_linesWithPointsFor e hL2
    have hF3 : line[ℝ, (!₂[0, 1] : ℝ²), e p] ∈ linesWithPointsFor 4 (V' : Set ℝ²) := by
      rw [← he3, ← map_line e q3 p, hV'coe]
      exact line_map_mem_linesWithPointsFor e hL3
    exact ⟨(mem_line_origin_e2 (e p)).not.mp hnot31,
      (mem_line_origin_e1 (e p)).not.mp hnot12,
      (mem_line_e1_e2 (e p)).not.mp hnot23, hF1, hF2, hF3⟩
  have hW'deg : ∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V'.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V' : Set ℝ²) := by
    intro p' hp'
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨A, hAcard, hA⟩ := hWdeg p hpW
    refine ⟨A.image (fun L => L.map e.toAffineMap), ?_, ?_⟩
    · rw [Finset.card_image_of_injective A (map_subspace_injective e), hV'card]
      exact hAcard
    · intro L' hL'
      obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp hL'
      obtain ⟨hpL, hLfour⟩ := hA L hLA
      exact ⟨(mem_map_iff e L p).mpr hpL, hV'coe ▸ line_map_mem_linesWithPointsFor e hLfour⟩
  have hN1_le : N1 ≤ V'.card := hV'card.symm ▸ ((le_max_left N1 N2).trans (le_max_left _ N3)).trans hVN
  have hN2_le : N2 ≤ V'.card := hV'card.symm ▸ ((le_max_right N1 N2).trans (le_max_left _ N3)).trans hVN
  have hN3_le : N3 ≤ V'.card := hV'card.symm ▸ (le_max_right (max N1 N2) N3).trans hVN
  obtain ⟨q4, hq4V', hq4_0, hq4_1, hq4_01, W₂, hW₂W', hW₂card, hW₂q4, hinj0, hinj1, hinj2, hinj3⟩ :=
    hextract V' W' hN1_le hW'V' hV'nc h00V' h10V' h01V' hW'ge hW'web hW'deg
  let q : Fin 4 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[0, 1], q4]
  have hqV' : ∀ i : Fin 4, q i ∈ V' := by
    intro i; fin_cases i <;> assumption
  have hqnc : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²) :=
    quadrangle_noncollinear hq4_0 hq4_1 hq4_01
  have hW₂V' : W₂ ⊆ V' := hW₂W'.trans hW'V'
  have hW₂sides : ∀ p ∈ W₂, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
      (∀ i j : Fin 4, i ≠ j → p ∉ line[ℝ, q i, q j]) ∧
      (∀ i : Fin 4, line[ℝ, q i, p] ∈ linesWithPointsFor 4 (V' : Set ℝ²)) := by
    intro p hp
    obtain ⟨hp0, hp1, hp01, hF0, hF1, hF2⟩ := hW'web p (hW₂W' hp)
    obtain ⟨h04, h14, h24, hF3⟩ := hW₂q4 p hp
    refine ⟨hp0, hp1, hp01, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [q] at hij ⊢
      · contradiction
      · exact (mem_line_origin_e1 p).not.mpr hp1
      · exact (mem_line_origin_e2 p).not.mpr hp0
      · exact h04
      · rw [Set.pair_comm]; exact (mem_line_origin_e1 p).not.mpr hp1
      · contradiction
      · exact (mem_line_e1_e2 p).not.mpr hp01
      · exact h14
      · rw [Set.pair_comm]; exact (mem_line_origin_e2 p).not.mpr hp0
      · rw [Set.pair_comm]; exact (mem_line_e1_e2 p).not.mpr hp01
      · contradiction
      · exact h24
      · rw [Set.pair_comm]; exact h04
      · rw [Set.pair_comm]; exact h14
      · rw [Set.pair_comm]; exact h24
      · contradiction
    · intro i
      fin_cases i
      · exact hF0
      · exact hF1
      · exact hF2
      · exact hF3
  have hdisj : ∀ i j : Fin 4, i ≠ j →
      Disjoint (W₂.image (fun p => line[ℝ, q i, p]))
        (W₂.image (fun p => line[ℝ, q j, p])) := by
    intro i j hij
    exact OMA.R_Erdos101_erdos_101_R5.focal_pencils_disjoint
      (quadrangle_pairwise_ne hqnc hij) (fun p hp => (hW₂sides p hp).2.2.2.1 i j hij)
  have hbij : ∀ i : Fin 4, (W₂.image (fun p => line[ℝ, q i, p])).card = W₂.card := by
    intro i
    fin_cases i
    · exact Finset.card_image_of_injOn hinj0
    · exact Finset.card_image_of_injOn hinj1
    · exact Finset.card_image_of_injOn hinj2
    · exact Finset.card_image_of_injOn hinj3
  have hW₂deg : ∀ p ∈ W₂, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ' * (V'.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧ ∀ i : Fin 4, q i ∉ L := by
    intro p hp
    obtain ⟨A, hAcard, hA⟩ := hW'deg p (hW₂W' hp)
    have hpq : ∀ i : Fin 4, q i ≠ p := by
      intro i heq
      obtain ⟨j, hji⟩ : ∃ j : Fin 4, j ≠ i := by
        fin_cases i <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
      exact (hW₂sides p hp).2.2.2.1 i j hji.symm (heq ▸ left_mem_affineSpan_pair ℝ (q i) (q j))
    let A' := A.filter (fun L => ∀ i : Fin 4, q i ∉ L)
    have hexc : (A.card : ℝ) ≤ (A'.card : ℝ) + 4 := by
      exact_mod_cast excise_four_foci hpq hA
    have h4le : (4 : ℝ) ≤ (η / 2) * (V'.card : ℝ) := by
      have hN3real : (N3 : ℝ) ≤ (V'.card : ℝ) := by exact_mod_cast hN3_le
      have h8 : 8 < (N3 : ℝ) * η := (div_lt_iff₀ hη).mp hN3
      nlinarith
    have hδ'le : δ' ≤ η / 2 := min_le_right δ (η / 2)
    have hV0 : (0 : ℝ) ≤ (V'.card : ℝ) := Nat.cast_nonneg _
    refine ⟨A', ?_, ?_⟩
    · nlinarith
    · intro L hL
      obtain ⟨hLA, hnotq⟩ := Finset.mem_filter.mp hL
      exact ⟨(hA L hLA).1, (hA L hLA).2, hnotq⟩
  have hlt := hsparse V' W₂ hN2_le hW₂V' hV'nc q rfl rfl rfl hq4_0 hq4_1 hq4_01
    hqV' hqnc hW₂sides hdisj hbij hW₂deg
  have hδ'leδ : δ' ≤ δ := min_le_left δ (η / 2)
  have hV0 : (0 : ℝ) ≤ (V'.card : ℝ) := Nat.cast_nonneg _
  nlinarith

end OMA.R_Erdos101_erdos_101_R5_H2_R3
