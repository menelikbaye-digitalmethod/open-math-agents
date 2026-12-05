import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1

/-!
# Third-focus triangle extraction and canonical affine frame normalization for `R4.H2.R1.H2`

We reduce `OMA.R_Erdos101_erdos_101_R4_H2_R1.H2` (two-focus rainbow collinear
quadruple sparsity) to a canonical three-focus configuration normalized onto the
standard affine reference triangle `((0, 0), (1, 0), (0, 1)) ⊆ V0`.

Unconditionally, we prove:
1. `frame_affine_equiv`: any non-collinear triple `(u, v, z)` in `ℝ²` admits an
   explicit invertible affine equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²` mapping
   `u ↦ (0, 0)`, `v ↦ (1, 0)`, and `z ↦ (0, 1)`.
2. `affine_preserves_quadruple_system`: pushing forward `(V, V0, V1, V2, V3, Q)`
   along any invertible affine equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²` preserves
   `NonCollinearFor 5`, all pairwise disjointness properties, four-point lines,
   and all six coordinate-pair injectivity laws of the rainbow quadruple system.

The reduction splits `OMA.R_Erdos101_erdos_101_R4_H2_R1.H2` into:
- `H1`: Extracting a third focus `z ∈ V0 \ line[ℝ, u, v]` and a linear-sized
  triple-focus common `V2`-neighborhood `W2' ⊆ W2` lying strictly off the three
  side lines of the triangle `(u, v, z)` via double-counting `Q`-incidences over
  `W2 × (V0 \ line[ℝ, u, v])`.
- `H2`: Sparsity of canonical-frame three-focus rainbow collinear quadruple
  systems with `((0, 0), (1, 0), (0, 1)) ⊆ V0` and a linear-sized common
  `V2`-neighborhood strictly off the three coordinate triangle sides.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Third-focus non-collinear triangle extraction: from a two-focus common
`V2`-neighborhood `W2 ⊆ V2` (`|W2| ≥ c * |V|`) of linear `Q`-degree points,
extract a third focus `z ∈ V0` not on `line[ℝ, u, v]` and a linear-sized
sub-neighborhood `W2' ⊆ W2` off all three triangle side lines joined to all
three foci `(u, v, z)` by quadruples of `Q`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3) →
        (∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.1 = r.2.2.1 → q = r) →
        ∀ u ∈ V0, ∀ v ∈ V0, u ≠ v → ∀ W2 : Finset ℝ², W2 ⊆ V2 →
          c * (V.card : ℝ) ≤ (W2.card : ℝ) →
          (∀ w ∈ W2,
            (∃ q ∈ Q, q.1 = u ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = v ∧ q.2.2.1 = w) ∧
            c * (V.card : ℝ) ≤ (Q.filter (fun q => q.2.2.1 = w)).card) →
          ∃ z ∈ V0, z ∉ line[ℝ, u, v] ∧ ∃ W2' : Finset ℝ², W2' ⊆ W2 ∧
            c' * (V.card : ℝ) ≤ (W2'.card : ℝ) ∧
            ∀ w ∈ W2', w ∉ line[ℝ, u, v] ∧ w ∉ line[ℝ, u, z] ∧ w ∉ line[ℝ, v, z] ∧
              (∃ q ∈ Q, q.1 = u ∧ q.2.2.1 = w) ∧
              (∃ q ∈ Q, q.1 = v ∧ q.2.2.1 = w) ∧
              (∃ q ∈ Q, q.1 = z ∧ q.2.2.1 = w)

/-- Canonical-frame three-focus rainbow quadruple sparsity: no sufficiently large
five-free planar set with `((0, 0), (1, 0), (0, 1)) ⊆ V0` admits a rainbow
collinear quadruple system with all six pair projections injective and a
linear-sized common `V2`-neighborhood strictly off the three coordinate triangle
sides `{x = 0}`, `{y = 0}`, `{x + y = 1}`. -/
def H2 : Prop :=
  ∀ c' : ℝ, 0 < c' → ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (0 : ℝ²) ∈ V0 →
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∈ V0 →
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∈ V0 →
      ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
          line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1]) →
        (∀ q ∈ Q, ∀ r ∈ Q, (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
          q = r) →
        ∀ W2' : Finset ℝ², W2' ⊆ V2 →
          (∀ w ∈ W2', w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 0 + w 1 ≠ 1 ∧
            (∃ q ∈ Q, q.1 = (0 : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w)) →
          (W2'.card : ℝ) < c' * (V.card : ℝ)

/-- Any three non-collinear points `u, v, z ∈ ℝ²` (`u ≠ v`, `z ∉ line[ℝ, u, v]`)
admit an explicit invertible affine equivalence mapping `(u, v, z)` onto
`((0, 0), (1, 0), (0, 1))`. -/
theorem frame_affine_equiv {u v z : ℝ²} (huv : u ≠ v) (hz : z ∉ line[ℝ, u, v]) :
    ∃ e : ℝ² ≃ᵃ[ℝ] ℝ²,
      e u = (0 : ℝ²) ∧
      e v = (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∧
      e z = (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) := by
  let a := v 0 - u 0
  let b := z 0 - u 0
  let c := v 1 - u 1
  let d := z 1 - u 1
  let det := a * d - b * c
  have hdet : det ≠ 0 := by
    intro h0
    apply hz
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    have hdiff : a ≠ 0 ∨ c ≠ 0 := by
      by_contra h
      push Not at h
      apply huv
      ext i; fin_cases i
      · change u 0 = v 0; dsimp [a] at h; linarith [h.1]
      · change u 1 = v 1; dsimp [c] at h; linarith [h.2]
    rcases hdiff with ha | hc
    · refine ⟨b / a, ?_⟩
      ext i; fin_cases i
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - b / a) * u 0 + (b / a) * v 0 = z 0
        field_simp [ha]; dsimp [a, b]; ring
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - b / a) * u 1 + (b / a) * v 1 = z 1
        field_simp [ha]; dsimp [det, a, b, c, d] at h0 ⊢; linarith
    · refine ⟨d / c, ?_⟩
      ext i; fin_cases i
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - d / c) * u 0 + (d / c) * v 0 = z 0
        field_simp [hc]; dsimp [det, a, b, c, d] at h0 ⊢; linarith
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - d / c) * u 1 + (d / c) * v 1 = z 1
        field_simp [hc]; dsimp [c, d]; ring
  let L : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := fun x =>
        ((d * x 0 - b * x 1) / det) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        ((-c * x 0 + a * x 1) / det) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
      invFun := fun y =>
        (a * y 0 + b * y 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (c * y 0 + d * y 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        ext i; fin_cases i <;> · simp; field_simp [hdet]; dsimp [det]; ring
      right_inv := fun y => by
        ext i; fin_cases i <;> · simp; field_simp [hdet]; dsimp [det]; ring }
  let e : ℝ² ≃ᵃ[ℝ] ℝ² := (AffineEquiv.vaddConst ℝ (-u)).trans L.toAffineEquiv
  refine ⟨e, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [e, L]
  · ext i; fin_cases i
    · simp [e, L]; field_simp [hdet]; dsimp [det, a, b, c, d]; ring
    · simp [e, L]; left; dsimp [a, c]; ring
  · ext i; fin_cases i
    · simp [e, L]; left; dsimp [b, d]; ring
    · simp [e, L]; field_simp [hdet]; dsimp [det, a, b, c, d]; ring

/-- Invertible affine equivalences preserve `NonCollinearFor k`. -/
lemma affineEquiv_preserves_nonCollinearFor (e : ℝ² ≃ᵃ[ℝ] ℝ²) {k : ℕ} {S : Set ℝ²}
    (hS : NonCollinearFor k S) : NonCollinearFor k (e '' S) := by
  intro A hA hAfin hAcard hAcol
  let B : Set ℝ² := e.symm '' A
  have hBsub : B ⊆ S := by
    rintro x ⟨y, hyA, rfl⟩
    obtain ⟨z, hzS, rfl⟩ := hA hyA
    simpa using hzS
  have hBcard : B.ncard = k := by
    rw [Set.ncard_image_of_injective _ e.symm.injective, hAcard]
  have hBcol : Collinear ℝ B := by
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hAcol ⊢
    obtain ⟨p0, v, hp0⟩ := hAcol
    refine ⟨e.symm p0, e.symm.linear v, ?_⟩
    rintro x ⟨y, hyA, rfl⟩
    obtain ⟨r, rfl⟩ := hp0 y hyA
    exact ⟨r, by rw [e.symm.map_vadd, map_smul]⟩
  exact hS B hBsub (hAfin.image e.symm) hBcard hBcol

/-- Invertible affine equivalences preserve `linesWithPointsFor k` along `line[ℝ, a, b]`. -/
lemma affineEquiv_preserves_four_line (e : ℝ² ≃ᵃ[ℝ] ℝ²) {S : Set ℝ²} {a b : ℝ²}
    (hL : line[ℝ, a, b] ∈ linesWithPointsFor 4 S) :
    line[ℝ, e a, e b] ∈ linesWithPointsFor 4 (e '' S) := by
  have hmap : (line[ℝ, a, b]).map e.toAffineMap = line[ℝ, e a, e b] := by
    rw [AffineSubspace.map_span]
    congr 1; ext x; simp [eq_comm]
  obtain ⟨⟨p, hp, q, hq, hpq, hEq⟩, hcard⟩ := hL
  refine ⟨⟨e p, ⟨p, hp, rfl⟩, e q, ⟨q, hq, rfl⟩, fun h => hpq (e.injective h), ?_⟩, ?_⟩
  · rw [← hmap, ← hEq, AffineSubspace.map_span]
    congr 1; ext x; simp [eq_comm]
  · have hinter : ((line[ℝ, e a, e b] : Set ℝ²) ∩ (e '' S)) =
        e '' ((line[ℝ, a, b] : Set ℝ²) ∩ S) := by
      rw [← hmap]
      ext y
      constructor
      · rintro ⟨⟨x, hxL, rfl⟩, ⟨z, hzS, hzeq⟩⟩
        exact ⟨x, ⟨hxL, e.injective hzeq.symm ▸ hzS⟩, rfl⟩
      · rintro ⟨x, ⟨hxL, hxS⟩, rfl⟩
        exact ⟨⟨x, hxL, rfl⟩, ⟨x, hxS, rfl⟩⟩
    rw [hinter, Set.ncard_image_of_injective _ e.injective]
    exact hcard

/-- Membership in the three sides of the standard triangle `((0, 0), (1, 0), (0, 1))`. -/
lemma standard_triangle_sides_off {w : ℝ²}
    (h01 : w ∉ line[ℝ, (0 : ℝ²), (EuclideanSpace.single 0 (1 : ℝ) : ℝ²)])
    (h02 : w ∉ line[ℝ, (0 : ℝ²), (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)])
    (h12 : w ∉ line[ℝ, (EuclideanSpace.single 0 (1 : ℝ) : ℝ²),
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)]) :
    w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 0 + w 1 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hw0
    apply h02
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨w 1, ?_⟩
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module, hw0]
  · intro hw1
    apply h01
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨w 0, ?_⟩
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module, hw1]
  · intro hw01
    apply h12
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨w 1, ?_⟩
    ext i; fin_cases i
    · simp [AffineMap.lineMap_apply_module]; linarith
    · simp [AffineMap.lineMap_apply_module]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R1.H2 := by
  intro h1 h2 c hc
  obtain ⟨c', hc', N1, htri⟩ := h1 c hc
  obtain ⟨N2, hsparse⟩ := h2 c' hc'
  refine ⟨max N1 N2, ?_⟩
  intro V V0 V1 V2 V3 hN hVnc hV0 hV1 hV2 hV3 d01 d02 d03 d12 d13 d23 Q hQprop hQinj
    u hu v hv huv W2 hW2V2 hW2prop
  by_contra hge
  push Not at hge
  have hQmem : ∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 := fun q hq =>
    ⟨(hQprop q hq).1, (hQprop q hq).2.1, (hQprop q hq).2.2.1, (hQprop q hq).2.2.2.1⟩
  have hQ02 : ∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.1 = r.2.2.1 → q = r := fun q hq r hr h1' h2' =>
    hQinj q hq r hr (Or.inr (Or.inl ⟨h1', h2'⟩))
  obtain ⟨z, hzV0, hznot, W2', hW2'sub, hW2'card, hW2'prop⟩ :=
    htri V V0 V1 V2 V3 ((le_max_left N1 N2).trans hN) hVnc hV0 hV1 hV2 hV3 Q hQmem hQ02
      u hu v hv huv W2 hW2V2 hge hW2prop
  obtain ⟨e, heu, hev, hez⟩ := frame_affine_equiv huv hznot
  let V' := V.image e
  let V0' := V0.image e
  let V1' := V1.image e
  let V2' := V2.image e
  let V3' := V3.image e
  let mapQ : ℝ² × ℝ² × ℝ² × ℝ² → ℝ² × ℝ² × ℝ² × ℝ² := fun q => (e q.1, e q.2.1, e q.2.2.1, e q.2.2.2)
  let Q' := Q.image mapQ
  let W2'' := W2'.image e
  have hV'card : V'.card = V.card := Finset.card_image_of_injective V e.injective
  have hcoeV : (V' : Set ℝ²) = e '' (V : Set ℝ²) := by ext x; simp [V']
  have hV'nc : NonCollinearFor 5 (V' : Set ℝ²) := hcoeV ▸ affineEquiv_preserves_nonCollinearFor e hVnc
  have hdisj : ∀ {A B : Finset ℝ²}, Disjoint A B → Disjoint (A.image e) (B.image e) := by
    intro A B hd
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hxB
    exact Finset.disjoint_left.mp hd ha ((e.injective hab) ▸ hb)
  have hQ'prop : ∀ q ∈ Q', q.1 ∈ V0' ∧ q.2.1 ∈ V1' ∧ q.2.2.1 ∈ V2' ∧ q.2.2.2 ∈ V3' ∧
      line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧
      q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1] := by
    intro q' hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨h0, h1', h2', h3, hL, hm2, hm3⟩ := hQprop q hq
    have hmap : ∀ {p : ℝ²}, p ∈ line[ℝ, q.1, q.2.1] → e p ∈ line[ℝ, e q.1, e q.2.1] := by
      intro p hp
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp ⊢
      obtain ⟨t, rfl⟩ := hp
      exact ⟨t, (e.toAffineMap.apply_lineMap q.1 q.2.1 t).symm⟩
    refine ⟨Finset.mem_image_of_mem e h0, Finset.mem_image_of_mem e h1',
      Finset.mem_image_of_mem e h2', Finset.mem_image_of_mem e h3,
      hcoeV ▸ affineEquiv_preserves_four_line e hL, hmap hm2, hmap hm3⟩
  have hQ'inj : ∀ q ∈ Q', ∀ r ∈ Q', (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
      q = r := by
    intro q' hq' r' hr' hdis
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    have hqr : q = r := by
      apply hQinj q hq r hr
      rcases hdis with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨e.injective a, e.injective b⟩
      · exact Or.inr (Or.inl ⟨e.injective a, e.injective b⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e.injective a, e.injective b⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.injective a, e.injective b⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.injective a, e.injective b⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.injective a, e.injective b⟩))))
    rw [hqr]
  have hW2''prop : ∀ w' ∈ W2'', w' 0 ≠ 0 ∧ w' 1 ≠ 0 ∧ w' 0 + w' 1 ≠ 1 ∧
      (∃ q ∈ Q', q.1 = (0 : ℝ²) ∧ q.2.2.1 = w') ∧
      (∃ q ∈ Q', q.1 = (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w') ∧
      (∃ q ∈ Q', q.1 = (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w') := by
    intro w' hw'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
    obtain ⟨hnuv, hnuz, hnvz, ⟨qu, hqu, hqu1, hqu2⟩, ⟨qv, hqv, hqv1, hqv2⟩, ⟨qz, hqz, hqz1, hqz2⟩⟩ :=
      hW2'prop w hw
    have hnotL : ∀ {a b : ℝ²}, w ∉ line[ℝ, a, b] → e w ∉ line[ℝ, e a, e b] := by
      intro a b hnot hmem
      apply hnot
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem ⊢
      obtain ⟨t, ht⟩ := hmem
      refine ⟨t, e.injective ?_⟩
      exact (e.toAffineMap.apply_lineMap a b t).trans ht
    obtain ⟨hw0, hw1, hw01⟩ := standard_triangle_sides_off
      (by rw [← heu, ← hev]; exact hnotL hnuv)
      (by rw [← heu, ← hez]; exact hnotL hnuz)
      (by rw [← hev, ← hez]; exact hnotL hnvz)
    exact ⟨hw0, hw1, hw01,
      ⟨mapQ qu, Finset.mem_image_of_mem mapQ hqu, by simp [mapQ, hqu1, heu], by simp [mapQ, hqu2]⟩,
      ⟨mapQ qv, Finset.mem_image_of_mem mapQ hqv, by simp [mapQ, hqv1, hev], by simp [mapQ, hqv2]⟩,
      ⟨mapQ qz, Finset.mem_image_of_mem mapQ hqz, by simp [mapQ, hqz1, hez], by simp [mapQ, hqz2]⟩⟩
  have hlt := hsparse V' V0' V1' V2' V3' (hV'card.symm ▸ (le_max_right N1 N2).trans hN) hV'nc
    (Finset.image_subset_image hV0) (Finset.image_subset_image hV1)
    (Finset.image_subset_image hV2) (Finset.image_subset_image hV3)
    (hdisj d01) (hdisj d02) (hdisj d03) (hdisj d12) (hdisj d13) (hdisj d23)
    (heu ▸ Finset.mem_image_of_mem e hu)
    (hev ▸ Finset.mem_image_of_mem e hv)
    (hez ▸ Finset.mem_image_of_mem e hzV0)
    Q' hQ'prop hQ'inj W2'' (Finset.image_subset_image (hW2'sub.trans hW2V2)) hW2''prop
  have hW2''card : W2''.card = W2'.card := Finset.card_image_of_injective W2' e.injective
  rw [hV'card, hW2''card] at hlt
  linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1
