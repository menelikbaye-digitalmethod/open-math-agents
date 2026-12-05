import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R2
import Mathlib

/-!
# Projective Chart Localization for `Erdos101.R1.H1.R6.H2.R2.H1`

Proves `OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2.H1` by choosing three non-collinear anchors
`b₀, b₁, b₂ ∈ B` and constructing the explicit invertible linear map
`φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)` sending `(1, b₂) ↦ (1, 0)`, `(1, b₀) ↦ (0, e₀)`,
`(1, b₁) ↦ (0, e₁)`. On `S₀ = S \ line[ℝ, b₀, b₁]`, the projective map
`f p = (φ (1, p)).1⁻¹ • (φ (1, p)).2` is injective, preserves collinearity, maps the
pencils at `b₁` and `b₀` into vertical and horizontal fibers of size `≤ 3` (and `= 3` on `V`),
and preserves 4-point lines avoiding `S ∩ line[ℝ, b₀, b₁]`.
-/

namespace R1H1R6H2R2H1

open EuclideanGeometry Finset
open scoped Classical

private def det2 (u v : ℝ²) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma card_le_four_of_collinear {S A : Finset ℝ²}
    (h5 : NonCollinearFor 5 (S : Set ℝ²)) (hAS : A ⊆ S) (hcol : Collinear ℝ (A : Set ℝ²)) :
    A.card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨A', hA'A, hA'5⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ A.card)
  have hnc := h5 (A' : Set ℝ²) (Finset.coe_subset.mpr (hA'A.trans hAS)) A'.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hA'5)
  exact hnc (hcol.subset (Finset.coe_subset.mpr hA'A))

private lemma mem_line_of_collinear_triple {a b c : ℝ²} (hab : a ≠ b)
    (hcol : Collinear ℝ ({a, b, c} : Set ℝ²)) : c ∈ line[ℝ, a, b] := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p0, v, hv⟩ := hcol
  obtain ⟨ra, ha⟩ := hv a (by simp)
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  have hrne : rb - ra ≠ 0 := by
    intro h0
    have hEq : ra = rb := by linarith
    exact hab (by rw [ha, hb, hEq])
  let t : ℝ := (rc - ra) / (rb - ra)
  have hlm : AffineMap.lineMap a b t = c := by
    rw [AffineMap.lineMap_apply_module, ha, hb, hc]
    simp only [vadd_eq_add]
    have hcoeff : (1 - t) * ra + t * rb = rc := by
      dsimp only [t]; field_simp; ring
    calc
      (1 - t) • (ra • v + p0) + t • (rb • v + p0)
          = ((1 - t) * ra + t * rb) • v + ((1 - t) + t) • p0 := by
            simp only [smul_add, add_smul, mul_smul]; abel
      _ = rc • v + p0 := by rw [hcoeff]; simp
  rw [← hlm]
  exact AffineMap.lineMap_mem_affineSpan_pair t a b

private lemma mem_line_iff_exists_lineMap {a b c : ℝ²} :
    c ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, c = AffineMap.lineMap a b t := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  exact exists_congr fun _ => eq_comm

private lemma exists_three_noncollinear {B : Finset ℝ²} (hnc : ¬ Collinear ℝ (B : Set ℝ²)) :
    ∃ b₀ ∈ B, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      b₀ ≠ b₁ ∧ b₂ ∉ line[ℝ, b₀, b₁] ∧ det2 (b₀ - b₂) (b₁ - b₂) ≠ 0 := by
  have h2 : 1 < B.card := by
    by_contra hle
    push Not at hle
    rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
    · exact hnc (by simp [collinear_empty])
    · apply hnc
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨b₀, 0, fun p hp => ⟨0, ?_⟩⟩
      simp [Finset.card_le_one.mp hle p (Finset.mem_coe.mp hp) b₀ hb₀]
  obtain ⟨b₀, hb₀, b₁, hb₁, h01⟩ := Finset.one_lt_card.mp h2
  have hex : ∃ b₂ ∈ B, b₂ ∉ line[ℝ, b₀, b₁] := by
    by_contra hall
    push Not at hall
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨b₀, b₁ - b₀, fun p hp => ?_⟩
    obtain ⟨t, ht⟩ := mem_line_iff_exists_lineMap.mp (hall p hp)
    refine ⟨t, ?_⟩
    rw [ht, AffineMap.lineMap_apply_module, vadd_eq_add]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  obtain ⟨b₂, hb₂, hb₂L⟩ := hex
  refine ⟨b₀, hb₀, b₁, hb₁, b₂, hb₂, h01, hb₂L, ?_⟩
  intro hdet
  have hcol : Collinear ℝ ({b₀, b₁, b₂} : Set ℝ²) := by
    set u := b₀ - b₂
    set v := b₁ - b₂
    have hdet' : u 0 * v 1 - u 1 * v 0 = 0 := hdet
    by_cases hu0 : u 0 ≠ 0
    · have hb₁_eq : b₁ = (v 0 / u 0) • u +ᵥ b₂ := by
        ext i
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hv0' : v 0 = b₁ 0 - b₂ 0 := rfl
          field_simp [hu0]
          rw [hv0']
          ring
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h1 : v 0 * u 1 = u 0 * v 1 := by linarith
          have hv1' : v 1 = b₁ 1 - b₂ 1 := rfl
          field_simp [hu0]
          rw [h1, hv1']
          ring
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨b₂, u, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨1, by simp [u]⟩
      · exact ⟨v 0 / u 0, hb₁_eq⟩
      · exact ⟨0, by simp⟩
    · push Not at hu0
      by_cases hu1 : u 1 ≠ 0
      · have hv0 : v 0 = 0 := by
          have hprod : u 1 * v 0 = 0 := by rw [hu0] at hdet'; linarith
          exact (mul_eq_zero.mp hprod).resolve_left hu1
        have hb₁_eq : b₁ = (v 1 / u 1) • u +ᵥ b₂ := by
          ext i
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hv0' : b₁ 0 - b₂ 0 = 0 := hv0
            rw [hu0]; linarith
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hv1' : v 1 = b₁ 1 - b₂ 1 := rfl
            field_simp [hu1]
            rw [hv1']
            ring
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨b₂, u, fun p hp => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, by simp [u]⟩
        · exact ⟨v 1 / u 1, hb₁_eq⟩
        · exact ⟨0, by simp⟩
      · push Not at hu1
        have heq : b₀ = b₂ := by
          ext i
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · have : b₀ 0 - b₂ 0 = 0 := hu0; linarith
          · have : b₀ 1 - b₂ 1 = 0 := hu1; linarith
        rw [heq]
        have hpair : ({b₂, b₁, b₂} : Set ℝ²) = {b₂, b₁} := by ext x; simp; tauto
        rw [hpair]
        exact collinear_pair ℝ b₂ b₁
  exact hb₂L (mem_line_of_collinear_triple h01 hcol)

private noncomputable def projEquiv (b₀ b₁ b₂ : ℝ²)
    (hdet : det2 (b₀ - b₂) (b₁ - b₂) ≠ 0) : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²) :=
  let u := b₀ - b₂
  let v := b₁ - b₂
  let Δ := det2 u v
  { toFun := fun sp =>
      let dx := sp.2 0 - sp.1 * b₂ 0
      let dy := sp.2 1 - sp.1 * b₂ 1
      let a := (dx * v 1 - dy * v 0) / Δ
      let b := (u 0 * dy - u 1 * dx) / Δ
      (sp.1 - a - b, WithLp.toLp 2 ![a, b])
    invFun := fun tw =>
      (tw.1 + tw.2 0 + tw.2 1, tw.1 • b₂ + tw.2 0 • b₀ + tw.2 1 • b₁)
    map_add' := fun sp₁ sp₂ => by
      have hΔne : Δ ≠ 0 := hdet
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; field_simp [hΔne]; ring
      · ext i
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Matrix.cons_val_zero]
          field_simp [hΔne]; ring
        · simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          field_simp [hΔne]; ring
    map_smul' := fun r sp => by
      have hΔne : Δ ≠ 0 := hdet
      apply Prod.ext
      · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        field_simp [hΔne]
      · ext i
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            Matrix.cons_val_zero]
          field_simp [hΔne]
        · simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hΔne]
    left_inv := fun ⟨s, p⟩ => by
      have hΔne : Δ ≠ 0 := hdet
      apply Prod.ext
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · ext i
        have hΔ : Δ = (b₀ 0 - b₂ 0) * (b₁ 1 - b₂ 1) - (b₀ 1 - b₂ 1) * (b₁ 0 - b₂ 0) := rfl
        have hu0 : u 0 = b₀ 0 - b₂ 0 := rfl
        have hu1 : u 1 = b₀ 1 - b₂ 1 := rfl
        have hv0 : v 0 = b₁ 0 - b₂ 0 := rfl
        have hv1 : v 1 = b₁ 1 - b₂ 1 := rfl
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          field_simp [hΔne]
          rw [hu0, hu1, hv0, hv1, hΔ]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          field_simp [hΔne]
          rw [hu0, hu1, hv0, hv1, hΔ]
          ring
    right_inv := fun ⟨t, w⟩ => by
      have hΔne : Δ ≠ 0 := hdet
      have hΔ : Δ = (b₀ 0 - b₂ 0) * (b₁ 1 - b₂ 1) - (b₀ 1 - b₂ 1) * (b₁ 0 - b₂ 0) := rfl
      have hu0 : u 0 = b₀ 0 - b₂ 0 := rfl
      have hu1 : u 1 = b₀ 1 - b₂ 1 := rfl
      have hv0 : v 0 = b₁ 0 - b₂ 0 := rfl
      have hv1 : v 1 = b₁ 1 - b₂ 1 := rfl
      apply Prod.ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hΔne]
        rw [hu0, hu1, hv0, hv1, hΔ]
        ring
      · ext i
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          field_simp [hΔne]
          rw [hv0, hv1, hΔ]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          field_simp [hΔne]
          rw [hu0, hu1, hΔ]
          ring }

private lemma projEquiv_symm_apply (b₀ b₁ b₂ : ℝ²) (hdet : det2 (b₀ - b₂) (b₁ - b₂) ≠ 0)
    (t : ℝ) (w : ℝ²) :
    (projEquiv b₀ b₁ b₂ hdet).symm (t, w) = (t + w 0 + w 1, t • b₂ + w 0 • b₀ + w 1 • b₁) := rfl

private lemma projEquiv_b₂ (b₀ b₁ b₂ : ℝ²) (hdet : det2 (b₀ - b₂) (b₁ - b₂) ≠ 0) :
    projEquiv b₀ b₁ b₂ hdet (1, b₂) = (1, 0) := by
  apply (projEquiv b₀ b₁ b₂ hdet).symm.injective
  rw [LinearEquiv.symm_apply_apply, projEquiv_symm_apply]
  simp

private lemma projEquiv_b₀ (b₀ b₁ b₂ : ℝ²) (hdet : det2 (b₀ - b₂) (b₁ - b₂) ≠ 0) :
    projEquiv b₀ b₁ b₂ hdet (1, b₀) = (0, WithLp.toLp 2 ![1, 0]) := by
  apply (projEquiv b₀ b₁ b₂ hdet).symm.injective
  rw [LinearEquiv.symm_apply_apply, projEquiv_symm_apply]
  simp

private lemma projEquiv_b₁ (b₀ b₁ b₂ : ℝ²) (hdet : det2 (b₀ - b₂) (b₁ - b₂) ≠ 0) :
    projEquiv b₀ b₁ b₂ hdet (1, b₁) = (0, WithLp.toLp 2 ![0, 1]) := by
  apply (projEquiv b₀ b₁ b₂ hdet).symm.injective
  rw [LinearEquiv.symm_apply_apply, projEquiv_symm_apply]
  simp

private lemma first_eq_zero_iff (b₀ b₁ b₂ : ℝ²) (hdet : det2 (b₀ - b₂) (b₁ - b₂) ≠ 0) (p : ℝ²) :
    (projEquiv b₀ b₁ b₂ hdet (1, p)).1 = 0 ↔ p ∈ line[ℝ, b₀, b₁] := by
  let φ := projEquiv b₀ b₁ b₂ hdet
  constructor
  · intro h0
    have hinv : φ.symm (φ (1, p)) = (1, p) := φ.symm_apply_apply (1, p)
    have hpair : φ (1, p) = (0, (φ (1, p)).2) := Prod.ext h0 rfl
    rw [hpair, projEquiv_symm_apply] at hinv
    set w := (φ (1, p)).2
    have h1 : 0 + w 0 + w 1 = 1 := congrArg Prod.fst hinv
    have h2 : (0 : ℝ) • b₂ + w 0 • b₀ + w 1 • b₁ = p := congrArg Prod.snd hinv
    rw [mem_line_iff_exists_lineMap]
    refine ⟨w 1, ?_⟩
    rw [AffineMap.lineMap_apply_module, ← h2]
    have hw0 : w 0 = 1 - w 1 := by linarith
    rw [hw0, zero_smul, zero_add]
  · intro hp
    obtain ⟨r, rfl⟩ := mem_line_iff_exists_lineMap.mp hp
    have hsym : φ.symm (0, WithLp.toLp 2 ![1 - r, r]) = (1, AffineMap.lineMap b₀ b₁ r) := by
      rw [projEquiv_symm_apply, AffineMap.lineMap_apply_module]
      apply Prod.ext
      · simp
      · simp
    have h := congrArg φ hsym
    rw [φ.apply_symm_apply] at h
    exact (congrArg Prod.fst h).symm

private noncomputable def projMap (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) (p : ℝ²) : ℝ² :=
  (φ (1, p)).1⁻¹ • (φ (1, p)).2

private lemma projMap_homog (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {p : ℝ²} (hp : (φ (1, p)).1 ≠ 0) :
    φ (1, p) = (φ (1, p)).1 • (1, projMap φ p) := by
  apply Prod.ext
  · simp
  · simp [projMap, smul_smul, mul_inv_cancel₀ hp]

private lemma projMap_symm_inv (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {p : ℝ²} (hp : (φ (1, p)).1 ≠ 0) :
    (φ.symm (1, projMap φ p)).1 ≠ 0 ∧ projMap φ.symm (projMap φ p) = p := by
  have h1 : φ.symm (1, projMap φ p) = (φ (1, p)).1⁻¹ • (1, p) := by
    have h := congrArg φ.symm (projMap_homog φ hp)
    rw [φ.symm_apply_apply, map_smul] at h
    have h2 := congrArg ((φ (1, p)).1⁻¹ • ·) h
    simp only [smul_smul, inv_mul_cancel₀ hp, one_smul] at h2
    exact h2.symm
  have hfst : (φ.symm (1, projMap φ p)).1 = (φ (1, p)).1⁻¹ := by
    simpa using congrArg Prod.fst h1
  have hsnd : (φ.symm (1, projMap φ p)).2 = (φ (1, p)).1⁻¹ • p := by
    simpa using congrArg Prod.snd h1
  refine ⟨by rw [hfst]; exact inv_ne_zero hp, ?_⟩
  rw [projMap, hfst, hsnd, inv_inv, smul_smul, mul_inv_cancel₀ hp, one_smul]

private lemma projMap_injOn (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {A : Set ℝ²}
    (hA : ∀ p ∈ A, (φ (1, p)).1 ≠ 0) : Set.InjOn (projMap φ) A := by
  intro p hp q hq heq
  have hp' := (projMap_symm_inv φ (hA p hp)).2
  have hq' := (projMap_symm_inv φ (hA q hq)).2
  rw [← hp', ← hq', heq]

private lemma collinear_projMap (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {A : Set ℝ²}
    (hA : ∀ p ∈ A, (φ (1, p)).1 ≠ 0) (hcol : Collinear ℝ A) :
    Collinear ℝ (projMap φ '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp [collinear_empty]
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hp₀⟩ := hcol
  obtain ⟨r₀, ha₀_eq⟩ := hp₀ a₀ ha₀
  set s₀ : ℝ := (φ (1, a₀)).1
  set y₀ : ℝ² := (φ (1, a₀)).2
  set s₁ : ℝ := (φ (0, v)).1
  set y₁ : ℝ² := (φ (0, v)).2
  have hs₀ : s₀ ≠ 0 := hA a₀ ha₀
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨projMap φ a₀, s₀ • y₁ - s₁ • y₀, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r₁, hp_eq⟩ := hp₀ p hp
  set r : ℝ := r₁ - r₀
  have hp_rel : ((1 : ℝ), p) = ((1 : ℝ), a₀) + r • ((0 : ℝ), v) := by
    apply Prod.ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, hp_eq, ha₀_eq, vadd_eq_add]
      simp only [r, sub_smul]
      abel
  have hφp : φ (1, p) = (s₀ + r * s₁, y₀ + r • y₁) := by
    rw [hp_rel, map_add, map_smul]
    apply Prod.ext <;> simp [s₀, y₀, s₁, y₁]
  have hsp : s₀ + r * s₁ ≠ 0 := by
    have := hA p hp
    rwa [hφp] at this
  refine ⟨r / (s₀ * (s₀ + r * s₁)), ?_⟩
  have hpa₀ : projMap φ a₀ = s₀⁻¹ • y₀ := rfl
  rw [hpa₀]
  simp only [projMap, hφp, vadd_eq_add]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hs₀, hsp]
  ring

private lemma collinear_projMap_iff (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {A : Set ℝ²}
    (hA : ∀ p ∈ A, (φ (1, p)).1 ≠ 0) :
    Collinear ℝ (projMap φ '' A) ↔ Collinear ℝ A := by
  refine ⟨fun h => ?_, collinear_projMap φ hA⟩
  have hA' : ∀ q ∈ projMap φ '' A, (φ.symm (1, q)).1 ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩
    exact (projMap_symm_inv φ (hA p hp)).1
  have hcol' := collinear_projMap φ.symm hA' h
  have himg : projMap φ.symm '' (projMap φ '' A) = A := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rwa [(projMap_symm_inv φ (hA p hp)).2]
    · intro hx
      exact ⟨projMap φ x, ⟨x, hx, rfl⟩, (projMap_symm_inv φ (hA x hx)).2⟩
  rwa [himg] at hcol'

private lemma mem_line_projMap_iff (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {a b c : ℝ²}
    (ha : (φ (1, a)).1 ≠ 0) (hb : (φ (1, b)).1 ≠ 0) (hc : (φ (1, c)).1 ≠ 0) (hab : a ≠ b) :
    projMap φ c ∈ line[ℝ, projMap φ a, projMap φ b] ↔ c ∈ line[ℝ, a, b] := by
  have hfab : projMap φ a ≠ projMap φ b := fun h =>
    hab (projMap_injOn φ (A := {a, b}) (by rintro x (rfl | rfl) <;> assumption)
      (by simp) (by simp) h)
  have hset : projMap φ '' ({a, b, c} : Set ℝ²) = {projMap φ a, projMap φ b, projMap φ c} := by
    ext x; simp; tauto
  have hok : ∀ x ∈ ({a, b, c} : Set ℝ²), (φ (1, x)).1 ≠ 0 := by
    rintro x (rfl | rfl | rfl) <;> assumption
  constructor
  · intro hm
    have hcol_img : Collinear ℝ ({projMap φ a, projMap φ b, projMap φ c} : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      obtain ⟨t, ht⟩ := mem_line_iff_exists_lineMap.mp hm
      refine ⟨projMap φ a, projMap φ b - projMap φ a, fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨t, ?_⟩
        rw [ht, AffineMap.lineMap_apply_module, vadd_eq_add]
        simp only [smul_sub, sub_smul, one_smul]; abel
    have hcol : Collinear ℝ ({a, b, c} : Set ℝ²) :=
      (collinear_projMap_iff φ hok).mp (hset.symm ▸ hcol_img)
    exact mem_line_of_collinear_triple hab hcol
  · intro hm
    have hcol : Collinear ℝ ({a, b, c} : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      obtain ⟨t, ht⟩ := mem_line_iff_exists_lineMap.mp hm
      refine ⟨a, b - a, fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨t, ?_⟩
        rw [ht, AffineMap.lineMap_apply_module, vadd_eq_add]
        simp only [smul_sub, sub_smul, one_smul]; abel
    have hcol_img : Collinear ℝ ({projMap φ a, projMap φ b, projMap φ c} : Set ℝ²) :=
      hset ▸ (collinear_projMap_iff φ hok).mpr hcol
    exact mem_line_of_collinear_triple hfab hcol_img

end R1H1R6H2R2H1

open EuclideanGeometry Finset R1H1R6H2R2H1
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2.H1 := by
  intro τ δ hτ hδ _
  refine ⟨max 8 (max (Nat.ceil (8 / τ)) (Nat.ceil (40 / δ))), ?_⟩
  intro S T B W hn hTS hBS hWS h5 hBnc hTcard hWcard hBW hTlines
  have hn8 : 8 ≤ S.card := (le_max_left _ _).trans hn
  have hnτ : 8 / τ ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hnδ : 40 / δ ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  obtain ⟨b₀, hb₀B, b₁, hb₁B, b₂, hb₂B, h01, hb₂L, hdet⟩ := exists_three_noncollinear hBnc
  have hb₀S : b₀ ∈ S := hBS hb₀B
  have hb₁S : b₁ ∈ S := hBS hb₁B
  have hb₂S : b₂ ∈ S := hBS hb₂B
  let φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²) := projEquiv b₀ b₁ b₂ hdet
  let f : ℝ² → ℝ² := projMap φ
  have hfirst_zero : ∀ p : ℝ², (φ (1, p)).1 = 0 ↔ p ∈ line[ℝ, b₀, b₁] :=
    first_eq_zero_iff b₀ b₁ b₂ hdet
  have hfb₂ : f b₂ = 0 := by
    simp [f, projMap, φ, projEquiv_b₂]
  have hb₂_ok : (φ (1, b₂)).1 ≠ 0 := by
    rw [ne_eq, hfirst_zero]; exact hb₂L
  let E : Finset ℝ² := S.filter (fun p => p ∈ line[ℝ, b₀, b₁])
  have hE_col : Collinear ℝ (E : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨b₀, b₁ - b₀, fun p hp => ?_⟩
    obtain ⟨t, ht⟩ := mem_line_iff_exists_lineMap.mp (Finset.mem_filter.mp hp).2
    refine ⟨t, ?_⟩
    rw [ht, AffineMap.lineMap_apply_module, vadd_eq_add]
    simp only [smul_sub, sub_smul, one_smul]; abel
  have hE_card : E.card ≤ 4 := card_le_four_of_collinear h5 (Finset.filter_subset _ _) hE_col
  let S₀ : Finset ℝ² := S.filter (fun p => p ∉ line[ℝ, b₀, b₁])
  have hS₀_ok : ∀ p ∈ S₀, (φ (1, p)).1 ≠ 0 := fun p hp => by
    rw [ne_eq, hfirst_zero]; exact (Finset.mem_filter.mp hp).2
  have hS₀_inj : Set.InjOn f (S₀ : Set ℝ²) := projMap_injOn φ hS₀_ok
  have hS₀_card : S.card ≤ S₀.card + 4 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun p => p ∈ line[ℝ, b₀, b₁])
    change E.card + S₀.card = S.card at hpart
    omega
  let U : Finset ℝ² := S₀.image f
  have hU_card : U.card = S₀.card := Finset.card_image_of_injOn hS₀_inj
  have hU_le_S : U.card ≤ S.card := by
    rw [hU_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hS_le_2U : S.card ≤ 2 * U.card := by omega
  have hU5 : NonCollinearFor 5 (U : Set ℝ²) := by
    intro A hAU hAfin hA5 hAcol
    have hAok : ∀ q ∈ A, (φ.symm (1, q)).1 ≠ 0 := by
      intro q hq
      obtain ⟨p, hpS₀, rfl⟩ := Finset.mem_image.mp (hAU hq)
      exact (projMap_symm_inv φ (hS₀_ok p hpS₀)).1
    let A' : Set ℝ² := projMap φ.symm '' A
    have hA'S : A' ⊆ (S : Set ℝ²) := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, hpS₀, rfl⟩ := Finset.mem_image.mp (hAU hq)
      rw [(projMap_symm_inv φ (hS₀_ok p hpS₀)).2]
      exact (Finset.mem_filter.mp hpS₀).1
    have hA'fin : A'.Finite := hAfin.image _
    have hA'5 : A'.ncard = 5 := by
      rw [(projMap_injOn φ.symm hAok).ncard_image, hA5]
    exact h5 A' hA'S hA'fin hA'5 (collinear_projMap φ.symm hAok hAcol)
  -- Helper: any 4-point line in S disjoint from E maps to a 4-point line in U
  have hline_img : ∀ L : AffineSubspace ℝ ℝ², L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      Disjoint (S.filter (fun p => p ∈ L)) E →
      ∀ a b : ℝ², a ∈ S → b ∈ S → a ∈ L → b ∈ L → a ≠ b →
        line[ℝ, f a, f b] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        (∀ x ∈ S₀, f x ∈ line[ℝ, f a, f b] ↔ x ∈ L) := by
    intro L hL hdisj a b haS hbS haL hbL hab
    have hLeq : line[ℝ, a, b] = L := OMA.R_Erdos101_erdos_101_R1.line_through hL haL hbL hab
    have haS₀ : a ∈ S₀ := by
      refine Finset.mem_filter.mpr ⟨haS, fun hm => ?_⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨haS, haL⟩)
        (Finset.mem_filter.mpr ⟨haS, hm⟩)
    have hbS₀ : b ∈ S₀ := by
      refine Finset.mem_filter.mpr ⟨hbS, fun hm => ?_⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hbS, hbL⟩)
        (Finset.mem_filter.mpr ⟨hbS, hm⟩)
    have hiff : ∀ x ∈ S₀, f x ∈ line[ℝ, f a, f b] ↔ x ∈ L := by
      intro x hxS₀
      rw [mem_line_projMap_iff φ (hS₀_ok a haS₀) (hS₀_ok b hbS₀) (hS₀_ok x hxS₀) hab, hLeq]
    have hfab : f a ≠ f b := fun h => hab (hS₀_inj haS₀ hbS₀ h)
    have hfilt : U.filter (fun u => u ∈ line[ℝ, f a, f b]) = (S.filter (fun p => p ∈ L)).image f := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image, U]
      constructor
      · rintro ⟨⟨x, hxS₀, rfl⟩, hfx⟩
        exact ⟨x, ⟨(Finset.mem_filter.mp hxS₀).1, (hiff x hxS₀).mp hfx⟩, rfl⟩
      · rintro ⟨x, ⟨hxS, hxL⟩, rfl⟩
        have hxS₀ : x ∈ S₀ := Finset.mem_filter.mpr ⟨hxS, fun hm =>
          Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hxS, hxL⟩)
            (Finset.mem_filter.mpr ⟨hxS, hm⟩)⟩
        exact ⟨⟨x, hxS₀, rfl⟩, (hiff x hxS₀).mpr hxL⟩
    have hsubS₀ : S.filter (fun p => p ∈ L) ⊆ S₀ := by
      intro x hx
      obtain ⟨hxS, hxL⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, fun hm =>
        Finset.disjoint_left.mp hdisj hx (Finset.mem_filter.mpr ⟨hxS, hm⟩)⟩
    have hcard4 : (U.filter (fun u => u ∈ line[ℝ, f a, f b])).card = 4 := by
      rw [hfilt, Finset.card_image_of_injOn (hS₀_inj.mono (Finset.coe_subset.mpr hsubS₀))]
      exact OMA.R_Erdos101_erdos_101_R1.four_points hL
    refine ⟨⟨⟨f a, Finset.mem_image_of_mem f haS₀, f b, Finset.mem_image_of_mem f hbS₀, hfab, rfl⟩,
      ?_⟩, hiff⟩
    have he : ((U.filter (fun u => u ∈ line[ℝ, f a, f b]) : Finset ℝ²) : Set ℝ²) =
        (line[ℝ, f a, f b] : Set ℝ²) ∩ (U : Set ℝ²) := by
      ext u; simp [and_comm]
    rw [← he, Set.ncard_coe_finset]
    exact hcard4
  -- Horizontal and vertical fiber upper bound ≤ 3
  have hfiber_le : ∀ i : Fin 2, ∀ c : ℝ, (U.filter (fun u => u i = c)).card ≤ 3 := by
    intro i c
    let F_i : Finset ℝ² := S₀.filter (fun p => (f p) i = c)
    have hF_eq : U.filter (fun u => u i = c) = F_i.image f := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image, U, F_i]
      constructor
      · rintro ⟨⟨x, hxS₀, rfl⟩, hfx⟩; exact ⟨x, ⟨hxS₀, hfx⟩, rfl⟩
      · rintro ⟨x, ⟨hxS₀, hfx⟩, rfl⟩; exact ⟨⟨x, hxS₀, rfl⟩, hfx⟩
    rw [hF_eq, Finset.card_image_of_injOn
      (hS₀_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    fin_cases i
    · have hb₁not : b₁ ∉ F_i := fun h =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          (right_mem_affineSpan_pair ℝ b₀ b₁)
      have hcol : Collinear ℝ ((insert b₁ F_i : Finset ℝ²) : Set ℝ²) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨b₁, b₂ + c • b₀ - (1 + c) • b₁, fun p hp => ?_⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp
        rcases hp with rfl | hpF
        · exact ⟨0, by simp⟩
        · obtain ⟨hpS₀, hfp0⟩ := Finset.mem_filter.mp hpF
          set t : ℝ := (φ (1, p)).1
          have ht : t ≠ 0 := hS₀_ok p hpS₀
          have hsym := congrArg φ.symm (projMap_homog φ ht)
          rw [φ.symm_apply_apply, map_smul, projEquiv_symm_apply] at hsym
          have h1 : 1 = t * (1 + (f p) 0 + (f p) 1) := by
            simpa [f] using congrArg Prod.fst hsym
          have h2 : p = t • ((1 : ℝ) • b₂ + (f p) 0 • b₀ + (f p) 1 • b₁) := by
            simpa [f] using congrArg Prod.snd hsym
          change (f p) 0 = c at hfp0
          rw [hfp0] at h1 h2
          refine ⟨t, ?_⟩
          have hcoeff : 1 - t * (1 + c) = t * (f p) 1 := by linarith
          rw [h2, one_smul, vadd_eq_add]
          simp only [smul_add, smul_sub, smul_smul]
          ext j
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [← hcoeff]
          ring
      have hsubS : insert b₁ F_i ⊆ S :=
        Finset.insert_subset hb₁S ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      have hle4 := card_le_four_of_collinear h5 hsubS hcol
      rw [Finset.card_insert_of_notMem hb₁not] at hle4
      change F_i.card ≤ 3
      omega
    · have hb₀not : b₀ ∉ F_i := fun h =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          (left_mem_affineSpan_pair ℝ b₀ b₁)
      have hcol : Collinear ℝ ((insert b₀ F_i : Finset ℝ²) : Set ℝ²) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨b₀, b₂ + c • b₁ - (1 + c) • b₀, fun p hp => ?_⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp
        rcases hp with rfl | hpF
        · exact ⟨0, by simp⟩
        · obtain ⟨hpS₀, hfp1⟩ := Finset.mem_filter.mp hpF
          set t : ℝ := (φ (1, p)).1
          have ht : t ≠ 0 := hS₀_ok p hpS₀
          have hsym := congrArg φ.symm (projMap_homog φ ht)
          rw [φ.symm_apply_apply, map_smul, projEquiv_symm_apply] at hsym
          have h1 : 1 = t * (1 + (f p) 0 + (f p) 1) := by
            simpa [f] using congrArg Prod.fst hsym
          have h2 : p = t • ((1 : ℝ) • b₂ + (f p) 0 • b₀ + (f p) 1 • b₁) := by
            simpa [f] using congrArg Prod.snd hsym
          change (f p) 1 = c at hfp1
          rw [hfp1] at h1 h2
          refine ⟨t, ?_⟩
          have hcoeff : 1 - t * (1 + c) = t * (f p) 0 := by linarith
          rw [h2, one_smul, vadd_eq_add]
          simp only [smul_add, smul_sub, smul_smul]
          ext j
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [← hcoeff]
          ring
      have hsubS : insert b₀ F_i ⊆ S :=
        Finset.insert_subset hb₀S ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      have hle4 := card_le_four_of_collinear h5 hsubS hcol
      rw [Finset.card_insert_of_notMem hb₀not] at hle4
      change F_i.card ≤ 3
      omega
  -- Construct P and V
  let P : Finset ℝ² := T.filter (fun p => p ∉ line[ℝ, b₀, b₁])
  have hPT : P ⊆ T := Finset.filter_subset _ _
  have hPS₀ : P ⊆ S₀ := Finset.filter_subset_filter _ hTS
  have hP_ok : ∀ p ∈ P, (φ (1, p)).1 ≠ 0 := fun p hp => hS₀_ok p (hPS₀ hp)
  have hP_card : T.card ≤ P.card + 4 := by
    have hpart : (T.filter (fun p => p ∈ line[ℝ, b₀, b₁])).card + P.card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T)
        (p := fun p => p ∈ line[ℝ, b₀, b₁])
    have hleE : (T.filter (fun p => p ∈ line[ℝ, b₀, b₁])).card ≤ E.card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hTS)
    omega
  let W₀ : Finset ℝ² := W.filter (fun w => w ∉ line[ℝ, b₀, b₁] ∧ ∀ e ∈ E, w ∉ line[ℝ, b₂, e])
  have hW₀S₀ : W₀ ⊆ S₀ := fun w hw =>
    Finset.mem_filter.mpr ⟨hWS (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.1⟩
  have hW₀_card : W.card ≤ W₀.card + 20 := by
    have hsub : W \ W₀ ⊆ E ∪ E.biUnion (fun e => S.filter (fun x => x ∈ line[ℝ, b₂, e])) := by
      intro w hw
      obtain ⟨hwW, hnot⟩ := Finset.mem_sdiff.mp hw
      have hwS : w ∈ S := hWS hwW
      simp only [W₀, Finset.mem_filter, hwW, true_and, not_and] at hnot
      by_cases hwL : w ∈ line[ℝ, b₀, b₁]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS, hwL⟩)
      · have h2 := hnot hwL
        push Not at h2
        obtain ⟨e, heE, hwe⟩ := h2
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, heE, Finset.mem_filter.mpr ⟨hwS, hwe⟩⟩)
    have hbad_le : (W \ W₀).card ≤ 20 := by
      calc
        (W \ W₀).card ≤ (E ∪ E.biUnion (fun e => S.filter (fun x => x ∈ line[ℝ, b₂, e]))).card :=
          Finset.card_le_card hsub
        _ ≤ E.card + (E.biUnion (fun e => S.filter (fun x => x ∈ line[ℝ, b₂, e]))).card :=
          Finset.card_union_le _ _
        _ ≤ E.card + ∑ e ∈ E, (S.filter (fun x => x ∈ line[ℝ, b₂, e])).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ E.card + ∑ _e ∈ E, 4 := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun e _ => ?_) _
          refine card_le_four_of_collinear h5 (Finset.filter_subset _ _) ?_
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨b₂, e - b₂, fun p hp => ?_⟩
          obtain ⟨t, ht⟩ := mem_line_iff_exists_lineMap.mp (Finset.mem_filter.mp hp).2
          refine ⟨t, ?_⟩
          rw [ht, AffineMap.lineMap_apply_module, vadd_eq_add]
          simp only [smul_sub, sub_smul, one_smul]; abel
        _ = 5 * E.card := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ 20 := by omega
    have hdiff : (W \ W₀).card + W₀.card = W.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W : W₀ ⊆ W)
    omega
  let V : Finset ℝ² := W₀.image f
  have hV_card : V.card = W₀.card :=
    Finset.card_image_of_injOn (hS₀_inj.mono (Finset.coe_subset.mpr hW₀S₀))
  refine ⟨φ, U, P, V, hPT, hP_ok, hS_le_2U, hU5, ?_, ?_, ?_, hfiber_le, ?_, ?_, ?_⟩
  · exact Finset.image_subset_image hPS₀
  · have hPimg : (P.image f).card = P.card :=
      Finset.card_image_of_injOn (hS₀_inj.mono (Finset.coe_subset.mpr hPS₀))
    change τ / 2 * (U.card : ℝ) ≤ ((P.image f).card : ℝ)
    rw [hPimg]
    have h1 : (T.card : ℝ) ≤ (P.card : ℝ) + 4 := by exact_mod_cast hP_card
    have h2 : (U.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hU_le_S
    have h3 : 8 ≤ (S.card : ℝ) * τ := (div_le_iff₀ hτ).mp hnτ
    nlinarith
  · -- Rich lines through each q = f p ∈ P.image f
    intro q hq
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hq
    have hpT : p ∈ T := hPT hpP
    have hpS₀ : p ∈ S₀ := hPS₀ hpP
    have hpS : p ∈ S := hTS hpT
    obtain ⟨A, hAcard, hAlines⟩ := hTlines p hpT
    let Agood : Finset (AffineSubspace ℝ ℝ²) :=
      A.filter (fun L => Disjoint (S.filter (fun x => x ∈ L)) E)
    have hAbad : (A \ Agood).card ≤ 4 := by
      have hex_e : ∀ L ∈ A \ Agood, ∃ e ∈ E, e ∈ L := by
        intro L hL
        obtain ⟨hLA, hnot⟩ := Finset.mem_sdiff.mp hL
        simp only [Agood, Finset.mem_filter, hLA, true_and] at hnot
        obtain ⟨e, heL, heE⟩ := Finset.not_disjoint_iff.mp hnot
        exact ⟨e, heE, (Finset.mem_filter.mp heL).2⟩
      let pickE : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
        if h : L ∈ A \ Agood then (hex_e L h).choose else b₀
      have hle : (A \ Agood).card ≤ E.card := by
        refine Finset.card_le_card_of_injOn pickE ?_ ?_
        · intro L hL
          have hL' : L ∈ A \ Agood := Finset.mem_coe.mp hL
          simp only [pickE, dif_pos hL']
          exact Finset.mem_coe.mpr (hex_e L hL').choose_spec.1
        · intro L₁ hL₁ L₂ hL₂ heq
          have hL₁' : L₁ ∈ A \ Agood := Finset.mem_coe.mp hL₁
          have hL₂' : L₂ ∈ A \ Agood := Finset.mem_coe.mp hL₂
          simp only [pickE, dif_pos hL₁', dif_pos hL₂'] at heq
          set e := (hex_e L₁ hL₁').choose
          have heE : e ∈ E := (hex_e L₁ hL₁').choose_spec.1
          have he1 : e ∈ L₁ := (hex_e L₁ hL₁').choose_spec.2
          have he2 : e ∈ L₂ := heq ▸ (hex_e L₂ hL₂').choose_spec.2
          have hpe : p ≠ e := fun h =>
            (Finset.mem_filter.mp hpS₀).2 (h ▸ (Finset.mem_filter.mp heE).2)
          have h1 := OMA.R_Erdos101_erdos_101_R1.line_through
            (hAlines L₁ (Finset.mem_sdiff.mp hL₁').1).2
            (hAlines L₁ (Finset.mem_sdiff.mp hL₁').1).1 he1 hpe
          have h2 := OMA.R_Erdos101_erdos_101_R1.line_through
            (hAlines L₂ (Finset.mem_sdiff.mp hL₂').1).2
            (hAlines L₂ (Finset.mem_sdiff.mp hL₂').1).1 he2 hpe
          rw [← h1, h2]
      exact hle.trans hE_card
    have hother : ∀ L ∈ Agood, ∃ x ∈ S, x ∈ L ∧ x ≠ p := by
      intro L hL
      have hLA := (Finset.mem_filter.mp hL).1
      have h4 := OMA.R_Erdos101_erdos_101_R1.four_points (hAlines L hLA).2
      have hpM : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hpS, (hAlines L hLA).1⟩
      have h3 : ((S.filter (fun x => x ∈ L)).erase p).card = 3 := by
        rw [Finset.card_erase_of_mem hpM, h4]
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((S.filter (fun x => x ∈ L)).erase p).card)
      obtain ⟨hxne, hxf⟩ := Finset.mem_erase.mp hx
      exact ⟨x, (Finset.mem_filter.mp hxf).1, (Finset.mem_filter.mp hxf).2, hxne⟩
    let mapL : AffineSubspace ℝ ℝ² → AffineSubspace ℝ ℝ² := fun L =>
      if h : L ∈ Agood then line[ℝ, f p, f (hother L h).choose] else ⊥
    have hmap_inj : Set.InjOn mapL (Agood : Set (AffineSubspace ℝ ℝ²)) := by
      intro L₁ hL₁ L₂ hL₂ heq
      have hL₁' : L₁ ∈ Agood := Finset.mem_coe.mp hL₁
      have hL₂' : L₂ ∈ Agood := Finset.mem_coe.mp hL₂
      simp only [mapL, dif_pos hL₁', dif_pos hL₂'] at heq
      obtain ⟨hL₁A, hdisj₁⟩ := Finset.mem_filter.mp hL₁'
      obtain ⟨hL₂A, hdisj₂⟩ := Finset.mem_filter.mp hL₂'
      set x₁ := (hother L₁ hL₁').choose
      have hx₁ := (hother L₁ hL₁').choose_spec
      set x₂ := (hother L₂ hL₂').choose
      have hx₂ := (hother L₂ hL₂').choose_spec
      have hiff₂ := (hline_img L₂ (hAlines L₂ hL₂A).2 hdisj₂ p x₂ hpS hx₂.1
        (hAlines L₂ hL₂A).1 hx₂.2.1 hx₂.2.2.symm).2
      have hx₁S₀ : x₁ ∈ S₀ := Finset.mem_filter.mpr ⟨hx₁.1, fun hm =>
        Finset.disjoint_left.mp hdisj₁ (Finset.mem_filter.mpr ⟨hx₁.1, hx₁.2.1⟩)
          (Finset.mem_filter.mpr ⟨hx₁.1, hm⟩)⟩
      have hfx₁ : f x₁ ∈ line[ℝ, f p, f x₂] := by
        rw [← heq]; exact right_mem_affineSpan_pair ℝ (f p) (f x₁)
      have hx₁L₂ : x₁ ∈ L₂ := (hiff₂ x₁ hx₁S₀).mp hfx₁
      have h1 := OMA.R_Erdos101_erdos_101_R1.line_through (hAlines L₁ hL₁A).2
        (hAlines L₁ hL₁A).1 hx₁.2.1 hx₁.2.2.symm
      have h2 := OMA.R_Erdos101_erdos_101_R1.line_through (hAlines L₂ hL₂A).2
        (hAlines L₂ hL₂A).1 hx₁L₂ hx₁.2.2.symm
      rw [← h1, h2]
    refine ⟨Agood.image mapL, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hmap_inj]
      have hdiff : (A \ Agood).card + Agood.card = A.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A : Agood ⊆ A)
      have h1 : (A.card : ℝ) ≤ (Agood.card : ℝ) + 4 := by exact_mod_cast (by omega : A.card ≤ Agood.card + 4)
      have h2 : (U.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hU_le_S
      have h3 : 8 ≤ (S.card : ℝ) * τ := (div_le_iff₀ hτ).mp hnτ
      nlinarith
    · intro L' hL'
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
      simp only [mapL, dif_pos hL]
      obtain ⟨hLA, hdisj⟩ := Finset.mem_filter.mp hL
      set x := (hother L hL).choose
      have hx := (hother L hL).choose_spec
      exact ⟨left_mem_affineSpan_pair ℝ (f p) (f x),
        (hline_img L (hAlines L hLA).2 hdisj p x hpS hx.1
          (hAlines L hLA).1 hx.2.1 hx.2.2.symm).1⟩
  · exact Finset.image_subset_image hW₀S₀
  · rw [hV_card]
    have h1 : (W.card : ℝ) ≤ (W₀.card : ℝ) + 20 := by exact_mod_cast hW₀_card
    have h2 : (U.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hU_le_S
    have h3 : 40 ≤ (S.card : ℝ) * δ := (div_le_iff₀ hδ).mp hnδ
    nlinarith
  · -- Properties of every v = f w ∈ V
    intro v hv
    obtain ⟨w, hwW₀, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hwW, hw_notL, hw_notE⟩ := Finset.mem_filter.mp hwW₀
    have hwS : w ∈ S := hWS hwW
    have hwS₀ : w ∈ S₀ := hW₀S₀ hwW₀
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine le_antisymm (hfiber_le i (f w i)) ?_
      fin_cases i
      · have hLb₁ := (hBW b₁ hb₁B w hwW).2
        have h4 := OMA.R_Erdos101_erdos_101_R1.four_points hLb₁
        have hb₁M : b₁ ∈ S.filter (fun x => x ∈ line[ℝ, b₁, w]) :=
          Finset.mem_filter.mpr ⟨hb₁S, left_mem_affineSpan_pair ℝ b₁ w⟩
        let M := (S.filter (fun x => x ∈ line[ℝ, b₁, w])).erase b₁
        have hM3 : M.card = 3 := by rw [Finset.card_erase_of_mem hb₁M, h4]
        have hMS₀ : M ⊆ S₀ := by
          intro x hx
          obtain ⟨hxne, hxf⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxS, hxL⟩ := Finset.mem_filter.mp hxf
          refine Finset.mem_filter.mpr ⟨hxS, fun hm => hw_notL ?_⟩
          have h1 := OMA.R_Erdos101_erdos_101_R1.line_through hLb₁
            (left_mem_affineSpan_pair ℝ b₁ w) hxL hxne.symm
          have h2 : line[ℝ, b₁, x] = line[ℝ, b₀, b₁] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne
              (right_mem_affineSpan_pair ℝ b₀ b₁) hm hxne.symm
          rw [← h2, h1]
          exact right_mem_affineSpan_pair ℝ b₁ w
        have hMsub : M.image f ⊆ U.filter (fun u => u 0 = (f w) 0) := by
          intro u hu
          obtain ⟨x, hxM, rfl⟩ := Finset.mem_image.mp hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (hMS₀ hxM), ?_⟩
          obtain ⟨hxne, hxf⟩ := Finset.mem_erase.mp hxM
          obtain ⟨t, ht⟩ := mem_line_iff_exists_lineMap.mp (Finset.mem_filter.mp hxf).2
          have ht0 : t ≠ 0 := by
            intro h0
            rw [h0, AffineMap.lineMap_apply_zero] at ht
            exact hxne ht
          have hrel : ((1 : ℝ), x) = (1 - t) • ((1 : ℝ), b₁) + t • ((1 : ℝ), w) := by
            apply Prod.ext
            · change (1 : ℝ) = (1 - t) * 1 + t * 1; ring
            · rw [ht, AffineMap.lineMap_apply_module]; rfl
          have hφx : φ (1, x) = (t * (φ (1, w)).1,
              (1 - t) • WithLp.toLp 2 ![0, 1] + t • (φ (1, w)).2) := by
            rw [hrel, map_add, map_smul, map_smul, show φ (1, b₁) = (0, WithLp.toLp 2 ![0, 1]) from projEquiv_b₁ b₀ b₁ b₂ hdet]
            apply Prod.ext
            · change (1 - t) * 0 + t * (φ (1, w)).1 = t * (φ (1, w)).1; ring
            · rfl
          have htw : (φ (1, w)).1 ≠ 0 := hS₀_ok w hwS₀
          have h0_eq : ((φ (1, x)).2) 0 = t * ((φ (1, w)).2 0) := by
            rw [hφx]; simp
          have h1_eq : (φ (1, x)).1 = t * (φ (1, w)).1 := by rw [hφx]
          change (φ (1, x)).1⁻¹ * ((φ (1, x)).2 0) = (φ (1, w)).1⁻¹ * ((φ (1, w)).2 0)
          rw [h1_eq, h0_eq]
          field_simp [ht0, htw]
        calc
          3 = M.card := hM3.symm
          _ = (M.image f).card :=
            (Finset.card_image_of_injOn (hS₀_inj.mono (Finset.coe_subset.mpr hMS₀))).symm
          _ ≤ (U.filter (fun u => u 0 = (f w) 0)).card := Finset.card_le_card hMsub
      · have hLb₀ := (hBW b₀ hb₀B w hwW).2
        have h4 := OMA.R_Erdos101_erdos_101_R1.four_points hLb₀
        have hb₀M : b₀ ∈ S.filter (fun x => x ∈ line[ℝ, b₀, w]) :=
          Finset.mem_filter.mpr ⟨hb₀S, left_mem_affineSpan_pair ℝ b₀ w⟩
        let M := (S.filter (fun x => x ∈ line[ℝ, b₀, w])).erase b₀
        have hM3 : M.card = 3 := by rw [Finset.card_erase_of_mem hb₀M, h4]
        have hMS₀ : M ⊆ S₀ := by
          intro x hx
          obtain ⟨hxne, hxf⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxS, hxL⟩ := Finset.mem_filter.mp hxf
          refine Finset.mem_filter.mpr ⟨hxS, fun hm => hw_notL ?_⟩
          have h1 := OMA.R_Erdos101_erdos_101_R1.line_through hLb₀
            (left_mem_affineSpan_pair ℝ b₀ w) hxL hxne.symm
          have h2 : line[ℝ, b₀, x] = line[ℝ, b₀, b₁] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne
              (left_mem_affineSpan_pair ℝ b₀ b₁) hm hxne.symm
          rw [← h2, h1]
          exact right_mem_affineSpan_pair ℝ b₀ w
        have hMsub : M.image f ⊆ U.filter (fun u => u 1 = (f w) 1) := by
          intro u hu
          obtain ⟨x, hxM, rfl⟩ := Finset.mem_image.mp hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (hMS₀ hxM), ?_⟩
          obtain ⟨hxne, hxf⟩ := Finset.mem_erase.mp hxM
          obtain ⟨t, ht⟩ := mem_line_iff_exists_lineMap.mp (Finset.mem_filter.mp hxf).2
          have ht0 : t ≠ 0 := by
            intro h0
            rw [h0, AffineMap.lineMap_apply_zero] at ht
            exact hxne ht
          have hrel : ((1 : ℝ), x) = (1 - t) • ((1 : ℝ), b₀) + t • ((1 : ℝ), w) := by
            apply Prod.ext
            · change (1 : ℝ) = (1 - t) * 1 + t * 1; ring
            · rw [ht, AffineMap.lineMap_apply_module]; rfl
          have hφx : φ (1, x) = (t * (φ (1, w)).1,
              (1 - t) • WithLp.toLp 2 ![1, 0] + t • (φ (1, w)).2) := by
            rw [hrel, map_add, map_smul, map_smul, show φ (1, b₀) = (0, WithLp.toLp 2 ![1, 0]) from projEquiv_b₀ b₀ b₁ b₂ hdet]
            apply Prod.ext
            · change (1 - t) * 0 + t * (φ (1, w)).1 = t * (φ (1, w)).1; ring
            · rfl
          have htw : (φ (1, w)).1 ≠ 0 := hS₀_ok w hwS₀
          have h0_eq : ((φ (1, x)).2) 1 = t * ((φ (1, w)).2 1) := by
            rw [hφx]; simp
          have h1_eq : (φ (1, x)).1 = t * (φ (1, w)).1 := by rw [hφx]
          change (φ (1, x)).1⁻¹ * ((φ (1, x)).2 1) = (φ (1, w)).1⁻¹ * ((φ (1, w)).2 1)
          rw [h1_eq, h0_eq]
          field_simp [ht0, htw]
        calc
          3 = M.card := hM3.symm
          _ = (M.image f).card :=
            (Finset.card_image_of_injOn (hS₀_inj.mono (Finset.coe_subset.mpr hMS₀))).symm
          _ ≤ (U.filter (fun u => u 1 = (f w) 1)).card := Finset.card_le_card hMsub
    · intro h0
      have hb₂w := (hBW b₂ hb₂B w hwW).1
      have hb₂S₀ : b₂ ∈ S₀ := Finset.mem_filter.mpr ⟨hb₂S, hb₂L⟩
      exact hb₂w (hS₀_inj hb₂S₀ hwS₀ (by rw [hfb₂, h0]))
    · have hb₂w := hBW b₂ hb₂B w hwW
      have hdisj : Disjoint (S.filter (fun x => x ∈ line[ℝ, b₂, w])) E := by
        refine Finset.disjoint_left.mpr fun e heL heE => hw_notE e heE ?_
        have heb₂ : b₂ ≠ e := fun h => hb₂L (h ▸ (Finset.mem_filter.mp heE).2)
        have h1 := OMA.R_Erdos101_erdos_101_R1.line_through hb₂w.2
          (left_mem_affineSpan_pair ℝ b₂ w) (Finset.mem_filter.mp heL).2 heb₂
        rw [h1]
        exact right_mem_affineSpan_pair ℝ b₂ w
      have himg := (hline_img line[ℝ, b₂, w] hb₂w.2 hdisj b₂ w hb₂S hwS
        (left_mem_affineSpan_pair ℝ b₂ w)
        (right_mem_affineSpan_pair ℝ b₂ w) hb₂w.1).1
      rwa [hfb₂] at himg
