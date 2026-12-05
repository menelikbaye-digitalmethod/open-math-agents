import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Reusable geometry & algebraic-curve lemmas for Wave-6A Erdos101 Targets 1, 2, 3
-/

namespace Scratch101W6A1

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial BigOperators

private lemma line_eq_of_mem_of_ne {p q r : ℝ²} (_hpq : p ≠ q) (hpr : p ≠ r)
    (hr : r ∈ line[ℝ, p, q]) : line[ℝ, p, q] = line[ℝ, p, r] :=
  (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) hr hpr).symm

private lemma exists_lineMap_of_mem_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, r = (1 - t) • p + t • q := by
  have hmem : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair] at hmem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨-s, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub] at hs
  have h1 : r = p + s • (p - q) := by rw [hs]; abel
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma mem_line_of_bary {p q r : ℝ²} {t : ℝ} (hr : r = (1 - t) • p + t • q) :
    r ∈ line[ℝ, p, q] := by
  have heq : AffineMap.lineMap p q t = r := by
    rw [hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  exact heq ▸ AffineMap.lineMap_mem_affineSpan_pair t p q

private lemma bary_from_line_x {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q])
    (hpq : p 0 ≠ q 0) (hpr : p 0 ≠ r 0) (hqr : q 0 ≠ r 0) :
    ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ r = (1 - t) • p + t • q ∧
      t = (r 0 - p 0) / (q 0 - p 0) := by
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hr
  have hx : r 0 = (1 - t) * p 0 + t * q 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin
    simpa using this
  have hden : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  have ht_eq : t = (r 0 - p 0) / (q 0 - p 0) := by
    rw [eq_div_iff hden]; linarith
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; simp at hx; exact hpr hx.symm
  have ht1 : t ≠ 1 := by
    intro h1; subst h1; simp at hx; exact hqr hx.symm
  exact ⟨t, ht0, ht1, hlin, ht_eq⟩

private lemma slope_det_of_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    (r 1 - p 1) * (q 0 - p 0) = (q 1 - p 1) * (r 0 - p 0) := by
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hr
  have hx : r 0 = (1 - t) * p 0 + t * q 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin; simpa using this
  have hy : r 1 = (1 - t) * p 1 + t * q 1 := by
    have := congrArg (fun v : ℝ² => v 1) hlin; simpa using this
  rw [hx, hy]; ring

-- ============================================================================
-- Target 1: Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1.H2 (.R2, .R3)
-- ============================================================================
theorem t1_card_union3 :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]

theorem t1_distinct_and_line :
    ∀ T' : Finset (ℝ² × ℝ² × ℝ²),
      (∀ e ∈ T', e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
        e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0) →
      ∀ e ∈ T', e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, e.1, e.2.1] = line[ℝ, e.1, e.2.2] := by
  intro T' hT e he
  obtain ⟨hmem, h12, h13, h23⟩ := hT e he
  have hne12 : e.1 ≠ e.2.1 := fun h => h12 (congrArg (fun v : ℝ² => v 0) h)
  have hne13 : e.1 ≠ e.2.2 := fun h => h13 (congrArg (fun v : ℝ² => v 0) h)
  have hne23 : e.2.1 ≠ e.2.2 := fun h => h23 (congrArg (fun v : ℝ² => v 0) h)
  exact ⟨hne12, hne13, hne23, line_eq_of_mem_of_ne hne12 hne13 hmem⟩

theorem t1_bary_param :
    ∀ T' : Finset (ℝ² × ℝ² × ℝ²),
      (∀ e ∈ T', e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
        e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0) →
      ∀ e ∈ T', ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧
        e.2.2 = (1 - t) • e.1 + t • e.2.1 ∧
        t = (e.2.2 0 - e.1 0) / (e.2.1 0 - e.1 0) := by
  intro T' hT e he
  obtain ⟨hmem, h12, h13, h23⟩ := hT e he
  exact bary_from_line_x hmem h12 h13 h23

theorem t1_pair_card_cap :
    ∀ W1 W2 W3 : Finset ℝ², ∀ T' : Finset (ℝ² × ℝ² × ℝ²),
      (∀ e ∈ T', e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
        e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0) →
      (T' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
      T'.card ≤ W1.card * W2.card ∧ T'.card ≤ W1.card * W3.card ∧ T'.card ≤ W2.card * W3.card := by
  intro W1 W2 W3 T' hT hinj
  have h12 : T'.card ≤ W1.card * W2.card := by
    calc T'.card = (T'.image (fun e => (e.1, e.2.1))).card := (Finset.card_image_of_injOn (fun a ha b hb hab => by
          simp only [Prod.mk.injEq] at hab
          exact hinj ha hb (by dsimp only; rw [hab.1, hab.2]))).symm
      _ ≤ (W1 ×ˢ W2).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.1⟩
      _ = W1.card * W2.card := Finset.card_product W1 W2
  have h13 : T'.card ≤ W1.card * W3.card := by
    calc T'.card = (T'.image (fun e => (e.1, e.2.2))).card := (Finset.card_image_of_injOn (fun a ha b hb hab => by
          simp only [Prod.mk.injEq] at hab
          have ha' := hT a (Finset.mem_coe.mp ha)
          have hb' := hT b (Finset.mem_coe.mp hb)
          have hLa := line_eq_of_mem_of_ne (fun h => ha'.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h))
            (fun h => ha'.2.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h)) ha'.2.2.2.1
          have hLb := line_eq_of_mem_of_ne (fun h => hb'.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h))
            (fun h => hb'.2.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h)) hb'.2.2.2.1
          exact hinj ha hb (by dsimp only; rw [hLa, hLb, hab.1, hab.2]))).symm
      _ ≤ (W1 ×ˢ W3).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.2.1⟩
      _ = W1.card * W3.card := Finset.card_product W1 W3
  have h23 : T'.card ≤ W2.card * W3.card := by
    calc T'.card = (T'.image (fun e => (e.2.1, e.2.2))).card := (Finset.card_image_of_injOn (fun a ha b hb hab => by
          simp only [Prod.mk.injEq] at hab
          have ha' := hT a (Finset.mem_coe.mp ha)
          have hb' := hT b (Finset.mem_coe.mp hb)
          have hLa : line[ℝ, a.1, a.2.1] = line[ℝ, a.2.1, a.2.2] := by
            rw [Set.pair_comm]
            exact line_eq_of_mem_of_ne (fun h => ha'.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h.symm))
              (fun h => ha'.2.2.2.2.2.2 (congrArg (fun v : ℝ² => v 0) h)) (by rw [Set.pair_comm]; exact ha'.2.2.2.1)
          have hLb : line[ℝ, b.1, b.2.1] = line[ℝ, b.2.1, b.2.2] := by
            rw [Set.pair_comm]
            exact line_eq_of_mem_of_ne (fun h => hb'.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h.symm))
              (fun h => hb'.2.2.2.2.2.2 (congrArg (fun v : ℝ² => v 0) h)) (by rw [Set.pair_comm]; exact hb'.2.2.2.1)
          exact hinj ha hb (by dsimp only; rw [hLa, hLb, hab.1, hab.2]))).symm
      _ ≤ (W2 ×ˢ W3).card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨(hT e he).2.1, (hT e he).2.2.1⟩
      _ = W2.card * W3.card := Finset.card_product W2 W3
  exact ⟨h12, h13, h23⟩

theorem t1_star_degree_bound :
    ∀ W1 W2 W3 : Finset ℝ², ∀ T' : Finset (ℝ² × ℝ² × ℝ²),
      (∀ e ∈ T', e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
        e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0) →
      (T' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
      ∀ p ∈ W1, (T'.filter (fun e => e.1 = p)).card ≤ W2.card ∧
        (T'.filter (fun e => e.1 = p)).card ≤ W3.card := by
  intro W1 W2 W3 T' hT hinj p _
  let Fp := T'.filter (fun e => e.1 = p)
  have h1 : Fp.card ≤ W2.card := by
    calc Fp.card = (Fp.image (fun e => e.2.1)).card := (Finset.card_image_of_injOn (fun a ha b hb hab => by
          obtain ⟨haT, hap⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          obtain ⟨hbT, hbp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          exact hinj haT hbT (by dsimp only; rw [hap, hbp, hab]))).symm
      _ ≤ W2.card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (hT e (Finset.mem_filter.mp he).1).2.1
  have h2 : Fp.card ≤ W3.card := by
    calc Fp.card = (Fp.image (fun e => e.2.2)).card := (Finset.card_image_of_injOn (fun a ha b hb hab => by
          obtain ⟨haT, hap⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          obtain ⟨hbT, hbp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          have ha' := hT a haT; have hb' := hT b hbT
          have hLa := line_eq_of_mem_of_ne (fun h => ha'.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h))
            (fun h => ha'.2.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h)) ha'.2.2.2.1
          have hLb := line_eq_of_mem_of_ne (fun h => hb'.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h))
            (fun h => hb'.2.2.2.2.2.1 (congrArg (fun v : ℝ² => v 0) h)) hb'.2.2.2.1
          exact hinj haT hbT (by dsimp only; rw [hLa, hLb, hap, hbp, hab]))).symm
      _ ≤ W3.card := Finset.card_le_card fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (hT e (Finset.mem_filter.mp he).1).2.2.1
  exact ⟨h1, h2⟩

theorem t1_slope_formula :
    ∀ T' : Finset (ℝ² × ℝ² × ℝ²),
      (∀ e ∈ T', e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
      ∀ e ∈ T', (e.2.2 1 - e.1 1) * (e.2.1 0 - e.1 0) =
        (e.2.1 1 - e.1 1) * (e.2.2 0 - e.1 0) :=
  fun _ hT e he => slope_det_of_line (hT e he)

-- ============================================================================
-- Target 2: Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2 (.R1, .R2, .R3)
-- ============================================================================
private lemma mem_line_of_collinear_triple {p q r : ℝ²} (hpq : p ≠ q)
    (hcol : Collinear ℝ ({p, q, r} : Set ℝ²)) : r ∈ line[ℝ, p, q] := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨t₁, ht₁⟩ := hv p (by simp)
  obtain ⟨t₂, ht₂⟩ := hv q (by simp)
  obtain ⟨t₃, ht₃⟩ := hv r (by simp)
  have hne : t₂ ≠ t₁ := by
    intro h; subst h; exact hpq (ht₁.trans ht₂.symm)
  have hr_eq : r = (1 - (t₃ - t₁) / (t₂ - t₁)) • p + ((t₃ - t₁) / (t₂ - t₁)) • q := by
    rw [ht₁, ht₂, ht₃, vadd_eq_add, vadd_eq_add, vadd_eq_add, smul_add, smul_add, smul_smul, smul_smul]
    have hden : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne
    have h1 : (1 - (t₃ - t₁) / (t₂ - t₁)) * t₁ + (t₃ - t₁) / (t₂ - t₁) * t₂ = t₃ := by
      field_simp [hden]; ring
    have h2 : (1 - (t₃ - t₁) / (t₂ - t₁)) + (t₃ - t₁) / (t₂ - t₁) = 1 := by ring
    calc t₃ • v + p₀ = ((1 - (t₃ - t₁) / (t₂ - t₁)) * t₁ + (t₃ - t₁) / (t₂ - t₁) * t₂) • v +
            ((1 - (t₃ - t₁) / (t₂ - t₁)) + (t₃ - t₁) / (t₂ - t₁)) • p₀ := by rw [h1, h2, one_smul]
      _ = ((1 - (t₃ - t₁) / (t₂ - t₁)) * t₁) • v + (1 - (t₃ - t₁) / (t₂ - t₁)) • p₀ +
          (((t₃ - t₁) / (t₂ - t₁) * t₂) • v + ((t₃ - t₁) / (t₂ - t₁)) • p₀) := by
          rw [add_smul, add_smul]; abel
  exact mem_line_of_bary hr_eq

theorem t2_curve_distinct_pts :
    ∀ S : Finset ℝ², ∀ F : MvPolynomial (Fin 2) ℝ,
      (∀ p ∈ S, eval (fun i => p i) F = 0) →
      ∀ T' : Finset (S × S × S),
        (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0) →
        ∀ t ∈ T', (t.1 : ℝ²) ≠ t.2.1 ∧ (t.1 : ℝ²) ≠ t.2.2 ∧ (t.2.1 : ℝ²) ≠ t.2.2 ∧
          eval (fun i => (t.1 : ℝ²) i) F = 0 ∧
          eval (fun i => (t.2.1 : ℝ²) i) F = 0 ∧
          eval (fun i => (t.2.2 : ℝ²) i) F = 0 := by
  intro S F hF T' hT t ht
  obtain ⟨h12, h13, h23⟩ := hT t ht
  exact ⟨fun h => h12 (congrArg (fun v : ℝ² => v 0) h),
    fun h => h13 (congrArg (fun v : ℝ² => v 0) h),
    fun h => h23 (congrArg (fun v : ℝ² => v 0) h),
    hF _ t.1.2, hF _ t.2.1.2, hF _ t.2.2.2⟩

theorem t2_curve_bary_x :
    ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
      (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
        (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
        Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
      ∀ t ∈ T', ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧
        (t.2.2 : ℝ²) = (1 - r) • (t.1 : ℝ²) + r • (t.2.1 : ℝ²) ∧
        r = ((t.2.2 : ℝ²) 0 - (t.1 : ℝ²) 0) / ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) := by
  intro S T' hT t ht
  obtain ⟨h12, h13, h23, hcol⟩ := hT t ht
  have hmem := mem_line_of_collinear_triple (fun h => h12 (congrArg (fun v : ℝ² => v 0) h)) hcol
  exact bary_from_line_x hmem h12 h13 h23

theorem t2_curve_slope_det :
    ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
      (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧
        Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
      ∀ t ∈ T', ((t.2.2 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.1 : ℝ²) 0 - (t.1 : ℝ²) 0) =
        ((t.2.1 : ℝ²) 1 - (t.1 : ℝ²) 1) * ((t.2.2 : ℝ²) 0 - (t.1 : ℝ²) 0) := by
  intro S T' hT t ht
  obtain ⟨h12, hcol⟩ := hT t ht
  exact slope_det_of_line (mem_line_of_collinear_triple (fun h => h12 (congrArg (fun v : ℝ² => v 0) h)) hcol)

theorem t2_curve_line_inj_pairs :
    ∀ n : ℕ, ∀ S : Finset ℝ², S.card ≤ n →
      ∀ T' : Finset (S × S × S),
        (T' : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
        T'.card ≤ S.card * S.card ∧ T'.card ≤ n ^ 2 := by
  intro n S hSn T' hinj
  have h1 : T'.card ≤ S.card * S.card := by
    calc T'.card = (T'.image (fun t => ((t.1 : ℝ²), (t.2.1 : ℝ²)))).card :=
          (Finset.card_image_of_injOn fun a ha b hb hab => by
            simp only [Prod.mk.injEq] at hab
            exact hinj ha hb (by dsimp only; rw [hab.1, hab.2])).symm
      _ ≤ (S ×ˢ S).card := Finset.card_le_card fun x hx => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_product.mpr ⟨t.1.2, t.2.1.2⟩
      _ = S.card * S.card := Finset.card_product S S
  exact ⟨h1, by rw [sq]; exact le_trans h1 (Nat.mul_le_mul hSn hSn)⟩

theorem t2_curve_x_inj_line :
    ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
      (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
        Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
      ∀ t ∈ T', (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] ∧
        line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = line[ℝ, (t.1 : ℝ²), (t.2.2 : ℝ²)] := by
  intro S T' hT t ht
  obtain ⟨h12, h13, hcol⟩ := hT t ht
  have hne12 : (t.1 : ℝ²) ≠ t.2.1 := fun h => h12 (congrArg (fun v : ℝ² => v 0) h)
  have hne13 : (t.1 : ℝ²) ≠ t.2.2 := fun h => h13 (congrArg (fun v : ℝ² => v 0) h)
  have hmem := mem_line_of_collinear_triple hne12 hcol
  exact ⟨hmem, line_eq_of_mem_of_ne hne12 hne13 hmem⟩

theorem t2_curve_star_cap :
    ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
      (T' : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
      ∀ p : S, (T'.filter (fun t => t.1 = p)).card ≤ S.card := by
  intro S T' hinj p
  let Fp := T'.filter (fun t => t.1 = p)
  calc Fp.card = (Fp.image (fun t => (t.2.1 : ℝ²))).card := (Finset.card_image_of_injOn fun a ha b hb hab => by
        obtain ⟨haT, hap⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        obtain ⟨hbT, hbp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        exact hinj haT hbT (by dsimp only; rw [hap, hbp, hab])).symm
    _ ≤ S.card := Finset.card_le_card fun x hx => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
        exact t.2.1.2

theorem t2_curve_nonempty_large :
    ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℝ²,
      ∀ T' : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T'.card →
      T'.Nonempty ∧ 1 ≤ S.card := by
  intro δ hδ n hn S T' hcard
  have hpos : (0 : ℝ) < T'.card := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨⟨t, ht⟩, Finset.card_pos.mpr ⟨(t.1 : ℝ²), t.1.2⟩⟩

theorem t2_curve_pderiv_ne_zero :
    ∀ S : Finset ℝ², ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F →
      ∀ T' : Finset (S × S × S), T'.Nonempty →
      (∀ t ∈ T', eval (fun i => (t.1 : ℝ²) i) (pderiv 1 F) ≠ 0) →
      F ≠ 0 ∧ pderiv 1 F ≠ 0 := by
  intro S F hF T' ⟨t, ht⟩ hpd
  refine ⟨hF.ne_zero, fun h0 => ?_⟩
  have := hpd t ht
  rw [h0, map_zero] at this
  exact this rfl

theorem t2_curve_deg_pderiv :
    ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 1 F).totalDegree ≤ F.totalDegree := by
  intro F
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : MvPolynomial.coeff (s + Finsupp.single 1 1) F ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  have hmem : s + Finsupp.single 1 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (s + Finsupp.single 1 1).sum (fun _ e => e) ≤ F.totalDegree :=
    Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single 1 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

-- ============================================================================
-- Target 3: Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2 (.R1, .R2, .R3)
-- ============================================================================
private lemma four_card_on_line {S : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, hnc⟩ := hL
  have hset : ((S.filter (fun p => p ∈ line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset, hnc]

theorem t3_nv_line_four_pts :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 :=
  fun _ _ _ hA L hL => four_card_on_line (hA L hL)

theorem t3_nv_line_x_inj :
    ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      ∀ L ∈ A, Set.InjOn (fun p : ℝ² => p 0) ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
  intro S A hA L hL p hp q hq hpq
  obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
  obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
  by_contra hne
  exact hA L hL p hpS q hqS hpL hqL hne hpq

theorem t3_nv_line_pair_unique :
    ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
        ((S.filter (fun p => p ∈ L₁)) ∩ (S.filter (fun p => p ∈ L₂))).card ≤ 1 := by
  intro S A hA L₁ hL₁ L₂ hL₂ hne
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hx1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
  have hx2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have hy1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
  have hy2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  obtain ⟨⟨a₁, _, b₁, _, _, rfl⟩, _⟩ := hA L₁ hL₁
  obtain ⟨⟨a₂, _, b₂, _, _, rfl⟩, _⟩ := hA L₂ hL₂
  have heq1 : line[ℝ, x, y] = line[ℝ, a₁, b₁] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx1 hy1 hxy
  have heq2 : line[ℝ, x, y] = line[ℝ, a₂, b₂] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx2 hy2 hxy
  exact hne (heq1.symm.trans heq2)

theorem t3_nv_incidence_count :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 * A.card := by
  intro S _ A hA
  rw [Finset.sum_congr rfl fun L hL => four_card_on_line (hA L hL), Finset.sum_const, smul_eq_mul, mul_comm]

theorem t3_nv_line_upper_bound :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        12 * A.card ≤ S.card * (S.card - 1) := by
  intro S _ A hA
  let P := S.offDiag
  have hPcard : P.card = S.card * S.card - S.card := S.offDiag_card
  have hPeq : P.card = S.card * (S.card - 1) := by
    rw [hPcard, Nat.mul_sub_left_distrib, mul_one]
  let f : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint f := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (f L₁) (f L₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨hx1a, hx1b, hxy⟩ := Finset.mem_offDiag.mp hx1
    obtain ⟨hx2a, hx2b, _⟩ := Finset.mem_offDiag.mp hx2
    have hle1 := t3_nv_line_pair_unique S A hA L₁ (Finset.mem_coe.mp hL₁) L₂ (Finset.mem_coe.mp hL₂) hne
    have h2 : ({x.1, x.2} : Finset ℝ²) ⊆ (S.filter (fun p => p ∈ L₁)) ∩ (S.filter (fun p => p ∈ L₂)) := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨hx1a, hx2a⟩
      · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hx1b, hx2b⟩
    have hc2 : ({x.1, x.2} : Finset ℝ²).card = 2 := Finset.card_pair hxy
    have := le_trans (le_of_eq hc2.symm) (le_trans (Finset.card_le_card h2) hle1)
    omega
  have hsub : A.biUnion f ⊆ P := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hxL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
  have hsum : (A.biUnion f).card = ∑ L ∈ A, (f L).card := Finset.card_biUnion hdisj
  have h12 : ∑ L ∈ A, (f L).card = 12 * A.card := by
    have heach : ∀ L ∈ A, (f L).card = 12 := fun L hL => by
      dsimp only [f]
      rw [Finset.offDiag_card, four_card_on_line (hA L hL)]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hPeq, ← h12, ← hsum]
  exact Finset.card_le_card hsub

theorem t3_nv_star_cap :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card := by
  intro S _ A hA p hpS
  let Ap := A.filter (fun L => p ∈ L)
  let g : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint g := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (g L₁) (g L₂)
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
    obtain ⟨hL₁A, hpL₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)
    obtain ⟨hL₂A, hpL₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)
    have hle1 := t3_nv_line_pair_unique S A hA L₁ hL₁A L₂ hL₂A hne
    have hsub2 : ({p, q} : Finset ℝ²) ⊆ (S.filter (fun x => x ∈ L₁)) ∩ (S.filter (fun x => x ∈ L₂)) := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hpL₁⟩, Finset.mem_filter.mpr ⟨hpS, hpL₂⟩⟩
      · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hq1', hq2'⟩
    have hc2 : ({p, q} : Finset ℝ²).card = 2 := Finset.card_pair hqp.symm
    have := le_trans (le_of_eq hc2.symm) (le_trans (Finset.card_le_card hsub2) hle1)
    omega
  have hsub : Ap.biUnion g ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqS).1⟩
  have heach : ∀ L ∈ Ap, (g L).card = 3 := fun L hL => by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    dsimp only [g]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpS, hpL⟩), four_card_on_line (hA L hLA)]
  have hsum : (Ap.biUnion g).card = 3 * Ap.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : (Ap.biUnion g).card ≤ (S.erase p).card := Finset.card_le_card hsub
  rw [hsum, Finset.card_erase_of_mem hpS] at hle
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
  dsimp only [Ap] at hle
  omega

theorem t3_nv_linear_graph :
    ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      ∀ L ∈ A, ∃ m b : ℝ, ∀ p ∈ S, p ∈ L → p 1 = m * p 0 + b := by
  intro S A hA L hL
  obtain ⟨hL4, hnv⟩ := hA L hL
  obtain ⟨⟨a, haS, b, hbS, hab, rfl⟩, _⟩ := hL4
  have hab0 : a 0 ≠ b 0 := hnv a haS b hbS (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b) hab
  let m := (b 1 - a 1) / (b 0 - a 0)
  let c := a 1 - m * a 0
  refine ⟨m, c, fun p _ hpL => ?_⟩
  have hdet := slope_det_of_line hpL
  have hden : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab0.symm
  dsimp only [m, c]
  field_simp [hden] at hdet ⊢
  linarith

theorem t3_nv_slope_distinct_at_pt :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
        ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
          ∀ m₁ b₁ m₂ b₂ : ℝ,
            (∀ p ∈ S, p ∈ L₁ → p 1 = m₁ * p 0 + b₁) →
            (∀ p ∈ S, p ∈ L₂ → p 1 = m₂ * p 0 + b₂) →
            ∀ p ∈ S, p ∈ L₁ → p ∈ L₂ → m₁ ≠ m₂ := by
  intro S _ A hA L₁ hL₁ L₂ hL₂ hne m₁ b₁ m₂ b₂ hm₁ hm₂ p hpS hp1 hp2 hm
  subst hm
  have hb : b₁ = b₂ := by
    have e1 := hm₁ p hpS hp1; have e2 := hm₂ p hpS hp2; linarith
  have hcard1 := four_card_on_line (hA L₁ hL₁).1
  have hex : ∃ q ∈ S.filter (fun x => x ∈ L₁), q ≠ p := by
    have hgt : 1 < (S.filter (fun x => x ∈ L₁)).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    by_cases hxp : x = p
    · exact ⟨y, hy, fun hyp => hxy (hxp.trans hyp.symm)⟩
    · exact ⟨x, hx, hxp⟩
  obtain ⟨q, hqF, hqp⟩ := hex
  obtain ⟨hqS, hq1⟩ := Finset.mem_filter.mp hqF
  obtain ⟨hL₂4, hnv₂⟩ := hA L₂ hL₂
  obtain ⟨⟨a₂, ha₂S, b₂', hb₂S, hab₂, hL₂eq⟩, _⟩ := hL₂4
  have hq2 : q ∈ L₂ := by
    rw [← hL₂eq]
    have ha₂0 : a₂ 0 ≠ b₂' 0 := hnv₂ a₂ ha₂S b₂' hb₂S
      (by rw [← hL₂eq]; exact left_mem_affineSpan_pair ℝ a₂ b₂')
      (by rw [← hL₂eq]; exact right_mem_affineSpan_pair ℝ a₂ b₂') hab₂
    have hden : b₂' 0 - a₂ 0 ≠ 0 := sub_ne_zero.mpr ha₂0.symm
    have ha₂y := hm₂ a₂ ha₂S (by rw [← hL₂eq]; exact left_mem_affineSpan_pair ℝ a₂ b₂')
    have hb₂y := hm₂ b₂' hb₂S (by rw [← hL₂eq]; exact right_mem_affineSpan_pair ℝ a₂ b₂')
    have hqy : q 1 = m₁ * q 0 + b₂ := by rw [← hb]; exact hm₁ q hqS hq1
    apply mem_line_of_bary (t := (q 0 - a₂ 0) / (b₂' 0 - a₂ 0))
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change q 0 = (1 - (q 0 - a₂ 0) / (b₂' 0 - a₂ 0)) * a₂ 0 + (q 0 - a₂ 0) / (b₂' 0 - a₂ 0) * b₂' 0
      field_simp [hden]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change q 1 = (1 - (q 0 - a₂ 0) / (b₂' 0 - a₂ 0)) * a₂ 1 + (q 0 - a₂ 0) / (b₂' 0 - a₂ 0) * b₂' 1
      rw [hqy, ha₂y, hb₂y]; field_simp [hden]; ring
  have hle1 := t3_nv_line_pair_unique S A (fun L hL => (hA L hL).1) L₁ hL₁ L₂ hL₂ hne
  have hsub2 : ({p, q} : Finset ℝ²) ⊆ (S.filter (fun x => x ∈ L₁)) ∩ (S.filter (fun x => x ∈ L₂)) := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hp1⟩, Finset.mem_filter.mpr ⟨hpS, hp2⟩⟩
    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hqF, Finset.mem_filter.mpr ⟨hqS, hq2⟩⟩
  have hc2 : ({p, q} : Finset ℝ²).card = 2 := Finset.card_pair hqp.symm
  have := le_trans (le_of_eq hc2.symm) (le_trans (Finset.card_le_card hsub2) hle1)
  omega

theorem t3_nv_four_ordered_x :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
        ∀ L ∈ A, ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, ∃ p₄ ∈ S,
          p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
          p₁ 0 < p₂ 0 ∧ p₂ 0 < p₃ 0 ∧ p₃ 0 < p₄ 0 := by
  intro S _ A hA L hL
  let F := S.filter (fun p => p ∈ L)
  have hcard : F.card = 4 := four_card_on_line (hA L hL).1
  have hinj : Set.InjOn (fun p : ℝ² => p 0) (F : Set ℝ²) :=
    t3_nv_line_x_inj S A (fun M hM => (hA M hM).2) L hL
  let xs := F.image (fun p : ℝ² => p 0)
  have hxcard : xs.card = 4 := by rw [Finset.card_image_of_injOn hinj, hcard]
  let l := xs.sort (· ≤ ·)
  have hlen : l.length = 4 := by rw [Finset.length_sort, hxcard]
  have hsorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort xs (· ≤ ·)
  have hnodup : l.Nodup := Finset.sort_nodup xs (· ≤ ·)
  have hlt : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] := by
    rw [List.pairwise_iff_getElem] at hsorted
    rw [List.nodup_iff_injective_getElem] at hnodup
    intro i j hi hj hij
    refine lt_of_le_of_ne (hsorted i j hi hj hij) fun heq => ?_
    have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ := hnodup heq
    exact Nat.ne_of_lt hij (Fin.mk.inj hfin)
  have hmem : ∀ i (hi : i < l.length), ∃ p ∈ F, p 0 = l[i] := fun i hi => by
    have hx : l[i] ∈ xs := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    exact Finset.mem_image.mp hx
  obtain ⟨p₁, hp₁, h1⟩ := hmem 0 (by omega)
  obtain ⟨p₂, hp₂, h2⟩ := hmem 1 (by omega)
  obtain ⟨p₃, hp₃, h3⟩ := hmem 2 (by omega)
  obtain ⟨p₄, hp₄, h4⟩ := hmem 3 (by omega)
  have h12 : l[0]'(by omega) < l[1]'(by omega) := hlt 0 1 (by omega) (by omega) (by omega)
  have h23 : l[1]'(by omega) < l[2]'(by omega) := hlt 1 2 (by omega) (by omega) (by omega)
  have h34 : l[2]'(by omega) < l[3]'(by omega) := hlt 2 3 (by omega) (by omega) (by omega)
  obtain ⟨hp₁S, hp₁L⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hp₂S, hp₂L⟩ := Finset.mem_filter.mp hp₂
  obtain ⟨hp₃S, hp₃L⟩ := Finset.mem_filter.mp hp₃
  obtain ⟨hp₄S, hp₄L⟩ := Finset.mem_filter.mp hp₄
  exact ⟨p₁, hp₁S, p₂, hp₂S, p₃, hp₃S, p₄, hp₄S, hp₁L, hp₂L, hp₃L, hp₄L,
    h1.symm ▸ h2.symm ▸ h12, h2.symm ▸ h3.symm ▸ h23, h3.symm ▸ h4.symm ▸ h34⟩

end Scratch101W6A1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3.H3 := Scratch101W6A1.t2_curve_deg_pderiv
