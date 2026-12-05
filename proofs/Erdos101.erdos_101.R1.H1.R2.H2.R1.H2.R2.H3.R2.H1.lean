import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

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

theorem t1_card_union3 :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]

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

private lemma four_card_on_line {S : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, hnc⟩ := hL
  have hset : ((S.filter (fun p => p ∈ line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset, hnc]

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

end Scratch101W6A1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R2.H1 := Scratch101W6A1.t1_card_union3
