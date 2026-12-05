import OMAReductions.R_Erdos101_erdos_101_R22_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R22.H2.R4.H1
-- Each line through two points p, q of S is, in sheared coordinates, the graph y = m x + b with
-- (m, b) = sigma(p, q) (shear_mem_line_iff_graph). The map psi sending (m, b) to the line through the
-- graph points with sheared abscissas 0 and 1 is injective and psi (sigma (p, q)) = line[p, q], so the
-- k-point lines of S are in bijection with L_k = sigma of the pairs spanning a k-point line. The
-- points of P on the graph of sigma (p, q) are the images of the points of S on line[p, q]; five
-- points of S on one graph would be collinear.

namespace A9Erdos101Transfer

open EuclideanGeometry

noncomputable def pt (c m b u : ℝ) : ℝ² := !₂[u - c * (m * u + b), m * u + b]

lemma pt0 (c m b u : ℝ) : pt c m b u 0 = u - c * (m * u + b) := by simp [pt]

lemma pt1 (c m b u : ℝ) : pt c m b u 1 = m * u + b := by simp [pt]

lemma lineMap_pt (c m b t : ℝ) :
    AffineMap.lineMap (pt c m b 0) (pt c m b 1) t = pt c m b t := by
  ext i
  fin_cases i
  · simp [AffineMap.lineMap_apply, pt0]
    ring
  · simp [AffineMap.lineMap_apply, pt1]
    ring

lemma graph_iff (c m b : ℝ) (x : ℝ²) :
    x ∈ line[ℝ, pt c m b 0, pt c m b 1] ↔ x 1 = m * (x 0 + c * x 1) + b := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp_rw [lineMap_pt]
  constructor
  · rintro ⟨t, rfl⟩
    rw [pt0, pt1]
    ring
  · intro h
    refine ⟨x 0 + c * x 1, ?_⟩
    ext i
    fin_cases i
    · show pt c m b (x 0 + c * x 1) 0 = x 0
      rw [pt0, ← h]
      ring
    · show pt c m b (x 0 + c * x 1) 1 = x 1
      rw [pt1, ← h]

noncomputable def psi (c : ℝ) (l : ℝ × ℝ) : AffineSubspace ℝ ℝ² :=
  line[ℝ, pt c l.1 l.2 0, pt c l.1 l.2 1]

noncomputable def sigma (c : ℝ) (pq : ℝ² × ℝ²) : ℝ × ℝ :=
  ((pq.2 1 - pq.1 1) / ((pq.2 0 + c * pq.2 1) - (pq.1 0 + c * pq.1 1)),
    pq.1 1 - (pq.2 1 - pq.1 1) / ((pq.2 0 + c * pq.2 1) - (pq.1 0 + c * pq.1 1)) *
      (pq.1 0 + c * pq.1 1))

lemma psi_inj (c : ℝ) : Function.Injective (psi c) := by
  intro l l' h
  have h0 : pt c l.1 l.2 0 ∈ psi c l' := h ▸ left_mem_affineSpan_pair ℝ _ _
  have h1 : pt c l.1 l.2 1 ∈ psi c l' := h ▸ right_mem_affineSpan_pair ℝ _ _
  rw [psi, graph_iff, pt0, pt1] at h0 h1
  have e0 : l.2 = l'.2 := by
    ring_nf at h0
    linarith
  have e1 : l.1 = l'.1 := by
    ring_nf at h1
    linarith
  exact Prod.ext e1 e0

lemma mem_line_iff (c : ℝ) {p q : ℝ²} (habsc : p 0 + c * p 1 ≠ q 0 + c * q 1) (x : ℝ²) :
    x ∈ line[ℝ, p, q] ↔ x 1 = (sigma c (p, q)).1 * (x 0 + c * x 1) + (sigma c (p, q)).2 :=
  OMA.R_Erdos101_erdos_101_R22_H2_R4.shear_mem_line_iff_graph habsc

lemma psi_sigma (c : ℝ) {p q : ℝ²} (habsc : p 0 + c * p 1 ≠ q 0 + c * q 1) :
    psi c (sigma c (p, q)) = line[ℝ, p, q] := by
  apply SetLike.ext
  intro x
  rw [psi, graph_iff, mem_line_iff c habsc]

end A9Erdos101Transfer

open EuclideanGeometry A9Erdos101Transfer in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R4.H1 := by
  intro S c hS hinj P
  let Lk : ℕ → Finset (ℝ × ℝ) := fun k =>
    ((S.offDiag).filter (fun pq => (S.filter (fun x => x ∈ line[ℝ, pq.1, pq.2])).card = k)).image
      (sigma c)
  have hPcard : ∀ m b : ℝ, (P.filter (fun u => u.2 = m * u.1 + b)).card =
      (S.filter (fun x => x 1 = m * (x 0 + c * x 1) + b)).card := by
    intro m b
    rw [Finset.filter_image,
      Finset.card_image_of_injective _ (OMA.R_Erdos101_erdos_101_R22_H2_R4.shear_inj c)]
  have hLcard : ∀ k, ∀ l ∈ Lk k, (P.filter (fun u => u.2 = l.1 * u.1 + l.2)).card = k := by
    intro k l hl
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨hpq, hk⟩ := Finset.mem_filter.1 hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.1 hpq
    rw [hPcard, ← hk]
    congr 1
    apply Finset.filter_congr
    intro x _
    exact (mem_line_iff c (hinj _ hp _ hq hne) x).symm
  have hcount : ∀ (p q : ℝ²) (k : ℕ), ((↑(line[ℝ, p, q]) ∩ (S : Set ℝ²)).ncard = k ↔
      (S.filter (fun x => x ∈ line[ℝ, p, q])).card = k) := by
    intro p q k
    rw [← Set.ncard_coe_finset (S.filter (fun x => x ∈ line[ℝ, p, q]))]
    have : (↑(line[ℝ, p, q]) ∩ (S : Set ℝ²)) = ↑(S.filter (fun x => x ∈ line[ℝ, p, q])) := by
      ext x
      simp [and_comm]
    rw [this]
  have hlines : ∀ k, linesWithPointsFor k (S : Set ℝ²) = (psi c) '' (Lk k : Set (ℝ × ℝ)) := by
    intro k
    ext L
    unfold linesWithPointsFor
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨p, hp, q, hq, hne, rfl⟩, hk⟩
      refine ⟨sigma c (p, q), Finset.mem_image.2 ⟨(p, q), Finset.mem_filter.2
        ⟨Finset.mem_offDiag.2 ⟨hp, hq, hne⟩, (hcount p q k).1 hk⟩, rfl⟩,
        psi_sigma c (hinj _ hp _ hq hne)⟩
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨hpq', hk⟩ := Finset.mem_filter.1 hpq
      obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.1 hpq'
      rw [psi_sigma c (hinj _ hp _ hq hne)]
      exact ⟨⟨pq.1, hp, pq.2, hq, hne, rfl⟩, (hcount pq.1 pq.2 k).2 hk⟩
  have hncard : ∀ k, (linesWithPointsFor k (S : Set ℝ²)).ncard = (Lk k).card := by
    intro k
    rw [hlines, Set.ncard_image_of_injective _ (psi_inj c), Set.ncard_coe_finset]
  refine ⟨Lk 2, Lk 4, ?_, (hncard 2).symm, (hncard 4).symm, ?_, hLcard 2, hLcard 4⟩
  · rw [Finset.disjoint_left]
    intro l h2 h4
    have e2 := hLcard 2 l h2
    have e4 := hLcard 4 l h4
    omega
  · intro m b
    rw [hPcard]
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlt)
    apply hS (T : Set ℝ²) (fun x hx => (Finset.mem_filter.1 (hT hx)).1) T.finite_toSet
      (by rw [Set.ncard_coe_finset, hTc])
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨pt c m b 0, pt c m b 1 -ᵥ pt c m b 0, ?_⟩
    intro x hx
    have hx' := (Finset.mem_filter.1 (hT hx)).2
    rw [← graph_iff, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx'
    obtain ⟨t, ht⟩ := hx'
    exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
