import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3
-- Credit: DavidZag
-- Reused code: fixed-chord radius coloring, central reflection, and greedy/pair matching
-- adapted from upstream n_five_le reductions (@Genbox #1550, @ivillar #4882, and R1.H3.R1).

/-! # Erdos 827 core leaf: bipartite chord-deficit, 3-edge fan paths, and K4/matching split

Starting from the five global inequalities and two-dense-radii witness of
`n_five_le.R1.H3.R3.H1.R1.H2.R1.H3`, we derive:

1. `Def' <= 13320` and `257742 + 23 * Def' <= E1` from `2 * D <= 22644 - Def'`,
   `778554 <= 46 * D + E1`, and `E1 + 18 * Def' <= 803862`.
2. Universal bipartite chord-deficit bound: for every chord `{u, v}`, every equal-radius pair
   `{z1, z2}` splits across opposite signs of
   `sig u v z = cr(u, v, z) * dot(z - u, z - v)`, giving
   `adj {u, v} <= 2 * min |A(u, v)| |B(u, v)|`.
3. 3-edge fan path theorem: for any four distinct points `b1, b2, b3, b4 in X`, either
   `b1 + b3 = b2 + b4` (parallelogram, where every 3-edge fan path closes automatically to a
   4-cycle) or at most two apexes in `X \ {b1, b2, b3, b4}` contain `b1-b2-b3-b4` as a 3-edge
   path in any single-radius fan.
4. Structural split on whether `X` contains a monochromatic `K_4` (yielding saturation and at
   least 396 outside pairs avoiding its radius at all four vertices) or is globally triangle-free
   in every fan (yielding six-edge matchings at both dense radii `r` and `s` of `a`). -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

private lemma dist_sq_two (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma det_ne_zero {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p₁ p₂ p₃ : ℝ²} (h₁ : p₁ ∈ X) (h₂ : p₂ ∈ X) (h₃ : p₃ ∈ X)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) ≠ 0 := by
  intro hdet
  have hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set ℝ²) := gp.1 h₁ h₂ h₃ h12 h23 h13
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₁, p₂ - p₁, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hz1 | hz2 | hz3
  · refine ⟨0, ?_⟩; ext i; simp [hz1]
  · refine ⟨1, ?_⟩; ext i; simp [hz2, vadd_eq_add]
  · rw [hz3]
    by_cases hx : p₂ 0 - p₁ 0 = 0
    · have hy : p₂ 1 - p₁ 1 ≠ 0 := by
        intro hy; apply h12
        have h00 : p₁ 0 = p₂ 0 := by linarith
        have h11 : p₁ 1 = p₂ 1 := by linarith
        ext i; fin_cases i; exact h00; exact h11
      have hx3 : p₃ 0 - p₁ 0 = 0 := by
        rw [hx, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left hy
      let t1 := (p₃ 1 - p₁ 1) / (p₂ 1 - p₁ 1)
      refine ⟨t1, ?_⟩
      have hp0 : (t1 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
        simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [hx, mul_zero, zero_add]; linarith
      have hp1 : (t1 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
        simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hy]; ring
      ext i; fin_cases i; exact hp0.symm; exact hp1.symm
    · let t0 := (p₃ 0 - p₁ 0) / (p₂ 0 - p₁ 0)
      refine ⟨t0, ?_⟩
      have hp0 : (t0 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
        simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hx]; ring
      have hp1 : (t0 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
        simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hx]; linarith
      ext i; fin_cases i; exact hp0.symm; exact hp1.symm

private lemma distinct4 {α : Type*} [DecidableEq α] {b₁ b₂ b₃ b₄ : α}
    (h : ({b₁, b₂, b₃, b₄} : Finset α).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : α) : ({x, y, z} : Finset α).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset α) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

private lemma two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private lemma reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1; abel

private lemma chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply two_distances hpq hab hap hbp ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso; apply hab
      have H0 := congrArg (fun z : ℝ² => z 0) h
      have K0 := congrArg (fun z : ℝ² => z 0) k
      have H1 := congrArg (fun z : ℝ² => z 1) h
      have K1 := congrArg (fun z : ℝ² => z 1) k
      change p 0 + q 0 - a 0 = a 0 at H0
      change p 0 + q 0 - b 0 = b 0 at K0
      change p 1 + q 1 - a 1 = a 1 at H1
      change p 1 + q 1 - b 1 = b 1 at K1
      have e0 : a 0 = b 0 := by linarith
      have e1 : a 1 = b 1 := by linarith
      ext i; fin_cases i; exact e0; exact e1
  · rw [sub_eq_iff_eq_add] at h; rw [h, add_comm]

private lemma radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂
  by_cases he : c = d
  · exact (hc x (by simp)).symm.trans (he ▸ hd x (by simp))
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
        (hd a (by simp)) (hd b (by simp)) (hd x (by simp)) with h | h <;> simp [h]))

private lemma three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, fun w hw => ?_⟩
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂; obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (by simp))) ((dist_comm _ _).trans (hd a (by simp)))
    ((dist_comm _ _).trans (he a (by simp))) ((dist_comm _ _).trans (hc b (by simp)))
    ((dist_comm _ _).trans (hd b (by simp))) ((dist_comm _ _).trans (he b (by simp)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private lemma radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by have := Finset.card_erase_add_one hp; omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private lemma exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')

private lemma four_not_on_one {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (o : ℝ²) (r : ℝ) (ao : dist a o = r) (bo : dist b o = r)
    (co : dist c o = r) (do' : dist d o = r) : False := by
  apply gp.2 (({a, b, c, d} : Finset ℝ²) : Set ℝ²) m
  · simp [ab, ac, ad, bc, bd, cd]
  · refine ⟨o, r, fun x hx => ?_⟩
    simp only [mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

private lemma fan_degree {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a : ℝ²} (ha : a ∈ X) (r : ℝ) (b : ℝ²) :
    ((((X.erase a).powersetCard 2).filter
      (fun P => OnCircleOfRadius (insert a P) r)).filter (b ∈ ·)).card ≤ 2 := by
  let L := ((X.erase a).powersetCard 2).filter (fun P => OnCircleOfRadius (insert a P) r)
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases hb : b ∈ X.erase a
  · have hba : b ≠ a := (mem_erase.mp hb).1
    have hbX : b ∈ X := (mem_erase.mp hb).2
    let E : Finset ℝ² := {a, b}
    have hEX : E ⊆ X := insert_subset ha (singleton_subset_iff.mpr hbX)
    have hEc : E.card = 2 := card_pair hba.symm
    let T := (X \ E).filter (fun z => OnCircleOfRadius (insert z E) r)
    have hT : T.card ≤ 2 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hlt
      obtain ⟨hxE, hxr⟩ := mem_filter.mp hx
      obtain ⟨hyE, hyr⟩ := mem_filter.mp hy
      obtain ⟨hzE, hzr⟩ := mem_filter.mp hz
      exact three_insert_impossible gp.2 hEX hEc (mem_sdiff.mp hxE).1 (mem_sdiff.mp hyE).1
        (mem_sdiff.mp hzE).1 (mem_sdiff.mp hxE).2 (mem_sdiff.mp hyE).2 (mem_sdiff.mp hzE).2
        hxy hxz hyz hxr hyr hzr
    have hsub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b, z} : Finset ℝ²)) := by
      intro P hP
      obtain ⟨hPL, hbP⟩ := mem_filter.mp hP
      obtain ⟨hP2, hPr⟩ := mem_filter.mp hPL
      obtain ⟨hPsub, hPc⟩ := mem_powersetCard.mp hP2
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hPc
      rcases (show b = u ∨ b = v by simpa using hbP) with rfl | rfl
      · have hv := mem_erase.mp (hPsub (show v ∈ ({b, v} : Finset ℝ²) by simp))
        refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv.2, by simp [E, hv.1, huv.symm]⟩, ?_⟩, rfl⟩
        have heq : insert v E = insert a ({b, v} : Finset ℝ²) := by
          ext t; simp [E]; tauto
        rwa [heq]
      · have hu := mem_erase.mp (hPsub (show u ∈ ({u, b} : Finset ℝ²) by simp))
        refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu.2, by simp [E, hu.1, huv]⟩, ?_⟩,
          pair_comm b u⟩
        have heq : insert u E = insert a ({u, b} : Finset ℝ²) := by
          ext t; simp [E]; tauto
        rwa [heq]
    exact (card_le_card hsub).trans (card_image_le.trans hT)
  · have hempty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      obtain ⟨hPL, hbP⟩ := mem_filter.mp hP
      exact hb ((mem_powersetCard.mp (mem_filter.mp hPL).1).1 hbP)
    simp [hempty]

private lemma complete_block {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {r : ℝ} (abc : OnCircleOfRadius {a, b, c} r)
    (abd : OnCircleOfRadius {a, b, d} r) (acd : OnCircleOfRadius {a, c, d} r) :
    OnCircleOfRadius {b, c, d} r := by
  obtain ⟨o, ho⟩ := abc; obtain ⟨p, hp⟩ := abd; obtain ⟨q, hq⟩ := acd
  have ao := ho a (by simp); have bo := ho b (by simp); have co := ho c (by simp)
  have ap := hp a (by simp); have bp := hp b (by simp); have dp := hp d (by simp)
  have aq := hq a (by simp); have cq := hq c (by simp); have dq := hq d (by simp)
  have distinct := four_not_on_one gp m ab ac ad bc bd cd
  have op : o ≠ p := fun h => distinct o r ao bo co (h ▸ dp)
  have oq : o ≠ q := fun h => distinct o r ao bo co (h ▸ dq)
  have pq : p ≠ q := fun h => distinct p r ap bp (h ▸ cq) dp
  have hab := chord_sum ab op ao ap bo bp
  have hac := chord_sum ac oq ao aq co cq
  have had := chord_sum ad pq ap aq dp dq
  have hP : p = a + b - o := by rw [hab]; abel
  have hQ : q = a + c - o := by rw [hac]; abel
  have hD : d = a + b + c - (o + o) := by
    calc d = (a + d) - a := by abel
      _ = _ := by rw [had, hP, hQ]; abel
  refine ⟨b + c - o, fun x hx => ?_⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with hx | hx | hx <;> subst x
  · rw [dist_comm, reflected_dist, dist_comm, co]
  · rw [dist_comm, add_comm b c, reflected_dist, dist_comm, bo]
  · rw [hD, dist_eq_norm]; convert ao using 1; rw [dist_eq_norm]; congr 1; abel

private lemma saturated {X K : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hKX : K ⊆ X) (hKc : K.card = 4) {r : ℝ}
    (faces : ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r) :
    ∀ P ⊆ K, P.card = 2 → ∀ z ∈ X \ K, ¬ OnCircleOfRadius (insert z P) r := by
  intro P hPK hPc z hz hzr
  have hrest : (K \ P).card = 2 := by rw [card_sdiff_of_subset hPK, hKc, hPc]
  obtain ⟨x, y, hxy, hKP⟩ := card_eq_two.mp hrest
  have hxK : x ∈ K := (mem_sdiff.mp (hKP ▸ by simp : x ∈ K \ P)).1
  have hxP : x ∉ P := (mem_sdiff.mp (hKP ▸ by simp : x ∈ K \ P)).2
  have hyK : y ∈ K := (mem_sdiff.mp (hKP ▸ by simp : y ∈ K \ P)).1
  have hyP : y ∉ P := (mem_sdiff.mp (hKP ▸ by simp : y ∈ K \ P)).2
  have hzX : z ∈ X := (mem_sdiff.mp hz).1
  have hzK : z ∉ K := (mem_sdiff.mp hz).2
  have hzP : z ∉ P := fun h => hzK (hPK h)
  have hxz : x ≠ z := fun h => hzK (h ▸ hxK)
  have hyz : y ≠ z := fun h => hzK (h ▸ hyK)
  have hxr : OnCircleOfRadius (insert x P) r :=
    faces (insert x P) (insert_subset hxK hPK) (by rw [card_insert_of_notMem hxP, hPc])
  have hyr : OnCircleOfRadius (insert y P) r :=
    faces (insert y P) (insert_subset hyK hPK) (by rw [card_insert_of_notMem hyP, hPc])
  exact three_insert_impossible gp.2 (hPK.trans hKX) hPc (hKX hxK) (hKX hyK) hzX
    hxP hyP hzP hxy hxz hyz hxr hyr hzr

private lemma outside_pairs_396 {X K : Finset ℝ²} (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) (hKX : K ⊆ X) (hKc : K.card = 4) (r : ℝ) :
    396 ≤ (((X \ K).powersetCard 2).filter
      (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r)).card := by
  let W := X \ K
  have hWc : W.card = 33 := by rw [card_sdiff_of_subset hKX, hX, hKc]
  let Bad (w : ℝ²) := (W.powersetCard 2).filter (fun P => OnCircleOfRadius (insert w P) r)
  have hBad_le (w : ℝ²) (hw : w ∈ K) : (Bad w).card ≤ 33 := by
    have hsub : Bad w ⊆ ((X.erase w).powersetCard 2).filter
        (fun P => OnCircleOfRadius (insert w P) r) := by
      intro P hP
      obtain ⟨hP2, hPr⟩ := mem_filter.mp hP
      obtain ⟨hPW, hPc⟩ := mem_powersetCard.mp hP2
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hPc⟩, hPr⟩
      intro x hx
      have hxW := mem_sdiff.mp (hPW hx)
      exact mem_erase.mpr ⟨fun he => hxW.2 (he ▸ hw), hxW.1⟩
    have hdeg (x : ℝ²) : ((Bad w).filter (x ∈ ·)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ hsub)).trans (fan_degree gp (hKX hw) r x)
    have hsum1 : ∑ P ∈ Bad w, P.card = 2 * (Bad w).card := by
      rw [sum_congr rfl (fun P hP => (mem_powersetCard.mp (mem_filter.mp hP).1).2),
        sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ P ∈ Bad w, P.card = ∑ x ∈ W, ((Bad w).filter (x ∈ ·)).card := by
      have h1 : ∀ P ∈ Bad w, P.card = ∑ x ∈ W, if x ∈ P then 1 else 0 := by
        intro P hP
        have hPW := (mem_powersetCard.mp (mem_filter.mp hP).1).1
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hPW]
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun x _ => by rw [← card_filter]
    have hsum3 : ∑ x ∈ W, ((Bad w).filter (x ∈ ·)).card ≤ ∑ _x ∈ W, 2 :=
      sum_le_sum fun x _ => hdeg x
    simp only [sum_const, smul_eq_mul, hWc] at hsum3
    omega
  have hU_le : (K.biUnion Bad).card ≤ 132 := by
    calc (K.biUnion Bad).card ≤ ∑ w ∈ K, (Bad w).card := card_biUnion_le
      _ ≤ ∑ _w ∈ K, 33 := sum_le_sum hBad_le
      _ = 132 := by simp [hKc]
  have htot : (W.powersetCard 2).card = 528 := by rw [card_powersetCard, hWc]; decide
  have hfilt : (W.powersetCard 2).filter (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r) =
      W.powersetCard 2 \ K.biUnion Bad := by
    ext P
    simp only [mem_filter, mem_sdiff, mem_biUnion, Bad]
    constructor
    · rintro ⟨hP, hno⟩; exact ⟨hP, fun ⟨w, hw, _, hr⟩ => hno w hw hr⟩
    · rintro ⟨hP, hno⟩; exact ⟨hP, fun w hw hr => hno ⟨w, hw, hP, hr⟩⟩
  have hsubU : K.biUnion Bad ⊆ W.powersetCard 2 :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  rw [hfilt, card_sdiff_of_subset hsubU, htot]
  omega

-- Matching lemmas for triangle-free fans of max degree <= 2 (from R1.H3.R1)

private lemma closedNb_le {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    {e : Finset α} (he : e ∈ F) (sz : e.card = 2) :
    (F.filter (fun nb => ¬ Disjoint e nb)).card ≤ 3 := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp sz
  let A := F.filter (x ∈ ·)
  let B := F.filter (y ∈ ·)
  have eq : F.filter (fun nb => ¬ Disjoint ({x, y} : Finset α) nb) = A ∪ B := by
    ext f
    constructor
    · intro h
      obtain ⟨hf, nd⟩ := mem_filter.mp h
      obtain ⟨z, hz, zf⟩ := not_disjoint_iff.mp nd
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hf, zf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hf, zf⟩)
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨hf, xf⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hf, not_disjoint_iff.mpr ⟨x, by simp, xf⟩⟩
      · obtain ⟨hf, yf⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hf, not_disjoint_iff.mpr ⟨y, by simp, yf⟩⟩
  have common : ({x, y} : Finset α) ∈ A ∩ B :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨he, by simp⟩, mem_filter.mpr ⟨he, by simp⟩⟩
  have pos := card_pos.mpr ⟨_, common⟩
  have h := card_union_add_card_inter A B
  have ha : A.card ≤ 2 := deg x
  have hb : B.card ≤ 2 := deg y
  rw [eq]; omega

private lemma cheap_pair {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (size : 3 ≤ F.card)
    (sz : ∀ e ∈ F, e.card = 2) (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    (free : ∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, e ≠ f → e ≠ g → f ≠ g →
      ¬ Disjoint e f → ¬ Disjoint e g → Disjoint f g) :
    ∃ e ∈ F, ∃ f ∈ F, Disjoint e f ∧
      ((F.filter fun nb => ¬ Disjoint e nb) ∪ (F.filter fun nb => ¬ Disjoint f nb)).card ≤ 5 := by
  by_cases rich : ∃ c ∈ F, 3 ≤ (F.filter fun nb => ¬ Disjoint c nb).card
  · obtain ⟨c, hc, h⟩ := rich
    have h' := card_erase_add_one (a := c) (s := F.filter fun nb => ¬ Disjoint c nb)
    have selfmem : c ∈ F.filter fun nb => ¬ Disjoint c nb := mem_filter.mpr ⟨hc, by
      simpa [disjoint_self_iff_empty] using (card_pos.mp (by rw [sz c hc]; decide)).ne_empty⟩
    obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.mp
      (show 1 < ((F.filter fun nb => ¬ Disjoint c nb).erase c).card by have := h' selfmem; omega)
    obtain ⟨hec, he⟩ := mem_erase.mp he
    obtain ⟨hfc, hf⟩ := mem_erase.mp hf
    obtain ⟨he, ce⟩ := mem_filter.mp he
    obtain ⟨hf, cf⟩ := mem_filter.mp hf
    refine ⟨e, he, f, hf, free c hc e he f hf hec.symm hfc.symm hef ce cf, ?_⟩
    have common : c ∈ (F.filter fun nb => ¬ Disjoint e nb) ∩ (F.filter fun nb => ¬ Disjoint f nb) :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨hc, fun d => ce d.symm⟩, mem_filter.mpr ⟨hc, fun d => cf d.symm⟩⟩
    have pos := card_pos.mpr ⟨_, common⟩
    have h₁ := closedNb_le F deg he (sz e he)
    have h₂ := closedNb_le F deg hf (sz f hf)
    have := card_union_add_card_inter (F.filter fun nb => ¬ Disjoint e nb)
      (F.filter fun nb => ¬ Disjoint f nb)
    omega
  · push Not at rich
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < F.card by omega)
    have ne : ¬ F ⊆ F.filter fun nb => ¬ Disjoint e nb := fun hh => by
      have := card_le_card hh; have := rich e he; omega
    obtain ⟨f, hf, away⟩ := not_subset.mp ne
    have dis : Disjoint e f := by simpa [hf] using away
    refine ⟨e, he, f, hf, dis, ?_⟩
    have := card_union_le (F.filter fun nb => ¬ Disjoint e nb) (F.filter fun nb => ¬ Disjoint f nb)
    have := rich e he; have := rich f hf; omega

private lemma matching_pairs {α : Type*} [DecidableEq α] (k : ℕ) (F : Finset (Finset α))
    (size : 5 * k ≤ F.card + 2) (sz : ∀ e ∈ F, e.card = 2)
    (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    (free : ∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, e ≠ f → e ≠ g → f ≠ g →
      ¬ Disjoint e f → ¬ Disjoint e g → Disjoint f g) :
    ∃ M ⊆ F, M.card = 2 * k ∧ (M : Set (Finset α)).Pairwise Disjoint := by
  induction k generalizing F with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨e, he, f, hf, dis, cap⟩ := cheap_pair F (by omega) sz deg free
    let U := (F.filter fun nb => ¬ Disjoint e nb) ∪ (F.filter fun nb => ¬ Disjoint f nb)
    let G := F \ U
    have hG : G ⊆ F := sdiff_subset
    have hU : U ⊆ F := union_subset (filter_subset ..) (filter_subset ..)
    have budget : 5 * k ≤ G.card + 2 := by
      change 5 * k ≤ (F \ U).card + 2
      rw [card_sdiff_of_subset hU]
      change U.card ≤ 5 at cap
      omega
    obtain ⟨M, hM, szM, ind⟩ := ih G budget (fun x hx => sz x (hG hx))
      (fun x => (card_le_card (filter_subset_filter _ hG)).trans (deg x))
      (fun _ h₁ _ h₂ _ h₃ => free _ (hG h₁) _ (hG h₂) _ (hG h₃))
    have clear (x) (hx : x ∈ M) : Disjoint e x ∧ Disjoint f x := by
      have hs := mem_sdiff.mp (hM hx)
      simpa [U, hs.1] using hs.2
    have selfne (u) (hu : u ∈ F) : ¬ Disjoint u u := by
      simpa [disjoint_self_iff_empty] using (card_pos.mp (by rw [sz u hu]; decide)).ne_empty
    have ef : e ≠ f := fun eq => selfne f hf (eq ▸ dis)
    have en : e ∉ M := fun h => selfne e he (clear e h).1
    have fn' : f ∉ M := fun h => selfne f hf (clear f h).2
    refine ⟨insert e (insert f M), insert_subset he (insert_subset hf (hM.trans hG)), ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [ef, en]), card_insert_of_notMem fn', szM]; omega
    · intro u hu v hv hne
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hu hv
      rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
      all_goals first | exact (hne rfl).elim | exact dis | exact dis.symm |
        exact (clear _ hv).1 | exact (clear _ hv).2 | exact (clear _ hu).1.symm |
        exact (clear _ hu).2.symm | exact ind hu hv hne

private lemma intersecting_triple {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (sz : ∀ e ∈ F, e.card = 2) (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    {e f g : Finset α} (he : e ∈ F) (hf : f ∈ F) (hg : g ∈ F)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (i : ¬ Disjoint e f) (j : ¬ Disjoint e g) (k : ¬ Disjoint f g) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ {x, y} ∈ F ∧ {x, z} ∈ F ∧ {y, z} ∈ F := by
  obtain ⟨x, xe, xf⟩ := not_disjoint_iff.mp i
  obtain ⟨y, ye, yg⟩ := not_disjoint_iff.mp j
  obtain ⟨z, zf, zg⟩ := not_disjoint_iff.mp k
  have no (t : α) (te : t ∈ e) (tf : t ∈ f) (tg : t ∈ g) : False := by
    have h : 2 < (F.filter (t ∈ ·)).card := two_lt_card_iff.mpr
      ⟨e, f, g, mem_filter.mpr ⟨he, te⟩, mem_filter.mpr ⟨hf, tf⟩, mem_filter.mpr ⟨hg, tg⟩, ef, eg, fg⟩
    exact (Nat.not_lt_of_ge (deg t)) h
  have xy : x ≠ y := fun h => no y ye (h ▸ xf) yg
  have xz : x ≠ z := fun h => no z (h ▸ xe) zf zg
  have yz : y ≠ z := fun h => no z (h ▸ ye) zf zg
  have identify {u v : α} {E : Finset α} (ne : u ≠ v) (uE : u ∈ E) (vE : v ∈ E)
      (hE : E ∈ F) : ({u, v} : Finset α) ∈ F := by
    have eq : ({u, v} : Finset α) = E := eq_of_subset_of_card_le
      (insert_subset uE (singleton_subset_iff.mpr vE)) (by rw [card_pair ne, sz E hE])
    exact eq.symm ▸ hE
  exact ⟨x, y, z, xy, xz, yz, identify xy xe ye he, identify xz xf zf hf, identify yz yg zg hg⟩

private lemma matching_six_of_no_K4 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hnoK4 : ∀ K ⊆ X, K.card = 4 → ∀ t : ℝ, ¬ ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T t)
    {a : ℝ²} (ha : a ∈ X) (r : ℝ)
    (hr : 13 ≤ (((X.erase a).powersetCard 2).filter
      (fun P => OnCircleOfRadius (insert a P) r)).card) :
    ∃ M ⊆ ((X.erase a).powersetCard 2).filter (fun P => OnCircleOfRadius (insert a P) r),
      M.card = 6 ∧ (M : Set (Finset ℝ²)).Pairwise Disjoint := by
  let F := ((X.erase a).powersetCard 2).filter (fun P => OnCircleOfRadius (insert a P) r)
  have hsz : ∀ e ∈ F, e.card = 2 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
  have hdeg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2 := fan_degree gp ha r
  have hfree : ∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, e ≠ f → e ≠ g → f ≠ g →
      ¬ Disjoint e f → ¬ Disjoint e g → Disjoint f g := by
    intro e he f hf g hg ef eg fg i j
    by_contra k
    obtain ⟨b, c, d, hbc, hbd, hcd, h1, h2, h3⟩ :=
      intersecting_triple hsz hdeg he hf hg ef eg fg i j k
    have hmem {E : Finset ℝ²} (hE : E ∈ F) : E ⊆ X.erase a :=
      (mem_powersetCard.mp (mem_filter.mp hE).1).1
    have hb := mem_erase.mp (hmem h1 (show b ∈ ({b, c} : Finset ℝ²) by simp))
    have hc := mem_erase.mp (hmem h1 (show c ∈ ({b, c} : Finset ℝ²) by simp))
    have hd := mem_erase.mp (hmem h2 (show d ∈ ({b, d} : Finset ℝ²) by simp))
    let K : Finset ℝ² := {a, b, c, d}
    have hKX : K ⊆ X := insert_subset ha (insert_subset hb.2
      (insert_subset hc.2 (singleton_subset_iff.mpr hd.2)))
    have hKc : K.card = 4 := by simp [K, hb.1.symm, hc.1.symm, hd.1.symm, hbc, hbd, hcd]
    have habc : OnCircleOfRadius {a, b, c} r := (mem_filter.mp h1).2
    have habd : OnCircleOfRadius {a, b, d} r := (mem_filter.mp h2).2
    have hacd : OnCircleOfRadius {a, c, d} r := (mem_filter.mp h3).2
    have hbcd : OnCircleOfRadius {b, c, d} r :=
      complete_block gp hKX hb.1.symm hc.1.symm hd.1.symm hbc hbd hcd habc habd hacd
    apply hnoK4 K hKX hKc r
    intro T hTK hTc
    have hgap : (K \ T).card = 1 := by rw [card_sdiff_of_subset hTK, hKc, hTc]
    obtain ⟨x, hx⟩ := card_eq_one.mp hgap
    have hxKT : x ∈ K \ T := by rw [hx]; simp
    have hxK := (mem_sdiff.mp hxKT).1
    have hxT := (mem_sdiff.mp hxKT).2
    have hT_eq : T = K.erase x := by
      ext y; constructor
      · intro hy; exact mem_erase.mpr ⟨fun h => hxT (h ▸ hy), hTK hy⟩
      · intro hy
        obtain ⟨hne, hyK⟩ := mem_erase.mp hy
        by_contra hyT
        have : y ∈ K \ T := mem_sdiff.mpr ⟨hyK, hyT⟩
        rw [hx] at this
        exact hne (mem_singleton.mp this)
    rw [hT_eq]
    have hopt : x = a ∨ x = b ∨ x = c ∨ x = d := by simpa [K] using hxK
    rcases hopt with hopt | hopt | hopt | hopt <;> subst x
    · simpa only [K, erase_insert (show a ∉ ({b, c, d} : Finset ℝ²) by
        simp [hb.1.symm, hc.1.symm, hd.1.symm])] using hbcd
    · simpa only [K, erase_insert_of_ne hb.1.symm, erase_insert (show b ∉ ({c, d} : Finset ℝ²) by
        simp [hbc, hbd])] using hacd
    · simpa only [K, erase_insert_of_ne hc.1.symm, erase_insert_of_ne hbc,
        erase_insert (show c ∉ ({d} : Finset ℝ²) by simp [hcd])] using habd
    · simpa only [K, erase_insert_of_ne hd.1.symm, erase_insert_of_ne hbd,
        erase_insert_of_ne hcd, erase_singleton, insert_empty] using habc
  change 13 ≤ F.card at hr
  exact matching_pairs 3 F (by omega) hsz hdeg hfree

-- Deficit and bad four-set arithmetic

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n →
      ∀ f : α → α, (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) → 2 ∣ s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs f hf
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hfx, hffx, hne_fx⟩ := hf x hx
      let s' := (s.erase x).erase (f x)
      have hfx_in : f x ∈ s.erase x := mem_erase.mpr ⟨hne_fx, hfx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 := card_erase_add_one hfx_in
        have h2 := card_erase_add_one hx
        change ((s.erase x).erase (f x)).card + 2 = s.card
        omega
      have hf' : ∀ y ∈ s', f y ∈ s' ∧ f (f y) = y ∧ f y ≠ y := by
        intro y hy
        have hy1 := mem_erase.mp hy
        have hy2 := mem_erase.mp hy1.2
        obtain ⟨hfy, hffy, hney⟩ := hf y hy2.2
        refine ⟨mem_erase.mpr ⟨fun h => hy2.1 ?_, mem_erase.mpr ⟨fun h => hy1.1 ?_, hfy⟩⟩,
          hffy, hney⟩
        · have := congrArg f h; rwa [hffy, hffx] at this
        · have := congrArg f h; rw [hffy] at this; exact this
      have hdvd : 2 ∣ s'.card := ih s'.card (by omega) s' rfl f hf'
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k + 1, by omega⟩
    · rw [not_nonempty_iff_eq_empty.mp hne]; simp

private lemma adj_le_34 {X : Finset ℝ²} (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) {P : Finset ℝ²} (hP : P ∈ X.powersetCard 2) :
    ((((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (P ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤ 34 := by
  obtain ⟨hPX, hPc⟩ := mem_powersetCard.mp hP
  let S := (X.powersetCard 3).filter (P ⊆ ·)
  let Q := (S ×ˢ S).filter (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)
  change Q.card ≤ 34
  have hS_eq : S = (X \ P).image (fun z => insert z P) := by
    ext T; simp only [S, mem_filter, mem_powersetCard, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨hTX, hTc⟩, hPT⟩
      have h1 : (T \ P).card = 1 := by rw [card_sdiff_of_subset hPT, hTc, hPc]
      obtain ⟨z, hz⟩ := card_eq_one.mp h1
      have hzTP : z ∈ T \ P := by rw [hz]; simp
      refine ⟨z, ⟨hTX (mem_sdiff.mp hzTP).1, (mem_sdiff.mp hzTP).2⟩, ?_⟩
      ext w; simp only [mem_insert]
      constructor
      · rintro (rfl | hw)
        · exact (mem_sdiff.mp hzTP).1
        · exact hPT hw
      · intro hw
        by_cases hwP : w ∈ P
        · exact Or.inr hwP
        · have : w ∈ T \ P := mem_sdiff.mpr ⟨hw, hwP⟩
          rw [hz] at this; exact Or.inl (mem_singleton.mp this)
    · rintro ⟨z, ⟨hzX, hzP⟩, rfl⟩
      exact ⟨⟨insert_subset hzX hPX, by rw [card_insert_of_notMem hzP, hPc]⟩, subset_insert z P⟩
  have hSc : S.card ≤ 35 := by
    rw [hS_eq]
    calc ((X \ P).image (fun z => insert z P)).card ≤ (X \ P).card := card_image_le
      _ = 35 := by rw [card_sdiff_of_subset hPX, hX, hPc]
  have hQ_le : Q.card ≤ S.card := by
    apply card_le_card_of_injOn Prod.fst (fun x hx => (mem_product.mp (mem_filter.mp hx).1).1)
    intro x hx y hy hxy
    have hxf := mem_filter.mp hx
    have hyf := mem_filter.mp hy
    change x.1 = y.1 at hxy
    by_contra hne
    have h2ne : x.2 ≠ y.2 := fun h => hne (Prod.ext hxy h)
    have h1 := mem_filter.mp (mem_product.mp hxf.1).1
    have h2 := mem_filter.mp (mem_product.mp hxf.1).2
    have h3 := mem_filter.mp (mem_product.mp hyf.1).2
    have h1m := hS_eq ▸ (mem_product.mp hxf.1).1
    have h2m := hS_eq ▸ (mem_product.mp hxf.1).2
    have h3m := hS_eq ▸ (mem_product.mp hyf.1).2
    obtain ⟨z1, hz1, hz1e⟩ := mem_image.mp h1m
    obtain ⟨z2, hz2, hz2e⟩ := mem_image.mp h2m
    obtain ⟨z3, hz3, hz3e⟩ := mem_image.mp h3m
    obtain ⟨r1, hr1a, hr1b⟩ := hxf.2.2
    obtain ⟨r2, hr2a, hr2b⟩ := hyf.2.2
    have hrr : r1 = r2 := radius_unique (mem_powersetCard.mp h1.1).2 hr1a (hxy ▸ hr2a)
    subst r2
    have h12 : z1 ≠ z2 := fun h => hxf.2.1 (by rw [← hz2e, ← hz1e, h])
    have h13 : z1 ≠ z3 := fun h => hyf.2.1 (by rw [← hz3e, ← hxy, ← hz1e, h])
    have h23 : z2 ≠ z3 := fun h => h2ne (by rw [← hz2e, ← hz3e, h])
    exact three_insert_impossible gp.2 hPX hPc
      (mem_sdiff.mp hz1).1 (mem_sdiff.mp hz2).1 (mem_sdiff.mp hz3).1
      (mem_sdiff.mp hz1).2 (mem_sdiff.mp hz2).2 (mem_sdiff.mp hz3).2
      h12 h13 h23 (hz1e.symm ▸ hr1a) (hz2e.symm ▸ hr1b) (hz3e.symm ▸ hr2b)
  have heven : 2 ∣ Q.card := by
    apply even_card_of_fpf_involution Q.card Q rfl (fun x => (x.2, x.1))
    intro x hx
    obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, r, hr2, hr1⟩, rfl, ?_⟩
    intro heq
    exact hne (congrArg Prod.fst heq)
  omega

private lemma two_D_le_adj {X : Finset ℝ²} :
    2 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card ≤
    ∑ P ∈ X.powersetCard 2,
      ((((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (P ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card := by
  let Bad4 := (X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)
  let adjS (P : Finset ℝ²) :=
    (((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (P ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)
  have hex (Q : Finset ℝ²) (hQ : Q ∈ Bad4) :
      ∃ P ∈ X.powersetCard 2, ∃ T₁ T₂ : Finset ℝ²,
        (T₁, T₂) ∈ adjS P ∧ T₁ ∪ T₂ = Q := by
    obtain ⟨hQ4, hbad⟩ := mem_filter.mp hQ
    obtain ⟨hQX, hQc⟩ := mem_powersetCard.mp hQ4
    unfold HasDistinctCircumradii at hbad
    push Not at hbad
    obtain ⟨T₁, h1Q, T₂, h2Q, h1c, h2c, h12, r, hr1, hr2⟩ := hbad
    have hsub : T₁ ∪ T₂ ⊆ Q := union_subset h1Q h2Q
    have hlt : 3 < (T₁ ∪ T₂).card := by
      by_contra hle
      exact h12 ((eq_of_subset_of_card_le subset_union_left (by omega)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
    have hfull : T₁ ∪ T₂ = Q := eq_of_subset_of_card_le hsub (by have := card_le_card hsub; omega)
    have hintc : (T₁ ∩ T₂).card = 2 := by
      have := card_union_add_card_inter T₁ T₂; rw [hfull, hQc, h1c, h2c] at this; omega
    refine ⟨T₁ ∩ T₂, mem_powersetCard.mpr ⟨inter_subset_left.trans (h1Q.trans hQX), hintc⟩,
      T₁, T₂, mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h1Q.trans hQX, h1c⟩, inter_subset_left⟩,
         mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h2Q.trans hQX, h2c⟩, inter_subset_right⟩⟩,
        h12.symm, r, hr1, hr2⟩, hfull⟩
  let E_all := (X.powersetCard 2).sigma adjS
  let g (Q : Finset ℝ²) : Finset (Σ _P : Finset ℝ², Finset ℝ² × Finset ℝ²) :=
    if h : Q ∈ Bad4 then
      let P := (hex Q h).choose
      let T₁ := (hex Q h).choose_spec.2.choose
      let T₂ := (hex Q h).choose_spec.2.choose_spec.choose
      {⟨P, (T₁, T₂)⟩, ⟨P, (T₂, T₁)⟩}
    else ∅
  have hg_sub : Bad4.biUnion g ⊆ E_all := by
    intro e he
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp he
    simp only [g, dif_pos hQ, mem_insert, mem_singleton] at heQ
    set P := (hex Q hQ).choose
    have hP := (hex Q hQ).choose_spec.1
    set T₁ := (hex Q hQ).choose_spec.2.choose
    set T₂ := (hex Q hQ).choose_spec.2.choose_spec.choose
    have hspec := (hex Q hQ).choose_spec.2.choose_spec.choose_spec
    rcases heQ with rfl | rfl
    · exact mem_sigma.mpr ⟨hP, hspec.1⟩
    · obtain ⟨hprod, hne, r, hr1, hr2⟩ := mem_filter.mp hspec.1
      obtain ⟨h1, h2⟩ := mem_product.mp hprod
      exact mem_sigma.mpr ⟨hP, mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, r, hr2, hr1⟩⟩
  have hg_card (Q : Finset ℝ²) (hQ : Q ∈ Bad4) : (g Q).card = 2 := by
    simp only [g, dif_pos hQ]
    have hspec := (hex Q hQ).choose_spec.2.choose_spec.choose_spec
    have hne := (mem_filter.mp hspec.1).2.1
    apply card_pair
    intro heq
    have h2 : ((hex Q hQ).choose_spec.2.choose, (hex Q hQ).choose_spec.2.choose_spec.choose) =
        ((hex Q hQ).choose_spec.2.choose_spec.choose, (hex Q hQ).choose_spec.2.choose) :=
      eq_of_heq (Sigma.mk.inj heq).2
    exact hne (congrArg Prod.fst h2).symm
  have hg_disj : (Bad4 : Set (Finset ℝ²)).PairwiseDisjoint g := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    change Disjoint (g Q₁) (g Q₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    apply hne
    have h1 := mem_coe.mp hQ₁
    have h2 := mem_coe.mp hQ₂
    have hu (Q : Finset ℝ²) (hQ : Q ∈ Bad4) (he : e ∈ g Q) : e.2.1 ∪ e.2.2 = Q := by
      simp only [g, dif_pos hQ, mem_insert, mem_singleton] at he
      have hspec := (hex Q hQ).choose_spec.2.choose_spec.choose_spec
      rcases he with rfl | rfl
      · exact hspec.2
      · rw [union_comm]; exact hspec.2
    exact (hu Q₁ h1 he₁).symm.trans (hu Q₂ h2 he₂)
  have hle : (Bad4.biUnion g).card ≤ E_all.card := card_le_card hg_sub
  rw [card_biUnion hg_disj, sum_congr rfl hg_card, sum_const, smul_eq_mul, mul_comm,
    card_sigma] at hle
  exact hle

-- Universal bipartite chord-deficit bound

private lemma circumcenter_sign_scalar
    (ux uy vx vy zx zy ox oy r : ℝ)
    (hu : (ux - ox) ^ 2 + (uy - oy) ^ 2 = r ^ 2)
    (hv : (vx - ox) ^ 2 + (vy - oy) ^ 2 = r ^ 2)
    (hz : (zx - ox) ^ 2 + (zy - oy) ^ 2 = r ^ 2) :
    let dx := vx - ux
    let dy := vy - uy
    let d2 := dx ^ 2 + dy ^ 2
    let mx := (ux + vx) / 2
    let my := (uy + vy) / 2
    let cr := dx * (zy - uy) - dy * (zx - ux)
    let dt := (zx - ux) * (zx - vx) + (zy - uy) * (zy - vy)
    let s := dx * (oy - my) - dy * (ox - mx)
    d2 * (ox - mx) = -dy * s ∧
    d2 * (oy - my) = dx * s ∧
    d2 * (4 * r ^ 2 - d2) = 4 * s ^ 2 ∧
    2 * s * cr = d2 * dt := by
  dsimp only
  have hperp : (vx - ux) * (ox - (ux + vx) / 2) + (vy - uy) * (oy - (uy + vy) / 2) = 0 := by
    linear_combination (hu - hv) / 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (vx - ux) * hperp
  · linear_combination (vy - uy) * hperp
  · linear_combination -2 * ((vx - ux) ^ 2 + (vy - uy) ^ 2) * (hu + hv)
      + 4 * ((vx - ux) * (ox - (ux + vx) / 2) + (vy - uy) * (oy - (uy + vy) / 2)) * hperp
  · linear_combination -((vx - ux) ^ 2 + (vy - uy) ^ 2) * (hz - (hu + hv) / 2)
      - 2 * ((vx - ux) * (zx - (ux + vx) / 2) + (vy - uy) * (zy - (uy + vy) / 2)) * hperp

private lemma equal_radius_opp_sig_scalar
    (d2 cr1 dt1 cr2 dt2 s1 s2 : ℝ)
    (hd2 : 0 < d2) (hsq : 4 * s1 ^ 2 = 4 * s2 ^ 2) (hsne : s1 ≠ s2)
    (hcr1 : cr1 ≠ 0) (hcr2 : cr2 ≠ 0)
    (heq1 : 2 * s1 * cr1 = d2 * dt1) (heq2 : 2 * s2 * cr2 = d2 * dt2) :
    (cr1 * dt1) * (cr2 * dt2) < 0 := by
  have hs_neg : s2 = -s1 := by
    have : (s1 - s2) * (s1 + s2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact False.elim (hsne (by linarith))
    · linarith
  have hs1_ne : s1 ≠ 0 := fun h => hsne (by linarith)
  have hprod : d2 ^ 2 * ((cr1 * dt1) * (cr2 * dt2)) = -4 * s1 ^ 2 * cr1 ^ 2 * cr2 ^ 2 := by
    have e1 : d2 * (cr1 * dt1) = 2 * s1 * cr1 ^ 2 := by
      calc d2 * (cr1 * dt1) = cr1 * (d2 * dt1) := by ring
        _ = cr1 * (2 * s1 * cr1) := by rw [← heq1]
        _ = 2 * s1 * cr1 ^ 2 := by ring
    have e2 : d2 * (cr2 * dt2) = -2 * s1 * cr2 ^ 2 := by
      calc d2 * (cr2 * dt2) = cr2 * (d2 * dt2) := by ring
        _ = cr2 * (2 * s2 * cr2) := by rw [← heq2]
        _ = -2 * s1 * cr2 ^ 2 := by rw [hs_neg]; ring
    calc d2 ^ 2 * ((cr1 * dt1) * (cr2 * dt2))
        = (d2 * (cr1 * dt1)) * (d2 * (cr2 * dt2)) := by ring
      _ = (2 * s1 * cr1 ^ 2) * (-2 * s1 * cr2 ^ 2) := by rw [e1, e2]
      _ = -4 * s1 ^ 2 * cr1 ^ 2 * cr2 ^ 2 := by ring
  have h1 : 0 < s1 ^ 2 := sq_pos_of_ne_zero hs1_ne
  have h2 : 0 < cr1 ^ 2 := sq_pos_of_ne_zero hcr1
  have h3 : 0 < cr2 ^ 2 := sq_pos_of_ne_zero hcr2
  have hrhs_neg : -4 * s1 ^ 2 * cr1 ^ 2 * cr2 ^ 2 < 0 := by
    nlinarith [mul_pos (mul_pos h1 h2) h3]
  have hd2_sq_pos : 0 < d2 ^ 2 := sq_pos_of_ne_zero (ne_of_gt hd2)
  nlinarith

private lemma neg_of_mul_neg_of_pos {a b : ℝ} (h : a * b < 0) (ha : 0 < a) : b < 0 := by nlinarith

private lemma pos_of_mul_neg_of_neg {a b : ℝ} (h : a * b < 0) (ha : a < 0) : 0 < b := by nlinarith

private lemma sq_add_sq_pos_of_ne {x y x' y' : ℝ} (h : x ≠ x' ∨ y ≠ y') :
    0 < (x' - x) ^ 2 + (y' - y) ^ 2 := by
  rcases h with hx | hy
  · have : 0 < (x' - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.symm)
    have : 0 ≤ (y' - y) ^ 2 := sq_nonneg _
    linarith
  · have : 0 < (y' - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy.symm)
    have : 0 ≤ (x' - x) ^ 2 := sq_nonneg _
    linarith

private lemma equal_radius_opp_sig {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v z₁ z₂ : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (hz₁ : z₁ ∈ X) (hz₂ : z₂ ∈ X)
    (huv : u ≠ v) (huz₁ : u ≠ z₁) (hvz₁ : v ≠ z₁)
    (huz₂ : u ≠ z₂) (hvz₂ : v ≠ z₂) (hz12 : z₁ ≠ z₂) {r : ℝ}
    (hr₁ : OnCircleOfRadius {u, v, z₁} r) (hr₂ : OnCircleOfRadius {u, v, z₂} r) :
    (((v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0)) *
      ((z₁ 0 - u 0) * (z₁ 0 - v 0) + (z₁ 1 - u 1) * (z₁ 1 - v 1))) *
    (((v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0)) *
      ((z₂ 0 - u 0) * (z₂ 0 - v 0) + (z₂ 1 - u 1) * (z₂ 1 - v 1))) < 0 := by
  obtain ⟨o₁, ho₁⟩ := hr₁
  obtain ⟨o₂, ho₂⟩ := hr₂
  have hsq {p o : ℝ²} (h : dist p o = r) : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = r ^ 2 := by
    rw [← dist_sq_two, h]
  have sc1 := circumcenter_sign_scalar (u 0) (u 1) (v 0) (v 1) (z₁ 0) (z₁ 1) (o₁ 0) (o₁ 1) r
    (hsq (ho₁ u (by simp))) (hsq (ho₁ v (by simp))) (hsq (ho₁ z₁ (by simp)))
  have sc2 := circumcenter_sign_scalar (u 0) (u 1) (v 0) (v 1) (z₂ 0) (z₂ 1) (o₂ 0) (o₂ 1) r
    (hsq (ho₂ u (by simp))) (hsq (ho₂ v (by simp))) (hsq (ho₂ z₂ (by simp)))
  dsimp only at sc1 sc2
  have hd2_pos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    apply sq_add_sq_pos_of_ne
    by_contra h
    push Not at h
    apply huv
    ext i; fin_cases i; exact h.1; exact h.2
  have hs_ne : (v 0 - u 0) * (o₁ 1 - (u 1 + v 1) / 2) - (v 1 - u 1) * (o₁ 0 - (u 0 + v 0) / 2) ≠
      (v 0 - u 0) * (o₂ 1 - (u 1 + v 1) / 2) - (v 1 - u 1) * (o₂ 0 - (u 0 + v 0) / 2) := by
    intro heq
    have ho0 : o₁ 0 = o₂ 0 := by
      have h : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (o₁ 0 - (u 0 + v 0) / 2) =
          ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (o₂ 0 - (u 0 + v 0) / 2) := by
        rw [sc1.1, sc2.1, heq]
      have h' := mul_left_cancel₀ (ne_of_gt hd2_pos) h
      linarith
    have ho1 : o₁ 1 = o₂ 1 := by
      have h : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (o₁ 1 - (u 1 + v 1) / 2) =
          ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (o₂ 1 - (u 1 + v 1) / 2) := by
        rw [sc1.2.1, sc2.2.1, heq]
      have h' := mul_left_cancel₀ (ne_of_gt hd2_pos) h
      linarith
    have hoo : o₁ = o₂ := by ext i; fin_cases i; exact ho0; exact ho1
    exact four_not_on_one gp
      (insert_subset hu (insert_subset hv (insert_subset hz₁ (singleton_subset_iff.mpr hz₂))))
      huv huz₁ huz₂ hvz₁ hvz₂ hz12 o₁ r
      (ho₁ u (by simp)) (ho₁ v (by simp)) (ho₁ z₁ (by simp)) (hoo ▸ ho₂ z₂ (by simp))
  exact equal_radius_opp_sig_scalar
    ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2)
    ((v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0))
    ((z₁ 0 - u 0) * (z₁ 0 - v 0) + (z₁ 1 - u 1) * (z₁ 1 - v 1))
    ((v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0))
    ((z₂ 0 - u 0) * (z₂ 0 - v 0) + (z₂ 1 - u 1) * (z₂ 1 - v 1))
    ((v 0 - u 0) * (o₁ 1 - (u 1 + v 1) / 2) - (v 1 - u 1) * (o₁ 0 - (u 0 + v 0) / 2))
    ((v 0 - u 0) * (o₂ 1 - (u 1 + v 1) / 2) - (v 1 - u 1) * (o₂ 0 - (u 0 + v 0) / 2))
    hd2_pos (sc1.2.2.1.symm.trans sc2.2.2.1) hs_ne
    (det_ne_zero gp hu hv hz₁ huv huz₁ hvz₁)
    (det_ne_zero gp hu hv hz₂ huv huz₂ hvz₂)
    sc1.2.2.2 sc2.2.2.2

private lemma adj_le_two_min_sig {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v : ℝ²} (hu : u ∈ X) (hv : v ∈ X.erase u) :
    let sig (z : ℝ²) := ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
      ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1))
    ((((X.powersetCard 3).filter (({u, v} : Finset ℝ²) ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (({u, v} : Finset ℝ²) ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤
    2 * min (((X \ {u, v}).filter (fun z => 0 < sig z)).card)
            (((X \ {u, v}).filter (fun z => sig z < 0)).card) := by
  dsimp only
  have hvX : v ∈ X := (mem_erase.mp hv).2
  have huv : u ≠ v := (mem_erase.mp hv).1.symm
  let E : Finset ℝ² := {u, v}
  have hEX : E ⊆ X := insert_subset hu (singleton_subset_iff.mpr hvX)
  have hEc : E.card = 2 := card_pair huv
  let sig (z : ℝ²) := ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
    ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1))
  let S := (X.powersetCard 3).filter (E ⊆ ·)
  let Q := (S ×ˢ S).filter (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)
  let R := ((X \ E) ×ˢ (X \ E)).filter (fun p => p.2 ≠ p.1 ∧
    ∃ r, OnCircleOfRadius (insert p.1 E) r ∧ OnCircleOfRadius (insert p.2 E) r)
  have hRQ : R.card = Q.card := by
    apply card_bij (fun (p : ℝ² × ℝ²) _ => (insert p.1 E, insert p.2 E))
    · intro p hp
      obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hmem
      obtain ⟨h1X, h1E⟩ := mem_sdiff.mp hp1
      obtain ⟨h2X, h2E⟩ := mem_sdiff.mp hp2
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h1X hEX,
          by rw [card_insert_of_notMem h1E, hEc]⟩, subset_insert ..⟩,
         mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h2X hEX,
          by rw [card_insert_of_notMem h2E, hEc]⟩, subset_insert ..⟩⟩,
        fun heq => hne ?_, r, hr1, hr2⟩
      have heq' : insert p.2 E = insert p.1 E := heq
      have hmem2 : p.2 ∈ insert p.1 E := heq' ▸ mem_insert_self p.2 E
      exact (mem_insert.mp hmem2).resolve_right h2E
    · intro p hp q _ heq
      have h1 : insert p.1 E = insert q.1 E := congrArg Prod.fst heq
      have h2 : insert p.2 E = insert q.2 E := congrArg Prod.snd heq
      have hp1 := mem_sdiff.mp (mem_product.mp (mem_filter.mp hp).1).1
      have hp2 := mem_sdiff.mp (mem_product.mp (mem_filter.mp hp).1).2
      have e1 : p.1 = q.1 := (mem_insert.mp (h1 ▸ mem_insert_self p.1 E)).resolve_right hp1.2
      have e2 : p.2 = q.2 := (mem_insert.mp (h2 ▸ mem_insert_self p.2 E)).resolve_right hp2.2
      exact Prod.ext e1 e2
    · intro x hx
      obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hx
      have extr {T : Finset ℝ²} (hT : T ∈ S) : ∃ z ∈ X \ E, insert z E = T := by
        obtain ⟨hT3, hET⟩ := mem_filter.mp hT
        obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
        have h1 : (T \ E).card = 1 := by rw [card_sdiff_of_subset hET, hTc, hEc]
        obtain ⟨z, hz⟩ := card_eq_one.mp h1
        have hzTE : z ∈ T \ E := by rw [hz]; simp
        refine ⟨z, mem_sdiff.mpr ⟨hTX (mem_sdiff.mp hzTE).1, (mem_sdiff.mp hzTE).2⟩, ?_⟩
        ext w; simp only [mem_insert]
        constructor
        · rintro (rfl | hw)
          · exact (mem_sdiff.mp hzTE).1
          · exact hET hw
        · intro hw
          by_cases hwE : w ∈ E
          · exact Or.inr hwE
          · have : w ∈ T \ E := mem_sdiff.mpr ⟨hw, hwE⟩
            rw [hz] at this; exact Or.inl (mem_singleton.mp this)
      obtain ⟨z1, hz1, hz1e⟩ := extr (mem_product.mp hmem).1
      obtain ⟨z2, hz2, hz2e⟩ := extr (mem_product.mp hmem).2
      refine ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨hz1, hz2⟩,
        fun h => hne (by change z2 = z1 at h; rw [← hz1e, ← hz2e, h]),
        r, hz1e.symm ▸ hr1, hz2e.symm ▸ hr2⟩, Prod.ext hz1e hz2e⟩
  have hopp {p : ℝ² × ℝ²} (hp : p ∈ R) : sig p.1 * sig p.2 < 0 := by
    obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hp
    obtain ⟨h1X, h1E⟩ := mem_sdiff.mp (mem_product.mp hmem).1
    obtain ⟨h2X, h2E⟩ := mem_sdiff.mp (mem_product.mp hmem).2
    have h1u : u ≠ p.1 := fun h => h1E (by simp [E, h])
    have h1v : v ≠ p.1 := fun h => h1E (by simp [E, h])
    have h2u : u ≠ p.2 := fun h => h2E (by simp [E, h])
    have h2v : v ≠ p.2 := fun h => h2E (by simp [E, h])
    have eq1 : ({u, v, p.1} : Finset ℝ²) = insert p.1 E := by ext t; simp [E]; tauto
    have eq2 : ({u, v, p.2} : Finset ℝ²) = insert p.2 E := by ext t; simp [E]; tauto
    exact equal_radius_opp_sig gp hu hvX h1X h2X huv h1u h1v h2u h2v hne.symm
      (eq1 ▸ hr1) (eq2 ▸ hr2)
  let A := (X \ E).filter (fun z => 0 < sig z)
  let B := (X \ E).filter (fun z => sig z < 0)
  let RA := R.filter (fun p => 0 < sig p.1)
  let RB := R.filter (fun p => sig p.1 < 0)
  have hR_split : R = RA ∪ RB := by
    ext p; simp only [RA, RB, mem_union, mem_filter]
    constructor
    · intro hp
      have hlt := hopp hp
      rcases lt_trichotomy (sig p.1) 0 with h | h | h
      · exact Or.inr ⟨hp, h⟩
      · rw [h, zero_mul] at hlt; exact False.elim (lt_irrefl 0 hlt)
      · exact Or.inl ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint RA RB := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have ha := (mem_filter.mp h1).2
    have hb := (mem_filter.mp h2).2
    linarith
  have hRA_eq_RB : RA.card = RB.card := by
    apply card_bij (fun (p : ℝ² × ℝ²) _ => (p.2, p.1))
    · intro p hp
      obtain ⟨hpR, hpos⟩ := mem_filter.mp hp
      have hneg : sig p.2 < 0 := neg_of_mul_neg_of_pos (hopp hpR) hpos
      obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hpR
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, r, hr2, hr1⟩, hneg⟩
    · intro p _ q _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      obtain ⟨hpR, hneg⟩ := mem_filter.mp hp
      have hpos : 0 < sig p.2 := pos_of_mul_neg_of_neg (hopp hpR) hneg
      obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hpR
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, r, hr2, hr1⟩, hpos⟩, rfl⟩
  have hRA_le_A : RA.card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hpR, hpos⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpR).1).1, hpos⟩
    · intro p hp q hq hfst
      have hpR := (mem_filter.mp (mem_coe.mp hp)).1
      have hqR := (mem_filter.mp (mem_coe.mp hq)).1
      change p.1 = q.1 at hfst
      by_contra hne
      have h2ne : p.2 ≠ q.2 := fun h => hne (Prod.ext hfst h)
      obtain ⟨hpm, hpne, r1, hr1a, hr1b⟩ := mem_filter.mp hpR
      obtain ⟨hqm, hqne, r2, hr2a, hr2b⟩ := mem_filter.mp hqR
      have hp1 := mem_sdiff.mp (mem_product.mp hpm).1
      have hp2 := mem_sdiff.mp (mem_product.mp hpm).2
      have hq2 := mem_sdiff.mp (mem_product.mp hqm).2
      have hrr : r1 = r2 := radius_unique_at_insert hEc hp1.2 hr1a (hfst ▸ hr2a)
      subst r2
      exact three_insert_impossible gp.2 hEX hEc hp1.1 hp2.1 hq2.1 hp1.2 hp2.2 hq2.2
        hpne.symm (hfst ▸ hqne.symm) h2ne hr1a hr1b hr2b
  have hRA_le_B : RA.card ≤ B.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨hpR, hpos⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpR).1).2,
        neg_of_mul_neg_of_pos (hopp hpR) hpos⟩
    · intro p hp q hq hsnd
      have hpR := (mem_filter.mp (mem_coe.mp hp)).1
      have hqR := (mem_filter.mp (mem_coe.mp hq)).1
      change p.2 = q.2 at hsnd
      by_contra hne
      have h1ne : p.1 ≠ q.1 := fun h => hne (Prod.ext h hsnd)
      obtain ⟨hpm, hpne, r1, hr1a, hr1b⟩ := mem_filter.mp hpR
      obtain ⟨hqm, hqne, r2, hr2a, hr2b⟩ := mem_filter.mp hqR
      have hp1 := mem_sdiff.mp (mem_product.mp hpm).1
      have hp2 := mem_sdiff.mp (mem_product.mp hpm).2
      have hq1 := mem_sdiff.mp (mem_product.mp hqm).1
      have hrr : r1 = r2 := radius_unique_at_insert hEc hp2.2 hr1b (hsnd ▸ hr2b)
      subst r2
      exact three_insert_impossible gp.2 hEX hEc hp2.1 hp1.1 hq1.1 hp2.2 hp1.2 hq1.2
        hpne (hsnd ▸ hqne) h1ne hr1b hr1a hr2a
  have hRc : R.card = 2 * RA.card := by
    rw [hR_split, card_union_of_disjoint hdisj, hRA_eq_RB]; omega
  change Q.card ≤ 2 * min A.card B.card
  rw [← hRQ, hRc]
  omega

-- 3-edge fan path / parallelogram theorem

private lemma fan_path3_u {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {b₁ b₂ b₃ b₄ v : ℝ²}
    (hb₁ : b₁ ∈ X) (hb₂ : b₂ ∈ X) (hb₃ : b₃ ∈ X) (hb₄ : b₄ ∈ X)
    (h4 : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4)
    (hv : v ∈ X \ {b₁, b₂, b₃, b₄}) {r : ℝ}
    (h12 : OnCircleOfRadius {v, b₁, b₂} r)
    (h23 : OnCircleOfRadius {v, b₂, b₃} r)
    (h34 : OnCircleOfRadius {v, b₃, b₄} r) :
    ∃ o₂ : ℝ²,
      dist v o₂ = r ∧ dist b₂ o₂ = r ∧ dist b₃ o₂ = r ∧
      dist (o₂ - v) 0 = r ∧ dist (o₂ - v) (b₂ - b₁) = r ∧ dist (o₂ - v) (b₃ - b₄) = r := by
  obtain ⟨h12n, h13n, h14n, h23n, h24n, h34n⟩ := distinct4 h4
  obtain ⟨hvX, hvB⟩ := mem_sdiff.mp hv
  have hv1 : v ≠ b₁ := fun h => hvB (by simp [h])
  have hv2 : v ≠ b₂ := fun h => hvB (by simp [h])
  have hv3 : v ≠ b₃ := fun h => hvB (by simp [h])
  have hv4 : v ≠ b₄ := fun h => hvB (by simp [h])
  obtain ⟨o₁, ho₁⟩ := h12
  obtain ⟨o₂, ho₂⟩ := h23
  obtain ⟨o₃, ho₃⟩ := h34
  have ho12 : o₁ ≠ o₂ := fun heq =>
    four_not_on_one gp
      (insert_subset hvX (insert_subset hb₁ (insert_subset hb₂ (singleton_subset_iff.mpr hb₃))))
      hv1 hv2 hv3 h12n h13n h23n o₁ r
      (ho₁ v (by simp)) (ho₁ b₁ (by simp)) (ho₁ b₂ (by simp)) (heq ▸ ho₂ b₃ (by simp))
  have ho23 : o₂ ≠ o₃ := fun heq =>
    four_not_on_one gp
      (insert_subset hvX (insert_subset hb₂ (insert_subset hb₃ (singleton_subset_iff.mpr hb₄))))
      hv2 hv3 hv4 h23n h24n h34n o₂ r
      (ho₂ v (by simp)) (ho₂ b₂ (by simp)) (ho₂ b₃ (by simp)) (heq ▸ ho₃ b₄ (by simp))
  have hsum12 : v + b₂ = o₁ + o₂ :=
    chord_sum hv2 ho12 (ho₁ v (by simp)) (ho₂ v (by simp)) (ho₁ b₂ (by simp)) (ho₂ b₂ (by simp))
  have hsum23 : v + b₃ = o₂ + o₃ :=
    chord_sum hv3 ho23 (ho₂ v (by simp)) (ho₃ v (by simp)) (ho₂ b₃ (by simp)) (ho₃ b₃ (by simp))
  have ho1_eq : o₁ = v + b₂ - o₂ := by rw [hsum12]; abel
  have ho3_eq : o₃ = v + b₃ - o₂ := by rw [hsum23]; abel
  refine ⟨o₂, ho₂ v (by simp), ho₂ b₂ (by simp), ho₂ b₃ (by simp), ?_, ?_, ?_⟩
  · rw [dist_zero_right, ← dist_eq_norm, dist_comm]; exact ho₂ v (by simp)
  · have h1 := ho₁ b₁ (by simp)
    rw [ho1_eq, dist_eq_norm] at h1
    rw [dist_eq_norm]
    convert h1 using 1
    congr 1; abel
  · have h3 := ho₃ b₄ (by simp)
    rw [ho3_eq, dist_eq_norm] at h3
    rw [dist_eq_norm]
    convert h3 using 1
    congr 1; abel

private lemma fan_path3_dichotomy {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {b₁ b₂ b₃ b₄ : ℝ²} (hb₁ : b₁ ∈ X) (hb₂ : b₂ ∈ X) (hb₃ : b₃ ∈ X) (hb₄ : b₄ ∈ X)
    (h4 : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
    (b₁ + b₃ = b₂ + b₄ ∧ ∀ v ∈ X \ {b₁, b₂, b₃, b₄}, ∀ t,
      OnCircleOfRadius {v, b₁, b₂} t → OnCircleOfRadius {v, b₂, b₃} t →
      OnCircleOfRadius {v, b₃, b₄} t → OnCircleOfRadius {v, b₄, b₁} t) ∨
    (b₁ + b₃ ≠ b₂ + b₄ ∧ ((X \ {b₁, b₂, b₃, b₄}).filter (fun v => ∃ t,
      OnCircleOfRadius {v, b₁, b₂} t ∧ OnCircleOfRadius {v, b₂, b₃} t ∧
      OnCircleOfRadius {v, b₃, b₄} t)).card ≤ 2) := by
  obtain ⟨h12n, _, _, h23n, _, h34n⟩ := distinct4 h4
  by_cases hpar : b₁ + b₃ = b₂ + b₄
  · left
    refine ⟨hpar, fun v hv t h12 h23 h34 => ?_⟩
    obtain ⟨o₂, _, hbo2, hco2, _, hu12, _⟩ := fan_path3_u gp hb₁ hb₂ hb₃ hb₄ h4 hv h12 h23 h34
    refine ⟨o₂ - (b₂ - b₁), fun x hx => ?_⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx <;> subst x
    · rw [dist_eq_norm] at hu12 ⊢
      convert hu12 using 1
      rw [← norm_neg]; congr 1; abel
    · rw [dist_eq_norm] at hco2 ⊢
      convert hco2 using 1
      congr 1
      have h3 : b₄ + b₂ - b₁ = b₃ := by rw [add_comm b₄ b₂, ← hpar]; abel
      calc b₄ - (o₂ - (b₂ - b₁)) = (b₄ + b₂ - b₁) - o₂ := by abel
        _ = b₃ - o₂ := by rw [h3]
    · rw [dist_eq_norm] at hbo2 ⊢
      convert hbo2 using 1
      congr 1; abel
  · right
    refine ⟨hpar, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, hv12, hv13, hv23⟩ := two_lt_card_iff.mp hlt
    obtain ⟨hv₁m, r₁, h1a, h1b, h1c⟩ := mem_filter.mp hv₁
    obtain ⟨hv₂m, r₂, h2a, h2b, h2c⟩ := mem_filter.mp hv₂
    obtain ⟨hv₃m, r₃, h3a, h3b, h3c⟩ := mem_filter.mp hv₃
    obtain ⟨o₁, _, hb1, hc1, hu10, hu11, hu12⟩ := fan_path3_u gp hb₁ hb₂ hb₃ hb₄ h4 hv₁m h1a h1b h1c
    obtain ⟨o₂, _, hb2, hc2, hu20, hu21, hu22⟩ := fan_path3_u gp hb₁ hb₂ hb₃ hb₄ h4 hv₂m h2a h2b h2c
    obtain ⟨o₃, _, hb3, hc3, hu30, hu31, hu32⟩ := fan_path3_u gp hb₁ hb₂ hb₃ hb₄ h4 hv₃m h3a h3b h3c
    have h0ne : (0 : ℝ²) ≠ b₂ - b₁ := fun h => h12n (sub_eq_zero.mp h.symm).symm
    have huniq {u u' : ℝ²} {r r' : ℝ}
        (h0 : dist u 0 = r) (h1 : dist u (b₂ - b₁) = r) (h2 : dist u (b₃ - b₄) = r)
        (h0' : dist u' 0 = r') (h1' : dist u' (b₂ - b₁) = r') (h2' : dist u' (b₃ - b₄) = r') :
        u = u' ∧ r = r' := by
      have huu : u = u' := by
        by_contra hne
        rcases two_distances hne h0ne
          ((dist_comm _ _).trans h0) ((dist_comm _ _).trans h1) ((dist_comm _ _).trans h2)
          ((dist_comm _ _).trans h0') ((dist_comm _ _).trans h1') ((dist_comm _ _).trans h2')
          with h | h
        · exact h34n (sub_eq_zero.mp h)
        · apply hpar
          calc b₁ + b₃ = b₁ + (b₄ + (b₃ - b₄)) := by abel
            _ = b₁ + (b₄ + (b₂ - b₁)) := by rw [h]
            _ = b₂ + b₄ := by abel
      exact ⟨huu, by rw [← h0, huu, h0']⟩
    obtain ⟨hu12_eq, hr12_eq⟩ := huniq hu10 hu11 hu12 hu20 hu21 hu22
    obtain ⟨hu13_eq, hr13_eq⟩ := huniq hu10 hu11 hu12 hu30 hu31 hu32
    have ho12 : o₁ ≠ o₂ := fun h => hv12 (by
      have hsub := congrArg (fun x => x - (o₁ - v₁)) h
      have e1 : o₁ - (o₁ - v₁) = v₁ := by abel
      have e2 : o₂ - (o₁ - v₁) = v₂ := by rw [hu12_eq]; abel
      exact e1.symm.trans (hsub.trans e2))
    have ho13 : o₁ ≠ o₃ := fun h => hv13 (by
      have hsub := congrArg (fun x => x - (o₁ - v₁)) h
      have e1 : o₁ - (o₁ - v₁) = v₁ := by abel
      have e2 : o₃ - (o₁ - v₁) = v₃ := by rw [hu13_eq]; abel
      exact e1.symm.trans (hsub.trans e2))
    have ho23 : o₂ ≠ o₃ := fun h => hv23 (by
      have hsub := congrArg (fun x => x - (o₂ - v₂)) h
      have e1 : o₂ - (o₂ - v₂) = v₂ := by abel
      have e2 : o₃ - (o₂ - v₂) = v₃ := by rw [← hu12_eq, hu13_eq]; abel
      exact e1.symm.trans (hsub.trans e2))
    rcases two_distances h23n ho12
      ((dist_comm _ _).trans hb1) ((dist_comm _ _).trans (hr12_eq ▸ hb2))
      ((dist_comm _ _).trans (hr13_eq ▸ hb3))
      ((dist_comm _ _).trans hc1) ((dist_comm _ _).trans (hr12_eq ▸ hc2))
      ((dist_comm _ _).trans (hr13_eq ▸ hc3)) with h | h
    · exact ho13 h.symm
    · exact ho23 h.symm

/-- Case 1 (monochromatic K4 present): strengthened global deficit and energy bounds, universal
bipartite chord-deficit bound, 3-edge fan path dichotomy, two dense radii at a vertex `a`, and a
saturated monochromatic four-point block `K` with at least 396 outside pairs avoiding its radius
at all four vertices. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let adj (P : Finset ℝ²) := ((((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (P ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card
  let Def' := ∑ P ∈ X.powersetCard 2, (34 - adj P)
  let E1 := ∑ v ∈ X, ∑ T ∈ (X.powersetCard 3).filter (v ∈ ·),
    (((X.powersetCard 3).filter (fun U => v ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)
  let F (v : ℝ²) (t : ℝ) := ((X.erase v).powersetCard 2).filter (fun P => OnCircleOfRadius (insert v P) t)
  let sig (u v z : ℝ²) := ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
    ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1))
  Def' ≤ 13320 → 257742 + 23 * Def' ≤ E1 → E1 + 18 * Def' ≤ 803862 →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  (∀ u ∈ X, ∀ v ∈ X.erase u, adj {u, v} ≤ 2 * min
    (((X \ {u, v}).filter (fun z => 0 < sig u v z)).card)
    (((X \ {u, v}).filter (fun z => sig u v z < 0)).card)) →
  (∀ b₁ ∈ X, ∀ b₂ ∈ X, ∀ b₃ ∈ X, ∀ b₄ ∈ X, ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4 →
    (b₁ + b₃ = b₂ + b₄ ∧ ∀ v ∈ X \ {b₁, b₂, b₃, b₄}, ∀ t,
      OnCircleOfRadius {v, b₁, b₂} t → OnCircleOfRadius {v, b₂, b₃} t →
      OnCircleOfRadius {v, b₃, b₄} t → OnCircleOfRadius {v, b₄, b₁} t) ∨
    (b₁ + b₃ ≠ b₂ + b₄ ∧ ((X \ {b₁, b₂, b₃, b₄}).filter (fun v => ∃ t,
      OnCircleOfRadius {v, b₁, b₂} t ∧ OnCircleOfRadius {v, b₂, b₃} t ∧
      OnCircleOfRadius {v, b₃, b₄} t)).card ≤ 2)) →
  ∀ a ∈ X, ∀ r s : ℝ, r ≠ s → 13 ≤ (F a r).card → 13 ≤ (F a s).card →
  ∀ K ⊆ X, K.card = 4 → ∀ t : ℝ, (∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T t) →
  (∀ P ⊆ K, P.card = 2 → ∀ z ∈ X \ K, ¬ OnCircleOfRadius (insert z P) t) →
  396 ≤ (((X \ K).powersetCard 2).filter (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) t)).card →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- Case 2 (globally no monochromatic K4): strengthened global deficit and energy bounds,
universal bipartite chord-deficit bound, 3-edge fan path dichotomy, every fan triangle-free, and
two six-edge matchings at distinct dense radii `r` and `s` of `a`. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let adj (P : Finset ℝ²) := ((((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (P ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card
  let Def' := ∑ P ∈ X.powersetCard 2, (34 - adj P)
  let E1 := ∑ v ∈ X, ∑ T ∈ (X.powersetCard 3).filter (v ∈ ·),
    (((X.powersetCard 3).filter (fun U => v ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)
  let F (v : ℝ²) (t : ℝ) := ((X.erase v).powersetCard 2).filter (fun P => OnCircleOfRadius (insert v P) t)
  let sig (u v z : ℝ²) := ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
    ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1))
  Def' ≤ 13320 → 257742 + 23 * Def' ≤ E1 → E1 + 18 * Def' ≤ 803862 →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  (∀ u ∈ X, ∀ v ∈ X.erase u, adj {u, v} ≤ 2 * min
    (((X \ {u, v}).filter (fun z => 0 < sig u v z)).card)
    (((X \ {u, v}).filter (fun z => sig u v z < 0)).card)) →
  (∀ b₁ ∈ X, ∀ b₂ ∈ X, ∀ b₃ ∈ X, ∀ b₄ ∈ X, ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4 →
    (b₁ + b₃ = b₂ + b₄ ∧ ∀ v ∈ X \ {b₁, b₂, b₃, b₄}, ∀ t,
      OnCircleOfRadius {v, b₁, b₂} t → OnCircleOfRadius {v, b₂, b₃} t →
      OnCircleOfRadius {v, b₃, b₄} t → OnCircleOfRadius {v, b₄, b₁} t) ∨
    (b₁ + b₃ ≠ b₂ + b₄ ∧ ((X \ {b₁, b₂, b₃, b₄}).filter (fun v => ∃ t,
      OnCircleOfRadius {v, b₁, b₂} t ∧ OnCircleOfRadius {v, b₂, b₃} t ∧
      OnCircleOfRadius {v, b₃, b₄} t)).card ≤ 2)) →
  (∀ K ⊆ X, K.card = 4 → ∀ t : ℝ, ¬ ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T t) →
  ∀ a ∈ X, ∀ r s : ℝ, r ≠ s → 13 ≤ (F a r).card → 13 ≤ (F a s).card →
  ∀ M₁ ⊆ F a r, M₁.card = 6 → (M₁ : Set (Finset ℝ²)).Pairwise Disjoint →
  ∀ M₂ ⊆ F a s, M₂.card = 6 → (M₂ : Set (Finset ℝ²)).Pairwise Disjoint →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H3 := by
  intro hK4 hNoK4 X hX gp _hcount hhull henergy hfan htwo
  obtain ⟨a, ha, r, s, hrs, har, has⟩ := htwo
  let adj (P : Finset ℝ²) := ((((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (P ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card
  let Def' := ∑ P ∈ X.powersetCard 2, (34 - adj P)
  let E1 := ∑ v ∈ X, ∑ T ∈ (X.powersetCard 3).filter (v ∈ ·),
    (((X.powersetCard 3).filter (fun U => v ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)
  have hsum_adj : Def' + ∑ P ∈ X.powersetCard 2, adj P = 22644 := by
    dsimp only [Def']
    rw [← sum_add_distrib]
    have hcongr : ∑ P ∈ X.powersetCard 2, ((34 - adj P) + adj P) = ∑ _P ∈ X.powersetCard 2, 34 :=
      sum_congr rfl fun P hP => Nat.sub_add_cancel (adj_le_34 hX gp hP)
    rw [hcongr, sum_const, smul_eq_mul, card_powersetCard, hX]
    decide
  have h2D : 2 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card ≤
      ∑ P ∈ X.powersetCard 2, adj P := two_D_le_adj
  change 778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card + E1
    at henergy
  change E1 + 18 * Def' ≤ 803862 at hfan
  have hDef_le : Def' ≤ 13320 := by omega
  have hE1_lb : 257742 + 23 * Def' ≤ E1 := by omega
  have hbip : ∀ u ∈ X, ∀ v ∈ X.erase u, adj {u, v} ≤ 2 * min
      (((X \ {u, v}).filter (fun z => 0 < ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
        ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1)))).card)
      (((X \ {u, v}).filter (fun z => ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
        ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1)) < 0)).card) :=
    fun _ hu _ hv => adj_le_two_min_sig gp hu hv
  have hpath3 : ∀ b₁ ∈ X, ∀ b₂ ∈ X, ∀ b₃ ∈ X, ∀ b₄ ∈ X, ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4 →
      (b₁ + b₃ = b₂ + b₄ ∧ ∀ v ∈ X \ {b₁, b₂, b₃, b₄}, ∀ t,
        OnCircleOfRadius {v, b₁, b₂} t → OnCircleOfRadius {v, b₂, b₃} t →
        OnCircleOfRadius {v, b₃, b₄} t → OnCircleOfRadius {v, b₄, b₁} t) ∨
      (b₁ + b₃ ≠ b₂ + b₄ ∧ ((X \ {b₁, b₂, b₃, b₄}).filter (fun v => ∃ t,
        OnCircleOfRadius {v, b₁, b₂} t ∧ OnCircleOfRadius {v, b₂, b₃} t ∧
        OnCircleOfRadius {v, b₃, b₄} t)).card ≤ 2) :=
    fun _ hb₁ _ hb₂ _ hb₃ _ hb₄ h4 => fan_path3_dichotomy gp hb₁ hb₂ hb₃ hb₄ h4
  by_cases hmono : ∃ K ⊆ X, K.card = 4 ∧ ∃ t : ℝ, ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T t
  · obtain ⟨K, hKX, hKc, t, hfaces⟩ := hmono
    exact hK4 X hX gp hDef_le hE1_lb hfan hhull hbip hpath3 a ha r s hrs har has
      K hKX hKc t hfaces (saturated gp hKX hKc hfaces) (outside_pairs_396 hX gp hKX hKc t)
  · have hno : ∀ K ⊆ X, K.card = 4 → ∀ t : ℝ, ¬ ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T t :=
      fun K hKX hKc t hfaces => hmono ⟨K, hKX, hKc, t, hfaces⟩
    obtain ⟨M₁, hM₁sub, hM₁c, hM₁d⟩ := matching_six_of_no_K4 gp hno ha r har
    obtain ⟨M₂, hM₂sub, hM₂c, hM₂d⟩ := matching_six_of_no_K4 gp hno ha s has
    exact hNoK4 X hX gp hDef_le hE1_lb hfan hhull hbip hpath3 hno a ha r s hrs har has
      M₁ hM₁sub hM₁c hM₁d M₂ hM₂sub hM₂c hM₂d

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R1
