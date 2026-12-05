import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2
import Mathlib

-- Step Erdos827.erdos_827.variants.n_five_le.R2.H2.R1: reduction of Erdos827.erdos_827.variants.n_five_le.R2.H2
-- Credit: DavidZag
-- Reused code: counting, four-cycle parallelogram reflection, fan hyperbola, and hull geometry adapted
-- from upstream n_five_le reductions and proofs (@ivillar #4882, @Genbox #1550, Marcus Buffett #4926,
-- @lettucrisp #25886, and @bnb9001).

/-! # Reduction of Erdos 827 n_five_le.R2.H2

Reduces `Erdos827.erdos_827.variants.n_five_le.R2.H2` (`n 5 <= 37` remaining case at a vertex `a`)
to the range `288600 <= E1` split into monochromatic `K_4` present vs absent, discharging `E1 <= 288599`
via fan cycle counting, parallelogram reflection, and fan hyperbolas, and providing the degree,
shadow, adjacency, and convex-hull bounds. -/

namespace OMA.R2H2R1.Geo
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma dist_sq_two (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma det_ne_zero {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p₁ p₂ p₃ : ℝ²} (h₁ : p₁ ∈ X) (h₂ : p₂ ∈ X) (h₃ : p₃ ∈ X)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) ≠ 0 := by
  intro hdet
  have hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set ℝ²) := gp.1 h₁ h₂ h₃ h12 h23 h13
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₁, p₂ - p₁, ?_⟩
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz1 | hz2 | hz3
    · refine ⟨0, ?_⟩
      ext i
      simp [hz1]
    · refine ⟨1, ?_⟩
      ext i
      simp [hz2, vadd_eq_add]
    · rw [hz3]
      by_cases hx : p₂ 0 - p₁ 0 = 0
      · have hy : p₂ 1 - p₁ 1 ≠ 0 := by
          intro hy
          apply h12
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
          field_simp [hy]
          ring
        ext i; fin_cases i
        · exact hp0.symm
        · exact hp1.symm
      · let t0 := (p₃ 0 - p₁ 0) / (p₂ 0 - p₁ 0)
        refine ⟨t0, ?_⟩
        have hp0 : (t0 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
          simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hx]
          ring
        have hp1 : (t0 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
          simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hx]
          linarith
        ext i; fin_cases i
        · exact hp0.symm
        · exact hp1.symm

lemma distinct4 {α : Type*} [DecidableEq α] {b₁ b₂ b₃ b₄ : α}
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

lemma reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

lemma chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

lemma reflect_circle (p q : ℝ²) {S S' : Finset ℝ²} (hS : ∀ y ∈ S', p + q - y ∈ S) (s : ℝ) :
    OnCircleOfRadius S s → OnCircleOfRadius S' s := by
  rintro ⟨o, ho⟩
  refine ⟨p + q - o, fun y hy => ?_⟩
  have := ho _ (hS y hy)
  rw [← this, dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1
  abel

lemma centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma fan_parallelogram {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
    rw [hb, hc, hd, he]; abel
  have k := congrArg (fun z => z - (a + a)) this
  have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
  have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
  change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
  rw [l, m] at k
  exact k

end OMA.R2H2R1.Geo

namespace OMA.R2H2R1.Count
open Finset OMA.CircumradiusOverlap OMA.R2H2R1.Geo
open scoped Classical
variable {α : Type*} [DecidableEq α]

private lemma card_filter_prod {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (T : Finset γ) (P : β → γ → Prop) [∀ b c, Decidable (P b c)] :
    ((S ×ˢ T).filter (fun x => P x.1 x.2)).card = ∑ b ∈ S, (T.filter (P b)).card := by
  simp only [card_filter, sum_product]

lemma Gv_card (X : Finset α) (hX : X.card = 37) {a : α} (ha : a ∈ X) :
    ((X.powersetCard 3).filter (a ∈ ·)).card = 630 := by
  have eq : ((X.powersetCard 3).filter (a ∈ ·)) =
      ((X.erase a).powersetCard 2).image (insert a) := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨TX, T3⟩, haT⟩
      refine ⟨T.erase a, ⟨?_, ?_⟩, insert_erase haT⟩
      · intro x hx
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1, TX (erase_subset _ _ hx)⟩
      · rw [card_erase_of_mem haT, T3]
    · rintro ⟨B, ⟨BX, B2⟩, rfl⟩
      have anB : a ∉ B := fun h => notMem_erase a X (BX h)
      exact ⟨⟨insert_subset ha (BX.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem anB, B2]⟩, mem_insert_self _ _⟩
  rw [eq, card_image_of_injOn]
  · rw [card_powersetCard, card_erase_of_mem ha, hX]
    decide
  · intro B hB B' hB' h
    have anB : a ∉ B := fun k => notMem_erase a X ((mem_powersetCard.mp hB).1 k)
    have anB' : a ∉ B' := fun k => notMem_erase a X ((mem_powersetCard.mp hB').1 k)
    have e := congrArg (fun S => S.erase a) h
    rwa [erase_insert anB, erase_insert anB'] at e

lemma fan_degree' (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (r : ℝ) (b : α) :
    ((((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r).filter (b ∈ ·)).card ≤ 2 := by
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases inU : b ∈ L.biUnion id
  · obtain ⟨B0, hB0, hbB0⟩ := mem_biUnion.mp inU
    have hb : b ∈ X.erase a := (mem_powersetCard.mp (mem_filter.mp hB0).1).1 hbB0
    have ba : b ≠ a := (mem_erase.mp hb).1
    let P : Finset α := {a, b}
    have sz : P.card = 2 := card_pair ba.symm
    have hP : P ⊆ X := insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hb).2)
    let T := (X \ P).filter fun z => c (insert z P) = r
    have sub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b, z} : Finset α)) := by
      intro B h
      obtain ⟨hB, bB⟩ := mem_filter.mp h
      obtain ⟨hB, col⟩ := mem_filter.mp hB
      obtain ⟨inV, szB⟩ := mem_powersetCard.mp hB
      obtain ⟨z, ne, w, eq⟩ := card_eq_two.mp szB
      rcases (show b = z ∨ b = ne by simpa [eq] using bB) with e | e
      · subst z
        have hn := mem_erase.mp (inV (show ne ∈ B by simp [eq]))
        exact mem_image.mpr ⟨ne, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2, by simp [P, hn.1, w.symm]⟩,
          by convert col using 2; ext x; simp [P, eq]; tauto⟩, eq.symm⟩
      · subst ne
        have hn := mem_erase.mp (inV (show z ∈ B by simp [eq]))
        exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2, by simp [P, hn.1, w]⟩,
          by convert col using 2; ext x; simp [P, eq]; tauto⟩, by rw [eq, pair_comm]⟩
    exact (card_le_card sub).trans (card_image_le.trans (edges P hP sz r))
  · have empty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B h
      obtain ⟨hB, hb⟩ := mem_filter.mp h
      exact inU (mem_biUnion.mpr ⟨B, hB, hb⟩)
    simp [empty]

lemma fan_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (r : ℝ) :
    (((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r).card ≤ 36 := by
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r
  change L.card ≤ 36
  have deg (b : α) : (L.filter (b ∈ ·)).card ≤ 2 := fan_degree' X c edges ha r b
  have ex := exchange (X.erase a) L (fun b B => b ∈ B)
  have each (B) (hB : B ∈ L) : ((X.erase a).filter (· ∈ B)).card = 2 := by
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp (mem_filter.mp hB).1
    rw [← sz]; congr 1; ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  rw [sum_congr rfl each, sum_const, smul_eq_mul] at ex
  have up : ∑ b ∈ X.erase a, (L.filter (b ∈ ·)).card ≤ ∑ _b ∈ X.erase a, 2 :=
    sum_le_sum fun b _ => deg b
  rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hX] at up
  omega

lemma ex_vertex_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (R : Finset ℝ)
    (thin : ∀ r, r ∉ R → (((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r).card ≤ 12) :
    ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤ 864 * R.card := by
  have conv : ∀ r, (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r) =
      ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T = r) := by
    intro r
    congr 1
    exact filter_congr (fun T _ => singleton_subset_iff.symm)
  have m36 : ∀ r, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)).card ≤ 36 := by
    intro r
    rw [conv]
    exact (vertex_fiber X c a r).trans (fan_le X c hX edges ha r)
  have term : ∀ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤
      if c g ∈ R then 24 else 0 := by
    intro g _
    split_ifs with h
    · have := m36 (c g); omega
    · have := (vertex_fiber X c a (c g)).trans (thin (c g) h)
      rw [← conv] at this
      omega
  refine (sum_le_sum term).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have sub : (((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R) ⊆
      R.biUnion (fun r => (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)) := by
    intro g hg
    obtain ⟨hg, hR⟩ := mem_filter.mp hg
    exact mem_biUnion.mpr ⟨c g, hR, mem_filter.mpr ⟨hg, rfl⟩⟩
  have le : ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R)).card ≤ 36 * R.card := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc _ ≤ ∑ r ∈ R, 36 := sum_le_sum (fun r _ => m36 r)
      _ = 36 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

lemma adj_at_deg_le_two (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {g : Finset α} (hg : g ∈ (X.powersetCard 3).filter (a ∈ ·)) :
    (((X.powersetCard 3).filter (a ∈ ·)).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤ 2 := by
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  obtain ⟨hg3, hag⟩ := mem_filter.mp hg
  obtain ⟨gX, g3⟩ := mem_powersetCard.mp hg3
  have ge2 : (g.erase a).card = 2 := by rw [card_erase_of_mem hag, g3]
  obtain ⟨u, v, uv, huv⟩ := card_eq_two.mp ge2
  have uX : u ∈ X := gX (erase_subset _ _ (by rw [huv]; simp))
  have vX : v ∈ X := gX (erase_subset _ _ (by rw [huv]; simp))
  have au : a ≠ u := (mem_erase.mp (by rw [huv]; simp : u ∈ g.erase a)).1.symm
  have av : a ≠ v := (mem_erase.mp (by rw [huv]; simp : v ∈ g.erase a)).1.symm
  have side (x : α) (hx : x ∈ X) (ax : a ≠ x) (hxg : x ∈ g) :
      (Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ x ∈ w)).card ≤ 1 := by
    have B2 : ({a, x} : Finset α).card = 2 := card_pair ax
    have BX' : ({a, x} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hx)
    have fib := edge_fiber X {a, x} c (c g) B2 (edges _ BX' B2 (c g))
    have gmem : g ∈ (((X.powersetCard 3).filter ({a, x} ⊆ ·)).filter (fun T => c T = c g)) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hg3, ?_⟩, rfl⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hag
      · rwa [mem_singleton.mp hz]
    have sub : Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ x ∈ w) ⊆
        (((X.powersetCard 3).filter ({a, x} ⊆ ·)).filter (fun T => c T = c g)).erase g := by
      intro w hw
      obtain ⟨hwG, ne, col, xw⟩ := mem_filter.mp hw
      obtain ⟨hw3, haw⟩ := mem_filter.mp hwG
      refine mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_filter.mpr ⟨hw3, ?_⟩, col⟩⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact haw
      · rwa [mem_singleton.mp hz]
    have le1 := card_le_card sub
    rw [card_erase_of_mem gmem] at le1
    omega
  have split : Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2) ⊆
      Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ u ∈ w) ∪
      Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ v ∈ w) := by
    intro w hw
    obtain ⟨hwG, ne, col, i2⟩ := mem_filter.mp hw
    obtain ⟨hw3, haw⟩ := mem_filter.mp hwG
    have ai : a ∈ g ∩ w := mem_inter.mpr ⟨hag, haw⟩
    have pos : 0 < ((g ∩ w).erase a).card := by rw [card_erase_of_mem ai, i2]; decide
    obtain ⟨z, hz⟩ := card_pos.mp pos
    obtain ⟨az, hzw⟩ := mem_erase.mp hz
    have zg : z ∈ g.erase a := mem_erase.mpr ⟨az, (mem_inter.mp hzw).1⟩
    rw [huv] at zg
    rcases mem_insert.mp zg with rfl | zg
    · exact mem_union_left _ (mem_filter.mpr ⟨hwG, ne, col, (mem_inter.mp hzw).2⟩)
    · rw [mem_singleton.mp zg] at hzw
      exact mem_union_right _ (mem_filter.mpr ⟨hwG, ne, col, (mem_inter.mp hzw).2⟩)
  have c1 := side u uX au (erase_subset _ _ (by rw [huv]; simp))
  have c2 := side v vX av (erase_subset _ _ (by rw [huv]; simp))
  exact (card_le_card split).trans ((card_union_le _ _).trans (by omega))

lemma class_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) (r : ℝ) :
    ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card ≤ 4 := by
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have dbl := exchange Q ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)) (fun u e => u ∈ e)
  have rhs : ∀ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r),
      (Q.filter (fun u => u ∈ e)).card = 2 := by
    intro e he
    obtain ⟨eQ, e2⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    have : Q.filter (fun u => u ∈ e) = e := by
      ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨eQ h, h⟩⟩
    rw [this, e2]
  have lhs : ∀ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 2 := by
    intro u hu
    have uX : u ∈ X := erase_subset a X (QX hu)
    have au : a ≠ u := fun h => by rw [← h] at hu; exact notMem_erase a X (QX hu)
    have B2 : ({a, u} : Finset α).card = 2 := card_pair au
    have BX : ({a, u} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr uX)
    have fib := edge_fiber X {a, u} c r B2 (edges _ BX B2 r)
    refine le_trans (card_le_card_of_injOn (fun e => insert a e) ?_ ?_) fib
    · intro e he
      obtain ⟨he, ue⟩ := mem_filter.mp he
      obtain ⟨he, col⟩ := mem_filter.mp he
      obtain ⟨eQ, e2⟩ := mem_powersetCard.mp he
      have ae : a ∉ e := fun h => notMem_erase a X (QX (eQ h))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, col⟩
      · exact insert_subset ha (eQ.trans (QX.trans (erase_subset a X)))
      · rw [card_insert_of_notMem ae, e2]
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · rw [mem_singleton.mp hx]; exact mem_insert_of_mem ue
    · intro e he e' he' h
      have ae : a ∉ e := fun k => notMem_erase a X (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).1).1).1 k))
      have ae' : a ∉ e' := fun k => notMem_erase a X (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he').1).1).1 k))
      have := congrArg (fun S => S.erase a) h
      rwa [erase_insert ae, erase_insert ae'] at this
  have top : ∑ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 8 := by
    calc _ ≤ ∑ _u ∈ Q, 2 := sum_le_sum lhs
      _ = 8 := by rw [sum_const, Q4, smul_eq_mul]
  have bot : 2 * ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card =
      ∑ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r), (Q.filter (fun u => u ∈ e)).card := by
    rw [sum_congr rfl rhs, sum_const, smul_eq_mul, mul_comm]
  omega

private lemma cyc_pair_cyc (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    let Ga := (X.powersetCard 3).filter (a ∈ ·)
    let mid (x : Finset α × Finset α) :=
      Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
    let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
      x.1 ∪ x.2 = insert a Q ∧ 2 ≤ (mid x).card)
    ∀ x ∈ M2, ∃ b₁ b₂ b₃ b₄ : α, Q = {b₁, b₂, b₃, b₄} ∧
      x.1 = {a, b₁, b₂} ∧ x.2 = {a, b₃, b₄} ∧
      {a, b₂, b₃} ∈ mid x ∧ {a, b₄, b₁} ∈ mid x := by
  dsimp only
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  let mid (x : Finset α × Finset α) :=
    Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
  let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
    x.1 ∪ x.2 = insert a Q ∧ 2 ≤ (mid x).card)
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have anQ : a ∉ Q := fun h => notMem_erase a X (QX h)
  · intro x hx
    obtain ⟨hxP, ne, col, i1, un, m2⟩ := mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨x1_3, ax1⟩ := mem_filter.mp hx1
    obtain ⟨x2_3, ax2⟩ := mem_filter.mp hx2
    have c1 : (x.1.erase a).card = 2 := by rw [card_erase_of_mem ax1, (mem_powersetCard.mp x1_3).2]
    have c2 : (x.2.erase a).card = 2 := by rw [card_erase_of_mem ax2, (mem_powersetCard.mp x2_3).2]
    obtain ⟨b₁, b₂, d12, hb12⟩ := card_eq_two.mp c1
    obtain ⟨b₃, b₄, d34, hb34⟩ := card_eq_two.mp c2
    have e1 : x.1 = {a, b₁, b₂} := by
      have : x.1 = insert a (x.1.erase a) := (insert_erase ax1).symm
      rw [this, hb12]
    have e2 : x.2 = {a, b₃, b₄} := by
      have : x.2 = insert a (x.2.erase a) := (insert_erase ax2).symm
      rw [this, hb34]
    have Qeq : Q = {b₁, b₂, b₃, b₄} := by
      have hQ1 : Q = (insert a Q).erase a := (erase_insert anQ).symm
      rw [hQ1, ← un]
      ext z
      simp only [mem_erase, mem_union, e1, e2, mem_insert, mem_singleton]
      constructor
      · rintro ⟨za, hz⟩
        rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact (za rfl).elim
        · simp
        · simp
        · exact (za rfl).elim
        · simp
        · simp
      · rintro (rfl | rfl | rfl | rfl)
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb12]; simp : z ∈ x.1.erase a)).1 e
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb12]; simp : z ∈ x.1.erase a)).1 e
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb34]; simp : z ∈ x.2.erase a)).1 e
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb34]; simp : z ∈ x.2.erase a)).1 e
    obtain ⟨dd12, dd13, dd14, dd23, dd24, dd34⟩ := distinct4 (Qeq ▸ Q4)
    have ab1 : a ≠ b₁ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have ab2 : a ≠ b₂ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have ab3 : a ≠ b₃ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have ab4 : a ≠ b₄ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have mid_shape : ∀ h ∈ mid x, h = {a, b₁, b₃} ∨ h = {a, b₁, b₄} ∨ h = {a, b₂, b₃} ∨ h = {a, b₂, b₄} := by
      intro h hh
      obtain ⟨hhG, hne1, hcol, hi1, hne2, hi2⟩ := mem_filter.mp hh
      obtain ⟨hh3, ah⟩ := mem_filter.mp hhG
      have h1pos : 0 < ((x.1 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ah⟩), hi1]; decide
      have h2pos : 0 < ((x.2 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax2, ah⟩), hi2]; decide
      obtain ⟨u, hu⟩ := card_pos.mp h1pos
      obtain ⟨v, hv⟩ := card_pos.mp h2pos
      obtain ⟨au, hu⟩ := mem_erase.mp hu
      obtain ⟨av, hv⟩ := mem_erase.mp hv
      have hu1 : u ∈ x.1.erase a := mem_erase.mpr ⟨au, (mem_inter.mp hu).1⟩
      have hv2 : v ∈ x.2.erase a := mem_erase.mpr ⟨av, (mem_inter.mp hv).1⟩
      have uv : u ≠ v := by
        intro e; subst e
        have u12 : u ∈ (x.1 ∩ x.2).erase a := mem_erase.mpr ⟨au, mem_inter.mpr ⟨(mem_inter.mp hu).1, (mem_inter.mp hv).1⟩⟩
        have e0 : (x.1 ∩ x.2).erase a = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), i1])
        rw [e0] at u12; exact absurd u12 (notMem_empty _)
      have hsub : ({a, u, v} : Finset α) ⊆ h := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ah
        · exact (mem_inter.mp hu).2
        · exact (mem_inter.mp hv).2
      have hcard : ({a, u, v} : Finset α).card = 3 := card_eq_three.mpr ⟨a, u, v, au.symm, av.symm, uv, rfl⟩
      have heq : h = {a, u, v} := (eq_of_subset_of_card_le hsub (by rw [hcard, (mem_powersetCard.mp hh3).2])).symm
      rw [hb12] at hu1; rw [hb34] at hv2
      rcases mem_insert.mp hu1 with rfl | hu1 <;> rcases mem_insert.mp hv2 with rfl | hv2
      · left; exact heq
      · rw [mem_singleton.mp hv2] at heq; right; left; exact heq
      · rw [mem_singleton.mp hu1] at heq; right; right; left; exact heq
      · rw [mem_singleton.mp hu1, mem_singleton.mp hv2] at heq; right; right; right; exact heq
    have no_common : ∀ u ∈ ({b₁, b₂, b₃, b₄} : Finset α), ∀ v₁ v₂ : α,
        u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ → {a, u, v₁} ∈ X.powersetCard 3 → {a, u, v₂} ∈ X.powersetCard 3 →
        ∀ v₃ : α, u ≠ v₃ → v₁ ≠ v₃ → v₂ ≠ v₃ → {a, u, v₃} ∈ X.powersetCard 3 →
        c {a, u, v₁} = c x.1 → c {a, u, v₂} = c x.1 → c {a, u, v₃} = c x.1 → False := by
      intro u hu v₁ v₂ uv1 uv2 v12 hv1 hv2 v₃ uv3 v13 v23 hv3 c1eq c2eq c3eq
      have uX : u ∈ X := erase_subset _ _ (QX (Qeq ▸ hu))
      have au : a ≠ u := fun e => anQ (Qeq ▸ e ▸ hu)
      have B2 : ({a, u} : Finset α).card = 2 := card_pair au
      have BX : ({a, u} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr uX)
      have ed := edges {a, u} BX B2 (c x.1)
      have mem_of (v : α) (uv : u ≠ v) (hv : {a, u, v} ∈ X.powersetCard 3) (cv : c {a, u, v} = c x.1) :
          v ∈ (X \ {a, u}).filter (fun z => c (insert z {a, u}) = c x.1) := by
        have hsub := (mem_powersetCard.mp hv).1
        have h3 := (mem_powersetCard.mp hv).2
        have av : a ≠ v := by
          intro e
          have heq3 : ({a, u, v} : Finset α) = {u, a} := by rw [← e]; ext z; simp only [mem_insert, mem_singleton]; tauto
          have cle := heq3 ▸ (card_le_two : ({u, a} : Finset α).card ≤ 2)
          omega
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsub (by simp), by simp [av.symm, uv.symm]⟩, ?_⟩
        have eq_vau : insert v ({a, u} : Finset α) = {a, u, v} := by
          ext z; simp only [mem_insert, mem_singleton]; tauto
        rw [eq_vau]
        exact cv
      have sub3 : ({v₁, v₂, v₃} : Finset α) ⊆ (X \ {a, u}).filter (fun z => c (insert z {a, u}) = c x.1) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_of _ uv1 hv1 c1eq
        · exact mem_of _ uv2 hv2 c2eq
        · exact mem_of _ uv3 hv3 c3eq
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨v₁, v₂, v₃, v12, v13, v23, rfl⟩] at c3
      omega
    obtain ⟨hA, hhA, hB, hhB, hAB⟩ := one_lt_card.mp m2
    have mem3 (p q : α) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) : {a, p, q} ∈ X.powersetCard 3 := by
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha
        · exact erase_subset _ _ (QX hp)
        · exact erase_subset _ _ (QX hq)
      · exact card_eq_three.mpr ⟨a, p, q, fun e => anQ (e ▸ hp), fun e => anQ (e ▸ hq), hpq, rfl⟩
    have sw (p q : α) : ({a, p, q} : Finset α) = {a, q, p} := by rw [pair_comm p q]
    have hb1Q : b₁ ∈ Q := by rw [Qeq]; simp
    have hb2Q : b₂ ∈ Q := by rw [Qeq]; simp
    have hb3Q : b₃ ∈ Q := by rw [Qeq]; simp
    have hb4Q : b₄ ∈ Q := by rw [Qeq]; simp
    have hx1_eq : ({a, b₁, b₂} : Finset α) ∈ X.powersetCard 3 := e1 ▸ x1_3
    have hx2_eq : ({a, b₃, b₄} : Finset α) ∈ X.powersetCard 3 := e2 ▸ x2_3
    have cx1 : c {a, b₁, b₂} = c x.1 := by rw [← e1]
    have cx2 : c {a, b₃, b₄} = c x.1 := by rw [← e2]; exact col
    have not_both : ∀ h ∈ mid x, h = {a, b₁, b₃} → ∀ h' ∈ mid x, h' ≠ {a, b₁, b₄} ∧ h' ≠ {a, b₂, b₃} := by
      intro h hh eh h' hh'
      have ch := (mem_filter.mp hh).2.2.1
      have ch' := (mem_filter.mp hh').2.2.1
      rw [eh] at ch
      refine ⟨?_, ?_⟩
      · intro eh'
        rw [eh'] at ch'
        exact no_common b₁ (by simp) b₂ b₃ dd12 dd13 dd23 hx1_eq
          (mem3 b₁ b₃ hb1Q hb3Q dd13)
          b₄ dd14 dd24 dd34 (mem3 b₁ b₄ hb1Q hb4Q dd14)
          cx1 ch ch'
      · intro eh'
        rw [eh'] at ch'
        exact no_common b₃ (by simp) b₄ b₁ dd34 dd13.symm dd14.symm hx2_eq
          (mem3 b₃ b₁ hb3Q hb1Q dd13.symm)
          b₂ dd23.symm dd24.symm dd12
          (mem3 b₃ b₂ hb3Q hb2Q dd23.symm)
          cx2 (by rw [sw b₃ b₁]; exact ch) (by rw [sw b₃ b₂]; exact ch')
    have not_both2 : ∀ h ∈ mid x, h = {a, b₁, b₄} → ∀ h' ∈ mid x, h' ≠ {a, b₂, b₄} := by
      intro h hh eh h' hh' eh'
      have ch := (mem_filter.mp hh).2.2.1
      have ch' := (mem_filter.mp hh').2.2.1
      rw [eh] at ch; rw [eh'] at ch'
      exact no_common b₄ (by simp) b₃ b₁ dd34.symm dd14.symm dd13.symm
        (sw b₄ b₃ ▸ hx2_eq)
        (mem3 b₄ b₁ hb4Q hb1Q dd14.symm)
        b₂ dd24.symm dd23.symm dd12
        (mem3 b₄ b₂ hb4Q hb2Q dd24.symm)
        (by rw [sw b₄ b₃]; exact cx2)
        (by rw [sw b₄ b₁]; exact ch)
        (by rw [sw b₄ b₂]; exact ch')
    have not_both3 : ∀ h ∈ mid x, h = {a, b₂, b₃} → ∀ h' ∈ mid x, h' ≠ {a, b₂, b₄} := by
      intro h hh eh h' hh' eh'
      have ch := (mem_filter.mp hh).2.2.1
      have ch' := (mem_filter.mp hh').2.2.1
      rw [eh] at ch; rw [eh'] at ch'
      exact no_common b₂ (by simp) b₁ b₃ dd12.symm dd23 dd13
        (sw b₂ b₁ ▸ hx1_eq)
        (mem3 b₂ b₃ hb2Q hb3Q dd23)
        b₄ dd24 dd14 dd34 (mem3 b₂ b₄ hb2Q hb4Q dd24)
        (by rw [sw b₂ b₁]; exact cx1) ch ch'
    have not13_14 : ¬ ({a, b₁, b₃} ∈ mid x ∧ {a, b₁, b₄} ∈ mid x) :=
      fun ⟨h1, h2⟩ => (not_both _ h1 rfl _ h2).1 rfl
    have not13_23 : ¬ ({a, b₁, b₃} ∈ mid x ∧ {a, b₂, b₃} ∈ mid x) :=
      fun ⟨h1, h2⟩ => (not_both _ h1 rfl _ h2).2 rfl
    have not14_24 : ¬ ({a, b₁, b₄} ∈ mid x ∧ {a, b₂, b₄} ∈ mid x) :=
      fun ⟨h1, h2⟩ => not_both2 _ h1 rfl _ h2 rfl
    have not23_24 : ¬ ({a, b₂, b₃} ∈ mid x ∧ {a, b₂, b₄} ∈ mid x) :=
      fun ⟨h1, h2⟩ => not_both3 _ h1 rfl _ h2 rfl
    have two_of (p q : Finset α) (hp : p ∈ mid x) (hq : q ∈ mid x) (hpq : p ≠ q) :
        ({a, b₁, b₃} ∈ mid x ∧ {a, b₂, b₄} ∈ mid x) ∨
        ({a, b₁, b₄} ∈ mid x ∧ {a, b₂, b₃} ∈ mid x) := by
      rcases mid_shape p hp with rfl | rfl | rfl | rfl
      · rcases mid_shape q hq with h | h | h | h
        · exact absurd h.symm hpq
        · exact absurd ⟨hp, h ▸ hq⟩ not13_14
        · exact absurd ⟨hp, h ▸ hq⟩ not13_23
        · exact Or.inl ⟨hp, h ▸ hq⟩
      · rcases mid_shape q hq with h | h | h | h
        · exact absurd ⟨h ▸ hq, hp⟩ not13_14
        · exact absurd h.symm hpq
        · exact Or.inr ⟨hp, h ▸ hq⟩
        · exact absurd ⟨hp, h ▸ hq⟩ not14_24
      · rcases mid_shape q hq with h | h | h | h
        · exact absurd ⟨h ▸ hq, hp⟩ not13_23
        · exact Or.inr ⟨h ▸ hq, hp⟩
        · exact absurd h.symm hpq
        · exact absurd ⟨hp, h ▸ hq⟩ not23_24
      · rcases mid_shape q hq with h | h | h | h
        · exact Or.inl ⟨h ▸ hq, hp⟩
        · exact absurd ⟨h ▸ hq, hp⟩ not14_24
        · exact absurd ⟨h ▸ hq, hp⟩ not23_24
        · exact absurd h.symm hpq
    rcases two_of hA hB hhA hhB hAB with ⟨h13, h24⟩ | ⟨h14, h23⟩
    · refine ⟨b₁, b₂, b₄, b₃, ?_, e1, ?_, h24, ?_⟩
      · rw [Qeq, pair_comm b₃ b₄]
      · rw [e2, pair_comm b₃ b₄]
      · exact (sw b₃ b₁).symm ▸ h13
    · refine ⟨b₁, b₂, b₃, b₄, Qeq, e1, e2, h23, ?_⟩
      exact (sw b₄ b₁).symm ▸ h14

lemma cyc_middles_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    let Ga := (X.powersetCard 3).filter (a ∈ ·)
    let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
      x.1 ∪ x.2 = insert a Q ∧
      2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧
        h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)
    M2.card ≤ 4 ∧ (M2.Nonempty → ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r) := by
  dsimp only
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  let mid (x : Finset α × Finset α) :=
    Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
  let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
    x.1 ∪ x.2 = insert a Q ∧ 2 ≤ (mid x).card)
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have anQ : a ∉ Q := fun h => notMem_erase a X (QX h)
  have pair_cyc := cyc_pair_cyc X c edges ha hQ
  constructor
  · by_cases hne : M2.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨b₁, b₂, b₃, b₄, hQeq, hx0_1, hx0_2, hm1, hm2⟩ := pair_cyc x0 hx0
      let r0 := c x0.1
      have h4_eq : ∀ b₁' b₂' b₃' b₄' : α, Q = {b₁', b₂', b₃', b₄'} →
          ({{b₁', b₂'}, {b₂', b₃'}, {b₃', b₄'}, {b₄', b₁'}} : Finset (Finset α)).card = 4 := by
        intro u1 u2 u3 u4 hQu
        obtain ⟨u12, u13, u14, u23, u24, u34⟩ := distinct4 (hQu ▸ Q4)
        have nmem (s t p q : α) (hne1 : s ≠ p ∧ s ≠ q) :
            ({s, t} : Finset α) ≠ {p, q} := by
          intro k
          have hs : s ∈ ({p, q} : Finset α) := by rw [← k]; simp
          rcases mem_insert.mp hs with h | h
          · exact hne1.1 h
          · exact hne1.2 (mem_singleton.mp h)
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
        · exact nmem u3 u4 u4 u1 ⟨u34, u13.symm⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨nmem u2 u3 u3 u4 ⟨u23, u24⟩,
            nmem u2 u3 u4 u1 ⟨u24, u12.symm⟩⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨nmem u1 u2 u2 u3 ⟨u12, u13⟩,
            nmem u1 u2 u3 u4 ⟨u13, u14⟩,
            (nmem u4 u1 u1 u2 ⟨u14.symm, u24.symm⟩).symm⟩
      have class_r (x : Finset α × Finset α) (hx : x ∈ M2) :
          ∃ S : Finset (Finset α), S ⊆ Q.powersetCard 2 ∧ S.card = 4 ∧
          ∀ e ∈ S, c (insert a e) = c x.1 := by
        obtain ⟨u1, u2, u3, u4, hQu, hx1, hx2, hmA, hmB⟩ := pair_cyc x hx
        obtain ⟨u12, u13, u14, u23, u24, u34⟩ := distinct4 (hQu ▸ Q4)
        have mk_mem (x y : α) (hxQ : x ∈ Q) (hyQ : y ∈ Q) (hxy : x ≠ y) :
            ({x, y} : Finset α) ∈ Q.powersetCard 2 :=
          mem_powersetCard.mpr ⟨insert_subset hxQ (singleton_subset_iff.mpr hyQ), card_pair hxy⟩
        have hu1Q : u1 ∈ Q := by rw [hQu]; simp
        have hu2Q : u2 ∈ Q := by rw [hQu]; simp
        have hu3Q : u3 ∈ Q := by rw [hQu]; simp
        have hu4Q : u4 ∈ Q := by rw [hQu]; simp
        refine ⟨{{u1, u2}, {u2, u3}, {u3, u4}, {u4, u1}}, ?_, h4_eq u1 u2 u3 u4 hQu, ?_⟩
        · intro e he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact mk_mem u1 u2 hu1Q hu2Q u12
          · exact mk_mem u2 u3 hu2Q hu3Q u23
          · exact mk_mem u3 u4 hu3Q hu4Q u34
          · exact mk_mem u4 u1 hu4Q hu1Q u14.symm
        · intro e he
          have col2 := (mem_filter.mp hx).2.2.1
          have chA := (mem_filter.mp hmA).2.2.1
          have chB := (mem_filter.mp hmB).2.2.1
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · rw [← hx1]
          · exact chA
          · rw [← hx2]; exact col2
          · exact chB
      obtain ⟨S0, S0sub, S0card, S0col⟩ := class_r x0 hx0
      have same_col : ∀ x ∈ M2, c x.1 = r0 := by
        intro x hx
        obtain ⟨S1, S1sub, S1card, S1col⟩ := class_r x hx
        by_contra hne_col
        have disj : Disjoint S0 S1 := by
          rw [disjoint_left]
          intro e he0 he1
          exact hne_col ((S1col e he1).symm.trans (S0col e he0))
        have le6 := card_le_card (union_subset S0sub S1sub)
        rw [card_union_of_disjoint disj, S0card, S1card, card_powersetCard, Q4, show Nat.choose 4 2 = 6 by decide] at le6
        omega
      let S := (Q.powersetCard 2).filter (fun e => c (insert a e) = r0)
      have Scard : S.card ≤ 4 := class_le_four X c edges ha hQ r0
      refine le_trans (card_le_card_of_injOn (fun x => x.1.erase a) ?_ ?_) Scard
      · intro x hx
        obtain ⟨hxP, _, _, _, _, _⟩ := mem_filter.mp hx
        obtain ⟨hx1, _⟩ := mem_product.mp hxP
        obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
        have un := (mem_filter.mp hx).2.2.2.2.1
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro z hz
          obtain ⟨az, zx1⟩ := mem_erase.mp hz
          have zin : z ∈ insert a Q := un ▸ mem_union_left _ zx1
          rcases mem_insert.mp zin with rfl | zQ
          · exact (az rfl).elim
          · exact zQ
        · rw [card_erase_of_mem ax1, (mem_powersetCard.mp hx1_3).2]
        · rw [insert_erase ax1]
          exact same_col x hx
      · intro x hx y hy heq
        dsimp only at heq
        have unx := (mem_filter.mp hx).2.2.2.2.1
        have uny := (mem_filter.mp hy).2.2.2.2.1
        have ax1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2
        have ax2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).2
        have ay1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).2
        have ay2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2
        have i1x := (mem_filter.mp hx).2.2.2.1
        have i1y := (mem_filter.mp hy).2.2.2.1
        have x1eq : x.1 = y.1 := by rw [← insert_erase ax1, heq, insert_erase ay1]
        have x2eq_era : x.2.erase a = Q \ (x.1.erase a) := by
          ext z
          simp only [mem_erase, mem_sdiff]
          constructor
          · rintro ⟨za, zx2⟩
            refine ⟨?_, ?_⟩
            · have : z ∈ insert a Q := unx ▸ mem_union_right _ zx2
              rcases mem_insert.mp this with rfl | zQ
              · exact (za rfl).elim
              · exact zQ
            · rintro ⟨_, zx1⟩
              have zin : z ∈ (x.1 ∩ x.2).erase a := mem_erase.mpr ⟨za, mem_inter.mpr ⟨zx1, zx2⟩⟩
              have e0 : ((x.1 ∩ x.2).erase a).card = 0 := by
                rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), i1x]
              exact absurd zin (card_eq_zero.mp e0 ▸ notMem_empty _)
          · rintro ⟨zQ, hzx1⟩
            have zin : z ∈ x.1 ∪ x.2 := unx.symm ▸ mem_insert_of_mem zQ
            have za : z ≠ a := fun e => anQ (e ▸ zQ)
            rcases mem_union.mp zin with zx1 | zx2
            · exact (hzx1 ⟨za, zx1⟩).elim
            · exact ⟨za, zx2⟩
        have y2eq_era : y.2.erase a = Q \ (y.1.erase a) := by
          ext z
          simp only [mem_erase, mem_sdiff]
          constructor
          · rintro ⟨za, zy2⟩
            refine ⟨?_, ?_⟩
            · have : z ∈ insert a Q := uny ▸ mem_union_right _ zy2
              rcases mem_insert.mp this with rfl | zQ
              · exact (za rfl).elim
              · exact zQ
            · rintro ⟨_, zy1⟩
              have zin : z ∈ (y.1 ∩ y.2).erase a := mem_erase.mpr ⟨za, mem_inter.mpr ⟨zy1, zy2⟩⟩
              have e0 : ((y.1 ∩ y.2).erase a).card = 0 := by
                rw [card_erase_of_mem (mem_inter.mpr ⟨ay1, ay2⟩), i1y]
              exact absurd zin (card_eq_zero.mp e0 ▸ notMem_empty _)
          · rintro ⟨zQ, hzy1⟩
            have zin : z ∈ y.1 ∪ y.2 := uny.symm ▸ mem_insert_of_mem zQ
            have za : z ≠ a := fun e => anQ (e ▸ zQ)
            rcases mem_union.mp zin with zy1 | zy2
            · exact (hzy1 ⟨za, zy1⟩).elim
            · exact ⟨za, zy2⟩
        have x2eq : x.2 = y.2 := by
          rw [← insert_erase ax2, ← insert_erase ay2, x2eq_era, y2eq_era, heq]
        exact Prod.ext x1eq x2eq
    · dsimp only [M2] at hne ⊢
      rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  · rintro ⟨x, hx⟩
    obtain ⟨b₁, b₂, b₃, b₄, Qeq, hx1, hx2, hm1, hm2⟩ := pair_cyc x hx
    have col2 := (mem_filter.mp hx).2.2.1
    have ch1 := (mem_filter.mp hm1).2.2.1
    have ch2 := (mem_filter.mp hm2).2.2.1
    refine ⟨c x.1, b₁, b₂, b₃, b₄, Qeq, ?_, ?_, ?_, ?_⟩
    · rw [← hx1]
    · exact ch1
    · rw [← hx2]; exact col2
    · exact ch2

lemma vertex_bounds_both (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (pair : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
      c (p Y) = c (q Y) ∧ p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ¬ ∃ d ∈ (X.powersetCard 4).filter
      (fun Q => ∃ s t : Finset α, s ∈ Q.powersetCard 3 ∧ t ∈ Q.powersetCard 3 ∧ s ≠ t ∧ c t = c s), d ⊆ Y) :
    let Ga := (X.powersetCard 3).filter (a ∈ ·)
    let Aa := ∑ g ∈ Ga, (Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card
    let Sa := ∑ g ∈ Ga, ((Ga.filter (fun q => c q = c g)).card - 1)
    let tri_a := (Ga.filter (fun g => 2 ≤ (Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
      ¬ ∃ w₁ ∈ Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
        ∃ w₂ ∈ Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
          w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card
    let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    2 * Ea.card + Aa ≤ Sa ∧
    2 * Ea.card + 2 * Aa ≤ Sa + 630 + tri_a ∧
    2 * Ea.card + 3 * Aa ≤ Sa + 1260 + 2 * tri_a + 4 * Ia := by
  dsimp only
  let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
    Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
    c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  let nb (g : Finset α) := Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)
  let good := Ga.filter (fun g => 2 ≤ (nb g).card ∧
    ∃ w₁ ∈ nb g, ∃ w₂ ∈ nb g, w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
  let tri := Ga.filter (fun g => 2 ≤ (nb g).card ∧
    ¬ ∃ w₁ ∈ nb g, ∃ w₂ ∈ nb g, w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
  let Ba := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1)
  let A_set := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  let W := Ba.filter (fun x => ∃ h ∈ Ga, h ∈ nb x.1 ∧ h ∈ nb x.2)
  have A_eq : ∑ g ∈ Ga, (nb g).card = A_set.card := by
    rw [card_filter_prod Ga Ga (fun g w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)]
  have S_split : Ba.card + A_set.card = ∑ g ∈ Ga, ((Ga.filter (fun q => c q = c g)).card - 1) := by
    have all_eq : ((Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card =
        ∑ g ∈ Ga, ((Ga.filter (fun q => c q = c g)).card - 1) := by
      rw [card_filter_prod Ga Ga (fun g q => q ≠ g ∧ c q = c g)]
      apply sum_congr rfl
      intro g hg
      have eq : Ga.filter (fun q => q ≠ g ∧ c q = c g) = (Ga.filter (fun q => c q = c g)).erase g := by
        ext q; simp only [mem_filter, mem_erase]; tauto
      have hg' : g ∈ Ga.filter (fun q => c q = c g) := mem_filter.mpr ⟨hg, rfl⟩
      rw [eq, card_erase_of_mem hg']
    rw [← all_eq]
    have part : ∀ x ∈ (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1),
        (x.1 ∩ x.2).card = 1 ∨ (x.1 ∩ x.2).card = 2 := by
      intro x hx
      obtain ⟨hxP, ne, _⟩ := mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
      obtain ⟨hx2_3, ax2⟩ := mem_filter.mp hx2
      have pos : 1 ≤ (x.1 ∩ x.2).card := card_pos.mpr ⟨a, mem_inter.mpr ⟨ax1, ax2⟩⟩
      have lt3 : (x.1 ∩ x.2).card < 3 := by
        by_contra! h
        have s1 : x.1 ∩ x.2 = x.1 := eq_of_subset_of_card_le inter_subset_left
          (by rw [(mem_powersetCard.mp hx1_3).2]; exact h)
        have s2 : x.1 ∩ x.2 = x.2 := eq_of_subset_of_card_le inter_subset_right
          (by rw [(mem_powersetCard.mp hx2_3).2]; exact h)
        exact ne (s2.symm.trans s1)
      omega
    have disj : Disjoint Ba A_set := by
      rw [disjoint_left]
      intro x hxB hxA
      have h1 := (mem_filter.mp hxB).2.2.2
      have h2 := (mem_filter.mp hxA).2.2.2
      omega
    rw [← card_union_of_disjoint disj]
    congr 1
    ext x
    simp only [Ba, A_set, mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rcases part x (mem_filter.mpr ⟨h1, h2, h3⟩) with h | h
      · left; exact ⟨h1, h2, h3, h⟩
      · right; exact ⟨h1, h2, h3, h⟩
  have E_W_disj : 2 * Ea.card + W.card ≤ Ba.card := by
    let E1_img := Ea.image (fun Y => (p Y, q Y))
    let E2_img := Ea.image (fun Y => (q Y, p Y))
    have memB : ∀ Y ∈ Ea, (p Y, q Y) ∈ Ba ∧ (q Y, p Y) ∈ Ba := by
      intro Y hY
      obtain ⟨p3, q3, col, i1, _⟩ := pair Y hY
      have ap : a ∈ p Y := by rw [← singleton_subset_iff, ← i1]; exact inter_subset_left
      have aq : a ∈ q Y := by rw [← singleton_subset_iff, ← i1]; exact inter_subset_right
      have pq : p Y ≠ q Y := by
        intro e
        have c1 := congrArg Finset.card i1
        rw [e, inter_self, (mem_powersetCard.mp q3).2, card_singleton] at c1
        omega
      have i1' : (p Y ∩ q Y).card = 1 := by rw [i1, card_singleton]
      have i1'' : (q Y ∩ p Y).card = 1 := by rw [inter_comm, i1']
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨p3, ap⟩, mem_filter.mpr ⟨q3, aq⟩⟩,
        pq.symm, col.symm, i1'⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨q3, aq⟩, mem_filter.mpr ⟨p3, ap⟩⟩,
          pq, col, i1''⟩⟩
    have c1 : E1_img.card = Ea.card := by
      apply card_image_of_injOn
      intro Y hY Y' hY' h
      have h' := Prod.ext_iff.mp h
      dsimp only at h'
      rw [← (pair Y hY).2.2.2.2, ← (pair Y' hY').2.2.2.2, h'.1, h'.2]
    have c2 : E2_img.card = Ea.card := by
      apply card_image_of_injOn
      intro Y hY Y' hY' h
      have h' := Prod.ext_iff.mp h
      dsimp only at h'
      rw [← (pair Y hY).2.2.2.2, ← (pair Y' hY').2.2.2.2, h'.1, h'.2]
    have d12 : Disjoint E1_img E2_img := by
      rw [disjoint_left]
      intro x hx1 hx2
      obtain ⟨Y1, hY1, rfl⟩ := mem_image.mp hx1
      obtain ⟨Y2, hY2, h2⟩ := mem_image.mp hx2
      have h2' := Prod.ext_iff.mp h2
      dsimp only at h2'
      have un : Y1 = Y2 := by
        rw [← (pair Y1 hY1).2.2.2.2, ← (pair Y2 hY2).2.2.2.2, ← h2'.1, ← h2'.2, union_comm]
      subst un
      have pne := (mem_filter.mp (memB Y1 hY1).1).2.1
      exact pne h2'.1
    have not_W : ∀ x ∈ E1_img ∪ E2_img, x ∉ W := by
      intro x hx hW
      obtain ⟨_, h, hhG, hh1, hh2⟩ := mem_filter.mp hW
      have hw1 : h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 := (mem_filter.mp hh1).2
      have hw2 : h ≠ x.2 ∧ c h = c x.2 ∧ (x.2 ∩ h).card = 2 := (mem_filter.mp hh2).2
      have h_sub_un : h ⊆ x.1 ∪ x.2 := by
        have ax1 : a ∈ x.1 := (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).2
        have ax2 : a ∈ x.2 := (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).2).2
        have ah : a ∈ h := (mem_filter.mp hhG).2
        have p1 : 0 < ((x.1 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ah⟩), hw1.2.2]; decide
        have p2 : 0 < ((x.2 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax2, ah⟩), hw2.2.2]; decide
        obtain ⟨u, hu⟩ := card_pos.mp p1
        obtain ⟨v, hv⟩ := card_pos.mp p2
        have uv : u ≠ v := by
          intro e; subst e
          have i1x : (x.1 ∩ x.2).card = 1 := (mem_filter.mp (mem_filter.mp hW).1).2.2.2
          have uin : u ∈ (x.1 ∩ x.2).erase a := mem_erase.mpr ⟨(mem_erase.mp hu).1,
            mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hu).2).1, (mem_inter.mp (mem_erase.mp hv).2).1⟩⟩
          have e0 : (x.1 ∩ x.2).erase a = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), i1x])
          rw [e0] at uin; exact absurd uin (notMem_empty _)
        have auv : ({a, u, v} : Finset α) ⊆ h := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ah
          · exact (mem_inter.mp (mem_erase.mp hu).2).2
          · exact (mem_inter.mp (mem_erase.mp hv).2).2
        have h3 := (mem_powersetCard.mp (mem_filter.mp hhG).1).2
        have eqh : h = {a, u, v} := (eq_of_subset_of_card_le auv (by rw [card_eq_three.mpr
          ⟨a, u, v, (mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm, uv, rfl⟩, h3])).symm
        rw [eqh]
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_union_left _ ax1
        · exact mem_union_left _ (mem_inter.mp (mem_erase.mp hu).2).1
        · exact mem_union_right _ (mem_inter.mp (mem_erase.mp hv).2).1
      have bad4 : (x.1 ∪ h).card = 4 := by
        have cx1 := (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).1).2
        have ch := (mem_powersetCard.mp (mem_filter.mp hhG).1).2
        have cu := card_union_add_card_inter x.1 h
        omega
      have badX : x.1 ∪ h ⊆ X := union_subset
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).1).1
        (mem_powersetCard.mp (mem_filter.mp hhG).1).1
      have x1sub : x.1 ∈ (x.1 ∪ h).powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_left,
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).1).2⟩
      have hsub2 : h ∈ (x.1 ∪ h).powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_right,
        (mem_powersetCard.mp (mem_filter.mp hhG).1).2⟩
      have inD : x.1 ∪ h ∈ (X.powersetCard 4).filter
          (fun Q => ∃ s t : Finset α, s ∈ Q.powersetCard 3 ∧ t ∈ Q.powersetCard 3 ∧ s ≠ t ∧ c t = c s) :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨badX, bad4⟩, x.1, h, x1sub, hsub2, hw1.1.symm, hw1.2.1⟩
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨Y, hY, heq⟩ := mem_image.mp hx
        have subY : x.1 ∪ h ⊆ Y := by
          have : Y = x.1 ∪ x.2 := by rw [← (Prod.ext_iff.mp heq).1, ← (Prod.ext_iff.mp heq).2, (pair Y hY).2.2.2.2]
          rw [this]; exact union_subset subset_union_left h_sub_un
        exact clean Y hY ⟨x.1 ∪ h, inD, subY⟩
      · obtain ⟨Y, hY, heq⟩ := mem_image.mp hx
        have subY : x.1 ∪ h ⊆ Y := by
          have : Y = x.1 ∪ x.2 := by rw [← (Prod.ext_iff.mp heq).1, ← (Prod.ext_iff.mp heq).2, union_comm, (pair Y hY).2.2.2.2]
          rw [this]; exact union_subset subset_union_left h_sub_un
        exact clean Y hY ⟨x.1 ∪ h, inD, subY⟩
    have dW : Disjoint (E1_img ∪ E2_img) W := by
      rw [disjoint_left]; exact fun x hx => not_W x hx
    have subB : (E1_img ∪ E2_img) ∪ W ⊆ Ba := by
      refine union_subset (union_subset ?_ ?_) (filter_subset _ _)
      · intro x hx; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hx; exact (memB Y hY).1
      · intro x hx; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hx; exact (memB Y hY).2
    have leB := card_le_card subB
    rw [card_union_of_disjoint dW, card_union_of_disjoint d12, c1, c2] at leB
    omega
  have A_bound : ∑ g ∈ Ga, (nb g).card ≤ 630 + good.card + tri.card := by
    have step : ∀ g ∈ Ga, (nb g).card ≤ 1 + (if g ∈ good then 1 else 0) + (if g ∈ tri then 1 else 0) := by
      intro g hg
      have d2 := adj_at_deg_le_two X c edges ha hg
      by_cases h2 : 2 ≤ (nb g).card
      · by_cases hgood : ∃ w₁ ∈ nb g, ∃ w₂ ∈ nb g, w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2
        · have m1 : g ∈ good := mem_filter.mpr ⟨hg, h2, hgood⟩
          have m2 : g ∉ tri := fun ht => (mem_filter.mp ht).2.2 hgood
          rw [if_pos m1, if_neg m2]; omega
        · have m1 : g ∉ good := fun ht => hgood (mem_filter.mp ht).2.2
          have m2 : g ∈ tri := mem_filter.mpr ⟨hg, h2, hgood⟩
          rw [if_neg m1, if_pos m2]; omega
      · have m1 : g ∉ good := fun ht => h2 (mem_filter.mp ht).2.1
        have m2 : g ∉ tri := fun ht => h2 (mem_filter.mp ht).2.1
        rw [if_neg m1, if_neg m2]; omega
    have s := sum_le_sum step
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter] at s
    rw [Gv_card X hX ha] at s
    have eq_good : Ga.filter (· ∈ good) = good := by
      ext g; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
    have eq_tri : Ga.filter (· ∈ tri) = tri := by
      ext g; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
    rw [eq_good, eq_tri] at s
    exact s
  have mid_count : 2 * good.card ≤ W.card + (W.filter (fun x =>
      2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧
        h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card ∧
      good.card ≤ W.card := by
    let bridges := (Ga ×ˢ (Ga ×ˢ Ga)).filter (fun t => t.1 ∈ good ∧ t.2.1 ∈ nb t.1 ∧ t.2.2 ∈ nb t.1 ∧
      t.2.1 ≠ t.2.2 ∧ (t.2.1 ∩ t.2.2).card ≠ 2)
    have two_good : 2 * good.card ≤ bridges.card := by
      have step : ∀ h ∈ good, 2 ≤ ((Ga ×ˢ Ga).filter (fun p => p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2)).card := by
        intro h hh
        obtain ⟨_, _, w₁, hw1, w₂, hw2, wne, wi⟩ := mem_filter.mp hh
        have m1 : w₁ ∈ Ga := (mem_filter.mp hw1).1
        have m2 : w₂ ∈ Ga := (mem_filter.mp hw2).1
        have p1 : (w₁, w₂) ∈ (Ga ×ˢ Ga).filter (fun p => p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨m1, m2⟩, hw1, hw2, wne, wi⟩
        have p2 : (w₂, w₁) ∈ (Ga ×ˢ Ga).filter (fun p => p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨m2, m1⟩, hw2, hw1, wne.symm, by rwa [inter_comm]⟩
        exact one_lt_card.mpr ⟨(w₁, w₂), p1, (w₂, w₁), p2, fun e => wne (Prod.ext_iff.mp e).1⟩
      have s := sum_le_sum step
      rw [sum_const, smul_eq_mul, mul_comm] at s
      refine s.trans (le_of_eq ?_)
      have ex := card_filter_prod Ga (Ga ×ˢ Ga) (fun h p => h ∈ good ∧ p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2)
      rw [ex, ← sum_filter_add_sum_filter_not Ga (· ∈ good)]
      have z : ∑ h ∈ Ga.filter (· ∉ good), ((Ga ×ˢ Ga).filter (fun p => h ∈ good ∧ p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2)).card = 0 := by
        apply sum_eq_zero; intro h hh; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
        intro p _ ht; exact (mem_filter.mp hh).2 ht.1
      rw [z, add_zero]
      have eqg : Ga.filter (· ∈ good) = good := by
        ext g; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [eqg]
      apply sum_congr rfl
      intro h hh
      congr 1; ext p; simp only [mem_filter]; exact ⟨fun k => ⟨k.1, hh, k.2⟩, fun k => ⟨k.1, k.2.2⟩⟩
    have proj_sub : ∀ t ∈ bridges, t.2 ∈ W := by
      intro t ht
      obtain ⟨htP, hgood, hw1, hw2, wne, wi⟩ := mem_filter.mp ht
      obtain ⟨ht1, ht2⟩ := mem_product.mp htP
      obtain ⟨tw1, tw2⟩ := mem_product.mp ht2
      obtain ⟨_, _, ch1, _⟩ := mem_filter.mp hw1
      obtain ⟨_, _, ch2, _⟩ := mem_filter.mp hw2
      have i1 : (t.2.1 ∩ t.2.2).card = 1 := by
        have ax1 := (mem_filter.mp tw1).2
        have ax2 := (mem_filter.mp tw2).2
        have pos := card_pos.mpr ⟨a, mem_inter.mpr ⟨ax1, ax2⟩⟩
        have lt3 : (t.2.1 ∩ t.2.2).card < 3 := by
          by_contra! k
          have s1 := eq_of_subset_of_card_le inter_subset_left (by rw [(mem_powersetCard.mp (mem_filter.mp tw1).1).2]; exact k)
          have s2 := eq_of_subset_of_card_le inter_subset_right (by rw [(mem_powersetCard.mp (mem_filter.mp tw2).1).2]; exact k)
          exact wne (s1.symm.trans s2)
        omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht2, wne.symm, ch2.trans ch1.symm, i1⟩, t.1, ht1, ?_, ?_⟩
      · obtain ⟨hne1, hcol1, hi1⟩ := (mem_filter.mp hw1).2
        exact mem_filter.mpr ⟨ht1, hne1.symm, hcol1.symm, by rwa [inter_comm]⟩
      · obtain ⟨hne2, hcol2, hi2⟩ := (mem_filter.mp hw2).2
        exact mem_filter.mpr ⟨ht1, hne2.symm, hcol2.symm, by rwa [inter_comm]⟩
    let fib (x : Finset α × Finset α) := bridges.filter (fun t => t.2 = x)
    have fib_eq : bridges.card = ∑ x ∈ W, (fib x).card := by
      have sub : bridges ⊆ W.biUnion fib := by
        intro t ht
        exact mem_biUnion.mpr ⟨t.2, proj_sub t ht, mem_filter.mpr ⟨ht, rfl⟩⟩
      have eq : bridges = W.biUnion fib := Subset.antisymm sub (biUnion_subset.mpr fun x _ => filter_subset _ _)
      rw [eq, card_biUnion]
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro t hx hy
      exact hxy ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    have fib_le_two : ∀ x ∈ W, (fib x).card ≤ 2 := by
      intro x hx
      let mids := Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
      have inj : (fib x).card ≤ mids.card := by
        apply card_le_card_of_injOn Prod.fst
        · intro t ht
          obtain ⟨htb, htx⟩ := mem_filter.mp ht
          obtain ⟨htP, _, hw1, hw2, _, _⟩ := mem_filter.mp htb
          obtain ⟨ht1, _⟩ := mem_product.mp htP
          obtain ⟨h1n, h1c, h1i⟩ := (mem_filter.mp hw1).2
          obtain ⟨h2n, h2c, h2i⟩ := (mem_filter.mp hw2).2
          dsimp only [mids]
          rw [← htx]
          exact mem_filter.mpr ⟨ht1, h1n.symm, h1c.symm, by rw [inter_comm]; exact h1i,
            h2n.symm, by rw [inter_comm]; exact h2i⟩
        · intro t1 ht1 t2 ht2 eq
          exact Prod.ext eq ((mem_filter.mp ht1).2.trans (mem_filter.mp ht2).2.symm)
      refine inj.trans ?_
      obtain ⟨hxB, _⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, xi1⟩ := mem_filter.mp hxB
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
      obtain ⟨hx2_3, ax2⟩ := mem_filter.mp hx2
      have x1X := (mem_powersetCard.mp hx1_3).1
      have x2X := (mem_powersetCard.mp hx2_3).1
      have cx1 : (x.1.erase a).card = 2 := by rw [card_erase_of_mem ax1, (mem_powersetCard.mp hx1_3).2]
      obtain ⟨u, v, uv, huv⟩ := card_eq_two.mp cx1
      have side_one (s : α) (hs : s ∈ x.1.erase a) :
          (mids.filter (fun h => s ∈ h)).card ≤ 1 := by
        have sX : s ∈ X := x1X (erase_subset _ _ hs)
        have as : a ≠ s := (mem_erase.mp hs).1.symm
        have B2 : ({a, s} : Finset α).card = 2 := card_pair as
        have BX : ({a, s} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr sX)
        have ef := edge_fiber X {a, s} c (c x.1) B2 (edges _ BX B2 (c x.1))
        have x1in : x.1 ∈ ((X.powersetCard 3).filter ({a, s} ⊆ ·)).filter (fun T => c T = c x.1) := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx1_3, ?_⟩, rfl⟩
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact ax1
          · rw [mem_singleton.mp hz]; exact erase_subset _ _ hs
        have sub : mids.filter (fun h => s ∈ h) ⊆
            (((X.powersetCard 3).filter ({a, s} ⊆ ·)).filter (fun T => c T = c x.1)).erase x.1 := by
          intro h hh
          obtain ⟨hhm, sh⟩ := mem_filter.mp hh
          obtain ⟨hhG, hne, hcol, _, _, _⟩ := mem_filter.mp hhm
          obtain ⟨hh3, ah⟩ := mem_filter.mp hhG
          refine mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_filter.mpr ⟨hh3, ?_⟩, hcol⟩⟩
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact ah
          · rwa [mem_singleton.mp hz]
        have le1 := card_le_card sub
        rw [card_erase_of_mem x1in] at le1
        omega
      have sub2 : mids ⊆ mids.filter (fun h => u ∈ h) ∪ mids.filter (fun h => v ∈ h) := by
        intro h hh
        obtain ⟨hhG, _, _, hi1, _, _⟩ := mem_filter.mp hh
        have ah := (mem_filter.mp hhG).2
        have pos : 0 < ((x.1 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ah⟩), hi1]; decide
        obtain ⟨z, hz⟩ := card_pos.mp pos
        have zg : z ∈ x.1.erase a := mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_inter.mp (mem_erase.mp hz).2).1⟩
        rw [huv] at zg
        rcases mem_insert.mp zg with rfl | zg
        · exact mem_union_left _ (mem_filter.mpr ⟨hh, (mem_inter.mp (mem_erase.mp hz).2).2⟩)
        · rw [mem_singleton.mp zg] at hz
          exact mem_union_right _ (mem_filter.mpr ⟨hh, (mem_inter.mp (mem_erase.mp hz).2).2⟩)
      have s1 := side_one u (by rw [huv]; simp)
      have s2 := side_one v (by rw [huv]; simp)
      exact (card_le_card sub2).trans ((card_union_le _ _).trans (by omega))
    have step1 : ∀ x ∈ W, (fib x).card ≤ 2 := fib_le_two
    have step2 : ∀ x ∈ W, (fib x).card ≤ 1 + if 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
        (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card then 1 else 0 := by
      intro x hx
      have f2 := fib_le_two x hx
      split_ifs with h
      · exact f2
      · by_contra! h1
        have exact2 : (fib x).card = 2 := by omega
        obtain ⟨t₁, ht₁, t₂, ht₂, tne⟩ := one_lt_card.mp (by omega : 1 < (fib x).card)
        have m1 : t₁.1 ∈ Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2) := by
          obtain ⟨htb, htx⟩ := mem_filter.mp ht₁
          obtain ⟨htP, _, hw1, hw2, _, _⟩ := mem_filter.mp htb
          obtain ⟨ht1, _⟩ := mem_product.mp htP
          obtain ⟨h1n, h1c, h1i⟩ := (mem_filter.mp hw1).2
          obtain ⟨h2n, h2c, h2i⟩ := (mem_filter.mp hw2).2
          rw [← htx]
          exact mem_filter.mpr ⟨ht1, h1n.symm, h1c.symm, by rw [inter_comm]; exact h1i,
            h2n.symm, by rw [inter_comm]; exact h2i⟩
        have m2 : t₂.1 ∈ Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2) := by
          obtain ⟨htb, htx⟩ := mem_filter.mp ht₂
          obtain ⟨htP, _, hw1, hw2, _, _⟩ := mem_filter.mp htb
          obtain ⟨ht1, _⟩ := mem_product.mp htP
          obtain ⟨h1n, h1c, h1i⟩ := (mem_filter.mp hw1).2
          obtain ⟨h2n, h2c, h2i⟩ := (mem_filter.mp hw2).2
          rw [← htx]
          exact mem_filter.mpr ⟨ht1, h1n.symm, h1c.symm, by rw [inter_comm]; exact h1i,
            h2n.symm, by rw [inter_comm]; exact h2i⟩
        have fne : t₁.1 ≠ t₂.1 := fun e => tne (Prod.ext e ((mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm))
        exact h (one_lt_card.mpr ⟨t₁.1, m1, t₂.1, m2, fne⟩)
    have b1 : bridges.card ≤ 2 * W.card := by
      rw [fib_eq]
      calc ∑ x ∈ W, (fib x).card ≤ ∑ _x ∈ W, 2 := sum_le_sum step1
        _ = 2 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have b2 : bridges.card ≤ W.card + (W.filter (fun x =>
        2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧
          h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card := by
      rw [fib_eq]
      calc ∑ x ∈ W, (fib x).card ≤ ∑ x ∈ W, (1 + if 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
            (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card then 1 else 0) := sum_le_sum step2
        _ = W.card + (W.filter (fun x => 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
            (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
    omega
  have two_mid_bound : (W.filter (fun x => 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
      (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card ≤ 4 * Ia := by
    let Cyc := ((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)
    let W2 := W.filter (fun x => 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
      (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)
    have fiber : ∀ x ∈ W2, ((x.1 ∪ x.2).erase a) ∈ Cyc ∧
        x ∈ (Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧ (z.1 ∩ z.2).card = 1 ∧
          z.1 ∪ z.2 = insert a ((x.1 ∪ x.2).erase a) ∧
          2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
            h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card) := by
      intro x hx
      obtain ⟨hxW, hx2⟩ := mem_filter.mp hx
      obtain ⟨hxB, _⟩ := mem_filter.mp hxW
      obtain ⟨hxP, xne, xcol, xi1⟩ := mem_filter.mp hxB
      obtain ⟨hx1, hx2'⟩ := mem_product.mp hxP
      obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
      obtain ⟨hx2_3, ax2⟩ := mem_filter.mp hx2'
      have aun : a ∈ x.1 ∪ x.2 := mem_union_left _ ax1
      have cQ : ((x.1 ∪ x.2).erase a).card = 4 := by
        rw [card_erase_of_mem aun]
        have cu := card_union_add_card_inter x.1 x.2
        rw [(mem_powersetCard.mp hx1_3).2, (mem_powersetCard.mp hx2_3).2, xi1] at cu
        omega
      have Qsub : (x.1 ∪ x.2).erase a ⊆ X.erase a := by
        intro z hz
        obtain ⟨az, zun⟩ := mem_erase.mp hz
        refine mem_erase.mpr ⟨az, ?_⟩
        rcases mem_union.mp zun with zx1 | zx2
        · exact (mem_powersetCard.mp hx1_3).1 zx1
        · exact (mem_powersetCard.mp hx2_3).1 zx2
      have hQ : (x.1 ∪ x.2).erase a ∈ (X.erase a).powersetCard 4 := mem_powersetCard.mpr ⟨Qsub, cQ⟩
      have hM2 := cyc_middles_le_four X c edges ha hQ
      have xin : x ∈ (Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧ (z.1 ∩ z.2).card = 1 ∧
          z.1 ∪ z.2 = insert a ((x.1 ∪ x.2).erase a) ∧
          2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
            h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card) :=
        mem_filter.mpr ⟨hxP, xne, xcol, xi1, (insert_erase aun).symm, hx2⟩
      exact ⟨mem_filter.mpr ⟨hQ, hM2.2 ⟨x, xin⟩⟩, xin⟩
    have subU : W2 ⊆ Cyc.biUnion (fun Q => (Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧
        (z.1 ∩ z.2).card = 1 ∧ z.1 ∪ z.2 = insert a Q ∧
        2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
          h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card)) := by
      intro x hx
      obtain ⟨h1, h2⟩ := fiber x hx
      exact mem_biUnion.mpr ⟨(x.1 ∪ x.2).erase a, h1, h2⟩
    refine (card_le_card subU).trans (card_biUnion_le.trans ?_)
    calc ∑ Q ∈ Cyc, ((Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧
          (z.1 ∩ z.2).card = 1 ∧ z.1 ∪ z.2 = insert a Q ∧
          2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
            h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card)).card
        ≤ ∑ _Q ∈ Cyc, 4 := sum_le_sum fun Q hQ => (cyc_middles_le_four X c edges ha (mem_filter.mp hQ).1).1
      _ = 4 * Ia := by
        have hIa : Cyc.card = Ia := rfl
        rw [sum_const, smul_eq_mul, mul_comm, hIa]
  dsimp only [Ia, Ga, nb, good, tri, Ba, A_set, W] at *
  omega

lemma adj_upper (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card ≤ 22644 := by
  let A_set := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
    (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  let B_fib (B : Finset α) := A_set.filter (fun x => x.1 ∩ x.2 = B)
  have subU : A_set ⊆ (X.powersetCard 2).biUnion B_fib := by
    intro x hx
    obtain ⟨hxP, _, _, hi2⟩ := mem_filter.mp hx
    obtain ⟨hx1, _⟩ := mem_product.mp hxP
    exact mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp hx1).1, hi2⟩, mem_filter.mpr ⟨hx, rfl⟩⟩
  have c2 : (X.powersetCard 2).card = 666 := by rw [card_powersetCard, hX]; decide
  have perB : ∀ B ∈ X.powersetCard 2, (B_fib B).card ≤ 34 := by
    intro B hB
    obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    let S := (X \ B).filter (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B))
    have sub_img : B_fib B ⊆ P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have Bsub1 : B ⊆ x.1 := hxint ▸ inter_subset_left
      have Bsub2 : B ⊆ x.2 := hxint ▸ inter_subset_right
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset Bsub1, (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset Bsub2, (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact Bsub1 tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact Bsub2 tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      have zne : z2 ≠ z1 := fun e => xne (by rw [← eq1, ← eq2, e])
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩, zne,
        by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have inj : P_B.card ≤ S.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        exact mem_filter.mpr ⟨hp1, p.2, hp2, pne, pcol⟩
      · intro p1 hp1 p2 hp2 heq
        obtain ⟨hp1P, p1ne, p1col⟩ := mem_filter.mp hp1
        obtain ⟨hp2P, p2ne, p2col⟩ := mem_filter.mp hp2
        obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
        obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
        by_contra hne
        have p12ne : p1.2 ≠ p2.2 := fun e => hne (Prod.ext heq e)
        have sub3 : ({p1.1, p1.2, p2.2} : Finset α) ⊆ (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hp11, rfl⟩
          · exact mem_filter.mpr ⟨hp12, p1col⟩
          · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2col; exact p2col⟩
        have c3 := card_le_card sub3
        rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), p12ne, rfl⟩] at c3
        have := edges B BX B2 (c (insert p1.1 B))
        omega
    have S_even : 2 ∣ S.card := by
      let R := S.image (fun z => c (insert z B))
      have S_part : S = R.biUnion (fun r => S.filter (fun z => c (insert z B) = r)) := by
        ext z; simp only [R, mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hz => ⟨c (insert z B), ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      have each2 : ∀ r ∈ R, (S.filter (fun z => c (insert z B) = r)).card = 2 := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
        obtain ⟨hzXB, w, hwXB, wz, wcol⟩ := mem_filter.mp hz
        have hwS : w ∈ S := mem_filter.mpr ⟨hwXB, z, hzXB, wz.symm, wcol.symm⟩
        have sub2 : ({z, w} : Finset α) ⊆ S.filter (fun t => c (insert t B) = c (insert z B)) := by
          intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨hz, rfl⟩
          · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hwS, wcol⟩
        have sup2 : S.filter (fun t => c (insert t B) = c (insert z B)) ⊆
            (X \ B).filter (fun t => c (insert t B) = c (insert z B)) :=
          filter_subset_filter _ (filter_subset _ _)
        have le2 := (card_le_card sup2).trans (edges B BX B2 (c (insert z B)))
        have ge2 := card_le_card sub2
        rw [card_pair wz.symm] at ge2
        omega
      rw [S_part, card_biUnion]
      · rw [sum_congr rfl each2, sum_const, smul_eq_mul]; exact dvd_mul_left 2 _
      · intro r1 _ r2 _ hr12; dsimp only [Function.onFun]; rw [disjoint_left]; intro z hz1 hz2
        exact hr12 ((mem_filter.mp hz1).2.symm.trans (mem_filter.mp hz2).2)
    have Sle : S.card ≤ 35 := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [card_sdiff_of_subset BX, hX, B2]
    obtain ⟨k, hk⟩ := S_even
    exact (card_le_card sub_img).trans (card_image_le.trans (inj.trans (by omega)))
  refine (card_le_card subU).trans (card_biUnion_le.trans ?_)
  calc ∑ B ∈ X.powersetCard 2, (B_fib B).card
      ≤ ∑ _B ∈ X.powersetCard 2, 34 := sum_le_sum perB
    _ = 22644 := by rw [sum_const, c2, smul_eq_mul]

lemma adj_lower4 (X : Finset α) (c : Finset α → ℝ) :
    let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
    let D4 := ((X.powersetCard 4).filter (fun Q => 1 ≤ pairs Q)).card
    let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ pairs Q)).card
    let d3 := ((X.powersetCard 4).filter (fun Q => 6 ≤ pairs Q)).card
    2 * D4 + 2 * M + 2 * d3 ≤
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card := by
  dsimp only
  let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
  let A_set := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  have subU : A_set ⊆ (X.powersetCard 4).biUnion (fun Q =>
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hxP, xne, xcol, xi2⟩ := mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨x1X, x1_3⟩ := mem_powersetCard.mp hx1
    obtain ⟨x2X, x2_3⟩ := mem_powersetCard.mp hx2
    have cu := card_union_add_card_inter x.1 x.2
    refine mem_biUnion.mpr ⟨x.1 ∪ x.2, mem_powersetCard.mpr ⟨union_subset x1X x2X, by omega⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left, x1_3⟩,
      mem_powersetCard.mpr ⟨subset_union_right, x2_3⟩⟩, xne, xcol⟩
  have supU : (X.powersetCard 4).biUnion (fun Q =>
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) ⊆ A_set := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hx
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
    obtain ⟨hxP, xne, xcol⟩ := mem_filter.mp hxQ
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨x1Q, x1_3⟩ := mem_powersetCard.mp hx1
    obtain ⟨x2Q, x2_3⟩ := mem_powersetCard.mp hx2
    have cu := card_union_add_card_inter x.1 x.2
    have ule : (x.1 ∪ x.2).card ≤ 4 := (card_le_card (union_subset x1Q x2Q)).trans Q4.le
    have lt3 : (x.1 ∩ x.2).card < 3 := by
      by_contra! k
      have s1 := eq_of_subset_of_card_le inter_subset_left (by rw [x1_3]; exact k)
      have s2 := eq_of_subset_of_card_le inter_subset_right (by rw [x2_3]; exact k)
      exact xne (s2.symm.trans s1)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨x1Q.trans QX, x1_3⟩,
      mem_powersetCard.mpr ⟨x2Q.trans QX, x2_3⟩⟩, xne, xcol, by omega⟩
  have disj : Set.PairwiseDisjoint (↑(X.powersetCard 4) : Set (Finset α))
      (fun Q => (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) := by
    intro Q1 hQ1 Q2 hQ2 hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨hx1P, xne, _⟩ := mem_filter.mp hx1
    obtain ⟨hx2P, _, _⟩ := mem_filter.mp hx2
    obtain ⟨s1, t1⟩ := mem_product.mp hx1P
    obtain ⟨s2, t2⟩ := mem_product.mp hx2P
    have s1Q := (mem_powersetCard.mp s1).1; have t1Q := (mem_powersetCard.mp t1).1
    have s2Q := (mem_powersetCard.mp s2).1; have t2Q := (mem_powersetCard.mp t2).1
    have cu := card_union_add_card_inter x.1 x.2
    have c1 := (mem_powersetCard.mp s1).2; have c2 := (mem_powersetCard.mp t1).2
    have lt3 : (x.1 ∩ x.2).card < 3 := by
      by_contra! k
      exact xne ((eq_of_subset_of_card_le inter_subset_right (by rw [c2]; exact k)).symm.trans
        (eq_of_subset_of_card_le inter_subset_left (by rw [c1]; exact k)))
    have u4 : (x.1 ∪ x.2).card = 4 := by
      have := (card_le_card (union_subset s1Q t1Q)).trans (mem_powersetCard.mp hQ1).2.le
      omega
    have e1 : x.1 ∪ x.2 = Q1 := eq_of_subset_of_card_le (union_subset s1Q t1Q) (by rw [u4, (mem_powersetCard.mp hQ1).2])
    have e2 : x.1 ∪ x.2 = Q2 := eq_of_subset_of_card_le (union_subset s2Q t2Q) (by rw [u4, (mem_powersetCard.mp hQ2).2])
    exact hne (e1.symm.trans e2)
  have Aeq : A_set.card = ∑ Q ∈ X.powersetCard 4, pairs Q := by
    rw [Subset.antisymm subU supU, card_biUnion disj]
  rw [Aeq]
  have even_pairs : ∀ Q, 2 ∣ pairs Q := by
    intro Q
    let P := (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)
    have c1_sum : P.card = ∑ s ∈ Q.powersetCard 3, ((Q.powersetCard 3).filter (fun t => t ≠ s ∧ c t = c s)).card := by
      rw [card_filter_prod (Q.powersetCard 3) (Q.powersetCard 3) (fun s t => t ≠ s ∧ c t = c s)]
    have even_col : P.card = ∑ r ∈ (Q.powersetCard 3).image c,
        ((Q.powersetCard 3).filter (fun s => c s = r)).card *
        (((Q.powersetCard 3).filter (fun s => c s = r)).card - 1) := by
      rw [c1_sum]
      have partQ : Q.powersetCard 3 = ((Q.powersetCard 3).image c).biUnion
          (fun r => (Q.powersetCard 3).filter (fun s => c s = r)) := by
        ext s; simp only [mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hs => ⟨c s, ⟨s, hs, rfl⟩, hs, rfl⟩, fun ⟨_, _, hs, _⟩ => hs⟩
      have disjQ : Set.PairwiseDisjoint (↑((Q.powersetCard 3).image c) : Set ℝ)
          (fun r => (Q.powersetCard 3).filter (fun s => c s = r)) := by
        intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro s h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      nth_rw 1 [partQ]
      rw [sum_biUnion disjQ]
      apply sum_congr rfl
      intro r _
      have eq_k : ∀ s ∈ (Q.powersetCard 3).filter (fun s => c s = r),
          ((Q.powersetCard 3).filter (fun t => t ≠ s ∧ c t = c s)).card =
          ((Q.powersetCard 3).filter (fun t => c t = r)).card - 1 := by
        intro s hs
        have hsr := (mem_filter.mp hs).2
        have e : (Q.powersetCard 3).filter (fun t => t ≠ s ∧ c t = c s) =
            ((Q.powersetCard 3).filter (fun t => c t = r)).erase s := by
          ext t; simp only [mem_filter, mem_erase]; rw [hsr]; tauto
        rw [e, card_erase_of_mem hs]
      rw [sum_congr rfl eq_k, sum_const, smul_eq_mul]
    change 2 ∣ P.card
    rw [even_col]
    apply Finset.dvd_sum
    intro r _
    rcases Nat.even_or_odd ((Q.powersetCard 3).filter (fun s => c s = r)).card with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
    · refine dvd_mul_of_dvd_right ⟨k, ?_⟩ _; rw [hk]; omega
  have term : ∀ Q ∈ X.powersetCard 4,
      (if 1 ≤ pairs Q then 2 else 0) + (if 4 ≤ pairs Q then 2 else 0) + (if 6 ≤ pairs Q then 2 else 0) ≤ pairs Q := by
    intro Q _
    obtain ⟨k, hk⟩ := even_pairs Q
    rw [hk]
    rcases le_or_gt k 0 with h0 | h0
    · have : k = 0 := by omega
      subst k; simp
    · rcases le_or_gt k 1 with h1 | h1
      · have : k = 1 := by omega
        subst k; simp
      · rcases le_or_gt k 2 with h2 | h2
        · have : k = 2 := by omega
          subst k; simp
        · split_ifs <;> omega
  have s := sum_le_sum term
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at s
  dsimp only [pairs] at s
  simp only [mul_comm _ 2] at s
  omega

lemma tri_bound (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let P3 := X.powersetCard 3
    ((X ×ˢ P3).filter (fun x => x.1 ∈ x.2 ∧
      2 ≤ ((P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2)).card ∧
      ¬ ∃ w₁ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
        ∃ w₂ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
          w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card
    ≤ 16 * ((X.powersetCard 4).filter (fun Q =>
      6 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card := by
  dsimp only
  let P3 := X.powersetCard 3
  let Tset := (X ×ˢ P3).filter (fun x => x.1 ∈ x.2 ∧
    2 ≤ ((P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2)).card ∧
    ¬ ∃ w₁ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
      ∃ w₂ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
        w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
  let D3 := (X.powersetCard 4).filter (fun Q =>
    6 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
  have subU : Tset ⊆ D3.biUnion (fun Q => Q ×ˢ Q.powersetCard 3) := by
    intro x hx
    obtain ⟨hxP, ax2, deg2, not_disj⟩ := mem_filter.mp hx
    obtain ⟨hxX, hx2P⟩ := mem_product.mp hxP
    obtain ⟨w₁, hw1, w₂, hw2, wne⟩ := one_lt_card.mp (by omega : 1 < ((P3.filter (x.1 ∈ ·)).filter
      (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2)).card)
    have wi2 : (w₁ ∩ w₂).card = 2 := by
      by_contra h
      exact not_disj ⟨w₁, hw1, w₂, hw2, wne, h⟩
    obtain ⟨hw1G, w1ne, w1c, w1i⟩ := mem_filter.mp hw1
    obtain ⟨hw2G, w2ne, w2c, w2i⟩ := mem_filter.mp hw2
    obtain ⟨hw1P, aw1⟩ := mem_filter.mp hw1G
    obtain ⟨hw2P, aw2⟩ := mem_filter.mp hw2G
    let Q := x.2 ∪ w₁
    have hx2_c : x.2.card = 3 := (mem_powersetCard.mp hx2P).2
    have hw1_c : w₁.card = 3 := (mem_powersetCard.mp hw1P).2
    have cQ : Q.card = 4 := by
      have cu := card_union_add_card_inter x.2 w₁
      dsimp [Q]; omega
    have QX : Q ⊆ X := union_subset (mem_powersetCard.mp hx2P).1 (mem_powersetCard.mp hw1P).1
    have inter_ne : ∀ S T : Finset α, S ∈ P3 → T ∈ P3 → x.1 ∈ S → x.1 ∈ T → (S ∩ T).card = 2 →
        (S.erase x.1 ∩ T.erase x.1).card = 1 := by
      intro S T _ _ aS aT hST
      have eq_er : S.erase x.1 ∩ T.erase x.1 = (S ∩ T).erase x.1 := by
        ext z; simp only [mem_inter, mem_erase]; tauto
      rw [eq_er, card_erase_of_mem (mem_inter.mpr ⟨aS, aT⟩), hST]
    have i_x2w2 := inter_ne x.2 w₂ hx2P hw2P ax2 aw2 w2i
    have i_w1w2 := inter_ne w₁ w₂ hw1P hw2P aw1 aw2 wi2
    obtain ⟨u, hu⟩ := card_eq_one.mp i_x2w2
    obtain ⟨v, hv⟩ := card_eq_one.mp i_w1w2
    have uv : u ≠ v := by
      intro e; subst e
      have ux2 : u ∈ x.2 := erase_subset _ _ (mem_inter.mp (hu ▸ mem_singleton_self u)).1
      have uw1 : u ∈ w₁ := erase_subset _ _ (mem_inter.mp (hv ▸ mem_singleton_self u)).1
      have uw2 : u ∈ w₂ := erase_subset _ _ (mem_inter.mp (hu ▸ mem_singleton_self u)).2
      have au : x.1 ≠ u := (mem_erase.mp (mem_inter.mp (hu ▸ mem_singleton_self u)).1).1.symm
      have uX : u ∈ X := (mem_powersetCard.mp hx2P).1 ux2
      have B2 : ({x.1, u} : Finset α).card = 2 := card_pair au
      have BX : ({x.1, u} : Finset α) ⊆ X := insert_subset hxX (singleton_subset_iff.mpr uX)
      have ef := edge_fiber X {x.1, u} c (c x.2) B2 (edges _ BX B2 (c x.2))
      have mem_f (T : Finset α) (hT : T ∈ P3) (aT : x.1 ∈ T) (uT : u ∈ T) (cT : c T = c x.2) :
          T ∈ ((X.powersetCard 3).filter ({x.1, u} ⊆ ·)).filter (fun S => c S = c x.2) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hT, ?_⟩, cT⟩
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact aT
        · rwa [mem_singleton.mp hz]
      have sub3 : ({x.2, w₁, w₂} : Finset (Finset α)) ⊆
          ((X.powersetCard 3).filter ({x.1, u} ⊆ ·)).filter (fun S => c S = c x.2) := by
        intro S hS; simp only [mem_insert, mem_singleton] at hS
        rcases hS with h | h | h <;> rw [h]
        · exact mem_f x.2 hx2P ax2 ux2 rfl
        · exact mem_f w₁ hw1P aw1 uw1 w1c
        · exact mem_f w₂ hw2P aw2 uw2 w2c
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨x.2, w₁, w₂, w1ne.symm, w2ne.symm, wne, rfl⟩] at c3
      omega
    have e_w2 : (w₂.erase x.1).card = 2 := by rw [card_erase_of_mem aw2, (mem_powersetCard.mp hw2P).2]
    have w2subQ : w₂ ⊆ Q := by
      have eq_uv : ({u, v} : Finset α) = w₂.erase x.1 := by
        apply eq_of_subset_of_card_le
        · intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact (mem_inter.mp (hu ▸ mem_singleton_self _)).2
          · rw [mem_singleton.mp ht]; exact (mem_inter.mp (hv ▸ mem_singleton_self _)).2
        · rw [card_pair uv, e_w2]
      intro z hz
      by_cases za : z = x.1
      · subst za; exact mem_union_left _ ax2
      · have hz2 : z ∈ ({u, v} : Finset α) := eq_uv.symm ▸ mem_erase.mpr ⟨za, hz⟩
        rcases mem_insert.mp hz2 with rfl | h
        · exact mem_union_left _ (erase_subset _ _ (mem_inter.mp (hu ▸ mem_singleton_self _)).1)
        · rw [mem_singleton.mp h]
          exact mem_union_right _ (erase_subset _ _ (mem_inter.mp (hv ▸ mem_singleton_self _)).1)
    have x2m : x.2 ∈ Q.powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hx2P).2⟩
    have w1m : w₁ ∈ Q.powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hw1P).2⟩
    have w2m : w₂ ∈ Q.powersetCard 3 := mem_powersetCard.mpr ⟨w2subQ, (mem_powersetCard.mp hw2P).2⟩
    have sub6 : ({(x.2, w₁), (w₁, x.2), (x.2, w₂), (w₂, x.2), (w₁, w₂), (w₂, w₁)} :
        Finset (Finset α × Finset α)) ⊆
        (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun p => p.2 ≠ p.1 ∧ c p.2 = c p.1) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨x2m, w1m⟩, w1ne, w1c⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w1m, x2m⟩, w1ne.symm, w1c.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨x2m, w2m⟩, w2ne, w2c⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w2m, x2m⟩, w2ne.symm, w2c.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w1m, w2m⟩, wne.symm, w2c.trans w1c.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w2m, w1m⟩, wne, w1c.trans w2c.symm⟩
    have c6 : ({(x.2, w₁), (w₁, x.2), (x.2, w₂), (w₂, x.2), (w₁, w₂), (w₂, w₁)} :
        Finset (Finset α × Finset α)).card = 6 := by
      have hn1 := w1ne; have hn2 := w1ne.symm; have hn3 := w2ne; have hn4 := w2ne.symm
      have hn5 := wne; have hn6 := wne.symm
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · intro k; exact hn5 (Prod.ext_iff.mp k).1
      all_goals simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]; tauto
    have qD3 : Q ∈ D3 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨QX, cQ⟩, by rw [← c6]; exact card_le_card sub6⟩
    exact mem_biUnion.mpr ⟨Q, qD3, mem_product.mpr ⟨subset_union_left ax2, x2m⟩⟩
  refine (card_le_card subU).trans (card_biUnion_le.trans ?_)
  calc ∑ Q ∈ D3, (Q ×ˢ Q.powersetCard 3).card
      ≤ ∑ _Q ∈ D3, 16 := sum_le_sum fun Q hQ => by
          rw [card_product, card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hQ).1).2]
          decide
    _ = 16 * D3.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sum_A_eq (X : Finset α) (c : Finset α → ℝ) :
    let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
    2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card =
    ∑ a ∈ X, ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card := by
  dsimp only
  let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
  have step (a : α) : ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card =
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
    rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
      (fun g w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)]
    rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
    have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
        ((X.powersetCard 3).filter (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card = 0 := by
      apply sum_eq_zero; intro g hg; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
      intro x _ h; exact (mem_filter.mp hg).2 h.1
    rw [z, add_zero]
    apply sum_congr rfl; intro g hg
    have ag : a ∈ g := (mem_filter.mp hg).2
    congr 1; ext w; simp only [Ga, mem_filter]
    exact ⟨fun h => ⟨h.1.1, ag, h.1.2, h.2.1.symm, h.2.2.1.symm, h.2.2.2⟩,
      fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2⟩⟩
  have step' : ∀ a, ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card =
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := step
  rw [sum_congr rfl (fun a _ => step' a)]
  rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
    (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
  rw [card_eq_sum_ones, mul_sum]
  rw [← sum_filter_add_sum_filter_not (X.powersetCard 3 ×ˢ X.powersetCard 3)
    (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)]
  have z2 : ∑ x ∈ (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => ¬ (x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)),
      (X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card = 0 := by
    apply sum_eq_zero; intro x hx; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
    intro a _ h; exact (mem_filter.mp hx).2 ⟨h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2⟩
  rw [z2, add_zero]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hxP, xne, xcol, xi2⟩ := mem_filter.mp hx
  obtain ⟨hx1, _⟩ := mem_product.mp hxP
  have eqi : X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2) =
      x.1 ∩ x.2 := by
    ext a; simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩,
      fun h => ⟨(mem_powersetCard.mp hx1).1 h.1, h.1, h.2, xne.symm, xcol.symm, xi2⟩⟩
  rw [eqi, xi2, mul_one]

lemma sum_e_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
    let A_ord := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    (∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1)) + 18 * (22644 - A_ord) ≤ 803862 := by
  dsimp only
  let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
  have A_ub := adj_upper X c hX edges
  have sumA_eq := sum_A_eq X c
  dsimp only at sumA_eq
  have per_v : ∀ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ≤
      17 * 630 + 9 * ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card := by
    intro a ha
    let R := (Ga a).image c
    have partG : Ga a = R.biUnion (fun r => (Ga a).filter (fun g => c g = r)) := by
      ext g; simp only [R, mem_biUnion, mem_image, mem_filter]
      exact ⟨fun hg => ⟨c g, ⟨g, hg, rfl⟩, hg, rfl⟩, fun ⟨_, _, hg, _⟩ => hg⟩
    have disjR : Set.PairwiseDisjoint (↑R : Set ℝ) (fun r => (Ga a).filter (fun g => c g = r)) := by
      intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro g h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have lhs_split : ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) =
        ∑ r ∈ R, ((Ga a).filter (fun g => c g = r)).card *
          (((Ga a).filter (fun g => c g = r)).card - 1) := by
      nth_rw 1 [partG]
      rw [sum_biUnion disjR]
      apply sum_congr rfl
      intro r _
      have eq1 : ∀ g ∈ (Ga a).filter (fun g => c g = r),
          ((Ga a).filter (fun q => c q = c g)).card - 1 =
          ((Ga a).filter (fun q => c q = r)).card - 1 := by
        intro g hg; rw [(mem_filter.mp hg).2]
      rw [sum_congr rfl eq1, sum_const, smul_eq_mul]
    have rhs_split : ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card =
        ∑ r ∈ R, ∑ g ∈ (Ga a).filter (fun g => c g = r),
          (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
      nth_rw 1 [partG]
      rw [sum_biUnion disjR]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro g hg
      have cgr := (mem_filter.mp hg).2
      congr 1; ext w; simp only [mem_filter]; rw [cgr]; tauto
    have sum_e_v : ∑ r ∈ R, ((Ga a).filter (fun g => c g = r)).card = 630 := by
      have gvc : (Ga a).card = 630 := Gv_card X hX ha
      rw [← gvc]
      nth_rw 2 [partG]
      rw [card_biUnion disjR]
    have per_r : ∀ r ∈ R,
        ((Ga a).filter (fun g => c g = r)).card * (((Ga a).filter (fun g => c g = r)).card - 1) ≤
        17 * ((Ga a).filter (fun g => c g = r)).card +
        9 * ∑ g ∈ (Ga a).filter (fun g => c g = r),
          (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
      intro r _
      let L := (Ga a).filter (fun g => c g = r)
      have Le_36 : L.card ≤ 36 := by
        have fl := fan_le X c hX edges ha r
        refine le_trans (card_le_card_of_injOn (fun g => g.erase a) ?_ ?_) fl
        · intro g hg
          obtain ⟨hgG, cgr⟩ := mem_filter.mp hg
          obtain ⟨hg3, ag⟩ := mem_filter.mp hgG
          obtain ⟨gX, g3⟩ := mem_powersetCard.mp hg3
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, gX (erase_subset _ _ hx)⟩
          · rw [card_erase_of_mem ag, g3]
          · rwa [insert_erase ag]
        · intro g1 hg1 g2 hg2 h
          dsimp only at h
          have ag1 := (mem_filter.mp (mem_filter.mp hg1).1).2
          have ag2 := (mem_filter.mp (mem_filter.mp hg2).1).2
          rw [← insert_erase ag1, h, insert_erase ag2]
      let dv (v : α) := (L.filter (fun g => v ∈ g)).card
      have exv : ∑ v ∈ X.erase a, dv v = 2 * L.card := by
        change (∑ v ∈ X.erase a, (L.filter (fun g => v ∈ g)).card) = 2 * L.card
        rw [exchange (X.erase a) L (fun v g => v ∈ g)]
        have eq2 : ∀ g ∈ L, ((X.erase a).filter (fun v => v ∈ g)).card = 2 := by
          intro g hg
          obtain ⟨hg3, ag⟩ := mem_filter.mp (mem_filter.mp hg).1
          obtain ⟨gX, g3⟩ := mem_powersetCard.mp hg3
          have s : (X.erase a).filter (fun v => v ∈ g) = g.erase a := by
            ext v; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, gX h.2⟩, h.2⟩⟩
          rw [s, card_erase_of_mem ag, g3]
        rw [sum_congr rfl eq2, sum_const, smul_eq_mul, mul_comm]
      have dv_pairs : ∑ v ∈ X.erase a, dv v * (dv v - 1) =
          ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
        have stepv (v : α) (_ : v ∈ X.erase a) : dv v * (dv v - 1) =
            ((L ×ˢ L).filter (fun p => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2)).card := by
          rw [card_filter_prod L L (fun g w => w ≠ g ∧ v ∈ g ∧ v ∈ w)]
          have : ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ v ∈ g ∧ v ∈ w)).card =
              ∑ g ∈ L.filter (fun g => v ∈ g), ((L.filter (fun w => v ∈ w)).erase g).card := by
            rw [← sum_filter_add_sum_filter_not L (fun g => v ∈ g)]
            have zz : ∑ g ∈ L.filter (fun g => ¬ v ∈ g), (L.filter (fun w => w ≠ g ∧ v ∈ g ∧ v ∈ w)).card = 0 := by
              apply sum_eq_zero; intro g hg; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
              intro w _ h; exact (mem_filter.mp hg).2 h.2.1
            rw [zz, add_zero]
            apply sum_congr rfl; intro g hg
            congr 1; ext w; simp only [mem_filter, mem_erase]
            have vg := (mem_filter.mp hg).2
            tauto
          rw [this]
          have c1 : ∀ g ∈ L.filter (fun g => v ∈ g), ((L.filter (fun w => v ∈ w)).erase g).card = dv v - 1 := by
            intro g hg; exact card_erase_of_mem hg
          rw [sum_congr rfl c1, sum_const, smul_eq_mul]
        rw [sum_congr rfl (fun v hv => stepv v hv)]
        rw [exchange (X.erase a) (L ×ˢ L) (fun v p => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2)]
        have rhs_f : ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card =
            ((L ×ˢ L).filter (fun p => p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2)).card := by
          rw [card_filter_prod L L (fun g w => w ≠ g ∧ (g ∩ w).card = 2)]
        rw [rhs_f, card_eq_sum_ones ((L ×ˢ L).filter (fun p => p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2))]
        rw [← sum_filter_add_sum_filter_not (L ×ˢ L) (fun p => p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2)]
        have z0 : ∑ p ∈ (L ×ˢ L).filter (fun p => ¬ (p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2)),
            ((X.erase a).filter (fun v => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2)).card = 0 := by
          apply sum_eq_zero; intro p hp
          apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
          intro v hv ⟨hne, vp1, vp2⟩
          obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_filter.mp hp).1
          have ax1 := (mem_filter.mp (mem_filter.mp hp1).1).2
          have ax2 := (mem_filter.mp (mem_filter.mp hp2).1).2
          have c1 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp1).1).1).2
          have c2 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp2).1).1).2
          have av : a ≠ v := (mem_erase.mp hv).1.symm
          have sub2 : ({a, v} : Finset α) ⊆ p.1 ∩ p.2 := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨ax1, ax2⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨vp1, vp2⟩
          have ge2 := card_le_card sub2
          rw [card_pair av] at ge2
          have lt3 : (p.1 ∩ p.2).card < 3 := by
            by_contra! k
            exact hne ((eq_of_subset_of_card_le inter_subset_right (by rw [c2]; exact k)).symm.trans
              (eq_of_subset_of_card_le inter_subset_left (by rw [c1]; exact k)))
          exact (mem_filter.mp hp).2 ⟨hne, by omega⟩
        rw [z0, add_zero]
        apply sum_congr rfl
        intro p hp
        obtain ⟨hpP, hne, hi2⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        have p1X := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp1).1).1).1
        have ax1 := (mem_filter.mp (mem_filter.mp hp1).1).2
        have ax2 := (mem_filter.mp (mem_filter.mp hp2).1).2
        have eqe : (X.erase a).filter (fun v => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2) = (p.1 ∩ p.2).erase a := by
          ext v; simp only [mem_filter, mem_erase, mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨⟨h.1, p1X h.2.1⟩, hne, h.2.1, h.2.2⟩⟩
        rw [eqe, card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), hi2]
      have four_e : 4 * L.card ≤ 72 + ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
        have step_v : ∀ v ∈ X.erase a, 2 * dv v ≤ 2 + dv v * (dv v - 1) := by
          intro v _
          rcases Nat.lt_trichotomy (dv v) 1 with h0 | h1 | h2
          · have : dv v = 0 := by omega
            rw [this]; decide
          · rw [h1]
          · have : 1 ≤ dv v := by omega
            zify [this]
            nlinarith
        have sv := sum_le_sum step_v
        rw [sum_add_distrib, ← mul_sum, exv, dv_pairs, sum_const, card_erase_of_mem ha, hX, smul_eq_mul] at sv
        omega
      by_cases le18 : L.card ≤ 18
      · refine le_trans ?_ (Nat.le_add_right _ _)
        calc L.card * (L.card - 1) ≤ L.card * 17 := Nat.mul_le_mul_left _ (by omega)
          _ = 17 * L.card := mul_comm _ _
      · have gt18 : 18 < L.card := by omega
        have h_int : (L.card : ℤ) * ((L.card : ℤ) - 1) ≤
            17 * (L.card : ℤ) + 9 * (4 * (L.card : ℤ) - 72) := by
          have hp : (0 : ℤ) ≤ ((L.card : ℤ) - 18) * (36 - (L.card : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        have h_cast : ((L.card * (L.card - 1) : ℕ) : ℤ) = (L.card : ℤ) * ((L.card : ℤ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        have h_four : 4 * (L.card : ℤ) - 72 ≤
            ((∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) := by
          omega
        have h_tot : ((L.card * (L.card - 1) : ℕ) : ℤ) ≤
            ((17 * L.card + 9 * ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) := by
          have h_rhs : ((17 * L.card + 9 * ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) =
              17 * (L.card : ℤ) + 9 * ((∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          rw [h_cast, h_rhs]; linarith only [h_int, h_four]
        exact Int.ofNat_le.mp h_tot
    rw [lhs_split, rhs_split]
    calc ∑ r ∈ R, ((Ga a).filter (fun g => c g = r)).card * (((Ga a).filter (fun g => c g = r)).card - 1)
        ≤ ∑ r ∈ R, (17 * ((Ga a).filter (fun g => c g = r)).card +
            9 * ∑ g ∈ (Ga a).filter (fun g => c g = r),
              (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card) :=
          sum_le_sum per_r
      _ = 17 * 630 + 9 * ∑ r ∈ R, ∑ g ∈ (Ga a).filter (fun g => c g = r),
            (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_e_v]
  have tot := sum_le_sum per_v
  dsimp only [Ga] at tot
  rw [sum_add_distrib, sum_const, hX, smul_eq_mul, ← mul_sum, ← sumA_eq] at tot
  omega

lemma count_master (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    (no_rb : ¬ ∃ Y ∈ X.powersetCard 5, ∀ p ∈ Y.powersetCard 3, ∀ q ∈ Y.powersetCard 3, p ≠ q → c p ≠ c q) :
    let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
    let A_ord := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    let E1 := ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1)
    let EX := ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12)
    let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
    let D4 := ((X.powersetCard 4).filter (fun Q => 1 ≤ pairs Q)).card
    let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ pairs Q)).card
    let d3 := ((X.powersetCard 4).filter (fun Q => 6 ≤ pairs Q)).card
    let I := ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    279720 + 21 * (22644 - A_ord) + 50 * M + 34 * d3 ≤ E1 ∧
    301698 + 19 * (22644 - A_ord) + 50 * M + 18 * d3 ≤ E1 + 4 * I ∧
    23310 + 21 * (22644 - A_ord) ≤ EX ∧
    778554 ≤ 46 * D4 + E1 ∧
    E1 + 18 * (22644 - A_ord) ≤ 803862 ∧
    A_ord ≤ 22644 := by
  dsimp only
  let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
  let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
  let D := (X.powersetCard 4).filter (fun Q => 1 ≤ pairs Q)
  let E := (X.powersetCard 5).filter (fun Y => ¬ ∃ d ∈ D, d ⊆ Y)
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have clean : ∀ Y ∈ E, ¬ ∃ d ∈ (X.powersetCard 4).filter
      (fun Q => ∃ s t : Finset α, s ∈ Q.powersetCard 3 ∧ t ∈ Q.powersetCard 3 ∧ s ≠ t ∧ c t = c s), d ⊆ Y := by
    intro Y hY ⟨d, hd, hdY⟩
    obtain ⟨hd4, s, t, hs, ht, hne, hcol⟩ := mem_filter.mp hd
    have h1 : (s, t) ∈ (d.powersetCard 3 ×ˢ d.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hs, ht⟩, hne.symm, hcol⟩
    exact (mem_filter.mp hY).2 ⟨d, mem_filter.mpr ⟨hd4, card_pos.mpr ⟨(s, t), h1⟩⟩, hdY⟩
  have has_pair : ∀ Y ∈ E, ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
      c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    intro Y hY
    obtain ⟨hY5, hno⟩ := mem_filter.mp hY
    obtain ⟨YX, Y5⟩ := mem_powersetCard.mp hY5
    have ex : ∃ p ∈ Y.powersetCard 3, ∃ q ∈ Y.powersetCard 3, p ≠ q ∧ c p = c q := by
      by_contra h
      exact no_rb ⟨Y, hY5, fun p hp q hq pq col => h ⟨p, hp, q, hq, pq, col⟩⟩
    obtain ⟨p, hp, q, hq, pq, col⟩ := ex
    obtain ⟨pY, p3⟩ := mem_powersetCard.mp hp
    obtain ⟨qY, q3⟩ := mem_powersetCard.mp hq
    have ule : (p ∪ q).card ≤ 5 := (card_le_card (union_subset pY qY)).trans Y5.le
    have cu := card_union_add_card_inter p q
    have lt3 : (p ∩ q).card < 3 := by
      by_contra! k
      have s1 := eq_of_subset_of_card_le inter_subset_left (by rw [p3]; exact k)
      have s2 := eq_of_subset_of_card_le inter_subset_right (by rw [q3]; exact k)
      exact pq (s1.symm.trans s2)
    have ne4 : (p ∪ q).card ≠ 4 := by
      intro h4
      have hin : (p, q) ∈ ((p ∪ q).powersetCard 3 ×ˢ (p ∪ q).powersetCard 3).filter
          (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left, p3⟩,
          mem_powersetCard.mpr ⟨subset_union_right, q3⟩⟩, pq.symm, col.symm⟩
      exact hno ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(union_subset pY qY).trans YX, h4⟩,
        card_pos.mpr ⟨(p, q), hin⟩⟩, union_subset pY qY⟩
    have u5 : (p ∪ q).card = 5 := by omega
    have un : p ∪ q = Y := eq_of_subset_of_card_le (union_subset pY qY) (by rw [u5, Y5])
    exact ⟨p, q, mem_powersetCard.mpr ⟨pY.trans YX, p3⟩, mem_powersetCard.mpr ⟨qY.trans YX, q3⟩,
      col, by omega, un⟩
  let p (Y : Finset α) : Finset α := if h : Y ∈ E then Classical.choose (has_pair Y h) else ∅
  let q (Y : Finset α) : Finset α := if h : Y ∈ E then Classical.choose (Classical.choose_spec (has_pair Y h)) else ∅
  have hpq : ∀ Y ∈ E, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
      c (p Y) = c (q Y) ∧ (p Y ∩ q Y).card = 1 ∧ p Y ∪ q Y = Y := by
    intro Y hY
    simp only [p, q, dif_pos hY]
    exact Classical.choose_spec (Classical.choose_spec (has_pair Y hY))
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have vb_all : ∀ a ∈ X,
      2 * (Ea a).card + ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ∧
      2 * (Ea a).card + 2 * ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) + 630 +
        ((Ga a).filter (fun g => 2 ≤ ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
          ¬ ∃ w₁ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
            ∃ w₂ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
              w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card ∧
      2 * (Ea a).card + 3 * ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) + 1260 +
        2 * ((Ga a).filter (fun g => 2 ≤ ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
          ¬ ∃ w₁ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
            ∃ w₂ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
              w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card +
        4 * (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
          Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
          c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card := by
    intro a ha
    refine vertex_bounds_both X c hX edges ha (Ea a) p q ?_ (fun Y hY => clean Y (mem_filter.mp hY).1)
    intro Y hY
    obtain ⟨hYE, aI⟩ := mem_filter.mp hY
    obtain ⟨p3, q3, col, i1, un⟩ := hpq Y hYE
    obtain ⟨b, hb⟩ := card_eq_one.mp i1
    rw [hb, mem_singleton] at aI
    rw [← aI] at hb
    exact ⟨p3, q3, col, hb, un⟩
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = E.card
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y), card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := hpq Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z; simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have tot0 := sum_le_sum fun a ha => (vb_all a ha).1
  have tot1 := sum_le_sum fun a ha => (vb_all a ha).2.1
  have tot2 := sum_le_sum fun a ha => (vb_all a ha).2.2
  simp only [sum_add_distrib, ← mul_sum, sum_const, hX, smul_eq_mul, sumE] at tot0 tot1 tot2
  have sumA := sum_A_eq X c
  have sumN : ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ Ga a, (11 + (((Ga a).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12)) := sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, ((Ga a).filter (fun g => 2 ≤ ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
      ¬ ∃ w₁ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
        ∃ w₂ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
          w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card ≤
      16 * ((X.powersetCard 4).filter (fun Q => 6 ≤ pairs Q)).card := by
    dsimp only [Ga]
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
        ¬ ∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
          ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
            w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)]
    apply sum_congr rfl; intro a _; rw [filter_filter]
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d ∈ D, d ⊆ Y)
  rw [card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower4 X c
  have up := adj_upper X c hX edges
  have esum := sum_e_le X c hX edges
  dsimp only at sumA low up esum
  dsimp only [Ga, pairs, D, E] at *
  refine ⟨by omega, by omega, by omega, by omega, esum, up⟩

end OMA.R2H2R1.Count

namespace OMA.R2H2R1.Hyperbola
open Finset EuclideanGeometry Erdos827 OMA.R2H2R1.Geo
open scoped Classical

lemma cycC_to_parallelogram (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    {a : ℝ²} (ha : a ∈ X) {Q : Finset ℝ²} (hQ : Q ∈ (X.erase a).powersetCard 4)
    {r : ℝ} {b₁ b₂ b₃ b₄ : ℝ²} (hQeq : Q = {b₁, b₂, b₃, b₄})
    (c12 : c {a, b₁, b₂} = r) (c23 : c {a, b₂, b₃} = r)
    (c34 : c {a, b₃, b₄} = r) (c41 : c {a, b₄, b₁} = r) :
    4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card ∧
    b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have haQ : a ∉ Q := fun h => notMem_erase a X (QX h)
  have d := distinct4 (hQeq ▸ Q4)
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  have QX' : Q ⊆ X := QX.trans (erase_subset a X)
  have h₁ : b₁ ∈ X := QX' (hQeq ▸ by simp)
  have h₂ : b₂ ∈ X := QX' (hQeq ▸ by simp)
  have h₃ : b₃ ∈ X := QX' (hQeq ▸ by simp)
  have h₄ : b₄ ∈ X := QX' (hQeq ▸ by simp)
  have a1 : a ≠ b₁ := fun e => haQ (hQeq ▸ by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (hQeq ▸ by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (hQeq ▸ by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (hQeq ▸ by rw [e]; simp)
  have oc (x y : ℝ²) (hx : x ∈ X) (hy : y ∈ X) (ax : a ≠ x) (ay : a ≠ y) (xy : x ≠ y)
      (hc : c {a, x, y} = r) : OnCircleOfRadius {a, x, y} r := by
    have s : ({a, x, y} : Finset ℝ²) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    exact (track _ s (card_eq_three.mpr ⟨a, x, y, ax, ay, xy, rfl⟩) r).mp hc
  have par := fan_parallelogram gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 ⟨d12, d13, d14, d23, d24, d34⟩
    (oc b₁ b₂ h₁ h₂ a1 a2 d12 c12) (oc b₂ b₃ h₂ h₃ a2 a3 d23 c23)
    (oc b₃ b₄ h₃ h₄ a3 a4 d34 c34) (oc b₄ b₁ h₄ h₁ a4 a1 d14.symm c41)
  have face (F : Finset ℝ²) (x y z : ℝ²) (hF : F = {x, y, z}) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) :
      F ∈ Q.powersetCard 3 ∧ OnCircleOfRadius F (c F) := by
    have sub : F ⊆ Q := by
      rw [hF]; intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have c3 : F.card = 3 := by rw [hF]; exact card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
    exact ⟨mem_powersetCard.mpr ⟨sub, c3⟩, (track F (sub.trans QX') c3 (c F)).mp rfl⟩
  let F1 : Finset ℝ² := {b₁, b₂, b₃}
  let F2 : Finset ℝ² := {b₂, b₃, b₄}
  let F3 : Finset ℝ² := {b₃, b₄, b₁}
  let F4 : Finset ℝ² := {b₄, b₁, b₂}
  obtain ⟨m1, o1⟩ := face F1 b₁ b₂ b₃ rfl d12 d13 d23 (hQeq ▸ by simp) (hQeq ▸ by simp) (hQeq ▸ by simp)
  obtain ⟨m2, o2⟩ := face F2 b₂ b₃ b₄ rfl d23 d24 d34 (hQeq ▸ by simp) (hQeq ▸ by simp) (hQeq ▸ by simp)
  obtain ⟨m3, -⟩ := face F3 b₃ b₄ b₁ rfl d34 d13.symm d14.symm (hQeq ▸ by simp) (hQeq ▸ by simp) (hQeq ▸ by simp)
  obtain ⟨m4, -⟩ := face F4 b₄ b₁ b₂ rfl d14.symm d24.symm d12 (hQeq ▸ by simp) (hQeq ▸ by simp) (hQeq ▸ by simp)
  have e2 : b₁ + b₃ - b₂ = b₄ := by rw [par]; abel
  have e4 : b₁ + b₃ - b₄ = b₂ := by rw [par]; abel
  have e1 : b₁ + b₃ - b₁ = b₃ := by abel
  have e3 : b₁ + b₃ - b₃ = b₁ := by abel
  have o3 : OnCircleOfRadius F3 (c F1) := by
    apply reflect_circle b₁ b₃ _ _ o1
    intro y hy; simp only [F3, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e3]; simp [F1]
    · rw [e4]; simp [F1]
    · rw [e1]; simp [F1]
  have o4 : OnCircleOfRadius F4 (c F2) := by
    apply reflect_circle b₁ b₃ _ _ o2
    intro y hy; simp only [F4, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e4]; simp [F2]
    · rw [e1]; simp [F2]
    · rw [e2]; simp [F2]
  have c3_1 : c F3 = c F1 := (track F3 ((mem_powersetCard.mp m3).1.trans QX') (mem_powersetCard.mp m3).2 (c F1)).mpr o3
  have c4_2 : c F4 = c F2 := (track F4 ((mem_powersetCard.mp m4).1.trans QX') (mem_powersetCard.mp m4).2 (c F2)).mpr o4
  have n12 : F1 ≠ F2 := fun e => by
    have : b₁ ∈ F2 := by rw [← e]; simp [F1]
    simp only [F2, mem_insert, mem_singleton] at this; tauto
  have n13 : F1 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e]; simp [F1]
    simp only [F3, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have n14 : F1 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e]; simp [F1]
    simp only [F4, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have n23 : F2 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e]; simp [F2]
    simp only [F3, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have n24 : F2 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e]; simp [F2]
    simp only [F4, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have n34 : F3 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e]; simp [F3]
    simp only [F4, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have sub : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)) ⊆
      (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m1, m3⟩, n13.symm, c3_1⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m3, m1⟩, n13, c3_1.symm⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m2, m4⟩, n24.symm, c4_2⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m4, m2⟩, n24, c4_2.symm⟩
  have c4 : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · intro h; exact n24 (Prod.ext_iff.mp h).1
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n23 h.1.symm, fun h => n34 h.1⟩
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n13 h.1, fun h => n12 h.1, fun h => n14 h.1⟩
  exact ⟨c4 ▸ card_le_card sub, par⟩

lemma fan_cycle_to_M (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r) :
    let cyc (a : ℝ²) (Q : Finset ℝ²) := ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r
    let P_set := (X.powersetCard 4).filter (fun Q => ∃ a ∈ X \ Q, cyc a Q)
    let M_set := (X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
    P_set ⊆ M_set ∧
    (∀ Q ∈ P_set, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄) ∧
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (cyc a)).card) =
      ∑ Q ∈ P_set, ((X \ Q).filter (fun a => cyc a Q)).card := by
  dsimp only
  let cyc (a : ℝ²) (Q : Finset ℝ²) := ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
    c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r
  let P_set := (X.powersetCard 4).filter (fun Q => ∃ a ∈ X \ Q, cyc a Q)
  let M_set := (X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
  have hsub : P_set ⊆ M_set ∧ ∀ Q ∈ P_set, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄ := by
    have extract : ∀ Q ∈ P_set, ∃ b₁ b₂ b₃ b₄ : ℝ²,
        Q = {b₁, b₂, b₃, b₄} ∧
        4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card ∧
        b₁ + b₃ = b₂ + b₄ := by
      intro Q hQ
      obtain ⟨hQ4, a, haQ, r, b₁, b₂, b₃, b₄, hQeq, c12, c23, c34, c41⟩ := mem_filter.mp hQ
      obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
      obtain ⟨ha, anQ⟩ := mem_sdiff.mp haQ
      have hQe : Q ∈ (X.erase a).powersetCard 4 := mem_powersetCard.mpr ⟨subset_erase.mpr ⟨QX, anQ⟩, Q4⟩
      have hc := cycC_to_parallelogram X gp c track ha hQe hQeq c12 c23 c34 c41
      exact ⟨b₁, b₂, b₃, b₄, hQeq, hc.1, hc.2⟩
    constructor
    · intro Q hQ
      obtain ⟨b₁, b₂, b₃, b₄, _, h4, _⟩ := extract Q hQ
      exact mem_filter.mpr ⟨(mem_filter.mp hQ).1, h4⟩
    · intro Q hQ
      obtain ⟨b₁, b₂, b₃, b₄, hQeq, _, hpar⟩ := extract Q hQ
      exact ⟨b₁, b₂, b₃, b₄, hQeq, hpar⟩
  refine ⟨hsub.1, hsub.2, ?_⟩
  have stepL : ∀ a ∈ X, (((X.erase a).powersetCard 4).filter (cyc a)).card =
      (P_set.filter (fun Q => a ∉ Q ∧ cyc a Q)).card := by
    intro a ha
    congr 1; ext Q
    dsimp only [P_set]
    simp only [mem_filter]
    constructor
    · rintro ⟨hQe, hcyc⟩
      obtain ⟨Qe, Q4⟩ := mem_powersetCard.mp hQe
      have QX : Q ⊆ X := Qe.trans (erase_subset a X)
      have anQ : a ∉ Q := fun h => notMem_erase a X (Qe h)
      exact ⟨⟨mem_powersetCard.mpr ⟨QX, Q4⟩, a, mem_sdiff.mpr ⟨ha, anQ⟩, hcyc⟩, anQ, hcyc⟩
    · rintro ⟨hQP, anQ, hcyc⟩
      obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQP.1
      exact ⟨mem_powersetCard.mpr ⟨subset_erase.mpr ⟨QX, anQ⟩, Q4⟩, hcyc⟩
  rw [sum_congr rfl stepL, OMA.CircumradiusOverlap.exchange X P_set (fun a Q => a ∉ Q ∧ cyc a Q)]
  apply sum_congr rfl; intro Q _
  congr 1; ext a; simp only [mem_filter, mem_sdiff]
  exact ⟨fun ⟨haX, hanQ, hcyc⟩ => ⟨⟨haX, hanQ⟩, hcyc⟩, fun ⟨⟨haX, hanQ⟩, hcyc⟩ => ⟨haX, hanQ, hcyc⟩⟩

private lemma cycC_poly_scalar (a0 a1 v0 v1 w0 w1 u0 u1 o10 o11 o20 o21 o30 o31 o40 o41 R2 : ℝ)
    (y10 : o10 = u0 - a0 / 2 + (v0 + w0) / 2)
    (y11 : o11 = u1 - a1 / 2 + (v1 + w1) / 2)
    (y40 : o40 = u0 - a0 / 2 - (v0 + w0) / 2)
    (y41 : o41 = u1 - a1 / 2 - (v1 + w1) / 2)
    (y20 : o20 = -u0 - a0 / 2 + (v0 - w0) / 2)
    (y21 : o21 = -u1 - a1 / 2 + (v1 - w1) / 2)
    (y30 : o30 = -u0 - a0 / 2 - (v0 - w0) / 2)
    (y31 : o31 = -u1 - a1 / 2 - (v1 - w1) / 2)
    (ho1 : o10 ^ 2 + o11 ^ 2 = R2)
    (ho2 : o20 ^ 2 + o21 ^ 2 = R2)
    (ho3 : o30 ^ 2 + o31 ^ 2 = R2)
    (ho4 : o40 ^ 2 + o41 ^ 2 = R2) :
    (w0 * w1 - v0 * v1) * (a0 ^ 2 - a1 ^ 2) +
      ((w1 ^ 2 - w0 ^ 2) - (v1 ^ 2 - v0 ^ 2)) * (a0 * a1) -
      (v0 * w1 - v1 * w0) * (v0 * w0 + v1 * w1) = 0 := by
  have h2ne0 : (2 : ℝ) ≠ 0 := by norm_num
  have eq14 : (u0 - a0 / 2) * (v0 + w0) + (u1 - a1 / 2) * (v1 + w1) = 0 := by
    have id14 : 2 * ((u0 - a0 / 2) * (v0 + w0) + (u1 - a1 / 2) * (v1 + w1)) =
        (o10 ^ 2 + o11 ^ 2) - (o40 ^ 2 + o41 ^ 2) := by
      rw [y10, y11, y40, y41]; ring
    have h_eq : (o10 ^ 2 + o11 ^ 2) - (o40 ^ 2 + o41 ^ 2) = 0 := by rw [ho1, ho4, sub_self]
    rw [h_eq] at id14
    exact (mul_eq_zero.mp id14).resolve_left h2ne0
  have eq23 : (u0 + a0 / 2) * (v0 - w0) + (u1 + a1 / 2) * (v1 - w1) = 0 := by
    have id23 : 2 * ((u0 + a0 / 2) * (v0 - w0) + (u1 + a1 / 2) * (v1 - w1)) =
        (o30 ^ 2 + o31 ^ 2) - (o20 ^ 2 + o21 ^ 2) := by
      rw [y20, y21, y30, y31]; ring
    have h_eq : (o30 ^ 2 + o31 ^ 2) - (o20 ^ 2 + o21 ^ 2) = 0 := by rw [ho3, ho2, sub_self]
    rw [h_eq] at id23
    exact (mul_eq_zero.mp id23).resolve_left h2ne0
  have eq12 : 2 * (u0 * a0 + u1 * a1) = v0 * w0 + v1 * w1 := by
    have id12 : 2 * (2 * (u0 * a0 + u1 * a1) - (v0 * w0 + v1 * w1)) =
        (o20 ^ 2 + o21 ^ 2 + o30 ^ 2 + o31 ^ 2) - (o10 ^ 2 + o11 ^ 2 + o40 ^ 2 + o41 ^ 2) := by
      rw [y10, y11, y40, y41, y20, y21, y30, y31]; ring
    have h_eq : (o20 ^ 2 + o21 ^ 2 + o30 ^ 2 + o31 ^ 2) - (o10 ^ 2 + o11 ^ 2 + o40 ^ 2 + o41 ^ 2) = 0 := by
      linear_combination ho2 + ho3 - ho1 - ho4
    rw [h_eq] at id12
    exact sub_eq_zero.mp ((mul_eq_zero.mp id12).resolve_left h2ne0)
  have eq_uv : 2 * (u0 * v0 + u1 * v1) = a0 * w0 + a1 * w1 := by linear_combination eq14 + eq23
  have eq_uw : 2 * (u0 * w0 + u1 * w1) = a0 * v0 + a1 * v1 := by linear_combination eq14 - eq23
  have eq_u0 : 2 * (v0 * w1 - v1 * w0) * u0 = w1 * (a0 * w0 + a1 * w1) - v1 * (a0 * v0 + a1 * v1) := by
    linear_combination w1 * eq_uv - v1 * eq_uw
  have eq_u1 : 2 * (v0 * w1 - v1 * w0) * u1 = -w0 * (a0 * w0 + a1 * w1) + v0 * (a0 * v0 + a1 * v1) := by
    linear_combination -w0 * eq_uv + v0 * eq_uw
  linear_combination -a0 * eq_u0 - a1 * eq_u1 + (v0 * w1 - v1 * w0) * eq12

private lemma cycC_hyperbola_symm (v0 v1 w0 w1 a0 a1 vu0 vu1 wu0 wu1 : ℝ)
    (h : (wu0 * wu1 - vu0 * vu1) * (a0 ^ 2 - a1 ^ 2) +
        ((wu1 ^ 2 - wu0 ^ 2) - (vu1 ^ 2 - vu0 ^ 2)) * (a0 * a1) -
        (vu0 * wu1 - vu1 * wu0) * (vu0 * wu0 + vu1 * wu1) = 0)
    (hc : (vu0 = v0 ∧ vu1 = v1 ∧ wu0 = w0 ∧ wu1 = w1) ∨
          (vu0 = v0 ∧ vu1 = v1 ∧ wu0 = -w0 ∧ wu1 = -w1) ∨
          (vu0 = -v0 ∧ vu1 = -v1 ∧ wu0 = w0 ∧ wu1 = w1) ∨
          (vu0 = -v0 ∧ vu1 = -v1 ∧ wu0 = -w0 ∧ wu1 = -w1) ∨
          (vu0 = w0 ∧ vu1 = w1 ∧ wu0 = v0 ∧ wu1 = v1) ∨
          (vu0 = w0 ∧ vu1 = w1 ∧ wu0 = -v0 ∧ wu1 = -v1) ∨
          (vu0 = -w0 ∧ vu1 = -w1 ∧ wu0 = v0 ∧ wu1 = v1) ∨
          (vu0 = -w0 ∧ vu1 = -w1 ∧ wu0 = -v0 ∧ wu1 = -v1)) :
    (w0 * w1 - v0 * v1) * (a0 ^ 2 - a1 ^ 2) +
        ((w1 ^ 2 - w0 ^ 2) - (v1 ^ 2 - v0 ^ 2)) * (a0 * a1) -
        (v0 * w1 - v1 * w0) * (v0 * w0 + v1 * w1) = 0 := by
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact h
  · linear_combination h
  · linear_combination h
  · linear_combination h
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h

private lemma cycC_s_or_neg {Q : Finset ℝ²} {b₁ b₂ b₃ b₄ u₁ u₂ u₃ u₄ m : ℝ²}
    (hm : m = (1 / 2 : ℝ) • (b₁ + b₃))
    (hQeq : Q = {b₁, b₂, b₃, b₄}) (par : b₁ + b₃ = b₂ + b₄)
    (hQu : Q = {u₁, u₂, u₃, u₄}) (mu_eq : (1 / 2 : ℝ) • (u₁ + u₃) = m)
    (d13 : b₁ ≠ b₃) (d24 : b₂ ≠ b₄) (du12 : u₁ ≠ u₂) (du23 : u₂ ≠ u₃) :
    ((u₁ - m = b₁ - m ∧ u₂ - m = b₂ - m) ∨ (u₁ - m = b₁ - m ∧ u₂ - m = -(b₂ - m)) ∨
      (u₁ - m = -(b₁ - m) ∧ u₂ - m = b₂ - m) ∨ (u₁ - m = -(b₁ - m) ∧ u₂ - m = -(b₂ - m)) ∨
      (u₁ - m = b₂ - m ∧ u₂ - m = b₁ - m) ∨ (u₁ - m = b₂ - m ∧ u₂ - m = -(b₁ - m)) ∨
      (u₁ - m = -(b₂ - m) ∧ u₂ - m = b₁ - m) ∨ (u₁ - m = -(b₂ - m) ∧ u₂ - m = -(b₁ - m))) := by
  let v := b₁ - m
  let w := b₂ - m
  let vu := u₁ - m
  let wu := u₂ - m
  have b3_eq : b₃ - m = -v := by
    ext i; simp only [v, hm, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have b4_eq : b₄ - m = -w := by
    ext i; simp only [w, hm, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have := congrArg (fun z : ℝ² => z i) par; simp only [PiLp.add_apply] at this; linarith
  have mem_Q (u : ℝ²) (hu : u ∈ Q) : u - m = v ∨ u - m = -v ∨ u - m = w ∨ u - m = -w := by
    rw [hQeq] at hu; simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · left; rfl
    · right; right; left; rfl
    · right; left; exact b3_eq
    · right; right; right; exact b4_eq
  have vu_mem := mem_Q u₁ (hQu ▸ by simp)
  have wu_mem := mem_Q u₂ (hQu ▸ by simp)
  have hne1 : wu ≠ vu := fun e => du12 (by
    ext i; have := congrArg (fun z : ℝ² => z i) e
    simp only [vu, wu, PiLp.sub_apply] at this; linarith)
  have hne2 : wu ≠ -vu := by
    intro e
    have u3eq : u₃ - m = -vu := by
      ext i; have h0 := congrArg (fun z : ℝ² => z i) mu_eq
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, vu, PiLp.neg_apply, PiLp.sub_apply] at h0 ⊢
      linarith
    apply du23
    ext i; have := congrArg (fun z : ℝ² => z i) (e.trans u3eq.symm)
    simp only [wu, PiLp.sub_apply] at this; linarith
  have v_ne_neg : v ≠ -v := by
    intro e; apply d13; ext i
    have h0 := congrArg (fun z : ℝ² => z i) e
    have := congrArg (fun z : ℝ² => z i) b3_eq
    simp only [v, PiLp.neg_apply, PiLp.sub_apply] at h0 this; linarith
  have w_ne_neg : w ≠ -w := by
    intro e; apply d24; ext i
    have h0 := congrArg (fun z : ℝ² => z i) e
    have := congrArg (fun z : ℝ² => z i) b4_eq
    simp only [w, PiLp.neg_apply, PiLp.sub_apply] at h0 this; linarith
  rcases vu_mem with h | h | h | h <;> rcases wu_mem with k | k | k | k
  · exact absurd (k.trans h.symm) hne1
  · exact absurd (k.trans (congrArg Neg.neg h.symm)) hne2
  · exact Or.inl ⟨h, k⟩
  · exact Or.inr (Or.inl ⟨h, k⟩)
  · exact absurd (k.trans (by rw [show vu = -v from h, neg_neg])) hne2
  · exact absurd (k.trans h.symm) hne1
  · exact Or.inr (Or.inr (Or.inl ⟨h, k⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩)))))
  · exact absurd (k.trans h.symm) hne1
  · exact absurd (k.trans (congrArg Neg.neg h.symm)) hne2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, k⟩))))))
  · exact absurd (k.trans (by rw [show vu = -w from h, neg_neg])) hne2
  · exact absurd (k.trans h.symm) hne1

lemma cycC_on_hyperbola (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    {a : ℝ²} (ha : a ∈ X) {Q : Finset ℝ²} (hQ4 : Q ∈ X.powersetCard 4) (anQ : a ∉ Q)
    {b₁ b₂ b₃ b₄ : ℝ²} (hQeq : Q = {b₁, b₂, b₃, b₄}) (par : b₁ + b₃ = b₂ + b₄)
    (hcyc : ∃ r : ℝ, ∃ u₁ u₂ u₃ u₄ : ℝ², Q = {u₁, u₂, u₃, u₄} ∧
      c {a, u₁, u₂} = r ∧ c {a, u₂, u₃} = r ∧ c {a, u₃, u₄} = r ∧ c {a, u₄, u₁} = r) :
    let m := (1 / 2 : ℝ) • (b₁ + b₃)
    let v := b₁ - m
    let w := b₂ - m
    let A := w 0 * w 1 - v 0 * v 1
    let B := (w 1 ^ 2 - w 0 ^ 2) - (v 1 ^ 2 - v 0 ^ 2)
    let C := (v 0 * w 1 - v 1 * w 0) * (v 0 * w 0 + v 1 * w 1)
    let x := a - m
    A * (x 0 ^ 2 - x 1 ^ 2) + B * (x 0 * x 1) - C = 0 ∧ 4 * A ^ 2 + B ^ 2 ≠ 0 := by
  dsimp only
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQeq ▸ Q4)
  have h₁ : b₁ ∈ X := QX (hQeq ▸ by simp)
  have h₂ : b₂ ∈ X := QX (hQeq ▸ by simp)
  have h₃ : b₃ ∈ X := QX (hQeq ▸ by simp)
  have h₄ : b₄ ∈ X := QX (hQeq ▸ by simp)
  let m := (1 / 2 : ℝ) • (b₁ + b₃)
  let v := b₁ - m
  let w := b₂ - m
  have hnz_AB : 4 * (w 0 * w 1 - v 0 * v 1) ^ 2 + ((w 1 ^ 2 - w 0 ^ 2) - (v 1 ^ 2 - v 0 ^ 2)) ^ 2 ≠ 0 := by
    have id_sq : 4 * (w 0 * w 1 - v 0 * v 1) ^ 2 + ((w 1 ^ 2 - w 0 ^ 2) - (v 1 ^ 2 - v 0 ^ 2)) ^ 2 =
        ((w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2) * ((w 0 + v 0) ^ 2 + (w 1 + v 1) ^ 2) := by ring
    rw [id_sq]
    apply mul_ne_zero
    · intro h
      have hwv0 : w 0 - v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 1 - v 1)])
      have hwv1 : w 1 - v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0 - v 0)])
      have h00 : b₁ 0 = b₂ 0 := by change b₂ 0 - m 0 - (b₁ 0 - m 0) = 0 at hwv0; linarith
      have h11 : b₁ 1 = b₂ 1 := by change b₂ 1 - m 1 - (b₁ 1 - m 1) = 0 at hwv1; linarith
      exact d12 (by ext i; fin_cases i; exact h00; exact h11)
    · intro h
      have hwv0 : w 0 + v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 1 + v 1)])
      have hwv1 : w 1 + v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0 + v 0)])
      have b3eq : b₃ = m - v := by
        ext i; simp only [m, v, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      have h30 := congrArg (fun z : ℝ² => z 0) b3eq
      have h31 := congrArg (fun z : ℝ² => z 1) b3eq
      simp only [PiLp.sub_apply] at h30 h31
      have h00 : b₂ 0 = b₃ 0 := by change b₂ 0 - m 0 + (b₁ 0 - m 0) = 0 at hwv0; change b₃ 0 = m 0 - (b₁ 0 - m 0) at h30; linarith
      have h11 : b₂ 1 = b₃ 1 := by change b₂ 1 - m 1 + (b₁ 1 - m 1) = 0 at hwv1; change b₃ 1 = m 1 - (b₁ 1 - m 1) at h31; linarith
      exact d23 (by ext i; fin_cases i; exact h00; exact h11)
  refine ⟨?_, hnz_AB⟩
  obtain ⟨r, u₁, u₂, u₃, u₄, hQu, c12, c23, c34, c41⟩ := hcyc
  have hQe : Q ∈ (X.erase a).powersetCard 4 := mem_powersetCard.mpr ⟨subset_erase.mpr ⟨QX, anQ⟩, Q4⟩
  have par_u := (cycC_to_parallelogram X gp c track ha hQe hQu c12 c23 c34 c41).2
  have du := distinct4 (hQu ▸ Q4)
  obtain ⟨du12, du13, du14, du23, du24, du34⟩ := du
  have hu1 : u₁ ∈ X := QX (hQu ▸ by simp)
  have hu2 : u₂ ∈ X := QX (hQu ▸ by simp)
  have hu3 : u₃ ∈ X := QX (hQu ▸ by simp)
  have hu4 : u₄ ∈ X := QX (hQu ▸ by simp)
  have au1 : a ≠ u₁ := fun e => anQ (hQu ▸ by rw [e]; simp)
  have au2 : a ≠ u₂ := fun e => anQ (hQu ▸ by rw [e]; simp)
  have au3 : a ≠ u₃ := fun e => anQ (hQu ▸ by rw [e]; simp)
  have au4 : a ≠ u₄ := fun e => anQ (hQu ▸ by rw [e]; simp)
  have ocu (x y : ℝ²) (hx : x ∈ X) (hy : y ∈ X) (ax : a ≠ x) (ay : a ≠ y) (xy : x ≠ y)
      (hc : c {a, x, y} = r) : OnCircleOfRadius {a, x, y} r := by
    have s : ({a, x, y} : Finset ℝ²) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    exact (track _ s (card_eq_three.mpr ⟨a, x, y, ax, ay, xy, rfl⟩) r).mp hc
  obtain ⟨o₁, k₁⟩ := ocu u₁ u₂ hu1 hu2 au1 au2 du12 c12
  obtain ⟨o₃, k₃⟩ := ocu u₂ u₃ hu2 hu3 au2 au3 du23 c23
  obtain ⟨o₄, k₄⟩ := ocu u₃ u₄ hu3 hu4 au3 au4 du34 c34
  obtain ⟨o₂, k₂⟩ := ocu u₄ u₁ hu4 hu1 au4 au1 du14.symm c41
  have card4 (p q s t : ℝ²) (pq : p ≠ q) (ps : p ≠ s) (pt : p ≠ t) (qs : q ≠ s) (qt : q ≠ t)
      (st : s ≠ t) : ({p, q, s, t} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [pq, ps, pt]), card_insert_of_notMem (by simp [qs, qt]), card_pair st]
  have n12 : o₁ ≠ o₂ := centres_ne (r := r) gp.2 ha hu2 hu1 hu4 (card4 _ _ _ _ au2 au1 au4 du12.symm du24 du14)
    (fun p hp => k₁ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => k₂ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have n13 : o₁ ≠ o₃ := centres_ne (r := r) gp.2 ha hu1 hu2 hu3 (card4 _ _ _ _ au1 au2 au3 du12 du13 du23)
    (fun p hp => k₁ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => k₃ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have n24 : o₂ ≠ o₄ := centres_ne (r := r) gp.2 ha hu1 hu4 hu3 (card4 _ _ _ _ au1 au4 au3 du14 du13 du34.symm)
    (fun p hp => k₂ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => k₄ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have n34 : o₃ ≠ o₄ := centres_ne (r := r) gp.2 ha hu2 hu3 hu4 (card4 _ _ _ _ au2 au3 au4 du23 du24 du34)
    (fun p hp => k₃ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => k₄ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have ho12 := chord_sum au1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ u₁ (by simp)) (k₂ u₁ (by simp))
  have ho13 := chord_sum au2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ u₂ (by simp)) (k₃ u₂ (by simp))
  have ho24 := chord_sum au4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ u₄ (by simp)) (k₄ u₄ (by simp))
  have ho34 := chord_sum au3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ u₃ (by simp)) (k₄ u₃ (by simp))
  have mu_eq : (1 / 2 : ℝ) • (u₁ + u₃) = m := by
    have s4 : b₁ + b₂ + b₃ + b₄ = u₁ + u₂ + u₃ + u₄ := by
      have : ∑ p ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²), p = ∑ p ∈ ({u₁, u₂, u₃, u₄} : Finset ℝ²), p := by
        rw [← hQeq, ← hQu]
      rw [sum_insert (by simp [d12, d13, d14]), sum_insert (by simp [d23, d24]), sum_pair d34] at this
      rw [sum_insert (by simp [du12, du13, du14]), sum_insert (by simp [du23, du24]), sum_pair du34] at this
      abel_nf at this ⊢; exact this
    ext i
    have hpar := congrArg (fun z : ℝ² => z i) par
    have hparu := congrArg (fun z : ℝ² => z i) par_u
    have hs4 := congrArg (fun z : ℝ² => z i) s4
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m] at hpar hparu hs4 ⊢
    linarith
  let vu := u₁ - m
  let wu := u₂ - m
  let Au := wu 0 * wu 1 - vu 0 * vu 1
  let Bu := (wu 1 ^ 2 - wu 0 ^ 2) - (vu 1 ^ 2 - vu 0 ^ 2)
  let Cu := (vu 0 * wu 1 - vu 1 * wu 0) * (vu 0 * wu 0 + vu 1 * wu 1)
  have hu_poly : Au * ((a 0 - m 0) ^ 2 - (a 1 - m 1) ^ 2) + Bu * ((a 0 - m 0) * (a 1 - m 1)) - Cu = 0 := by
    let y₁ := o₁ - m - (1 / 2 : ℝ) • (a - m)
    let y₄ := o₄ - m - (1 / 2 : ℝ) • (a - m)
    let uu := (1 / 2 : ℝ) • (y₁ + y₄)
    have dsq : ∀ p o : ℝ², dist p o = r → (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = r ^ 2 := by
      intro p o h; rw [← dist_sq_two, h]
    have ha1 := dsq a o₁ (k₁ a (by simp))
    have ha2 := dsq a o₂ (k₂ a (by simp))
    have ha3 := dsq a o₃ (k₃ a (by simp))
    have ha4 := dsq a o₄ (k₄ a (by simp))
    have e12_0 := congrArg (fun z : ℝ² => z 0) ho12; have e12_1 := congrArg (fun z : ℝ² => z 1) ho12
    have e13_0 := congrArg (fun z : ℝ² => z 0) ho13; have e13_1 := congrArg (fun z : ℝ² => z 1) ho13
    have e24_0 := congrArg (fun z : ℝ² => z 0) ho24; have e24_1 := congrArg (fun z : ℝ² => z 1) ho24
    have e34_0 := congrArg (fun z : ℝ² => z 0) ho34; have e34_1 := congrArg (fun z : ℝ² => z 1) ho34
    have m0 := congrArg (fun z : ℝ² => z 0) mu_eq
    have m1 := congrArg (fun z : ℝ² => z 1) mu_eq
    have p0 := congrArg (fun z : ℝ² => z 0) par_u
    have p1 := congrArg (fun z : ℝ² => z 1) par_u
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e12_0 e12_1 e13_0 e13_1 e24_0 e24_1 e34_0 e34_1 m0 m1 p0 p1
    have y_coords :
        o₁ 0 - a 0 = uu 0 - (a 0 - m 0) / 2 + (vu 0 + wu 0) / 2 ∧
        o₁ 1 - a 1 = uu 1 - (a 1 - m 1) / 2 + (vu 1 + wu 1) / 2 ∧
        o₄ 0 - a 0 = uu 0 - (a 0 - m 0) / 2 - (vu 0 + wu 0) / 2 ∧
        o₄ 1 - a 1 = uu 1 - (a 1 - m 1) / 2 - (vu 1 + wu 1) / 2 ∧
        o₂ 0 - a 0 = -uu 0 - (a 0 - m 0) / 2 + (vu 0 - wu 0) / 2 ∧
        o₂ 1 - a 1 = -uu 1 - (a 1 - m 1) / 2 + (vu 1 - wu 1) / 2 ∧
        o₃ 0 - a 0 = -uu 0 - (a 0 - m 0) / 2 - (vu 0 - wu 0) / 2 ∧
        o₃ 1 - a 1 = -uu 1 - (a 1 - m 1) / 2 - (vu 1 - wu 1) / 2 := by
      simp only [uu, y₁, y₄, vu, wu, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    have ho1 : (o₁ 0 - a 0) ^ 2 + (o₁ 1 - a 1) ^ 2 = r ^ 2 := by rw [← ha1]; ring
    have ho2 : (o₂ 0 - a 0) ^ 2 + (o₂ 1 - a 1) ^ 2 = r ^ 2 := by rw [← ha2]; ring
    have ho3 : (o₃ 0 - a 0) ^ 2 + (o₃ 1 - a 1) ^ 2 = r ^ 2 := by rw [← ha3]; ring
    have ho4 : (o₄ 0 - a 0) ^ 2 + (o₄ 1 - a 1) ^ 2 = r ^ 2 := by rw [← ha4]; ring
    exact cycC_poly_scalar (a 0 - m 0) (a 1 - m 1) (vu 0) (vu 1) (wu 0) (wu 1) (uu 0) (uu 1)
      (o₁ 0 - a 0) (o₁ 1 - a 1) (o₂ 0 - a 0) (o₂ 1 - a 1) (o₃ 0 - a 0) (o₃ 1 - a 1) (o₄ 0 - a 0) (o₄ 1 - a 1) (r ^ 2)
      y_coords.1 y_coords.2.1 y_coords.2.2.1 y_coords.2.2.2.1
      y_coords.2.2.2.2.1 y_coords.2.2.2.2.2.1 y_coords.2.2.2.2.2.2.1 y_coords.2.2.2.2.2.2.2
      ho1 ho2 ho3 ho4
  have s_or_neg := cycC_s_or_neg (m := m) rfl hQeq par hQu mu_eq d13 d24 du12 du23
  have cpos (p q : ℝ²) (h : p = q) : p 0 = q 0 ∧ p 1 = q 1 :=
    ⟨congrArg (fun z : ℝ² => z 0) h, congrArg (fun z : ℝ² => z 1) h⟩
  have cneg (p q : ℝ²) (h : p = -q) : p 0 = -q 0 ∧ p 1 = -q 1 :=
    ⟨by simpa only [PiLp.neg_apply] using congrArg (fun z : ℝ² => z 0) h,
     by simpa only [PiLp.neg_apply] using congrArg (fun z : ℝ² => z 1) h⟩
  dsimp only [Au, Bu, Cu] at hu_poly
  refine cycC_hyperbola_symm (v 0) (v 1) (w 0) (w 1) (a 0 - m 0) (a 1 - m 1) (vu 0) (vu 1) (wu 0) (wu 1) hu_poly ?_
  rcases s_or_neg with ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩
  · exact Or.inl ⟨(cpos _ _ hv).1, (cpos _ _ hv).2, (cpos _ _ hw).1, (cpos _ _ hw).2⟩
  · exact Or.inr (Or.inl ⟨(cpos _ _ hv).1, (cpos _ _ hv).2, (cneg _ _ hw).1, (cneg _ _ hw).2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(cneg _ _ hv).1, (cneg _ _ hv).2, (cpos _ _ hw).1, (cpos _ _ hw).2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(cneg _ _ hv).1, (cneg _ _ hv).2, (cneg _ _ hw).1, (cneg _ _ hw).2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(cpos _ _ hv).1, (cpos _ _ hv).2, (cpos _ _ hw).1, (cpos _ _ hw).2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(cpos _ _ hv).1, (cpos _ _ hv).2, (cneg _ _ hw).1, (cneg _ _ hw).2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(cneg _ _ hv).1, (cneg _ _ hv).2, (cpos _ _ hw).1, (cpos _ _ hw).2⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(cneg _ _ hv).1, (cneg _ _ hv).2, (cneg _ _ hw).1, (cneg _ _ hw).2⟩))))))

private lemma qvf_poly_uv (p₁ p₂ p₃ m : ℝ²) (e0 e1 f0 f1 A B C u v : ℝ)
    (he0 : e0 = p₂ 0 - p₁ 0) (he1 : e1 = p₂ 1 - p₁ 1)
    (hf0 : f0 = p₃ 0 - p₁ 0) (hf1 : f1 = p₃ 1 - p₁ 1)
    (hp1 : A * ((p₁ 0 - m 0) ^ 2 - (p₁ 1 - m 1) ^ 2) + B * ((p₁ 0 - m 0) * (p₁ 1 - m 1)) - C = 0)
    (hp2 : A * ((p₂ 0 - m 0) ^ 2 - (p₂ 1 - m 1) ^ 2) + B * ((p₂ 0 - m 0) * (p₂ 1 - m 1)) - C = 0)
    (hp3 : A * ((p₃ 0 - m 0) ^ 2 - (p₃ 1 - m 1) ^ 2) + B * ((p₃ 0 - m 0) * (p₃ 1 - m 1)) - C = 0) :
    A * ((p₁ 0 + u * e0 + v * f0 - m 0) ^ 2 - (p₁ 1 + u * e1 + v * f1 - m 1) ^ 2) +
    B * ((p₁ 0 + u * e0 + v * f0 - m 0) * (p₁ 1 + u * e1 + v * f1 - m 1)) - C =
    (A * (e0 ^ 2 - e1 ^ 2) + B * (e0 * e1)) * (u * (u - 1)) +
    (2 * A * (e0 * f0 - e1 * f1) + B * (e0 * f1 + e1 * f0)) * (u * v) +
    (A * (f0 ^ 2 - f1 ^ 2) + B * (f0 * f1)) * (v * (v - 1)) := by
  have he0' : p₂ 0 = p₁ 0 + e0 := by linarith
  have he1' : p₂ 1 = p₁ 1 + e1 := by linarith
  have hf0' : p₃ 0 = p₁ 0 + f0 := by linarith
  have hf1' : p₃ 1 = p₁ 1 + f1 := by linarith
  rw [he0', he1'] at hp2; rw [hf0', hf1'] at hp3
  linear_combination (1 - u - v) * hp1 + u * hp2 + v * hp3

private lemma qvf_zero_imp_AB (p₁ p₂ p₃ m₁ m₂ : ℝ²)
    (e0 e1 f0 f1 Δ A₁ B₁ C₁ A₂ B₂ C₂ α₁ β₁ γ₁ α₂ β₂ γ₂ c₁ c₂ : ℝ)
    (he0 : e0 = p₂ 0 - p₁ 0) (he1 : e1 = p₂ 1 - p₁ 1)
    (hf0 : f0 = p₃ 0 - p₁ 0) (hf1 : f1 = p₃ 1 - p₁ 1)
    (hΔ_eq : Δ = e0 * f1 - e1 * f0) (hΔ : Δ ≠ 0)
    (hα1 : α₁ = A₁ * (e0 ^ 2 - e1 ^ 2) + B₁ * (e0 * e1))
    (hβ1 : β₁ = 2 * A₁ * (e0 * f0 - e1 * f1) + B₁ * (e0 * f1 + e1 * f0))
    (hγ1 : γ₁ = A₁ * (f0 ^ 2 - f1 ^ 2) + B₁ * (f0 * f1))
    (hα2 : α₂ = A₂ * (e0 ^ 2 - e1 ^ 2) + B₂ * (e0 * e1))
    (hβ2 : β₂ = 2 * A₂ * (e0 * f0 - e1 * f1) + B₂ * (e0 * f1 + e1 * f0))
    (hγ2 : γ₂ = A₂ * (f0 ^ 2 - f1 ^ 2) + B₂ * (f0 * f1))
    (hp11 : A₁ * ((p₁ 0 - m₁ 0) ^ 2 - (p₁ 1 - m₁ 1) ^ 2) + B₁ * ((p₁ 0 - m₁ 0) * (p₁ 1 - m₁ 1)) - C₁ = 0)
    (hp12 : A₁ * ((p₂ 0 - m₁ 0) ^ 2 - (p₂ 1 - m₁ 1) ^ 2) + B₁ * ((p₂ 0 - m₁ 0) * (p₂ 1 - m₁ 1)) - C₁ = 0)
    (hp13 : A₁ * ((p₃ 0 - m₁ 0) ^ 2 - (p₃ 1 - m₁ 1) ^ 2) + B₁ * ((p₃ 0 - m₁ 0) * (p₃ 1 - m₁ 1)) - C₁ = 0)
    (hp21 : A₂ * ((p₁ 0 - m₂ 0) ^ 2 - (p₁ 1 - m₂ 1) ^ 2) + B₂ * ((p₁ 0 - m₂ 0) * (p₁ 1 - m₂ 1)) - C₂ = 0)
    (hp22 : A₂ * ((p₂ 0 - m₂ 0) ^ 2 - (p₂ 1 - m₂ 1) ^ 2) + B₂ * ((p₂ 0 - m₂ 0) * (p₂ 1 - m₂ 1)) - C₂ = 0)
    (hp23 : A₂ * ((p₃ 0 - m₂ 0) ^ 2 - (p₃ 1 - m₂ 1) ^ 2) + B₂ * ((p₃ 0 - m₂ 0) * (p₃ 1 - m₂ 1)) - C₂ = 0)
    (hα : c₁ * α₁ + c₂ * α₂ = 0) (hβ : c₁ * β₁ + c₂ * β₂ = 0) (hγ : c₁ * γ₁ + c₂ * γ₂ = 0) :
    ∀ p : ℝ², c₁ * (A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁) +
      c₂ * (A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂) = 0 := by
  intro p
  let u := (f1 * (p 0 - p₁ 0) - f0 * (p 1 - p₁ 1)) / Δ
  let v := (-e1 * (p 0 - p₁ 0) + e0 * (p 1 - p₁ 1)) / Δ
  have px : p 0 = p₁ 0 + u * e0 + v * f0 := by dsimp [u, v]; field_simp [hΔ]; rw [hΔ_eq]; ring
  have py : p 1 = p₁ 1 + u * e1 + v * f1 := by dsimp [u, v]; field_simp [hΔ]; rw [hΔ_eq]; ring
  rw [px, py]
  rw [qvf_poly_uv p₁ p₂ p₃ m₁ e0 e1 f0 f1 A₁ B₁ C₁ u v he0 he1 hf0 hf1 hp11 hp12 hp13]
  rw [qvf_poly_uv p₁ p₂ p₃ m₂ e0 e1 f0 f1 A₂ B₂ C₂ u v he0 he1 hf0 hf1 hp21 hp22 hp23]
  rw [← hα1, ← hβ1, ← hγ1, ← hα2, ← hβ2, ← hγ2]
  linear_combination (u * (u - 1)) * hα + (u * v) * hβ + (v * (v - 1)) * hγ

private lemma qvf_coeff_zero (A₁ B₁ C₁ : ℝ) (m₁ : ℝ²) (A₂ B₂ C₂ : ℝ) (m₂ : ℝ²) (c₁ c₂ : ℝ)
    (h0 : ∀ p : ℝ², c₁ * (A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁) +
      c₂ * (A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂) = 0) :
    c₁ * A₁ + c₂ * A₂ = 0 ∧ c₁ * B₁ + c₂ * B₂ = 0 := by
  let mk (x y : ℝ) : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)
  have mk0 (x y : ℝ) : (mk x y) 0 = x := rfl
  have mk1 (x y : ℝ) : (mk x y) 1 = y := rfl
  have ev00 := h0 (mk 0 0)
  have ev10 := h0 (mk 1 0)
  have evm0 := h0 (mk (-1) 0)
  have ev01 := h0 (mk 0 1)
  have ev11 := h0 (mk 1 1)
  simp only [mk0, mk1] at ev00 ev10 evm0 ev01 ev11
  constructor <;> linarith

private lemma qvf_elim2 (u4 v4 u5 v5 α β : ℝ)
    (hu4 : u4 ≠ 0) (hu5 : u5 ≠ 0) (h245 : (u4 - 1) * v5 - (u5 - 1) * v4 ≠ 0)
    (e4 : 0 = α * (u4 * (u4 - 1)) + β * (u4 * v4))
    (e5 : 0 = α * (u5 * (u5 - 1)) + β * (u5 * v5)) : α = 0 ∧ β = 0 := by
  have d : (u4 * (u4 - 1)) * (u5 * v5) - (u5 * (u5 - 1)) * (u4 * v4) ≠ 0 := by
    have : (u4 * (u4 - 1)) * (u5 * v5) - (u5 * (u5 - 1)) * (u4 * v4) =
        u4 * u5 * ((u4 - 1) * v5 - (u5 - 1) * v4) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hu4 hu5) h245
  have eqA : ((u4 * (u4 - 1)) * (u5 * v5) - (u5 * (u5 - 1)) * (u4 * v4)) * α = 0 := by
    linear_combination -(u5 * v5) * e4 + (u4 * v4) * e5
  have eqB : ((u4 * (u4 - 1)) * (u5 * v5) - (u5 * (u5 - 1)) * (u4 * v4)) * β = 0 := by
    linear_combination (u5 * (u5 - 1)) * e4 - (u4 * (u4 - 1)) * e5
  exact ⟨(mul_eq_zero.mp eqA).resolve_left d, (mul_eq_zero.mp eqB).resolve_left d⟩

lemma quad_vanish_five (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (A₁ B₁ C₁ : ℝ) (m₁ : ℝ²) (nz₁ : 4 * A₁ ^ 2 + B₁ ^ 2 ≠ 0)
    (A₂ B₂ C₂ : ℝ) (m₂ : ℝ²) (nz₂ : 4 * A₂ ^ 2 + B₂ ^ 2 ≠ 0)
    (S : Finset ℝ²) (hSX : S ⊆ X) (hS5 : 5 ≤ S.card)
    (h1 : ∀ p ∈ S, A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁ = 0)
    (h2 : ∀ p ∈ S, A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂ = 0) :
    ∃ lam : ℝ, lam ≠ 0 ∧ ∀ p : ℝ²,
      A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂ =
      lam * (A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁) := by
  obtain ⟨S5, hS5sub, c5⟩ := exists_subset_card_eq hS5
  obtain ⟨p₁, S4, p1nS4, eqS5, c4⟩ := card_eq_succ.mp c5
  obtain ⟨p₂, S3, p2nS3, eqS4, c3⟩ := card_eq_succ.mp c4
  obtain ⟨p₃, S2, p3nS2, eqS3, c2⟩ := card_eq_succ.mp c3
  obtain ⟨p₄, S1, p4nS1, eqS2, c1⟩ := card_eq_succ.mp c2
  obtain ⟨p₅, hp5⟩ := card_eq_one.mp c1
  have sub_all : ∀ p, p ∈ ({p₁, p₂, p₃, p₄, p₅} : Finset ℝ²) → p ∈ S := by
    intro p hp
    apply hS5sub
    rw [← eqS5, ← eqS4, ← eqS3, ← eqS2, hp5]
    exact hp
  have mem1 := sub_all p₁ (by simp)
  have mem2 := sub_all p₂ (by simp)
  have mem3 := sub_all p₃ (by simp)
  have mem4 := sub_all p₄ (by simp)
  have mem5 := sub_all p₅ (by simp)
  have x1 := hSX mem1; have x2 := hSX mem2; have x3 := hSX mem3; have x4 := hSX mem4; have x5 := hSX mem5
  have n12 : p₁ ≠ p₂ := fun e => p1nS4 (by rw [← eqS4, e]; simp)
  have n13 : p₁ ≠ p₃ := fun e => p1nS4 (by rw [← eqS4, ← eqS3, e]; simp)
  have n14 : p₁ ≠ p₄ := fun e => p1nS4 (by rw [← eqS4, ← eqS3, ← eqS2, e]; simp)
  have n15 : p₁ ≠ p₅ := fun e => p1nS4 (by rw [← eqS4, ← eqS3, ← eqS2, hp5, e]; simp)
  have n23 : p₂ ≠ p₃ := fun e => p2nS3 (by rw [← eqS3, e]; simp)
  have n24 : p₂ ≠ p₄ := fun e => p2nS3 (by rw [← eqS3, ← eqS2, e]; simp)
  have n25 : p₂ ≠ p₅ := fun e => p2nS3 (by rw [← eqS3, ← eqS2, hp5, e]; simp)
  have n34 : p₃ ≠ p₄ := fun e => p3nS2 (by rw [← eqS2, e]; simp)
  have n35 : p₃ ≠ p₅ := fun e => p3nS2 (by rw [← eqS2, hp5, e]; simp)
  have n45 : p₄ ≠ p₅ := fun e => p4nS1 (by rw [hp5, e]; simp)
  let e0 := p₂ 0 - p₁ 0; let e1 := p₂ 1 - p₁ 1
  let f0 := p₃ 0 - p₁ 0; let f1 := p₃ 1 - p₁ 1
  let Δ := e0 * f1 - e1 * f0
  have hΔ : Δ ≠ 0 := det_ne_zero gp x1 x2 x3 n12 n13 n23
  let u4 := (f1 * (p₄ 0 - p₁ 0) - f0 * (p₄ 1 - p₁ 1)) / Δ
  let v4 := (-e1 * (p₄ 0 - p₁ 0) + e0 * (p₄ 1 - p₁ 1)) / Δ
  let u5 := (f1 * (p₅ 0 - p₁ 0) - f0 * (p₅ 1 - p₁ 1)) / Δ
  let v5 := (-e1 * (p₅ 0 - p₁ 0) + e0 * (p₅ 1 - p₁ 1)) / Δ
  have p4_rep : p₄ 0 = p₁ 0 + u4 * e0 + v4 * f0 ∧ p₄ 1 = p₁ 1 + u4 * e1 + v4 * f1 := by
    constructor <;> dsimp [u4, v4] <;> field_simp [hΔ] <;> ring
  have p5_rep : p₅ 0 = p₁ 0 + u5 * e0 + v5 * f0 ∧ p₅ 1 = p₁ 1 + u5 * e1 + v5 * f1 := by
    constructor <;> dsimp [u5, v5] <;> field_simp [hΔ] <;> ring
  have hu4 : u4 ≠ 0 := by
    intro h0
    have hd := det_ne_zero gp x1 x3 x4 n13 n14 n34
    apply hd
    have : f1 * (p₄ 0 - p₁ 0) - f0 * (p₄ 1 - p₁ 1) = 0 := (div_eq_zero_iff.mp h0).resolve_right hΔ
    linarith
  have hu5 : u5 ≠ 0 := by
    intro h0
    have hd := det_ne_zero gp x1 x3 x5 n13 n15 n35
    apply hd
    have : f1 * (p₅ 0 - p₁ 0) - f0 * (p₅ 1 - p₁ 1) = 0 := (div_eq_zero_iff.mp h0).resolve_right hΔ
    linarith
  have h245 : (u4 - 1) * v5 - (u5 - 1) * v4 ≠ 0 := by
    intro h0
    have hd := det_ne_zero gp x2 x4 x5 n24 n25 n45
    apply hd
    have hp40 : p₄ 0 - p₂ 0 = (u4 - 1) * e0 + v4 * f0 := by linarith [p4_rep.1]
    have hp41 : p₄ 1 - p₂ 1 = (u4 - 1) * e1 + v4 * f1 := by linarith [p4_rep.2]
    have hp50 : p₅ 0 - p₂ 0 = (u5 - 1) * e0 + v5 * f0 := by linarith [p5_rep.1]
    have hp51 : p₅ 1 - p₂ 1 = (u5 - 1) * e1 + v5 * f1 := by linarith [p5_rep.2]
    rw [hp40, hp41, hp50, hp51]
    linear_combination Δ * h0
  let α₁ := A₁ * (e0 ^ 2 - e1 ^ 2) + B₁ * (e0 * e1)
  let β₁ := 2 * A₁ * (e0 * f0 - e1 * f1) + B₁ * (e0 * f1 + e1 * f0)
  let γ₁ := A₁ * (f0 ^ 2 - f1 ^ 2) + B₁ * (f0 * f1)
  let α₂ := A₂ * (e0 ^ 2 - e1 ^ 2) + B₂ * (e0 * e1)
  let β₂ := 2 * A₂ * (e0 * f0 - e1 * f1) + B₂ * (e0 * f1 + e1 * f0)
  let γ₂ := A₂ * (f0 ^ 2 - f1 ^ 2) + B₂ * (f0 * f1)
  let zero_imp_AB (c₁ c₂ : ℝ) := qvf_zero_imp_AB p₁ p₂ p₃ m₁ m₂ e0 e1 f0 f1 Δ A₁ B₁ C₁ A₂ B₂ C₂
    α₁ β₁ γ₁ α₂ β₂ γ₂ c₁ c₂ rfl rfl rfl rfl rfl hΔ rfl rfl rfl rfl rfl rfl
    (h1 p₁ mem1) (h1 p₂ mem2) (h1 p₃ mem3) (h2 p₁ mem1) (h2 p₂ mem2) (h2 p₃ mem3)
  let coeff_zero (c₁ c₂ : ℝ) := qvf_coeff_zero A₁ B₁ C₁ m₁ A₂ B₂ C₂ m₂ c₁ c₂
  have h1_4 := qvf_poly_uv p₁ p₂ p₃ m₁ e0 e1 f0 f1 A₁ B₁ C₁ u4 v4 rfl rfl rfl rfl (h1 p₁ mem1) (h1 p₂ mem2) (h1 p₃ mem3)
  have h1_5 := qvf_poly_uv p₁ p₂ p₃ m₁ e0 e1 f0 f1 A₁ B₁ C₁ u5 v5 rfl rfl rfl rfl (h1 p₁ mem1) (h1 p₂ mem2) (h1 p₃ mem3)
  have h2_4 := qvf_poly_uv p₁ p₂ p₃ m₂ e0 e1 f0 f1 A₂ B₂ C₂ u4 v4 rfl rfl rfl rfl (h2 p₁ mem1) (h2 p₂ mem2) (h2 p₃ mem3)
  have h2_5 := qvf_poly_uv p₁ p₂ p₃ m₂ e0 e1 f0 f1 A₂ B₂ C₂ u5 v5 rfl rfl rfl rfl (h2 p₁ mem1) (h2 p₂ mem2) (h2 p₃ mem3)
  rw [← p4_rep.1, ← p4_rep.2, h1 p₄ mem4] at h1_4
  rw [← p5_rep.1, ← p5_rep.2, h1 p₅ mem5] at h1_5
  rw [← p4_rep.1, ← p4_rep.2, h2 p₄ mem4] at h2_4
  rw [← p5_rep.1, ← p5_rep.2, h2 p₅ mem5] at h2_5
  let elim2 (α β : ℝ) := qvf_elim2 u4 v4 u5 v5 α β hu4 hu5 h245
  have hγ1 : γ₁ ≠ 0 := by
    intro h0
    have h1_4' : 0 = α₁ * (u4 * (u4 - 1)) + β₁ * (u4 * v4) + γ₁ * (v4 * (v4 - 1)) := h1_4
    have h1_5' : 0 = α₁ * (u5 * (u5 - 1)) + β₁ * (u5 * v5) + γ₁ * (v5 * (v5 - 1)) := h1_5
    have e4 : 0 = α₁ * (u4 * (u4 - 1)) + β₁ * (u4 * v4) := by rw [h0, zero_mul, add_zero] at h1_4'; exact h1_4'
    have e5 : 0 = α₁ * (u5 * (u5 - 1)) + β₁ * (u5 * v5) := by rw [h0, zero_mul, add_zero] at h1_5'; exact h1_5'
    obtain ⟨a0, b0⟩ := elim2 α₁ β₁ e4 e5
    obtain ⟨A0, B0⟩ := coeff_zero 1 0 (zero_imp_AB 1 0
      (by rw [one_mul, zero_mul, add_zero, a0])
      (by rw [one_mul, zero_mul, add_zero, b0])
      (by rw [one_mul, zero_mul, add_zero, h0]))
    have hA1 : A₁ = 0 := by rw [one_mul, zero_mul, add_zero] at A0; exact A0
    have hB1 : B₁ = 0 := by rw [one_mul, zero_mul, add_zero] at B0; exact B0
    rw [hA1, hB1] at nz₁; norm_num at nz₁
  have hγ2 : γ₂ ≠ 0 := by
    intro h0
    have h2_4' : 0 = α₂ * (u4 * (u4 - 1)) + β₂ * (u4 * v4) + γ₂ * (v4 * (v4 - 1)) := h2_4
    have h2_5' : 0 = α₂ * (u5 * (u5 - 1)) + β₂ * (u5 * v5) + γ₂ * (v5 * (v5 - 1)) := h2_5
    have e4 : 0 = α₂ * (u4 * (u4 - 1)) + β₂ * (u4 * v4) := by rw [h0, zero_mul, add_zero] at h2_4'; exact h2_4'
    have e5 : 0 = α₂ * (u5 * (u5 - 1)) + β₂ * (u5 * v5) := by rw [h0, zero_mul, add_zero] at h2_5'; exact h2_5'
    obtain ⟨a0, b0⟩ := elim2 α₂ β₂ e4 e5
    obtain ⟨A0, B0⟩ := coeff_zero 0 1 (zero_imp_AB 0 1
      (by rw [zero_mul, one_mul, zero_add, a0])
      (by rw [zero_mul, one_mul, zero_add, b0])
      (by rw [zero_mul, one_mul, zero_add, h0]))
    have hA2 : A₂ = 0 := by rw [zero_mul, one_mul, zero_add] at A0; exact A0
    have hB2 : B₂ = 0 := by rw [zero_mul, one_mul, zero_add] at B0; exact B0
    rw [hA2, hB2] at nz₂; norm_num at nz₂
  have e4c : 0 = (-γ₂ * α₁ + γ₁ * α₂) * (u4 * (u4 - 1)) + (-γ₂ * β₁ + γ₁ * β₂) * (u4 * v4) := by
    linear_combination -γ₂ * h1_4 + γ₁ * h2_4
  have e5c : 0 = (-γ₂ * α₁ + γ₁ * α₂) * (u5 * (u5 - 1)) + (-γ₂ * β₁ + γ₁ * β₂) * (u5 * v5) := by
    linear_combination -γ₂ * h1_5 + γ₁ * h2_5
  obtain ⟨hαc, hβc⟩ := elim2 (-γ₂ * α₁ + γ₁ * α₂) (-γ₂ * β₁ + γ₁ * β₂) e4c e5c
  have hz := zero_imp_AB (-γ₂) γ₁ hαc hβc (by ring)
  refine ⟨γ₂ / γ₁, div_ne_zero hγ2 hγ1, fun p => ?_⟩
  have hp := hz p
  field_simp [hγ1]
  linear_combination hp

lemma proportional_same_midpoint
    (A₁ B₁ C₁ : ℝ) (m₁ : ℝ²)
    (A₂ B₂ C₂ : ℝ) (m₂ : ℝ²) (nz₂ : 4 * A₂ ^ 2 + B₂ ^ 2 ≠ 0)
    (lam : ℝ) (_hlam : lam ≠ 0)
    (heq : ∀ p : ℝ²,
      A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂ =
      lam * (A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁)) :
    m₂ = m₁ := by
  let mk (x y : ℝ) : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)
  have mk0 (x y : ℝ) : (mk x y) 0 = x := rfl
  have mk1 (x y : ℝ) : (mk x y) 1 = y := rfl
  have ev00 := heq (mk 0 0)
  have ev10 := heq (mk 1 0)
  have evm0 := heq (mk (-1) 0)
  have ev01 := heq (mk 0 1)
  have ev0m := heq (mk 0 (-1))
  have ev11 := heq (mk 1 1)
  simp only [mk0, mk1] at ev00 ev10 evm0 ev01 ev0m ev11
  have hA : A₂ = lam * A₁ := by linarith
  have hB : B₂ = lam * B₁ := by linarith
  have hL0 : -2 * A₂ * m₂ 0 - B₂ * m₂ 1 = lam * (-2 * A₁ * m₁ 0 - B₁ * m₁ 1) := by linarith
  have hL1 : 2 * A₂ * m₂ 1 - B₂ * m₂ 0 = lam * (2 * A₁ * m₁ 1 - B₁ * m₁ 0) := by linarith
  have d0 : 2 * A₂ * (m₂ 0 - m₁ 0) + B₂ * (m₂ 1 - m₁ 1) = 0 := by
    calc 2 * A₂ * (m₂ 0 - m₁ 0) + B₂ * (m₂ 1 - m₁ 1)
        = (2 * A₂ * m₂ 0 + B₂ * m₂ 1) - (2 * (lam * A₁) * m₁ 0 + (lam * B₁) * m₁ 1) := by rw [hA, hB]; ring
      _ = 0 := by linarith
  have d1 : B₂ * (m₂ 0 - m₁ 0) - 2 * A₂ * (m₂ 1 - m₁ 1) = 0 := by
    calc B₂ * (m₂ 0 - m₁ 0) - 2 * A₂ * (m₂ 1 - m₁ 1)
        = (B₂ * m₂ 0 - 2 * A₂ * m₂ 1) - ((lam * B₁) * m₁ 0 - 2 * (lam * A₁) * m₁ 1) := by rw [hA, hB]; ring
      _ = 0 := by linarith
  have k0 : (4 * A₂ ^ 2 + B₂ ^ 2) * (m₂ 0 - m₁ 0) = 0 := by linear_combination 2 * A₂ * d0 + B₂ * d1
  have k1 : (4 * A₂ ^ 2 + B₂ ^ 2) * (m₂ 1 - m₁ 1) = 0 := by linear_combination B₂ * d0 - 2 * A₂ * d1
  have h0' : m₂ 0 = m₁ 0 := sub_eq_zero.mp ((mul_eq_zero.mp k0).resolve_left nz₂)
  have h1' : m₂ 1 = m₁ 1 := sub_eq_zero.mp ((mul_eq_zero.mp k1).resolve_left nz₂)
  ext i; fin_cases i; exact h0'; exact h1'

lemma parallelograms_at_midpoint_le_153 (X : Finset ℝ²) (hX : X.card = 37) (m : ℝ²) :
    ((X.powersetCard 4).filter (fun Q =>
      ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄ ∧ (1 / 2 : ℝ) • (b₁ + b₃) = m)).card ≤ 153 := by
  let S := (X.powersetCard 2).filter (fun e => ∃ x y : ℝ², e = {x, y} ∧ x + y = (2 : ℝ) • m)
  have S_disj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he1 e₂ he2 hne
    rw [disjoint_left]
    intro z hz1 hz2
    have sym_eq : ∀ e : Finset ℝ², e ∈ S → z ∈ e → e = {z, (2 : ℝ) • m - z} := by
      intro e he hz
      obtain ⟨_, x, y, eq, s⟩ := mem_filter.mp he
      rw [eq] at hz ⊢
      rcases mem_insert.mp hz with hx | hz
      · have : (2 : ℝ) • m - x = y := by rw [← s]; abel
        rw [hx, this]
      · have hy := mem_singleton.mp hz
        have : (2 : ℝ) • m - y = x := by rw [← s]; abel
        rw [hy, this, pair_comm]
    exact hne ((sym_eq e₁ he1 hz1).trans (sym_eq e₂ he2 hz2).symm)
  have Sle18 : S.card ≤ 18 := by
    have subU : S.biUnion id ⊆ X := biUnion_subset.mpr fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).1
    have cardU := card_le_card subU
    have hdisj : Set.PairwiseDisjoint (↑S : Set (Finset ℝ²)) id := fun e₁ he1 e₂ he2 hne => S_disj e₁ he1 e₂ he2 hne
    rw [card_biUnion hdisj] at cardU
    have eq2 : ∀ e ∈ S, (id e).card = 2 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
    rw [sum_congr rfl eq2, sum_const, smul_eq_mul, hX] at cardU
    omega
  have inj : ((X.powersetCard 4).filter (fun Q =>
      ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄ ∧ (1 / 2 : ℝ) • (b₁ + b₃) = m)).card ≤
      (S.powersetCard 2).card := by
    apply card_le_card_of_injOn (fun Q => S.filter (· ⊆ Q))
    · intro Q hQ
      obtain ⟨hQ4, b₁, b₂, b₃, b₄, hQeq, par, hm⟩ := mem_filter.mp hQ
      obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQeq ▸ Q4)
      have sum2_13 : b₁ + b₃ = (2 : ℝ) • m := by rw [← hm]; module
      have sum2_24 : b₂ + b₄ = (2 : ℝ) • m := by rw [← par, sum2_13]
      let e1 : Finset ℝ² := {b₁, b₃}
      let e2 : Finset ℝ² := {b₂, b₄}
      have e1S : e1 ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
        apply QX; rw [hQeq]; simp only [e1, mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d13⟩,
        b₁, b₃, rfl, sum2_13⟩
      have e2S : e2 ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
        apply QX; rw [hQeq]; simp only [e2, mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d24⟩,
        b₂, b₄, rfl, sum2_24⟩
      have ene : e1 ≠ e2 := fun k => by
        have : b₁ ∈ e2 := by rw [← k]; simp [e1]
        simp only [e2, mem_insert, mem_singleton] at this; rcases this with h | h <;> tauto
      have h_eq : S.filter (· ⊆ Q) = {e1, e2} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨heS, heQ⟩
          have he2 := (mem_powersetCard.mp (mem_filter.mp heS).1).2
          by_cases h1 : Disjoint e e1
          · right
            apply eq_of_subset_of_card_le
            · intro z hz
              have zQ := heQ hz
              rw [hQeq] at zQ; simp only [mem_insert, mem_singleton] at zQ
              rcases zQ with hz1 | hz2 | hz3 | hz4
              · exact absurd (mem_inter.mpr ⟨hz1 ▸ hz, by simp [e1]⟩) (disjoint_iff_inter_eq_empty.mp h1 ▸ notMem_empty _)
              · rw [hz2]; simp [e2]
              · exact absurd (mem_inter.mpr ⟨hz3 ▸ hz, by simp [e1]⟩) (disjoint_iff_inter_eq_empty.mp h1 ▸ notMem_empty _)
              · rw [hz4]; simp [e2]
            · rw [card_pair d24, he2]
          · left
            by_contra hne
            exact absurd (S_disj e heS e1 e1S hne) h1
        · rintro (rfl | rfl)
          · refine ⟨e1S, fun z hz => ?_⟩; rw [hQeq]; simp only [e1, mem_insert, mem_singleton] at hz ⊢; tauto
          · refine ⟨e2S, fun z hz => ?_⟩; rw [hQeq]; simp only [e2, mem_insert, mem_singleton] at hz ⊢; tauto
      dsimp only
      rw [h_eq]
      exact mem_powersetCard.mpr ⟨fun e he => by
        rcases mem_insert.mp he with rfl | he
        · exact e1S
        · rw [mem_singleton.mp he]; exact e2S, card_pair ene⟩
    · intro Q1 hQ1 Q2 hQ2 heq
      obtain ⟨hQ1_4, b₁, b₂, b₃, b₄, hQ1eq, par1, hm1⟩ := mem_filter.mp hQ1
      obtain ⟨hQ2_4, c₁, c₂, c₃, c₄, hQ2eq, par2, hm2⟩ := mem_filter.mp hQ2
      have Q1_sub : Q1 ⊆ (S.filter (· ⊆ Q1)).biUnion id := by
        obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQ1eq ▸ (mem_powersetCard.mp hQ1_4).2)
        have s13 : b₁ + b₃ = (2 : ℝ) • m := by rw [← hm1]; module
        have s24 : b₂ + b₄ = (2 : ℝ) • m := by rw [← par1, s13]
        have e1S : ({b₁, b₃} : Finset ℝ²) ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
          apply (mem_powersetCard.mp hQ1_4).1; rw [hQ1eq]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d13⟩,
          b₁, b₃, rfl, s13⟩
        have e2S : ({b₂, b₄} : Finset ℝ²) ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
          apply (mem_powersetCard.mp hQ1_4).1; rw [hQ1eq]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d24⟩,
          b₂, b₄, rfl, s24⟩
        have sub13 : ({b₁, b₃} : Finset ℝ²) ⊆ Q1 := fun t ht => by
          rw [hQ1eq]; simp only [mem_insert, mem_singleton] at ht ⊢; tauto
        have sub24 : ({b₂, b₄} : Finset ℝ²) ⊆ Q1 := fun t ht => by
          rw [hQ1eq]; simp only [mem_insert, mem_singleton] at ht ⊢; tauto
        intro z hz; rw [hQ1eq] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with hz1 | hz2 | hz3 | hz4
        · rw [hz1]; exact mem_biUnion.mpr ⟨{b₁, b₃}, mem_filter.mpr ⟨e1S, sub13⟩, by simp⟩
        · rw [hz2]; exact mem_biUnion.mpr ⟨{b₂, b₄}, mem_filter.mpr ⟨e2S, sub24⟩, by simp⟩
        · rw [hz3]; exact mem_biUnion.mpr ⟨{b₁, b₃}, mem_filter.mpr ⟨e1S, sub13⟩, by simp⟩
        · rw [hz4]; exact mem_biUnion.mpr ⟨{b₂, b₄}, mem_filter.mpr ⟨e2S, sub24⟩, by simp⟩
      have Q2_sub : Q2 ⊆ (S.filter (· ⊆ Q2)).biUnion id := by
        obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQ2eq ▸ (mem_powersetCard.mp hQ2_4).2)
        have s13 : c₁ + c₃ = (2 : ℝ) • m := by rw [← hm2]; module
        have s24 : c₂ + c₄ = (2 : ℝ) • m := by rw [← par2, s13]
        have e1S : ({c₁, c₃} : Finset ℝ²) ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
          apply (mem_powersetCard.mp hQ2_4).1; rw [hQ2eq]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d13⟩,
          c₁, c₃, rfl, s13⟩
        have e2S : ({c₂, c₄} : Finset ℝ²) ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
          apply (mem_powersetCard.mp hQ2_4).1; rw [hQ2eq]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d24⟩,
          c₂, c₄, rfl, s24⟩
        have sub13 : ({c₁, c₃} : Finset ℝ²) ⊆ Q2 := fun t ht => by
          rw [hQ2eq]; simp only [mem_insert, mem_singleton] at ht ⊢; tauto
        have sub24 : ({c₂, c₄} : Finset ℝ²) ⊆ Q2 := fun t ht => by
          rw [hQ2eq]; simp only [mem_insert, mem_singleton] at ht ⊢; tauto
        intro z hz; rw [hQ2eq] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with hz1 | hz2 | hz3 | hz4
        · rw [hz1]; exact mem_biUnion.mpr ⟨{c₁, c₃}, mem_filter.mpr ⟨e1S, sub13⟩, by simp⟩
        · rw [hz2]; exact mem_biUnion.mpr ⟨{c₂, c₄}, mem_filter.mpr ⟨e2S, sub24⟩, by simp⟩
        · rw [hz3]; exact mem_biUnion.mpr ⟨{c₁, c₃}, mem_filter.mpr ⟨e1S, sub13⟩, by simp⟩
        · rw [hz4]; exact mem_biUnion.mpr ⟨{c₂, c₄}, mem_filter.mpr ⟨e2S, sub24⟩, by simp⟩
      have b1 : (S.filter (· ⊆ Q1)).biUnion id ⊆ Q1 := biUnion_subset.mpr fun e he => (mem_filter.mp he).2
      have b2 : (S.filter (· ⊆ Q2)).biUnion id ⊆ Q2 := biUnion_subset.mpr fun e he => (mem_filter.mp he).2
      have eqU1 : Q1 = (S.filter (· ⊆ Q1)).biUnion id := Subset.antisymm Q1_sub b1
      have eqU2 : Q2 = (S.filter (· ⊆ Q2)).biUnion id := Subset.antisymm Q2_sub b2
      dsimp only at heq
      rw [eqU1, eqU2, heq]
  refine inj.trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose 2 Sle18 |>.trans (by decide)

lemma fan_hyperbola_bound (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r) :
    let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card
    let I := ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    I ≤ 31 * M ∨ I ≤ 33 * min M 153 + 9 * (M - min M 153) := by
  dsimp only
  let cyc (a : ℝ²) (Q : Finset ℝ²) := ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
    c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r
  let P_set := (X.powersetCard 4).filter (fun Q => ∃ a ∈ X \ Q, cyc a Q)
  let M_set := (X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
  obtain ⟨hPM, hpar, hIeq⟩ := fan_cycle_to_M X gp c track
  have P_le_M : P_set.card ≤ M_set.card := card_le_card hPM
  let fib (Q : Finset ℝ²) := (X \ Q).filter (fun a => cyc a Q)
  have deg_le33 : ∀ Q ∈ P_set, (fib Q).card ≤ 33 := by
    intro Q hQ
    have hQ4 := (mem_filter.mp hQ).1
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_sdiff_of_subset QX, hX, Q4]
  by_cases hbig : ∃ Q₀ ∈ P_set, 32 ≤ (fib Q₀).card
  · right
    obtain ⟨Q₀, hQ0, h32⟩ := hbig
    have b0 := Classical.choose (hpar Q₀ hQ0)
    have ex_par (Q : Finset ℝ²) (hQ : Q ∈ P_set) :
        ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄ := hpar Q hQ
    let b1 (Q : Finset ℝ²) := if h : Q ∈ P_set then Classical.choose (ex_par Q h) else 0
    let b2 (Q : Finset ℝ²) := if h : Q ∈ P_set then Classical.choose (Classical.choose_spec (ex_par Q h)) else 0
    let b3 (Q : Finset ℝ²) := if h : Q ∈ P_set then Classical.choose (Classical.choose_spec (Classical.choose_spec (ex_par Q h))) else 0
    let b4 (Q : Finset ℝ²) := if h : Q ∈ P_set then Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ex_par Q h)))) else 0
    have hpars (Q : Finset ℝ²) (hQ : Q ∈ P_set) :
        Q = {b1 Q, b2 Q, b3 Q, b4 Q} ∧ b1 Q + b3 Q = b2 Q + b4 Q := by
      simp only [b1, b2, b3, b4, dif_pos hQ]
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ex_par Q hQ))))
    let mQ (Q : Finset ℝ²) := (1 / 2 : ℝ) • (b1 Q + b3 Q)
    let vQ (Q : Finset ℝ²) := b1 Q - mQ Q
    let wQ (Q : Finset ℝ²) := b2 Q - mQ Q
    let AQ (Q : Finset ℝ²) := wQ Q 0 * wQ Q 1 - vQ Q 0 * vQ Q 1
    let BQ (Q : Finset ℝ²) := (wQ Q 1 ^ 2 - wQ Q 0 ^ 2) - (vQ Q 1 ^ 2 - vQ Q 0 ^ 2)
    let CQ (Q : Finset ℝ²) := (vQ Q 0 * wQ Q 1 - vQ Q 1 * wQ Q 0) * (vQ Q 0 * wQ Q 0 + vQ Q 1 * wQ Q 1)
    let PQ (Q : Finset ℝ²) (p : ℝ²) := AQ Q * ((p 0 - mQ Q 0) ^ 2 - (p 1 - mQ Q 1) ^ 2) +
      BQ Q * ((p 0 - mQ Q 0) * (p 1 - mQ Q 1)) - CQ Q
    have prop_on (Q : Finset ℝ²) (hQ : Q ∈ P_set) :
        (∀ a ∈ fib Q, PQ Q a = 0) ∧ 4 * AQ Q ^ 2 + BQ Q ^ 2 ≠ 0 := by
      have hQ4 := (mem_filter.mp hQ).1
      obtain ⟨_, a0, ha0Q, hcyc0⟩ := mem_filter.mp hQ
      obtain ⟨ha0, anQ0⟩ := mem_sdiff.mp ha0Q
      have hyp0 := cycC_on_hyperbola X gp c track ha0 hQ4 anQ0 (hpars Q hQ).1 (hpars Q hQ).2 hcyc0
      refine ⟨fun a ha => ?_, hyp0.2⟩
      obtain ⟨haQ, hcyc⟩ := mem_filter.mp ha
      obtain ⟨haX, anQ⟩ := mem_sdiff.mp haQ
      exact (cycC_on_hyperbola X gp c track haX hQ4 anQ (hpars Q hQ).1 (hpars Q hQ).2 hcyc).1
    let P1 := P_set.filter (fun Q => mQ Q = mQ Q₀)
    have P1_le_153 : P1.card ≤ 153 := by
      have sub : P1 ⊆ (X.powersetCard 4).filter (fun Q =>
          ∃ u₁ u₂ u₃ u₄ : ℝ², Q = {u₁, u₂, u₃, u₄} ∧ u₁ + u₃ = u₂ + u₄ ∧ (1 / 2 : ℝ) • (u₁ + u₃) = mQ Q₀) := by
        intro Q hQ
        obtain ⟨hQP, hm⟩ := mem_filter.mp hQ
        exact mem_filter.mpr ⟨(mem_filter.mp hQP).1, b1 Q, b2 Q, b3 Q, b4 Q, (hpars Q hQP).1, (hpars Q hQP).2, hm⟩
      exact (card_le_card sub).trans (parallelograms_at_midpoint_le_153 X hX (mQ Q₀))
    have other_le_9 : ∀ Q ∈ P_set \ P1, (fib Q).card ≤ 9 := by
      intro Q hQ
      obtain ⟨hQP, hnot⟩ := mem_sdiff.mp hQ
      have hm_ne : mQ Q ≠ mQ Q₀ := fun k => hnot (mem_filter.mpr ⟨hQP, k⟩)
      have inter_le4 : (fib Q ∩ fib Q₀).card ≤ 4 := by
        by_contra! h5
        have subX : fib Q ∩ fib Q₀ ⊆ X := inter_subset_left.trans ((filter_subset _ _).trans sdiff_subset)
        have hQ_p := prop_on Q hQP
        have hQ0_p := prop_on Q₀ hQ0
        obtain ⟨lam, hlam, hpro⟩ := quad_vanish_five X gp (AQ Q₀) (BQ Q₀) (CQ Q₀) (mQ Q₀) hQ0_p.2
          (AQ Q) (BQ Q) (CQ Q) (mQ Q) hQ_p.2 (fib Q ∩ fib Q₀) subX h5
          (fun p hp => hQ0_p.1 p (mem_inter.mp hp).2) (fun p hp => hQ_p.1 p (mem_inter.mp hp).1)
        exact hm_ne (proportional_same_midpoint (AQ Q₀) (BQ Q₀) (CQ Q₀) (mQ Q₀)
          (AQ Q) (BQ Q) (CQ Q) (mQ Q) hQ_p.2 lam hlam hpro)
      have un_le : (fib Q \ fib Q₀).card ≤ 5 := by
        have sub : fib Q \ fib Q₀ ⊆ X \ fib Q₀ :=
          sdiff_subset_sdiff ((filter_subset _ _).trans sdiff_subset) Subset.rfl
        have sub0 : fib Q₀ ⊆ X := (filter_subset _ _).trans sdiff_subset
        have le37 := (card_le_card sub).trans (le_of_eq (card_sdiff_of_subset sub0))
        omega
      have part := card_inter_add_card_sdiff (fib Q) (fib Q₀)
      omega
    have sum_split : (∑ Q ∈ P_set, (fib Q).card) = (∑ Q ∈ P1, (fib Q).card) + ∑ Q ∈ P_set \ P1, (fib Q).card := by
      have d : Disjoint P1 (P_set \ P1) := disjoint_sdiff_self_right
      have eq : P1 ∪ (P_set \ P1) = P_set := union_sdiff_of_subset (filter_subset _ _)
      conv_lhs => rw [← eq]
      rw [sum_union d]
    have bA : ∑ Q ∈ P1, (fib Q).card ≤ 33 * P1.card := by
      calc _ ≤ ∑ _Q ∈ P1, 33 := sum_le_sum fun Q hQ => deg_le33 Q (mem_filter.mp hQ).1
        _ = 33 * P1.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have bB : ∑ Q ∈ P_set \ P1, (fib Q).card ≤ 9 * (P_set.card - P1.card) := by
      calc _ ≤ ∑ _Q ∈ P_set \ P1, 9 := sum_le_sum other_le_9
        _ = 9 * (P_set \ P1).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 9 * (P_set.card - P1.card) := by rw [card_sdiff_of_subset (filter_subset _ _)]
    have P1_le_P : P1.card ≤ P_set.card := card_le_card (filter_subset _ _)
    have hP1M : P1.card ≤ M_set.card := P1_le_P.trans P_le_M
    rw [hIeq, sum_split]
    dsimp only [M_set] at P_le_M hP1M ⊢
    omega
  · left
    push Not at hbig
    rw [hIeq]
    calc ∑ Q ∈ P_set, (fib Q).card ≤ ∑ _Q ∈ P_set, 31 := sum_le_sum fun Q hQ => by have := hbig Q hQ; omega
      _ = 31 * P_set.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 31 * M_set.card := Nat.mul_le_mul_left 31 P_le_M

end OMA.R2H2R1.Hyperbola

namespace OMA.R2H2R1.Hull
open Finset EuclideanGeometry Erdos827 OMA.R2H2R1.Geo OMA.CircumradiusOverlap
open scoped Classical

lemma circle_obtuse_of_pairs (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    {u v z₁ z₂ : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (hz1 : z₁ ∈ X) (hz2 : z₂ ∈ X)
    (uv : u ≠ v) (z1u : z₁ ≠ u) (z1v : z₁ ≠ v) (z2u : z₂ ≠ u) (z2v : z₂ ≠ v) (z12 : z₁ ≠ z₂)
    (cr1 : 0 < (v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0))
    (cr2 : 0 < (v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0))
    {r : ℝ} (hc1 : OnCircleOfRadius {u, v, z₁} r) (hc2 : OnCircleOfRadius {u, v, z₂} r) :
    (z₁ 0 - u 0) * (z₁ 0 - v 0) + (z₁ 1 - u 1) * (z₁ 1 - v 1) < 0 ∨
    (z₂ 0 - u 0) * (z₂ 0 - v 0) + (z₂ 1 - u 1) * (z₂ 1 - v 1) < 0 := by
  obtain ⟨o₁, ho1⟩ := hc1
  obtain ⟨o₂, ho2⟩ := hc2
  have card4 : ({u, v, z₁, z₂} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [uv, z1u.symm, z2u.symm]),
      card_insert_of_notMem (by simp [z1v.symm, z2v.symm]), card_pair z12]
  have card4' : ({u, z₁, v, z₂} : Finset ℝ²).card = 4 := by
    rw [show ({u, z₁, v, z₂} : Finset ℝ²) = {u, v, z₁, z₂} by
      ext w; simp only [mem_insert, mem_singleton]; tauto]
    exact card4
  have o12 : o₁ ≠ o₂ := centres_ne gp.2 hu hz1 hv hz2 card4'
    (fun p hp => ho1 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => ho2 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have hsum := chord_sum uv o12 (ho1 u (by simp)) (ho2 u (by simp)) (ho1 v (by simp)) (ho2 v (by simp))
  let cr (o : ℝ²) := (v 0 - u 0) * (o 1 - u 1) - (v 1 - u 1) * (o 0 - u 0)
  have cr_sum : cr o₁ + cr o₂ = 0 := by
    have s0 := congrArg (fun p : ℝ² => p 0) hsum
    have s1 := congrArg (fun p : ℝ² => p 1) hsum
    simp only [PiLp.add_apply] at s0 s1
    dsimp [cr]
    linear_combination -(v 0 - u 0) * s1 + (v 1 - u 1) * s0
  have cr_ne0 : cr o₁ ≠ 0 := by
    intro h0
    have hcr2 : cr o₂ = 0 := by linarith
    have dvx : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
      by_contra h; push Not at h
      have h00 : u 0 = v 0 := by linarith
      have h11 : u 1 = v 1 := by linarith
      exact uv (by ext i; fin_cases i; exact h00; exact h11)
    have mid_eq (o : ℝ²) (hdo : dist u o = dist v o) (hco : cr o = 0) :
        2 * o 0 = u 0 + v 0 ∧ 2 * o 1 = u 1 + v 1 := by
      have hsq : dist u o ^ 2 = dist v o ^ 2 := by rw [hdo]
      rw [dist_sq_two, dist_sq_two] at hsq
      have heq1 : (v 0 - u 0) * (2 * o 0 - (u 0 + v 0)) + (v 1 - u 1) * (2 * o 1 - (u 1 + v 1)) = 0 := by linarith
      have heq2 : (v 0 - u 0) * (2 * o 1 - (u 1 + v 1)) - (v 1 - u 1) * (2 * o 0 - (u 0 + v 0)) = 0 := by
        dsimp [cr] at hco; linarith
      have norm_nz : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := by
        rcases dvx with h | h
        · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
        · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
      have k0 : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (2 * o 0 - (u 0 + v 0)) = 0 := by
        linear_combination (v 0 - u 0) * heq1 - (v 1 - u 1) * heq2
      have k1 : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (2 * o 1 - (u 1 + v 1)) = 0 := by
        linear_combination (v 1 - u 1) * heq1 + (v 0 - u 0) * heq2
      exact ⟨by linarith [(mul_eq_zero.mp k0).resolve_left norm_nz],
        by linarith [(mul_eq_zero.mp k1).resolve_left norm_nz]⟩
    have m1 := mid_eq o₁ ((ho1 u (by simp)).trans (ho1 v (by simp)).symm) h0
    have m2 := mid_eq o₂ ((ho2 u (by simp)).trans (ho2 v (by simp)).symm) hcr2
    have ho0 : o₁ 0 = o₂ 0 := by linarith
    have ho1' : o₁ 1 = o₂ 1 := by linarith
    exact o12 (by ext i; fin_cases i; exact ho0; exact ho1')
  have angle_id (z o : ℝ²) (huo : dist u o = r) (hvo : dist v o = r) (hzo : dist z o = r) :
      ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1)) =
      2 * cr o * ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) := by
    have duv : dist u o ^ 2 = dist v o ^ 2 := by rw [huo, hvo]
    have dzu : dist z o ^ 2 = dist u o ^ 2 := by rw [hzo, huo]
    rw [dist_sq_two, dist_sq_two] at duv dzu
    have h1 : 2 * ((v 0 - u 0) * (o 0 - u 0) + (v 1 - u 1) * (o 1 - u 1)) =
        (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by linarith
    have h2 : (z 0 - u 0) ^ 2 + (z 1 - u 1) ^ 2 =
        2 * ((z 0 - u 0) * (o 0 - u 0) + (z 1 - u 1) * (o 1 - u 1)) := by linarith
    have lagr : ((v 0 - u 0) * (o 0 - u 0) + (v 1 - u 1) * (o 1 - u 1)) *
          ((v 0 - u 0) * (z 0 - u 0) + (v 1 - u 1) * (z 1 - u 1)) +
        ((v 0 - u 0) * (o 1 - u 1) - (v 1 - u 1) * (o 0 - u 0)) *
          ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) =
        ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * ((z 0 - u 0) * (o 0 - u 0) + (z 1 - u 1) * (o 1 - u 1)) := by
      ring
    dsimp [cr]
    linear_combination -2 * lagr + ((v 0 - u 0) * (z 0 - u 0) + (v 1 - u 1) * (z 1 - u 1)) * h1 +
      ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * h2
  have norm_pos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    have hne : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
      by_contra h; push Not at h
      have h00 : u 0 = v 0 := by linarith
      have h11 : u 1 = v 1 := by linarith
      exact uv (by ext i; fin_cases i; exact h00; exact h11)
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  rcases lt_or_gt_of_ne cr_ne0 with h1 | h1
  · left
    have hid := angle_id z₁ o₁ (ho1 u (by simp)) (ho1 v (by simp)) (ho1 z₁ (by simp))
    have hneg : 2 * cr o₁ * ((v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) cr1
    nlinarith
  · right
    have h2 : cr o₂ < 0 := by linarith
    have hid := angle_id z₂ o₂ (ho2 u (by simp)) (ho2 v (by simp)) (ho2 z₂ (by simp))
    have hneg : 2 * cr o₂ * ((v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) cr2
    nlinarith

lemma edge_ray_disjoint (X : Finset ℝ²) (_gp : InGeneralPosition (X : Set ℝ²))
    (z u₁ v₁ u₂ v₂ q : ℝ²)
    (hu1 : u₁ ∈ X) (hv1 : v₁ ∈ X) (hu2 : u₂ ∈ X) (hv2 : v₂ ∈ X) (hz : z ∈ X)
    (ne1 : u₁ ≠ v₁) (ne2 : u₂ ≠ v₂) (ne_edge : (u₁, v₁) ≠ (u₂, v₂))
    (not_rev : ¬ (u₂ = v₁ ∧ v₂ = u₁))
    (zu1 : z ≠ u₁) (zv1 : z ≠ v₁) (zu2 : z ≠ u₂) (zv2 : z ≠ v₂)
    (h1 : ∀ p ∈ X, p ≠ u₁ → p ≠ v₁ → 0 < (v₁ 0 - u₁ 0) * (p 1 - u₁ 1) - (v₁ 1 - u₁ 1) * (p 0 - u₁ 0))
    (h2 : ∀ p ∈ X, p ≠ u₂ → p ≠ v₂ → 0 < (v₂ 0 - u₂ 0) * (p 1 - u₂ 1) - (v₂ 1 - u₂ 1) * (p 0 - u₂ 0))
    (hq1a : 0 < (u₁ 0 - z 0) * q 1 - (u₁ 1 - z 1) * q 0)
    (hq1b : 0 < q 0 * (v₁ 1 - z 1) - q 1 * (v₁ 0 - z 0))
    (hq2a : 0 < (u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0)
    (hq2b : 0 < q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0)) : False := by
  let cr (u v p : ℝ²) := (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0)
  let c1 := cr u₁ v₁ z
  let c2 := cr u₂ v₂ z
  have hc1 : 0 < c1 := h1 z hz zu1 zv1
  have hc2 : 0 < c2 := h2 z hz zu2 zv2
  let l1 := ((u₁ 0 - z 0) * q 1 - (u₁ 1 - z 1) * q 0) + (q 0 * (v₁ 1 - z 1) - q 1 * (v₁ 0 - z 0))
  let l2 := ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) + (q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0))
  have hl1 : 0 < l1 := add_pos hq1a hq1b
  have hl2 : 0 < l2 := add_pos hq2a hq2b
  let t1 := c1 / l1
  let t2 := c2 / l2
  have cr_nonneg1 (p : ℝ²) (hp : p ∈ X) : 0 ≤ cr u₁ v₁ p := by
    by_cases hpu : p = u₁
    · subst hpu; simp [cr]
    · by_cases hpv : p = v₁
      · subst hpv; dsimp [cr]; linarith
      · exact (h1 p hp hpu hpv).le
  have cr_nonneg2 (p : ℝ²) (hp : p ∈ X) : 0 ≤ cr u₂ v₂ p := by
    by_cases hpu : p = u₂
    · subst hpu; simp [cr]
    · by_cases hpv : p = v₂
      · subst hpv; dsimp [cr]; linarith
      · exact (h2 p hp hpu hpv).le
  have cr_pos1_of_ne : 0 < cr u₁ v₁ u₂ ∨ 0 < cr u₁ v₁ v₂ := by
    by_cases k1 : u₂ = u₁ ∨ u₂ = v₁
    · right
      have hv2_ne1 : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
        rcases k1 with rfl | rfl
        · exact ⟨ne2.symm, fun e => ne_edge (Prod.ext rfl e.symm)⟩
        · exact ⟨fun e => not_rev ⟨rfl, e⟩, ne2.symm⟩
      exact h1 v₂ hv2 hv2_ne1.1 hv2_ne1.2
    · push Not at k1
      left; exact h1 u₂ hu2 k1.1 k1.2
  have cr_pos2_of_ne : 0 < cr u₂ v₂ u₁ ∨ 0 < cr u₂ v₂ v₁ := by
    by_cases k1 : u₁ = u₂ ∨ u₁ = v₂
    · right
      have hv1_ne2 : v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
        rcases k1 with rfl | rfl
        · exact ⟨ne1.symm, fun e => ne_edge (Prod.ext rfl e)⟩
        · exact ⟨fun e => not_rev ⟨e.symm, rfl⟩, ne1.symm⟩
      exact h2 v₁ hv1 hv1_ne2.1 hv1_ne2.2
    · push Not at k1
      left; exact h2 u₁ hu1 k1.1 k1.2
  have hcomb1 : c1 - t2 * l1 =
      ((q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0)) * cr u₁ v₁ u₂ +
       ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) * cr u₁ v₁ v₂) / l2 := by
    dsimp [t2, c1, c2, l1, l2, cr]
    field_simp [hl2.ne']
    ring
  have hcomb2 : c2 - t1 * l2 =
      ((q 0 * (v₁ 1 - z 1) - q 1 * (v₁ 0 - z 0)) * cr u₂ v₂ u₁ +
       ((u₁ 0 - z 0) * q 1 - (u₁ 1 - z 1) * q 0) * cr u₂ v₂ v₁) / l1 := by
    dsimp [t1, c1, c2, l1, l2, cr]
    field_simp [hl1.ne']
    ring
  have pos1 : 0 < c1 - t2 * l1 := by
    rw [hcomb1]
    apply div_pos _ hl2
    rcases cr_pos1_of_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hq2b ha) (mul_nonneg hq2a.le (cr_nonneg1 v₂ hv2))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq2b.le (cr_nonneg1 u₂ hu2)) (mul_pos hq2a hb)
  have pos2 : 0 < c2 - t1 * l2 := by
    rw [hcomb2]
    apply div_pos _ hl1
    rcases cr_pos2_of_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hq1b ha) (mul_nonneg hq1a.le (cr_nonneg2 v₁ hv1))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq1b.le (cr_nonneg2 u₁ hu1)) (mul_pos hq1a hb)
  have lt1 : t2 < t1 := by dsimp [t1]; rw [lt_div_iff₀ hl1]; linarith
  have lt2 : t1 < t2 := by dsimp [t2]; rw [lt_div_iff₀ hl2]; linarith
  linarith

lemma edge_ray_not_u1 (X : Finset ℝ²) (_gp : InGeneralPosition (X : Set ℝ²))
    (z u₁ v₁ u₂ v₂ : ℝ²)
    (hu1 : u₁ ∈ X) (hv1 : v₁ ∈ X) (hu2 : u₂ ∈ X) (hv2 : v₂ ∈ X) (hz : z ∈ X)
    (ne1 : u₁ ≠ v₁) (ne2 : u₂ ≠ v₂) (ne_edge : (u₁, v₁) ≠ (u₂, v₂))
    (not_rev : ¬ (u₂ = v₁ ∧ v₂ = u₁))
    (zu1 : z ≠ u₁) (zv1 : z ≠ v₁) (zu2 : z ≠ u₂) (zv2 : z ≠ v₂)
    (h1 : ∀ p ∈ X, p ≠ u₁ → p ≠ v₁ → 0 < (v₁ 0 - u₁ 0) * (p 1 - u₁ 1) - (v₁ 1 - u₁ 1) * (p 0 - u₁ 0))
    (h2 : ∀ p ∈ X, p ≠ u₂ → p ≠ v₂ → 0 < (v₂ 0 - u₂ 0) * (p 1 - u₂ 1) - (v₂ 1 - u₂ 1) * (p 0 - u₂ 0))
    (hq2a : 0 < (u₂ 0 - z 0) * (u₁ 1 - z 1) - (u₂ 1 - z 1) * (u₁ 0 - z 0))
    (hq2b : 0 < (u₁ 0 - z 0) * (v₂ 1 - z 1) - (u₁ 1 - z 1) * (v₂ 0 - z 0)) : False := by
  let cr (u v p : ℝ²) := (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0)
  let c1 := cr u₁ v₁ z
  let c2 := cr u₂ v₂ z
  let q := u₁ - z
  let l2 := ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) + (q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0))
  have hl2 : 0 < l2 := add_pos hq2a hq2b
  let t2 := c2 / l2
  have u1_ne2 : u₁ ≠ u₂ ∧ u₁ ≠ v₂ := by
    constructor
    · intro e; subst e; linarith
    · intro e; subst e; linarith
  have hcr2_u1 : 0 < cr u₂ v₂ u₁ := h2 u₁ hu1 u1_ne2.1 u1_ne2.2
  have hcomb2 : c2 - l2 = cr u₂ v₂ u₁ := by dsimp [c2, l2, q, cr]; ring
  have lt1 : 1 < t2 := by dsimp [t2]; rw [one_lt_div hl2]; linarith
  have cr_nonneg1 (p : ℝ²) (hp : p ∈ X) : 0 ≤ cr u₁ v₁ p := by
    by_cases hpu : p = u₁
    · subst hpu; simp [cr]
    · by_cases hpv : p = v₁
      · subst hpv; dsimp [cr]; linarith
      · exact (h1 p hp hpu hpv).le
  have cr_pos1_of_ne : 0 < cr u₁ v₁ u₂ ∨ 0 < cr u₁ v₁ v₂ := by
    by_cases k1 : u₂ = u₁ ∨ u₂ = v₁
    · right
      have hv2_ne1 : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
        rcases k1 with rfl | rfl
        · exact ⟨ne2.symm, fun e => ne_edge (Prod.ext rfl e.symm)⟩
        · exact ⟨fun e => not_rev ⟨rfl, e⟩, ne2.symm⟩
      exact h1 v₂ hv2 hv2_ne1.1 hv2_ne1.2
    · push Not at k1
      left; exact h1 u₂ hu2 k1.1 k1.2
  have hcomb1 : c1 - t2 * ((u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0)) =
      ((q 0 * (v₂ 1 - z 1) - q 1 * (v₂ 0 - z 0)) * cr u₁ v₁ u₂ +
       ((u₂ 0 - z 0) * q 1 - (u₂ 1 - z 1) * q 0) * cr u₁ v₁ v₂) / l2 := by
    have : (u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0) = c1 := by dsimp [c1, cr]; ring
    rw [this]; dsimp [t2, c1, c2, l2, q, cr]; field_simp [hl2.ne']; ring
  have hc1_pos : 0 < c1 := h1 z hz zu1 zv1
  have pos1 : 0 < c1 * (1 - t2) := by
    have e1 : c1 * (1 - t2) = c1 - t2 * ((u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0)) := by
      have : (u₁ 0 - z 0) * (v₁ 1 - z 1) - (u₁ 1 - z 1) * (v₁ 0 - z 0) = c1 := by dsimp [c1, cr]; ring
      rw [this]; ring
    rw [e1, hcomb1]
    apply div_pos _ hl2
    rcases cr_pos1_of_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hq2b ha) (mul_nonneg hq2a.le (cr_nonneg1 v₂ hv2))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq2b.le (cr_nonneg1 u₂ hu2)) (mul_pos hq2a hb)
  nlinarith

lemma sector_hits_four_rays (a b q₁ : ℝ²)
    (hq1 : q₁ 0 ^ 2 + q₁ 1 ^ 2 ≠ 0)
    (hab : (a 0 - 0) * (b 0 - 0) + (a 1 - 0) * (b 1 - 0) < 0) :
    let q₂ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)
    let hit (q : ℝ²) := 0 < a 0 * q 1 - a 1 * q 0 ∧ 0 < q 0 * b 1 - q 1 * b 0
    hit q₁ ∨ hit q₂ ∨ hit (-q₁) ∨ hit (-q₂) := by
  dsimp only
  have hq2_0 : (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)) 0 = -q₁ 1 := rfl
  have hq2_1 : (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)) 1 = q₁ 0 := rfl
  let ax := a 0 * q₁ 0 + a 1 * q₁ 1
  let ay := a 0 * (-q₁ 1) + a 1 * q₁ 0
  let bx := b 0 * q₁ 0 + b 1 * q₁ 1
  let by_ := b 0 * (-q₁ 1) + b 1 * q₁ 0
  have id_dot : (q₁ 0 ^ 2 + q₁ 1 ^ 2) * (a 0 * b 0 + a 1 * b 1) = ax * bx + ay * by_ := by
    dsimp [ax, ay, bx, by_]; ring
  have hpos : 0 < q₁ 0 ^ 2 + q₁ 1 ^ 2 := by
    rcases ne_or_eq (q₁ 0) 0 with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · have h1 : q₁ 1 ≠ 0 := fun k => hq1 (by rw [h, k]; norm_num)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have neg_prod : ax * bx + ay * by_ < 0 := by nlinarith
  have or_neg : ax * bx < 0 ∨ ay * by_ < 0 := by
    by_contra h; push Not at h; linarith
  rcases or_neg with h | h
  · rcases lt_or_gt_of_ne (mul_ne_zero_iff.mp h.ne).1 with ha_neg | ha_pos
    · have hb_pos : 0 < bx := by nlinarith
      right; right; right
      change 0 < a 0 * (-q₁ 0) - a 1 * (-(-q₁ 1)) ∧ 0 < (-(-q₁ 1)) * b 1 - (-q₁ 0) * b 0
      exact ⟨by dsimp [ax] at ha_neg; linarith, by dsimp [bx] at hb_pos; linarith⟩
    · have hb_neg : by_ + (bx - by_) < 0 := by nlinarith
      have hb_neg' : bx < 0 := by nlinarith
      right; left
      change 0 < a 0 * q₁ 0 - a 1 * (-q₁ 1) ∧ 0 < (-q₁ 1) * b 1 - q₁ 0 * b 0
      exact ⟨by dsimp [ax] at ha_pos; linarith, by dsimp [bx] at hb_neg'; linarith⟩
  · rcases lt_or_gt_of_ne (mul_ne_zero_iff.mp h.ne).1 with ha_neg | ha_pos
    · have hb_pos : 0 < by_ := by nlinarith
      left
      exact ⟨by dsimp [ay] at ha_neg; linarith, by dsimp [by_] at hb_pos; linarith⟩
    · have hb_neg : by_ < 0 := by nlinarith
      right; right; left
      simp only [PiLp.neg_apply]
      exact ⟨by dsimp [ay] at ha_pos; linarith, by dsimp [by_] at hb_neg; linarith⟩

private lemma hull_arith (h s1 s2 a : ℕ)
    (h1 : s1 ≤ 2 * (111 - 2 * h)) (h2 : s1 + s2 = 34 * h)
    (h3 : s2 ≤ 22644 - a) (h4 : h ≤ 37) :
    38 * h ≤ 222 + (22644 - a) := by omega

lemma hull_lemma (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let cr (u v z : ℝ²) := (v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)
    let hull := ((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < cr e.1 e.2 z).card
    let A_ord := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    38 * hull ≤ 222 + (22644 - A_ord) := by
  dsimp only
  let cr (u v z : ℝ²) := (v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)
  let H_dir := (X ×ˢ X).filter (fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < cr e.1 e.2 z)
  let A_set := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  have not_rev_H : ∀ e ∈ H_dir, (e.2, e.1) ∉ H_dir := by
    intro e he hrev
    have hx := (mem_filter.mp he).2.2
    have hrx := (mem_filter.mp hrev).2.2
    have cge3 : 2 < (X \ {e.1, e.2}).card := by
      have s : ({e.1, e.2} : Finset ℝ²) ⊆ X := by
        obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp he).1
        intro z hz; rcases mem_insert.mp hz with rfl | hz; exact h1; rw [mem_singleton.mp hz]; exact h2
      rw [card_sdiff_of_subset s, hX, card_pair (mem_filter.mp he).2.1]; omega
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (X \ {e.1, e.2}).card)
    obtain ⟨hzX, hzn⟩ := mem_sdiff.mp hz
    have k1 := hx z hzX (fun h => hzn (h ▸ by simp)) (fun h => hzn (h ▸ by simp))
    have k2 := hrx z hzX (fun h => hzn (h ▸ by simp)) (fun h => hzn (h ▸ by simp))
    have eqneg : cr e.2 e.1 z = -cr e.1 e.2 z := by dsimp [cr]; ring
    linarith
  let obtuse (u v : ℝ²) := (X \ {u, v}).filter (fun z => (z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1) < 0)
  have pair_to_obtuse : ∀ e ∈ H_dir,
      (A_set.filter (fun x => x.1 ∩ x.2 = {e.1, e.2})).card ≤ 2 * (obtuse e.1 e.2).card := by
    intro e he
    obtain ⟨heP, ene, hcr⟩ := mem_filter.mp he
    obtain ⟨huX, hvX⟩ := mem_product.mp heP
    let B : Finset ℝ² := {e.1, e.2}
    have BX : B ⊆ X := insert_subset huX (singleton_subset_iff.mpr hvX)
    have B2 : B.card = 2 := card_pair ene
    let Bfib := A_set.filter (fun x => x.1 ∩ x.2 = B)
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    have sub_img : Bfib ⊆ P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_left), (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_right), (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact (hxint ▸ inter_subset_left) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact (hxint ▸ inter_subset_right) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩,
        fun k => xne (by have k' : z2 = z1 := k; rw [← eq1, ← eq2, k']), by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have splitP : P_B ⊆ P_B.filter (fun p => p.1 ∈ obtuse e.1 e.2) ∪
        P_B.filter (fun p => p.2 ∈ obtuse e.1 e.2) := by
      intro p hp
      obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
      obtain ⟨hp1X, hp1n⟩ := mem_sdiff.mp hp1
      obtain ⟨hp2X, hp2n⟩ := mem_sdiff.mp hp2
      have z1u : p.1 ≠ e.1 := fun k => hp1n (k ▸ by simp [B])
      have z1v : p.1 ≠ e.2 := fun k => hp1n (k ▸ by simp [B])
      have z2u : p.2 ≠ e.1 := fun k => hp2n (k ▸ by simp [B])
      have z2v : p.2 ≠ e.2 := fun k => hp2n (k ▸ by simp [B])
      have oc1 : OnCircleOfRadius {e.1, e.2, p.1} (c (insert p.1 B)) := by
        have s : ({e.1, e.2, p.1} : Finset ℝ²) ⊆ X := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have c3 : ({e.1, e.2, p.1} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨e.1, e.2, p.1, ene, z1u.symm, z1v.symm, rfl⟩
        have eq : insert p.1 B = {e.1, e.2, p.1} := by ext z; simp only [B, mem_insert, mem_singleton]; tauto
        rw [eq]
        exact (track _ s c3 (c {e.1, e.2, p.1})).mp rfl
      have oc2 : OnCircleOfRadius {e.1, e.2, p.2} (c (insert p.1 B)) := by
        have s : ({e.1, e.2, p.2} : Finset ℝ²) ⊆ X := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have c3 : ({e.1, e.2, p.2} : Finset ℝ²).card = 3 := card_eq_three.mpr ⟨e.1, e.2, p.2, ene, z2u.symm, z2v.symm, rfl⟩
        have eq : insert p.2 B = {e.1, e.2, p.2} := by ext z; simp only [B, mem_insert, mem_singleton]; tauto
        rw [← pcol, eq]
        exact (track _ s c3 (c {e.1, e.2, p.2})).mp rfl
      have ho := circle_obtuse_of_pairs X gp huX hvX hp1X hp2X ene z1u z1v z2u z2v pne.symm
        (hcr p.1 hp1X z1u z1v) (hcr p.2 hp2X z2u z2v) oc1 oc2
      rcases ho with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, mem_filter.mpr ⟨hp1, h1⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, mem_filter.mpr ⟨hp2, h2⟩⟩)
    have fst_inj : ∀ p1 ∈ P_B, ∀ p2 ∈ P_B, p1.1 = p2.1 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      by_contra hne
      obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
      obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
      obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
      obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
      have p12ne : p1.2 ≠ p2.2 := fun k => hne (Prod.ext heq k)
      have sub3 : ({p1.1, p1.2, p2.2} : Finset ℝ²) ⊆
          (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hp11, rfl⟩
        · exact mem_filter.mpr ⟨hp12, p1c⟩
        · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2c; exact p2c⟩
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), p12ne, rfl⟩] at c3
      have := edges B BX B2 (c (insert p1.1 B))
      omega
    have snd_inj : ∀ p1 ∈ P_B, ∀ p2 ∈ P_B, p1.2 = p2.2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      by_contra hne
      obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
      obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
      obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
      obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
      have p12ne : p1.1 ≠ p2.1 := fun k => hne (Prod.ext k heq)
      have sub3 : ({p1.2, p1.1, p2.1} : Finset ℝ²) ⊆
          (X \ B).filter (fun z => c (insert z B) = c (insert p1.2 B)) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hp12, rfl⟩
        · exact mem_filter.mpr ⟨hp11, p1c.symm⟩
        · exact mem_filter.mpr ⟨hp21, by rw [heq]; exact p2c.symm⟩
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨p1.2, p1.1, p2.1, p1ne, (heq ▸ p2ne), p12ne, rfl⟩] at c3
      have := edges B BX B2 (c (insert p1.2 B))
      omega
    have b1 : (P_B.filter (fun p => p.1 ∈ obtuse e.1 e.2)).card ≤ (obtuse e.1 e.2).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp; exact (mem_filter.mp hp).2
      · intro p1 hp1 p2 hp2; exact fst_inj p1 (mem_filter.mp hp1).1 p2 (mem_filter.mp hp2).1
    have b2 : (P_B.filter (fun p => p.2 ∈ obtuse e.1 e.2)).card ≤ (obtuse e.1 e.2).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro p hp; exact (mem_filter.mp hp).2
      · intro p1 hp1 p2 hp2; exact snd_inj p1 (mem_filter.mp hp1).1 p2 (mem_filter.mp hp2).1
    exact (card_le_card sub_img).trans (card_image_le.trans ((card_le_card splitP).trans ((card_union_le _ _).trans (by omega))))
  have nonhull_le3 : ∀ z ∈ X, (∀ w ∈ X, (z, w) ∉ H_dir) →
      (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
        (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ 3 := by
    intro z hz _
    let Oz := H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
      (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)
    change Oz.card ≤ 3
    by_cases hne : Oz.Nonempty
    · obtain ⟨e₁, he1⟩ := hne
      have he1H := (mem_filter.mp he1).1
      obtain ⟨he1P, ne1, cr1⟩ := mem_filter.mp he1H
      obtain ⟨hu1X, hv1X⟩ := mem_product.mp he1P
      obtain ⟨zu1, zv1, obt1⟩ := (mem_filter.mp he1).2
      let q₁ : ℝ² := e₁.1 - z
      let q₂ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -q₁ 1 else q₁ 0)
      have hq1_nz : q₁ 0 ^ 2 + q₁ 1 ^ 2 ≠ 0 := by
        intro h0
        have hz0 : e₁.1 0 = z 0 := by
          have : q₁ 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q₁ 1)])
          change e₁.1 0 - z 0 = 0 at this; linarith
        have hz1 : e₁.1 1 = z 1 := by
          have : q₁ 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q₁ 0)])
          change e₁.1 1 - z 1 = 0 at this; linarith
        exact zu1 (by ext i; fin_cases i; exact hz0.symm; exact hz1.symm)
      let rays : Finset ℝ² := {q₂, -q₁, -q₂}
      have inj_on : ∃ f : (ℝ² × ℝ²) → ℝ², (∀ e ∈ Oz, f e ∈ rays) ∧ Set.InjOn f ↑Oz := by
        let hit (e : ℝ² × ℝ²) (q : ℝ²) :=
          0 < (e.1 0 - z 0) * q 1 - (e.1 1 - z 1) * q 0 ∧ 0 < q 0 * (e.2 1 - z 1) - q 1 * (e.2 0 - z 0)
        have each_hits : ∀ e ∈ Oz, ∃ q ∈ rays, hit e q := by
          intro e he
          have hsec := sector_hits_four_rays (e.1 - z) (e.2 - z) q₁ hq1_nz (by
            have hob := (mem_filter.mp he).2.2.2
            simp only [PiLp.sub_apply]; linarith)
          change hit e q₁ ∨ hit e q₂ ∨ hit e (-q₁) ∨ hit e (-q₂) at hsec
          rcases hsec with k1 | k2 | k3 | k4
          · exfalso
            have heH := (mem_filter.mp he).1
            obtain ⟨heP, ne, cr⟩ := mem_filter.mp heH
            obtain ⟨huX, hvX⟩ := mem_product.mp heP
            obtain ⟨zu, zv, _⟩ := (mem_filter.mp he).2
            have nee : e₁ ≠ e := by
              intro h_eq; subst h_eq
              dsimp only [hit] at k1
              simp only [q₁, PiLp.sub_apply] at k1
              linarith [k1.1]
            have nrev : ¬ (e.1 = e₁.2 ∧ e.2 = e₁.1) := by
              rintro ⟨a, b⟩
              exact not_rev_H e₁ he1H (by convert heH using 1; exact Prod.ext a.symm b.symm)
            exact edge_ray_not_u1 X gp z e₁.1 e₁.2 e.1 e.2 hu1X hv1X huX hvX hz ne1 ne nee nrev
              zu1 zv1 zu zv cr1 cr k1.1 k1.2
          · exact ⟨q₂, by simp [rays], k2⟩
          · exact ⟨-q₁, by simp [rays], k3⟩
          · exact ⟨-q₂, by simp [rays], k4⟩
        refine ⟨fun e => if h : e ∈ Oz then Classical.choose (each_hits e h) else 0, ?_, ?_⟩
        · intro e he
          simp only [dif_pos he]
          exact (Classical.choose_spec (each_hits e he)).1
        · intro eA heA' eB heB' hfeq
          have heA : eA ∈ Oz := Finset.mem_coe.mp heA'
          have heB : eB ∈ Oz := Finset.mem_coe.mp heB'
          by_contra hneAB
          have hfAB : Classical.choose (each_hits eA heA) = Classical.choose (each_hits eB heB) := by
            simpa only [dif_pos heA, dif_pos heB] using hfeq
          have kA := (Classical.choose_spec (each_hits eA heA)).2
          have kB := (Classical.choose_spec (each_hits eB heB)).2
          rw [← hfAB] at kB
          have hHA := (mem_filter.mp heA).1
          have hHB := (mem_filter.mp heB).1
          obtain ⟨hPA, neA, crA⟩ := mem_filter.mp hHA
          obtain ⟨hPB, neB, crB⟩ := mem_filter.mp hHB
          obtain ⟨huA, hvA⟩ := mem_product.mp hPA
          obtain ⟨huB, hvB⟩ := mem_product.mp hPB
          obtain ⟨zuA, zvA, _⟩ := (mem_filter.mp heA).2
          obtain ⟨zuB, zvB, _⟩ := (mem_filter.mp heB).2
          have nrev : ¬ (eB.1 = eA.2 ∧ eB.2 = eA.1) := by
            rintro ⟨a, b⟩
            exact not_rev_H eA hHA (by convert hHB using 1; exact Prod.ext a.symm b.symm)
          exact edge_ray_disjoint X gp z eA.1 eA.2 eB.1 eB.2 (Classical.choose (each_hits eA heA))
            huA hvA huB hvB hz neA neB hneAB nrev zuA zvA zuB zvB crA crB kA.1 kA.2 kB.1 kB.2
      obtain ⟨f, hfmem, hfinj⟩ := inj_on
      exact (card_le_card_of_injOn f hfmem hfinj).trans card_le_three
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  have hull_has_in : ∀ u ∈ X, (∃ w_out ∈ X, (u, w_out) ∈ H_dir) → ∃ w_in ∈ X, (w_in, u) ∈ H_dir := by
    intro u hu ⟨w_out, hw_out, hout⟩
    obtain ⟨_, uwo, hcr_out⟩ := mem_filter.mp hout
    let S := (X.erase u).erase w_out
    have Sne : S.Nonempty := by
      have hcS : S.card = 35 := by
        dsimp only [S]
        rw [card_erase_of_mem (mem_erase.mpr ⟨uwo.symm, hw_out⟩), card_erase_of_mem hu, hX]
      exact card_pos.mp (hcS ▸ by decide)
    let q : ℝ² := w_out - u
    let key (p : ℝ²) : ℝ := ((p 0 - u 0) * q 0 + (p 1 - u 1) * q 1) / (q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0))
    obtain ⟨w_in, hw_inS, hw_min⟩ := S.exists_min_image key Sne
    have hw_inE := erase_subset _ _ hw_inS
    have win_ne_wout : w_in ≠ w_out := (mem_erase.mp hw_inS).1
    have hw_inX := erase_subset _ _ hw_inE
    have win_ne_u : w_in ≠ u := (mem_erase.mp hw_inE).1
    refine ⟨w_in, hw_inX, mem_filter.mpr ⟨mem_product.mpr ⟨hw_inX, hu⟩, win_ne_u, fun p hp pwin pu => ?_⟩⟩
    have q_cr_pos : ∀ s ∈ S, 0 < q 0 * (s 1 - u 1) - q 1 * (s 0 - u 0) := by
      intro s hs
      have hsE := erase_subset _ _ hs
      have hcr := hcr_out s (erase_subset _ _ hsE) (mem_erase.mp hsE).1 (mem_erase.mp hs).1
      dsimp only [cr] at hcr
      simpa only [q, PiLp.sub_apply] using hcr
    have hden_win : 0 < q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0) := q_cr_pos w_in hw_inS
    by_cases hpw : p = w_out
    · rw [hpw]
      have : cr w_in u w_out = q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0) := by dsimp [cr, q]; ring
      rw [this]; exact hden_win
    · have hpS : p ∈ S := mem_erase.mpr ⟨hpw, mem_erase.mpr ⟨pu, hp⟩⟩
      have hden_p : 0 < q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0) := q_cr_pos p hpS
      have hle := hw_min p hpS
      have hne_key : key w_in ≠ key p := by
        intro heq
        have hq01 : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by
          intro h0
          have hw0 : w_out 0 = u 0 := by
            have : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 1)])
            change w_out 0 - u 0 = 0 at this; linarith
          have hw1 : w_out 1 = u 1 := by
            have : q 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0)])
            change w_out 1 - u 1 = 0 at this; linarith
          exact uwo (by ext i; fin_cases i; exact hw0.symm; exact hw1.symm)
        have id_det : ((q 0 ^ 2 + q 1 ^ 2)) * cr w_in u p =
            (q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0)) * (q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0)) * (key p - key w_in) := by
          dsimp [key, cr]
          field_simp [hden_p.ne', hden_win.ne']
          ring
        have hnz_det := det_ne_zero gp hw_inX hu hp win_ne_u pwin.symm pu.symm
        have : cr w_in u p = 0 := by
          have : (q 0 ^ 2 + q 1 ^ 2) * cr w_in u p = 0 := by rw [id_det, ← heq, sub_self, mul_zero]
          exact (mul_eq_zero.mp this).resolve_left hq01
        apply hnz_det
        dsimp [cr] at this; linarith
      have hlt : key w_in < key p := lt_of_le_of_ne hle hne_key
      have hq01_pos : 0 < q 0 ^ 2 + q 1 ^ 2 := by
        rcases ne_or_eq (q 0) 0 with h | h
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
        · have h1 : q 1 ≠ 0 := fun k => by
            have hw0 : w_out 0 = u 0 := by change w_out 0 - u 0 = 0 at h; linarith
            have hw1 : w_out 1 = u 1 := by change w_out 1 - u 1 = 0 at k; linarith
            exact uwo (by ext i; fin_cases i; exact hw0.symm; exact hw1.symm)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      have id_det : (q 0 ^ 2 + q 1 ^ 2) * cr w_in u p =
          (q 0 * (p 1 - u 1) - q 1 * (p 0 - u 0)) * (q 0 * (w_in 1 - u 1) - q 1 * (w_in 0 - u 0)) * (key p - key w_in) := by
        dsimp [key, cr]
        field_simp [hden_p.ne', hden_win.ne']
        ring
      have prod_pos : 0 < (q 0 ^ 2 + q 1 ^ 2) * cr w_in u p := by
        rw [id_det]
        exact mul_pos (mul_pos hden_p hden_win) (sub_pos.mpr hlt)
      nlinarith
  have hull_le1 : ∀ z ∈ X, (∃ w_out ∈ X, (z, w_out) ∈ H_dir) →
      (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
        (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ 1 := by
    intro z hz ⟨w_out, hw_out, hout⟩
    obtain ⟨w_in, hw_in, hin⟩ := hull_has_in z hz ⟨w_out, hw_out, hout⟩
    obtain ⟨_, zwo, hcr_out⟩ := mem_filter.mp hout
    obtain ⟨_, wizu, hcr_in⟩ := mem_filter.mp hin
    let Oz := H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
      (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)
    change Oz.card ≤ 1
    apply card_le_one.mpr
    intro e₁ he1 e₂ he2
    by_contra hne
    have hH1 := (mem_filter.mp he1).1
    have hH2 := (mem_filter.mp he2).1
    obtain ⟨hP1, ne1, cr1⟩ := mem_filter.mp hH1
    obtain ⟨hP2, ne2, cr2⟩ := mem_filter.mp hH2
    obtain ⟨hu1X, hv1X⟩ := mem_product.mp hP1
    obtain ⟨hu2X, hv2X⟩ := mem_product.mp hP2
    obtain ⟨zu1, zv1, obt1⟩ := (mem_filter.mp he1).2
    obtain ⟨zu2, zv2, obt2⟩ := (mem_filter.mp he2).2
    let q₀ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(w_out 1 - z 1) else w_out 0 - z 0)
    have hq0_0 : q₀ 0 = -(w_out 1 - z 1) := by simp [q₀]
    have hq0_1 : q₀ 1 = w_out 0 - z 0 := by simp [q₀]
    have hits_q0 (e : ℝ² × ℝ²) (heH : e ∈ H_dir) (zu : z ≠ e.1) (zv : z ≠ e.2)
        (obt : (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0) :
        0 < (e.1 0 - z 0) * q₀ 1 - (e.1 1 - z 1) * q₀ 0 ∧
        0 < q₀ 0 * (e.2 1 - z 1) - q₀ 1 * (e.2 0 - z 0) := by
      obtain ⟨hPe, nee, _⟩ := mem_filter.mp heH
      obtain ⟨huX, hvX⟩ := mem_product.mp hPe
      let ax := (e.1 0 - z 0) * (w_out 0 - z 0) + (e.1 1 - z 1) * (w_out 1 - z 1)
      let ay := (w_out 0 - z 0) * (e.1 1 - z 1) - (w_out 1 - z 1) * (e.1 0 - z 0)
      let bx := (e.2 0 - z 0) * (w_out 0 - z 0) + (e.2 1 - z 1) * (w_out 1 - z 1)
      let by_ := (w_out 0 - z 0) * (e.2 1 - z 1) - (w_out 1 - z 1) * (e.2 0 - z 0)
      have hay : 0 ≤ ay := by
        by_cases k : e.1 = w_out
        · dsimp only [ay]; rw [k]; ring_nf; exact le_refl _
        · exact (hcr_out e.1 huX zu.symm k).le
      have hby : 0 ≤ by_ := by
        by_cases k : e.2 = w_out
        · dsimp only [by_]; rw [k]; ring_nf; exact le_refl _
        · exact (hcr_out e.2 hvX zv.symm k).le
      have hcros : (e.1 0 - z 0) * (e.2 1 - z 1) - (e.1 1 - z 1) * (e.2 0 - z 0) =
          cr e.1 e.2 z := by dsimp [cr]; ring
      have hcros_pos : 0 < (e.1 0 - z 0) * (e.2 1 - z 1) - (e.1 1 - z 1) * (e.2 0 - z 0) := by
        rw [hcros]; exact (mem_filter.mp heH).2.2 z hz zu zv
      have hq_nz : 0 < (w_out 0 - z 0) ^ 2 + (w_out 1 - z 1) ^ 2 := by
        rcases ne_or_eq (w_out 0 - z 0) 0 with h | h
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
        · have h1 : w_out 1 - z 1 ≠ 0 := fun k => by
            have hw0 : w_out 0 = z 0 := by linarith only [h]
            have hw1 : w_out 1 = z 1 := by linarith only [k]
            exact zwo (by ext i; fin_cases i; exact hw0.symm; exact hw1.symm)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      have id1 : ((w_out 0 - z 0) ^ 2 + (w_out 1 - z 1) ^ 2) *
          ((e.1 0 - z 0) * (e.2 1 - z 1) - (e.1 1 - z 1) * (e.2 0 - z 0)) =
          ax * by_ - ay * bx := by dsimp [ax, ay, bx, by_]; ring
      have id2 : ((w_out 0 - z 0) ^ 2 + (w_out 1 - z 1) ^ 2) *
          ((z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1)) =
          ax * bx + ay * by_ := by dsimp [ax, ay, bx, by_]; ring
      have hcross_p : 0 < ax * by_ - ay * bx := by rw [← id1]; exact mul_pos hq_nz hcros_pos
      have hdot_n : ax * bx + ay * by_ < 0 := by rw [← id2]; exact mul_neg_of_pos_of_neg hq_nz obt
      have hax : 0 < ax := by
        by_contra hax_le; push Not at hax_le
        have hbx_neg : bx < 0 := by
          by_contra hbx_ge; push Not at hbx_ge
          have h_aybx : 0 ≤ ay * bx := mul_nonneg hay hbx_ge
          have h_axby : ax * by_ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hax_le hby
          linarith only [h_aybx, h_axby, hcross_p]
        have h_axbx : 0 ≤ ax * bx := mul_nonneg_of_nonpos_of_nonpos hax_le hbx_neg.le
        have h_ayby : 0 ≤ ay * by_ := mul_nonneg hay hby
        linarith only [h_axbx, h_ayby, hdot_n]
      have hbx : bx < 0 := by
        by_contra hbx_ge; push Not at hbx_ge
        have h_axbx : 0 ≤ ax * bx := mul_nonneg hax.le hbx_ge
        have h_ayby : 0 ≤ ay * by_ := mul_nonneg hay hby
        linarith only [h_axbx, h_ayby, hdot_n]
      rw [hq0_0, hq0_1]
      exact ⟨by dsimp [ax] at hax; linarith only [hax], by dsimp [bx] at hbx; linarith only [hbx]⟩
    have k1 := hits_q0 e₁ hH1 zu1 zv1 obt1
    have k2 := hits_q0 e₂ hH2 zu2 zv2 obt2
    have nrev : ¬ (e₂.1 = e₁.2 ∧ e₂.2 = e₁.1) := by
      rintro ⟨a, b⟩
      exact not_rev_H e₁ hH1 (by convert hH2 using 1; exact Prod.ext a.symm b.symm)
    exact edge_ray_disjoint X gp z e₁.1 e₁.2 e₂.1 e₂.2 q₀ hu1X hv1X hu2X hv2X hz ne1 ne2 hne nrev
      zu1 zv1 zu2 zv2 cr1 cr2 k1.1 k1.2 k2.1 k2.2
  let H_verts := H_dir.image Prod.fst
  have hv_inj : H_verts.card = H_dir.card := by
    apply card_image_of_injOn
    intro e₁ he1 e₂ he2 hfeq
    by_contra hne
    have vne : e₁.2 ≠ e₂.2 := fun k => hne (Prod.ext hfeq k)
    have h1 := (mem_filter.mp he1).2.2 e₂.2 (mem_product.mp (mem_filter.mp he2).1).2
      (hfeq ▸ (mem_filter.mp he2).2.1.symm) vne.symm
    have h2 := (mem_filter.mp he2).2.2 e₁.2 (mem_product.mp (mem_filter.mp he1).1).2
      (hfeq.symm ▸ (mem_filter.mp he1).2.1.symm) vne
    have hneg : cr e₂.1 e₂.2 e₁.2 = -cr e₁.1 e₁.2 e₂.2 := by
      dsimp [cr]; rw [← hfeq]; ring
    linarith
  have sum_obtuse : ∑ e ∈ H_dir, (obtuse e.1 e.2).card ≤ 111 - 2 * H_dir.card := by
    have ex := exchange H_dir X (fun e z => z ∉ ({e.1, e.2} : Finset ℝ²) ∧
      (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)
    have lhs_eq : ∑ e ∈ H_dir, (obtuse e.1 e.2).card =
        ∑ e ∈ H_dir, (X.filter (fun z => z ∉ ({e.1, e.2} : Finset ℝ²) ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card := by
      apply sum_congr rfl; intro e _
      congr 1; ext z; simp only [obtuse, mem_filter, mem_sdiff]; tauto
    have rhs_eq : ∑ z ∈ X, (H_dir.filter (fun e => z ∉ ({e.1, e.2} : Finset ℝ²) ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card =
        ∑ z ∈ X, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card := by
      apply sum_congr rfl; intro z _
      congr 1; ext e; simp only [mem_filter, mem_insert, mem_singleton, not_or]; tauto
    rw [lhs_eq, ex, rhs_eq]
    have hv_sub : H_verts ⊆ X := by
      intro u hu; obtain ⟨e, he, rfl⟩ := mem_image.mp hu
      exact (mem_product.mp (mem_filter.mp he).1).1
    have splitX : (∑ z ∈ X, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card) =
        (∑ z ∈ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card) +
        ∑ z ∈ X \ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hv_sub]
    rw [splitX]
    have b_in : ∑ z ∈ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ H_verts.card := by
      calc _ ≤ ∑ _z ∈ H_verts, 1 := sum_le_sum fun z hz => by
            obtain ⟨e, he, rfl⟩ := mem_image.mp hz
            exact hull_le1 e.1 (hv_sub hz) ⟨e.2, (mem_product.mp (mem_filter.mp he).1).2, he⟩
        _ = H_verts.card := by rw [sum_const, smul_eq_mul, mul_one]
    have b_out : ∑ z ∈ X \ H_verts, (H_dir.filter (fun e => z ≠ e.1 ∧ z ≠ e.2 ∧
          (z 0 - e.1 0) * (z 0 - e.2 0) + (z 1 - e.1 1) * (z 1 - e.2 1) < 0)).card ≤ 3 * (X \ H_verts).card := by
      calc _ ≤ ∑ _z ∈ X \ H_verts, 3 := sum_le_sum fun z hz => by
            obtain ⟨hzX, hznot⟩ := mem_sdiff.mp hz
            exact nonhull_le3 z hzX (fun w _ hzw => hznot (mem_image.mpr ⟨(z, w), hzw, rfl⟩))
        _ = 3 * (X \ H_verts).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [card_sdiff_of_subset hv_sub, hX, hv_inj] at b_out
    rw [hv_inj] at b_in
    have hHle : H_dir.card ≤ 37 := by rw [← hv_inj, ← hX]; exact card_le_card hv_sub
    omega
  have map_H : ∃ H_edges ⊆ X.powersetCard 2, H_edges.card = H_dir.card ∧
      ∑ B ∈ H_edges, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card ≤ 2 * (111 - 2 * H_dir.card) := by
    let f (e : ℝ² × ℝ²) : Finset ℝ² := {e.1, e.2}
    have hf_sub : H_dir.image f ⊆ X.powersetCard 2 := by
      intro B hB; obtain ⟨e, he, rfl⟩ := mem_image.mp hB
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp he).1
      exact mem_powersetCard.mpr ⟨insert_subset h1 (singleton_subset_iff.mpr h2), card_pair (mem_filter.mp he).2.1⟩
    have hf_inj : Set.InjOn f ↑H_dir := by
      intro e₁ he1 e₂ he2 hfeq
      by_contra hne
      have eq2 : ({e₁.1, e₁.2} : Finset ℝ²) = {e₂.1, e₂.2} := hfeq
      have mem1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset ℝ²) := by rw [← eq2]; simp
      have mem2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset ℝ²) := by rw [← eq2]; simp
      rcases mem_insert.mp mem1 with h1 | h1 <;> rcases mem_insert.mp mem2 with h2 | h2
      · exact (mem_filter.mp he1).2.1 (h1.trans h2.symm)
      · exact hne (Prod.ext h1 (mem_singleton.mp h2))
      · exact not_rev_H e₁ (Finset.mem_coe.mp he1)
          (by rw [show (e₁.2, e₁.1) = e₂ from Prod.ext h2 (mem_singleton.mp h1)]; exact Finset.mem_coe.mp he2)
      · exact (mem_filter.mp he1).2.1 ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)
    refine ⟨H_dir.image f, hf_sub, card_image_of_injOn hf_inj, ?_⟩
    rw [sum_image (fun e₁ he1 e₂ he2 => hf_inj he1 he2)]
    calc ∑ e ∈ H_dir, (A_set.filter (fun x => x.1 ∩ x.2 = f e)).card
        ≤ ∑ e ∈ H_dir, 2 * (obtuse e.1 e.2).card := sum_le_sum pair_to_obtuse
      _ = 2 * ∑ e ∈ H_dir, (obtuse e.1 e.2).card := by rw [← mul_sum]
      _ ≤ 2 * (111 - 2 * H_dir.card) := Nat.mul_le_mul_left 2 sum_obtuse
  obtain ⟨H_edges, hHsub, hHcard, hHsum⟩ := map_H
  have perB_ub : ∀ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card ≤ 34 := by
    intro B hB
    obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    let S := (X \ B).filter (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B))
    have sub_img : A_set.filter (fun x => x.1 ∩ x.2 = B) ⊆
        P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_left), (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_right), (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact (hxint ▸ inter_subset_left) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact (hxint ▸ inter_subset_right) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩,
        fun k => xne (by have k' : z2 = z1 := k; rw [← eq1, ← eq2, k']), by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have inj : P_B.card ≤ S.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        exact mem_filter.mpr ⟨hp1, p.2, hp2, pne, pcol⟩
      · intro p1 hp1 p2 hp2 heq
        by_contra hne
        obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
        obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
        obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
        obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
        have sub3 : ({p1.1, p1.2, p2.2} : Finset ℝ²) ⊆
            (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hp11, rfl⟩
          · exact mem_filter.mpr ⟨hp12, p1c⟩
          · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2c; exact p2c⟩
        have c3 := card_le_card sub3
        rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), fun k => hne (Prod.ext heq k), rfl⟩] at c3
        have := edges B BX B2 (c (insert p1.1 B))
        omega
    have S_even : 2 ∣ S.card := by
      let R := S.image (fun z => c (insert z B))
      have S_part : S = R.biUnion (fun r => S.filter (fun z => c (insert z B) = r)) := by
        ext z; simp only [R, mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hz => ⟨c (insert z B), ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      have each2 : ∀ r ∈ R, (S.filter (fun z => c (insert z B) = r)).card = 2 := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
        obtain ⟨hzXB, w, hwXB, wz, wcol⟩ := mem_filter.mp hz
        have hwS : w ∈ S := mem_filter.mpr ⟨hwXB, z, hzXB, wz.symm, wcol.symm⟩
        have sub2 : ({z, w} : Finset ℝ²) ⊆ S.filter (fun t => c (insert t B) = c (insert z B)) := by
          intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨hz, rfl⟩
          · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hwS, wcol⟩
        have le2 := (card_le_card (filter_subset_filter (fun t => c (insert t B) = c (insert z B))
          (show S ⊆ X \ B from filter_subset (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B)) (X \ B)))).trans
          (edges B BX B2 (c (insert z B)))
        have ge2 := card_le_card sub2
        rw [card_pair wz.symm] at ge2
        omega
      rw [S_part, card_biUnion]
      · rw [sum_congr rfl each2, sum_const, smul_eq_mul]; exact dvd_mul_left 2 _
      · intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro z h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have Sle : S.card ≤ 35 := (card_le_card (filter_subset _ _)).trans (by rw [card_sdiff_of_subset BX, hX, B2])
    obtain ⟨k, hk⟩ := S_even
    exact (card_le_card sub_img).trans (card_image_le.trans (inj.trans (by omega)))
  have partA : A_set.card = ∑ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card := by
    have eqU : A_set = (X.powersetCard 2).biUnion (fun B => A_set.filter (fun x => x.1 ∩ x.2 = B)) := by
      ext x; simp only [mem_biUnion, mem_filter, mem_powersetCard, A_set]
      constructor
      · intro hx
        have ⟨hxP, _, _, hi2⟩ := hx
        exact ⟨x.1 ∩ x.2, ⟨inter_subset_left.trans (mem_powersetCard.mp (mem_product.mp hxP).1).1, hi2⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    nth_rw 1 [eqU]
    rw [card_biUnion]
    intro B1 _ B2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro x h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have c2 : (X.powersetCard 2).card = 666 := by rw [card_powersetCard, hX]; decide
  have def_sum : 22644 - A_set.card = ∑ B ∈ X.powersetCard 2, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) := by
    have s := sum_le_sum perB_ub
    have tot34 : ∑ _B ∈ X.powersetCard 2, 34 = 22644 := by rw [sum_const, c2, smul_eq_mul]
    rw [← partA, tot34] at s
    have h_add : ∑ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
        ∑ B ∈ X.powersetCard 2, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 22644 := by
      rw [← sum_add_distrib]
      have each : ∀ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
          (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 := by
        intro B hB; have := perB_ub B hB; omega
      rw [sum_congr rfl each, sum_const, c2, smul_eq_mul]
    omega
  have sub_sum := sum_le_sum_of_subset (f := fun B => 34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) hHsub
  have split_H : ∑ B ∈ H_edges, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
      ∑ B ∈ H_edges, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 * H_dir.card := by
    rw [← sum_add_distrib]
    have each : ∀ B ∈ H_edges, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
        (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 := by
      intro B hB; have := perB_ub B (hHsub hB); omega
    rw [sum_congr rfl each, sum_const, hHcard, smul_eq_mul, mul_comm]
  rw [← def_sum] at sub_sum
  have Hle37 : H_dir.card ≤ 37 := by
    rw [← hv_inj, ← hX]
    exact card_le_card (fun u hu => by obtain ⟨e, he, rfl⟩ := mem_image.mp hu; exact (mem_product.mp (mem_filter.mp he).1).1)
  exact hull_arith H_dir.card _ _ A_set.card hHsum split_H sub_sum Hle37

end OMA.R2H2R1.Hull

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R1
open Finset EuclideanGeometry Erdos827 OMA.CircumradiusOverlap OMA.R2H2R1.Count OMA.R2H2R1.Hyperbola OMA.R2H2R1.Hull
open scoped Classical

def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let T3 := X.powersetCard 3
  let adj := ((T3 ×ˢ T3).filter fun x => x.2 ≠ x.1 ∧ (x.1 ∩ x.2).card = 2 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r).card
  let E1 := ∑ u ∈ X, ∑ T ∈ T3.filter (u ∈ ·), ((T3.filter fun U => u ∈ U ∧ U ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card)
  let EX := ∑ u ∈ X, ∑ T ∈ T3.filter (u ∈ ·), ((T3.filter fun U => u ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card - 12)
  let D4 := ((X.powersetCard 4).filter fun Q => ∃ p ∈ Q.powersetCard 3, ∃ q ∈ Q.powersetCard 3, p ≠ q ∧ ∃ r, OnCircleOfRadius p r ∧ OnCircleOfRadius q r).card
  let hull := ((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < (e.2 0 - e.1 0) * (z 1 - e.1 1) - (e.2 1 - e.1 1) * (z 0 - e.1 0)).card
  adj ≤ 22644 → 288600 ≤ E1 → 23310 + 21 * (22644 - adj) ≤ EX → 778554 ≤ 46 * D4 + E1 → E1 + 18 * (22644 - adj) ≤ 803862 → 38 * hull ≤ 222 + (22644 - adj) →
  (∃ a ∈ X, let fan (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
    (∃ s : ℝ, 13 ≤ (fan s).card) ∧ ∃ D ∈ (X.erase a).powersetCard 2, ∃ C : Finset ℝ, C.card = 3 ∧
      (∀ r ∈ C, 9 ≤ (fan r).card ∧ D ⊆ (fan r).biUnion id) ∧ (∀ r ∈ C, ¬ OnCircleOfRadius (insert a D) r)) →
  (∃ Q ⊆ X, Q.card = 4 ∧ ∃ r : ℝ, ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let T3 := X.powersetCard 3
  let adj := ((T3 ×ˢ T3).filter fun x => x.2 ≠ x.1 ∧ (x.1 ∩ x.2).card = 2 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r).card
  let E1 := ∑ u ∈ X, ∑ T ∈ T3.filter (u ∈ ·), ((T3.filter fun U => u ∈ U ∧ U ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card)
  let EX := ∑ u ∈ X, ∑ T ∈ T3.filter (u ∈ ·), ((T3.filter fun U => u ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card - 12)
  let D4 := ((X.powersetCard 4).filter fun Q => ∃ p ∈ Q.powersetCard 3, ∃ q ∈ Q.powersetCard 3, p ≠ q ∧ ∃ r, OnCircleOfRadius p r ∧ OnCircleOfRadius q r).card
  let hull := ((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < (e.2 0 - e.1 0) * (z 1 - e.1 1) - (e.2 1 - e.1 1) * (z 0 - e.1 0)).card
  adj ≤ 22644 → 288600 ≤ E1 → 23310 + 21 * (22644 - adj) ≤ EX → 778554 ≤ 46 * D4 + E1 → E1 + 18 * (22644 - adj) ≤ 803862 → 38 * hull ≤ 222 + (22644 - adj) →
  (∃ a ∈ X, let fan (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
    (∃ s : ℝ, 13 ≤ (fan s).card) ∧ ∃ D ∈ (X.erase a).powersetCard 2, ∃ C : Finset ℝ, C.card = 3 ∧
      (∀ r ∈ C, 9 ≤ (fan r).card ∧ D ⊆ (fan r).biUnion id) ∧ (∀ r ∈ C, ¬ OnCircleOfRadius (insert a D) r)) →
  (∀ Q ⊆ X, Q.card = 4 → ∀ r : ℝ, ¬ ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2.H2 := by
  intro h1 h2 X size gp a ha _fan hs D hD C hC hfan hnot
  obtain ⟨c, track, cap⟩ := radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  by_cases rb : ∃ Y ∈ X.powersetCard 5, ∀ p ∈ Y.powersetCard 3, ∀ q ∈ Y.powersetCard 3, p ≠ q → c p ≠ c q
  · obtain ⟨Y, hY, inj⟩ := rb
    obtain ⟨YX, Y5⟩ := mem_powersetCard.mp hY
    refine ⟨Y, YX, Y5, ?_⟩
    intro T ty U uy st su ne s hr hs
    have hneq := inj T (mem_powersetCard.mpr ⟨ty, st⟩) U (mem_powersetCard.mpr ⟨uy, su⟩) ne
    exact hneq (((track T (Subset.trans ty YX) st s).mpr hr).trans
      ((track U (Subset.trans uy YX) su s).mpr hs).symm)
  · obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := count_master X c size cap rb
    dsimp only at hb1 hb2 hb3 hb4 hb5 hb6
    have hyp := fan_hyperbola_bound X size gp c track
    dsimp only at hyp
    let Ga (u : ℝ²) := (X.powersetCard 3).filter (u ∈ ·)
    let E1 := ∑ u ∈ X, ∑ g ∈ Ga u, (((Ga u).filter (fun q => c q = c g)).card - 1)
    by_cases hlow : E1 ≤ 288599
    · exfalso
      dsimp only [Ga, E1] at hb1 hb2 hyp hlow
      rcases hyp with h31 | h33 <;> omega
    · have hE1 : 288600 ≤ E1 := by omega
      have h_hull := hull_lemma X size gp c track cap
      dsimp only at h_hull
      have eq_adj : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
          (fun x => x.2 ≠ x.1 ∧ (x.1 ∩ x.2).card = 2 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card =
          ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
            (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card := by
        congr 1; apply filter_congr; intro x hx
        obtain ⟨h1, h2⟩ := mem_product.mp hx
        rw [same x.1 h1 x.2 h2]
        tauto
      have eq_E1 : (∑ u ∈ X, ∑ T ∈ (X.powersetCard 3).filter (u ∈ ·),
          ((X.powersetCard 3).filter (fun U => u ∈ U ∧ U ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card) = E1 := by
        dsimp only [E1, Ga]
        apply sum_congr rfl; intro u _
        apply sum_congr rfl; intro T hT
        obtain ⟨hT3, huT⟩ := mem_filter.mp hT
        have eqf : (X.powersetCard 3).filter (fun U => u ∈ U ∧ U ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) =
            (((X.powersetCard 3).filter (u ∈ ·)).filter (fun q => c q = c T)).erase T := by
          ext U; simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hU3, huU, ne, hr⟩
            exact ⟨ne, ⟨hU3, huU⟩, (same T hT3 U hU3).mp hr⟩
          · rintro ⟨ne, ⟨hU3, huU⟩, hc⟩
            exact ⟨hU3, huU, ne, (same T hT3 U hU3).mpr hc⟩
        have hTGa : T ∈ ((X.powersetCard 3).filter (u ∈ ·)).filter (fun q => c q = c T) :=
          mem_filter.mpr ⟨hT, rfl⟩
        rw [eqf, card_erase_of_mem hTGa]
      have eq_EX : (∑ u ∈ X, ∑ T ∈ (X.powersetCard 3).filter (u ∈ ·),
          (((X.powersetCard 3).filter (fun U => u ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) =
          ∑ u ∈ X, ∑ g ∈ Ga u, (((Ga u).filter (fun q => c q = c g)).card - 12) := by
        dsimp only [Ga]
        apply sum_congr rfl; intro u _
        apply sum_congr rfl; intro T hT
        obtain ⟨hT3, huT⟩ := mem_filter.mp hT
        congr 2; ext U; simp only [mem_filter]
        constructor
        · rintro ⟨hU3, huU, hr⟩; exact ⟨⟨hU3, huU⟩, (same T hT3 U hU3).mp hr⟩
        · rintro ⟨⟨hU3, huU⟩, hc⟩; exact ⟨hU3, huU, (same T hT3 U hU3).mpr hc⟩
      have eq_D4 : ((X.powersetCard 4).filter fun Q => ∃ p ∈ Q.powersetCard 3, ∃ q ∈ Q.powersetCard 3,
          p ≠ q ∧ ∃ r, OnCircleOfRadius p r ∧ OnCircleOfRadius q r).card =
          ((X.powersetCard 4).filter (fun Q => 1 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
            (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card := by
        congr 1; apply filter_congr; intro Q hQ
        have qx := (mem_powersetCard.mp hQ).1
        constructor
        · rintro ⟨p, hp, q, hq, ne, hr⟩
          have hp3 := mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans qx, (mem_powersetCard.mp hp).2⟩
          have hq3 := mem_powersetCard.mpr ⟨(mem_powersetCard.mp hq).1.trans qx, (mem_powersetCard.mp hq).2⟩
          exact card_pos.mpr ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, ne.symm, (same p hp3 q hq3).mp hr⟩⟩
        · intro hpos
          obtain ⟨x, hx⟩ := card_pos.mp hpos
          obtain ⟨hxP, ne, col⟩ := mem_filter.mp hx
          obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
          have hx1_3 := mem_powersetCard.mpr ⟨(mem_powersetCard.mp hx1).1.trans qx, (mem_powersetCard.mp hx1).2⟩
          have hx2_3 := mem_powersetCard.mpr ⟨(mem_powersetCard.mp hx2).1.trans qx, (mem_powersetCard.mp hx2).2⟩
          exact ⟨x.1, hx1, x.2, hx2, ne.symm, (same x.1 hx1_3 x.2 hx2_3).mpr col⟩
      rw [← eq_adj] at hb3 hb5 hb6 h_hull
      rw [← eq_E1] at hE1
      dsimp only [E1, Ga] at eq_E1
      rw [← eq_E1] at hb4 hb5
      dsimp only [Ga] at eq_EX
      rw [← eq_EX] at hb3
      rw [← eq_D4] at hb4
      have hex_a : ∃ a ∈ X, let fan (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
          (∃ s : ℝ, 13 ≤ (fan s).card) ∧ ∃ D ∈ (X.erase a).powersetCard 2, ∃ C : Finset ℝ, C.card = 3 ∧
            (∀ r ∈ C, 9 ≤ (fan r).card ∧ D ⊆ (fan r).biUnion id) ∧ (∀ r ∈ C, ¬ OnCircleOfRadius (insert a D) r) :=
        ⟨a, ha, hs, D, hD, C, hC, hfan, hnot⟩
      by_cases hK4 : ∃ Q ⊆ X, Q.card = 4 ∧ ∃ r : ℝ, ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r
      · exact h1 X size gp hb6 hE1 hb3 hb4 hb5 h_hull hex_a hK4
      · exact h2 X size gp hb6 hE1 hb3 hb4 hb5 h_hull hex_a
          (fun Q hQX hQ4 r hr => hK4 ⟨Q, hQX, hQ4, r, hr⟩)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R1






