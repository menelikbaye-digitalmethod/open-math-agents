import OMAStatements.S_mo_445133
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open scoped ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Set Finset

namespace OMA.P_mo_445133

private def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private lemma det2_skew (u v : ℝ × ℝ) : det2 u v = - det2 v u := by
  dsimp [det2]; ring

private lemma det2_self (u : ℝ × ℝ) : det2 u u = 0 := by
  dsimp [det2]; ring

private lemma det2_sub_eq (p₀ p₁ q : ℝ × ℝ) :
    det2 (p₁ - p₀) (q - p₀) =
      2 * (-(p₁.2 - p₀.2) / 2 * (q.1 - (p₀.1 + p₁.1) / 2) +
        (p₁.1 - p₀.1) / 2 * (q.2 - (p₀.2 + p₁.2) / 2)) := by
  dsimp [det2]; ring

private def InGenPos {n : ℕ} (p : Fin n → ℝ × ℝ) : Prop :=
  (∀ i j, i ≠ j → p i ≠ p j) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → det2 (p j - p i) (p k - p i) ≠ 0)

private def isLeftEdge {n : ℕ} (p : Fin n → ℝ × ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → 0 < det2 (p j - p i) (p k - p i)

private lemma mem_convexHull_range_iff {n : ℕ} {p : Fin n → ℝ × ℝ}
    (hinj : ∀ i j, i ≠ j → p i ≠ p j) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ w : Fin n → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧ (∑ k, w k • p k = x) := by
  classical
  have hx' : x ∈ convexHull ℝ (↑(Finset.univ.image p) : Set (ℝ × ℝ)) := by
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [Finset.convexHull_eq] at hx'
  obtain ⟨w', hw'_nonneg, hw'_sum, hx_eq⟩ := hx'
  have hinjOn : Set.InjOn p ↑(Finset.univ : Finset (Fin n)) := fun a _ b _ h => by
    by_contra hab; exact hinj a b hab h
  refine ⟨fun k => w' (p k), fun k => hw'_nonneg (p k) (Finset.mem_image_of_mem p (Finset.mem_univ k)), ?_, ?_⟩
  · simpa [Finset.sum_image hinjOn] using hw'_sum
  · rw [Finset.centerMass_eq_of_sum_1 _ id hw'_sum] at hx_eq
    simpa [Finset.sum_image hinjOn] using hx_eq

private lemma isLeftEdge_mem_extremePoints {n : ℕ} {p : Fin n → ℝ × ℝ}
    (hgp : InGenPos p) {i j : Fin n} (hedge : isLeftEdge p i j) :
    p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ := by
  classical
  let ℓ : (ℝ × ℝ) → ℝ := fun x => det2 (p j - p i) (x - p i)
  have hℓ_aff : ∀ (a b : ℝ) (x y : ℝ × ℝ), a + b = 1 →
      ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by
    intro a b x y hab
    have hsub : a • x + b • y - p i = a • (x - p i) + b • (y - p i) := by
      ext
      · calc
          (a • x + b • y - p i).1 = a * x.1 + b * y.1 - (a + b) * (p i).1 := by
            rw [hab, one_mul]; rfl
          _ = (a • (x - p i) + b • (y - p i)).1 := by dsimp; ring
      · calc
          (a • x + b • y - p i).2 = a * x.2 + b * y.2 - (a + b) * (p i).2 := by
            rw [hab, one_mul]; rfl
          _ = (a • (x - p i) + b • (y - p i)).2 := by dsimp; ring
    dsimp [ℓ]
    rw [hsub]
    dsimp [det2]
    ring
  have hℓ_sum : ∀ (w : Fin n → ℝ), (∑ k, w k = 1) →
      ℓ (∑ k, w k • p k) = ∑ k, w k * ℓ (p k) := by
    intro w hw
    have hsub : (∑ k, w k • p k) - p i = ∑ k, w k • (p k - p i) := by
      calc
        (∑ k, w k • p k) - p i = (∑ k, w k • p k) - (∑ k, w k) • p i := by rw [hw, one_smul]
        _ = ∑ k, w k • (p k - p i) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_sub]
    dsimp [ℓ]
    rw [hsub]
    dsimp [det2]
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hℓ_nonneg_range : ∀ k, 0 ≤ ℓ (p k) := by
    intro k
    by_cases hki : k = i
    · subst hki; dsimp [ℓ, det2]; ring_nf; rfl
    · by_cases hkj : k = j
      · subst hkj; dsimp [ℓ, det2]; ring_nf; rfl
      · exact (hedge.2 k hki hkj).le
  have hℓ_nonneg_hull : ∀ x ∈ convexHull ℝ (Set.range p), 0 ≤ ℓ x := by
    intro x hx
    obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_range_iff hgp.1 hx
    rw [hℓ_sum w hw1]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw0 k) (hℓ_nonneg_range k)
  have hℓ_zero_seg : ∀ x ∈ convexHull ℝ (Set.range p), ℓ x = 0 →
      x ∈ segment ℝ (p i) (p j) := by
    intro x hx hℓx
    obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_range_iff hgp.1 hx
    rw [hℓ_sum w hw1] at hℓx
    have hw_zero : ∀ k, k ≠ i → k ≠ j → w k = 0 := by
      intro k hki hkj
      have hterm : w k * ℓ (p k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun m _ => mul_nonneg (hw0 m) (hℓ_nonneg_range m))).mp hℓx k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hterm with hwk | hℓk
      · exact hwk
      · exact absurd hℓk (hedge.2 k hki hkj).ne'
    have hsplit : ∀ {M₀ : Type} [AddCommMonoid M₀] (g : Fin n → M₀),
        (∀ k, k ≠ i → k ≠ j → g k = 0) → ∑ k, g k = g i + g j := by
      intro M₀ _ g hg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hedge.1.symm, Finset.mem_univ j⟩)]
      have hrem : ∑ k ∈ (Finset.univ.erase i).erase j, g k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_erase.mp hk
        have hk'' := Finset.mem_erase.mp hk'.2
        exact hg k hk''.1 hk'.1
      rw [hrem, add_zero]
    have hsum_ij : w i + w j = 1 := by
      rw [← hw1]
      exact (hsplit w hw_zero).symm
    have hx_ij : ∑ k, w k • p k = w i • p i + w j • p j :=
      hsplit (fun k => w k • p k) (fun k hki hkj => by rw [hw_zero k hki hkj, zero_smul])
    rw [hx_ij]
    exact ⟨w i, w j, hw0 i, hw0 j, hsum_ij, rfl⟩
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩, fun a ha b hb hseg => ?_⟩
  obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hab⟩ := hseg
  have hℓab : t₁ * ℓ a + t₂ * ℓ b = 0 := by
    rw [← hℓ_aff t₁ t₂ a b ht12, hab]
    dsimp [ℓ, det2]; ring
  have hℓa : ℓ a = 0 := by nlinarith [hℓ_nonneg_hull a ha, hℓ_nonneg_hull b hb]
  have hℓb : ℓ b = 0 := by nlinarith [hℓ_nonneg_hull a ha, hℓ_nonneg_hull b hb]
  obtain ⟨s₁, u₁, hs₁, hu₁, hsu₁, rfl⟩ := hℓ_zero_seg a ha hℓa
  obtain ⟨s₂, u₂, hs₂, hu₂, hsu₂, rfl⟩ := hℓ_zero_seg b hb hℓb
  let d : ℝ × ℝ := p j - p i
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (hgp.1 i j hedge.1).symm
  have hd_sq : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_contra hle
    have h1 : d.1 = 0 := by nlinarith
    have h2 : d.2 = 0 := by nlinarith
    exact hd_ne (Prod.ext h1 h2)
  have hdot : ∀ x : ℝ × ℝ, d.1 * (x.1 - (p i).1) + d.2 * (x.2 - (p i).2) =
      d.1 * (x.1 - (p i).1) + d.2 * (x.2 - (p i).2) := fun _ => rfl
  have hdot_ab : t₁ * (u₁ * (d.1 ^ 2 + d.2 ^ 2)) + t₂ * (u₂ * (d.1 ^ 2 + d.2 ^ 2)) = 0 := by
    have hx1 : t₁ * (s₁ * (p i).1 + u₁ * (p j).1) + t₂ * (s₂ * (p i).1 + u₂ * (p j).1) = (p i).1 :=
      congrArg Prod.fst hab
    have hx2 : t₁ * (s₁ * (p i).2 + u₁ * (p j).2) + t₂ * (s₂ * (p i).2 + u₂ * (p j).2) = (p i).2 :=
      congrArg Prod.snd hab
    have e1 : t₁ * u₁ * d.1 + t₂ * u₂ * d.1 = 0 := by
      dsimp [d]
      linear_combination hx1 - (p i).1 * (t₁ * hsu₁ + t₂ * hsu₂ + ht12)
    have e2 : t₁ * u₁ * d.2 + t₂ * u₂ * d.2 = 0 := by
      dsimp [d]
      linear_combination hx2 - (p i).2 * (t₁ * hsu₁ + t₂ * hsu₂ + ht12)
    linear_combination d.1 * e1 + d.2 * e2
  have hpos1 : 0 ≤ t₁ * u₁ * (d.1 ^ 2 + d.2 ^ 2) :=
    mul_nonneg (mul_nonneg ht₁.le hu₁) hd_sq.le
  have hpos2 : 0 ≤ t₂ * u₂ * (d.1 ^ 2 + d.2 ^ 2) :=
    mul_nonneg (mul_nonneg ht₂.le hu₂) hd_sq.le
  have h1z : t₁ * u₁ * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linarith
  have h2z : t₂ * u₂ * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linarith
  have hu1_zero : u₁ = 0 := by
    have h := (mul_eq_zero.mp h1z).resolve_right hd_sq.ne'
    exact (mul_eq_zero.mp h).resolve_left ht₁.ne'
  have hu2_zero : u₂ = 0 := by
    have h := (mul_eq_zero.mp h2z).resolve_right hd_sq.ne'
    exact (mul_eq_zero.mp h).resolve_left ht₂.ne'
  have hs1_one : s₁ = 1 := by linarith
  have hs2_one : s₂ = 1 := by linarith
  rw [hu1_zero, hs1_one, hu2_zero, hs2_one]
  exact ⟨by simp, by simp⟩

private lemma extremePoint_exists_unique_leftEdge {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → ℝ × ℝ} (hgp : InGenPos p) {i : Fin n}
    (hmem : p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ) :
    ∃! j : Fin n, isLeftEdge p i j := by
  classical
  have hunique : ∀ j j', isLeftEdge p i j → isLeftEdge p i j' → j = j' := by
    intro j j' hj hj'
    by_contra hne
    have h1 := hj.2 j' hj'.1.symm fun h => hne h.symm
    have h2 := hj'.2 j hj.1.symm hne
    rw [det2_skew] at h2
    linarith
  have hS'_eq : (↑((Finset.univ.erase i).image p) : Set (ℝ × ℝ)) = Set.range p \ {p i} := by
    ext y
    simp only [Finset.coe_image, Finset.coe_erase, Finset.coe_univ, Set.mem_image,
      Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hki, rfl⟩
      exact ⟨⟨k, rfl⟩, fun h => hki (by by_contra hne; exact hgp.1 k i hne h)⟩
    · rintro ⟨⟨k, rfl⟩, hne⟩
      exact ⟨k, fun h => hne (by rw [h]), rfl⟩
  let S' : Set (ℝ × ℝ) := convexHull ℝ (Set.range p \ {p i})
  have hp_notin : p i ∉ S' := by
    have h := (Convex.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff
      (convex_convexHull ℝ (Set.range p))).mp hmem
    have hsub : Set.range p \ {p i} ⊆ convexHull ℝ (Set.range p) \ {p i} :=
      Set.sdiff_subset_sdiff_left (subset_convexHull ℝ _)
    intro hp_in
    exact h.2 (convexHull_mono hsub hp_in)
  have hS'_closed : IsClosed S' := by
    dsimp [S']
    rw [← hS'_eq]
    exact (Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  obtain ⟨L, u, hLu1, hLu2⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hS'_closed hp_notin
  have hL_pos : ∀ k, k ≠ i → 0 < L (p k - p i) := by
    intro k hki
    have hpk : p k ∈ S' := subset_convexHull ℝ _ ⟨⟨k, rfl⟩, by
      intro heq; exact hki (by by_contra hne; exact hgp.1 k i hne heq)⟩
    have h2 := hLu2 (p k) hpk
    rw [map_sub]
    linarith
  let a : ℝ := L (1, 0)
  let b : ℝ := L (0, 1)
  have hL_eval : ∀ z : ℝ × ℝ, L z = a * z.1 + b * z.2 := by
    intro z
    have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
    simp [a, b, smul_eq_mul]
    ring
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, k₀ ≠ i := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by simp [hi0, Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
    have hpos := hL_pos k₀ hk₀
    rw [hL_eval] at hpos
    by_contra hle
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    rw [ha0, hb0] at hpos
    linarith
  let L₀ : (ℝ × ℝ) → ℝ := fun z => -b * z.1 + a * z.2
  have hid : ∀ u v : ℝ × ℝ, L u * L₀ v - L₀ u * L v = (a ^ 2 + b ^ 2) * det2 u v := by
    intro u v
    rw [hL_eval u, hL_eval v]
    dsimp [L₀, det2]
    ring
  let E : Finset (Fin n) := Finset.univ.erase i
  have hE_ne : E.Nonempty := by
    have hlt : 1 < n := by omega
    exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
  let slope : Fin n → ℝ := fun k => L₀ (p k - p i) / L (p k - p i)
  obtain ⟨j, hjE, hj_min⟩ := Finset.exists_min_image E slope hE_ne
  have hj_edge : isLeftEdge p i j := by
    refine ⟨(Finset.mem_erase.mp hjE).1.symm, fun k hki hkj => ?_⟩
    have hkE : k ∈ E := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
    have hle : slope j ≤ slope k := hj_min k hkE
    have hLj : 0 < L (p j - p i) := hL_pos j (Finset.mem_erase.mp hjE).1
    have hLk : 0 < L (p k - p i) := hL_pos k hki
    have hne : slope j ≠ slope k := by
      intro heq
      dsimp [slope] at heq
      rw [div_eq_div_iff hLj.ne' hLk.ne'] at heq
      have h0 : L (p j - p i) * L₀ (p k - p i) - L₀ (p j - p i) * L (p k - p i) = 0 := by
        linarith
      rw [hid] at h0
      rcases mul_eq_zero.mp h0 with hab0 | hdet0
      · linarith
      · exact hgp.2 i j k (Finset.mem_erase.mp hjE).1.symm hki.symm hkj.symm hdet0
    have hlt : slope j < slope k := lt_of_le_of_ne hle hne
    dsimp [slope] at hlt
    rw [div_lt_div_iff₀ hLj hLk] at hlt
    have h0 : 0 < L (p j - p i) * L₀ (p k - p i) - L₀ (p j - p i) * L (p k - p i) := by
      linarith
    rw [hid] at h0
    exact (mul_pos_iff_of_pos_left hab_pos).mp h0
  exact ⟨j, hj_edge, fun j' hj' => hunique j' j hj' hj_edge⟩

private lemma ncard_extremePoints_eq_sum {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → ℝ × ℝ} (hgp : InGenPos p) :
    (((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n, by classical exact if isLeftEdge p i j then (1 : ℝ) else 0 := by
  classical
  let V : Finset (Fin n) := Finset.univ.filter (fun i => p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)
  have hV_eq : (↑(V.image p) : Set (ℝ × ℝ)) = (convexHull ℝ (Set.range p)).extremePoints ℝ := by
    ext x
    simp only [V, Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
      true_and, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
      exact ⟨i, hx, rfl⟩
  have hinjOn : Set.InjOn p ↑V := fun a _ b _ h => by
    by_contra hab; exact hgp.1 a b hab h
  have hcard : ((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard = V.card := by
    rw [← hV_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinjOn]
  rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ
  · simp only [hi, ↓reduceIte]
    obtain ⟨j, hj, hj_uniq⟩ := extremePoint_exists_unique_leftEdge hn hgp hi
    have hsum1 : (∑ j' : Fin n, if isLeftEdge p i j' then (1 : ℝ) else 0) =
        ∑ j' : Fin n, if j' = j then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j' _ => ?_
      by_cases hjj : j' = j
      · subst hjj; simp [hj]
      · have : ¬ isLeftEdge p i j' := fun h => hjj (hj_uniq j' h)
        simp [this, hjj]
    rw [hsum1]
    simp
  · simp only [hi, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ isLeftEdge p i j := fun hedge => hi (isLeftEdge_mem_extremePoints hgp hedge)
    simp [this]

private lemma nu_singleton_zero (v : ℝ≥0) (hv : v ≠ 0) (z : ℝ × ℝ) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)) {z} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv
  rw [show ({z} : Set (ℝ × ℝ)) = {z.1} ×ˢ {z.2} by ext ⟨a, b⟩; simp [Prod.ext_iff]]
  rw [Measure.prod_prod, measure_singleton, zero_mul]

private lemma nu_line_zero (a b : ℝ × ℝ) (hab : a ≠ b) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      { c : ℝ × ℝ | det2 (b - a) (c - a) = 0 } = 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  let s : Set (ℝ × ℝ) := { c : ℝ × ℝ | det2 (b - a) (c - a) = 0 }
  have hs_meas : MeasurableSet s := by
    refine measurableSet_eq_fun (by dsimp [det2]; fun_prop) measurable_const
  by_cases h1 : b.1 - a.1 ≠ 0
  · rw [Measure.prod_apply hs_meas]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hs_meas) |>.mpr ?_
    refine ae_of_all _ fun x => ?_
    let y₀ : ℝ := a.2 + (b.2 - a.2) * (x - a.1) / (b.1 - a.1)
    have hslice : Prod.mk x ⁻¹' s = {y₀} := by
      ext y
      simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, det2, y₀]
      constructor
      · intro h
        have h' : (b.1 - a.1) * (y - a.2) = (b.2 - a.2) * (x - a.1) := by
          simp only [Prod.fst_sub, Prod.snd_sub] at h
          linarith
        have hdiv : y - a.2 = (b.2 - a.2) * (x - a.1) / (b.1 - a.1) :=
          eq_div_of_mul_eq h1 (by rw [mul_comm]; exact h')
        linarith
      · intro hy
        rw [hy]
        simp only [Prod.fst_sub, Prod.snd_sub]
        field_simp [h1]
        ring
    change (gaussianReal 0 1) (Prod.mk x ⁻¹' s) = 0
    rw [hslice, measure_singleton]
  · have h2 : b.2 - a.2 ≠ 0 := by
      intro h2'
      push Not at h1
      apply hab
      ext <;> linarith
    rw [Measure.prod_apply_symm hs_meas]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hs_meas) |>.mpr ?_
    refine ae_of_all _ fun y => ?_
    let x₀ : ℝ := a.1 + (b.1 - a.1) * (y - a.2) / (b.2 - a.2)
    have hslice : (fun x => (x, y)) ⁻¹' s = {x₀} := by
      ext x
      simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, det2, x₀]
      constructor
      · intro h
        have h' : (b.2 - a.2) * (x - a.1) = (b.1 - a.1) * (y - a.2) := by
          simp only [Prod.fst_sub, Prod.snd_sub] at h
          linarith
        have hdiv : x - a.1 = (b.1 - a.1) * (y - a.2) / (b.2 - a.2) :=
          eq_div_of_mul_eq h2 (by rw [mul_comm]; exact h')
        linarith
      · intro hx
        rw [hx]
        simp only [Prod.fst_sub, Prod.snd_sub]
        field_simp [h2]
        ring
    change (gaussianReal 0 1) ((fun x => (x, y)) ⁻¹' s) = 0
    rw [hslice, measure_singleton]

private lemma pi_gaussian_pair_eq_zero {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (ν : Measure α) [IsProbabilityMeasure ν] (hnoatom : ∀ x : α, ν {x} = 0)
    {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin (n + 1) => ν)) { p | p i = p j } = 0 := by
  let μ' : Measure (Fin n → α) := Measure.pi (fun _ => ν)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i
  obtain ⟨j', hj'⟩ : ∃ j' : Fin n, i.succAbove j' = j := Fin.exists_succAbove_eq hij.symm
  let s : Set (α × (Fin n → α)) := { xq | xq.1 = xq.2 j' }
  have hs_eq : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i ⁻¹' s =
      { p | p i = p j } := by
    ext p
    simp [s, Fin.removeNth, hj']
  have hs_meas : MeasurableSet s :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
  rw [← hs_eq, hmp.measure_preimage hs_meas.nullMeasurableSet, Measure.prod_apply_symm hs_meas]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hs_meas) |>.mpr ?_
  refine ae_of_all _ fun q => ?_
  have hslice : (fun x => (x, q)) ⁻¹' s = {q j'} := by ext x; simp [s]
  change ν ((fun x => (x, q)) ⁻¹' s) = 0
  rw [hslice, hnoatom]

private lemma inGenPos_ae {n : ℕ} (hn : 2 ≤ n) :
    let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ => ν)
    ∀ᵐ p ∂μ, InGenPos p := by
  intro ν μ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hnoatom : ∀ z : ℝ × ℝ, ν {z} = 0 := nu_singleton_zero 1 one_ne_zero
  have hpair : ∀ i j : Fin (m + 1), i ≠ j → ∀ᵐ p ∂μ, p i ≠ p j := by
    intro i j hij
    exact ae_iff.mpr (by simpa using pi_gaussian_pair_eq_zero ν hnoatom hij)
  have hcol : ∀ i j k : Fin (m + 1), i ≠ j → i ≠ k → j ≠ k →
      ∀ᵐ p ∂μ, det2 (p j - p i) (p k - p i) ≠ 0 := by
    intro i j k hij hik hjk
    rw [ae_iff]
    simp only [not_not]
    let μ' : Measure (Fin m → ℝ × ℝ) := Measure.pi (fun _ => ν)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) k
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hik
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hjk
    have hij' : i' ≠ j' := fun h => hij (by rw [← hi', ← hj', h])
    let s : Set ((ℝ × ℝ) × (Fin m → ℝ × ℝ)) :=
      { xq | det2 (xq.2 j' - xq.2 i') (xq.1 - xq.2 i') = 0 }
    have hs_eq : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) k ⁻¹' s =
        { p | det2 (p j - p i) (p k - p i) = 0 } := by
      ext p; simp [s, Fin.removeNth, hi', hj']
    have hs_meas : MeasurableSet s := by
      refine measurableSet_eq_fun ?_ measurable_const
      have hfst : Measurable fun xq : (ℝ × ℝ) × (Fin m → ℝ × ℝ) => xq.1 := measurable_fst
      have hi_m : Measurable fun xq : (ℝ × ℝ) × (Fin m → ℝ × ℝ) => xq.2 i' :=
        (measurable_pi_apply i').comp measurable_snd
      have hj_m : Measurable fun xq : (ℝ × ℝ) × (Fin m → ℝ × ℝ) => xq.2 j' :=
        (measurable_pi_apply j').comp measurable_snd
      dsimp [det2]
      fun_prop
    rw [← hs_eq, hmp.measure_preimage hs_meas.nullMeasurableSet, Measure.prod_apply_symm hs_meas]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hs_meas) |>.mpr ?_
    have hae : ∀ᵐ q ∂μ', q i' ≠ q j' :=
      ae_iff.mpr (by
        simp only [not_not]
        rcases eq_or_ne m 0 with rfl | hm0
        · exact Fin.elim0 i'
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          exact pi_gaussian_pair_eq_zero ν hnoatom hij')
    filter_upwards [hae] with q hq
    have hslice : (fun x => (x, q)) ⁻¹' s = { x | det2 (q j' - q i') (x - q i') = 0 } := by
      ext x; simp [s]
    rw [hslice]
    exact nu_line_zero (q i') (q j') hq
  rw [ae_iff]
  have hsub : { p : Fin (m + 1) → ℝ × ℝ | ¬ InGenPos p } ⊆
      (⋃ i : Fin (m + 1), ⋃ j : Fin (m + 1), ⋃ (_ : i ≠ j), { p | p i = p j }) ∪
      (⋃ i : Fin (m + 1), ⋃ j : Fin (m + 1), ⋃ k : Fin (m + 1),
        ⋃ (_ : i ≠ j), ⋃ (_ : i ≠ k), ⋃ (_ : j ≠ k),
          { p | det2 (p j - p i) (p k - p i) = 0 }) := by
    intro p hp
    simp only [InGenPos, not_and, not_forall, not_not] at hp
    by_cases h1 : ∀ i j, i ≠ j → p i ≠ p j
    · right
      obtain ⟨i, j, k, hij, hik, hjk, hdet⟩ := hp h1
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨i, j, k, hij, hik, hjk, hdet⟩
    · left
      push Not at h1
      obtain ⟨i, j, hij, heq⟩ := h1
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨i, j, hij, heq⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    simpa [ae_iff] using hpair i j hij
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun k => measure_iUnion_null fun hij =>
      measure_iUnion_null fun hik => measure_iUnion_null fun hjk => ?_
    simpa [ae_iff] using hcol i j k hij hik hjk

private lemma prod_gaussianReal_withDensity (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).prod (gaussianReal 0 v) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p : ℝ × ℝ => gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2) := by
  rw [gaussianReal_of_var_ne_zero 0 hv, prod_withDensity (measurable_gaussianPDF 0 v)
    (measurable_gaussianPDF 0 v)]
  rfl

private lemma map_linearEquiv_withDensity {f : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    {c : ℝ≥0∞} (hc : (volume : Measure (ℝ × ℝ)).map f = c • volume)
    {g₁ g₂ : (ℝ × ℝ) → ℝ≥0∞} (hg₁ : Measurable g₁)
    (h_eq : ∀ y : ℝ × ℝ, c * g₁ (f.symm y) = g₂ y) :
    ((volume : Measure (ℝ × ℝ)).withDensity g₁).map f =
      (volume : Measure (ℝ × ℝ)).withDensity g₂ := by
  ext s hs
  rw [Measure.map_apply f.continuous.measurable hs,
    withDensity_apply g₁ (f.continuous.measurable hs),
    withDensity_apply g₂ hs]
  have h1 : ∫⁻ x in f ⁻¹' s, g₁ x ∂volume =
      ∫⁻ y in s, g₁ (f.symm y) ∂(c • volume) := by
    rw [← lintegral_indicator (f.continuous.measurable hs) g₁]
    have hind : (f ⁻¹' s).indicator g₁ = (s.indicator (fun y => g₁ (f.symm y))) ∘ f := by
      ext x
      by_cases hx : f x ∈ s <;> simp [hx]
    rw [hind]
    have hlm := lintegral_map (Measurable.indicator (hg₁.comp f.symm.continuous.measurable) hs)
      f.continuous.measurable (μ := (volume : Measure (ℝ × ℝ)))
    change ∫⁻ y, (s.indicator (fun y => g₁ (f.symm y))) y ∂(Measure.map f volume) =
      ∫⁻ x, (s.indicator (fun y => g₁ (f.symm y))) (f x) ∂volume at hlm
    dsimp only [Function.comp_def]
    rw [← hlm, hc, lintegral_indicator hs]
  rw [h1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop : Measurable fun y => g₁ (f.symm y))]
  refine setLIntegral_congr_fun hs fun y _ => h_eq y

private lemma prod_gaussianReal_map_ortho (v : ℝ≥0) (hv : v ≠ 0) {u₁ u₂ : ℝ}
    (hu : u₁ ^ 2 + u₂ ^ 2 = 1) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun z : ℝ × ℝ => u₁ * z.1 + u₂ * z.2) =
      gaussianReal 0 v := by
  let Rlin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![u₁, u₂; -u₂, u₁]
  have hR_apply : ∀ z : ℝ × ℝ, Rlin z = (u₁ * z.1 + u₂ * z.2, -u₂ * z.1 + u₁ * z.2) := by
    intro z
    ext <;> simp [Rlin, Matrix.toLin_finTwoProd_apply]
  have hdet : LinearMap.det Rlin = 1 := by
    rw [LinearMap.det_toLin]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_neg, sub_neg_eq_add]
    linarith [show u₁ * u₁ + u₂ * u₂ = u₁ ^ 2 + u₂ ^ 2 by ring]
  have hR_vol : (volume : Measure (ℝ × ℝ)).map Rlin = (1 : ℝ≥0∞) • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (ℝ × ℝ))) (by rw [hdet]; exact one_ne_zero)
    rw [hdet] at h
    simpa using h
  let R : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { Rlin with
        invFun := fun z => (u₁ * z.1 - u₂ * z.2, u₂ * z.1 + u₁ * z.2)
        left_inv := fun z => by
          change (fun z : ℝ × ℝ => (u₁ * z.1 - u₂ * z.2, u₂ * z.1 + u₁ * z.2)) (Rlin z) = z
          rw [hR_apply]
          ext <;> dsimp
          · linear_combination z.1 * hu
          · linear_combination z.2 * hu
        right_inv := fun z => by
          change Rlin (u₁ * z.1 - u₂ * z.2, u₂ * z.1 + u₁ * z.2) = z
          rw [hR_apply]
          ext <;> dsimp
          · linear_combination z.1 * hu
          · linear_combination z.2 * hu }
  have hR_map : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map R =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
    rw [prod_gaussianReal_withDensity v hv]
    refine map_linearEquiv_withDensity
      (by change (volume : Measure (ℝ × ℝ)).map Rlin = _; exact hR_vol)
      ((measurable_gaussianPDF 0 v).comp measurable_fst |>.mul
        ((measurable_gaussianPDF 0 v).comp measurable_snd)) fun y => ?_
    simp only [one_mul, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal, R]
    have hsq : (u₁ * y.1 - u₂ * y.2 - 0) ^ 2 + (u₂ * y.1 + u₁ * y.2 - 0) ^ 2 =
        (y.1 - 0) ^ 2 + (y.2 - 0) ^ 2 := by
      linear_combination (y.1 ^ 2 + y.2 ^ 2) * hu
    have h1 : rexp (-(u₁ * y.1 - u₂ * y.2 - 0) ^ 2 / (2 * v)) *
        rexp (-(u₂ * y.1 + u₁ * y.2 - 0) ^ 2 / (2 * v)) =
        rexp (-((y.1 - 0) ^ 2 + (y.2 - 0) ^ 2) / (2 * v)) := by
      rw [← Real.exp_add]
      congr 1
      linear_combination -hsq / (2 * v)
    have h2 : rexp (-(y.1 - 0) ^ 2 / (2 * v)) * rexp (-(y.2 - 0) ^ 2 / (2 * v)) =
        rexp (-((y.1 - 0) ^ 2 + (y.2 - 0) ^ 2) / (2 * v)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (√(2 * π * v))⁻¹ * rexp (-(u₁ * y.1 - u₂ * y.2 - 0) ^ 2 / (2 * v)) *
          ((√(2 * π * v))⁻¹ * rexp (-(u₂ * y.1 + u₁ * y.2 - 0) ^ 2 / (2 * v)))
          = ((√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹) *
            (rexp (-(u₁ * y.1 - u₂ * y.2 - 0) ^ 2 / (2 * v)) *
              rexp (-(u₂ * y.1 + u₁ * y.2 - 0) ^ 2 / (2 * v))) := by ring
      _ = ((√(2 * π * v))⁻¹ * (√(2 * π * v))⁻¹) *
            (rexp (-(y.1 - 0) ^ 2 / (2 * v)) * rexp (-(y.2 - 0) ^ 2 / (2 * v))) := by
          rw [h1, ← h2]
      _ = (√(2 * π * v))⁻¹ * rexp (-(y.1 - 0) ^ 2 / (2 * v)) *
            ((√(2 * π * v))⁻¹ * rexp (-(y.2 - 0) ^ 2 / (2 * v))) := by ring
  have hcomp : (fun z : ℝ × ℝ => u₁ * z.1 + u₂ * z.2) = Prod.fst ∘ R := by
    ext z
    exact (congrArg Prod.fst (hR_apply z)).symm
  rw [hcomp, ← Measure.map_map measurable_fst R.continuous.measurable, hR_map]
  change Measure.fst ((gaussianReal 0 v).prod (gaussianReal 0 v)) = gaussianReal 0 v
  exact Measure.fst_prod

private lemma prod_gaussianReal_map_mid_diff :
    let ν₁ : Measure ℝ := gaussianReal 0 1
    let νh : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
    (ν₁.prod ν₁).map (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.2 - p.1) / 2)) = νh.prod νh := by
  intro ν₁ νh
  let Tlin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      !![(1 / 2 : ℝ), 1 / 2; -1 / 2, 1 / 2]
  have hT_apply : ∀ z : ℝ × ℝ, Tlin z = ((z.1 + z.2) / 2, (z.2 - z.1) / 2) := by
    intro z
    dsimp [Tlin]
    rw [Matrix.toLin_finTwoProd_apply]
    ext <;> simp <;> ring
  have hdet : LinearMap.det Tlin = 1 / 2 := by
    rw [LinearMap.det_toLin]
    simp [Matrix.det_fin_two]
    norm_num
  have hT_vol : (volume : Measure (ℝ × ℝ)).map Tlin = (2 : ℝ≥0∞) • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (ℝ × ℝ))) (by rw [hdet]; norm_num)
    rw [hdet] at h
    norm_num at h
    exact h
  let T : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { Tlin with
        invFun := fun z => (z.1 - z.2, z.1 + z.2)
        left_inv := fun z => by
          change (fun z : ℝ × ℝ => (z.1 - z.2, z.1 + z.2)) (Tlin z) = z
          rw [hT_apply]; ext <;> dsimp <;> ring
        right_inv := fun z => by
          change Tlin (z.1 - z.2, z.1 + z.2) = z
          rw [hT_apply]; ext <;> dsimp <;> ring }
  have hT_eq : (fun p : ℝ × ℝ => ((p.1 + p.2) / 2, (p.2 - p.1) / 2)) = T := by
    ext p
    · exact (congrArg Prod.fst (hT_apply p)).symm
    · exact (congrArg Prod.snd (hT_apply p)).symm
  rw [hT_eq]
  have hv_half : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [prod_gaussianReal_withDensity 1 one_ne_zero, prod_gaussianReal_withDensity (1 / 2) hv_half]
  refine map_linearEquiv_withDensity
    (by change (volume : Measure (ℝ × ℝ)).map Tlin = _; exact hT_vol)
    ((measurable_gaussianPDF 0 1).comp measurable_fst |>.mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)) fun y => ?_
  simp only [gaussianPDF, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, T, NNReal.coe_one,
    NNReal.coe_div, NNReal.coe_ofNat, mul_one, sub_zero]
  have hsqrt : (√(2 * π * (1 / 2 : ℝ)))⁻¹ = √2 * (√(2 * π))⁻¹ := by
    have hpi : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [hpi, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π, mul_inv_rev]
    have h2ne : √2 ≠ 0 := by positivity
    field_simp [h2ne]
  have hexp1 : rexp (-(y.1 - y.2) ^ 2 / 2) * rexp (-(y.1 + y.2) ^ 2 / 2) =
      rexp (-y.1 ^ 2 - y.2 ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : rexp (-y.1 ^ 2 / (2 * (1 / 2 : ℝ))) * rexp (-y.2 ^ 2 / (2 * (1 / 2 : ℝ))) =
      rexp (-y.1 ^ 2 - y.2 ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    2 * ((√(2 * π))⁻¹ * rexp (-(y.1 - y.2) ^ 2 / 2) *
        ((√(2 * π))⁻¹ * rexp (-(y.1 + y.2) ^ 2 / 2)))
        = 2 * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
          (rexp (-(y.1 - y.2) ^ 2 / 2) * rexp (-(y.1 + y.2) ^ 2 / 2)) := by ring
    _ = (√2 * √2) * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * rexp (-y.1 ^ 2 - y.2 ^ 2) := by
        rw [hexp1, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (√2 * (√(2 * π))⁻¹) * (√2 * (√(2 * π))⁻¹) *
          (rexp (-y.1 ^ 2 / (2 * (1 / 2 : ℝ))) * rexp (-y.2 ^ 2 / (2 * (1 / 2 : ℝ)))) := by
        rw [hexp2]; ring
    _ = (√(2 * π * (1 / 2 : ℝ)))⁻¹ * rexp (-y.1 ^ 2 / (2 * (1 / 2 : ℝ))) *
          ((√(2 * π * (1 / 2 : ℝ)))⁻¹ * rexp (-y.2 ^ 2 / (2 * (1 / 2 : ℝ)))) := by
        rw [hsqrt]; ring

private lemma integral_isLeftEdge_perm {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ => ν)
    (∫ p : Fin n → ℝ × ℝ, by classical exact if isLeftEdge p i j then (1 : ℝ) else 0 ∂μ) =
    (∫ p : Fin n → ℝ × ℝ, by classical exact if isLeftEdge p ⟨0, by omega⟩ ⟨1, by omega⟩ then (1 : ℝ) else 0 ∂μ) := by
  classical
  intro ν μ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let σ1 : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  let j' : Fin n := σ1.symm j
  have hj'0 : j' ≠ i₀ := by
    intro h
    apply hij
    have : σ1 j' = σ1 i₀ := congrArg σ1 h
    simpa [j', σ1] using this.symm
  let σ : Equiv.Perm (Fin n) := σ1 * Equiv.swap i₁ j'
  have hσ0 : σ i₀ = i := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi01 hj'0.symm, σ1]
  have hσ1 : σ i₁ = j := by
    simp [σ, Equiv.Perm.mul_apply, j', σ1]
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => ν) σ.symm
  have hiff : ∀ p : Fin n → ℝ × ℝ,
      isLeftEdge (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) σ.symm p) i₀ i₁ ↔
      isLeftEdge p i j := by
    intro p
    have happ : ∀ k, MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) σ.symm p k = p (σ k) := by
      intro k
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp only [isLeftEdge, happ, hσ0, hσ1]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨hij, fun k hki hkj => ?_⟩
      have hk := h (σ.symm k) (fun hk0 => hki (by rw [← hσ0, ← hk0, σ.apply_symm_apply]))
        (fun hk1 => hkj (by rw [← hσ1, ← hk1, σ.apply_symm_apply]))
      simpa [σ.apply_symm_apply] using hk
    · rintro ⟨_, h⟩
      refine ⟨hi01, fun k hk0 hk1 => ?_⟩
      exact h (σ k) (fun hk => hk0 (σ.injective (by rw [hk, hσ0])))
        (fun hk => hk1 (σ.injective (by rw [hk, hσ1])))
  rw [← hmp.integral_comp' (g := fun p => if isLeftEdge p i₀ i₁ then (1 : ℝ) else 0)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [hiff p]

private lemma gaussian_Ioi_eq_Iic_neg (y : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi y) = (gaussianReal 0 1).real (Set.Iic (-y)) := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  have h1 : (gaussianReal 0 1) (Set.Ioi y) = (gaussianReal 0 1) (Set.Iio (-y)) := by
    have hpre : Neg.neg ⁻¹' Set.Iio (-y) = Set.Ioi y := by ext z; simp
    rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Iio, gaussianReal_map_neg,
      neg_zero]
  have h2 : (gaussianReal 0 1) (Set.Iio (-y)) = (gaussianReal 0 1) (Set.Iic (-y)) := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
      (measurableSet_singleton _), measure_singleton, add_zero]
  simp [Measure.real, h1, h2]

private lemma gaussian_Iio_eq_Iic (y : ℝ) :
    (gaussianReal 0 1).real (Set.Iio y) = (gaussianReal 0 1).real (Set.Iic y) := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  have h2 : (gaussianReal 0 1) (Set.Iio y) = (gaussianReal 0 1) (Set.Iic y) := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
      (measurableSet_singleton _), measure_singleton, add_zero]
  simp [Measure.real, h2]

private lemma prod_swap_mid_mp {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] [SigmaFinite μd] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  refine ⟨by fun_prop, ?_⟩
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.prod hs ht)]
  let pre : Set ((α × β) × (γ × δ)) :=
    (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (s ×ˢ t)
  have hpre_meas : MeasurableSet pre := (MeasurableSet.prod hs ht).preimage (by fun_prop)
  rw [Measure.prod_apply hpre_meas]
  have h_in : (fun ab : α × β => (μc.prod μd) (Prod.mk ab ⁻¹' pre)) =
      fun ab => μc (Prod.mk ab.1 ⁻¹' s) * μd (Prod.mk ab.2 ⁻¹' t) := by
    ext ab
    have hset : Prod.mk ab ⁻¹' pre = (Prod.mk ab.1 ⁻¹' s) ×ˢ (Prod.mk ab.2 ⁻¹' t) := by
      ext cd; simp [pre]
    rw [hset, Measure.prod_prod]
  rw [h_in, lintegral_prod_mul (f := fun a => μc (Prod.mk a ⁻¹' s))
    (g := fun b => μd (Prod.mk b ⁻¹' t)) (measurable_measure_prodMk_left hs).aemeasurable
    (measurable_measure_prodMk_left ht).aemeasurable, ← Measure.prod_apply hs, ← Measure.prod_apply ht]

private lemma prob_isLeftEdge_01 (m : ℕ) :
    let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let μ : Measure (Fin (m + 2) → ℝ × ℝ) := Measure.pi (fun _ => ν)
    let φ : ℝ → ℝ := gaussianPDFReal 0 1
    let Φ : ℝ → ℝ := fun y => (gaussianReal 0 1).real (Set.Iic y)
    (∫ p : Fin (m + 2) → ℝ × ℝ,
      by classical exact if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ) =
    2 * √π * ∫ y : ℝ, φ y ^ 2 * Φ y ^ m := by
  classical
  intro ν μ φ Φ
  let μ1 : Measure (Fin (m + 1) → ℝ × ℝ) := Measure.pi (fun _ => ν)
  let μm : Measure (Fin m → ℝ × ℝ) := Measure.pi (fun _ => ν)
  have hmp0 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => ν) 0
  have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ × ℝ) 0
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) 0
  let e01 : (Fin (m + 2) → ℝ × ℝ) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) :=
    e0.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e1).trans
      MeasurableEquiv.prodAssoc.symm)
  have hmp01 : MeasurePreserving e01 μ ((ν.prod ν).prod μm) := by
    have hmp_mid : MeasurePreserving ((MeasurableEquiv.refl (ℝ × ℝ)).prodCongr e1)
        (ν.prod μ1) (ν.prod (ν.prod μm)) :=
      (MeasurePreserving.id ν).prod hmp1
    exact (hmp0.trans hmp_mid).trans (measurePreserving_prodAssoc ν ν μm).symm
  have he01_iff : ∀ p : Fin (m + 2) → ℝ × ℝ,
      isLeftEdge p 0 1 ↔
      ∀ k : Fin m, 0 < det2 ((e01 p).1.2 - (e01 p).1.1) ((e01 p).2 k - (e01 p).1.1) := by
    intro p
    have hp0 : (e01 p).1.1 = p 0 := rfl
    have hp1 : (e01 p).1.2 = p 1 := rfl
    have hpk : ∀ k : Fin m, (e01 p).2 k = p k.succ.succ := fun k => rfl
    rw [hp0, hp1]
    simp_rw [hpk]
    constructor
    · rintro ⟨_, h⟩ k
      exact h k.succ.succ (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
    · intro h
      refine ⟨by simp, fun k hk0 hk1 => ?_⟩
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk0
      obtain ⟨k'', rfl⟩ := Fin.exists_succ_eq.mpr (fun hk => hk1 (congrArg Fin.succ hk))
      exact h k''
  let G : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) → ℝ := fun x =>
    if ∀ k : Fin m, 0 < det2 (x.1.2 - x.1.1) (x.2 k - x.1.1) then 1 else 0
  have hG_int : Integrable G ((ν.prod ν).prod μm) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
    · have hs : MeasurableSet { x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) |
          ∀ k : Fin m, 0 < det2 (x.1.2 - x.1.1) (x.2 k - x.1.1) } := by
        rw [show { x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) |
            ∀ k : Fin m, 0 < det2 (x.1.2 - x.1.1) (x.2 k - x.1.1) } =
            ⋂ k : Fin m, { x | 0 < det2 (x.1.2 - x.1.1) (x.2 k - x.1.1) } by ext; simp]
        refine MeasurableSet.iInter fun k => measurableSet_lt measurable_const ?_
        have h1 : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) => x.1.1 :=
          measurable_fst.comp measurable_fst
        have h2 : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) => x.1.2 :=
          measurable_snd.comp measurable_fst
        have h3 : Measurable fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin m → ℝ × ℝ) => x.2 k :=
          (measurable_pi_apply k).comp measurable_snd
        dsimp [det2]
        fun_prop
      exact (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable
    · dsimp [G]; split_ifs <;> norm_num
  have hint_01 :
      (∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ) =
      ∫ pp : (ℝ × ℝ) × (ℝ × ℝ),
        (∫ q : Fin m → ℝ × ℝ,
          (if ∀ k : Fin m, 0 < det2 (pp.2 - pp.1) (q k - pp.1) then (1 : ℝ) else 0) ∂μm)
          ∂(ν.prod ν) := by
    have hcongr : (fun p : Fin (m + 2) → ℝ × ℝ => if isLeftEdge p 0 1 then (1 : ℝ) else 0) =
        G ∘ e01 := by
      ext p; simp [G, he01_iff p]
    rw [hcongr]
    change ∫ p : Fin (m + 2) → ℝ × ℝ, G (e01 p) ∂μ = _
    rw [hmp01.integral_comp' (g := G), integral_prod G hG_int]
  rw [hint_01]
  let innerFn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pp =>
    let h : ℝ × ℝ := ((pp.2.1 - pp.1.1) / 2, (pp.2.2 - pp.1.2) / 2)
    let m₀ : ℝ × ℝ := ((pp.1.1 + pp.2.1) / 2, (pp.1.2 + pp.2.2) / 2)
    let r : ℝ := √(h.1 ^ 2 + h.2 ^ 2)
    Φ (- ((-h.2 / r) * m₀.1 + (h.1 / r) * m₀.2)) ^ m
  have hinner_eq : ∀ pp : (ℝ × ℝ) × (ℝ × ℝ), pp.1 ≠ pp.2 →
      (∫ q : Fin m → ℝ × ℝ,
        (if ∀ k : Fin m, 0 < det2 (pp.2 - pp.1) (q k - pp.1) then (1 : ℝ) else 0) ∂μm) =
      innerFn pp := by
    intro pp hne
    let h : ℝ × ℝ := ((pp.2.1 - pp.1.1) / 2, (pp.2.2 - pp.1.2) / 2)
    let m₀ : ℝ × ℝ := ((pp.1.1 + pp.2.1) / 2, (pp.1.2 + pp.2.2) / 2)
    let r : ℝ := √(h.1 ^ 2 + h.2 ^ 2)
    have hh_pos : 0 < h.1 ^ 2 + h.2 ^ 2 := by
      by_contra hle
      have h1 : h.1 = 0 := by nlinarith
      have h2 : h.2 = 0 := by nlinarith
      dsimp [h] at h1 h2
      apply hne
      ext <;> linarith
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hh_pos
    let u₁ : ℝ := -h.2 / r
    let u₂ : ℝ := h.1 / r
    have hu : u₁ ^ 2 + u₂ ^ 2 = 1 := by
      dsimp [u₁, u₂]
      rw [div_pow, div_pow, ← add_div]
      dsimp [r]
      rw [Real.sq_sqrt hh_pos.le]
      have : (-h.2) ^ 2 + h.1 ^ 2 = h.1 ^ 2 + h.2 ^ 2 := by ring
      rw [this, div_self hh_pos.ne']
    let y₀ : ℝ := u₁ * m₀.1 + u₂ * m₀.2
    let A : Set (ℝ × ℝ) := { z : ℝ × ℝ | y₀ < u₁ * z.1 + u₂ * z.2 }
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd))
    have hiff_q : ∀ q : Fin m → ℝ × ℝ,
        (∀ k : Fin m, 0 < det2 (pp.2 - pp.1) (q k - pp.1)) ↔ q ∈ Set.pi Set.univ (fun _ => A) := by
      intro q
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, A, Set.mem_ofPred_eq, y₀]
      refine forall_congr' fun k => ?_
      have hdet_eq : det2 (pp.2 - pp.1) (q k - pp.1) =
          2 * r * (u₁ * (q k).1 + u₂ * (q k).2 - (u₁ * m₀.1 + u₂ * m₀.2)) := by
        rw [det2_sub_eq]
        dsimp [u₁, u₂, h, m₀]
        field_simp [hr_pos.ne']
        ring
      rw [hdet_eq]
      constructor
      · intro hpos
        have := (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * r)).mp hpos
        linarith
      · intro hlt
        exact mul_pos (by positivity) (by linarith)
    have hset_eq : (fun q : Fin m → ℝ × ℝ =>
        if ∀ k : Fin m, 0 < det2 (pp.2 - pp.1) (q k - pp.1) then (1 : ℝ) else 0) =
        (Set.pi Set.univ (fun _ => A)).indicator (fun _ => (1 : ℝ)) := by
      ext q
      by_cases hq : q ∈ Set.pi Set.univ (fun _ => A)
      · have hq' := (hiff_q q).mpr hq
        simp [hq, hq']
      · have hq' : ¬ ∀ k : Fin m, 0 < det2 (pp.2 - pp.1) (q k - pp.1) := fun h => hq ((hiff_q q).mp h)
        simp [hq, hq']
    rw [hset_eq, integral_indicator (MeasurableSet.univ_pi fun _ => hA_meas), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    have hνA : (ν A).toReal = Φ (-y₀) := by
      have hpre : (fun z : ℝ × ℝ => u₁ * z.1 + u₂ * z.2) ⁻¹' Set.Ioi y₀ = A := rfl
      rw [← hpre, ← Measure.map_apply (by fun_prop) measurableSet_Ioi,
        prod_gaussianReal_map_ortho 1 one_ne_zero hu]
      exact gaussian_Ioi_eq_Iic_neg y₀
    rw [hνA]
  have hae_pp : ∀ᵐ pp ∂(ν.prod ν), pp.1 ≠ pp.2 := by
    rw [ae_iff]
    simp only [not_not]
    have hs : MeasurableSet { pp : (ℝ × ℝ) × (ℝ × ℝ) | pp.1 = pp.2 } :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply hs]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hs) |>.mpr ?_
    refine ae_of_all _ fun p₀ => ?_
    have hslice : Prod.mk p₀ ⁻¹' { pp : (ℝ × ℝ) × (ℝ × ℝ) | pp.1 = pp.2 } = {p₀} := by
      ext p₁; simp [eq_comm]
    change ν (Prod.mk p₀ ⁻¹' { pp : (ℝ × ℝ) × (ℝ × ℝ) | pp.1 = pp.2 }) = 0
    rw [hslice]
    exact nu_singleton_zero 1 one_ne_zero p₀
  have hcongr_pp : (fun pp : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ q : Fin m → ℝ × ℝ,
        (if ∀ k : Fin m, 0 < det2 (pp.2 - pp.1) (q k - pp.1) then (1 : ℝ) else 0) ∂μm) =ᵐ[ν.prod ν]
      innerFn := by
    filter_upwards [hae_pp] with pp hpp
    exact hinner_eq pp hpp
  rw [integral_congr_ae hcongr_pp]
  -- Now transform (p₀, p₁) ~ ν.prod ν to (m₀, h) ~ νh2.prod νh2
  let ν₁ : Measure ℝ := gaussianReal 0 1
  let νh : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  let νh2 : Measure (ℝ × ℝ) := νh.prod νh
  have hv_half : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  let Ψ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun pp =>
    (((pp.1.1 + pp.2.1) / 2, (pp.1.2 + pp.2.2) / 2),
     ((pp.2.1 - pp.1.1) / 2, (pp.2.2 - pp.1.2) / 2))
  have hΨ_mp : MeasurePreserving Ψ (ν.prod ν) (νh2.prod νh2) := by
    let T : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
    have hT_mp : MeasurePreserving T (ν₁.prod ν₁) (νh.prod νh) :=
      ⟨by dsimp [T]; fun_prop, prod_gaussianReal_map_mid_diff⟩
    have h1 := prod_swap_mid_mp ν₁ ν₁ ν₁ ν₁
    have h2 := hT_mp.prod hT_mp
    have h3 := prod_swap_mid_mp νh νh νh νh
    have hcomp : Ψ = (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ∘
        (Prod.map T T) ∘
        (fun pp : (ℝ × ℝ) × (ℝ × ℝ) => ((pp.1.1, pp.2.1), (pp.1.2, pp.2.2))) := by
      ext pp <;> rfl
    rw [hcomp]
    exact (h3.comp h2).comp h1
  let fn_mh : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun mh =>
    let r : ℝ := √(mh.2.1 ^ 2 + mh.2.2 ^ 2)
    Φ (- ((-mh.2.2 / r) * mh.1.1 + (mh.2.1 / r) * mh.1.2)) ^ m
  have hinner_eq_Ψ : innerFn = fn_mh ∘ Ψ := by
    ext pp; rfl
  have hΦ_meas : Measurable Φ := by
    have hΦ_mono : Monotone Φ := fun a b hab =>
      measureReal_mono (Set.Iic_subset_Iic.mpr hab)
    exact hΦ_mono.measurable
  have hfn_int : Integrable fn_mh (νh2.prod νh2) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun mh => ?_)
    · have h1 : Measurable fun mh : (ℝ × ℝ) × (ℝ × ℝ) =>
          -((-mh.2.2 / √(mh.2.1 ^ 2 + mh.2.2 ^ 2)) * mh.1.1 +
            (mh.2.1 / √(mh.2.1 ^ 2 + mh.2.2 ^ 2)) * mh.1.2) := by
        fun_prop
      exact ((hΦ_meas.comp h1).pow_const m).aestronglyMeasurable
    · dsimp [fn_mh, Φ]
      rw [abs_of_nonneg (pow_nonneg measureReal_nonneg _)]
      exact pow_le_one₀ measureReal_nonneg measureReal_le_one
  rw [hinner_eq_Ψ]
  change ∫ pp : (ℝ × ℝ) × (ℝ × ℝ), fn_mh (Ψ pp) ∂(ν.prod ν) = _
  have h_eq_map : (∫ pp : (ℝ × ℝ) × (ℝ × ℝ), fn_mh (Ψ pp) ∂(ν.prod ν)) =
      ∫ mh : (ℝ × ℝ) × (ℝ × ℝ), fn_mh mh ∂(νh2.prod νh2) := by
    have h1 := integral_map (μ := ν.prod ν) hΨ_mp.measurable.aemeasurable
      (hΨ_mp.map_eq.symm ▸ hfn_int.aestronglyMeasurable)
    rw [hΨ_mp.map_eq] at h1
    exact h1.symm
  rw [h_eq_map, integral_prod_symm fn_mh hfn_int]
  have hae_h : ∀ᵐ h ∂νh2, h ≠ (0 : ℝ × ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    exact nu_singleton_zero (1 / 2 : ℝ≥0) hv_half 0
  have h_out : (fun h : ℝ × ℝ => ∫ m₀ : ℝ × ℝ, fn_mh (m₀, h) ∂νh2) =ᵐ[νh2]
      fun _ => ∫ y : ℝ, Φ (-y) ^ m ∂νh := by
    filter_upwards [hae_h] with h hh
    have hh_pos : 0 < h.1 ^ 2 + h.2 ^ 2 := by
      by_contra hle
      have h1 : h.1 = 0 := by nlinarith
      have h2 : h.2 = 0 := by nlinarith
      exact hh (Prod.ext h1 h2)
    let r : ℝ := √(h.1 ^ 2 + h.2 ^ 2)
    let u₁ : ℝ := -h.2 / r
    let u₂ : ℝ := h.1 / r
    have hu : u₁ ^ 2 + u₂ ^ 2 = 1 := by
      dsimp [u₁, u₂, r]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hh_pos.le]
      have : (-h.2) ^ 2 + h.1 ^ 2 = h.1 ^ 2 + h.2 ^ 2 := by ring
      rw [this, div_self hh_pos.ne']
    have hmap := prod_gaussianReal_map_ortho (1 / 2 : ℝ≥0) hv_half hu
    have h_g : ∀ m₀ : ℝ × ℝ, fn_mh (m₀, h) = (fun y : ℝ => Φ (-y) ^ m) (u₁ * m₀.1 + u₂ * m₀.2) :=
      fun _ => rfl
    simp_rw [h_g]
    have hmeas_neg : Measurable (fun y : ℝ => Φ (-y) ^ m) :=
      (hΦ_meas.comp measurable_neg).pow_const m
    have h1 := integral_map (μ := νh2)
      (by fun_prop : Measurable (fun m₀ : ℝ × ℝ => u₁ * m₀.1 + u₂ * m₀.2)).aemeasurable
      hmeas_neg.aestronglyMeasurable
    change ∫ m₀ : ℝ × ℝ, (fun y : ℝ => Φ (-y) ^ m) (u₁ * m₀.1 + u₂ * m₀.2) ∂νh2 = _
    rw [← h1, hmap]
  rw [integral_congr_ae h_out, integral_const, smul_eq_mul]
  have hprob : νh2.real Set.univ = 1 := by simp [Measure.real]
  rw [hprob, one_mul]
  have hneg_y : (∫ y : ℝ, Φ (-y) ^ m ∂νh) = ∫ y : ℝ, Φ y ^ m ∂νh := by
    have hmap_neg : Measure.map Neg.neg νh = νh := by rw [gaussianReal_map_neg, neg_zero]
    have h1 := integral_map (μ := νh) measurable_neg.aemeasurable
      (hΦ_meas.pow_const m).aestronglyMeasurable
    rw [hmap_neg] at h1
    exact h1.symm
  rw [hneg_y]
  dsimp [νh]
  rw [integral_gaussianReal_eq_integral_smul hv_half]
  rw [← integral_const_mul (2 * √π)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one,
    sub_zero]
  have hsqrt : (√(2 * π * (1 / 2 : ℝ)))⁻¹ = 2 * √π * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) := by
    have h1 : 2 * π * (1 / 2 : ℝ) = π := by ring
    rw [h1]
    have hpi_ne : √π ≠ 0 := by positivity
    have h2pi_ne : √(2 * π) ≠ 0 := by positivity
    field_simp [hpi_ne, h2pi_ne]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hexp : rexp (-y ^ 2 / (2 * (1 / 2 : ℝ))) = rexp (-y ^ 2 / 2) * rexp (-y ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsqrt, hexp]
  simp only [φ, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  ring

private lemma continuous_gaussianPDFReal_01 : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

private lemma ibp_gaussian (m : ℕ) :
    let φ : ℝ → ℝ := gaussianPDFReal 0 1
    let Φ : ℝ → ℝ := fun y => (gaussianReal 0 1).real (Set.Iic y)
    (m + 1 : ℝ) * (∫ y : ℝ, φ y ^ 2 * Φ y ^ m) =
      ∫ y : ℝ, y * Φ y ^ (m + 1) * φ y := by
  intro φ Φ
  have hφ_cont : Continuous φ := continuous_gaussianPDFReal_01
  have hΦ_eq : ∀ y : ℝ, Φ y = Φ 0 + ∫ t in (0 : ℝ)..y, φ t := by
    intro y
    have hset : ∀ a : ℝ, Φ a = ∫ t in Set.Iic a, φ t := fun a => by
      simp only [Φ, Measure.real_def]
      rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic a),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
    rw [hset y, hset 0]
    have hint := integrable_gaussianPDFReal 0 1
    rcases le_total 0 y with hy | hy
    · have hu : Set.Iic y = Set.Iic 0 ∪ Set.Ioc 0 y := by
        ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]; constructor <;> intro h
        · rcases le_or_gt t 0 with ht | ht <;> [exact Or.inl ht; exact Or.inr ⟨ht, h⟩]
        · rcases h with h | h <;> linarith
      rw [hu, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn, intervalIntegral.integral_of_le hy]
    · have hu : Set.Iic 0 = Set.Iic y ∪ Set.Ioc y 0 := by
        ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]; constructor <;> intro h
        · rcases le_or_gt t y with ht | ht <;> [exact Or.inl ht; exact Or.inr ⟨ht, h⟩]
        · rcases h with h | h <;> linarith
      rw [hu, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn, ← intervalIntegral.integral_of_le hy,
        intervalIntegral.integral_symm 0 y]
      ring
  have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ (φ y) y := by
    intro y
    have hd := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := y)
      (integrable_gaussianPDFReal 0 1).intervalIntegrable
      (hφ_cont.stronglyMeasurableAtFilter volume (nhds y)) hφ_cont.continuousAt
    have hc : HasDerivAt (fun t : ℝ => Φ 0 + ∫ s in (0 : ℝ)..t, φ s) (0 + φ y) y :=
      (hasDerivAt_const y (Φ 0)).add hd
    rw [zero_add] at hc
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall hΦ_eq)
  have hΦ_pow_deriv : ∀ y : ℝ, HasDerivAt (fun t => Φ t ^ (m + 1))
      ((m + 1 : ℝ) * Φ y ^ m * φ y) y := by
    intro y
    have h : HasDerivAt (fun t => Φ t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * Φ y ^ m * φ y) y :=
      (hΦ_deriv y).pow (m + 1)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (-y * φ y) y := by
    intro y
    have hd1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-y) y := by
      have h := ((hasDerivAt_pow 2 y).neg).div_const 2
      have heq : -(((2 : ℕ) : ℝ) * y ^ (2 - 1)) / 2 = -y := by simp; ring
      exact heq ▸ h
    have hd2 : HasDerivAt (fun t : ℝ => (√(2 * π * (1 : ℝ≥0)))⁻¹ * rexp (-t ^ 2 / (2 * (1 : ℝ≥0))))
        ((√(2 * π * (1 : ℝ≥0)))⁻¹ * (rexp (-y ^ 2 / (2 * (1 : ℝ≥0))) * (-y))) y := by
      simpa using hd1.exp.const_mul (√(2 * π * (1 : ℝ≥0)))⁻¹
    convert hd2 using 1
    · ext t; simp [φ, gaussianPDFReal, sub_zero]
    · simp [φ, gaussianPDFReal, sub_zero]; ring
  have hφ_int : Integrable φ := integrable_gaussianPDFReal 0 1
  have hφ2_int : Integrable (fun y => φ y ^ 2) := by
    have hbound : ∀ y : ℝ, ‖φ y ^ 2‖ ≤ (√(2 * π))⁻¹ * φ y := by
      intro y
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg _ _ _)
      dsimp [φ, gaussianPDFReal]
      simp only [mul_one, sub_zero]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
          (by norm_num)))
    exact (hφ_int.const_mul (√(2 * π))⁻¹).mono' (by fun_prop) (ae_of_all _ hbound)
  have hyφ_int : Integrable (fun y => y * φ y) := by
    have hid : Integrable id (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ (fun _ => gaussianPDF_lt_top))] at hid
    simpa [φ, toReal_gaussianPDF, smul_eq_mul, mul_comm] using hid
  have hΦ_meas : AEStronglyMeasurable Φ volume :=
    (continuous_iff_continuousAt.mpr (fun y => (hΦ_deriv y).continuousAt)).aestronglyMeasurable
  have hΦ_pow_meas : ∀ k : ℕ, AEStronglyMeasurable (fun y => Φ y ^ k) volume :=
    fun k => (hΦ_meas.pow k)
  have hΦ_bound : ∀ (k : ℕ) (y : ℝ), ‖Φ y ^ k‖ ≤ 1 := fun k y => by
    rw [Real.norm_of_nonneg (pow_nonneg measureReal_nonneg _)]
    exact pow_le_one₀ measureReal_nonneg measureReal_le_one
  have huv' : Integrable (fun y => φ y * ((m + 1 : ℝ) * Φ y ^ m * φ y)) := by
    have h1 : (fun y => φ y * ((m + 1 : ℝ) * Φ y ^ m * φ y)) =
        fun y => ((m + 1 : ℝ) * Φ y ^ m) * φ y ^ 2 := by ext y; ring
    rw [h1]
    exact hφ2_int.bdd_mul ((hΦ_pow_meas m).const_mul _)
      (ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hΦ_bound m y))
  have hu'v : Integrable (fun y => (-y * φ y) * Φ y ^ (m + 1)) := by
    have h1 : (fun y => (-y * φ y) * Φ y ^ (m + 1)) =
        fun y => (-Φ y ^ (m + 1)) * (y * φ y) := by ext y; ring
    rw [h1]
    exact hyφ_int.bdd_mul (hΦ_pow_meas (m + 1)).neg
      (ae_of_all _ fun y => by rw [norm_neg]; exact hΦ_bound (m + 1) y)
  have huv : Integrable (fun y => φ y * Φ y ^ (m + 1)) := by
    have h1 : (fun y => φ y * Φ y ^ (m + 1)) = fun y => Φ y ^ (m + 1) * φ y := by ext y; ring
    rw [h1]
    exact hφ_int.bdd_mul (hΦ_pow_meas (m + 1)) (ae_of_all _ (hΦ_bound (m + 1)))
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ => hφ_deriv y) (fun y _ => hΦ_pow_deriv y) huv' hu'v huv
  have hL : (m + 1 : ℝ) * (∫ y : ℝ, φ y ^ 2 * Φ y ^ m) =
      ∫ y : ℝ, φ y * ((m + 1 : ℝ) * Φ y ^ m * φ y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  have hR : - ∫ y : ℝ, (-y * φ y) * Φ y ^ (m + 1) =
      ∫ y : ℝ, y * Φ y ^ (m + 1) * φ y := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hL, hibp, hR]

private lemma integral_sup_gaussian (m : ℕ) :
    let μ₁ : Measure (Fin (m + 2) → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    let φ : ℝ → ℝ := gaussianPDFReal 0 1
    let Φ : ℝ → ℝ := fun y => (gaussianReal 0 1).real (Set.Iic y)
    (∫ Z : Fin (m + 2) → ℝ,
      (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Z) ∂μ₁) =
    (m + 2 : ℝ) * (m + 1 : ℝ) * ∫ y : ℝ, φ y ^ 2 * Φ y ^ m := by
  classical
  intro μ₁ φ Φ
  have hnoatom : ∀ x : ℝ, (gaussianReal 0 1) {x} = 0 := fun x => by
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
    exact measure_singleton x
  have hae_dist : ∀ᵐ Z ∂μ₁, ∀ i j : Fin (m + 2), i ≠ j → Z i ≠ Z j := by
    rw [ae_iff]
    have hsub : { Z : Fin (m + 2) → ℝ | ¬ ∀ i j, i ≠ j → Z i ≠ Z j } ⊆
        ⋃ i : Fin (m + 2), ⋃ j : Fin (m + 2), ⋃ (_ : i ≠ j), { Z | Z i = Z j } := by
      intro Z hZ
      push Not at hZ
      obtain ⟨i, j, hij, heq⟩ := hZ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨i, j, hij, heq⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i =>
      measure_iUnion_null fun j => measure_iUnion_null fun hij =>
        pi_gaussian_pair_eq_zero (gaussianReal 0 1) hnoatom hij)
  let term : Fin (m + 2) → (Fin (m + 2) → ℝ) → ℝ := fun i Z =>
    if ∀ j : Fin (m + 2), j ≠ i → Z j < Z i then Z i else 0
  have hsup_ae : (fun Z : Fin (m + 2) → ℝ =>
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Z) =ᵐ[μ₁]
      fun Z => ∑ i : Fin (m + 2), term i Z := by
    filter_upwards [hae_dist] with Z hZ
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
    have hsup_eq : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Z = Z i₀ := by
      simpa using hi₀
    rw [hsup_eq]
    have hterm0 : ∀ i : Fin (m + 2), term i Z = if i = i₀ then Z i₀ else 0 := by
      intro i
      by_cases hii : i = i₀
      · subst hii
        have hlt : ∀ j : Fin (m + 2), j ≠ i → Z j < Z i := fun j hji => by
          have hle : Z j ≤ Z i := hi₀ ▸ Finset.le_sup' Z (Finset.mem_univ j)
          exact lt_of_le_of_ne hle (hZ j i hji)
        dsimp [term]
        rw [if_pos hlt, if_pos rfl]
      · have hnot : ¬ ∀ j : Fin (m + 2), j ≠ i → Z j < Z i := by
          intro h
          have h1 := h i₀ (Ne.symm hii)
          have h2 : Z i ≤ Z i₀ := hi₀ ▸ Finset.le_sup' Z (Finset.mem_univ i)
          linarith
        dsimp [term]
        rw [if_neg hnot, if_neg hii]
    simp_rw [hterm0]
    simp
  have hint_coord : ∀ i : Fin (m + 2), Integrable (fun Z : Fin (m + 2) → ℝ => Z i) μ₁ := by
    intro i
    have hid : Integrable id (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl
    have hmp := measurePreserving_eval (fun _ : Fin (m + 2) => gaussianReal 0 1) i
    exact hmp.integrable_comp_of_integrable hid
  have hint_term : ∀ i : Fin (m + 2), Integrable (term i) μ₁ := by
    intro i
    have hs : MeasurableSet { Z : Fin (m + 2) → ℝ | ∀ j : Fin (m + 2), j ≠ i → Z j < Z i } := by
      rw [show { Z : Fin (m + 2) → ℝ | ∀ j : Fin (m + 2), j ≠ i → Z j < Z i } =
          ⋂ j : Fin (m + 2), ⋂ (_ : j ≠ i), { Z | Z j < Z i } by ext; simp]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    have hmeas : AEStronglyMeasurable (term i) μ₁ :=
      (Measurable.ite hs (measurable_pi_apply i) measurable_const).aestronglyMeasurable
    refine (hint_coord i).norm.mono' hmeas (ae_of_all _ fun Z => ?_)
    dsimp [term]
    split_ifs <;> simp
  have hperm : ∀ i : Fin (m + 2),
      ∫ Z : Fin (m + 2) → ℝ, term i Z ∂μ₁ = ∫ Z : Fin (m + 2) → ℝ, term 0 Z ∂μ₁ := by
    intro i
    let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (m + 2) => gaussianReal 0 1) σ
    have heq : ∀ Z : Fin (m + 2) → ℝ,
        term i (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ Z) = term 0 Z := by
      intro Z
      have happ : ∀ k, MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ Z k = Z (σ.symm k) := by
        intro k; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      have h0 : σ.symm i = 0 := by simp [σ]
      have hcond : (∀ j : Fin (m + 2), j ≠ i → Z (σ.symm j) < Z 0) ↔
          (∀ j : Fin (m + 2), j ≠ 0 → Z j < Z 0) := by
        constructor
        · intro h j hj0
          have := h (σ j) (fun hji => hj0 (σ.injective (by rw [hji]; simp [σ])))
          simpa [σ] using this
        · intro h j hji
          exact h (σ.symm j) (fun hj0 => hji (by have := congrArg σ hj0; simpa [σ] using this))
      simp only [term, happ, h0, hcond]
    rw [← hmp.integral_comp' (g := term i)]
    exact integral_congr_ae (ae_of_all _ heq)
  rw [integral_congr_ae hsup_ae, integral_finsetSum _ (fun i _ => hint_term i)]
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let μ' : Measure (Fin (m + 1) → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have hmp0 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => gaussianReal 0 1) 0
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0
  let F0 : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun yw =>
    if ∀ k : Fin (m + 1), yw.2 k < yw.1 then yw.1 else 0
  have he0_eq : term 0 = F0 ∘ e0 := by
    ext Z
    have hiff : (∀ j : Fin (m + 2), j ≠ 0 → Z j < Z 0) ↔
        ∀ k : Fin (m + 1), (e0 Z).2 k < (e0 Z).1 := by
      have h0 : (e0 Z).1 = Z 0 := rfl
      have hk : ∀ k : Fin (m + 1), (e0 Z).2 k = Z k.succ := fun _ => rfl
      rw [h0]
      simp_rw [hk]
      constructor
      · intro h k; exact h k.succ (Fin.succ_ne_zero k)
      · intro h j hj0
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
        exact h k
    simp [term, F0, hiff, show (e0 Z).1 = Z 0 from rfl]
  have hF0_int : Integrable F0 ((gaussianReal 0 1).prod μ') := by
    have h0 := hint_term 0
    rw [he0_eq] at h0
    exact (hmp0.integrable_comp_emb e0.measurableEmbedding).mp h0
  have hterm0_eq : ∫ Z : Fin (m + 2) → ℝ, term 0 Z ∂μ₁ =
      ∫ y : ℝ, y * Φ y ^ (m + 1) ∂(gaussianReal 0 1) := by
    rw [he0_eq]
    change ∫ Z : Fin (m + 2) → ℝ, F0 (e0 Z) ∂μ₁ = _
    rw [hmp0.integral_comp' (g := F0), integral_prod F0 hF0_int]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    let B : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Iio y)
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Iio
    have hF0_y : (fun w : Fin (m + 1) → ℝ => F0 (y, w)) = B.indicator (fun _ => y) := by
      ext w
      by_cases hw : w ∈ B
      · have hw' : ∀ k : Fin (m + 1), w k < y := by simpa [B] using hw
        simp [F0, hw, hw']
      · have hw' : ¬ ∀ k : Fin (m + 1), w k < y := by simpa [B] using hw
        simp [F0, hw, hw']
    change (∫ w : Fin (m + 1) → ℝ, F0 (y, w) ∂μ') = _
    rw [hF0_y, integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm,
      Measure.real, show B = Set.pi Set.univ (fun _ => Set.Iio y) from rfl, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    change y * (gaussianReal 0 1).real (Set.Iio y) ^ (m + 1) = y * Φ y ^ (m + 1)
    rw [gaussian_Iio_eq_Iic y]
  rw [hterm0_eq, integral_gaussianReal_eq_integral_smul (f := fun y => y * Φ y ^ (m + 1)) one_ne_zero]
  have hsmul : (∫ y : ℝ, (gaussianPDFReal 0 1 y) • (y * Φ y ^ (m + 1))) =
      ∫ y : ℝ, y * Φ y ^ (m + 1) * φ y := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul, φ]
    ring
  rw [hsmul, ← ibp_gaussian m]
  push_cast
  ring

theorem efron_identity (n : ℕ) (hn : 2 ≤ n) :
    let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ => ν)
    let μ₁ : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    (∫ p : Fin n → ℝ × ℝ,
      (((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard : ℝ) ∂μ) =
    2 * Real.sqrt Real.pi *
      (∫ Z : Fin n → ℝ,
        (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Z) ∂μ₁) := by
  classical
  intro ν μ μ₁
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hgp_ae := inGenPos_ae hn
  have hcongr : (fun p : Fin (m + 2) → ℝ × ℝ =>
      (((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard : ℝ)) =ᵐ[μ]
      fun p => ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if isLeftEdge p i j then (1 : ℝ) else 0 := by
    filter_upwards [hgp_ae] with p hp
    exact ncard_extremePoints_eq_sum hn hp
  have hint_edge : ∀ i j : Fin (m + 2),
      Integrable (fun p : Fin (m + 2) → ℝ × ℝ => if isLeftEdge p i j then (1 : ℝ) else 0) μ := by
    intro i j
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p => by split_ifs <;> norm_num)
    by_cases hij : i = j
    · subst hij
      have h0 : (fun p : Fin (m + 2) → ℝ × ℝ => if isLeftEdge p i i then (1 : ℝ) else 0) =
          fun _ => (0 : ℝ) := by
        ext p; simp [isLeftEdge]
      rw [h0]
      exact aestronglyMeasurable_const
    · have hs : MeasurableSet { p : Fin (m + 2) → ℝ × ℝ | isLeftEdge p i j } := by
        rw [show { p : Fin (m + 2) → ℝ × ℝ | isLeftEdge p i j } =
            ⋂ k : Fin (m + 2), ⋂ (_ : k ≠ i), ⋂ (_ : k ≠ j),
              { p | 0 < det2 (p j - p i) (p k - p i) } by ext p; simp [isLeftEdge, hij]]
        refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun _ => measurableSet_lt measurable_const ?_
        have hpi : Measurable fun p : Fin (m + 2) → ℝ × ℝ => p i := measurable_pi_apply i
        have hpj : Measurable fun p : Fin (m + 2) → ℝ × ℝ => p j := measurable_pi_apply j
        have hpk : Measurable fun p : Fin (m + 2) → ℝ × ℝ => p k := measurable_pi_apply k
        dsimp [det2]
        fun_prop
      exact (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable
  rw [integral_congr_ae hcongr,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint_edge i j))]
  have hsum_inner : (∑ i : Fin (m + 2), ∫ p, ∑ j : Fin (m + 2),
        (if isLeftEdge p i j then (1 : ℝ) else 0) ∂μ) =
      ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        ∫ p, (if isLeftEdge p i j then (1 : ℝ) else 0) ∂μ := by
    refine Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hint_edge i j)
  rw [hsum_inner]
  have hterm_eq : ∀ i j : Fin (m + 2),
      (∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p i j then (1 : ℝ) else 0 ∂μ) =
      if i = j then (0 : ℝ) else
        ∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [isLeftEdge]
    · simp only [hij, ↓reduceIte]
      exact integral_isLeftEdge_perm hn i j hij
  have hsum_replace :
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        ∫ p : Fin (m + 2) → ℝ × ℝ, (if isLeftEdge p i j then (1 : ℝ) else 0) ∂μ) =
      ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if i = j then (0 : ℝ) else
          ∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm_eq i j
  rw [hsum_replace]
  have hcount : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      if i = j then (0 : ℝ) else
        ∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ) =
      (m + 2 : ℝ) * (m + 1 : ℝ) *
        (∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ) := by
    have hrow : ∀ i : Fin (m + 2), (∑ j : Fin (m + 2),
        if i = j then (0 : ℝ) else
          ∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ) =
        (m + 1 : ℝ) *
          (∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      have hrem : ∑ j ∈ Finset.univ.erase i,
          (if i = j then (0 : ℝ) else
            ∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ) =
          ∑ _j ∈ Finset.univ.erase i,
            (∫ p : Fin (m + 2) → ℝ × ℝ, if isLeftEdge p 0 1 then (1 : ℝ) else 0 ∂μ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [if_neg hne]
      rw [hrem, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hcount, prob_isLeftEdge_01 m, integral_sup_gaussian m]
  ring

end OMA.P_mo_445133

theorem OMA.solution : type_of% @OMA.S_mo_445133.main :=
  OMA.P_mo_445133.efron_identity
