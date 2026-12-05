import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1

/-!
# Explicit gain-matrix construction and projection split for Erdos101...R1.H1

Given `T : Finset (S × S × S)` supported on disjoint vertex sets `S1, S2, S3 ⊆ S` with
`InjOn (fun e => line[ℝ, e.1, e.2.1])`, `(e.2.2 : ℝ²) ∈ line[ℝ, e.1, e.2.1]`, and
`(e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0`, we prove unconditionally:
1. For both `other = true` (`j e = e.2.1`) and `other = false` (`j e = e.2.2`), the map
   `e ↦ (i e, j e)` is injective on `T`.
2. Each `e ∈ T` determines a unique affine parameter `t = (e.2.2 0 - e.1 0) / (e.2.1 0 - e.1 0)`
   with `t ≠ 0` and `t ≠ 1`, so `e.2.2 0 ≠ e.1 0` and `e.2.1 0 ≠ e.2.2 0`, and the gains
   `t / (1 - t) = (e.2.2 0 - e.1 0) / (e.2.1 0 - e.2.2 0)` and
   `1 - t = (e.2.1 0 - e.2.2 0) / (e.2.1 0 - e.1 0)` are nonzero.
3. Defining `G p q := ∑ e ∈ T, if i e = p ∧ j e = q then gain e else 0` discharges the
   existential `∃ G` along with both support and affine-ratio conditions, and collapses the
   `S ×ˢ S` rectangle sum to a pure `x`-coordinate ratio count over `e₀ ∈ T`.

We split the two projections into `H1` (`other = true`, `S1`–`S2` pairs) and `H2`
(`other = false`, `S1`–`S3` pairs).
-/

-- Reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2.R1.H1.R2 of step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2.R1.H1
-- Credit: @joshuadc11

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1_H1_R2

open EuclideanGeometry
open scoped Classical BigOperators

private lemma triple_line_eq_of_mem {x y z : ℝ²} (_hxy : x ≠ y) (hz : z ∈ line[ℝ, x, y])
    (hxz : x ≠ z) (_hyz : y ≠ z) : line[ℝ, x, z] = line[ℝ, x, y] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ x y) hz hxz

private lemma pair_inj_on_T {S : Finset ℝ²} {S1 S2 S3 : Finset ℝ²}
    (hdisj : Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3)
    {T : Finset (S × S × S)}
    (hinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hT : ∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧ (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0)
    (other : Bool) :
    (T : Set (S × S × S)).InjOn
      (fun e => ((e.1 : ℝ²), if other then (e.2.1 : ℝ²) else (e.2.2 : ℝ²))) := by
  intro e₁ he₁ e₂ he₂ heq
  have hfst : (e₁.1 : ℝ²) = (e₂.1 : ℝ²) := congrArg Prod.fst heq
  have hsnd : (if other then (e₁.2.1 : ℝ²) else (e₁.2.2 : ℝ²)) =
      (if other then (e₂.2.1 : ℝ²) else (e₂.2.2 : ℝ²)) := congrArg Prod.snd heq
  cases other
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsnd
    obtain ⟨h11, h12, h13, h1line, _⟩ := hT e₁ he₁
    obtain ⟨h21, h22, h23, h2line, _⟩ := hT e₂ he₂
    have h1_12 : (e₁.1 : ℝ²) ≠ (e₁.2.1 : ℝ²) :=
      fun h => Finset.disjoint_left.mp hdisj.1 h11 (h ▸ h12)
    have h1_13 : (e₁.1 : ℝ²) ≠ (e₁.2.2 : ℝ²) :=
      fun h => Finset.disjoint_left.mp hdisj.2.1 h11 (h ▸ h13)
    have h1_23 : (e₁.2.1 : ℝ²) ≠ (e₁.2.2 : ℝ²) :=
      fun h => Finset.disjoint_left.mp hdisj.2.2 h12 (h ▸ h13)
    have h2_12 : (e₂.1 : ℝ²) ≠ (e₂.2.1 : ℝ²) :=
      fun h => Finset.disjoint_left.mp hdisj.1 h21 (h ▸ h22)
    have h2_13 : (e₂.1 : ℝ²) ≠ (e₂.2.2 : ℝ²) :=
      fun h => Finset.disjoint_left.mp hdisj.2.1 h21 (h ▸ h23)
    have h2_23 : (e₂.2.1 : ℝ²) ≠ (e₂.2.2 : ℝ²) :=
      fun h => Finset.disjoint_left.mp hdisj.2.2 h22 (h ▸ h23)
    have hl1 := triple_line_eq_of_mem h1_12 h1line h1_13 h1_23
    have hl2 := triple_line_eq_of_mem h2_12 h2line h2_13 h2_23
    apply hinj he₁ he₂
    dsimp only
    rw [← hl1, ← hl2, hfst, hsnd]
  · simp only [↓reduceIte] at hsnd
    apply hinj he₁ he₂
    dsimp only
    rw [hfst, hsnd]

private lemma affine_param_eq {x y z : ℝ²} (hx0 : x 0 ≠ y 0) (hxz : x ≠ z) (hyz : y ≠ z)
    {t : ℝ} (ht : z = (1 - t) • x + t • y) :
    t = (z 0 - x 0) / (y 0 - x 0) ∧ t ≠ 0 ∧ t ≠ 1 := by
  have h0 := congrArg (fun p : ℝ² => p 0) ht
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
  have hne : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hx0.symm
  have ht_eq : t = (z 0 - x 0) / (y 0 - x 0) := by
    apply (eq_div_iff hne).mpr
    linarith
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, sub_zero, one_smul, zero_smul, add_zero] at ht
    exact hxz ht.symm
  have ht1 : t ≠ 1 := by
    intro h
    rw [h, sub_self, zero_smul, one_smul, zero_add] at ht
    exact hyz ht.symm
  exact ⟨ht_eq, ht0, ht1⟩

private lemma line_coord_ne {x y z : ℝ²} (hz : z ∈ line[ℝ, x, y])
    (hx0 : x 0 ≠ y 0) (hxz : x ≠ z) (hyz : y ≠ z) :
    z 0 ≠ x 0 ∧ y 0 ≠ z 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have ht' : z = (1 - t) • x + t • y := by
    simpa [AffineMap.lineMap_apply_module] using ht.symm
  obtain ⟨ht_eq, ht0, ht1⟩ := affine_param_eq hx0 hxz hyz ht'
  have hne : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hx0.symm
  have hzx : z 0 ≠ x 0 := by
    intro h
    apply ht0
    rw [ht_eq, h, sub_self, zero_div]
  have hyz0 : y 0 ≠ z 0 := by
    intro h
    apply ht1
    rw [ht_eq, ← h, div_self hne]
  exact ⟨hzx, hyz0⟩

private lemma gain_sum_support_and_eval {S : Finset ℝ²} {T : Finset (S × S × S)}
    (i j : S × S × S → ℝ²) (gain : S × S × S → ℝ)
    (hinj : (T : Set (S × S × S)).InjOn (fun e => (i e, j e))) :
    let G : ℝ² → ℝ² → ℝ := fun p q => ∑ e ∈ T, if i e = p ∧ j e = q then gain e else 0
    (∀ p q, G p q ≠ 0 → ∃ e ∈ T, i e = p ∧ j e = q) ∧ (∀ e ∈ T, G (i e) (j e) = gain e) := by
  intro G
  constructor
  · intro p q hpq
    obtain ⟨e, heT, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpq
    refine ⟨e, heT, ?_⟩
    by_contra hnot
    exact hne (if_neg hnot)
  · intro e heT
    dsimp [G]
    rw [Finset.sum_eq_single_of_mem e heT]
    · exact if_pos ⟨rfl, rfl⟩
    · intro e' he' hne
      rw [if_neg]
      intro ⟨hi, hj⟩
      exact hne (hinj he' heT (Prod.ext hi hj))

private lemma rect_sum_eq_triple_sum {S : Finset ℝ²} {T : Finset (S × S × S)}
    (i j : S × S × S → ℝ²) (hi : ∀ e ∈ T, i e ∈ S) (hj : ∀ e ∈ T, j e ∈ S)
    (hinj : (T : Set (S × S × S)).InjOn (fun e => (i e, j e)))
    (gain : S × S × S → ℝ) (hgnz : ∀ e ∈ T, gain e ≠ 0) :
    let G : ℝ² → ℝ² → ℝ := fun p q => ∑ e ∈ T, if i e = p ∧ j e = q then gain e else 0
    (∑ a ∈ S ×ˢ S, ((T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
      G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)).card : ℝ)) =
    ∑ e₀ ∈ T, ((T.filter fun e => ∃ e₁ ∈ T, ∃ e₂ ∈ T,
      i e₁ = i e ∧ j e₁ = j e₀ ∧ i e₂ = i e₀ ∧ j e₂ = j e ∧
      gain e * gain e₀ = gain e₁ * gain e₂).card : ℝ) := by
  intro G
  obtain ⟨hsupp, heval⟩ :
      (∀ p q, G p q ≠ 0 → ∃ e ∈ T, i e = p ∧ j e = q) ∧ (∀ e ∈ T, G (i e) (j e) = gain e) :=
    gain_sum_support_and_eval i j gain hinj
  have hiff : ∀ p q, G p q ≠ 0 ↔ ∃ e ∈ T, i e = p ∧ j e = q := by
    intro p q
    constructor
    · exact hsupp p q
    · rintro ⟨e, heT, rfl, rfl⟩
      rw [heval e heT]
      exact hgnz e heT
  let A : Finset (ℝ² × ℝ²) := T.image (fun e => (i e, j e))
  have hsub : A ⊆ S ×ˢ S := by
    intro a ha
    obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_product.mpr ⟨hi e heT, hj e heT⟩
  have hzero : ∀ a ∈ S ×ˢ S, a ∉ A →
      ((T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
        G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)).card : ℝ) = 0 := by
    intro a _ haA
    have hG0 : G a.1 a.2 = 0 := by
      by_contra hnz
      obtain ⟨e, heT, h1, h2⟩ := hsupp a.1 a.2 hnz
      apply haA
      exact Finset.mem_image.mpr ⟨e, heT, Prod.ext h1 h2⟩
    simp [hG0]
  rw [← Finset.sum_subset hsub hzero]
  have himg_inj : ∀ e₁ ∈ T, ∀ e₂ ∈ T, (i e₁, j e₁) = (i e₂, j e₂) → e₁ = e₂ :=
    fun e₁ h₁ e₂ h₂ eq => hinj h₁ h₂ eq
  dsimp [A]
  rw [Finset.sum_image himg_inj]
  refine Finset.sum_congr rfl fun e₀ he₀ => ?_
  congr 2
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨heT, _, h1, h2, hmul⟩
    obtain ⟨e₁, he₁, h1i, h1j⟩ := (hiff (i e) (j e₀)).mp h1
    obtain ⟨e₂, he₂, h2i, h2j⟩ := (hiff (i e₀) (j e)).mp h2
    refine ⟨heT, e₁, he₁, e₂, he₂, h1i, h1j, h2i, h2j, ?_⟩
    have hGe : G (i e) (j e) = gain e := heval e heT
    have hGe₀ : G (i e₀) (j e₀) = gain e₀ := heval e₀ he₀
    have hGe₁ : G (i e) (j e₀) = gain e₁ := by rw [← h1i, ← h1j, heval e₁ he₁]
    have hGe₂ : G (i e₀) (j e) = gain e₂ := by rw [← h2i, ← h2j, heval e₂ he₂]
    rw [hGe, hGe₀, hGe₁, hGe₂] at hmul
    exact hmul
  · rintro ⟨heT, e₁, he₁, e₂, he₂, h1i, h1j, h2i, h2j, hmul⟩
    have hGe : G (i e) (j e) = gain e := heval e heT
    have hGe₀ : G (i e₀) (j e₀) = gain e₀ := heval e₀ he₀
    have hGe₁ : G (i e) (j e₀) = gain e₁ := by rw [← h1i, ← h1j, heval e₁ he₁]
    have hGe₂ : G (i e₀) (j e) = gain e₂ := by rw [← h2i, ← h2j, heval e₂ he₂]
    refine ⟨heT, ?_, ?_, ?_, ?_⟩
    · rw [hGe₀]; exact hgnz e₀ he₀
    · rw [hGe₁]; exact hgnz e₁ he₁
    · rw [hGe₂]; exact hgnz e₂ he₂
    · rw [hGe, hGe₀, hGe₁, hGe₂]; exact hmul

/-- First projection (`other = true`, `S1`–`S2` pairs) with `G` eliminated and replaced by
the explicit `x`-coordinate ratio `(e.2.2 0 - e.1 0) / (e.2.1 0 - e.2.2 0)`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
      (∀ e ∈ T, (e.2.2 : ℝ²) 0 ≠ (e.1 : ℝ²) 0 ∧ (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0) →
      δ * (S.card : ℝ) ^ 4 ≤ ∑ e₀ ∈ T,
        ((T.filter fun e => ∃ e₁ ∈ T, ∃ e₂ ∈ T,
          (e₁.1 : ℝ²) = (e.1 : ℝ²) ∧ (e₁.2.1 : ℝ²) = (e₀.2.1 : ℝ²) ∧
          (e₂.1 : ℝ²) = (e₀.1 : ℝ²) ∧ (e₂.2.1 : ℝ²) = (e.2.1 : ℝ²) ∧
          (((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0) / ((e.2.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0)) *
            (((e₀.2.2 : ℝ²) 0 - (e₀.1 : ℝ²) 0) / ((e₀.2.1 : ℝ²) 0 - (e₀.2.2 : ℝ²) 0)) =
          (((e₁.2.2 : ℝ²) 0 - (e₁.1 : ℝ²) 0) / ((e₁.2.1 : ℝ²) 0 - (e₁.2.2 : ℝ²) 0)) *
            (((e₂.2.2 : ℝ²) 0 - (e₂.1 : ℝ²) 0) / ((e₂.2.1 : ℝ²) 0 - (e₂.2.2 : ℝ²) 0))).card : ℝ)

/-- Second projection (`other = false`, `S1`–`S3` pairs) with `G` eliminated and replaced by
the explicit `x`-coordinate ratio `(e.2.1 0 - e.2.2 0) / (e.2.1 0 - e.1 0)`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
      (∀ e ∈ T, (e.2.2 : ℝ²) 0 ≠ (e.1 : ℝ²) 0 ∧ (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0) →
      δ * (S.card : ℝ) ^ 4 ≤ ∑ e₀ ∈ T,
        ((T.filter fun e => ∃ e₁ ∈ T, ∃ e₂ ∈ T,
          (e₁.1 : ℝ²) = (e.1 : ℝ²) ∧ (e₁.2.2 : ℝ²) = (e₀.2.2 : ℝ²) ∧
          (e₂.1 : ℝ²) = (e₀.1 : ℝ²) ∧ (e₂.2.2 : ℝ²) = (e.2.2 : ℝ²) ∧
          (((e.2.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0) / ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0)) *
            (((e₀.2.1 : ℝ²) 0 - (e₀.2.2 : ℝ²) 0) / ((e₀.2.1 : ℝ²) 0 - (e₀.1 : ℝ²) 0)) =
          (((e₁.2.1 : ℝ²) 0 - (e₁.2.2 : ℝ²) 0) / ((e₁.2.1 : ℝ²) 0 - (e₁.1 : ℝ²) 0)) *
            (((e₂.2.1 : ℝ²) 0 - (e₂.2.2 : ℝ²) 0) / ((e₂.2.1 : ℝ²) 0 - (e₂.1 : ℝ²) 0))).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 ρ hρ
  obtain ⟨δ₁, hδ₁, N₁, hB₁⟩ := h1 ρ hρ
  obtain ⟨δ₂, hδ₂, N₂, hB₂⟩ := h2 ρ hρ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max N₁ N₂, ?_⟩
  intro S hSN hSnc S1 S2 S3 hsub_disj T hTcard hTinj hTmem other
  obtain ⟨hs1, hs2, hs3, h12, h13, h23⟩ := hsub_disj
  have hsub_disj' : S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧ Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 :=
    ⟨hs1, hs2, hs3, h12, h13, h23⟩
  have hdisj : Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 := ⟨h12, h13, h23⟩
  have hTproj : ∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧ (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 := by
    intro e he
    obtain ⟨a, b, c, _, d, f⟩ := hTmem e he
    exact ⟨a, b, c, d, f⟩
  have hcoord : ∀ e ∈ T, (e.2.2 : ℝ²) 0 ≠ (e.1 : ℝ²) 0 ∧ (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
    intro e he
    obtain ⟨he1, he2, he3, heline, hx0⟩ := hTproj e he
    have h13_ne : (e.1 : ℝ²) ≠ (e.2.2 : ℝ²) :=
      fun h => Finset.disjoint_left.mp h13 he1 (h ▸ he3)
    have h23_ne : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) :=
      fun h => Finset.disjoint_left.mp h23 he2 (h ▸ he3)
    exact line_coord_ne heline hx0 h13_ne h23_ne
  have hS_ge_0 : (0 : ℝ) ≤ (S.card : ℝ) ^ 4 := by positivity
  cases other
  · have hinj : (T : Set (S × S × S)).InjOn (fun e => ((e.1 : ℝ²), (e.2.2 : ℝ²))) := by
      simpa using pair_inj_on_T hdisj hTinj hTproj false
    let i : S × S × S → ℝ² := fun e => (e.1 : ℝ²)
    let j : S × S × S → ℝ² := fun e => (e.2.2 : ℝ²)
    let gain : S × S × S → ℝ := fun e =>
      ((e.2.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0) / ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0)
    let G : ℝ² → ℝ² → ℝ := fun p q => ∑ e ∈ T, if i e = p ∧ j e = q then gain e else 0
    obtain ⟨hsupp, heval⟩ := gain_sum_support_and_eval i j gain hinj
    have hgnz : ∀ e ∈ T, gain e ≠ 0 := by
      intro e he
      obtain ⟨_, hyz⟩ := hcoord e he
      obtain ⟨_, _, _, _, hx0⟩ := hTproj e he
      exact div_ne_zero (sub_ne_zero.mpr hyz) (sub_ne_zero.mpr hx0.symm)
    have hformula : ∀ e ∈ T, ∀ t : ℝ,
        (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
        G (i e) (j e) = 1 - t := by
      intro e he t ht
      change (fun p q => ∑ e' ∈ T, if i e' = p ∧ j e' = q then gain e' else 0) (i e) (j e) = 1 - t
      rw [heval e he]
      obtain ⟨he1, he2, he3, _, hx0⟩ := hTproj e he
      have h13_ne : (e.1 : ℝ²) ≠ (e.2.2 : ℝ²) :=
        fun h => Finset.disjoint_left.mp h13 he1 (h ▸ he3)
      have h23_ne : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) :=
        fun h => Finset.disjoint_left.mp h23 he2 (h ▸ he3)
      obtain ⟨ht_eq, _, _⟩ := affine_param_eq hx0 h13_ne h23_ne ht
      have hyx : (e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hx0.symm
      dsimp only [gain]
      rw [ht_eq]
      field_simp [hyx]
      ring
    have hrect := rect_sum_eq_triple_sum i j (fun e _ => e.1.2) (fun e _ => e.2.2.2) hinj gain hgnz
    have hbound := hB₂ S (le_trans (le_max_right N₁ N₂) hSN) hSnc S1 S2 S3 hsub_disj'
      T hTcard hTinj hTmem hcoord
    have hδle : min δ₁ δ₂ * (S.card : ℝ) ^ 4 ≤ δ₂ * (S.card : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right (min_le_right δ₁ δ₂) hS_ge_0
    refine ⟨G, hsupp, ?_, ?_⟩
    · intro e he t ht
      simpa using hformula e he t ht
    · change δ₂ * (S.card : ℝ) ^ 4 ≤ _ at hbound
      change _ = _ at hrect
      have hsum_ge : δ₂ * (S.card : ℝ) ^ 4 ≤
          ∑ a ∈ S ×ˢ S, ((T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
            G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)).card : ℝ) := by
        rw [hrect]
        exact hbound
      exact hδle.trans hsum_ge
  · have hinj : (T : Set (S × S × S)).InjOn (fun e => ((e.1 : ℝ²), (e.2.1 : ℝ²))) := by
      simpa using pair_inj_on_T hdisj hTinj hTproj true
    let i : S × S × S → ℝ² := fun e => (e.1 : ℝ²)
    let j : S × S × S → ℝ² := fun e => (e.2.1 : ℝ²)
    let gain : S × S × S → ℝ := fun e =>
      ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0) / ((e.2.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0)
    let G : ℝ² → ℝ² → ℝ := fun p q => ∑ e ∈ T, if i e = p ∧ j e = q then gain e else 0
    obtain ⟨hsupp, heval⟩ := gain_sum_support_and_eval i j gain hinj
    have hgnz : ∀ e ∈ T, gain e ≠ 0 := by
      intro e he
      obtain ⟨hzx, hyz⟩ := hcoord e he
      exact div_ne_zero (sub_ne_zero.mpr hzx) (sub_ne_zero.mpr hyz)
    have hformula : ∀ e ∈ T, ∀ t : ℝ,
        (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
        G (i e) (j e) = t / (1 - t) := by
      intro e he t ht
      change (fun p q => ∑ e' ∈ T, if i e' = p ∧ j e' = q then gain e' else 0) (i e) (j e) = t / (1 - t)
      rw [heval e he]
      obtain ⟨he1, he2, he3, _, hx0⟩ := hTproj e he
      have h13_ne : (e.1 : ℝ²) ≠ (e.2.2 : ℝ²) :=
        fun h => Finset.disjoint_left.mp h13 he1 (h ▸ he3)
      have h23_ne : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) :=
        fun h => Finset.disjoint_left.mp h23 he2 (h ▸ he3)
      obtain ⟨ht_eq, _, ht1⟩ := affine_param_eq hx0 h13_ne h23_ne ht
      obtain ⟨_, hyz⟩ := hcoord e he
      have hyx : (e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hx0.symm
      have hyz_ne : (e.2.1 : ℝ²) 0 - (e.2.2 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hyz
      have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
      dsimp only [gain]
      rw [ht_eq]
      field_simp [hyx, hyz_ne, h1t]
      ring
    have hrect := rect_sum_eq_triple_sum i j (fun e _ => e.1.2) (fun e _ => e.2.1.2) hinj gain hgnz
    have hbound := hB₁ S (le_trans (le_max_left N₁ N₂) hSN) hSnc S1 S2 S3 hsub_disj'
      T hTcard hTinj hTmem hcoord
    have hδle : min δ₁ δ₂ * (S.card : ℝ) ^ 4 ≤ δ₁ * (S.card : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right (min_le_left δ₁ δ₂) hS_ge_0
    refine ⟨G, hsupp, ?_, ?_⟩
    · intro e he t ht
      simpa using hformula e he t ht
    · change δ₁ * (S.card : ℝ) ^ 4 ≤ _ at hbound
      change _ = _ at hrect
      have hsum_ge : δ₁ * (S.card : ℝ) ^ 4 ≤
          ∑ a ∈ S ×ˢ S, ((T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
            G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)).card : ℝ) := by
        rw [hrect]
        exact hbound
      exact hδle.trans hsum_ge

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1_H1_R2
