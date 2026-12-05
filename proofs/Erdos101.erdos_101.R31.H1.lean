import OMAReductions.R_Erdos101_erdos_101_R31
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R31.H1`

Constructs the generic shear-similarity chart `(x, y) ↦ (x + t y, y - t x)` avoiding the finitely
many slopes between distinct pairs of points in `S : Finset ℝ²`. Since `1 + t^2 > 0`, the chart is
a linear isomorphism mapping `S` bijectively onto the graph of a univariate function `f : ℝ → ℝ`
over `X : Finset ℝ` (`|X| = |S|`), sending every affine line `y = m x + c` back to a genuine line
in `ℝ²` (preserving the five-free cap `≤ 4`), and sending each four-point line `L ∈ B` injectively
to its slope-intercept pair `(m, c) ∈ M` (`|M| = |B|`) with exactly four incidences on `X`.
-/

namespace Erdos101R31ChartProof

open EuclideanGeometry
open scoped Classical EuclideanGeometry

private noncomputable def uMap (t : ℝ) (p : ℝ²) : ℝ := p 0 + t * p 1

private noncomputable def vMap (t : ℝ) (p : ℝ²) : ℝ := p 1 - t * p 0

private lemma exists_injOn_uMap (S : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (uMap t) (S : Set ℝ²) := by
  let bad : Finset ℝ :=
    S.offDiag.image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  let t : ℝ := if h : bad.Nonempty then bad.max' h + 1 else 0
  have ht_not_mem : t ∉ bad := by
    intro hmem
    have hne : bad.Nonempty := ⟨t, hmem⟩
    have ht_eq : t = bad.max' hne + 1 := dif_pos hne
    have hle : t ≤ bad.max' hne := Finset.le_max' bad t hmem
    linarith
  refine ⟨t, ?_⟩
  intro p hp q hq heq
  by_contra hne
  have hpq : (p, q) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩
  by_cases h1 : p 1 - q 1 = 0
  · have hy : p 1 = q 1 := sub_eq_zero.mp h1
    have hx : p 0 = q 0 := by
      unfold uMap at heq
      rw [hy] at heq
      linarith
    apply hne
    ext i
    fin_cases i
    · exact hx
    · exact hy
  · have ht_val : -(p 0 - q 0) / (p 1 - q 1) = t := by
      rw [div_eq_iff h1]
      unfold uMap at heq
      linarith
    exact ht_not_mem (Finset.mem_image.mpr ⟨(p, q), hpq, ht_val⟩)

private lemma uv_eq_imp_eq {t : ℝ} {p q : ℝ²}
    (hu : uMap t p = uMap t q) (hv : vMap t p = vMap t q) : p = q := by
  unfold uMap at hu
  unfold vMap at hv
  have h1 : (1 + t ^ 2) * (p 0 - q 0) = 0 := by
    linear_combination hu - t * hv
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hx : p 0 = q 0 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hpos.ne')
  have hy : p 1 = q 1 := by linear_combination hv + t * hx
  ext i
  fin_cases i
  · exact hx
  · exact hy

private lemma collinear_of_affine_eq {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {A : Set ℝ²}
    (hA : ∀ p ∈ A, a * p 0 + b * p 1 + c = 0) : Collinear ℝ A := by
  by_cases hne : A.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have h0 := hA p₀ hp₀
    let w : ℝ² := WithLp.toLp 2 ![-b, a]
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₀, w, ?_⟩
    intro p hp
    have hp_eq := hA p hp
    rcases hab with ha | hb
    · refine ⟨(p 1 - p₀ 1) / a, ?_⟩
      ext i
      fin_cases i
      · change p 0 = ((p 1 - p₀ 1) / a) * (-b) + p₀ 0
        field_simp [ha]
        linarith
      · change p 1 = ((p 1 - p₀ 1) / a) * a + p₀ 1
        field_simp [ha]
        linarith
    · refine ⟨-(p 0 - p₀ 0) / b, ?_⟩
      ext i
      fin_cases i
      · change p 0 = (-(p 0 - p₀ 0) / b) * (-b) + p₀ 0
        field_simp [hb]
        linarith
      · change p 1 = (-(p 0 - p₀ 0) / b) * a + p₀ 1
        field_simp [hb]
        linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact collinear_empty ℝ ℝ²

private lemma mem_affineSpan_pair_iff_uv {t : ℝ} {p q : ℝ²} (hupq : uMap t p ≠ uMap t q) :
    let m := (vMap t q - vMap t p) / (uMap t q - uMap t p)
    let c := vMap t p - m * uMap t p
    ∀ r : ℝ², r ∈ affineSpan ℝ ({p, q} : Set ℝ²) ↔ vMap t r = m * uMap t r + c := by
  intro m c r
  have hden : uMap t q - uMap t p ≠ 0 := sub_ne_zero.mpr hupq.symm
  constructor
  · intro hr
    let Lmc : AffineSubspace ℝ ℝ² :=
      { carrier := {x : ℝ² | vMap t x = m * uMap t x + c}
        smul_vsub_vadd_mem' := fun s p₁ p₂ p₃ h₁ h₂ h₃ => by
          change vMap t (s • (p₁ - p₂) + p₃) = m * uMap t (s • (p₁ - p₂) + p₃) + c
          change vMap t p₁ = m * uMap t p₁ + c at h₁
          change vMap t p₂ = m * uMap t p₂ + c at h₂
          change vMap t p₃ = m * uMap t p₃ + c at h₃
          unfold uMap vMap at h₁ h₂ h₃ ⊢
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          linear_combination s * h₁ - s * h₂ + h₃ }
    have hsub : affineSpan ℝ ({p, q} : Set ℝ²) ≤ Lmc := by
      rw [affineSpan_le]
      rintro x (hx | hx)
      · rw [hx]
        change vMap t p = m * uMap t p + c
        dsimp only [c]
        ring
      · rw [hx]
        change vMap t q = m * uMap t q + c
        dsimp only [m, c]
        field_simp [hden]
        ring
    exact hsub hr
  · intro hr
    let s : ℝ := (uMap t r - uMap t p) / (uMap t q - uMap t p)
    let r' : ℝ² := s • (q -ᵥ p) +ᵥ p
    have hr'_mem : r' ∈ affineSpan ℝ ({p, q} : Set ℝ²) :=
      AffineSubspace.smul_vsub_vadd_mem _ s
        (subset_affineSpan ℝ _ (by simp))
        (subset_affineSpan ℝ _ (by simp))
        (subset_affineSpan ℝ _ (by simp))
    have hu' : uMap t r' = uMap t r := by
      have hlin : uMap t r' = uMap t p + s * (uMap t q - uMap t p) := by
        dsimp only [r']
        unfold uMap
        simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        ring
      rw [hlin]
      dsimp only [s]
      field_simp [hden]
      ring
    have hv' : vMap t r' = vMap t r := by
      have hlin : vMap t r' = vMap t p + s * (vMap t q - vMap t p) := by
        dsimp only [r']
        unfold vMap
        simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        ring
      rw [hlin, hr]
      dsimp only [s, m, c]
      field_simp [hden]
      ring
    rwa [← uv_eq_imp_eq hu' hv']

end Erdos101R31ChartProof

open EuclideanGeometry in
open scoped Classical EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R31.H1 := by
  intro S B hnc hB
  obtain ⟨t, hinj⟩ := Erdos101R31ChartProof.exists_injOn_uMap S
  let u := Erdos101R31ChartProof.uMap t
  let v := Erdos101R31ChartProof.vMap t
  let X : Finset ℝ := S.image u
  have hX_card : X.card = S.card := Finset.card_image_of_injOn hinj
  let f : ℝ → ℝ := fun x => if h : ∃ p ∈ S, u p = x then v h.choose else 0
  have hf : ∀ p ∈ S, f (u p) = v p := by
    intro p hp
    have hex : ∃ q ∈ S, u q = u p := ⟨p, hp, rfl⟩
    dsimp only [f]
    rw [dif_pos hex]
    have hEq : hex.choose = p := hinj hex.choose_spec.1 hp hex.choose_spec.2
    rw [hEq]
  have hfilter_eq : ∀ m c : ℝ,
      X.filter (fun x => f x = m * x + c) =
        (S.filter (fun p => v p = m * u p + c)).image u := by
    intro m c
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, X]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hfx⟩
      exact ⟨p, ⟨hp, by rwa [hf p hp] at hfx⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hvp⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by rwa [hf p hp]⟩
  have hfilter_card : ∀ m c : ℝ,
      (X.filter (fun x => f x = m * x + c)).card =
        (S.filter (fun p => v p = m * u p + c)).card := by
    intro m c
    rw [hfilter_eq m c]
    exact Finset.card_image_of_injOn
      (hinj.mono (fun p hp => (Finset.mem_filter.mp hp).1))
  have hcap4 : ∀ m c : ℝ, (X.filter (fun x => f x = m * x + c)).card ≤ 4 := by
    intro m c
    rw [hfilter_card m c]
    by_contra hgt
    have h5 : 5 ≤ (S.filter (fun p => v p = m * u p + c)).card := by omega
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq h5
    have hA_col : Collinear ℝ (A : Set ℝ²) := by
      apply Erdos101R31ChartProof.collinear_of_affine_eq (a := m + t) (b := m * t - 1) (c := c)
      · by_contra h
        push Not at h
        obtain ⟨h1, h2⟩ := h
        have hm : m = -t := by linarith
        rw [hm] at h2
        nlinarith [sq_nonneg t]
      · intro p hp
        have hp_filt := hA_sub hp
        have hvp : v p = m * u p + c := (Finset.mem_filter.mp hp_filt).2
        dsimp only [u, v, Erdos101R31ChartProof.uMap, Erdos101R31ChartProof.vMap] at hvp
        linarith
    exact hnc (A : Set ℝ²)
      (Finset.coe_subset.mpr (hA_sub.trans (Finset.filter_subset _ _)))
      A.finite_toSet
      (by rw [Set.ncard_coe_finset, hA_card])
      hA_col
  let mcOf : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L =>
    if h : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = affineSpan ℝ ({p, q} : Set ℝ²) then
      let p := h.choose
      let q := h.choose_spec.2.choose
      let m := (v q - v p) / (u q - u p)
      let c := v p - m * u p
      (m, c)
    else (0, 0)
  have hmc_spec : ∀ L ∈ B, ∀ r : ℝ²,
      r ∈ L ↔ v r = (mcOf L).1 * u r + (mcOf L).2 := by
    intro L hL r
    have hL4 := hB L hL
    have hex : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = affineSpan ℝ ({p, q} : Set ℝ²) := by
      rcases hL4.1 with ⟨p, hp, q, hq, hne, hEq⟩
      exact ⟨p, hp, q, hq, hne, hEq.symm⟩
    have hmc_eq : mcOf L =
        ((v hex.choose_spec.2.choose - v hex.choose) /
          (u hex.choose_spec.2.choose - u hex.choose),
         v hex.choose -
          ((v hex.choose_spec.2.choose - v hex.choose) /
            (u hex.choose_spec.2.choose - u hex.choose)) * u hex.choose) := by
      dsimp only [mcOf]
      rw [dif_pos hex]
    have hpS : hex.choose ∈ S := hex.choose_spec.1
    have hqS : hex.choose_spec.2.choose ∈ S := hex.choose_spec.2.choose_spec.1
    have hpq_ne : hex.choose ≠ hex.choose_spec.2.choose := hex.choose_spec.2.choose_spec.2.1
    have hLeq : L = affineSpan ℝ ({hex.choose, hex.choose_spec.2.choose} : Set ℝ²) :=
      hex.choose_spec.2.choose_spec.2.2
    have hupq : u hex.choose ≠ u hex.choose_spec.2.choose :=
      fun heq => hpq_ne (hinj hpS hqS heq)
    have hmem : r ∈ L ↔ r ∈ affineSpan ℝ ({hex.choose, hex.choose_spec.2.choose} : Set ℝ²) :=
      Eq.to_iff (congrArg (fun A : AffineSubspace ℝ ℝ² => r ∈ A) hLeq)
    rw [hmc_eq, hmem]
    exact Erdos101R31ChartProof.mem_affineSpan_pair_iff_uv hupq r
  have hmc_inj : Set.InjOn mcOf (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    ext r
    rw [hmc_spec L₁ hL₁ r, hmc_spec L₂ hL₂ r, heq]
  let M : Finset (ℝ × ℝ) := B.image mcOf
  have hM_card : M.card = B.card := Finset.card_image_of_injOn hmc_inj
  refine ⟨X, f, M, hX_card, hM_card, hcap4, ?_⟩
  intro mc hmc
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hmc
  rw [hfilter_card (mcOf L).1 (mcOf L).2]
  have hSfilt : (S.filter (fun p => v p = (mcOf L).1 * u p + (mcOf L).2) : Set ℝ²) =
      (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext r
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
    rw [hmc_spec L hL r, and_comm]
  rw [← Set.ncard_coe_finset, hSfilt]
  exact (hB L hL).2
