import OMAStatements.S_mo_393133
import Mathlib

/-!
In a compact space the closed sets `A`, `B` are compact, so `b ↦ d_A(b)` attains its maximum on
`B` at some `b₀`, `a ↦ d_B(a)` attains its maximum on `A` at some `a₀`, and each `d_A(b)` is
attained by a nearest point of `A`. Since `t ↦ t^α` is increasing on `[0, ∞)`, every supremum
and infimum in the three expressions is attained at the same points, and all three equal
`max (d_A(b₀), d_B(a₀))^α`; moreover `hausdorffDist A B = max (d_A(b₀), d_B(a₀))`.
-/

open OMA.S_mo_393133
open Metric

namespace PF12_mo_393133

theorem sup_at {ι : Type*} [Nonempty ι] (f : ι → ℝ) (i₀ : ι) (h : ∀ i, f i ≤ f i₀) :
    ⨆ i, f i = f i₀ :=
  le_antisymm (ciSup_le h) (le_ciSup ⟨f i₀, by rintro _ ⟨i, rfl⟩; exact h i⟩ i₀)

theorem inf_at {ι : Type*} [Nonempty ι] (f : ι → ℝ) (i₀ : ι) (h : ∀ i, f i₀ ≤ f i) :
    ⨅ i, f i = f i₀ :=
  le_antisymm (ciInf_le ⟨f i₀, by rintro _ ⟨i, rfl⟩; exact h i⟩ i₀) (le_ciInf h)

theorem max_rpow {x y α : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 < α) :
    max (x ^ α) (y ^ α) = max x y ^ α := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow hx h hα.le)]
  · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow hy h hα.le)]

end PF12_mo_393133

open PF12_mo_393133

theorem OMA.solution : type_of% @OMA.S_mo_393133.main := by
  intro X _ _ α hα A B hA hB hAne hBne
  have hAc := hA.isCompact
  have hBc := hB.isCompact
  haveI : Nonempty A := hAne.to_subtype
  haveI : Nonempty B := hBne.to_subtype
  obtain ⟨b₀, hb₀, hbmax⟩ :=
    hBc.exists_isMaxOn hBne (continuous_infDist_pt (s := A)).continuousOn
  obtain ⟨a₀, ha₀, hamax⟩ :=
    hAc.exists_isMaxOn hAne (continuous_infDist_pt (s := B)).continuousOn
  have S1 : ⨆ b : B, infDist (b : X) A ^ α = infDist b₀ A ^ α :=
    sup_at (fun b : B => infDist (b : X) A ^ α) ⟨b₀, hb₀⟩ fun b =>
      Real.rpow_le_rpow infDist_nonneg (hbmax b.2) hα.le
  have S2 : ⨆ a : A, infDist (a : X) B ^ α = infDist a₀ B ^ α :=
    sup_at (fun a : A => infDist (a : X) B ^ α) ⟨a₀, ha₀⟩ fun a =>
      Real.rpow_le_rpow infDist_nonneg (hamax a.2) hα.le
  have I1 : ∀ b : B, ⨅ a : A, dist (a : X) (b : X) ^ α = infDist (b : X) A ^ α := by
    intro b
    obtain ⟨a, ha, hd⟩ := hAc.exists_infDist_eq_dist hAne (b : X)
    rw [inf_at (fun a : A => dist (a : X) (b : X) ^ α) ⟨a, ha⟩ fun a' =>
      Real.rpow_le_rpow dist_nonneg (by
        rw [dist_comm, dist_comm (a' : X)]
        exact hd ▸ infDist_le_dist_of_mem a'.2) hα.le]
    rw [hd, dist_comm]
  have I2 : ∀ a : A, ⨅ b : B, dist (b : X) (a : X) ^ α = infDist (a : X) B ^ α := by
    intro a
    obtain ⟨b, hb, hd⟩ := hBc.exists_infDist_eq_dist hBne (a : X)
    rw [inf_at (fun b : B => dist (b : X) (a : X) ^ α) ⟨b, hb⟩ fun b' =>
      Real.rpow_le_rpow dist_nonneg (by
        rw [dist_comm, dist_comm (b' : X)]
        exact hd ▸ infDist_le_dist_of_mem b'.2) hα.le]
    rw [hd, dist_comm]
  have hfin : hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAc.isBounded hBc.isBounded
  have H : hausdorffDist A B = max (infDist b₀ A) (infDist a₀ B) := by
    refine le_antisymm ?_ ?_
    · refine hausdorffDist_le_of_infDist (le_max_of_le_left infDist_nonneg)
        (fun a ha => le_max_of_le_right (hamax ha)) (fun b hb => le_max_of_le_left (hbmax hb))
    · refine max_le ?_ (infDist_le_hausdorffDist_of_mem ha₀ hfin)
      rw [hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem hb₀ (by rwa [hausdorffEDist_comm])
  have hD : snowD α A B = max (infDist b₀ A) (infDist a₀ B) ^ α := by
    rw [snowD, S1, S2, max_rpow infDist_nonneg infDist_nonneg hα]
  refine ⟨by rw [hD, H], ?_⟩
  rw [hD, snowflakeHausdorff]
  simp only [I1, I2]
  rw [S1, S2, max_rpow infDist_nonneg infDist_nonneg hα]
