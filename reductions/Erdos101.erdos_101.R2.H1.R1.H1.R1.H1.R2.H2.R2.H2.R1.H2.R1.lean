import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1

-- Reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R2.H2.R1.H2.R1 of step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R2.H2.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma explicitDisjoint_subset {α : Type*} {T₁ T₀ : Finset (α × α × α)}
    (hsub : T₁ ⊆ T₀) (h : ExplicitDisjoint T₀) : ExplicitDisjoint T₁ :=
  ⟨fun _ _ _ _ h1 h2 => h.inj₀ (hsub h1) (hsub h2),
   fun _ _ _ _ h1 h2 => h.inj₁ (hsub h1) (hsub h2),
   fun _ _ _ _ h1 h2 => h.inj₂ (hsub h1) (hsub h2)⟩

private lemma line_coord_eq_of_pair {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) (j : Fin 2)
    (hj : p₁ j = p₂ j) : ∀ q : ℝ², q ∈ line[ℝ, p₁, p₂] ↔ q j = p₁ j := by
  intro q
  constructor
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hq
    rcases hq with ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hj]; ring
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hj hq
    · have h1 : p₂ 1 - p₁ 1 ≠ 0 := by
        intro h0; apply hne; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact hj
        · linarith
      refine ⟨(q 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · rw [hq, ← hj]; ring
      · field_simp [h1]; ring
    · have h0 : p₂ 0 - p₁ 0 ≠ 0 := by
        intro h0; apply hne; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · linarith
        · exact hj
      refine ⟨(q 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · field_simp [h0]; ring
      · rw [hq, ← hj]; ring

private lemma axis_triples_card_le {S : Finset ℝ²} {T₀ : Finset (S × S × S)} (j : Fin 2)
    (hinj : (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hne : ∀ e ∈ T₀, e.1 ≠ e.2.1) :
    (T₀.filter (fun e => (e.1 : ℝ²) j = (e.2.1 : ℝ²) j)).card ≤ S.card := by
  let F := T₀.filter (fun e => (e.1 : ℝ²) j = (e.2.1 : ℝ²) j)
  let f : (S × S × S) → ℝ := fun e => (e.1 : ℝ²) j
  have hf_mem : ∀ e ∈ F, f e ∈ S.image (fun p => p j) := by
    intro e _
    exact Finset.mem_image_of_mem _ e.1.2
  have hf_inj : Set.InjOn f F := by
    intro e₁ he₁ e₂ he₂ hfeq
    have he₁T : e₁ ∈ T₀ := (Finset.mem_filter.mp he₁).1
    have he₂T : e₂ ∈ T₀ := (Finset.mem_filter.mp he₂).1
    have hj₁ : (e₁.1 : ℝ²) j = (e₁.2.1 : ℝ²) j := (Finset.mem_filter.mp he₁).2
    have hj₂ : (e₂.1 : ℝ²) j = (e₂.2.1 : ℝ²) j := (Finset.mem_filter.mp he₂).2
    have hne₁ : (e₁.1 : ℝ²) ≠ (e₁.2.1 : ℝ²) := fun h => hne e₁ he₁T (Subtype.ext h)
    have hne₂ : (e₂.1 : ℝ²) ≠ (e₂.2.1 : ℝ²) := fun h => hne e₂ he₂T (Subtype.ext h)
    dsimp [f] at hfeq
    apply hinj he₁T he₂T
    ext q
    rw [line_coord_eq_of_pair hne₁ j hj₁, line_coord_eq_of_pair hne₂ j hj₂, hfeq]
  calc F.card ≤ (S.image (fun p => p j)).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ ≤ S.card := Finset.card_image_le

private def SlopeBranch (s : ℝ) : Prop :=
  ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ 1 / 12 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T₁ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₁ ∧
        (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          0 < s * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁, (a e : ℝ) < 0 ∧ 1 < (b e : ℝ) ∧ (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      (3 * ρ₀ / 8) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      ∃ T ⊆ T₁, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ φ : ℝ² → ℝˣ, ∀ e ∈ T, φ (e.1 : ℝ²) = φ (e.2.2 : ℝ²) * a e

/-- Positive-slope oblique branch (`a e < 0`, `1 < b e`) at density `3 * ρ₀ / 8`. -/
def H1 : Prop := SlopeBranch 1

/-- Negative-slope oblique branch (`a e < 0`, `1 < b e`) at density `3 * ρ₀ / 8`. -/
def H2 : Prop := SlopeBranch (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 ρ₀ hρ₀ hρ₀_le
  obtain ⟨ρ₁, hρ₁, N₁, hN₁⟩ := h1 ρ₀ hρ₀ hρ₀_le
  obtain ⟨ρ₂, hρ₂, N₂, hN₂⟩ := h2 ρ₀ hρ₀ hρ₀_le
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, max (max N₁ N₂) (Nat.ceil (8 / ρ₀) + 1), ?_⟩
  intro S hS h5 hSG T₀ a b ⟨hdisj, hinj, hdist, hcol, haff⟩ hT₀
  let Tv := T₀.filter (fun e => (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0)
  let Th := T₀.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)
  let Tpos := T₀.filter (fun e => 0 < ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1))
  let Tneg := T₀.filter (fun e => ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) * ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) < 0)
  have hTv : Tv.card ≤ S.card := axis_triples_card_le 0 hinj (fun e he => (hdist e he).1)
  have hTh : Th.card ≤ S.card := axis_triples_card_le 1 hinj (fun e he => (hdist e he).1)
  have hcov : T₀ ⊆ Tv ∪ Th ∪ Tpos ∪ Tneg := by
    intro e he
    simp only [Finset.mem_union, Tv, Th, Tpos, Tneg, Finset.mem_filter]
    by_cases h0 : (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0
    · left; left; left; exact ⟨he, h0⟩
    · by_cases h1' : (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1
      · left; left; right; exact ⟨he, h1'⟩
      · have hne0 : (e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
        have hne1 : (e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1')
        rcases lt_or_gt_of_ne (mul_ne_zero hne0 hne1) with hn | hp
        · right; exact ⟨he, hn⟩
        · left; right; exact ⟨he, hp⟩
  have hcard_cov : T₀.card ≤ Tv.card + Th.card + Tpos.card + Tneg.card := by
    calc T₀.card ≤ (Tv ∪ Th ∪ Tpos ∪ Tneg).card := Finset.card_le_card hcov
      _ ≤ (Tv ∪ Th ∪ Tpos).card + Tneg.card := Finset.card_union_le _ _
      _ ≤ (Tv ∪ Th).card + Tpos.card + Tneg.card := by
          have := Finset.card_union_le (Tv ∪ Th) Tpos; omega
      _ ≤ Tv.card + Th.card + Tpos.card + Tneg.card := by
          have := Finset.card_union_le Tv Th; omega
  have hS_big : 8 / ρ₀ ≤ (S.card : ℝ) := by
    have h1' : Nat.ceil (8 / ρ₀) ≤ S.card := by
      have := le_trans (le_max_right (max N₁ N₂) (Nat.ceil (8 / ρ₀) + 1)) hS
      omega
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1')
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hρ₀) hS_big
  have h2S : (2 : ℝ) * (S.card : ℝ) ≤ (ρ₀ / 4) * (S.card : ℝ) ^ 2 := by
    have h8 : (8 : ℝ) ≤ (S.card : ℝ) * ρ₀ := (div_le_iff₀ hρ₀).mp hS_big
    nlinarith
  have hsum : (3 * ρ₀ / 4) * (S.card : ℝ) ^ 2 ≤ (Tpos.card : ℝ) + (Tneg.card : ℝ) := by
    have hcovR : (T₀.card : ℝ) ≤ (Tv.card : ℝ) + (Th.card : ℝ) + (Tpos.card : ℝ) + (Tneg.card : ℝ) := by
      exact_mod_cast hcard_cov
    have hTvR : (Tv.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hTv
    have hThR : (Th.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hTh
    linarith
  have hN1S : N₁ ≤ S.card := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hS
  have hN2S : N₂ ≤ S.card := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hS
  have hTpos_sub : Tpos ⊆ T₀ := Finset.filter_subset _ _
  have hTneg_sub : Tneg ⊆ T₀ := Finset.filter_subset _ _
  by_cases hpos_big : (3 * ρ₀ / 8) * (S.card : ℝ) ^ 2 ≤ (Tpos.card : ℝ)
  · obtain ⟨T, hTTpos, hTcard, φ, hφ⟩ := hN₁ S hN1S h5 hSG Tpos a b
      ⟨explicitDisjoint_subset hTpos_sub hdisj,
       hinj.mono (Finset.coe_subset.mpr hTpos_sub),
       fun e he => by
         have hp := (Finset.mem_filter.mp he).2
         obtain ⟨h12, h13, h23, h4⟩ := hdist e (hTpos_sub he)
         exact ⟨h12, h13, h23, by linarith, h4⟩,
       by rcases hcol with ⟨c, hc⟩; exact ⟨c, fun e he => hc e (hTpos_sub he)⟩,
       fun e he => by
         obtain ⟨ha, hab, heq⟩ := haff e (hTpos_sub he)
         exact ⟨ha, by linarith, hab, heq⟩⟩ hpos_big
    refine ⟨T, Finset.Subset.trans hTTpos hTpos_sub, ?_, φ, hφ⟩
    have hmin : min ρ₁ ρ₂ ≤ ρ₁ := min_le_left ρ₁ ρ₂
    have hS2 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
    nlinarith
  · have hneg_big : (3 * ρ₀ / 8) * (S.card : ℝ) ^ 2 ≤ (Tneg.card : ℝ) := by linarith
    obtain ⟨T, hTTneg, hTcard, φ, hφ⟩ := hN₂ S hN2S h5 hSG Tneg a b
      ⟨explicitDisjoint_subset hTneg_sub hdisj,
       hinj.mono (Finset.coe_subset.mpr hTneg_sub),
       fun e he => by
         have hn := (Finset.mem_filter.mp he).2
         obtain ⟨h12, h13, h23, h4⟩ := hdist e (hTneg_sub he)
         exact ⟨h12, h13, h23, by linarith, h4⟩,
       by rcases hcol with ⟨c, hc⟩; exact ⟨c, fun e he => hc e (hTneg_sub he)⟩,
       fun e he => by
         obtain ⟨ha, hab, heq⟩ := haff e (hTneg_sub he)
         exact ⟨ha, by linarith, hab, heq⟩⟩ hneg_big
    refine ⟨T, Finset.Subset.trans hTTneg hTneg_sub, ?_, φ, hφ⟩
    have hmin : min ρ₁ ρ₂ ≤ ρ₂ := min_le_right ρ₁ ρ₂
    have hS2 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H2_R1
