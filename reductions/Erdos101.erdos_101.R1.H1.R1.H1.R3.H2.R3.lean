import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3

/-!
# Twelve-Color Anchor Role Assignment and Cubic Cherry-Energy Core Extraction

Reduces `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3.H2` into three stages:
1. `H1`: Twelve-color anchor role assignment `χ : ℝ² → Fin 12` on `B`, retaining at least
   `1 / 12^12` of the lines so all twelve generating anchors receive prescribed distinct roles.
2. `H2`: Double-counting Cauchy-Schwarz cubic cherry-energy lower bound
   `9 * ρ^2 * |W|^3 ≤ ∑_{p ∈ U} deg_A(p)^2` together with heavy-point line retention
   (`|Ahi| ≥ (2 * ρ / 3) * |W|^2` where every line meets a point of degree `≥ ρ * |W|`).
3. `H3`: Bounded-degree curve capture for twelve-colored anchor-role configurations carrying
   cubic cherry energy and a heavy-point core.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Twelve-color anchor role assignment: any family of lines each equipped with twelve distinct
anchors in `B` admits a 12-coloring of `B` matching all twelve roles on at least `1 / 12^12`
of the lines. -/
def H1 : Prop :=
  ∀ B : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    ∀ w : AffineSubspace ℝ ℝ² → Fin 12 → ℝ²,
      (∀ L ∈ A, Function.Injective (w L) ∧ ∀ i : Fin 12, w L i ∈ B) →
      ∃ χ : ℝ² → Fin 12,
        A.card ≤ 12 ^ 12 * (A.filter (fun L => ∀ i : Fin 12, χ (w L i) = i)).card

/-- Cauchy-Schwarz cubic cherry-energy bound and heavy-point line retention for three-point lines. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ W U : Finset ℝ², U ⊆ W →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
      (∀ L ∈ A, 3 ≤ (U.filter (fun p => p ∈ L)).card) →
      (9 * ρ ^ 2) * (W.card : ℝ) ^ 3 ≤
        ∑ p ∈ U, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 ∧
      ∃ Uhi ⊆ U, ∃ Ahi ⊆ A,
        (2 * ρ / 3) * (W.card : ℝ) ^ 2 ≤ (Ahi.card : ℝ) ∧
        (∀ p ∈ Uhi, ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) ∧
        ∀ L ∈ Ahi, ∃ p ∈ Uhi, p ∈ L

/-- Bounded-degree curve capture for twelve-colored anchor-role configurations with cubic
cherry energy and heavy-point line support. -/
def H3 : Prop :=
  ∀ C : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B Uhi : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card → Uhi ⊆ W \ B →
    ∀ χ : ℝ² → Fin 12,
    ∀ A Ahi : Finset (AffineSubspace ℝ ℝ²), Ahi ⊆ A →
      ρ * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
      (2 * ρ / 3) * (W.card : ℝ) ^ 2 ≤ (Ahi.card : ℝ) →
      (9 * ρ ^ 2) * (W.card : ℝ) ^ 3 ≤
        ∑ p ∈ W \ B, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
      (∀ p ∈ Uhi, ρ * (W.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ L ∈ Ahi, ∃ p ∈ Uhi, p ∈ L) →
      (∀ L ∈ A, (∀ q ∈ B, q ∉ L) ∧
        ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
          ∃ w : Fin 12 → ℝ², Function.Injective w ∧ (∀ i, w i ∈ B ∧ χ (w i) = i) ∧
            line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p₁ ∈ line[ℝ, w 0, w 1] ∧ p₁ ∈ line[ℝ, w 2, w 3] ∧
            line[ℝ, w 4, w 5] ≠ line[ℝ, w 6, w 7] ∧ p₂ ∈ line[ℝ, w 4, w 5] ∧ p₂ ∈ line[ℝ, w 6, w 7] ∧
            line[ℝ, w 8, w 9] ≠ line[ℝ, w 10, w 11] ∧ p₃ ∈ line[ℝ, w 8, w 9] ∧ p₃ ∈ line[ℝ, w 10, w 11]) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

lemma vec12_inj_of_card12 {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²}
    (hcard : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12) :
    Function.Injective ![a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃] := by
  let f : Fin 12 → ℝ² := ![a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃]
  have himg : Finset.univ.image f = {a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [f]
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
      · exact ⟨9, rfl⟩
      · exact ⟨10, rfl⟩
      · exact ⟨11, rfl⟩
  have hEq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 12)).card := by
    rw [himg, hcard]; decide
  have hinjOn := Finset.injOn_of_card_image_eq hEq
  intro i j hij
  exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3.H2 := by
  intro h1 h2 h3 C η hη
  let ρ : ℝ := η / ((12 : ℝ) ^ 12)
  have hρ : 0 < ρ := by positivity
  obtain ⟨d, c, hc, N, hN⟩ := h3 C ρ hρ
  refine ⟨d, c, hc, N, ?_⟩
  intro W B hNW hcap hBW hBcard A hAcard hAprop
  have hexW : ∀ L ∈ A, ∃ w : Fin 12 → ℝ²,
      ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
        Function.Injective w ∧ (∀ i, w i ∈ B) ∧
        line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p₁ ∈ line[ℝ, w 0, w 1] ∧ p₁ ∈ line[ℝ, w 2, w 3] ∧
        line[ℝ, w 4, w 5] ≠ line[ℝ, w 6, w 7] ∧ p₂ ∈ line[ℝ, w 4, w 5] ∧ p₂ ∈ line[ℝ, w 6, w 7] ∧
        line[ℝ, w 8, w 9] ≠ line[ℝ, w 10, w 11] ∧ p₃ ∈ line[ℝ, w 8, w 9] ∧ p₃ ∈ line[ℝ, w 10, w 11] := by
    intro L hL
    obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp3L,
      a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, hsub, h12c,
      hl1, hp1a, hp1b, hl2, hp2a, hp2b, hl3, hp3a, hp3b⟩ := hAprop L hL
    refine ⟨![a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃],
      p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp3L,
      vec12_inj_of_card12 h12c, ?_,
      hl1, hp1a, hp1b, hl2, hp2a, hp2b, hl3, hp3a, hp3b⟩
    intro i
    apply hsub
    fin_cases i <;> simp
  let wMap : AffineSubspace ℝ ℝ² → Fin 12 → ℝ² := fun L =>
    if h : L ∈ A then Classical.choose (hexW L h) else fun _ => 0
  have hwSpec : ∀ L (hL : L ∈ A),
      ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
        Function.Injective (wMap L) ∧ (∀ i, wMap L i ∈ B) ∧
        line[ℝ, wMap L 0, wMap L 1] ≠ line[ℝ, wMap L 2, wMap L 3] ∧
          p₁ ∈ line[ℝ, wMap L 0, wMap L 1] ∧ p₁ ∈ line[ℝ, wMap L 2, wMap L 3] ∧
        line[ℝ, wMap L 4, wMap L 5] ≠ line[ℝ, wMap L 6, wMap L 7] ∧
          p₂ ∈ line[ℝ, wMap L 4, wMap L 5] ∧ p₂ ∈ line[ℝ, wMap L 6, wMap L 7] ∧
        line[ℝ, wMap L 8, wMap L 9] ≠ line[ℝ, wMap L 10, wMap L 11] ∧
          p₃ ∈ line[ℝ, wMap L 8, wMap L 9] ∧ p₃ ∈ line[ℝ, wMap L 10, wMap L 11] := by
    intro L hL
    simpa only [wMap, dif_pos hL] using Classical.choose_spec (hexW L hL)
  obtain ⟨χ, hχcard⟩ := h1 B A wMap (fun L hL => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hinj, hmem, _⟩ := hwSpec L hL
    exact ⟨hinj, hmem⟩)
  let A1 := A.filter (fun L => ∀ i : Fin 12, χ (wMap L i) = i)
  have hA1real : ρ * (W.card : ℝ) ^ 2 ≤ (A1.card : ℝ) := by
    have h1r : (A.card : ℝ) ≤ (12 : ℝ) ^ 12 * (A1.card : ℝ) := by exact_mod_cast hχcard
    dsimp only [ρ]
    have h12pos : (0 : ℝ) < (12 : ℝ) ^ 12 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h12pos]
    linarith
  have hA1_3 : ∀ L ∈ A1, 3 ≤ ((W \ B).filter (fun p => p ∈ L)).card := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp3L, _⟩ := hAprop L hLA
    have hsub : ({p₁, p₂, p₃} : Finset ℝ²) ⊆ (W \ B).filter (fun p => p ∈ L) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp₁, hLeq ▸ left_mem_affineSpan_pair _ _ _⟩
      · exact Finset.mem_filter.mpr ⟨hp₂, hLeq ▸ right_mem_affineSpan_pair _ _ _⟩
      · exact Finset.mem_filter.mpr ⟨hp₃, hp3L⟩
    have h3 : ({p₁, p₂, p₃} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    rw [← h3]
    exact Finset.card_le_card hsub
  obtain ⟨hcherry, Uhi, hUhi, Ahi, hAhiA1, hAhicard, hUhideg, hAhimeet⟩ :=
    h2 ρ hρ W (W \ B) Finset.sdiff_subset A1 hA1real hA1_3
  refine hN W B Uhi hNW hcap hBW hBcard hUhi χ A1 Ahi hAhiA1 hA1real hAhicard
    hcherry hUhideg hAhimeet ?_
  intro L hL
  obtain ⟨hLA, hLχ⟩ := Finset.mem_filter.mp hL
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp3L,
    hinj, hmem, hl1, hp1a, hp1b, hl2, hp2a, hp2b, hl3, hp3a, hp3b⟩ := hwSpec L hLA
  exact ⟨(hAprop L hLA).1, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp3L,
    wMap L, hinj, fun i => ⟨hmem i, hLχ i⟩,
    hl1, hp1a, hp1b, hl2, hp2a, hp2b, hl3, hp3a, hp3b⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3
