import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1

/-!
# Three-Coloring Support Separation and Horizontal-Line Excision

Reduces `OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1.H1` into three stages:
1. `H1`: Three-coloring rainbow triple extraction: partitioning `S` into pairwise disjoint
   subsets `V1, V2, V3 ⊆ S` retains `|T| ≤ 27 * |T1|` triples with `t.1 ∈ V1, t.2.1 ∈ V2, t.2.2 ∈ V3`.
2. `H2`: Horizontal-line excision: at most `|S|` line-injective collinear triples can have
   equal second coordinates, leaving `(ρ / 2) * n^2` strictly oblique triples whose three points
   have pairwise distinct `x`- and `y`-coordinates.
3. `H3`: Mixed-component Elekes-Szabó surface extraction on disjoint-support strictly oblique
   collinear triples.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Three-coloring rainbow separation of pairwise-distinct triples in `S × S × S`. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ T : Finset (S × S × S),
    (∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
    ∃ V1 V2 V3 : Finset ℝ², V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ T1 ⊆ T, T.card ≤ 27 * T1.card ∧
        ∀ t ∈ T1, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3

/-- Horizontal-line excision: a line-injective family of non-vertical collinear triples contains
at most `|S|` horizontal triples (`t.1 1 = t.2.1 1 ∨ t.1 1 = t.2.2 1 ∨ t.2.1 1 = t.2.2 1`). -/
def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ T : Finset (S × S × S),
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
    (T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 ∨
      (t.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1 ∨ (t.2.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1)).card ≤ S.card

/-- Mixed-component Elekes-Szabó surface extraction on disjoint-support strictly oblique
collinear triples. -/
def H3 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S V1 V2 V3 : Finset ℝ², S.card ≤ n →
    V1 ⊆ S → V2 ⊆ S → V3 ⊆ S → Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
    ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
        (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
        (∀ t ∈ T2, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 ∧
          ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
          (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧ (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
          Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
        ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧ let I := Set.Ioo (-r) r
          let C := fun h => ContinuousOn h I
          C α ∧ C β ∧ C γ ∧ C f₁ ∧ C f₂ ∧ C f₃ ∧ Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
          (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
          (∀ x ∈ I, ev (e.symm (g α x)) F = 0 ∧ ev (e.symm (g β x)) G = 0 ∧ ev (e.symm (g γ x)) H = 0) ∧
          (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
            ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
              ¬ ((p₁ = g α x₁ ∧ p₂ = g α x₂ ∧ (q = g β y ∨ q = g γ y)) ∨
                 (p₁ = g β x₁ ∧ p₂ = g β x₂ ∧ (q = g α y ∨ q = g γ y)) ∨
                 (p₁ = g γ x₁ ∧ p₂ = g γ x₂ ∧ (q = g α y ∨ q = g β y)))) ∧
          (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
            Collinear ℝ ({g α x₁, g β x₂, g γ x₃} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 d δ hδ
  let ρ : ℝ := δ / 27
  have hρ : 0 < ρ := by positivity
  obtain ⟨N₃, hN₃⟩ := h3 d (ρ / 2) (by positivity)
  refine ⟨max N₃ (Nat.ceil (2 / ρ) + 1), ?_⟩
  intro n hn S hSn F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T hTcard hTinj hTprop
  have hTdist : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t ht
    obtain ⟨_, _, _, h01, h02, h12, _⟩ := hTprop t ht
    exact ⟨fun h => h01 (congrArg (fun x : S => (x : ℝ²) 0) h),
      fun h => h02 (congrArg (fun x : S => (x : ℝ²) 0) h),
      fun h => h12 (congrArg (fun x : S => (x : ℝ²) 0) h)⟩
  obtain ⟨V1, V2, V3, hV1, hV2, hV3, hd12, hd13, hd23, T1, hT1T, hT1card, hT1in⟩ :=
    h1 S T hTdist
  have hT1real : ρ * (n : ℝ) ^ 2 ≤ (T1.card : ℝ) := by
    have h1r : (T.card : ℝ) ≤ 27 * (T1.card : ℝ) := by exact_mod_cast hT1card
    dsimp only [ρ]
    linarith
  let BadH := T1.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 ∨
    (t.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1 ∨ (t.2.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1)
  let T2 := T1.filter (fun t => ¬ ((t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 ∨
    (t.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1 ∨ (t.2.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1))
  have hBadH : BadH.card ≤ S.card :=
    h2 S T1 (hTinj.mono (Finset.coe_subset.mpr hT1T)) (fun t ht => by
      obtain ⟨_, _, _, h01, h02, h12, hcol⟩ := hTprop t (hT1T ht)
      exact ⟨h01, h02, h12, hcol⟩)
  have hT2real : (ρ / 2) * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) := by
    have hsplit : (BadH.card : ℝ) + (T2.card : ℝ) = (T1.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T1)
        (p := fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 ∨
          (t.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1 ∨ (t.2.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1)
    have hBadn : (BadH.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans hBadH hSn)
    have hceil : 2 / ρ ≤ (n : ℝ) := by
      have h1n : Nat.ceil (2 / ρ) ≤ n := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1n)
    have h2 : 2 ≤ (n : ℝ) * ρ := (div_le_iff₀ hρ).mp hceil
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hT2T : T2 ⊆ T := (Finset.filter_subset _ _).trans hT1T
  refine hN₃ n ((le_max_left _ _).trans hn) S V1 V2 V3 hSn hV1 hV2 hV3 hd12 hd13 hd23
    F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T2 hT2real
    (hTinj.mono (Finset.coe_subset.mpr hT2T)) ?_
  intro t ht
  obtain ⟨ht1, hnotH⟩ := Finset.mem_filter.mp ht
  push Not at hnotH
  obtain ⟨hv1, hv2, hv3⟩ := hT1in t ht1
  obtain ⟨hF0, hG0, hH0, h01, h02, h12, hcol⟩ := hTprop t (hT1T ht1)
  exact ⟨hv1, hv2, hv3, hF0, hG0, hH0, h01, h02, h12, hnotH.1, hnotH.2.1, hnotH.2.2, hcol⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3
