import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
# Heavy-Projection Filtering and Slope-`±2` Excision (`R3`) for `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3`

We decompose the smooth non-vertical Elekes-Szabó surface extraction step into four load-bearing parts
(distinct from `R2`'s 3-coloring support separation and slopes `{0, ±1}` excision):
1. `H1`: Heavy first-projection extraction from a line-injective dense triple system, finding
   `S1 ⊆ S` of size `≥ (η / 2) * n` whose triples retain density `(η / 2) * n^2`.
2. `H2`: Heavy second-projection extraction from a line-injective dense triple system, finding
   `S2 ⊆ S` of size `≥ (η / 2) * n` whose triples retain density `(η / 2) * n^2`.
3. `H3`: Arbitrary-slope parallel-pencil triple cap (`≤ |S|` per slope), used at slopes `2` and `-2`
   to excise all slope-`±2` triples.
4. `H4`: Surface extraction restricted to linear-size heavy projections `S1, S2 ⊆ S` and
   slope-`±2`-free smooth non-vertical triple systems.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R3

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical EuclideanGeometry

/-- Heavy first-projection extraction for line-injective dense triple systems. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ n : ℕ, ∀ S : Finset ℝ², S.card ≤ n →
    ∀ T : Finset (S × S × S),
      (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
      η * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
      ∃ S1 ⊆ S,
        (η / 2) * (n : ℝ) ≤ (S1.card : ℝ) ∧
        (η / 2) * (n : ℝ) ^ 2 ≤ ((T.filter (fun t => (t.1 : ℝ²) ∈ S1)).card : ℝ) ∧
        ∀ p ∈ S1, (η / 2) * (n : ℝ) ≤ ((T.filter (fun t => (t.1 : ℝ²) = p)).card : ℝ)

/-- Heavy second-projection extraction for line-injective dense triple systems. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ n : ℕ, ∀ S : Finset ℝ², S.card ≤ n →
    ∀ T : Finset (S × S × S),
      (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
      η * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
      ∃ S2 ⊆ S,
        (η / 2) * (n : ℝ) ≤ (S2.card : ℝ) ∧
        (η / 2) * (n : ℝ) ^ 2 ≤ ((T.filter (fun t => (t.2.1 : ℝ²) ∈ S2)).card : ℝ) ∧
        ∀ p ∈ S2, (η / 2) * (n : ℝ) ≤ ((T.filter (fun t => (t.2.1 : ℝ²) = p)).card : ℝ)

/-- Arbitrary-slope parallel-pencil cap for line-injective non-vertical triple systems. -/
def H3 : Prop :=
  ∀ (m : ℝ) (S : Finset ℝ²) (T : Finset (S × S × S)),
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0) →
    (T.filter (fun t =>
      (t.1 : ℝ²) 1 - m * (t.1 : ℝ²) 0 = (t.2.1 : ℝ²) 1 - m * (t.2.1 : ℝ²) 0)).card ≤ S.card

/-- Open core: Elekes-Szabó surface extraction restricted to linear-size heavy projections
`S1, S2 ⊆ S` and slope-`±2`-free smooth non-vertical triple systems. -/
def H4 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S S1 S2 : Finset ℝ², S.card ≤ n →
  S1 ⊆ S → S2 ⊆ S → ρ * (n : ℝ) ≤ S1.card → ρ * (n : ℝ) ≤ S2.card →
  ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  ∀ T : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T, let a : ℝ² := t.1; let b : ℝ² := t.2.1; let c : ℝ² := t.2.2
  a ∈ S1 ∧ b ∈ S2 ∧ ev a F = 0 ∧ ev b G = 0 ∧ ev c H = 0 ∧
  ev a (pderiv 1 F) ≠ 0 ∧ ev b (pderiv 1 G) ≠ 0 ∧ ev c (pderiv 1 H) ≠ 0 ∧
  a 0 ≠ b 0 ∧ a 0 ≠ c 0 ∧ b 0 ≠ c 0 ∧
  a 1 - 2 * a 0 ≠ b 1 - 2 * b 0 ∧ a 1 + 2 * a 0 ≠ b 1 + 2 * b 0 ∧
  Collinear ℝ ({a, b, c} : Set ℝ²)) →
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
  (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I, Collinear ℝ ({g α x₁, g β x₂, g γ x₃} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro h1 h2 h3 h4 d ρ hρ
  obtain ⟨N₄, hN₄⟩ := h4 d (ρ / 8) (by linarith)
  refine ⟨max N₄ (Nat.ceil (16 / ρ) + 1), ?_⟩
  intro n hn S hSn F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T2 hT2_card hT2_inj hT2_prop
  obtain ⟨S1, hS1_sub, hS1_card, hT1_card, _⟩ := h1 ρ hρ n S hSn T2 hT2_inj hT2_card
  let T1 := T2.filter (fun t => (t.1 : ℝ²) ∈ S1)
  have hT1_sub : T1 ⊆ T2 := filter_subset _ _
  have hT1_inj : (T1 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) :=
    hT2_inj.mono (by exact_mod_cast hT1_sub)
  obtain ⟨S2, hS2_sub, hS2_card, hT2'_card, _⟩ := h2 (ρ / 2) (by linarith) n S hSn T1 hT1_inj hT1_card
  let T2' := T1.filter (fun t => (t.2.1 : ℝ²) ∈ S2)
  have hT2'_sub : T2' ⊆ T1 := filter_subset _ _
  have hT2'_sub2 : T2' ⊆ T2 := Subset.trans hT2'_sub hT1_sub
  have hT2'_inj : (T2' : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) :=
    hT2_inj.mono (by exact_mod_cast hT2'_sub2)
  have hT2'_x : ∀ t ∈ T2', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 := fun t ht =>
    (hT2_prop t (hT2'_sub2 ht)).2.2.2.2.2.2.1
  let B2p := T2'.filter (fun t => (t.1 : ℝ²) 1 - (2 : ℝ) * (t.1 : ℝ²) 0 = (t.2.1 : ℝ²) 1 - (2 : ℝ) * (t.2.1 : ℝ²) 0)
  let B2m := T2'.filter (fun t => (t.1 : ℝ²) 1 - (-2 : ℝ) * (t.1 : ℝ²) 0 = (t.2.1 : ℝ²) 1 - (-2 : ℝ) * (t.2.1 : ℝ²) 0)
  have hB2p : B2p.card ≤ S.card := h3 2 S T2' hT2'_inj hT2'_x
  have hB2m : B2m.card ≤ S.card := h3 (-2) S T2' hT2'_inj hT2'_x
  let T3 := T2' \ (B2p ∪ B2m)
  have hsplit : T2'.card ≤ T3.card + B2p.card + B2m.card := by
    have hsub : T2' ⊆ T3 ∪ (B2p ∪ B2m) := by
      intro t ht
      by_cases h : t ∈ B2p ∪ B2m
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, h⟩)
    calc T2'.card ≤ (T3 ∪ (B2p ∪ B2m)).card := card_le_card hsub
      _ ≤ T3.card + (B2p ∪ B2m).card := card_union_le _ _
      _ ≤ T3.card + (B2p.card + B2m.card) := Nat.add_le_add_left (card_union_le _ _) _
      _ = T3.card + B2p.card + B2m.card := by omega
  have hT3_card : (ρ / 8) * (n : ℝ) ^ 2 ≤ (T3.card : ℝ) := by
    have hspR : (T2'.card : ℝ) ≤ (T3.card : ℝ) + (B2p.card : ℝ) + (B2m.card : ℝ) := by
      exact_mod_cast hsplit
    have hSnR : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    have hBpR : (B2p.card : ℝ) ≤ (n : ℝ) := le_trans (by exact_mod_cast hB2p) hSnR
    have hBmR : (B2m.card : ℝ) ≤ (n : ℝ) := le_trans (by exact_mod_cast hB2m) hSnR
    have hn_ceil : (16 / ρ : ℝ) ≤ (n : ℝ) := by
      have h1n : Nat.ceil (16 / ρ) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
      exact le_trans (Nat.le_ceil (16 / ρ)) (by exact_mod_cast h1n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_trans (le_max_right _ _) hn)
      exact_mod_cast this
    have h2n : 2 * (n : ℝ) ≤ (ρ / 8) * (n : ℝ) ^ 2 := by
      have hmul : 16 ≤ ρ * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn_ceil (le_of_lt hρ)
        rwa [mul_div_cancel₀ _ (ne_of_gt hρ)] at this
      nlinarith
    linarith
  have hT3_sub : T3 ⊆ T2 := Subset.trans sdiff_subset hT2'_sub2
  have hT3_inj : (T3 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) :=
    hT2_inj.mono (by exact_mod_cast hT3_sub)
  have hS1_ge : (ρ / 8) * (n : ℝ) ≤ (S1.card : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hS2_ge : (ρ / 8) * (n : ℝ) ≤ (S2.card : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  refine hN₄ n (le_trans (le_max_left _ _) hn) S S1 S2 hSn hS1_sub hS2_sub hS1_ge hS2_ge
    F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T3 hT3_card hT3_inj ?_
  intro t ht
  have ht3 := mem_sdiff.mp ht
  have ht2' := mem_filter.mp ht3.1
  have ht1 := mem_filter.mp ht2'.1
  have hp := hT2_prop t (hT3_sub ht)
  refine ⟨ht1.2, ht2'.2, hp.1, hp.2.1, hp.2.2.1,
    hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
    ?_, ?_, hp.2.2.2.2.2.2.2.2.2.1⟩
  · intro hEq
    exact ht3.2 (mem_union_left _ (mem_filter.mpr ⟨ht3.1, hEq⟩))
  · intro hEq
    exact ht3.2 (mem_union_right _ (mem_filter.mpr ⟨ht3.1, by linarith⟩))

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R3
