import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Support-Size Lower Bounds, Diagonal Slope Excision, and Core Peeling (`R3`) for `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3`

We decompose the disjoint-support oblique Elekes-Szabó surface extraction step into four load-bearing parts:
1. `H1`: Linear lower bounds `ρ * n ≤ |V1|, |V2|, |V3|` deduced from line-injective collinear triple density.
2. `H2`: Arbitrary-slope parallel-pencil triple cap (`≤ |S|` per slope), applied at slopes `1` and `-1`.
3. `H3`: 3-coordinate iterative degree peeling extracting a uniform-linear-minimum-degree core `T3 ⊆ T2`.
4. `H4`: Surface extraction restricted to linear-size `V1, V2, V3`, slope-`±1`-free,
   uniform-linear-minimum-degree disjoint-support oblique triple systems.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical EuclideanGeometry

/-- Support-part linear-size lower bounds from line-injective collinear triple density. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ n : ℕ, ∀ S V1 V2 V3 : Finset ℝ², S.card ≤ n →
    V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
    ∀ T : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
      (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
      (∀ t ∈ T, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 ∧
        (t.1 : ℝ²) ≠ (t.2.1 : ℝ²) ∧ (t.1 : ℝ²) ≠ (t.2.2 : ℝ²) ∧ (t.2.1 : ℝ²) ≠ (t.2.2 : ℝ²) ∧
        Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
      ρ * (n : ℝ) ≤ (V1.card : ℝ) ∧ ρ * (n : ℝ) ≤ (V2.card : ℝ) ∧ ρ * (n : ℝ) ≤ (V3.card : ℝ)

/-- Arbitrary-slope parallel-pencil cap for line-injective non-vertical triple systems. -/
def H2 : Prop :=
  ∀ (m : ℝ) (S : Finset ℝ²) (T : Finset (S × S × S)),
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0) →
    (T.filter (fun t =>
      (t.1 : ℝ²) 1 - m * (t.1 : ℝ²) 0 = (t.2.1 : ℝ²) 1 - m * (t.2.1 : ℝ²) 0)).card ≤ S.card

/-- 3-coordinate iterative degree peeling on dense triple systems in `S × S × S`. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ n : ℕ, ∀ S : Finset ℝ², S.card ≤ n →
    ∀ T : Finset (S × S × S), η * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
      ∃ T' ⊆ T, (η / 2) * (n : ℝ) ^ 2 ≤ (T'.card : ℝ) ∧
        ∀ t ∈ T',
          (η / 6) * (n : ℝ) ≤ ((T'.filter (fun u => u.1 = t.1)).card : ℝ) ∧
          (η / 6) * (n : ℝ) ≤ ((T'.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
          (η / 6) * (n : ℝ) ≤ ((T'.filter (fun u => u.2.2 = t.2.2)).card : ℝ)

/-- Open core: Elekes-Szabó surface extraction on linear-size disjoint supports,
slope-`±1`-free oblique triples with uniform linear minimum degree. -/
def H4 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S V1 V2 V3 : Finset ℝ², S.card ≤ n →
  V1 ⊆ S → V2 ⊆ S → V3 ⊆ S → Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
  ρ * n ≤ V1.card → ρ * n ≤ V2.card → ρ * n ≤ V3.card →
  ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  ∀ T : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T, let a : ℝ² := t.1; let b : ℝ² := t.2.1; let c : ℝ² := t.2.2
  a ∈ V1 ∧ b ∈ V2 ∧ c ∈ V3 ∧ ev a F = 0 ∧ ev b G = 0 ∧ ev c H = 0 ∧
  a 0 ≠ b 0 ∧ a 0 ≠ c 0 ∧ b 0 ≠ c 0 ∧ a 1 ≠ b 1 ∧ a 1 ≠ c 1 ∧ b 1 ≠ c 1 ∧
  a 1 - a 0 ≠ b 1 - b 0 ∧ a 1 + a 0 ≠ b 1 + b 0 ∧ Collinear ℝ ({a, b, c} : Set ℝ²) ∧
  (ρ / 3) * n ≤ (T.filter (·.1 = t.1)).card ∧ (ρ / 3) * n ≤ (T.filter (·.2.1 = t.2.1)).card ∧
  (ρ / 3) * n ≤ (T.filter (·.2.2 = t.2.2)).card) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro h1 h2 h3 h4 d ρ hρ
  obtain ⟨N₄, hN₄⟩ := h4 d (ρ / 4) (by linarith)
  refine ⟨max N₄ (Nat.ceil (4 / ρ) + 1), ?_⟩
  intro n hn S V1 V2 V3 hSn hV1 hV2 hV3 hd12 hd13 hd23
    F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T2 hT2_card hT2_inj hT2_prop
  have hT2_x : ∀ t ∈ T2, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 := fun t ht =>
    (hT2_prop t ht).2.2.2.2.2.2.1
  have hV_sizes := h1 ρ hρ n S V1 V2 V3 hSn hV1 hV2 hV3 T2 hT2_card hT2_inj (fun t ht => by
    have hp := hT2_prop t ht
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, ?_, ?_, hp.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · intro h; exact hp.2.2.2.2.2.2.1 (congrArg (fun p : ℝ² => p 0) h)
    · intro h; exact hp.2.2.2.2.2.2.2.1 (congrArg (fun p : ℝ² => p 0) h)
    · intro h; exact hp.2.2.2.2.2.2.2.2.1 (congrArg (fun p : ℝ² => p 0) h))
  let Bp := T2.filter (fun t => (t.1 : ℝ²) 1 - (1 : ℝ) * (t.1 : ℝ²) 0 = (t.2.1 : ℝ²) 1 - (1 : ℝ) * (t.2.1 : ℝ²) 0)
  let Bm := T2.filter (fun t => (t.1 : ℝ²) 1 - (-1 : ℝ) * (t.1 : ℝ²) 0 = (t.2.1 : ℝ²) 1 - (-1 : ℝ) * (t.2.1 : ℝ²) 0)
  have hBp : Bp.card ≤ S.card := h2 1 S T2 hT2_inj hT2_x
  have hBm : Bm.card ≤ S.card := h2 (-1) S T2 hT2_inj hT2_x
  let T3 := T2 \ (Bp ∪ Bm)
  have hsplit : T2.card ≤ T3.card + Bp.card + Bm.card := by
    have hsub : T2 ⊆ T3 ∪ (Bp ∪ Bm) := by
      intro t ht
      by_cases h : t ∈ Bp ∪ Bm
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, h⟩)
    calc T2.card ≤ (T3 ∪ (Bp ∪ Bm)).card := card_le_card hsub
      _ ≤ T3.card + (Bp ∪ Bm).card := card_union_le _ _
      _ ≤ T3.card + (Bp.card + Bm.card) := Nat.add_le_add_left (card_union_le _ _) _
      _ = T3.card + Bp.card + Bm.card := by omega
  have hT3_dense : (ρ / 2) * (n : ℝ) ^ 2 ≤ (T3.card : ℝ) := by
    have hspR : (T2.card : ℝ) ≤ (T3.card : ℝ) + (Bp.card : ℝ) + (Bm.card : ℝ) := by exact_mod_cast hsplit
    have hSnR : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    have hBpR : (Bp.card : ℝ) ≤ (n : ℝ) := le_trans (by exact_mod_cast hBp) hSnR
    have hBmR : (Bm.card : ℝ) ≤ (n : ℝ) := le_trans (by exact_mod_cast hBm) hSnR
    have hn_ceil : (4 / ρ : ℝ) ≤ (n : ℝ) := by
      have h1n : Nat.ceil (4 / ρ) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
      exact le_trans (Nat.le_ceil (4 / ρ)) (by exact_mod_cast h1n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_trans (le_max_right _ _) hn)
      exact_mod_cast this
    have h2n : 2 * (n : ℝ) ≤ (ρ / 2) * (n : ℝ) ^ 2 := by
      have hmul : 4 ≤ ρ * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn_ceil (le_of_lt hρ)
        rwa [mul_div_cancel₀ _ (ne_of_gt hρ)] at this
      nlinarith
    linarith
  obtain ⟨T4, hT4_sub, hT4_card, hT4_deg⟩ := h3 (ρ / 2) (by linarith) n S hSn T3 hT3_dense
  have hT4_sub2 : T4 ⊆ T2 := Subset.trans hT4_sub sdiff_subset
  have hT4_inj : (T4 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) :=
    hT2_inj.mono (by exact_mod_cast hT4_sub2)
  have hT4_card' : (ρ / 4) * (n : ℝ) ^ 2 ≤ (T4.card : ℝ) := by linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  refine hN₄ n (le_trans (le_max_left _ _) hn) S V1 V2 V3 hSn hV1 hV2 hV3 hd12 hd13 hd23
    (by nlinarith [hV_sizes.1]) (by nlinarith [hV_sizes.2.1]) (by nlinarith [hV_sizes.2.2])
    F G H hFi hGi hHi hF2 hG2 hH2 hFd hGd hHd T4 hT4_card' hT4_inj ?_
  intro t ht
  have ht3 := mem_sdiff.mp (hT4_sub ht)
  have hp := hT2_prop t (hT4_sub2 ht)
  have hdeg := hT4_deg t ht
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, ?_, hp.2.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · intro hEq
    exact ht3.2 (mem_union_left _ (mem_filter.mpr ⟨ht3.1, by linarith⟩))
  · intro hEq
    exact ht3.2 (mem_union_right _ (mem_filter.mpr ⟨ht3.1, by linarith⟩))
  · linarith [hdeg.1]
  · linarith [hdeg.2.1]
  · linarith [hdeg.2.2]

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3
