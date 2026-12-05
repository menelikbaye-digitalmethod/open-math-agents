import OMAReductions.R_Erdos101_erdos_101_R15_H2_R1

-- Reduction Erdos101.erdos_101.R15.H2.R1.H2.R1 of step Erdos101.erdos_101.R15.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Threshold Elimination (`η > 1/12`, `ρ ≥ 1`) and Projective Two-Center Grid-Chart Reduction (`Erdos101.erdos_101.R15.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R15_H2_R1.H2` by proving unconditionally:
1. **Steiner threshold elimination (`1 / 12 < η`)**: `12 * |L₄(S)| ≤ |S| * (|S| - 1) < |S|²`
   settles the entire regime `1 / 12 < η` unconditionally.
2. **Trivial density cutoff (`1 ≤ ρ`)**: Since `u ∈ S`, `T ⊆ S`, and `u ∉ T`, we have `|T| < |S|`,
   settling `1 ≤ ρ` unconditionally.
3. **Projective-to-affine reduction**: In the core regime `0 < η ≤ 1 / 12`, `0 < ρ < 1`, sending
   the two heavy centers `(u, v)` to infinity via `H1` converts `(S, T)` into a five-free affine
   configuration `(P, T', L)` with vertical/horizontal cap `≤ 3`, affine cap `≤ 4`, a linear
   3-row/3-column grid core `T' ⊆ P`, and quadratic four-point affine lines `L`.
-/

namespace OMA.R_Erdos101_erdos_101_R15_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Projective-to-affine two-center chart theorem: sending distinct centers `u, v ∈ S` to infinity
along the horizontal and vertical directions maps `S \ line[u, v]` to an affine configuration
`(P, T', L)` with vertical/horizontal cap `≤ 3`, affine-line cap `≤ 4`, 3-row/3-column grid core
`T' ⊆ P`, and `|L₄(S)| ≤ |L| + 4 * |S|`. -/
def H1 : Prop :=
  ∀ S T : Finset ℝ², ∀ u v : ℝ²,
    NonCollinearFor 5 (S : Set ℝ²) →
    u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
    (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x]) →
    ∃ P T' L : Finset (ℝ × ℝ),
      P.card ≤ S.card ∧
      S.card ≤ P.card + 4 ∧
      T' ⊆ P ∧
      T.card ≤ T'.card + 4 ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3)

/-- Core: subquadratic sparsity of four-point non-vertical affine lines on five-free planar sets
with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P T' L : Finset (ℝ × ℝ),
      N ≤ P.card → T' ⊆ P →
      η * (P.card : ℝ) ≤ (T'.card : ℝ) →
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) →
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) →
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3) →
      (L.card : ℝ) < η * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R15_H2_R1.H2 := by
  intro hchart hcore η ρ hη hρ
  by_cases hηbig : 1 / 12 < η
  · refine ⟨1, fun S T u v hS _ h12 hL4 _ _ _ _ _ _ _ => ?_⟩
    have hSpos : 0 < S.card := by omega
    have h12r : 12 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
        (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      have hnat : 12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) := h12
      have hc : (12 : ℝ) * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
          (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub hSpos, Nat.cast_one] at hc
    have hSr : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
    nlinarith
  · by_cases hρbig : 1 ≤ ρ
    · refine ⟨1, fun S T u v _ _ _ _ huS _ _ _ _ hTS hTprop => ?_⟩
      have hu_not_T : u ∉ T := fun huT => (hTprop u huT).1 rfl
      have hsub : T ⊆ S.erase u := fun x hx => Finset.mem_erase.mpr ⟨(hTprop x hx).1, hTS hx⟩
      have hlt : T.card < S.card := by
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem huS)
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
        omega
      have hltr : (T.card : ℝ) < (S.card : ℝ) := Nat.cast_lt.mpr hlt
      have hSr : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · let η' : ℝ := min (η / 2) (ρ / 2)
      have hη' : 0 < η' := lt_min (by positivity) (by positivity)
      have hη'_1 : η' ≤ η / 2 := min_le_left _ _
      have hη'_2 : η' ≤ ρ / 2 := min_le_right _ _
      obtain ⟨N0, hN0⟩ := hcore η' hη'
      refine ⟨max (N0 + 4) (max (Nat.ceil (8 / η) + 5) (Nat.ceil (8 / ρ) + 5)), ?_⟩
      intro S T u v hS hNC _ hL4 huS hvS huv _ _ hTS hTprop
      by_contra hge
      push Not at hge
      have hSpos : 0 < S.card := by omega
      have hSr : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
      have h8η : 8 / η ≤ (S.card : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (8 / η) ≤ S.card))
      have h4S : 4 * (S.card : ℝ) ≤ (η / 2) * (S.card : ℝ) ^ 2 := by
        have h8 : 8 ≤ η * (S.card : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left h8η hη.le
          rwa [mul_div_cancel₀ _ hη.ne'] at hm
        nlinarith
      have h8ρ : 8 / ρ ≤ (S.card : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (8 / ρ) ≤ S.card))
      have h4ρ : (4 : ℝ) ≤ (ρ / 2) * (S.card : ℝ) := by
        have h8 : 8 ≤ ρ * (S.card : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left h8ρ hρ.le
          rwa [mul_div_cancel₀ _ hρ.ne'] at hm
        linarith
      obtain ⟨P, T', L, hPleS, hSleP4, hT'sub, hTleT'4, hL4le, hcol3, hrow3, haff4, hL4c, hT'grid⟩ :=
        hchart S T u v hNC huS hvS huv hTS hTprop
      have hPN0 : N0 ≤ P.card := by omega
      have hPleSr : (P.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hPleS
      have hT'ge : η' * (P.card : ℝ) ≤ (T'.card : ℝ) := by
        have hT4r : (T.card : ℝ) ≤ (T'.card : ℝ) + 4 := by exact_mod_cast hTleT'4
        have h1 : (ρ / 2) * (S.card : ℝ) ≤ (T'.card : ℝ) := by linarith
        have h2 : η' * (P.card : ℝ) ≤ (ρ / 2) * (S.card : ℝ) :=
          mul_le_mul hη'_2 hPleSr (Nat.cast_nonneg _) (by positivity)
        exact h2.trans h1
      have hLge : η' * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
        have hL4r : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ (L.card : ℝ) + 4 * (S.card : ℝ) := by
          exact_mod_cast hL4le
        have h1 : (η / 2) * (S.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by linarith
        have hP2 : (P.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
        have h2 : η' * (P.card : ℝ) ^ 2 ≤ (η / 2) * (S.card : ℝ) ^ 2 :=
          mul_le_mul hη'_1 hP2 (by positivity) (by positivity)
        exact h2.trans h1
      have hlt := hN0 P T' L hPN0 hT'sub hT'ge hcol3 hrow3 haff4 hL4c hT'grid
      linarith

end OMA.R_Erdos101_erdos_101_R15_H2_R1_H2_R1
