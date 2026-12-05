import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3

/-!
# Irreducible Component Decomposition, Four-Partite Rainbow Extraction, and Core Regularization

Reduces `OMA.R_Erdos101_erdos_101_R1_H2_R3.H2` (four-point lines on a degree `[4, d]` curve
without points on line components) into four stages:
1. `H1`: Irreducible factorization cover of `Z(F)` by at most `d` irreducible divisors `G ∣ F`.
2. `H2`: Four-coloring rainbow extraction yielding pairwise disjoint `V0, V1, V2, V3 ⊆ S` and
   a subfamily `A` of rainbow four-point lines retaining at least `1 / 256` of all four-point lines.
3. `H3`: Four-tuple irreducible-component pigeonhole over `C^4` combined with iterative
   minimum-degree core peeling, producing irreducible components `G0, G1, G2, G3 ∈ C`, subsets
   `U_i ⊆ V_i ∩ Z(G_i)`, and a dense rainbow subfamily `B ⊆ A` where every surviving point in
   `U0 ∪ U1 ∪ U2 ∪ U3` has linear degree in `B`.
4. `H4`: Impossibility of such a regularized four-component rainbow configuration on irreducible
   curves with no point on a line component.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Every nonzero plane polynomial of degree at most `d` admits a finite cover of its zero
locus by at most `d` irreducible divisors of degree at most `d`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
      (∀ G ∈ C, Irreducible G ∧ G ∣ F ∧ G.totalDegree ≤ d) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0

/-- Four-coloring rainbow extraction: any finite planar set admits four pairwise disjoint
subsets capturing at least `1 / 256` of its four-point lines as rainbow lines. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ A : Finset (AffineSubspace ℝ ℝ²),
        (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ 256 * A.card ∧
        ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1

/-- Four-tuple component pigeonhole and iterative minimum-degree core peeling on a dense
four-partite rainbow family covered by at most `d` curves. -/
def H3 : Prop :=
  ∀ d n : ℕ, 0 < d → ∀ ρ : ℝ, 0 < ρ →
    ∀ S V0 V1 V2 V3 : Finset ℝ², S.card ≤ n → S.Nonempty →
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
        (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (n : ℝ) ^ 2 ≤ (A.card : ℝ) →
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (V0.filter (fun p => p ∈ L)).card = 1 ∧
            (V1.filter (fun p => p ∈ L)).card = 1 ∧
            (V2.filter (fun p => p ∈ L)).card = 1 ∧
            (V3.filter (fun p => p ∈ L)).card = 1) →
          ∃ G0 ∈ C, ∃ G1 ∈ C, ∃ G2 ∈ C, ∃ G3 ∈ C,
            ∃ U0 ⊆ V0, ∃ U1 ⊆ V1, ∃ U2 ⊆ V2, ∃ U3 ⊆ V3,
              (∀ p ∈ U0, eval (fun i => p i) G0 = 0) ∧
              (∀ p ∈ U1, eval (fun i => p i) G1 = 0) ∧
              (∀ p ∈ U2, eval (fun i => p i) G2 = 0) ∧
              (∀ p ∈ U3, eval (fun i => p i) G3 = 0) ∧
              ∃ B ⊆ A, (ρ / (2 * (d : ℝ) ^ 4)) * (n : ℝ) ^ 2 ≤ (B.card : ℝ) ∧
                (∀ L ∈ B,
                  (U0.filter (fun p => p ∈ L)).card = 1 ∧
                  (U1.filter (fun p => p ∈ L)).card = 1 ∧
                  (U2.filter (fun p => p ∈ L)).card = 1 ∧
                  (U3.filter (fun p => p ∈ L)).card = 1) ∧
                ∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3,
                  (ρ / (16 * (d : ℝ) ^ 4)) * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)

/-- Impossibility of a regularized dense four-partite rainbow family of four-point lines
supported on four irreducible bounded-degree curves with no point on a line component. -/
def H4 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S U0 U1 U2 U3 : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      U0 ⊆ S → U1 ⊆ S → U2 ⊆ S → U3 ⊆ S →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      ∀ G0 G1 G2 G3 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 → Irreducible G3 →
        G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d → G3.totalDegree ≤ d →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
        (∀ p ∈ U3, eval (fun i => p i) G3 = 0) →
        (∀ p ∈ U0, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G0 = 0) →
        (∀ p ∈ U1, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G1 = 0) →
        (∀ p ∈ U2, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G2 = 0) →
        (∀ p ∈ U3, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G3 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (n : ℝ) ^ 2 ≤ (B.card : ℝ) →
          (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (U0.filter (fun p => p ∈ L)).card = 1 ∧
            (U1.filter (fun p => p ∈ L)).card = 1 ∧
            (U2.filter (fun p => p ∈ L)).card = 1 ∧
            (U3.filter (fun p => p ∈ L)).card = 1) →
          (∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, η * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) →
          False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4 d ε hε
  by_cases hd0 : d = 0
  · refine ⟨0, fun n _ S _ _ F _ h4d hFd _ _ => by omega⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let ρ : ℝ := ε / 256
  have hρ : 0 < ρ := by positivity
  let η : ℝ := ρ / (16 * (d : ℝ) ^ 4)
  have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := h4 d η hη
  refine ⟨max N 1, ?_⟩
  intro n hn S hSn hcap F hFne hF4 hFd hSF hnoLine
  by_contra hgt
  push Not at hgt
  have hSne : S.Nonempty := by
    by_contra hSe
    rw [Finset.not_nonempty_iff_eq_empty] at hSe
    subst hSe
    have hempty : linesWithPointsFor 4 ((∅ : Finset ℝ²) : Set ℝ²) = ∅ := by
      ext L
      simp only [linesWithPointsFor, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨p, hp, _⟩, _⟩
      exact Finset.notMem_empty p hp
    rw [hempty, Set.ncard_empty, Nat.cast_zero] at hgt
    have : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨C, hCcard, hCprop, hCcov⟩ := h1 d F hFne hFd
  obtain ⟨V0, V1, V2, V3, hV0, hV1, hV2, hV3, hd01, hd02, hd03, hd12, hd13, hd23,
    A, hAcard, hArain⟩ := h2 S hcap
  have hAreal : ρ * (n : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    have h1r : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ 256 * (A.card : ℝ) := by
      exact_mod_cast hAcard
    dsimp only [ρ]
    linarith
  obtain ⟨G0, hG0C, G1, hG1C, G2, hG2C, G3, hG3C,
    U0, hU0V, U1, hU1V, U2, hU2V, U3, hU3V,
    hU0G, hU1G, hU2G, hU3G, B, hBA, hBcard, hBrain, hBdeg⟩ :=
    h3 d n hd_pos ρ hρ S V0 V1 V2 V3 hSn hSne hV0 hV1 hV2 hV3
      hd01 hd02 hd03 hd12 hd13 hd23 C hCcard (fun p hp => hCcov p (hSF p hp))
      A hAreal hArain
  have hnoLine_of_dvd : ∀ {G : MvPolynomial (Fin 2) ℝ}, G ∣ F →
      ∀ {U : Finset ℝ²}, U ⊆ S →
      ∀ p ∈ U, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
        ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G = 0 := by
    intro G hGF U hUS p hp ⟨x, y, hxy, hpL, hGL⟩
    obtain ⟨Q, hQ⟩ := hGF
    apply hnoLine p (hUS hp)
    refine ⟨x, y, hxy, hpL, fun q hq => ?_⟩
    rw [hQ, map_mul, hGL q hq, zero_mul]
  have hBcard_eta : η * (n : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    have hle : η ≤ ρ / (2 * (d : ℝ) ^ 4) := by
      dsimp only [η]
      have hd4 : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  exact hN n ((le_max_left _ _).trans hn) S U0 U1 U2 U3 hSn hcap
    (hU0V.trans hV0) (hU1V.trans hV1) (hU2V.trans hV2) (hU3V.trans hV3)
    (hd01.mono hU0V hU1V) (hd02.mono hU0V hU2V) (hd03.mono hU0V hU3V)
    (hd12.mono hU1V hU2V) (hd13.mono hU1V hU3V) (hd23.mono hU2V hU3V)
    G0 G1 G2 G3
    (hCprop G0 hG0C).1 (hCprop G1 hG1C).1 (hCprop G2 hG2C).1 (hCprop G3 hG3C).1
    (hCprop G0 hG0C).2.2 (hCprop G1 hG1C).2.2 (hCprop G2 hG2C).2.2 (hCprop G3 hG3C).2.2
    hU0G hU1G hU2G hU3G
    (hnoLine_of_dvd (hCprop G0 hG0C).2.1 (hU0V.trans hV0))
    (hnoLine_of_dvd (hCprop G1 hG1C).2.1 (hU1V.trans hV1))
    (hnoLine_of_dvd (hCprop G2 hG2C).2.1 (hU2V.trans hV2))
    (hnoLine_of_dvd (hCprop G3 hG3C).2.1 (hU3V.trans hV3))
    B hBcard_eta (fun L hL => ⟨(hArain L (hBA hL)).1, hBrain L hL⟩) hBdeg

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2
