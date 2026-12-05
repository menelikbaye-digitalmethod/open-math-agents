import OMAReductions.R_Erdos101_erdos_101_R12

-- Reduction Erdos101.erdos_101.R12.H2.R1 of step Erdos101.erdos_101.R12.H2
-- Credit: @Oceanswave

/-!
# Linear-Space Packing, Endpoint/Interior Balance, and Dyadic Bucketing (`R12.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R12.H2` (sparsity of minimum-degree five-free, `C_4`-free,
canonically convex-ordered four-tuple linear spaces satisfying the Grassmann-Plücker syzygy)
into three components:
1. `H1`: Pair-packing conservation `12 * |Q| ≤ |S| * (|S| - 1)`, star degree cap
   `3 * deg_Q(p) ≤ |S| - 1`, exact endpoint and interior incidence conservation
   (`∑ deg_end = 2 * |Q|`, `∑ deg_int = 2 * |Q|`), and Cauchy-Schwarz hinge energy
   `16 * |Q|^2 ≤ |S| * ∑ deg_Q(p)^2`.
2. `H2`: Dyadic point-degree bucketing extracting a linear-size near-regular subset `W ⊆ S` and
   scale `D ∈ [c * |S|, |S| / 3]` with `D ≤ deg_Q(p) < 2 * D` on `W`.
3. `H3`: Grassmann-Plücker convex-ordered linear-space sparsity equipped with `H1` and `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R12_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Pair-packing conservation, star degree cap, endpoint/interior incidence balance, and
Cauchy-Schwarz hinge energy for `C_4`-free ordered four-tuple linear spaces. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
    (∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) →
    (∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
    12 * Q.card ≤ S.card * (S.card - 1) ∧
    (∀ p ∈ S, 3 * (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ≤
      S.card - 1) ∧
    (∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card = 2 * Q.card) ∧
    (∑ p ∈ S, (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card = 2 * Q.card) ∧
    16 * Q.card ^ 2 ≤ S.card *
      ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ^ 2

/-- Dyadic point-degree bucketing on minimum-degree ordered four-tuple linear spaces. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)), N ≤ S.card →
      (∀ p ∈ S, 3 * (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ≤
        S.card - 1) →
      (∀ p ∈ S, η * (S.card : ℝ) ≤
        (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card) →
      ∃ W : Finset ℝ², ∃ D : ℕ,
        W ⊆ S ∧ c * (S.card : ℝ) ≤ (W.card : ℝ) ∧
        c * (S.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ S.card ∧
        c * (S.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
        ∀ p ∈ W,
          D ≤ (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ∧
          (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card < 2 * D

/-- Sparsity of Grassmann-Plücker convex-ordered four-tuple linear spaces equipped with
pair-packing conservation, endpoint/interior incidence balance, hinge energy, and a dyadic bucket. -/
def H3 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (W : Finset ℝ²) (D : ℕ), N ≤ S.card →
      let χ (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
      let deg (p : ℝ²) : ℕ := (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card
      (∀ G : Finset ℝ², G ⊆ S → G.card = 5 → ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, χ a b c = 0)) →
      (∀ o ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        χ o a b * χ o c d - χ o a c * χ o b d + χ o a d * χ o b c = 0) →
      (∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      (∀ p ∈ S, η * (S.card : ℝ) ≤ deg p) →
      12 * Q.card ≤ S.card * (S.card - 1) →
      (∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card = 2 * Q.card) →
      (∑ p ∈ S, (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card = 2 * Q.card) →
      16 * Q.card ^ 2 ≤ S.card * ∑ p ∈ S, (deg p) ^ 2 →
      W ⊆ S → c * (S.card : ℝ) ≤ (W.card : ℝ) → c * (S.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ S.card →
      c * (S.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) →
      (∀ p ∈ W, D ≤ deg p ∧ deg p < 2 * D) →
      (Q.card : ℝ) < η * (S.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R12.H2 := by
  intro h1 h2 h3 η hη
  obtain ⟨c, hc, N1, hbuck⟩ := h2 η hη
  obtain ⟨N2, hsparse⟩ := h3 η c hη hc
  refine ⟨max N1 N2, fun S Q hN h5 hGP hQord hQuniq hmindeg => ?_⟩
  have hQdist : ∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro q hq
    have h := hQord q hq
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hpack, hstar, hend, hint, henergy⟩ := h1 S Q hQdist hQuniq
  obtain ⟨W, D, hWS, hWcard, hDge, hDle, hWD, hWdeg⟩ :=
    hbuck S Q ((le_max_left N1 N2).trans hN) hstar hmindeg
  exact hsparse S Q W D ((le_max_right N1 N2).trans hN) h5 hGP hQord hQuniq hmindeg
    hpack hend hint henergy hWS hWcard hDge hDle hWD hWdeg

end OMA.R_Erdos101_erdos_101_R12_H2_R1
