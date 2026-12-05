import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R7
open scoped Classical Finset

/-- Index each rich secant by its extreme abscissae and record its middle
two abscissae. The resulting four-element edges form a linear hypergraph. -/
def H1 : Prop :=
  ∀ (U W : Finset ℝ²) (X : Finset ℝ) (f : ℝ → ℝ),
    W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
    (∀ x ∈ X, !₂[x, f x] ∈ W) →
    ∃ (E : Finset (ℝ × ℝ)) (y z : ℝ × ℝ → ℝ),
      E ⊆ X ×ˢ X ∧
      ((X ×ˢ X).filter (fun ab => ab.1 ≠ ab.2 ∧
        4 ≤ (X.filter (fun t => (ab.2 - ab.1) * (f t - f ab.1) =
          (f ab.2 - f ab.1) * (t - ab.1))).card)).card = 12 * E.card ∧
      (∀ e ∈ E, y e ∈ X ∧ z e ∈ X ∧ e.1 < y e ∧ y e < z e ∧ z e < e.2 ∧
        ∀ t ∈ ({y e, z e} : Finset ℝ), (e.2 - e.1) * (f t - f e.1) =
          (f e.2 - f e.1) * (t - e.1)) ∧
      ∀ e ∈ E, ∀ d ∈ E, e ≠ d →
        (({e.1, y e, z e, e.2} : Finset ℝ) ∩ {d.1, y d, z d, d.2}).card ≤ 1

/-- A dense linear family of ordered quadruples has a positive density
subfamily crossing three common cuts. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
    ∀ (n : ℕ) (X : Finset ℝ) (E : Finset (ℝ × ℝ)) (y z : ℝ × ℝ → ℝ),
    M ≤ n → X.card ≤ n → E ⊆ X ×ˢ X →
    (∀ e ∈ E, y e ∈ X ∧ z e ∈ X ∧ e.1 < y e ∧ y e < z e ∧ z e < e.2) →
    (∀ e ∈ E, ∀ d ∈ E, e ≠ d →
      (({e.1, y e, z e, e.2} : Finset ℝ) ∩ {d.1, y d, z d, d.2}).card ≤ 1) →
    δ * (n : ℝ)^2 ≤ E.card →
    ∃ a b c : ℝ, a < b ∧ b < c ∧ η * (n : ℝ)^2 ≤
      ((E.filter (fun e => e.1 < a ∧ a ≤ y e ∧ y e < b ∧
        b ≤ z e ∧ z e < c ∧ c ≤ e.2)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro hgeom hcuts ε hε
  obtain ⟨η, hη, M, hM⟩ := hcuts (ε / 12) (by positivity)
  refine ⟨η, hη, M, ?_⟩
  intro U W X f hn hWU hnc hg hd
  obtain ⟨E, y, z, hE, hcount, hedge, hlinear⟩ := hgeom U W X f hWU hnc hg
  have hsize : X.card ≤ W.card := by
    apply Finset.card_le_card_of_injOn (fun x => !₂[x, f x]) hg
    intro x hx u hu he
    simpa using congrArg (fun p : ℝ² => p 0) he
  rw [hcount, Nat.cast_mul, Nat.cast_ofNat] at hd
  obtain ⟨a, b, c, hab, hbc, hmany⟩ := hM W.card X E y z hn hsize hE
    (fun e he => by obtain ⟨hy, hz, h1, h2, h3, _⟩ := hedge e he
                    exact ⟨hy, hz, h1, h2, h3⟩) hlinear (by linarith)
  refine ⟨a, b, c, hab, hbc, hmany.trans ?_⟩
  exact_mod_cast Finset.card_le_card (by
    intro e he
    obtain ⟨he, ha, hay, hyb, hbz, hzc, hc⟩ := Finset.mem_filter.mp he
    obtain ⟨hy, hz, _, _, _, hline⟩ := hedge e he
    exact Finset.mem_filter.mpr ⟨hE he, ha, hc, y e, hy, hay, hyb,
      z e, hz, hbz, hzc, hline⟩)

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1
