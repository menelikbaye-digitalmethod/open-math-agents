import OMAReductions.R_Erdos101_erdos_101_R1

/-!
Fix a degree d before examining the marked points. Either many of them
lie on a degree-d curve, or a list of marked points determines all
degree-d polynomials and still shares a linear-sized set of four-point
neighbours. The first step is finite-dimensional interpolation with
successive common-neighbour selection. The second is the residual
geometric capture problem for those determining anchors.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- A finite incidence and interpolation alternative with a specified degree. -/
def H1 : Prop :=
  ∀ (S T : Finset ℝ²) (k d : ℕ), T.Nonempty → S.Nonempty → T ⊆ S →
    (∀ a ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), S.card ≤ k*A.card ∧
      ∀ L ∈ A, a ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      T.card < 4*k*(T.filter fun a => eval (fun i => a i) F = 0).card) ∨
    (∃ as : List ℝ², as.length = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
      (∀ a ∈ as, a ∈ T) ∧
      (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
        (∀ a ∈ as, eval (fun i => a i) F = 0) → F = 0) ∧
      ∃ W ⊆ S, S.card ≤ (2*k)*(4*k)^as.length * W.card ∧
        ∀ a ∈ as, ∀ w ∈ W, a ≠ w ∧ line[ℝ,a,w] ∈ linesWithPointsFor 4 (S : Set ℝ²))

/-- Remaining geometry when marked interpolation points have many common neighbours. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ k : ℕ, 0 < k → ∃ d e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ as : List ℝ², as.length = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
      (∀ a ∈ as, a ∈ T) ∧
      (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
        (∀ a ∈ as, eval (fun i => a i) F = 0) → F = 0) ∧
      ∃ W ⊆ S, S.card ≤ (2*k)*(4*k)^as.length * W.card ∧
        ∀ a ∈ as, ∀ w ∈ W, a ≠ w ∧ line[ℝ,a,w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
        c * S.card ≤ (T.filter fun p => eval (fun i => p i) F = 0).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H1 := by
  intro extract geometry τ positive
  obtain ⟨k,hk⟩ := exists_nat_gt (1/τ)
  have kpos : (0:ℝ) < k := lt_trans (one_div_pos.mpr positive) hk
  have large : 1 ≤ (k:ℝ)*τ := ((div_lt_iff₀ positive).mp hk).le
  have denom : 0 < 4*(k:ℝ) := by positivity
  obtain ⟨d,e,c,hc,N,endgame⟩ := geometry τ positive k (by exact_mod_cast kpos)
  refine ⟨max d e,min (τ/(4*k)) c,lt_min (div_pos positive denom) hc,max N 1,?_⟩
  intro S T hN hTS hlines hd rich
  have hS : 0 < S.card := (le_max_right N 1).trans hN
  have hT : 0 < (T.card:ℝ) := lt_of_lt_of_le (mul_pos positive (by exact_mod_cast hS)) hd
  have scale {x : ℕ} (hx : τ*S.card ≤ x) : S.card ≤ k*x := by
    have realI : (S.card:ℝ) ≤ (k:ℝ)*x := by
      calc (S.card:ℝ) = 1 * S.card := by ring
           _ ≤ ((k:ℝ)*τ)*S.card := mul_le_mul_of_nonneg_right large (by positivity)
           _ = (k:ℝ)*(τ*S.card) := by ring
           _ ≤ (k:ℝ)*x := mul_le_mul_of_nonneg_left hx kpos.le
    exact_mod_cast realI
  have packs (p) (hp : p ∈ T) := rich p hp
  rcases extract S T k d (card_pos.mp (by exact_mod_cast hT)) (card_pos.mp hS) hTS
      (fun p hp => by obtain ⟨A,ha,rest⟩ := packs p hp; exact ⟨A,scale ha,rest⟩) with
    ⟨F,nz,deg,many⟩ | anchored
  · refine ⟨F,nz,deg.trans (le_max_left _ _),?_⟩
    have cm : (T.card:ℝ) ≤ (4*(k:ℝ))*((T.filter fun p => eval (fun i => p i) F = 0).card:ℝ) := by
      exact_mod_cast many.le
    calc min (τ/(4*k)) c * S.card ≤ (τ/(4*k))*S.card :=
           mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
         _ = τ*S.card/(4*k) := by ring
         _ ≤ _ := (div_le_iff₀ denom).mpr (by simpa [mul_comm] using hd.trans cm)
  · obtain ⟨F,nz,deg,many⟩ := endgame S T ((le_max_left N 1).trans hN) hTS hlines hd rich anchored
    exact ⟨F,nz,deg.trans (le_max_right _ _),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans many⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R6
