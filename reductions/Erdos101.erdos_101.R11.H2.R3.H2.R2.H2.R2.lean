import OMAReductions.R_Erdos101_erdos_101_R11_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2_H2_R2

open scoped Classical

/-- Peeling vertices of low degree from a dense linear four-uniform incidence
system leaves an arbitrarily large subsystem of high minimum degree. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ N : ℕ,
    ∀ (L V : Finset (ℝ × ℝ)) (I : (ℝ × ℝ) → (ℝ × ℝ) → Prop)
      [DecidableRel I], N ≤ L.card →
      (∀ p ∈ V, (L.filter (I p)).card = 4) →
      (∀ p ∈ V, ∀ q ∈ V, p ≠ q → (L.filter (fun l => I p l ∧ I q l)).card ≤ 1) →
      δ * (L.card : ℝ) ^ 2 ≤ V.card →
      ∃ A ⊆ L, ∃ B ⊆ V, M ≤ A.card ∧
        (∀ p ∈ B, (A.filter (I p)).card = 4) ∧
        ∀ l ∈ A, δ * (A.card : ℝ) / 2 ≤ (B.filter (fun p => I p l)).card

/-- A sufficiently large bounded-multiplicity arrangement contains a line
with few fourfold points, measured relative to its number of lines. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ A B : Finset (ℝ × ℝ), M ≤ A.card →
    Set.InjOn Prod.fst (A : Set (ℝ × ℝ)) →
    (∀ x y : ℝ, (A.filter (fun l => y = l.1 * x + l.2)).card ≤ 4) →
    (∀ p ∈ B, (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 4) →
    ∃ l ∈ A, ((B.filter (fun p => p.2 = l.1 * p.1 + l.2)).card : ℝ) < η * A.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2.H2 := by
  classical
  intro peel sparse δ hd
  obtain ⟨M, localBound⟩ := sparse (δ / 2) (by positivity)
  obtain ⟨N, core⟩ := peel δ hd M
  refine ⟨N, ?_⟩
  intro L V hn hinj hmax hfour
  by_contra! dense
  let I := fun (p l : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  have linear : ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
      (L.filter (fun l => I p l ∧ I q l)).card ≤ 1 := by
    intro p _ q _ hpq
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haL, hap, haq⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbL, hbp, hbq⟩ := Finset.mem_filter.mp hb
    dsimp [I] at hap haq hbp hbq
    have hx : p.1 ≠ q.1 := by
      intro he
      exact hpq (Prod.ext he (by rw [hap, haq, he]))
    apply hinj haL hbL
    change a.1 = b.1
    have hz : (a.1 - b.1) * (p.1 - q.1) = 0 := by
      linarith only [hap, haq, hbp, hbq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hx))
  obtain ⟨A, hA, B, _, hm, hf, hdeg⟩ := core L V I hn hfour linear dense
  obtain ⟨l, hl, hlow⟩ := localBound A B hm (hinj.mono hA) (by
    intro x y
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hA)).trans (hmax x y)) hf
  have hh := hdeg l hl
  dsimp [I] at hh
  linarith

end OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2_H2_R2
