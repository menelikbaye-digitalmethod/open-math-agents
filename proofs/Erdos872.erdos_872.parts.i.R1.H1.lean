import OMAReductions.R_Erdos872_erdos_872_parts_i_R1

namespace Erdos872Bridge

open Erdos872

lemma pool_empty_terminal {n : ℕ} (p : GamePos n) (h : p.pool.card = 0) :
    ¬ (legalMoves p).Nonempty := by
  rintro ⟨x, hx⟩
  have := (mem_legalMoves.mp hx).1
  rw [Finset.card_eq_zero] at h
  simp [h] at this

lemma pool_card_apply {n : ℕ} (p : GamePos n) (x : ℕ) (hx : x ∈ legalMoves p) :
    (applyMove p x).pool.card + 1 = p.pool.card := by
  have hxp := (mem_legalMoves.mp hx).1
  have h3 : 0 < p.pool.card := Finset.card_pos.mpr ⟨x, hxp⟩
  simp only [applyMove, Finset.card_erase_of_mem hxp]
  omega

lemma value_max {n : ℕ} (f : ℕ) (p : GamePos n) (h : (legalMoves p).Nonempty)
    (x : ℕ) (hx : x ∈ legalMoves p) :
    gameValueAux f false (applyMove p x) ≤ gameValueAux (f + 1) true p := by
  rw [gameValueAux, dif_pos h]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun y => gameValueAux f (!true) (applyMove p y)) hx)

lemma value_min {n : ℕ} (f T : ℕ) (p : GamePos n) (h : (legalMoves p).Nonempty)
    (hall : ∀ y ∈ legalMoves p, T ≤ gameValueAux f true (applyMove p y)) :
    T ≤ gameValueAux (f + 1) false p := by
  rw [gameValueAux, dif_pos h]
  simp only [Bool.false_eq_true, if_false]
  apply Finset.le_min'
  intro v hv
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  exact hall y hy

lemma value_terminal {n : ℕ} (f : ℕ) (t : Bool) (p : GamePos n)
    (h : ¬ (legalMoves p).Nonempty) :
    gameValueAux f t p = p.claimed.card := by
  cases f with
  | zero => rfl
  | succ f => rw [gameValueAux, dif_neg h]

theorem sound {n : ℕ} (T : ℕ) (Inv : GamePos n → Prop) (σ : GamePos n → ℕ)
    (hstep : ∀ p : GamePos n, Inv p →
          ((legalMoves p).Nonempty →
            σ p ∈ legalMoves p ∧
            let p₁ := applyMove p (σ p)
            ((legalMoves p₁).Nonempty →
              ∀ y ∈ legalMoves p₁, Inv (applyMove p₁ y)) ∧
            (¬ (legalMoves p₁).Nonempty → T ≤ p₁.claimed.card)) ∧
          (¬ (legalMoves p).Nonempty → T ≤ p.claimed.card)) :
    ∀ fuel : ℕ, ∀ p : GamePos n, Inv p → p.pool.card ≤ fuel →
      T ≤ gameValueAux fuel true p := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro p hp hcard
  obtain ⟨hmove, hterm⟩ := hstep p hp
  by_cases hne : (legalMoves p).Nonempty
  swap
  · rw [value_terminal _ _ _ hne]; exact hterm hne
  obtain ⟨hσ, hshort, hend⟩ := hmove hne
  have hc1 := pool_card_apply p (σ p) hσ
  cases fuel with
  | zero => omega
  | succ f =>
    refine le_trans ?_ (value_max f p hne (σ p) hσ)
    by_cases hne1 : (legalMoves (applyMove p (σ p))).Nonempty
    swap
    · rw [value_terminal _ _ _ hne1]; exact hend hne1
    cases f with
    | zero =>
      exact absurd hne1 (pool_empty_terminal _ (by omega))
    | succ g =>
      apply value_min g T _ hne1
      intro y hy
      have hc2 := pool_card_apply _ y hy
      exact ih g (by omega) _ (hshort hne1 y hy) (by omega)

end Erdos872Bridge

theorem OMA.solution : OMA.R_Erdos872_erdos_872_parts_i_R1.H1 := by
  rintro ⟨K, N, hK, hcert⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / (K : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨T, hT, Inv, σ, hstart, hstep⟩ := hcert n hn
  have hL : T ≤ Erdos872.L n :=
    Erdos872Bridge.sound T Inv σ hstep _ _ hstart le_rfl
  have hLr : (T : ℝ) ≤ (Erdos872.L n : ℝ) := by exact_mod_cast hL
  have hTr : (n : ℝ) ≤ (K : ℝ) * (T : ℝ) := by exact_mod_cast hT
  rw [ge_iff_le, one_div_mul_eq_div, div_le_iff₀ hK']
  nlinarith
