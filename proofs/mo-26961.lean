import OMAStatements.S_mo_26961
import Mathlib

open OMA.S_mo_26961 Filter

private lemma visits_eq_zero_of_ge {L : ℕ} (p : ℕ → ℝ) (n j : ℕ) (hj : L ≤ j) :
    visits L p n j = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [visits, Nat.not_lt.mpr hj]

private lemma visits_nonneg {L : ℕ} {p : ℕ → ℝ} (hp : ∀ j < L, 0 < p j ∧ p j ≤ 1) :
    ∀ n j : ℕ, 0 ≤ visits L p n j
  | 0, _ => le_rfl
  | n + 1, j => by
    simp only [visits]
    split_ifs with hj hj0
    · subst hj0
      have h0 := hp 0 hj
      have h1 : 0 ≤ (1 - p 1) * visits L p n 1 := by
        by_cases h1L : 1 < L
        · exact mul_nonneg (by linarith [(hp 1 h1L).2]) (visits_nonneg hp n 1)
        · rw [visits_eq_zero_of_ge p n 1 (Nat.not_lt.mp h1L), mul_zero]
      have h00 : 0 ≤ (1 - p 0) * visits L p n 0 :=
        mul_nonneg (by linarith [h0.2]) (visits_nonneg hp n 0)
      linarith
    · have hjprev : j - 1 < L := by omega
      have hprev : 0 ≤ p (j - 1) * visits L p n (j - 1) :=
        mul_nonneg (le_of_lt (hp (j - 1) hjprev).1) (visits_nonneg hp n (j - 1))
      have hnext : 0 ≤ (1 - p (j + 1)) * visits L p n (j + 1) := by
        by_cases hnextL : j + 1 < L
        · exact mul_nonneg (by linarith [(hp (j + 1) hnextL).2]) (visits_nonneg hp n (j + 1))
        · rw [visits_eq_zero_of_ge p n (j + 1) (Nat.not_lt.mp hnextL), mul_zero]
      linarith
    · exact le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_26961.main := by
  intro L p m hp hm
  have hm_ge : ∀ j, L ≤ j → m j = 0 := by
    intro j hj
    have h0 : Tendsto (fun n => visits L p n j) atTop (nhds 0) := by
      have : (fun n => visits L p n j) = fun _ => 0 := funext fun n => visits_eq_zero_of_ge p n j hj
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hm j) h0
  have hm_nonneg : ∀ j, 0 ≤ m j := fun j =>
    ge_of_tendsto' (hm j) (fun n => visits_nonneg hp n j)
  have hrec0 : 0 < L → m 0 = 1 + (1 - p 0) * m 0 + (1 - p 1) * m 1 := by
    intro h0L
    have hshift : Tendsto (fun n => visits L p (n + 1) 0) atTop (nhds (m 0)) :=
      (hm 0).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun n => 1 + (1 - p 0) * visits L p n 0 + (1 - p 1) * visits L p n 1)
        atTop (nhds (1 + (1 - p 0) * m 0 + (1 - p 1) * m 1)) := by
      exact ((tendsto_const_nhds.add ((hm 0).const_mul (1 - p 0))).add
        ((hm 1).const_mul (1 - p 1)))
    have heq : (fun n => visits L p (n + 1) 0) =
        fun n => 1 + (1 - p 0) * visits L p n 0 + (1 - p 1) * visits L p n 1 := by
      funext n
      simp [visits, h0L]
    rw [heq] at hshift
    exact tendsto_nhds_unique hshift hrhs
  have hrec_succ : ∀ j, j + 1 < L →
      m (j + 1) = p j * m j + (1 - p (j + 2)) * m (j + 2) := by
    intro j hjL
    have hshift : Tendsto (fun n => visits L p (n + 1) (j + 1)) atTop (nhds (m (j + 1))) :=
      (hm (j + 1)).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun n => p j * visits L p n j + (1 - p (j + 2)) * visits L p n (j + 2))
        atTop (nhds (p j * m j + (1 - p (j + 2)) * m (j + 2))) :=
      ((hm j).const_mul (p j)).add ((hm (j + 2)).const_mul (1 - p (j + 2)))
    have heq : (fun n => visits L p (n + 1) (j + 1)) =
        fun n => p j * visits L p n j + (1 - p (j + 2)) * visits L p n (j + 2) := by
      funext n
      simp [visits, hjL]
    rw [heq] at hshift
    exact tendsto_nhds_unique hshift hrhs
  have hkey : ∀ j, j < L → p j * m j = 1 + (1 - p (j + 1)) * m (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro h0L
      have := hrec0 h0L
      linarith
    | succ j ih =>
      intro hjL
      have hjprev := ih (by omega)
      have hstep := hrec_succ j hjL
      linarith
  intro j hjL
  have hmul := hkey j hjL
  have hterm_nonneg : 0 ≤ (1 - p (j + 1)) * m (j + 1) := by
    by_cases h1 : j + 1 < L
    · exact mul_nonneg (by linarith [(hp (j + 1) h1).2]) (hm_nonneg (j + 1))
    · rw [hm_ge (j + 1) (Nat.not_lt.mp h1), mul_zero]
  have hpos : 0 < p j * m j := by linarith
  have hm_ne : m j ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (eq_div_iff hm_ne).mpr hmul
