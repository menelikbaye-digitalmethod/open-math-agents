import OMAStatements.S_oeis_a372287
import Mathlib

namespace OMA.A372287Proof

open OMA.S_oeis_a372287

private lemma oddPart_even {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) :
    oddPart x = oddPart (x / 2) := by
  rw [oddPart]
  simp [hx, he]

private lemma oddPart_of_odd {x : ℕ} (ho : x % 2 = 1) : oddPart x = x := by
  rw [oddPart]
  have hne : ¬ (0 < x ∧ x % 2 = 0) := by omega
  simp [hne]

private lemma oddPart_props (x : ℕ) (hx : 0 < x) :
    0 < oddPart x ∧ oddPart x % 2 = 1 ∧ oddPart x ∣ x ∧
      ∃ e : ℕ, (collatzStep^[e]) x = oddPart x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : x % 2 = 0
    · have hhalf_lt : x / 2 < x := by omega
      have hhalf_pos : 0 < x / 2 := by omega
      obtain ⟨hpos, hodd, hdvd, e, heq⟩ := ih (x / 2) hhalf_lt hhalf_pos
      have hstep : collatzStep x = x / 2 := by simp [collatzStep, he]
      rw [oddPart_even hx he]
      refine ⟨hpos, hodd, dvd_trans hdvd ⟨2, by omega⟩, e + 1, ?_⟩
      rw [Function.iterate_succ_apply, hstep, heq]
    · have hodd : x % 2 = 1 := by omega
      rw [oddPart_of_odd hodd]
      exact ⟨hx, hodd, dvd_refl x, 0, rfl⟩

private lemma reduced_pos (x : ℕ) : 0 < reduced x :=
  (oddPart_props (3 * x + 1) (by omega)).1

private lemma reduced_odd (x : ℕ) : reduced x % 2 = 1 :=
  (oddPart_props (3 * x + 1) (by omega)).2.1

private lemma reduced_not_dvd_three (x : ℕ) : ¬ (3 ∣ reduced x) := by
  intro h3
  have hdvd : reduced x ∣ 3 * x + 1 := (oddPart_props (3 * x + 1) (by omega)).2.2.1
  rcases dvd_trans h3 hdvd with ⟨c, hc⟩
  omega

private lemma reduced_one : reduced 1 = 1 := by
  unfold reduced
  rw [show 3 * 1 + 1 = 4 by rfl]
  rw [oddPart_even (by omega) (by omega)]
  rw [show 4 / 2 = 2 by rfl]
  rw [oddPart_even (by omega) (by omega)]
  rw [show 2 / 2 = 1 by rfl]
  exact oddPart_of_odd (by omega)

private lemma collatzStep_five : (collatzStep^[5]) 5 = 1 := rfl

private lemma exists_collatz_eq_reduced_of_odd {x : ℕ} (ho : x % 2 = 1) :
    ∃ t : ℕ, (collatzStep^[t]) x = reduced x := by
  obtain ⟨e, he⟩ := (oddPart_props (3 * x + 1) (by omega)).2.2.2
  have hstep : collatzStep x = 3 * x + 1 := by
    have hne : x % 2 ≠ 0 := by omega
    simp [collatzStep, hne]
  refine ⟨e + 1, ?_⟩
  rw [Function.iterate_succ_apply, hstep]
  exact he

private lemma exists_collatz_eq_reduced_iter {x : ℕ} (ho : x % 2 = 1) (n : ℕ) :
    (reduced^[n]) x % 2 = 1 ∧ ∃ t : ℕ, (collatzStep^[t]) x = (reduced^[n]) x := by
  induction n with
  | zero => exact ⟨ho, 0, rfl⟩
  | succ n ih =>
    obtain ⟨hy_odd, t₁, ht₁⟩ := ih
    obtain ⟨t₂, ht₂⟩ := exists_collatz_eq_reduced_of_odd hy_odd
    rw [Function.iterate_succ_apply']
    refine ⟨reduced_odd _, t₂ + t₁, ?_⟩
    rw [Function.iterate_add_apply, ht₁, ht₂]

private lemma columnCondition_imp_collatz (hcol : ColumnCondition) : CollatzConjecture := by
  intro x hx
  obtain ⟨hpos, hodd, -, e, he⟩ := oddPart_props x hx
  set k : ℕ := (oddPart x + 1) / 2
  have hk_pos : 0 < k := by omega
  have hk_eq : 2 * k - 1 = oddPart x := by omega
  obtain ⟨n, hn, hentry⟩ := hcol k hk_pos
  set y : ℕ := reduced ((reduced^[n - 1]) (2 * k - 1))
  have hy_iter : (reduced^[n]) (2 * k - 1) = y := by
    have hsucc : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsucc, Function.iterate_succ_apply']
  have hy_pos : 0 < y := reduced_pos _
  have hy_odd : y % 2 = 1 := reduced_odd _
  have hy_mod3 : y % 3 ≠ 0 := by
    intro h0
    exact reduced_not_dvd_three _ (Nat.dvd_of_mod_eq_zero h0)
  have hy_div : (y + 5) / 6 = 1 := hentry
  have hy_cases : y = 1 ∨ y = 5 := by omega
  have hodd_k : (2 * k - 1) % 2 = 1 := by omega
  obtain ⟨-, t₁, ht₁⟩ := exists_collatz_eq_reduced_iter hodd_k n
  have hreach_y : (collatzStep^[t₁ + e]) x = y := by
    rw [Function.iterate_add_apply, he, ← hk_eq, ht₁, hy_iter]
  rcases hy_cases with hy1 | hy5
  · exact ⟨t₁ + e, by rw [hreach_y, hy1]⟩
  · refine ⟨5 + (t₁ + e), ?_⟩
    rw [Function.iterate_add_apply, hreach_y, hy5, collatzStep_five]

private lemma exists_reduced_eq_one_of_collatz :
    ∀ t x : ℕ, 0 < x → (collatzStep^[t]) x = 1 →
      ∃ n : ℕ, (reduced^[n]) (oddPart x) = 1
  | 0, x, _, hx1 => by
    simp only [Function.iterate_zero, id_eq] at hx1
    subst hx1
    exact ⟨0, by simp [oddPart_of_odd]⟩
  | t + 1, x, hx, hstep => by
    rw [Function.iterate_succ_apply] at hstep
    by_cases he : x % 2 = 0
    · have hcx : collatzStep x = x / 2 := by simp [collatzStep, he]
      rw [hcx] at hstep
      obtain ⟨n, hn⟩ := exists_reduced_eq_one_of_collatz t (x / 2) (by omega) hstep
      exact ⟨n, by rw [oddPart_even hx he]; exact hn⟩
    · have ho : x % 2 = 1 := by omega
      have hcx : collatzStep x = 3 * x + 1 := by simp [collatzStep, he]
      rw [hcx] at hstep
      obtain ⟨n, hn⟩ := exists_reduced_eq_one_of_collatz t (3 * x + 1) (by omega) hstep
      refine ⟨n + 1, ?_⟩
      rw [oddPart_of_odd ho, Function.iterate_succ_apply]
      exact hn

private lemma collatz_imp_columnCondition (hcol : CollatzConjecture) : ColumnCondition := by
  intro k hk
  set x : ℕ := 2 * k - 1
  have hx_pos : 0 < x := by omega
  have hx_odd : x % 2 = 1 := by omega
  obtain ⟨t, ht⟩ := hcol x hx_pos
  obtain ⟨n, hn⟩ := exists_reduced_eq_one_of_collatz t x hx_pos ht
  rw [oddPart_of_odd hx_odd] at hn
  refine ⟨n + 1, by omega, ?_⟩
  simp only [entry, Nat.add_sub_cancel]
  change (reduced ((reduced^[n]) x) + 5) / 6 = 1
  rw [hn, reduced_one]

theorem main_proof : CollatzConjecture ↔ ColumnCondition :=
  ⟨collatz_imp_columnCondition, columnCondition_imp_collatz⟩

end OMA.A372287Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main :=
  OMA.A372287Proof.main_proof
