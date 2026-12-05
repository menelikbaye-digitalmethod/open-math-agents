import OMAStatements.S_oeis_a062205
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
Count alignments at each width by inclusion–exclusion on the omitted columns.
Modulo any positive integer, the simultaneous powers of all residues eventually repeat.
-/

namespace OMA.A062205

open Finset OMA.S_oeis_a062205

def omitted (n j : ℕ) (p : Fin j) : Finset (Fin n → Row j) :=
  univ.filter fun rows => ∀ i, p ∉ (rows i).val

lemma mem_column_inf {α β : Type} [DecidableEq β] [Fintype β]
    (s : Finset α) (f : α → Finset β) (x : β) :
    x ∈ s.inf f ↔ ∀ p ∈ s, x ∈ f p := by
  simpa only [singleton_subset_iff] using
    (Finset.le_inf_iff : ({x} : Finset β) ≤ s.inf f ↔ ∀ p ∈ s, ({x} : Finset β) ≤ f p)

lemma widths_eq_inf (n j : ℕ) :
    widths n j = (univ : Finset (Fin j)).inf fun p => (omitted n j p)ᶜ := by
  classical
  ext rows
  simp [widths, omitted, mem_column_inf]

lemma omitted_card (n j : ℕ) (t : Finset (Fin j)) :
    (t.inf (omitted n j)).card = ((j - t.card).choose 4) ^ n := by
  classical
  have h (rows : Fin n → Row j) :
      rows ∈ t.inf (omitted n j) ↔ ∀ i, (rows i).val ⊆ tᶜ := by
    simp only [mem_column_inf, omitted, mem_filter, mem_univ, true_and, subset_iff, mem_compl]
    constructor
    · intro h p q hq ht
      exact h q ht p hq
    · intro h q ht p hq
      exact h p hq ht
  let e : ↥(t.inf (omitted n j)) ≃ (Fin n → ↥(tᶜ.powersetCard 4)) :=
    { toFun := fun rows i => ⟨(rows.val i).val,
        mem_powersetCard.mpr ⟨(h _).mp rows.property i, (rows.val i).property⟩⟩
      invFun := fun rows => ⟨fun i => ⟨(rows i).val, (mem_powersetCard.mp (rows i).property).2⟩,
        (h _).mpr fun i => (mem_powersetCard.mp (rows i).property).1⟩
      left_inv := by intro rows; rfl
      right_inv := by intro rows; rfl }
  simpa only [Fintype.card_pi_const, Fintype.card_coe, card_powersetCard, card_compl,
    Fintype.card_fin] using Fintype.card_congr e

def columnFormula (R : Type) [Ring R] (n j : ℕ) : R :=
  ∑ d ∈ range (j + 1), (j.choose d : R) * (-1 : R) ^ d * (((j - d).choose 4 : ℕ) : R) ^ n

lemma widths_formula (n j : ℕ) : ((widths n j).card : ℤ) = columnFormula ℤ n j := by
  classical
  rw [widths_eq_inf, inclusion_exclusion_card_inf_compl]
  simp_rw [omitted_card, Nat.cast_pow]
  rw [Finset.sum_powerset]
  simp_rw [Finset.sum_powersetCard (f := fun d => (-1 : ℤ) ^ d * (((j - d).choose 4 : ℕ) : ℤ) ^ n)]
  simp [columnFormula, mul_assoc]

lemma widths_zero (n j : ℕ) (hj : 4 * n < j) : (widths n j).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro rows hr
  have hc : ∀ p : Fin j, ∃ i, p ∈ (rows i).val := (mem_filter.mp hr).2
  have hsub : (univ : Finset (Fin j)) ⊆ (univ : Finset (Fin n)).biUnion (fun i => (rows i).val) := by
    intro p _
    obtain ⟨i, hi⟩ := hc p
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  have hle := (card_le_card hsub).trans (card_biUnion_le (s := univ) (t := fun i => (rows i).val))
  have hrow (i : Fin n) : (rows i).val.card = 4 := (rows i).property
  simp only [hrow, card_univ, Fintype.card_fin, sum_const, smul_eq_mul] at hle
  omega

lemma cast_a (k n B : ℕ) (hB : 4 * n ≤ B) :
    (a n : ZMod k) = ∑ j ∈ range (B + 1), columnFormula (ZMod k) n j := by
  have hwidth (j : ℕ) : ((widths n j).card : ZMod k) = columnFormula (ZMod k) n j := by
    simpa [columnFormula] using congrArg (fun x : ℤ => (x : ZMod k)) (widths_formula n j)
  rw [a, Nat.cast_sum]
  calc
    _ = ∑ j ∈ range (B + 1), ((widths n j).card : ZMod k) := by
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [widths_zero n j (by simpa using hj), Nat.cast_zero]
    _ = _ := sum_congr rfl fun j _ => hwidth j

lemma alignments_eq_of_powers (k n m : ℕ) (h : ∀ x : ZMod k, x ^ n = x ^ m) :
    a n ≡ a m [MOD k] := by
  let B := max (4 * n) (4 * m)
  rw [← ZMod.natCast_eq_natCast_iff, cast_a k n B (le_max_left _ _), cast_a k m B (le_max_right _ _)]
  simp only [columnFormula, h]

lemma powers_eventually_periodic (k : ℕ) (hk : 0 < k) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N, ∀ x : ZMod k, x ^ (n + P) = x ^ n := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => fun x : ZMod k => x ^ n)
  have period (i j : ℕ) (hij : i < j) (heq : ∀ x : ZMod k, x ^ i = x ^ j) :
      ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N, ∀ x : ZMod k, x ^ (n + P) = x ^ n := by
    refine ⟨i, j - i, by omega, ?_⟩
    intro n hn x
    have hi : n = i + (n - i) := by omega
    have hj : n + (j - i) = j + (n - i) := by omega
    rw [hj, pow_add, ← heq x, ← pow_add, ← hi]
  rcases lt_or_gt_of_ne hij with h | h
  · exact period i j h (congrFun heq)
  · exact period j i h (congrFun heq.symm)

lemma power_eight (x : ZMod 80) : x ^ 8 = x ^ 4 := by
  have h : ∀ r : Fin 80, (r.val : ZMod 80) ^ 8 = (r.val : ZMod 80) ^ 4 := by decide
  simpa using h ⟨x.val, ZMod.val_lt x⟩

lemma period_eighty (n : ℕ) (hn : 4 ≤ n) : a (n + 4) ≡ a n [MOD 80] := by
  apply alignments_eq_of_powers
  intro x
  have h₁ : n + 4 = 8 + (n - 4) := by omega
  have h₂ : 4 + (n - 4) = n := by omega
  rw [h₁, pow_add, power_eight, ← pow_add, h₂]

set_option maxHeartbeats 4000000 in
lemma initial_eighty (n : ℕ) (hn : n < 8) : a n ≡ 1 [MOD 80] := by
  rw [← ZMod.natCast_eq_natCast_iff, cast_a 80 n (4 * n) le_rfl]
  simp only [columnFormula, Nat.choose_eq_descFactorial_div_factorial]
  interval_cases n <;> decide

lemma all_eighty (n : ℕ) : a n ≡ 1 [MOD 80] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 8
    · exact initial_eighty n hn
    · have h := period_eighty (n - 4) (by omega)
      rw [show n - 4 + 4 = n by omega] at h
      exact h.trans (ih (n - 4) (by omega))

end OMA.A062205

theorem OMA.solution : type_of% @OMA.S_oeis_a062205.main := by
  refine ⟨OMA.A062205.all_eighty, ?_⟩
  intro k hk
  obtain ⟨N, P, hP, h⟩ := OMA.A062205.powers_eventually_periodic k hk
  exact ⟨N, P, hP, fun n hn => OMA.A062205.alignments_eq_of_powers k _ _ (h n hn)⟩
