import OMAStatements.S_mo_393113
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact existence-uniqueness and run-endpoint discrepancy reduction of MO 393113

We reduce `OMA.S_mo_393113.main` ("in the Oldenburger–Kolakoski sequence, infinitely
many positive-length prefixes contain equally many 1s and 2s") to an exact equivalence
`main ↔ H1 ∧ H2` purely in terms of the alternating even/odd index sums of `s`:

- **`H1` (Local maxima `≥ 0` cofinally):**
  For every `s` satisfying `IsKolakoski s` and every `N : ℕ`, there exists `m ≥ N` with
  `∑ j ∈ Finset.range m, s (2 * j + 1) ≤ ∑ j ∈ Finset.range (m + 1), s (2 * j)`.
- **`H2` (Local minima `≤ 0` cofinally):**
  For every `s` satisfying `IsKolakoski s` and every `N : ℕ`, there exists `m ≥ N` with
  `∑ j ∈ Finset.range m, s (2 * j) ≤ ∑ j ∈ Finset.range m, s (2 * j + 1)`.

Unconditionally proved here:
1. **Existence and uniqueness** (`exists_kolakoski`, `kolakoski_unique`):
   there is a unique sequence `s : ℕ → ℕ` satisfying `IsKolakoski s`, constructed
   explicitly by iterative run-appending (`[1, 2, 2]`, appending `s (t + 2)` copies
   of `1` or `2` at step `t`).
2. **Exact run-endpoint counts** (`count_ones_runStart_even`, `count_twos_runStart_even`,
   `count_ones_runStart_odd`, `count_twos_runStart_odd`):
   at `runStart s (2 * m)`, the prefix contains exactly `∑ j < m, s (2 * j)` ones and
   `∑ j < m, s (2 * j + 1)` twos; at `runStart s (2 * m + 1)`, it contains
   `∑ j < m + 1, s (2 * j)` ones and `∑ j < m, s (2 * j + 1)` twos.
3. **Run monotonicity and discrete Intermediate Value Theorem**
   (`exists_balanced_of_discrepancy_cross`):
   discrepancy `#1s - #2s` changes by `±1` at each step, is nondecreasing across even
   runs and nonincreasing across odd runs, and therefore hits `0` between any sign change.
4. **Exact equivalence** (`reduction_mp` and `main`): `main ↔ H1 ∧ H2`.

Credit: Note `#512015` (`@kenja-b`) also observed the exact pair-sum discrepancy
characterization (`A(k) ≤ 0` cofinally and `0 ≤ A(k) + s(2k)` cofinally).
-/

namespace OMA.R_mo_393113_R1

open Finset OMA.S_mo_393113

/-! ### Part 1: Basic properties, uniqueness, and existence of the Kolakoski sequence -/

lemma kolakoski_pos {s : ℕ → ℕ} (hs : IsKolakoski s) (i : ℕ) : 1 ≤ s i := by
  rcases hs.1 i with h | h <;> omega

lemma kolakoski_le_two {s : ℕ → ℕ} (hs : IsKolakoski s) (i : ℕ) : s i ≤ 2 := by
  rcases hs.1 i with h | h <;> omega

lemma runStart_zero (s : ℕ → ℕ) : runStart s 0 = 0 := by
  simp [runStart]

lemma runStart_succ (s : ℕ → ℕ) (k : ℕ) : runStart s (k + 1) = runStart s k + s k := by
  simp [runStart, Finset.sum_range_succ]

lemma runStart_strictMono {s : ℕ → ℕ} (hs : IsKolakoski s) : StrictMono (runStart s) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [runStart_succ]
  have := kolakoski_pos hs k
  omega

lemma runStart_ge {s : ℕ → ℕ} (hs : IsKolakoski s) (k : ℕ) : k ≤ runStart s k := by
  induction k with
  | zero => simp [runStart]
  | succ k ih =>
    rw [runStart_succ]
    have := kolakoski_pos hs k
    omega

lemma kolakoski_zero {s : ℕ → ℕ} (hs : IsKolakoski s) : s 0 = 1 := by
  have h := hs.2 0 0 (kolakoski_pos hs 0)
  simpa [runStart] using h

lemma kolakoski_one {s : ℕ → ℕ} (hs : IsKolakoski s) : s 1 = 2 := by
  have h0 : runStart s 1 = 1 := by
    rw [runStart_succ, runStart_zero, zero_add, kolakoski_zero hs]
  have h := hs.2 1 0 (kolakoski_pos hs 1)
  simpa [h0] using h

lemma runStart_gt_of_two_le {s : ℕ → ℕ} (hs : IsKolakoski s) {k : ℕ} (hk : 2 ≤ k) :
    k < runStart s k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2
      rw [runStart_succ, runStart_succ, runStart_zero, zero_add, kolakoski_zero hs,
        kolakoski_one hs]
      omega
    · rw [runStart_succ]
      have h1 := ih (by omega)
      have h2 := kolakoski_pos hs k
      omega

lemma exists_run_containing {s : ℕ → ℕ} (hs : IsKolakoski s) (n : ℕ) :
    ∃ k : ℕ, runStart s k ≤ n ∧ n < runStart s (k + 1) := by
  have hex : ∃ m : ℕ, n < runStart s m := ⟨n + 1, by have := runStart_ge hs (n + 1); omega⟩
  classical
  let m := Nat.find hex
  have hm : n < runStart s m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, runStart_zero] at hm
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra hlt
    exact Nat.find_min hex (by omega : m - 1 < m) (by omega)
  · rwa [Nat.sub_add_cancel hm_pos]

lemma kolakoski_unique {s₁ s₂ : ℕ → ℕ} (h₁ : IsKolakoski s₁) (h₂ : IsKolakoski s₂) :
    s₁ = s₂ := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [kolakoski_zero h₁, kolakoski_zero h₂]
    by_cases hn1 : n = 1
    · subst hn1; rw [kolakoski_one h₁, kolakoski_one h₂]
    obtain ⟨k, hlo, hhi⟩ := exists_run_containing h₁ n
    have hkn : k < n := by
      by_cases hk2 : 2 ≤ k
      · have := runStart_gt_of_two_le h₁ hk2
        omega
      · omega
    have hrun_eq : runStart s₁ k = runStart s₂ k := by
      simp only [runStart]
      apply Finset.sum_congr rfl
      intro i hi
      exact ih i (lt_trans (Finset.mem_range.mp hi) hkn)
    have hsk_eq : s₁ k = s₂ k := ih k hkn
    have hj : n - runStart s₁ k < s₁ k := by
      rw [runStart_succ] at hhi
      omega
    have hval1 : s₁ n = if k % 2 = 0 then 1 else 2 := by
      have h := h₁.2 k (n - runStart s₁ k) hj
      rwa [Nat.add_sub_cancel' hlo] at h
    have hval2 : s₂ n = if k % 2 = 0 then 1 else 2 := by
      have h := h₂.2 k (n - runStart s₁ k) (hsk_eq ▸ hj)
      rw [← hrun_eq, Nat.add_sub_cancel' hlo] at h
      exact h
    rw [hval1, hval2]

lemma exists_kolakoski : ∃ s : ℕ → ℕ, IsKolakoski s := by
  let seq : ℕ → List ℕ := Nat.rec [1, 2, 2] fun t prev =>
    prev ++ List.replicate (prev.getD (t + 2) 1) (if (t + 2) % 2 = 0 then 1 else 2)
  have hseq_zero : seq 0 = [1, 2, 2] := rfl
  have hseq_succ : ∀ t, seq (t + 1) =
      seq t ++ List.replicate ((seq t).getD (t + 2) 1) (if (t + 2) % 2 = 0 then 1 else 2) :=
    fun _ => rfl
  have hmem : ∀ t x, x ∈ seq t → x = 1 ∨ x = 2 := by
    intro t
    induction t with
    | zero =>
      intro x hx
      simp [hseq_zero] at hx
      omega
    | succ t ih =>
      intro x hx
      rw [hseq_succ, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ih x hx
      · have hx' := List.eq_of_mem_replicate hx
        split_ifs at hx' <;> omega
  have hgetD_mem : ∀ t i, i < (seq t).length → (seq t).getD i 1 = 1 ∨ (seq t).getD i 1 = 2 := by
    intro t i hi
    have hget : (seq t).getD i 1 = (seq t)[i] := by
      simp [List.getD, List.getElem?_eq_getElem hi]
    rw [hget]
    exact hmem t _ (List.getElem_mem hi)
  have hlen_ge : ∀ t, t + 3 ≤ (seq t).length := by
    intro t
    induction t with
    | zero => simp [hseq_zero]
    | succ t ih =>
      rw [hseq_succ, List.length_append, List.length_replicate]
      have h12 := hgetD_mem t (t + 2) (by omega)
      omega
  have hprefix_step : ∀ t i, i < (seq t).length → (seq (t + 1)).getD i 1 = (seq t).getD i 1 := by
    intro t i hi
    have hi' : i < (seq (t + 1)).length := by
      rw [hseq_succ, List.length_append]
      omega
    rw [List.getD, List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.getD_some, Option.getD_some]
    simp only [hseq_succ]
    exact List.getElem_append_left hi
  have hlen_mono : ∀ t₁ t₂, t₁ ≤ t₂ → (seq t₁).length ≤ (seq t₂).length := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact le_refl _
    | @step m _ ihm =>
      rw [hseq_succ, List.length_append]
      omega
  have hprefix_le : ∀ t₁ t₂, t₁ ≤ t₂ → ∀ i, i < (seq t₁).length →
      (seq t₂).getD i 1 = (seq t₁).getD i 1 := by
    intro t₁ t₂ hle
    induction hle with
    | refl => intro i _; rfl
    | @step t₂ hle ih =>
      intro i hi
      rw [hprefix_step t₂ i (lt_of_lt_of_le hi (hlen_mono t₁ t₂ hle)), ih i hi]
  let s : ℕ → ℕ := fun n => (seq n).getD n 1
  have hs_eq : ∀ t i, i < (seq t).length → s i = (seq t).getD i 1 := by
    intro t i hi
    by_cases hit : i ≤ t
    · exact (hprefix_le i t hit i (lt_of_lt_of_le (by omega) (hlen_ge i))).symm
    · exact hprefix_le t i (by omega) i hi
  have hs_vals : ∀ i, s i = 1 ∨ s i = 2 := fun i =>
    hgetD_mem i i (lt_of_lt_of_le (by omega) (hlen_ge i))
  have hs0 : s 0 = 1 := by
    rw [hs_eq 0 0 (by simp [hseq_zero])]
    simp [hseq_zero]
  have hs1 : s 1 = 2 := by
    rw [hs_eq 0 1 (by simp [hseq_zero])]
    simp [hseq_zero]
  have hs2 : s 2 = 2 := by
    rw [hs_eq 0 2 (by simp [hseq_zero])]
    simp [hseq_zero]
  have hlen_eq : ∀ t, (seq t).length = runStart s (t + 2) := by
    intro t
    induction t with
    | zero =>
      rw [hseq_zero, runStart_succ, runStart_succ, runStart_zero, zero_add, hs0, hs1]
      rfl
    | succ t ih =>
      rw [hseq_succ, List.length_append, List.length_replicate, ih,
        show t + 1 + 2 = (t + 2) + 1 by omega, runStart_succ s (t + 2)]
      congr 1
      exact (hs_eq t (t + 2) (lt_of_lt_of_le (by omega) (hlen_ge t))).symm
  refine ⟨s, hs_vals, ?_⟩
  intro k j hj
  match k with
  | 0 =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [runStart, hs0]
  | 1 =>
    have hrun1 : runStart s 1 = 1 := by rw [runStart_succ, runStart_zero, zero_add, hs0]
    rw [hrun1]
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · simpa using hs1
    · simpa using hs2
  | t + 2 =>
    have hrun : runStart s (t + 2) = (seq t).length := (hlen_eq t).symm
    have hst : s (t + 2) = (seq t).getD (t + 2) 1 :=
      hs_eq t (t + 2) (lt_of_lt_of_le (by omega) (hlen_ge t))
    have hlt_next : (seq t).length + j < (seq (t + 1)).length := by
      rw [hseq_succ, List.length_append, List.length_replicate, ← hst]
      omega
    rw [hrun, hs_eq (t + 1) ((seq t).length + j) hlt_next]
    simp only [List.getD, List.getElem?_eq_getElem hlt_next, Option.getD_some]
    have hrep_len : j < (List.replicate ((seq t).getD (t + 2) 1)
        (if (t + 2) % 2 = 0 then 1 else 2)).length := by
      rw [List.length_replicate, ← hst]
      exact hj
    have happ : (seq (t + 1))[(seq t).length + j]'hlt_next =
        (List.replicate ((seq t).getD (t + 2) 1)
          (if (t + 2) % 2 = 0 then 1 else 2))[j]'hrep_len := by
      simp only [hseq_succ]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    rw [happ, List.getElem_replicate]

/-! ### Part 2: Exact prefix counts at run endpoints and discrete IVT -/

lemma count_ones_add_twos {s : ℕ → ℕ} (hs : IsKolakoski s) (n : ℕ) :
    ((Finset.range n).filter fun i => s i = 1).card +
      ((Finset.range n).filter fun i => s i = 2).card = n := by
  have hfilt : ((Finset.range n).filter fun i => s i = 2) =
      ((Finset.range n).filter fun i => ¬ (s i = 1)) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, h2⟩
      exact ⟨hi, by omega⟩
    · rintro ⟨hi, hne1⟩
      rcases hs.1 i with h1 | h2
      · exact absurd h1 hne1
      · exact ⟨hi, h2⟩
  rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_range]

lemma count_ones_succ (s : ℕ → ℕ) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun i => s i = 1).card =
      ((Finset.range n).filter fun i => s i = 1).card + if s n = 1 then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  have hnotmem : n ∉ (Finset.range n).filter (fun i => s i = 1) := by simp
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hnotmem]
  · simp

lemma count_twos_succ (s : ℕ → ℕ) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun i => s i = 2).card =
      ((Finset.range n).filter fun i => s i = 2).card + if s n = 2 then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  have hnotmem : n ∉ (Finset.range n).filter (fun i => s i = 2) := by simp
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hnotmem]
  · simp

lemma count_ones_runStart_step {s : ℕ → ℕ} (hs : IsKolakoski s) (k : ℕ) :
    ((Finset.range (runStart s (k + 1))).filter fun i => s i = 1).card =
      ((Finset.range (runStart s k)).filter fun i => s i = 1).card +
        if k % 2 = 0 then s k else 0 := by
  rw [runStart_succ]
  have hgen : ∀ d ≤ s k,
      ((Finset.range (runStart s k + d)).filter fun i => s i = 1).card =
        ((Finset.range (runStart s k)).filter fun i => s i = 1).card +
          if k % 2 = 0 then d else 0 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, count_ones_succ, ih (by omega)]
      have hval := hs.2 k d (by omega)
      split_ifs at hval ⊢ <;> omega
  exact hgen (s k) (le_refl _)

lemma count_twos_runStart_step {s : ℕ → ℕ} (hs : IsKolakoski s) (k : ℕ) :
    ((Finset.range (runStart s (k + 1))).filter fun i => s i = 2).card =
      ((Finset.range (runStart s k)).filter fun i => s i = 2).card +
        if k % 2 = 0 then 0 else s k := by
  rw [runStart_succ]
  have hgen : ∀ d ≤ s k,
      ((Finset.range (runStart s k + d)).filter fun i => s i = 2).card =
        ((Finset.range (runStart s k)).filter fun i => s i = 2).card +
          if k % 2 = 0 then 0 else d := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, count_twos_succ, ih (by omega)]
      have hval := hs.2 k d (by omega)
      split_ifs at hval ⊢ <;> omega
  exact hgen (s k) (le_refl _)

lemma count_ones_runStart_even {s : ℕ → ℕ} (hs : IsKolakoski s) (m : ℕ) :
    ((Finset.range (runStart s (2 * m))).filter fun i => s i = 1).card =
      ∑ j ∈ Finset.range m, s (2 * j) := by
  induction m with
  | zero => simp [runStart]
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [h2, count_ones_runStart_step hs (2 * m + 1), count_ones_runStart_step hs (2 * m), ih,
      Finset.sum_range_succ]
    have hmod0 : (2 * m) % 2 = 0 := by omega
    have hmod1 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_pos hmod0, if_neg hmod1, add_zero]

lemma count_twos_runStart_even {s : ℕ → ℕ} (hs : IsKolakoski s) (m : ℕ) :
    ((Finset.range (runStart s (2 * m))).filter fun i => s i = 2).card =
      ∑ j ∈ Finset.range m, s (2 * j + 1) := by
  induction m with
  | zero => simp [runStart]
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [h2, count_twos_runStart_step hs (2 * m + 1), count_twos_runStart_step hs (2 * m), ih,
      Finset.sum_range_succ]
    have hmod0 : (2 * m) % 2 = 0 := by omega
    have hmod1 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_pos hmod0, if_neg hmod1, add_zero]

lemma count_ones_runStart_odd {s : ℕ → ℕ} (hs : IsKolakoski s) (m : ℕ) :
    ((Finset.range (runStart s (2 * m + 1))).filter fun i => s i = 1).card =
      ∑ j ∈ Finset.range (m + 1), s (2 * j) := by
  rw [count_ones_runStart_step hs (2 * m), count_ones_runStart_even hs m, Finset.sum_range_succ]
  have hmod0 : (2 * m) % 2 = 0 := by omega
  rw [if_pos hmod0]

lemma count_twos_runStart_odd {s : ℕ → ℕ} (hs : IsKolakoski s) (m : ℕ) :
    ((Finset.range (runStart s (2 * m + 1))).filter fun i => s i = 2).card =
      ∑ j ∈ Finset.range m, s (2 * j + 1) := by
  rw [count_twos_runStart_step hs (2 * m), count_twos_runStart_even hs m]
  have hmod0 : (2 * m) % 2 = 0 := by omega
  rw [if_pos hmod0, add_zero]

lemma discrepancy_step {s : ℕ → ℕ} (hs : IsKolakoski s) (n : ℕ) :
    (((Finset.range (n + 1)).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range (n + 1)).filter fun i => s i = 2).card : ℤ) =
      (((Finset.range n).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range n).filter fun i => s i = 2).card : ℤ) +
        if s n = 1 then 1 else -1 := by
  rw [count_ones_succ, count_twos_succ]
  rcases hs.1 n with h1 | h2
  · rw [h1]; norm_num; ring
  · rw [h2]; norm_num; ring

lemma exists_balanced_of_discrepancy_cross {s : ℕ → ℕ} (hs : IsKolakoski s) {a b : ℕ}
    (hab : a ≤ b)
    (ha : (((Finset.range a).filter fun i => s i = 2).card : ℤ) ≤
      (((Finset.range a).filter fun i => s i = 1).card : ℤ))
    (hb : (((Finset.range b).filter fun i => s i = 1).card : ℤ) ≤
      (((Finset.range b).filter fun i => s i = 2).card : ℤ)) :
    ∃ n : ℕ, a ≤ n ∧ n ≤ b ∧
      ((Finset.range n).filter fun i => s i = 1).card =
        ((Finset.range n).filter fun i => s i = 2).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    simp only [add_zero] at hb
    refine ⟨a, le_refl _, le_refl _, ?_⟩
    omega
  | succ d ih =>
    by_cases hmid : (((Finset.range (a + d)).filter fun i => s i = 1).card : ℤ) ≤
        (((Finset.range (a + d)).filter fun i => s i = 2).card : ℤ)
    · obtain ⟨n, h1, h2, heq⟩ := ih (by omega) hmid
      exact ⟨n, h1, by omega, heq⟩
    · have hstep := discrepancy_step hs (a + d)
      have hlt : (((Finset.range (a + d)).filter fun i => s i = 2).card : ℤ) <
          (((Finset.range (a + d)).filter fun i => s i = 1).card : ℤ) := by omega
      have hsucc : a + (d + 1) = (a + d) + 1 := by omega
      rw [hsucc] at hb
      refine ⟨a + (d + 1), by omega, le_refl _, ?_⟩
      rw [hsucc]
      split_ifs at hstep <;> omega

lemma discrepancy_mono_within_even_run {s : ℕ → ℕ} (hs : IsKolakoski s) {m n : ℕ}
    (hlo : runStart s (2 * m) ≤ n) (hhi : n ≤ runStart s (2 * m + 1)) :
    (((Finset.range (runStart s (2 * m))).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range (runStart s (2 * m))).filter fun i => s i = 2).card : ℤ) ≤
      (((Finset.range n).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range n).filter fun i => s i = 2).card : ℤ) ∧
    (((Finset.range n).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range n).filter fun i => s i = 2).card : ℤ) ≤
      (((Finset.range (runStart s (2 * m + 1))).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range (runStart s (2 * m + 1))).filter fun i => s i = 2).card : ℤ) := by
  have hstep_pos : ∀ t, runStart s (2 * m) ≤ t → t < runStart s (2 * m + 1) →
      (((Finset.range t).filter fun i => s i = 1).card : ℤ) -
          (((Finset.range t).filter fun i => s i = 2).card : ℤ) ≤
        (((Finset.range (t + 1)).filter fun i => s i = 1).card : ℤ) -
          (((Finset.range (t + 1)).filter fun i => s i = 2).card : ℤ) := by
    intro t htlo hthi
    rw [discrepancy_step hs t]
    have hj : t - runStart s (2 * m) < s (2 * m) := by
      rw [runStart_succ] at hthi
      omega
    have hval := hs.2 (2 * m) (t - runStart s (2 * m)) hj
    rw [Nat.add_sub_cancel' htlo] at hval
    have hmod : (2 * m) % 2 = 0 := by omega
    rw [if_pos hmod] at hval
    rw [hval]
    norm_num
  have hmono : ∀ a b, runStart s (2 * m) ≤ a → a ≤ b → b ≤ runStart s (2 * m + 1) →
      (((Finset.range a).filter fun i => s i = 1).card : ℤ) -
          (((Finset.range a).filter fun i => s i = 2).card : ℤ) ≤
        (((Finset.range b).filter fun i => s i = 1).card : ℤ) -
          (((Finset.range b).filter fun i => s i = 2).card : ℤ) := by
    intro a b ha hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hstep_pos (a + d) (by omega) (by omega)
      have h3 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h3]
      exact le_trans h1 h2
  exact ⟨hmono _ _ (le_refl _) hlo hhi, hmono _ _ hlo hhi (le_refl _)⟩

lemma discrepancy_anti_within_odd_run {s : ℕ → ℕ} (hs : IsKolakoski s) {m n : ℕ}
    (hlo : runStart s (2 * m + 1) ≤ n) (hhi : n ≤ runStart s (2 * m + 2)) :
    (((Finset.range (runStart s (2 * m + 2))).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range (runStart s (2 * m + 2))).filter fun i => s i = 2).card : ℤ) ≤
      (((Finset.range n).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range n).filter fun i => s i = 2).card : ℤ) ∧
    (((Finset.range n).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range n).filter fun i => s i = 2).card : ℤ) ≤
      (((Finset.range (runStart s (2 * m + 1))).filter fun i => s i = 1).card : ℤ) -
        (((Finset.range (runStart s (2 * m + 1))).filter fun i => s i = 2).card : ℤ) := by
  have hstep_neg : ∀ t, runStart s (2 * m + 1) ≤ t → t < runStart s (2 * m + 2) →
      (((Finset.range (t + 1)).filter fun i => s i = 1).card : ℤ) -
          (((Finset.range (t + 1)).filter fun i => s i = 2).card : ℤ) ≤
        (((Finset.range t).filter fun i => s i = 1).card : ℤ) -
          (((Finset.range t).filter fun i => s i = 2).card : ℤ) := by
    intro t htlo hthi
    rw [discrepancy_step hs t]
    have hj : t - runStart s (2 * m + 1) < s (2 * m + 1) := by
      have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [h2, runStart_succ] at hthi
      omega
    have hval := hs.2 (2 * m + 1) (t - runStart s (2 * m + 1)) hj
    rw [Nat.add_sub_cancel' htlo] at hval
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_neg hmod] at hval
    rw [hval]
    norm_num
  have hanti : ∀ a b, runStart s (2 * m + 1) ≤ a → a ≤ b → b ≤ runStart s (2 * m + 2) →
      (((Finset.range b).filter fun i => s i = 1).card : ℤ) -
          (((Finset.range b).filter fun i => s i = 2).card : ℤ) ≤
        (((Finset.range a).filter fun i => s i = 1).card : ℤ) -
          (((Finset.range a).filter fun i => s i = 2).card : ℤ) := by
    intro a b ha hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hstep_neg (a + d) (by omega) (by omega)
      have h3 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h3]
      exact le_trans h2 h1
  exact ⟨hanti _ _ hlo hhi (le_refl _), hanti _ _ (le_refl _) hlo hhi⟩

/-! ### Part 3: Residual hypotheses `H1`, `H2` and exact equivalence -/

/-- Residual Hypothesis 1 (local maxima of discrepancy are `≥ 0` cofinally):
for every Kolakoski sequence `s` and every `N : ℕ`, there exists `m ≥ N` such that
`∑ j < m, s (2 * j + 1) ≤ ∑ j < m + 1, s (2 * j)`. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsKolakoski s →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      ∑ j ∈ Finset.range m, s (2 * j + 1) ≤ ∑ j ∈ Finset.range (m + 1), s (2 * j)

/-- Residual Hypothesis 2 (local minima of discrepancy are `≤ 0` cofinally):
for every Kolakoski sequence `s` and every `N : ℕ`, there exists `m ≥ N` such that
`∑ j < m, s (2 * j) ≤ ∑ j < m, s (2 * j + 1)`. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsKolakoski s →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      ∑ j ∈ Finset.range m, s (2 * j) ≤ ∑ j ∈ Finset.range m, s (2 * j + 1)

lemma reduction_mp (hmain : type_of% @OMA.S_mo_393113.main) : H1 ∧ H2 := by
  rcases hmain with ⟨s₀, hs₀, hinf⟩
  constructor
  · intro s hs N
    have hseq : s = s₀ := kolakoski_unique hs hs₀
    subst hseq
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt (runStart s (2 * N))
    rcases hn_mem with ⟨_, hbal⟩
    obtain ⟨k, hlo, hhi⟩ := exists_run_containing hs n
    have hk_ge : 2 * N ≤ k := by
      by_contra hlt
      have h1 : runStart s (k + 1) ≤ runStart s (2 * N) :=
        (runStart_strictMono hs).monotone (by omega)
      omega
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by ring
      rw [h2m] at hlo hhi hk_ge
      have hmono := (discrepancy_mono_within_even_run hs hlo (le_of_lt hhi)).2
      rw [hbal, sub_self, count_ones_runStart_odd hs m, count_twos_runStart_odd hs m] at hmono
      exact ⟨m, by omega, by omega⟩
    · have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [← h2] at hhi
      have hanti := (discrepancy_anti_within_odd_run hs hlo (le_of_lt hhi)).2
      rw [hbal, sub_self, count_ones_runStart_odd hs m, count_twos_runStart_odd hs m] at hanti
      exact ⟨m, by omega, by omega⟩
  · intro s hs N
    have hseq : s = s₀ := kolakoski_unique hs hs₀
    subst hseq
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt (runStart s (2 * N))
    rcases hn_mem with ⟨_, hbal⟩
    obtain ⟨k, hlo, hhi⟩ := exists_run_containing hs n
    have hk_ge : 2 * N ≤ k := by
      by_contra hlt
      have h1 : runStart s (k + 1) ≤ runStart s (2 * N) :=
        (runStart_strictMono hs).monotone (by omega)
      omega
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by ring
      rw [h2m] at hlo hhi hk_ge
      have hmono := (discrepancy_mono_within_even_run hs hlo (le_of_lt hhi)).1
      rw [hbal, sub_self, count_ones_runStart_even hs m, count_twos_runStart_even hs m] at hmono
      exact ⟨m, by omega, by omega⟩
    · have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [← h2] at hhi
      have hanti := (discrepancy_anti_within_odd_run hs hlo (le_of_lt hhi)).1
      have h2m1 : 2 * m + 2 = 2 * (m + 1) := by ring
      rw [h2m1, hbal, sub_self, count_ones_runStart_even hs (m + 1),
        count_twos_runStart_even hs (m + 1)] at hanti
      exact ⟨m + 1, by omega, by omega⟩

lemma reduction_mpr (h1 : H1) (h2 : H2) : type_of% @OMA.S_mo_393113.main := by
  obtain ⟨s, hs⟩ := exists_kolakoski
  refine ⟨s, hs, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨m₁, hm₁_ge, hm₁⟩ := h1 s hs (M + 1)
  obtain ⟨m₂, hm₂_ge, hm₂⟩ := h2 s hs (m₁ + 1)
  have hab : runStart s (2 * m₁ + 1) ≤ runStart s (2 * m₂) :=
    (runStart_strictMono hs).monotone (by omega)
  have ha : (((Finset.range (runStart s (2 * m₁ + 1))).filter fun i => s i = 2).card : ℤ) ≤
      (((Finset.range (runStart s (2 * m₁ + 1))).filter fun i => s i = 1).card : ℤ) := by
    rw [count_ones_runStart_odd hs m₁, count_twos_runStart_odd hs m₁]
    exact_mod_cast hm₁
  have hb : (((Finset.range (runStart s (2 * m₂))).filter fun i => s i = 1).card : ℤ) ≤
      (((Finset.range (runStart s (2 * m₂))).filter fun i => s i = 2).card : ℤ) := by
    rw [count_ones_runStart_even hs m₂, count_twos_runStart_even hs m₂]
    exact_mod_cast hm₂
  obtain ⟨n, hn_lo, _, hbal⟩ := exists_balanced_of_discrepancy_cross hs hab ha hb
  have hge : 2 * m₁ + 1 ≤ runStart s (2 * m₁ + 1) := runStart_ge hs (2 * m₁ + 1)
  exact ⟨n, ⟨by omega, hbal⟩, by omega⟩

/-- Exact reduction of `OMA.S_mo_393113.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_393113.main :=
  reduction_mpr

end OMA.R_mo_393113_R1
