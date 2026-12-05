import OMAReductions.R_mo_435104_R1
import Mathlib

namespace MO435104H1
open OMA.S_mo_435104 Finset

theorem marks_cons {t : ℕ} (a : Bool) (u : Fin t → Bool) :
    marks (Fin.cons a u : Fin (t+1) → Bool) = a.toNat + marks u := by
  simp [marks, Fin.sum_univ_succ]

theorem pathWeight_cons {t : ℕ} (b a : Bool) (bits u : Fin t → Bool) :
    pathWeight (Fin.cons b bits : Fin (t+1) → Bool) (Fin.cons a u) =
      (if a then b.toNat else 1 + marks u) * pathWeight bits u := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  congr 1
  · simp [Fin.sum_univ_succ, marks]
  · apply Finset.prod_congr rfl
    intro i _
    simp [Fin.sum_univ_succ, Fin.succ_lt_succ_iff]

theorem get_cons (b : Bool) (w : List Bool) :
    ((b :: w).get : Fin (w.length+1) → Bool) = Fin.cons b w.get := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

theorem wordSum_cons (b : Bool) (w : List Bool) (k : ℕ) :
    wordSum (b :: w) k = k * wordSum w k + b.toNat * wordSum w (k-1) := by
  unfold wordSum
  change (∑ u : Fin (w.length+1) → Bool,
      if marks u + 1 = k then pathWeight ((b :: w).get : Fin (w.length+1) → Bool) u else (0:ℕ)) = _
  rw [get_cons, ← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, marks_cons, pathWeight_cons]
  generalize marks u = c
  generalize pathWeight w.get u = p
  cases b <;> simp <;> split_ifs <;> first | omega | (subst_vars; ring)

theorem wordSum_nil (k : ℕ) : wordSum [] k = if k = 1 then 1 else 0 := by
  unfold wordSum
  change (∑ u : Fin 0 → Bool, if marks u + 1 = k then pathWeight ([] : List Bool).get u
    else (0:ℕ)) = _
  rw [Fintype.sum_unique]
  have hp : pathWeight ([] : List Bool).get (default : Fin 0 → Bool) = 1 := rfl
  simp only [marks, Finset.univ_eq_empty, Finset.sum_empty]
  split_ifs <;> first | omega | exact hp

theorem wordSum_zero (w : List Bool) : wordSum w 0 = 0 := by
  simp [wordSum]

theorem wordSum_one (w : List Bool) : wordSum w 1 = 1 := by
  induction w with
  | nil => simp [wordSum_nil]
  | cons b w ih => simp [wordSum_cons, ih, wordSum_zero]

/-- The operator . -/
def A (h : ℕ → ℚ) : ℕ → ℚ := fun k => (k:ℚ) * h k + h (k-1)

theorem evenRow_A (h : ℕ → ℚ) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    ∀ k, evenRow (A h) k = A (fun j : ℕ => (j:ℚ) * h j) k := by
  have key : ∀ k, evenRow (A h) (k+1) = A (fun j : ℕ => (j:ℚ) * h j) (k+1) := by
    intro k
    induction k with
    | zero => simp [evenRow, A, h0, h1]
    | succ k ih =>
      rw [evenRow, ih]
      simp only [A, Nat.add_sub_cancel]
      push_cast
      have hk : (k:ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  intro k
  rcases k with _ | k
  · simp [evenRow, A, h0]
  · exact key k

theorem H_bit (b : Bool) (m k : ℕ) (hm : m = 0 → b = true) :
    H (Nat.bit b m) k = k * H m k + b.toNat * H m (k-1) := by
  simp only [H]
  rw [Nat.bits_append_bit m b hm, wordSum_cons]

theorem entries_eq (n : ℕ) : ∀ k, entries n k = A (fun j : ℕ => (H n j : ℚ)) k := by
  induction n using Nat.binaryRec with
  | zero =>
    intro k
    simp only [entries, Nat.binaryRec_zero, A, H, Nat.zero_bits, wordSum_nil]
    rcases k with _ | _ | _ | k <;> simp
  | bit b m ih =>
    cases b
    · by_cases hm : m = 0
      · subst hm
        exact ih
      · intro k
        have e : entries (Nat.bit false m) = evenRow (entries m) := by
          rw [entries, Nat.binaryRec_eq false m (Or.inr (fun h => absurd h hm))]
          rfl
        have e2 : entries m = A (fun j : ℕ => (H m j : ℚ)) := funext ih
        have hH : (fun j : ℕ => (H (Nat.bit false m) j : ℚ)) = fun j : ℕ => (j:ℚ) * (H m j : ℚ) := by
          funext j
          rw [H_bit false m j (fun h => absurd h hm)]
          simp
        rw [e, e2, hH, evenRow_A]
        · simp [H, wordSum_zero]
        · simp [H, wordSum_one]
    · intro k
      have e : entries (Nat.bit true m) = fun k : ℕ => (k:ℚ) * entries m k + entries m (k-1) := by
        rw [entries, Nat.binaryRec_eq true m (Or.inr (fun _ => rfl))]
        rfl
      have hH : (fun j : ℕ => (H (Nat.bit true m) j : ℚ)) = A (fun j : ℕ => (H m j : ℚ)) := by
        funext j
        rw [H_bit true m j (fun _ => rfl)]
        simp [A]
      rw [e, hH]
      simp only [A] at ih ⊢
      rw [ih, ih]

end MO435104H1

theorem OMA.solution : OMA.R_mo_435104_R1.H1 := by
  intro n k _
  rw [MO435104H1.entries_eq n k]
  simp [MO435104H1.A]
