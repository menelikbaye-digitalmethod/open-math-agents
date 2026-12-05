import OMAStatements.S_mo_221103
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace OMA.S_mo_221103

private theorem independentColumns_iff {k n : ℕ} (a : Columns k n) (s : Finset (Fin n)) :
    independentColumns a s ↔ LinearIndepOn (ZMod 2) a (s : Set (Fin n)) := by
  unfold independentColumns LinearIndepOn
  rw [linearIndependent_iff_injective_fintypeLinearCombination, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  rfl

/-- On a set of exactly \(k\) indices, the finite test is equivalent to matrix invertibility. -/
theorem independentColumns_iff_isUnit {k n : ℕ} (a : Columns k n) (s : Finset (Fin n))
    (hs : s.card = k) :
    independentColumns a s ↔
      IsUnit (show Matrix (Fin k) (Fin k) (ZMod 2) from
        fun i j => a (s.orderIsoOfFin hs j).val i) := by
  let B : Matrix (Fin k) (Fin k) (ZMod 2) := fun i j => a (s.orderIsoOfFin hs j).val i
  change independentColumns a s ↔ IsUnit B
  rw [independentColumns_iff, ← Matrix.mulVec_injective_iff_isUnit,
    Matrix.mulVec_injective_iff]
  exact (linearIndependent_equiv' (s.orderIsoOfFin hs).toEquiv rfl).symm

private theorem independent_update_iff {k n : ℕ} (a : Columns k n) (s : Finset (Fin n))
    (j : Fin n) (v : Column k) (hj : j ∉ s) :
    independentColumns (Function.update a j v) s ↔ independentColumns a s := by
  rw [independentColumns_iff, independentColumns_iff]
  apply linearIndepOn_congr
  intro i hi
  have hij : i ≠ j := by
    rintro rfl
    exact hj hi
  exact Function.update_of_ne hij v a

private theorem independent_insert_iff {k n : ℕ} (a : Columns k n) (s : Finset (Fin n))
    (j : Fin n) (v : Column k) (hj : j ∉ s) :
    independentColumns (Function.update a j v) (insert j s) ↔
      independentColumns a s ∧ v ∉ Submodule.span (ZMod 2) (a '' (s : Set (Fin n))) := by
  have himage : Function.update a j v '' (s : Set (Fin n)) = a '' (s : Set (Fin n)) := by
    apply Set.image_congr
    intro i hi
    have hij : i ≠ j := by
      rintro rfl
      exact hj hi
    exact Function.update_of_ne hij v a
  rw [independentColumns_iff, Finset.coe_insert,
    linearIndepOn_insert (show j ∉ (s : Set (Fin n)) from hj),
    Function.update_self, ← independentColumns_iff, independent_update_iff a s j v hj, himage]

open scoped Classical in
private theorem card_goodExtensions {k n : ℕ} (a : Columns k n) (s : Finset (Fin n))
    (h : independentColumns a s) :
    ((univ : Finset (Column k)).filter
      (fun v => v ∉ Submodule.span (ZMod 2) (a '' (s : Set (Fin n))))).card
      + 2 ^ s.card = 2 ^ k := by
  classical
  let f := Fintype.linearCombination (ZMod 2) (fun j : s => a j.val)
  let bad : Finset (Column k) := univ.image f
  have hmem (v : Column k) : v ∈ bad ↔
      v ∈ Submodule.span (ZMod 2) (a '' (s : Set (Fin n))) := by
    have hr : Set.range (fun j : s => a j.val) = a '' (s : Set (Fin n)) := by
      ext x
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [← hr, ← Fintype.range_linearCombination, LinearMap.mem_range]
    simp [bad, f, Finset.mem_image]
  have hc : bad.card = 2 ^ s.card := by
    have hf : Function.Injective f :=
      (independentColumns_iff a s).mp h |>.linearIndependent.fintypeLinearCombination_injective
    change (univ.image f).card = _
    rw [Finset.card_image_of_injective _ hf]
    simp [ZMod.card]
  have hfilter : (univ : Finset (Column k)).filter
      (fun v => v ∈ Submodule.span (ZMod 2) (a '' (s : Set (Fin n)))) = bad := by
    ext v
    simp [hmem v]
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Column k)))
    (fun v => v ∈ Submodule.span (ZMod 2) (a '' (s : Set (Fin n))))
  rw [hfilter, hc, add_comm] at hadd
  simpa [ZMod.card] using hadd

private theorem assigned_succ_of_mem {n : ℕ} (j : Fin n) (s : Finset (Fin n))
    (hj : j ∈ s) : assigned s (j.val + 1) = insert j (assigned s j.val) := by
  ext i
  simp only [assigned, mem_filter, mem_insert]
  constructor
  · rintro ⟨hi, hlt⟩
    by_cases heq : i = j
    · exact Or.inl heq
    · exact Or.inr ⟨hi, by
        have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
        omega⟩
  · rintro (rfl | ⟨hi, hlt⟩)
    · exact ⟨hj, Nat.lt_succ_self _⟩
    · exact ⟨hi, by omega⟩

private theorem assigned_succ_of_notMem {n : ℕ} (j : Fin n) (s : Finset (Fin n))
    (hj : j ∉ s) : assigned s (j.val + 1) = assigned s j.val := by
  ext i
  simp only [assigned, mem_filter]
  constructor
  · rintro ⟨hi, hlt⟩
    have hne : i.val ≠ j.val := fun h => hj (Fin.ext h ▸ hi)
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, hlt⟩
    exact ⟨hi, by omega⟩

private theorem column_card (k : ℕ) : Fintype.card (Column k) = 2 ^ k := by
  simp [Column, ZMod.card]

private theorem normalizedExtension (k r : ℕ) (hr : r < k) :
    (2 : ℚ) ^ k * completionWeight (k - r) =
      ((2 : ℚ) ^ k - (2 : ℚ) ^ r) * completionWeight (k - (r + 1)) := by
  have hd : k - r = (k - (r + 1)) + 1 := by omega
  have hk : k = r + (k - r) := by omega
  have hpow : (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ (k - r) = (2 : ℚ) ^ r := by
    calc
      _ = ((2 : ℚ) ^ r * (2 : ℚ) ^ (k - r)) * (1 / 2 : ℚ) ^ (k - r) := by
        rw [← pow_add, ← hk]
      _ = (2 : ℚ) ^ r := by
        rw [mul_assoc, ← mul_pow]
        norm_num
  have hw : completionWeight (k - r) =
      completionWeight (k - (r + 1)) * (1 - (1 / 2 : ℚ) ^ (k - r)) := by
    rw [hd]
    rfl
  rw [hw]
  calc
    _ = ((2 : ℚ) ^ k - (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ (k - r)) *
        completionWeight (k - (r + 1)) := by ring
    _ = _ := by rw [hpow]

private theorem subsetScore_average {k n : ℕ} (a : Columns k n) (j : Fin n)
    (s : Finset (Fin n)) (hs : s.card = k) :
    (∑ v : Column k, subsetScore (Function.update a j v) (j.val + 1) s) =
      (2 : ℚ) ^ k * subsetScore a j.val s := by
  classical
  let T := assigned s j.val
  have hjT : j ∉ T := by simp [T, assigned]
  by_cases hj : j ∈ s
  · have hnext : assigned s (j.val + 1) = insert j T := assigned_succ_of_mem j s hj
    have hcard : (insert j T).card = T.card + 1 := card_insert_of_notMem hjT
    have hlt : T.card < k := by
      have hle : (insert j T).card ≤ s.card := by
        rw [← hnext]
        exact card_le_card (filter_subset _ _)
      omega
    simp only [subsetScore, hnext, hcard]
    change (∑ v : Column k,
      (if independentColumns (Function.update a j v) (insert j T) then
        completionWeight (k - (T.card + 1)) else 0)) =
      (2 : ℚ) ^ k * (if independentColumns a T then completionWeight (k - T.card) else 0)
    by_cases hi : independentColumns a T
    · have hext (v : Column k) :
          independentColumns (Function.update a j v) (insert j T) ↔
            v ∉ Submodule.span (ZMod 2) (a '' (T : Set (Fin n))) := by
        rw [independent_insert_iff a T j v hjT, and_iff_right hi]
      simp_rw [hext, if_pos hi]
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, normalizedExtension k T.card hlt]
      congr 1
      have hc := card_goodExtensions a T hi
      have hcq := congrArg (fun x : ℕ => (x : ℚ)) hc
      push_cast at hcq
      linarith
    · have hext (v : Column k) :
          ¬independentColumns (Function.update a j v) (insert j T) := by
        rw [independent_insert_iff a T j v hjT]
        exact fun h => hi h.1
      simp [hext, hi]
  · have heq (v : Column k) :
        subsetScore (Function.update a j v) (j.val + 1) s = subsetScore a j.val s := by
      simp only [subsetScore, assigned_succ_of_notMem j s hj]
      simp only [independent_update_iff a (assigned s j.val) j v hjT]
    simp_rw [heq]
    rw [sum_const, card_univ, column_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem score_average {k n : ℕ} (a : Columns k n) (j : Fin n) :
    (∑ v : Column k, score (Function.update a j v) (j.val + 1)) =
      (2 : ℚ) ^ k * score a j.val := by
  unfold score
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact subsetScore_average a j s (Finset.mem_powersetCard.mp hs).2

private theorem mem_allColumns (k : ℕ) (v : Column k) : v ∈ allColumns k := by
  induction k with
  | zero =>
    have heq : v = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [allColumns, heq]
  | succ k ih =>
    rw [allColumns, List.mem_flatMap]
    refine ⟨Fin.tail v, ih _, ?_⟩
    have h := Fin.cons_self_tail v
    have hv : v 0 = 0 ∨ v 0 = 1 := by
      have hval := ZMod.val_lt (v 0)
      have hz : (v 0).val = 0 ∨ (v 0).val = 1 := by omega
      rcases hz with h0 | h1
      · exact Or.inl (ZMod.val_injective 2 (by simpa using h0))
      · have hone : (1 : ZMod 2).val = 1 := ZMod.val_one'' (by decide)
        exact Or.inr (ZMod.val_injective 2 (h1.trans hone.symm))
    rcases hv with hv | hv
    · exact List.mem_cons.mpr (Or.inl (by simpa only [hv] using h.symm))
    · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by
        simpa only [hv] using h.symm)))

private theorem le_argmax_allColumns {k : ℕ} (f : Column k → ℚ) (v : Column k) :
    f v ≤ f (((allColumns k).argmax f).getD 0) := by
  cases h : (allColumns k).argmax f with
  | none =>
    exfalso
    have hz := List.argmax_eq_none.mp h
    simpa [hz] using mem_allColumns k v
  | some m =>
    exact List.le_of_mem_argmax (mem_allColumns k v) (by simp [h])

private theorem score_le_next {k n t : ℕ} (ht : t < n) :
    score (greedyColumns k n t) t ≤ score (greedyColumns k n (t + 1)) (t + 1) := by
  let a := greedyColumns k n t
  let j : Fin n := ⟨t, ht⟩
  let f := fun v : Column k => score (Function.update a j v) (t + 1)
  let m := ((allColumns k).argmax f).getD 0
  have hc : (∑ v : Column k, f v) = (2 : ℚ) ^ k * score a t := score_average a j
  have hb : (∑ v : Column k, f v) ≤ (2 : ℚ) ^ k * f m := by
    calc
      _ ≤ ∑ _ : Column k, f m :=
        Finset.sum_le_sum (fun v _ => le_argmax_allColumns f v)
      _ = _ := by
        rw [sum_const, card_univ, column_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hc] at hb
  have hp : 0 < (2 : ℚ) ^ k := by positivity
  have h := le_of_mul_le_mul_left hb hp
  rw [greedyColumns, dif_pos ht]
  exact h

private theorem score_zero {k n : ℕ} (a : Columns k n) :
    score a 0 = (n.choose k : ℚ) * completionWeight k := by
  have he (s : Finset (Fin n)) : assigned s 0 = ∅ := by simp [assigned]
  have hi : independentColumns a ∅ := by
    rw [independentColumns_iff, Finset.coe_empty]
    exact linearIndepOn_empty _ _
  simp [score, subsetScore, he, hi, nsmul_eq_mul, Finset.card_powersetCard]

private theorem score_final {k n : ℕ} (a : Columns k n) :
    score a n = (invertibleCount (fun i j => a j i) : ℚ) := by
  have he (s : Finset (Fin n)) : assigned s n = s := by
    exact Finset.filter_true_of_mem (fun j _ => j.isLt)
  unfold score invertibleCount
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  simp [subsetScore, he, hcard, completionWeight]

private theorem completionWeight_lower_aux (k : ℕ) :
    (1 / 4 : ℚ) + (1 / 2 : ℚ) ^ (k + 2) ≤ completionWeight (k + 1) := by
  induction k with
  | zero => norm_num [completionWeight]
  | succ k ih =>
    let x : ℚ := (1 / 2 : ℚ) ^ (k + 2)
    have hx : 0 ≤ x := by positivity
    have hx' : x ≤ 1 / 4 := by
      dsimp [x]
      rw [pow_add]
      have hh : (1 / 2 : ℚ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    change (1 / 4 : ℚ) + (1 / 2 : ℚ) ^ ((k + 2) + 1) ≤ completionWeight ((k + 1) + 1)
    rw [completionWeight, pow_succ (1 / 2 : ℚ) (k + 2)]
    change 1 / 4 + x * (1 / 2) ≤ completionWeight (k + 1) * (1 - x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]

private theorem completionWeight_lower (k : ℕ) : (1 / 4 : ℚ) ≤ completionWeight k := by
  cases k with
  | zero => norm_num [completionWeight]
  | succ k =>
    have h := completionWeight_lower_aux k
    have hpos : 0 ≤ (1 / 2 : ℚ) ^ (k + 2) := by positivity
    linarith

private theorem four_mul_invertibleCount (n k : ℕ) :
    n.choose k ≤ 4 * invertibleCount (construct k n) := by
  have hstep (t : ℕ) (ht : t ≤ n) :
      score (greedyColumns k n 0) 0 ≤ score (greedyColumns k n t) t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      exact (ih (by omega)).trans (score_le_next (by omega))
  have h := hstep n le_rfl
  rw [score_zero, score_final] at h
  change (n.choose k : ℚ) * completionWeight k ≤ (invertibleCount (construct k n) : ℚ) at h
  have hh := (mul_le_mul_of_nonneg_left (completionWeight_lower k)
    (Nat.cast_nonneg (n.choose k))).trans h
  have hout : (n.choose k : ℚ) ≤ 4 * (invertibleCount (construct k n) : ℚ) := by
    linarith
  exact_mod_cast hout

end OMA.S_mo_221103

theorem OMA.solution : type_of% @OMA.S_mo_221103.main := by
  refine ⟨Polynomial.C 4, ?_, ?_⟩
  · intro n
    norm_num
  · intro n k _
    simpa using OMA.S_mo_221103.four_mul_invertibleCount n k
