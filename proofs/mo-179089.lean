import OMAStatements.S_mo_179089
import Mathlib

namespace OMA.P_mo_179089

open Matrix OMA.S_mo_179089

private theorem exists_between (lower upper : Finset ℝ)
    (h : ∀ l ∈ lower, ∀ u ∈ upper, l ≤ u) :
    ∃ t, (∀ l ∈ lower, l ≤ t) ∧ ∀ u ∈ upper, t ≤ u := by
  by_cases hl : lower.Nonempty
  · exact ⟨lower.max' hl, fun l hm => lower.le_max' l hm, h _ (lower.max'_mem hl)⟩
  · by_cases hu : upper.Nonempty
    · exact ⟨upper.min' hu, fun l hm => (hl ⟨l, hm⟩).elim, fun u hm => upper.min'_le u hm⟩
    · exact ⟨0, fun l hm => (hl ⟨l, hm⟩).elim, fun u hm => (hu ⟨u, hm⟩).elim⟩

-- A scalar is feasible precisely when every lower bound is below every
-- upper bound and the inequalities with zero coefficient hold.
private theorem scalar_feasible {ι : Type*} (rows : Finset ι) (a b : ι → ℝ) :
    (∃ t : ℝ, ∀ r ∈ rows, a r * t + b r ≤ 0) ↔
      (∀ r ∈ rows, a r = 0 → b r ≤ 0) ∧
      (∀ r ∈ rows, a r < 0 → ∀ s ∈ rows, 0 < a s → a s * b r - a r * b s ≤ 0) := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    constructor
    · intro r hr har
      simpa [har] using ht r hr
    · intro r hr har s hs has
      have hr' := mul_nonpos_of_nonneg_of_nonpos has.le (ht r hr)
      have hs' := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr har.le) (ht s hs)
      nlinarith only [hr', hs']
  · rintro ⟨hzero, hpair⟩
    let lower := (rows.filter fun r => a r < 0).image fun r => -b r / a r
    let upper := (rows.filter fun r => 0 < a r).image fun r => -b r / a r
    have lower_mem (r : ι) (hr : r ∈ rows) (har : a r < 0) : -b r / a r ∈ lower :=
      Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, har⟩, rfl⟩
    have upper_mem (s : ι) (hs : s ∈ rows) (has : 0 < a s) : -b s / a s ∈ upper :=
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, has⟩, rfl⟩
    have ordered : ∀ l ∈ lower, ∀ u ∈ upper, l ≤ u := by
      intro l hl u hu
      rcases Finset.mem_image.mp hl with ⟨r, hr, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
      obtain ⟨hr, har⟩ := Finset.mem_filter.mp hr
      obtain ⟨hs, has⟩ := Finset.mem_filter.mp hs
      rw [le_div_iff₀ has, div_mul_eq_mul_div, div_le_iff_of_neg har]
      nlinarith only [hpair r hr har s hs has]
    obtain ⟨t, hl, hu⟩ := exists_between lower upper ordered
    refine ⟨t, fun r hr => ?_⟩
    rcases lt_trichotomy (a r) 0 with har | har | har
    · have h := (div_le_iff_of_neg' har).mp (hl _ (lower_mem r hr har))
      linarith only [h]
    · simpa [har] using hzero r hr har
    · have h := (le_div_iff₀' har).mp (hu _ (upper_mem r hr har))
      linarith only [h]

private def evalRow {m n : ℕ} (r : Row m n) (x : Fin m → ℝ) (z : Fin n → ℝ) : ℝ :=
  dotProduct r.1 x + dotProduct r.2 z

private theorem eval_cons {m n : ℕ} (r : Row (m + 1) n) (t : ℝ)
    (x : Fin m → ℝ) (z : Fin n → ℝ) :
    evalRow r (Fin.cons t x) z = r.1 0 * t + evalRow (tail r) x z := by
  simp only [evalRow, tail, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]

private theorem eval_pair {m n : ℕ} (r s : Row (m + 1) n)
    (x : Fin m → ℝ) (z : Fin n → ℝ) :
    evalRow (s.1 0 • tail r + (-r.1 0) • tail s) x z =
      s.1 0 * evalRow (tail r) x z - r.1 0 * evalRow (tail s) x z := by
  simp [evalRow, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

private theorem eliminate_iff {m n : ℕ} (rows : Finset (Row (m + 1) n))
    (x : Fin m → ℝ) (z : Fin n → ℝ) :
    (∃ t, ∀ r ∈ rows, evalRow r (Fin.cons t x) z ≤ 0) ↔
      ∀ r ∈ eliminate rows, evalRow r x z ≤ 0 := by
  classical
  simp only [eval_cons, scalar_feasible rows (fun r => r.1 0) (fun r => evalRow (tail r) x z)]
  simp only [eliminate, Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_filter,
    Finset.mem_product, and_imp, eval_pair]
  constructor
  · rintro ⟨hzero, hpair⟩
    refine ⟨hzero, ?_⟩
    rintro ⟨r, s⟩ hr hneg hs hpos
    exact hpair r hr hneg s hs hpos
  · rintro ⟨hzero, hpair⟩
    exact ⟨hzero, fun r hr hneg s hs hpos => @hpair (r, s) hr hneg hs hpos⟩

private theorem eliminateAll_iff {n : ℕ} (z : Fin n → ℝ) (m : ℕ) (rows : Finset (Row m n)) :
    (∃ x : Fin m → ℝ, ∀ r ∈ rows, evalRow r x z ≤ 0) ↔
      ∀ r ∈ eliminateAll m rows, dotProduct r.2 z ≤ 0 := by
  induction m with
  | zero =>
    simp [eliminateAll, evalRow, dotProduct]
  | succ m ih =>
    rw [eliminateAll, ← ih]
    constructor
    · rintro ⟨x, h⟩
      refine ⟨Fin.tail x, (eliminate_iff rows (Fin.tail x) z).mp ⟨x 0, ?_⟩⟩
      simpa only [Fin.cons_self_tail] using h
    · rintro ⟨x, h⟩
      obtain ⟨t, ht⟩ := (eliminate_iff rows x z).mpr h
      exact ⟨Fin.cons t x, ht⟩

private theorem inputRows_iff {m n p : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (T : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) (z : Fin n → ℝ) :
    (∀ r ∈ inputRows A T, evalRow r x z ≤ 0) ↔ A.mulVec x ≤ 0 ∧ T.mulVec x = z := by
  classical
  have evalA (i : Fin p) : evalRow (A i, 0) x z = A.mulVec x i := by
    simp [evalRow, Matrix.mulVec]
  have evalT (i : Fin n) : evalRow (T i, Pi.single i (-1)) x z = T.mulVec x i - z i := by
    simp [evalRow, Matrix.mulVec, single_dotProduct, sub_eq_add_neg]
  have evalNegT (i : Fin n) : evalRow (-T i, Pi.single i 1) x z = z i - T.mulVec x i := by
    simp [evalRow, Matrix.mulVec, single_dotProduct, neg_dotProduct, sub_eq_add_neg, add_comm]
  simp only [inputRows, Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_univ,
    forall_true_left, evalA, evalT, evalNegT, sub_nonpos]
  change (((∀ i, A.mulVec x i ≤ 0) ∧ (∀ i, T.mulVec x i ≤ z i)) ∧
    (∀ i, z i ≤ T.mulVec x i)) ↔ A.mulVec x ≤ 0 ∧ T.mulVec x = z
  constructor
  · rintro ⟨⟨ha, ht⟩, ht'⟩
    exact ⟨ha, funext fun i => le_antisymm (ht i) (ht' i)⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨ha, fun _ => le_rfl⟩, fun _ => le_rfl⟩

end OMA.P_mo_179089

open Matrix OMA.S_mo_179089 OMA.P_mo_179089

theorem OMA.solution : type_of% @OMA.S_mo_179089.main := by
  intro m n p q _ A R T hAR z
  constructor
  · calc
      (∃ x : Fin m → ℝ, A.mulVec x ≤ 0 ∧ T.mulVec x = z) ↔
          ∃ x : Fin m → ℝ, ∀ r ∈ inputRows A T, evalRow r x z ≤ 0 :=
        exists_congr fun x => (inputRows_iff A T x z).symm
      _ ↔ ∀ r ∈ eliminateAll m (inputRows A T), dotProduct r.2 z ≤ 0 :=
        eliminateAll_iff z m (inputRows A T)
      _ ↔ ∀ r ∈ imageRows A T, dotProduct r z ≤ 0 := by
        simp only [imageRows, Finset.forall_mem_image]
  · constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (hAR x).mp hx
      exact ⟨y, hy, (Matrix.mulVec_mulVec y T R).symm⟩
    · rintro ⟨y, hy, hz⟩
      exact ⟨R.mulVec y, (hAR _).mpr ⟨y, hy, rfl⟩, (Matrix.mulVec_mulVec y T R).trans hz⟩
