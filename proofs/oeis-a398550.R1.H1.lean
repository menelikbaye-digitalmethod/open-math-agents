import OMAReductions.R_oeis_a398550_R1
import Mathlib

open OMA.S_oeis_a398550
open scoped BigOperators

/-- Denominators for weights 1 through k+2, after the remainder has become 1/q. -/
private def denominators : (k : ℕ) → ℕ → Fin (k + 2) → ℕ
  | 0, q => Fin.snoc (fun _ : Fin 1 => q + 1) (2 * (q * (q + 1)))
  | k + 1, q =>
    let d := (k + 3) * q + 1
    Fin.snoc (denominators k (q * d)) d

private theorem base_order {q : ℕ} (hq : 2 ≤ q) : q + 1 < 2 * (q * (q + 1)) := by
  have h : q ≤ q * (q + 1) := Nat.le_mul_of_pos_right q (by omega)
  omega

private theorem step_order (k : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    q < (k + 3) * q + 1 ∧ (k + 3) * q + 1 < q * ((k + 3) * q + 1) := by
  have h : q ≤ (k + 3) * q := Nat.le_mul_of_pos_left q (by omega)
  refine ⟨by omega, ?_⟩
  simpa only [one_mul] using
    (Nat.mul_lt_mul_of_pos_right (show 1 < q by omega)
      (show 0 < (k + 3) * q + 1 by omega))

private theorem denominators_bound (k q : ℕ) (hq : 2 ≤ q) :
    (∀ i, q < denominators k q i) ∧ Function.Injective (denominators k q) := by
  induction k generalizing q with
  | zero =>
    have h := base_order hq
    constructor
    · intro i
      fin_cases i <;> simp [denominators, Fin.snoc] <;> omega
    · apply Fin.snoc_injective_of_injective (fun _ _ _ => Subsingleton.elim _ _)
      rintro ⟨i, hi⟩
      exact h.ne hi
  | succ k ih =>
    let d := (k + 3) * q + 1
    have hdq : q < d := (step_order k hq).1
    have hdnext : d < q * d := (step_order k hq).2
    have hnext : 2 ≤ q * d := by omega
    obtain ⟨hgt, hinj⟩ := ih (q * d) hnext
    constructor
    · intro i
      change q < (Fin.snoc (denominators k (q * d)) d : Fin (k + 3) → ℕ) i
      induction i using Fin.lastCases with
      | cast j => simpa only [Fin.snoc_castSucc] using (hdq.trans (hdnext.trans (hgt j)))
      | last => simpa only [Fin.snoc_last] using hdq
    · change Function.Injective (Fin.snoc (denominators k (q * d)) d)
      apply Fin.snoc_injective_of_injective hinj
      rintro ⟨j, he⟩
      exact (hdnext.trans (hgt j)).ne he.symm

private def weightedSum {n : ℕ} (x : Fin n → ℕ) : ℚ :=
  ∑ i, ((i.val + 1 : ℕ) : ℚ) / (x i : ℚ)

private theorem weightedSum_snoc {n : ℕ} (x : Fin n → ℕ) (d : ℕ) :
    weightedSum (Fin.snoc x d) = weightedSum x + ((n + 1 : ℕ) : ℚ) / (d : ℚ) := by
  simp [weightedSum, Fin.sum_univ_castSucc]

private theorem denominators_sum (k q : ℕ) (hq : 2 ≤ q) :
    weightedSum (denominators k q) = 1 / (q : ℚ) := by
  induction k generalizing q with
  | zero =>
    have hqQ : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
    rw [denominators, weightedSum_snoc]
    simp [weightedSum]
    field_simp
  | succ k ih =>
    let d := (k + 3) * q + 1
    have hnext : 2 ≤ q * d := by
      have := (step_order k hq).1
      have := (step_order k hq).2
      dsimp [d]
      omega
    have hqQ : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
    change weightedSum (Fin.snoc (denominators k (q * d)) d) = _
    rw [weightedSum_snoc, ih (q * d) hnext]
    dsimp [d]
    push_cast
    field_simp
    ring

private def twoIndex (k : ℕ) : Fin (k + 2) := ⟨1, by omega⟩

private theorem denominator_at_two (k q : ℕ) :
    denominators k q (twoIndex k) =
      2 * (((List.range k).reverse.map (fun i => i + 3)) ++ [1]).foldl
        (fun r w => r * (w * r + 1)) q := by
  induction k generalizing q with
  | zero =>
    have h : twoIndex 0 = Fin.last 1 := rfl
    rw [h, denominators, Fin.snoc_last]
    simp
  | succ k ih =>
    change (Fin.snoc (denominators k (q * ((k + 3) * q + 1))) ((k + 3) * q + 1) :
      Fin (k + 3) → ℕ) (twoIndex k).castSucc = _
    rw [Fin.snoc_castSucc, ih]
    simp only [List.range_succ, List.reverse_concat, List.map_cons, List.cons_append, List.foldl_cons]

theorem OMA.solution : OMA.R_oeis_a398550_R1.H1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  let q := k + 4 + 1
  let tail := denominators k q
  let x : Fin (k + 4) → ℕ := Fin.snoc (Fin.snoc tail 1) q
  have hq : 2 ≤ q := by dsimp [q]; omega
  obtain ⟨tail_gt, tail_inj⟩ := denominators_bound k q hq
  have no_one : (1 : ℕ) ∉ Set.range tail := by
    rintro ⟨i, hi⟩
    have h := tail_gt i
    change tail i = 1 at hi
    change q < tail i at h
    omega
  have no_q : q ∉ Set.range (Fin.snoc tail (1 : ℕ)) := by
    rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | cast j =>
      have h := tail_gt j
      change q < tail j at h
      simp only [Fin.snoc_castSucc] at hi
      omega
    | last =>
      simp only [Fin.snoc_last] at hi
      omega
  refine ⟨x, ⟨Fin.snoc_injective_of_injective
    (Fin.snoc_injective_of_injective tail_inj no_one) no_q, ?_, ?_⟩, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | cast j =>
      induction j using Fin.lastCases with
      | cast j =>
        have h := tail_gt j
        change q < tail j at h
        simp only [x, Fin.snoc_castSucc]
        omega
      | last => simp [x]
    | last => simpa [x] using (show 0 < q by omega)
  · change weightedSum (Fin.snoc (Fin.snoc tail 1) q) = _
    rw [weightedSum_snoc, weightedSum_snoc]
    change weightedSum (denominators k q) + _ + _ = _
    rw [denominators_sum k q hq]
    dsimp [q]
    push_cast
    field_simp
    <;> ring
  · refine ⟨(twoIndex k).castSucc.castSucc, ?_⟩
    simp only [x, Fin.snoc_castSucc, tail, denominator_at_two, greedyMaximum, Nat.add_sub_cancel,
      q]
