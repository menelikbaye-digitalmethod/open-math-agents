import OMAStatements.S_mo_245607
import Mathlib

open OMA.S_mo_245607 Polynomial
open scoped BigOperators

private theorem forward {n : ℕ} (v : Weights n) : ∃ p : Polynomial ℝ,
    p.natDegree ≤ 2^n ∧ ∀ x, output v x = p.eval x := by
  induction v with
  | base a b =>
    refine ⟨C a * X + C b, ?_, ?_⟩
    · apply (natDegree_add_le ..).trans
      apply max_le
      · calc
          (C a * X).natDegree ≤ (C a).natDegree + X.natDegree := natDegree_mul_le
          _ ≤ 1 := by simp
      · simp
    · intro x; simp [output]
  | @layer n s w b c d ih =>
    choose p hp he using ih
    let q := fun i => C (b i) + ∑ j, C (w i j) * p j
    have hq (i) : (q i).natDegree ≤ 2^n := by
      apply (natDegree_add_le ..).trans
      apply max_le
      · simp
      · apply natDegree_sum_le_of_forall_le
        intro j _
        calc
          (C (w i j) * p j).natDegree ≤ (C (w i j)).natDegree + (p j).natDegree := natDegree_mul_le
          _ ≤ 2^n := by simpa using hp j
    refine ⟨C d + ∑ i, C (c i) * q i ^ 2, ?_, ?_⟩
    · apply (natDegree_add_le ..).trans
      apply max_le
      · simp
      · apply natDegree_sum_le_of_forall_le
        intro i _
        calc
          (C (c i) * q i ^ 2).natDegree ≤ (C (c i)).natDegree + (q i ^ 2).natDegree := natDegree_mul_le
          _ ≤ 2 * 2^n := by
            simp only [natDegree_C, zero_add]
            exact (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (hq i)))
          _ = 2^(n+1) := by rw [pow_succ]; ring
    · intro x; simp [output, q, eval_finsetSum, he]

private theorem combine {n : ℕ} (a b c : Weights n) : ∃ v : Weights (n+1),
    ∀ x, output v x = output a x + output b x * output c x := by
  refine ⟨.layer ![a,b,c] ![![1,0,0],![1,0,0],![0,1,1],![0,1,-1]]
    ![1,-1,0,0] ![1/4,-1/4,1/4,-1/4] 0, ?_⟩
  intro x
  simp [output, Fin.sum_univ_succ]; ring

private theorem expansion (p : Polynomial ℝ) {m : ℕ} (hm : p.natDegree < m) :
    p = ∑ i ∈ Finset.range m, C (p.coeff i) * X^i := by
  calc
    p = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X^i :=
      p.as_sum_range_C_mul_X_pow
    _ = ∑ i ∈ Finset.range m, C (p.coeff i) * X^i := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i hi him
      simp only [Finset.mem_range] at hi him
      have h : p.natDegree < i := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt h]

private theorem backward (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ 2^n) :
    ∃ v : Weights n, ∀ x, output v x = p.eval x := by
  induction n generalizing p with
  | zero =>
    refine ⟨.base (p.coeff 1) (p.coeff 0), ?_⟩
    intro x
    have H := congrArg (Polynomial.eval x) (expansion p (m := 2) (by simp at hp; omega))
    simp [Finset.sum_range_succ] at H
    simp [output]
    linarith
  | succ n ih =>
    let D := 2^n
    let lo : Polynomial ℝ := ∑ i ∈ Finset.range D, C (p.coeff i) * X^i
    let hi : Polynomial ℝ := ∑ i ∈ Finset.range (D+1), C (p.coeff (D+i)) * X^i
    have bound (k : ℕ) (hk : k ≤ D+1) (t : ℕ → ℝ) :
        (∑ i ∈ Finset.range k, C (t i) * X^i).natDegree ≤ D := by
      apply natDegree_sum_le_of_forall_le
      intro i h; simp only [Finset.mem_range] at h
      calc
        (C (t i) * X^i).natDegree ≤ (C (t i)).natDegree + (X^i).natDegree := natDegree_mul_le
        _ ≤ D := by simp; omega
    obtain ⟨a,ha⟩ := ih lo (bound D (by omega) _)
    obtain ⟨b,hb⟩ := ih ((X : Polynomial ℝ)^D) (by simp [D])
    obtain ⟨c,hc⟩ := ih hi (bound _ le_rfl _)
    obtain ⟨v,hv⟩ := combine a b c
    refine ⟨v,fun x => ?_⟩
    have H := expansion p (m := D+(D+1)) (show p.natDegree < D+(D+1) by
      dsimp [D]
      rw [pow_succ] at hp
      omega)
    rw [Finset.sum_range_add] at H
    rw [hv, ha, hb, hc]
    conv_rhs => rw [H]
    simp [lo, hi, eval_finsetSum, Finset.mul_sum, pow_add]
    apply Finset.sum_congr rfl
    intro i _; ring

theorem OMA.solution : type_of% @OMA.S_mo_245607.main := by
  intro n f
  constructor
  · rintro ⟨v,rfl⟩; exact forward v
  · rintro ⟨p,h,e⟩; obtain ⟨v,hv⟩ := backward n p h
    exact ⟨v,funext fun x => (hv x).trans (e x).symm⟩
