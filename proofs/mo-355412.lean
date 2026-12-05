import OMAStatements.S_mo_355412
import Mathlib

private theorem hP (n : ℕ) (h : n < 250) :
    n.Prime ↔ (2 ≤ n ∧ ∀ d ∈ Finset.range 16, 2 ≤ d → d < n → ¬ d ∣ n) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d _ h2 hlt hd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with h1 | h1 <;> omega
  · rintro ⟨h2, H⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm hs hd => ?_⟩
    have h1 : m * m ≤ n := Nat.le_sqrt.mp hs
    have h3 : m < 16 := by
      by_contra hc
      have h16 : 16 ≤ m := by omega
      have : 16 * 16 ≤ m * m := Nat.mul_le_mul h16 h16
      omega
    have h4 : m < n := by
      have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
      omega
    exact H m (Finset.mem_range.mpr h3) hm h4 hd

private theorem hS (p : ℕ) (h : p < 250) :
    OMA.S_mo_355412.S p = ∑ q ∈ (Finset.range p).filter
      (fun n => 2 ≤ n ∧ ∀ d ∈ Finset.range 16, 2 ≤ d → d < n → ¬ d ∣ n), p % q := by
  unfold OMA.S_mo_355412.S Nat.primesBelow
  refine Finset.sum_congr (Finset.filter_congr fun q hq => ?_) fun _ _ => rfl
  exact hP q (lt_trans (Finset.mem_range.mp hq) h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem key : ∀ p ∈ Finset.range 250,
    (2 ≤ p ∧ ∀ d ∈ Finset.range 16, 2 ≤ d → d < p → ¬ d ∣ p) → 2 < p →
    (p ∣ (∑ q ∈ (Finset.range p).filter
      (fun n => 2 ≤ n ∧ ∀ d ∈ Finset.range 16, 2 ≤ d → d < n → ¬ d ∣ n), p % q)
      ↔ (p = 13 ∨ p = 167)) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem vals :
    List.map (fun p => ∑ q ∈ (Finset.range p).filter
      (fun n => 2 ≤ n ∧ ∀ d ∈ Finset.range 16, 2 ≤ d → d < n → ¬ d ∣ n), p % q)
      [3, 5, 7, 11, 13, 17, 19, 23, 29] = [1, 3, 4, 8, 13, 18, 27, 29, 46] := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_355412.main := by
  refine ⟨?_, fun p hp hpp h2 => ?_⟩
  · refine Eq.trans (List.map_congr_left fun p hp => hS p ?_) vals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  · have h := Finset.mem_range.mp hp
    rw [hS p h]
    exact key p hp ((hP p h).mp hpp) h2
