import OMAStatements.S_mo_111865
import Mathlib
open OMA.S_mo_111865
private theorem compat {n} (d : Fin n → Fin n → ℚ) (u v : Fin n → ℚ) (q : ℚ) : ok d u v q ↔ admissible d u v q := by
  unfold ok admissible
  simp only [Rat.cast_lt, ← Rat.cast_add, Rat.cast_le, Rat.cast_pos]
private theorem monoAd {n} (d : Fin n → Fin n → ℚ) (u v : Fin n → ℚ) (hv : ∀ i, 0 ≤ v i) {a b : ℝ} (h : a ≤ b) (ha : admissible d u v a) : admissible d u v b := by
  refine ⟨lt_of_lt_of_le ha.1 h, fun A => (ha.2 A).trans (add_le_add ?_ h)⟩
  apply Rat.cast_le.mpr
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hv i)
  intro j hj
  obtain ⟨i, hi, hij⟩ := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, lt_of_lt_of_le hij h⟩
theorem OMA.solution : type_of% @OMA.S_mo_111865.main := by
  intro n hn d hd hz hs ht u v hu hv k
  let B := mass u Finset.univ + 1
  have base : ok d u v B := by
    have h0 : 0 ≤ mass u Finset.univ := Finset.sum_nonneg (fun i _ => hu i)
    constructor
    · dsimp [B]; linarith
    · intro A
      have hA : mass u A ≤ mass u Finset.univ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hu i)
      have hV (S : Finset (Fin n)) : 0 ≤ mass v S := Finset.sum_nonneg (fun i _ => hv i)
      exact hA.trans (by dsimp [B]; linarith [hV (Finset.univ.filter fun j => ∃ i ∈ A, d i j < B)])
  let S := {r | admissible d u v r}
  have ne : S.Nonempty := ⟨B,(compat ..).mp base⟩
  have lb : 0 ∈ lowerBounds S := fun r hr => hr.1.le
  have upper (q : ℚ) (hq : ok d u v q) : sInf S ≤ (q : ℝ) := csInf_le ⟨0,lb⟩ ((compat ..).mp hq)
  have lower (q : ℚ) (hq : ¬ok d u v q) : (q : ℝ) ≤ sInf S := by
    apply le_csInf ne
    intro r hr
    by_contra! hh
    exact hq ((compat ..).mpr (monoAd d u v hv hh.le hr))
  induction k with
  | zero => exact ⟨by simpa [bisect] using le_csInf ne lb, upper B base, by simp [bisect]⟩
  | succ k ih =>
    obtain ⟨hl,hu',hw⟩ := ih
    simp only [bisect]
    split
    next h => exact ⟨hl,upper _ h,by simp only [pow_succ]; linarith [hw, div_div (mass u Finset.univ + 1) (2^k) 2]⟩
    next h => exact ⟨lower _ h,hu',by simp only [pow_succ]; linarith [hw, div_div (mass u Finset.univ + 1) (2^k) 2]⟩
