import OMAStatements.S_oeis_a107667
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_oeis_a107667

private lemma P_one (n m : ℕ) : P n 1 m = 1 := by unfold P; simp

private lemma P_rec {n k m : ℕ} (hk : 2 ≤ k) :
    P n k m = (if k < n then P (n - 1) k m else 0) + ((n + m : ℕ) : ℤ) * P n (k - 1) m := by
  conv_lhs => unfold P
  have h1 : ¬ k ≤ 1 := by omega
  by_cases h : k < n <;> simp [h1, h]

private lemma P_decomp (n k m : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    P n k m = (if k < n then P (n - 1) k (m + 1) else 0) +
      ∑ s ∈ Finset.Icc 2 k,
        P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (n - s + 1) (k - s + 1) (m + s - 1)) := by
  by_cases hk : k = 1
  · subst hk; simp [P_one, show 1 < n by omega]
  have hsplit : ∀ g : ℕ → ℤ,
      ∑ s ∈ Finset.Icc 2 k, g s = (∑ s ∈ Finset.Icc 2 (k - 1), g s) + g k := fun g => by
    have hs : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hs]
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ (k - 1) + 1), ← hs]
  rw [P_rec (by omega : 2 ≤ k), P_decomp n (k - 1) m hn (by omega) (by omega),
    if_pos (by omega : k - 1 < n), mul_add, Finset.mul_sum, hsplit]
  have htop : P (n - k + 1) (k - k + 1) (m + k - 1) = 1 := by
    rw [show k - k + 1 = 1 by omega, P_one]
  by_cases hlt : k < n
  · rw [if_pos hlt, if_pos hlt, P_decomp (n - 1) k m (by omega) hk1 (by omega), hsplit]
    have htop' : P (n - 1 - k + 1) (k - k + 1) (m + k - 1) = 1 := by
      rw [show k - k + 1 = 1 by omega, P_one]
    have hhead : (if k < n - 1 then P (n - 1 - 1) k (m + 1) else 0) +
        ((n + m : ℕ) : ℤ) * P (n - 1) (k - 1) (m + 1) = P (n - 1) k (m + 1) := by
      conv_rhs => rw [P_rec (by omega : 2 ≤ k)]
      rw [show (n - 1) + (m + 1) = n + m by omega]
    have hsum :
        (∑ s ∈ Finset.Icc 2 (k - 1),
          P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (n - 1 - s + 1) (k - s + 1) (m + s - 1))) +
        ∑ s ∈ Finset.Icc 2 (k - 1), ((n + m : ℕ) : ℤ) *
          (P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (n - s + 1) (k - 1 - s + 1) (m + s - 1))) =
        ∑ s ∈ Finset.Icc 2 (k - 1),
          P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (n - s + 1) (k - s + 1) (m + s - 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_Icc.mp hs
      have hrec := P_rec (n := n - s + 1) (k := k - s + 1) (m := m + s - 1) (by omega)
      rw [if_pos (by omega), show (n - s + 1) - 1 = n - 1 - s + 1 by omega,
        show (k - s + 1) - 1 = k - 1 - s + 1 by omega,
        show (n - s + 1) + (m + s - 1) = n + m by omega] at hrec
      rw [hrec]; ring
    rw [htop, htop', ← hhead, ← hsum]; ring
  · have hkn_eq : k = n := by omega
    subst hkn_eq
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    have hsum :
        ∑ s ∈ Finset.Icc 2 (k - 1), ((k + m : ℕ) : ℤ) *
          (P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (k - s + 1) (k - 1 - s + 1) (m + s - 1))) =
        ∑ s ∈ Finset.Icc 2 (k - 1),
          P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (k - s + 1) (k - s + 1) (m + s - 1)) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_Icc.mp hs
      have hrec := P_rec (n := k - s + 1) (k := k - s + 1) (m := m + s - 1) (by omega)
      rw [if_neg (lt_irrefl _), zero_add, show (k - s + 1) - 1 = k - 1 - s + 1 by omega,
        show (k - s + 1) + (m + s - 1) = k + m by omega] at hrec
      rw [hrec]; ring
    rw [htop, hsum]; ring
termination_by (n, k)
decreasing_by all_goals omega

private def T0 (n k : ℕ) : ℤ :=
  if k ≤ n then ((n : ℤ) + 1) * P (n - k + 1) (n - k + 1) k else 0

private lemma T0_spec : IsA107667 T0 := by
  refine ⟨fun n k h => if_neg (by omega), fun n k hkn => ?_⟩
  by_cases hnk : n = k
  · subst hnk
    have h0 : ∑ j ∈ Finset.range (n + 1), T0 n j * T0 j (n + 1) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        simp [T0, Nat.not_le.mpr (Finset.mem_range.mp hj)]
    rw [h0]; simp [T0, P_one]
  simp only [hnk, ↓reduceIte, zero_add]
  have hsub : ∑ j ∈ Finset.range (n + 1), T0 n j * T0 j (k + 1) =
      ∑ j ∈ Finset.Icc (k + 1) n, T0 n j * T0 j (k + 1) := by
    symm
    refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      fun j hj hnot => ?_
    have hjlt := Finset.mem_range.mp hj
    have : ¬ k + 1 ≤ j := fun h => hnot (Finset.mem_Icc.mpr ⟨h, by omega⟩)
    simp [T0, this]
  rw [hsub]
  simp only [T0, hkn, ↓reduceIte]
  rw [P_decomp (n - k + 1) (n - k + 1) k (by omega) (by omega) le_rfl,
    if_neg (lt_irrefl _), zero_add, Finset.mul_sum]
  refine Finset.sum_nbij (fun s => k + s - 1)
    (fun s hs => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hs; omega))
    (fun s₁ hs₁ s₂ hs₂ h => by have := Finset.mem_Icc.mp hs₁; have := Finset.mem_Icc.mp hs₂; dsimp at h; omega)
    (fun j hj => ⟨j - k + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; dsimp; omega⟩)
    fun s hs => ?_
  have hs' := Finset.mem_Icc.mp hs
  simp only [show k + s - 1 ≤ n by omega, show k + 1 ≤ k + s - 1 by omega, ↓reduceIte,
    show n - k + 1 - s + 1 = n - (k + s - 1) + 1 by omega,
    show k + s - 1 - (k + 1) + 1 = s - 1 by omega,
    show ((s + k : ℕ) : ℤ) = ((k + s - 1 : ℕ) : ℤ) + 1 by omega]
  ring

private lemma T_unique {T : ℕ → ℕ → ℤ} (hT : IsA107667 T) (n k : ℕ) : T n k = T0 n k := by
  by_cases hkn : k ≤ n
  · rw [hT.2 n k hkn, T0_spec.2 n k hkn]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt := Finset.mem_range.mp hj
    by_cases hjk : j < k + 1
    · rw [hT.1 j (k + 1) hjk, T0_spec.1 j (k + 1) hjk, mul_zero, mul_zero]
    · rw [T_unique hT n j, T_unique hT j (k + 1)]
  · rw [hT.1 n k (by omega), T0_spec.1 n k (by omega)]
termination_by (n, n - k)
decreasing_by all_goals omega

theorem OMA.solution : type_of% @OMA.S_oeis_a107667.main :=
  ⟨⟨T0, T0_spec⟩, fun T hT n m => by
    rw [T_unique hT]
    simp only [T0, show m ≤ n + m by omega, ↓reduceIte, show n + m - m + 1 = n + 1 by omega]
    push_cast; ring⟩
