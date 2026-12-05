import OMAStatements.S_oeis_a267794
import Mathlib

namespace OMA.A267794Proof

open OMA.S_oeis_a267794

theorem terms_length (k : ℕ) : ∀ n, (terms k n).length = n
  | 0 => rfl
  | n + 1 => by simp [terms, terms_length k n]

theorem terms_getD (k : ℕ) : ∀ n i, i < n → (terms k n).getD i 0 = s k i
  | 0, i, h => by omega
  | n + 1, i, h => by
    by_cases hi : i < n
    · have := terms_getD k n i hi
      rw [← this]
      show (terms k n ++ [next k (terms k n)]).getD i 0 = _
      rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hi)]
    · have : i = n := by omega
      subst this
      rfl

theorem s_eq (k n : ℕ) : s k n = next k (terms k n) := by
  show (terms k n ++ [next k (terms k n)]).getD n 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

theorem conv (k n i : ℕ) (hk : k ≤ n) :
    (i < (terms k n).length - k ∧ ∀ t, t < k →
        (terms k n).getD (i + t) 0 = (terms k n).getD ((terms k n).length - k + t) 0) ↔
      (i < n - k ∧ ∀ t, t < k → s k (i + t) = s k (n - k + t)) := by
  rw [terms_length]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht => ?_⟩
    have := h2 t ht
    rwa [terms_getD k n _ (by omega), terms_getD k n _ (by omega)] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht => ?_⟩
    rw [terms_getD k n _ (by omega), terms_getD k n _ (by omega)]
    exact h2 t ht

theorem s_zero (k n : ℕ)
    (h : ¬ (k ≤ n ∧ ∃ i, i < n - k ∧ ∀ t, t < k → s k (i + t) = s k (n - k + t))) :
    s k n = 0 := by
  rw [s_eq]
  unfold next
  split_ifs with h1 h2
  · rfl
  · exfalso
    rw [terms_length] at h1
    obtain ⟨i, hi⟩ := h2
    exact h ⟨by omega, i, (conv k n i (by omega)).1 hi⟩
  · rfl

theorem s_pos (k n : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i < n - k)
    (h : ∀ t, t < k → s k (i + t) = s k (n - k + t)) : 0 < s k n := by
  rw [s_eq]
  unfold next
  split_ifs with h1 h2
  · rw [terms_length] at h1
    omega
  · obtain ⟨j, hj⟩ := h2
    have hspec := Nat.findGreatest_spec (P := fun i => i < (terms k n).length - k ∧ ∀ t, t < k →
        (terms k n).getD (i + t) 0 = (terms k n).getD ((terms k n).length - k + t) 0)
      (Nat.le_of_lt hj.1) hj
    have := hspec.1
    omega
  · exact absurd ⟨i, (conv k n i hk).2 ⟨hi, h⟩⟩ h2

end OMA.A267794Proof

open OMA.S_oeis_a267794 OMA.A267794Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a267794.main := by
  intro k hk
  have A : ∀ n, n ≤ k → s k n = 0 := by
    intro n hn
    apply s_zero
    rintro ⟨h1, i, hi, -⟩
    omega
  have B : 0 < s k (k + 1) := by
    refine s_pos k (k + 1) (by omega) 0 (by omega) (fun t ht => ?_)
    rw [A _ (by omega), A _ (by omega)]
  have C : ∀ t, 1 ≤ t → t ≤ k → s k (k + 1 + t) = 0 := by
    intro t ht1 ht2
    apply s_zero
    rintro ⟨-, i, hi, h⟩
    have h3 := h (k - t) (by omega)
    rw [show k + 1 + t - k + (k - t) = k + 1 by omega, A _ (by omega)] at h3
    omega
  have D : 0 < s k (k + 1 + k + 1) := by
    refine s_pos k (k + 1 + k + 1) (by omega) 0 (by omega) (fun u hu => ?_)
    rw [A _ (by omega), show k + 1 + k + 1 - k + u = k + 1 + (u + 1) by omega,
      C (u + 1) (by omega) (by omega)]
  refine ⟨⟨k + 1, B, C, D⟩, ?_⟩
  intro j _
  by_contra hcon
  push_neg at hcon
  have E := s_pos k (j + (k + 1)) (by omega) 0 (by omega) (fun u hu => by
    rw [A _ (by omega), show j + (k + 1) - k + u = j + (u + 1) by omega,
      hcon (u + 1) (by omega) (by omega)])
  have F := hcon (k + 1) (by omega) (by omega)
  omega
