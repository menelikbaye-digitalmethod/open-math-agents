import OMAStatements.S_oeis_a082235

/-! Disproof: every term of A081847 ends in a digit 0,1,3,5,6,8 (the possible last digits of a triangular number), so no term equals 2 and 21 = T(6) is never a concatenation. -/

namespace A082235Disproof
open OMA.S_oeis_a082235

def good : Finset ℕ := {0, 1, 3, 5, 6, 8}

theorem tri_mod (k : ℕ) : (k * (k + 1) / 2) % 10 ∈ good := by
  have h2 : k * (k + 1) = 2 * (k * (k + 1) / 2) := by
    have := Nat.even_mul_succ_self k
    rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp this)]
  have h3 : (k * (k + 1)) % 20 = ((k % 20) * ((k % 20) + 1)) % 20 := by
    exact ((Nat.mod_modEq k 20).mul ((Nat.mod_modEq k 20).add_right 1)).symm
  have h4 : (k * (k + 1) / 2) % 10 = ((k * (k + 1)) % 20) / 2 := by omega
  rw [h4, h3]
  have hr : k % 20 < 20 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 20) <;> decide

theorem concat_mod (p m : ℕ) (hm : 0 < m) : concat p m % 10 = m % 10 := by
  unfold concat
  have hL : (Nat.digits 10 m).length ≠ 0 := by
    simp [Nat.digits_ne_nil_iff_ne_zero, hm.ne']
  obtain ⟨L, hL'⟩ : ∃ L, (Nat.digits 10 m).length = L + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hL).symm⟩
  rw [hL', pow_succ]
  have : p * (10 ^ L * 10) = 10 * (p * 10 ^ L) := by ring
  rw [this]
  omega

theorem exists_ok (p : ℕ) (S : Finset ℕ) :
    {m : ℕ | 0 < m ∧ IsTriangular (concat p m) ∧ concat p m ∉ S}.Nonempty := by
  set B := S.sup id + p + 1 with hB
  set N := 10 ^ B with hN
  have hBN : B < N := Nat.lt_pow_self (by norm_num)
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
  set A := (10 * p + 1) * N with hA
  have hex : ∃ j : ℕ, 2 * A ≤ j * (j + 1) := ⟨2 * A, by nlinarith⟩
  classical
  set j := Nat.find hex with hj
  have hjA : 2 * A ≤ j * (j + 1) := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0] at hjA
    have : 1 ≤ A := by rw [hA]; nlinarith
    omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hmin : ¬ 2 * A ≤ i * (i + 1) := Nat.find_min hex (by omega)
  have hmin' : i * (i + 1) < 2 * A := by omega
  have hi9 : i < 9 * N := by
    by_contra hc
    push Not at hc
    have : 9 * N * (9 * N + 1) ≤ i * (i + 1) := Nat.mul_le_mul hc (by omega)
    have hpN : p + 1 ≤ N := by omega
    nlinarith
  set T := j * (j + 1) / 2 with hT
  have hT2 : j * (j + 1) = 2 * T := by
    have := Nat.even_mul_succ_self j
    rw [hT, Nat.mul_div_cancel' (even_iff_two_dvd.mp this)]
  have hTlo : A ≤ T := by omega
  have hThi : T < A + 9 * N := by
    rw [hi] at hT2
    have : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
    omega
  set m := T - 10 * p * N with hm
  have hAe : A = 10 * p * N + N := by rw [hA]; ring
  have hmlo : N ≤ m := by omega
  have hmhi : m < 10 * N := by omega
  have hm0 : m ≠ 0 := by omega
  have hlen : (Nat.digits 10 m).length = B + 1 := by
    rw [Nat.length_digits 10 m (by norm_num) hm0]
    congr 1
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact hmlo
    · rw [pow_succ]; omega
  have hcat : concat p m = T := by
    unfold concat
    rw [hlen, pow_succ, ← hN]
    have : p * (N * 10) = 10 * p * N := by ring
    rw [this]; omega
  refine ⟨m, by omega, ?_, ?_⟩
  · rw [hcat]; exact ⟨j, rfl⟩
  · rw [hcat]
    intro hs
    have s_le : id T ≤ S.sup id := Finset.le_sup hs
    simp at s_le
    omega

theorem next_prop (st : ℕ × Finset ℕ) : 0 < (next st).1 ∧ (next st).1 % 10 ∈ good := by
  have hmem := Nat.sInf_mem (exists_ok st.1 st.2)
  obtain ⟨h0, ⟨k, hk⟩, _⟩ := hmem
  refine ⟨h0, ?_⟩
  show (sInf {m : ℕ | 0 < m ∧ IsTriangular (concat st.1 m) ∧ concat st.1 m ∉ st.2}) % 10 ∈ good
  rw [← concat_mod st.1 _ h0, hk]
  exact tri_mod k

theorem state_prop (n : ℕ) : 0 < (state n).1 ∧ (state n).1 % 10 ∈ good := by
  cases n with
  | zero => simp [state, good]
  | succ n =>
    unfold state
    rw [Function.iterate_succ_apply']
    exact next_prop _

end A082235Disproof

open OMA.S_oeis_a082235 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a082235.main) := by
  intro h
  obtain ⟨n, -, h21⟩ := h 21 ⟨6, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hx0, hxg⟩ := A082235Disproof.state_prop (n - 1 - 1)
  obtain ⟨hy0, hyg⟩ := A082235Disproof.state_prop (n - 1)
  unfold a concat at h21
  set x := (state (n - 1 - 1)).1
  set y := (state (n - 1)).1
  set L := (Nat.digits 10 y).length with hLdef
  have hylt : y < 10 ^ L := Nat.lt_base_pow_length_digits (by norm_num)
  have hL0 : L ≠ 0 := by
    simp [hLdef, Nat.digits_ne_nil_iff_ne_zero, hy0.ne']
  have hLle : 10 ^ L ≤ 21 := by
    have : 10 ^ L ≤ x * 10 ^ L := Nat.le_mul_of_pos_left _ hx0
    omega
  have hL1 : L = 1 := by
    by_contra hc
    have : 10 ^ 2 ≤ 10 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [hL1] at h21 hylt
  have hx2 : x = 2 := by omega
  rw [hx2] at hxg
  simp [A082235Disproof.good] at hxg

-- The statement statements/oeis-a082235.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
