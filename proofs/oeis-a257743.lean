import OMAStatements.S_oeis_a257743
import Mathlib

namespace OMA.A257743
open OMA.S_oeis_a257743

lemma op_mul {f y : ℕ} (hy : y % 2 = 1) : oddPart (2 ^ f * y) = y := by
  unfold oddPart
  rw [Nat.factorization_mul (pow_ne_zero f (by decide)) (by omega), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by omega),
    add_zero, Nat.mul_div_cancel_left y (by positivity)]

lemma pre (y : ℕ) (hy2 : y % 2 = 1) (hy3 : y % 3 ≠ 0) :
    ∃ x, x % 2 = 1 ∧ x % 3 ≠ 0 ∧ x ≠ 1 ∧ ¬ x.Prime ∧ T x = y := by
  obtain ⟨e, he1, he⟩ : ∃ e, 1 ≤ e ∧ 2 ^ e * y % 9 = 7 := by
    have : y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 4 ∨ y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h
    · exact ⟨4, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨5, by omega, by omega⟩
    · exact ⟨6, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  have hP2 : 2 ∣ 2 ^ e * y := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) y
  obtain ⟨m, hm⟩ : ∃ m, 3 * m + 1 = 2 ^ e * y := ⟨2 ^ e * y / 3, by omega⟩
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.2 (by omega)
  have hgcd : Nat.gcd m 3 = 1 := (Nat.prime_three.coprime_iff_not_dvd.2 (by omega)).symm
  have hWm : Nat.ModEq m (2 ^ (m.totient * 6)) 1 := by
    have h := (Nat.ModEq.pow_totient hcop).pow 6; rwa [one_pow, ← pow_mul] at h
  have hW9 : Nat.ModEq 9 (2 ^ (m.totient * 6)) 1 := by
    have h := (show Nat.ModEq 9 (2 ^ 6) 1 by decide).pow m.totient
    rwa [one_pow, ← pow_mul, mul_comm] at h
  have htot : 0 < m.totient := Nat.totient_pos.2 (by omega)
  have hW2 : 2 ≤ 2 ^ (m.totient * 6) := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ m.totient * 6 by omega)
  have hQ9 : (2 ^ e * y) * 2 ^ (m.totient * 6) % 9 = 7 := (show Nat.ModEq 9 (2 ^ e * y) 7 from he).mul hW9
  have hQ2 : 2 ∣ (2 ^ e * y) * 2 ^ (m.totient * 6) := Dvd.dvd.mul_right hP2 _
  obtain ⟨x, hx⟩ : ∃ x, 3 * x + 1 = (2 ^ e * y) * 2 ^ (m.totient * 6) :=
    ⟨(2 ^ e * y) * 2 ^ (m.totient * 6) / 3, by omega⟩
  have hxm : m < x := by
    have := Nat.mul_le_mul (le_refl (2 ^ e * y)) hW2; omega
  have hQm : Nat.ModEq m (3 * x + 1) (3 * m + 1) := by
    have h := Nat.ModEq.mul_left (2 ^ e * y) hWm; rwa [← hx, mul_one, ← hm] at h
  have h4 : Nat.ModEq m x m := Nat.ModEq.cancel_left_of_coprime hgcd (Nat.ModEq.add_right_cancel' 1 hQm)
  have hdvd : m ∣ x := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h4)
  refine ⟨x, by omega, by omega, by omega, fun hp => by rcases hp.eq_one_or_self_of_dvd m hdvd with h | h <;> omega, ?_⟩
  unfold T; rw [hx, show (2 ^ e * y) * 2 ^ (m.totient * 6) = 2 ^ (e + m.totient * 6) * y by rw [pow_add]; ring]
  exact op_mul hy2

lemma chain (N : ℕ) : ∃ n, n % 2 = 1 ∧ n % 3 ≠ 0 ∧
    (∀ k < N, T^[k] n ≠ 1 ∧ ¬ (T^[k] n).Prime) ∧ T^[N] n = 5 := by
  induction N with
  | zero => exact ⟨5, by decide, by decide, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | succ N ih =>
    obtain ⟨n, hn2, hn3, hk, hN⟩ := ih
    obtain ⟨x, hx2, hx3, hx1, hxp, hTx⟩ := pre n hn2 hn3
    refine ⟨x, hx2, hx3, fun k hk' => ?_, by show T^[N] (T x) = 5; rw [hTx]; exact hN⟩
    cases k with
    | zero => exact ⟨hx1, hxp⟩
    | succ j => show T^[j] (T x) ≠ 1 ∧ ¬ (T^[j] (T x)).Prime; rw [hTx]; exact hk j (by omega)

end OMA.A257743

open OMA.S_oeis_a257743 OMA.A257743 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257743.main := by
  intro N _
  obtain ⟨n, hn2, _, hk, hN5⟩ := chain N
  refine ⟨n, by omega, ?_⟩
  unfold a; rw [show oddPart n = n by simpa using op_mul (f := 0) hn2]
  have hle : N ≤ sInf {k | T^[k] n = 1 ∨ (T^[k] n).Prime} := le_csInf
    ⟨N, Or.inr (by rw [hN5]; norm_num)⟩ fun b hb => by
      by_contra hlt; push_neg at hlt
      exact hb.elim (hk b hlt).1 (hk b hlt).2
  omega
