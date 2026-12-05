import OMAStatements.S_oeis_a347834
import Mathlib

namespace OMA.P347834
open OMA.S_oeis_a347834

lemma pow4 (n : ℕ) : 3 * ((4 ^ n - 1) / 3) + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    rw [h]; omega

lemma Asucc (k n : ℕ) : A k (n + 1) = 4 * A k n + 1 := by
  unfold A
  have h := pow4 n
  have h2 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
  have h3 : (4 * 4 ^ n - 1) / 3 = 4 * ((4 ^ n - 1) / 3) + 1 := by omega
  rw [h2, h3]; ring

lemma A0 (k : ℕ) : A k 0 = 2 * (k + k / 3) - 1 := by simp [A]

lemma Aodd (k n : ℕ) (hk : 1 ≤ k) : A k n % 2 = 1 := by
  induction n with
  | zero => rw [A0]; omega
  | succ n ih => rw [Asucc]; omega

lemma Amod (k n : ℕ) (hk : 1 ≤ k) : A k (n + 1) % 8 = 5 := by
  rw [Asucc]; have := Aodd k n hk; omega

lemma A0mod (k : ℕ) (hk : 1 ≤ k) : A k 0 % 8 ≠ 5 := by
  rw [A0]; omega

lemma uniq (n : ℕ) : ∀ (k k' n' : ℕ), 1 ≤ k → 1 ≤ k' → A k n = A k' n' → k = k' ∧ n = n' := by
  induction n with
  | zero =>
    intro k k' n' hk hk' h
    cases n' with
    | zero => rw [A0, A0] at h; omega
    | succ m' => have := Amod k' m' hk'; have := A0mod k hk; omega
  | succ m ih =>
    intro k k' n' hk hk' h
    cases n' with
    | zero => have := Amod k m hk; have := A0mod k' hk'; omega
    | succ m' =>
      rw [Asucc, Asucc] at h
      have := ih k k' m' hk hk' (by omega)
      exact ⟨this.1, by rw [this.2]⟩

lemma exist (N : ℕ) : N % 2 = 1 → ∃ k n, 1 ≤ k ∧ A k n = N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases h5 : N % 8 = 5
    · obtain ⟨k, n, hk, hA⟩ := ih ((N - 1) / 4) (by omega) (by omega)
      exact ⟨k, n + 1, hk, by rw [Asucc, hA]; omega⟩
    · exact ⟨(N + 1) / 2 - (N + 1) / 2 / 4, 0, by omega, by rw [A0]; omega⟩

theorem sol : type_of% @OMA.S_oeis_a347834.main := by
  intro N hN
  obtain ⟨k, n, hk, hA⟩ := exist N (Nat.odd_iff.1 hN)
  refine ⟨(k, n), ⟨hk, hA⟩, ?_⟩
  rintro ⟨k', n'⟩ ⟨hk', hA'⟩
  obtain ⟨h1, h2⟩ := uniq n' k' k n hk' hk (hA'.trans hA.symm)

  rw [h1, h2]

end OMA.P347834

theorem OMA.solution : type_of% @OMA.S_oeis_a347834.main := OMA.P347834.sol
