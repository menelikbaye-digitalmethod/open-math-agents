import OMAStatements.S_oeis_a092878

-- Credit: @thesky1231
/-!
Shapiro's conjecture on minima of iterated totient classes. An even number
that first reaches 2 after n steps is at least 2^(n+1), since the totient
of an even number is at most half the input. Consequently a single smaller
witness forces the class minimum to be odd, with no search for the minimum.

The accompanying finite-range proof builds its witnesses as products of
a 1712-bit prime, 65537, and one of sixteen small factors.
-/

namespace OMA.R_oeis_a092878_R1

open OMA.S_oeis_a092878

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 16000000 →
  ∃ m : ℕ, Odd m ∧ Nat.totient^[n] m = 2 ∧ m < 2 ^ (n + 1)

def H2 : Prop := ∀ n : ℕ, 16000000 < n →
  ∃ m : ℕ, Nat.totient^[n] m = 2 ∧ m < 2 ^ (n + 1)

theorem even_totient_half (k : ℕ) (he : Even k) : 2 * k.totient ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨m, rfl⟩ := he.two_dvd
    by_cases z : m = 0
    · simp [z]
    rcases Nat.even_or_odd m with hm | hm
    · have h := ih m (by omega) hm
      rw [Nat.totient_two_mul_of_even hm]
      omega
    · rw [Nat.totient_two_mul_of_odd hm]
      have := Nat.totient_le m
      omega

theorem even_class_lower (n k : ℕ) (he : Even k) (reaches : Nat.totient^[n] k = 2) :
    2 ^ (n + 1) ≤ k := by
  have desc (i x : ℕ) : Nat.totient^[i] x ≤ x := by
    induction i generalizing x with
    | zero => simp
    | succ i ih => exact (ih x.totient).trans (Nat.totient_le _)
  induction n generalizing k with
  | zero => simpa using reaches.ge
  | succ n ih =>
    rw [Function.iterate_succ_apply] at reaches
    have phiTwo : 2 ≤ k.totient := reaches ▸ desc n k.totient
    have large : 2 < k := by
      by_contra! small
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp at phiTwo
    have h := ih k.totient (Nat.totient_even large) reaches
    have half := even_totient_half k he
    rw [pow_succ]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092878.main := by
  intro finite tail n hn
  have witness : ∃ m ∈ phiClass n, m < 2 ^ (n + 1) := by
    by_cases small : n ≤ 16000000
    · obtain ⟨m, _, hit, below⟩ := finite n hn small
      exact ⟨m, hit, below⟩
    · exact tail n (by omega)
  obtain ⟨m, hm, below⟩ := witness
  have smallest := Nat.sInf_le hm
  rcases Nat.even_or_odd (sInf (phiClass n)) with he | ho
  · have hit := Nat.sInf_mem (show (phiClass n).Nonempty from ⟨m, hm⟩)
    have lower := even_class_lower n _ he hit
    omega
  · exact ho

end OMA.R_oeis_a092878_R1
