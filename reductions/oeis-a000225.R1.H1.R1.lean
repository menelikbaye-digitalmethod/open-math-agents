import OMAReductions.R_oeis_a000225_R1
import Mathlib

/-!
# Prime witnesses for the converse in A000225

For L = m+1, the power of two dividing L also divides the difference
between the indices of any prime witness, once L is at least eight.
This gives an exact smaller search space for the open converse.
Credit: @William7743.
-/

namespace MersenneStride

private lemma double_pow_le {a b : ℕ} (h : a < b) : 2 * 2^a ≤ 2^b := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

/-- For a prime obtained by deleting two bits from a Mersenne number, the
least significant bit survives and the gap is divisible by the 2-part of the length. -/
theorem prime_stride {L s u j k : ℕ} (hL : 8 ≤ L) (hu : Odd u)
    (hLu : L = 2 ^ s * u) (hjk : j < k) (hk : k < L)
    (hp : (2 ^ L - 2 ^ j - 2 ^ k - 1).Prime) : 0 < j ∧ 2 ^ s ∣ (k - j) := by
  have below := double_pow_le hjk
  have above := double_pow_le hk
  constructor
  · by_contra h
    have hj : j = 0 := by omega
    subst j
    have hL₂ : 2 ∣ (2 : ℕ)^L := by
      simpa using pow_dvd_pow (2 : ℕ) (show 1 ≤ L by omega)
    have hk₂ : 2 ∣ (2 : ℕ)^k := by
      simpa using pow_dvd_pow (2 : ℕ) (show 1 ≤ k by omega)
    have hd : 2 ∣ 2 ^ L - 2 ^ 0 - 2 ^ k - 1 := by
      convert Nat.dvd_sub (Nat.dvd_sub hL₂ hk₂) (dvd_refl 2) using 1
      simp only [pow_zero]
      omega
    have hbound : (16 : ℕ) ≤ 2^L := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ L by omega)
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h
    · omega
    · simp only [pow_zero] at h
      omega
  · obtain ⟨t, v, hv, hd⟩ := Nat.exists_eq_two_pow_mul_odd (n := k - j) (by omega)
    by_cases hst : s ≤ t
    · rw [hd]
      exact (pow_dvd_pow 2 hst).trans (dvd_mul_right (2^t) v)
    · have hts : t < s := by omega
      have hsL : 2^s ∣ L := ⟨u, hLu⟩
      have hF := Finset.dvd_prod_of_mem Nat.fermatNumber (Finset.mem_range.mpr hts)
      rw [Nat.prod_fermatNumber] at hF
      simp only [Nat.fermatNumber] at hF
      have hM := hF.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hsL)
      have hsum := (hv.nat_add_dvd_pow_add_pow (2^(2^t)) 1).mul_left (2^j)
      rw [one_pow, ← pow_mul, ← hd, Nat.mul_add, mul_one, ← pow_add,
        Nat.add_sub_of_le hjk.le] at hsum
      have divisor : 2^(2^t)+1 ∣ 2 ^ L - 2 ^ j - 2 ^ k - 1 := by
        convert Nat.dvd_sub hM hsum using 1
        omega
      have gap : 2^t+4 ≤ L := by
        have half := double_pow_le hts
        have length : 2 ^ s ≤ L := by
          rw [hLu]
          exact Nat.le_mul_of_pos_right _ hu.pos
        omega
      have room : 16 * 2^(2^t) ≤ 2^L := by
        simpa [pow_add, Nat.mul_comm, Nat.reducePow] using
          Nat.pow_le_pow_right (by decide : 0 < 2) gap
      have positive := Nat.one_le_two_pow (n := 2^t)
      rcases hp.eq_one_or_self_of_dvd _ divisor with h | h <;> omega

end MersenneStride

namespace OMA.R_oeis_a000225_R1_H1_R1

open OMA.S_oeis_a000225

/-- The finite initial segment of the converse. -/
def H1 : Prop := ∀ m : ℕ, m ≤ 128 → AllComposite m → ∃ n : ℕ, m = 2^n - 1

/-- Write the exponent as a power of two times an odd number. Prime witnesses
above the cutoff can only occur at positive indices separated by a positive
multiple of that power of two. -/
def H2 : Prop := ∀ s u : ℕ, Odd u → 1 < u → 129 < 2^s*u →
  ∃ j d : ℕ, 0 < j ∧ 0 < d ∧ j + 2^s*d < 2^s*u ∧
    (2^(2^s*u) - 2^j - 2^(j+2^s*d) - 1).Prime

/-- The restricted search is equivalent to the original converse on the tail. -/
theorem tail_iff :
    (∀ m : ℕ, 128 < m → AllComposite m → ∃ n : ℕ, m = 2^n-1) ↔ H2 := by
  classical
  constructor
  · intro tail s u hu hlarge hL
    let L := 2^s*u
    have hl : 129 < L := hL
    have bad : ¬ AllComposite (L-1) := by
      intro hall
      obtain ⟨n, hn⟩ := tail (L-1) (by omega) hall
      have pos := Nat.one_le_two_pow (n := n)
      have heq : 2^n = L := by omega
      have divides : u ∣ 2^n := heq ▸ dvd_mul_left u (2^s)
      exact (by omega : u ≠ 1)
        (Nat.eq_one_of_dvd_coprimes (hu.coprime_two_right.pow_right n) dvd_rfl divides)
    obtain ⟨j,k,hjk,hk,hp⟩ : ∃ j k : ℕ, j < k ∧ k < L ∧
        (2^L-2^j-2^k-1).Prime := by
      by_contra! h
      apply bad
      intro j k hjk hk
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L)]
      exact h j k hjk (by omega)
    obtain ⟨hj, d, hd⟩ := MersenneStride.prime_stride (s := s) (u := u)
      (by omega : 8 ≤ L) hu rfl hjk hk hp
    have heq : k = j + 2^s*d := by omega
    refine ⟨j,d,hj, ?_, heq ▸ hk, heq ▸ hp⟩
    by_contra! h
    have hz : d = 0 := by omega
    simp [hz] at heq
    omega
  · intro h m hlarge hall
    obtain ⟨s,u,hu,heq⟩ := Nat.exists_eq_two_pow_mul_odd (n := m+1) (by omega)
    by_cases hu1 : u = 1
    · simp [hu1] at heq
      exact ⟨s, by omega⟩
    · have hpos := hu.pos
      obtain ⟨j,d,_,hd,hk,hp⟩ := h s u hu (by omega) (by omega)
      have hstep := Nat.mul_pos (by positivity : 0 < 2^s) hd
      have hn := hall j (j+2^s*d) (by omega) (by omega)
      rw [heq] at hn
      exact (hn hp).elim

theorem main : H1 → H2 → OMA.R_oeis_a000225_R1.H1 := by
  intro initial tail m hm
  by_cases h : m ≤ 128
  · exact initial m h hm
  · exact tail_iff.mpr tail m (by omega) hm

end OMA.R_oeis_a000225_R1_H1_R1