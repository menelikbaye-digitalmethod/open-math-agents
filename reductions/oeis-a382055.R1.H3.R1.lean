import OMAReductions.R_oeis_a382055_R1

-- Reduction oeis-a382055.R1.H3.R1 of step oeis-a382055.R1.H3
-- Credit: @Alewawa

namespace OMA.R_oeis_a382055_R1_H3_R1

open OMA.S_oeis_a382055 (Good)

/-- The explicit witness in bases congruent to 6 modulo 8. -/
def H1 : Prop :=
  ∀ r : ℕ,
    let b := 8 * r + 6
    let q := b ^ (2 * r + 1)
    Good b ((b - 1) * (q ^ 2 - 1) / (b + 1) - q)

/-- A digit permutation with square discriminant in bases congruent to 2 modulo 8. -/
def H2 : Prop :=
  ∀ r : ℕ,
    let b := 8 * r + 10
    ∃ digits : List ℕ,
      digits.Perm (List.range' 1 (b - 2)) ∧
        IsSquare (4 * Nat.ofDigits b digits + 1)

private theorem witness_positive {b m : ℕ} (hb : 3 ≤ b) (hg : Good b m) :
    1 ≤ m := by
  by_contra! hm
  have hm0 : m = 0 := by omega
  have hmem : 1 ∈ List.range' 1 (b - 2) := by
    rw [List.mem_range'_1]
    omega
  have h := hg.mem_iff.mpr hmem
  simp [hm0, Nat.digits_zero] at h

private theorem witness_of_square {b : ℕ} (hb : 3 ≤ b) {digits : List ℕ}
    (hp : digits.Perm (List.range' 1 (b - 2)))
    (hs : IsSquare (4 * Nat.ofDigits b digits + 1)) :
    ∃ m : ℕ, 1 ≤ m ∧ Good b m := by
  obtain ⟨s, hs⟩ := hs
  have hmod := congrArg (fun x : ℕ => x % 2) hs
  change (4 * Nat.ofDigits b digits + 1) % 2 = (s * s) % 2 at hmod
  rw [Nat.mul_mod s s 2] at hmod
  have hodd : s % 2 = 1 := by
    by_contra h
    have hz : s % 2 = 0 := by omega
    rw [hz] at hmod
    omega
  let m := s / 2
  have hs' : s = 2 * m + 1 := by
    dsimp [m]
    omega
  rw [hs'] at hs
  have hvalue : Nat.ofDigits b digits = m * (m + 1) := by
    nlinarith only [hs]
  have hbounds {d : ℕ} (hd : d ∈ digits) : 1 ≤ d ∧ d < b := by
    have h := List.mem_range'_1.mp (hp.mem_iff.mp hd)
    omega
  have hdigits : Nat.digits b (Nat.ofDigits b digits) = digits :=
    Nat.digits_ofDigits b (by omega) digits
      (fun _ hd => (hbounds hd).2)
      (fun h => Nat.ne_of_gt (hbounds (List.getLast_mem h)).1)
  have hg : Good b m := by
    unfold Good
    rw [← hvalue, hdigits]
    exact hp
  exact ⟨m, witness_positive hb hg, hg⟩

theorem main : H1 → H2 → OMA.R_oeis_a382055_R1.H3 := by
  intro h1 h2 n hn hmod
  have hcases : ∃ r : ℕ, n = 8 * r + 6 ∨ n = 8 * r + 10 := by
    by_cases h : n % 8 = 6
    · exact ⟨n / 8, Or.inl (by omega)⟩
    · exact ⟨n / 8 - 1, Or.inr (by omega)⟩
  obtain ⟨r, he | he⟩ := hcases
  · subst n
    have hg := h1 r
    exact ⟨_, witness_positive (by omega) hg, hg⟩
  · subst n
    obtain ⟨digits, hp, hs⟩ := h2 r
    exact witness_of_square (by omega) hp hs

end OMA.R_oeis_a382055_R1_H3_R1
