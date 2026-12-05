import OMAReductions.R_oeis_a343973_R2

-- Reduction oeis-a343973.R2.H1.R1 of step oeis-a343973.R2.H1
-- Credit: @mwbimh

namespace OMA.R_oeis_a343973_R2_H1_R1

/-!
Write the surviving exponents as 12k+5 or 12k+8. The lists below exclude
residue classes of k by fixed proper divisors of one of the two candidates.
Over one full period of 720720 exponents, 42009 of the parent's 96096
residues remain. This reduction leaves both infinite survivor families open.
-/

def H1 : Prop := ∀ k : ℕ, 5 ≤ k → k % 5 ≠ 1 →
    (∀ u ∈ ([(4, 0), (7, 5), (13, 9), (13, 2), (11, 10), (65, 64), (33, 9), (78, 27), (77, 16), (91, 32), (91, 84), (715, 143)] : List (ℕ × ℕ)), k % u.1 ≠ u.2) →
    ¬ ((96 * 4096 ^ k + 1).Prime ∧ (192 * 4096 ^ k + 1).Prime)

def H2 : Prop := ∀ k : ℕ, 5 ≤ k → k % 5 ≠ 4 →
    (∀ u ∈ ([(3, 2), (7, 0), (13, 0), (13, 5), (65, 42), (35, 22), (33, 17), (105, 6), (77, 35), (154, 31), (715, 381)] : List (ℕ × ℕ)), k % u.1 ≠ u.2) →
    ¬ ((768 * 4096 ^ k + 1).Prime ∧ (1536 * 4096 ^ k + 1).Prime)

private lemma exclude {A k : ℕ} {u : ℕ × ℕ}
    (hp : (A * 4096 ^ k + 1).Prime) (hq : (2 * A * 4096 ^ k + 1).Prime)
    (largeP : 4000 < A * 4096 ^ k + 1) (largeQ : 4000 < 2 * A * 4096 ^ k + 1)
    (cert : ∃ p : ℕ, 1 < p ∧ p ≤ 4000 ∧ 4096 ^ u.1 ≡ 1 [MOD p] ∧
      ((A * 4096 ^ u.2 + 1) % p = 0 ∨ (2 * A * 4096 ^ u.2 + 1) % p = 0)) :
    k % u.1 ≠ u.2 := by
  intro hr
  obtain ⟨p, h₁, h₂, hper, factor⟩ := cert
  have he : 4096 ^ k ≡ 4096 ^ u.2 [MOD p] := by
    nth_rewrite 1 [← Nat.mod_add_div k u.1]
    rw [pow_add, pow_mul, hr]
    simpa using (hper.pow (k / u.1)).mul_left (4096 ^ u.2)
  have block {m : ℕ} (prime : m.Prime) (large : 4000 < m) (dz : m % p = 0) : False := by
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero dz) with h | h <;> omega
  cases factor with
  | inl h => exact block hp largeP (Eq.trans ((he.mul_left A).add_right 1) h)
  | inr h => exact block hq largeQ (Eq.trans ((he.mul_left (2 * A)).add_right 1) h)

theorem main : H1 → H2 → OMA.R_oeis_a343973_R2.H1 := by
  intro h1 h2 j hj classes hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at classes
  let k := j / 12
  have hk : 5 ≤ k := by dsimp [k]; omega
  have lower : 4096 ≤ 4096 ^ k := by
    calc 4096 = 4096 ^ 1 := (pow_one _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have quotient : k = j / 12 := rfl
  by_cases oddClass : j % 12 = 5
  · have jk : j = 12 * k + 5 := by omega
    have h5 : k % 5 ≠ 1 := by omega
    have aeq : 3 * 2 ^ j + 1 = 96 * 4096 ^ k + 1 := by rw [jk, pow_add, pow_mul]; ring
    have beq : 3 * 2 ^ (j + 1) + 1 = 192 * 4096 ^ k + 1 := by rw [pow_succ, jk, pow_add, pow_mul]; ring
    rw [aeq] at hp
    rw [beq] at hq
    apply h1 k hk h5 _ ⟨hp, hq⟩
    intro u hu
    apply exclude (A := 96) (k := k) (u := u) hp hq (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨97, by decide +kernel⟩
    · exact ⟨29, by decide +kernel⟩
    · exact ⟨53, by decide +kernel⟩
    · exact ⟨79, by decide +kernel⟩
    · exact ⟨67, by decide +kernel⟩
    · exact ⟨131, by decide +kernel⟩
    · exact ⟨199, by decide +kernel⟩
    · exact ⟨1873, by decide +kernel⟩
    · exact ⟨463, by decide +kernel⟩
    · exact ⟨547, by decide +kernel⟩
    · exact ⟨1093, by decide +kernel⟩
    · exact ⟨2861, by decide +kernel⟩
  · have jk : j = 12 * k + 8 := by omega
    have h5 : k % 5 ≠ 4 := by omega
    have aeq : 3 * 2 ^ j + 1 = 768 * 4096 ^ k + 1 := by rw [jk, pow_add, pow_mul]; ring
    have beq : 3 * 2 ^ (j + 1) + 1 = 1536 * 4096 ^ k + 1 := by rw [pow_succ, jk, pow_add, pow_mul]; ring
    rw [aeq] at hp
    rw [beq] at hq
    apply h2 k hk h5 _ ⟨hp, hq⟩
    intro u hu
    apply exclude (A := 768) (k := k) (u := u) hp hq (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨19, by decide +kernel⟩
    · exact ⟨29, by decide +kernel⟩
    · exact ⟨53, by decide +kernel⟩
    · exact ⟨79, by decide +kernel⟩
    · exact ⟨131, by decide +kernel⟩
    · exact ⟨211, by decide +kernel⟩
    · exact ⟨199, by decide +kernel⟩
    · exact ⟨2521, by decide +kernel⟩
    · exact ⟨463, by decide +kernel⟩
    · exact ⟨3697, by decide +kernel⟩
    · exact ⟨2861, by decide +kernel⟩

end OMA.R_oeis_a343973_R2_H1_R1
