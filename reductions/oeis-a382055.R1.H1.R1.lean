import OMAReductions.R_oeis_a382055_R1

-- Reduction oeis-a382055.R1.H1.R1 of step oeis-a382055.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a382055_R1_H1_R1

/-- For a prime-power modulus, all of its factors go into one of the two neighbors. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 4 = 0 → IsPrimePow (n - 1) →
    ∃ (digits : List ℕ) (k : ℕ),
      digits.Perm (List.range' 1 (n - 2)) ∧ 0 < k ∧
        (Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k + 1)) ∨
         Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k - 1)))

/-- For the remaining moduli, distribute the modulus over the two coprime neighbors. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 4 = 0 → ¬ IsPrimePow (n - 1) →
    ∃ (digits : List ℕ) (a b x y : ℕ),
      digits.Perm (List.range' 1 (n - 2)) ∧
        a * b = n - 1 ∧ Nat.Coprime a b ∧
        0 < a * x ∧ a * x + 1 = b * y ∧
        Nat.ofDigits n digits = (n - 1) * (x * y)

private theorem good_of_value {n m : ℕ} {digits : List ℕ}
    (hn : 4 ≤ n) (hperm : digits.Perm (List.range' 1 (n - 2)))
    (hvalue : Nat.ofDigits n digits = m * (m + 1)) :
    OMA.S_oeis_a382055.Good n m := by
  have bounds (d : ℕ) (hd : d ∈ digits) : 0 < d ∧ d < n := by
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp (hperm.mem_iff.mp hd)
    omega
  have hdigits := Nat.digits_ofDigits n (by omega) digits
    (fun d hd => (bounds d hd).2)
    (fun h => (bounds _ (List.getLast_mem h)).1.ne')
  unfold OMA.S_oeis_a382055.Good
  rw [← hvalue, hdigits]
  exact hperm

theorem main : H1 → H2 → OMA.R_oeis_a382055_R1.H1 := by
  intro h1 h2 n hn hmod
  have hn4 : 4 ≤ n := by omega
  by_cases hp : IsPrimePow (n - 1)
  · obtain ⟨digits, k, hperm, hk, hvalue⟩ := h1 n hn4 hmod hp
    have hmul : 3 ≤ (n - 1) * k :=
      (show 3 ≤ n - 1 by omega).trans (Nat.le_mul_of_pos_right _ hk)
    rcases hvalue with hvalue | hvalue
    · refine ⟨(n - 1) * k, by omega, good_of_value hn4 hperm ?_⟩
      simpa only [mul_assoc] using hvalue
    · have hsucc : (n - 1) * k - 1 + 1 = (n - 1) * k := by omega
      refine ⟨(n - 1) * k - 1, by omega, good_of_value hn4 hperm ?_⟩
      rw [hvalue, hsucc]
      ring
  · obtain ⟨digits, a, b, x, y, hperm, hab, _, hpos, hsucc, hvalue⟩ :=
      h2 n hn4 hmod hp
    refine ⟨a * x, hpos, good_of_value hn4 hperm ?_⟩
    rw [hvalue, ← hab, hsucc]
    ring

end OMA.R_oeis_a382055_R1_H1_R1
