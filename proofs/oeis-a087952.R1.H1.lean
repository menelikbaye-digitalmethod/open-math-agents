import OMAReductions.R_oeis_a087952_R1
-- Step oeis-a087952.R1.H1: hypothesis H1 of reduction oeis-a087952.R1
-- Credit: @ehsanmok

namespace OMA.Aoeis_a087952Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 360 (enough for every number below 360 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 360 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 360 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

def ok (n : ℕ) : Bool :=
  (List.range n).any fun i => Nat.blt (n * (n + i) + 1) (2 * n ^ 2) && isPrimeB (n * (n + i) + 1)

theorem check : (List.range 251).all (fun n => Nat.blt n 2 || ok n) = true := by decide +kernel

end OMA.Aoeis_a087952Tab

open OMA.Aoeis_a087952Tab

theorem OMA.solution : OMA.R_oeis_a087952_R1.H1 := by
  intro n hn h1
  have hc := check
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.blt_eq] at hc
  rcases hc n (by omega) with h | h
  · omega
  · simp only [ok, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨i, -, hlt, hp⟩ := h
    refine ⟨n * (n + i) + 1, isPrimeB_sound _ hp, ?_, ?_, hlt⟩
    · rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod_of_dvd _ (dvd_refl n),
        Nat.mod_eq_of_lt h1]
    · nlinarith
