import OMAReductions.R_Erdos853_erdos_853_parts_i_R1_H2_R1
-- Step Erdos853.erdos_853.parts.i.R1.H2.R1.H1: hypothesis H1 of reduction Erdos853.erdos_853.parts.i.R1.H2.R1
-- Credit: @ehsanmok

namespace OMA.AErdos853Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with divisor budget 1210 (enough for every number below 1210 ^ 2). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 1210 2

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
  have hnd := noDiv_sound p 1210 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- `hasDiv x = true`: some `2 ≤ d < x` with `d * d ≤ x` divides `x`. -/
def hasDiv (x : ℕ) : Bool :=
  (List.range 1210).any fun d => Nat.ble 2 d && Nat.blt d x && Nat.beq (x % d) 0

theorem hasDiv_sound (x : ℕ) (h : hasDiv x = true) : ¬ x.Prime := by
  simp only [hasDiv, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    Nat.beq_eq] at h
  obtain ⟨d, -, ⟨h2, hdx⟩, hmod⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

/-- First prime `p` followed by a prime gap of exactly `2k`, for `k = 37, ..., 53`. -/
def wit : List ℕ := [404597, 212701, 188029, 542603, 265621, 461717, 155921, 544279, 404851,
  927869, 1100977, 360653, 604073, 396733, 1444309, 1388483, 1098847]

def good (k p : ℕ) : Bool :=
  isPrimeB p && isPrimeB (p + 2 * k) && (List.range (2 * k - 1)).all fun i => hasDiv (p + 1 + i)

theorem check : (List.range 17).all (fun i => good (i + 37) (wit.getD i 0)) = true := by
  decide +kernel

end OMA.AErdos853Tab

open OMA.AErdos853Tab

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1.H1 := by
  intro k h37 h53
  have hc := check
  simp only [List.all_eq_true, List.mem_range] at hc
  have h := hc (k - 37) (by omega)
  rw [show k - 37 + 37 = k by omega] at h
  simp only [good, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hq⟩, hall⟩ := h
  refine ⟨_, isPrimeB_sound _ hp, isPrimeB_sound _ hq, fun m hm1 hm2 => ?_⟩
  have := hall (m - (wit.getD (k - 37) 0) - 1) (by omega)
  rw [show wit.getD (k - 37) 0 + 1 + (m - wit.getD (k - 37) 0 - 1) = m by omega] at this
  exact hasDiv_sound m this
