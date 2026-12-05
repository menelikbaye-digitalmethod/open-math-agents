import OMAReductions.R_oeis_a224363_R1

/-!
For each `n` from `1` to `500` a prime strictly between `n ^ 2` and `(n + 1) ^ 2` is found by
trial division, evaluated in the kernel (`decide +kernel`); no table of witnesses is needed.
-/

namespace OMA.P_step


/-- Trial division: no divisor `m` of `p` with `d ≤ m` and `m * m ≤ p` (given enough fuel). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, d => Nat.blt p (d * d)
  | f + 1, d => Nat.blt p (d * d) || (!(p % d == 0) && noDiv p f (d + 1))

lemma noDiv_sound (p : ℕ) : ∀ (f d : ℕ), noDiv p f d = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero =>
    intro d h m hdm hmp _
    simp only [noDiv, Nat.blt_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ f ih =>
    intro d h m hdm hmp hdvd
    simp only [noDiv, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h2 m hlt hmp hdvd

def isP (p : ℕ) : Bool := Nat.ble 2 p && noDiv p p 2

lemma isP_sound {p : ℕ} (h : isP p = true) : p.Prime := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms => ?_⟩
  exact noDiv_sound p p 2 h.2 m hm (Nat.le_sqrt.mp hms)

/-- Is one of `lo, …, lo + k - 1` prime? -/
def scan (lo : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => isP (lo + k) || scan lo k

lemma scan_sound (lo : ℕ) : ∀ k, scan lo k = true → ∃ p, p.Prime ∧ lo ≤ p ∧ p < lo + k := by
  intro k
  induction k with
  | zero => intro h; simp [scan] at h
  | succ k ih =>
    intro h
    simp only [scan, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨lo + k, isP_sound h, by omega, by omega⟩
    · obtain ⟨p, hp, h1, h2⟩ := ih h
      exact ⟨p, hp, h1, by omega⟩

/-- Every `n` with `1 ≤ n ≤ N` has a prime strictly between `n ^ 2` and `(n + 1) ^ 2`. -/
def allOK : ℕ → Bool
  | 0 => true
  | n + 1 => scan ((n + 1) * (n + 1) + 1) (2 * (n + 1)) && allOK n

lemma allOK_sound : ∀ N, allOK N = true → ∀ n, 0 < n → n ≤ N →
    ∃ p, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  intro N
  induction N with
  | zero => intro _ n h1 h2; omega
  | succ N ih =>
    intro h n h1 h2
    simp only [allOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · obtain ⟨p, hp, ha, hb⟩ := scan_sound _ _ h.1
      refine ⟨p, hp, ?_, ?_⟩
      · rw [pow_two]; omega
      · rw [pow_two]
        have : (N + 1 + 1) * (N + 1 + 1) = (N + 1) * (N + 1) + 1 + 2 * (N + 1) := by ring
        omega
    · exact ih h.2 n h1 (by omega)

set_option maxRecDepth 100000 in
lemma allOK_500 : allOK 500 = true := by decide +kernel

end OMA.P_step

theorem OMA.solution : OMA.R_oeis_a224363_R1.H1 := by
  intro n h1 h2
  exact OMA.P_step.allOK_sound 500 OMA.P_step.allOK_500 n h1 h2
