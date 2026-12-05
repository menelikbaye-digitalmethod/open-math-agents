import OMAReductions.R_oeis_a136863_R1_H1_R1

-- Reduction oeis-a136863.R1.H1.R1.H3.R1 of step oeis-a136863.R1.H1.R1.H3
-- Credit: @MehrzadGolabi

namespace OMA.R_oeis_a136863_R1_H1_R1_H3_R1

open OMA.S_oeis_a136863 OMA.R_oeis_a136863_R1

/-- Exclude the branch whose two leading digits are 10. -/
def H1 : Prop := ∀ v j : ℕ, v % 1000 = 1 → UsesDigits v → v / 10^j = 10 →
    ¬ UsesDigits (2*(7+100*v) + 10*(7+100*v)^2)

/-- Exclude the two remaining three-digit prefixes above 400. -/
def H2 : Prop := ∀ v j : ℕ, v % 1000 = 1 → UsesDigits v →
    (v / 10^j = 414 ∨ v / 10^j = 417) →
    ¬ UsesDigits (2*(7+100*v) + 10*(7+100*v)^2)

lemma three_digits (v : ℕ) (hv : 100 ≤ v) :
    ∃ j, 100 ≤ v / 10^j ∧ v / 10^j < 1000 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases h : v < 1000
    · exact ⟨0, by simpa, by simpa⟩
    · obtain ⟨j,h₁,h₂⟩ := ih (v/10) (by omega) (by omega)
      exact ⟨j+1, by simpa [pow_succ', ← Nat.div_div_eq_div_mul] using h₁,
        by simpa [pow_succ', ← Nat.div_div_eq_div_mul] using h₂⟩

lemma square_bounds {v p a : ℕ} (hp : 0 < p) (ha : v / p = a) :
    let z := (2*(7+100*v) + 10*(7+100*v)^2) / (100000*p^2)
    a^2 ≤ z ∧ z < (a+1)^2 := by
  have lo : a*p ≤ v := (Nat.le_div_iff_mul_le hp).mp ha.ge
  have hi : v < (a+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have xlo : 1000*(a*p) < 1000*v+71 := by omega
  have xhi : 1000*v+71 < 1000*((a+1)*p) := by omega
  have sqlo := Nat.pow_lt_pow_left xlo (by decide : 2 ≠ 0)
  have sqhi := Nat.pow_lt_pow_left xhi (by decide : 2 ≠ 0)
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    nlinarith only [Nat.succ_le_of_lt sqlo]
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    nlinarith only [sqhi]

lemma screen {a z : ℕ} (ha : UsesDigits a) (hz : UsesDigits z)
    (hlen : 100 ≤ a ∧ a < 1000) (hs : a^2 ≤ z ∧ z < (a+1)^2) :
    a/10 = 10 ∨ a = 414 ∨ a = 417 := by
  have units := last_ok ha
  have tens := last_ok (div_ok ha 1)
  have hundreds := last_ok (div_ok ha 2)
  have d3 := last_ok (div_ok hz 3)
  have d4 := last_ok (div_ok hz 4)
  have d5 := last_ok (div_ok hz 5)
  norm_num at tens hundreds d3 d4 d5
  have bounds (l u : ℕ) (hl : l ≤ a) (hu : a ≤ u) :
      l*l ≤ z ∧ z < (u+1)*(u+1) := by
    rw [← pow_two, ← pow_two]
    exact ⟨Nat.le_trans (Nat.pow_le_pow_left hl 2) hs.1,
      Nat.lt_of_lt_of_le hs.2 (Nat.pow_le_pow_left (by omega) 2)⟩
  by_cases h : a/10 = 10
  · exact Or.inl h
  right
  by_contra bad
  have cases : (110 ≤ a ∧ a ≤ 117) ∨ (140 ≤ a ∧ a ≤ 147) ∨
      (170 ≤ a ∧ a ≤ 177) ∨ (400 ≤ a ∧ a ≤ 411) ∨
      (440 ≤ a ∧ a ≤ 477) ∨ (700 ≤ a ∧ a ≤ 777) := by
    clear hz ha hs d3 d4 d5 bounds
    omega
  rcases cases with h | h | h | h | h | h <;>
    have hz' := bounds _ _ h.1 h.2 <;> norm_num at hz' <;>
    clear units tens hundreds bounds ha hz hs hlen h bad <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a136863_R1_H1_R1.H3 := by
  intro h₁ h₂ v hv hmod digits
  change ¬ UsesDigits (2*(7+100*v) + 10*(7+100*v)^2)
  intro good
  obtain ⟨j,hlen⟩ := three_digits v (by omega)
  have top := div_ok good (5+j+j)
  rw [pow_add, pow_add, show (10:ℕ)^5 = 100000 by decide] at top
  rw [mul_assoc, ← pow_two] at top
  obtain h | h := screen (div_ok digits j) top hlen (square_bounds (by positivity) rfl)
  · exact h₁ v (j+1) hmod digits (by simpa [pow_succ, ← Nat.div_div_eq_div_mul] using h) good
  · exact h₂ v j hmod digits h good

end OMA.R_oeis_a136863_R1_H1_R1_H3_R1
