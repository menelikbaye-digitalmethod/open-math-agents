import OMAStatements.S_oeis_a253261

/-!
# Reduction R1 for oeis-a253261

Proved here:
* `1` is not Brazilian, and `121 = 11111` in base `3` is.
* If `m` is odd and composite, write `m = r s` with `r` the least prime factor and `s ≥ 2`.
  Then `m ^ 2 = r (B + 1)` with `B = r s ^ 2 - 1`, which is the two-digit repdigit `rr` in
  base `B`, and `1 < B < m ^ 2 - 1`.
What remains is that the square of an odd prime `p ≠ 11` is not a repdigit in any base
`1 < b < p ^ 2 - 1`. It is split by the digit: `H1` is the repunit case (an equation of
Nagell–Ljunggren type, `p ^ 2 = (b ^ k - 1) / (b - 1)`), `H2` the case of a digit `d ≠ 1`.
-/

namespace OMA.R_oeis_a253261_R1

open OMA.S_oeis_a253261

/-- Repunit case. -/
def H1 : Prop :=
  ∀ p b : ℕ, p.Prime → Odd p → 1 < b → b < p ^ 2 - 1 →
    (∀ x ∈ Nat.digits b (p ^ 2), x = 1) → p = 11

/-- Repdigits with a digit other than `1`. -/
def H2 : Prop :=
  ∀ p b d : ℕ, p.Prime → Odd p → 1 < b → b < p ^ 2 - 1 → d ≠ 1 →
    ¬ ∀ x ∈ Nat.digits b (p ^ 2), x = d

theorem not_one : ¬ IsBrazilian (1 ^ 2) := by
  rintro ⟨b, hb1, hb2, -⟩
  norm_num at hb2

theorem eleven : IsBrazilian (11 ^ 2) := by
  refine ⟨3, by norm_num, by norm_num, 1, ?_⟩
  norm_num

theorem composite (m : ℕ) (hodd : Odd m) (h1 : m ≠ 1) (hnp : ¬ m.Prime) :
    IsBrazilian (m ^ 2) := by
  have hm0 : m ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  have hr : m.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨s, hs⟩ := Nat.minFac_dvd m
  set r := m.minFac with hrdef
  have hr2 : 2 ≤ r := hr.two_le
  have hs2 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with h | h
    · interval_cases s
      · omega
      · rw [mul_one] at hs
        exact absurd (hs ▸ hr) hnp
    · exact h
  have ht : 4 ≤ s ^ 2 := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B, B + 1 = r * s ^ 2 := ⟨r * s ^ 2 - 1, by
    have : 1 ≤ r * s ^ 2 := by nlinarith
    omega⟩
  have hrB : r < B := by nlinarith
  have hsq : m ^ 2 = r * B + r := by
    rw [hs]
    have : (r * s) ^ 2 = r * (r * s ^ 2) := by ring
    rw [this, ← hB]
    ring
  have hB2 : B < m ^ 2 - 1 := by
    have : r * s ^ 2 < r * (r * s ^ 2) := by nlinarith
    have h2 : m ^ 2 = r * (r * s ^ 2) := by rw [hs]; ring
    omega
  refine ⟨B, by omega, hB2, r, ?_⟩
  have hdig : Nat.digits B (m ^ 2) = [r, r] := by
    rw [hsq, Nat.digits_def' (by omega) (by positivity)]
    have hmod : (r * B + r) % B = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hrB
    have hdiv : (r * B + r) / B = r := by
      rw [show r * B + r = r + B * r by ring, Nat.add_mul_div_left r r (by omega : 0 < B),
        Nat.div_eq_of_lt hrB, zero_add]
    rw [hmod, hdiv, Nat.digits_of_lt B r (by omega) hrB]
  rw [hdig]
  simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253261.main := by
  intro h1 h2 m hodd
  constructor
  · intro hbr
    by_cases hm1 : m = 1
    · subst hm1; exact absurd hbr not_one
    · by_cases hp : m.Prime
      · right
        obtain ⟨b, hb1, hb2, d, hd⟩ := hbr
        by_cases hd1 : d = 1
        · subst hd1; exact h1 m b hp hodd hb1 hb2 hd
        · exact absurd hd (h2 m b d hp hodd hb1 hb2 hd1)
      · exact Or.inl ⟨hm1, hp⟩
  · rintro (⟨h1', hnp⟩ | rfl)
    · exact composite m hodd h1' hnp
    · exact eleven

end OMA.R_oeis_a253261_R1
