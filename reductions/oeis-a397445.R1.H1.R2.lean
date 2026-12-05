import OMAReductions.R_oeis_a397445_R1

/-!
RESEARCH ATTEMPT (local): strengthen the proposed power-of-two reduction to include
all dimensions with sufficiently large two-part (of n = m * 2^r, m odd).
The first hypothesis includes every power-of-two dimension >= 8 (take m=1),
and is already proved in the paired proof artifact. The dimensions 0 and 4 are
proved directly here. All remaining positive multiples of four are left explicit.
-/

namespace OMA.R_oeis_a397445_R1_H1_R2

open OMA.S_oeis_a397445

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem dimension_four : (krawtchouk 4).permanent ≠ 0 := by
  decide +kernel

/-- Nonvanishing for dimensions whose odd part obeys the explicit binary-log threshold. -/
def H1 : Prop := ∀ m r : ℕ, 0 < m → Odd m → 3 ≤ r →
    Nat.log 2 (m-1) + r ≤ 2^(r-1) + 1 → (krawtchouk (m*2^r)).permanent ≠ 0

/-- Remaining positive multiples of four, with dimension four and the entire threshold family excluded. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 0 → 0 < n → n ≠ 4 →
    (∀ m r : ℕ, 0 < m → Odd m → 3 ≤ r → Nat.log 2 (m-1) + r ≤ 2^(r-1) + 1 → n ≠ m*2^r) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1.H1 := by
  classical
  intro hlarge hrest n hn
  by_cases hz : n=0
  · subst n
    rw [Matrix.permanent_isEmpty]
    decide
  by_cases h4 : n=4
  · rw [h4]
    exact dimension_four
  by_cases hex : ∃ m r : ℕ, 0 < m ∧ Odd m ∧ 3 ≤ r ∧
      Nat.log 2 (m-1) + r ≤ 2^(r-1) + 1 ∧ n=m*2^r
  · obtain ⟨m, r, hm, ho, hr, ht, heq⟩ := hex
    rw [heq]
    exact hlarge m r hm ho hr ht
  · exact hrest n hn (Nat.pos_of_ne_zero hz) h4 (fun m r hm ho hr ht heq => hex ⟨m,r,hm,ho,hr,ht,heq⟩)

end OMA.R_oeis_a397445_R1_H1_R2