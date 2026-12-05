import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1

/-! A divisor criterion for the two adjacent nine-term windows.
On the scale from Y^3 to 2Y^3, stripping a divisor abc of size at least
2Y^2, with a,b,c at most Y, leaves a fourth factor at most Y.
Thus all primes in the certified row are at most Y. The hypotheses concern
only divisors in boxes, allowing repeated factors. They ask for a density
of certified first windows and a lower bound on their overlap with the
translate by nine. Both density estimates remain hypotheses. -/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2

open Finset

/-- Certified first windows occupy a positive fraction at arbitrarily large scales. -/
def H1 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ J : ℕ, ∃ Y ≥ J, 2 ≤ Y ∧
    Y^3 < C * ((Icc (Y^3 + 9) (2*Y^3 - 9)).filter (fun m =>
      ∀ i < 9, ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
        2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m-i)).card

/-- A positive fraction of the first windows extend nine positions to the right. -/
def H2 : Prop := by
  classical
  exact ∃ D J : ℕ, ∀ Y ≥ J,
    let A := ((Icc (Y^3 + 9) (2*Y^3 - 9)).filter (fun m =>
      ∀ i < 9, ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
        2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m-i))
    A.card ≤ D * (A.filter (fun m : ℕ => ∀ i < 9, ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
        2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m+9-i)).card

theorem certified_prime {Y x p a b c : ℕ} (hY : 2 ≤ Y) (hx : 0 < x)
    (hsize : x ≤ 2*Y^3) (hp : p.Prime) (hit : p ∣ x)
    (ha : a ≤ Y) (hb : b ≤ Y) (hc : c ≤ Y)
    (hl : 2*Y^2 ≤ a*b*c) (hd : a*b*c ∣ x) : p ≤ Y := by
  obtain ⟨d, rfl⟩ := hd
  have hdY : d ≤ Y := by
    have t := Nat.mul_le_mul_right d hl
    have y : 0 < 2*Y^2 := by positivity
    have hh : (2*Y^2)*d ≤ (2*Y^2)*Y := by
      calc
        _ ≤ (a*b*c)*d := t
        _ ≤ 2*Y^3 := hsize
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hh y
  rcases hp.dvd_mul.mp hit with habc | hpd
  · rcases hp.dvd_mul.mp habc with hab | hpc
    · rcases hp.dvd_mul.mp hab with hpa | hpb
      · exact (Nat.le_of_dvd (by by_contra! h; simp_all : 0<a) hpa).trans ha
      · exact (Nat.le_of_dvd (by by_contra! h; simp_all : 0<b) hpb).trans hb
    · exact (Nat.le_of_dvd (by by_contra! h; simp_all : 0<c) hpc).trans hc
  · exact (Nat.le_of_dvd (by by_contra! h; simp_all : 0<d) hpd).trans hdY

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  rintro ⟨C, count⟩ ⟨D, J, overlap⟩
  refine ⟨2 * (C * D), ?_⟩
  intro L
  obtain ⟨Y, hlarge, hY, hcount⟩ := count (max J L)
  let A := ((Icc (Y^3 + 9) (2*Y^3 - 9)).filter (fun m =>
      ∀ i < 9, ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
        2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m-i))
  let S := A.filter (fun m : ℕ => ∀ i < 9, ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
        2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m+9-i)
  change Y^3 < C * A.card at hcount
  have hfrac := overlap Y (by omega)
  change A.card ≤ D * S.card at hfrac
  have hmcount : Y^3 < (C*D)*S.card := by
    rw [Nat.mul_assoc]
    exact hcount.trans_le (Nat.mul_le_mul_left C hfrac)
  have hpow : Y ≤ Y^3 := by
    have h := Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 1 ≤ 3)
    simpa using h
  refine ⟨2*Y^3, by omega, ?_⟩
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hmcount (by decide : 0 < 2))
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro m hmem
  obtain ⟨hmA,hsecond⟩ := mem_filter.mp hmem
  obtain ⟨hint,hfirst⟩ := mem_filter.mp hmA
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hint
  change Y^3 + 9 ≤ m at hlo
  change m ≤ 2*Y^3-9 at hhi
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ?_⟩
  intro n hn p hp _h17 hcube hdiv
  obtain ⟨i,hi,hpi⟩ :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.prime_has_offset hp hdiv
  have hend : n = m ∨ n = m+9 := by simpa only [mem_insert,mem_singleton] using hn
  have hw : ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
      2*Y^2 ≤ a*b*c ∧ a*b*c ∣ n-i := by
    rcases hend with rfl | rfl
    · exact hfirst i hi
    · exact hsecond i hi
  obtain ⟨a,b,c,ha,hb,hc,hl,hd⟩ := hw
  have hpY := certified_prime hY (by omega) (by omega) hp hpi ha hb hc hl hd
  have hp3 := Nat.pow_le_pow_left hpY 3
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2
