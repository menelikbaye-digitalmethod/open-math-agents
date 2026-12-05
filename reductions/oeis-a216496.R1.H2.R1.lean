import OMAReductions.R_oeis_a216496_R1

-- Reduction oeis-a216496.R1.H2.R1 of step oeis-a216496.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a216496_R1_H2_R1

open OMA.S_oeis_a216496

private def sieveLevel (p : ℕ) : ℕ := 2 * Nat.sqrt p / 3

private def countTarget (p : ℕ) : ℕ := 1 + p / (Nat.log 2 p) ^ 3

private def roughGaps (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((p - 2) / 3)).filter fun d =>
    6 ∣ d ∧ (p - d).Prime ∧ (p - 2 * d).Prime ∧
      sieveLevel p < (p - 3 * d).minFac

private def semiprimeGaps (p : ℕ) : Finset ℕ :=
  (roughGaps p).filter fun d =>
    ((p - 3 * d) / (p - 3 * d).minFac).Prime

/-- The finite verification through 4096. -/
def H1 : Prop :=
  ∀ p ∈ Finset.Ioc 557 4096, p.Prime → InA094383 p

/-- A lower bound for gaps surviving the small-factor sieve. -/
def H2 : Prop :=
  ∀ p : ℕ, 4096 < p → p.Prime → countTarget p ≤ (roughGaps p).card

/-- An upper bound for gaps with a semiprime initial term. -/
def H3 : Prop :=
  ∀ p : ℕ, 4096 < p → p.Prime → (semiprimeGaps p).card < countTarget p

private theorem primeQuotientOfRoughComposite {p n : ℕ}
    (hp : 4096 < p) (hn : 2 ≤ n) (hnp : n ≤ p)
    (hr : sieveLevel p < n.minFac) (hc : ¬ n.Prime) :
    (n / n.minFac).Prime := by
  let a := n.minFac
  let b := n / a
  change b.Prime
  have hab : b * a = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have ha2 : 2 ≤ a := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hab_le : a ≤ b := Nat.minFac_le_div (by omega) hc
  by_contra hb
  have hdvd : b.minFac ∣ n := by
    rw [← hab]
    exact dvd_mul_of_dvd_left (Nat.minFac_dvd b) a
  have hbFac : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hfac : a ≤ b.minFac := Nat.minFac_le_of_dvd hbFac.two_le hdvd
  have hsquare : a ^ 2 ≤ b :=
    (Nat.pow_le_pow_left hfac 2).trans (Nat.minFac_sq_le_self (by omega) hb)
  have hcube : a ^ 3 ≤ n := calc
    a ^ 3 = a ^ 2 * a := by rw [pow_succ]
    _ ≤ b * a := Nat.mul_le_mul_right a hsquare
    _ = n := hab
  have hroot : 6 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
  change 2 * Nat.sqrt p / 3 < a at hr
  have ha4 : 4 ≤ a := by omega
  have hroot_le : Nat.sqrt p + 1 ≤ 2 * a := by omega
  have hbound : (Nat.sqrt p + 1) ^ 2 ≤ a ^ 3 := calc
    _ ≤ (2 * a) ^ 2 := Nat.pow_le_pow_left hroot_le 2
    _ = 4 * a ^ 2 := by ring
    _ ≤ a * a ^ 2 := Nat.mul_le_mul_right (a ^ 2) ha4
    _ = a ^ 3 := by ring
  have hp_lt : p < (Nat.sqrt p + 1) ^ 2 := Nat.lt_succ_sqrt' p
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a216496_R1.H2 := by
  intro hfinite hlower hupper p hp
  by_contra! hlarge
  obtain ⟨hp, hmissing⟩ := hp
  apply hmissing
  by_cases hsmall : p ≤ 4096
  · exact hfinite p (Finset.mem_Ioc.mpr ⟨hlarge, hsmall⟩) hp
  have htail : 4096 < p := by omega
  have hcards := lt_of_lt_of_le (hupper p htail hp) (hlower p htail hp)
  have hw : ∃ d ∈ roughGaps p, d ∉ semiprimeGaps p := by
    by_contra! hsubset
    exact (not_le_of_gt hcards) (Finset.card_le_card hsubset)
  obtain ⟨d, hd, hdnot⟩ := hw
  have ⟨hdRange, _, hfirst, hsecond, hrough⟩ := Finset.mem_filter.mp hd
  have ⟨hdPos, hdBound⟩ := Finset.mem_Icc.mp hdRange
  have hthird : (p - 3 * d).Prime := by
    by_contra hcomp
    apply hdnot
    exact Finset.mem_filter.mpr
      ⟨hd, primeQuotientOfRoughComposite htail (by omega) (by omega) hrough hcomp⟩
  exact ⟨hp, d, Finset.mem_Icc.mpr ⟨hdPos, by omega⟩, by omega, hfirst, hsecond, hthird⟩

end OMA.R_oeis_a216496_R1_H2_R1
