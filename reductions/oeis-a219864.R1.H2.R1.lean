import OMAReductions.R_oeis_a219864_R1

-- Reduction oeis-a219864.R1.H2.R1 of step oeis-a219864.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a219864_R1_H2_R1

/-- A prime index survives sieving the associated value up to the cube root of n². -/
def H1 : Prop :=
  ∀ n : ℕ, 1007 < n →
    ∃ p : ℕ, p < n ∧ p.Prime ∧ n ^ 2 < (2 * p * (n - p) + 1).minFac ^ 3

/-- A semiprime survivor can be replaced by a candidate with a larger least prime factor. -/
def H2 : Prop :=
  ∀ n p r s : ℕ, 1007 < n → p < n → p.Prime →
    r.Prime → s.Prime → r ≤ s → n ^ 2 < r ^ 3 →
    2 * p * (n - p) + 1 = r * s →
    ∃ p' : ℕ, p' < n ∧ p'.Prime ∧ r < (2 * p' * (n - p') + 1).minFac

private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

theorem main : H1 → H2 → OMA.R_oeis_a219864_R1.H2 := by
  intro hstart himprove n _ hn
  let f (p : ℕ) := 2 * p * (n - p) + 1
  let candidates := (Finset.range n).filter Nat.Prime
  obtain ⟨a, han, hap, harough⟩ := hstart n hn
  have ha : a ∈ candidates := by simp [candidates, han, hap]
  obtain ⟨p, hp, hmax⟩ :=
    Finset.exists_max_image candidates (fun x => (f x).minFac) ⟨a, ha⟩
  have ⟨hpn, hpp⟩ : p < n ∧ p.Prime := by simpa [candidates] using hp
  have hsum : p + (n - p) = n := by omega
  have hrough : n ^ 2 < (f p).minFac ^ 3 :=
    lt_of_lt_of_le harough (Nat.pow_le_pow_left (hmax a ha) 3)
  refine ⟨p, n - p, hsum, hpp, ?_⟩
  change (f p).Prime
  by_contra hc
  have hfpos : 1 < f p := by
    have hprod : 0 < 2 * p * (n - p) :=
      Nat.mul_pos (Nat.mul_pos (by decide) hpp.pos) (by omega)
    exact Nat.add_lt_add_right hprod 1
  have hfbound : f p ≤ n ^ 2 := by
    have hsq : 1 ≤ p * p := Nat.mul_le_mul hpp.pos hpp.pos
    calc
      f p ≤ (p + (n - p)) ^ 2 := by dsimp [f]; nlinarith only [hsq]
      _ = n ^ 2 := by rw [hsum]
  obtain ⟨s, hsp, hrs, hfac⟩ := semiprime_of_rough_composite hfpos hc (hfbound.trans_lt hrough)
  have hrp : (f p).minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨p', hp'n, hp'p, hbetter⟩ := himprove n p (f p).minFac s hn hpn hpp
    hrp hsp hrs hrough hfac
  have hp' : p' ∈ candidates := by simp [candidates, hp'n, hp'p]
  exact (not_le_of_gt hbetter) (hmax p' hp')

end OMA.R_oeis_a219864_R1_H2_R1
