import OMAStatements.S_oeis_a196935

/-!
A196935 asks for a prime progression with gap divisible by six. A distinct
Goldbach partition of twice an odd prime has the required gap unless its
smaller summand is three. H1 asks for an ordinary distinct partition. H2
asks for multiplicity only when the exceptional partition actually exists.
Both requirements are necessary for centers above the checked base range.
-/

namespace OMA.R_oeis_a196935_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100 < p →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100 < p → (2 * p - 3).Prime →
    ∃ a b : ℕ, a < b ∧ b < p ∧ a.Prime ∧ (2 * p - a).Prime ∧
      b.Prime ∧ (2 * p - b).Prime

lemma progression_of_pair {p a b : ℕ} (hp : p.Prime) (hl : 11 ≤ p)
    (ha : a.Prime) (hb : b.Prime) (ha_gt_three : 3 < a) (hab : a < b)
    (hsum : a + b = 2 * p) :
    ∃ k : ℕ, 0 < k ∧ 6 * k < p ∧ (p - 6 * k).Prime ∧ (p + 6 * k).Prime := by
  have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hp3 : p % 3 ≠ 0 := by
    intro h
    exact (by omega : p ≠ 3) ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h))
  have ha2 : a % 2 = 1 := ha.eq_two_or_odd.resolve_left (by omega)
  have ha3 : a % 3 ≠ 0 := by
    intro h
    have hae : a = 3 := (ha.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hb3 : b % 3 ≠ 0 := by
    intro h
    have hbe : b = 3 := (hb.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmod3 : a ≡ p [MOD 3] := by
    have hsum3 := congrArg (fun n : ℕ => n % 3) hsum
    change (a + b) % 3 = (2 * p) % 3 at hsum3
    rw [Nat.add_mod a b 3, Nat.mul_mod 2 p 3] at hsum3
    have ha23 : a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb23 : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hp23 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    change a % 3 = p % 3
    rcases ha23 with ha1 | ha1 <;> rcases hb23 with hb1 | hb1 <;>
      rcases hp23 with hp1 | hp1 <;> norm_num [ha1, hb1, hp1] at hsum3 <;>
      simp [ha1, hp1]
  have h2 : 2 ∣ p - a := Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 3 ∣ p - a := hmod3.dvd'
  have h6 : 6 ∣ p - a := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3
  obtain ⟨k, hgap⟩ := h6
  have ha_pos := ha.pos
  have hlo : p - 6 * k = a := by omega
  have hhi : p + 6 * k = b := by omega
  exact ⟨k, by omega, by omega, hlo.symm ▸ ha, hhi.symm ▸ hb⟩

set_option maxHeartbeats 1000000 in
lemma small_centers {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (hu : p ≤ 100) :
    ∃ k : ℕ, 0 < k ∧ 6 * k < p ∧ (p - 6 * k).Prime ∧ (p + 6 * k).Prime := by
  interval_cases p <;> norm_num at hp
  all_goals first
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩
    | exact ⟨5, by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a196935.main := by
  intro h₁ h₂ n hn
  let p := Nat.nth Nat.Prime (n - 1)
  change ∃ k : ℕ, 0 < k ∧ 6 * k < p ∧ (p - 6 * k).Prime ∧ (p + 6 * k).Prime
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hl : 11 ≤ p := by
    simpa only [Nat.nth_prime_four_eq_eleven] using
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show 4 ≤ n - 1 by omega)
  by_cases hs : p ≤ 100
  · exact small_centers hp hl hs
  obtain ⟨a, b, ha, hb, hab, hsum⟩ := h₁ p hp (by omega)
  by_cases ha3 : 3 < a
  · exact progression_of_pair hp hl ha hb ha3 hab hsum
  have hbodd := hb.eq_two_or_odd
  have hamin := ha.two_le
  have hthree : 2 * p - 3 = b := by omega
  obtain ⟨c, d, hcd, hdp, hc, hc', hd, hd'⟩ := h₂ p hp (by omega) (hthree.symm ▸ hb)
  have hcmin := hc.two_le
  have hcodd := hc'.eq_two_or_odd
  have hd3 : 3 < d := by omega
  exact progression_of_pair hp hl hd hd' hd3 (by omega) (by omega)

end OMA.R_oeis_a196935_R1
