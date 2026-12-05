import OMAReductions.R_oeis_a208242_R1

/-! Separate squares, fourfold lengths, and even lengths in the non-three-divisible repunit step. -/

namespace OMA.R_oeis_a208242_R1_H4_R1

open OMA.S_oeis_a208242

private lemma repunit_append (b m n : ℕ) :
    repunit b (m + n) = repunit b m + b ^ m * repunit b n := by
  simp [repunit, Finset.sum_range_add, pow_add, Finset.mul_sum]

private lemma repunit_two_mul (b k : ℕ) :
    repunit b (2 * k) = repunit b k * (b ^ k + 1) := by
  rw [two_mul, repunit_append]
  ring

private lemma repunit_mul_pred_add_one {b : ℕ} (hb : 1 < b) (k : ℕ) :
    repunit b k * (b - 1) + 1 = b ^ k := by
  simpa only [repunit, show b - 1 + 1 = b by omega] using geom_sum_mul_add (b - 1) k

private lemma repunit_odd_of_odd (b : ℕ) {k : ℕ} (hk : Odd k) : Odd (repunit b k) := by
  obtain ⟨t, rfl⟩ := hk
  induction t with
  | zero => simp [repunit]
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, repunit_append]
    have h2 : Even (b ^ (2 * t + 1) * repunit b 2) := by
      have hpair : repunit b 2 = 1 + b := by simp [repunit, Finset.sum_range_succ]
      rw [hpair, pow_succ]
      have hbb : Even (b * (1 + b)) := by
        rcases Nat.even_or_odd b with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨u * (1 + (u + u)), by ring⟩
        · exact ⟨(2 * u + 1) * (u + 1), by ring⟩
      obtain ⟨c, hc⟩ := hbb
      refine ⟨b ^ (2 * t) * c, ?_⟩
      calc
        b ^ (2 * t) * b * (1 + b) = b ^ (2 * t) * (b * (1 + b)) := by ring
        _ = b ^ (2 * t) * (c + c) := by rw [hc]
        _ = b ^ (2 * t) * c + b ^ (2 * t) * c := by ring
    exact ih.add_even h2

private lemma coprime_repunit_add_one {b k : ℕ} (hb : 1 < b) (hk : Odd k) :
    Nat.Coprime (repunit b k) (b ^ k + 1) := by
  by_contra h
  obtain ⟨p, hp, dp1, dp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hid : repunit b k * (b - 1) + 2 = b ^ k + 1 := by
    have := repunit_mul_pred_add_one hb k
    omega
  have dp_two : p ∣ 2 := by
    have h1 : p ∣ repunit b k * (b - 1) := dvd_mul_of_dvd_left dp1 _
    exact (Nat.dvd_add_right h1).mp (hid ▸ dp2)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dp_two
  subst hp2
  have hodd := repunit_odd_of_odd b hk
  obtain ⟨u, hu⟩ := dp1
  obtain ⟨v, hv⟩ := hodd
  omega

private lemma one_lt_repunit {b k : ℕ} (hb : 1 < b) (hk : 1 < k) : 1 < repunit b k := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range k := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun i => b ^ i) hsub
  rw [Finset.sum_pair (by decide)] at hsum
  simp only [pow_zero, pow_one] at hsum
  change 1 + b ≤ repunit b k at hsum
  omega

/-- Square repunits of length at least three and coprime to three. -/
def H1 : Prop :=
  ∀ b m y : ℕ, 1 < b → 2 < m → ¬ 3 ∣ m → 1 < y → repunit b m = y ^ 2 →
    y ^ 2 ∈ ({121, 343, 400} : Finset ℕ)

/-- Odd prime powers at repunit lengths divisible by four. -/
def H2 : Prop :=
  ∀ b r y e : ℕ, 1 < b → 0 < r → 1 < y → e.Prime → 3 ≤ e →
    repunit b (4 * r) ≠ y ^ e

/-- Remaining open core: odd prime powers at odd lengths above four coprime to three. -/
def H3 : Prop :=
  ∀ b m y e : ℕ, 1 < b → 4 < m → Odd m → ¬ 3 ∣ m → 1 < y → e.Prime → 3 ≤ e →
    repunit b m ≠ y ^ e

theorem main : H1 → H2 → H3 → OMA.R_oeis_a208242_R1.H4 := by
  intro squares fourdiv oddcore b m y q hb hm h3 hy hq heq
  obtain ⟨e, he, j, hj⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hjpos : 0 < j := by
    by_contra! h0
    have hj0 : j = 0 := by omega
    rw [hj0, mul_zero] at hj
    omega
  let z := y ^ j
  have hz : 1 < z := Nat.one_lt_pow hjpos.ne' hy
  have hpow : z ^ e = y ^ q := by
    dsimp only [z]
    rw [← pow_mul, mul_comm j e, ← hj]
  have hrow : repunit b m = z ^ e := heq.trans hpow.symm
  by_cases he2 : e = 2
  · subst he2
    rw [← hpow]
    exact squares b m z hb hm h3 hz hrow
  · have he3 : 3 ≤ e := by have := he.two_le; omega
    exfalso
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · have hm2 : m = 2 * k := by omega
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | hkodd
      · have hm4 : m = 4 * r := by omega
        have hrpos : 0 < r := by omega
        exact fourdiv b r z e hb hrpos hz he he3 (hm4 ▸ hrow)
      · have hk4 : 4 < k := by
          have h1 : k ≠ 0 := by omega
          have h2 : k ≠ 1 := by omega
          have h3' : k ≠ 3 := by intro h; apply h3; omega
          obtain ⟨t, ht⟩ := hkodd
          omega
        have hk3 : ¬ 3 ∣ k := fun h => h3 (hm2 ▸ dvd_mul_of_dvd_right h 2)
        have hfac : repunit b k * (b ^ k + 1) = z ^ e := by
          rw [← repunit_two_mul, ← hm2]
          exact hrow
        have hcop := coprime_repunit_add_one hb hkodd
        obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (by
          change IsUnit ((repunit b k).gcd (b ^ k + 1))
          rw [hcop.gcd_eq_one]
          exact isUnit_one) hfac
        have hv1 : 1 < v := by
          have hrep1 := one_lt_repunit hb (by omega : 1 < k)
          by_contra! hle
          have hvle : v ^ e ≤ 1 := by
            interval_cases v
            · simp [zero_pow (by omega : e ≠ 0)]
            · simp
          omega
        exact oddcore b k v e hb hk4 hkodd hk3 hv1 he he3 hv
    · have hm4 : 4 < m := by
        have h3' : m ≠ 3 := by intro h; apply h3; omega
        obtain ⟨t, ht⟩ := hodd
        omega
      exact oddcore b m z e hb hm4 hodd h3 hz he he3 hrow

end OMA.R_oeis_a208242_R1_H4_R1
