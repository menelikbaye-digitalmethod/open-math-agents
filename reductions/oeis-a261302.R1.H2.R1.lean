import OMAReductions.R_oeis_a261302_R1

namespace OMA.R_oeis_a261302_R1_H2_R1

open OMA.S_oeis_a261302 (a)
open OMA.R_oeis_a261302_R1 (step restart candidate_step gcd_candidate)

/-- For an updated composite candidate divisible by five, the remainder
exceeds every possible full-jump remainder in the first minFac positions. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < a n → 1 < Nat.gcd (a n) (2 * n + 1) →
    0 < a (n + 1) →
    let D := 2 * a (n + 1) + (2 * (n + 1) + 1)
    ¬ D.Prime → 5 ∣ D → D < 5 * (a (n + 1) + 1 - D.minFac)

/-- If five does not divide the updated candidate, the corresponding
bound can use seven in place of five. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < a n → 1 < Nat.gcd (a n) (2 * n + 1) →
    0 < a (n + 1) →
    let D := 2 * a (n + 1) + (2 * (n + 1) + 1)
    ¬ D.Prime → ¬ 5 ∣ D → D < 7 * (a (n + 1) + 1 - D.minFac)

theorem remainder_lt (n : ℕ) (hn : 1 ≤ n) : a n < 2 * n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 1 ≤ n
    · by_cases hz : a n = 0
      · rw [restart n hn' hz]
        omega
      · have hs := step n hn' (Nat.pos_of_ne_zero hz)
        have hp := ih hn'
        omega
    · have he : n = 0 := by omega
      subst n
      decide

theorem unit_stretch (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    (∃ k, 1 ≤ k ∧ k < n ∧
      (a k = 0 ∨ (0 < a k ∧ 1 < Nat.gcd (a k) (2 * k + 1))) ∧
      a (k + 1) = a n + (n - (k + 1)) ∧
      2 * a (k + 1) + (2 * (k + 1) + 1) = 2 * a n + (2 * n + 1) ∧
      (∀ m, k < m → m < n →
        a m = a n + (n - m) ∧
        Nat.gcd (a m) (2 * m + 1) = 1)) ∨ n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 1 ≤ n
    · by_cases hz : a n = 0
      · exact Or.inl ⟨n, hn', by omega, Or.inl hz, by simp, rfl, by omega⟩
      · have hp : 0 < a n := Nat.pos_of_ne_zero hz
        have hgpos := Nat.gcd_pos_of_pos_left (2 * n + 1) hp
        by_cases hj : 1 < Nat.gcd (a n) (2 * n + 1)
        · exact Or.inl ⟨n, hn', by omega, Or.inr ⟨hp, hj⟩, by simp, rfl, by omega⟩
        · have hg : Nat.gcd (a n) (2 * n + 1) = 1 := by omega
          have hx := step n hn' hp
          have hd := candidate_step n hn' hp
          rw [hg] at hx hd
          rcases ih hn' hp with ⟨k, hk, hkn, hkind, hstart, hD, hunit⟩ | he
          · refine Or.inl ⟨k, hk, by omega, hkind, by omega, by omega, ?_⟩
            intro m hkm hmn
            by_cases hem : m = n
            · subst m
              exact ⟨by omega, hg⟩
            · obtain ⟨hm, hmg⟩ := hunit m hkm (by omega)
              exact ⟨by omega, hmg⟩
          · subst n
            exact False.elim ((by decide : ¬ 0 < a 2) ha)
    · exact Or.inr (by omega)

theorem small_restart_prime (k : ℕ) (hk : 1 ≤ k) (hlt : k < 12) :
    a k = 0 → (3 * (2 * k + 1) + 2).Prime := by
  interval_cases k <;> decide

theorem full_quotient (n : ℕ) (hn : 1 ≤ n)
    (hf : a n ∣ 2 * n + 1) :
    5 * a n ≤ 2 * a n + (2 * n + 1) ∧
      (¬ 5 ∣ 2 * a n + (2 * n + 1) → 7 * a n ≤ 2 * a n + (2 * n + 1)) := by
  obtain ⟨c, hc⟩ := hf
  have hlt := remainder_lt n hn
  have h3 : 3 ≤ c := by
    by_contra hh
    have hh' : c ≤ 2 := by omega
    interval_cases c <;> omega
  have hbase := Nat.mul_le_mul_left (a n) h3
  refine ⟨by omega, ?_⟩
  intro hnd
  have hc5 : 5 ≤ c := by
    by_contra hh
    have hh' : c ≤ 4 := by omega
    interval_cases c
    · apply hnd
      exact ⟨a n, by omega⟩
    · omega
  have hlarge := Nat.mul_le_mul_left (a n) hc5
  omega

theorem gap_before_full (n k : ℕ) (hkn : k < n)
    (hstart : a (k + 1) = a n + (n - (k + 1)))
    (hunit : ∀ m, k < m → m < n →
      a m = a n + (n - m) ∧ Nat.gcd (a m) (2 * m + 1) = 1) :
    a (k + 1) < a n + (2 * a n + (2 * n + 1)).minFac := by
  let D := 2 * a n + (2 * n + 1)
  let q := D.minFac
  have hq : 2 ≤ q := (Nat.minFac_prime (n := D) (by dsimp [D]; omega)).two_le
  have hqd : q ∣ D := Nat.minFac_dvd D
  change a (k + 1) < a n + q
  by_contra hlt
  let j := q - a n % q
  have hj : 0 < j := by
    have hm := Nat.mod_lt (a n) (by omega : 0 < q)
    dsimp [j]
    omega
  have hle : j ≤ q := Nat.sub_le _ _
  let m := n - j
  have hkm : k < m := by dsimp [m]; omega
  have hmn : m < n := by dsimp [m]; omega
  obtain ⟨hm, hg⟩ := hunit m hkm hmn
  have hjn : j ≤ n := by
    have hh : k < n - j := hkm
    omega
  have hsub : n - m = j := by
    change n - (n - j) = j
    omega
  have hme : a m = a n + j := by rw [hm, hsub]
  have hdiv : q ∣ a m := by
    refine ⟨a n / q + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one, hme]
    have hdecomp := Nat.mod_add_div (a n) q
    have hmod := Nat.mod_lt (a n) (by omega : 0 < q)
    dsimp [j]
    omega
  have hmd : 2 * a m + (2 * m + 1) = D := by
    have hsum : m + j = n := Nat.sub_add_cancel hjn
    change 2 * a m + (2 * m + 1) = 2 * a n + (2 * n + 1)
    omega
  have hcontr := gcd_candidate (a m) m q hdiv (hmd.symm ▸ hqd)
  rw [hg] at hcontr
  have := Nat.dvd_one.mp hcontr
  omega

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1.H2 := by
  intro h1 h2 n hn hx hf
  rcases unit_stretch n hn (by omega) with ⟨k, hk, hkn, hkind, hstart, hD, hunit⟩ | he
  · let D := 2 * a n + (2 * n + 1)
    let q := D.minFac
    have hcomp : ¬ D.Prime := by
      have hd : a n ∣ D := Nat.dvd_add (dvd_mul_left _ _) hf
      intro hp
      rcases hp.eq_one_or_self_of_dvd _ hd with he | he
      · omega
      · change a n = 2 * a n + (2 * n + 1) at he
        omega
    have hgap : a (k + 1) < a n + q :=
      gap_before_full n k hkn hstart hunit
    have hA : a (k + 1) + 1 - q ≤ a n := by omega
    have ⟨h5, h7⟩ := full_quotient n hn hf
    change 5 * a n ≤ D at h5
    change (¬ 5 ∣ D) → 7 * a n ≤ D at h7
    rcases hkind with hz | ⟨hpos, hj⟩
    · have hr := restart k hk hz
      have hDs : D = 3 * (2 * k + 1) + 2 := by dsimp [D]; omega
      by_cases hsmall : k < 12
      · exact hcomp (hDs.symm ▸ small_restart_prime k hk hsmall hz)
      · have hsq := Nat.minFac_sq_le_self (n := D) (by dsimp [D]; omega) hcomp
        change q ^ 2 ≤ D at hsq
        have hq : 11 ≤ q := by omega
        have hmul := Nat.mul_le_mul_right q hq
        rw [pow_two] at hsq
        omega
    · have hnext : 0 < a (k + 1) := by omega
      by_cases hdiv : 5 ∣ D
      · have hb := h1 k hk hpos hj hnext
        dsimp only at hb
        rw [hD] at hb
        have he := hb hcomp hdiv
        change D < 5 * (a (k + 1) + 1 - q) at he
        omega
      · have hb := h2 k hk hpos hj hnext
        dsimp only at hb
        rw [hD] at hb
        have he := hb hcomp hdiv
        change D < 7 * (a (k + 1) + 1 - q) at he
        have := h7 hdiv
        omega
  · subst n
    exact (by decide : ¬ 1 < a 1) hx

end OMA.R_oeis_a261302_R1_H2_R1
