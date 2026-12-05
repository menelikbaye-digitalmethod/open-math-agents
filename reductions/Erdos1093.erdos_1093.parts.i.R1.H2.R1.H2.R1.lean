import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R1_H2_R1
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction Erdos1093.erdos_1093.parts.i.R1.H2.R1.H2.R1 of step Erdos1093.erdos_1093.parts.i.R1.H2.R1.H2

/-!
# Conditional reduction of `Erdos1093.erdos_1093.parts.i.R1.H2.R1.H2` via smooth near-collisions and height forcing

Following Kevin Barreto's conditional argument for Erdős Problem 1093 (ii), we split the target
(`H2` of `Erdos1093.erdos_1093.parts.i.R1.H2.R1`, stating that for sufficiently large `k`, every
eligible `(k, i, d)` has no second `k`-smooth factor `d + i - j` with `j < k`, `j ≠ i`) into two
weaker hypotheses:

* `H1` (smooth near-collisions): there is an upper bound `M` on `b` for all pairs `0 < a < b`
  satisfying `(b - a) ^ 3 < (Nat.log 2 b) ^ 4` and `p ^ 3 < (Nat.log 2 b) ^ 4` for every prime
  `p ∣ a * b` (a consequence of the strong `xyz` conjecture of Lagarias and Soundararajan).
* `H2` (height forcing): there exists `c` such that whenever `0 < i`, `i + 1 < k`,
  `d ∣ k * (k - 1).choose i`, `2 * k ≤ d + i`, every prime dividing `(d + i).choose k` exceeds `k`,
  and some `j < k` (`j ≠ i`) makes `d + i - j` `k`-smooth, we have `k ^ 4 ≤ c * (Nat.log 2 (d + i)) ^ 5`.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_i_R1_H2_R1_H2_R1

private lemma prime_dvd_quota {k i p : ℕ} (hi : i < k) (hp : p.Prime)
    (hdvd : p ∣ k * (k - 1).choose i) : p ≤ k := by
  have hfac : k * (k - 1).choose i ∣ k.factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (n := k - 1) (k := i) (by omega)
    refine ⟨i.factorial * (k - 1 - i).factorial, ?_⟩
    symm
    calc
      k * (k - 1).choose i * (i.factorial * (k - 1 - i).factorial) =
          k * ((k - 1).choose i * i.factorial * (k - 1 - i).factorial) := by ring
      _ = k * (k - 1).factorial := by rw [hc]
      _ = k.factorial := by
        simpa only [show k - 1 + 1 = k by omega] using (Nat.factorial_succ (k - 1)).symm
  exact hp.dvd_factorial.mp (hdvd.trans hfac)

private lemma log_le_log_add_one {n x : ℕ} (h : n < 2 * x) : Nat.log 2 n ≤ Nat.log 2 x + 1 := by
  have hx : x < 2 ^ (Nat.log 2 x).succ := Nat.lt_pow_succ_log_self (by decide) x
  have hn : n < 2 ^ (Nat.log 2 x + 2) := by
    calc n < 2 * x := h
      _ < 2 * 2 ^ (Nat.log 2 x).succ := by omega
      _ = 2 ^ (Nat.log 2 x + 2) := by rw [Nat.succ_eq_add_one]; ring
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  · have := Nat.log_lt_of_lt_pow (by omega) hn
    omega

private lemma k_bound {k a b c : ℕ} (hb : b ≤ a + 1) (ha : a ^ 4 ≤ k ^ 3)
    (hk : k ^ 4 ≤ c * b ^ 5) : k ≤ 16 ^ 5 * c ^ 4 + c := by
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have hb5 : b ^ 5 ≤ 1 := by interval_cases b <;> simp
    have hk1 : k ^ 4 ≤ c := by
      calc k ^ 4 ≤ c * b ^ 5 := hk
        _ ≤ c * 1 := Nat.mul_le_mul_left c hb5
        _ = c := mul_one c
    have hkk : k ≤ k ^ 4 := Nat.le_self_pow (by decide) k
    omega
  · have hba : b ≤ 2 * a := by omega
    have h4 : b ^ 4 ≤ 16 * k ^ 3 := by
      calc b ^ 4 ≤ (2 * a) ^ 4 := Nat.pow_le_pow_left hba 4
        _ = 16 * a ^ 4 := by ring
        _ ≤ 16 * k ^ 3 := Nat.mul_le_mul_left 16 ha
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · omega
    have h16 : k * k ^ 15 ≤ (c ^ 4 * 16 ^ 5) * k ^ 15 := by
      calc k * k ^ 15 = (k ^ 4) ^ 4 := by ring
        _ ≤ (c * b ^ 5) ^ 4 := Nat.pow_le_pow_left hk 4
        _ = c ^ 4 * (b ^ 4) ^ 5 := by ring
        _ ≤ c ^ 4 * (16 * k ^ 3) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 5)
        _ = (c ^ 4 * 16 ^ 5) * k ^ 15 := by ring
    have hkc : k ≤ c ^ 4 * 16 ^ 5 := Nat.le_of_mul_le_mul_right h16 (by positivity)
    calc k ≤ c ^ 4 * 16 ^ 5 := hkc
      _ = 16 ^ 5 * c ^ 4 := by ring
      _ ≤ 16 ^ 5 * c ^ 4 + c := Nat.le_add_right _ _

private lemma pair_window_bounds {k i d j : ℕ} (hi : i < k) (hj : j < k) (hne : j ≠ i)
    (hn : 2 * k ≤ d + i) :
    let a := min d (d + i - j)
    let b := max d (d + i - j)
    0 < a ∧ a < b ∧ b - a < k ∧ d + i < 2 * b ∧ k < b := by
  dsimp only
  rcases le_or_gt d (d + i - j) with h | h
  · rw [min_eq_left h, max_eq_right h]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rw [min_eq_right h.le, max_eq_left h.le]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Smooth near-collisions are bounded: any `0 < a < b` with `(b - a) ^ 3 < (Nat.log 2 b) ^ 4`
and `p ^ 3 < (Nat.log 2 b) ^ 4` for all primes `p ∣ a * b` satisfies `b ≤ M`. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ a b : ℕ, 0 < a → a < b → (b - a) ^ 3 < Nat.log 2 b ^ 4 →
    (∀ p : ℕ, p.Prime → p ∣ a * b → p ^ 3 < Nat.log 2 b ^ 4) → b ≤ M

/-- Height forcing for eligible triples with a second `k`-smooth factor:
`k ^ 4 ≤ c * (Nat.log 2 (d + i)) ^ 5`. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ k i d j : ℕ, 0 < i → i + 1 < k → d ∣ k * (k - 1).choose i → 2 * k ≤ d + i →
    (∀ p : ℕ, p.Prime → p ∣ (d + i).choose k → k < p) →
    j < k → j ≠ i → (∀ p : ℕ, p.Prime → p ∣ (d + i - j) → p ≤ k) →
    k ^ 4 ≤ c * Nat.log 2 (d + i) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_i_R1_H2_R1.H2 := by
  rintro ⟨M, hM⟩ ⟨c, hc⟩
  refine ⟨M + 16 ^ 5 * c ^ 4 + c + 1, ?_⟩
  intro k i d hk he j hj hji
  obtain ⟨hi_pos, hi_lt, hd_dvd, hn, hchoose⟩ := he
  by_contra hmiss
  have hsmooth_j : ∀ p : ℕ, p.Prime → p ∣ d + i - j → p ≤ k := by
    intro p hp hpd
    by_contra hgt
    exact hmiss ⟨p, hp, by omega, hpd⟩
  have hsmooth_d : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ k :=
    fun p hp hpd => prime_dvd_quota (by omega) hp (hpd.trans hd_dvd)
  set a := min d (d + i - j)
  set b := max d (d + i - j)
  obtain ⟨ha_pos, hab, hdiff, hn2b, hkb⟩ :=
    pair_window_bounds (by omega) hj hji hn
  have hprime_ab : ∀ p : ℕ, p.Prime → p ∣ a * b → p ≤ k := by
    intro p hp hpd
    have hmul : p ∣ a ∨ p ∣ b := hp.dvd_mul.mp hpd
    rcases hmul with hpa | hpb
    · dsimp only [a] at hpa
      rcases le_or_gt d (d + i - j) with h | h
      · rw [min_eq_left h] at hpa; exact hsmooth_d p hp hpa
      · rw [min_eq_right h.le] at hpa; exact hsmooth_j p hp hpa
    · dsimp only [b] at hpb
      rcases le_or_gt d (d + i - j) with h | h
      · rw [max_eq_right h] at hpb; exact hsmooth_j p hp hpb
      · rw [max_eq_left h.le] at hpb; exact hsmooth_d p hp hpb
  by_cases hA : k ^ 3 < Nat.log 2 b ^ 4
  · have hbM : b ≤ M := hM a b ha_pos hab
      (lt_of_le_of_lt (Nat.pow_le_pow_left hdiff.le 3) hA)
      (fun p hp hpd => lt_of_le_of_lt (Nat.pow_le_pow_left (hprime_ab p hp hpd) 3) hA)
    omega
  · have hA' : Nat.log 2 b ^ 4 ≤ k ^ 3 := Nat.le_of_not_lt hA
    have hlog : Nat.log 2 (d + i) ≤ Nat.log 2 b + 1 := log_le_log_add_one hn2b
    have hkey : k ^ 4 ≤ c * Nat.log 2 (d + i) ^ 5 :=
      hc k i d j hi_pos hi_lt hd_dvd hn hchoose hj hji hsmooth_j
    have hkbnd : k ≤ 16 ^ 5 * c ^ 4 + c := k_bound hlog hA' hkey
    omega

end OMA.R_Erdos1093_erdos_1093_parts_i_R1_H2_R1_H2_R1
