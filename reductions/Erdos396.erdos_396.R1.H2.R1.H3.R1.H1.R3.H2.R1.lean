import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3
import Mathlib

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R3.H2.R1 of step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R3.H2
-- Credit: @PetrouilFan

/-!
# Prefix carry inclusion for the Ico carry set

The target is hypothesis H2 of the imported parent reduction: a divisibility
`p ^ L | n + 1` by a prime `p` forces at least `L` carries `j` in `Ico 1 (2*n+1)`
satisfying `p ^ j <= 2 * (n % p ^ j)`. The target itself stays open.

H1 is the exact target with one additional substantive premise: the whole
prefix `{1, ..., L}` is contained in that carry set. Dropping this premise
recovers the target verbatim.

H2 proves that prefix inclusion outright from elementary arithmetic: for
`j <= L`, `p ^ j` divides `n + 1`, so `n % p ^ j = p ^ j - 1`, which is at
least half of `p ^ j`; and `L <= n` keeps every such `j` inside the interval.
`main` feeds the proved prefix into H1 and returns the target.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1

open Finset

/-- Open core: the target assuming the first L indices are carries. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    (∀ j : ℕ, 0 < j → j ≤ L →
      j ∈ (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))) →
    L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Proved bridge: divisibility puts the whole prefix into the carry set. -/
def H2 : Prop :=
  ∀ p n L j : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → 0 < j → j ≤ L →
    j ∈ (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))

/-- Elementary proof of the prefix inclusion. -/
lemma prefix_carry : H2 := by
  intro p n L j hp hn hdiv hjpos hjL
  rw [mem_filter, mem_Ico]
  constructor
  · constructor
    · exact hjpos
    · have hp2 : 2 ≤ p := hp.two_le
      have htwo : L + 1 ≤ 2 ^ L := by
        have hlt : L < 2 ^ L := Nat.lt_two_pow_self
        omega
      have hpL : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp2 L
      have hn1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdiv
      have hLn : L ≤ n := by omega
      omega
  · have hjdvd : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p hjL) hdiv
    have hpj : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
    obtain ⟨k, hk⟩ := hjdvd
    have hkpos : 0 < k := by
      have hmulpos : 0 < p ^ j * k := by omega
      exact Nat.pos_of_mul_pos_left hmulpos
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, Nat.mul_add, Nat.mul_one] at hk
    have hn_eq : n = (p ^ j - 1) + p ^ j * (k - 1) := by omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega

/-- Apply H1 at the proved prefix inclusion. -/
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3.H2 := by
  intro h1 h2 p n L hp hn hdiv
  exact h1 p n L hp hn hdiv (fun j hjpos hjL => h2 p n L j hp hn hdiv hjpos hjL)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1
