import OMAReductions.R_oeis_a224274_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

-- Credit: @EuclidesPinheiro

/-! A carry in the prime-free cofactor forces the corresponding prime to divide
the binomial coefficient at the full index. The two residual problems ask about
even and odd composite indices whose cofactors have no such carry. -/

namespace OMA.R_oeis_a224274_R1_H2_R1

open OMA.S_oeis_a224274

private theorem a_eq_choose {n : ℕ} (hn : 0 < n) :
    a n = (4 * n - 1).choose (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have htop : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
  have hsucc : 4 * k + 3 + 1 = 4 * (k + 1) := by omega
  have h := Nat.add_one_mul_choose_eq (4 * k + 3) k
  rw [hsucc] at h
  have hchoose : 4 * (4 * k + 3).choose k = (4 * (k + 1)).choose (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  simp [a, htop, ← hchoose]

private theorem scaled_carry {z m P : ℕ} (hz : 0 < z) (hm : 0 < m) (hP : 0 < P)
    (hc : P ≤ (m - 1) % P + (3 * m) % P) :
    z * P ≤ (z * m - 1) % (z * P) + (3 * (z * m)) % (z * P) := by
  have heq : z * m - 1 = z * (m - 1) + (z - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hzle : z ≤ z * m := by simpa using Nat.mul_le_mul_left z hm
    omega
  have hquot :
      z * (m - 1) + (z - 1) =
        (z * ((m - 1) % P) + (z - 1)) + (z * P) * ((m - 1) / P) := by
    conv_lhs => rw [← Nat.mod_add_div (m - 1) P]
    ring
  have hlt : z * ((m - 1) % P) + (z - 1) < z * P := by
    have hlt' := Nat.mod_lt (m - 1) hP
    have hh : z * (((m - 1) % P) + 1) ≤ z * P := Nat.mul_le_mul_left z hlt'
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  have hr₁ : (z * m - 1) % (z * P) = z * ((m - 1) % P) + (z - 1) := by
    rw [heq, hquot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hr₂ : (3 * (z * m)) % (z * P) = z * ((3 * m) % P) := by
    rw [show 3 * (z * m) = z * (3 * m) by ring, Nat.mul_mod_mul_left]
  have hle := Nat.mul_le_mul_left z hc
  rw [Nat.mul_add] at hle
  omega

private theorem prime_dvd_a_of_carry {p e m j : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hj : 0 < j) (hc : p ^ j ≤ (m - 1) % p ^ j + (3 * m) % p ^ j) :
    p ∣ a (p ^ e * m) := by
  have hshift := scaled_carry (pow_pos hp.pos e) hm (pow_pos hp.pos j) hc
  rw [← pow_add] at hshift
  let n := p ^ e * m
  let b := Nat.log p (4 * n - 1) + (e + j) + 1
  have hpos : 0 < n := Nat.mul_pos (pow_pos hp.pos e) hm
  have hsub : 4 * n - 1 - (n - 1) = 3 * n := by omega
  have hcount : 0 < (a n).factorization p := by
    rw [a_eq_choose hpos, Nat.factorization_choose (b := b) hp
      (by omega : n - 1 ≤ 4 * n - 1) (by dsimp [b]; omega), hsub]
    apply Finset.card_pos.mpr
    refine ⟨e + j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, hshift⟩⟩
    dsimp [b]
    omega
  by_contra h
  rw [Nat.factorization_eq_zero_of_not_dvd h] at hcount
  exact (Nat.lt_irrefl 0) hcount

private theorem carry_free_of_congruence {n : ℕ} (hn : 0 < n)
    (h : a n ≡ 1 [MOD n ^ 3]) (p e m j : ℕ) (hp : p.Prime) (he : 0 < e)
    (heq : n = p ^ e * m) (hj : 0 < j) :
    (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j := by
  have hm : 0 < m := by
    by_contra hm
    simp [Nat.eq_zero_of_not_pos hm] at heq
    omega
  have hdvd : p ∣ n := heq.symm ▸ (dvd_pow_self p he.ne').trans (dvd_mul_right _ _)
  by_contra hcarry
  have ha : p ∣ a n := heq.symm ▸ prime_dvd_a_of_carry hp hm hj (by omega :
    p ^ j ≤ (m - 1) % p ^ j + (3 * m) % p ^ j)
  have hh := h.of_dvd (hdvd.trans (dvd_pow_self n (by decide : 3 ≠ 0)))
  change a n % p = 1 % p at hh
  rw [Nat.dvd_iff_mod_eq_zero.mp ha, Nat.mod_eq_of_lt hp.one_lt] at hh
  omega

/-- The even indices at least four whose prime-free cofactors avoid all carries. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3])

/-- The odd composite indices whose prime-free cofactors avoid all carries. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ n.Prime →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1.H2 := by
  intro heven hodd n hn h
  have hcuts (p e m j : ℕ) (hp : p.Prime) (he : 0 < e) (_ : ¬ p ∣ m)
      (heq : n = p ^ e * m) (hj : 0 < j) :
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j :=
    carry_free_of_congruence (by omega) h p e m j hp he heq hj
  rcases Nat.even_or_odd n with hparity | hparity
  · exfalso
    by_cases htwo : n = 2
    · subst n
      exact (by decide : ¬ (a 2 ≡ 1 [MOD 2 ^ 3])) h
    have hn₄ : 4 ≤ n := by
      obtain ⟨k, hk⟩ := hparity
      omega
    exact heven n hn₄ hparity hcuts h
  · refine ⟨?_, hparity⟩
    by_contra hprime
    exact hodd n hn hparity hprime hcuts h

end OMA.R_oeis_a224274_R1_H2_R1
