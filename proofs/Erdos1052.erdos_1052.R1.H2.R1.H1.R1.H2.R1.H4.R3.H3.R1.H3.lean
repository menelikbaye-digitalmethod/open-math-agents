import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1

/-! A large simple supplier of 3 is impossible in the single repeated-prime case. -/

namespace OMAProof.Erdos1052WWeight

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B B_anti)

private lemma double_dvd_step {q c : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ q + 1) :
    ∃ i : ℕ, q+1 = (2*c)*i := by
  obtain ⟨k, hk⟩ := hd
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have he : 2 ∣ q+1 := by omega
  rw [hk] at he
  obtain ⟨i, hi⟩ := (hc.odd_of_ne_two hc2).coprime_two_left.dvd_of_dvd_mul_left he
  exact ⟨i, by rw [hk, hi]; ring⟩

private lemma next_7 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : 7 ∣ q+1) (hmod : q % 3 = 1) : q = 13 ∨ 97 ≤ q := by
  obtain ⟨i, hi⟩ := double_dvd_step hq hq2 (show Nat.Prime 7 by decide) (by decide) hd
  by_contra! h
  norm_num at hi
  have hlo : 0 < i := by omega
  have hhi : i ≤ 6 := by omega
  obtain rfl : q = 14*i-1 := by omega
  interval_cases i <;> norm_num at *

private lemma next_13 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : 13 ∣ q+1) : 103 ≤ q := by
  obtain ⟨i, hi⟩ := double_dvd_step hq hq2 (show Nat.Prime 13 by decide) (by decide) hd
  by_contra! h
  norm_num at hi
  have hlo : 0 < i := by omega
  have hhi : i ≤ 3 := by omega
  obtain rfl : q = 26*i-1 := by omega
  interval_cases i <;> norm_num at hq

private lemma next_31 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : 31 ∣ q+1) : q = 61 ∨ 123 ≤ q := by
  obtain ⟨i, hi⟩ := double_dvd_step hq hq2 (show Nat.Prime 31 by decide) (by decide) hd
  norm_num at hi
  by_contra! h
  have hlo : 0 < i := by omega
  have hhi : i ≤ 1 := by omega
  omega

private lemma next_61 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : 61 ∣ q+1) : 487 ≤ q := by
  obtain ⟨i, hi⟩ := double_dvd_step hq hq2 (show Nat.Prime 61 by norm_num) (by decide) hd
  by_contra! h
  norm_num at hi
  have hlo : 0 < i := by omega
  have hhi : i ≤ 3 := by omega
  obtain rfl : q = 122*i-1 := by omega
  interval_cases i <;> norm_num at hq

private lemma next_127 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : 127 ∣ q+1) : 507 ≤ q := by
  obtain ⟨i, hi⟩ := double_dvd_step hq hq2 (show Nat.Prime 127 by norm_num) (by decide) hd
  by_contra! h
  norm_num at hi
  have hei : i = 1 := by omega
  have heq : q = 253 := by omega
  rw [heq] at hq
  norm_num at hq

def weight (q : ℕ) : ℚ :=
  if q = 3 then 16388/12285
  else if q = 7 then 64/51
  else if q = 13 then 56/51
  else if q = 31 then 256/243
  else if q = 61 then 248/243
  else if q = 127 then 256/253
  else ((q : ℚ)+1)/((q : ℚ)-1)

theorem bounds {q : ℕ} (hq : q.Prime) : 1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ ((q : ℚ)+1)/((q : ℚ)-1) := by
  by_cases he3 : q=3
  · subst q; norm_num [weight]
  by_cases he7 : q=7
  · subst q; norm_num [weight]
  by_cases he13 : q=13
  · subst q; norm_num [weight]
  by_cases he31 : q=31
  · subst q; norm_num [weight]
  by_cases he61 : q=61
  · subst q; norm_num [weight]
  by_cases he127 : q=127
  · subst q; norm_num [weight]
  simp only [weight, he3, he7, he13, he31, he61, he127, if_false, le_refl, and_true]
  exact one_add_le_B hq.two_le

/-- The path weight decreases correctly along each step ending at a modified weight. -/
theorem step (q c r : ℕ) (hqprime : q.Prime) (hq2 : q ≠ 2)
    (hd : c ∣ q+1) (hrlarge : 4096 ≤ r) (hcase : q = 3 ∨ q = r ∨ q % 3 = 1)
    (hs : weight c ≠ ((c : ℚ)+1)/((c : ℚ)-1)) :
    (1 + 1/(c : ℚ)) * weight q ≤ weight c := by
  have scaled_parent {u c : ℕ} (hu : 2 ≤ u) (hle : u ≤ q) :
      (1 + 1/(c : ℚ))*weight q ≤ (1 + 1/(c : ℚ))*(((u : ℚ)+1)/((u : ℚ)-1)) :=
    mul_le_mul_of_nonneg_left ((bounds hqprime).2.trans (B_anti hu hle)) (by positivity)
  have special : ∀ c, weight c ≠ ((c : ℚ)+1)/((c : ℚ)-1) →
      c=3 ∨ c=7 ∨ c=13 ∨ c=31 ∨ c=61 ∨ c=127 := by
    intro c h
    by_contra! hn
    exact h (by simp [weight, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2])
  rcases special c hs with rfl | rfl | rfl | rfl | rfl | rfl
  · have he : q = r := by
      rcases hcase with h | h | h <;> omega
    have h := scaled_parent (c := 3) (by decide) (show 4096 ≤ q by omega)
    exact h.trans (by norm_num [weight])
  · by_cases hlarge : 97 ≤ q
    · have h := scaled_parent (c := 7) (by decide) hlarge
      exact h.trans (by norm_num [weight])
    · have hq3 : q ≠ 3 := by
        rintro rfl
        exact (by decide : ¬ 7 ∣ 3+1) hd
      have hqr : q ≠ r := by omega
      have hmod : q % 3 = 1 := by omega
      rcases next_7 hqprime hq2 hd hmod with rfl | h
      · norm_num [weight]
      · exact (hlarge h).elim
  · have h := scaled_parent (c := 13) (by decide) (next_13 hqprime hq2 hd)
    exact h.trans (by norm_num [weight])
  · rcases next_31 hqprime hq2 hd with rfl | hlarge
    · norm_num [weight]
    · exact (scaled_parent (c := 31) (by decide) hlarge).trans (by norm_num [weight])
  · have h := scaled_parent (c := 61) (by decide) (next_61 hqprime hq2 hd)
    exact h.trans (by norm_num [weight])
  · have h := scaled_parent (c := 127) (by decide) (next_127 hqprime hq2 hd)
    exact h.trans (by norm_num [weight])

end OMAProof.Erdos1052WWeight

namespace Erdos1052WZLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg tail_bound zleaf_bound)

private theorem powerTail {z a : ℕ} {L : Finset ℕ} (_hz : 0 < z) (ha : 4 ≤ a)
    (hL : ∀ q ∈ L, ∃ k : ℕ, q + 1 = 2 ^ k * z)
    (hmin : ∀ q ∈ L, a ≤ q) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  apply tail_bound L.card L a rfl ha hmin
  intro q hq r hr hqr
  obtain ⟨k, hk⟩ := hL q hq
  obtain ⟨j, hj⟩ := hL r hr
  have hkj : k < j := by
    by_contra! hh
    have hp := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
    rw [← hk, ← hj] at hp
    omega
  have hp := Nat.mul_le_mul_right z
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hkj))
  rw [pow_succ, mul_right_comm, ← hk, ← hj] at hp
  omega

private theorem powerOneAndTail {z a b : ℕ} {L : Finset ℕ} (hz : 0 < z)
    (ha : 2 ≤ a) (hb : 4 ≤ b) (hL : ∀ q ∈ L, ∃ k : ℕ, q + 1 = 2 ^ k * z)
    (hmin : ∀ q ∈ L, q = a ∨ b ≤ q) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((a : ℚ) + 1) / ((a : ℚ) - 1)) * (((b : ℚ) + 1) / ((b : ℚ) - 3)) := by
  classical
  by_cases hma : a ∈ L
  · have ht := powerTail (L := L.erase a) hz hb
      (fun q hq => hL q (Finset.mem_of_mem_erase hq))
      (fun q hq => (hmin q (Finset.mem_of_mem_erase hq)).resolve_left (Finset.ne_of_mem_erase hq))
    rw [← Finset.mul_prod_erase L _ hma]
    exact mul_le_mul_of_nonneg_left ht (B_nonneg (by omega))
  · have ht := powerTail hz hb hL
      (fun q hq => (hmin q hq).resolve_left (fun h => hma (h ▸ hq)))
    have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    have hb' : (4 : ℚ) ≤ b := by exact_mod_cast hb
    have h1 : (1 : ℚ) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hb0 : (0 : ℚ) ≤ ((b : ℚ) + 1) / ((b : ℚ) - 3) :=
      div_nonneg (by positivity) (by linarith)
    exact ht.trans (le_mul_of_one_le_left hb0 h1)

private theorem lowerPower {z q k k₀ a : ℕ} (he : q + 1 = 2 ^ k * z)
    (hk : k₀ ≤ k) (ha : a + 1 ≤ 2 ^ k₀ * z) :
    a ≤ q := by
  have hp := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  omega

private theorem lowerOrSpecial {z q k k₀ a b : ℕ} (hq : q.Prime)
    (hk : 1 ≤ k) (he : q + 1 = 2 ^ k * z)
    (hb : b + 1 ≤ 2 ^ k₀ * z)
    (hex : ∀ l : ℕ, 1 ≤ l → l < k₀ → Nat.Prime (2 ^ l * z - 1) → 2 ^ l * z - 1 = a) :
    q = a ∨ b ≤ q := by
  by_cases hge : k₀ ≤ k
  · exact Or.inr (lowerPower he hge hb)
  · left
    have he' : q = 2 ^ k * z - 1 := by omega
    rw [he'] at hq ⊢
    exact hex k hk (by omega) hq

private theorem lowerNoSpecial {z q k k₀ b : ℕ} (hq : q.Prime)
    (hk : 1 ≤ k) (he : q + 1 = 2 ^ k * z) (hb : b + 1 ≤ 2 ^ k₀ * z)
    (hex : ∀ l : ℕ, 1 ≤ l → l < k₀ → ¬ Nat.Prime (2 ^ l * z - 1)) :
    b ≤ q := by
  have hge : k₀ ≤ k := by
    by_contra! hh
    have he' : q = 2 ^ k * z - 1 := by omega
    exact hex k hk hh (he' ▸ hq)
  exact lowerPower he hge hb

private theorem onePowerSmall {z : ℕ} {L : Finset ℕ}
    (hz : z = 7 ∨ z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 ∨ z = 29)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ q + 1 = 2 ^ k * z) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (if z = 7 then (14 / 12) * (56 / 52) else
       if z = 11 then (44 / 42) * (176 / 172) else
       if z = 13 then 52 / 48 else
       if z = 17 then 68 / 64 else
       if z = 19 then (38 / 36) * (152 / 148) else
       if z = 23 then 92 / 88 else 116 / 112 : ℚ) := by
  have hshape : ∀ q ∈ L, ∃ k : ℕ, q + 1 = 2 ^ k * z := by
    intro q hq
    obtain ⟨_, k, _, hk⟩ := hL q hq
    exact ⟨k, hk⟩
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := powerOneAndTail (L := L) (a := 13) (b := 55)
      (by decide : 0 < 7) (by decide) (by decide) hshape (by
        intro q hq
        obtain ⟨hp,k,hk,he⟩ := hL q hq
        exact lowerOrSpecial (k₀ := 3) hp hk he (by decide) (by
          intro l h1 h2 hpr
          interval_cases l <;> first | rfl | (norm_num at hpr)))
    norm_num at h ⊢
    exact h
  · have h := powerOneAndTail (L := L) (a := 43) (b := 175)
      (by decide : 0 < 11) (by decide) (by decide) hshape (by
        intro q hq
        obtain ⟨hp,k,hk,he⟩ := hL q hq
        exact lowerOrSpecial (k₀ := 4) hp hk he (by decide) (by
          intro l h1 h2 hpr
          interval_cases l <;> first | rfl | (norm_num at hpr)))
    norm_num at h ⊢
    exact h
  · have h := powerTail (L := L) (a := 51) (by decide : 0 < 13) (by decide) hshape (by
        intro q hq
        obtain ⟨hp,k,hk,he⟩ := hL q hq
        exact lowerNoSpecial (k₀ := 2) hp hk he (by decide) (by
          intro l h1 h2
          interval_cases l <;> decide))
    norm_num at h ⊢
    exact h
  · have h := powerTail (L := L) (a := 67) (by decide : 0 < 17) (by decide) hshape (by
        intro q hq
        obtain ⟨hp,k,hk,he⟩ := hL q hq
        exact lowerNoSpecial (k₀ := 2) hp hk he (by decide) (by
          intro l h1 h2
          interval_cases l <;> decide))
    norm_num at h ⊢
    exact h
  · have h := powerOneAndTail (L := L) (a := 37) (b := 151)
      (by decide : 0 < 19) (by decide) (by decide) hshape (by
        intro q hq
        obtain ⟨hp,k,hk,he⟩ := hL q hq
        exact lowerOrSpecial (k₀ := 3) hp hk he (by decide) (by
          intro l h1 h2 hpr
          interval_cases l <;> first | rfl | (norm_num at hpr)))
    norm_num at h ⊢
    exact h
  · have h := powerTail (L := L) (a := 91) (by decide : 0 < 23) (by decide) hshape (by
        intro q hq
        obtain ⟨hp,k,hk,he⟩ := hL q hq
        exact lowerNoSpecial (k₀ := 2) hp hk he (by decide) (by
          intro l h1 h2
          interval_cases l <;> decide))
    norm_num at h ⊢
    exact h
  · have h := powerTail (L := L) (a := 115) (by decide : 0 < 29) (by decide) hshape (by
        intro q hq
        obtain ⟨hp,k,hk,he⟩ := hL q hq
        exact lowerNoSpecial (k₀ := 2) hp hk he (by decide) (by
          intro l h1 h2
          interval_cases l <;> decide))
    norm_num at h ⊢
    exact h

theorem small_z_leaves {z : ℕ} {L : Finset ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hz31 : z < 31)
    (hL : ∀ q ∈ L, q.Prime ∧ q % 3 = 1 ∧
      ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (if z = 7 then 27 / 20 else if z = 11 then 11 / 10 else 111 / 100 : ℚ) := by
  classical
  have hzsmall : z = 7 ∨ z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 ∨ z = 29 := by
    interval_cases z <;> first | (norm_num; done) | (norm_num at hz)
  have hpow2 : ∀ k : ℕ, ¬ z ∣ 2 ^ k := by
    intro k hk
    have h := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hk)
    omega
  have hmany := zleaf_bound (z := z) (by omega) 2 (by decide)
    (L.filter (fun q => z^2 ∣ q + 1)) (by
      intro q hq
      obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, _, k, j, hk, hj, he⟩ := hL q hmem
      refine ⟨k, j, hk, ?_, he⟩
      by_contra! hlt
      have hj1 : j = 1 := by omega
      rw [he, hj1, pow_one, pow_two] at hd
      exact hpow2 k (Nat.dvd_of_mul_dvd_mul_right hz.pos hd))
  have hone := onePowerSmall (L := L.filter (fun q => ¬ z ^ 2 ∣ q + 1)) hzsmall (by
    intro q hq
    obtain ⟨hmem, hnd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, _, k, j, hk, hj, he⟩ := hL q hmem
    have hj1 : j = 1 := by
      by_contra hne
      apply hnd
      rw [he]
      exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
    exact ⟨hp, k, hk, by simpa [hj1] using he⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => z ^ 2 ∣ q + 1)]
  have hmul := mul_le_mul hmany hone
    (Finset.prod_nonneg (fun q hq =>
      B_nonneg ((hL q (Finset.mem_filter.mp hq).1).1.one_lt.le)))
    (by
      have h7 : (7 : ℚ) ≤ z := by exact_mod_cast hz7
      exact div_nonneg (by positivity) (by nlinarith))
  apply hmul.trans
  rcases hzsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end Erdos1052WZLeaves

namespace Erdos1052WCore

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

private theorem kernelRatio {z e u : ℕ} (hu : 0 < u) (huz : u ≤ z) (he : 2 ≤ e) :
    ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ 1 + 1 / ((u : ℚ) ^ 2) := by
  have hz : (0 : ℚ) < z := by exact_mod_cast hu.trans_le huz
  have huz' : (u : ℚ) ≤ z := by exact_mod_cast huz
  have hu' : (0 : ℚ) < u := by exact_mod_cast hu
  have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hu.trans_le huz
  have hpow : (u : ℚ) ^ 2 ≤ (z : ℚ) ^ e :=
    (pow_le_pow_left₀ hu'.le huz' 2).trans (pow_le_pow_right₀ hz1 he)
  push_cast
  rw [add_div, div_self (pow_ne_zero _ hz.ne'), add_comm]
  gcongr

private theorem simpleResidue {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hp : p.Prime) (hpn : p ∣ n) (hpz : p ≠ z) (hpbig : 4096 ≤ p) (hp3 : p % 3 = 2) :
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({z} : Finset ℕ))
    (∀ q ∈ P, q.Prime ∧ q ≠ 2) ∧
      (∀ q ∈ P, q ≠ 3 → q ≠ p → q % 3 = 1) ∧
      2 ≤ n.factorization z ∧
      (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) * ∏ q ∈ P, (q + 1) =
        2 ^ (n.factorization 2 + 1) * z ^ n.factorization z * ∏ q ∈ P, q := by
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({z} : Finset ℕ))
  have hn0 := hn.2.ne'
  obtain ⟨hzN, hsimple⟩ := simple_of_unique_repeated hn0 hs
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzN, hn0⟩) hz2 hsimple
  have he := (hz.pow_dvd_iff_le_factorization hn0).mp ((hs z).mpr rfl).2.2
  have hpP : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,
      Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩, by simpa using hpz⟩
  have hkernel := prime_dvd_prime_pow (e := n.factorization z) hz
  obtain ⟨_, _, unique, _⟩ := facts (N := {z}) hP hkernel hbalance
  refine ⟨hP, ?_, he, hbalance⟩
  intro q hq hq3 hqp
  have hqD : ¬ 3 ∣ q := by
    intro hd
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp hd).symm
  have hqU : ¬ 3 ∣ q + 1 := by
    intro hd
    exact hqp (unique 3 Nat.prime_three (by decide) (by simp; omega)
      q hq p hpP hd (by omega))
  omega

theorem exclusive_supplier_bound {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hp : p.Prime) (hpn : p ∣ n) (hpz : p ≠ z) (hpbig : 4096 ≤ p)
    (hp3 : p % 3 = 2) (hm : 20 ≤ padicValNat 2 n)
    (β : ℕ → ℚ)
    (hweights : β 3 = 16388 / 12285 ∧ β 7 = 64 / 51 ∧
      β 31 = 256 / 243 ∧ β 127 = 256 / 253)
    (weightBounds : ∀ q : ℕ, q.Prime → q ≠ 2 →
      1 + 1 / (q : ℚ) ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (weightStep : ∀ s c, s.Prime → s ≠ 2 → c.Prime → c ≠ 2 → c ∣ s + 1 →
      (s = 3 ∨ s = p ∨ s % 3 = 1) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β s ≤ β c)
    (smallLeaves : ∀ L : Finset ℕ, z < 31 →
      (∀ q ∈ L, q.Prime ∧ q % 3 = 1 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      ∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤
        if z = 7 then 27 / 20 else if z = 11 then 11 / 10 else 111 / 100) : False := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({z} : Finset ℕ))
  let m := n.factorization 2
  let e := n.factorization z
  have hm' : 20 ≤ m := by simpa [m, Nat.factorization_def n Nat.prime_two] using hm
  have hz2 : z ≠ 2 := by omega
  have hz0 : 0 < z := by omega
  have hPz : z ∉ P := by simp [P]
  obtain ⟨hP, hres, he, heq⟩ := simpleResidue hn hz hz7 hs hp hpn hpz hpbig hp3
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen (N := {z}) (P := P) (m := m) (K := z^e)
    (K' := 1 + z^e) hP (prime_dvd_prime_pow hz) (by positivity) heq β
    (fun q hq => weightBounds q (hP q hq).1 (hP q hq).2)
    (fun s hs' c hc hd _ hne => weightStep s c (hP s hs').1 (hP s hs').2
      (hP c hc).1 (hP c hc).2 hd
      (by by_cases h3 : s = 3
          · exact Or.inl h3
          · by_cases hp' : s = p
            · exact Or.inr (Or.inl hp')
            · exact Or.inr (Or.inr (hres s hs' h3 hp'))) hne)
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hMf : ∀ q ∈ M, ∃ k : ℕ, q + 1 = 2 ^ k := fun q hq => (mem_filter.mp hq).2
  have hMs : M ⊆ L := fun q hq => (mem_filter.mp hq).1
  have hZs : Z ⊆ L := fun q hq => (mem_filter.mp hq).1
  have hpos (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) : 0 < β q := by
    have hb := (weightBounds q hq hq2).1
    have hnn : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith
  have hmer : ∏ q ∈ M, β q ≤ if z = 7 then 143 / 100 else 179 / 100 := by
    let adjusted := fun q : ℕ => if q = 7 ∧ z = 7 then (1 : ℚ) else β q
    have hsame : ∀ q ∈ M, adjusted q = β q := by
      intro q hq
      have hn : ¬ (q = 7 ∧ z = 7) := fun h => hPz ((h.1.trans h.2.symm) ▸ hLP (hMs hq))
      simp [adjusted, hn]
    have hle := mersenne_bound adjusted M
      (fun q hq => (hP q (hLP (hMs hq))).1) hMf
      (fun q hq => by
        obtain ⟨hprime, h2⟩ := hP q (hLP (hMs hq))
        rw [hsame q hq]
        exact ⟨hpos q hprime h2, (weightBounds q hprime h2).2⟩)
      (by obtain ⟨h3,h7,h31,h127⟩ := hweights
          by_cases h : z = 7 <;> norm_num [adjusted, h, h3, h7, h31, h127])
    rw [← Finset.prod_congr rfl hsame]
    refine hle.trans ?_
    obtain ⟨h3,h7,h31,h127⟩ := hweights
    by_cases h : z = 7 <;> norm_num [adjusted, h, h3, h7, h31, h127]
  have hzshape : ∀ q ∈ Z, q.Prime ∧ q % 3 = 1 ∧
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
    intro q hq
    obtain ⟨hprime, h2⟩ := hP q (hLP (hZs hq))
    have hqnm := (mem_filter.mp hq).2
    have hq3 : q ≠ 3 := fun h => hqnm ⟨2, by norm_num [h]⟩
    have hqp : q ≠ p := by
      intro h
      have h3d : 3 ∣ q + 1 := by omega
      have hz3 := Finset.mem_singleton.mp (hleaf q (hZs hq) 3 Nat.prime_three
        (by decide) h3d)
      omega
    exact ⟨hprime, hres q (hLP (hZs hq)) hq3 hqp,
      zleaf_form hz hz2 hprime h2 (hleaf q (hZs hq)) hqnm⟩
  have hzb : ∏ q ∈ Z, β q ≤ if z = 7 then 27 / 20 else if z = 11 then 11 / 10 else 111 / 100 := by
    have hscale : ∏ q ∈ Z, β q ≤ ∏ q ∈ Z, ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
      Finset.prod_le_prod (fun q hq => (hpos q (hP q (hLP (hZs hq))).1
        (hP q (hLP (hZs hq))).2).le)
        (fun q hq => (weightBounds q (hP q (hLP (hZs hq))).1 (hP q (hLP (hZs hq))).2).2)
    refine hscale.trans ?_
    by_cases hz31 : z < 31
    · exact smallLeaves Z hz31 hzshape
    · have h31 : (31 : ℚ) ≤ z := by exact_mod_cast (show 31 ≤ z by omega)
      have hh := zleaf_bound (by omega : 4 ≤ z) 1 le_rfl Z
        (fun q hq => (hzshape q hq).2.2)
      refine hh.trans ?_
      simp only [pow_one, if_neg (show z ≠ 7 by omega), if_neg (show z ≠ 11 by omega)]
      rw [div_le_iff₀ (by linarith)]
      linarith
  have hsplit : (∏ q ∈ L, β q) = (∏ q ∈ M, β q) * ∏ q ∈ Z, β q := by
    exact (Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) β).symm
  rw [hsplit] at hmain
  have H2 : 1 + 1 / (2 : ℚ)^m ≤ 1 + 1 / (2 : ℚ)^20 := by
    gcongr <;> norm_num
  have h2nn : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ)^m := by positivity
  have hkernelNN : (0 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := by positivity
  have hmerNN : 0 ≤ ∏ q ∈ M, β q := Finset.prod_nonneg fun q hq =>
    (hpos q (hP q (hLP (hMs hq))).1 (hP q (hLP (hMs hq))).2).le
  have hzNN : 0 ≤ ∏ q ∈ Z, β q := Finset.prod_nonneg fun q hq =>
    (hpos q (hP q (hLP (hZs hq))).1 (hP q (hLP (hZs hq))).2).le
  have hfinish (U : ℕ) (C D : ℚ) (hu : 0 < U) (huz : U ≤ z)
      (hC : ∏ q ∈ M, β q ≤ C) (hD : ∏ q ∈ Z, β q ≤ D)
      (hcalc : (1 + 1 / (2 : ℚ)^20) * (1 + 1 / (U : ℚ)^2) * (C * D) < 2) : False := by
    have hb := mul_le_mul H2 (kernelRatio hu huz he) hkernelNN (by positivity)
    have hl := mul_le_mul hC hD hzNN (hmerNN.trans hC)
    have hc := mul_le_mul hb hl (mul_nonneg hmerNN hzNN) (by positivity)
    exact (not_lt_of_ge (hmain.trans hc)) hcalc
  by_cases heq7 : z = 7
  · exact hfinish 7 _ _ (by decide) hz7 (by simpa [heq7] using hmer)
      (by simpa [heq7] using hzb) (by norm_num)
  by_cases heq11 : z = 11
  · exact hfinish 11 _ _ (by decide) (by omega) (by simpa [heq7] using hmer)
      (by simpa [heq7, heq11] using hzb) (by norm_num)
  have hz13 : 13 ≤ z := by
    by_contra! hlt
    interval_cases z <;> norm_num at *
  exact hfinish 13 _ _ (by decide) hz13 (by simpa [heq7] using hmer)
    (by simpa [heq7, heq11] using hzb) (by norm_num)

end Erdos1052WCore

namespace Erdos1052WCore

theorem large_simple_supplier_impossible {n z p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz7 : 7 ≤ z)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z)
    (hp : p.Prime) (hpn : p ∣ n) (hpz : p ≠ z) (hpbig : 4096 ≤ p)
    (hp3 : p % 3 = 2) (hm : 20 ≤ padicValNat 2 n) : False := by
  let β := OMAProof.Erdos1052WWeight.weight
  refine exclusive_supplier_bound hn hz hz7 hs hp hpn hpz hpbig hp3 hm β ?_ ?_ ?_ ?_
  · norm_num [β, OMAProof.Erdos1052WWeight.weight]
  · exact fun _ hq _ => OMAProof.Erdos1052WWeight.bounds hq
  · intro s c hprime hs2 _ _ hd hcase hne
    exact OMAProof.Erdos1052WWeight.step s c p hprime hs2 hd hpbig hcase hne
  · exact fun _ hz31 h => Erdos1052WZLeaves.small_z_leaves hz hz7 hz31 h

end Erdos1052WCore

private theorem dyadicBounds {n z t u p : ℕ} (ht : 20 ≤ t) (hu : Odd u)
    (ha : padicValNat 2 n = 2 ^ t * u) (hz : z < 2100)
    (hp : 2 ^ (t + 2) + 1 ≤ p) : p ≠ z ∧ 4096 ≤ p ∧ 20 ≤ padicValNat 2 n := by
  have hu0 : 0 < u := by
    obtain ⟨k, huk⟩ := hu
    omega
  have hpow20 : 2 ^ 20 ≤ 2 ^ t :=
    Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hm : 20 ≤ padicValNat 2 n := by
    rw [ha]
    exact (show 20 ≤ 2 ^ 20 by decide).trans
      (hpow20.trans (Nat.le_mul_of_pos_right _ hu0))
  have hpow12 : 2 ^ 12 ≤ 2 ^ (t + 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hpmin : 4096 ≤ p := hpow12.trans ((Nat.le_add_right _ _).trans hp)
  exact ⟨by omega, hpmin, hm⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn z hz hz7 hlt hs _he _hseven _h6 _h10 _h14 _h65 _h20 _h28 _h8 _h16 _h4096 _hex _h5
  intro t u p k hseed ht hpbound _hz3 _hp9
  obtain ⟨_, hu, ha, hp, hpn, hp3, _, _, _⟩ := hseed
  have ht20 : 20 ≤ t := by omega
  obtain ⟨hpz, hpbig, hm⟩ := dyadicBounds ht20 hu ha hlt hpbound
  exact (Erdos1052WCore.large_simple_supplier_impossible hn hz hz7 hs hp hpn hpz hpbig hp3 hm).elim
