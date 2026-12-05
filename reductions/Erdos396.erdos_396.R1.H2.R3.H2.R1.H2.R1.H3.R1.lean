import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
For a window of length L we search endpoints n with L! dividing n+1.
Every prime p with 2p ≤ L occurs in at least two window positions.
The exponent in L! then strictly exceeds the exponent of each single position,
so subtracting that position from n+1 preserves its exponent. The low digits
of n pay for the whole sum. When p ≤ L < 2p, just one position matters:
exclude n+1 ≡ p modulo p². This excludes one multiplier residue modulo p,
because p divides L! exactly once.

For L=18 the older fixed progression in Erdos396.erdos_396.R1.H2.R1.H2.R1
uses the multiplier 0 modulo 2431. Here all 1920 residues avoiding
5 mod 11, 4 mod 13, and 16 mod 17 pass the small-prime test.
The factorial valuation and complementary-summand arguments also appear in
the proof of Erdos396.erdos_396.R3.H2.R4.H1 for a squared factorial.

H1 isolates a digit identity. In n = p^v*m+i the high digits come from m
and the units digit i may pay for one occurrence of p. H2 is the remaining
existence question on the wider family. Neither a witness for H2 nor a
resolution of the original conjecture is asserted.
-/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1

open Finset

lemma sumVal (p L : ℕ) [Fact p.Prime] :
    ∑ i ∈ range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero L) (Nat.factorial_ne_zero L), add_comm]

lemma digits_of_dvd {n p a : ℕ} (hp : 1 < p) (hd : p ^ a ∣ n + 1) :
    a ≤ ((Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * (n / p ^ (j - 1) % p)).card := by
  calc
    a = (Icc 1 a).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      obtain ⟨hj1, hja⟩ := mem_Icc.mp hj
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hd' := (pow_dvd_pow p hja).trans hd
      let q := p ^ t
      have hq : 0 < q := pow_pos (by omega : 0 < p) _
      have hqp : 0 < q * p := Nat.mul_pos hq (by omega)
      change p ^ (t + 1) ∣ n + 1 at hd'
      rw [pow_succ] at hd'
      change q * p ∣ n + 1 at hd'
      have hle := Nat.le_of_dvd (Nat.succ_pos n) hd'
      have ht : q ≤ n := by nlinarith [Nat.mul_le_mul_left q (show 2 ≤ p by omega)]
      have hlog := Nat.le_log_of_pow_le hp ht
      have hmod : n % (q * p) = q * p - 1 := by
        have hz := Nat.mod_eq_zero_of_dvd hd'
        rw [Nat.add_mod] at hz
        have hbig : 1 < q * p := by nlinarith
        rw [Nat.mod_eq_of_lt hbig] at hz
        have hr := Nat.mod_lt n hqp
        by_contra h
        rw [Nat.mod_eq_of_lt (by omega : n % (q * p) + 1 < q * p)] at hz
        omega
      have hdigit : n / q % p = p - 1 := by
        rw [← Nat.mod_mul_right_div_self, hmod]
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm, Nat.mul_sub_one]
          omega
        · rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.mul_comm p q]
          omega
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      simpa only [Nat.succ_sub_one] using (show p ≤ 2 * (n / q % p) by rw [hdigit]; omega)

lemma smaller_val {p L i : ℕ} [Fact p.Prime] (hp : p.Prime) (hi : i < L) (h2 : 2*p ≤ L) :
    padicValNat p (i+1) < padicValNat p L.factorial := by
  let j := if i+1 = p then 2*p-1 else p-1
  have hp2 := hp.two_le
  have hj : j < L := by dsimp [j]; split <;> omega
  have hne : i ≠ j := by dsimp [j]; split <;> omega
  have hd : p ∣ j+1 := by
    dsimp [j]
    split
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)]
      exact dvd_mul_left _ _
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hpos : 1 ≤ padicValNat p (j+1) := one_le_padicValNat_of_dvd (Nat.succ_ne_zero j) hd
  have hs : ({i,j} : Finset ℕ) ⊆ range L := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_range.mpr (by assumption)
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => padicValNat p (r+1)) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne, sumVal] at he
  omega

lemma sameVal {p x y : ℕ} [Fact p.Prime] (hx : 0 < x) (hy : 0 < y)
    (h : p ^ (padicValNat p y + 1) ∣ x+y) : padicValNat p x = padicValNat p y := by
  have hx0 : p ^ padicValNat p y ∣ x :=
    (Nat.dvd_add_left pow_padicValNat_dvd).mp ((pow_dvd_pow p (Nat.le_succ _)).trans h)
  have hlo := (padicValNat_dvd_iff_le hx.ne').mp hx0
  by_contra bad
  have hx1 := (padicValNat_dvd_iff_le hx.ne').mpr
    (show padicValNat p y + 1 ≤ padicValNat p x by omega)
  exact pow_succ_padicValNat_not_dvd hy.ne' ((Nat.dvd_add_right hx1).mp h)

theorem small_prime_screen {L n p : ℕ} (hp : p.Prime) (hL : L ≤ n) (hpL : p ≤ L)
    (hf : L.factorial ∣ n+1) (hex : L < 2*p → ¬ p^2 ∣ n+1-p) :
    ∑ i ∈ range L, padicValNat p (n-i) ≤
      ((Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * (n / p^(j-1) % p)).card := by
  let : Fact p.Prime := ⟨hp⟩
  have hpF : p ∣ L.factorial := Nat.dvd_factorial hp.pos hpL
  have hpN := hpF.trans hf
  have hterms (i : ℕ) (hi : i ∈ range L) :
      padicValNat p (n-i) = padicValNat p (i+1) := by
    have hi' := mem_range.mp hi
    have hx : 0 < n-i := by omega
    have hsum : n-i+(i+1) = n+1 := by omega
    by_cases h2 : 2*p ≤ L
    · apply sameVal hx (Nat.succ_pos _)
      rw [hsum]
      exact ((pow_dvd_pow p (smaller_val hp hi' h2)).trans pow_padicValNat_dvd).trans hf
    by_cases hd : p ∣ i+1
    · obtain ⟨v, hv⟩ := (show p ∣ i+1 from hd)
      have he : i+1 = p := by
        rcases v with _ | v
        · simp at hv
        · cases v with
          | zero => simpa using hv
          | succ v => rw [Nat.mul_succ, Nat.mul_succ] at hv; omega
      have hd1 : p ∣ n-i := (Nat.dvd_add_left hd).mp (hsum ▸ hpN)
      have hlo := one_le_padicValNat_of_dvd hx.ne' hd1
      have hn : n-i = n+1-p := by omega
      have hhi : ¬ 2 ≤ padicValNat p (n-i) := by
        intro h
        exact hex (by omega) (hn ▸ (padicValNat_dvd_iff_le hx.ne').mpr h)
      rw [he, padicValNat_self]
      omega
    · have hnd : ¬ p ∣ n-i := fun h => hd ((Nat.dvd_add_right h).mp (hsum ▸ hpN))
      rw [padicValNat.eq_zero_of_not_dvd hnd, padicValNat.eq_zero_of_not_dvd hd]
  rw [Finset.sum_congr rfl hterms, sumVal]
  exact digits_of_dvd hp.one_lt (pow_padicValNat_dvd.trans hf)

def H1 : Prop :=
  ∀ p v m i : ℕ, p.Prime → 0 < v → i < p → 0 < m →
    let n := p ^ v * m + i
    ((Ico 1 (Nat.log p m + 2)).filter fun j => p ≤ 2 * (m / p^(j-1) % p)).card +
      (if p ≤ 2*i then 1 else 0) =
      ((Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * (n / p^(j-1) % p)).card

def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧ (k+1).factorial ∣ n+1 ∧
    (∀ p : ℕ, p.Prime → p ≤ k → k+1 < 2*p → ¬p^2 ∣ n+1-p) ∧
    (∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → k < p → p ∣ n-i →
      let v := padicValNat p (n-i)
      let m := (n-i) / p^v
      v ≤ ((Ico 1 (Nat.log p m + 2)).filter fun j => p ≤ 2 * (m / p^(j-1) % p)).card +
        (if p ≤ 2*i then 1 else 0))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1.H3 := by
  intro hdigits hsearch k hk
  obtain ⟨n, hn, hf, hex, hlarge⟩ := hsearch k hk
  refine ⟨n, hn, fun p hp hpk => small_prime_screen hp hn (by omega) hf (hex p hp hpk), ?_⟩
  intro p hp hkp i hi hd
  let : Fact p.Prime := ⟨hp⟩
  let v := padicValNat p (n-i)
  let m := (n-i) / p^v
  have hx : 0 < n-i := by omega
  have hv : 0 < v := one_le_padicValNat_of_dvd hx.ne' hd
  have hm : p^v * m = n-i := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hmp : 0 < m := (Nat.mul_pos_iff_of_pos_left (pow_pos hp.pos v)).mp (show 0 < p^v*m from hm.symm ▸ hx)
  have hn' : p^v*m+i = n := by omega
  have he := hdigits p v m i hp hv (by omega) hmp
  dsimp only at he
  rw [hn'] at he
  exact (hlarge i hi p hp hkp hd).trans_eq he

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1
