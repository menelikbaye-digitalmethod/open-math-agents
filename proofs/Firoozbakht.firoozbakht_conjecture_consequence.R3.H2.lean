import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3
import Mathlib

/-! Finite certificate for primes from 11 up to 5393.

Every natural number `p` with `11 ≤ p < 5393` has a prime `q` among the next forty integers that
satisfies the integer inequality. Primality of `q < 74^2` is read off from `gcd q 73! = 1`.
The bit length of `p^256` is not computed: the kernel finds a number `h` with `2^h ≤ p^256` by
twelve comparisons, which gives `h ≤ (p^256).log2`, and the inequality is monotone in that value. -/

namespace FiroozbakhtSmallCertificate

def F : ℕ := 4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000000

theorem F_eq : Nat.factorial 73 = F := by decide +kernel

theorem G_eq : Nat.factorial 10 = 3628800 := by decide +kernel

lemma prime_of_gcd (m : ℕ) {q : ℕ} (h2 : 2 ≤ q) (hq : q < (m+1)^2)
    (cop : Nat.gcd q m.factorial = 1) : q.Prime := by
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega : 0 < q) hnp
  have hmp : (Nat.minFac q).Prime := Nat.minFac_prime (by omega)
  have hle : Nat.minFac q ≤ m := by
    by_contra! hlt
    have : (m+1)^2 ≤ (Nat.minFac q)^2 := Nat.pow_le_pow_left hlt 2
    omega
  have d := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hmp.pos hle)
  rw [cop] at d
  exact hmp.one_lt.ne' (Nat.dvd_one.mp d)

/-- One step of the search for a large `h` with `2^h ≤ P`. -/
def bump (P h b : ℕ) : ℕ := if 2^(h+b) ≤ P then h+b else h

/-- A candidate for the bit length of `P`, below 4096. Only `2^h ≤ P` is used, and it is checked. -/
def low (P : ℕ) : ℕ :=
  bump P (bump P (bump P (bump P (bump P (bump P (bump P (bump P (bump P (bump P (bump P (bump P 0
    2048) 1024) 512) 256) 128) 64) 32) 16) 8) 4) 2) 1

def certAt (p h j : ℕ) : Bool :=
  (if p+1+j < 121 then Nat.gcd (p+1+j) 3628800 == 1 else Nat.gcd (p+1+j) F == 1) &&
    decide (2560000^2*((p+1+j)-p) + 2560000*(6931*h) < (6931*h)^2)

def good (p : ℕ) : Bool :=
  decide (2^(low (p^256)) ≤ p^256) && decide (185 ≤ low (p^256)) &&
    (List.range 40).any fun j => certAt p (low (p^256)) j

lemma mono_cert {d u v : ℕ} (huv : v ≤ u) (hv : 1280000 ≤ v)
    (h : 2560000^2*d + 2560000*v < v^2) : 2560000^2*d + 2560000*u < u^2 := by
  nlinarith [Nat.mul_le_mul huv huv, Nat.mul_le_mul_left 2560000 huv]

lemma good_sound {p : ℕ} (hp : 11 ≤ p) (hlt : p < 5393) (h : good p = true) :
    ∃ q : ℕ, p < q ∧ q.Prime ∧
      2560000^2*(q-p) + 2560000*(6931*(p^256).log2) < (6931*(p^256).log2)^2 := by
  simp only [good, certAt, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hpow, hbig⟩, j, hj, cop, cert⟩ := h
  have hne : p^256 ≠ 0 := pow_ne_zero _ (by omega)
  have hle : low (p^256) ≤ (p^256).log2 := (Nat.le_log2 hne).mpr hpow
  refine ⟨p+1+j, by omega, ?_, mono_cert (Nat.mul_le_mul_left 6931 hle) (by omega) cert⟩
  by_cases small : p+1+j < 121
  · rw [if_pos small, beq_iff_eq] at cop
    exact prime_of_gcd 10 (by omega) (by omega) (G_eq ▸ cop)
  · rw [if_neg small, beq_iff_eq] at cop
    exact prime_of_gcd 73 (by omega) (by omega) (F_eq ▸ cop)

set_option maxHeartbeats 0 in
theorem all_good : ∀ p < 5393, 11 ≤ p → good p = true := by
  have b0 : ∀ i < 500, good (11 + 500*0 + i) = true := by decide +kernel
  have b1 : ∀ i < 500, good (11 + 500*1 + i) = true := by decide +kernel
  have b2 : ∀ i < 500, good (11 + 500*2 + i) = true := by decide +kernel
  have b3 : ∀ i < 500, good (11 + 500*3 + i) = true := by decide +kernel
  have b4 : ∀ i < 500, good (11 + 500*4 + i) = true := by decide +kernel
  have b5 : ∀ i < 500, good (11 + 500*5 + i) = true := by decide +kernel
  have b6 : ∀ i < 500, good (11 + 500*6 + i) = true := by decide +kernel
  have b7 : ∀ i < 500, good (11 + 500*7 + i) = true := by decide +kernel
  have b8 : ∀ i < 500, good (11 + 500*8 + i) = true := by decide +kernel
  have b9 : ∀ i < 500, good (11 + 500*9 + i) = true := by decide +kernel
  have b10 : ∀ i < 500, good (11 + 500*10 + i) = true := by decide +kernel
  intro p hi lo
  have e : 11 + 500*((p-11)/500) + (p-11)%500 = p := by omega
  have hm : (p-11)%500 < 500 := Nat.mod_lt _ (by norm_num)
  have key : ∀ k < 11, ∀ i < 500, good (11 + 500*k + i) = true := by
    intro k hk
    interval_cases k
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
    · exact b7
    · exact b8
    · exact b9
    · exact b10
  have h := key ((p-11)/500) (by omega) ((p-11)%500) hm
  rwa [e] at h

end FiroozbakhtSmallCertificate

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3.H2 := by
  intro p lo hi _
  exact FiroozbakhtSmallCertificate.good_sound lo hi
    (FiroozbakhtSmallCertificate.all_good p hi lo)
