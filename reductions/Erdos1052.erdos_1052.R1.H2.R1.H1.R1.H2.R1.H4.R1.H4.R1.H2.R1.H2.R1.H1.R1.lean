import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! For a large prime p dividing the odd half of the exponent of 2, split
4^p + 1 into its two Aurifeuillean factors. In two residue classes one
factor is 2 modulo 3 and prime to 5. Its prime divisor q = 2 modulo 3
satisfies p ∣ q - 1 by the order of -4, hence exceeds the exceptional
prime. But 5 is the only simple prime supplying 3 in the balance equation. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    let t := padicValNat 2 n / 2
    let p := (if 3 ∣ t then t / 3 else t).minFac
    p % 8 = 1 → p ≤ B

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    let t := padicValNat 2 n / 2
    let p := (if 3 ∣ t then t / 3 else t).minFac
    p % 8 = 3 → p ≤ B

theorem factor_residues {f r : ℕ} (h : Nat.ModEq 15 f r)
    (h3 : r % 3 = 2) (h5 : r % 5 ≠ 0) : f % 3 = 2 ∧ ¬ 5 ∣ f := by
  have hmod3 : f % 3 = r % 3 := h.of_dvd (by decide : 3 ∣ 15)
  have hmod5 : f % 5 = r % 5 := h.of_dvd (by decide : 5 ∣ 15)
  exact ⟨hmod3.trans h3, fun hd => h5 (hmod5.symm.trans (Nat.mod_eq_zero_of_dvd hd))⟩

theorem bad_factor {p : ℕ} (hr : p % 8 = 5 ∨ p % 8 = 7) :
    ∃ f : ℕ, f ∣ 4 ^ p + 1 ∧ f % 3 = 2 ∧ ¬ 5 ∣ f := by
  let k := p / 8
  let x := 16 ^ k
  have hx : 0 < x := by dsimp [x]; positivity
  have hmod : x % 15 = 1 := by
    simpa [Nat.ModEq, x] using (show Nat.ModEq 15 16 1 by decide).pow k
  have hx2 : x ^ 2 % 15 = 1 := by
    exact (show Nat.ModEq 15 x 1 from hmod).pow 2
  rcases hr with h | h
  · have he : p = 8 * k + 5 := by dsimp [k]; omega
    have hpow : 4 ^ p = 1024 * x ^ 4 := by
      rw [he, pow_add, pow_mul]
      dsimp [x]
      rw [pow_right_comm (16 : ℕ) k 4]
      norm_num
      ring
    let f := 32 * x ^ 2 + 8 * x + 1
    have hle : 8 * x ≤ 32 * x ^ 2 + 1 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]
    have hrem := Nat.sub_add_cancel hle
    refine ⟨f, ⟨32 * x ^ 2 + 1 - 8 * x, ?_⟩, ?_⟩
    · rw [hpow]; dsimp [f]; nlinarith [congrArg (fun v : ℕ => (32*x^2 + 8*x + 1)*v) hrem]
    · have hf : Nat.ModEq 15 f 11 := by
        exact ((((Nat.ModEq.refl 32).mul (show Nat.ModEq 15 (x^2) 1 from hx2)).add
          ((Nat.ModEq.refl 8).mul (show Nat.ModEq 15 x 1 from hmod))).add (Nat.ModEq.refl 1) : Nat.ModEq 15 f 41) |>.trans (by decide)
      exact factor_residues hf (by decide) (by decide)
  · have he : p = 8 * k + 7 := by dsimp [k]; omega
    have hpow : 4 ^ p = 16384 * x ^ 4 := by
      rw [he, pow_add, pow_mul]
      dsimp [x]
      rw [pow_right_comm (16 : ℕ) k 4]
      norm_num
      ring
    let f := 128 * x ^ 2 + 1 - 16 * x
    have hle : 16 * x ≤ 128 * x ^ 2 + 1 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]
    have hf : f + 16 * x = 128 * x ^ 2 + 1 := Nat.sub_add_cancel hle
    refine ⟨f, ⟨128 * x ^ 2 + 1 + 16 * x, ?_⟩, ?_⟩
    · rw [hpow]; nlinarith [congrArg (fun v : ℕ => (128*x^2+1+16*x)*v) hf]
    · have h1 : Nat.ModEq 15 (f + 16 * x) 129 := by
        rw [hf]
        exact (((Nat.ModEq.refl 128).mul (show Nat.ModEq 15 (x^2) 1 from hx2)).add (Nat.ModEq.refl 1))
      have h2 : Nat.ModEq 15 (16*x) 16 := (Nat.ModEq.refl 16).mul (show Nat.ModEq 15 x 1 from hmod)
      have hres : Nat.ModEq 15 f 113 := h2.add_right_cancel h1
      exact factor_residues hres (by decide) (by decide)

theorem prime_index_lt {p q : ℕ} (hp : p.Prime) (ho : Odd p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hd : q ∣ 4 ^ p + 1) : p < q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have h := (ZMod.natCast_eq_zero_iff (4 ^ p + 1) q).mpr hd
  push_cast at h
  have hn : (-4 : ZMod q) ≠ 1 := by
    intro he
    have hz : ((5 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -he
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 q).mp hz))
  have he : orderOf (-4 : ZMod q) = p := orderOf_eq_prime (by rw [ho.neg_pow]; linear_combination -h) hn
  have hnz : (-4 : ZMod q) ≠ 0 := by
    intro hz
    have hz' : ((4 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -hz
    have hd4 := (ZMod.natCast_eq_zero_iff 4 q).mp hz'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow (show q ∣ 2^2 from hd4)))
  have hd' := ZMod.orderOf_dvd_card_sub_one hnz
  rw [he] at hd'
  have := hq.two_le
  have := Nat.le_of_dvd (by omega : 0 < q - 1) hd'
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 823 (max B C), ?_⟩
  intro n h z hz hl hS he h20 h28 hm
  let m := padicValNat 2 n
  let u := if 3 ∣ m / 2 then m / 2 / 3 else m / 2
  let p := u.minFac
  change p ≤ _
  by_cases hsmall : p ≤ 823
  · exact hsmall.trans (le_max_left ..)
  have hprime : p.Prime := Nat.minFac_prime (by intro hu; simp [p, hu] at hsmall)
  have hodd := hprime.odd_of_ne_two (by omega)
  have hpd : p ∣ m / 2 := by
    apply (Nat.minFac_dvd u).trans
    dsimp [u]
    split
    · exact Nat.div_dvd_of_dvd ‹3 ∣ m / 2›
    · exact dvd_refl _
  by_cases h1 : p % 8 = 1
  · exact (hB n h z hz hl hS he h20 h28 hm h1).trans ((le_max_left B C).trans (le_max_right ..))
  by_cases h3 : p % 8 = 3
  · exact (hC n h z hz hl hS he h20 h28 hm h3).trans ((le_max_right B C).trans (le_max_right ..))
  have hpar := Nat.odd_iff.mp hodd
  obtain ⟨f, hfd, hf3, hf5⟩ := bad_factor (p := p) (by omega)
  obtain ⟨q, hq, hqf, hq3⟩ := exists_prime_mod3 f hf3
  have hqd := hqf.trans hfd
  have hq2 : q ≠ 2 := by
    intro heq
    subst q
    have h4 : 2 ∣ 4 ^ p := dvd_pow (by decide) hprime.ne_zero
    omega
  have hq5 : q ≠ 5 := by rintro rfl; exact hf5 hqf
  have hpq := prime_index_lt hprime hodd hq hq2 hq5 hqd
  have hzrange : 7 ≤ z ∧ z < 823 := by
    rcases hl with ha | ha
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha; omega
    · omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, root, _⟩ := facts hP hK E
  have hmem := root q hq hq2 (by simpa using (show q ≠ z by omega)) (hqd.trans (odd_half_divisor hm hpd))
  have heq := (setup5 hP hz hzrange.1 E hm).2.2.2 q hmem (by omega)
  exact (hq5 heq).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
