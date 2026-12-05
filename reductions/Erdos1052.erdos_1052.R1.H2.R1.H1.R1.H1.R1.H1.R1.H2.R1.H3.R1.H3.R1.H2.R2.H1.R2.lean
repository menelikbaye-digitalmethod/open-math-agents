import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R2.H1.R2
-- Credit: @gdinsdale

/-! The two tasks concern only the odd successor factor at a prime index or
a prime-power index. Divisibility of indices transfers both local tests.
Only finitely many prime divisors and bounded valuations can then survive. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R2

private theorem modular_divisor {q d : ℕ} (h : (2 : ZMod q)^d + 1 = 0) :
    q ∣ 2^d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  exact h

-- A Lucas certificate using base 3 and the complete factorization of p − 1.
private theorem fastPowEq {M : Type*} [Monoid M] (a : M) (k : ℕ) : a ^ k = npowBinRec k a := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime165768537521 : Nat.Prime 165768537521 := by
  apply lucas_primality _ (3 : ZMod 165768537521)
  · rw [fastPowEq]; decide +kernel
  · intro q hq hdiv
    have hprod : q ∣ 2*2*2*2*5*47*2887*15271 := hdiv
    simp only [Nat.Prime.dvd_mul hq] at hprod
    have eq2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp
    have eq5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp
    have eq47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp
    have eq2887 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2887)).mp
    have eq15271 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 15271)).mp
    have : q = 2 ∨ q = 5 ∨ q = 47 ∨ q = 2887 ∨ q = 15271 := by tauto
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rw [fastPowEq] <;> decide +kernel
private theorem weight_dvd {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : a ∣ b) : w a ≤ w b := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ≠ 0 := fun h => by simp [h] at hb
  rw [mul a k ha hk]
  omega

-- The large prime factor of 2^47 + 1 has 3 · 499 dividing its successor.
private theorem weight47 {w : ℕ → ℕ} (h3 : w 3 = 1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) : 6 ≤ w (2^47+1) := by
  have h5 := step 5 (by norm_num) (by decide)
  have h6 := weight_dvd mul (a := 3) (b := 6) (by decide) (by decide) (by decide)
  have h25 := mul 5 5 (by decide) (by decide)
  have h125 := mul 25 5 (by decide) (by decide)
  have h499 := step 499 (by norm_num) (by decide)
  have h500 := weight_dvd mul (a := 125) (b := 500) (by decide) (by decide) (by decide)
  have h1497 := mul 3 499 (by decide) (by decide)
  have hbig := step 165768537521 prime165768537521 (by decide)
  have hbigSucc := weight_dvd mul (a := 1497) (b := 165768537522) (by decide) (by decide) (by decide)
  have h71 := step 71 (by norm_num) (by decide)
  have h72 := weight_dvd mul (a := 3) (b := 72) (by decide) (by decide) (by decide)
  have h283 := step 283 (by norm_num) (by decide)
  have h284 := weight_dvd mul (a := 71) (b := 284) (by decide) (by decide) (by decide)
  have h849 := mul 3 283 (by decide) (by decide)
  have hprod := mul 849 165768537521 (by decide) (by decide)
  norm_num1 at *
  omega

-- The factors 3, 467 and 27961 of 2^233 + 1 contribute at least 1, 2 and 2.
private theorem weight233 {w : ℕ → ℕ}
    (h3 : w 3 = 1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) : 5 ≤ w (2^233+1) := by
  have h11 := step 11 (by norm_num) (by decide)
  have h41 := step 41 (by norm_num) (by decide)
  have h467 := step 467 (by norm_num) (by decide)
  have h27961 := step 27961 (by norm_num) (by decide)
  have h9 := mul 3 3 (by decide) (by decide)
  have h12 := weight_dvd mul (a := 3) (b := 12) (by decide) (by decide) (by decide)
  have h42 := weight_dvd mul (a := 3) (b := 42) (by decide) (by decide) (by decide)
  have h468 := weight_dvd mul (a := 9) (b := 468) (by decide) (by decide) (by decide)
  have h451 := mul 11 41 (by decide) (by decide)
  have h27962 := weight_dvd mul (a := 451) (b := 27962) (by decide) (by decide) (by decide)
  have hfirst := mul 3 467 (by decide) (by decide)
  have hprod := mul (3*467) 27961 (by decide) (by decide)
  have hdiv := weight_dvd mul (a := 3*467*27961) (b := 2^233+1) (by decide) (by decide) (by decide)
  norm_num1 at h11 h41 h467 h27961 h9 h451 hfirst hprod hdiv ⊢
  omega

-- In the d = 233 budget, 1103 contributes once more through the cofactor.
private theorem weight_excludes29 {t : ℕ} {w : ℕ → ℕ} (ht : 0 < t)
    (h3 : w 3 = 1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1))
    (cap : ∀ d u : ℕ, 2^t-1 = d*u →
      w (2^d+1) + (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5) : ¬ 29 ∣ t := by
  intro h
  let den : ℕ := 233 * 1103
  have hres : 2^t % den = 1 := by
    clear ht cap
    obtain ⟨k, rfl⟩ := h
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]; decide
  have hd : den ∣ 2 ^ t - 1 := by dsimp [den] at hres ⊢; omega
  obtain ⟨m, hm⟩ := hd
  let u := 1103 * m
  have heq : 2^t-1 = 233 * u := by rw [hm]; exact Nat.mul_assoc 233 1103 m
  have hpow : 1 < (2 : ℕ)^t := Nat.one_lt_pow ht.ne' (by decide)
  have hu : u ≠ 0 := by intro hu; simp [hu] at heq; omega
  have hmem : 1103 ∈ u.primeFactorsList := (Nat.mem_primeFactorsList_iff_dvd hu (by norm_num)).mpr (dvd_mul_right _ _)
  have hf : 1103 ∈ u.primeFactorsList.filter (fun r => r%3 ≠ 1) := List.mem_filter.mpr ⟨hmem, by decide⟩
  have hl := List.length_pos_of_mem hf
  have bound := cap 233 u heq
  have low := weight233 h3 mul step
  omega

-- The prime 10435643 divides 2^511 + 1. Its successor contains 3² · 227 · 1277.
set_option maxRecDepth 8000 in
private theorem weight511 {w : ℕ → ℕ}
    (h3 : w 3 = 1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) : 6 ≤ w (2^511+1) := by
  have hs5 := step 5 (by norm_num) (by decide)
  have hd5 := weight_dvd mul (a := 3) (b := 6) (by decide) (by decide) (by decide)
  have hs19 := step 19 (by norm_num) (by decide)
  have hd19 := weight_dvd mul (a := 5) (b := 20) (by decide) (by decide) (by decide)
  have hs227 := step 227 (by norm_num) (by decide)
  have hm227_57 := mul 3 19 (by decide) (by decide)
  have hd227 := weight_dvd mul (a := 57) (b := 228) (by decide) (by decide) (by decide)
  have hs1277 := step 1277 (by norm_num) (by decide)
  have hm1277_9 := mul 3 3 (by decide) (by decide)
  have hd1277 := weight_dvd mul (a := 9) (b := 1278) (by decide) (by decide) (by decide)
  have hs10435643 := step 10435643 (by norm_num) (by decide)
  have hm10435643_9 := mul 3 3 (by decide) (by decide)
  have hm10435643_2043 := mul 9 227 (by decide) (by decide)
  have hm10435643_2608911 := mul 2043 1277 (by decide) (by decide)
  have hd10435643 := weight_dvd mul (a := 2608911) (b := 10435644) (by decide) (by decide) (by decide)
  have hd0 := weight_dvd mul (a := 10435643) (b := (2^511+1)) (by decide) (Nat.succ_ne_zero _) (modular_divisor (by reduce_mod_char))
  norm_num1 at *
  omega

-- The factors 3, 1579 and 92051 of 2^263 + 1 contribute at least 1, 2 and 3.
set_option maxRecDepth 8000 in
private theorem weight263 {w : ℕ → ℕ}
    (h3 : w 3 = 1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) : 6 ≤ w (2^263+1) := by
  have hs5 := step 5 (by norm_num) (by decide)
  have hd5 := weight_dvd mul (a := 3) (b := 6) (by decide) (by decide) (by decide)
  have hs79 := step 79 (by norm_num) (by decide)
  have hd79 := weight_dvd mul (a := 5) (b := 80) (by decide) (by decide) (by decide)
  have hs1579 := step 1579 (by norm_num) (by decide)
  have hm1579_395 := mul 5 79 (by decide) (by decide)
  have hd1579 := weight_dvd mul (a := 395) (b := 1580) (by decide) (by decide) (by decide)
  have hs1279 := step 1279 (by norm_num) (by decide)
  have hd1279 := weight_dvd mul (a := 5) (b := 1280) (by decide) (by decide) (by decide)
  have hs2557 := step 2557 (by norm_num) (by decide)
  have hd2557 := weight_dvd mul (a := 1279) (b := 2558) (by decide) (by decide) (by decide)
  have hs92051 := step 92051 (by norm_num) (by decide)
  have hm92051_9 := mul 3 3 (by decide) (by decide)
  have hm92051_23013 := mul 9 2557 (by decide) (by decide)
  have hd92051 := weight_dvd mul (a := 23013) (b := 92052) (by decide) (by decide) (by decide)
  have hm0_4737 := mul 3 1579 (by decide) (by decide)
  have hm0_436045587 := mul 4737 92051 (by decide) (by decide)
  have hd0 := weight_dvd mul (a := 436045587) (b := (2^263+1)) (by decide) (Nat.succ_ne_zero _) (modular_divisor (by reduce_mod_char))
  norm_num1 at *
  omega

private theorem obstruction {k d t : ℕ} {w : ℕ → ℕ} (hd : 1 < d)
    (hres : 2^k % d = 1) (hlower : 6 ≤ w (2^d+1))
    (cap : ∀ i u : ℕ, 2^t-1 = i*u →
      w (2^i+1) + (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5) : ¬ k ∣ t := by
  intro h
  have res : 2^t % d = 1 := by
    clear cap
    obtain ⟨j, rfl⟩ := h
    induction j with
    | zero => simpa using Nat.mod_eq_of_lt hd
    | succ j ih => rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hres, Nat.one_mul, Nat.mod_eq_of_lt hd]
  have hsub : d ∣ 2^t - 1 := by
    refine ⟨2^t / d, ?_⟩
    have := Nat.mod_add_div (2^t) d
    omega
  obtain ⟨u, hu⟩ := hsub
  have := cap d u hu
  omega

theorem fermat_weight_exclusions (t : ℕ) (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ)
    (ht : 33 ≤ t)
    (hweight : ∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2 = a ∧ w 3 = b ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)+g p))
    (cap : ∀ d u : ℕ, 2^t-1 = d*u →
      (weight 0 1 (fun _ => 0)) (2^d+1) +
        (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5) :
    (¬ 9 ∣ t) ∧ (¬ 23 ∣ t) ∧ (¬ 29 ∣ t) ∧ (¬ 131 ∣ t) := by
  let w := weight 0 1 (fun _ => 0)
  obtain ⟨_, h3, mul, hstep⟩ := hweight 0 1 (fun _ => 0)
  have step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1) := by simpa [w] using hstep
  exact ⟨obstruction (d := 511) (by decide) (by decide) (weight511 h3 mul step) cap,
    obstruction (d := 47) (by decide) (by decide) (weight47 h3 mul step) cap,
    weight_excludes29 (by omega) h3 mul step cap,
    obstruction (d := 263) (by decide) (by decide) (weight263 h3 mul step) cap⟩

private theorem factor_of_fermat_succ {t k d p : ℕ} (ht : 0 < t) (hk : k ∣ t)
    (hd : d ∣ 2^k - 1) (hp : p ∣ 2^d + 1) : p ∣ (2^2^t+1)+1 := by
  let e := 2^t - 1
  have he : e + 1 = 2^t := Nat.sub_add_cancel (Nat.two_pow_pos t)
  have heOdd : Odd e := by
    have heven := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide, ht.ne'⟩ : Even (2^t))
    rw [Nat.odd_iff]
    omega
  obtain ⟨c,hc⟩ := hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hk)
  have hec : e = d*c := hc
  rw [hec] at heOdd
  have hcOdd := (Nat.odd_mul.mp heOdd).2
  have hdiv : p ∣ 2^e+1 := by
    apply hp.trans
    simpa [hec, pow_mul] using (hcOdd.nat_add_dvd_pow_add_pow (2^d) 1)
  have hfinal : (2^2^t+1)+1 = (2^e+1)*2 := by
    rw [←he, pow_succ]
    omega
  exact hfinal ▸ dvd_mul_of_dvd_left hdiv 2

private theorem indicator_pair {r p q s : ℕ} {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y)
    (step : ∀ x : ℕ, x.Prime → 3<x → w x = w (x+1)+(if r=x then 1 else 0))
    (hp : p.Prime) (hq : q ≠ 0) (hs : s ≠ 0) (hbig : 3 < p)
    (hd : q*s ∣ p+1) (h₁ : 1 ≤ w q) (h₂ : 1 ≤ w s) : 2 ≤ w p := by
  have h := weight_dvd mul (Nat.mul_ne_zero hq hs) (Nat.succ_ne_zero _) hd
  rw [mul q s hq hs] at h
  simp only [Nat.succ_eq_add_one] at h
  have h' := step p hp hbig
  omega

private theorem indicator_step {r p q : ℕ} {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y)
    (step : ∀ x : ℕ, x.Prime → 3<x → w x = w (x+1)+(if r=x then 1 else 0))
    (hp : p.Prime) (hbig : 3<p) (hq : q ≠ 0) (hd : q ∣ p+1) : w q ≤ w p := by
  have h := weight_dvd mul hq (Nat.succ_ne_zero _) hd
  simp only [Nat.succ_eq_add_one] at h
  have h' := step p hp hbig
  omega
private theorem repeated17 {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y)
    (step : ∀ x : ℕ, x.Prime → 3<x → w x = w (x+1)+(if 29=x then 1 else 0)) :
    2 ≤ w 2883563 := by
  have self : 1 ≤ w 29 := by
    have h : w 29 = w 30 + 1 := step 29 (by norm_num) (by decide)
    omega
  have once173 := self.trans (indicator_step mul step (p:=173) (q:=29) (by norm_num) (by decide) (by decide) (by decide))
  have once463 := self.trans (indicator_step mul step (p:=463) (q:=29) (by norm_num) (by decide) (by decide) (by decide))
  have double2883563 := indicator_pair mul step (p:=2883563) (q:=173) (s:=463) (by norm_num) (by decide) (by decide) (by decide) (by decide) once173 once463
  exact double2883563

private theorem repeated47 {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y)
    (step : ∀ x : ℕ, x.Prime → 3<x → w x = w (x+1)+(if 13=x then 1 else 0)) :
    2 ≤ w 153443 := by
  have self : 1 ≤ w 13 := by
    have h : w 13 = w 14 + 1 := step 13 (by norm_num) (by decide)
    omega
  have double337 := indicator_pair mul step (p:=337) (q:=13) (s:=13) (by norm_num) (by decide) (by decide) (by decide) (by decide) self self
  have double673 := double337.trans (indicator_step mul step (p:=673) (q:=337) (by norm_num) (by decide) (by decide) (by decide))
  have double153443 := double673.trans (indicator_step mul step (p:=153443) (q:=673) (by norm_num) (by decide) (by decide) (by decide))
  exact double153443

private theorem repeated53 {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y)
    (step : ∀ x : ℕ, x.Prime → 3<x → w x = w (x+1)+(if 5=x then 1 else 0)) :
    2 ≤ w 7442371 := by
  have self : 1 ≤ w 5 := by
    have h : w 5 = w 6 + 1 := step 5 (by norm_num) (by decide)
    omega
  have once29 := self.trans (indicator_step mul step (p:=29) (q:=5) (by norm_num) (by decide) (by decide) (by decide))
  have double2029 := indicator_pair mul step (p:=2029) (q:=5) (s:=29) (by norm_num) (by decide) (by decide) (by decide) (by decide) self once29
  have double7442371 := double2029.trans (indicator_step mul step (p:=7442371) (q:=2029) (by norm_num) (by decide) (by decide) (by decide))
  exact double7442371

private theorem repeated73 {w : ℕ → ℕ}
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x+w y)
    (step : ∀ x : ℕ, x.Prime → 3<x → w x = w (x+1)+(if 7=x then 1 else 0)) :
    2 ≤ w 3740281 := by
  have self : 1 ≤ w 7 := by
    have h : w 7 = w 8 + 1 := step 7 (by norm_num) (by decide)
    omega
  have once13 := self.trans (indicator_step mul step (p:=13) (q:=7) (by norm_num) (by decide) (by decide) (by decide))
  have double3740281 := indicator_pair mul step (p:=3740281) (q:=7) (s:=13) (by norm_num) (by decide) (by decide) (by decide) (by decide) self once13
  exact double3740281


private theorem fermat_large {t : ℕ} (ht : 33 ≤ t) : 3 < 2^2^t+1 := by
  have h2 : 1 < (2:ℕ)^t := Nat.one_lt_pow (by omega) (by decide)
  have h4 := Nat.pow_lt_pow_right (by decide : 1 < 2) h2
  omega

private theorem collision {t k d p r : ℕ} (ht : 33 ≤ t)
    (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ)
    (hw : ∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2=a ∧ w 3=b ∧ (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) ∧
      (∀ x : ℕ, x.Prime → 3<x → w x=w (x+1)+g x))
    (cap : ∀ r : ℕ, weight 0 0 (fun x => if r=x then 1 else 0) (2^2^t+1) ≤
      if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1)
    (prime : Nat.Prime (2^2^t+1)) (ppos : p ≠ 0) (hkd : d ∣ 2^k-1)
    (hdp : p ∣ 2^d+1)
    (lower : ∀ (w : ℕ → ℕ),
      (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) →
      (∀ x : ℕ, x.Prime → 3<x → w x = w (x+1)+(if r=x then 1 else 0)) → 2 ≤ w p) :
    ¬ k ∣ t := by
  intro hk
  let g := fun x : ℕ => if r=x then 1 else 0
  obtain ⟨_,_,mul,step⟩ := hw 0 0 g
  have lo := lower _ mul step
  have div := factor_of_fermat_succ (by omega : 0<t) hk hkd hdp
  have h := weight_dvd mul ppos (Nat.succ_ne_zero _) div
  simp only [Nat.succ_eq_add_one] at h
  have hs := step _ prime (fermat_large ht)
  have hc := cap r
  change weight 0 0 g (2^2^t+1) ≤ _ at hc
  split at hc <;> omega

/-- Bound the large prime levels passing both local tests. -/
def H1 : Prop := ∃ B : ℕ, ∀ (p : ℕ) (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ), p.Prime → 158 < p →
    (∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2=a ∧ w 3=b ∧ (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) ∧
      (∀ q : ℕ, q.Prime → 3<q → w q=w (q+1)+g q)) →
    ((∀ r : ℕ, weight 0 0 (fun q => if r=q then 1 else 0) (2^(2^p-1)+1) ≤
      if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) ∧
    (∀ d u : ℕ, 2^p-1 = d*u →
      weight 0 1 (fun _ => 0) (2^d+1) +
        (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5)) → p ≤ B

/-- For each remaining prime separately, find one obstructed power. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ∉ ([2,3,5,7,11,17,23,29,47,53,73,131,151] : List ℕ) →
    ∃ e : ℕ, ∀ (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ), (∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2=a ∧ w 3=b ∧ (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) ∧
      (∀ q : ℕ, q.Prime → 3<q → w q=w (q+1)+g q)) →
    ¬ ((∀ r : ℕ, weight 0 0 (fun q => if r=q then 1 else 0) (2^(2^(p^e)-1)+1) ≤
      if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) ∧
    (∀ d u : ℕ, 2^(p^e)-1 = d*u →
      weight 0 1 (fun _ => 0) (2^d+1) +
        (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2.H1 := by
  classical
  intro ⟨B, prime_bound⟩ power_obstruction
  let exceptional : List ℕ := [2,3,5,7,11,17,23,29,47,53,73,131,151]
  choose e he using fun p : {p : ℕ // p.Prime ∧ p ∉ exceptional} =>
    power_obstruction p p.2.1 p.2.2
  let E (p : ℕ) := if h : p.Prime ∧ p ∉ exceptional then e ⟨p,h⟩ else 3
  let S := (Finset.range (max 158 B + 1)).filter Nat.Prime
  let A := ∏ p ∈ S, p ^ E p
  refine ⟨A, ?_⟩
  intro t weight ht hw
  dsimp only
  intro _binary _ternary visits prime prior budget
  have inherited (k : ℕ) (hk : k ∣ t) : (∀ r : ℕ, weight 0 0 (fun q => if r=q then 1 else 0) (2^(2^k-1)+1) ≤
      if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) ∧
    (∀ d u : ℕ, 2^k-1 = d*u →
      weight 0 1 (fun _ => 0) (2^d+1) +
        (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5) := by
    constructor
    · intro r
      let g := fun q : ℕ => if r=q then 1 else 0
      obtain ⟨_,_,mul,step⟩ := hw 0 0 g
      have hd := factor_of_fermat_succ (t:=t) (k:=k) (d:=2^k-1) (p:=2^(2^k-1)+1)
        (by omega) hk dvd_rfl dvd_rfl
      have hle := weight_dvd mul (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hd
      have hs := step _ prime (fermat_large ht)
      exact hle.trans ((show weight 0 0 g ((2^2^t+1)+1) ≤ weight 0 0 g (2^2^t+1) by omega).trans (visits r))
    · intro d u hdu
      obtain ⟨c,hc⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 hk
      have heq : 2^t-1 = d*(u*c) := by rw [hc,hdu,Nat.mul_assoc]
      have hp : 1 < (2:ℕ)^t := Nat.one_lt_pow (by omega) (by decide)
      have hn : u*c ≠ 0 := by intro h; rw [h,Nat.mul_zero] at heq; omega
      have hsub := Nat.primeFactorsList_sublist_of_dvd (dvd_mul_right u c) hn
      have hlen := (hsub.filter (fun r => decide (r%3 ≠ 1))).length_le
      have hb := budget d (u*c) heq
      omega
  obtain ⟨h9,h23,h29,h131⟩ := fermat_weight_exclusions t weight ht hw budget
  have h17 := collision ht weight hw visits prime (p:=2883563) (k:=17) (d:=131071) (by decide)
    (by decide) (modular_divisor (by reduce_mod_char)) (fun _ => repeated17)
  have h47 := collision ht weight hw visits prime (p:=153443) (k:=47) (d:=4513) (by decide)
    (by decide) (modular_divisor (by reduce_mod_char)) (fun _ => repeated47)
  have h53 := collision ht weight hw visits prime (p:=7442371) (k:=53) (d:=6361) (by decide)
    (by decide) (modular_divisor (by reduce_mod_char)) (fun _ => repeated53)
  have h73 := collision ht weight hw visits prime (p:=3740281) (k:=73) (d:=439) (by decide)
    (by decide) (modular_divisor (by reduce_mod_char)) (fun _ => repeated73)
  have obstructed (p : ℕ) (hp : p.Prime) : ¬ p^E p ∣ t := by
    by_cases h : p ∈ exceptional
    · have hE : E p = 3 := dif_neg (by tauto)
      rw [hE]
      intro hpow
      have hd : p ∣ t := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) hpow
      simp only [exceptional, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prior 8 (by decide) hpow
      · exact h9 ((by decide : 9 ∣ 3^3).trans hpow)
      · exact prior 5 (by decide) hd
      · exact prior 7 (by decide) hd
      · exact prior 11 (by decide) hd
      · exact h17 hd
      · exact h23 hd
      · exact h29 hd
      · exact h47 hd
      · exact h53 hd
      · exact h73 hd
      · exact h131 hd
      · exact prior 151 (by decide) hd
    · have hE : E p = e ⟨p, hp, h⟩ := dif_pos ⟨hp,h⟩
      rw [hE]
      exact fun hd => he ⟨p,hp,h⟩ weight hw (inherited _ hd)
  have hA : 0 < A := Finset.prod_pos fun p h => pow_pos (Finset.mem_filter.mp h).2.pos _
  apply Nat.le_of_dvd hA
  apply (Nat.dvd_iff_prime_pow_dvd_dvd A t).mpr
  intro p j hp hj
  cases j with
  | zero => simp
  | succ j =>
    have hpt := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero _)) hj
    have bound : p ≤ max 158 B := by
      by_cases h : 158 < p
      · exact (prime_bound p weight hp h hw (inherited p hpt)).trans (le_max_right _ _)
      · exact (Nat.le_of_not_gt h).trans (le_max_left _ _)
    have hm : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
    have hje : j+1 ≤ E p := by
      by_contra! h
      exact obstructed p hp ((pow_dvd_pow p (by omega)).trans hj)
    exact (pow_dvd_pow p hje).trans (Finset.dvd_prod_of_mem (fun q => q^E q) hm)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R2
