import OMAReductions.R_oeis_a358208_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.FieldTheory.Finite.Basic

/-!
For OEIS A358208, the summatory aliquot sum S has arbitrarily late zeros
modulo 2, 3, and 5. Modulo 2 use any large prime. Modulo 3 use two steps
next to a power of 13. Modulo 5 use a block around a power of 1481: the
four neighbors have fixed prime-power valuations, making their ordinary
divisor sums vanish modulo 5. Consequently every positive multiple of
2, 3, or 5 occurs in the original greedy sequence.
-/
namespace OMA.A358208Small
open OMA.S_oeis_a358208 ArithmeticFunction

lemma total_step (n : ℕ) : aliquotTotal (n+1) + (n+1) = aliquotTotal n + sigma 1 (n+1) := by
  have hset : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext k; simp; omega
  rw [aliquotTotal,hset,Finset.sum_insert (by simp),sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,aliquotTotal]
  omega

lemma recurrence_two (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ 2 ∣ aliquotTotal n := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (B+2)
  have hstep := total_step (q-1)
  have he : q-1+1=q := by omega
  rw [he,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,hp.properDivisors] at hstep
  simp only [Finset.sum_singleton] at hstep
  by_cases h : 2 ∣ aliquotTotal q
  · exact ⟨q,by omega,h⟩
  · exact ⟨q-1,by omega,by omega⟩

lemma sigma_geometric_mod {q p : ℕ} (hq : q.Prime) (h : q ≡ 1 [MOD p]) (e : ℕ) :
    sigma 1 (q^e) ≡ e+1 [MOD p] := by
  rw [sigma_one_apply_prime_pow hq]
  induction e with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    simpa only [one_pow] using ih.add (h.pow (e+1))

lemma sigma_dvd_of_exact_power {p r e y : ℕ} (hr : r.Prime) (hd : r^e ∣ y)
    (hn : ¬ r^(e+1) ∣ y) (hs : p ∣ sigma 1 (r^e)) : p ∣ sigma 1 y := by
  obtain ⟨c,rfl⟩ := hd
  have hnd : ¬r ∣ c := by
    intro h
    obtain ⟨v,rfl⟩ := h
    exact hn ⟨v,by rw [pow_succ,Nat.mul_assoc]⟩
  have hc : (r^e).Coprime c := (hr.coprime_iff_not_dvd.mpr hnd).pow_left e
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact dvd_mul_of_dvd_left hs _

lemma power_lift {q m L : ℕ} (hc : q.Coprime m) (hd : m.totient ∣ L) (u : ℕ) :
    q^(1+L*u) ≡ q [MOD m] := by
  obtain ⟨v,rfl⟩ := hd
  have h := (Nat.ModEq.pow_totient hc).pow (v*u)
  rw [←pow_mul,one_pow] at h
  simpa [pow_add,Nat.mul_assoc] using (Nat.ModEq.refl q).mul h

lemma recurrence_three (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ 3 ∣ aliquotTotal n := by
  let e := 3*(B+1)+1
  let x := 13^e
  have hxB : B+1 ≤ x := by
    have h : e < 13^e := Nat.lt_pow_self (by decide)
    dsimp [x,e] at *;omega
  have hx3 : x % 3 = 1 := by
    have h := (show 13 ≡ 1 [MOD 3] by decide).pow e
    simpa [x,Nat.ModEq] using h
  have hx4 : x % 4 = 1 := by
    have h := (show 13 ≡ 1 [MOD 4] by decide).pow e
    simpa [x,Nat.ModEq] using h
  have hsx : sigma 1 x % 3 = 2 := by
    have h := sigma_geometric_mod (by decide : Nat.Prime 13) (by decide : 13 ≡ 1 [MOD 3]) e
    change sigma 1 x % 3 = (e+1)%3 at h
    dsimp [e] at h;omega
  have hsy : 3 ∣ sigma 1 (x+1) := by
    apply sigma_dvd_of_exact_power (r:=2) (e:=1) (by decide)
    · norm_num;omega
    · norm_num;omega
    · rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 2)]; decide
  have h0 := total_step (x-1)
  rw [show x-1+1=x from by omega] at h0
  have h1 := total_step x
  by_cases h : 3 ∣ aliquotTotal (x-1)
  · exact ⟨x-1,by omega,h⟩
  by_cases h' : 3 ∣ aliquotTotal x
  · exact ⟨x,by omega,h'⟩
  exact ⟨x+1,by omega,by omega⟩

/-- If the ordinary divisor sums vanish modulo five at the four neighboring
indices, the exceptional power contributes the missing residue class. -/
lemma five_block (t : ℕ) (ht : t % 5 = 2)
    (h1 : 5 ∣ sigma 1 (t+1)) (h2 : 5 ∣ sigma 1 (t+2)) (h3 : 5 ∣ sigma 1 (t+3))
    (h4 : sigma 1 (t+4) % 5 = 4) (h5 : 5 ∣ sigma 1 (t+5)) :
    ∃ n : ℕ, t ≤ n ∧ 5 ∣ aliquotTotal n := by
  have r1 := total_step t
  have r2 := total_step (t+1)
  have r3 := total_step (t+2)
  have r4 := total_step (t+3)
  have r5 := total_step (t+4)
  norm_num [Nat.add_assoc] at r2 r3 r4 r5
  by_cases c0 : 5 ∣ aliquotTotal t
  · exact ⟨t,le_rfl,c0⟩
  by_cases c1 : 5 ∣ aliquotTotal (t+1)
  · exact ⟨t+1,by omega,c1⟩
  by_cases c2 : 5 ∣ aliquotTotal (t+2)
  · exact ⟨t+2,by omega,c2⟩
  by_cases c4 : 5 ∣ aliquotTotal (t+4)
  · exact ⟨t+4,by omega,c4⟩
  exact ⟨t+5,by omega,by omega⟩


lemma force_sigma {y v p r e : ℕ} (hr : r.Prime) (h : y ≡ v [MOD r^(e+1)])
    (hv : r^e ∣ v) (hnv : ¬ r^(e+1) ∣ v) (hs : p ∣ sigma 1 (r^e)) : p ∣ sigma 1 y := by
  apply sigma_dvd_of_exact_power hr ?_ ?_ hs
  · exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.of_dvd (pow_dvd_pow r (by omega : e ≤ e+1)) h).trans (Nat.modEq_zero_iff_dvd.mpr hv))
  · intro hy
    exact hnv (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hy)))

lemma neighbor739 {t : ℕ} (h : t+4 ≡ 1481 [MOD 739^2]) : 5 ∣ sigma 1 (t+1) := by
  refine force_sigma (r:=739) (e:=1) (v:=1478) (by norm_num) ?_ (by decide) (by decide) ?_
  · rw [show t+1=(t+4)-3 by omega]
    exact Nat.ModEq.sub_right (by omega : 3 ≤ t+4) (by decide : 3 ≤ 1481) h
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 739)];decide

lemma neighbor29 {t : ℕ} (h : t+4 ≡ 1481 [MOD 29^2]) : 5 ∣ sigma 1 (t+2) := by
  refine force_sigma (r:=29) (e:=1) (v:=1479) (by norm_num) ?_ (by decide) (by decide) ?_
  · rw [show t+2=(t+4)-2 by omega]
    exact Nat.ModEq.sub_right (by omega : 2 ≤ t+4) (by decide : 2 ≤ 1481) h
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29)];decide

lemma neighbor2 {t : ℕ} (h : t+4 ≡ 1481 [MOD 2^4]) : 5 ∣ sigma 1 (t+3) := by
  refine force_sigma (r:=2) (e:=3) (v:=1480) (by norm_num) ?_ (by decide) (by decide) ?_
  · rw [show t+3=(t+4)-1 by omega]
    exact Nat.ModEq.sub_right (by omega : 1 ≤ t+4) (by decide : 1 ≤ 1481) h
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)];decide

lemma neighbor19 {t : ℕ} (h : t+4 ≡ 1481 [MOD 19^2]) : 5 ∣ sigma 1 (t+5) := by
  refine force_sigma (r:=19) (e:=1) (v:=1482) (by norm_num) ?_ (by decide) (by decide) ?_
  · exact h.add (Nat.ModEq.refl 1)
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)];decide

/-- 1481 is prime. The neighbors of a suitable power share the exact local
prime-power valuations of 1478, 1479, 1480 and 1482 at 739, 29, 2 and 19.
The period is a common multiple of their four totients and is 1 mod 5. -/
lemma recurrence_five (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ 5 ∣ aliquotTotal n := by
  let L : ℕ := 8414153496
  let u : ℕ := 2+5*B
  let e : ℕ := 1+L*u
  let x : ℕ := 1481^e
  have hxB : B+4 ≤ x := by
    have hx : e < 1481^e := Nat.lt_pow_self (by decide)
    change e < x at hx
    have hBe : B+4 ≤ e := by dsimp [e,L,u];omega
    omega
  let t := x-4
  have htx : t+4=x := by dsimp [t];omega
  have hx5 : x % 5 = 1 := by
    have h := (show 1481 ≡ 1 [MOD 5] by decide).pow e
    simpa [x,Nat.ModEq] using h
  have he5 : (e+1)%5=4 := by dsimp [e,L,u];omega
  have hcenter : sigma 1 (t+4) % 5 = 4 := by
    rw [htx]
    have h := sigma_geometric_mod (by norm_num : Nat.Prime 1481) (by decide : 1481 ≡ 1 [MOD 5]) e
    exact (show sigma 1 x % 5 = (e+1)%5 from h).trans he5
  have lift (m : ℕ) (hc : Nat.Coprime 1481 m) (hd : m.totient ∣ L) : t+4 ≡ 1481 [MOD m] := by
    rw [htx]
    exact power_lift (q:=1481) (m:=m) (L:=L) hc hd u
  have hm739 := lift (739^2) (by decide) (by rw [Nat.totient_prime_pow (by norm_num) (by decide)];decide)
  have hm29 := lift (29^2) (by decide) (by rw [Nat.totient_prime_pow (by norm_num) (by decide)];decide)
  have hm2 := lift (2^4) (by decide) (by rw [Nat.totient_prime_pow (by norm_num) (by decide)];decide)
  have hm19 := lift (19^2) (by decide) (by rw [Nat.totient_prime_pow (by norm_num) (by decide)];decide)
  obtain ⟨n,hn,hdiv⟩ := five_block t (by omega) (neighbor739 hm739) (neighbor29 hm29)
    (neighbor2 hm2) hcenter (neighbor19 hm19)
  exact ⟨n,by omega,hdiv⟩

theorem small_prime_recurrence : OMA.R_oeis_a358208_R1.H1 := by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact recurrence_two
  · exact recurrence_three
  · exact recurrence_five

/-- Positive integers with any of the three small prime divisors all occur. -/
theorem attained_of_small_factor {m : ℕ} (hm : 0 < m) (h : 2 ∣ m ∨ 3 ∣ m ∨ 5 ∣ m) :
    ∃ j : ℕ, m ∈ terms j := by
  rcases h with h | h | h
  · exact OMA.R_oeis_a358208_R1.covers_multiples (by decide : Nat.Prime 2) hm h recurrence_two
  · exact OMA.R_oeis_a358208_R1.covers_multiples (by decide : Nat.Prime 3) hm h recurrence_three
  · exact OMA.R_oeis_a358208_R1.covers_multiples (by decide : Nat.Prime 5) hm h recurrence_five

end OMA.A358208Small

theorem OMA.solution : OMA.R_oeis_a358208_R1.H1 := by
  exact OMA.A358208Small.small_prime_recurrence
