import OMAStatements.S_oeis_a365029
import Mathlib

/-! The cubic tower follows from summation by parts at reciprocal-square
block midpoints and endpoints, together with a Newton-identity bound on
unit-factor products. Bajaj established the prime boundary and the first
two levels, then isolated the complete-digit cancellation for higher levels.
https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A365029AllLevelDigitReduction.md
-/

namespace DeBruijnTernary.PrimeLocal

open PowerSeries Finset
open scoped PowerSeries Nat
variable {ι : Type*} {p : ℕ} [Fact p.Prime]

/-- A lower bound on the valuation, allowing zero as well. -/
def valGE (p : ℕ) (k : ℤ) (x : ℚ) : Prop := x = 0 ∨ k ≤ padicValRat p x

theorem valGE_zero (p : ℕ) (k : ℤ) : valGE p k 0 := Or.inl rfl

omit [Fact p.Prime] in
theorem valGE_mono {x : ℚ} {k l : ℤ} (hkl : k ≤ l) (hx : valGE p l x) : valGE p k x :=
  hx.imp_right (hkl.trans ·)

theorem valGE_add {x y : ℚ} {k : ℤ} (hx : valGE p k x) (hy : valGE p k y) :
    valGE p k (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

omit [Fact p.Prime] in
theorem valGE_neg {x : ℚ} {k : ℤ} (hx : valGE p k x) : valGE p k (-x) := by
  rcases hx with rfl | hx
  · simp [valGE]
  · exact Or.inr (by rwa [padicValRat.neg])

theorem valGE_sub {x y : ℚ} {k : ℤ} (hx : valGE p k x) (hy : valGE p k y) :
    valGE p k (x-y) := by
  simpa only [sub_eq_add_neg] using valGE_add hx (valGE_neg hy)

theorem valGE_mul {x y : ℚ} {k l : ℤ} (hx : valGE p k x) (hy : valGE p l y) :
    valGE p (k+l) (x*y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [valGE]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [valGE]
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))

theorem valGE_sum {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, valGE p k (f i)) :
    valGE p k (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [sum_cons]
    exact valGE_add (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

theorem valGE_prod (s : Finset ι) (f : ι → ℚ) (k : ι → ℤ)
    (hf : ∀ i ∈ s, valGE p (k i) (f i)) :
    valGE p (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [prod_cons, sum_cons]
    exact valGE_mul (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

end DeBruijnTernary.PrimeLocal

namespace AperyOdd

open Finset

theorem multiples_sum (f : ℕ → ℚ) {p n : ℕ} (hp : 0 < p) :
    (∑ k ∈ range (p*n+1), if p ∣ k then f (k/p) else 0) = ∑ k ∈ range (n+1), f k := by
  rw [← sum_filter]
  apply sum_nbij (· / p)
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
    have hmul := Nat.mul_div_cancel' h₂
    have hle : k ≤ p*n := by simpa [Nat.lt_succ_iff] using mem_range.mp h₁
    apply mem_range.mpr
    rw [Nat.lt_succ_iff]
    exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hle) hp
  · intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hb)).2
    change a/p = b/p at he
    rw [← ha', ← hb', he]
  · intro k hk
    have hk' := mem_range.mp (Finset.mem_coe.mp hk)
    refine ⟨p*k, ?_, Nat.mul_div_cancel_left k hp⟩
    apply Finset.mem_coe.mpr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ hk'))), dvd_mul_right p k⟩
  · intro k _
    rfl

end AperyOdd

namespace BalaShiftedBinomial

open Finset DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

def inverseWeight (p m j : ℕ) : ℚ :=
  if p ∣ j then 0 else ((j : ℚ)⁻¹)^m

def harmonic (p m L : ℕ) : ℚ :=
  ∑ j ∈ range L, inverseWeight p m j

omit [Fact p.Prime] in
theorem valuation_nat (j : ℕ) : valGE p (padicValNat p j : ℤ) (j : ℚ) :=
  Or.inr (by rw [padicValRat.of_nat])

omit [Fact p.Prime] in
theorem nat_integral (j : ℕ) : valGE p 0 (j : ℚ) :=
  valGE_mono (Int.natCast_nonneg _) (valuation_nat j)

theorem power_valuation {x : ℚ} {v : ℤ} (hx : valGE p v x) (m : ℕ) :
    valGE p ((m : ℤ)*v) (x^m) := by
  induction m with
  | zero => simp [valGE]
  | succ m ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact valGE_mul ih hx

private theorem inverse_integral {j : ℕ} (hj : ¬ p ∣ j) : valGE p 0 (j : ℚ)⁻¹ := by
  right
  rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hj]
  norm_num

theorem inverseWeight_integral (m j : ℕ) : valGE p 0 (inverseWeight p m j) := by
  unfold inverseWeight
  split_ifs with hj
  · exact valGE_zero _ _
  · simpa only [mul_zero] using power_valuation (inverse_integral hj) m

theorem harmonic_integral (m L : ℕ) : valGE p 0 (harmonic p m L) :=
  valGE_sum _ _ (fun j _ => inverseWeight_integral m j)

private theorem padic_power_valuation (s : ℕ) : valGE p (s : ℤ) ((p : ℚ)^s) := by
  have hp : p.Prime := Fact.out
  right
  rw [padicValRat.pow, padicValRat.self hp.one_lt, mul_one]

private theorem equal_residues_valGE {a b s : ℕ} (h : a ≡ b [MOD p^s]) :
    valGE p (s : ℤ) ((a : ℚ)-(b : ℚ)) := by
  change a % p^s = b % p^s at h
  have ha : (a : ℚ) = (a % p^s : ℕ) + (p : ℚ)^s * (a / p^s : ℕ) := by
    exact_mod_cast (Nat.mod_add_div a (p^s)).symm
  have hb : (b : ℚ) = (b % p^s : ℕ) + (p : ℚ)^s * (b / p^s : ℕ) := by
    exact_mod_cast (Nat.mod_add_div b (p^s)).symm
  rw [ha, hb, h]
  have he : (↑(b % p^s) : ℚ) + (p : ℚ)^s * ↑(a / p^s) -
      (↑(b % p^s) + (p : ℚ)^s * ↑(b / p^s)) =
        (p : ℚ)^s * ((a / p^s : ℕ) - (b / p^s : ℕ)) := by ring
  rw [he]
  simpa only [add_zero] using valGE_mul (padic_power_valuation (p := p) s)
    (valGE_sub (nat_integral (p := p) (a / p^s)) (nat_integral (p := p) (b / p^s)))

theorem powers_congruent {x y : ℚ} {s : ℤ}
    (hx : valGE p 0 x) (hy : valGE p 0 y) (h : valGE p s (x-y)) (m : ℕ) :
    valGE p s (x^m-y^m) := by
  induction m with
  | zero => simp [valGE]
  | succ m ih =>
    have hxm : valGE p 0 (x^m) := by simpa only [mul_zero] using power_valuation hx m
    rw [pow_succ, pow_succ, show x^m*x-y^m*y = x^m*(x-y)+(x^m-y^m)*y by ring]
    exact valGE_add (by simpa only [zero_add] using valGE_mul hxm h)
      (by simpa only [add_zero] using valGE_mul ih hy)

theorem inverseWeight_periodic (m : ℕ) {a b s : ℕ} (hs : 0 < s)
    (h : a ≡ b [MOD p^s]) : valGE p (s : ℤ) (inverseWeight p m a-inverseWeight p m b) := by
  have hd : p ∣ a ↔ p ∣ b := h.dvd_iff (dvd_pow_self p hs.ne')
  by_cases ha : p ∣ a
  · simp [inverseWeight, ha, hd.mp ha, valGE]
  have hb : ¬ p ∣ b := fun hb => ha (hd.mpr hb)
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast (fun he => ha (he ▸ dvd_zero p) : a ≠ 0)
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (fun he => hb (he ▸ dvd_zero p) : b ≠ 0)
  simp only [inverseWeight, if_neg ha, if_neg hb]
  apply powers_congruent (inverse_integral ha) (inverse_integral hb) _ m
  have he : (a : ℚ)⁻¹ - (b : ℚ)⁻¹ = ((b : ℚ)-(a : ℚ))*(a : ℚ)⁻¹*(b : ℚ)⁻¹ := by
    field_simp
  rw [he]
  simpa only [add_zero] using valGE_mul
    (valGE_mul (equal_residues_valGE h.symm) (inverse_integral ha)) (inverse_integral hb)

omit [Fact p.Prime] in
@[simp] theorem inverseWeight_zero (m : ℕ) : inverseWeight p m 0 = 0 := by
  simp [inverseWeight]

private theorem shifted_block (m s a L : ℕ) (hs : 0 < s) :
    valGE p (s : ℤ)
      ((∑ j ∈ range L, inverseWeight p m (p^s*a+j)) - harmonic p m L) := by
  unfold harmonic
  rw [← sum_sub_distrib]
  apply valGE_sum
  intro j _
  apply inverseWeight_periodic m hs
  exact Nat.mul_add_mod _ _ _

theorem harmonic_complete_blocks (m s a : ℕ) (hs : 0 < s) :
    valGE p (s : ℤ) (harmonic p m (p^s*a) - (a : ℚ)*harmonic p m (p^s)) := by
  induction a with
  | zero => simp [harmonic, valGE]
  | succ a ih =>
    rw [Nat.mul_succ]
    have hsplit : harmonic p m (p^s*a+p^s) =
        harmonic p m (p^s*a) + ∑ j ∈ range (p^s), inverseWeight p m (p^s*a+j) :=
      sum_range_add _ _ _
    rw [hsplit, Nat.cast_succ, add_mul, one_mul]
    convert valGE_add ih (shifted_block m s a (p^s) hs) using 1
    ring

/-- Complete unit blocks give a general bound for higher reciprocal moments. -/
theorem harmonic_moment_bound (m s a : ℕ) (hs : 0 < s) :
    valGE p ((s : ℤ)-1) (harmonic p m (p^s*a)) := by
  suffices h : valGE p ((s : ℤ)-1) (harmonic p m (p^s)) by
    have h1 := valGE_mono (by omega : (s : ℤ)-1 ≤ (s : ℤ))
      (harmonic_complete_blocks (p := p) m s a hs)
    have h2 : valGE p ((s : ℤ)-1) ((a : ℚ)*harmonic p m (p^s)) := by
      simpa only [zero_add] using valGE_mul (nat_integral (p := p) a) h
    have hsum := valGE_add h1 h2
    rwa [sub_add_cancel] at hsum
  clear a
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hzero : s = 0
    · subst s
      simpa using harmonic_integral (p := p) m p
    have hs' : 0 < s := Nat.pos_of_ne_zero hzero
    have h := harmonic_complete_blocks (p := p) m s p hs'
    have hx := valGE_mul (padic_power_valuation (p := p) 1) (ih hs')
    norm_num only [Nat.cast_one, pow_one] at hx
    have ht : valGE p (s : ℤ) ((p : ℚ)*harmonic p m (p^s)) :=
      valGE_mono (by omega) hx
    have hsum := valGE_add h ht
    simpa only [sub_add_cancel, ← pow_succ, Nat.cast_succ, add_sub_cancel_right] using hsum

private theorem weight_twice (j : ℕ) (hp5 : 5 ≤ p) :
    inverseWeight p 2 (2*j) = (1/4 : ℚ)*inverseWeight p 2 j := by
  have hp : p.Prime := Fact.out
  have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hiff : p ∣ 2*j ↔ p ∣ j := by rw [hp.dvd_mul]; simp [htwo]
  by_cases h : p ∣ j
  · simp [inverseWeight, h, hiff.mpr h]
  simp only [inverseWeight, if_neg h, if_neg (h ∘ hiff.mp), Nat.cast_mul,
    Nat.cast_ofNat, mul_inv_rev, mul_pow]
  ring

private theorem harmonic_square_block (s : ℕ) (hs : 0 < s) (hp5 : 5 ≤ p) :
    valGE p (s : ℤ) (harmonic p 2 (p^s)) := by
  have hp : p.Prime := Fact.out
  let q := p^s
  have hq0 : 0 < q := pow_pos hp.pos _
  have hqOdd : Odd q := (hp.odd_of_ne_two (by omega)).pow
  have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hC : q.Coprime 2 := (hp.coprime_iff_not_dvd.mpr htwo).pow_left s
  have hmap : (∑ j ∈ range q, inverseWeight p 2 ((2*j)%q)) = harmonic p 2 q := by
    unfold harmonic
    refine sum_bij (fun j _ => (2*j)%q) (fun j _ => mem_range.mpr (Nat.mod_lt _ hq0)) ?_ ?_
      (fun _ _ => rfl)
    · intro a ha b hb he
      have h : 2*a ≡ 2*b [MOD q] := he
      have h' := Nat.ModEq.cancel_left_of_coprime hC h
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)] using h'
    · intro b hb
      have hb' := mem_range.mp hb
      obtain ⟨c, hc⟩ := hqOdd
      by_cases he : b%2=0
      · refine ⟨b/2,mem_range.mpr (by omega),?_⟩
        rw [show 2*(b/2)=b by omega, Nat.mod_eq_of_lt hb']
      · refine ⟨(b+q)/2,mem_range.mpr (by omega),?_⟩
        rw [show 2*((b+q)/2)=b+q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb']
  have h := valGE_sum (range q)
    (fun j => inverseWeight p 2 ((2*j)%q)-inverseWeight p 2 (2*j))
    (fun j _ => inverseWeight_periodic 2 hs (Nat.mod_modEq (2*j) q))
  rw [sum_sub_distrib, hmap] at h
  simp_rw [weight_twice _ hp5] at h
  rw [← mul_sum] at h
  change valGE p (s : ℤ) (harmonic p 2 q - (1/4 : ℚ)*harmonic p 2 q) at h
  have h3 : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega
  have hscale : valGE p 0 (4/3 : ℚ) := by
    simpa only [zero_add, div_eq_mul_inv, Nat.cast_ofNat] using
      valGE_mul (nat_integral (p := p) 4) (inverse_integral h3)
  have hh := valGE_mul h hscale
  rw [add_zero, show (harmonic p 2 q-(1/4 : ℚ)*harmonic p 2 q)*(4/3 : ℚ) =
      harmonic p 2 q by ring] at hh
  exact hh

private theorem weight_square_reflect {j L s : ℕ} (hs : 0 < s) (hj : j ≤ L)
    (hL : p^s ∣ L) :
    valGE p (s : ℤ) (inverseWeight p 2 j-inverseWeight p 2 (L-j)) := by
  have hpL : p ∣ L := dvd_trans (dvd_pow_self p hs.ne') hL
  have hiff : p ∣ j ↔ p ∣ L-j := by
    constructor
    · exact Nat.dvd_sub hpL
    · intro h
      have he := Nat.dvd_sub hpL h
      rwa [show L-(L-j)=j by omega] at he
  by_cases h : p ∣ j
  · simp [inverseWeight,h,hiff.mp h,valGE]
  have hj' : ¬p ∣ L-j := fun he => h (hiff.mpr he)
  have hqj : (j : ℚ) ≠ 0 := by exact_mod_cast (fun e => h (e ▸ dvd_zero p) : j ≠ 0)
  have hqj' : ((L-j : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (fun e => hj' (e ▸ dvd_zero p) : L-j ≠ 0)
  have he : (j : ℚ)⁻¹+((L-j : ℕ) : ℚ)⁻¹ =
      (L : ℚ)* (j : ℚ)⁻¹*((L-j : ℕ) : ℚ)⁻¹ := by
    have he' : (j : ℚ)+((L-j : ℕ) : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hj
    field_simp
    linarith
  have hL' : valGE p (s : ℤ) (L : ℚ) := by
    obtain ⟨a,rfl⟩ := hL
    rw [Nat.cast_mul,Nat.cast_pow]
    simpa only [add_zero] using valGE_mul (padic_power_valuation (p := p) s) (nat_integral a)
  have hsum : valGE p (s : ℤ) ((j : ℚ)⁻¹+((L-j : ℕ) : ℚ)⁻¹) := by
    rw [he]
    simpa only [add_zero] using valGE_mul (valGE_mul hL' (inverse_integral h)) (inverse_integral hj')
  have hdiff := valGE_sub (inverse_integral h) (inverse_integral hj')
  simpa only [add_zero,inverseWeight,if_neg h,if_neg hj',← sq_sub_sq] using valGE_mul hsum hdiff

private theorem harmonic_square_half (s : ℕ) (hs : 0 < s) (hp5 : 5 ≤ p) :
    valGE p (s : ℤ) (harmonic p 2 (p^s/2+1)) := by
  have hp : p.Prime := Fact.out
  let q := p^s
  let h := q/2
  have hqOdd : Odd q := (hp.odd_of_ne_two (by omega)).pow
  have he : q = h+1+h := by
    obtain ⟨c, hc⟩ := hqOdd
    dsimp [h]
    omega
  have htotal : harmonic p 2 q = harmonic p 2 (h+1) +
      ∑ j ∈ range h, inverseWeight p 2 (h+1+j) := by
    rw [he]
    exact sum_range_add _ _ _
  have hreflect : (∑ j ∈ range h, inverseWeight p 2 (h-j)) =
      harmonic p 2 (h+1) := by
    unfold harmonic
    rw [sum_range_succ', inverseWeight_zero, add_zero]
    calc
      _ = ∑ j ∈ range h, inverseWeight p 2 ((h-1-j)+1) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        congr 1
        omega
      _ = _ := sum_range_reflect (fun j => inverseWeight p 2 (j+1)) h
  have hpair := valGE_sum (range h)
    (fun j => inverseWeight p 2 (h+1+j)-inverseWeight p 2 (h-j)) (fun j hj => by
      have hj' := mem_range.mp hj
      have hb := weight_square_reflect (p := p) (j := h+1+j) (L := q) hs
        (by omega) (dvd_refl (p^s))
      rwa [show q-(h+1+j)=h-j by omega] at hb)
  rw [sum_sub_distrib,hreflect] at hpair
  have hfull := harmonic_square_block (p := p) s hs hp5
  change valGE p (s : ℤ) (harmonic p 2 q) at hfull
  rw [htotal] at hfull
  have h2 := valGE_sub hfull hpair
  rw [show harmonic p 2 (h+1)+∑ j ∈ range h, inverseWeight p 2 (h+1+j) -
      ((∑ j ∈ range h, inverseWeight p 2 (h+1+j))-harmonic p 2 (h+1)) =
      harmonic p 2 (h+1)*2 by ring] at h2
  have hne : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  simpa only [add_zero,Nat.cast_ofNat,mul_inv_cancel_right₀ (by norm_num : (2 : ℚ) ≠ 0)] using
    valGE_mul h2 (inverse_integral hne)

/-- The inverse-square prefix cancels at a block endpoint and at its midpoint. -/
theorem harmonic_square_prefix (s k : ℕ) (hp5 : 5 ≤ p)
    (hd : p^s ∣ k ∨ p^s ∣ (2*k+1)) :
    valGE p (s : ℤ) (harmonic p 2 (k+1)) := by
  by_cases hs0 : s = 0
  · subst s
    exact harmonic_integral 2 (k+1)
  have hs : 0 < s := Nat.pos_of_ne_zero hs0
  have hp : p.Prime := Fact.out
  let q := p^s
  have hq0 : 0 < q := pow_pos hp.pos _
  have hb (a : ℕ) : valGE p (s : ℤ) (harmonic p 2 (q*a)) := by
    have h := harmonic_complete_blocks (p := p) 2 s a hs
    have ha : valGE p (s : ℤ) ((a : ℚ)*harmonic p 2 q) := by
      simpa only [zero_add] using valGE_mul (nat_integral (p := p) a)
        (harmonic_square_block s hs hp5)
    have hh := valGE_add h ha
    rwa [sub_add_cancel] at hh
  change q ∣ k ∨ q ∣ (2*k+1) at hd
  rcases hd with h | h
  · obtain ⟨a,rfl⟩ := h
    have hdiv : p ∣ q*a := dvd_mul_of_dvd_left (dvd_pow_self p hs.ne') a
    unfold harmonic at *
    rw [sum_range_succ, inverseWeight, if_pos hdiv, add_zero]
    exact hb a
  · have hk : k = q*(k/q) + k%q := (Nat.div_add_mod k q).symm
    have hres : q ∣ (2*(k%q)+1) := by
      have he : 2*k+1 = q*(2*(k/q)) + (2*(k%q)+1) := by
        calc
          _ = 2*(q*(k/q)+k%q)+1 := congrArg (fun j => 2*j+1) hk
          _ = _ := by ring
      rw [he] at h
      exact (Nat.dvd_add_iff_right (dvd_mul_right q _)).2 h
    have he : 2*(k%q)+1 = q := by
      obtain ⟨b, hb⟩ := hres
      have hlt := Nat.mod_lt k hq0
      have h1 : 0 < b := by
        by_contra! hn
        simp [Nat.eq_zero_of_le_zero hn] at hb
      have h2 : b < 2 := by
        by_contra! hn
        have hmul := Nat.mul_le_mul_left q hn
        omega
      have hb' : b = 1 := by omega
      simpa [hb'] using hb
    have hr : k%q=q/2 := by omega
    have hn : k+1 = q*(k/q)+(q/2+1) := by omega
    rw [hn]
    have hsplit : harmonic p 2 (q*(k/q)+(q/2+1)) =
        harmonic p 2 (q*(k/q)) +
          ∑ j ∈ range (q/2+1), inverseWeight p 2 (q*(k/q)+j) :=
      sum_range_add _ _ _
    rw [hsplit]
    apply valGE_add (hb _)
    have hshift := shifted_block (p := p) 2 s (k/q) (q/2+1) hs
    have hhalf := harmonic_square_half (p := p) s hs hp5
    have hsum := valGE_add hshift hhalf
    rwa [sub_add_cancel] at hsum

theorem nat_of_pow_dvd {s L : ℕ} (hL : p^s ∣ L) :
    valGE p (s : ℤ) (L : ℚ) := by
  obtain ⟨a,rfl⟩ := hL
  rw [Nat.cast_mul,Nat.cast_pow]
  simpa only [add_zero] using valGE_mul (padic_power_valuation (p := p) s) (nat_integral a)

private theorem weight_first_pair {j L s : ℕ} (hs : 0 < s) (hj : j ≤ L)
    (hL : p^s ∣ L) :
    valGE p (2*(s : ℤ))
      (inverseWeight p 1 j+inverseWeight p 1 (L-j)+(L : ℚ)*inverseWeight p 2 j) := by
  have hpL : p ∣ L := dvd_trans (dvd_pow_self p hs.ne') hL
  have hiff : p ∣ j ↔ p ∣ L-j := by
    constructor
    · exact Nat.dvd_sub hpL
    · intro h
      have he := Nat.dvd_sub hpL h
      rwa [show L-(L-j)=j by omega] at he
  by_cases h : p ∣ j
  · simp [inverseWeight,h,hiff.mp h,valGE]
  have hj' : ¬p ∣ L-j := fun he => h (hiff.mpr he)
  have hqj : (j : ℚ) ≠ 0 := by exact_mod_cast (fun e => h (e ▸ dvd_zero p) : j ≠ 0)
  have hqj' : ((L-j : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (fun e => hj' (e ▸ dvd_zero p) : L-j ≠ 0)
  have he' : (j : ℚ)+((L-j : ℕ) : ℚ) = (L : ℚ) := by
    exact_mod_cast Nat.add_sub_of_le hj
  simp only [inverseWeight, if_neg h, if_neg hj', pow_one]
  rw [show (j : ℚ)⁻¹+((L-j : ℕ) : ℚ)⁻¹+(L : ℚ)*(j : ℚ)⁻¹^2 =
      (L : ℚ)^2*(j : ℚ)⁻¹^2*((L-j : ℕ) : ℚ)⁻¹ by
    rw [← he']
    field_simp
    ring]
  have hmain := power_valuation (nat_of_pow_dvd hL) 2
  have hrec : valGE p 0 ((j : ℚ)⁻¹^2) := by
    simpa only [mul_zero] using power_valuation (inverse_integral h) 2
  simpa only [Nat.cast_ofNat,add_zero] using
    valGE_mul (valGE_mul hmain hrec) (inverse_integral hj')

/-- First reciprocal moments gain twice the depth of a complete unit block. -/
theorem harmonic_first_bound {s L : ℕ} (hs : 0 < s) (hp5 : 5 ≤ p)
    (hL : p^s ∣ L) : valGE p (2*(s : ℤ)) (harmonic p 1 L) := by
  have hpair := valGE_sum (range (L+1))
    (fun j => inverseWeight p 1 j+inverseWeight p 1 (L-j)+(L : ℚ)*inverseWeight p 2 j)
    (fun j hj => weight_first_pair hs (by have := mem_range.mp hj; omega) hL)
  have hreflect : (∑ j ∈ range (L+1), inverseWeight p 1 (L-j)) =
      harmonic p 1 (L+1) := by
    simpa only [Nat.add_sub_cancel,harmonic] using sum_range_reflect (inverseWeight p 1) (L+1)
  simp only [sum_add_distrib, hreflect, ← mul_sum] at hpair
  change valGE p _ (harmonic p 1 (L+1)+harmonic p 1 (L+1)+(L : ℚ)*harmonic p 2 (L+1)) at hpair
  have h2 := valGE_mul (nat_of_pow_dvd hL) (harmonic_square_prefix s L hp5 (Or.inl hL))
  have he : (s : ℤ)+(s : ℤ)=2*(s : ℤ) := by ring
  rw [he] at h2
  have h := valGE_sub hpair h2
  rw [add_sub_cancel_right, ← two_mul] at h
  have htwo : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have hinv := inverse_integral htwo
  have hh := valGE_mul h hinv
  rw [add_zero, show (2*harmonic p 1 (L+1))*((2 : ℕ) : ℚ)⁻¹ =
      harmonic p 1 (L+1) by norm_num; ring] at hh
  have hw : inverseWeight p 1 L = 0 := by
    simp [inverseWeight, dvd_trans (dvd_pow_self p hs.ne') hL]
  unfold harmonic at *
  rwa [sum_range_succ, hw, add_zero] at hh

/-- Summation by parts reduces a weighted sum to bounds on weighted increments. -/
theorem weighted_sum_of_prefix_bounds (r N : ℕ) (f w : ℕ → ℚ)
    (hf : valGE p 0 (f N))
    (hfull : valGE p (r : ℤ) (∑ j ∈ range (N+1), w j))
    (hΔ : ∀ k < N, valGE p (r : ℤ)
      ((f (k+1)-f k)*(∑ j ∈ range (k+1), w j))) :
    valGE p (r : ℤ) (∑ k ∈ range (N+1), f k*w k) := by
  have he := Finset.sum_range_by_parts f w (N+1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at he
  rw [he]
  apply valGE_sub (by simpa only [zero_add] using valGE_mul hf hfull)
  exact valGE_sum _ _ (fun k hk => hΔ k (mem_range.mp hk))


end BalaShiftedBinomial

namespace BalaShiftedBinomial

open Finset

def summand (A B N k : ℕ) : ℤ :=
  Ring.choose ((N : ℤ)+k-1) k ^ A * Ring.choose (2*(k : ℤ)-1) N ^ B

def sequence (A B N : ℕ) : ℤ :=
  ∑ k ∈ range (N+1), summand A B N k

private theorem power_product_dvd {p A B : ℕ} {x y : ℤ}
    (hA : 2 ≤ A) (hB : 1 ≤ B) (hx : (p : ℤ) ∣ x) (hy : (p : ℤ) ∣ y) :
    (p : ℤ)^3 ∣ x^A*y^B := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hB
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨u^2*v*((p : ℤ)*u)^a*((p : ℤ)*v)^b, ?_⟩
  rw [pow_add, pow_add]
  ring

private theorem prime_boundary_term {p A B k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : 2 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) (hk' : k ≤ p-1) :
    (p : ℤ)^3 ∣ summand A B (p-1) k := by
  have h₁ : ((p-1 : ℕ) : ℤ)+(k : ℤ)-1 = ((p+k-2 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p+k)]
    ring
  have h₂ : 2*(k : ℤ)-1 = ((2*k-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  unfold summand
  rw [h₁,h₂,Ring.choose_natCast,Ring.choose_natCast]
  by_cases htop : 2*k-1 < p-1
  · rw [Nat.choose_eq_zero_of_lt htop,Nat.cast_zero,zero_pow (by omega : B ≠ 0),mul_zero]
    exact dvd_zero _
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hd₁ : p ∣ (p+k-2).choose k := hp.dvd_choose (by omega) (by omega) (by omega)
  have hd₂ : p ∣ (2*k-1).choose (p-1) := hp.dvd_choose (by omega) (by omega) (by omega)
  exact power_product_dvd hA hB (by exact_mod_cast hd₁) (by exact_mod_cast hd₂)

/-- The (p-1) congruence, with the source's generalized binomial at zero. -/
theorem prime_boundary {p A B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : 2 ≤ A) (hB : 1 ≤ B) :
    sequence A B (p-1) ≡ sequence A B 0 [ZMOD (p : ℤ)^3] := by
  have he : Even (p-1) := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m,by omega⟩
  have h0 : summand A B (p-1) 0 = 1 := by
    have heZ : Even ((p-1 : ℕ) : ℤ) := by exact_mod_cast he
    simp [summand, Ring.choose_neg', Ring.multichoose_one, Int.negOnePow_even _ heZ]
  have hz : sequence A B 0 = 1 := by simp [sequence, summand]
  have hsum : (p : ℤ)^3 ∣ ∑ k ∈ range (p-1), summand A B (p-1) (k+1) := by
    apply dvd_sum
    intro k hk
    exact prime_boundary_term hp hp5 hA hB (by omega)
      (Nat.succ_le_of_lt (mem_range.mp hk))
  unfold sequence
  rw [sum_range_succ', h0]
  change (∑ k ∈ range (p-1), summand A B (p-1) (k+1))+1 ≡
    sequence A B 0 [ZMOD (p : ℤ)^3]
  rw [hz, Int.modEq_iff_dvd, show 1-((∑ k ∈ range (p-1), summand A B (p-1) (k+1))+1) =
      -(∑ k ∈ range (p-1), summand A B (p-1) (k+1)) by ring]
  exact dvd_neg.mpr hsum


end BalaShiftedBinomial

namespace BalaShiftedBinomial

open Finset DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

def firstBinomial (N k : ℕ) : ℕ := (N+k-1).choose k
def secondBinomial (N k : ℕ) : ℕ := (2*k-1).choose N
def adjacentBinomial (N k : ℕ) : ℕ := (N+k-1).choose (k-1)

omit [Fact p.Prime] in
theorem cast_summand_pos {A B N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (summand A B N k : ℚ) =
      (firstBinomial N k : ℚ)^A*(secondBinomial N k : ℚ)^B := by
  have h₁ : (N : ℤ)+k-1 = ((N+k-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N+k),Nat.cast_add,Nat.cast_one]
  have h₂ : 2*(k : ℤ)-1 = ((2*k-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  simp [summand,h₁,h₂,firstBinomial,secondBinomial,Ring.choose_natCast]

omit [Fact p.Prime] in
theorem first_eq_quotient {N k : ℕ} (hk : 0 < k) :
    (firstBinomial N k : ℚ) = (N : ℚ)/(k : ℚ)*(adjacentBinomial N k : ℚ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := Nat.choose_succ_right_eq (N+j) j
  rw [Nat.add_sub_cancel_right] at he
  have hq : ((N+j).choose (j+1) : ℚ)*((j+1 : ℕ) : ℚ) =
      ((N+j).choose j : ℚ)*(N : ℚ) := by exact_mod_cast he
  simp only [firstBinomial,adjacentBinomial,Nat.add_succ,Nat.succ_sub_one]
  have hden : ((j+1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  linarith

omit [Fact p.Prime] in
private theorem adjacent_step {N k : ℕ} (hk : 0 < k) :
    (adjacentBinomial N (k+1) : ℚ)-(adjacentBinomial N k : ℚ) =
      (firstBinomial N k : ℚ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := Nat.choose_succ_succ' (N+j) j
  have hq : ((N+j+1).choose (j+1) : ℚ) =
      ((N+j).choose j : ℚ)+((N+j).choose (j+1) : ℚ) := by exact_mod_cast he
  simp only [adjacentBinomial,firstBinomial,Nat.add_succ,Nat.succ_sub_one]
  linarith

omit [Fact p.Prime] in
private theorem choose_pred_eq_quotient {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    ((m-1).choose (N-1) : ℚ) = (N : ℚ)/(m : ℚ)*(m.choose N : ℚ) := by
  have he := Nat.add_one_mul_choose_eq (m-1) (N-1)
  rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hN] at he
  have heq : (m : ℚ)*((m-1).choose (N-1) : ℚ) = (m.choose N : ℚ)*(N : ℚ) := by exact_mod_cast he
  have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  linarith

omit [Fact p.Prime] in
private theorem second_step {N k : ℕ} (hk : 0 < k) (hN : 0 < N) :
    (secondBinomial N (k+1) : ℚ)-(secondBinomial N k : ℚ) =
      ((2*k-1).choose (N-1) : ℚ)+((2*k).choose (N-1) : ℚ) := by
  have he (m : ℕ) : (m+1).choose N = m.choose (N-1)+m.choose N := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact Nat.choose_succ_succ' m n
  have ha := he (2*k-1)
  have hb := he (2*k)
  rw [show 2*k-1+1=2*k by omega] at ha
  have haq : ((2*k).choose N : ℚ) =
      ((2*k-1).choose (N-1) : ℚ)+((2*k-1).choose N : ℚ) := by exact_mod_cast ha
  have hbq : ((2*k+1).choose N : ℚ) =
      ((2*k).choose (N-1) : ℚ)+((2*k).choose N : ℚ) := by exact_mod_cast hb
  unfold secondBinomial
  rw [show 2*(k+1)-1=2*k+1 by omega]
  linarith

private theorem weight_increment_quotient {r N m c z a : ℕ} (hN : p^r ∣ N)
    (hv : ∀ s ≤ padicValNat p m, valGE p (s : ℤ) (harmonic p 2 (c+1)))
    (he : (z : ℚ) = (N : ℚ)/(m : ℚ)*(a : ℚ)) :
    valGE p (r : ℤ) (harmonic p 2 (c+1)*(z : ℚ)) := by
  have hinv : valGE p (-(padicValNat p m : ℤ)) ((m : ℚ)⁻¹) := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  rw [he, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
  have hmul := valGE_mul (valGE_mul (valGE_mul
    (hv (padicValNat p m) le_rfl) (nat_of_pow_dvd hN)) hinv) (nat_integral a)
  convert hmul using 1
  ring

private theorem weight_adjacent_step {r N k : ℕ} (hp5 : 5 ≤ p) (hN : p^r ∣ N) (hk : 0 < k) :
    valGE p (r : ℤ) (harmonic p 2 (k+1)*
      ((adjacentBinomial N (k+1) : ℚ)-(adjacentBinomial N k : ℚ))) := by
  rw [adjacent_step hk]
  apply weight_increment_quotient hN _ (first_eq_quotient hk)
  intro s hs
  exact harmonic_square_prefix s k hp5 (Or.inl ((padicValNat_dvd_iff_le hk.ne').2 hs))

private theorem weight_second_step {r N k : ℕ} (hp5 : 5 ≤ p) (hN : p^r ∣ N)
    (hpos : 0 < N) (hk : 0 < k) :
    valGE p (r : ℤ) (harmonic p 2 (k+1)*
      ((secondBinomial N (k+1) : ℚ)-(secondBinomial N k : ℚ))) := by
  have hp : p.Prime := Fact.out
  have htwo : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hm : 0 < 2*k := by omega
  have hfirst := choose_pred_eq_quotient hm hpos
  have hsecond := choose_pred_eq_quotient (show 0 < 2*k+1 by omega) hpos
  rw [show 2*k+1-1 = 2*k by omega] at hsecond
  rw [second_step hk hpos, mul_add]
  apply valGE_add
  · apply weight_increment_quotient hN _ hfirst
    intro s hs
    rw [padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hk.ne',
      padicValNat.eq_zero_of_not_dvd htwo,zero_add] at hs
    exact harmonic_square_prefix s k hp5 (Or.inl ((padicValNat_dvd_iff_le hk.ne').2 hs))
  · apply weight_increment_quotient hN _ hsecond
    intro s hs
    exact harmonic_square_prefix s k hp5
      (Or.inr ((padicValNat_dvd_iff_le (show 2*k+1 ≠ 0 by omega)).2 hs))

private theorem weighted_power_difference {r : ℤ} {w x y : ℚ} (hx : valGE p 0 x)
    (hy : valGE p 0 y) (hd : valGE p r (w*(x-y))) (B : ℕ) :
    valGE p r (w*(x^B-y^B)) := by
  induction B with
  | zero => simp [valGE]
  | succ B ih =>
    rw [pow_succ,pow_succ, show w*(x^B*x-y^B*y) = (w*(x^B-y^B))*x+(w*(x-y))*y^B by ring]
    have hpow : valGE p 0 (y^B) := by simpa only [mul_zero] using power_valuation hy B
    exact valGE_add (by simpa only [add_zero] using valGE_mul ih hx)
      (by simpa only [add_zero] using valGE_mul hd hpow)

def unitTerm (p A B N k : ℕ) : ℚ :=
  if p ∣ k then 0 else (summand A B N k : ℚ)

private theorem unit_shell_square {B N r : ℕ} (hpos : 0 < N) (hp5 : 5 ≤ p)
    (hN : p^r ∣ N) : valGE p (3*(r : ℤ)) (∑ k ∈ range (N+1), unitTerm p 2 B N k) := by
  let f : ℕ → ℚ := fun k => (adjacentBinomial N k : ℚ)^2*(secondBinomial N k : ℚ)^B
  have hfi (k : ℕ) : valGE p 0 (f k) := by
    dsimp [f]
    simpa only [add_zero,mul_zero] using valGE_mul
      (power_valuation (nat_integral (p := p) (adjacentBinomial N k)) 2)
      (power_valuation (nat_integral (p := p) (secondBinomial N k)) B)
  have hsum := weighted_sum_of_prefix_bounds (p := p) r N f (inverseWeight p 2)
    (hfi N) (harmonic_square_prefix r N hp5 (Or.inl hN)) (fun k _ => by
      change valGE p (r : ℤ) ((f (k+1)-f k)*harmonic p 2 (k+1))
      rw [mul_comm]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [harmonic,valGE]
      have hk' := Nat.pos_of_ne_zero hk
      have hD := weight_adjacent_step hp5 hN hk'
      have hQ := weight_second_step hp5 hN hpos hk'
      have hpowD := weighted_power_difference (nat_integral _) (nat_integral _) hD 2
      have hpowQ := weighted_power_difference (nat_integral _) (nat_integral _) hQ B
      let w := harmonic p 2 (k+1)
      let X₀ : ℚ := (adjacentBinomial N k : ℚ)^2
      let X₁ : ℚ := (adjacentBinomial N (k+1) : ℚ)^2
      let Y₀ : ℚ := (secondBinomial N k : ℚ)^B
      let Y₁ : ℚ := (secondBinomial N (k+1) : ℚ)^B
      have hX₀ : valGE p 0 X₀ := by
        simpa only [mul_zero] using power_valuation (nat_integral (adjacentBinomial N k)) 2
      have hY₁ : valGE p 0 Y₁ := by
        simpa only [mul_zero] using power_valuation (nat_integral (secondBinomial N (k+1))) B
      change valGE p _ (w*(X₁*Y₁-X₀*Y₀))
      rw [show w*(X₁*Y₁-X₀*Y₀) = (w*(X₁-X₀))*Y₁+X₀*(w*(Y₁-Y₀)) by ring]
      exact valGE_add (by simpa only [add_zero] using valGE_mul hpowD hY₁)
        (by simpa only [zero_add] using valGE_mul hX₀ hpowQ))
  have he (k : ℕ) : unitTerm p 2 B N k = (N : ℚ)^2*(f k*inverseWeight p 2 k) := by
    by_cases hk : p ∣ k
    · simp [unitTerm,inverseWeight,hk]
    have hp0 : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
    rw [unitTerm,if_neg hk,inverseWeight,if_neg hk,cast_summand_pos hpos hp0,first_eq_quotient hp0]
    dsimp [f]
    rw [div_eq_mul_inv]
    ring
  simp_rw [he, ← mul_sum]
  have hh := valGE_mul (power_valuation (nat_of_pow_dvd hN) 2) hsum
  convert hh using 1
  ring

/-- The summands whose lower index is a unit sum to a multiple of the cubic modulus. -/
theorem unit_shell {A B N r : ℕ} (hA : 2 ≤ A) (hpos : 0 < N) (hp5 : 5 ≤ p)
    (hN : p^r ∣ N) :
    valGE p (3*(r : ℤ)) (∑ k ∈ range (N+1), unitTerm p A B N k) := by
  by_cases he : A = 2
  · subst A
    exact unit_shell_square hpos hp5 hN
  apply valGE_sum
  intro k _
  by_cases hk : p ∣ k
  · simp [unitTerm,hk,valGE]
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
  have hinv : valGE p 0 ((k : ℚ)⁻¹) := by
    right
    rw [padicValRat.inv,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hk]
    norm_num
  have hF : valGE p (r : ℤ) (firstBinomial N k : ℚ) := by
    rw [first_eq_quotient hkpos,div_eq_mul_inv]
    simpa only [add_zero] using valGE_mul (valGE_mul (nat_of_pow_dvd hN) hinv)
      (nat_integral (adjacentBinomial N k))
  rw [unitTerm,if_neg hk,cast_summand_pos hpos hkpos]
  have hprod := valGE_mul (power_valuation hF A)
    (power_valuation (nat_integral (p := p) (secondBinomial N k)) B)
  apply valGE_mono _ hprod
  simp only [mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg r)


end BalaShiftedBinomial

namespace BalaShiftedBinomial

open Finset DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

def unitProduct (p L : ℕ) (x : ℚ) : ℚ :=
  ∏ j ∈ range L, (1+x*inverseWeight p 1 j)

private noncomputable def elementary {L : ℕ} (a : Fin L → ℚ) (m : ℕ) : ℚ :=
  MvPolynomial.aeval a (MvPolynomial.esymm (Fin L) ℚ m)

private theorem elementary_integral {L : ℕ} (a : Fin L → ℚ)
    (ha : ∀ j, valGE p 0 (a j)) (m : ℕ) : valGE p 0 (elementary a m) := by
  classical
  rw [elementary,MvPolynomial.aeval_esymm_eq_multiset_esymm,Finset.esymm_map_val]
  apply valGE_sum
  intro t _
  have h := valGE_prod (p := p) t a (fun _ => (0 : ℤ)) (fun i _ => ha i)
  simpa using h

omit [Fact p.Prime] in
private theorem newton {L : ℕ} (a : Fin L → ℚ) (m : ℕ) :
    (m : ℚ)*elementary a m = (-1)^(m+1)*
      ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun ij => ij.1 < m),
        (-1)^ij.1*elementary a ij.1*(∑ j : Fin L, (a j)^ij.2) := by
  have h := congrArg (MvPolynomial.aeval a) (MvPolynomial.mul_esymm_eq_sum (Fin L) ℚ m)
  simpa only [map_mul,map_pow,map_sum,map_neg,map_one,map_natCast,elementary,MvPolynomial.psum,
    MvPolynomial.aeval_X] using h

omit [Fact p.Prime] in
private theorem elementary_one {L : ℕ} (a : Fin L → ℚ) : elementary a 1 = ∑ j, a j := by
  simp [elementary,MvPolynomial.esymm_one]

omit [Fact p.Prime] in
private theorem elementary_two {L : ℕ} (a : Fin L → ℚ) :
    2*elementary a 2 = (∑ j, a j)^2-∑ j, (a j)^2 := by
  have h := newton a 2
  have he : (Finset.HasAntidiagonal.antidiagonal 2).filter (fun ij => ij.1 < 2) = {(0,2),(1,1)} := by decide
  rw [he] at h
  norm_num [elementary_one, show elementary a 0 = 1 by simp [elementary], sum_insert, pow_two] at h ⊢
  linarith

omit [Fact p.Prime] in
private theorem inverse_moment_eq (L m : ℕ) (hm : 0 < m) :
    (∑ j : Fin L, (inverseWeight p 1 (j : ℕ))^m) = harmonic p m L := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (inverseWeight p 1 j)^m)]
  unfold harmonic
  apply sum_congr rfl
  intro j _
  by_cases hj : p ∣ j
  · simp [inverseWeight, hj, hm.ne']
  · simp [inverseWeight, hj]

omit [Fact p.Prime] in
private theorem product_elementary_expansion {L : ℕ} (a : Fin L → ℚ) (x : ℚ) :
    (∏ j, (1+x*a j)) = ∑ m ∈ range (L+1), x^m*elementary a m := by
  classical
  rw [prod_one_add,sum_powerset]
  simp only [card_univ,Fintype.card_fin,elementary,MvPolynomial.aeval_esymm_eq_multiset_esymm,
    esymm_map_val,mul_sum]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro t ht
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp ht).2]

private theorem valGE_div_nat {v : ℤ} {x : ℚ} {m : ℕ}
    (hm : m ≠ 0) (h : valGE p v ((m : ℚ)*x)) :
    valGE p (v-(padicValNat p m : ℤ)) x := by
  have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hi : valGE p (-(padicValNat p m : ℤ)) ((m : ℚ)⁻¹) := by
    right
    rw [padicValRat.inv,padicValRat.of_nat]
  have hh := valGE_mul h hi
  rw [show (m : ℚ)*x*(m : ℚ)⁻¹=x by field_simp] at hh
  exact hh

omit [Fact p.Prime] in
private theorem padic_val_le_sub_three (m : ℕ) (hm : 3 ≤ m) (hp5 : 5 ≤ p) :
    padicValNat p m ≤ m-3 := by
  let t := padicValNat p m
  by_cases ht : t = 0
  · change t ≤ _ 
    omega
  have hpow : p^t ≤ m := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h5 : 5^t ≤ p^t := Nat.pow_le_pow_left hp5 _
  have hbound (u : ℕ) : u+4 ≤ 5^(u+1) := by
    induction u with
    | zero => decide
    | succ u ih =>
      rw [pow_succ]
      omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero ht
  have hu' := hbound u
  change t ≤ _
  rw [hu] at hpow h5 ⊢
  omega

private theorem elementary_higher {L s m : ℕ} (hs : 0 < s) (hL : p^s ∣ L) (hm : 0 < m) :
    valGE p ((s : ℤ)-1-padicValNat p m)
      (elementary (fun j : Fin L => inverseWeight p 1 j) m) := by
  let a : Fin L → ℚ := fun j => inverseWeight p 1 j
  apply valGE_div_nat hm.ne'
  rw [newton]
  have hsign (k : ℕ) : valGE p 0 ((-1 : ℚ)^k) := by
    simpa only [mul_zero] using power_valuation (by simp [valGE] : valGE p 0 (-1 : ℚ)) k
  have hmom (k : ℕ) (hk : 0 < k) : valGE p ((s : ℤ)-1) (∑ j : Fin L, (a j)^k) := by
    rw [inverse_moment_eq (p := p) L k hk]
    obtain ⟨M,rfl⟩ := hL
    exact harmonic_moment_bound k s M hs
  have hsum : valGE p ((s : ℤ)-1)
      (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun ij => ij.1 < m),
        (-1)^ij.1*elementary a ij.1*(∑ j : Fin L, (a j)^ij.2)) := by
    apply valGE_sum
    intro ij hij
    have hmem := mem_filter.mp hij
    have ht := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem.1
    have hpos : 0 < ij.2 := by omega
    have hE := elementary_integral a (fun j => inverseWeight_integral 1 j) ij.1
    simpa only [zero_add] using valGE_mul (valGE_mul (hsign ij.1) hE) (hmom ij.2 hpos)
  simpa only [zero_add] using valGE_mul (hsign (m+1)) hsum

private theorem elementary_first {L s : ℕ} (hs : 0 < s) (hp5 : 5 ≤ p) (hL : p^s ∣ L) :
    valGE p (2*(s : ℤ)) (elementary (fun j : Fin L => inverseWeight p 1 j) 1) := by
  rw [elementary_one] 
  have he : (∑ j : Fin L, inverseWeight p 1 j) = harmonic p 1 L := by
    simpa only [pow_one] using inverse_moment_eq (p := p) L 1 (by decide)
  rw [he]
  exact harmonic_first_bound hs hp5 hL

private theorem elementary_second {L s : ℕ} (hs : 0 < s) (hp5 : 5 ≤ p) (hL : p^s ∣ L) :
    valGE p (s : ℤ) (elementary (fun j : Fin L => inverseWeight p 1 j) 2) := by
  have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hh : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd htwo
  have hpL : p ∣ L := dvd_trans (dvd_pow_self p hs.ne') hL
  have hS := harmonic_square_prefix s L hp5 (Or.inl hL)
  unfold harmonic at hS
  rw [sum_range_succ, inverseWeight, if_pos hpL, add_zero] at hS
  have h1 := harmonic_first_bound hs hp5 hL
  have h1' := valGE_mono (by omega : (s : ℤ) ≤ 2*(2*(s : ℤ)))
    (power_valuation h1 2)
  have h2 := valGE_sub h1' hS
  have hm : valGE p (s : ℤ) (2*elementary (fun j : Fin L => inverseWeight p 1 j) 2) := by
    rw [elementary_two, inverse_moment_eq (p := p) L 2 (by decide)]
    have he : (∑ j : Fin L, inverseWeight p 1 j) = harmonic p 1 L := by
      simpa only [pow_one] using inverse_moment_eq (p := p) L 1 (by decide)
    simpa only [he,harmonic] using h2
  simpa only [hh,Nat.cast_zero,sub_zero,Nat.cast_ofNat] using
    valGE_div_nat (m := 2) (by decide) hm

/-- Unit-factor product estimate at independently chosen numerator and block depths. -/
theorem unit_product_bound {L s u : ℕ} {x : ℚ}
    (hs : 0 < s) (hu : 0 < u) (hp5 : 5 ≤ p) (hL : p^s ∣ L)
    (hx : valGE p (u : ℤ) x) :
    valGE p (min ((u : ℤ)+2*s) (2*(u : ℤ)+s)) (unitProduct p L x-1) := by
  let a : Fin L → ℚ := fun j => inverseWeight p 1 j
  let bound : ℤ := min ((u : ℤ)+2*s) (2*(u : ℤ)+s)
  have he : unitProduct p L x = ∑ m ∈ range (L+1), x^m*elementary a m := by
    rw [← product_elementary_expansion]
    unfold unitProduct
    symm
    exact Fin.prod_univ_eq_prod_range (fun j : ℕ => 1+x*inverseWeight p 1 j) L
  rw [he,sum_range_succ']
  simp only [pow_zero,elementary,MvPolynomial.esymm_zero,map_one,mul_one,add_sub_cancel_right]
  change valGE p bound (∑ k ∈ range L, x^(k+1)*elementary a (k+1))
  apply valGE_sum
  intro k _
  let m := k+1
  change valGE p bound (x^m*elementary a m)
  have hpow := power_valuation hx m
  by_cases h1 : m = 1
  · rw [h1] at hpow ⊢
    apply valGE_mono _ (valGE_mul hpow (elementary_first hs hp5 hL))
    simp [bound]
  by_cases h2 : m = 2
  · rw [h2] at hpow ⊢
    apply valGE_mono _ (valGE_mul hpow (elementary_second hs hp5 hL))
    simp [bound]
  have hm : 3 ≤ m := by dsimp [m] at *; omega
  have hM := elementary_higher hs hL (show 0 < m by omega)
  apply valGE_mono _ (valGE_mul hpow hM)
  have hval := padic_val_le_sub_three m hm hp5
  have hval' : (padicValNat p m : ℤ) ≤ (m : ℤ)-3 := by omega
  have hprod : (m : ℤ)-2 ≤ ((m : ℤ)-2)*(u : ℤ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ u by omega) (by omega : 0 ≤ (m : ℤ)-2)
  exact (min_le_right _ _).trans (by linarith)


end BalaShiftedBinomial

namespace BalaShiftedBinomial

open Finset
open scoped Nat

private def quotientProduct (L : ℕ) (x : ℚ) : ℚ :=
  ∏ j ∈ range L, (1+x/(j : ℚ))

theorem scale_div {p : ℕ} (hp : 0 < p) (x : ℚ) (j : ℕ) :
    ((p : ℚ)*x)/((p*j : ℕ) : ℚ) = x/(j : ℚ) := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Nat.cast_mul,mul_div_mul_left _ _ hpq]

private theorem product_scale {p : ℕ} (hp : 0 < p) (L : ℕ) (x : ℚ) :
    quotientProduct (p*L) ((p : ℚ)*x) =
      quotientProduct L x*unitProduct p (p*L) ((p : ℚ)*x) := by
  let f : ℕ → ℚ := fun j => 1+((p : ℚ)*x)/(j : ℚ)
  let u : ℕ → ℚ := fun j => 1+((p : ℚ)*x)*inverseWeight p 1 j
  let g : ℕ → ℚ := fun j => 1+x/(j : ℚ)
  have hdiv : ∏ j ∈ (range (p*L)).filter (fun j => p ∣ j), f j =
      ∏ j ∈ range L, g j := by
    apply prod_nbij' (· / p) (p * ·)
    · intro j hj
      obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
      have hlt : j < p*L := mem_range.mp hj₁
      have he := Nat.mul_div_cancel' hj₂
      exact mem_range.mpr (Nat.lt_of_mul_lt_mul_left (he.symm ▸ hlt))
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hp),
        dvd_mul_right _ _⟩
    · intro j hj
      exact Nat.mul_div_cancel' (mem_filter.mp hj).2
    · intro j _
      exact Nat.mul_div_cancel_left j hp
    · intro j hj
      dsimp [f,g]
      rw [← scale_div hp x (j/p), Nat.mul_div_cancel' (mem_filter.mp hj).2]
  have hu : ∏ j ∈ (range (p*L)).filter (fun j => ¬p ∣ j), f j = unitProduct p (p*L) ((p : ℚ)*x) := by
    change _ = ∏ j ∈ range (p*L), u j
    rw [← prod_filter_mul_prod_filter_not (range (p*L)) (fun j => p ∣ j) u]
    have h₁ : (∏ j ∈ (range (p*L)).filter (fun j => p ∣ j), u j) = 1 := by
      apply prod_eq_one
      intro j hj
      simp [u,inverseWeight,(mem_filter.mp hj).2]
    rw [h₁,one_mul]
    apply prod_congr rfl
    intro j hj
    simp [f,u,inverseWeight,(mem_filter.mp hj).2,div_eq_mul_inv]
  change (∏ j ∈ range (p*L), f j) = (∏ j ∈ range L,g j)*_
  rw [← prod_filter_mul_prod_filter_not (range (p*L)) (fun j => p ∣ j) f,hdiv,hu]

private theorem product_scale_inclusive {p : ℕ} (hp : 0 < p) (L : ℕ) (x : ℚ) :
    quotientProduct (p*L+1) ((p : ℚ)*x) =
      quotientProduct (L+1) x*unitProduct p (p*L) ((p : ℚ)*x) := by
  have hh := product_scale hp L x
  unfold quotientProduct at *
  rw [prod_range_succ, prod_range_succ, hh, scale_div hp]
  ring

private theorem adjacent_eq_product {N k : ℕ} (hk : 0 < k) :
    (adjacentBinomial N k : ℚ) = quotientProduct k (N : ℚ) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := Nat.ascFactorial_eq_factorial_mul_choose' (N+1) l
  rw [show N+1+l-1=N+l by omega] at h
  have hq : ((N+1).ascFactorial l : ℚ) = (l ! : ℚ)*((N+l).choose l : ℚ) := by
    exact_mod_cast h
  have hfact : (l ! : ℚ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  have hh : ((N+l).choose l : ℚ) = ((N+1).ascFactorial l : ℚ)/(l ! : ℚ) := by
    apply (eq_div_iff hfact).2
    linarith
  simp only [quotientProduct,adjacentBinomial,Nat.add_succ,Nat.succ_sub_one]
  rw [hh,Nat.ascFactorial_eq_prod_range,Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod,Nat.cast_prod,← prod_div_distrib,prod_range_succ']
  simp only [Nat.cast_zero,div_zero,add_zero,mul_one]
  apply prod_congr rfl
  intro j _
  have hden : ((j+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [show N+1+j=N+(j+1) by omega,Nat.cast_add,add_div,div_self hden]
  ring

private theorem second_eq_product {N k : ℕ} (hk : 0 < k) :
    (secondBinomial N k : ℚ) = (-1)^N*quotientProduct (N+1) (-(2*(k : ℚ))) := by
  have he := descPochhammer_eval_eq_descFactorial ℚ (2*k-1) N
  rw [descPochhammer_eval_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul] at he
  have hfact : (N ! : ℚ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  unfold secondBinomial
  have hq : ((2*k-1).choose N : ℚ) =
      (∏ j ∈ range N, (((2*k-1 : ℕ) : ℚ) - (j : ℚ)))/(N ! : ℚ) := by
    apply (eq_div_iff hfact).2
    linarith
  have hneg : (-1 : ℚ)^N = ∏ _ ∈ range N, (-1 : ℚ) := by rw [prod_const,card_range]
  rw [hq,Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,← prod_div_distrib,
    hneg,quotientProduct,prod_range_succ']
  simp only [Nat.cast_zero,div_zero,add_zero,mul_one]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hj : ((j+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega : 1 ≤ 2*k),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

/-- Exact splitting of the first binomial into its lower-scale value and its unit factors. -/
theorem first_scaling {p N k : ℕ} (hp : 0 < p) (hk : 0 < k) :
    (firstBinomial (p*N) (p*k) : ℚ) =
      (firstBinomial N k : ℚ)*unitProduct p (p*k) ((p*N : ℕ) : ℚ) := by
  have hpk := Nat.mul_pos hp hk
  rw [first_eq_quotient hpk,first_eq_quotient hk,adjacent_eq_product hpk,
    adjacent_eq_product hk,Nat.cast_mul,scale_div hp,product_scale hp]
  ring

/-- Exact splitting of the second binomial, including the cases where it vanishes. -/
theorem second_scaling {p N k : ℕ} (hp : 0 < p) (hpp : Odd p) (hk : 0 < k) :
    (secondBinomial (p*N) (p*k) : ℚ) =
      (secondBinomial N k : ℚ)*unitProduct p (p*N) (-(2*((p*k : ℕ) : ℚ))) := by
  have hpneg : (-1 : ℚ)^p = -1 := hpp.neg_one_pow
  rw [second_eq_product (Nat.mul_pos hp hk),second_eq_product hk,pow_mul,hpneg,
    show -(2*((p*k : ℕ) : ℚ)) = (p : ℚ)*(-(2*(k : ℚ))) by push_cast; ring,
    product_scale_inclusive hp]
  ring


end BalaShiftedBinomial

namespace BalaShiftedBinomial

open Finset DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

private theorem unit_power_bound {w : ℤ} {u : ℚ} (hw : 0 ≤ w) (hu : valGE p w (u-1)) (A : ℕ) :
    valGE p w (u^A-1) ∧ valGE p 0 (u^A) := by
  have h1 : valGE p 0 (1 : ℚ) := by simpa only [Nat.cast_one] using (nat_integral (p := p) 1)
  have h0 : valGE p 0 u := by
    have h := valGE_add (valGE_mono hw hu) h1
    rwa [sub_add_cancel] at h
  have hp := powers_congruent h0 h1 hu A
  exact ⟨by simpa only [one_pow] using hp,
    by simpa only [mul_zero] using power_valuation h0 A⟩

private theorem lower_first_bound {N k r : ℕ} (hk : 0 < k)
    (hN : p^r ∣ p*N) :
    valGE p ((r : ℤ)-(min r (padicValNat p (p*k)) : ℕ)) (firstBinomial N k : ℚ) := by
  have hp : p.Prime := Fact.out
  by_cases ht : r ≤ padicValNat p (p*k)
  · simp only [min_eq_left ht, sub_self]
    exact nat_integral _
  rw [min_eq_right (by omega)]
  rw [first_eq_quotient hk]
  have he : (N : ℚ)/(k : ℚ) = ((p*N : ℕ) : ℚ)/((p*k : ℕ) : ℚ) := by
    rw [Nat.cast_mul,scale_div hp.pos]
  rw [he, div_eq_mul_inv]
  have hi : valGE p (-(padicValNat p (p*k) : ℤ)) (((p*k : ℕ) : ℚ)⁻¹) := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  simpa only [add_zero, sub_eq_add_neg] using
    valGE_mul (valGE_mul (nat_of_pow_dvd hN) hi) (nat_integral (adjacentBinomial N k))

/-- After scaling, a summand indexed by a positive multiple of the prime has the cubic precision. -/
theorem scaled_summand {N k A B r : ℕ} (hA : 2 ≤ A) (hpos : 0 < N) (hk : 0 < k)
    (hr : 0 < r) (hp5 : 5 ≤ p) (hN : p^r ∣ p*N) :
    valGE p (3*(r : ℤ)) ((summand A B (p*N) (p*k) : ℚ)-(summand A B N k : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let t := min r (padicValNat p (p*k))
  have hpk := Nat.mul_pos hp.pos hk
  have htdiv : p^t ∣ p*k :=
    (padicValNat_dvd_iff_le hpk.ne').2 (min_le_right _ _)
  have ht0 : 0 < t := by
    have h := one_le_padicValNat_of_dvd hpk.ne' (dvd_mul_right p k)
    dsimp [t]
    omega
  have htr : t ≤ r := min_le_left _ _
  let U := unitProduct p (p*k) ((p*N : ℕ) : ℚ)
  let V := unitProduct p (p*N) (-(2*((p*k : ℕ) : ℚ)))
  let w : ℤ := (r : ℤ)+2*t
  have hU : valGE p w (U-1) := by
    have hu := unit_product_bound ht0 hr hp5 htdiv (nat_of_pow_dvd hN)
    exact valGE_mono (by dsimp [w]; omega) hu
  have hV : valGE p w (V-1) := by
    have hkval := nat_of_pow_dvd htdiv
    have htwo : valGE p 0 (2 : ℚ) := by simpa only [Nat.cast_ofNat] using nat_integral (p := p) 2
    have hv : valGE p (t : ℤ) (-(2*((p*k : ℕ) : ℚ))) := by
      simpa only [zero_add] using valGE_neg (valGE_mul htwo hkval)
    have hv' := unit_product_bound hr ht0 hp5 hN hv
    exact valGE_mono (by dsimp [w]; omega) hv'
  have hw : 0 ≤ w := by dsimp [w]; omega
  have hUP := unit_power_bound hw hU A
  have hVP := unit_power_bound hw hV B
  have hprod : valGE p w (U^A*V^B-1) := by
    rw [show U^A*V^B-1 = (U^A-1)*V^B+(V^B-1) by ring]
    exact valGE_add (by simpa only [add_zero] using valGE_mul hUP.1 hVP.2) hVP.1
  have hbase := valGE_mul (power_valuation (lower_first_bound hk hN) A)
    (power_valuation (nat_integral (p := p) (secondBinomial N k)) B)
  rw [cast_summand_pos (Nat.mul_pos hp.pos hpos) hpk,cast_summand_pos hpos hk,
    first_scaling hp.pos hk,second_scaling hp.pos hodd hk]
  change valGE p _ (((firstBinomial N k : ℚ)*U)^A*((secondBinomial N k : ℚ)*V)^B -
    (firstBinomial N k : ℚ)^A*(secondBinomial N k : ℚ)^B)
  simp only [mul_pow]
  rw [show (firstBinomial N k : ℚ)^A*U^A*((secondBinomial N k : ℚ)^B*V^B) -
      (firstBinomial N k : ℚ)^A*(secondBinomial N k : ℚ)^B =
      ((firstBinomial N k : ℚ)^A*(secondBinomial N k : ℚ)^B)*(U^A*V^B-1) by ring]
  apply valGE_mono _ (valGE_mul hbase hprod)
  simp only [mul_zero,add_zero]
  change 3*(r : ℤ) ≤ (A : ℤ)*((r : ℤ)-(t : ℤ))+w
  have he : (2 : ℤ)*((r : ℤ)-(t : ℤ)) ≤ (A : ℤ)*((r : ℤ)-(t : ℤ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by omega)
  dsimp [w]
  omega

omit [Fact p.Prime] in
private theorem summand_at_zero (A B N : ℕ) : summand A B N 0 = ((-1 : ℤ)^N)^B := by
  simp [summand,Ring.choose_neg',Ring.multichoose_one,Units.smul_def,Int.coe_negOnePow_natCast]

private theorem scaled_summand_all {N k A B r : ℕ} (hA : 2 ≤ A) (hpos : 0 < N)
    (hr : 0 < r) (hp5 : 5 ≤ p) (hN : p^r ∣ p*N) :
    valGE p (3*(r : ℤ)) ((summand A B (p*N) (p*k) : ℚ)-(summand A B N k : ℚ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hp : p.Prime := Fact.out
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have h : (-1 : ℤ)^p = -1 := hodd.neg_one_pow
    simp [summand_at_zero,pow_mul,h,valGE]
  exact scaled_summand hA hpos (Nat.pos_of_ne_zero hk) hr hp5 hN

private theorem int_modEq_of_valGE {v : ℕ} {a b : ℤ}
    (h : valGE p (v : ℤ) ((a : ℚ)-(b : ℚ))) : a ≡ b [ZMOD (p : ℤ)^v] := by
  rw [Int.modEq_iff_dvd]
  rcases h with heq | hv
  · have hn : a = b := by exact_mod_cast sub_eq_zero.mp heq
    simp [hn]
  by_cases hab : a-b = 0
  · have he := sub_eq_zero.mp hab
    simp [he]
  have hcast : ((a-b : ℤ) : ℚ) = (a : ℚ)-(b : ℚ) := by exact Int.cast_sub _ _
  rw [← hcast,padicValRat.of_int,padicValInt] at hv
  have hpos : (a-b).natAbs ≠ 0 := by exact fun h₀ => hab (Int.natAbs_eq_zero.mp h₀)
  have hn := (padicValNat_dvd_iff_le hpos).2 (by exact_mod_cast hv)
  have hD : (p : ℤ)^v ∣ a-b := Int.dvd_natAbs.mp (by exact_mod_cast hn)
  rw [← neg_sub]
  exact dvd_neg.mpr hD

/-- Adjacent terms in the prime-power tower agree to cubic precision. -/
theorem adjacent_congruence {N A B r : ℕ} (hA : 2 ≤ A) (hpos : 0 < N) (hr : 0 < r)
    (hp5 : 5 ≤ p) (hN : p^r ∣ p*N) :
    sequence A B (p*N) ≡ sequence A B N [ZMOD (p : ℤ)^(3*r)] := by
  have hp : p.Prime := Fact.out
  apply int_modEq_of_valGE
  push_cast
  unfold sequence
  simp only [Int.cast_sum]
  change valGE p ((3 : ℤ)*(r : ℤ))
    ((∑ k ∈ range (p*N+1), (summand A B (p*N) k : ℚ))-
      ∑ k ∈ range (N+1), (summand A B N k : ℚ))
  have he (k : ℕ) : (summand A B (p*N) k : ℚ) =
      unitTerm p A B (p*N) k+(if p ∣ k then (summand A B (p*N) k : ℚ) else 0) := by
    by_cases hk : p ∣ k <;> simp [unitTerm,hk]
  have hsplit : (∑ k ∈ range (p*N+1), (summand A B (p*N) k : ℚ)) =
      (∑ k ∈ range (p*N+1), unitTerm p A B (p*N) k) +
      ∑ k ∈ range (p*N+1), if p ∣ k then (summand A B (p*N) k : ℚ) else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun k _ => he k)
  rw [hsplit, add_sub_assoc]
  apply valGE_add (unit_shell hA (Nat.mul_pos hp.pos hpos) hp5 hN)
  have hEq : (∑ k ∈ range (p*N+1), if p ∣ k then (summand A B (p*N) k : ℚ) else 0) =
      ∑ k ∈ range (N+1), (summand A B (p*N) (p*k) : ℚ) := by
    have h := AperyOdd.multiples_sum (n := N) (fun k => (summand A B (p*N) (p*k) : ℚ)) hp.pos
    simp_rw [show ∀ k, (if p ∣ k then (summand A B (p*N) (p*(k/p)) : ℚ) else 0) =
        if p ∣ k then (summand A B (p*N) k : ℚ) else 0 from by
      intro k
      by_cases hk : p ∣ k
      · rw [if_pos hk,if_pos hk,Nat.mul_div_cancel' hk]
      · simp [hk]] at h
    exact h
  rw [hEq, ← sum_sub_distrib]
  exact valGE_sum _ _ (fun k _ => scaled_summand_all hA hpos hr hp5 hN)

/-- The full cubic tower for Bala's two-parameter family. -/
theorem cubic_tower {p n r A B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : 2 ≤ A) (hn : 0 < n) (hr : 0 < r) :
    sequence A B (n*p^r) ≡ sequence A B (n*p^(r-1)) [ZMOD (p : ℤ)^(3*r)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have he : p*(n*p^s) = n*p^(s+1) := by rw [pow_succ]; ring
  rw [Nat.succ_sub_one, ← he]
  refine adjacent_congruence hA (Nat.mul_pos hn (pow_pos hp.pos _)) (Nat.succ_pos _) hp5 ?_
  rw [he]
  exact dvd_mul_left _ _


end BalaShiftedBinomial

open BalaShiftedBinomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a365029.main := by
  intro p hp hp5
  have he (n : ℕ) : BalaShiftedBinomial.sequence 2 1 n = OMA.S_oeis_a365029.a n := by
    simp [BalaShiftedBinomial.sequence, BalaShiftedBinomial.summand, OMA.S_oeis_a365029.a]
  constructor
  · rw [← he, ← he]
    exact prime_boundary hp hp5 (by decide) (by decide)
  · intro n r hn hr
    rw [← he, ← he]
    exact cubic_tower hp hp5 (by decide) hn hr
