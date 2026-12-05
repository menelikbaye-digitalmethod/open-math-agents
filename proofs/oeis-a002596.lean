import OMAStatements.S_oeis_a002596
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Int

open Finset

/-- Individual Legendre summand for Catalan(n-1), using ordinary natural quotients
and signed subtraction. An odd modulus q produces a single terminal interval. -/
theorem catalan_valuation_summand (q m : ℕ) (hq : 3 ≤ q) (ho : q % 2 = 1) :
    ((2 * m / q : ℕ) : ℤ) - (m / q : ℕ) - ((m + 1) / q : ℕ) =
      if (q + 3) / 2 ≤ (m + 1) % q then 1 else 0 := by
  let a := m / q
  let r := m % q
  have hq' : 0 < q := by omega
  have hr : r < q := Nat.mod_lt m hq'
  have hm : m = q * a + r := by dsimp [a, r]; exact (Nat.div_add_mod _ _).symm
  have h2 : (2 * m) / q = 2 * a + 2 * r / q := by
    rw [show 2 * m = q * (2 * a) + 2 * r by rw [hm, Nat.mul_add]; ac_rfl]
    exact Nat.mul_add_div hq' _ _
  have h1 : (m + 1) / q = a + (r + 1) / q := by
    rw [show m + 1 = q * a + (r + 1) by rw [hm, Nat.add_assoc]]
    exact Nat.mul_add_div hq' _ _
  have hm1 : (m + 1) % q = (r + 1) % q := by
    rw [show m + 1 = q * a + (r + 1) by rw [hm, Nat.add_assoc]]
    simp
  rw [h2, h1, hm1]
  change (((2 * a + 2 * r / q : ℕ) : ℤ) - (a : ℤ) - ((a + (r + 1) / q : ℕ) : ℤ)) = _
  by_cases he : r + 1 = q
  · rw [he, Nat.div_self hq', Nat.mod_self]
    have hd : 2 * r / q = 1 := by
      have hlow : 1 ≤ 2 * r / q := (Nat.le_div_iff_mul_le hq').2 (by omega)
      have hhigh : 2 * r / q < 2 := (Nat.div_lt_iff_lt_mul hq').2 (by omega)
      omega
    rw [hd, if_neg (by omega)]
    omega
  · have hlt : r + 1 < q := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    by_cases hh : (q + 3) / 2 ≤ r + 1
    · rw [if_pos hh]
      have hd : 2 * r / q = 1 := by
        have hlow : 1 ≤ 2 * r / q := (Nat.le_div_iff_mul_le hq').2 (by omega)
        have hhigh : 2 * r / q < 2 := (Nat.div_lt_iff_lt_mul hq').2 (by omega)
        omega
      rw [hd]
      omega
    · rw [if_neg hh]
      have hd : 2 * r / q = 0 := Nat.div_eq_of_lt (by omega)
      rw [hd]
      omega

def inTail (q n : ℕ) : Prop := (q + 3) / 2 ≤ n % q

theorem threshold_product (q s : ℕ) (hs : s % 2 = 1) :
    (q * s + 3) / 2 = (s / 2) * q + (q + 3) / 2 := by
  have h : s = 2 * (s / 2) + 1 := by omega
  have hprod : q * s + 3 = 2 * ((s / 2) * q) + (q + 3) := by
    conv_lhs => rw [h]
    ring
  rw [hprod, Nat.mul_add_div (by decide : 0 < 2)]

theorem product_mod_coordinate (q s b r : ℕ)
    (_hq : 0 < q) (hs : 0 < s) (hr : r < q) :
    (b * q + r) % (q * s) = (b % s) * q + r := by
  have hl : b % s * q + r < q * s := by
    have ha := Nat.mod_lt b hs
    have hb : (b % s + 1) * q ≤ s * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.add_mul, one_mul, Nat.mul_comm s q] at hb
    omega
  have he : b * q + r = q * s * (b / s) + (b % s * q + r) := by
    calc
      b * q + r = (s * (b / s) + b % s) * q + r := by
        rw [Nat.div_add_mod]
      _ = _ := by ring
  rw [he, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hl]

/-- Inside a q-tail, entry into a larger qs-tail is determined by the block index,
not the index inside the small tail. -/
theorem inTail_scale (q s b r : ℕ)
    (hq : 0 < q) (hs : 0 < s) (hodd : s % 2 = 1)
    (hr₁ : (q + 3) / 2 ≤ r) (hr₂ : r < q) :
    inTail (q * s) (b * q + r) ↔ s / 2 ≤ b % s := by
  unfold inTail
  rw [threshold_product q s hodd, product_mod_coordinate q s b r hq hs hr₂]
  constructor
  · intro h
    by_contra! hc
    have hm : (b % s + 1) * q ≤ (s / 2) * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.add_mul, one_mul] at hm
    omega
  · intro h
    have hm := Nat.mul_le_mul_right q h
    omega


theorem catalan_factorial_mul (m : ℕ) :
    catalan m * (m + 1).factorial * m.factorial = (2 * m).factorial := by
  calc
    _ = ((m + 1) * catalan m) * m.factorial * m.factorial := by
      rw [Nat.factorial_succ]
      ac_rfl
    _ = _ := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
      simpa [show 2 * m - m = m by omega] using
        Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)

theorem catalan_dvd_iff_tail (p m : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) :
    p ∣ catalan m ↔ ∃ k : ℕ, 0 < k ∧ inTail (p ^ k) (m + 1) := by
  classical
  have hcn : catalan m ≠ 0 := by
    intro h
    have e := catalan_factorial_mul m
    rw [h, zero_mul, zero_mul] at e
    exact Nat.factorial_ne_zero _ e.symm
  have heq := congrArg (fun x : ℕ => x.factorization p) (catalan_factorial_mul m)
  simp only [Nat.factorization_mul (Nat.mul_ne_zero hcn (Nat.factorial_ne_zero (m + 1)))
      (Nat.factorial_ne_zero m), Nat.factorization_mul hcn (Nat.factorial_ne_zero (m + 1)),
    Finsupp.add_apply] at heq
  have hsum (B : ℕ) (hB : max (2 * m) (m + 1) < B) :
      ((catalan m).factorization p : ℤ) =
        ∑ k ∈ Ico 1 B, (if inTail (p ^ k) (m + 1) then (1 : ℤ) else 0) := by
    have hl0 : Nat.log p (2*m) < B := (Nat.log_le_self p (2*m)).trans_lt
      ((le_max_left _ _).trans_lt hB)
    have hl1 : Nat.log p (m+1) < B := (Nat.log_le_self p (m+1)).trans_lt
      ((le_max_right _ _).trans_lt hB)
    have hl2 : Nat.log p m < B := (Nat.log_le_self p m).trans_lt (by omega)
    rw [Nat.factorization_factorial hp hl0, Nat.factorization_factorial hp hl1,
        Nat.factorization_factorial hp hl2] at heq
    have ez : ((catalan m).factorization p : ℤ) +
        (∑ k ∈ Ico 1 B, (((m+1) / p^k : ℕ) : ℤ)) +
        (∑ k ∈ Ico 1 B, ((m / p^k : ℕ) : ℤ)) =
        ∑ k ∈ Ico 1 B, ((2*m / p^k : ℕ) : ℤ) := by exact_mod_cast heq
    calc
      _ = (∑ k ∈ Ico 1 B, ((2*m / p^k : ℕ) : ℤ)) -
          (∑ k ∈ Ico 1 B, ((m / p^k : ℕ) : ℤ)) -
          (∑ k ∈ Ico 1 B, (((m+1) / p^k : ℕ) : ℤ)) := by omega
      _ = _ := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro k hk
        have hk₁ : 1 ≤ k := (mem_Ico.mp hk).1
        have hp₃ : 3 ≤ p := by have := hp.two_le; omega
        have hpₖ : 3 ≤ p ^ k := hp₃.trans (by
          simpa using Nat.pow_le_pow_right hp.pos hk₁)
        have ho : p ^ k % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow]; decide
        rw [catalan_valuation_summand (p ^ k) m hpₖ ho]
        by_cases hh : (p ^ k + 3) / 2 ≤ (m + 1) % p ^ k <;> simp [inTail, hh]
  constructor
  · intro hd
    by_contra! hn
    have hzero : ((catalan m).factorization p : ℤ) = 0 := by
      rw [hsum (max (2*m) (m+1)+1) (by omega)]
      apply sum_eq_zero
      intro k hk
      rw [if_neg (hn k (by have := (mem_Ico.mp hk).1; omega))]
    have := hp.factorization_pos_of_dvd hcn hd
    omega
  · rintro ⟨k, hk, ht⟩
    let B := max (max (2*m) (m+1)) k + 1
    have hkB : k ∈ Ico 1 B := mem_Ico.mpr ⟨hk, by dsimp [B]; omega⟩
    have he := hsum B (by dsimp [B]; omega)
    apply Nat.dvd_of_factorization_pos
    intro h0
    have hpos := Finset.single_le_sum
        (f := fun k => if inTail (p^k) (m+1) then (1:ℤ) else 0)
        (fun j _ => by split <;> decide) hkB
    rw [if_pos ht, ← he, h0] at hpos
    omega


namespace A002596Local

open OMA.S_oeis_a002596

theorem catalan_ratio (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have he := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n+1), ← succ_mul_catalan_eq_centralBinom n] at he
  have hm : (n+1) * ((n+2) * catalan (n+1)) =
      (n+1) * (2*(2*n+1)*catalan n) := by
    calc
      _ = (n+1) * ((n+1+1) * catalan (n+1)) := by rfl
      _ = 2*(2*n+1)*((n+1)*catalan n) := he
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) hm

theorem coeff_formula (n : ℕ) :
    coeff (n+1) = (-1 : ℚ)^n * (catalan n : ℚ) / 2^(2*n+1) := by
  induction n with
  | zero => norm_num [coeff, catalan_zero]
  | succ n ih =>
    rw [coeff, ih, pow_succ (-1 : ℚ)]
    have hratio : ((n : ℚ)+2) * (catalan (n+1):ℚ) =
        2 * (2*(n : ℚ)+1) * (catalan n:ℚ) := by exact_mod_cast catalan_ratio n
    have hdn : (n : ℚ)+2 ≠ 0 := by positivity
    have hcast : ((n+1 : ℕ) : ℚ) + 1 = (n : ℚ) + 2 := by push_cast; ring
    rw [hcast, show 2*(n+1)+1= (2*n+1)+2 by omega, pow_add]
    push_cast
    field_simp
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by omega, pow_add (2 : ℚ) (2 * n) 3]
    linear_combination (4 * (2 : ℚ) ^ (2 * n)) * hratio

end A002596Local


namespace A002596Local

open OMA.S_oeis_a002596

theorem numerator_odd_prime_iff (p m : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (p : ℤ) ∣ (coeff (m+1)).num ↔ p ∣ catalan m := by
  let N : ℤ := (-1 : ℤ)^m * (catalan m : ℤ)
  let D : ℤ := (2 : ℤ)^(2*m+1)
  have hf : coeff (m+1) = Rat.divInt N D := by
    rw [Rat.divInt_eq_div]
    simpa [N,D] using coeff_formula m
  have hd : D ≠ 0 := by dsimp [D]; positivity
  obtain ⟨d,hN,hD⟩ := Rat.num_den_mk hd hf
  have hprime := Nat.prime_iff_prime_int.mp hp
  have no2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h
    have hn : p ∣ (2 : ℕ) := by exact_mod_cast h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hn)
  have noD : ¬ (p : ℤ) ∣ D := fun h => no2 (hprime.dvd_of_dvd_pow h)
  have nod : ¬ (p : ℤ) ∣ d := fun h => noD (hD ▸ h.mul_right _)
  have hsign : ¬ (p : ℤ) ∣ (-1 : ℤ)^m := by
    intro h
    have ha := hprime.dvd_of_dvd_pow h
    have h1 : (p : ℤ) ∣ (1 : ℤ) := by simpa using ha
    exact hprime.not_isUnit (isUnit_of_dvd_one h1)
  have a : (p : ℤ) ∣ N ↔ (p : ℤ) ∣ (coeff (m+1)).num := by
    rw [hN, hprime.dvd_mul]
    simp [nod]
  have b : (p : ℤ) ∣ N ↔ p ∣ catalan m := by
    dsimp [N]
    rw [hprime.dvd_mul]
    simp [hsign, Int.natCast_dvd_natCast]
  exact a.symm.trans b

theorem normalized_den_not_one (m : ℕ) : (coeff (m+1)).den ≠ 1 := by
  intro hden
  let N : ℤ := (-1 : ℤ)^m * (catalan m : ℤ)
  let D : ℤ := (2 : ℤ)^(2*m+1)
  have hf : coeff (m+1) = Rat.divInt N D := by
    rw [Rat.divInt_eq_div]
    simpa [N,D] using coeff_formula m
  have hd : D ≠ 0 := by dsimp [D]; positivity
  obtain ⟨d,hN,hD⟩ := Rat.num_den_mk hd hf
  rw [hden, Nat.cast_one, mul_one] at hD
  have hDdv : D ∣ N := by exact ⟨_, by rw [hN, hD]⟩
  have hNabs : N.natAbs = catalan m := by simp [N, Int.natAbs_mul, Int.natAbs_pow]
  have hDabs : D.natAbs = 2^(2*m+1) := by simp [D, Int.natAbs_pow]
  have hNat : 2^(2*m+1) ∣ catalan m := by
    rw [← hDabs, ← hNabs, Int.natAbs_dvd_natAbs]
    exact hDdv
  have hpos : 0 < catalan m := by
    have h := Nat.centralBinom_pos m
    rw [← succ_mul_catalan_eq_centralBinom] at h
    exact Nat.pos_of_mul_pos_left h
  have hcat : catalan m ≤ 4^m := by
    have e := Nat.centralBinom_le_four_pow m
    rw [← succ_mul_catalan_eq_centralBinom] at e
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < m+1)).trans e
  have hl : 4^m < 2^(2*m+1) := by
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul, pow_succ]
    have h := Nat.pow_pos (by decide : 0 < 2) (n:=2*m)
    omega
  exact (Nat.not_dvd_of_pos_of_lt hpos (hcat.trans_lt hl)) hNat

theorem two_not_dvd_numerator (m : ℕ) : ¬ (2 : ℤ) ∣ (coeff (m+1)).num := by
  intro h
  let N : ℤ := (-1 : ℤ)^m * (catalan m : ℤ)
  let D : ℤ := (2 : ℤ)^(2*m+1)
  have hf : coeff (m+1) = Rat.divInt N D := by
    rw [Rat.divInt_eq_div]
    simpa [N,D] using coeff_formula m
  have hD := Rat.den_dvd N D
  rw [← hf] at hD
  have hpow : (coeff (m+1)).den ∣ (2 : ℕ)^(2*m+1) := by
    dsimp [D] at hD
    exact_mod_cast hD
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpow
  have hjp : 0 < j := by
    by_contra! hz
    have j0 : j = 0 := by omega
    apply normalized_den_not_one m
    simpa [j0] using he
  have hden : 2 ∣ (coeff (m+1)).den := by
    rw [he]
    exact dvd_pow_self 2 (by omega)
  have hnum : 2 ∣ (coeff (m+1)).num.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr h
  have hg := Nat.dvd_gcd hnum hden
  rw [(coeff (m+1)).reduced.gcd_eq_one] at hg
  exact (by decide : ¬ (2 : ℕ) ∣ 1) hg

end A002596Local

namespace A002596Local

open OMA.S_oeis_a002596

def hasTail (p n : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ inTail (p ^ k) n

theorem midpoint_product (q s : ℕ) (hs : s % 2 = 1) :
    (q * s + 1) / 2 = (s / 2) * q + (q + 1) / 2 := by
  have h : s = 2 * (s / 2) + 1 := by omega
  have hprod : q * s + 1 = 2 * ((s / 2) * q) + (q + 1) := by
    conv_lhs => rw [h]
    ring
  rw [hprod, Nat.mul_add_div (by decide : 0 < 2)]

theorem endpoints_small (q s b : ℕ) (hq : 3 ≤ q) (hs : s % 2 = 1) :
    ¬ inTail q (b * (q * s) + (q * s + 1) / 2) ∧
    ¬ inTail q ((b + 1) * (q * s)) := by
  rw [midpoint_product q s hs]
  have hl : (q+1)/2 < q := by omega
  have eq : b * (q * s) + (s/2*q+(q+1)/2) =
      q * (b*s+s/2) + (q+1)/2 := by ring
  rw [eq, inTail, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hl]
  constructor
  · omega
  · unfold inTail
    rw [show (b+1)*(q*s) = q*((b+1)*s) by ring, Nat.mul_mod_right]
    omega

theorem left_big (q s b : ℕ) (hq : 3 ≤ q) (hodd : s % 2 = 1) :
    inTail (q*s) (b*q+(q+1)/2) → s/2 ≤ b%s := by
  intro h
  have hs : 0 < s := by omega
  unfold inTail at h
  rw [threshold_product q s hodd, product_mod_coordinate q s b _ (by omega) hs (by omega)] at h
  by_contra! hc
  have hmul : (b%s+1)*q ≤ (s/2)*q := Nat.mul_le_mul_right q (by omega)
  rw [Nat.add_mul, one_mul] at hmul
  omega

theorem right_big (q s b : ℕ) (hq : 3 ≤ q) (hodd : s % 2 = 1) :
    inTail (q*s) ((b+1)*q) → s/2 ≤ b%s := by
  intro h
  have hs : 0 < s := by omega
  unfold inTail at h
  rw [threshold_product q s hodd,
    show (b+1)*q = (b+1)*q+0 by simp,
    product_mod_coordinate q s (b+1) 0 (by omega) hs (by omega), Nat.add_zero] at h
  by_contra! hc
  have hrem : (b+1)%s = b%s+1 := by
    have hlt : b%s+1 < s := by omega
    calc
      _ = (b%s+1)%s := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < s by omega)]
      _ = _ := Nat.mod_eq_of_lt hlt
  rw [hrem] at h
  have hm : (b%s+1)*q ≤ (s/2)*q := Nat.mul_le_mul_right q (by omega)
  omega

theorem odd_power_value (p i : ℕ) (po : p % 2 = 1) : (p^i)%2 = 1 := by
  rw [Nat.pow_mod, po, one_pow]
  decide

theorem power_at_least (p i : ℕ) (hp : 3 ≤ p) (hi : 0 < i) : 3 ≤ p^i := by
  exact hp.trans (by simpa using Nat.pow_le_pow_right (show 0<p by omega) (show 1≤i by omega))

theorem mod_left_tail (q b r : ℕ) (hr : r < q) : (b*q+r)%q = r := by
  rw [Nat.mul_comm b q, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

end A002596Local

namespace A002596Local

open OMA.S_oeis_a002596

def blockTail (p j l : ℕ) : Prop :=
  0 < l ∧ ¬ hasTail p j ∧ (∀ i : ℕ, j < i → i ≤ j+l → hasTail p i) ∧
   ¬ hasTail p (j+l+1)

theorem buildBlock (p k b r : ℕ) (hp : 3 ≤ p) (po : p % 2 = 1) (hk : 0 < k)
    (hr : (p^k+3)/2 ≤ r) (hr' : r < p^k)
    (hmax : ∀ i, k < i → ¬ inTail (p^i) (b*p^k+r)) :
    blockTail p (b*p^k+(p^k+1)/2) ((p^k-3)/2) := by
  let q := p^k
  change (q+3)/2 ≤ r at hr
  change r < q at hr'
  change (∀ i, k<i → ¬ inTail (p^i) (b*q+r)) at hmax
  change blockTail p (b*q+(q+1)/2) ((q-3)/2)
  have hq : 3 ≤ q := power_at_least p k hp hk
  have hqo : q % 2 = 1 := odd_power_value p k po
  have hjoin : b*q+(q+1)/2+(q-3)/2+1 = (b+1)*q := by rw [Nat.add_mul,one_mul]; omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rintro ⟨i,hi,hit⟩
    by_cases hiK : i ≤ k
    · have hqeq : q = p^i*p^(k-i) := by dsimp [q]; rw [← pow_add, show i+(k-i)=k by omega]
      have ns := (endpoints_small (p^i) (p^(k-i)) b (power_at_least p i hp hi)
        (odd_power_value p (k-i) po)).1
      apply ns
      rwa [← hqeq]
    · have heq : p^i = q*p^(i-k) := by dsimp [q]; rw [← pow_add, show k+(i-k)=i by omega]
      rw [heq] at hit
      have hpo := odd_power_value p (i-k) po
      have hs : 0 < p^(i-k) := by positivity
      exact hmax i (by omega) (by
        rw [heq]
        exact (inTail_scale q (p^(i-k)) b r (by omega) hs hpo hr hr').mpr
          (left_big q (p^(i-k)) b hq hpo hit))
  · intro i h1 h2
    refine ⟨k,hk,?_⟩
    change (q+3)/2 ≤ i%q
    let s := i-b*q
    have hs : i = b*q+s := by dsimp [s]; omega
    have hslt : s<q := by dsimp [s]; omega
    rw [hs, mod_left_tail q b s hslt]
    dsimp [s]
    omega
  · rw [hjoin]
    rintro ⟨i,hi,hit⟩
    by_cases hiK : i ≤ k
    · have hqeq : q = p^i*p^(k-i) := by dsimp [q]; rw [← pow_add, show i+(k-i)=k by omega]
      have ns := (endpoints_small (p^i) (p^(k-i)) b (power_at_least p i hp hi)
        (odd_power_value p (k-i) po)).2
      apply ns
      rwa [← hqeq]
    · have heq : p^i = q*p^(i-k) := by dsimp [q]; rw [← pow_add, show k+(i-k)=i by omega]
      rw [heq] at hit
      have hpo := odd_power_value p (i-k) po
      have hs : 0 < p^(i-k) := by positivity
      exact hmax i (by omega) (by
        rw [heq]
        exact (inTail_scale q (p^(i-k)) b r (by omega) hs hpo hr hr').mpr
          (right_big q (p^(i-k)) b hq hpo hit))

theorem exponentBound (p i n : ℕ) (hp : 3 ≤ p) (h : inTail (p^i) n) : i ≤ 2*n := by
  have hh : (p^i+3)/2 ≤ n % p^i := h
  have hl : n % p^i ≤ n := Nat.mod_le _ _
  have hpow : i ≤ p^i := by
    have ht : (2:ℕ)^i ≤ p^i := Nat.pow_le_pow_left (by omega) i
    exact (Nat.lt_two_pow_self (n:=i)).le.trans ht
  omega

theorem classify (p n : ℕ) (hp : 3 ≤ p) (po : p%2=1) (hn : hasTail p n) :
    ∃ k b r : ℕ, 0 < k ∧ n = b*p^k+r ∧ (p^k+3)/2 ≤ r ∧ r < p^k ∧
      (∀ i, k<i → ¬ inTail (p^i) n) ∧
      blockTail p (b*p^k+(p^k+1)/2) ((p^k-3)/2) := by
  classical
  let S := (Icc 1 (2*n)).filter (fun i => inTail (p^i) n)
  have ne : S.Nonempty := by
    obtain ⟨i,hi,ht⟩ := hn
    exact ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,exponentBound p i n hp ht⟩,ht⟩⟩
  let k := S.max' ne
  have hm := mem_filter.mp (S.max'_mem ne)
  have hk : 0 < k := (mem_Icc.mp hm.1).1
  let q := p^k
  have hq : 0 < q := by have := power_at_least p k hp hk; omega
  let b := n/q
  let r := n%q
  have hcoord : n = b*p^k+r := by dsimp [b,r,q]; rw [Nat.mul_comm, Nat.div_add_mod]
  have ht : (p^k+3)/2 ≤ r := hm.2
  have hr : r < p^k := Nat.mod_lt n hq
  have hmax : ∀ i, k<i → ¬ inTail (p^i) n := by
    intro i hi hit
    have hs : i ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,exponentBound p i n hp hit⟩,hit⟩
    exact (Nat.not_lt_of_ge (S.le_max' i hs)) hi
  refine ⟨k,b,r,hk,hcoord,ht,hr,hmax,buildBlock p k b r hp po hk ht hr ?_⟩
  simpa only [← hcoord] using hmax

end A002596Local

namespace A002596Local

open OMA.S_oeis_a002596

theorem sameBlock {p j l j' l' n : ℕ}
    (h : blockTail p j l) (h' : blockTail p j' l')
    (hn : j<n ∧ n≤j+l) (hn' : j'<n ∧ n≤j'+l') : j=j' ∧ l=l' := by
  have hej : j=j' := by
    rcases lt_trichotomy j j' with hj|hj|hj
    · exact (h'.2.1 (h.2.2.1 j' hj (by omega))).elim
    · exact hj
    · exact (h.2.1 (h'.2.2.1 j hj (by omega))).elim
  subst j'
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy l l' with hl|hl|hl
  · exact (h.2.2.2 (h'.2.2.1 (j+l+1) (by omega) (by omega))).elim
  · exact hl
  · exact (h'.2.2.2 (h.2.2.1 (j+l'+1) (by omega) (by omega))).elim

theorem scale_start (p q b : ℕ) (hp : p%2=1) (hq : q%2=1) :
    p*(b*q+(q+1)/2)-(p-1)/2 = b*(q*p)+(q*p+1)/2 := by
  rw [midpoint_product q p hp, Nat.mul_add]
  have hrem : (p-1)/2=p/2 := by omega
  have hmid : (q+1)/2=q/2+1 := by omega
  have hcoef : p*((q+1)/2) = (p/2)*q + (q+1)/2 + p/2 := by
    rw [hmid]
    have pe : p=2*(p/2)+1 := by omega
    have qe : q=2*(q/2)+1 := by omega
    calc
      p*(q/2+1) = (2*(p/2)+1)*(q/2+1) := by congr 1
      _ = p/2*(2*(q/2)+1)+(q/2+1)+p/2 := by ring
      _ = _ := by rw [← qe]
  rw [hrem,hcoef,show p*(b*q)=b*(q*p) by ring]
  omega

theorem blockGrowthTail (p j k : ℕ) (hp : 3 ≤ p) (po : p%2=1) (hk : 0<k)
    (h : blockTail p j ((p^k-3)/2)) :
    blockTail p (p*j-(p-1)/2) ((p^(k+1)-3)/2) := by
  have hx : hasTail p (j+1) := h.2.2.1 _ (by omega) (by have := h.1; omega)
  obtain ⟨e,b,r,he,hn,hr,hr',hmax,hb⟩ := classify p (j+1) hp po hx
  have hq : 3 ≤ p^e := power_at_least p e hp he
  have hqo : (p^e)%2=1 := odd_power_value p e po
  have hinside : b*p^e+(p^e+1)/2 < j+1 ∧
      j+1 ≤ b*p^e+(p^e+1)/2+(p^e-3)/2 := by omega
  obtain ⟨hj,hl⟩ := sameBlock h hb ⟨by omega,by have := h.1; omega⟩ hinside
  have hke : k=e := by
    have hok := odd_power_value p k po
    have hok₁ := power_at_least p k hp hk
    have heq : p^k=p^e := by omega
    rcases lt_trichotomy k e with hk'|hke|hk'
    · exact ((Nat.pow_lt_pow_right (by omega : 1<p) hk').ne heq).elim
    · exact hke
    · exact ((Nat.pow_lt_pow_right (by omega : 1<p) hk').ne heq.symm).elim
  subst e
  let q' := p^(k+1)
  let r' := (q'+3)/2
  have hq' : 0<q' := by dsimp [q']; positivity
  have hcmp : p^k < q' := Nat.pow_lt_pow_right (by omega) (by omega)
  have hrnew : r'<q' := by dsimp [r']; omega
  have hnmax : ∀ i, k+1<i → ¬ inTail (p^i) (b*q'+r') := by
    intro i hi hit
    let d := i-(k+1)
    have hnew : p^i=q'*p^d := by dsimp [q',d]; rw [← pow_add, show k+1+(i-(k+1))=i by omega]
    rw [hnew] at hit
    have hd : 0<p^d := by positivity
    have hodd := odd_power_value p d po
    have hm := (inTail_scale q' (p^d) b r' hq' hd hodd le_rfl hrnew).mp hit
    apply hmax (k+d) (by dsimp [d]; omega)
    rw [hn, pow_add]
    exact (inTail_scale (p^k) (p^d) b r (by positivity) hd hodd hr hr').mpr hm
  rw [hj, scale_start p (p^k) b po hqo, ← pow_succ]
  exact buildBlock p (k+1) b r' hp po (by omega) le_rfl hrnew hnmax

end A002596Local

namespace A002596Local

open OMA.S_oeis_a002596

theorem coeff_odd_prime_tail (p n : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (ho : p % 2 = 1) : (p : ℤ) ∣ (coeff n).num ↔ hasTail p n := by
  cases n with
  | zero =>
    have hpn : ¬ (p : ℤ) ∣ (coeff 0).num := by
      change ¬ (p : ℤ) ∣ (1 : ℤ)
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ∘ isUnit_of_dvd_one
    have htn : ¬ hasTail p 0 := by
      rintro ⟨k,hk,h⟩
      have hq := power_at_least p k (by have := hp.two_le; omega) hk
      unfold inTail at h
      rw [Nat.zero_mod] at h
      omega
    exact iff_of_false hpn htn
  | succ m => exact (numerator_odd_prime_iff p m hp h2).trans (catalan_dvd_iff_tail p m hp ho)

theorem blockTail_iff_blockAfter (p j l : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (ho : p%2=1) : blockTail p j l ↔ blockAfter p j l := by
  simp only [blockTail,blockAfter,coeff_odd_prime_tail p _ hp h2 ho]

theorem squareRootDivisibilityBlocks :
    ∀ p : ℕ, p.Prime →
      (∀ n : ℕ, (p : ℤ) ∣ (coeff n).num →
        ∃ j k : ℕ, 0 < k ∧ j < n ∧ n ≤ j + (p ^ k - 3) / 2 ∧
          blockAfter p j ((p ^ k - 3) / 2)) ∧
      (∀ j k : ℕ, 0 < k → blockAfter p j ((p ^ k - 3) / 2) →
        blockAfter p (p * j - (p - 1) / 2) ((p ^ (k + 1) - 3) / 2)) := by
  intro p hp
  by_cases h2 : p = 2
  · subst p
    have e : ∀ n : ℕ, ¬ (2 : ℤ) ∣ (coeff n).num := by
      intro n
      cases n with
      | zero => decide
      | succ n => exact two_not_dvd_numerator n
    refine ⟨fun n h => (e n h).elim,?_⟩
    intro j k hk hb
    exact (e (j+1) (hb.2.2.1 (j+1) (by omega) (by have := hb.1; omega))).elim
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    have ho : p%2=1 := by
      exact hp.eq_two_or_odd.resolve_left h2
    refine ⟨?_,?_⟩
    · intro n hd
      obtain ⟨k,b,r,hk,hn,hr,hr',hmax,hb⟩ :=
        classify p n h3 ho ((coeff_odd_prime_tail p n hp h2 ho).mp hd)
      refine ⟨b*p^k+(p^k+1)/2,k,hk,?_,?_,(blockTail_iff_blockAfter _ _ _ hp h2 ho).mp hb⟩
      · omega
      · have hqo := odd_power_value p k ho
        omega
    · intro j k hk hb
      apply (blockTail_iff_blockAfter _ _ _ hp h2 ho).mp
      exact blockGrowthTail p j k h3 ho hk ((blockTail_iff_blockAfter _ _ _ hp h2 ho).mpr hb)

end A002596Local

/-! The normalized numerator has the same odd prime divisors as Catalan(n−1).
Legendre summands identify exactly the terminal blocks in prime-power periods.
Larger periods either contain or miss each smaller block, and multiplying the
period preserves maximality at the same block index. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a002596.main :=
  A002596Local.squareRootDivisibilityBlocks
