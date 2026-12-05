import OMAReductions.R_oeis_a028576_R1
import Mathlib

/-!
Step oeis-a028576.R1.H1.
Credit: @Mapika

Statement: for an odd prime p and k, d : ℕ, with x = p^(k+1) d and y = p^k d,
p^(2(k+1)) divides C(2x,x)^2 - C(2y,y)^2 and p^(3(k+1)) divides 3 (C(2x,x)^2 - C(2y,y)^2).

Kind of result: classical lemma (a Jacobsthal-type congruence for central binomial
coefficients; compare Straub, Multivariate Apery numbers and supercongruences of rational
functions, Lemma 5.1, cited in the reduction). The statement is exactly as in the source,
no degenerate case is used.

Proof idea: with t = p^(k+1) d and U the residues in [0, t) prime to p,
C(2t,t) * prod_U i = C(2t/p, t/p) * prod_U (t + i). Pairing i with t - i gives
(t+i)(2t-i) = i(t-i) + 2t^2, so the second-order expansion of the product reduces the
claim to 3 * sum_U (i^2)^(-1) = 0 modulo p^(k+1), which follows by scaling the units
modulo p^(k+1) by 2 (so 4S = S). Hence p^(3(k+1)) divides 3 (C(2x,x) - C(2y,y)).
-/

open Finset
open scoped Nat

namespace H5A028576

/-- Second-order expansion of a product of shifted factors. -/
theorem prod_add_expand {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℤ) (c : ℤ) :
    ∃ R : ℤ, ∏ i ∈ S, (a i + c) =
      ∏ i ∈ S, a i + c * ∑ j ∈ S, ∏ l ∈ S.erase j, a l + c ^ 2 * R := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x S hx ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨a x * R + ∑ j ∈ S, ∏ l ∈ S.erase j, a l + c * R, ?_⟩
    have hE : ∑ j ∈ insert x S, ∏ l ∈ (insert x S).erase j, a l =
        ∏ l ∈ S, a l + a x * ∑ j ∈ S, ∏ l ∈ S.erase j, a l := by
      rw [sum_insert hx, erase_insert hx, mul_sum]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hjx : x ≠ j := fun h => hx (h ▸ hj)
      rw [erase_insert_of_ne hjx, prod_insert (fun h => hx (mem_of_mem_erase h))]
    rw [prod_insert hx, prod_insert hx, hE, hR]
    ring

/-- Central binomial coefficient as a product. -/
theorem choose_fact (n : ℕ) : (2 * n).choose n * n ! = ∏ i ∈ range n, (n + i + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h1
  have h2 : (2 * n)! = n ! * ∏ i ∈ range n, (n + i + 1) := by
    rw [show 2 * n = n + n by ring, ← prod_range_add_one_eq_factorial, prod_range_add,
      prod_range_add_one_eq_factorial]
  have hpos : 0 < n ! := Nat.factorial_pos n
  have : ((2 * n).choose n * n !) * n ! = (∏ i ∈ range n, (n + i + 1)) * n ! := by
    rw [h1, h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos this

/-- Splitting a product over `1..pM` into multiples of `p` and the rest. -/
theorem split (p M : ℕ) (hp : 0 < p) (g : ℕ → ℕ) :
    ∏ i ∈ range (p * M), g (i + 1) =
      (∏ j ∈ range M, g (p * (j + 1))) *
        ∏ i ∈ (range (p * M)).filter (fun i => ¬ p ∣ i), g i := by
  rw [← prod_filter_mul_prod_filter_not (range (p * M)) (fun i => p ∣ i + 1)]
  congr 1
  · refine prod_nbij' (fun i => (i + 1) / p - 1) (fun j => p * (j + 1) - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_range] at hi ⊢
      obtain ⟨hi1, c, hc⟩ := hi
      rw [hc, Nat.mul_div_cancel_left _ hp]
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; omega
        · exact h
      have : p * c ≤ p * M := by omega
      have := Nat.le_of_mul_le_mul_left this hp
      omega
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      have h1 : p * (j + 1) ≤ p * M := Nat.mul_le_mul_left _ (by omega)
      have h2 : 1 ≤ p * (j + 1) := Nat.mul_pos hp (by omega)
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel h2]
      exact dvd_mul_right _ _
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      obtain ⟨hi1, c, hc⟩ := hi
      rw [hc, Nat.mul_div_cancel_left _ hp]
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; omega
        · exact h
      rw [Nat.sub_add_cancel hc1]
      omega
    · intro j hj
      have h2 : 1 ≤ p * (j + 1) := Nat.mul_pos hp (by omega)
      rw [Nat.sub_add_cancel h2, Nat.mul_div_cancel_left _ hp]
      omega
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      obtain ⟨hi1, c, hc⟩ := hi
      rw [hc, Nat.mul_div_cancel_left _ hp]
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; omega
        · exact h
      rw [Nat.sub_add_cancel hc1]
  · refine prod_nbij' (fun i => i + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_range] at hi ⊢
      refine ⟨?_, hi.2⟩
      rcases Nat.lt_or_ge (i + 1) (p * M) with h | h
      · exact h
      · exfalso; apply hi.2
        have : i + 1 = p * M := by omega
        rw [this]; exact dvd_mul_right _ _
    · intro i hi
      simp only [mem_filter, mem_range] at hi ⊢
      have hi0 : i ≠ 0 := by rintro rfl; exact hi.2 (dvd_zero p)
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega)]
      exact hi.2
    · intro i _; simp
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      have hi0 : i ≠ 0 := by rintro rfl; exact hi.2 (dvd_zero p)
      omega
    · intro i _; rfl

/-- `C(2pM, pM) * P = C(2M, M) * Q`. -/
theorem key_identity (p M : ℕ) (hp : 0 < p) :
    (2 * (p * M)).choose (p * M) * ∏ i ∈ (range (p * M)).filter (fun i => ¬ p ∣ i), i =
      (2 * M).choose M * ∏ i ∈ (range (p * M)).filter (fun i => ¬ p ∣ i), (p * M + i) := by
  set U := (range (p * M)).filter (fun i => ¬ p ∣ i)
  have hA := choose_fact (p * M)
  have hF : (p * M)! = (∏ j ∈ range M, p * (j + 1)) * ∏ i ∈ U, i := by
    rw [← prod_range_add_one_eq_factorial]
    exact split p M hp (fun i => i)
  have hT : ∏ i ∈ range (p * M), (p * M + i + 1) =
      (∏ j ∈ range M, (p * M + p * (j + 1))) * ∏ i ∈ U, (p * M + i) :=
    split p M hp (fun i => p * M + i)
  have hB := choose_fact M
  have h1 : ∏ j ∈ range M, p * (j + 1) = p ^ M * M ! := by
    rw [prod_mul_distrib, prod_const, card_range, prod_range_add_one_eq_factorial]
  have h2 : ∏ j ∈ range M, (p * M + p * (j + 1)) = p ^ M * ((2 * M).choose M * M !) := by
    rw [hB, show p ^ M = ∏ _j ∈ range M, p by rw [prod_const, card_range], ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => by ring
  rw [hF, h1] at hA
  rw [hT, h2] at hA
  have hpos : 0 < p ^ M * M ! := Nat.mul_pos (Nat.pow_pos hp) (Nat.factorial_pos M)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ M * M ! * ((2 * (p * M)).choose (p * M) * ∏ i ∈ U, i)
      = (2 * (p * M)).choose (p * M) * (p ^ M * M ! * ∏ i ∈ U, i) := by ring
    _ = p ^ M * ((2 * M).choose M * M !) * ∏ i ∈ U, (p * M + i) := hA
    _ = p ^ M * M ! * ((2 * M).choose M * ∏ i ∈ U, (p * M + i)) := by ring

/-- Sums over `p ∤ j < p^m d` of a function of `j mod p^m` are `d` copies of one period. -/
theorem block_sum (p m d : ℕ) (hm : 1 ≤ m) (f : ZMod (p ^ m) → ZMod (p ^ m)) :
    ∑ j ∈ (range (p ^ m * d)).filter (fun j => ¬ p ∣ j), f j =
      d • ∑ j ∈ (range (p ^ m)).filter (fun j => ¬ p ∣ j), f j := by
  rw [sum_filter, sum_filter]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have hd : p ∣ p ^ m * d := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) d
    have h1 : (p ∣ p ^ m * d + x ↔ p ∣ x) := (Nat.dvd_add_right hd)
    have h2 : ((p ^ m * d + x : ℕ) : ZMod (p ^ m)) = (x : ZMod (p ^ m)) := by
      push_cast
      rw [show ((p : ZMod (p ^ m)) ^ m) = ((p ^ m : ℕ) : ZMod (p ^ m)) by push_cast; rfl,
        ZMod.natCast_self]
      ring
    rw [h2]
    simp only [h1]

theorem inv_mul_units {n : ℕ} (a b : ZMod n) (ha : IsUnit a) (hb : IsUnit b) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  apply ZMod.inv_eq_of_mul_eq_one
  calc a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ring
    _ = 1 := by rw [ZMod.mul_inv_of_unit a ha, ZMod.mul_inv_of_unit b hb, one_mul]

/-- The sum of inverse squares of the units modulo `p^m` is killed by `3`. -/
theorem units_sum (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m) :
    3 * ∑ j ∈ (range (p ^ m)).filter (fun j => ¬ p ∣ j), ((j : ZMod (p ^ m)) ^ 2)⁻¹ = 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have cop : ∀ j : ℕ, ¬ p ∣ j → j.Coprime (p ^ m) := fun j hj =>
    Nat.Coprime.pow_right m (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hj))
  set T : ZMod (p ^ m) := ∑ v : (ZMod (p ^ m))ˣ, (((v ^ 2)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) with hTdef
  have hW : ∑ j ∈ (range (p ^ m)).filter (fun j => ¬ p ∣ j), ((j : ZMod (p ^ m)) ^ 2)⁻¹ = T := by
    refine sum_bij' (fun j hj => ZMod.unitOfCoprime j (cop j (mem_filter.mp hj).2))
      (fun v _ => (v : ZMod (p ^ m)).val) ?_ ?_ ?_ ?_ ?_
    · intro j hj; exact mem_univ _
    · intro v _
      simp only [mem_filter, mem_range]
      refine ⟨ZMod.val_lt _, fun hdv => ?_⟩
      have hc := ZMod.val_coe_unit_coprime v
      have : p ∣ Nat.gcd (v : ZMod (p ^ m)).val (p ^ m) :=
        Nat.dvd_gcd hdv (dvd_pow_self p (by omega))
      rw [hc] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hj.1]
    · intro v _
      ext
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    · intro j hj
      rw [← ZMod.inv_coe_unit, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  rw [hW]
  -- scaling by the unit 2
  have c2 : Nat.Coprime 2 (p ^ m) := cop 2 (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp
    Nat.prime_two).mp h))
  set g : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime 2 c2
  have hg : (g : ZMod (p ^ m)) = 2 := by rw [ZMod.coe_unitOfCoprime]; push_cast; rfl
  have hscale : T = ((g ^ 2)⁻¹ : (ZMod (p ^ m))ˣ) * T := by
    have := Equiv.sum_comp (Equiv.mulLeft g) (fun v : (ZMod (p ^ m))ˣ =>
      (((v ^ 2)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)))
    rw [hTdef]
    conv_lhs => rw [← this]
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [Equiv.coe_mulLeft]
    rw [mul_pow, mul_inv, Units.val_mul]
  have h4 : ((g ^ 2 : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 4 := by
    rw [Units.val_pow_eq_pow_val, hg]; norm_num
  have : (4 : ZMod (p ^ m)) * T = T := by
    conv_lhs => rw [hscale, ← mul_assoc, ← h4, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul]
  linear_combination this

theorem dvd_of_dvd_mul_cop (p : ℕ) (hp : p.Prime) (n : ℕ) (x y : ℤ) (hy : ¬ (p : ℤ) ∣ y)
    (h : (p : ℤ) ^ n ∣ x * y) : (p : ℤ) ^ n ∣ x := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc : IsCoprime ((p : ℤ) ^ n) y := (hpz.irreducible.coprime_iff_not_dvd.mpr hy).pow_left
  exact hc.dvd_of_dvd_mul_right h

/-- Jacobsthal-type congruence: `p^(3(k+1)) ∣ 3 (C(2x,x) - C(2y,y))`. -/
theorem main_cong (p k d : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℤ) ^ (3 * (k + 1)) ∣ 3 * (((2 * (p ^ (k + 1) * d)).choose (p ^ (k + 1) * d) : ℤ) -
      ((2 * (p ^ k * d)).choose (p ^ k * d) : ℤ)) := by
  set M := p ^ k * d with hM
  have ht : p ^ (k + 1) * d = p * M := by rw [hM, pow_succ]; ring
  rw [ht]
  set t := p * M with htdef
  set U := (range t).filter (fun i => ¬ p ∣ i) with hU
  set P : ℕ := ∏ i ∈ U, i with hP
  set Q : ℕ := ∏ i ∈ U, (t + i) with hQ
  have hid : (2 * t).choose t * P = (2 * M).choose M * Q := key_identity p M hp.pos
  have hpt : p ∣ t := dvd_mul_right p M
  have memU : ∀ i ∈ U, i < t ∧ ¬ p ∣ i := fun i hi => by
    simpa only [hU, mem_filter, mem_range] using hi
  have refl : ∀ i ∈ U, t - i ∈ U := by
    intro i hi
    obtain ⟨h1, h2⟩ := memU i hi
    have hi0 : i ≠ 0 := by rintro rfl; exact h2 (dvd_zero p)
    simp only [hU, mem_filter, mem_range]
    refine ⟨by omega, fun h => h2 ?_⟩
    have := Nat.dvd_sub hpt h
    rwa [Nat.sub_sub_self h1.le] at this
  have hQ' : Q = ∏ i ∈ U, (t + (t - i)) := by
    refine prod_nbij' (fun i => t - i) (fun i => t - i) refl refl ?_ ?_ ?_
    · intro i hi; exact Nat.sub_sub_self (memU i hi).1.le
    · intro i hi; exact Nat.sub_sub_self (memU i hi).1.le
    · intro i hi; rw [Nat.sub_sub_self (memU i hi).1.le]
  have hP' : P = ∏ i ∈ U, (t - i) := by
    refine prod_nbij' (fun i => t - i) (fun i => t - i) refl refl ?_ ?_ ?_
    · intro i hi; exact Nat.sub_sub_self (memU i hi).1.le
    · intro i hi; exact Nat.sub_sub_self (memU i hi).1.le
    · intro i hi; rw [Nat.sub_sub_self (memU i hi).1.le]
  have hQ2 : Q * Q = ∏ i ∈ U, (i * (t - i) + 2 * t ^ 2) := by
    calc Q * Q = (∏ i ∈ U, (t + i)) * ∏ i ∈ U, (t + (t - i)) := by rw [← hQ']
      _ = _ := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i hi => ?_
        obtain ⟨s, hs⟩ : ∃ s, t = i + s := ⟨t - i, by have := (memU i hi).1; omega⟩
        rw [hs, Nat.add_sub_cancel_left]; ring
  have hP2 : P * P = ∏ i ∈ U, (i * (t - i)) := by
    calc P * P = (∏ i ∈ U, i) * ∏ i ∈ U, (t - i) := by rw [← hP']
      _ = _ := by rw [← prod_mul_distrib]
  set a : ℕ → ℤ := fun i => ((i * (t - i) : ℕ) : ℤ) with ha
  set c : ℤ := 2 * (t : ℤ) ^ 2 with hc
  set E : ℤ := ∑ j ∈ U, ∏ l ∈ U.erase j, a l with hEdef
  obtain ⟨R, hR⟩ := prod_add_expand U a c
  have hQP : (Q : ℤ) * Q = (P : ℤ) * P + c * E + c ^ 2 * R := by
    have e1 : ((Q * Q : ℕ) : ℤ) = ∏ i ∈ U, (a i + c) := by
      rw [hQ2, Nat.cast_prod]
      refine prod_congr rfl fun i _ => ?_
      rw [ha, hc]; push_cast; ring
    have e2 : ((P * P : ℕ) : ℤ) = ∏ i ∈ U, a i := by
      rw [hP2, Nat.cast_prod]
    push_cast at e1 e2
    rw [e1, e2, hR]
  -- the key divisibility of `3 E`
  have hE : (p : ℤ) ^ (k + 1) ∣ 3 * E := by
    have key : ((3 * E : ℤ) : ZMod (p ^ (k + 1))) = 0 := by
      have tz : ((t : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, ← ht]; exact dvd_mul_right _ _
      have cop : ∀ l ∈ U, l.Coprime (p ^ (k + 1)) := fun l hl =>
        Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr (memU l hl).2))
      have unitl : ∀ l ∈ U, IsUnit ((l : ZMod (p ^ (k + 1)))) := fun l hl =>
        (ZMod.isUnit_iff_coprime l _).mpr (cop l hl)
      set f : ℕ → ZMod (p ^ (k + 1)) := fun l => -((l : ZMod (p ^ (k + 1))) ^ 2) with hf
      have fa : ∀ l ∈ U, ((a l : ℤ) : ZMod (p ^ (k + 1))) = f l := by
        intro l hl
        rw [ha, hf]
        simp only [Int.cast_natCast]
        rw [Nat.cast_mul, Nat.cast_sub (memU l hl).1.le, tz]
        ring
      have funit : ∀ l ∈ U, IsUnit (f l) := fun l hl => by
        rw [hf]; exact ((unitl l hl).pow 2).neg
      have hcast : ((3 * E : ℤ) : ZMod (p ^ (k + 1))) =
          3 * ∑ j ∈ U, ∏ l ∈ U.erase j, f l := by
        rw [hEdef]
        push_cast
        congr 1
        refine sum_congr rfl fun j _ => prod_congr rfl fun l hl => fa l (mem_of_mem_erase hl)
      have herase : ∀ j ∈ U, ∏ l ∈ U.erase j, f l = (∏ l ∈ U, f l) * (f j)⁻¹ := by
        intro j hj
        rw [← prod_erase_mul U f hj, mul_assoc, ZMod.mul_inv_of_unit _ (funit j hj), mul_one]
      have hinv : ∀ j ∈ U, (f j)⁻¹ = -(((j : ZMod (p ^ (k + 1))) ^ 2)⁻¹) := by
        intro j hj
        have h1 : f j = (-1) * ((j : ZMod (p ^ (k + 1))) ^ 2) := by rw [hf]; ring
        have hm1 : IsUnit (-1 : ZMod (p ^ (k + 1))) := isUnit_one.neg
        rw [h1, inv_mul_units _ _ hm1 ((unitl j hj).pow 2),
          ZMod.inv_eq_of_mul_eq_one _ (-1) (-1) (by ring)]
        ring
      have hsum : ∑ j ∈ U, ((j : ZMod (p ^ (k + 1))) ^ 2)⁻¹ =
          d • ∑ j ∈ (range (p ^ (k + 1))).filter (fun j => ¬ p ∣ j),
            ((j : ZMod (p ^ (k + 1))) ^ 2)⁻¹ := by
        rw [hU, ← ht]
        exact block_sum p (k + 1) d (by omega) (fun x => (x ^ 2)⁻¹)
      rw [hcast, sum_congr rfl herase, ← mul_sum, sum_congr rfl hinv, sum_neg_distrib, hsum]
      have hu := units_sum p (k + 1) hp hp2 (by omega)
      rw [nsmul_eq_mul]
      linear_combination (-(∏ l ∈ U, f l) * (d : ZMod (p ^ (k + 1)))) * hu
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * E) (p ^ (k + 1))).mp key
    simpa only [Nat.cast_pow] using this
  have htz : (t : ℤ) = (p : ℤ) ^ (k + 1) * d := by rw [← ht]; push_cast; ring
  have h3 : (p : ℤ) ^ (3 * (k + 1)) ∣ 3 * ((Q : ℤ) * Q - P * P) := by
    have hexp : 3 * ((Q : ℤ) * Q - P * P) =
        (2 * (d : ℤ) ^ 2) * (((p : ℤ) ^ (k + 1)) ^ 2 * (3 * E)) +
          (12 * (d : ℤ) ^ 4 * R) * ((p : ℤ) ^ (k + 1)) ^ 4 := by
      rw [hQP, hc, htz]; ring
    rw [hexp]
    apply dvd_add
    · apply Dvd.dvd.mul_left
      rw [show 3 * (k + 1) = 2 * (k + 1) + (k + 1) by ring, pow_add, ← pow_mul, mul_comm (k + 1) 2]
      exact mul_dvd_mul_left _ hE
    · apply Dvd.dvd.mul_left
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
  -- coprimality modulo p
  have hpz : ((t : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpt
  have hfact : Fact p.Prime := ⟨hp⟩
  have hPnz : ((P : ℕ) : ZMod p) ≠ 0 := by
    rw [hP, Nat.cast_prod, prod_ne_zero_iff]
    intro i hi
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (memU i hi).2
  have hQP' : ((Q : ℕ) : ZMod p) = ((P : ℕ) : ZMod p) := by
    rw [hQ, hP, Nat.cast_prod, Nat.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_add, hpz, zero_add]
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hndP : ¬ (p : ℤ) ∣ (P : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact hPnz
  have hndQP : ¬ (p : ℤ) ∣ ((Q : ℤ) + P) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hQP', ← two_mul]
    exact mul_ne_zero h2nz hPnz
  have h4 : (p : ℤ) ^ (3 * (k + 1)) ∣ 3 * ((Q : ℤ) - P) := by
    apply dvd_of_dvd_mul_cop p hp _ _ _ hndQP
    have : 3 * ((Q : ℤ) - P) * (Q + P) = 3 * ((Q : ℤ) * Q - P * P) := by ring
    rw [this]; exact h3
  apply dvd_of_dvd_mul_cop p hp _ _ _ hndP
  have hidz : ((2 * t).choose t : ℤ) * P = ((2 * M).choose M : ℤ) * Q := by exact_mod_cast hid
  have : 3 * (((2 * t).choose t : ℤ) - ((2 * M).choose M : ℤ)) * P =
      ((2 * M).choose M : ℤ) * (3 * ((Q : ℤ) - P)) := by
    linear_combination 3 * hidz
  rw [this]
  exact Dvd.dvd.mul_left h4 _

end H5A028576

theorem H5A028576.final_H1 : ∀ p k d : ℕ, p.Prime → p ≠ 2 →
    let x := p ^ (k + 1) * d
    let y := p ^ k * d
    let difference := ((2 * x).choose x : ℤ) ^ 2 - ((2 * y).choose y : ℤ) ^ 2
    (p : ℤ) ^ (2 * (k + 1)) ∣ difference ∧
    (p : ℤ) ^ (3 * (k + 1)) ∣ 3 * difference := by
  intro p k d hp hp2 x y difference
  have h := H5A028576.main_cong p k d hp hp2
  have hdiff : difference = (((2 * x).choose x : ℤ) - ((2 * y).choose y : ℤ)) *
      (((2 * x).choose x : ℤ) + ((2 * y).choose y : ℤ)) := by
    simp only [difference]; ring
  refine ⟨?_, ?_⟩
  · have hAB : (p : ℤ) ^ (2 * (k + 1)) ∣ ((2 * x).choose x : ℤ) - ((2 * y).choose y : ℤ) := by
      by_cases h3 : p = 3
      · subst h3
        have h' : (3 : ℤ) * 3 ^ (3 * k + 2) ∣ 3 * (((2 * x).choose x : ℤ) - ((2 * y).choose y : ℤ)) := by
          have : (3 : ℤ) * 3 ^ (3 * k + 2) = ((3 : ℕ) : ℤ) ^ (3 * (k + 1)) := by
            push_cast; rw [← pow_succ']; ring_nf
          rw [this]; exact h
        have h'' := Int.dvd_of_mul_dvd_mul_left (by norm_num) h'
        exact dvd_trans (by push_cast; exact pow_dvd_pow _ (by omega)) h''
      · have hnd : ¬ (p : ℤ) ∣ 3 := by
          intro hd
          have : p ∣ 3 := by exact_mod_cast hd
          exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
        have h' : (p : ℤ) ^ (3 * (k + 1)) ∣ (((2 * x).choose x : ℤ) - ((2 * y).choose y : ℤ)) := by
          apply H5A028576.dvd_of_dvd_mul_cop p hp _ _ _ hnd
          have h2 := h
          rw [mul_comm (3 : ℤ) _] at h2
          exact h2
        exact dvd_trans (pow_dvd_pow _ (by omega)) h'
    rw [hdiff]; exact Dvd.dvd.mul_right hAB _
  · rw [hdiff, ← mul_assoc]; exact Dvd.dvd.mul_right h _

theorem OMA.solution : OMA.R_oeis_a028576_R1.H1 := H5A028576.final_H1
