-- Port: the mod 29 Kronecker evaluation from proofs/RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H1.lean, extended to 125000
import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

open Finset PowerSeries

namespace TauPackB

private def base : ℕ := 2^360
private def index (j : ℕ) : ℤ := (j : ℤ) - 288
private def weight (i : ℤ) : ℕ := if i % 2 = 0 then 1 else 28

private noncomputable def poly : Polynomial ℕ :=
  ∑ j ∈ range 577, Polynomial.monomial (pentagonal (index j)) (weight (index j))

private def pack (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j =>
    acc + (weight (index j) <<< (360 * pentagonal (index j)))) 0

private def packed : ℕ := pack 577

private theorem pack_eq (n : ℕ) :
    pack n = ∑ j ∈ range n, weight (index j) * base ^ pentagonal (index j) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [show pack (n+1) = pack n + (weight (index n) <<< (360 * pentagonal (index n))) by
      simp only [pack, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil],
      sum_range_succ, ih, Nat.shiftLeft_eq, base, ← pow_mul]

private theorem packed_eq : packed = poly.eval base := by
  rw [packed, pack_eq, poly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

private theorem degree_bound {i : ℤ} {n : ℕ} (h : pentagonal i = n) (hn : n < 125000) :
    -288 ≤ i ∧ i ≤ 288 := by
  have hp := two_mul_natCast_pentagonal i
  rw [h] at hp
  have hn' : (n : ℤ) < 125000 := by exact_mod_cast hn
  constructor
  · by_contra! hi
    nlinarith [mul_nonneg (show 0 ≤ -i-288 by omega) (show 0 ≤ -i by omega)]
  · by_contra! hi
    nlinarith [mul_nonneg (show 0 ≤ i-288 by omega) (show 0 ≤ i by omega)]

private theorem weight_cast (i : ℤ) : (weight i : ZMod 29) = (i.negOnePow : ZMod 29) := by
  unfold weight
  split
  · rw [Int.negOnePow_even _ (Int.even_iff.mpr (by assumption))]
    norm_num
  · have hi : Odd i := Int.odd_iff.mpr (by omega)
    rw [Int.negOnePow_odd _ hi]
    decide

private noncomputable def lifted : (ZMod 29)⟦X⟧ :=
  (poly.map (Nat.castRingHom (ZMod 29)) : Polynomial (ZMod 29))

private theorem lifted_coeff (n : ℕ) (hn : n < 125000) :
    coeff n lifted = coeff n (pentagonalSeries (ZMod 29)) := by
  rw [lifted, Polynomial.coeff_coe, Polynomial.coeff_map, poly, Polynomial.finsetSum_coeff]
  push_cast
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i, hi⟩ := h
    obtain ⟨hl, hu⟩ := degree_bound hi hn
    let j := (i+288).toNat
    have hj : index j = i := by unfold j index; omega
    have hjm : j ∈ range 577 := by rw [mem_range]; unfold j; omega
    rw [← hi, coeff_pentagonalSeries_pentagonal]
    rw [Finset.sum_eq_single j]
    · simp [hj, weight_cast]
    · intro k _ hkj
      have hk : index k ≠ i := by
        intro he
        apply hkj
        unfold index at he hj
        omega
      simp [Polynomial.coeff_monomial, pentagonal_inj, hk]
    · exact fun hn => (hn hjm).elim
  · rw [coeff_pentagonalSeries_eq_zero _ h]
    apply Finset.sum_eq_zero
    intro j _
    have hj : pentagonal (index j) ≠ n := fun e => h ⟨_,e⟩
    simp [Polynomial.coeff_monomial, hj]

private theorem poly_pow_coeff (n : ℕ) (hn : n < 125000) :
    ((poly^24).coeff n : ZMod 29) = coeff n (pentagonalSeries (ZMod 29) ^ 24) := by
  have ht : trunc 125000 lifted = trunc 125000 (pentagonalSeries (ZMod 29)) := by
    ext i
    rw [coeff_trunc, coeff_trunc]
    split
    · exact lifted_coeff i (by assumption)
    · rfl
  have ht' : trunc 125000 (lifted ^ 24) = trunc 125000 (pentagonalSeries (ZMod 29) ^ 24) := by
    rw [← trunc_trunc_pow lifted 125000 24, ht, trunc_trunc_pow]
  have hc := congrArg (fun P : Polynomial (ZMod 29) => P.coeff n) ht'
  simp only [coeff_trunc, hn, if_true] at hc
  rw [← hc]
  rw [lifted, ← Polynomial.coe_pow, ← Polynomial.map_pow, Polynomial.coeff_coe,
    Polynomial.coeff_map]
  rfl

private theorem get_digit (P : Polynomial ℕ) (b : ℕ) (hb : 0 < b) (i : ℕ)
    (h : ∀ j, P.coeff j < b) : P.eval b / b^i % b = P.coeff i := by
  induction i generalizing P with
  | zero =>
    rw [pow_zero, Nat.div_one]
    have he := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at he
    rw [← he, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    have he := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at he
    have hd : P.eval b / b = P.divX.eval b := by
      rw [← he, Nat.mul_add_div hb, Nat.div_eq_of_lt (h 0), add_zero]
    rw [show b^(i+1) = b * b^i by rw [pow_succ, Nat.mul_comm],
      ← Nat.div_div_eq_div_mul, hd, ih, Polynomial.coeff_divX]
    intro j
    rw [Polynomial.coeff_divX]
    exact h _

private theorem digit_bound (i : ℕ) : (poly^24).coeff i < base := by
  let P := poly^24
  have h1 : P.coeff i ≤ P.eval 1 := by
    let N := max i P.natDegree + 1
    rw [Polynomial.eval_eq_sum_range' (n := N) (by dsimp [N]; omega) 1]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_range.mpr (by dsimp [N]; omega))
  have hP : poly.eval 1 ≤ 577*28 := by
    rw [poly, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial, one_pow, mul_one]
    calc
      _ ≤ ∑ j ∈ range 577, (28 : ℕ) := Finset.sum_le_sum (by
        intro j _
        unfold weight
        split <;> decide)
      _ = _ := by simp
  have hb : (577*28 : ℕ)^24 < base := by
    calc
      _ < (2^15)^24 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = base := by rw [← pow_mul]; rfl
  have htop : P.eval 1 ≤ (577*28)^24 := by
    simpa only [P, Polynomial.eval_pow] using Nat.pow_le_pow_left hP 24
  exact h1.trans_lt (htop.trans_lt hb)




private def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | v+1 => f (v+1)

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

private def cut (m x : ℕ) : ℕ := x &&& ((1 <<< (360*m))-1)

private theorem cut_eq (m x : ℕ) : cut m x = x % base^m := by
  rw [cut, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, base, ← pow_mul]

private theorem cut_product (m x y : ℕ) :
    cut m (cut m x * cut m y) = cut m (x*y) := by
  simp only [cut_eq]
  exact (Nat.mul_mod x y _).symm

private def square (m x : ℕ) : ℕ := cut m (x*x)

private theorem square_cut (m x : ℕ) : square m (cut m x) = cut m (x*x) :=
  cut_product m x x

private def encodePow (m v : ℕ) : ℕ :=
  force (cut m v) fun u =>
  force (square m u) fun a =>
  force (square m a) fun b =>
  force (square m b) fun c =>
  force (square m c) fun d =>
  cut m (c*d)

private theorem encodePow_eq (m v : ℕ) : encodePow m v = cut m (v^24) := by
  simp only [encodePow, force_eq, square_cut, cut_product]
  congr 1
  ring

private def encoded (m : ℕ) : ℕ := encodePow m packed

private theorem encoded_eq (m : ℕ) : encoded m = cut m (packed^24) :=
  encodePow_eq m packed

private def digit (v n : ℕ) : ℕ := ((v >>> (360*n)) &&& ((1 <<< 360)-1)) % 29

private theorem digit_arith (v n : ℕ) : digit v n = (v / base^n % base) % 29 := by
  rw [digit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    base, ← pow_mul]

private theorem digit_cut (v m n : ℕ) (h : n < m) : digit (cut m v) n = digit v n := by
  rw [digit_arith, digit_arith, cut_eq]
  have he : m = n+(m-n) := by omega
  rw [he, pow_add, Nat.mod_mul_right_div_self]
  have he' : m-n = 1+(m-n-1) := by omega
  rw [he', pow_add, pow_one, Nat.mod_mul_right_mod]

private theorem digit_coeff (m n : ℕ) (h : n < m) :
    digit (encoded m) n = (poly^24).coeff n % 29 := by
  rw [encoded_eq, digit_cut _ _ _ h, digit_arith, packed_eq, ← Polynomial.eval_pow,
    get_digit _ _ (by unfold base; positivity) _ digit_bound]

private theorem euler_mod29 : map (Int.castRingHom (ZMod 29)) (pentagonalSeries ℤ) =
    pentagonalSeries (ZMod 29) := by
  ext n
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [coeff_map]
  · simp [coeff_map, coeff_pentagonalSeries_eq_zero _ hn]

private theorem tau_cast (n : ℕ) (hn : n < 125000) :
    (RamanujanTau.τ (n+1) : ZMod 29) = ((poly^24).coeff n : ZMod 29) := by
  change (Int.castRingHom (ZMod 29)) (coeff (n+1) RamanujanTau.Δ) = _
  rw [← coeff_map, OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.euler_product,
    map_mul, map_X, map_pow, euler_mod29, coeff_succ_X_mul, poly_pow_coeff _ hn]

private def candidates : List ℕ :=
  [70481,92593,96739,105031,120233]

private def divisorFor (j : ℕ) : ℕ :=
  ([2,0,2,3,2,5,2,0,2,3,2,0,2,17,2,3,2,0,2,13,2,3,2,7,2,5,2,3,2,19,2,0,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,17,2,0,2,3,2,0,2,5,2,3,2,11,2,0,2,3,2,5,2,19,2,3,2,13,2,0,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,0,2,151,2,3,2,5,2,13,2,3,2,0,2,11,2,3,2,7,2,29,2,3,2,37,2,5,2,3,2,283,2,7,2,3,2,5,2,241,2,3,2,197,2,0,2,3,2,167,2,0,2,3,2,19,2,5,2,3,2,7,2,0,2,3,2,5,2,43,2,3,2,23,2,7,2,3,2,29,2,11,2,3,2,0,2,5,2,3,2,61,2]: List ℕ)[j]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem primes_checked : ∀ j : Fin 181,
    let p := 691*j.val+690
    let d := divisorFor j.val
    62189 < p → p ≤ 125000 → p ∈ candidates ∨ (2 ≤ d ∧ d < p ∧ d ∣ p) := by
  decide +kernel

private def verify : Bool :=
  force (encoded 125000) (fun v => candidates.all (fun p => digit v (p-1) != 0))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem residues_checked : verify = true := by
  decide +kernel

private theorem residue_ne_zero (p : ℕ) (hp : p ∈ candidates) :
    digit (encoded 125000) (p-1) ≠ 0 := by
  have ha := residues_checked
  rw [verify, force_eq] at ha
  simpa only [ne_eq, bne_iff_ne] using (List.all_eq_true.mp ha) p hp

end TauPackB

open TauPackB in
theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1.H1 := by
  intro p hp hlo hhi hmod _
  have hj : p / 691 < 181 := by omega
  have he : 691*(p/691)+690 = p := by omega
  have hm : p ∈ candidates := by
    have h := primes_checked ⟨p/691,hj⟩
    dsimp only at h
    rw [he] at h
    rcases h hlo hhi with hm | ⟨hd, hlt, hdvd⟩
    · exact hm
    · exact (Nat.not_prime_of_dvd_of_lt hdvd hd hlt hp).elim
  have hr := residue_ne_zero p hm
  have hlt : p-1 < 125000 := by omega
  rw [digit_coeff _ _ hlt] at hr
  intro hz
  have hc := tau_cast (p-1) hlt
  rw [show p-1+1 = p by omega, hz, Int.cast_zero] at hc
  exact hr (Nat.dvd_iff_mod_eq_zero.mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hc.symm))
