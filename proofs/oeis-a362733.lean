import OMAStatements.S_oeis_a362733
import Mathlib

/-! The prime-three case is new. The cases at primes at least five were proved by
Blanco Gómez (https://doi.org/10.5281/zenodo.23433600). The proof here checks
both ranges using multinomial carry estimates and formal power series. -/

/-! Factorial and carry estimates for the de Bruijn exponential transforms. -/

namespace DeBruijnTernary

variable {ι : Type*}

open Finset
open scoped Nat

local instance instPrimeThreeTernaryValuation : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The central multinomial coefficient `(3n)!/(n!)³`. -/
def central (n : ℕ) : ℕ := (3 * n).choose n * (2 * n).choose n

theorem central_pos (n : ℕ) : 0 < central n :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem central_mul_factorial (n : ℕ) : central n * (n !) ^ 3 = (3 * n) ! := by
  have h₁ := Nat.add_choose_mul_factorial_mul_factorial (2 * n) n
  have h₂ := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [show 2 * n + n = 3 * n by omega, mul_right_comm] at h₁
  rw [show n + n = 2 * n by omega] at h₂
  unfold central
  calc
    _ = (3 * n).choose n * (n ! * ((2 * n).choose n * n ! * n !)) := by ring
    _ = _ := by rw [h₂, ← mul_assoc, h₁]

theorem central_valuation (n : ℕ) :
    padicValNat 3 (central n) = (Nat.digits 3 n).sum := by
  have h := congrArg (padicValNat 3) (central_mul_factorial n)
  rw [padicValNat.mul (central_pos n).ne' (pow_ne_zero _ (Nat.factorial_ne_zero n)),
    padicValNat.pow (n !) 3, padicValNat_factorial_mul n] at h
  have hleg := sub_one_mul_padicValNat_factorial (p := 3) n
  have hd := Nat.digit_sum_le 3 n
  omega

theorem central_valuation_pos {n : ℕ} (hn : 0 < n) : 0 < padicValNat 3 (central n) := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 hn.ne'
  have he := sub_one_mul_padicValNat_factorial (p := 3) n
  rw [central_valuation]
  omega

theorem factorial_valuation_le_sub_two {n : ℕ} (hn : 2 ≤ n) :
    padicValNat 3 (n !) ≤ n - 2 := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 (n := n) (by omega)
  omega

/-- The contribution at one ternary place is the quotient of the sum of remainders. -/
theorem quotient_sum (s : Finset ι) (a : ι → ℕ) (q : ℕ) :
    (∑ i ∈ s, a i) / q =
      (∑ i ∈ s, a i / q) + (∑ i ∈ s, a i % q) / q := by
  have decomp : (∑ i ∈ s, a i) =
      (∑ i ∈ s, a i % q) + (∑ i ∈ s, a i / q) * q := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => (Nat.mod_add_div' (a i) q).symm)
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [decomp, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hq), add_comm]

theorem remainder_sum_positive_quotient (s : Finset ι) (a : ι → ℕ) {q : ℕ}
    (hdiv : q ∣ ∑ i ∈ s, a i)
    (h : ∃ i ∈ s, ¬q ∣ a i) : 0 < (∑ i ∈ s, a i % q) / q := by
  obtain ⟨i, hi, hai⟩ := h
  have hp : 0 < ∑ i ∈ s, a i % q :=
    (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hai)).trans_le
      (single_le_sum (fun j _ => Nat.zero_le (a j % q)) hi)
  have hrem (u : Finset ι) : (∑ j ∈ u, a j % q) % q = (∑ j ∈ u, a j) % q := by
    induction u using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      simp only [sum_cons]
      calc
        _ = (a i % q + (∑ j ∈ s, a j % q) % q) % q := by rw [Nat.add_mod_mod]
        _ = _ := by rw [ih, Nat.mod_add_mod, Nat.add_mod_mod]
  have he := Nat.mod_add_div (∑ j ∈ s, a j % q) q
  rw [hrem s, Nat.mod_eq_zero_of_dvd hdiv, zero_add] at he
  by_contra! hzero
  simp [Nat.eq_zero_of_le_zero hzero] at he
  omega

/-- The excess of the sum of digit sums counts each carry twice. -/
theorem digit_sum_carry (s : Finset ι) (a : ι → ℕ) {b : ℕ}
    (hb : Nat.log 3 (∑ i ∈ s, a i) < b) :
    (∑ i ∈ s, (Nat.digits 3 (a i)).sum) =
      (Nat.digits 3 (∑ i ∈ s, a i)).sum +
        2 * ∑ k ∈ Ico 1 b, (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k := by
  have hlocal : ∀ i ∈ s, 2 * padicValNat 3 ((a i) !) + (Nat.digits 3 (a i)).sum = a i := by
    intro i hi
    have hn := sub_one_mul_padicValNat_factorial (p := 3) (a i)
    have hd := Nat.digit_sum_le 3 (a i)
    omega
  have hs : 2 * (∑ i ∈ s, padicValNat 3 ((a i) !)) +
      (∑ i ∈ s, (Nat.digits 3 (a i)).sum) = ∑ i ∈ s, a i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl hlocal
  have hd := Nat.digit_sum_le 3 (∑ i ∈ s, a i)
  have htotal := sub_one_mul_padicValNat_factorial (p := 3) (∑ i ∈ s, a i)
  have hbalance : padicValNat 3 ((∑ i ∈ s, a i) !) =
      (∑ i ∈ s, padicValNat 3 ((a i) !)) +
        ∑ k ∈ Ico 1 b, (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k := by
    rw [padicValNat_factorial hb]
    conv_lhs => arg 2; ext k; rw [quotient_sum]
    rw [sum_add_distrib, sum_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    exact (padicValNat_factorial
      ((Nat.log_mono_right (single_le_sum (f := a) (fun j _ => Nat.zero_le (a j)) hi)).trans_lt hb)).symm
  have htotal' : 2 * padicValNat 3 ((∑ i ∈ s, a i) !) +
      (Nat.digits 3 (∑ i ∈ s, a i)).sum = ∑ i ∈ s, a i := by omega
  rw [hbalance, Nat.mul_add, add_assoc] at htotal'
  rw [add_comm (2 * ∑ k ∈ Ico 1 b, (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k)] at htotal'
  exact Nat.add_left_cancel (hs.trans htotal'.symm)

/-- A smallest valuation forces a carry at every active place. -/
theorem central_valuation_sum_bound (s : Finset ι) (a : ι → ℕ) {r t : ℕ}
    (hdiv : 3 ^ r ∣ ∑ i ∈ s, a i) (hpos : 0 < ∑ i ∈ s, a i)
    (hmin : ∃ i ∈ s, a i ≠ 0 ∧ padicValNat 3 (a i) = t) :
    1 + 2 * (r - t) ≤ ∑ i ∈ s, padicValNat 3 (central (a i)) := by
  let b := max (r + 1) (Nat.log 3 (∑ i ∈ s, a i) + 1)
  have hb : Nat.log 3 (∑ i ∈ s, a i) < b :=
    (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hc := digit_sum_carry s a hb
  have hds : 1 ≤ (Nat.digits 3 (∑ i ∈ s, a i)).sum := by
    rw [← central_valuation]
    exact Nat.succ_le_of_lt (central_valuation_pos hpos)
  have hsubset : Ico (t + 1) (r + 1) ⊆ Ico 1 b := by
    intro j hj
    rw [mem_Ico] at hj ⊢
    exact ⟨by omega, hj.2.trans_le (le_max_left _ _)⟩
  have hcarry : r - t ≤ ∑ k ∈ Ico 1 b, (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k := by
    calc
      r - t = ∑ k ∈ Ico (t + 1) (r + 1), (1 : ℕ) := by simp [Nat.card_Ico]
      _ ≤ ∑ k ∈ Ico (t + 1) (r + 1), (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k := by
        apply sum_le_sum
        intro k hk
        rw [mem_Ico] at hk
        obtain ⟨i, hi, hia, hit⟩ := hmin
        refine remainder_sum_positive_quotient s a
          ((pow_dvd_pow 3 (by omega : k ≤ r)).trans hdiv) ⟨i, hi, ?_⟩
        intro hd
        have hle := (padicValNat_dvd_iff_le (p := 3) hia).1 hd
        omega
      _ ≤ _ := sum_le_sum_of_subset hsubset
  simp only [central_valuation]
  omega


/-- If the sum has a higher valuation, the smallest valuation occurs twice. -/
theorem exists_second_minimum (s : Finset ι) (a : ι → ℕ) {i : ι} (hi : i ∈ s)
    (hn : ∀ j ∈ s, a j ≠ 0)
    (hmin : ∀ j ∈ s, padicValNat 3 (a i) ≤ padicValNat 3 (a j))
    (hdiv : 3^(padicValNat 3 (a i) + 1) ∣ ∑ j ∈ s, a j) :
    ∃ j ∈ s, j ≠ i ∧ padicValNat 3 (a j) = padicValNat 3 (a i) := by
  classical
  by_contra! h
  have hd : 3^(padicValNat 3 (a i) + 1) ∣ ∑ j ∈ s.erase i, a j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    exact (padicValNat_dvd_iff_le (hn j hj')).2
      (by have := hmin j hj'; have := h j hj' hne; omega)
  rw [← sum_erase_add _ _ hi] at hdiv
  have hdi := (Nat.dvd_add_iff_right hd).2 hdiv
  have := (padicValNat_dvd_iff_le (hn i hi)).1 hdi
  omega

/-- The part sizes supply at least two copies of the largest deficit. -/
theorem deficit_sum_bound (s : Finset ι) (a : ι → ℕ) {i : ι} (hi : i ∈ s)
    (hn : ∀ j ∈ s, a j ≠ 0) (r : ℕ)
    (hlt : ∀ j ∈ s, padicValNat 3 (a j) < r)
    (hmin : ∀ j ∈ s, padicValNat 3 (a i) ≤ padicValNat 3 (a j))
    (hdiv : 3^r ∣ ∑ j ∈ s, a j) :
    2 * (r - padicValNat 3 (a i)) + s.card - 2 ≤
      ∑ j ∈ s, (r - padicValNat 3 (a j)) := by
  classical
  obtain ⟨j, hj, hne, hje⟩ := exists_second_minimum s a hi hn hmin
    ((pow_dvd_pow 3 (by have := hlt i hi; omega)).trans hdiv)
  have hji : j ∈ s.erase i := mem_erase.mpr ⟨hne, hj⟩
  let f : ι → ℕ := fun j => r - padicValNat 3 (a j)
  have hl : ∀ k ∈ (s.erase i).erase j, 1 ≤ f k := by
    intro k hk
    have := hlt k (mem_of_mem_erase (mem_of_mem_erase hk))
    dsimp [f]
    omega
  have hsum : ((s.erase i).erase j).card ≤ ∑ k ∈ (s.erase i).erase j, f k := by
    simpa using sum_le_sum hl
  rw [card_erase_of_mem hji, card_erase_of_mem hi] at hsum
  change _ ≤ ∑ k ∈ s, f k
  rw [← sum_erase_add s f hi, ← sum_erase_add (s.erase i) f hji]
  dsimp [f] at *
  omega

end DeBruijnTernary

/-! The relative factorial block congruence at the exceptional prime three. -/

namespace DeBruijnTernary

variable {ι : Type*}

open Finset

private theorem three_prime_three : Nat.Prime 3 := by decide

private def three_unitIndices (q : ℕ) : Finset ℕ := (range q).filter fun i => ¬3 ∣ i

private theorem three_mem_unitIndices {q i : ℕ} :
    i ∈ three_unitIndices q ↔ i < q ∧ ¬3 ∣ i := by simp [three_unitIndices]

private theorem three_sum_units_inv_sq (t : ℕ) (ht : 0 < t) :
    let R := ZMod (3 ^ t)
    (3 : R) * ∑ u : Rˣ, (((u⁻¹ : Rˣ) : R) ^ 2) = 0 := by
  dsimp
  let R := ZMod (3 ^ t)
  have htwo : IsUnit (2 : R) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow three_prime_three ht).2 (by decide)
  let v : Rˣ := htwo.unit
  have hv : (v : R) = 2 := htwo.unit_spec
  let f : Rˣ → R := fun u => ((u : R) ^ 2)
  have hchange : (∑ u : Rˣ, f (v * u)) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.mulLeft v) (by simp) (fun _ _ => rfl)
  simp only [f, Units.val_mul, hv, mul_pow, ← mul_sum] at hchange
  have h : (3 : R) * ∑ u : Rˣ, f u = 0 := by
    linear_combination hchange
  have hinv : (∑ u : Rˣ, f u⁻¹) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.inv (Rˣ)) (by simp) (fun _ _ => rfl)
  rw [← hinv] at h
  exact h

private theorem three_sum_unitIndices_inv_sq (t : ℕ) (ht : 0 < t) :
    (3 : ZMod (3 ^ t)) * ∑ i ∈ three_unitIndices (3 ^ t), ((i : ZMod (3 ^ t))⁻¹) ^ 2 = 0 := by
  let q := 3 ^ t
  let R := ZMod q
  have : NeZero q := ⟨pow_ne_zero _ (by decide)⟩
  let unitAt (u : Rˣ) : ℕ := ((u : R)).val
  have hsum : (∑ u : Rˣ, ((u⁻¹ : Rˣ) : R)^2) =
      ∑ i ∈ three_unitIndices q, ((i : R)⁻¹)^2 := by
    apply sum_nbij unitAt
    · intro u _
      apply three_mem_unitIndices.mpr
      refine ⟨ZMod.val_lt _, ?_⟩
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow three_prime_three ht).1 (by
        rw [ZMod.natCast_zmod_val]
        exact u.isUnit)
    · intro u _ v _ huv
      apply Units.ext
      change unitAt u = unitAt v at huv
      have hcast := congrArg (fun k : ℕ => (k : R)) huv
      change ((↑((u : R)).val : R)) = ((↑((v : R)).val : R)) at hcast
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    · intro i hi
      obtain ⟨hin, hi3⟩ := three_mem_unitIndices.mp hi
      have hunit : IsUnit (i : R) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow three_prime_three ht).2 hi3
      refine ⟨hunit.unit, mem_univ _, ?_⟩
      simp only [unitAt, hunit.unit_spec, ZMod.val_natCast_of_lt hin]
    · intro u _
      change ((u⁻¹ : Rˣ) : R)^2 = ((↑((u : R)).val : R)⁻¹)^2
      rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
  change (3 : R) * ∑ i ∈ three_unitIndices q, ((i : R)⁻¹)^2 = 0
  rw [← hsum]
  exact three_sum_units_inv_sq t ht

private theorem three_prod_one_add_of_square_zero {R : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) (x : R) (hx : x^2 = 0) :
    ∏ i ∈ s, (1 + x * a i) = 1 + x * ∑ i ∈ s, a i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [prod_cons, sum_cons, ih]
    linear_combination (a i * ∑ j ∈ s, a j) * hx


private theorem three_unitIndices_complement {q i : ℕ} (hq : 3 ∣ q) (hi : i ∈ three_unitIndices q) :
    q - i ∈ three_unitIndices q := by
  rw [three_mem_unitIndices] at hi ⊢
  refine ⟨by omega, ?_⟩
  intro hd
  have h := Nat.dvd_sub hq hd
  have he : q - (q - i) = i := by omega
  exact hi.2 (he ▸ h)

private theorem three_prod_unitIndices_complement {R : Type*} [CommMonoid R]
    {q : ℕ} (hq : 3 ∣ q) (f : ℕ → R) :
    ∏ i ∈ three_unitIndices q, f (q - i) = ∏ i ∈ three_unitIndices q, f i := by
  apply prod_nbij (q - ·)
  · exact fun _ => three_unitIndices_complement hq
  · intro i hi j hj he
    have hi' := (three_mem_unitIndices.mp hi).1
    have hj' := (three_mem_unitIndices.mp hj).1
    change q - i = q - j at he
    omega
  · intro i hi
    exact ⟨q - i, three_unitIndices_complement hq hi, by
      have := (three_mem_unitIndices.mp hi).1
      change q - (q - i) = i
      omega⟩
  · intro _ _
    rfl

private def three_unitBlock (q k : ℕ) : ℕ := ∏ i ∈ three_unitIndices q, (i + k*q)

private theorem three_not_dvd_unitBlock {q : ℕ} (hq : 3 ∣ q) (k : ℕ) :
    ¬3 ∣ three_unitBlock q k := by
  unfold three_unitBlock
  intro hd
  obtain ⟨i, hi, hid⟩ := (three_prime_three.prime.dvd_finsetProd_iff _).1 hd
  exact (three_mem_unitIndices.mp hi).2
    ((Nat.dvd_add_iff_left (m := i) (hq.mul_left k)).2 hid)

private theorem three_inv_castHom {n m : ℕ} (hm : m ∣ n) {x : ZMod n} (hx : IsUnit x) :
    ZMod.castHom hm (ZMod m) x⁻¹ = (ZMod.castHom hm (ZMod m) x)⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  let f := ZMod.castHom hm (ZMod m)
  change f ((u : ZMod n)⁻¹) = (f ↑u)⁻¹
  rw [ZMod.inv_coe_unit]
  change ((Units.map f.toMonoidHom u)⁻¹ : (ZMod m)ˣ).val =
    ((Units.map f.toMonoidHom u).val)⁻¹
  rw [ZMod.inv_coe_unit]

private theorem three_mul_shift_block_squares (t k : ℕ) :
    let q := 3 ^ (t + 1)
    let R := ZMod (3 ^ (3*t + 2))
    (three_unitBlock q k : R)^2 = (three_unitBlock q 0 : R)^2 := by
  dsimp
  let q := 3 ^ (t + 1)
  let m := 3 ^ (3*t + 2)
  let R := ZMod m
  let Q := ZMod q
  have qthree : 3 ∣ q := by simp [q, pow_succ]
  have hqm : q ∣ m := pow_dvd_pow 3 (by omega)
  let reduce : R →+* Q := ZMod.castHom hqm Q
  let a : ℕ → R := fun i => (i : R) * ((q - i : ℕ) : R)
  let S : R := ∑ i ∈ three_unitIndices q, (a i)⁻¹
  have ha : ∀ i ∈ three_unitIndices q, IsUnit (a i) := by
    intro i hi
    have hn := (three_mem_unitIndices.mp hi).2
    have hn' := (three_mem_unitIndices.mp (three_unitIndices_complement qthree hi)).2
    exact ((ZMod.isUnit_natCast_iff_not_dvd_pow three_prime_three (by omega)).2 hn).mul
      ((ZMod.isUnit_natCast_iff_not_dvd_pow three_prime_three (by omega)).2 hn')
  have hreduce : reduce S = -∑ i ∈ three_unitIndices q, ((i : Q)⁻¹)^2 := by
    rw [show S = ∑ i ∈ three_unitIndices q, (a i)⁻¹ from rfl, map_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hiq := (three_mem_unitIndices.mp hi).1
    have hcomp : ((q - i : ℕ) : Q) = -(i : Q) := by
      rw [Nat.cast_sub hiq.le, ZMod.natCast_self, zero_sub]
    have himul : (i : Q) * (i : Q)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow
        three_prime_three (Nat.succ_pos _)).2 (three_mem_unitIndices.mp hi).2)
    change ZMod.castHom hqm Q (a i)⁻¹ = _
    rw [three_inv_castHom hqm (ha i hi)]
    unfold a
    rw [map_mul, map_natCast, map_natCast, hcomp]
    apply (ZMod.inv_eq_of_mul_eq_one q _ _)
    calc
      _ = ((i : Q) * (i : Q)⁻¹)^2 := by ring
      _ = 1 := by rw [himul, one_pow]
  have hredThree : (3 : Q) * reduce S = 0 := by
    rw [hreduce, mul_neg, three_sum_unitIndices_inv_sq t.succ (Nat.succ_pos _), neg_zero]
  have : NeZero m := ⟨pow_ne_zero _ (by decide)⟩
  have hv : ((S.val : ℕ) : R) = S := ZMod.natCast_zmod_val S
  have hdiv : q ∣ 3 * S.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hr : reduce S = (S.val : Q) := by
      calc
        reduce S = reduce (S.val : R) := congrArg reduce hv.symm
        _ = _ := map_natCast reduce _
    rwa [← hr]
  have hvsub : 3 ^ t ∣ S.val := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    simpa only [q, pow_succ', Nat.succ_eq_add_one] using hdiv
  have hsqS : (q : R)^2 * S = 0 := by
    rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).2
    have hm : m = q^2 * 3^t := by
      dsimp [m, q]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    obtain ⟨v, he⟩ := hvsub
    refine ⟨v, ?_⟩
    calc
      q ^ 2 * S.val = q ^ 2 * (3 ^ t * v) := congrArg (fun z => q^2 * z) he
      _ = (q ^ 2 * 3 ^ t) * v := by ring
      _ = m * v := congrArg (fun z => z * v) hm.symm
  let x : R := (q : R)^2 * (k : R) * ((k : R) + 1)
  have hx2 : x^2 = 0 := by
    have hpow : (q : R)^4 = 0 := by
      rw [← Nat.cast_pow]
      apply (ZMod.natCast_eq_zero_iff _ _).2
      change 3 ^ (3*t+2) ∣ (3 ^ (t+1))^4
      rw [← pow_mul]
      exact pow_dvd_pow 3 (by omega)
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1))^2 * hpow
  have hxS : x * S = 0 := by
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1)) * hsqS
  have hblock (j : ℕ) : (three_unitBlock q j : R)^2 =
      ∏ i ∈ three_unitIndices q, ((i : R) + (j : R) * (q : R)) *
        (((q-i : ℕ) : R) + (j : R) * (q : R)) := by
    have hcast : (three_unitBlock q j : R) =
        ∏ i ∈ three_unitIndices q, ((i : R) + (j : R) * (q : R)) := by
      unfold three_unitBlock
      rw [Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_mul]
    rw [hcast, pow_two, prod_mul_distrib]
    rw [three_prod_unitIndices_complement qthree (fun i => (i : R) + (j : R) * (q : R))]
  change (three_unitBlock q k : R)^2 = (three_unitBlock q 0 : R)^2
  rw [hblock, hblock]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  calc
    _ = ∏ i ∈ three_unitIndices q, a i * (1 + x * (a i)⁻¹) := by
      apply prod_congr rfl
      intro i hi
      have hadd : ((q-i : ℕ) : R) + (i : R) = (q : R) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (three_mem_unitIndices.mp hi).1.le]
      have hu := ZMod.mul_inv_of_unit (a i) (ha i hi)
      dsimp [a, x] at *
      linear_combination ((k : R) * (q : R)) * hadd -
        ((q : R)^2 * (k : R) * ((k : R) + 1)) * hu
    _ = _ := by rw [prod_mul_distrib, three_prod_one_add_of_square_zero _ _ _ hx2, hxS, add_zero, mul_one]

private theorem three_cast_unitBlock_step (t k : ℕ) :
    let q := 3 ^ (t + 1)
    let R := ZMod (3 ^ (3*t + 2))
    (three_unitBlock q k : R) = (three_unitBlock q 0 : R) := by
  dsimp
  let q := 3 ^ (t + 1)
  let m := 3 ^ (3*t + 2)
  let R := ZMod m
  have hq : 3 ∣ q := by simp [q, pow_succ]
  have hmod3 : (three_unitBlock q k : ZMod 3) = (three_unitBlock q 0 : ZMod 3) := by
    unfold three_unitBlock
    rw [Nat.cast_prod, Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    have hz : (q : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    rw [hz]
    simp
  have hsum : IsUnit ((three_unitBlock q k : R) + (three_unitBlock q 0 : R)) := by
    rw [← Nat.cast_add]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow three_prime_three (by omega)).2
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    rw [hmod3, ← two_mul] at hz
    have htwo : (2 : ZMod 3) ≠ 0 := by decide
    have : Fact (Nat.Prime 3) := ⟨three_prime_three⟩
    have hz' := (mul_eq_zero.mp hz).resolve_left htwo
    exact three_not_dvd_unitBlock hq 0 ((ZMod.natCast_eq_zero_iff _ _).1 hz')
  have he := three_mul_shift_block_squares t k
  change (three_unitBlock q k : R) = (three_unitBlock q 0 : R)
  have hz : ((three_unitBlock q k : R) - (three_unitBlock q 0 : R)) *
      ((three_unitBlock q k : R) + (three_unitBlock q 0 : R)) = 0 := by
    change (three_unitBlock q k : R)^2 = (three_unitBlock q 0 : R)^2 at he
    linear_combination he
  exact sub_eq_zero.mp (hsum.mul_right_cancel (hz.trans (zero_mul _).symm))

private def three_unitBlocks (q n : ℕ) : ℕ :=
  ∏ k ∈ range n, three_unitBlock q k

private theorem three_cast_unitBlocks (t n : ℕ) :
    let q := 3 ^ (t + 1)
    let R := ZMod (3 ^ (3*t + 2))
    (three_unitBlocks q n : R) = (three_unitBlock q 0 : R)^n := by
  dsimp [three_unitBlocks]
  rw [Nat.cast_prod]
  simp_rw [three_cast_unitBlock_step]
  simp

private def three_unitFactorial (n : ℕ) : ℕ :=
  ∏ i ∈ (range n).filter (fun i => ¬3 ∣ i), i

private theorem three_unitFactorial_step {q : ℕ} (hq : 3 ∣ q) (k : ℕ) :
    three_unitFactorial (q*(k+1)) = three_unitFactorial (q*k) * three_unitBlock q k := by
  have hsplit : ((range (q*(k+1))).filter (fun i => ¬3 ∣ i)) =
      ((range (q*k)).filter (fun i => ¬3 ∣ i)) ∪
      ((Ico (q*k) (q*(k+1))).filter (fun i => ¬3 ∣ i)) := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    have hle : q*k ≤ q*(k+1) := by rw [Nat.mul_succ]; omega
    omega
  have hdisj : Disjoint ((range (q*k)).filter (fun i => ¬3 ∣ i))
      ((Ico (q*k) (q*(k+1))).filter (fun i => ¬3 ∣ i)) := by
    apply disjoint_left.2
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  unfold three_unitFactorial
  rw [hsplit, prod_union hdisj, three_unitBlock]
  congr 1
  rw [Nat.mul_succ]
  apply prod_nbij (fun i => i - q*k)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    apply three_mem_unitIndices.mpr
    refine ⟨by omega, ?_⟩
    intro hd
    have he := Nat.sub_add_cancel hi.1.1
    exact hi.2 (he ▸ Nat.dvd_add hd (hq.mul_right k))
  · intro i hi j hj he
    have hi' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hi)).1
    have hj' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hj)).1
    change i - q*k = j - q*k at he
    omega
  · intro i hi
    have hi' := three_mem_unitIndices.mp (Finset.mem_coe.mp hi)
    refine ⟨i+q*k, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact fun hd => hi'.2 ((Nat.dvd_add_iff_left (m := i) (hq.mul_right k)).2 hd)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    rw [mul_comm k q, Nat.sub_add_cancel hi.1.1]

private theorem three_unitFactorial_eq_blocks {q : ℕ} (hq : 3 ∣ q) (k : ℕ) :
    three_unitFactorial (q*k) = three_unitBlocks q k := by
  induction k with
  | zero => simp [three_unitFactorial, three_unitBlocks]
  | succ k ih =>
    rw [three_unitFactorial_step hq, ih]
    exact (prod_range_succ (three_unitBlock q) k).symm


private theorem three_factorial_mul_three (n : ℕ) :
    (3*n).factorial = 3^n * n.factorial * three_unitFactorial (3*n) := by
  induction n with
  | zero => simp [three_unitFactorial]
  | succ n ih =>
    rw [three_unitFactorial_step (dvd_refl 3) n]
    have hf : (3*(n+1)).factorial = (3*n).factorial * (3*n+1) *
        (3*n+2) * (3*(n+1)) := by
      rw [show 3*(n+1) = 3*n+2+1 by omega]
      rw [Nat.factorial_succ, show 3*n+2 = (3*n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hb : three_unitBlock 3 n = (3*n+1)*(3*n+2) := by
      unfold three_unitBlock
      rw [show three_unitIndices 3 = {1, 2} by decide, prod_insert (by decide), prod_singleton]
      ring
    rw [hf, hb, ih, pow_succ, Nat.factorial_succ]
    ring

private theorem three_central_normalized (n : ℕ) :
    central (3*n) * three_unitFactorial (3*n)^3 =
      central n * three_unitFactorial (3*(3*n)) := by
  have hpow : 3^(3*n) = (3^n)^3 := by rw [← pow_mul, mul_comm]
  have h' : (3^n)^3 * (n.factorial)^3 * (central (3*n) * three_unitFactorial (3*n)^3) =
      (3^n)^3 * (n.factorial)^3 * (central n * three_unitFactorial (3*(3*n))) := by
    have he := central_mul_factorial (3*n)
    rw [three_factorial_mul_three (3*n)] at he
    nth_rw 1 [three_factorial_mul_three n] at he
    rw [← central_mul_factorial n, hpow] at he
    linear_combination he
  have hpos : 0 < (3^n)^3 * (n.factorial)^3 := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos h'


private theorem three_unitFactorial_not_dvd (n : ℕ) : ¬3 ∣ three_unitFactorial n := by
  unfold three_unitFactorial
  intro hd
  obtain ⟨i, hi, hid⟩ := (three_prime_three.prime.dvd_finsetProd_iff _).1 hd
  exact (mem_filter.mp hi).2 hid

private theorem three_unitFactorial_pos (n : ℕ) : 0 < three_unitFactorial n :=
  Nat.pos_of_ne_zero (fun h => three_unitFactorial_not_dvd n (h ▸ dvd_zero 3))

private theorem three_unitFactorial_three_ratio_congruence (t n : ℕ) (hn : 3^t ∣ n) :
    let R := ZMod (3^(3*t+2))
    (three_unitFactorial (3*(3*n)) : R) = (three_unitFactorial (3*n) : R)^3 := by
  obtain ⟨k, rfl⟩ := hn
  have h₁ : 3 * (3 ^ t * k) = 3^(t+1)*k := by rw [pow_succ']; ring
  have h₂ : 3 * (3^(t+1) * k) = 3^(t+1) * (3*k) := by ring
  have hq : 3 ∣ 3^(t+1) := by simp [pow_succ]
  dsimp
  rw [h₁, h₂, three_unitFactorial_eq_blocks hq, three_unitFactorial_eq_blocks hq, three_cast_unitBlocks, three_cast_unitBlocks]
  rw [← pow_mul, Nat.mul_comm k 3]

/-- Scaling the index by three preserves the relative coefficient modulo the
power given by the valuation of the index. -/
theorem relative_central_scaling (t n : ℕ) (hn : 3^t ∣ n) :
    let d := (central (3*n) : ℚ) / (central n : ℚ) - 1
    d = 0 ∨ (3*t+2 : ℤ) ≤ padicValRat 3 d := by
  dsimp
  let A := three_unitFactorial (3*(3*n))
  let B := three_unitFactorial (3*n)^3
  let M := 3^(3*t+2)
  have hB : 0 < B := pow_pos (three_unitFactorial_pos _) _
  have hB3 : ¬3 ∣ B := fun h =>
    three_unitFactorial_not_dvd _ (three_prime_three.dvd_of_dvd_pow h)
  have he : (central (3*n) : ℚ) / (central n : ℚ) = (A : ℚ) / (B : ℚ) := by
    apply (div_eq_div_iff (by exact_mod_cast (central_pos n).ne')
      (by exact_mod_cast hB.ne')).2
    exact_mod_cast (three_central_normalized n).trans (mul_comm _ _)
  have hc := three_unitFactorial_three_ratio_congruence t n hn
  change (A : ZMod M) = (three_unitFactorial (3*n) : ZMod M)^3 at hc
  rw [← Nat.cast_pow] at hc
  have hd : (M : ℤ) ∣ (A : ℤ) - (B : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    exact sub_eq_zero.mpr hc
  obtain ⟨z, hz⟩ := hd
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have hf : (A : ℚ) / (B : ℚ) - 1 = (M : ℚ) * (z : ℚ) / (B : ℚ) := by
    have hzq : (A : ℚ) - (B : ℚ) = (M : ℚ) * (z : ℚ) := by exact_mod_cast hz
    rw [← hzq, sub_div, div_self hBq]
  rw [he, hf]
  by_cases hzero : z = 0
  · simp [hzero]
  · right
    have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hzero
    have hM : (M : ℚ) ≠ 0 := by exact_mod_cast (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
    have : Fact (Nat.Prime 3) := ⟨three_prime_three⟩
    rw [div_eq_mul_inv, padicValRat.mul (mul_ne_zero hM hzq) (inv_ne_zero hBq),
      padicValRat.mul hM hzq, padicValRat.inv]
    have hbval : padicValRat 3 (B : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hB3, Nat.cast_zero]
    have hmval : padicValRat 3 (M : ℚ) = 3*t+2 := by
      dsimp [M]
      rw [Nat.cast_pow, padicValRat.pow]
      have hthree := padicValRat.self (p := 3) (by decide : 1 < 3)
      norm_cast at hthree ⊢
      simp [Nat.mul_comm]
    rw [hbval, hmval, padicValRat.of_int]
    omega

end DeBruijnTernary

namespace DeBruijnTernary

variable {ι : Type*}

open Finset
open scoped Nat

local instance instPrimeThreeTernaryProducts : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A lower bound on the valuation, allowing zero as well. -/
def valGE (k : ℤ) (x : ℚ) : Prop := x = 0 ∨ k ≤ padicValRat 3 x

theorem valGE_zero (k : ℤ) : valGE k 0 := Or.inl rfl

theorem valGE_mono {x : ℚ} {k l : ℤ} (hkl : k ≤ l) (hx : valGE l x) : valGE k x :=
  hx.imp_right (hkl.trans ·)

theorem valGE_add {x y : ℚ} {k : ℤ} (hx : valGE k x) (hy : valGE k y) :
    valGE k (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

theorem valGE_neg {x : ℚ} {k : ℤ} (hx : valGE k x) : valGE k (-x) := by
  rcases hx with rfl | hx
  · simp [valGE]
  · exact Or.inr (by rwa [padicValRat.neg])

theorem valGE_sub {x y : ℚ} {k : ℤ} (hx : valGE k x) (hy : valGE k y) :
    valGE k (x-y) := by
  simpa only [sub_eq_add_neg] using valGE_add hx (valGE_neg hy)

theorem valGE_mul {x y : ℚ} {k l : ℤ} (hx : valGE k x) (hy : valGE l y) :
    valGE (k+l) (x*y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [valGE]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [valGE]
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))

theorem valGE_sum {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, valGE k (f i)) :
    valGE k (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [sum_cons]
    exact valGE_add (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

theorem valGE_prod (s : Finset ι) (f : ι → ℚ) (k : ι → ℤ)
    (hf : ∀ i ∈ s, valGE (k i) (f i)) :
    valGE (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [prod_cons, sum_cons]
    exact valGE_mul (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

theorem valGE_prod_sub_one {k : ℤ} (hk : 0 ≤ k) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, valGE k (f i - 1)) :
    valGE k ((∏ i ∈ s, f i) - 1) := by
  induction s using Finset.cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    rw [prod_cons]
    have h₁ := hf i (mem_cons_self _ _)
    have h₂ := ih (fun j hj => hf j (mem_cons_of_mem hj))
    have hf0 : valGE 0 (f i) := by
      have he : f i = (f i - 1) + 1 := by ring
      rw [he]
      exact valGE_add (valGE_mono hk h₁) (by simp [valGE])
    have he : f i * ∏ j ∈ s, f j - 1 = f i * ((∏ j ∈ s, f j) - 1) + (f i - 1) := by ring
    rw [he]
    exact valGE_add (by simpa only [zero_add] using valGE_mul hf0 h₂) h₁

theorem central_valuation_mul_three (n : ℕ) :
    padicValNat 3 (central (3*n)) = padicValNat 3 (central n) := by
  have hval (j : ℕ) : padicValNat 3 (central j) + 2 * padicValNat 3 (j !) = j := by
    have h := sub_one_mul_padicValNat_factorial (p := 3) j
    have hd := Nat.digit_sum_le 3 j
    rw [central_valuation]
    omega
  have h := hval (3*n)
  rw [padicValNat_factorial_mul n] at h
  have h' := hval n
  omega

theorem relative_central_scaling_down {j t : ℕ} (ht : 0 < t)
    (hj : j ≠ 0) (hv : t ≤ padicValNat 3 j) :
    valGE (3*(t : ℤ)-1) ((central (j/3) : ℚ) / (central j : ℚ) - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hd := (padicValNat_dvd_iff_le hj).2 hv
  obtain ⟨n, he⟩ := (dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero t)) hd)
  have hquot : j/3 = n := by rw [he, Nat.mul_div_cancel_left _ (by decide)]
  have hdn : 3^t ∣ n := by
    rw [he, pow_succ'] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide) hd
  let x : ℚ := (central (3*n) : ℚ) / (central n : ℚ)
  have hnum : (central (3*n) : ℚ) ≠ 0 := by exact_mod_cast (central_pos (3*n)).ne'
  have hden : (central n : ℚ) ≠ 0 := by exact_mod_cast (central_pos n).ne'
  have hx : x ≠ 0 := div_ne_zero hnum hden
  have hxval : padicValRat 3 x = 0 := by
    unfold x
    rw [padicValRat.div hnum hden, padicValRat.of_nat, padicValRat.of_nat,
      central_valuation_mul_three, sub_self]
  have hr : (central n : ℚ) / (central (3*n) : ℚ) - 1 = -(x - 1) * x⁻¹ := by
    dsimp [x]
    field_simp
    ring
  have hstep : valGE (3*(t : ℤ)+2) (x - 1) :=
    relative_central_scaling t n hdn
  rw [hquot, he, hr]
  have hxunit : valGE 0 x⁻¹ := Or.inr (by rw [padicValRat.inv, hxval, neg_zero])
  simpa only [Nat.cast_succ, mul_add, Int.reduceMul, add_sub_assoc, Int.reduceSub, add_zero] using
    valGE_mul (valGE_neg hstep) hxunit


/-- The original logarithmic coefficient at a positive index. -/
def alpha (c r j : ℕ) : ℚ := ((c * 3^r : ℕ) : ℚ) * (central j : ℚ) / (j : ℚ)

/-- The coefficient after dilation of the argument by three. -/
def beta (c r j : ℕ) : ℚ :=
  if 3 ∣ j then ((c * 3^r : ℕ) : ℚ) * (central (j/3) : ℚ) / (j : ℚ) else 0

theorem alpha_valuation {c r j : ℕ} (hc : c ≠ 0) (hj : j ≠ 0) :
    padicValRat 3 (alpha c r j) =
      (padicValNat 3 c : ℤ) + (r : ℤ) - (padicValNat 3 j : ℤ) +
        (padicValNat 3 (central j) : ℤ) := by
  have hcp : c * 3^r ≠ 0 := mul_ne_zero hc (pow_ne_zero _ (by decide))
  have hcj := (central_pos j).ne'
  unfold alpha
  rw [padicValRat.div (by positivity) (by exact_mod_cast hj),
    padicValRat.mul (by exact_mod_cast hcp) (by exact_mod_cast hcj)]
  simp only [padicValRat.of_nat, padicValNat.mul hc (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)), padicValNat.pow,
    padicValNat_self, Nat.mul_one, Nat.cast_add]
  ring

theorem beta_eq_alpha_mul_ratio {c r j : ℕ} (hj : 3 ∣ j) :
    beta c r j = alpha c r j * ((central (j/3) : ℚ) / (central j : ℚ)) := by
  unfold beta alpha
  rw [if_pos hj]
  have hcentral : (central j : ℚ) ≠ 0 := by exact_mod_cast (central_pos j).ne'
  by_cases hz : j = 0
  · simp [hz]
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hz
  field_simp

/-- The terms in the exponential with all part valuations below the
dilation level agree termwise at any degree divisible by that level. -/
theorem low_product_congruence (s : Finset ι) (a : ι → ℕ) {c r : ℕ}
    (hc : c ≠ 0) (hpos : ∀ i ∈ s, 0 < a i) (hsum : 0 < ∑ i ∈ s, a i)
    (hdiv : 3^r ∣ ∑ i ∈ s, a i) (hlow : ∀ i ∈ s, padicValNat 3 (a i) < r) :
    valGE ((padicValNat 3 c : ℤ) + 3*r)
      (((∏ i ∈ s, alpha c r (a i)) - (∏ i ∈ s, beta c r (a i))) / (s.card.factorial : ℚ)) := by
  classical
  let v : ι → ℕ := fun i => padicValNat 3 (a i)
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at hsum
  obtain ⟨i, hi, hmin⟩ := exists_min_image s v hs
  let t := v i
  let h := padicValNat 3 c
  have ht : t < r := hlow i hi
  have hne : ∀ j ∈ s, a j ≠ 0 := fun j hj => (hpos j hj).ne'
  obtain ⟨j, hj, hji, _⟩ := exists_second_minimum s a hi hne hmin
    ((pow_dvd_pow 3 (by omega : t+1 ≤ r)).trans hdiv)
  have hs2 : 2 ≤ s.card := one_lt_card.mpr ⟨j, hj, i, hi, hji⟩
  have hdef := deficit_sum_bound s a hi hne r hlow hmin hdiv
  change 2 * (r - t) + s.card - 2 ≤ ∑ j ∈ s, (r - v j) at hdef
  have hdigit := central_valuation_sum_bound s a hdiv hsum ⟨i, hi, hne i hi, rfl⟩
  let A : ℚ := ∏ j ∈ s, alpha c r (a j)
  let B : ℚ := ∏ j ∈ s, beta c r (a j)
  let M := s.card
  let f : ι → ℤ := fun j => (h : ℤ) + ((r - v j : ℕ) : ℤ) + (padicValNat 3 (central (a j)) : ℤ)
  have hA := valGE_prod s (fun j => alpha c r (a j)) f (by
    intro j hj
    right
    rw [alpha_valuation hc (hne j hj)]
    dsimp [f, h, v]
    rw [Nat.cast_sub (Nat.le_of_lt (hlow j hj))]
    omega)
  have hf : (∑ j ∈ s, f j) =
      (M : ℤ)*h + (↑(∑ j ∈ s, (r-v j)) : ℤ) + (↑(∑ j ∈ s, padicValNat 3 (central (a j))) : ℤ) := by
    simp only [f, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum, M]
  rw [hf] at hA
  have haBound : valGE (4 * ((r : ℤ) - t) + 1 + M - 2 + M*h) A := by
    have ht' : t ≤ r := Nat.le_of_lt ht
    have h2 : 2 ≤ 2 * (r - t) + s.card := by omega
    have hhdigit : 1 + 2 * (r-t) ≤ ∑ j ∈ s, padicValNat 3 (central (a j)) := hdigit
    apply valGE_mono _ hA
    have hhdef := Int.ofNat_le.mpr hdef
    have hhDigit := Int.ofNat_le.mpr hhdigit
    simp only [Nat.cast_sub h2, Nat.cast_sub ht', Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] at hhdef hhDigit
    have hlhs : (4 * ((r : ℤ) - t) + 1 + M - 2 + M*h) =
        (M : ℤ)*h + (2*((r : ℤ)-t) + M - 2) + (1 + 2*((r : ℤ)-t)) := by ring
    rw [hlhs]
    exact add_le_add (add_le_add (le_refl _) hhdef) hhDigit
  have hfact : valGE (-(M : ℤ)+2) ((M ! : ℚ)⁻¹) := by
    right
    have hval : padicValRat 3 ((M ! : ℕ) : ℚ) = (padicValNat 3 (M !) : ℤ) :=
      padicValRat.of_nat
    rw [padicValRat.inv, hval]
    have hbound : padicValNat 3 (M !) ≤ M - 2 := factorial_valuation_le_sub_two hs2
    have hf := Int.ofNat_le.mpr hbound
    rw [Nat.cast_sub (show 2 ≤ M from hs2)] at hf
    omega
  by_cases ht0 : t = 0
  · have hb : B = 0 := by
      dsimp [B]
      apply prod_eq_zero hi
      have hi3 : ¬3 ∣ a i := by
        intro hd
        have hv := one_le_padicValNat_of_dvd (hne i hi) hd
        change 1 ≤ t at hv
        omega
      simp [beta, hi3]
    change valGE _ ((A-B) / (M ! : ℚ))
    rw [hb, sub_zero, div_eq_mul_inv]
    apply valGE_mono _ (valGE_mul haBound hfact)
    have hh : (h : ℤ) ≤ (M : ℤ)*h := by
      have hMl : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ s.card by omega)
      simpa using mul_le_mul_of_nonneg_right hMl (Int.natCast_nonneg h)
    change (h : ℤ) + 3*r ≤ _
    simp only [ht0, Nat.cast_zero, sub_zero]
    omega
  · let w : ι → ℚ := fun j => (central (a j/3) : ℚ) / (central (a j) : ℚ)
    have hw : ∀ j ∈ s, valGE (3 * (t : ℤ) - 1) (w j - 1) := fun j hj =>
      relative_central_scaling_down (Nat.pos_of_ne_zero ht0) (hne j hj) (hmin j hj)
    have hw' := valGE_prod_sub_one (by omega : 0 ≤ 3 * (t : ℤ)-1) s w hw
    have hb : B = A * ∏ j ∈ s, w j := by
      dsimp [A, B]
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      apply beta_eq_alpha_mul_ratio
      have hv : t ≤ padicValNat 3 (a j) := hmin j hj
      have hd : 3^1 ∣ a j := (padicValNat_dvd_iff_le (hne j hj)).2 (by omega)
      simpa using hd
    change valGE _ ((A-B) / (M ! : ℚ))
    rw [hb, div_eq_mul_inv]
    have he : A - A * ∏ j ∈ s, w j = A * (-((∏ j ∈ s, w j) - 1)) := by ring
    rw [he]
    apply valGE_mono _ (valGE_mul (valGE_mul haBound (valGE_neg hw')) hfact)
    have hh : (h : ℤ) ≤ (M : ℤ)*h := by
      have hMl : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ s.card by omega)
      simpa using mul_le_mul_of_nonneg_right hMl (Int.natCast_nonneg h)
    change (h : ℤ) + 3*r ≤ _
    omega


theorem cast_nat_valGE (n : ℕ) : valGE (padicValNat 3 n) (n : ℚ) := by
  exact Or.inr (le_of_eq padicValRat.of_nat.symm)

theorem central_step_absolute {n : ℕ} (hn : n ≠ 0) :
    valGE (3 * ((padicValNat 3 n : ℤ) + 1))
      ((central (3*n) : ℚ) - (central n : ℚ)) := by
  have hr := relative_central_scaling (padicValNat 3 n) n pow_padicValNat_dvd
  have hB : valGE 1 (central n : ℚ) := by
    apply valGE_mono _ (cast_nat_valGE (central n))
    exact_mod_cast central_valuation_pos (Nat.pos_of_ne_zero hn)
  have he : (central (3*n) : ℚ) - (central n : ℚ) =
      ((central (3*n) : ℚ) / (central n : ℚ) - 1) * (central n : ℚ) := by
    have hne : (central n : ℚ) ≠ 0 := by exact_mod_cast (central_pos n).ne'
    field_simp
  rw [he]
  exact valGE_mono (by omega) (valGE_mul hr hB)

theorem central_iterate_absolute {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    valGE (3 * ((padicValNat 3 n : ℤ) + 1))
      ((central (3^k*n) : ℚ) - (central n : ℚ)) := by
  induction k with
  | zero => simp [valGE]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have hk : 3^k*n ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hn
    have hval : padicValNat 3 (3^k*n) = k + padicValNat 3 n := by
      rw [padicValNat.mul (pow_ne_zero _ (by decide)) hn, padicValNat.pow,
        padicValNat_self, mul_one]
    have hstep := central_step_absolute hk
    rw [hval] at hstep
    have h := valGE_add (valGE_mono (by omega) hstep) ih
    convert h using 1
    ring

end DeBruijnTernary

namespace DeBruijnTernary

open PowerSeries Finset
open scoped Nat PowerSeries
open PowerSeries.derivative

local instance instPrimeThreeTernarySeries : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Exponentiation of a rational power series with zero constant coefficient. -/
noncomputable abbrev formalExp (f : ℚ⟦X⟧) : ℚ⟦X⟧ := (exp ℚ).subst f

theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n (formalExp f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff (formalExp f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, exp_coeff_sum hf]
  simp

theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ (formalExp f) = derivative ℚ f * formalExp f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))

theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    formalExp (f+g) = formalExp f * formalExp g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply derivative_equation_unique (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc, formalExp_constant hf, formalExp_constant hg]

def lowAlpha (c r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if 3^r ∣ j then 0 else alpha c r j

def lowBeta (c r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if 3^r ∣ j then 0 else beta c r j

theorem low_exp_congruence {c r D : ℕ} (hc : c ≠ 0) (hD : 3^r ∣ D) :
    valGE ((padicValNat 3 c : ℤ) + 3*r)
      (coeff D (formalExp (lowAlpha c r)) - coeff D (formalExp (lowBeta c r))) := by
  have ha : constantCoeff (lowAlpha c r) = 0 := by simp [lowAlpha]
  have hb : constantCoeff (lowBeta c r) = 0 := by simp [lowBeta]
  by_cases hD0 : D = 0
  · subst D
    rw [exp_coeff_sum ha, exp_coeff_sum hb]
    simp [valGE]
  rw [exp_coeff_sum ha, exp_coeff_sum hb, ← sum_sub_distrib]
  apply valGE_sum
  intro M _
  rw [coeff_pow, coeff_pow, mul_sum, mul_sum, ← sum_sub_distrib]
  apply valGE_sum
  intro a ham
  have hs : (∑ j ∈ range M, a j) = D := (mem_finsuppAntidiag.mp ham).1
  by_cases hall : ∀ j ∈ range M, ¬ 3^r ∣ a j
  · have hpos : ∀ j ∈ range M, 0 < a j := by
      intro j hj
      exact Nat.pos_of_ne_zero (fun hz => hall j hj (hz ▸ dvd_zero _))
    have hlow : ∀ j ∈ range M, padicValNat 3 (a j) < r := by
      intro j hj
      by_contra! hv
      exact hall j hj ((padicValNat_dvd_iff_le (hpos j hj).ne').2 hv)
    have haa : (∏ j ∈ range M, coeff (a j) (lowAlpha c r)) = ∏ j ∈ range M, alpha c r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [lowAlpha, hall j hj]
    have hbb : (∏ j ∈ range M, coeff (a j) (lowBeta c r)) = ∏ j ∈ range M, beta c r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [lowBeta, hall j hj]
    rw [haa, hbb, ← mul_sub, one_div, mul_comm ((M.factorial : ℚ)⁻¹), ← div_eq_mul_inv]
    simpa only [card_range] using low_product_congruence (range M) a hc hpos
      (hs ▸ Nat.pos_of_ne_zero hD0) (hs ▸ hD) hlow
  · push Not at hall
    obtain ⟨j, hj, hd⟩ := hall
    have haa : (∏ i ∈ range M, coeff (a i) (lowAlpha c r)) = 0 :=
      prod_eq_zero hj (by simp [lowAlpha, hd])
    have hbb : (∏ i ∈ range M, coeff (a i) (lowBeta c r)) = 0 :=
      prod_eq_zero hj (by simp [lowBeta, hd])
    rw [haa, hbb, mul_zero, sub_zero]
    exact valGE_zero _


theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    (formalExp f).expand q hq = formalExp (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)

theorem coeff_mul_valGE {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, valGE u (coeff i f))
    (hg : ∀ i ≤ n, valGE v (coeff i g)) :
    valGE (u+v) (coeff n (f*g)) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have h := mem_antidiagonal.mp hij
  exact valGE_mul (hf ij.1 (by omega)) (hg ij.2 (by omega))

theorem coeff_pow_valGE {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, valGE u (coeff i f)) (k : ℕ) :
    valGE ((k : ℤ)*u) (coeff n (f^k)) := by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
      split <;> simp [valGE]
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact coeff_mul_valGE (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf

/-- Exponentiating a series whose coefficients are divisible by three to order
`u ≥ 1` preserves that order after subtracting one. -/
theorem formalExp_sub_one_valGE {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, valGE u (coeff i f))
    (n : ℕ) : valGE u (coeff n (formalExp f - 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, formalExp_constant hf0, valGE]
  rw [map_sub, coeff_one, if_neg hn, sub_zero, exp_coeff_sum hf0]
  apply valGE_sum
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one, hn, valGE]
  have hfact : valGE (-(padicValNat 3 (k !) : ℤ)) (1 / (k ! : ℚ)) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hbound := valGE_mul hfact (coeff_pow_valGE (n := n) (fun i _ => hf i) k)
  apply valGE_mono _ hbound
  have hval := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 (n := k) hk0
  have hl : (padicValNat 3 (k !) : ℤ) ≤ (k : ℤ)-1 := by omega
  have hmul : (k : ℤ) - 1 ≤ ((k : ℤ) - 1)*u := by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k : ℤ)-1 by omega))
  linarith

theorem formalExp_integral_of_positive {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, valGE u (coeff i f))
    (n : ℕ) : valGE 0 (coeff n (formalExp f)) := by
  have hdiff := valGE_mono (by omega : 0 ≤ u) (formalExp_sub_one_valGE hu hf0 hf n)
  have hone : valGE 0 (coeff n (1 : ℚ⟦X⟧)) := by
    rw [coeff_one]
    split <;> simp [valGE]
  rw [map_sub] at hdiff
  have h := valGE_add hdiff hone
  rwa [sub_add_cancel] at h

theorem formalExp_congr_of_integral {f g : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (hg : ∀ i, valGE 0 (coeff i (formalExp g)))
    (h : ∀ i, valGE u (coeff i (f-g)))
    (n : ℕ) : valGE u (coeff n (formalExp f - formalExp g)) := by
  have hd0 : constantCoeff (f-g) = 0 := by simp [hf0, hg0]
  have hd : formalExp f = formalExp (f-g) * formalExp g := by
    rw [← formalExp_add hd0 hg0, sub_add_cancel]
  rw [hd, ← sub_one_mul]
  simpa only [add_zero] using (coeff_mul_valGE
    (fun i _ => formalExp_sub_one_valGE hu hd0 h i)
    (fun i _ => hg i) (n := n))

end DeBruijnTernary

namespace DeBruijnTernary

open PowerSeries Finset
open scoped PowerSeries

local instance instPrimeThreeTernaryIntegral : Fact (Nat.Prime 3) := ⟨by decide⟩

private def threeLocal : Subring ℚ where
  carrier := {q | valGE 0 q}
  zero_mem' := valGE_zero 0
  one_mem' := by simp [valGE]
  add_mem' := valGE_add
  neg_mem' := valGE_neg
  mul_mem' := by
    intro x y hx hy
    change valGE 0 (x*y)
    simpa only [add_zero] using valGE_mul hx hy

private theorem local_den {x : ℚ} (hx : valGE 0 x) : ¬3 ∣ x.den := by
  rcases hx with rfl | hx
  · decide
  intro hd
  have hnum : ¬3 ∣ x.num.natAbs := by
    intro hnum
    have hg := Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    omega
  have hv := one_le_padicValNat_of_dvd x.den_ne_zero hd
  rw [padicValRat_def 3 x, padicValInt, padicValNat.eq_zero_of_not_dvd hnum] at hx
  omega

private def localResidue (x : threeLocal) : ZMod 3 := (x.val.num : ZMod 3) / (x.val.den : ZMod 3)

private theorem localResidue_den (x : threeLocal) : (x.val.den : ZMod 3) ≠ 0 :=
  fun h => local_den x.property ((ZMod.natCast_eq_zero_iff _ _).1 h)

private theorem localResidue_mul (x y : threeLocal) :
    localResidue (x*y) = localResidue x * localResidue y := by
  have he := congrArg (fun i : ℤ => (i : ZMod 3)) (Rat.mul_num_den' x.val y.val)
  push_cast at he
  have h₁ := localResidue_den x
  have h₂ := localResidue_den y
  have h₃ := localResidue_den (x*y)
  change (((x.val*y.val).den : ℕ) : ZMod 3) ≠ 0 at h₃
  unfold localResidue
  change (((x.val*y.val).num : ℤ) : ZMod 3) / ((x.val*y.val).den : ZMod 3) = _
  field_simp
  linear_combination he

private theorem localResidue_add (x y : threeLocal) :
    localResidue (x+y) = localResidue x + localResidue y := by
  have he := congrArg (fun i : ℤ => (i : ZMod 3)) (Rat.add_num_den' x.val y.val)
  push_cast at he
  have h₁ := localResidue_den x
  have h₂ := localResidue_den y
  have h₃ := localResidue_den (x+y)
  change (((x.val+y.val).den : ℕ) : ZMod 3) ≠ 0 at h₃
  unfold localResidue
  change (((x.val+y.val).num : ℤ) : ZMod 3) / ((x.val+y.val).den : ZMod 3) = _
  field_simp
  linear_combination he

private def reduction : threeLocal →+* ZMod 3 where
  toFun := localResidue
  map_zero' := by
    change (0 : ZMod 3) / 1 = 0
    simp
  map_one' := by
    change (1 : ZMod 3) / 1 = 1
    simp
  map_add' := localResidue_add
  map_mul' := localResidue_mul

private theorem valGE_one_of_reduction_zero (x : threeLocal) (hx : reduction x = 0) :
    valGE 1 x.val := by
  rcases eq_or_ne x.val 0 with h0 | h0
  · exact Or.inl h0
  right
  change (x.val.num : ZMod 3) / (x.val.den : ZMod 3) = 0 at hx
  have hn : (x.val.num : ZMod 3) = 0 := (div_eq_zero_iff.mp hx).resolve_right (localResidue_den x)
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hn
  have hna : 3 ∣ x.val.num.natAbs := by
    have hcast : (3 : ℤ) ∣ (x.val.num.natAbs : ℤ) := Int.dvd_natAbs.mpr hd
    exact_mod_cast hcast
  have hnum : x.val.num.natAbs ≠ 0 := by
    intro hz
    exact h0 (Rat.zero_of_num_zero (Int.natAbs_eq_zero.mp hz))
  have hval := one_le_padicValNat_of_dvd hnum hna
  rw [padicValRat_def 3 x.val, padicValInt, padicValNat.eq_zero_of_not_dvd (local_den x.property)]
  omega

private theorem zmod_cube (x : ZMod 3) : x^3 = x := by decide +revert

private theorem cube_congr_expand {f : ℚ⟦X⟧} (hf : ∀ i, valGE 0 (coeff i f)) (n : ℕ) :
    valGE 1 (coeff n (f^3 - f.expand 3 (by decide))) := by
  let g : threeLocal⟦X⟧ := PowerSeries.mk (fun i => ⟨coeff i f, hf i⟩)
  have hg : g.map threeLocal.subtype = f := by
    ext i
    simp [g]
  have h : (g^3 - g.expand 3 (by decide)).map reduction = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand]
    have hF : ((g.map reduction).expand 3 (by decide)).map (frobenius (ZMod 3) 3) =
        (g.map reduction)^3 := by
      exact MvPowerSeries.map_frobenius_expand 3 (by decide)
    have hF' : frobenius (ZMod 3) 3 = RingHom.id (ZMod 3) := by
      ext x
      exact zmod_cube x
    rw [hF', PowerSeries.map_id] at hF
    change ((g.map reduction).expand 3 (by decide)) = _ at hF
    rw [hF, sub_self]
  have hn := congrArg (coeff n) h
  rw [coeff_map, map_zero] at hn
  have ho := valGE_one_of_reduction_zero _ hn
  have hMap : (g^3 - g.expand 3 (by decide)).map threeLocal.subtype =
      f^3 - f.expand 3 (by decide) := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hg]
  rw [← hMap, coeff_map]
  exact ho


/-- A coefficient at the first possible degree of the left factor sees
only the constant coefficient of the right factor. -/
private theorem coeff_mul_first {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : ∀ i < n, coeff i f = 0) :
    coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, ← coeff_zero_eq_constantCoeff]
  apply sum_eq_single (n,0)
  · intro p hp hne
    have h := mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      by_contra! hle
      apply hne
      apply Prod.ext <;> omega
    simp [hf p.1 hlt]
  · simp

private theorem cube_first_difference {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hfg : ∀ i < n, coeff i f = coeff i g) :
    coeff n (f^3-g^3) = ((coeff n f) - (coeff n g))*3 := by
  rw [show f^3-g^3 = (f-g)*(f^2 + f*g + g^2) by ring]
  rw [coeff_mul_first (by intro i hi; simp [hfg i hi]), map_sub]
  simp [hf, hg]
  norm_num

/-- The integrality direction of the formal Dieudonné–Dwork criterion
at three, expressed in terms of the multiplicative identity. -/
theorem integral_of_cube_factor {F G : ℚ⟦X⟧}
    (hF : constantCoeff F = 1)
    (hG : ∀ j, valGE 1 (coeff j (G-1)))
    (he : F^3 = F.expand 3 (by decide) * G)
    (n : ℕ) : valGE 0 (coeff n F) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hF, valGE]
    let f : ℚ⟦X⟧ := PowerSeries.mk (fun j => if j < n then coeff j F else 0)
    have hf : ∀ j, valGE 0 (coeff j f) := by
      intro j
      by_cases hj : j < n
      · simpa [f, hj] using ih j hj
      · simp [f, hj, valGE]
    have hf0 : constantCoeff f = 1 := by
      simp [f, Nat.pos_of_ne_zero hn, coeff_zero_eq_constantCoeff, hF]
    have hf3 := cube_congr_expand hf n
    have h3eq : valGE 1 (coeff n (F^3 - F.expand 3 (by decide))) := by
      rw [he, ← mul_sub_one]
      simpa only [zero_add] using coeff_mul_valGE (f := F.expand 3 (by decide)) (g := G-1) (n := n)
        (fun i hi => (show valGE 0 (coeff i (F.expand 3 (by decide))) from by
          rw [coeff_expand]
          split
          · exact ih (i/3) (by omega)
          · exact valGE_zero _)) (fun j _ => hG j)
    have hE : coeff n (F.expand 3 (by decide)) = coeff n (f.expand 3 (by decide)) := by
      rw [coeff_expand, coeff_expand]
      split <;> simp [f, show n/3 < n by omega]
    have hdiff := valGE_sub h3eq hf3
    simp only [map_sub, hE, sub_sub_sub_cancel_right] at hdiff
    rw [← map_sub, cube_first_difference hF hf0 (by
      intro i hi
      simp [f, hi])] at hdiff
    simp only [f, coeff_mk, lt_irrefl, if_false, sub_zero] at hdiff
    rcases eq_or_ne (coeff n F) 0 with hc | hc
    · simpa [hc] using valGE_zero 0
    right
    have hval := hdiff.resolve_left (mul_ne_zero hc (by norm_num))
    have hthree : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (p := 3) (by decide)
    rw [padicValRat.mul hc (by norm_num), hthree] at hval
    omega

end DeBruijnTernary

namespace DeBruijnTernary

open PowerSeries Finset
open scoped PowerSeries Nat

local instance instPrimeThreeTernaryTower : Fact (Nat.Prime 3) := ⟨by decide⟩

def centralLog : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => (central j : ℚ) / (j : ℚ)

@[simp] theorem centralLog_constant : constantCoeff centralLog = 0 := by
  simp [centralLog]

private noncomputable abbrev dilation (r : ℕ) : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ :=
  PowerSeries.expand (3^r) (pow_ne_zero _ (by decide))

theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    formalExp (C (c : ℚ) * f) = formalExp f ^ c := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)
  | succ c ih =>
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul,
      formalExp_add (by simp [hf]) hf, ih, pow_succ]

private theorem centralLog_cube_difference (j : ℕ) :
    valGE 1 (coeff j (C (3 : ℚ) * centralLog - centralLog.expand 3 (by decide))) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff, valGE]
  rw [map_sub, coeff_C_mul, coeff_expand]
  by_cases hdiv : 3 ∣ j
  · obtain ⟨m, rfl⟩ := hdiv
    have hm : m ≠ 0 := by intro hz; simp [hz] at hj
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    rw [if_pos (dvd_mul_right 3 m), Nat.mul_div_cancel_left _ (by decide)]
    simp only [centralLog, coeff_mk, Nat.cast_mul, Nat.cast_ofNat]
    have he : (3 : ℚ) * ((central (3*m) : ℚ) / (3 * (m : ℚ))) -
        (central m : ℚ) / (m : ℚ) =
        ((central (3*m) : ℚ) - (central m : ℚ)) * (m : ℚ)⁻¹ := by
      field_simp
    rw [he]
    have hv : valGE (-(padicValNat 3 m : ℤ)) (m : ℚ)⁻¹ := by
      right
      rw [padicValRat.inv, padicValRat.of_nat]
    exact valGE_mono (by omega) (valGE_mul (central_step_absolute hm) hv)
  · rw [if_neg hdiv, sub_zero]
    simp only [centralLog, coeff_mk]
    have hjv : padicValNat 3 j = 0 := padicValNat.eq_zero_of_not_dvd hdiv
    have hv : valGE 0 (j : ℚ)⁻¹ := by right; rw [padicValRat.inv, padicValRat.of_nat, hjv]; simp
    have h3 : valGE 1 (3 : ℚ) := Or.inr (le_of_eq (padicValRat.self (p := 3) (by decide)).symm)
    have hC : valGE 0 (central j : ℚ) :=
      valGE_mono (Int.natCast_nonneg _) (cast_nat_valGE (central j))
    rw [div_eq_mul_inv]
    simpa only [zero_add, add_zero] using valGE_mul h3 (valGE_mul hC hv)

private theorem centralExp_integral (n : ℕ) :
    valGE 0 (coeff n (formalExp centralLog)) := by
  let F := formalExp centralLog
  let d := C (3 : ℚ) * centralLog - centralLog.expand 3 (by decide)
  have hd : constantCoeff d = 0 := by simp [d]
  have hL : constantCoeff (centralLog.expand 3 (by decide)) = 0 := by simp
  refine integral_of_cube_factor (F := F) (G := formalExp d)
    (formalExp_constant centralLog_constant)
    (fun j => formalExp_sub_one_valGE (by decide) hd centralLog_cube_difference j) ?_ n
  change formalExp centralLog ^ 3 = F.expand 3 (by decide) * formalExp d
  rw [← formalExp_C_nat_mul centralLog_constant 3, formalExp_expand centralLog_constant,
    ← formalExp_add hL hd]
  congr 1
  dsimp [d]
  simp

private def fullAlpha (c r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk (alpha c r)

private def fullBeta (c r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk (beta c r)

private def highAlphaCore (c r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => alpha c r (3^r*j)

private def highBetaCore (c r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => beta c r (3^r*j)

private theorem fullAlpha_eq_log (c r : ℕ) :
    fullAlpha c r = C ((c*3^r : ℕ) : ℚ)*centralLog := by
  ext j
  simp only [fullAlpha, coeff_mk, coeff_C_mul, alpha, centralLog]
  ring

private theorem fullBeta_eq_expand (c r : ℕ) :
    fullBeta c (r+1) = (fullAlpha c r).expand 3 (by decide) := by
  ext j
  rw [coeff_expand]
  simp only [fullAlpha, fullBeta, coeff_mk, beta, alpha]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (by decide), pow_succ]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    field_simp
  · rfl

theorem fullAlpha_split (c r : ℕ) :
    fullAlpha c r = dilation r (highAlphaCore c r) + lowAlpha c r := by
  ext j
  simp only [fullAlpha, map_add, coeff_expand, highAlphaCore, lowAlpha, coeff_mk]
  split_ifs with hd
  · rw [Nat.mul_div_cancel' hd, add_zero]
  · simp

theorem fullBeta_split (c r : ℕ) :
    fullBeta c r = dilation r (highBetaCore c r) + lowBeta c r := by
  ext j
  simp only [fullBeta, map_add, coeff_expand, highBetaCore, lowBeta, coeff_mk]
  split_ifs with hd
  · rw [Nat.mul_div_cancel' hd, add_zero]
  · simp

private theorem highAlphaCore_coeff (c r j : ℕ) :
    coeff j (highAlphaCore c r) = (c : ℚ) * (central (3^r*j) : ℚ) / (j : ℚ) := by
  simp only [highAlphaCore, coeff_mk, alpha, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  field_simp

private theorem highBetaCore_coeff (c r j : ℕ) :
    coeff j (highBetaCore c (r+1)) = (c : ℚ) * (central (3^r*j) : ℚ) / (j : ℚ) := by
  simp only [highBetaCore, coeff_mk, beta]
  rw [pow_succ', mul_assoc, if_pos (dvd_mul_right 3 _), Nat.mul_div_cancel_left _ (by decide)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  field_simp

private theorem high_core_log_bound (c r j : ℕ) :
    valGE 1 (coeff j (highAlphaCore c r - C (c : ℚ) * centralLog)) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [map_sub, highAlphaCore_coeff, centralLog, valGE]
  rw [map_sub, highAlphaCore_coeff, coeff_C_mul]
  simp only [centralLog, coeff_mk]
  have he : (c : ℚ) * (central (3^r*j) : ℚ) / (j : ℚ) -
      (c : ℚ) * ((central j : ℚ) / (j : ℚ)) =
      (c : ℚ) * ((central (3^r*j) : ℚ) - (central j : ℚ)) * (j : ℚ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  have hjv : valGE (-(padicValNat 3 j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  have hv := valGE_mul (valGE_mul (cast_nat_valGE c) (central_iterate_absolute hj r)) hjv
  exact valGE_mono (by omega) hv

private theorem high_core_step_bound (c r j : ℕ) :
    valGE ((padicValNat 3 c : ℤ) + 3*((r : ℤ)+1))
      (coeff j (highAlphaCore c (r+1) - highBetaCore c (r+1))) := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [map_sub, highAlphaCore_coeff, highBetaCore_coeff]
    simp [valGE]
  rw [map_sub, highAlphaCore_coeff, highBetaCore_coeff, pow_succ', mul_assoc]
  have he : (c : ℚ) * (central (3*(3^r*j)) : ℚ) / (j : ℚ) -
      (c : ℚ) * (central (3^r*j) : ℚ) / (j : ℚ) =
      (c : ℚ) * ((central (3*(3^r*j)) : ℚ) - (central (3^r*j) : ℚ)) * (j : ℚ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  have hp : 3^r*j ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hj
  have hx := central_step_absolute hp
  have hval : padicValNat 3 (3^r*j) = r + padicValNat 3 j := by
    rw [padicValNat.mul (pow_ne_zero _ (by decide)) hj,
      padicValNat.pow, padicValNat_self, mul_one]
  rw [hval] at hx
  have hjv : valGE (-(padicValNat 3 j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  exact valGE_mono (by omega) (valGE_mul (valGE_mul (cast_nat_valGE c) hx) hjv)


private theorem highAlphaCore_constant (c r : ℕ) : constantCoeff (highAlphaCore c r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, highAlphaCore_coeff]; simp

private theorem highBetaCore_eq (c r : ℕ) : highBetaCore c (r+1) = highAlphaCore c r := by
  ext j
  rw [highBetaCore_coeff, highAlphaCore_coeff]

private theorem highAlphaCore_integral (c r j : ℕ) : valGE 0 (coeff j (formalExp (highAlphaCore c r))) := by
  let L := C (c : ℚ) * centralLog
  let e := highAlphaCore c r - L
  have hL : constantCoeff L = 0 := by simp [L]
  have he : constantCoeff e = 0 := by simp [e, hL, highAlphaCore_constant]
  have hE : formalExp (highAlphaCore c r) = formalExp e * formalExp L := by
    rw [← formalExp_add he hL]
    simp [e]
  rw [hE]
  have hpow (n : ℕ) : valGE 0 (coeff n (formalExp L)) := by
    rw [formalExp_C_nat_mul centralLog_constant]
    simpa only [mul_zero] using coeff_pow_valGE
      (f := formalExp centralLog) (u := 0) (n := n) (fun i _ => centralExp_integral i) c
  simpa only [add_zero] using coeff_mul_valGE (n := j)
    (fun i _ => formalExp_integral_of_positive (by decide) he (high_core_log_bound c r) i)
    (fun i _ => hpow i)

private theorem lowAlpha_integral (c r : ℕ) (hc : c ≠ 0) (n : ℕ) :
    valGE 0 (coeff n (formalExp (lowAlpha c r))) := by
  have hz : constantCoeff (lowAlpha c r) = 0 := by simp [lowAlpha]
  apply formalExp_integral_of_positive (u := 1) (by decide) hz
  intro j
  simp only [lowAlpha, coeff_mk]
  split_ifs with hd
  · exact valGE_zero _
  have hj : j ≠ 0 := by intro h; exact hd (h ▸ dvd_zero _)
  have hval : padicValNat 3 j < r := by
    by_contra! he
    exact hd ((padicValNat_dvd_iff_le hj).2 he)
  right
  rw [alpha_valuation hc hj]
  omega

private theorem fullAlpha_zero (c r : ℕ) : constantCoeff (fullAlpha c r) = 0 := by
  simp [fullAlpha_eq_log]

private theorem fullBeta_zero (c r : ℕ) : constantCoeff (fullBeta c (r+1)) = 0 := by
  simp [fullBeta_eq_expand, fullAlpha_zero]

private theorem coeff_exp_high_congruence (c r j : ℕ) :
    valGE ((padicValNat 3 c : ℤ) + 3*((r : ℤ)+1))
      (coeff j (formalExp (highAlphaCore c (r+1)) - formalExp (highBetaCore c (r+1)))) := by
  apply formalExp_congr_of_integral (by omega)
    (highAlphaCore_constant c (r+1)) (by rw [highBetaCore_eq, highAlphaCore_constant])
  · simpa only [highBetaCore_eq] using highAlphaCore_integral c r
  · exact high_core_step_bound c r

private theorem high_at_low_degrees {H A B : ℚ⟦X⟧} {q d : ℕ} {v : ℤ}
    (hq : q ≠ 0) (hd : q ∣ d)
    (hH : ∀ i, valGE 0 (coeff i H))
    (hAB : ∀ j, q ∣ j → valGE v (coeff j (A-B))) :
    valGE v (coeff d (H.expand q hq * (A-B))) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have ht := mem_antidiagonal.mp hij
  rw [coeff_expand]
  split_ifs with hi
  · have hj : q ∣ ij.2 := by
      rw [← ht] at hd
      exact (Nat.dvd_add_iff_right hi).2 hd
    simpa only [zero_add] using valGE_mul (hH _) (hAB _ hj)
  · simp [valGE]

private theorem formalExp_full_step_at_multiple {c r d : ℕ} (hc : c ≠ 0)
    (hd : 3^(r+1) ∣ d) :
    valGE ((padicValNat 3 c : ℤ) + 3*((r : ℤ)+1))
      (coeff d (formalExp (fullAlpha c (r+1)) - formalExp (fullBeta c (r+1)))) := by
  let q := 3^(r+1)
  have hq : q ≠ 0 := pow_ne_zero _ (by decide)
  let a := highAlphaCore c (r+1)
  let b := highBetaCore c (r+1)
  let f := lowAlpha c (r+1)
  let g := lowBeta c (r+1)
  have ha : constantCoeff a = 0 := highAlphaCore_constant c (r+1)
  have hb : constantCoeff b = 0 := by simp [b, highBetaCore_eq, highAlphaCore_constant]
  have hf : constantCoeff f = 0 := by simp [f, lowAlpha]
  have hg : constantCoeff g = 0 := by simp [g, lowBeta]
  rw [fullAlpha_split, fullBeta_split]
  change valGE _ (coeff d (formalExp (a.expand q hq + f) - formalExp (b.expand q hq + g)))
  rw [formalExp_add (by simp [ha]) hf, formalExp_add (by simp [hb]) hg,
    ← formalExp_expand ha, ← formalExp_expand hb]
  let A := formalExp a
  let B := formalExp b
  let F := formalExp f
  let G := formalExp g
  have hprod : A.expand q hq * F - B.expand q hq * G =
      (A-B).expand q hq * F + B.expand q hq * (F-G) := by
    rw [map_sub]
    ring
  change valGE _ (coeff d (A.expand q hq * F - B.expand q hq * G))
  rw [hprod, map_add]
  apply valGE_add
  · have h := coeff_mul_valGE (f := (A-B).expand q hq) (g := F) (n := d)
      (fun i _ => (show valGE ((padicValNat 3 c : ℤ) + 3*((r : ℤ)+1))
        (coeff i ((A-B).expand q hq)) from by
          rw [coeff_expand]
          split_ifs
          · exact coeff_exp_high_congruence c r _
          · exact valGE_zero _))
      (fun i _ => lowAlpha_integral c (r+1) hc i)
    simpa only [add_zero] using h
  · refine high_at_low_degrees hq hd (fun j => ?_) (fun j hj => ?_)
    · simpa only [B, b, highBetaCore_eq] using highAlphaCore_integral c r j
    · have h := low_exp_congruence hc hj
      simpa only [F, G, f, g, Nat.cast_add, Nat.cast_one, map_sub] using h

/-- The closed exponential coefficient for the `c`-fold de Bruijn transform.
For positive `c`, Lagrange inversion identifies this with the literal iteration. -/
noncomputable def closedIterate (c n : ℕ) : ℚ :=
  coeff n (formalExp (C ((c*n : ℕ) : ℚ) * centralLog)) / (c : ℚ)

theorem closedIterate_tower_three {c n r : ℕ} (hc : c ≠ 0) :
    valGE (3*((r : ℤ)+1))
      (closedIterate c (n*3^(r+1)) - closedIterate c (n*3^r)) := by
  have hcn : c*n ≠ 0 ∨ n = 0 := by
    rcases eq_or_ne n 0 with h | h
    · exact Or.inr h
    · exact Or.inl (mul_ne_zero hc h)
  rcases hcn with hn | hn
  · have h := formalExp_full_step_at_multiple (r := r) (d := n*3^(r+1)) hn (dvd_mul_left _ _)
    have hE (f : ℚ⟦X⟧) :
        coeff (n*3^(r+1)) (f.expand 3 (by decide)) = coeff (n*3^r) f := by
      rw [show n*3^(r+1) = 3*(n*3^r) by rw [pow_succ]; ring, coeff_expand_mul]
    rw [map_sub, fullBeta_eq_expand, ← formalExp_expand (fullAlpha_zero _ _), hE] at h
    rw [fullAlpha_eq_log, fullAlpha_eq_log] at h
    have hfactor (j : ℕ) : c*n*3^j = c*(n*3^j) := by ring
    rw [hfactor, hfactor] at h
    unfold closedIterate
    rw [← sub_div, div_eq_mul_inv]
    have hv : valGE (-(padicValNat 3 c : ℤ)) (c : ℚ)⁻¹ := by
      right; rw [padicValRat.inv, padicValRat.of_nat]
    apply valGE_mono _ (valGE_mul h hv)
    have hcnv : padicValNat 3 (c*n) = padicValNat 3 c + padicValNat 3 n :=
      padicValNat.mul hc (right_ne_zero_of_mul hn)
    rw [hcnv, Nat.cast_add]
    omega
  · simp [hn, valGE]


end DeBruijnTernary

/-! The coefficient form of Lagrange inversion needed to identify the
closed coefficients with the literal iterates in the source. -/

namespace DeBruijnTernary

open PowerSeries Finset
open scoped PowerSeries

noncomputable section

private theorem exp_zero : formalExp (0 : ℚ⟦X⟧) = 1 :=
  (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)

private theorem exp_mul_neg {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    formalExp (-g) * formalExp g = 1 := by
  rw [← formalExp_add (by simp [hg]) hg, neg_add_cancel, exp_zero]

private def parameter (g : ℚ⟦X⟧) : ℚ⟦X⟧ := X * formalExp (-g)

private theorem parameter_constant (g : ℚ⟦X⟧) : constantCoeff (parameter g) = 0 := by
  simp [parameter]

private theorem parameter_linear {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    coeff 1 (parameter g) = 1 := by
  unfold parameter
  rw [← formalExp_constant (f := -g) (by simp [hg])]
  simpa only [zero_add, pow_one, coeff_zero_eq_constantCoeff] using
    coeff_X_pow_mul (formalExp (-g)) 1 0

private theorem derivative_pow_exp {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    derivative ℚ (formalExp g ^ n) =
      C (n : ℚ) * (derivative ℚ g * formalExp g ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [derivative_pow, formalExp_derivative hg]
  rw [← map_natCast (C : ℚ →+* ℚ⟦X⟧) n]
  have ht : formalExp g ^ (n-1) * formalExp g = formalExp g ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  calc
    _ = C (n : ℚ) * (derivative ℚ g * (formalExp g ^ (n-1) * formalExp g)) := by ring
    _ = _ := by rw [ht]

private theorem coeff_X_derivative (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative]
    rw [mul_comm, Nat.cast_add, Nat.cast_one]

private theorem coeff_kernel {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) (m : ℕ) :
    coeff m (formalExp g ^ m * (1 - X * derivative ℚ g)) = if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [if_neg hm, mul_sub, mul_one, map_sub]
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have he := coeff_X_derivative (formalExp g ^ m) m
  rw [derivative_pow_exp hg, show (X : ℚ⟦X⟧) *
      (C (m : ℚ) * (derivative ℚ g * formalExp g ^ m)) =
      C (m : ℚ) * (formalExp g ^ m * (X * derivative ℚ g)) by ring,
    coeff_C_mul] at he
  exact sub_eq_zero.mpr (mul_left_cancel₀ hmQ he).symm

private theorem coeff_parameter_weighted {g : ℚ⟦X⟧} (hg : constantCoeff g = 0)
    {n k : ℕ} (hk : k ≤ n) :
    coeff n (parameter g ^ k * (formalExp g ^ n * (1 - X * derivative ℚ g))) =
      if k = n then 1 else 0 := by
  have hc := exp_mul_neg hg
  have hpow : formalExp (-g)^k * formalExp g ^ n = formalExp g ^ (n-k) := by
    rw [show n = k+(n-k) by omega, pow_add]
    rw [← mul_assoc, ← mul_pow, hc, one_pow, one_mul]
    congr 1
    omega
  unfold parameter
  rw [mul_pow, mul_assoc, ← mul_assoc (formalExp (-g)^k), hpow,
    coeff_X_pow_mul', if_pos hk, coeff_kernel hg]
  congr 1
  ext
  omega

private theorem parameter_subst_coeff {g F : ℚ⟦X⟧} {d n : ℕ}
    (hd : d ≤ n) :
    coeff d (F.subst (parameter g)) =
      ∑ k ∈ range (n+1), coeff k F * coeff d (parameter g ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' (parameter_constant g))]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hdk : (d : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show d < k by omega)
  have hp := PowerSeries.coeff_of_lt_order d
    (hdk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ (parameter_constant g)))
  exact hk (by simp [hp])

/-- Coefficient extraction after the substitution `x ↦ x exp(-g)`. -/
private theorem parameter_change {g F : ℚ⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n (F.subst (parameter g) * (formalExp g ^ n * (1 - X * derivative ℚ g))) =
      coeff n F := by
  let W := formalExp g ^ n * (1 - X * derivative ℚ g)
  change coeff n (F.subst (parameter g) * W) = coeff n F
  rw [coeff_mul]
  trans ∑ k ∈ range (n+1), coeff k F * coeff n (parameter g ^ k * W)
  · simp only [coeff_mul]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro ij hij
    have hh := mem_antidiagonal.mp hij
    rw [parameter_subst_coeff (by omega : ij.1 ≤ n), sum_mul]
    apply sum_congr rfl
    intro k hk
    ring
  · rw [sum_eq_single n]
    · rw [show W = _ from rfl, coeff_parameter_weighted hg (le_refl n), if_pos rfl, mul_one]
    · intro k hk hne
      have hle : k ≤ n := by rw [mem_range] at hk; omega
      rw [show W = _ from rfl, coeff_parameter_weighted hg hle, if_neg hne, mul_zero]
    · simp


private def parameterInv (g : ℚ⟦X⟧) (hg : constantCoeff g = 0) : ℚ⟦X⟧ :=
  (parameter g).substInvOfIsUnit (by rw [parameter_linear hg]; exact isUnit_one)

private theorem parameterInv_constant {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    constantCoeff (parameterInv g hg) = 0 :=
  constantCoeff_substInvOfIsUnit _ _

private theorem parameter_substInv {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    (parameter g).subst (parameterInv g hg) = X :=
  subst_substInvOfIsUnit_right _ (parameter_constant g) _

private theorem parameterInv_subst {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    (parameterInv g hg).subst (parameter g) = X :=
  subst_substInvOfIsUnit_left _ (parameter_constant g) _

private def reversionLog (L : ℚ⟦X⟧) (hL : constantCoeff L = 0) (c : ℕ) : ℚ⟦X⟧ :=
  L.subst (parameterInv (C (c : ℚ)*L) (by simp [hL]))

private theorem reversionLog_constant {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) (c : ℕ) :
    constantCoeff (reversionLog L hL c) = 0 :=
  constantCoeff_subst_eq_zero (parameterInv_constant (by simp [hL])) L hL

private theorem reversionLog_subst {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) (c : ℕ) :
    (reversionLog L hL c).subst (parameter (C (c : ℚ)*L)) = L := by
  unfold reversionLog
  have ha := HasSubst.of_constantCoeff_zero' (parameterInv_constant (g := C (c : ℚ)*L) (by simp [hL]))
  have hb := HasSubst.of_constantCoeff_zero' (parameter_constant (C (c : ℚ)*L))
  rw [subst_comp_subst_apply ha hb, parameterInv_subst (by simp [hL])]
  simp

/-- Lagrange's coefficient identity for the particular exponential reversion. -/
private theorem reversionLog_coeff {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) {c n : ℕ}
    (hc : c ≠ 0) (hn : n ≠ 0) :
    coeff n (reversionLog L hL c) =
      coeff n (formalExp (C ((c*n : ℕ) : ℚ)*L)) / ((c*n : ℕ) : ℚ) := by
  let g := C (c : ℚ)*L
  have hg : constantCoeff g = 0 := by simp [g, hL]
  let E := formalExp g
  let W := E^n
  have hW : W = formalExp (C ((c*n : ℕ) : ℚ)*L) := by
    dsimp [W, E]
    rw [← formalExp_C_nat_mul hg, Nat.cast_mul, mul_comm (c : ℚ), map_mul, mul_assoc]
  have h₀ := parameter_change (F := reversionLog L hL c) hg n
  change coeff n ((reversionLog L hL c).subst (parameter (C (c : ℚ)*L)) *
    (W * (1-X*derivative ℚ g))) = _ at h₀
  rw [reversionLog_subst hL] at h₀
  have hD : derivative ℚ W = C (n : ℚ) * (derivative ℚ g * W) :=
    derivative_pow_exp hg n
  have hform : X * derivative ℚ (L*W) =
      X * (derivative ℚ L * W) + C (n : ℚ) * ((L*W)*(X*derivative ℚ g)) := by
    rw [Derivation.leibniz, hD]
    ring
  have hcoef := congrArg (coeff n) hform
  rw [coeff_X_derivative, map_add, coeff_C_mul] at hcoef
  have hLcoef : (n : ℚ) * coeff n (reversionLog L hL c) = coeff n (X * (derivative ℚ L * W)) := by
    rw [← h₀, ← mul_assoc, mul_sub, mul_one, map_sub]
    linarith
  have hgD : derivative ℚ g = C (c : ℚ) * derivative ℚ L := by
    dsimp [g]
    rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have hX : X * derivative ℚ W =
      C (n : ℚ) * (C (c : ℚ) * (X * (derivative ℚ L * W))) := by
    rw [hD, hgD]
    ring
  have hXcoef := congrArg (coeff n) hX
  rw [coeff_X_derivative, coeff_C_mul, coeff_C_mul, ← hLcoef] at hXcoef
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have he := mul_left_cancel₀ hnQ hXcoef
  rw [← hW, Nat.cast_mul]
  apply (eq_div_iff (mul_ne_zero hcQ hnQ)).2
  calc
    _ = (c : ℚ) * ((n : ℚ) * coeff n (reversionLog L hL c)) := by ring
    _ = _ := he.symm


private theorem subst_parameter_injective {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    Function.Injective (PowerSeries.subst (parameter g) : ℚ⟦X⟧ → ℚ⟦X⟧) := by
  intro f h he
  have hd := congrArg (PowerSeries.subst (parameterInv g hg) : ℚ⟦X⟧ → ℚ⟦X⟧) he
  have hP := HasSubst.of_constantCoeff_zero' (parameter_constant g)
  have hI := HasSubst.of_constantCoeff_zero' (parameterInv_constant hg)
  rw [subst_comp_subst_apply hP hI, subst_comp_subst_apply hP hI,
    parameter_substInv hg] at hd
  simpa using hd

private theorem reversionLog_consecutive {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) (c : ℕ) :
    reversionLog (reversionLog L hL c) (reversionLog_constant hL c) 1 =
      reversionLog L hL (c+1) := by
  let H := reversionLog L hL c
  let B := reversionLog H (reversionLog_constant hL c) 1
  let Pc := parameter (C (c : ℚ)*L)
  let PH := parameter (C (1 : ℚ)*H)
  let PN := parameter (C (((c+1 : ℕ) : ℚ))*L)
  have hPc := HasSubst.of_constantCoeff_zero' (parameter_constant (C (c : ℚ)*L))
  have hPH := HasSubst.of_constantCoeff_zero' (parameter_constant (C (1 : ℚ)*H))
  have hH : H.subst Pc = L := reversionLog_subst hL c
  have hB : B.subst PH = H := by
    exact reversionLog_subst (reversionLog_constant hL c) 1
  have he : PH.subst Pc = PN := by
    change (X * formalExp (-(C (1 : ℚ)*H))).subst Pc =
      X * formalExp (-(C (((c+1 : ℕ) : ℚ))*L))
    have hneg : constantCoeff (-(C (1 : ℚ)*H)) = 0 := by
      simp [H, reversionLog_constant hL c]
    rw [subst_mul hPc, subst_X hPc, subst_comp_subst_apply
      (HasSubst.of_constantCoeff_zero' hneg) hPc]
    have hh : (-(C (1 : ℚ)*H)).subst Pc = -L := by
      rw [map_one, one_mul, ← coe_substAlgHom hPc, map_neg, coe_substAlgHom, hH]
    rw [hh]
    change (X * formalExp (-(C (c : ℚ)*L))) * formalExp (-L) = _
    rw [mul_assoc, ← formalExp_add (by simp [hL]) (by simp [hL])]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    congr 2
    ring
  change B = reversionLog L hL (c+1)
  apply subst_parameter_injective (g := C (((c+1 : ℕ) : ℚ))*L) (by simp [hL])
  change B.subst PN = _
  rw [reversionLog_subst hL, ← he, ← subst_comp_subst_apply hPH hPc, hB, hH]

/-- The logarithmic series used to form one exponential transform. -/
def sequenceLog (a : ℕ → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => a n / (n : ℚ)

theorem sequenceLog_constant (a : ℕ → ℚ) : constantCoeff (sequenceLog a) = 0 := by
  simp [sequenceLog]

/-- The literal transform from the OEIS definitions. -/
def exponentialTransform (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  coeff n ((formalExp (sequenceLog a))^n)

private theorem transform_log (a : ℕ → ℚ) :
    sequenceLog (exponentialTransform a) = reversionLog (sequenceLog a) (sequenceLog_constant a) 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, sequenceLog_constant, reversionLog_constant]
  rw [reversionLog_coeff (sequenceLog_constant a) (by decide) hn]
  simp only [sequenceLog, coeff_mk, exponentialTransform, one_mul]
  change coeff n ((formalExp (sequenceLog a))^n) / (n : ℚ) =
    coeff n (formalExp (C (n : ℚ)*sequenceLog a)) / (n : ℚ)
  rw [formalExp_C_nat_mul (sequenceLog_constant a)]

/-- Iterating the transform on the central multinomial coefficients. -/
def literalIterate : ℕ → ℕ → ℚ
  | 0 => fun n => central n
  | k+1 => exponentialTransform (literalIterate k)

private theorem literalIterate_log (k : ℕ) :
    sequenceLog (literalIterate (k+1)) = reversionLog centralLog centralLog_constant (k+1) := by
  induction k with
  | zero =>
    rw [literalIterate, transform_log]
    rfl
  | succ k ih =>
    rw [literalIterate, transform_log]
    have he : sequenceLog (literalIterate (k+1)) = reversionLog centralLog centralLog_constant (k+1) := ih
    convert reversionLog_consecutive centralLog_constant (k+1) using 2

/-- The exact closed form for every positive iterate and positive index. -/
theorem literalIterate_eq_closed {c n : ℕ} (hc : c ≠ 0) (hn : n ≠ 0) :
    literalIterate c n = closedIterate c n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  have h := congrArg (coeff n) (literalIterate_log k)
  have h' := reversionLog_coeff centralLog_constant (Nat.succ_ne_zero k) hn
  rw [h'] at h
  simp only [sequenceLog, coeff_mk, Nat.cast_mul] at h
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hkQ : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold closedIterate
  push_cast at *
  field_simp at h ⊢
  nlinarith

/-- The previously open prime in the two OEIS conjectures, and all further iterates. -/
theorem literalIterate_tower_three {c n r : ℕ} (hc : c ≠ 0) (hn : n ≠ 0) :
    valGE (3*((r : ℤ)+1))
      (literalIterate c (n*3^(r+1)) - literalIterate c (n*3^r)) := by
  rw [literalIterate_eq_closed hc (mul_ne_zero hn (pow_ne_zero _ (by decide))),
    literalIterate_eq_closed hc (mul_ne_zero hn (pow_ne_zero _ (by decide)))]
  exact closedIterate_tower_three hc


end

end DeBruijnTernary

/-! The elementary Gauss congruences for the multinomial sequence,
including primes two and three. These give integrality of the original
exponential transforms at every prime. -/

namespace DeBruijnTernary

open Finset

namespace PrimeUnitFactorials

def unitIndices (p q : ℕ) : Finset ℕ :=
  (range q).filter fun i => ¬p ∣ i

theorem mem_unitIndices {p q i : ℕ} :
    i ∈ unitIndices p q ↔ i < q ∧ ¬p ∣ i := by simp [unitIndices]

def unitBlock (p q k : ℕ) : ℕ := ∏ i ∈ unitIndices p q, (i + k*q)

def unitFactorial (p n : ℕ) : ℕ := ∏ i ∈ unitIndices p n, i

theorem unitFactorial_step {p q : ℕ} (hq : p ∣ q) (k : ℕ) :
    unitFactorial p (q*(k+1)) = unitFactorial p (q*k) * unitBlock p q k := by
  have hsplit : unitIndices p (q*(k+1)) =
      unitIndices p (q*k) ∪ ((Ico (q*k) (q*(k+1))).filter (fun i => ¬p ∣ i)) := by
    ext i
    simp only [mem_unitIndices, mem_filter, mem_union, mem_Ico]
    have hle : q*k ≤ q*(k+1) := by rw [Nat.mul_succ]; omega
    omega
  have hdisj : Disjoint (unitIndices p (q*k))
      ((Ico (q*k) (q*(k+1))).filter (fun i => ¬p ∣ i)) := by
    apply disjoint_left.2
    simp only [mem_unitIndices, mem_filter, mem_Ico]
    omega
  unfold unitFactorial
  rw [hsplit, prod_union hdisj, unitBlock]
  congr 1
  rw [Nat.mul_succ]
  apply prod_nbij (fun i => i - q*k)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    apply mem_unitIndices.mpr
    refine ⟨by omega, ?_⟩
    intro hd
    have he := Nat.sub_add_cancel hi.1.1
    exact hi.2 (he ▸ Nat.dvd_add hd (hq.mul_right k))
  · intro i hi j hj he
    have hi' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hi)).1
    have hj' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hj)).1
    change i - q*k = j - q*k at he
    omega
  · intro i hi
    have hi' := mem_unitIndices.mp (Finset.mem_coe.mp hi)
    refine ⟨i+q*k, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact fun hd => hi'.2 ((Nat.dvd_add_iff_left (m := i) (hq.mul_right k)).2 hd)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    rw [mul_comm k q, Nat.sub_add_cancel hi.1.1]

theorem cast_unitFactorial_multiple {p q : ℕ} (hq : p ∣ q) (k : ℕ) :
    (unitFactorial p (q*k) : ZMod q) = (unitBlock p q 0 : ZMod q)^k := by
  induction k with
  | zero => simp [unitFactorial, unitIndices]
  | succ k ih =>
    rw [unitFactorial_step hq, Nat.cast_mul, ih, pow_succ]
    have hcast (j : ℕ) : (unitBlock p q j : ZMod q) =
        ∏ i ∈ unitIndices p q, (i : ZMod q) := by
      unfold unitBlock
      rw [Nat.cast_prod]
      apply prod_congr rfl
      intro i hi
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast k, hcast 0]

theorem unitFactorial_not_dvd {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬p ∣ unitFactorial p n := by
  unfold unitFactorial
  intro hd
  obtain ⟨i, hi, hid⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  exact (mem_unitIndices.mp hi).2 hid

theorem factorial_block {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p*(n+1)).factorial = (p*n).factorial * unitBlock p p n * (p*(n+1)) := by
  have hset : unitIndices p p = Ico 1 p := by
    ext i
    rw [mem_unitIndices, mem_Ico]
    constructor
    · rintro ⟨hi, hd⟩
      exact ⟨Nat.pos_of_ne_zero fun hz => hd (hz ▸ dvd_zero _), hi⟩
    · rintro ⟨hi, hil⟩
      exact ⟨hil, fun hd => (Nat.not_le_of_lt hil) (Nat.le_of_dvd hi hd)⟩
  have hprod : unitBlock p p n = ∏ j ∈ Ico (p*n+1) (p*(n+1)), j := by
    unfold unitBlock
    rw [hset, Nat.mul_succ]
    apply prod_nbij (fun j => j+p*n)
    · intro i hi
      have h := mem_Ico.mp hi
      exact mem_Ico.mpr (by omega)
    · intro i _ j _ he
      change i+p*n = j+p*n at he
      omega
    · intro j hj
      have h := mem_Ico.mp hj
      refine ⟨j-p*n, mem_Ico.mpr (by omega), ?_⟩
      change j-p*n+p*n = j
      omega
    · intro i _
      rw [mul_comm p n]
  let b := p*(n+1)
  have hb : b = p*n+p := Nat.mul_succ p n
  have hfirst : 1 ≤ p*n+1 := by omega
  have hsecond : p*n+1 ≤ b := by omega
  rw [hprod, ← prod_Ico_id_eq_factorial (p*n)]
  change b.factorial = (∏ j ∈ Ico 1 (p*n+1), j) * (∏ j ∈ Ico (p*n+1) b, j) * b
  rw [prod_Ico_consecutive _ hfirst hsecond,
    ← prod_Ico_succ_top (f := fun j : ℕ => j) (by omega : 1 ≤ b), prod_Ico_id_eq_factorial]

theorem factorial_factor_units {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p*n).factorial = p^n * n.factorial * unitFactorial p (p*n) := by
  induction n with
  | zero => simp [unitFactorial, unitIndices]
  | succ n ih =>
    rw [factorial_block hp, ih, pow_succ, unitFactorial_step (dvd_refl p),
      Nat.factorial_succ]
    ring

end PrimeUnitFactorials

open PrimeUnitFactorials

private theorem central_factor_units {p : ℕ} (hp : 0 < p) (n : ℕ) :
    central (p*n) * (unitFactorial p (p*n))^3 =
      central n * unitFactorial p (p*(3*n)) := by
  have hpow : p^(3*n) = (p^n)^3 := by rw [← pow_mul, Nat.mul_comm n 3]
  have he := central_mul_factorial (p*n)
  rw [show 3*(p*n) = p*(3*n) by ring, factorial_factor_units hp (3*n)] at he
  nth_rw 1 [factorial_factor_units hp n] at he
  rw [← central_mul_factorial n, hpow] at he
  have h' : (p^n)^3 * n.factorial^3 * (central (p*n) * unitFactorial p (p*n)^3) =
      (p^n)^3 * n.factorial^3 * (central n * unitFactorial p (p*(3*n))) := by
    linear_combination he
  have hpos : 0 < (p^n)^3 * n.factorial^3 := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos h'

/-- The difference under prime scaling is divisible by every prime power
that divides the scaled index. -/
theorem central_gauss {p n s : ℕ} (hp : p.Prime) (hn : p^s ∣ n) :
    ((p : ℤ)^(s+1)) ∣ (central (p*n) : ℤ) - (central n : ℤ) := by
  let q := p^(s+1)
  let R := ZMod q
  have hq : p ∣ q := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hmod : (unitFactorial p (p*(3*n)) : R) = (unitFactorial p (p*n) : R)^3 := by
    obtain ⟨k, rfl⟩ := hn
    have h₁ : p*(p^s*k) = q*k := by dsimp [q]; rw [pow_succ']; ring
    have h₂ : p*(3*(p^s*k)) = q*(3*k) := by dsimp [q]; rw [pow_succ']; ring
    rw [h₁, h₂, cast_unitFactorial_multiple hq, cast_unitFactorial_multiple hq,
      ← pow_mul, Nat.mul_comm k 3]
  have hu : IsUnit (unitFactorial p (p*n) : R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos _)).2 (unitFactorial_not_dvd hp _)
  have hh := congrArg (fun x : ℕ => (x : R)) (central_factor_units hp.pos n)
  change ((central (p*n)*unitFactorial p (p*n)^3 : ℕ) : R) =
    ((central n*unitFactorial p (p*(3*n)) : ℕ) : R) at hh
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hmod, mul_comm (central n : R)] at hh
  have hz : (central (p*n) : R) = (central n : R) := by
    exact (hu.pow 3).mul_right_cancel (hh.trans (mul_comm _ _))
  have he : (((central (p*n) : ℤ) - (central n : ℤ) : ℤ) : R) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 he
  simpa only [q, Nat.cast_pow] using hd


end DeBruijnTernary

/-! The formal Dieudonné–Dwork integrality argument at an arbitrary prime. -/

namespace DeBruijnTernary.PrimeLocal

variable {ι : Type*}

open PowerSeries Finset
open scoped PowerSeries Nat
variable {p : ℕ} [Fact p.Prime]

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

theorem coeff_mul_valGE {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, valGE p u (coeff i f))
    (hg : ∀ i ≤ n, valGE p v (coeff i g)) :
    valGE p (u+v) (coeff n (f*g)) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have h := mem_antidiagonal.mp hij
  exact valGE_mul (hf ij.1 (by omega)) (hg ij.2 (by omega))

theorem coeff_pow_valGE {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, valGE p u (coeff i f)) (k : ℕ) :
    valGE p ((k : ℤ)*u) (coeff n (f^k)) := by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
      split <;> simp [valGE]
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact coeff_mul_valGE (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf

/-- Exponentiating a series whose coefficients are divisible by three to order
`u ≥ 1` preserves that order after subtracting one. -/
theorem formalExp_sub_one_valGE {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, valGE p u (coeff i f))
    (n : ℕ) : valGE p u (coeff n (formalExp f - 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, formalExp_constant hf0, valGE]
  rw [map_sub, coeff_one, if_neg hn, sub_zero, exp_coeff_sum hf0]
  apply valGE_sum
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one, hn, valGE]
  have hfact : valGE p (-(padicValNat p (k !) : ℤ)) (1 / (k ! : ℚ)) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hbound := valGE_mul hfact (coeff_pow_valGE (n := n) (fun i _ => hf i) k)
  apply valGE_mono _ hbound
  have hval := padicValNat_factorial_lt_of_ne_zero (p := p) hk0
  have hl : (padicValNat p (k !) : ℤ) ≤ (k : ℤ)-1 := by omega
  have hmul : (k : ℤ) - 1 ≤ ((k : ℤ) - 1)*u := by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k : ℤ)-1 by omega))
  linarith

def primeLocal (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | valGE p 0 q}
  zero_mem' := valGE_zero p 0
  one_mem' := by simp [valGE]
  add_mem' := valGE_add
  neg_mem' := valGE_neg
  mul_mem' := by
    intro x y hx hy
    change valGE p 0 (x*y)
    simpa only [add_zero] using valGE_mul hx hy

theorem local_den {x : ℚ} (hx : valGE p 0 x) : ¬p ∣ x.den := by
  rcases hx with rfl | hx
  · simpa using (Fact.out (p := p.Prime)).not_dvd_one
  intro hd
  have hnum : ¬p ∣ x.num.natAbs := by
    intro hnum
    have hg := Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    exact (Fact.out (p := p.Prime)).not_dvd_one hg
  have hv := one_le_padicValNat_of_dvd x.den_ne_zero hd
  rw [padicValRat_def p x, padicValInt, padicValNat.eq_zero_of_not_dvd hnum] at hx
  omega

private def localResidue (x : primeLocal p) : ZMod p := (x.val.num : ZMod p) / (x.val.den : ZMod p)

private theorem localResidue_den (x : primeLocal p) : (x.val.den : ZMod p) ≠ 0 :=
  fun h => local_den x.property ((ZMod.natCast_eq_zero_iff _ _).1 h)

private theorem localResidue_mul (x y : primeLocal p) :
    localResidue (x*y) = localResidue x * localResidue y := by
  have he := congrArg (fun i : ℤ => (i : ZMod p)) (Rat.mul_num_den' x.val y.val)
  push_cast at he
  have h₁ := localResidue_den x
  have h₂ := localResidue_den y
  have h₃ := localResidue_den (x*y)
  change (((x.val*y.val).den : ℕ) : ZMod p) ≠ 0 at h₃
  unfold localResidue
  change (((x.val*y.val).num : ℤ) : ZMod p) / ((x.val*y.val).den : ZMod p) = _
  field_simp
  linear_combination he

private theorem localResidue_add (x y : primeLocal p) :
    localResidue (x+y) = localResidue x + localResidue y := by
  have he := congrArg (fun i : ℤ => (i : ZMod p)) (Rat.add_num_den' x.val y.val)
  push_cast at he
  have h₁ := localResidue_den x
  have h₂ := localResidue_den y
  have h₃ := localResidue_den (x+y)
  change (((x.val+y.val).den : ℕ) : ZMod p) ≠ 0 at h₃
  unfold localResidue
  change (((x.val+y.val).num : ℤ) : ZMod p) / ((x.val+y.val).den : ZMod p) = _
  field_simp
  linear_combination he

def reduction (p : ℕ) [Fact p.Prime] : primeLocal p →+* ZMod p where
  toFun := localResidue
  map_zero' := by
    change (((0 : ℚ).num : ℤ) : ZMod p) / ((0 : ℚ).den : ZMod p) = 0
    simp
  map_one' := by
    change (((1 : ℚ).num : ℤ) : ZMod p) / ((1 : ℚ).den : ZMod p) = 1
    simp
  map_add' := localResidue_add
  map_mul' := localResidue_mul

theorem reduction_of_nat_fraction {a b : ℕ} (hb : ¬p ∣ b) (x : primeLocal p)
    (hx : x.val = (a : ℚ)/(b : ℚ)) :
    reduction p x = (a : ZMod p)/(b : ZMod p) := by
  have hbQ : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from fun e => hb (e ▸ dvd_zero p))
  have hbZ : (b : ZMod p) ≠ 0 :=
    fun h => hb ((ZMod.natCast_eq_zero_iff b p).1 h)
  apply (eq_div_iff hbZ).2
  have hmul : x * (b : primeLocal p) = (a : primeLocal p) := by
    apply Subtype.ext
    change x.val*(b : ℚ) = (a : ℚ)
    rw [hx, div_mul_cancel₀ _ hbQ]
  simpa only [map_mul, map_natCast] using congrArg (reduction p) hmul

theorem valGE_one_of_reduction_zero (x : primeLocal p) (hx : reduction p x = 0) :
    valGE p 1 x.val := by
  rcases eq_or_ne x.val 0 with h0 | h0
  · exact Or.inl h0
  right
  change (x.val.num : ZMod p) / (x.val.den : ZMod p) = 0 at hx
  have hn : (x.val.num : ZMod p) = 0 := (div_eq_zero_iff.mp hx).resolve_right (localResidue_den x)
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hn
  have hna : p ∣ x.val.num.natAbs := by
    have hcast : (p : ℤ) ∣ (x.val.num.natAbs : ℤ) := Int.dvd_natAbs.mpr hd
    exact_mod_cast hcast
  have hnum : x.val.num.natAbs ≠ 0 := by
    intro hz
    exact h0 (Rat.zero_of_num_zero (Int.natAbs_eq_zero.mp hz))
  have hval := one_le_padicValNat_of_dvd hnum hna
  rw [padicValRat_def p x.val, padicValInt, padicValNat.eq_zero_of_not_dvd (local_den x.property)]
  omega

private theorem zmod_pow (x : ZMod p) : x^p = x := ZMod.pow_card x

private theorem pow_congr_expand {f : ℚ⟦X⟧} (hf : ∀ i, valGE p 0 (coeff i f)) (n : ℕ) :
    valGE p 1 (coeff n (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero)) := by
  let g : (primeLocal p)⟦X⟧ := PowerSeries.mk (fun i => ⟨coeff i f, hf i⟩)
  have hg : g.map (primeLocal p).subtype = f := by
    ext i
    simp [g]
  have h : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map (reduction p) = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand]
    have hF : ((g.map (reduction p)).expand p (Fact.out (p := p.Prime)).ne_zero).map (frobenius (ZMod p) p) =
        (g.map (reduction p))^p := by
      exact MvPowerSeries.map_frobenius_expand p (Fact.out (p := p.Prime)).ne_zero
    have hF' : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
      ext x
      exact zmod_pow x
    rw [hF', PowerSeries.map_id] at hF
    change ((g.map (reduction p)).expand p (Fact.out (p := p.Prime)).ne_zero) = _ at hF
    rw [hF, sub_self]
  have hn := congrArg (coeff n) h
  rw [coeff_map, map_zero] at hn
  have ho := valGE_one_of_reduction_zero _ hn
  have hMap : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map (primeLocal p).subtype =
      f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hg]
  rw [← hMap, coeff_map]
  exact ho


/-- A coefficient at the first possible degree of the left factor sees
only the constant coefficient of the right factor. -/
private theorem coeff_mul_first {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : ∀ i < n, coeff i f = 0) :
    coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, ← coeff_zero_eq_constantCoeff]
  apply sum_eq_single (n,0)
  · intro p hp hne
    have h := mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      by_contra! hle
      apply hne
      apply Prod.ext <;> omega
    simp [hf p.1 hlt]
  · simp


private theorem pow_first_difference {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hfg : ∀ j < n, coeff j f = coeff j g) (k : ℕ) :
    coeff n (f^k-g^k) = ((coeff n f) - (coeff n g))*(k : ℚ) := by
  rw [← (Commute.all f g).mul_geom_sum₂ k, coeff_mul_first (by
    intro j hj
    simp [hfg j hj]), map_sub]
  simp [hf, hg]

/-- The integrality direction of the formal Dieudonné–Dwork criterion
at three, expressed in terms of the multiplicative identity. -/
theorem integral_of_prime_factor {F G : ℚ⟦X⟧}
    (hF : constantCoeff F = 1)
    (hG : ∀ j, valGE p 1 (coeff j (G-1)))
    (he : F^p = F.expand p (Fact.out (p := p.Prime)).ne_zero * G)
    (n : ℕ) : valGE p 0 (coeff n F) := by
  have hp1 := (Fact.out (p := p.Prime)).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hF, valGE]
    let f : ℚ⟦X⟧ := PowerSeries.mk (fun j => if j < n then coeff j F else 0)
    have hf : ∀ j, valGE p 0 (coeff j f) := by
      intro j
      by_cases hj : j < n
      · simpa [f, hj] using ih j hj
      · simp [f, hj, valGE]
    have hf0 : constantCoeff f = 1 := by
      simp [f, Nat.pos_of_ne_zero hn, coeff_zero_eq_constantCoeff, hF]
    have hf3 := pow_congr_expand hf n
    have h3eq : valGE p 1 (coeff n (F^p - F.expand p (Fact.out (p := p.Prime)).ne_zero)) := by
      rw [he, ← mul_sub_one]
      simpa only [zero_add] using coeff_mul_valGE (f := F.expand p (Fact.out (p := p.Prime)).ne_zero) (g := G-1) (n := n)
        (fun i hi => (show valGE p 0 (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero)) from by
          rw [coeff_expand]
          split
          · exact ih (i/p) (by
              by_cases hi0 : i = 0
              · simpa [hi0] using Nat.pos_of_ne_zero hn
              exact (Nat.div_lt_self (Nat.pos_of_ne_zero hi0) hp1).trans_le hi)
          · exact valGE_zero p _)) (fun j _ => hG j)
    have hE : coeff n (F.expand p (Fact.out (p := p.Prime)).ne_zero) = coeff n (f.expand p (Fact.out (p := p.Prime)).ne_zero) := by
      rw [coeff_expand, coeff_expand]
      split <;> simp [f, Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1]
    have hdiff := valGE_sub h3eq hf3
    simp only [map_sub, hE, sub_sub_sub_cancel_right] at hdiff
    rw [← map_sub, pow_first_difference (k := p) hF hf0 (by
      intro i hi
      simp [f, hi])] at hdiff
    simp only [f, coeff_mk, lt_irrefl, if_false, sub_zero] at hdiff
    rcases eq_or_ne (coeff n F) 0 with hc | hc
    · simpa [hc] using valGE_zero p 0
    right
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
    have hval := hdiff.resolve_left (mul_ne_zero hc hpQ)
    rw [padicValRat.mul hc hpQ, padicValRat.self hp1] at hval
    omega

end DeBruijnTernary.PrimeLocal

namespace DeBruijnTernary

open PowerSeries
open scoped PowerSeries Nat

private theorem integral_of_valuations {x : ℚ} (h : ∀ p : ℕ, p.Prime → PrimeLocal.valGE p 0 x) :
    ∃ z : ℤ, x = (z : ℚ) := by
  refine ⟨x.num, (Rat.den_eq_one_iff x).mp ?_ |>.symm⟩
  by_contra! hd
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  exact PrimeLocal.local_den (h p hp) hpdiv

private theorem valuation_of_int_dvd {p k : ℕ} [Fact p.Prime] {z : ℤ}
    (hd : (p : ℤ)^k ∣ z) : PrimeLocal.valGE p k (z : ℚ) := by
  obtain ⟨w, rfl⟩ := hd
  rcases eq_or_ne w 0 with rfl | hw
  · simp [PrimeLocal.valGE]
  right
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  have hv : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  push_cast
  rw [padicValRat.mul (pow_ne_zero _ hp) hv, padicValRat.pow,
    padicValRat.self (Fact.out (p := p.Prime)).one_lt, mul_one, padicValRat.of_int]
  omega

private theorem prime_log_difference (p : ℕ) [Fact p.Prime] (j : ℕ) :
    PrimeLocal.valGE p 1 (coeff j
      (C (p : ℚ)*centralLog - centralLog.expand p (Fact.out (p := p.Prime)).ne_zero)) := by
  have hp := Fact.out (p := p.Prime)
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff, centralLog_constant, PrimeLocal.valGE]
  rw [map_sub, coeff_C_mul, coeff_expand]
  by_cases hd : p ∣ j
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hj
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left _ hp.pos]
    simp only [centralLog, coeff_mk, Nat.cast_mul]
    have hrewrite : (p : ℚ) * ((central (p*m) : ℚ) / ((p : ℚ)*(m : ℚ))) -
        (central m : ℚ) / (m : ℚ) =
        ((central (p*m) : ℚ) - (central m : ℚ)) * (m : ℚ)⁻¹ := by field_simp
    rw [hrewrite]
    have vd := valuation_of_int_dvd (central_gauss hp (pow_padicValNat_dvd (p := p) (n := m)))
    push_cast at vd
    have vm : PrimeLocal.valGE p (-(padicValNat p m : ℤ)) (m : ℚ)⁻¹ := by
      right
      rw [padicValRat.inv, padicValRat.of_nat]
    apply PrimeLocal.valGE_mono _ (PrimeLocal.valGE_mul vd vm)
    norm_num
  · rw [if_neg hd, sub_zero]
    simp only [centralLog, coeff_mk]
    have hvj : padicValNat p j = 0 := padicValNat.eq_zero_of_not_dvd hd
    have hv : PrimeLocal.valGE p 0 (j : ℚ)⁻¹ := by
      right; rw [padicValRat.inv, padicValRat.of_nat, hvj]; simp
    have hpower : PrimeLocal.valGE p 1 (p : ℚ) :=
      Or.inr (le_of_eq (padicValRat.self hp.one_lt).symm)
    have hcentral : PrimeLocal.valGE p 0 (central j : ℚ) := by
      right; rw [padicValRat.of_nat]; exact Int.natCast_nonneg _
    rw [div_eq_mul_inv]
    simpa only [zero_add, add_zero] using PrimeLocal.valGE_mul hpower
      (PrimeLocal.valGE_mul hcentral hv)

theorem centralExp_integral_prime (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PrimeLocal.valGE p 0 (coeff n (formalExp centralLog)) := by
  let F := formalExp centralLog
  let d := C (p : ℚ) * centralLog - centralLog.expand p (Fact.out (p := p.Prime)).ne_zero
  have hd : constantCoeff d = 0 := by simp [d, centralLog_constant]
  refine PrimeLocal.integral_of_prime_factor (F := F) (G := formalExp d)
    (formalExp_constant centralLog_constant)
    (fun j => PrimeLocal.formalExp_sub_one_valGE (by decide) hd (prime_log_difference p) j) ?_ n
  change formalExp centralLog ^ p =
    F.expand p (Fact.out (p := p.Prime)).ne_zero * formalExp d
  rw [← formalExp_C_nat_mul centralLog_constant p,
    formalExp_expand centralLog_constant,
    ← formalExp_add (by simp [centralLog_constant]) hd]
  congr 1
  simp [d]

private theorem centralLog_derivative_weight :
    X * derivative ℚ centralLog =
      (PowerSeries.mk fun n => if n = 0 then 0 else (central n : ℚ)) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative]
  simp only [centralLog, coeff_mk, Nat.succ_ne_zero, if_false]
  field_simp
  norm_cast

/-- Every positive iterate takes integer values at positive indices. -/
theorem literalIterate_integral {c n : ℕ} (hc : c ≠ 0) (hn : n ≠ 0) :
    ∃ z : ℤ, literalIterate c n = (z : ℚ) := by
  let E := formalExp centralLog
  let B : ℚ⟦X⟧ := PowerSeries.mk fun j => if j = 0 then 0 else (central j : ℚ)
  let W := E^(c*n)
  have he : literalIterate c n = coeff n (B*W) := by
    rw [literalIterate_eq_closed hc hn, closedIterate, formalExp_C_nat_mul centralLog_constant]
    change coeff n W / (c : ℚ) = coeff n (B*W)
    have hWderiv : derivative ℚ W =
        C ((c*n : ℕ) : ℚ) * (derivative ℚ centralLog * W) := by
      dsimp [W, E]
      rw [← formalExp_C_nat_mul centralLog_constant]
      rw [formalExp_derivative (by simp [centralLog_constant]), Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero, mul_assoc]
    have hweighted : X * derivative ℚ W = C ((c*n : ℕ) : ℚ) * (B*W) := by
      rw [hWderiv]
      calc
        _ = C ((c*n : ℕ) : ℚ) * ((X*derivative ℚ centralLog)*W) := by ring
        _ = _ := by rw [centralLog_derivative_weight]
    have h := congrArg (coeff n) hweighted
    have heuler (f : ℚ⟦X⟧) :
        coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Nat.succ_eq_add_one, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ, mul_comm]
    rw [heuler, coeff_C_mul, Nat.cast_mul, mul_comm (c : ℚ), mul_assoc] at h
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    exact (div_eq_iff hcQ).2 ((mul_left_cancel₀ hnQ h).trans (mul_comm _ _))
  rw [he]
  apply integral_of_valuations
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hB (j : ℕ) : PrimeLocal.valGE p 0 (coeff j B) := by
    simp only [B, coeff_mk]
    split
    · exact PrimeLocal.valGE_zero p _
    · right; rw [padicValRat.of_nat]; exact Int.natCast_nonneg _
  have hW (j : ℕ) : PrimeLocal.valGE p 0 (coeff j W) := by
    simpa only [mul_zero] using PrimeLocal.coeff_pow_valGE (f := E) (n := j)
      (fun i _ => centralExp_integral_prime p i) (c*n)
  simpa only [zero_add] using PrimeLocal.coeff_mul_valGE (n := n) (fun i _ => hB i) (fun j _ => hW j)

/-- The source congruence in the form of an integer witness at the exceptional prime. -/
theorem literalIterate_integer_tower_three {c n r : ℕ} (hc : c ≠ 0) (hn : n ≠ 0) :
    ∃ k : ℤ, literalIterate c (n*3^(r+1)) - literalIterate c (n*3^r) =
      (3 : ℚ)^(3*(r+1)) * (k : ℚ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := literalIterate_integral hc (mul_ne_zero hn (pow_ne_zero _ (by decide) : 3^(r+1) ≠ 0))
  obtain ⟨b, hb⟩ := literalIterate_integral hc (mul_ne_zero hn (pow_ne_zero _ (by decide) : 3^r ≠ 0))
  have ht := literalIterate_tower_three (r := r) hc hn
  rw [ha, hb, ← Int.cast_sub] at ht ⊢
  rcases ht with hz | hz
  · simp [hz]
  have hs : a-b ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, padicValRat.zero] at hz
    omega
  have hnat : (a-b).natAbs ≠ 0 := fun h => hs (Int.natAbs_eq_zero.mp h)
  rw [padicValRat.of_int, padicValInt] at hz
  have hle : 3*(r+1) ≤ padicValNat 3 (a-b).natAbs := by omega
  have hd := (padicValNat_dvd_iff_le hnat).2 hle
  have hd' : (3 : ℤ)^(3*(r+1)) ∣ a-b := by
    apply Int.dvd_natAbs.mp
    exact_mod_cast hd
  obtain ⟨k, hk⟩ := hd'
  exact ⟨k, by exact_mod_cast hk⟩


end DeBruijnTernary

/-! Odd-prime unit-block congruences for the logarithmic inputs. -/

namespace DeBruijnTernary

variable {ι : Type*}

open Finset PrimeUnitFactorials

def blockOrder (p t : ℕ) : ℕ := 3*t+2 + if p = 3 then 0 else 1

private theorem sum_units_inv_sq (p : ℕ) [NeZero p] (hp : p.Prime) (hodd : 3 ≤ p) (t : ℕ) (ht : 0 < t) :
    let R := ZMod (p ^ t)
    (3 : R) * ∑ u : Rˣ, (((u⁻¹ : Rˣ) : R) ^ 2) = 0 := by
  dsimp
  let R := ZMod (p ^ t)
  have htwo : IsUnit (2 : R) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).2 (by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega)
  let v : Rˣ := htwo.unit
  have hv : (v : R) = 2 := htwo.unit_spec
  let f : Rˣ → R := fun u => ((u : R) ^ 2)
  have hchange : (∑ u : Rˣ, f (v * u)) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.mulLeft v) (by simp) (fun _ _ => rfl)
  simp only [f, Units.val_mul, hv, mul_pow, ← mul_sum] at hchange
  have h : (3 : R) * ∑ u : Rˣ, f u = 0 := by
    linear_combination hchange
  have hinv : (∑ u : Rˣ, f u⁻¹) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.inv (Rˣ)) (by simp) (fun _ _ => rfl)
  rw [← hinv] at h
  exact h

private theorem sum_unitIndices_inv_sq (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t : ℕ) (ht : 0 < t) :
    (3 : ZMod (p ^ t)) * ∑ i ∈ unitIndices p (p ^ t), ((i : ZMod (p ^ t))⁻¹) ^ 2 = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let q := p ^ t
  let R := ZMod q
  let unitAt (u : Rˣ) : ℕ := ((u : R)).val
  have hsum : (∑ u : Rˣ, ((u⁻¹ : Rˣ) : R)^2) =
      ∑ i ∈ unitIndices p q, ((i : R)⁻¹)^2 := by
    apply sum_nbij unitAt
    · intro u _
      apply mem_unitIndices.mpr
      refine ⟨ZMod.val_lt _, ?_⟩
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).1 (by
        rw [ZMod.natCast_zmod_val]
        exact u.isUnit)
    · intro u _ v _ huv
      apply Units.ext
      change unitAt u = unitAt v at huv
      have hcast := congrArg (fun k : ℕ => (k : R)) huv
      change ((↑((u : R)).val : R)) = ((↑((v : R)).val : R)) at hcast
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    · intro i hi
      obtain ⟨hin, hi3⟩ := mem_unitIndices.mp hi
      have hunit : IsUnit (i : R) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).2 hi3
      refine ⟨hunit.unit, mem_univ _, ?_⟩
      simp only [unitAt, hunit.unit_spec, ZMod.val_natCast_of_lt hin]
    · intro u _
      change ((u⁻¹ : Rˣ) : R)^2 = ((↑((u : R)).val : R)⁻¹)^2
      rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
  change (3 : R) * ∑ i ∈ unitIndices p q, ((i : R)⁻¹)^2 = 0
  rw [← hsum]
  exact sum_units_inv_sq p hp hodd t ht

private theorem prod_one_add_of_square_zero {R : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) (x : R) (hx : x^2 = 0) :
    ∏ i ∈ s, (1 + x * a i) = 1 + x * ∑ i ∈ s, a i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [prod_cons, sum_cons, ih]
    linear_combination (a i * ∑ j ∈ s, a j) * hx


private theorem unitIndices_complement {p q i : ℕ} (hq : p ∣ q) (hi : i ∈ unitIndices p q) :
    q - i ∈ unitIndices p q := by
  rw [mem_unitIndices] at hi ⊢
  have hi0 : i ≠ 0 := fun h => hi.2 (h ▸ dvd_zero _)
  refine ⟨by omega, ?_⟩
  intro hd
  have h := Nat.dvd_sub hq hd
  have he : q - (q - i) = i := by omega
  exact hi.2 (he ▸ h)

private theorem prod_unitIndices_complement {R : Type*} [CommMonoid R]
    {p q : ℕ} (hq : p ∣ q) (f : ℕ → R) :
    ∏ i ∈ unitIndices p q, f (q - i) = ∏ i ∈ unitIndices p q, f i := by
  apply prod_nbij (q - ·)
  · exact fun _ => unitIndices_complement hq
  · intro i hi j hj he
    have hi' := (mem_unitIndices.mp hi).1
    have hj' := (mem_unitIndices.mp hj).1
    change q - i = q - j at he
    omega
  · intro i hi
    exact ⟨q - i, unitIndices_complement hq hi, by
      have := (mem_unitIndices.mp hi).1
      change q - (q - i) = i
      omega⟩
  · intro _ _
    rfl

private theorem not_dvd_unitBlock {p q : ℕ} (hp : p.Prime) (hq : p ∣ q) (k : ℕ) :
    ¬p ∣ unitBlock p q k := by
  unfold unitBlock
  intro hd
  obtain ⟨i, hi, hid⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  exact (mem_unitIndices.mp hi).2
    ((Nat.dvd_add_iff_left (m := i) (hq.mul_left k)).2 hid)

private theorem inv_castHom {n m : ℕ} (hm : m ∣ n) {x : ZMod n} (hx : IsUnit x) :
    ZMod.castHom hm (ZMod m) x⁻¹ = (ZMod.castHom hm (ZMod m) x)⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  let f := ZMod.castHom hm (ZMod m)
  change f ((u : ZMod n)⁻¹) = (f ↑u)⁻¹
  rw [ZMod.inv_coe_unit]
  change ((Units.map f.toMonoidHom u)⁻¹ : (ZMod m)ˣ).val =
    ((Units.map f.toMonoidHom u).val)⁻¹
  rw [ZMod.inv_coe_unit]

private theorem mul_shift_block_squares (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t k : ℕ) :
    let q := p ^ (t + 1)
    let R := ZMod (p ^ blockOrder p t)
    (unitBlock p q k : R)^2 = (unitBlock p q 0 : R)^2 := by
  dsimp
  let q := p ^ (t + 1)
  let m := p ^ blockOrder p t
  let R := ZMod m
  let Q := ZMod q
  have qprime : p ∣ q := by simp [q, pow_succ]
  have hqm : q ∣ m := pow_dvd_pow p (by dsimp [blockOrder]; split <;> omega)
  let reduce : R →+* Q := ZMod.castHom hqm Q
  let a : ℕ → R := fun i => (i : R) * ((q - i : ℕ) : R)
  let S : R := ∑ i ∈ unitIndices p q, (a i)⁻¹
  have ha : ∀ i ∈ unitIndices p q, IsUnit (a i) := by
    intro i hi
    have hn := (mem_unitIndices.mp hi).2
    have hn' := (mem_unitIndices.mp (unitIndices_complement qprime hi)).2
    exact ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by dsimp [blockOrder]; split <;> omega)).2 hn).mul
      ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by dsimp [blockOrder]; split <;> omega)).2 hn')
  have hreduce : reduce S = -∑ i ∈ unitIndices p q, ((i : Q)⁻¹)^2 := by
    rw [show S = ∑ i ∈ unitIndices p q, (a i)⁻¹ from rfl, map_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hiq := (mem_unitIndices.mp hi).1
    have hcomp : ((q - i : ℕ) : Q) = -(i : Q) := by
      rw [Nat.cast_sub hiq.le, ZMod.natCast_self, zero_sub]
    have himul : (i : Q) * (i : Q)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow
        hp (Nat.succ_pos _)).2 (mem_unitIndices.mp hi).2)
    change ZMod.castHom hqm Q (a i)⁻¹ = _
    rw [inv_castHom hqm (ha i hi)]
    unfold a
    rw [map_mul, map_natCast, map_natCast, hcomp]
    apply (ZMod.inv_eq_of_mul_eq_one q _ _)
    calc
      _ = ((i : Q) * (i : Q)⁻¹)^2 := by ring
      _ = 1 := by rw [himul, one_pow]
  have hredThree : (3 : Q) * reduce S = 0 := by
    rw [hreduce, mul_neg, sum_unitIndices_inv_sq p hp hodd t.succ (Nat.succ_pos _), neg_zero]
  have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ((S.val : ℕ) : R) = S := ZMod.natCast_zmod_val S
  have hdiv : q ∣ 3 * S.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hr : reduce S = (S.val : Q) := by
      calc
        reduce S = reduce (S.val : R) := congrArg reduce hv.symm
        _ = _ := map_natCast reduce _
    rwa [← hr]
  let u := if p = 3 then t else t+1
  have hvsub : p^u ∣ S.val := by
    by_cases hp3 : p = 3
    · have hs : p * p ^ t ∣ p * S.val := by
        simpa only [q, pow_succ', hp3] using hdiv
      simpa [u, hp3] using Nat.dvd_of_mul_dvd_mul_left hp.pos hs
    · have hp3cop : (p^ (t+1)).Coprime 3 := by
        apply Nat.Coprime.pow_left
        apply hp.coprime_iff_not_dvd.2
        intro hd
        have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
        omega
      simpa [u, hp3, q] using hp3cop.dvd_of_dvd_mul_left hdiv
  have hsqS : (q : R)^2 * S = 0 := by
    rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).2
    have hm : m = q^2 * p^u := by
      dsimp [m, q, u, blockOrder]
      rw [← pow_mul, ← pow_add]
      congr 1
      split <;> omega
    obtain ⟨v, he⟩ := hvsub
    refine ⟨v, ?_⟩
    calc
      q ^ 2 * S.val = q ^ 2 * (p ^ u * v) := congrArg (fun z => q^2 * z) he
      _ = (q ^ 2 * p ^ u) * v := by ring
      _ = m * v := congrArg (fun z => z * v) hm.symm
  let x : R := (q : R)^2 * (k : R) * ((k : R) + 1)
  have hx2 : x^2 = 0 := by
    have hpow : (q : R)^4 = 0 := by
      rw [← Nat.cast_pow]
      apply (ZMod.natCast_eq_zero_iff _ _).2
      change p ^ blockOrder p t ∣ (p ^ (t+1))^4
      rw [← pow_mul]
      exact pow_dvd_pow p (by dsimp [blockOrder]; split <;> omega)
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1))^2 * hpow
  have hxS : x * S = 0 := by
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1)) * hsqS
  have hblock (j : ℕ) : (unitBlock p q j : R)^2 =
      ∏ i ∈ unitIndices p q, ((i : R) + (j : R) * (q : R)) *
        (((q-i : ℕ) : R) + (j : R) * (q : R)) := by
    have hcast : (unitBlock p q j : R) =
        ∏ i ∈ unitIndices p q, ((i : R) + (j : R) * (q : R)) := by
      unfold unitBlock
      rw [Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_mul]
    rw [hcast, pow_two, prod_mul_distrib]
    rw [prod_unitIndices_complement qprime (fun i => (i : R) + (j : R) * (q : R))]
  change (unitBlock p q k : R)^2 = (unitBlock p q 0 : R)^2
  rw [hblock, hblock]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  calc
    _ = ∏ i ∈ unitIndices p q, a i * (1 + x * (a i)⁻¹) := by
      apply prod_congr rfl
      intro i hi
      have hadd : ((q-i : ℕ) : R) + (i : R) = (q : R) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (mem_unitIndices.mp hi).1.le]
      have hu := ZMod.mul_inv_of_unit (a i) (ha i hi)
      dsimp [a, x] at *
      linear_combination ((k : R) * (q : R)) * hadd -
        ((q : R)^2 * (k : R) * ((k : R) + 1)) * hu
    _ = _ := by rw [prod_mul_distrib, prod_one_add_of_square_zero _ _ _ hx2, hxS, add_zero, mul_one]

theorem cast_unitBlock_step (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t k : ℕ) :
    let q := p ^ (t + 1)
    let R := ZMod (p ^ blockOrder p t)
    (unitBlock p q k : R) = (unitBlock p q 0 : R) := by
  dsimp
  let q := p ^ (t + 1)
  let m := p ^ blockOrder p t
  let R := ZMod m
  have hq : p ∣ q := by simp [q, pow_succ]
  have hmodp : (unitBlock p q k : ZMod p) = (unitBlock p q 0 : ZMod p) := by
    unfold unitBlock
    rw [Nat.cast_prod, Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    have hz : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    rw [hz]
    simp
  have hsum : IsUnit ((unitBlock p q k : R) + (unitBlock p q 0 : R)) := by
    rw [← Nat.cast_add]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by dsimp [blockOrder]; split <;> omega)).2
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    rw [hmodp, ← two_mul] at hz
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).1 h
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hz' := (mul_eq_zero.mp hz).resolve_left htwo
    exact not_dvd_unitBlock hp hq 0 ((ZMod.natCast_eq_zero_iff _ _).1 hz')
  have he := mul_shift_block_squares p hp hodd t k
  change (unitBlock p q k : R) = (unitBlock p q 0 : R)
  have hz : ((unitBlock p q k : R) - (unitBlock p q 0 : R)) *
      ((unitBlock p q k : R) + (unitBlock p q 0 : R)) = 0 := by
    change (unitBlock p q k : R)^2 = (unitBlock p q 0 : R)^2 at he
    linear_combination he
  exact sub_eq_zero.mp (hsum.mul_right_cancel (hz.trans (zero_mul _).symm))


private theorem cast_unitFactorial_odd (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t k : ℕ) :
    let q := p^(t+1)
    let R := ZMod (p^blockOrder p t)
    (unitFactorial p (q*k) : R) = (unitBlock p q 0 : R)^k := by
  dsimp
  let q := p^(t+1)
  let R := ZMod (p^blockOrder p t)
  have hq : p ∣ q := dvd_pow_self _ (Nat.succ_ne_zero t)
  change (unitFactorial p (q*k) : R) = (unitBlock p q 0 : R)^k
  induction k with
  | zero => simp [unitFactorial, unitIndices]
  | succ k ih =>
    have hs : (unitBlock p q k : R) = (unitBlock p q 0 : R) :=
      cast_unitBlock_step p hp hodd t k
    rw [unitFactorial_step hq, Nat.cast_mul, ih, hs, pow_succ]

private theorem choose_unit_scaling {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    (p*(a+b)).choose (p*a) * (unitFactorial p (p*a)*unitFactorial p (p*b)) =
      (a+b).choose a * unitFactorial p (p*(a+b)) := by
  have he := Nat.add_choose_mul_factorial_mul_factorial (p*b) (p*a)
  rw [show p*b+p*a = p*(a+b) by ring, factorial_factor_units hp a,
    factorial_factor_units hp b, factorial_factor_units hp (a+b), pow_add] at he
  have hs := Nat.add_choose_mul_factorial_mul_factorial b a
  rw [Nat.add_comm b a] at hs
  rw [← hs] at he
  have h' : (p^a*p^b*a.factorial*b.factorial) *
      ((p*(a+b)).choose (p*a) * (unitFactorial p (p*a)*unitFactorial p (p*b))) =
      (p^a*p^b*a.factorial*b.factorial) * ((a+b).choose a * unitFactorial p (p*(a+b))) := by
    linear_combination he
  have hpos : 0 < p^a*p^b*a.factorial*b.factorial := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos h'

private theorem cast_unit_choose_congruence {p t a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : p^t ∣ a) (hb : p^t ∣ b) :
    let R := ZMod (p^blockOrder p t)
    (unitFactorial p (p*(a+b)) : R) =
      (unitFactorial p (p*a) : R) * (unitFactorial p (p*b) : R) := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  dsimp
  have he (k : ℕ) : p*(p^t*k) = p^(t+1)*k := by rw [pow_succ']; ring
  rw [← mul_add, he, he, he, cast_unitFactorial_odd p hp hp3,
    cast_unitFactorial_odd p hp hp3, cast_unitFactorial_odd p hp hp3, pow_add]

/-- A two-parameter binomial ratio after dividing both arguments by an odd prime. -/
theorem choose_relative_scaling {p t a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : p^t ∣ a) (hb : p^t ∣ b) :
    PrimeLocal.valGE p (blockOrder p t)
      (((p*(a+b)).choose (p*a) : ℚ) / ((a+b).choose a : ℚ)-1) := by
  have : Fact p.Prime := ⟨hp⟩
  let A := unitFactorial p (p*(a+b))
  let B := unitFactorial p (p*a)*unitFactorial p (p*b)
  let M := p^blockOrder p t
  have hBnot : ¬p ∣ B := by
    intro hd
    exact (hp.dvd_mul.mp hd).elim (unitFactorial_not_dvd hp _) (unitFactorial_not_dvd hp _)
  have hB : B ≠ 0 := fun h => hBnot (h ▸ dvd_zero _)
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hs : ((a+b).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have he : ((p*(a+b)).choose (p*a) : ℚ) / ((a+b).choose a : ℚ) = (A : ℚ)/(B : ℚ) := by
    apply (div_eq_div_iff hs hBq).2
    exact_mod_cast (choose_unit_scaling hp.pos a b).trans (mul_comm _ _)
  have hz : (A : ZMod M) = (B : ZMod M) := by
    rw [Nat.cast_mul]
    exact cast_unit_choose_congruence hp hp3 ha hb
  have hdiv : (M : ℤ) ∣ (A : ℤ)-(B : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1
    push_cast
    exact sub_eq_zero.mpr hz
  obtain ⟨z, hz⟩ := hdiv
  have hf : (A : ℚ)/(B : ℚ)-1 = (M : ℚ)*(z : ℚ)/(B : ℚ) := by
    have hzq : (A : ℚ)-(B : ℚ) = (M : ℚ)*(z : ℚ) := by exact_mod_cast hz
    rw [← hzq, sub_div, div_self hBq]
  rw [he, hf]
  by_cases hzero : z = 0
  · simp [hzero, PrimeLocal.valGE]
  · right
    have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hzero
    have hM : (M : ℚ) ≠ 0 := by exact_mod_cast (pow_ne_zero _ hp.ne_zero : M ≠ 0)
    have hBval : padicValRat p (B : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hBnot, Nat.cast_zero]
    rw [padicValRat.div (mul_ne_zero hM hzq) hBq, padicValRat.mul hM hzq, hBval]
    have hMval : padicValRat p (M : ℚ) = (blockOrder p t : ℤ) := by
      dsimp [M]
      rw [Nat.cast_pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
    rw [hMval, padicValRat.of_int]
    omega

/-- The inverse squares of all units modulo a prime power sum to zero
after reduction to the prime field, for primes at least five. -/
theorem sum_reduced_inv_sq (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {t : ℕ} (ht : 0 < t) :
    ∑ i ∈ unitIndices p (p^t), ((i : ZMod p)⁻¹)^2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let red : ZMod (p^t) →+* ZMod p := ZMod.castHom (dvd_pow_self p ht.ne') _
  have h := congrArg red (sum_unitIndices_inv_sq p hp (by omega) t ht)
  rw [map_zero, map_mul, map_ofNat, map_sum] at h
  have hmap : ∀ i ∈ unitIndices p (p^t),
      red (((i : ZMod (p^t))⁻¹)^2) = ((i : ZMod p)⁻¹)^2 := by
    intro i hi
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).2 (mem_unitIndices.mp hi).2
    rw [map_pow]
    change (ZMod.castHom _ (ZMod p) ((i : ZMod (p^t))⁻¹))^2 = _
    rw [inv_castHom _ hu, map_natCast]
  rw [sum_congr rfl hmap] at h
  have hn : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).1 hz
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  exact (mul_eq_zero.mp h).resolve_left hn


end DeBruijnTernary

namespace AperyOdd
open Finset PowerSeries
open scoped PowerSeries
open DeBruijnTernary (formalExp formalExp_add)
open DeBruijnTernary.PrimeLocal
variable {ι : Type*} {p : ℕ} [Fact p.Prime]

def scale (p n r j : ℕ) : ℚ := (n : ℚ) * (p : ℚ)^r / (j : ℚ)

theorem prod_difference {s : Finset ι} {A B : ι → ℚ} {w : ι → ℤ} {t : ℤ}
    (ha : ∀ i ∈ s, valGE p (w i) (A i))
    (hb : ∀ i ∈ s, valGE p (w i) (B i))
    (hd : ∀ i ∈ s, valGE p (w i+t) (A i-B i)) :
    valGE p ((∑ i ∈ s, w i)+t) ((∏ i ∈ s, A i)-(∏ i ∈ s, B i)) := by
  induction s using cons_induction with
  | empty => simp [valGE]
  | cons i s hi ih =>
    let a := ∏ j ∈ s, A j
    let b := ∏ j ∈ s, B j
    rw [prod_cons, prod_cons, sum_cons]
    change valGE p _ (A i*a-B i*b)
    have he : A i*a-B i*b = (A i-B i)*a+B i*(a-b) := by ring
    rw [he]
    have h1 := valGE_mul (hd i (mem_cons_self _ _))
      (valGE_prod s A w (fun j hj => ha j (mem_cons_of_mem hj)))
    have h2 := valGE_mul (hb i (mem_cons_self _ _))
      (ih (fun j hj => ha j (mem_cons_of_mem hj)) (fun j hj => hb j (mem_cons_of_mem hj))
        (fun j hj => hd j (mem_cons_of_mem hj)))
    exact valGE_add
      (by simpa only [add_right_comm] using h1)
      (by simpa only [add_assoc] using h2)

/-- Tuple estimate before dividing by the exponential factorial. -/
theorem formalExp_integral_of_positive {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, valGE p u (coeff i f))
    (n : ℕ) : valGE p 0 (coeff n (formalExp f)) := by
  have hd := valGE_mono (by omega : 0 ≤ u) (formalExp_sub_one_valGE hu hf0 hf n)
  have h1 : valGE p 0 (coeff n (1 : ℚ⟦X⟧)) := by
    by_cases he : n = 0 <;> simp [coeff_one,he,valGE]
  rw [map_sub] at hd
  have h := valGE_add hd h1
  rwa [sub_add_cancel] at h

theorem formalExp_congr_of_integral {f g : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (hg : ∀ i, valGE p 0 (coeff i (formalExp g)))
    (h : ∀ i, valGE p u (coeff i (f-g)))
    (n : ℕ) : valGE p u (coeff n (formalExp f - formalExp g)) := by
  have hd0 : constantCoeff (f-g) = 0 := by simp [hf0,hg0]
  have hd : formalExp f = formalExp (f-g)*formalExp g := by
    rw [← formalExp_add hd0 hg0, sub_add_cancel]
  rw [hd, ← sub_one_mul]
  simpa only [add_zero] using coeff_mul_valGE
    (fun i _ => formalExp_sub_one_valGE hu hd0 h i)
    (fun i _ => hg i) (n := n)

end AperyOdd

/-! Relative central multinomial congruences and the carry bound away from three. -/

namespace DeBruijnTernary.OddPrime

variable {ι : Type*}

open Finset
open DeBruijnTernary.PrimeLocal
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

private theorem valGE_mul_sub_one {x y : ℚ} {k : ℤ} (hk : 0 ≤ k)
    (hx : PrimeLocal.valGE p k (x-1)) (hy : PrimeLocal.valGE p k (y-1)) :
    PrimeLocal.valGE p k (x*y-1) := by
  have h0 : PrimeLocal.valGE p 0 x := by
    rw [← sub_add_cancel x 1]
    exact PrimeLocal.valGE_add (PrimeLocal.valGE_mono hk hx) (by simp [PrimeLocal.valGE])
  rw [show x*y-1=x*(y-1)+(x-1) by ring]
  exact PrimeLocal.valGE_add (by simpa only [zero_add] using PrimeLocal.valGE_mul h0 hy) hx

/-- Both binomial factors retain the same relative precision. -/
theorem central_relative {n t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p^t ∣ n) :
    PrimeLocal.valGE p (3*((t : ℤ)+1))
      ((central (p*n) : ℚ)/(central n : ℚ)-1) := by
  have h₁ := choose_relative_scaling hp (by omega) hn (hn.mul_left 2)
  have h₂ := choose_relative_scaling hp (by omega) hn hn
  rw [show n+2*n=3*n by omega,show p*(3*n)=3*(p*n) by ring] at h₁
  rw [show n+n=2*n by omega,show p*(2*n)=2*(p*n) by ring] at h₂
  have h := valGE_mul_sub_one (Int.natCast_nonneg (blockOrder p t)) h₁ h₂
  simp only [blockOrder,if_neg (show p ≠ 3 by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one] at h
  have he : (3 : ℤ)*(t+1)=3*(t : ℤ)+2+1 := by ring
  rw [he]
  simpa [central,Nat.cast_mul,mul_div_mul_comm] using h

private theorem central_valuation_factorial (j : ℕ) :
    padicValNat p (central j) + 3*padicValNat p (j !) = padicValNat p ((3*j) !) := by
  have he := congrArg (padicValNat p) (central_mul_factorial j)
  change padicValNat p (central j * (j !)^3) = padicValNat p ((3*j) !) at he
  rw [padicValNat.mul (central_pos j).ne' (pow_ne_zero _ (Nat.factorial_ne_zero j)),
    padicValNat.pow] at he
  exact he

theorem central_valuation_mul_prime (j : ℕ) :
    padicValNat p (central (p*j)) = padicValNat p (central j) := by
  have h := central_valuation_factorial (p := p) (p*j)
  have he := central_valuation_factorial (p := p) j
  rw [show 3*(p*j)=p*(3*j) by ring,
    padicValNat_factorial_mul (p := p) (3*j),padicValNat_factorial_mul (p := p) j] at h
  omega

/-- Absolute precision includes the valuation of the smaller multinomial. -/
theorem central_delta {n t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p^t ∣ n) :
    PrimeLocal.valGE p (3*((t : ℤ)+1)+(padicValNat p (central n) : ℤ))
      ((central (p*n) : ℚ)-(central n : ℚ)) := by
  have hs : (central n : ℚ) ≠ 0 := by exact_mod_cast (central_pos n).ne'
  have h0 : PrimeLocal.valGE p (padicValNat p (central n) : ℤ) (central n : ℚ) :=
    Or.inr (by rw [padicValRat.of_nat])
  have he : (central (p*n) : ℚ)-(central n : ℚ) =
      ((central (p*n) : ℚ)/(central n : ℚ)-1)*(central n : ℚ) := by field_simp
  rw [he]
  exact PrimeLocal.valGE_mul (central_relative hp hp5 hn) h0

theorem central_valuation_remainders {j b : ℕ} (hb : Nat.log p (3*j) < b) :
    padicValNat p (central j) =
      ∑ k ∈ Ico 1 b, (3*(j%p^k))/p^k := by
  have h := central_valuation_factorial (p := p) j
  rw [padicValNat_factorial (p := p) hb,
    padicValNat_factorial (p := p)
      ((Nat.log_mono_right (show j ≤ 3*j by omega)).trans_lt hb)] at h
  have he (k : ℕ) : (3*j)/p^k = 3*(j/p^k)+(3*(j%p^k))/p^k := by
    have hq : 0 < p^k := pow_pos (Fact.out (p := p.Prime)).pos _
    have hj : 3*j = 3*(j%p^k)+(3*(j/p^k))*p^k := by
      conv_lhs => rw [← Nat.mod_add_div' j (p^k)]
      ring
    rw [hj,Nat.add_mul_div_right _ _ hq,add_comm]
  simp_rw [he,sum_add_distrib,← mul_sum] at h
  omega

private def extraAt (q j : ℕ) : ℕ := (3*(j%q))/q

private def activeAt (s : Finset ι) (a : ι → ℕ) (q : ℕ) : Finset ι :=
  s.filter fun i => ¬q ∣ a i

/-- A positive remainder at a place forces at least two active parts,
and at least one multinomial contribution if exactly two are active. -/
private theorem active_level_bound (s : Finset ι) (a : ι → ℕ) {q : ℕ}
    (hq0 : 0 < q) (hdiv : q ∣ ∑ i ∈ s, a i) (hex : ∃ i ∈ s, ¬q ∣ a i) :
    3 ≤ (activeAt s a q).card + ∑ i ∈ s, extraAt q (a i) := by
  classical
  let u := activeAt s a q
  have hsumpos := remainder_sum_positive_quotient s a hdiv hex
  have hqsum : q ≤ ∑ i ∈ s, a i%q := by
    have h : 1 ≤ (∑ i ∈ s, a i%q)/q := hsumpos
    simpa using (Nat.le_div_iff_mul_le hq0).1 h
  have hsumeq : (∑ i ∈ u, a i%q) = ∑ i ∈ s, a i%q := by
    unfold u activeAt
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : q ∣ a i <;> simp [hi,Nat.mod_eq_zero_of_dvd]
  rw [← hsumeq] at hqsum
  by_cases h3 : 3 ≤ u.card
  · exact h3.trans (Nat.le_add_right _ _)
  have h2 : 2 ≤ u.card := by
    by_contra! hh
    by_cases he : u.card = 0
    · have hempty := card_eq_zero.mp he
      simp [hempty] at hqsum
      omega
    · obtain ⟨i,hi⟩ := card_eq_one.mp (show u.card = 1 by omega)
      rw [hi,sum_singleton] at hqsum
      have := Nat.mod_lt (a i) hq0
      omega
  have hu : u.card = 2 := by omega
  have hsum : 1 ≤ ∑ i ∈ s, extraAt q (a i) := by
    by_contra! hh
    have hz : ∑ i ∈ s, extraAt q (a i) = 0 := by omega
    have hz' := sum_eq_zero_iff_of_nonneg (fun i hi => Nat.zero_le (extraAt q (a i))) |>.mp hz
    obtain ⟨i,j,hij,hu'⟩ := card_eq_two.mp hu
    have hi : i ∈ s := (mem_filter.mp (show i ∈ u by simp [hu'])).1
    have hj : j ∈ s := (mem_filter.mp (show j ∈ u by simp [hu'])).1
    have hi' : 3*(a i%q) < q := (Nat.div_eq_zero_iff.mp (hz' i hi)).resolve_left hq0.ne'
    have hj' : 3*(a j%q) < q := (Nat.div_eq_zero_iff.mp (hz' j hj)).resolve_left hq0.ne'
    rw [hu',sum_insert (by simp [hij]),sum_singleton] at hqsum
    omega
  change 3 ≤ u.card + _
  omega



private theorem active_deficits (s : Finset ι) (a : ι → ℕ) {r : ℕ}
    (hpos : ∀ i ∈ s, a i ≠ 0) :
    (∑ i ∈ s, (r-padicValNat p (a i))) =
      ∑ k ∈ Ico 1 (r+1), (activeAt s a (p^k)).card := by
  classical
  have hs (k : ℕ) : (activeAt s a (p^k)).card =
      ∑ i ∈ s, (if padicValNat p (a i) < k then 1 else 0 : ℕ) := by
    unfold activeAt
    rw [← sum_filter_add_sum_filter_not s (fun i => p^k ∣ a i)]
    rw [sum_filter]
    have he : (∑ i ∈ s, if p^k ∣ a i then (if padicValNat p (a i) < k then 1 else 0 : ℕ) else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      by_cases hh : p^k ∣ a i
      · have h := (padicValNat_dvd_iff_le (hpos i hi)).1 hh
        simp [hh, not_lt_of_ge h]
      · simp [hh]
    have hf : (∑ i ∈ s.filter (fun i => ¬p^k ∣ a i),
        (if padicValNat p (a i) < k then 1 else 0 : ℕ)) = (s.filter (fun i => ¬p^k ∣ a i)).card := by
      calc
        _ = ∑ _i ∈ s.filter (fun i => ¬p^k ∣ a i), (1 : ℕ) := by
          apply sum_congr rfl
          intro i hi
          have hm := mem_filter.mp hi
          have hh : padicValNat p (a i) < k := by
            by_contra! h
            exact hm.2 ((padicValNat_dvd_iff_le (hpos i hm.1)).2 h)
          simp [hh]
        _ = _ := by simp
    rw [he,zero_add,hf]
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have hs : (Ico 1 (r+1)).filter (fun k => padicValNat p (a i) < k) =
      Ico (padicValNat p (a i)+1) (r+1) := by
    ext k
    simp only [mem_filter,mem_Ico]
    omega
  rw [hs]
  simp only [sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  omega

private theorem combined_level_sum (s : Finset ι) (a : ι → ℕ) {r : ℕ}
    (hpos : ∀ i ∈ s, a i ≠ 0) :
    (∑ k ∈ Ico 1 (r+1), ((activeAt s a (p^k)).card + ∑ i ∈ s, extraAt (p^k) (a i))) ≤
      ∑ i ∈ s, ((r-padicValNat p (a i))+padicValNat p (central (a i))) := by
  rw [sum_add_distrib,sum_add_distrib,active_deficits s a hpos,sum_comm (s := Ico 1 (r+1))]
  gcongr with i hi
  let b := max (r+1) (Nat.log p (3*a i)+1)
  have hb : Nat.log p (3*a i) < b :=
    (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  rw [central_valuation_remainders hb]
  apply sum_le_sum_of_subset
  intro k hk
  rw [mem_Ico] at hk ⊢
  exact ⟨hk.1,hk.2.trans_le (le_max_left _ _)⟩

/-- Carries in the multinomial factors supply the third power at each
active place, with enough surplus to absorb the exponential factorial. -/
theorem cubic_tuple_weight (s : Finset ι) (a : ι → ℕ) {r t : ℕ}
    (hp5 : 5 ≤ p) (ht : t < r)
    (hpos : ∀ j ∈ s, a j ≠ 0) (hdiv : p^r ∣ ∑ j ∈ s, a j)
    (hlow : ∀ i ∈ s, padicValNat p (a i) < r)
    (hmin : ∃ j ∈ s, padicValNat p (a j) = t) :
    3*(r-t)+padicValNat p (s.card !) ≤
      ∑ i ∈ s, ((r-padicValNat p (a i))+padicValNat p (central (a i))) := by
  classical
  let g : ℕ → ℕ := fun k => (activeAt s a (p^k)).card + ∑ i ∈ s, extraAt (p^k) (a i)
  have hlevel : ∀ k, t < k → k ≤ r → 3 ≤ g k := by
    intro k htk hkr
    obtain ⟨i,hi,hval⟩ := hmin
    have hex : ¬p^k ∣ a i := by
      intro hd
      have h := (padicValNat_dvd_iff_le (hpos i hi)).1 hd
      omega
    exact active_level_bound s a (pow_pos (Fact.out (p := p.Prime)).pos _)
      ((pow_dvd_pow p hkr).trans hdiv) ⟨i,hi,hex⟩
  have hlocal : 3*(r-(t+1)) ≤ ∑ k ∈ Ico 1 r, g k := by
    calc
      3*(r-(t+1)) = ∑ k ∈ Ico (t+1) r, (3 : ℕ) := by
        simp [Nat.card_Ico,mul_comm]
      _ ≤ ∑ k ∈ Ico (t+1) r, g k := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_Ico.mp hk
        exact hlevel k (by omega) (by omega)
      _ ≤ _ := sum_le_sum_of_subset (by intro k hk; simp only [mem_Ico] at hk ⊢; omega)
  have hactive : activeAt s a (p^r) = s := by
    unfold activeAt
    apply filter_true_of_mem
    intro i hi hd
    have h := (padicValNat_dvd_iff_le (hpos i hi)).1 hd
    exact (not_lt_of_ge h) (hlow i hi)
  have hm : 2 ≤ s.card := by
    obtain ⟨i,hi,_⟩ := hmin
    by_contra! h
    have he : s.card = 1 := by
      have := card_pos.mpr ⟨i,hi⟩
      omega
    obtain ⟨j,hj⟩ := card_eq_one.mp he
    rw [hj,sum_singleton] at hdiv
    have hmem : j ∈ s := by simp [hj]
    exact (not_lt_of_ge ((padicValNat_dvd_iff_le (hpos j hmem)).1 hdiv)) (hlow j hmem)
  have hfact := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show s.card ≠ 0 by omega)
  have hfour : 4*padicValNat p (s.card !) ≤ (p-1)*padicValNat p (s.card !) :=
    Nat.mul_le_mul_right _ (by omega)
  have hlast : 3+padicValNat p (s.card !) ≤ g r := by
    by_cases h2 : s.card = 2
    · have hv : padicValNat p (s.card !) = 0 := by omega
      simpa only [hv,add_zero] using hlevel r ht le_rfl
    · have h3 : 3 ≤ s.card := by omega
      change _ ≤ (activeAt s a (p^r)).card + _
      rw [hactive]
      omega
  have hfull : (∑ k ∈ Ico 1 (r+1), g k) = (∑ k ∈ Ico 1 r, g k)+g r := by
    exact sum_Ico_succ_top (f := g) (by omega : 1 ≤ r)
  have hbound := combined_level_sum (p := p) s a (r := r) hpos
  change (∑ k ∈ Ico 1 (r+1), g k) ≤ _ at hbound
  rw [hfull] at hbound
  omega


end DeBruijnTernary.OddPrime

namespace DeBruijnTernary.OddPrime

variable {ι : Type*}

open Finset
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

def alpha (p n r j : ℕ) : ℚ :=
  AperyOdd.scale p n r j * (central j : ℚ)

def beta (p n r j : ℕ) : ℚ :=
  if p ∣ j then AperyOdd.scale p n r j * (central (j/p) : ℚ) else 0

omit [Fact p.Prime] in
theorem nat_valGE (j : ℕ) : PrimeLocal.valGE p (padicValNat p j : ℤ) (j : ℚ) :=
  Or.inr (by rw [padicValRat.of_nat])

private theorem scale_valGE (n r j : ℕ) :
    PrimeLocal.valGE p ((padicValNat p n : ℤ)+(r : ℤ)-padicValNat p j) (AperyOdd.scale p n r j) := by
  have hp := Fact.out (p := p.Prime)
  have hv : PrimeLocal.valGE p (r : ℤ) ((p : ℚ)^r) := by
    right
    rw [padicValRat.pow,padicValRat.self hp.one_lt,mul_one]
  have hi : PrimeLocal.valGE p (-(padicValNat p j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv,padicValRat.of_nat]
  unfold AperyOdd.scale
  rw [div_eq_mul_inv]
  exact PrimeLocal.valGE_mul (PrimeLocal.valGE_mul (nat_valGE n) hv) hi

def partWeight (p n r j : ℕ) : ℤ :=
  (padicValNat p n : ℤ)+(r : ℤ)-padicValNat p j + padicValNat p (central j)

theorem alpha_bound (n r j : ℕ) : PrimeLocal.valGE p (partWeight p n r j) (alpha p n r j) :=
  PrimeLocal.valGE_mul (scale_valGE n r j) (nat_valGE (central j))

private theorem div_prime_central_val {j : ℕ} (hd : p ∣ j) :
    padicValNat p (central (j/p)) = padicValNat p (central j) := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ (Fact.out (p := p.Prime)).pos,central_valuation_mul_prime]

theorem beta_bound (n r j : ℕ) : PrimeLocal.valGE p (partWeight p n r j) (beta p n r j) := by
  unfold beta
  split_ifs with hd
  · have h := PrimeLocal.valGE_mul (scale_valGE (p := p) n r j) (nat_valGE (central (j/p)))
    rw [div_prime_central_val hd] at h
    exact h
  · exact PrimeLocal.valGE_zero _ _

private theorem central_delta_at_valuation {j : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : p ∣ j) (hj : j ≠ 0) :
    PrimeLocal.valGE p (3*(padicValNat p j : ℤ)+padicValNat p (central j))
      ((central j : ℚ)-(central (j/p) : ℚ)) := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≠ 0 := right_ne_zero_of_mul hj
  rw [Nat.mul_div_cancel_left _ hp.pos,padicValNat.mul hp.ne_zero hk,padicValNat_self,
    central_valuation_mul_prime]
  have h := central_delta (p := p) hp hp5 (pow_padicValNat_dvd (p := p) (n := k))
  simp only [Nat.cast_add, Nat.cast_one]
  convert h using 1
  ring

private theorem pair_coefficient_bound {n r j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : p ∣ j) (hj : j ≠ 0) :
    PrimeLocal.valGE p (partWeight p n r j+3*(padicValNat p j : ℤ))
      (alpha p n r j-beta p n r j) := by
  unfold alpha beta
  rw [if_pos hd,← mul_sub]
  have h := PrimeLocal.valGE_mul (scale_valGE (p := p) n r j)
    (central_delta_at_valuation hp hp5 hd hj)
  convert h using 1
  dsimp [partWeight]
  ring

/-- A term in the low-degree exponential expansion after division by its factorial. -/
theorem low_tuple_cubic {n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (s : Finset ι) (a : ι → ℕ)
    (hpos : ∀ j ∈ s, a j ≠ 0) (hsum : 0 < ∑ j ∈ s, a j)
    (hdiv : p^r ∣ ∑ j ∈ s, a j) (hlow : ∀ j ∈ s, padicValNat p (a j) < r) :
    PrimeLocal.valGE p ((padicValNat p n : ℤ)+3*(r : ℤ))
      (((∏ j ∈ s, alpha p n r (a j))-(∏ j ∈ s, beta p n r (a j)))/(s.card.factorial : ℚ)) := by
  classical
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at hsum
  let v : ι → ℕ := fun j => padicValNat p (a j)
  obtain ⟨i,hi,hmin⟩ := exists_min_image s v hs
  let t := v i
  let h := padicValNat p n
  let M := s.card
  have ht : t < r := hlow i hi
  have hmin' : ∀ j ∈ s, t ≤ padicValNat p (a j) := hmin
  let A : ι → ℚ := fun i => alpha p n r (a i)
  let B : ι → ℚ := fun i => beta p n r (a i)
  let w : ι → ℤ := fun i => partWeight p n r (a i)
  let w₀ : ι → ℕ := fun i => (r-padicValNat p (a i))+padicValNat p (central (a i))
  have hW : 3*(r-t)+padicValNat p (M !) ≤ ∑ j ∈ s, w₀ j :=
    cubic_tuple_weight s a hp5 ht hpos hdiv hlow ⟨i,hi,rfl⟩
  have hw : (∑ j ∈ s, w j) = (M : ℤ)*h + ((∑ j ∈ s, w₀ j) : ℤ) := by
    have he : ∀ j ∈ s, w j = (h : ℤ)+(w₀ j : ℤ) := by
      intro j hj
      dsimp [w,w₀,h,partWeight]
      rw [Nat.cast_sub (Nat.le_of_lt (hlow j hj))]
      ring
    rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hM : 1 ≤ M := card_pos.mpr hs
  have hh : (h : ℤ) ≤ (M : ℤ)*h := by
    have hm1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
    simpa using mul_le_mul_of_nonneg_right hm1 (Int.natCast_nonneg h)
  have hW' := Int.ofNat_le.mpr hW
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.le_of_lt ht),
    Nat.cast_sum,Nat.cast_ofNat] at hW'
  have hinv : PrimeLocal.valGE p (-(padicValNat p (M !) : ℤ)) (M ! : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv,padicValRat.of_nat]
  have ha : ∀ j ∈ s, PrimeLocal.valGE p (w j) (A j) := fun j _ => alpha_bound n r (a j)
  have hb : ∀ j ∈ s, PrimeLocal.valGE p (w j) (B j) := fun j _ => beta_bound n r (a j)
  change PrimeLocal.valGE p ((h : ℤ)+3*(r : ℤ)) (((∏ j ∈ s, A j)-(∏ j ∈ s, B j))/(M ! : ℚ))
  by_cases ht0 : t = 0
  · have hnd : ¬p ∣ a i := by
      intro hd
      have hev := one_le_padicValNat_of_dvd (hpos i hi) hd
      change 1 ≤ t at hev
      omega
    have hbi : B i=0 := by simp [B,beta,hnd]
    rw [prod_eq_zero hi hbi,sub_zero,div_eq_mul_inv]
    apply PrimeLocal.valGE_mono _ (PrimeLocal.valGE_mul (PrimeLocal.valGE_prod s A w ha) hinv)
    rw [hw]
    omega
  · have hd : ∀ j ∈ s, PrimeLocal.valGE p (w j+3*(t : ℤ)) (A j-B j) := by
      intro j hj
      have hv := hmin' j hj
      have hpj : p ∣ a j := by
        have he : p^1 ∣ a j := (padicValNat_dvd_iff_le (hpos j hj)).2 (by omega)
        simpa using he
      apply PrimeLocal.valGE_mono _ (pair_coefficient_bound hp hp5 hpj (hpos j hj))
      change w j+3*(t : ℤ) ≤ w j+3*(padicValNat p (a j) : ℤ)
      omega
    rw [div_eq_mul_inv]
    apply PrimeLocal.valGE_mono _ (PrimeLocal.valGE_mul (AperyOdd.prod_difference ha hb hd) hinv)
    rw [hw]
    omega


end DeBruijnTernary.OddPrime

namespace DeBruijnTernary.OddPrime

open PowerSeries Finset
open scoped PowerSeries Nat

variable {p : ℕ} [Fact p.Prime]

def lowAlpha (p n r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if p^r ∣ j then 0 else alpha p n r j

def lowBeta (p n r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if p^r ∣ j then 0 else beta p n r j

theorem low_exp_congruence {n r D : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hD : p^r ∣ D) :
    PrimeLocal.valGE p ((padicValNat p n : ℤ) + 3*r)
      (coeff D (formalExp (lowAlpha p n r)) - coeff D (formalExp (lowBeta p n r))) := by
  have ha : constantCoeff (lowAlpha p n r) = 0 := by simp [lowAlpha]
  have hb : constantCoeff (lowBeta p n r) = 0 := by simp [lowBeta]
  by_cases hD0 : D = 0
  · subst D
    rw [exp_coeff_sum ha, exp_coeff_sum hb]
    simp [PrimeLocal.valGE]
  rw [exp_coeff_sum ha, exp_coeff_sum hb, ← sum_sub_distrib]
  apply PrimeLocal.valGE_sum
  intro M _
  rw [coeff_pow, coeff_pow, mul_sum, mul_sum, ← sum_sub_distrib]
  apply PrimeLocal.valGE_sum
  intro a ham
  have hs : (∑ j ∈ range M, a j) = D := (mem_finsuppAntidiag.mp ham).1
  by_cases hall : ∀ j ∈ range M, ¬ p^r ∣ a j
  · have hpos : ∀ j ∈ range M, 0 < a j := by
      intro j hj
      exact Nat.pos_of_ne_zero (fun hz => hall j hj (hz ▸ dvd_zero _))
    have hlow : ∀ j ∈ range M, padicValNat p (a j) < r := by
      intro j hj
      by_contra! hv
      exact hall j hj ((padicValNat_dvd_iff_le (hpos j hj).ne').2 hv)
    have haa : (∏ j ∈ range M, coeff (a j) (lowAlpha p n r)) = ∏ j ∈ range M, alpha p n r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [lowAlpha, hall j hj]
    have hbb : (∏ j ∈ range M, coeff (a j) (lowBeta p n r)) = ∏ j ∈ range M, beta p n r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [lowBeta, hall j hj]
    rw [haa, hbb, ← mul_sub, one_div, mul_comm ((M.factorial : ℚ)⁻¹), ← div_eq_mul_inv]
    simpa only [card_range] using low_tuple_cubic (n := n) hp hp5 (range M) a (fun j hj => (hpos j hj).ne')
      (hs ▸ Nat.pos_of_ne_zero hD0) (hs ▸ hD) hlow
  · push Not at hall
    obtain ⟨j, hj, hd⟩ := hall
    have haa : (∏ i ∈ range M, coeff (a i) (lowAlpha p n r)) = 0 :=
      prod_eq_zero hj (by simp [lowAlpha, hd])
    have hbb : (∏ i ∈ range M, coeff (a i) (lowBeta p n r)) = 0 :=
      prod_eq_zero hj (by simp [lowBeta, hd])
    rw [haa, hbb, mul_zero, sub_zero]
    exact PrimeLocal.valGE_zero _ _


private theorem central_iterate {j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) :
    PrimeLocal.valGE p (3*((padicValNat p j : ℤ)+1))
      ((central (p^k*j) : ℚ)-(central j : ℚ)) := by
  induction k with
  | zero => simp [PrimeLocal.valGE]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have h := central_delta (p := p) hp hp5
      ((pow_padicValNat_dvd (p := p) (n := j)).mul_left (p^k))
    have hd := PrimeLocal.valGE_mono
      (show 3*((padicValNat p j : ℤ)+1) ≤
        3*((padicValNat p j : ℤ)+1)+padicValNat p (central (p^k*j)) by omega) h
    convert PrimeLocal.valGE_add hd ih using 1
    ring

def highCore (p n r : ℕ) : ℚ⟦X⟧ :=
  mk fun j => (n : ℚ) * (central (p^r*j) : ℚ) / (j : ℚ)

@[simp] theorem highCore_constant (p n r : ℕ) : constantCoeff (highCore p n r) = 0 := by
  simp [highCore]

theorem highCore_step (n r j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    PrimeLocal.valGE p ((padicValNat p n : ℤ)+3*((r : ℤ)+1)) (coeff j (highCore p n (r+1)-highCore p n r)) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff,PrimeLocal.valGE]
  simp only [map_sub,highCore,coeff_mk,pow_succ',mul_assoc]
  have he : (n : ℚ)*(central (p*(p^r*j)) : ℚ)/(j : ℚ) -
      (n : ℚ)*(central (p^r*j) : ℚ)/(j : ℚ) =
      (n : ℚ)*((central (p*(p^r*j)) : ℚ)-(central (p^r*j) : ℚ))*(j : ℚ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  have hd : p^(r+padicValNat p j) ∣ p^r*j := by
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ pow_padicValNat_dvd
  have h := central_delta (p := p) hp hp5 hd
  have hv : PrimeLocal.valGE p (-(padicValNat p j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  have hh := PrimeLocal.valGE_mul (PrimeLocal.valGE_mul (nat_valGE (p := p) n) h) hv
  simp only [Nat.cast_add] at hh
  exact PrimeLocal.valGE_mono (by omega) hh

theorem highCore_log_difference (n r j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    PrimeLocal.valGE p 1 (coeff j (highCore p n r - C (n : ℚ)*centralLog)) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff,PrimeLocal.valGE]
  simp only [map_sub, highCore, coeff_mk, coeff_C_mul, centralLog]
  have he : (n : ℚ)*(central (p^r*j) : ℚ)/(j : ℚ) -
      (n : ℚ)*((central j : ℚ)/(j : ℚ)) =
      (n : ℚ)*((central (p^r*j) : ℚ)-(central j : ℚ))*(j : ℚ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  have hv : PrimeLocal.valGE p (-(padicValNat p j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  exact PrimeLocal.valGE_mono (by omega) (PrimeLocal.valGE_mul (PrimeLocal.valGE_mul (nat_valGE (p := p) n)
    (central_iterate (j := j) hp hp5 r)) hv)

theorem highCore_integral (n r j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    PrimeLocal.valGE p 0 (coeff j (formalExp (highCore p n r))) := by
  let L := C (n : ℚ)*centralLog
  let d := highCore p n r - L
  have hL : constantCoeff L = 0 := by simp [L]
  have hd : constantCoeff d = 0 := by simp [d,hL]
  have he : formalExp (highCore p n r) = formalExp d * formalExp L := by
    rw [← formalExp_add hd hL]
    simp [d]
  rw [he]
  have hpow (j : ℕ) : PrimeLocal.valGE p 0 (coeff j (formalExp L)) := by
    rw [formalExp_C_nat_mul centralLog_constant]
    simpa only [mul_zero] using PrimeLocal.coeff_pow_valGE
      (n := j) (u := 0) (fun i _ => centralExp_integral_prime p i) n
  simpa only [add_zero] using PrimeLocal.coeff_mul_valGE (n := j)
    (fun i _ => AperyOdd.formalExp_integral_of_positive (by decide) hd
      (fun k => highCore_log_difference n r k hp hp5) i)
    (fun i _ => hpow i)

private theorem lowAlpha_integral (n r j : ℕ) :
    PrimeLocal.valGE p 0 (coeff j (formalExp (lowAlpha p n r))) := by
  have hz : constantCoeff (lowAlpha p n r) = 0 := by simp [lowAlpha]
  apply AperyOdd.formalExp_integral_of_positive (u := 1) (by decide) hz
  intro i
  simp only [lowAlpha, coeff_mk]
  split_ifs with hd
  · exact PrimeLocal.valGE_zero _ _
  have hi : i ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  have hv : padicValNat p i < r := by
    by_contra! he
    exact hd ((padicValNat_dvd_iff_le hi).2 he)
  apply PrimeLocal.valGE_mono _ (alpha_bound n r i)
  unfold partWeight
  omega

private def fullAlpha (p n r : ℕ) : ℚ⟦X⟧ := mk (alpha p n r)

private def fullBeta (p n r : ℕ) : ℚ⟦X⟧ := mk (beta p n r)

omit [Fact p.Prime] in
private theorem fullAlpha_eq_log (n r : ℕ) :
    fullAlpha p n r = C ((n*p^r : ℕ) : ℚ) * centralLog := by
  ext j
  simp only [fullAlpha,alpha,AperyOdd.scale,centralLog,coeff_mk,coeff_C_mul,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv]
  ring

private theorem fullBeta_eq_expand (n r : ℕ) :
    fullBeta p n (r+1) = (fullAlpha p n r).expand p (Fact.out (p := p.Prime)).ne_zero := by
  have hp := Fact.out (p := p.Prime)
  ext j
  simp only [coeff_expand,fullBeta,fullAlpha,coeff_mk,beta,alpha,AperyOdd.scale]
  split_ifs with h
  · obtain ⟨m,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hp.pos,Nat.cast_mul,pow_succ]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  · rfl

private theorem alpha_at_multiple (n r j : ℕ) :
    alpha p n r (p^r*j) = coeff j (highCore p n r) := by
  simp only [alpha,AperyOdd.scale,highCore,coeff_mk,Nat.cast_mul,Nat.cast_pow]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  field_simp

private theorem beta_at_multiple (n r j : ℕ) :
    beta p n (r+1) (p^(r+1)*j) = coeff j (highCore p n r) := by
  have h := congrArg (coeff (p*(p^r*j))) (fullBeta_eq_expand (p := p) n r)
  rw [coeff_expand_mul] at h
  rw [pow_succ',mul_assoc]
  simp only [fullBeta,fullAlpha,coeff_mk] at h
  rw [h]
  exact alpha_at_multiple n r j

private theorem fullAlpha_split (n r : ℕ) :
    fullAlpha p n r =
      (highCore p n r).expand (p^r) (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
         + lowAlpha p n r := by
  ext j
  simp only [fullAlpha,map_add,coeff_expand,lowAlpha,coeff_mk]
  split_ifs with hd
  · rw [← alpha_at_multiple, Nat.mul_div_cancel' hd,add_zero]
  · simp

private theorem fullBeta_split (n r : ℕ) :
    fullBeta p n (r+1) =
      (highCore p n r).expand (p^(r+1)) (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
        + lowBeta p n (r+1) := by
  ext j
  simp only [fullBeta,map_add,coeff_expand,lowBeta,coeff_mk]
  split_ifs with hd
  · rw [← beta_at_multiple, Nat.mul_div_cancel' hd,add_zero]
  · simp

private theorem convolution_at_multiple {H A B : ℚ⟦X⟧} {q d : ℕ} {v : ℤ}
    (hq : q ≠ 0) (hd : q ∣ d)
    (hH : ∀ i, PrimeLocal.valGE p 0 (coeff i H))
    (hAB : ∀ j, q ∣ j → PrimeLocal.valGE p v (coeff j (A-B))) :
    PrimeLocal.valGE p v (coeff d (H.expand q hq*(A-B))) := by
  rw [coeff_mul]
  apply PrimeLocal.valGE_sum
  intro ij hij
  have ht := mem_antidiagonal.mp hij
  rw [coeff_expand]
  split_ifs with hi
  · have hj : q ∣ ij.2 := by
      rw [← ht] at hd
      exact (Nat.dvd_add_iff_right hi).2 hd
    simpa only [zero_add] using PrimeLocal.valGE_mul (hH _) (hAB _ hj)
  · simp [PrimeLocal.valGE]

private theorem full_exp_cubic (n r D : ℕ)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hD : p^(r+1) ∣ D) :
    PrimeLocal.valGE p ((padicValNat p n : ℤ)+3*((r : ℤ)+1)) (coeff D
      (formalExp (fullAlpha p n (r+1)) - formalExp (fullBeta p n (r+1)))) := by
  let q := p^(r+1)
  have hq : q ≠ 0 := pow_ne_zero _ hp.ne_zero
  let a := highCore p n (r+1)
  let b := highCore p n r
  let f := lowAlpha p n (r+1)
  let g := lowBeta p n (r+1)
  have ha : constantCoeff a = 0 := highCore_constant _ _ _
  have hb : constantCoeff b = 0 := highCore_constant _ _ _
  have hf : constantCoeff f = 0 := by simp [f,lowAlpha]
  have hg : constantCoeff g = 0 := by simp [g,lowBeta]
  rw [fullAlpha_split,fullBeta_split]
  change PrimeLocal.valGE p _ (coeff D (formalExp (a.expand q hq+f)-formalExp (b.expand q hq+g)))
  rw [formalExp_add (by simp [ha]) hf, formalExp_add (by simp [hb]) hg,
    ← formalExp_expand ha,← formalExp_expand hb]
  let A := formalExp a
  let B := formalExp b
  let F := formalExp f
  let G := formalExp g
  have he : A.expand q hq*F-B.expand q hq*G =
      (A-B).expand q hq*F+B.expand q hq*(F-G) := by
    rw [map_sub]
    ring
  change PrimeLocal.valGE p _ (coeff D (A.expand q hq*F-B.expand q hq*G))
  rw [he,map_add]
  apply PrimeLocal.valGE_add
  · have hv (j : ℕ) : PrimeLocal.valGE p ((padicValNat p n : ℤ)+3*((r : ℤ)+1)) (coeff j ((A-B).expand q hq)) := by
      rw [coeff_expand]
      split
      · exact AperyOdd.formalExp_congr_of_integral (by omega) ha hb
          (fun i => highCore_integral n r i hp hp5)
          (fun i => highCore_step n r i hp hp5) _
      · exact PrimeLocal.valGE_zero _ _
    simpa only [add_zero] using PrimeLocal.coeff_mul_valGE (n := D)
      (fun i _ => hv i) (fun j _ => lowAlpha_integral (p := p) n (r+1) j)
  · refine convolution_at_multiple hq hD (fun j => highCore_integral n r j hp hp5) (fun j hj => ?_)
    have h := low_exp_congruence (n := n) hp hp5 hj
    simpa only [F,G,f,g,Nat.cast_add,Nat.cast_one,map_sub] using h

theorem closedIterate_tower_large_prime {c n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hc : c ≠ 0) :
    PrimeLocal.valGE p (3*((r : ℤ)+1))
      (closedIterate c (n*p^(r+1)) - closedIterate c (n*p^r)) := by
  have hcn : c*n ≠ 0 ∨ n = 0 := by
    rcases eq_or_ne n 0 with h | h
    · exact Or.inr h
    · exact Or.inl (mul_ne_zero hc h)
  rcases hcn with hn | hn
  · have h := full_exp_cubic (c*n) r (n*p^(r+1)) hp hp5 (dvd_mul_left _ _)
    have hE (f : ℚ⟦X⟧) :
        coeff (n*p^(r+1)) (f.expand p hp.ne_zero) = coeff (n*p^r) f := by
      rw [show n*p^(r+1) = p*(n*p^r) by rw [pow_succ]; ring, coeff_expand_mul]
    rw [map_sub, fullBeta_eq_expand, ← formalExp_expand (show constantCoeff (fullAlpha p (c*n) r) = 0 by simp [fullAlpha_eq_log]), hE] at h
    rw [fullAlpha_eq_log, fullAlpha_eq_log] at h
    have hfactor (j : ℕ) : c*n*p^j = c*(n*p^j) := by ring
    rw [hfactor, hfactor] at h
    unfold closedIterate
    rw [← sub_div, div_eq_mul_inv]
    have hv : PrimeLocal.valGE p (-(padicValNat p c : ℤ)) (c : ℚ)⁻¹ := by
      right; rw [padicValRat.inv, padicValRat.of_nat]
    apply PrimeLocal.valGE_mono _ (PrimeLocal.valGE_mul h hv)
    have hcnv : padicValNat p (c*n) = padicValNat p c + padicValNat p n :=
      padicValNat.mul hc (right_ne_zero_of_mul hn)
    rw [hcnv, Nat.cast_add]
    omega
  · simp [hn, PrimeLocal.valGE]

/-- The source congruence in the form of an integer witness at primes at least five. -/
theorem literalIterate_integer_tower_large_prime {c n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hc : c ≠ 0) (hn : n ≠ 0) :
    ∃ k : ℤ, literalIterate c (n*p^(r+1)) - literalIterate c (n*p^r) =
      (p : ℚ)^(3*(r+1)) * (k : ℚ) := by
  obtain ⟨a, ha⟩ := literalIterate_integral hc (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero : p^(r+1) ≠ 0))
  obtain ⟨b, hb⟩ := literalIterate_integral hc (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero : p^r ≠ 0))
  have ht := closedIterate_tower_large_prime (n := n) (r := r) hp hp5 hc
  rw [← literalIterate_eq_closed hc (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero)),
    ← literalIterate_eq_closed hc (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero))] at ht
  rw [ha, hb, ← Int.cast_sub] at ht ⊢
  unfold PrimeLocal.valGE at ht
  rcases ht with hz | hz
  · simp [hz]
  have hs : a-b ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, padicValRat.zero] at hz
    omega
  have hnat : (a-b).natAbs ≠ 0 := fun h => hs (Int.natAbs_eq_zero.mp h)
  rw [padicValRat.of_int, padicValInt] at hz
  have hle : 3*(r+1) ≤ padicValNat p (a-b).natAbs := by omega
  have hd := (padicValNat_dvd_iff_le hnat).2 hle
  have hd' : (p : ℤ)^(3*(r+1)) ∣ a-b := by
    apply Int.dvd_natAbs.mp
    exact_mod_cast hd
  obtain ⟨k, hk⟩ := hd'
  exact ⟨k, by exact_mod_cast hk⟩


end DeBruijnTernary.OddPrime

namespace DeBruijnTernary

open PowerSeries
open scoped PowerSeries Nat

private theorem central_factorial_ratio (n : ℕ) :
    ((3*n).factorial : ℚ) / ((n.factorial : ℚ)^3) = (central n : ℚ) := by
  apply (div_eq_iff (by positivity)).2
  exact_mod_cast (central_mul_factorial n).symm

private theorem times_X_log_derivative (a : ℕ → ℚ) :
    X * derivative ℚ (sequenceLog a) = PowerSeries.mk (fun j => if j = 0 then 0 else a j) := by
  ext j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [Nat.succ_eq_add_one, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative]
  simp only [sequenceLog, coeff_mk, Nat.succ_ne_zero, if_false]
  rw [Nat.cast_add, Nat.cast_one]
  field_simp

private theorem log_equation_picks_exp (a : ℕ → ℚ) {G : ℚ⟦X⟧}
    (hG0 : constantCoeff G = 1)
    (hGd : X * derivative ℚ G = G * PowerSeries.mk (fun j => if j = 0 then 0 else a j)) :
    G = formalExp (sequenceLog a) := by
  have hD : derivative ℚ G = derivative ℚ (sequenceLog a) * G := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    rw [hGd, ← times_X_log_derivative]
    ring
  apply derivative_equation_unique hD (formalExp_derivative (sequenceLog_constant a))
  rw [hG0, formalExp_constant (sequenceLog_constant a)]

theorem catalog_diag_eq_second (E F : ℚ⟦X⟧)
    (he : constantCoeff E = 1)
    (hed : X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else OMA.S_oeis_a362733.A006480 k))
    (hf : constantCoeff F = 1)
    (hfd : X * derivative ℚ F = F * (PowerSeries.mk fun k => if k = 0 then 0 else OMA.S_oeis_a362733.diag E k)) :
    ∀ j, OMA.S_oeis_a362733.diag F j = literalIterate 2 j := by
  have hcentral (j : ℕ) : OMA.S_oeis_a362733.A006480 j = literalIterate 0 j :=
    central_factorial_ratio j
  have hE : E = formalExp (sequenceLog (literalIterate 0)) :=
    log_equation_picks_exp _ he (by simpa only [hcentral] using hed)
  have hfirst (j : ℕ) : OMA.S_oeis_a362733.diag E j = literalIterate 1 j := by
    rw [hE]
    rfl
  have hF : F = formalExp (sequenceLog (literalIterate 1)) :=
    log_equation_picks_exp _ hf (by simpa only [hfirst] using hfd)
  have hsecond (j : ℕ) : OMA.S_oeis_a362733.diag F j = literalIterate 2 j := by
    rw [hF]
    rfl
  exact hsecond

/-- The cubic congruence for every positive iterate and odd prime.
The case at three is new. Blanco Gómez established the cases at primes at least five. -/
theorem literalIterate_integer_tower_odd_prime {p c n r : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hc : c ≠ 0) (hn : n ≠ 0) :
    ∃ k : ℤ, literalIterate c (n*p^(r+1)) - literalIterate c (n*p^r) =
      (p : ℚ)^(3*(r+1)) * (k : ℚ) := by
  by_cases he : p = 3
  · subst p
    exact literalIterate_integer_tower_three hc hn
  · have hne : p ≠ 4 := fun he => by subst p; exact (by decide : ¬Nat.Prime 4) hp
    let _ : Fact p.Prime := ⟨hp⟩
    exact OddPrime.literalIterate_integer_tower_large_prime hp (by omega) hc hn

end DeBruijnTernary

open DeBruijnTernary in
theorem OMA.solution : type_of% @OMA.S_oeis_a362733.main := by
  intro E F he hed hf hfd p hp hp3 n hn r hr
  have hsecond := catalog_diag_eq_second E F he hed hf hfd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [hsecond, Nat.succ_sub_one]
  exact literalIterate_integer_tower_odd_prime hp hp3 (by decide : 2 ≠ 0) hn.ne'
