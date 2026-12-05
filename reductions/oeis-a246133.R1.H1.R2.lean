import OMAReductions.R_oeis_a246133_R1

/-!
# Prime powers in A246133: the last possible base-p digit

This reduction proves the full central Jacobsthal congruence, rather than assuming it.
The base-prime obstruction is analyzed by pairing i with p-i. With weights w_i = 1/(i(p-i))
modulo p^4 on the half interval, let A and B be the least nonnegative representatives of
sum w_i and sum w_i^2. For every prime p ≥ 7 we prove the exact test

  p^6 divides C(2p,p)-2  iff  A = p^3 * ((B / p) % p).

Here p divides B, and p = 5 is ruled out by computation. H1 asks whether both moments can
vanish to the required orders; H2 asks whether the surviving nonzero digits can coincide.
Neither remaining assertion involves a binomial coefficient or an unbounded power level.
The reduced-residue block proof of the lift and the paired moment calculation are independent.
-/

namespace OMA.R_oeis_a246133_R1_H1_R2

open Finset

lemma square_moment (modulus : ℕ) [NeZero modulus] (two : Nat.Coprime 2 modulus)
    (three : Nat.Coprime 3 modulus) :
    ∑ unit : (ZMod modulus)ˣ, (unit : ZMod modulus) ^ 2 = 0 := by
  classical
  let double := ZMod.unitOfCoprime 2 two
  let total := ∑ unit : (ZMod modulus)ˣ, (unit : ZMod modulus) ^ 2
  have rescale : (4 : ZMod modulus) * total = total := by
    calc
      _ = ∑ unit : (ZMod modulus)ˣ, ((double * unit : (ZMod modulus)ˣ) : ZMod modulus) ^ 2 := by
        dsimp [total]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro unit _
        simp only [double, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
        ring
      _ = total := Equiv.sum_comp (Equiv.mulLeft double) (fun unit : (ZMod modulus)ˣ => (unit : ZMod modulus) ^ 2)
  have invert : IsUnit (3 : ZMod modulus) := (ZMod.isUnit_iff_coprime 3 modulus).mpr three
  apply invert.mul_right_inj.mp
  change (3 : ZMod modulus) * total = 3 * 0
  linear_combination rescale

lemma sum_weights (modulus : ℕ) [NeZero modulus] (two : Nat.Coprime 2 modulus)
    (three : Nat.Coprime 3 modulus) :
    let residues (modulus : ℕ) := (range modulus).filter fun digit => digit.Coprime modulus
    let weight (modulus digit : ℕ) := (((digit : ZMod modulus)⁻¹) ^ 2).val
    ∑ digit ∈ residues modulus, (weight modulus digit : ZMod modulus) = 0 := by
  intro residues weight
  classical
  let toUnit (digit : ℕ) (h : digit ∈ residues modulus) := ZMod.unitOfCoprime digit (Finset.mem_filter.mp h).2
  have reorder : (∑ digit ∈ residues modulus, (weight modulus digit : ZMod modulus)) =
      ∑ unit : (ZMod modulus)ˣ, ((unit : ZMod modulus)⁻¹) ^ 2 := by
    refine Finset.sum_bij' toUnit (fun unit _ => (unit : ZMod modulus).val) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
    · intro unit _
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime unit⟩
    · intro digit hd
      exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hd).1)
    · intro unit hu
      apply Units.ext
      exact ZMod.natCast_zmod_val _
    · intro digit hd
      change (((((digit : ZMod modulus)⁻¹) ^ 2).val : ℕ) : ZMod modulus) = _
      rw [ZMod.natCast_zmod_val]; rfl
  rw [reorder]
  calc
    _ = ∑ unit : (ZMod modulus)ˣ, (unit : ZMod modulus) ^ 2 := by
      simp_rw [ZMod.inv_coe_unit]
      exact Equiv.sum_comp (Equiv.inv (ZMod modulus)ˣ) (fun unit : (ZMod modulus)ˣ => (unit : ZMod modulus) ^ 2)
    _ = 0 := square_moment modulus two three

lemma scaled_lift {modulus left right : ℕ} (congruent : left ≡ right [MOD modulus]) :
    (modulus : ZMod (modulus ^ 3)) ^ 2 * (left : ZMod (modulus ^ 3)) =
      (modulus : ZMod (modulus ^ 3)) ^ 2 * (right : ZMod (modulus ^ 3)) := by
  have bigger : modulus ^ 2 * left ≡ modulus ^ 2 * right [MOD modulus ^ 3] := by
    simpa only [pow_succ modulus 2] using congruent.mul_left' (modulus ^ 2)
  exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).mpr bigger

lemma reflected_pair {R : Type*} [CommRing R] (scale shift digit coefficient : R)
    (nil : scale ^ 3 = 0) (inverseSq : scale ^ 2 * (digit ^ 2 * coefficient) = scale ^ 2) :
    (scale * shift + digit) * (scale * shift + (scale - digit)) =
      (digit * (scale - digit)) * (1 - scale ^ 2 * shift * (shift + 1) * coefficient) := by
  linear_combination (digit * coefficient * shift * (shift + 1)) * nil - (shift * (shift + 1)) * inverseSq

lemma reflect_residues {modulus : ℕ} (hm : 1 < modulus) {R : Type*} [CommMonoid R] (f : ℕ → R) :
    let residues (modulus : ℕ) := (range modulus).filter fun digit => digit.Coprime modulus
    ∏ digit ∈ residues modulus, f (modulus - digit) = ∏ digit ∈ residues modulus, f digit := by
  intro residues
  have remains {digit : ℕ} (hd : digit ∈ residues modulus) : modulus - digit ∈ residues modulus := by
    obtain ⟨inside, primeTo⟩ := mem_filter.mp hd
    have under := mem_range.mp inside
    have positive : digit ≠ 0 := by rintro rfl; simp [Nat.Coprime] at primeTo; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (Nat.coprime_self_sub_left under.le).mpr primeTo⟩
  refine Finset.prod_nbij' (fun digit => modulus - digit) (fun digit => modulus - digit)
    (fun _ h => remains h) (fun _ h => remains h) ?_ ?_ (fun _ _ => rfl)
  all_goals intro digit hd; have := mem_range.mp (mem_filter.mp hd).1; omega

lemma block_square (modulus shift : ℕ) (hm : 1 < modulus) (two : Nat.Coprime 2 modulus)
    (three : Nat.Coprime 3 modulus) :
    let residues (modulus : ℕ) := (range modulus).filter fun digit => digit.Coprime modulus
    let block (modulus shift : ℕ) := ∏ digit ∈ residues modulus, (modulus * shift + digit)
    (block modulus shift : ZMod (modulus ^ 3)) ^ 2 = (block modulus 0 : ZMod (modulus ^ 3)) ^ 2 := by
  intro residues block
  let weight (modulus digit : ℕ) := (((digit : ZMod modulus)⁻¹) ^ 2).val
  classical
  let : NeZero modulus := ⟨by omega⟩
  let ringType := ZMod (modulus ^ 3)
  let scale : ringType := modulus
  let offset : ringType := shift
  let eps : ringType := scale ^ 2 * offset * (offset + 1)
  have cube : scale ^ 3 = 0 := by
    change (modulus : ZMod (modulus ^ 3)) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have nil : eps * eps = 0 := by dsimp [eps]; linear_combination (scale * offset ^ 2 * (offset + 1) ^ 2) * cube
  have inverses (digit : ℕ) (hd : digit ∈ residues modulus) :
      scale ^ 2 * ((digit : ringType) ^ 2 * (weight modulus digit : ringType)) = scale ^ 2 := by
    have good := ZMod.coe_mul_inv_eq_one digit (mem_filter.mp hd).2
    have reduced : digit ^ 2 * weight modulus digit ≡ 1 [MOD modulus] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one, weight, ZMod.natCast_zmod_val, ← mul_pow, good, one_pow]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one, mul_one] using scaled_lift reduced
  have weightSum : scale ^ 2 * (∑ digit ∈ residues modulus, (weight modulus digit : ringType)) = 0 := by
    have h : (∑ digit ∈ residues modulus, weight modulus digit) ≡ 0 [MOD modulus] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa only [Nat.cast_sum, Nat.cast_zero] using sum_weights modulus two three
    simpa only [Nat.cast_sum, Nat.cast_zero, mul_zero] using scaled_lift h
  have epsSum : eps * (∑ digit ∈ residues modulus, (weight modulus digit : ringType)) = 0 := by
    dsimp [eps]; linear_combination (offset * (offset + 1)) * weightSum
  let f := fun digit : ℕ => scale * offset + (digit : ringType)
  have product : (block modulus shift : ringType) = ∏ digit ∈ residues modulus, f digit := by
    calc
      _ = ∏ digit ∈ residues modulus, ((modulus * shift + digit : ℕ) : ZMod (modulus ^ 3)) :=
        Nat.cast_prod (R := ZMod (modulus ^ 3)) _ _
      _ = _ := by apply Finset.prod_congr rfl; intro digit _; simp [f, scale, offset]
  have base : (block modulus 0 : ringType) = ∏ digit ∈ residues modulus, (digit : ringType) := by
    simp only [block, mul_zero, zero_add]
    exact Nat.cast_prod (R := ZMod (modulus ^ 3)) _ _
  have paired (digit : ℕ) (hd : digit ∈ residues modulus) :
      f digit * f (modulus - digit) = ((digit : ringType) * ((modulus - digit : ℕ) : ringType)) *
        (1 - eps * (weight modulus digit : ringType)) := by
    have less := mem_range.mp (mem_filter.mp hd).1
    simp only [f, Nat.cast_sub less.le, eps]
    exact reflected_pair scale offset _ _ cube (inverses digit hd)
  rw [product, base, pow_two, pow_two]
  calc
    _ = ∏ digit ∈ residues modulus, (f digit * f (modulus - digit)) := by
      rw [Finset.prod_mul_distrib, reflect_residues hm f]
    _ = ∏ digit ∈ residues modulus, (((digit : ringType) * ((modulus - digit : ℕ) : ringType)) *
        (1 - eps * (weight modulus digit : ringType))) := Finset.prod_congr rfl paired
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        OMA.R_oeis_a246133_R1.prod_one_sub_of_sq_zero eps nil, epsSum, sub_zero, mul_one,
        reflect_residues hm (fun digit : ℕ => (digit : ringType))]

lemma block_congruent (modulus shift : ℕ) (hm : 1 < modulus) (two : Nat.Coprime 2 modulus)
    (three : Nat.Coprime 3 modulus) :
    let residues (modulus : ℕ) := (range modulus).filter fun digit => digit.Coprime modulus
    let block (modulus shift : ℕ) := ∏ digit ∈ residues modulus, (modulus * shift + digit)
    block modulus shift ≡ block modulus 0 [MOD modulus ^ 3] := by
  intro residues block
  have near : block modulus shift ≡ block modulus 0 [MOD modulus] := by
    dsimp only [block]
    exact Nat.ModEq.prod fun digit _ => by simp [Nat.ModEq, Nat.add_mod]
  have base : (block modulus 0).Coprime modulus := by
    simp only [block, mul_zero, zero_add]
    exact Nat.coprime_prod_left_iff.mpr (fun digit hd => (mem_filter.mp hd).2)
  have combined : (block modulus shift + block modulus 0).Coprime modulus := by
    have h : block modulus shift + block modulus 0 ≡ 2 * block modulus 0 [MOD modulus] := by
      simpa only [two_mul] using near.add_right (block modulus 0)
    exact (show (block modulus shift + block modulus 0).gcd modulus = 1 from
      h.gcd_eq.trans (two.mul_left base))
  have unit : IsUnit ((block modulus shift : ZMod (modulus ^ 3)) + block modulus 0) := by
    rw [← Nat.cast_add, ZMod.isUnit_iff_coprime]; exact combined.pow_right 3
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  apply unit.mul_right_inj.mp
  linear_combination block_square modulus shift hm two three

lemma strip_factorial (prime number : ℕ) :
    let stripped (prime number : ℕ) := ∏ i ∈ range number, if prime ∣ i + 1 then 1 else i + 1
    number.factorial = prime ^ (number / prime) * (number / prime).factorial * stripped prime number := by
  intro stripped
  induction number with
  | zero => simp [stripped]
  | succ number ih =>
    have next : stripped prime (number + 1) = stripped prime number *
        (if prime ∣ number + 1 then 1 else number + 1) := Finset.prod_range_succ ..
    rw [Nat.factorial_succ, ih, next]
    by_cases multiple : prime ∣ number + 1
    · have current : prime * (number / prime + 1) = number + 1 := by
        rw [← Nat.succ_div_of_dvd multiple, Nat.mul_div_cancel' multiple]
      rw [Nat.succ_div_of_dvd multiple, pow_succ, Nat.factorial_succ, if_pos multiple]
      conv_lhs => lhs; rw [← current]
      ring
    · rw [Nat.succ_div_of_not_dvd multiple, if_neg multiple]; ring

lemma central_factorial (number : ℕ) : Nat.centralBinom number * number.factorial ^ 2 = (2 * number).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show number ≤ 2 * number by omega)
  simpa only [Nat.centralBinom, show 2 * number - number = number by omega, pow_two, mul_assoc] using h

lemma central_strip (prime multiple : ℕ) (hp : 0 < prime) :
    let stripped (prime number : ℕ) := ∏ i ∈ range number, if prime ∣ i + 1 then 1 else i + 1
    Nat.centralBinom (prime * multiple) * stripped prime (prime * multiple) ^ 2 =
      Nat.centralBinom multiple * stripped prime (2 * (prime * multiple)) := by
  intro stripped
  have f1 := strip_factorial prime (prime * multiple)
  rw [Nat.mul_div_cancel_left _ hp] at f1
  have f2 := strip_factorial prime (2 * (prime * multiple))
  have div2 : 2 * (prime * multiple) / prime = 2 * multiple := by
    rw [show 2 * (prime * multiple) = prime * (2 * multiple) by ring, Nat.mul_div_cancel_left _ hp]
  rw [div2, ← central_factorial multiple, show 2 * multiple = multiple + multiple by omega, pow_add] at f2
  have total := central_factorial (prime * multiple)
  rw [f1, f2] at total
  apply Nat.eq_of_mul_eq_mul_left (show 0 < prime ^ multiple * prime ^ multiple * multiple.factorial ^ 2 by positivity)
  linear_combination total

lemma strip_block (prime exponent shift : ℕ) (hp : prime.Prime) (he : 0 < exponent) :
    let residues (modulus : ℕ) := (range modulus).filter fun digit => digit.Coprime modulus
    let block (modulus shift : ℕ) := ∏ digit ∈ residues modulus, (modulus * shift + digit)
    let modulus := prime ^ exponent
    (∏ i ∈ range modulus, if prime ∣ modulus * shift + i + 1 then 1 else modulus * shift + i + 1) =
      block modulus shift := by
  intro residues block
  let modulus := prime ^ exponent
  change (∏ i ∈ range modulus, if prime ∣ modulus * shift + i + 1 then 1 else modulus * shift + i + 1) = _
  let f := fun i : ℕ => if prime ∣ modulus * shift + i then 1 else modulus * shift + i
  have divM : prime ∣ modulus := dvd_pow_self prime he.ne'
  have divS := divM.trans (dvd_mul_right modulus shift)
  have f0 : f 0 = 1 := by simp [f, divS]
  have fm : f modulus = 1 := if_pos (dvd_add divS divM)
  have rotate := (Finset.prod_range_succ' f modulus).symm.trans (Finset.prod_range_succ f modulus)
  rw [f0, fm, mul_one, mul_one] at rotate
  calc
    _ = ∏ i ∈ range modulus, f (i + 1) := by simp only [f, add_assoc]
    _ = ∏ i ∈ range modulus, f i := rotate
    _ = block modulus shift := by
      simp only [block, residues, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      have eligible : i.Coprime modulus ↔ ¬ prime ∣ i := by
        rw [show modulus = prime ^ exponent from rfl, Nat.coprime_pow_right_iff he, Nat.coprime_comm,
          hp.coprime_iff_not_dvd]
      by_cases h : prime ∣ i
      · rw [if_neg (fun hi => eligible.mp hi h)]; exact if_pos (dvd_add divS h)
      · rw [if_pos (eligible.mpr h)]; exact if_neg (fun hv => h ((Nat.dvd_add_right divS).mp hv))

lemma strip_blocks (prime exponent count : ℕ) (hp : prime.Prime) (hp5 : 5 ≤ prime) (he : 0 < exponent) :
    let residues (modulus : ℕ) := (range modulus).filter fun digit => digit.Coprime modulus
    let block (modulus shift : ℕ) := ∏ digit ∈ residues modulus, (modulus * shift + digit)
    let stripped (prime number : ℕ) := ∏ i ∈ range number, if prime ∣ i + 1 then 1 else i + 1
    stripped prime ((prime ^ exponent) * count) ≡ block (prime ^ exponent) 0 ^ count [MOD (prime ^ exponent) ^ 3] := by
  intro residues block stripped
  let modulus := prime ^ exponent
  have greater : 1 < modulus := one_lt_pow₀ hp.one_lt he.ne'
  have two : Nat.Coprime 2 modulus := ((Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm).pow_right exponent
  have three : Nat.Coprime 3 modulus := ((Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm).pow_right exponent
  change stripped prime (modulus * count) ≡ block modulus 0 ^ count [MOD modulus ^ 3]
  induction count with
  | zero => simp [stripped, Nat.ModEq]
  | succ count ih =>
    rw [Nat.mul_succ, pow_succ]
    have unfoldBlock : stripped prime (modulus * count + modulus) = stripped prime (modulus * count) * block modulus count := by
      dsimp only [stripped]
      rw [Finset.prod_range_add, strip_block prime exponent count hp he]
    rw [unfoldBlock]
    exact ih.mul (block_congruent modulus count greater two three)

lemma jacobsthal (prime level coeff : ℕ) (hp : prime.Prime) (hp5 : 5 ≤ prime) :
    Nat.centralBinom (prime ^ (level + 1) * coeff) ≡ Nat.centralBinom (prime ^ level * coeff)
      [MOD (prime ^ (level + 1)) ^ 3] := by
  let residues (modulus : ℕ) := (range modulus).filter fun digit => digit.Coprime modulus
  let block (modulus shift : ℕ) := ∏ digit ∈ residues modulus, (modulus * shift + digit)
  let stripped (prime number : ℕ) := ∏ i ∈ range number, if prime ∣ i + 1 then 1 else i + 1
  let modulus := prime ^ (level + 1)
  let small := prime ^ level * coeff
  have eq : prime * small = modulus * coeff := by dsimp [small, modulus]; rw [pow_succ']; ring
  have doubled : 2 * (prime * small) = modulus * (2 * coeff) := by rw [eq]; ring
  have relation := central_strip prime small hp.pos
  rw [doubled, eq] at relation
  let base := block modulus 0
  have cop : base.Coprime modulus := by
    simp only [base, block, mul_zero, zero_add, Nat.coprime_prod_left_iff]
    exact fun digit hd => (mem_filter.mp hd).2
  have first := strip_blocks prime (level + 1) coeff hp hp5 (by omega)
  have twice := strip_blocks prime (level + 1) (2 * coeff) hp hp5 (by omega)
  change stripped prime (modulus * coeff) ≡ base ^ coeff [MOD modulus ^ 3] at first
  change stripped prime (modulus * (2 * coeff)) ≡ base ^ (2 * coeff) [MOD modulus ^ 3] at twice
  have comb : Nat.centralBinom (modulus * coeff) * (base ^ coeff) ^ 2 ≡
      Nat.centralBinom small * (base ^ coeff) ^ 2 [MOD modulus ^ 3] := by
    calc
      _ ≡ Nat.centralBinom (modulus * coeff) * stripped prime (modulus * coeff) ^ 2 [MOD modulus ^ 3] :=
        (first.symm.pow 2).mul_left _
      _ = Nat.centralBinom small * stripped prime (modulus * (2 * coeff)) := relation
      _ ≡ Nat.centralBinom small * (base ^ coeff) ^ 2 [MOD modulus ^ 3] := by
        simpa only [mul_comm 2 coeff, pow_mul] using twice.mul_left (Nat.centralBinom small)
  have hu : IsUnit (((base ^ coeff) ^ 2 : ℕ) : ZMod (modulus ^ 3)) :=
    (ZMod.isUnit_iff_coprime ..).mpr (((cop.pow_left coeff).pow_left 2).pow_right 3)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  apply hu.mul_left_inj.mp
  simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff ..).mpr comb

lemma paired_product {R : Type*} [CommMonoid R] (prime : ℕ) (odd : Odd prime)
    (f : ℕ → R) :
    ∏ digit ∈ Ico 1 prime, f digit =
      ∏ digit ∈ Ico 1 (prime / 2 + 1), (f digit * f (prime - digit)) := by
  obtain ⟨half, value⟩ := odd
  have cut : prime / 2 + 1 ≤ prime := by omega
  have mirror := Finset.prod_Ico_reflect f 1 (m := prime / 2 + 1) (n := prime) (by omega)
  rw [show prime + 1 - (prime / 2 + 1) = prime / 2 + 1 by omega,
    show prime + 1 - 1 = prime by omega] at mirror
  rw [Finset.prod_mul_distrib, mirror]
  exact (Finset.prod_Ico_consecutive f (by omega) cut).symm

lemma pair_unit (prime power digit : ℕ) (hp : prime.Prime) (inside : digit ∈ Ico 1 prime) :
    IsUnit ((digit * (prime - digit) : ℕ) : ZMod (prime ^ power)) := by
  obtain ⟨lower, upper⟩ := mem_Ico.mp inside
  exact (ZMod.isUnit_iff_coprime ..).mpr (((Nat.coprime_of_lt_prime (by omega) upper hp).symm.mul_left
    (Nat.coprime_of_lt_prime (by omega) (show prime - digit < prime by omega) hp).symm).pow_right power)

lemma binomial_product (prime : ℕ) (hp : prime.Prime) (h5 : 5 ≤ prime) :
    (Nat.centralBinom prime : ZMod (prime ^ 6)) =
      2 * ∏ digit ∈ Ico 1 (prime / 2 + 1),
        (1 + 2 * (prime : ZMod (prime ^ 6)) ^ 2 *
          (((digit * (prime - digit) : ℕ) : ZMod (prime ^ 6))⁻¹)) := by
  let R := ZMod (prime ^ 6)
  let den := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : R)
  have odd := hp.odd_of_ne_two (by omega)
  have natural := OMA.R_oeis_a246133_R1.cb_mul_fact (prime - 1)
  rw [Nat.sub_add_cancel hp.one_le] at natural
  have frac := congrArg (Nat.cast : ℕ → R) natural
  simp only [R, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod, Nat.cast_add] at frac
  have denom : ((prime - 1).factorial : R) = ∏ digit ∈ Ico 1 (prime / 2 + 1), den digit := by
    have prodFact := Finset.prod_Ico_id_eq_factorial (prime - 1)
    rw [Nat.sub_add_cancel hp.one_le, paired_product prime odd] at prodFact
    simpa only [den, R, Nat.cast_prod] using congrArg (Nat.cast : ℕ → R) prodFact.symm
  have invFact : IsUnit (((prime - 1).factorial : ℕ) : R) :=
    (ZMod.isUnit_iff_coprime ..).mpr ((((hp.coprime_iff_not_dvd).mpr (by rw [hp.dvd_factorial]; omega)).symm).pow_right 6)
  apply invFact.mul_left_inj.mp
  rw [frac, paired_product prime odd (fun digit : ℕ => (prime : R) + (digit : R)), denom]
  simp only [mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro digit hd
  have bounds := mem_Ico.mp hd
  have full : digit ∈ Ico 1 prime := mem_Ico.mpr ⟨bounds.1, by omega⟩
  have inverse := ZMod.mul_inv_of_unit (den digit) (pair_unit prime 6 digit hp full)
  change ((prime : R) + digit) * ((prime : R) + ((prime - digit : ℕ) : R)) =
    (1 + 2 * ((prime : R) ^ 2 * (den digit)⁻¹)) * den digit
  rw [show (1 + 2 * ((prime : R) ^ 2 * (den digit)⁻¹)) * den digit = den digit + 2 * (prime : R) ^ 2 by
    linear_combination (2 * (prime : R) ^ 2) * inverse]
  simp only [den, R, Nat.cast_mul, Nat.cast_sub (mem_Ico.mp full).2.le]
  ring

lemma double_product {R index : Type*} [CommRing R] (epsilon : R) (nil : epsilon ^ 3 = 0)
    (indices : Finset index) (f : index → R) :
    2 * ∏ item ∈ indices, (1 + epsilon * f item) = 2 + 2 * epsilon * (∑ item ∈ indices, f item) +
      epsilon ^ 2 * ((∑ item ∈ indices, f item) ^ 2 - ∑ item ∈ indices, (f item) ^ 2) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | insert item indices absent ih =>
    rw [prod_insert absent, sum_insert absent, sum_insert absent]
    linear_combination (1 + epsilon * f item) * ih +
      (f item * ((∑ other ∈ indices, f other) ^ 2 - ∑ other ∈ indices, (f other) ^ 2)) * nil

lemma cancel_prime_sq (prime : ℕ) (positive : 0 < prime) (value : ZMod (prime ^ 6)) :
    (prime : ZMod (prime ^ 6)) ^ 2 * value = 0 ↔
      ZMod.castHom (pow_dvd_pow prime (by decide : 4 ≤ 6)) (ZMod (prime ^ 4)) value = 0 := by
  let : NeZero (prime ^ 6) := ⟨(pow_pos positive 6).ne'⟩
  have val_eq := ZMod.natCast_zmod_val value
  rw [← val_eq, map_natCast, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff]
  suffices ∀ rep : ℕ, prime ^ 6 ∣ prime ^ 2 * rep ↔ prime ^ 4 ∣ rep from this value.val
  intro rep
  rw [show prime ^ 6 = prime ^ 2 * prime ^ 4 by ring]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (pow_pos positive 2), Nat.mul_dvd_mul_left _⟩

lemma remove_quadratic {R : Type*} [CommRing R] (scale first second : R) (nil : scale ^ 2 = 0) :
    first + scale * (first ^ 2 - second) = 0 ↔ first = scale * second := by
  constructor
  · intro eqn
    have vanish : scale * first = 0 := by
      linear_combination scale * eqn - (first ^ 2 - second) * nil
    linear_combination eqn - first * vanish
  · intro eqn
    rw [eqn]
    linear_combination (scale * second ^ 2) * nil

lemma cast_inverse {smaller larger : ℕ} (divides : smaller ∣ larger) (natural : ℕ)
    (unit : IsUnit (natural : ZMod larger)) :
    ZMod.castHom divides (ZMod smaller) ((natural : ZMod larger)⁻¹) = (natural : ZMod smaller)⁻¹ := by
  apply Eq.symm
  apply ZMod.inv_eq_of_mul_eq_one
  simpa only [map_mul, map_natCast, map_one] using
    congrArg (ZMod.castHom divides (ZMod smaller)) (ZMod.mul_inv_of_unit (natural : ZMod larger) unit)

lemma moments_iff (prime : ℕ) (hp : prime.Prime) (h5 : 5 ≤ prime) :
    let digits := Ico 1 (prime / 2 + 1)
    let weight := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 4))⁻¹
    prime ^ 6 ∣ Nat.centralBinom prime - 2 ↔
      (∑ digit ∈ digits, weight digit) = (prime : ZMod (prime ^ 4)) ^ 2 * ∑ digit ∈ digits, (weight digit) ^ 2 := by
  let digits := Ico 1 (prime / 2 + 1)
  let big := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 6))⁻¹
  let small := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 4))⁻¹
  let first := ∑ digit ∈ digits, big digit
  let second := ∑ digit ∈ digits, (big digit) ^ 2
  let reduce := ZMod.castHom (pow_dvd_pow prime (by decide : 4 ≤ 6)) (ZMod (prime ^ 4))
  have hp6 : (prime : ZMod (prime ^ 6)) ^ 6 = 0 := by exact_mod_cast ZMod.natCast_self (prime ^ 6)
  have hp4 : ((prime : ZMod (prime ^ 4)) ^ 2) ^ 2 = 0 := by
    rw [← pow_mul]; exact_mod_cast ZMod.natCast_self (prime ^ 4)
  have expand := double_product (2 * (prime : ZMod (prime ^ 6)) ^ 2)
    (by linear_combination 8 * hp6) digits big
  have total : (Nat.centralBinom prime : ZMod (prime ^ 6)) - 2 =
      4 * ((prime : ZMod (prime ^ 6)) ^ 2 * (first + (prime : ZMod (prime ^ 6)) ^ 2 * (first ^ 2 - second))) := by
    rw [binomial_product prime hp h5]
    dsimp only [first, second]
    linear_combination expand
  have two : IsUnit (2 : ZMod (prime ^ 6)) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr ((Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp).symm.pow_right 6)
  have four : IsUnit (4 : ZMod (prime ^ 6)) := by convert two.mul two using 1; norm_num
  have reduce_w (digit : ℕ) (hd : digit ∈ digits) : reduce (big digit) = small digit := by
    have bounds := mem_Ico.mp hd
    exact cast_inverse _ _ (pair_unit prime 6 digit hp (mem_Ico.mpr ⟨bounds.1, by omega⟩))
  have reduce_first : reduce first = ∑ digit ∈ digits, small digit := by
    rw [show reduce first = ∑ digit ∈ digits, reduce (big digit) by exact map_sum ..]
    exact sum_congr rfl reduce_w
  have reduce_second : reduce second = ∑ digit ∈ digits, (small digit) ^ 2 := by
    rw [show reduce second = ∑ digit ∈ digits, reduce ((big digit) ^ 2) by exact map_sum ..]
    exact sum_congr rfl fun digit hd => by rw [map_pow, reduce_w digit hd]
  change prime ^ 6 ∣ Nat.centralBinom prime - 2 ↔ _
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.two_le_centralBinom prime hp.pos), Nat.cast_ofNat, total,
    four.mul_right_eq_zero, cancel_prime_sq prime hp.pos]
  change reduce (first + (prime : ZMod (prime ^ 6)) ^ 2 * (first ^ 2 - second)) = 0 ↔ _
  rw [map_add, map_mul, map_sub, map_pow, map_pow, map_natCast, reduce_first, reduce_second]
  exact remove_quadratic _ _ _ hp4

lemma second_vanishes (prime : ℕ) (hp : prime.Prime) (h7 : 7 ≤ prime) :
    let weight := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 4))⁻¹
    prime ∣ (∑ digit ∈ Ico 1 (prime / 2 + 1), (weight digit) ^ 2).val := by
  let : Fact prime.Prime := ⟨hp⟩
  let : NeZero (prime ^ 4) := ⟨(pow_pos hp.pos 4).ne'⟩
  let weight := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 4))⁻¹
  let reduce := ZMod.castHom (dvd_pow_self prime (by decide : 4 ≠ 0)) (ZMod prime)
  let square := fun digit : ℕ => reduce ((weight digit) ^ 2)
  let total := ∑ digit ∈ Ico 1 (prime / 2 + 1), (weight digit) ^ 2
  have local_power (digit : ℕ) (hd : digit ∈ Ico 1 prime) : square digit = (digit : ZMod prime) ^ (prime - 5) := by
    obtain ⟨lower, upper⟩ := mem_Ico.mp hd
    have unit : IsUnit (digit : ZMod prime) :=
      (ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_of_lt_prime (by omega) upper hp).symm
    have fermat := ZMod.pow_card_sub_one_eq_one unit.ne_zero
    rw [show prime - 1 = prime - 5 + 4 by omega, pow_add] at fermat
    have inverse : reduce (weight digit) = (((digit * (prime - digit) : ℕ) : ZMod prime))⁻¹ :=
      cast_inverse _ _ (pair_unit prime 4 digit hp hd)
    change reduce ((weight digit) ^ 2) = _
    rw [map_pow, inverse, Nat.cast_mul, Nat.cast_sub upper.le, ZMod.natCast_self, zero_sub]
    apply (unit.pow 4).mul_left_inj.mp
    rw [fermat]
    field_simp [unit.ne_zero]
  have full : (∑ digit ∈ Ico 1 prime, square digit) = 0 := by
    rw [sum_congr rfl local_power]
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff ..).mpr
      (OMA.R_oeis_a246133_R1.dvd_sum_pow prime hp (prime - 5) (by omega) (by omega))
  obtain ⟨half, value⟩ := hp.odd_of_ne_two (by omega)
  have mirror := Finset.sum_Ico_reflect square 1 (m := prime / 2 + 1) (n := prime) (by omega)
  rw [show prime + 1 - (prime / 2 + 1) = prime / 2 + 1 by omega,
    show prime + 1 - 1 = prime by omega] at mirror
  have symmTerm (digit : ℕ) (hd : digit ∈ Ico 1 (prime / 2 + 1)) : square (prime - digit) = square digit := by
    have := mem_Ico.mp hd
    simp only [square, weight, show prime - (prime - digit) = digit by omega, Nat.mul_comm (prime - digit) digit]
  rw [sum_congr rfl symmTerm] at mirror
  have cut := Finset.sum_Ico_consecutive square (show 1 ≤ prime / 2 + 1 by omega) (show prime / 2 + 1 ≤ prime by omega)
  rw [← mirror, full, ← two_mul] at cut
  have two : IsUnit (2 : ZMod prime) := (ZMod.isUnit_iff_coprime 2 _).mpr (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp).symm
  have reduced : reduce total = 0 := by
    dsimp only [total]
    rw [map_sum]
    exact two.mul_right_eq_zero.mp cut
  change prime ∣ total.val
  apply (ZMod.natCast_eq_zero_iff ..).mp
  calc
    _ = reduce (total.val : ZMod (prime ^ 4)) := (map_natCast reduce _).symm
    _ = 0 := by rw [ZMod.natCast_zmod_val, reduced]

lemma scaled_representative (prime : ℕ) (positive : 0 < prime) (first second : ZMod (prime ^ 4))
    (relation : first = (prime : ZMod (prime ^ 4)) ^ 2 * second) :
    first.val = prime ^ 2 * (second.val % prime ^ 2) := by
  let : NeZero (prime ^ 4) := ⟨(pow_pos positive 4).ne'⟩
  have eqn : first = ((prime ^ 2 * second.val : ℕ) : ZMod (prime ^ 4)) := by
    rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, relation]
  have rep : ∀ natural : ℕ, (prime ^ 2 * natural) % prime ^ 4 = prime ^ 2 * (natural % prime ^ 2) := by
    intro natural
    rw [show prime ^ 4 = prime ^ 2 * prime ^ 2 by ring, Nat.mul_mod_mul_left]
  exact (congrArg ZMod.val eqn).trans ((ZMod.val_natCast ..).trans (rep _))

lemma final_digit (prime first second : ℕ) (positive : 0 < prime) (divides : prime ∣ second)
    (relation : first = prime ^ 2 * (second % prime ^ 2)) :
    first = prime ^ 3 * (second / prime % prime) := by
  obtain ⟨quotient, rfl⟩ := divides
  rw [relation, pow_two, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ positive]
  ring

lemma prime_digit_test (prime : ℕ) (hp : prime.Prime) (h7 : 7 ≤ prime) :
    let digits := Ico 1 (prime / 2 + 1)
    let weight := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 4))⁻¹
    let first := ∑ digit ∈ digits, weight digit
    let second := ∑ digit ∈ digits, (weight digit) ^ 2
    prime ^ 6 ∣ Nat.centralBinom prime - 2 ↔ first.val = prime ^ 3 * (second.val / prime % prime) := by
  intro digits weight first second
  let : NeZero (prime ^ 4) := ⟨(pow_pos hp.pos 4).ne'⟩
  have relation : prime ^ 6 ∣ Nat.centralBinom prime - 2 ↔ first = (prime : ZMod (prime ^ 4)) ^ 2 * second :=
    moments_iff prime hp (by omega)
  have divisible : prime ∣ second.val := second_vanishes prime hp h7
  have repr := scaled_representative prime hp.pos ((prime : ZMod (prime ^ 4)) ^ 2 * second) second rfl
  have digit := final_digit prime _ second.val hp.pos divisible repr
  rw [relation, ← digit]
  exact ⟨congrArg ZMod.val, fun equality => ZMod.val_injective (prime ^ 4) equality⟩

/-- Simultaneous zero: the two moments cannot both vanish to orders four and two. -/
def H1 : Prop :=
  ∀ prime : ℕ, prime.Prime → 7 ≤ prime →
    let digits := Ico 1 (prime / 2 + 1)
    let weight := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 4))⁻¹
    let first := (∑ digit ∈ digits, weight digit).val
    let second := (∑ digit ∈ digits, (weight digit) ^ 2).val
    prime ^ 2 ∣ second → first ≠ 0

/-- Nonzero cancellation: the last digit of the first moment cannot equal the nonzero second digit of the second moment. -/
def H2 : Prop :=
  ∀ prime : ℕ, prime.Prime → 7 ≤ prime →
    let digits := Ico 1 (prime / 2 + 1)
    let weight := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 4))⁻¹
    let first := (∑ digit ∈ digits, weight digit).val
    let second := (∑ digit ∈ digits, (weight digit) ^ 2).val
    prime ^ 3 ∣ first → second / prime % prime ≠ 0 → first / prime ^ 3 ≠ second / prime % prime

lemma base_nondiv (zero_case : H1) (nonzero_case : H2) (prime : ℕ) (hp : prime.Prime) (h5 : 5 ≤ prime) :
    ¬ prime ^ 6 ∣ Nat.centralBinom prime - 2 := by
  intro bad
  by_cases h7 : 7 ≤ prime
  · let digits := Ico 1 (prime / 2 + 1)
    let weight := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 4))⁻¹
    let first := ∑ digit ∈ digits, weight digit
    let second := ∑ digit ∈ digits, (weight digit) ^ 2
    have divisible : prime ∣ second.val := second_vanishes prime hp h7
    have digits_eq : first.val = prime ^ 3 * (second.val / prime % prime) := (prime_digit_test prime hp h7).mp bad
    by_cases zero : second.val / prime % prime = 0
    · have deeper : prime ^ 2 ∣ second.val := by
        obtain ⟨quotient, hq⟩ := divisible
        rw [hq, Nat.mul_div_cancel_left _ hp.pos] at zero
        simpa only [pow_two, hq] using Nat.mul_dvd_mul_left prime (Nat.dvd_of_mod_eq_zero zero)
      exact zero_case prime hp h7 deeper (by simpa only [zero, mul_zero] using digits_eq)
    · exact nonzero_case prime hp h7 ⟨_, digits_eq⟩ zero (by
        change first.val / prime ^ 3 = second.val / prime % prime
        rw [digits_eq, Nat.mul_div_cancel_left _ (pow_pos hp.pos 3)])
  · have h6 : prime ≠ 6 := fun eqn => (by decide : ¬ Nat.Prime 6) (eqn ▸ hp)
    have eqn : prime = 5 := by omega
    exact (by decide : ¬ 5 ^ 6 ∣ Nat.centralBinom 5 - 2) (eqn ▸ bad)

lemma central_power_to_prime (prime level : ℕ) (hp : prime.Prime) (h5 : 5 ≤ prime) :
    Nat.centralBinom (prime ^ (level + 1)) ≡ Nat.centralBinom prime [MOD prime ^ 6] := by
  induction level with
  | zero => simp [Nat.ModEq]
  | succ level ih =>
    have lift := jacobsthal prime (level + 1) 1 hp h5
    simp only [mul_one] at lift
    have divides : prime ^ 6 ∣ (prime ^ (level + 1 + 1)) ^ 3 := by
      rw [← pow_mul]; exact pow_dvd_pow prime (by omega)
    exact (lift.of_dvd divides).trans ih

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1.H1 := by
  intro zero_case nonzero_case prime level hp h5 h2 bad
  obtain ⟨previous, eqn⟩ : ∃ previous, level = previous + 1 := ⟨level - 1, by omega⟩
  have divides : prime ^ 6 ∣ (prime ^ level) ^ 3 := by
    rw [← pow_mul]; exact pow_dvd_pow prime (by omega)
  have congruent := (Nat.modEq_iff_dvd' (Nat.two_le_centralBinom (prime ^ level) (pow_pos hp.pos level))).mpr (divides.trans bad)
  have lift : Nat.centralBinom (prime ^ level) ≡ Nat.centralBinom prime [MOD prime ^ 6] :=
    eqn ▸ central_power_to_prime prime previous hp h5
  exact base_nondiv zero_case nonzero_case prime hp h5 ((Nat.modEq_iff_dvd' (Nat.two_le_centralBinom prime hp.pos)).mp (congruent.trans lift))

end OMA.R_oeis_a246133_R1_H1_R2
