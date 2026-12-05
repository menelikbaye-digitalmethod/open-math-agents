import OMAReductions.R_oeis_a151819_R1
import Mathlib

/-!
# Bounded witnesses for the Brocard–Ramanujan equation

For y ≥ 4, y!+1 is nonsquare if and only if some prime p > y with
p(y+1) ≤ y!+1 has a negative reflected Jacobi symbol. The complementary
factorial is (p-1-y)!, as in the sieve of Berndt and Galway (Ramanujan J. 4,
2000, 41–42). The bound follows from quadratic reciprocity and division by
a least Jacobi nonresidue. Six consecutive offsets can be excluded together
before infinitely many primes. The analogous seven negative symbols are inconsistent.
-/


namespace OMA.R_oeis_a151819_R1_H1_R1

namespace BrWilson

/-- Wilson's theorem for the factorial immediately preceding a prime. -/
theorem prime_dvd_factorial_add_one {y p : ℕ} (hp : p.Prime) (hy : y + 1 = p) :
    p ∣ y.factorial + 1 := by
  have hpred : p - 1 = y := by omega
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_add, Nat.cast_one, ← hpred, @ZMod.wilsons_lemma p ⟨hp⟩, neg_add_cancel]

/-- A square of this form has a root divisible by the prime immediately after the index. -/
theorem prime_dvd_root {y p n : ℕ} (hp : p.Prime) (hy : y + 1 = p)
    (hn : y.factorial + 1 = n ^ 2) : p ∣ n := by
  have hd := prime_dvd_factorial_add_one hp hy
  rw [hn, pow_two] at hd
  exact (hp.dvd_mul.mp hd).elim id id

theorem prime_sq_dvd_factorial_add_one {y p n : ℕ} (hp : p.Prime) (hy : y + 1 = p)
    (hn : y.factorial + 1 = n ^ 2) : p ^ 2 ∣ y.factorial + 1 := by
  obtain ⟨k, hk⟩ := prime_dvd_root hp hy hn
  refine ⟨k ^ 2, ?_⟩
  rw [hn, hk, mul_pow]

/-- At a prime successor, a square factorial offset is equivalent to a Wilson quotient
equal to that prime times a natural square. -/
theorem square_iff_wilson_quotient {y p : ℕ} (hp : p.Prime) (hy : y + 1 = p) :
    (∃ n : ℕ, y.factorial + 1 = n ^ 2) ↔
      ∃ k : ℕ, (y.factorial + 1) / p = p * k ^ 2 := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := prime_dvd_root hp hy hn
    refine ⟨k, ?_⟩
    have hfactor : y.factorial + 1 = p * (p * k ^ 2) := by
      rw [hn, hk]
      ring
    rw [hfactor, Nat.mul_div_cancel_left _ hp.pos]
  · rintro ⟨k, hk⟩
    refine ⟨p * k, ?_⟩
    calc
      y.factorial + 1 = ((y.factorial + 1) / p) * p :=
        (Nat.div_mul_cancel (prime_dvd_factorial_add_one hp hy)).symm
      _ = (p * k) ^ 2 := by rw [hk]; ring

end BrWilson

namespace BrGap

theorem cast_factorial_ne_zero {p j : ℕ} (hp : p.Prime) (hj : j < p) :
    (j.factorial : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
  exact Nat.not_le_of_lt hj

theorem factorial_reflection {p j : ℕ} (hp : p.Prime) (hj : j < p) :
    ((p - 1 - j).factorial : ZMod p) * (j.factorial : ZMod p) =
      (-1 : ZMod p) ^ (j + 1) := by
  induction j with
  | zero => simpa only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.zero_add, pow_one] using @ZMod.wilsons_lemma p ⟨hp⟩
  | succ j ih =>
    have hprev := ih (by omega)
    have hsub : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
    have hsum : (p - 1 - j) + (j + 1) = p := by omega
    have hneg : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    have hfac : ((p - 1 - j).factorial : ZMod p) =
        -((j + 1 : ℕ) : ZMod p) * ((p - 1 - (j + 1)).factorial : ZMod p) := by
      conv_lhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub, hneg]
    rw [hfac] at hprev
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc
      _ = -(-((j + 1 : ℕ) : ZMod p) * ((p - 1 - (j + 1)).factorial : ZMod p)
          * (j.factorial : ZMod p)) := by ring
      _ = _ := by rw [hprev, mul_neg_one]



theorem factorial_square_obstruction {p y j n : ℕ}
    (hp : p.Prime) (hgap : y + j + 1 = p) (h : y.factorial + 1 = n ^ 2) :
    IsSquare ((j.factorial : ZMod p) *
      ((j.factorial : ZMod p) + (-1 : ZMod p) ^ (j + 1))) := by
  have href := factorial_reflection hp (show j < p by omega)
  have hy : p - 1 - j = y := by omega
  rw [hy] at href
  have hcast := congrArg (fun m : ℕ => (m : ZMod p)) h
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hcast
  refine ⟨(n : ZMod p) * (j.factorial : ZMod p), ?_⟩
  calc
    _ = (j.factorial : ZMod p) *
        ((j.factorial : ZMod p) + (y.factorial : ZMod p) * (j.factorial : ZMod p)) := by
          rw [href]
    _ = ((y.factorial : ZMod p) + 1) * (j.factorial : ZMod p) ^ 2 := by ring
    _ = _ := by rw [hcast]; ring

theorem gap_one_or_two_mod_eight {p y j n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hgap : y + j + 1 = p)
    (hj : j = 1 ∨ j = 2) (h : y.factorial + 1 = n ^ 2) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  have hs := factorial_square_obstruction hp hgap h
  rcases hj with rfl | rfl <;>
    convert hs using 1 <;> norm_num [Nat.factorial]

theorem gap_one_or_two_impossible {p y j n : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (hgap : y + j + 1 = p) (hj : j = 1 ∨ j = 2) :
    y.factorial + 1 ≠ n ^ 2 := by
  intro h
  have h8 := gap_one_or_two_mod_eight hp (by omega) hgap hj h
  omega

end BrGap

namespace BrownRuns

open BrGap

/-- The integer whose reduction must be a square if the factorial equation has a solution. -/
private def obstruction (j : ℕ) : ℤ :=
  (j.factorial : ℤ) * ((j.factorial : ℤ) + (-1 : ℤ) ^ (j + 1))

private def squarefreePart : ℕ → ℤ
  | 1 => 2
  | 2 => 2
  | 3 => 42
  | 4 => 138
  | 5 => 30
  | 6 => 3595
  | _ => 1

private def squareFactor : ℕ → ℕ
  | 4 => 2
  | 5 => 22
  | 6 => 12
  | _ => 1

private theorem obstruction_factorization {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ 6) :
    obstruction j = squarefreePart j * (squareFactor j : ℤ) ^ 2 := by
  interval_cases j <;> decide

/-- The least common multiple of the periods 4 * |squarefreePart j| for j = 1, ..., 6. -/
private def modulus : ℕ := 13891080

private theorem period_dvd_modulus {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ 6) :
    4 * (squarefreePart j).natAbs ∣ modulus := by
  interval_cases j <;> decide

private theorem jacobi_at_reference {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ 6) :
    jacobiSym (squarefreePart j) 293 = -1 := by
  interval_cases j <;> norm_num [squarefreePart]

theorem jacobi_on_progression {p j : ℕ} (hp : p.Prime) (hmod : p ≡ 293 [MOD modulus])
    (h₁ : 1 ≤ j) (h₂ : j ≤ 6) : jacobiSym (obstruction j) p = -1 := by
  have hp293 : 293 ≤ p := calc
    293 = 293 % modulus := by decide
    _ = p % modulus := hmod.symm
    _ ≤ p := Nat.mod_le _ _
  have hprem := hp.eq_two_or_odd.resolve_left (by omega : p ≠ 2)
  have hodd : Odd p := ⟨p / 2, by omega⟩
  have hq : Odd (293 : ℕ) := ⟨146, by decide⟩
  have hrem := hmod.of_dvd (period_dvd_modulus h₁ h₂)
  have hbound : 0 < squareFactor j ∧ squareFactor j ≤ 22 := by
    interval_cases j <;> decide
  have hcop : (squareFactor j).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd hbound.1 hd
      omega)).symm
  have hcopInt : (squareFactor j : ℤ).gcd (p : ℤ) = 1 := by
    exact hcop
  rw [obstruction_factorization h₁ h₂, jacobiSym.mul_left, jacobiSym.sq_one' hcopInt, mul_one]
  calc
    _ = jacobiSym (squarefreePart j) (p % (4 * (squarefreePart j).natAbs)) :=
      jacobiSym.mod_right _ hodd
    _ = jacobiSym (squarefreePart j) (293 % (4 * (squarefreePart j).natAbs)) :=
      congrArg (jacobiSym (squarefreePart j)) hrem
    _ = jacobiSym (squarefreePart j) 293 := (jacobiSym.mod_right _ hq).symm
    _ = -1 := jacobi_at_reference h₁ h₂

theorem no_solution_on_progression {p y n : ℕ}
    (hp : p.Prime) (hp7 : 7 < p) (hmod : p ≡ 293 [MOD modulus])
    (hy₁ : p - 7 ≤ y) (hy₂ : y ≤ p - 2) :
    y.factorial + 1 ≠ n ^ 2 := by
  intro h
  let j := p - 1 - y
  have hgap : y + j + 1 = p := by dsimp [j]; omega
  have h₁ : 1 ≤ j := by dsimp [j]; omega
  have h₂ : j ≤ 6 := by dsimp [j]; omega
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (jacobi_on_progression hp hmod h₁ h₂)
  simpa [obstruction] using factorial_square_obstruction hp hgap h

theorem exists_arbitrarily_large_six_term_runs (N : ℕ) :
    ∃ p > max N 7, p.Prime ∧ p ≡ 293 [MOD modulus] ∧
      ∀ y, p - 7 ≤ y → y ≤ p - 2 → ∀ n : ℕ, y.factorial + 1 ≠ n ^ 2 := by
  obtain ⟨p, hpN, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N 7)
      (show modulus ≠ 0 by decide) (show (293 : ℕ).Coprime modulus by decide)
  exact ⟨p, hpN, hp, hmod,
    fun _ hy₁ hy₂ _ => no_solution_on_progression hp (lt_of_le_of_lt (le_max_right ..) hpN)
      hmod hy₁ hy₂⟩

theorem obstruction_three_five_seven :
    obstruction 3 * obstruction 5 * obstruction 7 = (3936240 : ℤ) ^ 2 := by
  norm_num [obstruction, Nat.factorial]

theorem not_all_three_five_seven_eq_neg_one (p : ℕ) :
    ¬ (jacobiSym (obstruction 3) p = -1 ∧ jacobiSym (obstruction 5) p = -1 ∧
      jacobiSym (obstruction 7) p = -1) := by
  rintro ⟨h₃, h₅, h₇⟩
  have h := congrArg (fun a : ℤ => jacobiSym a p) obstruction_three_five_seven
  simp only [jacobiSym.mul_left, jacobiSym.pow_left, h₃, h₅, h₇] at h
  nlinarith [sq_nonneg (jacobiSym 3936240 p)]

end BrownRuns

namespace Brown

private theorem jacobi_congr_nat {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym (a : ℤ) n = jacobiSym (b : ℤ) n :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

theorem odd_character_witness {m : ℕ} (hm : Odd m) (hs : ¬ IsSquare m) :
    ∃ q : ℕ, Odd q ∧ q < 2*m ∧ jacobiSym (q:ℤ) m = -1 := by
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  have hex : ∃ p ∈ m.primeFactors, Odd (m.factorization p) := by
    by_contra! hf
    apply hs
    have hh := Nat.prod_factorization_pow_eq_self hm0
    rw [← hh]
    apply Finset.isSquare_prod
    intro p hp
    have he : Even (m.factorization p) := by
      exact Nat.not_odd_iff_even.mp (hf p hp)
    obtain ⟨k, hk⟩ := he
    exact ⟨p ^ k, by simp only [hk, pow_add]⟩
  obtain ⟨p, hpf, he⟩ := hex
  have hp := Nat.prime_of_mem_primeFactors hpf
  have hp2 : p ≠ 2 := by
    intro h
    have hd := Nat.dvd_of_mem_primeFactors hpf
    rw [h] at hd
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  let u := m / p ^ m.factorization p
  have hu : u ≠ 0 := (Nat.ordCompl_pos p hm0).ne'
  have hcop : p.Coprime u := Nat.coprime_ordCompl hp hm0
  obtain ⟨z, hz, hz1⟩ := Nat.chineseRemainder hcop a.val 1
  have hza : jacobiSym (z : ℤ) p = -1 := by
    rw [jacobi_congr_nat hz]
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa using ha
  have hzu : jacobiSym (z : ℤ) u = 1 := by
    rw [jacobi_congr_nat hz1]
    simp [jacobiSym.one_left]
  have hzm : jacobiSym (z : ℤ) m = -1 := by
    have heq : p ^ m.factorization p * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
    conv_lhs => arg 2; rw [← heq]
    rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) hu,
      jacobiSym.pow_right, hza, hzu, he.neg_one_pow, mul_one]
  let r := z % m
  have hr : r < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  have hzr : jacobiSym (r : ℤ) m = -1 := (jacobi_congr_nat (Nat.mod_modEq z m)).trans hzm
  by_cases ho : Odd r
  · exact ⟨r, ho, by omega, hzr⟩
  · exact ⟨r + m, (Nat.not_odd_iff_even.mp ho).add_odd hm, by omega,
      (jacobi_congr_nat Nat.add_modEq_right).trans hzr⟩

end Brown

namespace Brown

/-- The least positive Jacobi nonresidue has an odd representative when m is 1 mod 8. -/
theorem least_character_witness {m : ℕ} (hm : m % 8 = 1) (hm1 : 1 < m)
    (hw : ∃ t : ℕ, jacobiSym (t:ℤ) m = -1) :
    ∃ x : ℕ, x < m ∧ Odd x ∧ jacobiSym (x:ℤ) m = -1 ∧
      ∀ a : ℕ, a < x → jacobiSym (a:ℤ) m ≠ -1 := by
  classical
  let x := Nat.find hw
  have hx : jacobiSym (x:ℤ) m = -1 := Nat.find_spec hw
  have hmin (a : ℕ) (ha : a < x) : jacobiSym (a:ℤ) m ≠ -1 := Nat.find_min hw ha
  have hxpos : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega, Nat.cast_zero, jacobiSym.zero_left hm1] at hx
    norm_num at hx
  have hsmall : x < m := by
    by_contra! h
    apply hmin (x%m) ((Nat.mod_lt _ (show 0 < m by omega)).trans_le h)
    rw [Int.natCast_mod, ← jacobiSym.mod_left, hx]
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have htwo : jacobiSym 2 m = 1 := by
    rw [jacobiSym.at_two hmodd, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hm, show m % 2 = 1 by omega]
  have hxodd : Odd x := by
    rw [Nat.odd_iff]
    by_contra! h
    have hx2 : x=2*(x/2) := by omega
    have he : jacobiSym ((x/2:ℕ):ℤ) m = -1 := by
      conv at hx => lhs; rw [hx2, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, htwo, one_mul]
      exact hx
    exact hmin _ (by omega : x/2<x) he
  exact ⟨x,hsmall,hxodd,hx,hmin⟩

end Brown

namespace Brown

/-- A least negative Jacobi symbol has either a small index or a small index
relative to the least prime factor of the modulus. -/
theorem least_jacobi_neg_one_bound {m x : ℕ} (hm : 1 < m) (hm8 : m % 8 = 1)
    (hx : jacobiSym (x : ℤ) m = -1)
    (hmin : ∀ a : ℕ, a < x → jacobiSym (a : ℤ) m ≠ -1) :
    x * x ≤ m ∨ x * m.minFac ≤ m := by
  have hxpos : 0 < x := by
    by_contra! h
    have hxzero : x = 0 := by omega
    simp [hxzero, jacobiSym.zero_left hm] at hx
  have hxlt : x < m := by
    by_contra! h
    have hrem_lt : x % m < x := lt_of_lt_of_le (Nat.mod_lt x (by omega)) h
    apply hmin (x % m) hrem_lt
    rw [Int.natCast_mod, ← jacobiSym.mod_left]
    exact hx
  by_contra! h
  let q := m / x
  let r := m % x
  have hqx : q < x := (Nat.div_lt_iff_lt_mul hxpos).2 h.1
  have hqmin : q < m.minFac :=
    (Nat.div_lt_iff_lt_mul hxpos).2 (by simpa [Nat.mul_comm] using h.2)
  have hqpos : 0 < q := Nat.div_pos hxlt.le hxpos
  have hrx : r < x := Nat.mod_lt m hxpos
  have hgcd : (q : ℤ).gcd (m : ℤ) = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_comm]
    exact Nat.gcd_eq_one_of_lt_minFac hqpos.ne' hqmin
  have hq : jacobiSym (q : ℤ) m = 1 :=
    (jacobiSym.eq_one_or_neg_one hgcd).resolve_right (hmin q hqx)
  have hprod : jacobiSym ((q : ℤ) * (x : ℤ)) m = -1 := by
    rw [jacobiSym.mul_left, hq, hx, one_mul]
  have hdecomp : (r : ℤ) + (x : ℤ) * (q : ℤ) = (m : ℤ) := by
    exact_mod_cast Nat.mod_add_div m x
  have hrem : jacobiSym (-(r : ℤ)) m = -1 := by
    rw [← hprod]
    apply jacobiSym.mod_left'
    have hsub : -(r : ℤ) + (m : ℤ) = (q : ℤ) * (x : ℤ) := by
      rw [mul_comm (q : ℤ)]
      linarith
    rw [← hsub, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
  have hodd : Odd m := ⟨m / 2, by omega⟩
  rw [jacobiSym.neg _ hodd, ZMod.χ₄_nat_one_mod_four (by omega), one_mul] at hrem
  exact hmin r hrx hrem

end Brown

namespace Brown

/-- Auxiliary primes up to the factorial index give the residue one. -/
theorem index_lt_of_nonresidue {y p : ℕ} (hp : p.Prime)
    (hn : ¬ IsSquare ((y.factorial+1:ℕ) : ZMod p)) : y < p := by
  by_contra! h
  have hd := Nat.dvd_factorial hp.pos h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply hn
  simp [hz]

end Brown

namespace Brown

/-- Reflection turns a potentially huge factorial into one at the complementary prime gap. -/
theorem square_iff_reflected {p y j : ℕ} (hp : p.Prime) (hidx : y+j+1=p)
    (href : (y.factorial : ZMod p) * (j.factorial : ZMod p) = (-1 : ZMod p)^(j+1)) :
    IsSquare ((y.factorial+1:ℕ) : ZMod p) ↔
      IsSquare ((j.factorial : ZMod p) * ((j.factorial : ZMod p) + (-1 : ZMod p)^(j+1))) := by
  let : Fact p.Prime := ⟨hp⟩
  let s : ZMod p := j.factorial
  have hs : s ≠ 0 := by
    change (j.factorial : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  have he : s * (s + (-1 : ZMod p) ^ (j+1)) = (((y.factorial+1:ℕ) : ZMod p)) * (s*s) := by
    rw [← href, Nat.cast_add, Nat.cast_one]
    dsimp [s]
    ring
  change _ ↔ IsSquare (s * (s + _))
  rw [he]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n*s, by rw [hn]; ring⟩
  · rintro ⟨n, hn⟩
    refine ⟨n/s, ?_⟩
    field_simp
    linear_combination hn

end Brown

namespace Brown

/-- Use shifts of descending sizes to estimate the bit length in a bounded computation. -/
private def rootSeed (n : ℕ) : ℕ :=
  let (_, bits) := [8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldl
    (fun (m, k) b =>
      let q := m >>> b
      if q == 0 then (m, k) else (q, k + b))
    (n, 0)
  1 <<< (bits / 2 + 1)

/-- The verifier uses this guess only to test consecutive squares. -/
private def rootGuess (n : ℕ) : ℕ :=
  Nat.rec (rootSeed n) (fun _ g => min g ((g + n / g) / 2)) 16

private def checkedCase (y : ℕ) : Bool :=
  let m := y.factorial + 1
  let g := rootGuess m
  (y == 4 || y == 5 || y == 7) || decide (g ^ 2 < m ∧ m < (g + 1) ^ 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem checked_below : ((List.range 1024).all checkedCase) = true := by
  decide +kernel

theorem finite_cases (y n : ℕ) (hy : y < 1024) (h : y.factorial + 1 = n ^ 2) :
    y = 4 ∨ y = 5 ∨ y = 7 := by
  have hp := List.all_eq_true.mp checked_below y (List.mem_range.mpr hy)
  have hs : ∀ g : ℕ, ¬ (g ^ 2 < n ^ 2 ∧ n ^ 2 < (g + 1) ^ 2) := by
    intro g ⟨lo, hi⟩
    have hg := Nat.sqrt_lt'.mpr lo
    have hn := Nat.sqrt_lt'.mpr hi
    simp at hg hn
    omega
  simpa [checkedCase, h, hs, or_assoc] using hp

end Brown

namespace Brown

/-- A nonsquare factorial offset has a prime witness above the index, with a size bound. -/
theorem bounded_factorial_prime (y : ℕ) (hy : 4 ≤ y) (hn : ¬ IsSquare (y.factorial+1)) :
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p*(y+1) ≤ y.factorial+1 ∧
      ¬ IsSquare ((y.factorial+1:ℕ) : ZMod p) := by
  let m := y.factorial+1
  have h8 : m%8=1 := by
    have hd : 8 ∣ (4:ℕ).factorial := by decide
    obtain ⟨a,ha⟩ := hd.trans (Nat.factorial_dvd_factorial hy)
    dsimp [m]
    omega
  have h1 : 1 < m := by dsimp [m]; have := y.factorial_pos; omega
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨a, _, _, ha⟩ := odd_character_witness hodd hn
  obtain ⟨x, _, hxodd, hx, hmin⟩ := least_character_witness h8 h1 ⟨a,ha⟩
  have hJ : jacobiSym (m:ℤ) x = -1 :=
    (jacobiSym.quadratic_reciprocity_one_mod_four (show m%4=1 by omega) hxodd).trans hx
  obtain ⟨p,hp,hd,hneg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  let : Fact p.Prime := ⟨hp⟩
  have hns : ¬ IsSquare (m : ZMod p) := by simpa using ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hneg
  have hj := index_lt_of_nonresidue hp hns
  have hpx := Nat.le_of_dvd (show 0<x by obtain ⟨k,hk⟩ := hxodd; omega) hd
  refine ⟨p,hp,hj,?_,hns⟩
  rcases least_jacobi_neg_one_bound h1 h8 hx hmin with hb | hb
  · exact (Nat.mul_le_mul hpx (by omega : y+1≤x)).trans hb
  · have hf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hfy : y < m.minFac := by
      by_contra! hle
      have hd1 := Nat.dvd_factorial hf.pos hle
      have hd2 := Nat.minFac_dvd m
      change m.minFac ∣ y.factorial+1 at hd2
      have hbad : m.minFac ∣ 1 := (Nat.dvd_add_iff_right hd1).mpr hd2
      exact hf.not_dvd_one hbad
    exact (Nat.mul_le_mul hpx hfy).trans hb

/-- The reflected Jacobi test is complete over the displayed finite prime range. -/
theorem bounded_gap_iff (y : ℕ) (hy : 4 ≤ y) :
    ¬ IsSquare (y.factorial+1) ↔ ∃ j : ℕ, (y+j+1).Prime ∧
      (y+j+1)*(y+1) ≤ y.factorial+1 ∧ jacobiSym (BrownRuns.obstruction j) (y+j+1) = -1 := by
  constructor
  · intro h
    obtain ⟨p,hp,hyp,hb,hns⟩ := bounded_factorial_prime y hy h
    let j := p-1-y
    have hj : y+j+1=p := by dsimp [j]; omega
    refine ⟨j,by simpa only [hj] using hp,?_,?_⟩
    · simpa [hj] using hb
    rw [hj]
    let : Fact p.Prime := ⟨hp⟩
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [show (BrownRuns.obstruction j : ZMod p) =
      (j.factorial : ZMod p)*((j.factorial : ZMod p)+(-1:ZMod p)^(j+1)) by simp [BrownRuns.obstruction]]
    have href := BrGap.factorial_reflection hp (show j<p by omega)
    rw [show p-1-j=y by omega] at href
    exact fun hs => hns ((square_iff_reflected hp hj href).mpr hs)
  · rintro ⟨j,hp,_,hn⟩ ⟨n,he⟩
    have hs := BrGap.factorial_square_obstruction hp (show y+j+1=y+j+1 by rfl)
      (n:=n) (by simpa [pow_two] using he)
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hn
    simpa [BrownRuns.obstruction] using hs

end Brown

open Brown

/-- At prime successors only Wilson primes survive, and the Wilson quotient would have to
equal the prime times a square. -/
def H1 : Prop := ∀ p : ℕ, 1024 < p → p.Prime → p^2 ∣ (p-1).factorial+1 →
    ∀ k : ℕ, ((p-1).factorial+1)/p ≠ p*k^2

/-- After the six near-prime offsets have been tested, find a bounded nonresidue witness
for each remaining composite successor. -/
def H2 : Prop := ∀ y : ℕ, 1024 ≤ y → ¬ (y+1).Prime →
    (∀ j : ℕ, j ≤ 6 → (y+j+1).Prime →
      jacobiSym ((j.factorial:ℤ)*((j.factorial:ℤ)+(-1:ℤ)^(j+1))) (y+j+1) ≠ -1) →
    ∃ j : ℕ, 6 < j ∧ (y+j+1).Prime ∧ (y+j+1)*(y+1) ≤ y.factorial+1 ∧
      jacobiSym ((j.factorial:ℤ)*((j.factorial:ℤ)+(-1:ℤ)^(j+1))) (y+j+1) = -1

theorem main : H1 → H2 → OMA.R_oeis_a151819_R1.H1 := by
  intro hw hs y n hn
  by_cases hsmall : y<1024
  · exact finite_cases y n hsmall hn
  exfalso
  by_cases hp : (y+1).Prime
  · obtain ⟨k,hk⟩ := (BrWilson.square_iff_wilson_quotient hp rfl).mp ⟨n,hn⟩
    have hd := BrWilson.prime_sq_dvd_factorial_add_one hp rfl hn
    exact hw (y+1) (by omega) hp (by simpa using hd) k (by simpa using hk)
  have hpass (j : ℕ) (hprime : (y+j+1).Prime) :
      jacobiSym (BrownRuns.obstruction j) (y+j+1) ≠ -1 := by
    intro hneg
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg
    simpa [BrownRuns.obstruction] using BrGap.factorial_square_obstruction hprime rfl hn
  obtain ⟨j,_,hj,_,hbad⟩ := hs y (by omega) hp (fun j _ => hpass j)
  exact hpass j hj hbad

/-- The two remaining tasks are necessary as well as sufficient. -/
theorem residuals_of_parent (h : OMA.R_oeis_a151819_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro p hlarge hp _ k hk
    obtain ⟨n,hn⟩ := (BrWilson.square_iff_wilson_quotient hp
      (show (p-1)+1=p by omega)).mpr ⟨k,hk⟩
    rcases h (p-1) n hn with he | he | he <;> omega
  · intro y hy _ hshort
    have hns : ¬ IsSquare (y.factorial+1) := by
      rintro ⟨n,hn⟩
      rcases h y n (by simpa [pow_two] using hn) with he | he | he <;> omega
    obtain ⟨j,hp,hb,hdr⟩ := (bounded_gap_iff y (by omega)).mp hns
    exact ⟨j, by by_contra! hj; exact hshort j hj hp hdr, hp,hb,hdr⟩

end OMA.R_oeis_a151819_R1_H1_R1
