import OMAReductions.R_oeis_a092878_R1
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @thesky1231
/-!
A uniform construction for the first sixteen million positive totient classes.
Write n = 1711c + 16b + r with r < 16 and b <= 106. The witness is
P^c * 65537^b * seed(r), where P = 65537 * 2^1695 + 1. Lucas's criterion
with base 3 certifies P. The completely additive weight below records
the class of each odd witness. The rational estimate at the end bounds
the product independently of the index.

The 65537 power construction and Shapiro's additive-height observation are
discussed in the problem's notes by @nijv and @perturbedmuffin.
-/

namespace TotientHeight


def primeCost (p : ℕ) : ℕ :=
  if p ≤ 2 then 1
  else ((p - 1).primeFactorsList.attach.map (fun q => primeCost q.val)).sum
termination_by p
decreasing_by
  have hdiv := Nat.dvd_of_mem_primeFactorsList q.property
  have hpos : 0 < p - 1 := by omega
  have hle := Nat.le_of_dvd hpos hdiv
  omega

def weight (n : ℕ) : ℕ := (n.primeFactorsList.map primeCost).sum

theorem weight_one : weight 1 = 0 := by simp [weight]

theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = primeCost p := by
  simp [weight, Nat.primeFactorsList_prime hp]

theorem weight_two : weight 2 = 1 := by
  rw [weight_prime Nat.prime_two, primeCost]
  decide

theorem weight_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    weight (a * b) = weight a + weight b := by
  have h := ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map primeCost).sum_eq
  simpa [weight] using h

theorem weight_pow {a : ℕ} (ha : 0 < a) (e : ℕ) : weight (a ^ e) = e * weight a := by
  induction e with
  | zero => simp [weight_one]
  | succ e ih => rw [pow_succ, weight_mul (pow_pos ha _) ha, ih, Nat.succ_mul]

theorem weight_prime_prev {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    weight (p - 1) = weight p := by
  rw [weight_prime hp, primeCost]
  have h := hp.two_le
  simp [show ¬ p ≤ 2 by omega, weight]

/-- Taking a totient removes one unit of weight exactly for even inputs. -/
theorem weight_totient (n : ℕ) (hn : 0 < n) :
    weight n.totient + (if 2 ∣ n then 1 else 0) = weight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · subst n; simp
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd one
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have smaller : m < p * m := by nlinarith [hp.two_le]
    have old := ih m smaller hm
    have phipos := Nat.totient_pos.mpr hm
    rw [weight_mul hp.pos hm]
    by_cases two : p = 2
    · subst p
      by_cases dm : 2 ∣ m
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two dm, weight_mul (by decide) phipos]
        simp [dm, weight_two] at old ⊢
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two dm]
        simp [dm, weight_two] at old ⊢
        omega
    · have nd : ¬ 2 ∣ p := by
        intro d
        exact two ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
      have dm : (2 ∣ p * m) ↔ 2 ∣ m := by simp [Nat.Prime.dvd_mul Nat.prime_two, nd]
      rw [if_congr dm rfl rfl]
      by_cases div : p ∣ m
      · rw [Nat.totient_mul_of_prime_of_dvd hp div, weight_mul hp.pos phipos]
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp div,
          weight_mul (by have := hp.two_le; omega) phipos, weight_prime_prev hp two]
        omega

theorem even_class (n : ℕ) (hn : 0 < n) (he : Even n) :
    0 < weight n ∧ Nat.totient^[weight n - 1] n = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases two : n = 2
    · subst n; simp [weight_two]
    have above : 2 < n := by obtain ⟨r, hr⟩ := he; omega
    obtain ⟨pos, orbit⟩ := ih n.totient (Nat.totient_lt n (by omega))
      (Nat.totient_pos.mpr hn) (Nat.totient_even above)
    have step := weight_totient n hn
    rw [if_pos he.two_dvd] at step
    refine ⟨by omega, ?_⟩
    rw [show weight n - 1 = (weight n.totient - 1) + 1 by omega,
      Function.iterate_succ_apply]
    exact orbit

theorem odd_class (n : ℕ) (hn : 1 < n) (ho : Odd n) :
    Nat.totient^[weight n] n = 2 := by
  have large : 2 < n := by obtain ⟨k, hk⟩ := ho; omega
  obtain ⟨pos, orbit⟩ := even_class n.totient (Nat.totient_pos.mpr (by omega))
    (Nat.totient_even large)
  have step := weight_totient n (by omega)
  rw [if_neg ho.not_two_dvd_nat] at step
  rw [show weight n = (weight n.totient - 1) + 1 by omega, Function.iterate_succ_apply]
  exact orbit


/-- A prime for which the totient has completely known factors. -/
def blockPrime : ℕ := 65537 * 2 ^ 1695 + 1

private def repeatedSquare (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a % m
  | k + 1, a => repeatedSquare m k ((a * a) % m)

private theorem repeatedSquare_cast (m a k : ℕ) :
    (repeatedSquare m k a : ZMod m) = (a : ZMod m) ^ (2 ^ k) := by
  induction k generalizing a with
  | zero => simp [repeatedSquare, ZMod.natCast_mod]
  | succ k ih =>
    rw [repeatedSquare, ih, ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul, pow_succ']

set_option maxRecDepth 5000 in
private theorem half_check :
    repeatedSquare blockPrime 1694 ((3 ^ 65537) % blockPrime) = blockPrime - 1 := by
  decide +kernel

set_option maxRecDepth 5000 in
private theorem other_check : repeatedSquare blockPrime 1695 3 % blockPrime ≠ 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem block_prime : blockPrime.Prime := by
  have fac : blockPrime - 1 = 65537 * 2 ^ 1695 := Nat.add_sub_cancel _ _
  have half := congrArg (fun v : ℕ => (v : ZMod blockPrime)) half_check
  change (repeatedSquare _ _ _ : ZMod blockPrime) = _ at half
  rw [repeatedSquare_cast, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul] at half
  have pos : 1 ≤ blockPrime := by simp [blockPrime]
  rw [Nat.cast_sub pos, ZMod.natCast_self, Nat.cast_one, zero_sub] at half
  have half' : (3 : ZMod blockPrime) ^ (65537 * 2 ^ 1694) = -1 := half
  have ha : (3 : ZMod blockPrime) ^ (blockPrime - 1) = 1 := by
    rw [fac, show 65537 * 2 ^ 1695 = (65537 * 2 ^ 1694) * 2 by rw [pow_succ, Nat.mul_assoc],
      pow_mul]
    rw [half']
    ring
  apply lucas_primality blockPrime 3 ha
  intro q hq hdiv
  rw [fac] at hdiv ⊢
  have qf : q = 65537 ∨ q = 2 := by
    rcases hq.dvd_mul.mp hdiv with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 65537)).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  rcases qf with rfl | rfl
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 65537)]
    intro bad
    have casted : (repeatedSquare blockPrime 1695 3 : ZMod blockPrime) = (1 : ℕ) :=
      (repeatedSquare_cast blockPrime 3 1695).trans bad
    have residues := (ZMod.natCast_eq_natCast_iff' _ _ _).mp casted
    exact other_check (residues.trans (Nat.mod_eq_of_lt (by decide : 1 < blockPrime)))
  · rw [show 65537 * 2 ^ 1695 / 2 = 65537 * 2 ^ 1694 by
          rw [show 2 ^ 1695 = 2 ^ 1694 * 2 by rw [pow_succ], ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (by decide)], half']
    intro bad
    have twoZero : (2 : ZMod blockPrime) = 0 := by linear_combination -bad
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp twoZero
    have big : 2 < blockPrime := by decide
    have h : blockPrime ∣ 2 := ⟨c, hc⟩
    exact (not_le.mpr big) (Nat.le_of_dvd (by decide) h)


private def seed (r : Fin 16) : ℕ :=
  ![1, 3, 5, 11, 17, 51, 85, 187, 257, 771, 1285, 2827, 4369, 13107, 21845, 48059] r

private theorem seed_facts (r : Fin 16) : Odd (seed r) ∧ weight (seed r) = r.val ∧
    3 * seed r < 5 * 2 ^ r.val := by
  fin_cases r <;> decide +kernel

private theorem weight_fermat : weight 65537 = 16 := by
  rw [← weight_prime_prev (by norm_num : Nat.Prime 65537) (by decide),
    show 65537 - 1 = 2 ^ 16 by decide, weight_pow (by decide), weight_two]

set_option maxRecDepth 10000 in
private theorem weight_block : weight blockPrime = 1711 := by
  rw [← weight_prime_prev block_prime (by decide), show blockPrime - 1 = 65537 * 2 ^ 1695
    from Nat.add_sub_cancel _ _, weight_mul (by decide) (by positivity),
    weight_fermat, weight_pow (by decide), weight_two]

private theorem growth (t : ℕ) (ht : t < 10000) : ((60001 / 60000 : ℚ) ^ t) * (5 / 3) < 2 := by
  let A : ℚ := 60001 / 60000
  have reserve (k : ℕ) : k ≤ 10000 → A ^ k * (60001 - (k : ℚ)) ≤ 60001 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      have hk0 : (0 : ℚ) ≤ k := by positivity
      have step : A * (60000 - (k : ℚ)) ≤ 60001 - k := by
        dsimp [A]
        linarith
      calc A ^ (k + 1) * (60001 - ((k + 1 : ℕ) : ℚ)) =
          A ^ k * (A * (60000 - k)) := by push_cast; ring
        _ ≤ A ^ k * (60001 - k) := mul_le_mul_of_nonneg_left step (by dsimp [A]; positivity)
        _ ≤ 60001 := h
  have h := reserve t ht.le
  change A ^ t * (5 / 3) < 2
  have small : (t : ℚ) ≤ 9999 := by exact_mod_cast (show t ≤ 9999 by omega)
  have positive : 0 ≤ A ^ t := by dsimp [A]; positivity
  nlinarith [mul_nonneg positive (sub_nonneg.mpr small)]

set_option maxRecDepth 10000 in
/-- A certificate for every height in the stated interval. The two block
sizes are 1711 and 16; the last factor supplies the residue modulo sixteen. -/
theorem covered (n : ℕ) (hn : 1 ≤ n) (limit : n ≤ 16000000) :
    ∃ m : ℕ, Odd m ∧ Nat.totient^[n] m = 2 ∧ m < 2 ^ (n + 1) := by
  let c := n / 1711
  let b := n % 1711 / 16
  let r : Fin 16 := ⟨n % 1711 % 16, by omega⟩
  have decomp : 1711 * c + 16 * b + r.val = n := by dsimp [c, b, r]; omega
  have count : c + b < 10000 := by dsimp [c, b]; omega
  obtain ⟨oddSeed, seedWeight, smallSeed⟩ := seed_facts r
  have seedPos : 0 < seed r := by obtain ⟨u, hu⟩ := oddSeed; omega
  have blockPos : 0 < blockPrime := block_prime.pos
  let m := blockPrime ^ c * 65537 ^ b * seed r
  have oddBlock : Odd blockPrime := ⟨65537 * 2 ^ 1694, by
    unfold blockPrime
    rw [show 2 ^ 1695 = 2 ^ 1694 * 2 by rw [pow_succ]]
    ring⟩
  have oddM : Odd m := (oddBlock.pow.mul (show Odd (65537 : ℕ) by decide).pow).mul oddSeed
  have weightM : weight m = n := by
    dsimp [m]
    rw [weight_mul (by positivity) seedPos, weight_mul (pow_pos blockPos _) (by positivity),
      weight_pow blockPos, weight_pow (by decide), weight_block, weight_fermat, seedWeight]
    omega
  have large : 1 < m := by
    by_contra! low
    have notZero : m ≠ 0 := by obtain ⟨v, hv⟩ := oddM; omega
    have eq : m = 1 := by omega
    rw [eq, weight_one] at weightM
    omega
  refine ⟨m, oddM, weightM ▸ odd_class m large oddM, ?_⟩
  let A : ℚ := 60001 / 60000
  have ratioP : (blockPrime : ℚ) ≤ 2 ^ (1711 : ℕ) * A := by
    have exactBound : 60000 * blockPrime ≤ 60001 * 2 ^ 1711 := by decide +kernel
    have bound : 60000 * (blockPrime : ℚ) ≤ 60001 * (2 : ℚ) ^ 1711 := by exact_mod_cast exactBound
    dsimp [A]
    linarith only [bound]
  have ratioF : (65537 : ℚ) ≤ 2 ^ (16 : ℕ) * A := by norm_num [A]
  have ratioS : (seed r : ℚ) < (5 / 3 : ℚ) * 2 ^ r.val := by
    have bound : 3 * (seed r : ℚ) < 5 * (2 : ℚ) ^ r.val := by exact_mod_cast smallSeed
    linarith only [bound]
  have twoBlocks : (blockPrime : ℚ) ^ c * 65537 ^ b ≤ 2 ^ (1711 * c + 16 * b) * A ^ (c + b) := by
    calc (blockPrime : ℚ) ^ c * 65537 ^ b ≤ (2 ^ (1711 : ℕ) * A) ^ c * (2 ^ (16 : ℕ) * A) ^ b :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) ratioP _)
              (pow_le_pow_left₀ (by norm_num) ratioF _) (by positivity) (by dsimp [A]; positivity)
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]; ring
  have finalBound : (blockPrime : ℚ) ^ c * 65537 ^ b * (seed r : ℚ) < 2 ^ (n + 1) := by
    calc (blockPrime : ℚ) ^ c * 65537 ^ b * (seed r : ℚ)
        ≤ (2 ^ (1711 * c + 16 * b) * A ^ (c + b)) * seed r :=
          mul_le_mul_of_nonneg_right twoBlocks (by positivity)
      _ < (2 ^ (1711 * c + 16 * b) * A ^ (c + b)) * ((5 / 3 : ℚ) * 2 ^ r.val) :=
          mul_lt_mul_of_pos_left ratioS (by dsimp [A]; positivity)
      _ = 2 ^ n * (A ^ (c + b) * (5 / 3)) := by rw [← decomp, pow_add]; ring
      _ < 2 ^ (n + 1) := by
          rw [pow_succ]
          exact mul_lt_mul_of_pos_left (growth _ count) (by positivity)
  exact_mod_cast finalBound

end TotientHeight

theorem OMA.solution : OMA.R_oeis_a092878_R1.H1 := TotientHeight.covered
