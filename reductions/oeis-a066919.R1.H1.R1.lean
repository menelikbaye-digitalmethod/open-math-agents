import OMAReductions.R_oeis_a066919_R1

/-!
The odd divisor-sum orbit reduces to a classical prime-power exception and an
orbit condition on squares with nonsquarefree roots and mixed prime support.
The finite window lemma rules out six consecutive squarefree roots.
-/

namespace OMA.SigmaSquareExitCases

open OMA.S_oeis_a066919 (sigma)
open scoped BigOperators

private lemma sigma_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    sigma (p ^ i) = ∑ j ∈ Finset.range (i + 1), p ^ j := by
  change (∑ d ∈ (p ^ i).divisors, d) = _
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]

private lemma odd_residue_eight {a : ℕ} (ha : Odd a) :
    a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
  have hm : (a % 8) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    exact Nat.odd_iff.mp ha
  omega

private lemma odd_sq_mod_eight {a : ℕ} (ha : Odd a) : a ^ 2 ≡ 1 [MOD 8] := by
  have hm := (Nat.mod_modEq a 8).symm.pow 2
  rcases odd_residue_eight ha with h | h | h | h <;>
    rw [h] at hm <;> exact hm.trans (by decide)

/-- Pair the terms of positive exponents in the divisor sum modulo eight. -/
lemma sigma_prime_even_pow_mod_eight {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    sigma (p ^ (2 * e)) ≡ 1 + e * (p + 1) [MOD 8] := by
  rw [sigma_prime_pow hp]
  have hEven (i : ℕ) : p ^ (2 * i) ≡ 1 [MOD 8] := by
    simpa only [pow_mul, one_pow] using (odd_sq_mod_eight ho).pow i
  induction e with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hOdd : p ^ (2 * e + 1) ≡ p [MOD 8] := by
      simpa only [pow_succ, one_mul] using (hEven e).mul_right p
    have hNext : p ^ ((2 * e + 1) + 1) ≡ 1 [MOD 8] := by
      rw [show (2 * e + 1) + 1 = 2 * (e + 1) by omega]
      exact hEven (e + 1)
    calc
      _ ≡ (1 + e * (p + 1)) + p + 1 [MOD 8] := (ih.add hOdd).add hNext
      _ = 1 + (e + 1) * (p + 1) := by ring

/-- The input leaves the squares after one application of the divisor sum. -/
lemma not_isSquare_sigma_prime_even_pow {p e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hres : (1 + e * (p + 1)) % 8 ≠ 1) : ¬ IsSquare (sigma (p ^ (2 * e))) := by
  intro hs
  have hmod := sigma_prime_even_pow_mod_eight hp ho e
  have hrhs : Odd (1 + e * (p + 1)) := odd_one.add_even ((ho.add_odd odd_one).mul_left e)
  have hout : Odd (sigma (p ^ (2 * e))) := by
    apply Nat.odd_iff.mpr
    have hmodTwo : sigma (p ^ (2 * e)) % 2 = (1 + e * (p + 1)) % 2 :=
      hmod.of_dvd (by decide : 2 ∣ 8)
    exact hmodTwo.trans (Nat.odd_iff.mp hrhs)
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hs
  have hroot : Odd r := (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hr ▸ hout)
  apply hres
  calc
    (1 + e * (p + 1)) % 8 = sigma (p ^ (2 * e)) % 8 := hmod.symm
    _ = 1 := by
      rw [hr]
      exact odd_sq_mod_eight hroot

private lemma sigma_prime_square {p : ℕ} (hp : p.Prime) : sigma (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_prime_pow hp 2]
  norm_num [Finset.sum_range_succ]
  ring

/-- The divisor sum of a prime square lies strictly between consecutive squares. -/
lemma not_isSquare_sigma_prime_square {p : ℕ} (hp : p.Prime) :
    ¬ IsSquare (sigma (p ^ 2)) := by
  have hp2 := hp.two_le
  have hlow : p ^ 2 < sigma (p ^ 2) := by rw [sigma_prime_square hp]; omega
  have hhigh : sigma (p ^ 2) < (p + 1) ^ 2 := by rw [sigma_prime_square hp]; nlinarith
  intro hs
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [hr] at hlow hhigh
  have hpr : p < r := lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left' h 2)) hlow
  exact (not_lt_of_ge (pow_le_pow_left' (show p + 1 ≤ r by omega) 2)) hhigh

/-- The first two steps from 81 are 121 and 133, and two steps are necessary. -/
lemma eighty_one_exits_in_two :
    IsSquare (sigma^[0] 81) ∧ sigma^[1] 81 = 121 ∧ IsSquare (sigma^[1] 81) ∧
      sigma^[2] 81 = 133 ∧ ¬ IsSquare (sigma^[2] 81) := by
  have h81 : sigma 81 = 121 := by
    rw [show (81 : ℕ) = 3 ^ 4 by decide, sigma_prime_pow (by norm_num : (3 : ℕ).Prime)]
    norm_num [Finset.sum_range_succ]
  have h11 : Nat.Prime 11 := by norm_num
  have h121 : sigma 121 = 133 := by
    rw [show (121 : ℕ) = 11 ^ 2 by decide, sigma_prime_square h11]
    norm_num
  change IsSquare 81 ∧ sigma 81 = 121 ∧ IsSquare (sigma 81) ∧
    sigma (sigma 81) = 133 ∧ ¬ IsSquare (sigma (sigma 81))
  rw [h81, h121]
  refine ⟨⟨9, by decide⟩, rfl, ⟨11, by decide⟩, rfl, ?_⟩
  rw [← h121, show (121 : ℕ) = 11 ^ 2 by decide]
  exact not_isSquare_sigma_prime_square h11

end OMA.SigmaSquareExitCases

namespace OmaSigmaSquarefree

open OMA.S_oeis_a066919 (sigma)
open scoped BigOperators

/-- A prime in a squarefree root contributes exactly three terms to the divisor sum. -/
lemma sigma_sq_eq_prod {r : ℕ} (hr : Squarefree r) :
    sigma (r ^ 2) = ∏ p ∈ r.primeFactors, (p ^ 2 + p + 1) := by
  change (∑ d ∈ (r ^ 2).divisors, d) = _
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (pow_ne_zero _ hr.ne_zero),
    Nat.primeFactors_pow r (by decide : (2 : ℕ) ≠ 0)]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have he : r.factorization p = 1 := Nat.factorization_eq_one_of_squarefree hr
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hs : (r ^ 2).factorization p = 2 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, he] <;> decide
  rw [hs]
  norm_num [Finset.sum_range_succ]
  ring

lemma sigma_component_dvd {r p : ℕ} (hr : Squarefree r) (hp : p ∈ r.primeFactors) :
    p ^ 2 + p + 1 ∣ sigma (r ^ 2) := by
  rw [sigma_sq_eq_prod hr]
  exact Finset.dvd_prod_of_mem (fun x => x ^ 2 + x + 1) hp

/-- Outside characteristic three, a root of the component polynomial has order three. -/
lemma prime_dvd_component {p q : ℕ} (hq : q.Prime) (hd : q ∣ p ^ 2 + p + 1) :
    q = 3 ∨ q % 3 = 1 := by
  by_cases hq3 : q = 3
  · exact Or.inl hq3
  right
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let x : ZMod q := (p : ZMod q)
  have hsum : x ^ 2 + x + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (p ^ 2 + p + 1) q).mpr hd
    simpa only [x, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h
  have hcube : x ^ 3 = 1 := by
    calc
      x ^ 3 = (x - 1) * (x ^ 2 + x + 1) + 1 := by ring
      _ = 1 := by rw [hsum, mul_zero, zero_add]
  have hzero : x ≠ 0 := by
    intro hz
    simp [hz] at hsum
  have hone : x ≠ 1 := by
    intro hx
    have hc : ((3 : ℕ) : ZMod q) = x ^ 2 + x + 1 := by norm_num [hx]
    have dq := (ZMod.natCast_eq_zero_iff 3 q).mp (hc.trans hsum)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp dq)
  have horder : orderOf x = 3 := orderOf_eq_prime hcube hone
  have hdiv : 3 ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hzero
  obtain ⟨k, hk⟩ := hdiv
  have hq2 := hq.two_le
  omega

lemma sigma_sq_prime_support {r q : ℕ} (hr : Squarefree r) (hq : q.Prime)
    (hd : q ∣ sigma (r ^ 2)) : q = 3 ∨ q % 3 = 1 := by
  rw [sigma_sq_eq_prod hr] at hd
  obtain ⟨p, _, hp⟩ := (hq.prime.dvd_finsetProd_iff (fun x => x ^ 2 + x + 1)).mp hd
  exact prime_dvd_component hq hp

/-- Each selected prime that is one modulo three supplies a separate factor of three. -/
lemma sigma_sq_three_pow_dvd {r : ℕ} {A : Finset ℕ} (hr : Squarefree r)
    (hA : A ⊆ r.primeFactors) (hmod : ∀ p ∈ A, p % 3 = 1) :
    3 ^ A.card ∣ sigma (r ^ 2) := by
  rw [sigma_sq_eq_prod hr]
  have each (p : ℕ) (hp : p ∈ A) : 3 ∣ p ^ 2 + p + 1 := by
    have h : p ≡ 1 [MOD 3] := hmod p hp
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.ModEq] using ((h.pow 2).add h).add_right 1
  have localProd : 3 ^ A.card ∣ ∏ p ∈ A, (p ^ 2 + p + 1) := by
    simpa only [Finset.prod_const] using
      Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => (3 : ℕ)) (fun p => p ^ 2 + p + 1) each
  exact localProd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ 2 + p + 1) hA)

end OmaSigmaSquarefree

namespace OmaSigmaSquarefree

open OMA.S_oeis_a066919 (sigma)
open scoped BigOperators

private lemma lt_sigma_of_one_lt {n : ℕ} (hn : 1 < n) : n < sigma n := by
  have hn0 : n ≠ 0 := by omega
  have hsubset : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h1 | hn'
    · rw [h1]
      exact Nat.one_mem_divisors.mpr hn0
    · rw [hn']
      exact Nat.mem_divisors_self n hn0
  have hbound : (∑ d ∈ ({1, n} : Finset ℕ), d) ≤ sigma n :=
    Finset.sum_le_sum_of_subset hsubset
  rw [Finset.sum_pair (ne_of_lt hn)] at hbound
  omega

private lemma root_lt_of_sigma_sq {r s : ℕ} (hr : 1 < r)
    (h : sigma (r ^ 2) = s ^ 2) : r < s := by
  have hrle : 2 ≤ r := by omega
  have hr2 : 1 < r ^ 2 :=
    lt_of_lt_of_le (by decide : 1 < (2 : ℕ) ^ 2) (pow_le_pow_left' hrle 2)
  have hstep : r ^ 2 < s ^ 2 := by
    rw [← h]
    exact lt_sigma_of_one_lt hr2
  exact lt_of_not_ge fun hsr => (not_lt_of_ge (pow_le_pow_left' hsr 2)) hstep

private lemma root_prime_support {r s : ℕ} (hr : Squarefree r)
    (h : sigma (r ^ 2) = s ^ 2) : ∀ p ∈ s.primeFactors, p = 3 ∨ p % 3 = 1 := by
  intro p hp
  apply sigma_sq_prime_support hr (Nat.prime_of_mem_primeFactors hp)
  rw [h]
  exact dvd_pow (Nat.dvd_of_mem_primeFactors hp) (by decide : (2 : ℕ) ≠ 0)

private lemma three_dvd_next_root {r s : ℕ} (hr : Squarefree r) (hr3 : 3 < r)
    (hsupp : ∀ p ∈ r.primeFactors, p = 3 ∨ p % 3 = 1)
    (h : sigma (r ^ 2) = s ^ 2) : 3 ∣ s := by
  have hex : ∃ p ∈ r.primeFactors, p ≠ 3 := by
    by_contra! habs
    have hsubset : r.primeFactors ⊆ ({3} : Finset ℕ) := by
      intro p hp
      exact Finset.mem_singleton.mpr (habs p hp)
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsubset
    rw [Nat.prod_primeFactors_of_squarefree hr, Finset.prod_singleton] at hd
    exact (not_le_of_gt hr3) (Nat.le_of_dvd (by decide) hd)
  obtain ⟨p, hp, hp3⟩ := hex
  have hsubset : ({p} : Finset ℕ) ⊆ r.primeFactors := Finset.singleton_subset_iff.mpr hp
  have hmod : ∀ q ∈ ({p} : Finset ℕ), q % 3 = 1 := by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact (hsupp p hp).resolve_left hp3
  have hpow := sigma_sq_three_pow_dvd hr hsubset hmod
  rw [h, Finset.card_singleton, pow_one] at hpow
  exact Nat.prime_three.dvd_of_dvd_pow hpow

private lemma component_dvd_next_root {r s p q : ℕ} (hr : Squarefree r)
    (hp : p ∈ r.primeFactors) (hq : q.Prime) (hd : q ∣ p ^ 2 + p + 1)
    (h : sigma (r ^ 2) = s ^ 2) : q ∣ s := by
  apply hq.dvd_of_dvd_pow (n := 2)
  rw [← h]
  exact hd.trans (sigma_component_dvd hr hp)

/-- Six consecutive divisor-sum iterates starting at `r0 ^ 2` cannot all have
squarefree roots when `r0` is at least three. -/
lemma no_six_squarefree_roots {r0 r1 r2 r3 r4 r5 : ℕ}
    (h0 : 3 ≤ r0) (s0 : Squarefree r0) (s1 : Squarefree r1) (s2 : Squarefree r2)
    (s3 : Squarefree r3) (s4 : Squarefree r4) (s5 : Squarefree r5)
    (h01 : sigma (r0 ^ 2) = r1 ^ 2) (h12 : sigma (r1 ^ 2) = r2 ^ 2)
    (h23 : sigma (r2 ^ 2) = r3 ^ 2) (h34 : sigma (r3 ^ 2) = r4 ^ 2)
    (h45 : sigma (r4 ^ 2) = r5 ^ 2) : False := by
  have h01lt := root_lt_of_sigma_sq (by omega) h01
  have h12lt := root_lt_of_sigma_sq (by omega) h12
  have h23lt := root_lt_of_sigma_sq (by omega) h23
  have h3r2 := three_dvd_next_root s1 (by omega) (root_prime_support s0 h01) h12
  have h3r3 := three_dvd_next_root s2 (by omega) (root_prime_support s1 h12) h23
  have h3r4 := three_dvd_next_root s3 (by omega) (root_prime_support s2 h23) h34
  have h3r2mem : 3 ∈ r2.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3r2, s2.ne_zero⟩
  have h3r3mem : 3 ∈ r3.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3r3, s3.ne_zero⟩
  have h3r4mem : 3 ∈ r4.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3r4, s4.ne_zero⟩
  have hp13 : Nat.Prime 13 := by norm_num
  have hp61 : Nat.Prime 61 := by norm_num
  have h13div : 13 ∣ (3 : ℕ) ^ 2 + 3 + 1 := by decide
  have h61div : 61 ∣ (13 : ℕ) ^ 2 + 13 + 1 := by decide
  have h13r3 := component_dvd_next_root s2 h3r2mem hp13 h13div h23
  have h13r4 := component_dvd_next_root s3 h3r3mem hp13 h13div h34
  have h13r3mem : 13 ∈ r3.primeFactors := Nat.mem_primeFactors.mpr ⟨hp13, h13r3, s3.ne_zero⟩
  have h13r4mem : 13 ∈ r4.primeFactors := Nat.mem_primeFactors.mpr ⟨hp13, h13r4, s4.ne_zero⟩
  have h61r4 := component_dvd_next_root s3 h13r3mem hp61 h61div h34
  have h61r4mem : 61 ∈ r4.primeFactors := Nat.mem_primeFactors.mpr ⟨hp61, h61r4, s4.ne_zero⟩
  have hprimeFactors : r4.primeFactors = {3, 13, 61} := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      by_contra hqKnown
      have hq3 : q ≠ 3 := fun h => hqKnown (Or.inl h)
      have hq13 : q ≠ 13 := fun h => hqKnown (Or.inr (Or.inl h))
      have hq61 : q ≠ 61 := fun h => hqKnown (Or.inr (Or.inr h))
      have hqmod := (root_prime_support s3 h34 q hq).resolve_left hq3
      let A : Finset ℕ := {q, 13, 61}
      have hsubset : A ⊆ r4.primeFactors := by
        intro p hp
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact hq
        · exact h13r4mem
        · exact h61r4mem
      have hmod : ∀ p ∈ A, p % 3 = 1 := by
        intro p hp
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact hqmod
        · decide
        · decide
      have hcard : A.card = 3 := by
        have hqnot : q ∉ ({13, 61} : Finset ℕ) := by simp [hq13, hq61]
        change (insert q ({13, 61} : Finset ℕ)).card = 3
        rw [Finset.card_insert_of_notMem hqnot, show ({13, 61} : Finset ℕ).card = 2 by decide]
      have hpow := sigma_sq_three_pow_dvd s4 hsubset hmod
      rw [h45, hcard] at hpow
      have hexp := (Nat.prime_three.pow_dvd_iff_le_factorization (pow_ne_zero _ s5.ne_zero)).mp hpow
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul] at hexp
      have htwo : 2 ≤ r5.factorization 3 := by omega
      have hnine := (Nat.prime_three.pow_dvd_iff_le_factorization s5.ne_zero).mpr htwo
      exact Nat.squarefree_iff_prime_squarefree.mp s5 3 Nat.prime_three (by simpa [pow_two] using hnine)
    · rintro (rfl | rfl | rfl)
      · exact h3r4mem
      · exact h13r4mem
      · exact h61r4mem
  have hvalue : sigma (r4 ^ 2) = 8999757 := by
    have h3not : (3 : ℕ) ∉ ({13, 61} : Finset ℕ) := by decide
    norm_num only [sigma_sq_eq_prod s4, hprimeFactors, Finset.prod_insert h3not,
      Finset.prod_pair (by decide : (13 : ℕ) ≠ 61)]
  have hsquare : r5 ^ 2 = 8999757 := h45.symm.trans hvalue
  by_cases hsmall : r5 ≤ 2999
  · have hbound := pow_le_pow_left' hsmall 2
    rw [hsquare] at hbound
    norm_num at hbound
  · have hlarge : 3000 ≤ r5 := by omega
    have hbound := pow_le_pow_left' hlarge 2
    rw [hsquare] at hbound
    norm_num at hbound

end OmaSigmaSquarefree

namespace OMA.R_oeis_a066919_R1_H1_R1

open OMA.S_oeis_a066919 (sigma)
open scoped BigOperators

private lemma odd_sigma_of_squarefree_root {r : ℕ} (hr : Squarefree r) :
    Odd (sigma (r ^ 2)) := by
  rw [OmaSigmaSquarefree.sigma_sq_eq_prod hr]
  apply Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
  intro p _
  rw [show p ^ 2 + p = p * (p + 1) by ring]
  exact (Nat.even_mul_succ_self p).add_one

/-- The prime-power exception follows on paper from Theorem NL (i), q = 2,
in Yann Bugeaud and Preda Mihăilescu, On the Nagell–Ljunggren equation.
The two square cases have lengths five and four. Only length five is odd.
https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → Odd p → 2 ≤ e → (1 + e * (p + 1)) % 8 = 1 →
    IsSquare (∑ i ∈ Finset.range (2 * e + 1), p ^ i) → p = 3 ∧ e = 2

/-- The remaining orbit condition starts at squares whose roots have at least
two distinct prime factors and at least one repeated prime factor, and whose
first divisor sum is itself a square. -/
def H2 : Prop :=
  ∀ r : ℕ, Odd r → 1 < r → ¬ Squarefree r → ¬ IsPrimePow r →
    IsSquare (sigma (r ^ 2)) → ∃ k : ℕ, ¬ IsSquare (sigma^[k] (r ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a066919_R1.H1 := by
  intro hPower hResidual n hnOdd hn
  by_contra! hall
  choose r hr using fun k : ℕ => (isSquare_iff_exists_sq (sigma^[k] n)).mp (hall k)
  have hnext (k : ℕ) : sigma ((r k) ^ 2) = (r (k + 1)) ^ 2 := by
    rw [← hr k, ← hr (k + 1), Function.iterate_succ_apply']
  have horbit (k : ℕ) : 1 < sigma^[k] n := by
    induction k with
    | zero => exact hn
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans_le ((Nat.le_succ _).trans (OMA.R_oeis_a066919_R1.succ_le_sigma ih))
  have hlarge (k : ℕ) : 1 < r k := by
    by_contra! hk
    have hbound : (r k) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left' hk 2
    have hgt := horbit k
    rw [hr k] at hgt
    exact (not_lt_of_ge hbound) hgt
  have hNoExit (i : ℕ) (hexit : ∃ k : ℕ, ¬ IsSquare (sigma^[k] ((r i) ^ 2))) : False := by
    obtain ⟨k, hk⟩ := hexit
    apply hk
    rw [← hr i, ← Function.iterate_add_apply]
    exact hall (k + i)
  have hSqfree (k : ℕ) (ho : Odd (r k)) : Squarefree (r k) := by
    by_contra hsf
    have hs : IsSquare (sigma ((r k) ^ 2)) := by
      rw [hnext k]
      exact IsSquare.sq _
    by_cases hPrimePower : IsPrimePow (r k)
    · obtain ⟨p, e, hp, hepos, hpr⟩ := (isPrimePow_nat_iff (r k)).mp hPrimePower
      have he : 2 ≤ e := by
        by_contra! hlt
        have he1 : e = 1 := by omega
        apply hsf
        rw [← hpr, he1, pow_one]
        exact hp.squarefree
      have hoddp : Odd p := by
        apply (Nat.odd_pow_iff hepos.ne').mp
        rwa [hpr]
      have hrPow : (r k) ^ 2 = p ^ (2 * e) := by
        rw [← hpr, ← pow_mul, Nat.mul_comm e 2]
      have hsPow : IsSquare (sigma (p ^ (2 * e))) := by rwa [← hrPow]
      have hres : (1 + e * (p + 1)) % 8 = 1 := by
        by_contra hx
        exact OMA.SigmaSquareExitCases.not_isSquare_sigma_prime_even_pow hp hoddp hx hsPow
      have hsSum : IsSquare (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
        rw [← ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply]
        exact hsPow
      obtain ⟨rfl, rfl⟩ := hPower p e hp hoddp he hres hsSum
      have h81 : (r k) ^ 2 = 81 := by
        rw [hrPow]
        norm_num
      have h81Exit := OMA.SigmaSquareExitCases.eighty_one_exits_in_two.2.2.2.2
      exact hNoExit k ⟨2, by rwa [h81]⟩
    · exact hNoExit k (hResidual (r k) ho (hlarge k) hsf hPrimePower hs)
  have hOdd (k : ℕ) : Odd (r k) := by
    induction k with
    | zero =>
      have h0 : n = (r 0) ^ 2 := hr 0
      apply (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
      rwa [← h0]
    | succ k ih =>
      apply (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
      rw [← hnext k]
      exact odd_sigma_of_squarefree_root (hSqfree k ih)
  have hThree : 3 ≤ r 0 := by
    have ho := Nat.odd_iff.mp (hOdd 0)
    have hn0 := hlarge 0
    omega
  have hAllSquarefree (k : ℕ) : Squarefree (r k) := hSqfree k (hOdd k)
  exact OmaSigmaSquarefree.no_six_squarefree_roots hThree
    (hAllSquarefree 0) (hAllSquarefree 1) (hAllSquarefree 2)
    (hAllSquarefree 3) (hAllSquarefree 4) (hAllSquarefree 5)
    (hnext 0) (hnext 1) (hnext 2) (hnext 3) (hnext 4)

end OMA.R_oeis_a066919_R1_H1_R1
