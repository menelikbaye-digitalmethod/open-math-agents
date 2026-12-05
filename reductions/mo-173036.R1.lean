import OMAStatements.S_mo_173036

/-!
# A shorter trace for the generalized Fermat primality test

Let `m = 2^n = 4s`. A composite `N = (2p)^m + 1` that passes the original
test must divide `P (2^(m-2) * p^(s-1)) 8`. The full index contains
`p^m`. At `n = 2` the shorter trace is 3842, which gives the unconditional
criterion `prime_iff_at_two`. At `n = 3` a certificate excludes the
zero p-exponent trace. Hypothesis `H1` concerns the zero p-exponent at
`n ≥ 4`. Hypothesis `H2` concerns a prime factor whose multiplicative
group detects the first vanishing at a positive p-exponent smaller than s.

Predrag Terzić posed the question and proved the prime direction and a
conditional converse. His condition excludes a zero of the trace with
p-exponent `m-1`, using the Dickson doubling identity.
[Question and corrected criterion](https://mathoverflow.net/questions/173036/primality-test-for-specific-class-of-generalized-fermat-numbers)
[Proof](https://zenodo.org/records/23292918)
[Earlier Lean formalization](https://gist.github.com/formalista/dae5960904d1f74c54f9e56946f76d3b)

The quartic factor exclusion uses the gcd-squared refinement of IMO 1988
problem 6, recorded by John Campbell. The polynomial identities use
Mathlib's Dickson polynomials.
[Campbell, Mathematics Competitions 1(2), 1988, pp. 29–32](https://www.wfnmc.org/mc19882campbell.pdf)

FactorDB supplied the candidate factors of `P 64 8`. The proof verifies
their product and primality and checks the divisors in Lean.
[Factorization record](https://factordb.com/index.php?query=2253809980117057347661794063813616885861274573005652951042)
-/

namespace OMA.R_mo_173036_R1

open OMA.S_mo_173036 Polynomial

private theorem cast_P {R : Type*} [CommRing R] (x : ℤ) (m : ℕ) :
    (P m x : R) = (dickson 1 (1 : R) m).eval (x : R) := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [P]
  | one => simp [P]
  | more m hm hs =>
    simp only [P, Int.cast_sub, Int.cast_mul, hs, hm, dickson_add_two, eval_sub, eval_mul,
      eval_X, C_1, one_mul]

private theorem compose_P (m j : ℕ) (x : ℤ) : P (m * j) x = P m (P j x) := by
  have h (e : ℕ) (z : ℤ) : P e z = (dickson 1 (1 : ℤ) e).eval z := by
    simpa only [Int.cast_id] using cast_P (R := ℤ) z e
  rw [h (m * j), dickson_one_one_mul, eval_comp, h m, h j]

private theorem term_index (p i : ℕ) : S p i = P (p ^ 2 * (2 * p) ^ i) 8 := by
  induction i with
  | zero => simp [S]
  | succ i ih =>
    rw [S, ih, ← compose_P, pow_succ]
    congr 1
    ring

private theorem trace_pair {K : Type*} [Field K] (u v : K) (huv : u * v = 1)
    (hsum : u + v = 8) (e : ℕ) :
    ((P e 8 : ℤ) : K) = 0 ↔ u ^ (2 * e) = -1 := by
  rw [cast_P]
  push_cast
  rw [← hsum, dickson_one_one_eval_add_inv _ _ huv]
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have h := congrArg (· ^ e) huv
  simp only [mul_pow, one_pow] at h
  rw [two_mul, pow_add]
  constructor
  · intro hz
    linear_combination u ^ e * hz - h
  · intro he
    apply mul_left_cancel₀ (pow_ne_zero e hu)
    rw [mul_zero, mul_add, h, he]
    simp

/-- In an odd Dickson polynomial the linear coefficient is ± its degree. -/
private theorem low_terms (x : ℤ) (m : ℕ) :
    ∃ a b : ℤ, P (2 * m) x = 2 * (-1) ^ m + x ^ 2 * a ∧
      P (2 * m + 1) x = x * (((2 * m + 1 : ℕ) : ℤ) * (-1) ^ m + x ^ 2 * b) := by
  induction m with
  | zero => exact ⟨0, 0, by norm_num [P], by norm_num [P]⟩
  | succ m ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    let c := (2 * (m : ℤ) + 1) * (-1) ^ m + x ^ 2 * b - a
    refine ⟨c, c - b, ?_, ?_⟩
    · rw [show 2 * (m + 1) = 2 * m + 2 by omega, P, ha, hb, pow_succ]
      push_cast
      dsimp [c]
      ring
    · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, P, P, ha, hb, pow_succ]
      push_cast
      dsimp [c]
      ring

/-- The quadratic invariant of the trace recurrence at 8. -/
private theorem trace_invariant (e : ℕ) :
    P (e + 1) 8 ^ 2 + P e 8 ^ 2 - 8 * P (e + 1) 8 * P e 8 = -60 := by
  induction e with
  | zero => norm_num [P]
  | succ e ih =>
    rw [show P (e + 2) 8 = 8 * P (e + 1) 8 - P e 8 from rfl]
    linear_combination ih

/-- Over a prime divisor of a quartic Fermat number, a zero trace forces 15 to be a square. -/
private theorem split_at_zero {q x e : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hqx : q ∣ x ^ 4 + 1) (ht : (q : ℤ) ∣ P e 8) :
    ∃ u v : ZMod q, u * v = 1 ∧ u + v = 8 := by
  have hx := (ZMod.natCast_eq_zero_iff _ _).2 hqx
  push_cast at hx
  have hx4 : (x : ZMod q) ^ 4 = -1 := eq_neg_of_add_eq_zero_left hx
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ht
  let t : ZMod q := (P (e + 1) 8 : ℤ)
  have hi := congrArg (Int.castRingHom (ZMod q)) (trace_invariant e)
  simp only [map_sub, map_add, map_pow, map_mul, map_neg, map_ofNat, Int.coe_castRingHom,
    hzero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, sub_zero] at hi
  change t ^ 2 = -60 at hi
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
  let w := t * (x : ZMod q) ^ 2 / 2
  have hw : w ^ 2 = 15 := by
    dsimp [w]
    field_simp
    linear_combination (x : ZMod q) ^ 4 * hi - 60 * hx4
  exact ⟨4 + w, 4 - w, by linear_combination -hw, by ring⟩

/-- If a composite modulus first divides the trace after a step of odd prime
degree, some prime divisor already distinguishes the two consecutive traces. -/
private theorem separating_prime {N p : ℕ} {t : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : ¬ p ∣ N) (hnew : (N : ℤ) ∣ P p t) (hold : ¬ (N : ℤ) ∣ t) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ (q : ℤ) ∣ P p t ∧ ¬ (q : ℤ) ∣ t := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  obtain ⟨_, b, _, hb⟩ := low_terms t m
  rw [← hm] at hb
  let c := (p : ℤ) * (-1) ^ m + t ^ 2 * b
  change P p t = t * c at hb
  have hd : N ∣ t.natAbs * c.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natCast_dvd, ← hb]
    exact hnew
  have hnc : ¬ N.Coprime c.natAbs := by
    intro h
    exact hold (Int.natCast_dvd.mpr (h.dvd_of_dvd_mul_right hd))
  obtain ⟨q, hq, hqN, hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hqt : (q : ℤ) ∣ P p t := (Int.natCast_dvd_natCast.mpr hqN).trans hnew
  refine ⟨q, hq, hqN, hqt, ?_⟩
  intro ht
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.mpr hqc)
  have htz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ht
  change (c : ZMod q) = 0 at hz
  simp [c, htz] at hz
  have hqp := (ZMod.natCast_eq_zero_iff p q).1 hz
  exact hcop (((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp) ▸ hqN)

/-- The first vanishing at the next p-power forces both prime-power factors
of the exponent into the order of the multiplicative group of the residue field. -/
private theorem order_residue {p q L j : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact (2 < q)]
    (hp2 : p ≠ 2) {u : ZMod q} (hu : u ≠ 0)
    (hnew : u ^ (2 * (2 ^ L * p ^ (j + 1))) = -1)
    (hold : u ^ (2 * (2 ^ L * p ^ j)) ≠ -1) :
    2 ^ (L + 2) * p ^ (j + 1) ∣ q - 1 := by
  let a := u ^ p ^ (j + 1)
  have ha : a ^ 2 ^ (L + 1) = -1 := by
    dsimp [a]
    rw [← pow_mul, ← hnew]
    congr 1
    ring
  have haf : a ^ 2 ^ (L + 2) = 1 := by
    rw [pow_succ 2 (L + 1), pow_mul, ha]
    norm_num
  have htwo : 2 ^ (L + 2) ∣ q - 1 := by
    rw [← orderOf_eq_prime_pow (ha ▸ ZMod.neg_one_ne_one) haf]
    exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ hu)
  let w := u ^ (2 * (2 ^ L * p ^ j))
  have hw : w ^ p = -1 := by
    change (u ^ _) ^ p = _
    rw [← pow_mul, ← hnew, pow_succ]
    congr 1
    ring
  let c := u ^ 2 ^ (L + 2)
  have hc : c ^ p ^ j = w ^ 2 := by
    dsimp [c, w]
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hc' : c ^ p ^ j ≠ 1 := by
    rw [hc]
    intro h
    rcases sq_eq_one_iff.mp h with h1 | h1
    · rw [h1, one_pow] at hw
      exact ZMod.neg_one_ne_one hw.symm
    · exact hold h1
  have hcf : c ^ p ^ (j + 1) = 1 := by
    simpa only [c, a, pow_right_comm u (2 ^ (L + 2))] using haf
  have hp' : p ^ (j + 1) ∣ q - 1 := by
    rw [← orderOf_eq_prime_pow hc' hcf]
    exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ hu)
  have hcop := (Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr (Ne.symm hp2)
  exact ((hcop.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd htwo hp'

/-- In the Vieta descent for IMO 1988 problem 6 the gcd of the coordinates is invariant. -/
private theorem vieta_gcd (a b k : ℕ) (hab : a ≤ b)
    (h : a ^ 2 + b ^ 2 = (a * b + 1) * k) : k = (a.gcd b) ^ 2 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simpa using h.symm
    have hk : 0 < k := by
      by_contra! hz
      simp [show k = 0 by omega] at h
      omega
    have hle : b ≤ k * a := by
      by_contra! hlt
      have hka : k ≤ k * a := Nat.le_mul_of_pos_right k ha
      nlinarith [Nat.mul_le_mul_left b (show k * a + 1 ≤ b by omega)]
    let z := k * a - b
    have hsum : z + b = k * a := Nat.sub_add_cancel hle
    have hprod : z * b + k = a ^ 2 := by
      nlinarith [congrArg (· * b) hsum]
    have hz : z < a := by
      by_contra! h'
      nlinarith [Nat.mul_le_mul h' hab]
    have hnext : z ^ 2 + a ^ 2 = (z * a + 1) * k := by
      nlinarith [congrArg (z * ·) hsum]
    have hjump := ih z hz a hz.le hnext
    simpa only [z, Nat.gcd_mul_right_sub_left hle, Nat.gcd_comm b a] using hjump

set_option maxHeartbeats 800000 in
/-- Exclude a factor of the form $(2^s p^s)(2^s v)+1$ with $0<v<p^s$. -/
private theorem no_small_factor {p s v : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hs : 0 < s)
    (hv : 0 < v) (hsmall : v < p ^ s)
    (hdiv : ((2 ^ s * p ^ s) * (2 ^ s * v) + 1) ∣ (2 ^ s * p ^ s) ^ 4 + 1) : False := by
  let x := 2 ^ s * p ^ s
  let y := 2 ^ s * v
  have hd : x * y + 1 ∣ x ^ 2 + y ^ 2 := by
    apply Int.natCast_dvd_natCast.mp
    obtain ⟨c, hc⟩ := hdiv
    have hc' : (x : ℤ)^4 + 1 = (x * (y : ℤ) + 1) * (c : ℤ) := by exact_mod_cast hc
    push_cast
    refine ⟨(y : ℤ)^2 * c - x^2 * (x * (y : ℤ) - 1), ?_⟩
    linear_combination (y : ℤ)^2 * hc'
  obtain ⟨k, hk⟩ := hd
  have hyg : y ≤ x := Nat.mul_le_mul_left _ hsmall.le
  have hg := vieta_gcd y x k hyg (by simpa only [add_comm, mul_comm] using hk)
  let g := v.gcd (p ^ s)
  have hgcd : y.gcd x = 2 ^ s * g := Nat.gcd_mul_left .. 
  rw [hgcd] at hg
  obtain ⟨A, hA⟩ := Nat.gcd_dvd_right v (p ^ s)
  obtain ⟨B, hB⟩ := Nat.gcd_dvd_left v (p ^ s)
  change p ^ s = g * A at hA
  change v = g * B at hB
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hv
  have hBpos : 0 < B := by by_contra! hz; simp [show B = 0 by omega] at hB; omega
  have hBA : B < A := by
    rw [hA, hB] at hsmall
    exact Nat.lt_of_mul_lt_mul_left hsmall
  let G := 2 ^ s * g
  have hGpos : 0 < G := Nat.mul_pos (by positivity) hgpos
  have hx : x = G * A := by dsimp [x, G]; rw [hA]; ring
  have hy : y = G * B := by dsimp [y, G]; rw [hB]; ring
  have he : A ^ 2 + B ^ 2 = G ^ 2 * A * B + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < G ^ 2 by positivity)
    rw [hx, hy, hg] at hk
    change _ = _ * G ^ 2 at hk
    linear_combination hk
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).1 (show A ∣ p ^ s from ⟨g, by rw [hA, mul_comm]⟩)
  have h2p : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h
    omega
  have h2G : 2 ∣ G := (dvd_pow_self 2 hs.ne').trans (dvd_mul_right _ _)
  have hB1 : B ≠ 1 := by
    rintro rfl
    simp only [one_pow, mul_one, Nat.add_right_cancel_iff] at he
    have hApos : 0 < A := by omega
    have hAeq : A = G ^ 2 := by apply Nat.eq_of_mul_eq_mul_right hApos; simpa [sq A] using he
    apply h2p
    apply Nat.prime_two.dvd_of_dvd_pow (n := j)
    rw [← hj, hAeq]
    exact h2G.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hfac : p ^ j ∣ (B - 1) * (B + 1) := by
    rw [← hj]
    have hb : B - 1 + 1 = B := by omega
    refine ⟨G ^ 2 * B - A, ?_⟩
    have ha : A ≤ G ^ 2 * B := by
      by_contra! hh
      nlinarith [Nat.mul_le_mul_left A (show G ^ 2 * B + 1 ≤ A by omega)]
    have hc := Nat.sub_add_cancel ha
    nlinarith [congrArg (A * ·) hc, congrArg (· * B) hb]
  have hsign : p ^ j ∣ B - 1 ∨ p ^ j ∣ B + 1 := by
    by_cases hm : p ∣ B - 1
    · left
      apply hp.prime.pow_dvd_of_dvd_mul_right j _ hfac
      intro hh
      have ht : p ∣ (B + 1) - (B - 1) := Nat.dvd_sub hh hm
      rw [show B + 1 - (B - 1) = 2 by omega] at ht
      have := Nat.le_of_dvd (by decide) ht
      omega
    · exact Or.inr (hp.prime.pow_dvd_of_dvd_mul_left j hm hfac)
  rw [← hj] at hsign
  rcases hsign with hm | hp'
  · have := Nat.le_of_dvd (show 0 < B - 1 by omega) hm
    omega
  · have hab : B + 1 = A := by have := Nat.le_of_dvd (by omega) hp'; omega
    have heq : G ^ 2 = 2 := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < A * B from Nat.mul_pos (by omega) hBpos)
      rw [← hab] at he ⊢
      nlinarith only [he]
    have hG2 := Nat.le_of_dvd hGpos h2G
    nlinarith only [hG2, heq, Nat.mul_le_mul hG2 hG2]

/-- Apply the smaller-factor exclusion to either side of a factorization. -/
theorem prime_of_quartic_factor {p s q : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hs : 0 < s)
    (hq : q.Prime) (hd : q ∣ ((2 * p) ^ s) ^ 4 + 1)
    (hres : (2 ^ s * p ^ s) * 2 ^ s ∣ q - 1) :
    (((2 * p) ^ s) ^ 4 + 1).Prime := by
  let x := 2 ^ s * p ^ s
  let M := x * 2 ^ s
  change M ∣ q - 1 at hres
  rw [mul_pow] at hd ⊢
  change q ∣ x ^ 4 + 1 at hd
  change (x ^ 4 + 1).Prime
  obtain ⟨d, hqd⟩ := hd
  have hx : 0 < x := Nat.mul_pos (by positivity) (pow_pos hp.pos _)
  have hqpos := hq.one_lt
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp at hqd
  by_cases hone : d = 1
  · simpa [hqd, hone] using hq
  have hx4 : M ∣ x ^ 4 := by
    refine ⟨p ^ s * x ^ 2, ?_⟩
    dsimp [M, x]
    ring
  have hqm : 1 ≡ q [MOD M] := (Nat.modEq_iff_dvd' (by omega)).2 hres
  have hdm : 1 ≡ d [MOD M] := calc
    1 ≡ x ^ 4 + 1 [MOD M] := by simpa using hx4.zero_modEq_nat.add_right 1
    _ = q * d := hqd
    _ ≡ d [MOD M] := by simpa only [one_mul] using hqm.symm.mul_right d
  have smaller (a b : ℕ) (hab : a ≤ b) (ha : 1 < a) (hm : M ∣ a - 1)
      (hprod : x ^ 4 + 1 = a * b) : False := by
    obtain ⟨v, hv⟩ := hm
    have hav : a = x * (2 ^ s * v) + 1 := by
      change a - 1 = (x * 2 ^ s) * v at hv
      rw [Nat.mul_assoc] at hv
      omega
    have hvs : v < p ^ s := by
      by_contra! h
      have hc : x ≤ 2 ^ s * v := Nat.mul_le_mul_left _ h
      have hl : x ^ 2 + 1 ≤ a := by nlinarith only [hav, Nat.mul_le_mul_left x hc]
      have := Nat.mul_le_mul hl (hl.trans hab)
      nlinarith only [this, hprod, hx, Nat.one_le_pow 2 x hx]
    apply no_small_factor hp hp5 hs (v := v) (by by_contra! hz; simp [show v = 0 by omega] at hav; omega) hvs
    exact ⟨b, by change x ^ 4 + 1 = _; rwa [← hav]⟩
  rcases le_total q d with h | h
  · exact (smaller q d h hqpos hres hqd).elim
  · exact (smaller d q h (by omega) hdm.dvd' (hqd.trans (Nat.mul_comm ..))).elim

/-- For a prime of the prescribed form, 3 and 5 are quadratic nonresidues,
and 2 is a square. This gives a split root of trace 8 with Euler power −1. -/
private theorem prime_euler {p s N e : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hs : 0 < s)
    (hN : N = ((2 * p) ^ s) ^ 4 + 1) (he : N = 4 * e + 1) (hq : N.Prime) :
    ∃ u v : ZMod N, u * v = 1 ∧ u + v = 8 ∧ u ^ (2 * e) = -1 := by
  let : Fact N.Prime := ⟨hq⟩
  let : Fact (5 : ℕ).Prime := ⟨by decide⟩
  let x := (2 * p) ^ s
  have hx : 2 * p ≤ x := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2 * p) (show 1 ≤ s by omega)
  have hlarge : 15 < N := by
    change N = x ^ 4 + 1 at hN
    have h := Nat.pow_le_pow_left (by omega : 3 ≤ x) 4
    omega
  have h8 : N % 8 = 1 := by
    obtain ⟨d, hd⟩ : 2 ∣ x :=
      (dvd_mul_right 2 p).trans (dvd_pow_self (2 * p) hs.ne')
    change N = x ^ 4 + 1 at hN
    rw [hN, hd]
    norm_num [mul_pow, Nat.add_mod, Nat.mul_mod]
  have h4 : N % 4 = 1 := by omega
  have hN2 : N ≠ 2 := by omega
  have hcast (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrp : r ≠ p) :
      (x : ZMod r) ≠ 0 := by
    intro hz
    have h := hr.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff x r).mp hz)
    rcases hr.dvd_mul.mp h with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
  have hm3 : (N : ZMod 3) = 2 := by
    have ht := ZMod.pow_card_sub_one_eq_one (hcast 3 Nat.prime_three (by decide) (by omega))
    change (x : ZMod 3) ^ 2 = 1 at ht
    change N = x ^ 4 + 1 at hN
    rw [hN]; push_cast
    rw [show 4 = 2 * 2 by decide, pow_mul, ht]
    norm_num
  have hm5 : (N : ZMod 5) = 2 := by
    have ht := ZMod.pow_card_sub_one_eq_one (hcast 5 (by decide) (by decide) (by omega))
    change (x : ZMod 5) ^ 4 = 1 at ht
    change N = x ^ 4 + 1 at hN
    rw [hN]; push_cast
    rw [ht]; norm_num
  have h3 : legendreSym N 3 = -1 := by
    apply (legendreSym.eq_neg_one_iff' N (a := 3)).2
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 3 ≠ 2), hm3]
    decide
  have h5 : legendreSym N 5 = -1 := by
    apply (legendreSym.eq_neg_one_iff' N (a := 5)).2
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 5 ≠ 2), hm5]
    decide
  have hnonzero (r : ℕ) (hpos : 0 < r) (hlt : r < N) : (r : ZMod N) ≠ 0 :=
    fun hz => hlt.not_ge (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hchar2 : legendreSym N 2 = 1 := by
    apply (legendreSym.eq_one_iff' N (hnonzero 2 (by decide) (by omega))).2
    exact (ZMod.exists_sq_eq_two_iff hN2).2 (Or.inl h8)
  have h15 : IsSquare (15 : ZMod N) := by
    apply (legendreSym.eq_one_iff' N (hnonzero 15 (by decide) hlarge)).1
    change legendreSym N (3 * 5) = 1
    rw [legendreSym.mul, h3, h5]; norm_num
  have h10 : (10 : ZMod N) ^ (2 * e) = -1 := by
    have hval : legendreSym N (2 * 5) = -1 := by rw [legendreSym.mul, hchar2, h5]; norm_num
    have ht := legendreSym.eq_pow N (2 * 5)
    rw [hval, show N / 2 = 2 * e by omega] at ht
    norm_num at ht ⊢
    exact ht.symm
  obtain ⟨w, hw⟩ := h15
  let u : ZMod N := 4 + w
  let v : ZMod N := 4 - w
  have huv : u * v = 1 := by dsimp [u, v]; linear_combination hw
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hten : (10 : ZMod N) ≠ 0 := by exact_mod_cast hnonzero 10 (by decide) (by omega)
  have hrel : (u + 1) ^ 2 = 10 * u := by dsimp [u]; linear_combination -hw
  have hplus : u + 1 ≠ 0 := by
    intro h
    have := mul_ne_zero hten hu
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hrel
    exact this hrel.symm
  have hfer := ZMod.pow_card_sub_one_eq_one hplus
  rw [show N - 1 = 2 * (2 * e) by omega, pow_mul, hrel, mul_pow, h10] at hfer
  refine ⟨u, v, huv, by dsimp [u,v]; ring, ?_⟩
  linear_combination -hfer

open OMA.S_mo_173036

/-- Check a Lucas primality certificate from the complete factorization of q−1. -/
private theorem lucas_certificate (q a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map (fun t => t.1 ^ t.2)).prod = q - 1)
    (hpr : ∀ t ∈ factors, t.1.Prime) (hfull : (a : ZMod q) ^ (q - 1) = 1)
    (hparts : ∀ t ∈ factors, (a : ZMod q) ^ ((q - 1) / t.1) ≠ 1) : q.Prime := by
  apply lucas_primality q (a : ZMod q) hfull
  intro r hr hd
  rw [← hprod] at hd
  obtain ⟨u, hu, hru⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
  have heq := (Nat.prime_dvd_prime_iff_eq hr (hpr t ht)).mp (hr.dvd_of_dvd_pow hru)
  exact heq ▸ hparts t ht

private theorem prime_57878816869319 : Nat.Prime 57878816869319 := by
  refine lucas_certificate 57878816869319 19
    [(2, 1), (23, 1), (109, 1), (23911, 1), (482767, 1)] (by decide) ?_ ?_ ?_
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change (19 : ZMod 57878816869319) ^ 57878816869318 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]
      reduce_mod_char
      decide

private theorem prime_40999330055939 : Nat.Prime 40999330055939 := by
  refine lucas_certificate 40999330055939 2
    [(2, 1), (89, 1), (107, 1), (653, 1), (3296551, 1)] (by decide) ?_ ?_ ?_
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · change (2 : ZMod 40999330055939) ^ 40999330055938 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]
      reduce_mod_char
      decide

private theorem prime_119128496033107138561 : Nat.Prime 119128496033107138561 := by
  refine lucas_certificate 119128496033107138561 23
    [(2, 11), (3, 1), (5, 1), (67, 1), (57878816869319, 1)] (by decide) ?_ ?_ ?_
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_57878816869319 | norm_num
  · change (23 : ZMod 119128496033107138561) ^ 119128496033107138560 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]
      reduce_mod_char
      decide

private theorem prime_943428040040482036224001 : Nat.Prime 943428040040482036224001 := by
  refine lucas_certificate 943428040040482036224001 7
    [(2, 12), (3, 1), (5, 3), (71, 1), (211, 1), (40999330055939, 1)] (by decide) ?_ ?_ ?_
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_40999330055939 | norm_num
  · change (7 : ZMod 943428040040482036224001) ^ 943428040040482036224000 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]
      reduce_mod_char
      decide

/-- Generate the divisors of a product of primes by choosing which factors to use. -/
private def divisorProducts : List ℕ → List ℕ
  | [] => [1]
  | q :: qs => let ds := divisorProducts qs; ds ++ ds.map (q * ·)

private theorem mem_divisorProducts (qs : List ℕ) (hp : ∀ q ∈ qs, q.Prime)
    (d : ℕ) (hd : d ∣ qs.prod) : d ∈ divisorProducts qs := by
  induction qs generalizing d with
  | nil => simpa [divisorProducts] using hd
  | cons q qs ih =>
    rw [List.prod_cons] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    have hm := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr)) b hb
    rcases (Nat.dvd_prime (hp q (by simp))).mp ha with rfl | rfl
    · exact List.mem_append_left _ (by simpa using hm)
    · exact List.mem_append_right _ (List.mem_map_of_mem hm)

private def squareSuccessorResidue (r d : ℕ) : Bool :=
  (List.range r).any fun a => decide ((a ^ 2 + 1) % r = d % r)

private theorem squareSuccessorResidue_true (r a : ℕ) (hr : 0 < r) :
    squareSuccessorResidue r (a ^ 2 + 1) = true := by
  apply List.any_eq_true.mpr
  refine ⟨a % r, List.mem_range.mpr (Nat.mod_lt a hr), decide_eq_true ?_⟩
  exact ((Nat.mod_modEq a r).pow 2).add_right 1

/-- The only odd divisors of P_64(8) that are one above a square are 1 and 257. -/
private theorem no_fixed_trace_at_three (p : ℕ) (hp5 : 5 < p) :
    ¬ ((F p 3 : ℕ) : ℤ) ∣ P 64 8 := by
  let qs : List ℕ := [2, 257, 58369, 668417, 119128496033107138561, 943428040040482036224001]
  have hprime : ∀ q ∈ qs, q.Prime := by
    intro q hq
    simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_119128496033107138561 | exact prime_943428040040482036224001 | norm_num
  have htrace : P 64 8 = (qs.prod : ℤ) := by
    let f : ℤ → ℤ := fun x => x ^ 2 - 2
    have eval (k : ℕ) : P (2 ^ k) 8 = f^[k] 8 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        calc
          P (2 ^ (k + 1)) 8 = P 2 (P (2 ^ k) 8) := by rw [pow_succ', compose_P]
          _ = f (P (2 ^ k) 8) := by
            change P (2 ^ k) 8 * P (2 ^ k) 8 - 2 = P (2 ^ k) 8 ^ 2 - 2
            rw [sq]
          _ = f^[k + 1] 8 := by rw [ih, Function.iterate_succ_apply']
    exact (eval 6).trans (by decide : f^[6] 8 = (qs.prod : ℤ))
  have hcert : (divisorProducts qs).all (fun d => decide (257 < d → d % 2 = 1 →
      ¬ (squareSuccessorResidue 83 d ∧ squareSuccessorResidue 67 d ∧ squareSuccessorResidue 17 d))) := by decide
  intro hd
  rw [htrace, Int.natCast_dvd_natCast] at hd
  have hm := mem_divisorProducts qs hprime (F p 3) hd
  have hno := of_decide_eq_true ((List.all_eq_true.mp hcert) _ hm)
  have hlarge : 257 < F p 3 := by
    have := Nat.pow_le_pow_left (by omega : 12 ≤ 2 * p) 8
    change 257 < (2 * p) ^ 8 + 1
    omega
  have hodd : F p 3 % 2 = 1 := by
    norm_num [F, mul_pow, Nat.add_mod, Nat.mul_mod]
  apply hno hlarge hodd
  have heq : F p 3 = ((2 * p) ^ 4) ^ 2 + 1 := by norm_num [F, ← pow_mul]
  rw [heq]
  exact ⟨squareSuccessorResidue_true _ _ (by decide), squareSuccessorResidue_true _ _ (by decide),
    squareSuccessorResidue_true _ _ (by decide)⟩

/-- A prime factor detecting the first zero supplies the full 2-part and
the current p-part of the order. -/
private theorem witness_factor {p s j N : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hs : 0 < s) (hN : N = ((2 * p) ^ s) ^ 4 + 1)
    (hz : (N : ℤ) ∣ P (2 ^ (4 * s - 2) * p ^ (j + 1)) 8)
    (hold : ¬ (N : ℤ) ∣ P (2 ^ (4 * s - 2) * p ^ j) 8) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ (2 ^ (4 * s) * p ^ (j + 1) ∣ q - 1) ∧
      ¬ (q : ℤ) ∣ P (2 ^ (4 * s - 2) * p ^ j) 8 := by
  let L := 4 * s - 2
  let t := P (2 ^ L * p ^ j) 8
  change ¬ (N : ℤ) ∣ t at hold
  have hprimebase (r : ℕ) (hr : r ∣ 2 * p) (hr1 : 1 < r) : ¬ r ∣ N := by
    have h := hr.trans ((dvd_pow_self _ hs.ne').trans (dvd_pow_self _ (by decide : 4 ≠ 0)))
    rw [hN, Nat.dvd_add_right h]
    exact fun hd => hr1.not_ge (Nat.le_of_dvd (by decide) hd)
  have hindex : 2 ^ L * p ^ (j + 1) = p * (2 ^ L * p ^ j) := by rw [pow_succ]; ring
  change (N : ℤ) ∣ P (2 ^ L * p ^ (j + 1)) 8 at hz
  rw [hindex, compose_P] at hz
  obtain ⟨q, hq, hqN, hnew, hprev⟩ := separating_prime hp (by omega)
    (hprimebase p (dvd_mul_left _ _) hp.one_lt) hz hold
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  have hq2 : q ≠ 2 := fun h => hprimebase 2 (dvd_mul_right _ _) (by decide) (h ▸ hqN)
  let : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have hqx : q ∣ ((2 * p) ^ s) ^ 4 + 1 := hN ▸ hqN
  change (q : ℤ) ∣ P p (P (2 ^ L * p ^ j) 8) at hnew
  rw [← compose_P, ← hindex] at hnew
  obtain ⟨u, v, huv, hsum⟩ := split_at_zero hq2 hqx hnew
  have hsep := (trace_pair u v huv hsum _).mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hnew)
  have hbefore : u ^ (2 * (2 ^ L * p ^ j)) ≠ -1 := by
    intro h
    apply hprev
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((trace_pair u v huv hsum _).2 h)
  have ho := order_residue (by omega : p ≠ 2) (left_ne_zero_of_mul_eq_one huv) hsep hbefore
  rw [show L + 2 = 4 * s by dsimp [L]; omega] at ho
  exact ⟨q, hq, hqN, ho, hprev⟩

/-- Lower the exponent of p whenever a separating prime would force a
proper factor excluded by the quartic descent. -/
private theorem lower_step {p s j N : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hs : 0 < s) (hsj : s ≤ j + 1) (hN : N = ((2 * p) ^ s) ^ 4 + 1)
    (hc : ¬ N.Prime) (hz : (N : ℤ) ∣ P (2 ^ (4 * s - 2) * p ^ (j + 1)) 8) :
    (N : ℤ) ∣ P (2 ^ (4 * s - 2) * p ^ j) 8 := by
  by_contra hold
  obtain ⟨q, hq, hqN, ho, _⟩ := witness_factor hp hp5 hs hN hz hold
  rw [hN] at hqN
  have hmod : (2 ^ s * p ^ s) * 2 ^ s ∣ q - 1 := by
    rw [show (2 ^ s * p ^ s) * 2 ^ s = 2 ^ (s + s) * p ^ s by rw [pow_add]; ring]
    exact (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (show s + s ≤ 4 * s by omega))
      (Nat.pow_dvd_pow p hsj)).trans ho
  exact hc (hN ▸ prime_of_quartic_factor hp hp5 hs hq hqN hmod)

private theorem shorten {p s N : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hs : 0 < s)
    (hN : N = ((2 * p) ^ s) ^ 4 + 1) (hc : ¬ N.Prime) (j : ℕ) (hj : s - 1 ≤ j) :
    (N : ℤ) ∣ P (2 ^ (4 * s - 2) * p ^ j) 8 →
      (N : ℤ) ∣ P (2 ^ (4 * s - 2) * p ^ (s - 1)) 8 := by
  induction j, hj using Nat.le_induction with
  | base => exact id
  | succ j hj ih => exact fun hz => ih (lower_step hp hp5 hs (by omega) hN hc hz)

private theorem trace_dvd_later {p L i j : ℕ} (hp : Odd p) (hij : i ≤ j) :
    P (2 ^ L * p ^ i) 8 ∣ P (2 ^ L * p ^ j) 8 := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    rw [show 2 ^ L * p ^ (j + 1) = p * (2 ^ L * p ^ j) by rw [pow_succ]; ring,
      compose_P p (2 ^ L * p ^ j)]
    apply ih.trans
    obtain ⟨m, hm⟩ := hp
    obtain ⟨_, b, _, hb⟩ := low_terms (P (2 ^ L * p ^ j) 8) m
    rw [← hm] at hb
    exact ⟨_, hb⟩

private theorem exponent_quarters {n : ℕ} (hn : 2 ≤ n) : 2 ^ n = 4 * 2 ^ (n - 2) := calc
  2 ^ n = 2 ^ ((n - 2) + 2) := by congr 1; omega
  _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; ring

/-- The full trace vanishes exactly for primes and for moduli dividing the shorter trace. -/
theorem full_trace_iff (p n : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hn : 2 ≤ n) :
    (F p n : ℤ) ∣ S p (2 ^ n - 2) ↔ (F p n).Prime ∨
      (F p n : ℤ) ∣ P (2 ^ (2 ^ n - 2) * p ^ (2 ^ (n - 2) - 1)) 8 := by
  let s := 2 ^ (n - 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hb : 2 ^ n = 4 * s := exponent_quarters hn
  have hN : F p n = ((2 * p) ^ s) ^ 4 + 1 := by
    rw [F, hb, ← pow_mul, Nat.mul_comm s 4]
  let e := 2 ^ (4 * s - 2) * p ^ (4 * s)
  have hpow : 2 ^ (4 * s) = 2 ^ (4 * s - 2) * 2 ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have he : F p n = 4 * e + 1 := by
    dsimp [F, e]
    rw [hb, mul_pow, hpow]
    ring
  have hterm : S p (2 ^ n - 2) = P e 8 := by
    rw [term_index, hb, mul_pow]
    congr 1
    calc
      _ = 2 ^ (4 * s - 2) * (p ^ (4 * s - 2) * p ^ 2) := by ring
      _ = e := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hterm]
  constructor
  · intro hz
    by_cases hq : (F p n).Prime
    · exact Or.inl hq
    · right
      rw [hb]
      exact shorten hp hp5 hs hN hq (4 * s) (by omega) hz
  · rintro (hq | hz)
    · let : Fact (F p n).Prime := ⟨hq⟩
      obtain ⟨u, v, huv, hsum, hu⟩ := prime_euler hp hp5 hs hN he hq
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((trace_pair u v huv hsum e).mpr hu)
    · rw [hb] at hz
      exact hz.trans (trace_dvd_later (hp.odd_of_ne_two (by omega))
        (show s - 1 ≤ 4 * s by omega))

/-- The original primality criterion holds unconditionally at n = 2. -/
theorem prime_iff_at_two (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    (F p 2).Prime ↔ (F p 2 : ℤ) ∣ S p (2 ^ 2 - 2) := by
  rw [full_trace_iff p 2 hp hp5 (by decide)]
  refine ⟨Or.inl, fun h => h.resolve_right ?_⟩
  intro hshort
  have hd : (F p 2 : ℤ) ∣ 3842 := by simpa [P] using hshort
  have hu := Int.le_of_dvd (by decide : (0 : ℤ) < 3842) hd
  have hl := Nat.pow_le_pow_left (by omega : 12 ≤ 2 * p) 4
  change ((2 * p) ^ 4 + 1 : ℕ) ≤ (3842 : ℤ) at hu
  omega

/-- Either the initial trace vanishes or two successive p-power indices
first distinguish divisibility by the modulus. -/
private theorem first_zero {p L N j : ℕ} (hz : (N : ℤ) ∣ P (2 ^ L * p ^ j) 8) :
    (N : ℤ) ∣ P (2 ^ L) 8 ∨ ∃ k < j,
      ¬ (N : ℤ) ∣ P (2 ^ L * p ^ k) 8 ∧
        (N : ℤ) ∣ P (2 ^ L * p ^ (k + 1)) 8 := by
  induction j with
  | zero => exact Or.inl (by simpa using hz)
  | succ j ih =>
    by_cases hprev : (N : ℤ) ∣ P (2 ^ L * p ^ j) 8
    · rcases ih hprev with h | ⟨k, hkj, hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, hk⟩
    · exact Or.inr ⟨j, by omega, hprev, hz⟩

/-- For fixed n the zero p-exponent branch only involves divisors of one
explicit integer independent of p. -/
def H1 : Prop := ∀ p n : ℕ, p.Prime → 5 < p → 4 ≤ n →
  (F p n : ℤ) ∣ P (2 ^ (2 ^ n - 2)) 8 → (F p n).Prime

/-- In the positive p-exponent branch a prime divisor detects the first
vanishing and is 1 modulo both full prime powers in its order. -/
def H2 : Prop := ∀ p n j q : ℕ, p.Prime → 5 < p → 3 ≤ n →
  0 < j → j < 2 ^ (n - 2) → q.Prime → q ∣ F p n → 2 ^ (2 ^ n) * p ^ j ∣ q - 1 →
  (¬ (q : ℤ) ∣ P (2 ^ (2 ^ n - 2) * p ^ (j - 1)) 8) →
  (F p n : ℤ) ∣ P (2 ^ (2 ^ n - 2) * p ^ j) 8 → q = F p n

theorem main : H1 → H2 → type_of% @OMA.S_mo_173036.main := by
  intro h₁ h₂ p n hp hp5 hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact prime_iff_at_two p hp hp5
  rw [full_trace_iff p n hp hp5 hn]
  refine ⟨Or.inl, fun h => h.elim id ?_⟩
  intro hz
  rcases first_zero hz with hzero | ⟨k, hk, hprev, hnew⟩
  · by_cases hn3 : n = 3
    · subst n
      exact (no_fixed_trace_at_three p hp5 hzero).elim
    · exact h₁ p n hp hp5 (by omega) hzero
  let s := 2 ^ (n - 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hb : 2 ^ n = 4 * s := exponent_quarters hn
  have hN : F p n = ((2 * p) ^ s) ^ 4 + 1 := by
    rw [F, hb, ← pow_mul, Nat.mul_comm s 4]
  obtain ⟨q, hq, hd, ho, hqprev⟩ := witness_factor hp hp5 hs hN (hb ▸ hnew) (hb ▸ hprev)
  have heq := h₂ p n (k + 1) q hp hp5 hlt (by omega) (by omega) hq hd (hb ▸ ho)
    (by simpa only [Nat.add_sub_cancel, hb] using hqprev) hnew
  exact heq ▸ hq

end OMA.R_mo_173036_R1
