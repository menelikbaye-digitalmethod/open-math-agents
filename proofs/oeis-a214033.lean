import OMAStatements.S_oeis_a214033

/-!
## Primality at the two extreme ranks

The OEIS entries A214031 and A214032 describe the corresponding projective action.
For the alternating recurrence, an even index `2k` is a zero modulo an odd `n`
exactly when the `k`-th power of `(4 + √15)^2` is one modulo `n`.
The minimal rank `n ± 1` would therefore give an order coprime to `n`.
Prime-power lifting and the prime-field bounds then give a smaller order if `n` is composite.
-/

open OMA.S_oeis_a214033
open QuadraticAlgebra

private abbrev Quad (R : Type*) [CommSemiring R] := QuadraticAlgebra R (15 : R) (0 : R)

private def alpha (R : Type*) [CommSemiring R] : Quad R := ⟨4, 1⟩

private def beta (R : Type*) [CommSemiring R] : Quad R := alpha R ^ 2

private def mapQuad {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) : Quad R →+* Quad S where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_ofNat]

private theorem map_alpha {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) : mapQuad f (alpha R) = alpha S := by
  change (⟨f 4, f 1⟩ : Quad S) = ⟨4, 1⟩
  simp [map_ofNat]

private theorem map_beta {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) : mapQuad f (beta R) = beta S := by
  rw [beta, map_pow, map_alpha, beta]

private theorem norm_alpha {R : Type*} [CommRing R] : (alpha R).norm = 1 := by
  norm_num [alpha, QuadraticAlgebra.norm_def]

private theorem unit_alpha {R : Type*} [CommRing R] : IsUnit (alpha R) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨4, -1⟩, ?_⟩
  ext <;> norm_num [alpha, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem even_odd_terms (k : ℕ) :
    U (2 * k) = 2 * (alpha ℕ ^ k).im ∧
    U (2 * k + 1) = (alpha ℕ ^ k).re + 3 * (alpha ℕ ^ k).im := by
  induction k with
  | zero => simp [U, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ k ih =>
    have h₀ : U (2 * k + 2) = 2 * U (2 * k + 1) + U (2 * k) := by
      rw [U]
      simp [Nat.mul_mod_right]
    have h₁ : U (2 * k + 3) = 3 * U (2 * k + 2) + U (2 * k + 1) := by
      rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, U]
      have h : (2 * k + 1) % 2 ≠ 0 := by omega
      simp [h, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 1 = 2 * k + 3 by omega, h₁, h₀, ih.1, ih.2, pow_succ]
    constructor <;> simp [alpha] <;> ring

private theorem odd_term (k : ℕ) : U (2 * k + 1) % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, U, if_neg h]
    have he := (even_odd_terms (k + 1)).1
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, he]
    omega

private theorem even_term_mod (n k : ℕ) :
    (U (2 * k) : ZMod n) = 2 * (alpha (ZMod n) ^ k).im := by
  have h := congrArg QuadraticAlgebra.im (map_pow (mapQuad (Nat.castRingHom (ZMod n))) (alpha ℕ) k)
  rw [map_alpha] at h
  rw [(even_odd_terms k).1, Nat.cast_mul, Nat.cast_ofNat]
  exact congrArg (2 * ·) h

private theorem scalar_iff {R : Type*} [CommRing R] (h₂ : IsUnit (2 : R))
    (z : Quad R) (hz : z.norm = 1) : z.im = 0 ↔ z ^ 2 = 1 := by
  rw [QuadraticAlgebra.norm_def] at hz
  simp only [zero_mul, mul_zero, add_zero] at hz
  constructor
  · intro hi
    ext
    · simpa [pow_two, hi, QuadraticAlgebra.re_one] using (show z.re * z.re = 1 by simpa [hi] using hz)
    · simp [pow_two, hi, QuadraticAlgebra.im_one]
  · intro h
    have hreal := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    simp only [pow_two, re_mul, im_mul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      zero_mul, zero_add, add_zero] at hreal him
    have hy : (2 : R) * (15 * z.im * z.im) = 0 := by linear_combination hreal - hz
    have hy' := h₂.mul_left_cancel (b := 15 * z.im * z.im) (c := 0) (by simpa only [mul_zero] using hy)
    have hx : z.re * z.re = 1 := by simpa [hy'] using hreal
    have hz' : z.re * z.im = 0 := h₂.mul_left_cancel (b := z.re * z.im) (c := 0) (by
      linear_combination him)
    calc
      z.im = (z.re * z.re) * z.im := by rw [hx, one_mul]
      _ = 0 := by rw [mul_assoc, hz', mul_zero]

private theorem beta_pow_iff (n k : ℕ) (hn : n % 2 = 1) :
    beta (ZMod n) ^ k = 1 ↔ n ∣ U (2 * k) := by
  have h₂ : IsUnit (2 : ZMod n) := by
    change IsUnit ((2 : ℕ) : ZMod n)
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    rw [Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
  have hmul (x : ZMod n) : 2 * x = 0 ↔ x = 0 := by
    exact ⟨fun h => h₂.mul_left_cancel (h.trans (mul_zero _).symm), fun h => by rw [h, mul_zero]⟩
  have hnrm : (alpha (ZMod n) ^ k).norm = 1 := by rw [map_pow, norm_alpha, one_pow]
  rw [← ZMod.natCast_eq_zero_iff, even_term_mod, hmul, scalar_iff h₂ _ hnrm]
  rw [beta, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- A power of beta is one modulo n exactly when both coordinates of its difference
from one are divisible by n. -/
private theorem beta_mod_congr (n k : ℕ) :
    beta (ZMod n) ^ k = 1 ↔ (n : Quad ℤ) ∣ beta ℤ ^ k - 1 := by
  have hm : mapQuad (Int.castRingHom (ZMod n)) (beta ℤ ^ k - 1) = beta (ZMod n) ^ k - 1 := by
    simp [map_beta]
  rw [← sub_eq_zero, ← hm, QuadraticAlgebra.ext_iff]
  rw [show (n : Quad ℤ) = algebraMap ℤ (Quad ℤ) (n : ℤ) by simp, algebraMap_dvd_iff]
  change (((beta ℤ ^ k - 1).re : ZMod n) = 0 ∧ ((beta ℤ ^ k - 1).im : ZMod n) = 0) ↔ _
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem lift_beta {p e t : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : beta (ZMod (p ^ e)) ^ t = 1) :
    beta (ZMod (p ^ (e + 1))) ^ (t * p) = 1 := by
  obtain ⟨v, hv⟩ := (beta_mod_congr _ _).mp h
  apply (beta_mod_congr _ _).mpr
  push_cast at hv ⊢
  have hv' : beta ℤ ^ t = 1 + (p : Quad ℤ) ^ e * v := by
    calc
      beta ℤ ^ t = (beta ℤ ^ t - 1) + 1 := by ring
      _ = _ := by rw [hv, add_comm]
  obtain ⟨w, hw⟩ := exists_add_pow_prime_eq (x := (1 : Quad ℤ))
    (y := (p : Quad ℤ) ^ e * v) hp
  rw [pow_mul, hv', hw, one_pow, mul_one, add_assoc, add_sub_cancel_left]
  apply dvd_add
  · rw [mul_pow, ← pow_mul]
    apply dvd_mul_of_dvd_left (pow_dvd_pow _ _) _
    have := hp.two_le
    nlinarith
  · refine ⟨v * w, ?_⟩
    rw [pow_succ]
    ring

private theorem lift_beta_pow {p t : ℕ} (hp : p.Prime) (h : beta (ZMod p) ^ t = 1) (e : ℕ) :
    beta (ZMod (p ^ (e + 1))) ^ (t * p ^ e) = 1 := by
  induction e with
  | zero =>
    rw [show p ^ (0 + 1) = p by simp, pow_zero, mul_one]
    exact h
  | succ e ih => simpa [pow_succ, mul_assoc] using lift_beta hp (by omega : 0 < e + 1) ih

private theorem beta_mono {m n k l : ℕ} (hm : m ∣ n) (hk : k ∣ l)
    (h : beta (ZMod n) ^ k = 1) : beta (ZMod m) ^ l = 1 := by
  obtain ⟨a, rfl⟩ := hk
  rw [pow_mul, ← one_pow a]
  congr 1
  apply (beta_mod_congr _ _).mpr
  have hm' : (m : Quad ℤ) ∣ (n : Quad ℤ) := by
    obtain ⟨a, rfl⟩ := hm
    exact ⟨(a : Quad ℤ), Nat.cast_mul _ _⟩
  exact hm'.trans ((beta_mod_congr _ _).mp h)

private theorem beta_explicit {R : Type*} [CommSemiring R] : beta R = ⟨31, 8⟩ := by
  ext <;> norm_num [beta, alpha, pow_two]

private theorem beta_ramified (p k : ℕ) (h₁₅ : (15 : ZMod p) = 0) :
    beta (ZMod p) ^ k = ⟨1, 8 * (k : ZMod p)⟩ := by
  have h₃₁ : (31 : ZMod p) = 1 := by linear_combination 2 * h₁₅
  induction k with
  | zero => ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ k ih =>
    rw [pow_succ, ih, beta_explicit]
    ext <;> simp [h₁₅, h₃₁, Nat.cast_succ] <;> ring

/-- Frobenius either fixes alpha or sends it to its inverse. In the two cases
beta has an exponent (p-1)/2 or (p+1)/2, respectively. -/
private theorem small_prime_exponent (p : ℕ) (hp : p.Prime) (hpodd : p % 2 = 1)
    (h₁₅ : (15 : ZMod p) ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ 2 * t ≤ p + 1 ∧ beta (ZMod p) ^ t = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let s : Quad (ZMod p) := ⟨0, 1⟩
  let e := (p - 1) / 2
  let a : (ZMod p) := 15 ^ e
  have hpe : p = 2 * e + 1 := by dsimp [e]; omega
  have hs : s ^ 2 = (15 : Quad (ZMod p)) := by
    ext <;> norm_num [s, pow_two]
  have hs' : s ^ p = (algebraMap (ZMod p) (Quad (ZMod p)) a) * s := by
    calc
      s ^ p = (s ^ 2) ^ e * s := by rw [← pow_mul, ← pow_succ, ← hpe]
      _ = _ := by rw [hs]; dsimp [a]; rw [map_pow, map_ofNat]
  have ha : a * a = 1 := by
    dsimp [a]
    rw [← pow_add, show e + e = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h₁₅
  have hap : a = 1 ∨ a = -1 := by
    have hab : (a - 1) * (a + 1) = 0 := by linear_combination ha
    rcases mul_eq_zero.mp hab with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hpcast : (p : Quad (ZMod p)) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (Quad (ZMod p))), ZMod.natCast_self, map_zero]
  have hf : alpha (ZMod p) ^ p = (4 : Quad (ZMod p)) + algebraMap (ZMod p) (Quad (ZMod p)) a * s := by
    have hre : alpha (ZMod p) = (4 : Quad (ZMod p)) + s := by ext <;> norm_num [alpha, s]
    rw [hre, add_pow_prime_eq hp, hpcast, zero_mul, zero_mul, zero_mul, add_zero, hs']
    have h4 := congrArg (algebraMap (ZMod p) (Quad (ZMod p))) (ZMod.pow_card (4 : ZMod p))
    simpa only [map_pow, map_ofNat] using congrArg (· + algebraMap (ZMod p) (Quad (ZMod p)) a * s) h4
  rcases hap with h | h
  · refine ⟨e, by dsimp [e]; have := hp.two_le; omega, by omega, ?_⟩
    have hf' : alpha (ZMod p) ^ p = alpha (ZMod p) := by
      rw [hf, h, map_one, one_mul]; ext <;> norm_num [alpha, s]
    rw [beta, ← pow_mul]
    apply (unit_alpha (R := (ZMod p))).mul_right_cancel
    simpa [← pow_succ, ← hpe] using hf'
  · refine ⟨e + 1, by omega, by omega, ?_⟩
    rw [beta, ← pow_mul, show 2 * (e + 1) = p + 1 by omega, pow_succ, hf, h]
    ext <;> norm_num [alpha, s, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

open scoped BigOperators in
private theorem product_bound (s : Finset ℕ) (t : ℕ → ℕ)
    (h : ∀ p ∈ s, 7 ≤ p ∧ 2 * t p ≤ p + 1) :
    (2 * (∏ p ∈ s, t p) ≤ (∏ p ∈ s, p) + 1) ∧
      (2 ≤ s.card → 2 * (∏ p ∈ s, t p) + 2 ≤ ∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := h p (Finset.mem_insert_self _ _)
    have ih' := (ih (fun q hq => h q (Finset.mem_insert_of_mem hq))).1
    simp only [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hp'.2
    · obtain ⟨q, hq⟩ := hs
      have hq' : 7 ≤ q := (h q (Finset.mem_insert_of_mem hq)).1
      have hprod₀ : 0 < ∏ q ∈ s, q := Finset.prod_pos (fun q hq =>
        lt_of_lt_of_le (by decide : 0 < 7) (h q (Finset.mem_insert_of_mem hq)).1)
      have hprod : 7 ≤ ∏ q ∈ s, q := hq'.trans (Nat.le_of_dvd hprod₀ (Finset.dvd_prod_of_mem id hq))
      have hmul := Nat.mul_le_mul hp'.2 ih'
      have hpL := Nat.mul_le_mul_left p hprod
      have hpR := Nat.mul_le_mul_right (∏ q ∈ s, q) hp'.1
      have hbig : 2 * (t p * ∏ q ∈ s, t q) + 2 ≤ p * ∏ q ∈ s, q := by nlinarith
      exact ⟨by omega, fun _ => hbig⟩

private theorem odd_prime_factor {n p : ℕ} (hn : n % 2 = 1) (hp : p ∣ n) : p % 2 = 1 := by
  by_contra h
  have : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have := Nat.dvd_iff_mod_eq_zero.mp (this.trans hp)
  omega

private theorem no_ramification {n r p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hodd : p % 2 = 1) (hcop : r.Coprime n) (hβ : beta (ZMod n) ^ r = 1) :
    (15 : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro h₁₅
  have h := beta_mono hpn (dvd_refl r) hβ
  rw [beta_ramified p r h₁₅] at h
  have him := congrArg QuadraticAlgebra.im h
  change 8 * (r : ZMod p) = 0 at him
  have hn8 : (8 : ZMod p) ≠ 0 := by
    intro h8
    have hd := (ZMod.natCast_eq_zero_iff 8 p).mp h8
    have h₂ : p ∣ 2 := hp.dvd_of_dvd_pow (n := 3) (by norm_num at hd ⊢; exact hd)
    have := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp h₂
    omega
  have hpr := (ZMod.natCast_eq_zero_iff r p).mp ((mul_eq_zero.mp him).resolve_left hn8)
  exact (hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpn).symm) hpr

open scoped BigOperators in
private theorem small_composite_exponent {n r : ℕ} (hn : 2 ≤ n) (hnc : ¬ n.Prime)
    (hodd : n % 2 = 1) (hcop : r.Coprime n) (hβ : beta (ZMod n) ^ r = 1) :
    ∃ t u : ℕ, 0 < t ∧ 2 * t + 2 ≤ n ∧ r.Coprime u ∧ beta (ZMod n) ^ (t * u) = 1 := by
  classical
  let s := n.primeFactors
  have hp (p : ℕ) (hm : p ∈ s) : p.Prime := (Nat.mem_primeFactors.mp hm).1
  have hd (p : ℕ) (hm : p ∈ s) : p ∣ n := (Nat.mem_primeFactors.mp hm).2.1
  have ho (p : ℕ) (hm : p ∈ s) : p % 2 = 1 := odd_prime_factor hodd (hd p hm)
  have hu (p : ℕ) (hm : p ∈ s) : (15 : ZMod p) ≠ 0 :=
    no_ramification (hp p hm) (hd p hm) (ho p hm) hcop hβ
  have h7 (p : ℕ) (hm : p ∈ s) : 7 ≤ p := by
    have hpos := (hp p hm).two_le
    have hodd' := ho p hm
    by_contra h
    have hcases : p = 3 ∨ p = 5 := by omega
    rcases hcases with rfl | rfl <;> exact hu _ hm (by decide)
  have hl (p : ℕ) (hm : p ∈ s) := small_prime_exponent p (hp p hm) (ho p hm) (hu p hm)
  choose! T hT₀ hT₁ hT₂ using hl
  let t := ∏ p ∈ s, T p
  let u := ∏ p ∈ s, p ^ (n.factorization p - 1)
  refine ⟨t, u, Finset.prod_pos hT₀, ?_, ?_, ?_⟩
  · have hrad : (∏ p ∈ s, p) ∣ n := Nat.prod_primeFactors_dvd n
    have hprod := product_bound s T (fun p hm => ⟨h7 p hm, hT₁ p hm⟩)
    by_cases hc : 2 ≤ s.card
    · exact (hprod.2 hc).trans (Nat.le_of_dvd (by omega) hrad)
    · have hne : s.Nonempty := by
        refine ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
          Nat.minFac_dvd n, by omega⟩⟩
      have hone : s.card = 1 := by have := hne.card_pos; omega
      obtain ⟨p, hp'⟩ := Finset.card_eq_one.mp hone
      have hp_mem : p ∈ s := by rw [hp']; exact Finset.mem_singleton_self p
      have hp7 := h7 p hp_mem
      have hpn : p ∣ n := hd p hp_mem
      have hpr : p ≠ n := fun heq => hnc (heq ▸ hp p hp_mem)
      have hle : 2 * p ≤ n := by
        obtain ⟨a, ha⟩ := hpn
        have h2 : 2 ≤ a := by
          by_contra hat
          have : a = 0 ∨ a = 1 := by omega
          rcases this with rfl | rfl <;> simp_all
        simpa [ha, mul_comm] using Nat.mul_le_mul_left p h2
      have ht := hT₁ p hp_mem
      simpa only [t, hp', Finset.prod_singleton] using (show 2 * T p + 2 ≤ n by omega)
  · exact Nat.coprime_prod_right_iff.mpr (fun p hm =>
      (hcop.coprime_dvd_right (hd p hm)).pow_right _)
  · rw [beta_mod_congr, show (n : Quad ℤ) = algebraMap ℤ (Quad ℤ) (n : ℤ) by simp,
      algebraMap_dvd_iff, Int.natCast_dvd, Int.natCast_dvd]
    constructor <;> apply (Nat.dvd_iff_prime_pow_dvd_dvd _ n).mpr <;> intro p k hprime hpow
    all_goals
      by_cases hk : k = 0
      · simp [hk]
      · have hp_dvd : p ∣ n := by
          simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ k by omega)).trans hpow
        have hp_mem : p ∈ s := Nat.mem_primeFactors.mpr ⟨hprime, hp_dvd, by omega⟩
        have he : 0 < n.factorization p := hprime.factorization_pos_of_dvd (by omega) (hd p hp_mem)
        have hkl := (hprime.pow_dvd_iff_le_factorization (show n ≠ 0 by omega)).mp hpow
        have hlocal := lift_beta_pow hprime (hT₂ p hp_mem) (n.factorization p - 1)
        rw [show n.factorization p - 1 + 1 = n.factorization p by omega] at hlocal
        have hst : T p ∣ t := Finset.dvd_prod_of_mem T hp_mem
        have hsu : p ^ (n.factorization p - 1) ∣ u := Finset.dvd_prod_of_mem _ hp_mem
        have hm := beta_mono (pow_dvd_pow p hkl) (mul_dvd_mul hst hsu) hlocal
        have hdiv := (beta_mod_congr _ _).mp hm
        rw [show ((p ^ k : ℕ) : Quad ℤ) = algebraMap ℤ (Quad ℤ) ((p ^ k : ℕ) : ℤ) by simp,
          algebraMap_dvd_iff, Int.natCast_dvd, Int.natCast_dvd] at hdiv
        first | exact hdiv.1 | exact hdiv.2

theorem OMA.solution : type_of% @OMA.S_oeis_a214033.main := by
  intro n hn ha
  by_contra hnc
  have hn4 : 4 ≤ n := by
    by_contra h
    interval_cases n <;> exact hnc (by decide)
  let S := {k : ℕ | 1 ≤ k ∧ n ∣ U k}
  let k := sInf S
  change k - 1 = n ∨ k - 1 = n - 2 at ha
  have hS : S.Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    simp [k, hempty] at ha
    omega
  have hk : k ∈ S := csInf_mem hS
  obtain ⟨hk₀, hkdiv⟩ : 1 ≤ k ∧ n ∣ U k := hk
  have hsz : k = n + 1 ∨ k = n - 1 := by omega
  have hodd : n % 2 = 1 := by
    by_contra hn'
    have hn2 := Nat.dvd_iff_mod_eq_zero.mpr (show n % 2 = 0 by omega)
    have h := Nat.dvd_iff_mod_eq_zero.mp (hn2.trans hkdiv)
    rw [show k = 2 * (k / 2) + 1 by omega, odd_term] at h
    omega
  let r := k / 2
  have hrk : 2 * r = k := by dsimp [r]; omega
  have hr : 0 < r := by omega
  have hβ := (beta_pow_iff n r hodd).mpr (hrk ▸ hkdiv)
  have hcn : r.Coprime n := by
    have hc : (2 * r).Coprime n := by
      rcases hsz with h | h
      · rw [hrk, h]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      · rw [show n = 2 * r + 1 by omega]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hc.coprime_dvd_left (dvd_mul_left r 2)
  let b := orderOf (beta (ZMod n))
  have hb₀ : 0 < b := (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, hβ⟩).orderOf_pos
  have hbr : b ≤ r := Nat.le_of_dvd hr (orderOf_dvd_of_pow_eq_one hβ)
  have hrb : r ≤ b := by
    have hb := (beta_pow_iff n b hodd).mp (pow_orderOf_eq_one (beta (ZMod n)))
    have hle : k ≤ 2 * b := csInf_le' (show 2 * b ∈ S from ⟨by omega, hb⟩)
    omega
  have hbr' : b = r := le_antisymm hbr hrb
  obtain ⟨t, u, ht, htn, hcu, hex⟩ := small_composite_exponent hn hnc hodd hcn hβ
  have hdiv : b ∣ t * u := orderOf_dvd_of_pow_eq_one hex
  have hle : r ≤ t := Nat.le_of_dvd ht (hcu.dvd_mul_right.mp (hbr' ▸ hdiv))
  omega
