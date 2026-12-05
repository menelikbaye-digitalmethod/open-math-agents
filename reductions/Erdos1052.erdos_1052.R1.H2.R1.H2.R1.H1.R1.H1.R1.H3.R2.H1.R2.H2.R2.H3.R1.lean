import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2

/-!
The common weight bound excludes 3 and 13 from the binary exponent.
When the half-order is 1984, 7937 and a 35-digit prime must repeat.
Together with the companion Fermat prime, the former limits the
repeated support to eleven primes. Two further binary exponent
divisors, 23 and 55, are excluded by forced support and weight bounds.
Three of the repeated odd prime-power exponents have checked modular
restrictions.

The 35-digit seed factor is the one used in #55901. Its primality
and the finite divisibility and weight comparisons are checked below.
The modular exponentiation method follows @DPS0340's neighboring reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 (prime_67280421310721)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem zmod_pow_foldl {m b : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (b : ZMod m) ^ e = (acc : ZMod m) →
    (b : ZMod m) ^ (bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x bit => if bit then (x * x % m) * (b % m) % m else x * x % m) acc : ℕ) :
        ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * (b % m) % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

private theorem zmod_pow_chunk {p a e1 r1 e2 r2 : ℕ} (bits : List Bool)
    (h : (a : ZMod p) ^ e1 = (r1 : ZMod p))
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e1 = e2)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) r1 = r2) :
    (a : ZMod p) ^ e2 = (r2 : ZMod p) := by
  have h' := zmod_pow_foldl (m := p) (b := a) bits r1 e1 h
  rwa [he, hr] at h'

private theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  have h := zmod_pow_foldl (m := p) (b := a) bits 1 0 (by simp)
  rw [he, hr, Nat.cast_one] at h
  exact h

private theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (b := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr

private theorem dvd_pow_add_one_bits {p b a : ℕ} (hp : 1 < p) (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = a)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (b % p) % p else x * x % p) 1 = p - 1) :
    p ∣ b ^ a + 1 := by
  have h := zmod_pow_foldl (m := p) (b := b) bits 1 0 (by simp)
  rw [he, hr] at h
  have h0 : ((b ^ a + 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, h]
    have h1 : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
      have : p - 1 + 1 = p := by omega
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) this
    rw [h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp h0

private theorem component_dvd {n b q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ b ^ n.factorization b + 1) : q ∣ n := by
  have hm : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hbn, h.2.ne'⟩
  have ht : q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact (by simpa [Nat.add_comm] using hd : q ∣ 1 + b ^ n.factorization b).trans
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm)
  exact (hq.dvd_mul.mp ht).resolve_left
    (fun hd2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))

private theorem lift_odd_dvd {b d e q : ℕ} (hr : e % (2 * d) = d) (hq : q ∣ b ^ d + 1) :
    q ∣ b ^ e + 1 := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hr] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1
    (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hq.trans ht

private theorem mod_mul_two_pow {e k d : ℕ} (hk : ∃ r, k = 2 ^ r) (hm : e % (2 * k) = k)
    (hd_odd : d % 2 = 1) (hd : d ∣ e) : e % (2 * (k * d)) = k * d := by
  obtain ⟨r, rfl⟩ := hk
  obtain ⟨m, rfl⟩ := hd
  have hkp : 2 ^ r ∣ m := by
    have hdm : 2 ^ r ∣ d * m := by
      have h2 := Nat.div_add_mod (d * m) (2 * 2 ^ r)
      rw [hm] at h2
      exact ⟨2 * ((d * m) / (2 * 2 ^ r)) + 1, by linarith⟩
    have hcop : Nat.Coprime (2 ^ r) d :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left r
    exact hcop.dvd_of_dvd_mul_left hdm
  obtain ⟨t, rfl⟩ := hkp
  have htodd : t % 2 = 1 := by
    by_contra hte
    have ht2 : 2 ∣ t := by omega
    obtain ⟨u, rfl⟩ := ht2
    have hrew : d * (2 ^ r * (2 * u)) = 2 * 2 ^ r * (d * u) := by ring
    rw [hrew, Nat.mul_mod_right] at hm
    have : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    omega
  obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
  have hrew : d * (2 ^ r * (2 * u + 1)) = 2 * (2 ^ r * d) * u + 2 ^ r * d := by ring
  rw [hrew, Nat.mul_add_mod]
  have hpos : 0 < 2 ^ r * d := Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (by omega)
  exact Nat.mod_eq_of_lt (by omega)

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem no_repeated_small_supplier {n b q c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (hb : b.Prime) (hb2 : b ≠ 2) (hbd : b ∣ n) (hbmin : b < 128)
    (hq : q.Prime) (hqd : q ∣ n) (hqb : q ≠ b)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcmin : c < 128)
    (hsrc : c ∣ b + 1) (hdup : c ∣ q ^ n.factorization q + 1) : False := by
  let f := fun x : ℕ => 1 + x ^ n.factorization x
  have hbout : b ∉ S := fun hh => (not_le_of_gt hbmin) (hmin _ hh)
  have he := simple_factorization hn.2.ne' hS hb hb2 hbd hbout
  have hbmem := Nat.mem_primeFactors.mpr ⟨hb, hbd, hn.2.ne'⟩
  have hqmem := Finset.mem_erase.mpr ⟨hqb, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩⟩
  have hfirst : c ∣ f b := by simpa [f, he, add_comm] using hsrc
  have hsecond : c ∣ ∏ x ∈ n.primeFactors.erase b, f x :=
    (by simpa only [f, add_comm] using hdup : c ∣ f q).trans (Finset.dvd_prod_of_mem f hqmem)
  have hsq : c ^ 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f hbmem]
    simpa [pow_two] using mul_dvd_mul hfirst hsecond
  have hcop : (c ^ 2).Coprime 2 :=
    (hc.coprime_iff_not_dvd.mpr
      (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))).pow_left 2
  have hcn : c ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  exact (not_le_of_gt hcmin) (hmin _ ((hS c).mpr ⟨hc, hc2, hcn⟩))

private theorem seed_two_dvd {n : ℕ} (ha : 0 < padicValNat 2 n) : 2 ∣ n := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_def n Nat.prime_two]
  exact ha.ne'

private theorem member_after_excluding_simple {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hno : n.factorization q ≠ 1) : q ∈ S := by
  by_contra h
  exact hno (simple_factorization hn hS hq hq2 hd h)

private theorem charge_repeats {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n) (hpc : p % 3 = 2) : p ∈ S := by
  by_contra hpout
  have h5out : 5 ∉ S := fun h => (by decide : ¬128 ≤ (5 : ℕ)) (hmin 5 h)
  have h5e := simple_factorization hn.2.ne' hS (by norm_num : Nat.Prime 5)
    (by decide) h5 h5out
  have hpe := simple_factorization hn.2.ne' hS hp hp2 hpn hpout
  have h5prime : Nat.Prime 5 := by norm_num
  have h5mem := Nat.mem_primeFactors.mpr ⟨h5prime, h5, hn.2.ne'⟩
  have hpmem := Finset.mem_erase.mpr ⟨hp5, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩
  let f := fun q : ℕ => 1 + q^n.factorization q
  have h5src : 3 ∣ f 5 := by simp only [f, h5e, pow_one]; decide
  have hpsrc : 3 ∣ f p := by
    simp only [f, hpe, pow_one]
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hd : 3 ∣ ∏ q ∈ n.primeFactors.erase 5, f q :=
    hpsrc.trans (Finset.dvd_prod_of_mem f hpmem)
  have hrep : 3^2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f h5mem]
    simpa [pow_two] using mul_dvd_mul h5src hd
  have h3 := (by decide : (3^2 : ℕ).Coprime 2).dvd_of_dvd_mul_left hrep
  exact (by decide : ¬128 ≤ (3 : ℕ)) (hmin 3 ((hS 3).mpr ⟨by norm_num, by decide, h3⟩))

private def bitsOf (e width : ℕ) : List Bool :=
  (List.range width).reverse.map (fun j => e.testBit j)

private def modCheck (p g e width : ℕ) : ℕ :=
  (bitsOf e width).foldl
    (fun x bit => if bit then (x * x % p) * (g % p) % p else x * x % p) 1

private theorem check_power_one {p g e : ℕ} (width : ℕ)
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = 1) : (g : ZMod p)^e = 1 := by
  simpa using zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr

private theorem check_power_ne_one {p g e : ℕ} (width : ℕ) {r : ℕ}
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = r) (hn : r % p ≠ 1 % p) : (g : ZMod p)^e ≠ 1 := by
  rw [zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr]
  exact zmod_ne_one hn

private def Repeats (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n

private def SmallAllowed (n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783

private def weight (S : Finset ℕ) (p : ℕ) : ℚ :=
  ((p : ℚ)+1) / ((p : ℚ)-2-(S.card : ℚ))

private theorem weight_den {S : Finset ℕ} {p : ℕ} (hp : S.card+3 ≤ p) :
    0 < (p : ℚ)-2-(S.card : ℚ) := by
  have h : (S.card : ℚ)+3 ≤ p := by exact_mod_cast hp
  linarith

private theorem one_le_weight {S : Finset ℕ} {p : ℕ} (hp : S.card+3 ≤ p) : 1 ≤ weight S p :=
  (le_div_iff₀ (weight_den hp)).mpr (by linarith [Nat.cast_nonneg (α := ℚ) S.card])

private theorem seed_member {n d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hres : padicValNat 2 n % (2*d) = d)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^d+1) : p ∣ n := by
  apply component_dvd hn Nat.prime_two (seed_two_dvd ha) hp hp2
  rw [Nat.factorization_def n Nat.prime_two]
  exact lift_odd_dvd hres hd

private theorem next_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (he : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) : q ∣ n := by
  exact component_dvd hn hp hpn hq hq2 (by simpa [he] using hd)

private theorem repeat_from_forbidden {n p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) (hban : ¬q ∣ n) : p ∈ S := by
  refine member_after_excluding_simple hn.2.ne' hS hp hp2 hpn ?_
  intro he
  exact hban (next_prime hn hp hpn he hq hq2 hd)

private theorem subset_weight {S T : Finset ℕ} {k : ℕ} (hsub : T ⊆ S) (hk : k ≤ S.card)
    (hdom : ∀ p ∈ S, S.card+3 ≤ p) (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) :
    ∏ p ∈ T, ((p : ℚ)+1)/((p : ℚ)-2-(k : ℚ)) ≤ 2101 / 2097 := by
  have hK : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  calc
    _ ≤ ∏ p ∈ T, weight S p := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpos := weight_den (hdom p (hsub hp))
        exact div_nonneg (by positivity) (by linarith)
      · intro p hp
        exact div_le_div_of_nonneg_left (by positivity) (weight_den (hdom p (hsub hp))) (by linarith)
    _ ≤ ∏ p ∈ S, weight S p := Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp => zero_le_one.trans (one_le_weight (hdom p (hsub hp))))
      (fun p hp _ => one_le_weight (hdom p hp))
    _ ≤ _ := hcap

private def powerWidth (e : ℕ) : ℕ := e.log2 + 1

private abbrev represents (e : ℕ) : Prop :=
  (bitsOf e (powerWidth e)).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e

private theorem lucas_table (n g : ℕ) (rows : List (ℕ × ℕ))
    (hfull : represents (n-1) ∧ modCheck n g (n-1) (powerWidth (n-1)) = 1)
    (hfac : (rows.map (fun r => r.1 ^ r.2)).prod = n-1)
    (hrows : ∀ r ∈ rows,
      let e := (n-1)/r.1
      represents e ∧ modCheck n g e (powerWidth e) % n ≠ 1 % n)
    (hprime : ∀ q ∈ rows.map Prod.fst, q.Prime) : n.Prime := by
  apply lucas_primality n (g : ZMod n)
  · exact check_power_one (powerWidth (n-1)) hfull.1 hfull.2
  · intro p hp hd
    rw [←hfac] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    obtain ⟨⟨q,k⟩,hq,rfl⟩ := List.mem_map.mp hx
    have hqPrime := hprime q (List.mem_map.mpr ⟨(q,k),hq,rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp (hp.dvd_of_dvd_pow hpx)
    subst p
    have htest := hrows (q,k) hq
    exact check_power_ne_one (powerWidth ((n-1)/q)) htest.1 rfl htest.2

private theorem prime_7937 : Nat.Prime 7937 := by
  refine lucas_table 7937 3 [(2,8), (31,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1061 : Nat.Prime 1061 := by
  refine lucas_table 1061 2 [(2,2), (5,1), (53,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6367 : Nat.Prime 6367 := by
  refine lucas_table 6367 3 [(2,1), (3,1), (1061,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1061

private theorem prime_229213 : Nat.Prime 229213 := by
  refine lucas_table 229213 2 [(2,2), (3,2), (6367,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_6367

private theorem prime_44008897 : Nat.Prime 44008897 := by
  refine lucas_table 44008897 15 [(2,6), (3,1), (229213,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_229213

private theorem prime_37019 : Nat.Prime 37019 := by
  refine lucas_table 37019 2 [(2,1), (83,1), (223,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6441307 : Nat.Prime 6441307 := by
  refine lucas_table 6441307 2 [(2,1), (3,1), (29,1), (37019,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_37019

private theorem prime_1367 : Nat.Prime 1367 := by
  refine lucas_table 1367 5 [(2,1), (683,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_106627 : Nat.Prime 106627 := by
  refine lucas_table 106627 2 [(2,1), (3,1), (13,1), (1367,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1367

private theorem prime_9383177 : Nat.Prime 9383177 := by
  refine lucas_table 9383177 5 [(2,3), (11,1), (106627,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_106627

private theorem prime_2533457791 : Nat.Prime 2533457791 := by
  refine lucas_table 2533457791 3 [(2,1), (3,3), (5,1), (9383177,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_9383177

set_option maxRecDepth 8192 in
private theorem prime_10346106141738378659 : Nat.Prime 10346106141738378659 := by
  refine lucas_table 10346106141738378659 2 [(2,1), (317,1), (6441307,1), (2533457791,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_6441307
  · exact prime_2533457791

set_option maxRecDepth 8192 in
private theorem prime_20692212283476757319 : Nat.Prime 20692212283476757319 := by
  refine lucas_table 20692212283476757319 7 [(2,1), (10346106141738378659,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_10346106141738378659

set_option maxRecDepth 8192 in
private theorem prime_12336233736216589035035405211169537 : Nat.Prime 12336233736216589035035405211169537 := by
  refine lucas_table 12336233736216589035035405211169537 5 [(2,8), (3,1), (31,1), (569,1), (44008897,1), (20692212283476757319,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_44008897
  · exact prime_20692212283476757319

private theorem prime_274177 : Nat.Prime 274177 := by
  refine lucas_table 274177 5 [(2,8), (3,2), (7,1), (17,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_137089 : Nat.Prime 137089 := by
  refine lucas_table 137089 11 [(2,7), (3,2), (7,1), (17,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3329 : Nat.Prime 3329 := by
  refine lucas_table 3329 3 [(2,8), (13,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_11777 : Nat.Prime 11777 := by
  refine lucas_table 11777 3 [(2,9), (23,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_264961 : Nat.Prime 264961 := by
  refine lucas_table 264961 39 [(2,8), (3,2), (5,1), (23,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_14081 : Nat.Prime 14081 := by
  refine lucas_table 14081 3 [(2,8), (5,1), (11,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_286721 : Nat.Prime 286721 := by
  refine lucas_table 286721 11 [(2,13), (5,1), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4829441 : Nat.Prime 4829441 := by
  refine lucas_table 4829441 3 [(2,8), (5,1), (7,3), (11,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1409 : Nat.Prime 1409 := by
  refine lucas_table 1409 3 [(2,7), (11,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_2801 : Nat.Prime 2801 := by
  refine lucas_table 2801 3 [(2,4), (5,2), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem banned_component {n b q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : SmallAllowed n) (hb : b.Prime) (hbn : b ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqSmall : q < 1899) (hban : ¬ (q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783))
    (hpow : q ∣ b^d+1) : n.factorization b % (2*d) ≠ d := by
  intro he
  exact hban (hsmall q hq (component_dvd hn hb hbn hq hq2 (lift_odd_dvd he hpow)) hqSmall)

private theorem seed_by_three {n d p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : Repeats n S) (hmin : ∀ p ∈ S, 128 ≤ p) (h5 : 5 ∣ n)
    (ha : 0 < padicValNat 2 n) (hres : padicValNat 2 n % (2*d) = d)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hd : p ∣ 2^d+1) (hc : p%3=2) :
    p ∈ S :=
  charge_repeats hn hS hmin h5 hp hp2 hp5 (seed_member hn ha hres hp hp2 hd) hc

private theorem seed_by_banned {n d p q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : Repeats n S) (hsmall : SmallAllowed n) (ha : 0 < padicValNat 2 n)
    (hres : padicValNat 2 n % (2*d) = d)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^d+1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqSmall : q < 1899) (hban : ¬ (q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783))
    (hsrc : q ∣ p+1) : p ∈ S :=
  repeat_from_forbidden hn hS hp hp2 (seed_member hn ha hres hp hp2 hd)
    hq hq2 hsrc (fun hqn => hban (hsmall q hq hqn hqSmall))

private theorem index_residue {a d t : ℕ} (ha : a = 64*d*(2*t+1)) (hd : d%2=1) :
    a % 128 = 64 := by
  have hk : (d*(2*t+1))%2 = 1 := by rw [Nat.mul_mod, hd]; omega
  have hh : a = 64*(d*(2*t+1)) := by rw [ha, Nat.mul_assoc]
  omega

private theorem half_index_residue {a t : ℕ} (h : a = 1984*(2*t+1)) :
    a % 3968 = 1984 := by omega

private theorem residue_r {e : ℕ} (h1 : e%2 ≠ 1) (h2 : e%4 ≠ 2)
    (h4 : e%8 ≠ 4) (h16 : e%32 ≠ 16) (h32 : e%64 ≠ 32) (h64 : e%128 ≠ 64) :
    e%16 = 8 ∨ 128 ∣ e := by omega

private theorem residue_q {e : ℕ} (h1 : e%2 ≠ 1) (h2 : e%4 ≠ 2)
    (h8 : e%16 ≠ 8) (h16 : e%32 ≠ 16) (h32 : e%64 ≠ 32) :
    e%8 = 4 ∨ 64 ∣ e := by omega

private theorem residue_f {e : ℕ} (h1 : e%2 ≠ 1) (h2 : e%4 ≠ 2)
    (h4 : e%8 ≠ 4) (h16 : e%32 ≠ 16) (h64 : e%128 ≠ 64) :
    e%16 = 8 ∨ e%64 = 32 ∨ 128 ∣ e := by omega

private theorem pos_of_residue {a : ℕ} (h : a%128=64) : 0<a := by omega

set_option maxHeartbeats 550000 in
private theorem exclude_small_index_factors {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hsize : 5 ≤ S.card)
    (hmod : padicValNat 2 n % 128 = 64) :
    ¬3 ∣ padicValNat 2 n ∧ ¬13 ∣ padicValNat 2 n := by
  have ha := pos_of_residue hmod
  have hmin128 : ∀ p ∈ S, 128 ≤ p := fun p hp => (hmin p hp).1
  have hdom : ∀ p ∈ S, S.card+3 ≤ p := fun p hp => (hmin p hp).2
  refine ⟨?_,?_⟩
  · intro hd
    have hr192 := mod_mul_two_pow (k := 64) (d := 3) ⟨6, by decide⟩ hmod (by decide) hd
    have hp : Nat.Prime 769 := by norm_num
    have hpn := seed_member (d := 192) hn ha hr192 hp (by decide) (dvd_pow_add_one_bits (p := 769) (b := 2) (a := 192) (by decide) (bitsOf 192 8) (by decide +kernel) (by decide +kernel))
    have hpS := member_after_excluding_simple hn.2.ne' hS hp (by decide) hpn (by
      intro he
      have hdup : 5 ∣ 769 ^ n.factorization 769 + 1 := by rw [he, pow_one]; decide
      exact no_repeated_small_supplier hn hS hmin128 (by norm_num : Nat.Prime 19) (by decide) h19
        (by decide) hp hpn (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide) hdup)
    have hbad := subset_weight (Finset.singleton_subset_iff.mpr hpS) hsize hdom hcap
    norm_num at hbad
  · intro hd
    have hr832 := mod_mul_two_pow (k := 64) (d := 13) ⟨6, by decide⟩ hmod (by decide) hd
    have hpS := seed_by_three (d := 832) hn hS hmin128 h5 ha hr832 prime_3329
      (by decide) (by decide) (dvd_pow_add_one_bits (p := 3329) (b := 2) (a := 832) (by decide) (bitsOf 832 10) (by decide +kernel) (by decide +kernel)) (by decide)
    have hbad := subset_weight (Finset.singleton_subset_iff.mpr hpS) hsize hdom hcap
    norm_num at hbad

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 6144 in
private theorem half_order_1984 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) (hsmall : SmallAllowed n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hsize : 5 ≤ S.card)
    (hcompanion : 274177^2 ∣ n ∨ 137089^2 ∣ n) (hF2 : 67280421310721^2 ∣ n)
    (hmod : padicValNat 2 n % 128 = 64) (hres : padicValNat 2 n % 3968 = 1984) :
    S.card ≤ 11 ∧ 7937 ∈ S ∧ 12336233736216589035035405211169537 ∈ S ∧
    ¬23 ∣ padicValNat 2 n ∧ ¬55 ∣ padicValNat 2 n ∧
    (n.factorization 7937 % 16 = 8 ∨ 128 ∣ n.factorization 7937) ∧
    n.factorization 7937 % 80 ≠ 40 ∧ n.factorization 7937 % 112 ≠ 56 ∧
    (n.factorization 12336233736216589035035405211169537 % 8 = 4 ∨ 64 ∣ n.factorization 12336233736216589035035405211169537) ∧
    n.factorization 12336233736216589035035405211169537 % 24 ≠ 12 ∧ n.factorization 12336233736216589035035405211169537 % 56 ≠ 28 ∧
    (n.factorization 67280421310721 % 16 = 8 ∨ n.factorization 67280421310721 % 64 = 32 ∨ 128 ∣ n.factorization 67280421310721) ∧
    n.factorization 67280421310721 % 192 ≠ 96 := by
  have ha := pos_of_residue hmod
  have hmin128 : ∀ p ∈ S, 128 ≤ p := fun p hp => (hmin p hp).1
  have hdom : ∀ p ∈ S, S.card+3 ≤ p := fun p hp => (hmin p hp).2
  have hR := prime_7937
  have hQ := prime_12336233736216589035035405211169537
  have hF := prime_67280421310721
  have hRn := seed_member (d := 1984) hn ha hres hR (by decide) (dvd_pow_add_one_bits (p := 7937) (b := 2) (a := 1984) (by decide) (bitsOf 1984 11) (by decide +kernel) (by decide +kernel))
  have hQn := seed_member (d := 1984) hn ha hres hQ (by decide) (dvd_pow_add_one_bits (p := 12336233736216589035035405211169537) (b := 2) (a := 1984) (by decide) (bitsOf 1984 11) (by decide +kernel) (by decide +kernel))
  have hFn : 67280421310721 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hF2
  have hRS := charge_repeats hn hS hmin128 h5 hR (by decide) (by decide) hRn (by decide)
  have hQS := repeat_from_forbidden hn hS hQ (by decide) hQn
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (fun hh => by
      have bad := hsmall 11 (by norm_num) hh (by decide)
      norm_num at bad)
  have hFS := (hS 67280421310721).mpr ⟨hF,by decide,hF2⟩
  obtain ⟨b,hb,hbval⟩ : ∃ b ∈ S, b = 274177 ∨ b = 137089 := by
    rcases hcompanion with h | h
    · exact ⟨274177, (hS _).mpr ⟨prime_274177,by decide,h⟩, Or.inl rfl⟩
    · exact ⟨137089, (hS _).mpr ⟨prime_137089,by decide,h⟩, Or.inr rfl⟩
  have h11 : S.card ≤ 11 := by
    by_contra h
    have h12 : 12 ≤ S.card := Nat.succ_le_of_lt (lt_of_not_ge h)
    have hs : ({7937,b} : Finset ℕ) ⊆ S :=
      Finset.insert_subset hRS (Finset.singleton_subset_iff.mpr hb)
    have hbad := subset_weight hs h12 hdom hcap
    rcases hbval with rfl | rfl <;> norm_num [Finset.prod_insert] at hbad
  have h23 : ¬23 ∣ padicValNat 2 n := by
    intro hd
    have h1472 := mod_mul_two_pow (k := 64) (d := 23) ⟨6, by decide⟩ hmod (by decide) hd
    have h11777 := seed_by_three (d := 1472) hn hS hmin128 h5 ha h1472 prime_11777
      (by decide) (by decide) (dvd_pow_add_one_bits (p := 11777) (b := 2) (a := 1472) (by decide) (bitsOf 1472 11) (by decide +kernel) (by decide +kernel)) (by decide)
    have h264961 := seed_by_banned (d := 1472) (q := 17) hn hS hsmall ha h1472 prime_264961
      (by decide) (dvd_pow_add_one_bits (p := 264961) (b := 2) (a := 1472) (by decide) (bitsOf 1472 11) (by decide +kernel) (by decide +kernel))
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    let T : Finset ℕ := {7937,12336233736216589035035405211169537,67280421310721,b,11777,264961}
    have hT : T ⊆ S := by simp [T, Finset.insert_subset_iff, hRS,hQS,hFS,hb,h11777,h264961]
    have hc : T.card = 6 := by rcases hbval with rfl | rfl <;> decide +kernel
    have h6 : 6 ≤ S.card := hc ▸ Finset.card_le_card hT
    have hs : ({7937,11777,264961} : Finset ℕ) ⊆ S :=
      Finset.insert_subset hRS (Finset.insert_subset h11777 (Finset.singleton_subset_iff.mpr h264961))
    have hbad := subset_weight hs h6 hdom hcap
    norm_num [Finset.prod_insert] at hbad
  have h55 : ¬55 ∣ padicValNat 2 n := by
    intro hd
    have h3520 := mod_mul_two_pow (k := 64) (d := 55) ⟨6, by decide⟩ hmod (by decide) hd
    have h14081 := seed_by_three (d := 3520) hn hS hmin128 h5 ha h3520 prime_14081
      (by decide) (by decide) (dvd_pow_add_one_bits (p := 14081) (b := 2) (a := 3520) (by decide) (bitsOf 3520 12) (by decide +kernel) (by decide +kernel)) (by decide)
    have h286721 := seed_by_three (d := 3520) hn hS hmin128 h5 ha h3520 prime_286721
      (by decide) (by decide) (dvd_pow_add_one_bits (p := 286721) (b := 2) (a := 3520) (by decide) (bitsOf 3520 12) (by decide +kernel) (by decide +kernel)) (by decide)
    have h4829441 := seed_by_three (d := 3520) hn hS hmin128 h5 ha h3520 prime_4829441
      (by decide) (by decide) (dvd_pow_add_one_bits (p := 4829441) (b := 2) (a := 3520) (by decide) (bitsOf 3520 12) (by decide +kernel) (by decide +kernel)) (by decide)
    let T : Finset ℕ := {7937,12336233736216589035035405211169537,67280421310721,b,14081,286721,4829441}
    have hT : T ⊆ S := by simp [T, Finset.insert_subset_iff, hRS,hQS,hFS,hb,h14081,h286721,h4829441]
    have hc : T.card = 7 := by rcases hbval with rfl | rfl <;> decide +kernel
    have h7 : 7 ≤ S.card := hc ▸ Finset.card_le_card hT
    have hs : ({7937,14081} : Finset ℕ) ⊆ S :=
      Finset.insert_subset hRS (Finset.singleton_subset_iff.mpr h14081)
    have hbad := subset_weight hs h7 hdom hcap
    norm_num [Finset.prod_insert] at hbad
  have hR2 := banned_component (q := 373) (d := 2) hn hsmall hR hRn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 373) (b := 7937) (a := 2) (by decide) (bitsOf 2 2) (by decide +kernel) (by decide +kernel))
  have hR4 := banned_component (q := 17) (d := 4) hn hsmall hR hRn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 17) (b := 7937) (a := 4) (by decide) (bitsOf 4 3) (by decide +kernel) (by decide +kernel))
  have hR16 := banned_component (q := 257) (d := 16) hn hsmall hR hRn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 257) (b := 7937) (a := 16) (by decide) (bitsOf 16 5) (by decide +kernel) (by decide +kernel))
  have hR32 := banned_component (q := 577) (d := 32) hn hsmall hR hRn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 577) (b := 7937) (a := 32) (by decide) (bitsOf 32 6) (by decide +kernel) (by decide +kernel))
  have hR64 := banned_component (q := 1409) (d := 64) hn hsmall hR hRn
    prime_1409 (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 1409) (b := 7937) (a := 64) (by decide) (bitsOf 64 7) (by decide +kernel) (by decide +kernel))
  have hR56 := banned_component (q := 113) (d := 56) hn hsmall hR hRn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 113) (b := 7937) (a := 56) (by decide) (bitsOf 56 6) (by decide +kernel) (by decide +kernel))
  have hQ1 := banned_component (q := 11) (d := 1) hn hsmall hQ hQn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 11) (b := 12336233736216589035035405211169537) (a := 1) (by decide) (bitsOf 1 1) (by decide +kernel) (by decide +kernel))
  have hQ8 := banned_component (q := 17) (d := 8) hn hsmall hQ hQn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 17) (b := 12336233736216589035035405211169537) (a := 8) (by decide) (bitsOf 8 4) (by decide +kernel) (by decide +kernel))
  have hQ16 := banned_component (q := 353) (d := 16) hn hsmall hQ hQn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 353) (b := 12336233736216589035035405211169537) (a := 16) (by decide) (bitsOf 16 5) (by decide +kernel) (by decide +kernel))
  have hQ32 := banned_component (q := 257) (d := 32) hn hsmall hQ hQn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 257) (b := 12336233736216589035035405211169537) (a := 32) (by decide) (bitsOf 32 6) (by decide +kernel) (by decide +kernel))
  have hQ12 := banned_component (q := 193) (d := 12) hn hsmall hQ hQn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 193) (b := 12336233736216589035035405211169537) (a := 12) (by decide) (bitsOf 12 4) (by decide +kernel) (by decide +kernel))
  have hQ28 := banned_component (q := 113) (d := 28) hn hsmall hQ hQn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 113) (b := 12336233736216589035035405211169537) (a := 28) (by decide) (bitsOf 28 5) (by decide +kernel) (by decide +kernel))
  have hF1 := banned_component (q := 109) (d := 1) hn hsmall hF hFn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 109) (b := 67280421310721) (a := 1) (by decide) (bitsOf 1 1) (by decide +kernel) (by decide +kernel))
  have hF2ban := banned_component (q := 13) (d := 2) hn hsmall hF hFn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 13) (b := 67280421310721) (a := 2) (by decide) (bitsOf 2 2) (by decide +kernel) (by decide +kernel))
  have hF4 := banned_component (q := 17) (d := 4) hn hsmall hF hFn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 17) (b := 67280421310721) (a := 4) (by decide) (bitsOf 4 3) (by decide +kernel) (by decide +kernel))
  have hF16 := banned_component (q := 449) (d := 16) hn hsmall hF hFn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 449) (b := 67280421310721) (a := 16) (by decide) (bitsOf 16 5) (by decide +kernel) (by decide +kernel))
  have hF64 := banned_component (q := 257) (d := 64) hn hsmall hF hFn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 257) (b := 67280421310721) (a := 64) (by decide) (bitsOf 64 7) (by decide +kernel) (by decide +kernel))
  have hF96 := banned_component (q := 193) (d := 96) hn hsmall hF hFn
    (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 193) (b := 67280421310721) (a := 96) (by decide) (bitsOf 96 7) (by decide +kernel) (by decide +kernel))
  have hR1 : n.factorization 7937 % 2 ≠ 1 := by
    intro he
    exact no_repeated_small_supplier hn hS hmin128 (by norm_num : Nat.Prime 5) (by decide) h5
      (by decide) hR hRn (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide)
      (by decide) (lift_odd_dvd (d := 1) he (by decide))
  have hR40 : n.factorization 7937 % 80 ≠ 40 := by
    intro he
    have hpn := component_dvd hn hR hRn prime_2801 (by decide)
      (lift_odd_dvd (d := 40) he (dvd_pow_add_one_bits (p := 2801) (b := 7937) (a := 40) (by decide) (bitsOf 40 6) (by decide +kernel) (by decide +kernel)))
    have hp := charge_repeats hn hS hmin128 h5 prime_2801 (by decide) (by decide) hpn (by decide)
    have hs : ({7937,2801} : Finset ℕ) ⊆ S :=
      Finset.insert_subset hRS (Finset.singleton_subset_iff.mpr hp)
    have hbad := subset_weight hs hsize hdom hcap
    norm_num [Finset.prod_insert] at hbad
  have hQ2 : n.factorization 12336233736216589035035405211169537 % 4 ≠ 2 := by
    intro he
    exact no_repeated_small_supplier hn hS hmin128 (by norm_num : Nat.Prime 19) (by decide) h19
      (by decide) hQ hQn (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide)
      (by decide) (lift_odd_dvd (d := 2) he (by decide +kernel))
  exact ⟨h11,hRS,hQS,h23,h55,residue_r hR1 hR2 hR4 hR16 hR32 hR64,hR40,hR56,
    residue_q hQ1 hQ2 hQ8 hQ16 hQ32,hQ12,hQ28,residue_f hF1 hF2ban hF4 hF16 hF64,hF96⟩


def H1 : Prop :=
  ∃ B : ℕ, ∀ n t : ℕ, ∀ S : Finset ℕ,
    padicValNat 2 n = 1984*(2*t+1) →
    Erdos1052.IsUnitaryPerfect n → Repeats n S → 5 ≤ S.card →
    (274177^2∣n ∨ 137089^2∣n) → 67280421310721^2∣n →
    (∀ z∈S, 128≤z ∧ S.card+3≤z) → (∏ z∈S, weight S z) ≤ 2101/2097 →
    2501/2500 < ∏ z∈S, (1+5/(z:ℚ)) → SmallAllowed n →
    (3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧ 31∣n ∧ 223∣n ∧ 991∣n ∧ 1783∣n) →
    ¬3 ∣ padicValNat 2 n → ¬13 ∣ padicValNat 2 n →
    (S.card ≤ 11 ∧ 7937 ∈ S ∧ 12336233736216589035035405211169537 ∈ S ∧
    ¬23 ∣ padicValNat 2 n ∧ ¬55 ∣ padicValNat 2 n ∧
    (n.factorization 7937 % 16 = 8 ∨ 128 ∣ n.factorization 7937) ∧
    n.factorization 7937 % 80 ≠ 40 ∧ n.factorization 7937 % 112 ≠ 56 ∧
    (n.factorization 12336233736216589035035405211169537 % 8 = 4 ∨ 64 ∣ n.factorization 12336233736216589035035405211169537) ∧
    n.factorization 12336233736216589035035405211169537 % 24 ≠ 12 ∧ n.factorization 12336233736216589035035405211169537 % 56 ≠ 28 ∧
    (n.factorization 67280421310721 % 16 = 8 ∨ n.factorization 67280421310721 % 64 = 32 ∨ 128 ∣ n.factorization 67280421310721) ∧
    n.factorization 67280421310721 % 192 ≠ 96) → t ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n d t : ℕ, ∀ S : Finset ℕ, d ∈ ([23, 43, 55, 59, 73, 77, 103, 119, 131, 157, 167, 175, 181, 191, 223, 227, 233, 235, 281, 331, 421, 433, 445, 505, 511, 541, 661, 757, 877, 937] : List ℕ) →
    padicValNat 2 n = 64*d*(2*t+1) →
    Erdos1052.IsUnitaryPerfect n → Repeats n S → 5 ≤ S.card →
    (274177^2∣n ∨ 137089^2∣n) → 67280421310721^2∣n →
    (∀ z∈S, 128≤z ∧ S.card+3≤z) → (∏ z∈S, weight S z) ≤ 2101/2097 →
    2501/2500 < ∏ z∈S, (1+5/(z:ℚ)) → SmallAllowed n →
    (3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧ 31∣n ∧ 223∣n ∧ 991∣n ∧ 1783∣n) →
    S.card ≤ 20 →
    (if d=55 then 10 else if d ∈ ([23,43,119,445] : List ℕ) then 8
        else if d ∈ ([59,77,157,175,223,235,505] : List ℕ) then 6 else 4) ≤ S.card →
    (∃ r∈S, r<250100 ∧ r∣2^(64*d)+1) →
    ¬3 ∣ padicValNat 2 n → ¬13 ∣ padicValNat 2 n → t ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2.H3 := by
  rintro ⟨B1,b1⟩ ⟨B2,b2⟩
  refine ⟨max B1 B2, ?_⟩
  intro n d t S hd ha hn hS h5S h20 hsize hr hcompanion hF2 hmin hcap hthick hsmall hdiv
  have hdodd : d%2=1 :=
    (show ∀ j ∈ ([23, 31, 43, 55, 59, 73, 77, 103, 119, 131, 157, 167, 175, 181, 191, 223, 227, 233, 235, 281, 331, 421, 433, 445, 505, 511, 541, 661, 757, 877, 937] : List ℕ), j%2=1 by decide +kernel) d hd
  have hmod := index_residue ha hdodd
  have h5 := hdiv.2.1
  have h19 := hdiv.2.2.2.1
  obtain ⟨hno3,hno13⟩ := exclude_small_index_factors hn hS hmin hcap h5 h19 h5S hmod
  have hsplit : d = 31 ∨ d ∈ ([23, 43, 55, 59, 73, 77, 103, 119, 131, 157, 167, 175, 181, 191, 223, 227, 233, 235, 281, 331, 421, 433, 445, 505, 511, 541, 661, 757, 877, 937] : List ℕ) :=
    (show ∀ j ∈ ([23, 31, 43, 55, 59, 73, 77, 103, 119, 131, 157, 167, 175, 181, 191, 223, 227, 233, 235, 281, 331, 421, 433, 445, 505, 511, 541, 661, 757, 877, 937] : List ℕ), j = 31 ∨ j ∈ ([23, 43, 55, 59, 73, 77, 103, 119, 131, 157, 167, 175, 181, 191, 223, 227, 233, 235, 281, 331, 421, 433, 445, 505, 511, 541, 661, 757, 877, 937] : List ℕ)
      by decide +kernel) d hd
  rcases hsplit with rfl | hkeep
  · have hres := half_index_residue ha
    have hc := half_order_1984 hn hS hmin hcap hsmall h5 h19 h5S hcompanion hF2 hmod hres
    exact (b1 n t S ha hn hS h5S hcompanion hF2 hmin hcap hthick hsmall hdiv hno3 hno13 hc).trans
      (le_max_left _ _)
  · exact (b2 n d t S hkeep ha hn hS h5S hcompanion hF2 hmin hcap hthick hsmall hdiv
      h20 hsize hr hno3 hno13).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2_H3_R1
