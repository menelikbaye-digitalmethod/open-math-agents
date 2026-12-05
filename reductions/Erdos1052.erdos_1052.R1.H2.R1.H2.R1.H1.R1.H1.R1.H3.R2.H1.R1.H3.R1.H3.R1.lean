import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1

/-!
The half-order 4480 is excluded by the repeated support at half-order 896.
Half-order 6272 forces twelve to fifteen repeated primes and rules out
147 dividing the binary exponent. Half-order 2432 forces at least seven
repeated primes and rules out seven dividing the binary exponent.
The corresponding odd exponents satisfy additional modular restrictions.

New prime candidates are from https://factordb.com/. Lean verifies the
primality, modular divisibility and rational inequalities used here.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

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

theorem charge_repeats {n p : ℕ} {S : Finset ℕ}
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

private theorem weight_num_bound {S : Finset ℕ} (hdom : ∀ p ∈ S, S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) {p : ℕ} (hp : p ∈ S) :
      (p : ℚ)+1 ≤ (2101/2097) * ((p : ℚ)-2-(S.card : ℚ)) := by
  apply (div_le_iff₀ (weight_den (hdom p hp))).mp
  calc
    weight S p ≤ ∏ q ∈ S, weight S q := by
      rw [← Finset.mul_prod_erase S (weight S) hp]
      exact le_mul_of_one_le_right (zero_le_one.trans (one_le_weight (hdom p hp)))
        (Finset.one_le_prod fun q hq => one_le_weight (hdom q (Finset.mem_of_mem_erase hq)))
    _ ≤ _ := hcap

theorem seed_member {n d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hres : padicValNat 2 n % (2*d) = d)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^d+1) : p ∣ n := by
  apply component_dvd hn Nat.prime_two (seed_two_dvd ha) hp hp2
  rw [Nat.factorization_def n Nat.prime_two]
  exact lift_odd_dvd hres hd

private theorem next_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (he : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) : q ∣ n := by
  exact component_dvd hn hp hpn hq hq2 (by simpa [he] using hd)

theorem repeat_from_forbidden {n p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) (hban : ¬q ∣ n) : p ∈ S := by
  refine member_after_excluding_simple hn.2.ne' hS hp hp2 hpn ?_
  intro he
  exact hban (next_prime hn hp hpn he hq hq2 hd)

private theorem card_add_two {S T : Finset ℕ} {k : ℕ} (hsub : T ⊆ S) (hT : T.card = k)
    {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (huT : u ∉ T) (hvT : v ∉ T) (hne : u ≠ v) :
    k+2 ≤ S.card := by
  have hd : u ∉ insert v T := by simp [hne, huT]
  have hcard := Finset.card_le_card (Finset.insert_subset hu (Finset.insert_subset hv hsub))
  rwa [Finset.card_insert_of_notMem hd, Finset.card_insert_of_notMem hvT, hT] at hcard

theorem subset_weight {S T : Finset ℕ} {k : ℕ} (hsub : T ⊆ S) (hk : k ≤ S.card)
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

private theorem prime_1019 : Nat.Prime 1019 := by
  refine lucas_table 1019 2 [(2,1), (509,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1931 : Nat.Prime 1931 := by
  refine lucas_table 1931 2 [(2,1), (5,1), (193,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_34759 : Nat.Prime 34759 := by
  refine lucas_table 34759 6 [(2,1), (3,2), (1931,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1931

private theorem prime_3323 : Nat.Prime 3323 := by
  refine lucas_table 3323 2 [(2,1), (11,1), (151,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2312809 : Nat.Prime 2312809 := by
  refine lucas_table 2312809 13 [(2,3), (3,1), (29,1), (3323,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3323

private theorem prime_1035435153039281 : Nat.Prime 1035435153039281 := by
  refine lucas_table 1035435153039281 3 [(2,4), (5,1), (7,1), (23,1), (34759,1), (2312809,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_34759
  · exact prime_2312809

set_option maxRecDepth 8192 in
private theorem prime_44314553679775148239 : Nat.Prime 44314553679775148239 := by
  refine lucas_table 44314553679775148239 3 [(2,1), (3,1), (7,1), (1019,1), (1035435153039281,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1019
  · exact prime_1035435153039281

set_option maxRecDepth 8192 in
private theorem prime_256315378483819457414377 : Nat.Prime 256315378483819457414377 := by
  refine lucas_table 256315378483819457414377 5 [(2,3), (3,1), (241,1), (44314553679775148239,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_44314553679775148239

set_option maxRecDepth 8192 in
private theorem prime_7771646317471635593256655841281 : Nat.Prime 7771646317471635593256655841281 := by
  refine lucas_table 7771646317471635593256655841281 13 [(2,11), (3,2), (5,1), (7,1), (47,1), (256315378483819457414377,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_256315378483819457414377

private theorem prime_1847 : Nat.Prime 1847 := by
  refine lucas_table 1847 5 [(2,1), (13,1), (71,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_55411 : Nat.Prime 55411 := by
  refine lucas_table 55411 2 [(2,1), (3,1), (5,1), (1847,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1847

private theorem prime_914941 : Nat.Prime 914941 := by
  refine lucas_table 914941 6 [(2,2), (3,2), (5,1), (13,1), (17,1), (23,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_21139 : Nat.Prime 21139 := by
  refine lucas_table 21139 2 [(2,1), (3,1), (13,1), (271,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4500779702563 : Nat.Prime 4500779702563 := by
  refine lucas_table 4500779702563 2 [(2,1), (3,2), (11,1), (13,1), (181,1), (457,1), (21139,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_21139

private theorem prime_6163 : Nat.Prime 6163 := by
  refine lucas_table 6163 3 [(2,1), (3,1), (13,1), (79,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7219 : Nat.Prime 7219 := by
  refine lucas_table 7219 2 [(2,1), (3,2), (401,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_35474167 : Nat.Prime 35474167 := by
  refine lucas_table 35474167 3 [(2,1), (3,3), (7,1), (13,1), (7219,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7219

private theorem prime_141896669 : Nat.Prime 141896669 := by
  refine lucas_table 141896669 2 [(2,2), (35474167,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_35474167

set_option maxRecDepth 8192 in
private theorem prime_3592994388016967449 : Nat.Prime 3592994388016967449 := by
  refine lucas_table 3592994388016967449 7 [(2,3), (3,1), (193,1), (887,1), (6163,1), (141896669,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6163
  · exact prime_141896669

set_option maxRecDepth 8192 in
private theorem prime_331192380488114152600457428497953408512758882817 : Nat.Prime 331192380488114152600457428497953408512758882817 := by
  refine lucas_table 331192380488114152600457428497953408512758882817 5 [(2,9), (3,1), (263,1), (55411,1), (914941,1), (4500779702563,1), (3592994388016967449,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_55411
  · exact prime_914941
  · exact prime_4500779702563
  · exact prime_3592994388016967449

private theorem prime_1229 : Nat.Prime 1229 := by
  refine lucas_table 1229 2 [(2,2), (307,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_2459 : Nat.Prime 2459 := by
  refine lucas_table 2459 2 [(2,1), (1229,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_1229

private theorem prime_2689 : Nat.Prime 2689 := by
  refine lucas_table 2689 19 [(2,7), (3,1), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_758299 : Nat.Prime 758299 := by
  refine lucas_table 758299 2 [(2,1), (3,1), (47,1), (2689,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2689

private theorem prime_48919385089 : Nat.Prime 48919385089 := by
  refine lucas_table 48919385089 47 [(2,10), (3,2), (7,1), (758299,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_758299

private theorem prime_1663 : Nat.Prime 1663 := by
  refine lucas_table 1663 3 [(2,1), (3,1), (277,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_635267 : Nat.Prime 635267 := by
  refine lucas_table 635267 2 [(2,1), (191,1), (1663,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1663

set_option maxRecDepth 8192 in
private theorem prime_39257233394241687553 : Nat.Prime 39257233394241687553 := by
  refine lucas_table 39257233394241687553 5 [(2,12), (3,3), (7,1), (13,1), (83,1), (167,1), (443,1), (635267,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_635267

private theorem prime_2129 : Nat.Prime 2129 := by
  refine lucas_table 2129 3 [(2,4), (7,1), (19,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1637 : Nat.Prime 1637 := by
  refine lucas_table 1637 2 [(2,2), (409,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_3192151 : Nat.Prime 3192151 := by
  refine lucas_table 3192151 3 [(2,1), (3,1), (5,2), (13,1), (1637,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1637

private theorem prime_2483493479 : Nat.Prime 2483493479 := by
  refine lucas_table 2483493479 11 [(2,1), (389,1), (3192151,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3192151

private theorem prime_39929 : Nat.Prime 39929 := by
  refine lucas_table 39929 3 [(2,3), (7,1), (23,1), (31,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2707 : Nat.Prime 2707 := by
  refine lucas_table 2707 2 [(2,1), (3,1), (11,1), (41,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1231 : Nat.Prime 1231 := by
  refine lucas_table 1231 3 [(2,1), (3,1), (5,1), (41,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_71399 : Nat.Prime 71399 := by
  refine lucas_table 71399 11 [(2,1), (29,1), (1231,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1231

private theorem prime_142799 : Nat.Prime 142799 := by
  refine lucas_table 142799 13 [(2,1), (71399,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_71399

private theorem prime_3637500363131 : Nat.Prime 3637500363131 := by
  refine lucas_table 3637500363131 2 [(2,1), (5,1), (941,1), (2707,1), (142799,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2707
  · exact prime_142799

set_option maxRecDepth 8192 in
private theorem prime_1452417519994576991 : Nat.Prime 1452417519994576991 := by
  refine lucas_table 1452417519994576991 11 [(2,1), (5,1), (39929,1), (3637500363131,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_39929
  · exact prime_3637500363131

set_option maxRecDepth 8192 in
private theorem prime_11619340159956615929 : Nat.Prime 11619340159956615929 := by
  refine lucas_table 11619340159956615929 3 [(2,3), (1452417519994576991,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_1452417519994576991

set_option maxRecDepth 8192 in
private theorem prime_328516339886958171419482857961643272193 : Nat.Prime 328516339886958171419482857961643272193 := by
  refine lucas_table 328516339886958171419482857961643272193 3 [(2,11), (7,1), (373,1), (2129,1), (2483493479,1), (11619340159956615929,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2129
  · exact prime_2483493479
  · exact prime_11619340159956615929

private theorem prime_8431 : Nat.Prime 8431 := by
  refine lucas_table 8431 3 [(2,1), (3,1), (5,1), (281,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_82981 : Nat.Prime 82981 := by
  refine lucas_table 82981 2 [(2,2), (3,2), (5,1), (461,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1091 : Nat.Prime 1091 := by
  refine lucas_table 1091 2 [(2,1), (5,1), (109,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2686043 : Nat.Prime 2686043 := by
  refine lucas_table 2686043 2 [(2,1), (1091,1), (1231,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · exact prime_1091
  · exact prime_1231

private theorem prime_150418409 : Nat.Prime 150418409 := by
  refine lucas_table 150418409 6 [(2,3), (7,1), (2686043,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2686043

private theorem prime_1087 : Nat.Prime 1087 := by
  refine lucas_table 1087 3 [(2,1), (3,1), (181,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1278859849 : Nat.Prime 1278859849 := by
  refine lucas_table 1278859849 13 [(2,3), (3,1), (7,1), (47,1), (149,1), (1087,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1087

private theorem prime_1129 : Nat.Prime 1129 := by
  refine lucas_table 1129 11 [(2,3), (3,1), (47,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4517 : Nat.Prime 4517 := by
  refine lucas_table 4517 2 [(2,2), (1129,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_1129

private theorem prime_81307 : Nat.Prime 81307 := by
  refine lucas_table 81307 2 [(2,1), (3,2), (4517,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4517

private theorem prime_487843 : Nat.Prime 487843 := by
  refine lucas_table 487843 2 [(2,1), (3,1), (81307,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_81307

private theorem prime_80981939 : Nat.Prime 80981939 := by
  refine lucas_table 80981939 2 [(2,1), (83,1), (487843,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_487843

private theorem prime_6802482877 : Nat.Prime 6802482877 := by
  refine lucas_table 6802482877 5 [(2,2), (3,1), (7,1), (80981939,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_80981939

set_option maxRecDepth 8192 in
private theorem prime_8560231469306820683833 : Nat.Prime 8560231469306820683833 := by
  refine lucas_table 8560231469306820683833 5 [(2,3), (3,1), (41,1), (1278859849,1), (6802482877,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1278859849
  · exact prime_6802482877

set_option maxRecDepth 8192 in
private theorem prime_12914340854285079433782775726161803964147713 : Nat.Prime 12914340854285079433782775726161803964147713 := by
  refine lucas_table 12914340854285079433782775726161803964147713 3 [(2,11), (7,1), (8431,1), (82981,1), (150418409,1), (8560231469306820683833,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_8431
  · exact prime_82981
  · exact prime_150418409
  · exact prime_8560231469306820683833

private theorem prime_764789 : Nat.Prime 764789 := by
  refine lucas_table 764789 3 [(2,2), (19,1), (29,1), (347,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5569 : Nat.Prime 5569 := by
  refine lucas_table 5569 13 [(2,6), (3,1), (29,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_44263 : Nat.Prime 44263 := by
  refine lucas_table 44263 3 [(2,1), (3,2), (2459,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2459

private theorem prime_25761067 : Nat.Prime 25761067 := by
  refine lucas_table 25761067 2 [(2,1), (3,1), (97,1), (44263,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_44263

private theorem prime_103044269 : Nat.Prime 103044269 := by
  refine lucas_table 103044269 2 [(2,2), (25761067,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_25761067

private theorem prime_37095936841 : Nat.Prime 37095936841 := by
  refine lucas_table 37095936841 17 [(2,3), (3,2), (5,1), (103044269,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_103044269

private theorem prime_18149 : Nat.Prime 18149 := by
  refine lucas_table 18149 2 [(2,2), (13,1), (349,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_35837 : Nat.Prime 35837 := by
  refine lucas_table 35837 2 [(2,2), (17,2), (31,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_172662667 : Nat.Prime 172662667 := by
  refine lucas_table 172662667 3 [(2,1), (3,1), (11,1), (73,1), (35837,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_35837

private theorem prime_169217356142683 : Nat.Prime 169217356142683 := by
  refine lucas_table 169217356142683 3 [(2,1), (3,3), (18149,1), (172662667,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_18149
  · exact prime_172662667

set_option maxRecDepth 8192 in
private theorem prime_1398326081033594952090873612281 : Nat.Prime 1398326081033594952090873612281 := by
  refine lucas_table 1398326081033594952090873612281 3 [(2,3), (5,1), (5569,1), (37095936841,1), (169217356142683,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_5569
  · exact prime_37095936841
  · exact prime_169217356142683

set_option maxRecDepth 8192 in
private theorem prime_2796652162067189904181747224563 : Nat.Prime 2796652162067189904181747224563 := by
  refine lucas_table 2796652162067189904181747224563 2 [(2,1), (1398326081033594952090873612281,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_1398326081033594952090873612281

set_option maxRecDepth 8192 in
private theorem prime_77338582801985556033595814340666648061420033 : Nat.Prime 77338582801985556033595814340666648061420033 := by
  refine lucas_table 77338582801985556033595814340666648061420033 5 [(2,9), (3,2), (7,1), (19,1), (59,1), (764789,1), (2796652162067189904181747224563,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_764789
  · exact prime_2796652162067189904181747224563

private theorem prime_1201 : Nat.Prime 1201 := by
  refine lucas_table 1201 11 [(2,4), (3,1), (5,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_192161 : Nat.Prime 192161 := by
  refine lucas_table 192161 3 [(2,5), (5,1), (1201,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1201

private theorem prime_21977 : Nat.Prime 21977 := by
  refine lucas_table 21977 3 [(2,3), (41,1), (67,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1361 : Nat.Prime 1361 := by
  refine lucas_table 1361 3 [(2,4), (5,1), (17,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7921021 : Nat.Prime 7921021 := by
  refine lucas_table 7921021 2 [(2,2), (3,1), (5,1), (97,1), (1361,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1361

private theorem prime_316840841 : Nat.Prime 316840841 := by
  refine lucas_table 316840841 6 [(2,3), (5,1), (7921021,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_7921021

private theorem prime_34852492511 : Nat.Prime 34852492511 := by
  refine lucas_table 34852492511 7 [(2,1), (5,1), (11,1), (316840841,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_316840841

private theorem prime_375317081677981031 : Nat.Prime 375317081677981031 := by
  refine lucas_table 375317081677981031 7 [(2,1), (5,1), (7,2), (21977,1), (34852492511,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_21977
  · exact prime_34852492511

set_option maxRecDepth 8192 in
private theorem prime_8658565074311022385171 : Nat.Prime 8658565074311022385171 := by
  refine lucas_table 8658565074311022385171 2 [(2,1), (3,1), (5,1), (769,1), (375317081677981031,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_375317081677981031

private theorem prime_1753 : Nat.Prime 1753 := by
  refine lucas_table 1753 7 [(2,3), (3,1), (73,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_178807 : Nat.Prime 178807 := by
  refine lucas_table 178807 5 [(2,1), (3,1), (17,1), (1753,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1753

private theorem prime_62224837 : Nat.Prime 62224837 := by
  refine lucas_table 62224837 2 [(2,2), (3,1), (29,1), (178807,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_178807

private theorem prime_1399 : Nat.Prime 1399 := by
  refine lucas_table 1399 13 [(2,1), (3,1), (233,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_647557 : Nat.Prime 647557 := by
  refine lucas_table 647557 6 [(2,2), (3,1), (7,1), (13,1), (593,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1123 : Nat.Prime 1123 := by
  refine lucas_table 1123 2 [(2,1), (3,1), (11,1), (17,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1078081 : Nat.Prime 1078081 := by
  refine lucas_table 1078081 19 [(2,6), (3,1), (5,1), (1123,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1123

private theorem prime_7018307311 : Nat.Prime 7018307311 := by
  refine lucas_table 7018307311 6 [(2,1), (3,1), (5,1), (7,1), (31,1), (1078081,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1078081

private theorem prime_2428334329607 : Nat.Prime 2428334329607 := by
  refine lucas_table 2428334329607 5 [(2,1), (173,1), (7018307311,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_7018307311

set_option maxRecDepth 8192 in
private theorem prime_6507323030553372081125959 : Nat.Prime 6507323030553372081125959 := by
  refine lucas_table 6507323030553372081125959 3 [(2,1), (3,1), (17,1), (29,1), (1399,1), (647557,1), (2428334329607,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1399
  · exact prime_647557
  · exact prime_2428334329607

set_option maxRecDepth 8192 in
private theorem prime_200124615191081898173937731774136911189 : Nat.Prime 200124615191081898173937731774136911189 := by
  refine lucas_table 200124615191081898173937731774136911189 2 [(2,2), (157,1), (787,1), (62224837,1), (6507323030553372081125959,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_62224837
  · exact prime_6507323030553372081125959

set_option maxRecDepth 8192 in
private theorem prime_229129451218312636212271855141890456413162628857895305855807471764733953 : Nat.Prime 229129451218312636212271855141890456413162628857895305855807471764733953 := by
  refine lucas_table 229129451218312636212271855141890456413162628857895305855807471764733953 19 [(2,15), (3,1), (7,1), (192161,1), (8658565074311022385171,1), (200124615191081898173937731774136911189,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_192161
  · exact prime_8658565074311022385171
  · exact prime_200124615191081898173937731774136911189

private theorem prime_17921 : Nat.Prime 17921 := by
  refine lucas_table 17921 3 [(2,9), (5,1), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_18433 : Nat.Prime 18433 := by
  refine lucas_table 18433 5 [(2,11), (3,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_19457 : Nat.Prime 19457 := by
  refine lucas_table 19457 3 [(2,10), (19,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_136193 : Nat.Prime 136193 := by
  refine lucas_table 136193 3 [(2,10), (7,1), (19,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12289 : Nat.Prime 12289 := by
  refine lucas_table 12289 11 [(2,12), (3,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private def support896 : Finset ℕ := {10753, 48919385089, 59649589127497217, 39257233394241687553, 5704689200685129054721, 328516339886958171419482857961643272193, 12914340854285079433782775726161803964147713, 77338582801985556033595814340666648061420033, 229129451218312636212271855141890456413162628857895305855807471764733953}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem half_order_896_restrictions {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) (hsmall : SmallAllowed n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hr : 10753 ∈ S)
    (hF : 59649589127497217 ∈ S) (hF2 : 5704689200685129054721 ∈ S)
    (hres : padicValNat 2 n % 1792 = 896) :
    ({10753, 48919385089, 59649589127497217, 39257233394241687553, 5704689200685129054721, 328516339886958171419482857961643272193, 12914340854285079433782775726161803964147713, 77338582801985556033595814340666648061420033, 229129451218312636212271855141890456413162628857895305855807471764733953} : Finset ℕ) ⊆ S ∧
      9 ≤ S.card ∧ S.card ≤ 17 ∧ ¬5 ∣ padicValNat 2 n ∧ ¬9 ∣ padicValNat 2 n ∧ ¬19 ∣ padicValNat 2 n := by
  have ha : 0 < padicValNat 2 n := by omega
  have hmod : padicValNat 2 n % 256 = 128 := by omega
  have hdom : ∀ p ∈ S, S.card+3 ≤ p := fun p hp => (hmin p hp).2
  have hmin128 : ∀ p ∈ S, 128 ≤ p := fun p hp => (hmin p hp).1
  have seed {d p : ℕ} (hres : padicValNat 2 n % (2*d) = d) (hp : p.Prime)
      (hp2 : p ≠ 2) (hd : p ∣ 2^d+1) : p ∣ n := seed_member hn ha hres hp hp2 hd
  have force {d p q : ℕ} (hres : padicValNat 2 n % (2*d) = d)
      (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^d+1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqSmall : q < 1899) (hqAllowed : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783))
      (hsrc : q ∣ p+1) : p ∈ S :=
    repeat_from_forbidden hn hS hp hp2 (seed hres hp hp2 hd) hq hq2 hsrc
      (fun hnq => hqAllowed (hsmall q hq hnq hqSmall))
  have charge {d p : ℕ} (hres : padicValNat 2 n % (2*d) = d) (hp : p.Prime)
      (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hd : p ∣ 2^d+1) (hm : p%3 = 2) : p ∈ S :=
    charge_repeats hn hS hmin128 h5 hp hp2 hp5 (seed hres hp hp2 hd) hm
  have hs489 : 48919385089 ∈ S := by
    have hp := prime_48919385089
    have hpn := seed (d := 896) hres hp (by decide) (by decide +kernel)
    refine member_after_excluding_simple hn.2.ne' hS hp (by decide) hpn ?_
    intro he
    have hdup : 5 ∣ 48919385089 ^ n.factorization 48919385089 + 1 := by rw [he, pow_one]; decide
    exact no_repeated_small_supplier hn hS hmin128 (by norm_num : Nat.Prime 19) (by decide) h19
      (by decide) hp hpn (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide) hdup
  have hs392 := force (d := 896) hres prime_39257233394241687553 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 37) (by decide) (by decide) (by decide) (by decide +kernel)
  have hs328 := charge (d := 896) hres prime_328516339886958171419482857961643272193
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hs129 := charge (d := 896) hres prime_12914340854285079433782775726161803964147713
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hs229 := force (d := 896) hres prime_229129451218312636212271855141890456413162628857895305855807471764733953
    (by decide) (by decide +kernel) (by norm_num : Nat.Prime 29) (by decide) (by decide) (by decide) (by decide +kernel)
  let firstEight := support896.erase 77338582801985556033595814340666648061420033
  have heightsub : firstEight ⊆ S := by
    have heq : firstEight = {10753, 48919385089, 59649589127497217, 39257233394241687553, 5704689200685129054721, 328516339886958171419482857961643272193, 12914340854285079433782775726161803964147713, 229129451218312636212271855141890456413162628857895305855807471764733953} := by decide +kernel
    simp [heq, Finset.insert_subset_iff, hr, hs489, hF, hs392, hF2, hs328, hs129, hs229]
  have height : 8 ≤ S.card := by
    have h : firstEight.card = 8 := by decide +kernel
    exact h ▸ Finset.card_le_card heightsub
  have h2767 : 2767 ∉ S := by
    intro h
    have hw := weight_num_bound hdom hcap h
    have hk : (8 : ℚ) ≤ S.card := by exact_mod_cast height
    linarith only [hw, hk]
  have hs773 : 77338582801985556033595814340666648061420033 ∈ S := by
    have hp := prime_77338582801985556033595814340666648061420033
    have hpn := seed (d := 896) hres hp (by decide) (by decide +kernel)
    refine member_after_excluding_simple hn.2.ne' hS hp (by decide) hpn ?_
    intro he
    have hq : Nat.Prime 2767 := by norm_num
    have hqn := next_prime hn hp hpn he hq (by decide) (by decide +kernel)
    have hqe := simple_factorization hn.2.ne' hS hq (by decide) hqn h2767
    have h173 := next_prime hn hq hqn hqe (by norm_num : Nat.Prime 173) (by decide) (by decide)
    have hx := hsmall 173 (by norm_num) h173 (by decide)
    norm_num at hx
  have hsupport : support896 ⊆ S := by
    simp [support896, Finset.insert_subset_iff, hr, hs489, hF, hs392, hF2, hs328, hs129, hs773, hs229]
  have hsize : support896.card = 9 := by decide +kernel
  have h9 : 9 ≤ S.card := hsize ▸ Finset.card_le_card hsupport
  have h17 : S.card ≤ 17 := by
    have hw := weight_num_bound hdom hcap hr
    by_contra! h
    have hk : (18 : ℚ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hw, hk]
  have exclude {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hpOut : p ∉ support896)
      (hqOut : q ∉ support896) (hne : p ≠ q)
      (hbad : ¬ (∏ z ∈ ({10753,p} : Finset ℕ), ((z : ℚ)+1)/((z : ℚ)-2-(11 : ℚ))) ≤ 2101/2097) : False := by
    have hcard := card_add_two hsupport hsize hp hq hpOut hqOut hne
    have hsub : ({10753,p} : Finset ℕ) ⊆ S := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hp)
    exact hbad (subset_weight hsub hcard hdom hcap)
  refine ⟨hsupport,h9,h17,?_,?_,?_⟩
  · intro hd
    have ha4480 : padicValNat 2 n % (2*4480) = 4480 := by omega
    have ha640 : padicValNat 2 n % (2*640) = 640 := by omega
    have hp := charge ha4480 prime_17921 (by decide) (by decide) (by decide +kernel) (by decide)
    have hq := force ha640 prime_7771646317471635593256655841281 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 131) (by decide) (by decide) (by decide) (by decide +kernel)
    exact exclude hp hq (by decide +kernel) (by decide +kernel) (by decide) (by norm_num [Finset.prod_insert])
  · intro hd
    have ha1152 : padicValNat 2 n % (2*1152) = 1152 := by omega
    have ha384 : padicValNat 2 n % (2*384) = 384 := by omega
    have hp := force ha1152 prime_18433 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide +kernel)
    have hq := force ha384 prime_331192380488114152600457428497953408512758882817 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 67) (by decide) (by decide) (by decide) (by decide +kernel)
    exact exclude hp hq (by decide +kernel) (by decide +kernel) (by decide) (by norm_num [Finset.prod_insert])
  · intro hd
    have ha2432 : padicValNat 2 n % (2*2432) = 2432 := by omega
    have hp := charge ha2432 prime_19457 (by decide) (by decide) (by decide +kernel) (by decide)
    have hq := charge ha2432 prime_136193 (by decide) (by decide) (by decide +kernel) (by decide)
    exact exclude hp hq (by decide +kernel) (by decide +kernel) (by decide) (by norm_num [Finset.prod_insert])


private theorem prime_7681 : Nat.Prime 7681 := by
  refine lucas_table 7681 17 [(2,9), (3,1), (5,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_10753 : Nat.Prime 10753 := by
  refine lucas_table 10753 11 [(2,9), (3,1), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2311 : Nat.Prime 2311 := by
  refine lucas_table 2311 3 [(2,1), (3,1), (5,1), (7,1), (11,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_496957441 : Nat.Prime 496957441 := by
  refine lucas_table 496957441 19 [(2,11), (3,1), (5,1), (7,1), (2311,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2311

private theorem prime_2709729793 : Nat.Prime 2709729793 := by
  refine lucas_table 2709729793 15 [(2,9), (3,2), (7,2), (11,1), (1091,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1091

private theorem prime_3527 : Nat.Prime 3527 := by
  refine lucas_table 3527 5 [(2,1), (41,1), (43,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3253 : Nat.Prime 3253 := by
  refine lucas_table 3253 2 [(2,2), (3,1), (271,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_32531 : Nat.Prime 32531 := by
  refine lucas_table 32531 2 [(2,1), (5,1), (3253,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3253

private theorem prime_65063 : Nat.Prime 65063 := by
  refine lucas_table 65063 5 [(2,1), (32531,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_32531

private theorem prime_130127 : Nat.Prime 130127 := by
  refine lucas_table 130127 5 [(2,1), (65063,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_65063

private theorem prime_10097074439 : Nat.Prime 10097074439 := by
  refine lucas_table 10097074439 7 [(2,1), (11,1), (3527,1), (130127,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3527
  · exact prime_130127

private theorem prime_22718417487751 : Nat.Prime 22718417487751 := by
  refine lucas_table 22718417487751 13 [(2,1), (3,2), (5,3), (10097074439,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10097074439

private theorem prime_244268424828298753 : Nat.Prime 244268424828298753 := by
  refine lucas_table 244268424828298753 5 [(2,9), (3,1), (7,1), (22718417487751,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_22718417487751

private theorem prime_935201 : Nat.Prime 935201 := by
  refine lucas_table 935201 15 [(2,5), (5,2), (7,1), (167,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1870403 : Nat.Prime 1870403 := by
  refine lucas_table 1870403 2 [(2,1), (935201,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_935201

private theorem prime_19841 : Nat.Prime 19841 := by
  refine lucas_table 19841 3 [(2,7), (5,1), (31,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2499967 : Nat.Prime 2499967 := by
  refine lucas_table 2499967 3 [(2,1), (3,2), (7,1), (19841,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_19841

private theorem prime_47681 : Nat.Prime 47681 := by
  refine lucas_table 47681 3 [(2,6), (5,1), (149,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_20781668489 : Nat.Prime 20781668489 := by
  refine lucas_table 20781668489 3 [(2,3), (7,1), (43,1), (181,1), (47681,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_47681

private theorem prime_103906970854879727 : Nat.Prime 103906970854879727 := by
  refine lucas_table 103906970854879727 5 [(2,1), (2499967,1), (20781668489,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · exact prime_2499967
  · exact prime_20781668489

set_option maxRecDepth 8192 in
private theorem prime_91943664049807747052780771329 : Nat.Prime 91943664049807747052780771329 := by
  refine lucas_table 91943664049807747052780771329 13 [(2,11), (3,1), (7,1), (11,1), (1870403,1), (103906970854879727,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1870403
  · exact prime_103906970854879727

private theorem prime_125441 : Nat.Prime 125441 := by
  refine lucas_table 125441 3 [(2,9), (5,1), (7,2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_13669 : Nat.Prime 13669 := by
  refine lucas_table 13669 6 [(2,2), (3,1), (17,1), (67,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8916124673 : Nat.Prime 8916124673 := by
  refine lucas_table 8916124673 3 [(2,10), (7,2), (13,1), (13669,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_13669

private theorem prime_2341751 : Nat.Prime 2341751 := by
  refine lucas_table 2341751 11 [(2,1), (5,3), (17,1), (19,1), (29,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_395386249362843649 : Nat.Prime 395386249362843649 := by
  refine lucas_table 395386249362843649 37 [(2,11), (3,1), (7,3), (13,1), (6163,1), (2341751,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6163
  · exact prime_2341751

private theorem prime_140989 : Nat.Prime 140989 := by
  refine lucas_table 140989 2 [(2,2), (3,1), (31,1), (379,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5683 : Nat.Prime 5683 := by
  refine lucas_table 5683 2 [(2,1), (3,1), (947,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_738791 : Nat.Prime 738791 := by
  refine lucas_table 738791 7 [(2,1), (5,1), (13,1), (5683,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5683

private theorem prime_3039846423062017 : Nat.Prime 3039846423062017 := by
  refine lucas_table 3039846423062017 11 [(2,9), (3,1), (19,1), (140989,1), (738791,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_140989
  · exact prime_738791

private theorem prime_4861 : Nat.Prime 4861 := by
  refine lucas_table 4861 11 [(2,2), (3,5), (5,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1545799 : Nat.Prime 1545799 := by
  refine lucas_table 1545799 3 [(2,1), (3,1), (53,1), (4861,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4861

private theorem prime_34007579 : Nat.Prime 34007579 := by
  refine lucas_table 34007579 6 [(2,1), (11,1), (1545799,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1545799

private theorem prime_73116294851 : Nat.Prime 73116294851 := by
  refine lucas_table 73116294851 6 [(2,1), (5,2), (43,1), (34007579,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_34007579

private theorem prime_737597182456889 : Nat.Prime 737597182456889 := by
  refine lucas_table 737597182456889 3 [(2,3), (13,1), (97,1), (73116294851,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_73116294851

set_option maxRecDepth 8192 in
private theorem prime_31011535939217441117 : Nat.Prime 31011535939217441117 := by
  refine lucas_table 31011535939217441117 2 [(2,2), (23,1), (457,1), (737597182456889,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_737597182456889

set_option maxRecDepth 8192 in
private theorem prime_1502669183872818897854342657 : Nat.Prime 1502669183872818897854342657 := by
  refine lucas_table 1502669183872818897854342657 3 [(2,9), (17,1), (19,1), (293,1), (31011535939217441117,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_31011535939217441117

private theorem prime_121171 : Nat.Prime 121171 := by
  refine lucas_table 121171 7 [(2,1), (3,1), (5,1), (7,1), (577,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1021 : Nat.Prime 1021 := by
  refine lucas_table 1021 10 [(2,2), (3,1), (5,1), (17,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2854717 : Nat.Prime 2854717 := by
  refine lucas_table 2854717 5 [(2,2), (3,1), (233,1), (1021,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1021

private theorem prime_68513209 : Nat.Prime 68513209 := by
  refine lucas_table 68513209 11 [(2,3), (3,1), (2854717,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2854717

private theorem prime_1918369853 : Nat.Prime 1918369853 := by
  refine lucas_table 1918369853 2 [(2,2), (7,1), (68513209,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_68513209

set_option maxRecDepth 8192 in
private theorem prime_126160975907478770007361 : Nat.Prime 126160975907478770007361 := by
  refine lucas_table 126160975907478770007361 11 [(2,6), (3,1), (5,1), (13,1), (157,1), (277,1), (121171,1), (1918369853,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_121171
  · exact prime_1918369853

set_option maxRecDepth 8192 in
private theorem prime_1154883629183904219628342947329 : Nat.Prime 1154883629183904219628342947329 := by
  refine lucas_table 1154883629183904219628342947329 3 [(2,9), (19,1), (941,1), (126160975907478770007361,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_126160975907478770007361

private theorem prime_40961 : Nat.Prime 40961 := by
  refine lucas_table 40961 3 [(2,13), (5,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_4957 : Nat.Prime 4957 := by
  refine lucas_table 4957 2 [(2,2), (3,1), (7,1), (59,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1217 : Nat.Prime 1217 := by
  refine lucas_table 1217 3 [(2,6), (19,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem ban_component {n b q d : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hsmall : SmallAllowed n)
    (hb : b.Prime) (hbn : b ∣ n) (hq : q.Prime) (hq2 : q ≠ 2) (hqSmall : q < 1899)
    (hqBan : ¬ (q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)) (hd : q ∣ b^d+1) :
    n.factorization b % (2*d) ≠ d := by
  intro he
  exact hqBan (hsmall q hq (component_dvd hn hb hbn hq hq2 (lift_odd_dvd he hd)) hqSmall)

private theorem seed_repeats {n d p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hsmall : SmallAllowed n) (ha : 0 < padicValNat 2 n)
    (hres : padicValNat 2 n % (2*d) = d)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^d+1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqSmall : q < 1899) (hqBan : ¬ (q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783))
    (hsrc : q ∣ p+1) : p ∈ S :=
  repeat_from_forbidden hn hS hp hp2 (seed_member hn ha hres hp hp2 hd)
    hq hq2 hsrc (fun hh => hqBan (hsmall q hq hh hqSmall))

private theorem banned_simple_successor {n q b : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S) (hsmall : SmallAllowed n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hb : b.Prime) (hb2 : b ≠ 2)
    (hbSmall : b < 1899) (hbBan : ¬ (b=2 ∨ b=3 ∨ b=5 ∨ b=7 ∨ b=19 ∨ b=31 ∨ b=223 ∨ b=991 ∨ b=1783))
    (hsrc : b ∣ q+1) : q ∈ S :=
  repeat_from_forbidden hn hS hq hq2 hqn hb hb2 hsrc
    (fun hbN => hbBan (hsmall b hb hbN hbSmall))

private theorem first_6272_residue {e : ℕ} (he : Even e) (h2 : e%4 ≠ 2)
    (h4 : e%8 ≠ 4) (h16 : e%32 ≠ 16) (h32 : e%64 ≠ 32) (h64 : e%128 ≠ 64) :
    e%16 = 8 ∨ 128 ∣ e := by
  obtain ⟨k,hk⟩ := he
  omega

private theorem second_2432_residue {e : ℕ} (he : Even e) (h2 : e%4 ≠ 2)
    (h8 : e%16 ≠ 8) (h16 : e%32 ≠ 16) (h32 : e%64 ≠ 32) :
    e%8 = 4 ∨ 64 ∣ e := by
  obtain ⟨k,hk⟩ := he
  omega

private theorem eight_dvd_residue {e : ℕ} (he : Even e) (h2 : e%4 ≠ 2) (h4 : e%8 ≠ 4) :
    8 ∣ e := by
  obtain ⟨k,hk⟩ := he
  omega

private theorem thirtytwo_dvd_residue {e : ℕ} (h1 : e%2 ≠ 1) (h2 : e%4 ≠ 2)
    (h4 : e%8 ≠ 4) (h8 : e%16 ≠ 8) (h16 : e%32 ≠ 16) : 32 ∣ e := by omega

private theorem coefficients_4480 {a : ℕ} (h : a % 8960 = 4480) :
    a % 1792 = 896 ∧ 5 ∣ a ∧ 0 < a := by omega

private theorem coefficients_6272 {a : ℕ} (h : a % 12544 = 6272) :
    a % 1792 = 896 ∧ a % 256 = 128 ∧ 0 < a := by omega

private theorem coefficients_2432 {a : ℕ} (h : a % 4864 = 2432) :
    19 ∣ a ∧ a % 256 = 128 ∧ 0 < a := by omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
private theorem half_order_6272 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) (hsmall : SmallAllowed n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hF : 59649589127497217 ∈ S) (hF2 : 5704689200685129054721 ∈ S)
    (heven : ∀ p ∈ S, p%3=2 → Even (n.factorization p))
    (hres : padicValNat 2 n % 12544 = 6272) :
    12 ≤ S.card ∧ S.card ≤ 15 ∧ ¬147 ∣ padicValNat 2 n ∧ 10753 ∈ S ∧
    8916124673 ∈ S ∧ 395386249362843649 ∈ S ∧
    (n.factorization 125441 % 16 = 8 ∨ 128 ∣ n.factorization 125441) ∧
    8 ∣ n.factorization 8916124673 ∧ n.factorization 8916124673 % 128 ≠ 64 ∧
    n.factorization 8916124673 % 256 ≠ 128 ∧
    32 ∣ n.factorization 395386249362843649 ∧ n.factorization 10753 % 4096 ≠ 2048 := by
  obtain ⟨ha896, hamod, ha⟩ := coefficients_6272 hres
  have h10753 := seed_repeats (d := 896) hn hS hsmall ha ha896 prime_10753 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 283) (by decide) (by decide) (by decide) (by decide)
  have hmin128 : ∀ p ∈ S, 128 ≤ p := fun p hp => (hmin p hp).1
  have hdom : ∀ p ∈ S, S.card+3 ≤ p := fun p hp => (hmin p hp).2
  obtain ⟨hbase,_,_,_,_,_⟩ := half_order_896_restrictions hn hS hmin hcap hsmall h5 h19 h10753 hF hF2 ha896
  have hp := prime_125441
  have hq := prime_8916124673
  have hr := prime_395386249362843649
  have hpn := seed_member (d := 6272) hn ha hres hp (by decide) (dvd_pow_add_one_bits (p := 125441) (b := 2) (a := 6272) (by decide) (bitsOf 6272 13) (by decide +kernel) (by decide +kernel))
  have hqn := seed_member (d := 6272) hn ha hres hq (by decide) (dvd_pow_add_one_bits (p := 8916124673) (b := 2) (a := 6272) (by decide) (bitsOf 6272 13) (by decide +kernel) (by decide +kernel))
  have hrn := seed_member (d := 6272) hn ha hres hr (by decide) (dvd_pow_add_one_bits (p := 395386249362843649) (b := 2) (a := 6272) (by decide) (bitsOf 6272 13) (by decide +kernel) (by decide +kernel))
  have hpS := charge_repeats hn hS hmin128 h5 hp (by decide) (by decide) hpn (by decide)
  have hqS := charge_repeats hn hS hmin128 h5 hq (by decide) (by decide) hqn (by decide)
  have hrS := banned_simple_successor hn hS hsmall hr (by decide) hrn
    (by norm_num : Nat.Prime 617) (by decide) (by decide) (by decide) (by decide +kernel)
  let T : Finset ℕ := insert 125441 (insert 8916124673 (insert 395386249362843649 support896))
  have hT : T ⊆ S := Finset.insert_subset hpS (Finset.insert_subset hqS (Finset.insert_subset hrS hbase))
  have hTsize : T.card = 12 := by decide +kernel
  have h12 : 12 ≤ S.card := hTsize ▸ Finset.card_le_card hT
  have h15 : S.card ≤ 15 := by
    by_contra h
    have hpair : ({10753,125441} : Finset ℕ) ⊆ S :=
      Finset.insert_subset h10753 (Finset.singleton_subset_iff.mpr hpS)
    have h16 : 16 ≤ S.card := Nat.succ_le_of_lt (lt_of_not_ge h)
    have hbad := subset_weight hpair h16 hdom hcap
    norm_num [Finset.prod_insert] at hbad
  have h147 : ¬147 ∣ padicValNat 2 n := by
    intro hd
    have h21 : 21 ∣ padicValNat 2 n := (show 21 ∣ 147 by decide).trans hd
    have h2688 : padicValNat 2 n % 5376 = 2688 :=
      mod_mul_two_pow (k := 128) (d := 21) ⟨7, by decide⟩ hamod (by decide) h21
    have h496957441 := seed_repeats (d := 2688) hn hS hsmall ha h2688 prime_496957441 (by decide)
      (dvd_pow_add_one_bits (p := 496957441) (b := 2) (a := 2688) (by decide) (bitsOf 2688 12) (by decide +kernel) (by decide +kernel))
      (by norm_num : Nat.Prime 331) (by decide) (by decide) (by decide) (by decide +kernel)
    have h2709729793 := seed_repeats (d := 2688) hn hS hsmall ha h2688 prime_2709729793 (by decide)
      (dvd_pow_add_one_bits (p := 2709729793) (b := 2) (a := 2688) (by decide) (bitsOf 2688 12) (by decide +kernel) (by decide +kernel))
      (by norm_num : Nat.Prime 149) (by decide) (by decide) (by decide) (by decide +kernel)
    have h244268424828298753 := seed_repeats (d := 2688) hn hS hsmall ha h2688 prime_244268424828298753 (by decide)
      (dvd_pow_add_one_bits (p := 244268424828298753) (b := 2) (a := 2688) (by decide) (bitsOf 2688 12) (by decide +kernel) (by decide +kernel))
      (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide +kernel)
    have h91943664049807747052780771329 := seed_repeats (d := 2688) hn hS hsmall ha h2688 prime_91943664049807747052780771329 (by decide)
      (dvd_pow_add_one_bits (p := 91943664049807747052780771329) (b := 2) (a := 2688) (by decide) (bitsOf 2688 12) (by decide +kernel) (by decide +kernel))
      (by norm_num : Nat.Prime 29) (by decide) (by decide) (by decide) (by decide +kernel)
    let U : Finset ℕ := {496957441,2709729793,244268424828298753,91943664049807747052780771329}
    have hU : U ⊆ S := by simp [U, Finset.insert_subset_iff, h496957441, h2709729793,
      h244268424828298753, h91943664049807747052780771329]
    have hc : (T ∪ U).card = 16 := by decide +kernel
    have h16 : 16 ≤ S.card := hc ▸ Finset.card_le_card (Finset.union_subset hT hU)
    exact (not_le_of_gt (by decide : 15 < 16)) (h16.trans h15)
  have hpe := heven 125441 hpS (by decide)
  have hqe := heven 8916124673 hqS (by decide)
  have hp2 := ban_component (q := 73) (d := 2) hn hsmall hp hpn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 73) (b := 125441) (a := 2) (by decide) (bitsOf 2 2) (by decide +kernel) (by decide +kernel))
  have hp4 := ban_component (q := 17) (d := 4) hn hsmall hp hpn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 17) (b := 125441) (a := 4) (by decide) (bitsOf 4 3) (by decide +kernel) (by decide +kernel))
  have hp16 := ban_component (q := 97) (d := 16) hn hsmall hp hpn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 97) (b := 125441) (a := 16) (by decide) (bitsOf 16 5) (by decide +kernel) (by decide +kernel))
  have hp32 := ban_component (q := 577) (d := 32) hn hsmall hp hpn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 577) (b := 125441) (a := 32) (by decide) (bitsOf 32 6) (by decide +kernel) (by decide +kernel))
  have hp64 := ban_component (q := 257) (d := 64) hn hsmall hp hpn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 257) (b := 125441) (a := 64) (by decide) (bitsOf 64 7) (by decide +kernel) (by decide +kernel))
  have hq4 := ban_component (q := 809) (d := 4) hn hsmall hq hqn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 809) (b := 8916124673) (a := 4) (by decide) (bitsOf 4 3) (by decide +kernel) (by decide +kernel))
  have hq64 := ban_component (q := 257) (d := 64) hn hsmall hq hqn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 257) (b := 8916124673) (a := 64) (by decide) (bitsOf 64 7) (by decide +kernel) (by decide +kernel))
  have hr1 := ban_component (q := 617) (d := 1) hn hsmall hr hrn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 617) (b := 395386249362843649) (a := 1) (by decide) (bitsOf 1 1) (by decide +kernel) (by decide +kernel))
  have hr4 := ban_component (q := 521) (d := 4) hn hsmall hr hrn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 521) (b := 395386249362843649) (a := 4) (by decide) (bitsOf 4 3) (by decide +kernel) (by decide +kernel))
  have hr8 := ban_component (q := 17) (d := 8) hn hsmall hr hrn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 17) (b := 395386249362843649) (a := 8) (by decide) (bitsOf 8 4) (by decide +kernel) (by decide +kernel))
  have hr16 := ban_component (q := 193) (d := 16) hn hsmall hr hrn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 193) (b := 395386249362843649) (a := 16) (by decide) (bitsOf 16 5) (by decide +kernel) (by decide +kernel))
  have hq2 : n.factorization 8916124673 % 4 ≠ 2 := by
    intro he
    exact no_repeated_small_supplier hn hS hmin128 (by norm_num : Nat.Prime 19) (by decide) h19
      (by decide) hq hqn (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide)
      (by decide) (lift_odd_dvd (d := 2) he (by decide +kernel))
  have hq128 : n.factorization 8916124673 % 256 ≠ 128 := by
    intro he
    have hn12289 := component_dvd hn hq hqn prime_12289 (by decide) (lift_odd_dvd (d := 128) he (dvd_pow_add_one_bits (p := 12289) (b := 8916124673) (a := 128) (by decide) (bitsOf 128 8) (by decide +kernel) (by decide +kernel)))
    have h12289 := banned_simple_successor hn hS hsmall prime_12289 (by decide) hn12289
      (by norm_num : Nat.Prime 1229) (by decide) (by decide) (by decide) (by decide)
    have hpair : ({10753,12289} : Finset ℕ) ⊆ S :=
      Finset.insert_subset h10753 (Finset.singleton_subset_iff.mpr h12289)
    have hbad := subset_weight hpair h12 hdom hcap
    norm_num [Finset.prod_insert] at hbad
  have hr2 : n.factorization 395386249362843649 % 4 ≠ 2 := by
    intro he
    have hn4957 := component_dvd hn hr hrn prime_4957 (by decide) (lift_odd_dvd (d := 2) he (by decide +kernel))
    have h4957 := banned_simple_successor hn hS hsmall prime_4957 (by decide) hn4957
      (by norm_num : Nat.Prime 37) (by decide) (by decide) (by decide) (by decide)
    have hpair : ({10753,4957} : Finset ℕ) ⊆ S :=
      Finset.insert_subset h10753 (Finset.singleton_subset_iff.mpr h4957)
    have hbad := subset_weight hpair h12 hdom hcap
    norm_num [Finset.prod_insert] at hbad
  have h10753_exp : n.factorization 10753 % 4096 ≠ 2048 := by
    intro he
    have h10753n : 10753 ∣ n := (dvd_pow_self 10753 (by decide : 2 ≠ 0)).trans ((hS _).mp h10753).2.2
    have hn40961 := component_dvd hn prime_10753 h10753n prime_40961 (by decide)
      (lift_odd_dvd (d := 2048) he (dvd_pow_add_one_bits (p := 40961) (b := 10753) (a := 2048) (by decide) (bitsOf 2048 12) (by decide +kernel) (by decide +kernel)))
    have h40961 := charge_repeats hn hS hmin128 h5 prime_40961 (by decide) (by decide) hn40961 (by decide)
    have hc : (insert 40961 T).card = 13 := by decide +kernel
    have h13 : 13 ≤ S.card := hc ▸ Finset.card_le_card (Finset.insert_subset h40961 hT)
    have htriple : ({10753,125441,40961} : Finset ℕ) ⊆ S :=
      Finset.insert_subset h10753 (Finset.insert_subset hpS (Finset.singleton_subset_iff.mpr h40961))
    have hbad := subset_weight htriple h13 hdom hcap
    norm_num [Finset.prod_insert] at hbad
  exact ⟨h12,h15,h147,h10753,hqS,hrS,first_6272_residue hpe hp2 hp4 hp16 hp32 hp64,
    eight_dvd_residue hqe hq2 hq4,hq64,hq128,thirtytwo_dvd_residue hr1 hr2 hr4 hr8 hr16,h10753_exp⟩

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
private theorem half_order_2432 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) (hsmall : SmallAllowed n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hF : 59649589127497217 ∈ S) (hF2 : 5704689200685129054721 ∈ S)
    (heven : ∀ p ∈ S, p%3=2 → Even (n.factorization p))
    (hres : padicValNat 2 n % 4864 = 2432) :
    7 ≤ S.card ∧ ¬7 ∣ padicValNat 2 n ∧ 19457 ∈ S ∧ 136193 ∈ S ∧
    3039846423062017 ∈ S ∧ 1502669183872818897854342657 ∈ S ∧ 1154883629183904219628342947329 ∈ S ∧
    8 ∣ n.factorization 19457 ∧ n.factorization 19457 % 256 ≠ 128 ∧
    n.factorization 19457 % 512 ≠ 256 ∧
    (n.factorization 136193 % 8 = 4 ∨ 64 ∣ n.factorization 136193) := by
  obtain ⟨ha19, hamod, ha⟩ := coefficients_2432 hres
  have hmin128 : ∀ p ∈ S, 128 ≤ p := fun p hp => (hmin p hp).1
  have hdom : ∀ p ∈ S, S.card+3 ≤ p := fun p hp => (hmin p hp).2
  have hp := prime_19457
  have hq := prime_136193
  have hpn := seed_member (d := 2432) hn ha hres hp (by decide) (dvd_pow_add_one_bits (p := 19457) (b := 2) (a := 2432) (by decide) (bitsOf 2432 12) (by decide +kernel) (by decide +kernel))
  have hqn := seed_member (d := 2432) hn ha hres hq (by decide) (dvd_pow_add_one_bits (p := 136193) (b := 2) (a := 2432) (by decide) (bitsOf 2432 12) (by decide +kernel) (by decide +kernel))
  have hpS := charge_repeats hn hS hmin128 h5 hp (by decide) (by decide) hpn (by decide)
  have hqS := charge_repeats hn hS hmin128 h5 hq (by decide) (by decide) hqn (by decide)
  have h3039846423062017 := seed_repeats (d := 2432) hn hS hsmall ha hres prime_3039846423062017 (by decide)
    (dvd_pow_add_one_bits (p := 3039846423062017) (b := 2) (a := 2432) (by decide) (bitsOf 2432 12) (by decide +kernel) (by decide +kernel))
    (by norm_num : Nat.Prime 67) (by decide) (by decide) (by decide) (by decide +kernel)
  have hn1502669183872818897854342657 := seed_member (d := 2432) hn ha hres prime_1502669183872818897854342657 (by decide) (dvd_pow_add_one_bits (p := 1502669183872818897854342657) (b := 2) (a := 2432) (by decide) (bitsOf 2432 12) (by decide +kernel) (by decide +kernel))
  have h1502669183872818897854342657 := charge_repeats hn hS hmin128 h5 prime_1502669183872818897854342657 (by decide) (by decide) hn1502669183872818897854342657 (by decide)
  have hn1154883629183904219628342947329 := seed_member (d := 2432) hn ha hres prime_1154883629183904219628342947329 (by decide) (dvd_pow_add_one_bits (p := 1154883629183904219628342947329) (b := 2) (a := 2432) (by decide) (bitsOf 2432 12) (by decide +kernel) (by decide +kernel))
  have h1154883629183904219628342947329 := charge_repeats hn hS hmin128 h5 prime_1154883629183904219628342947329 (by decide) (by decide) hn1154883629183904219628342947329 (by decide)
  let T : Finset ℕ := {19457,136193,3039846423062017,1502669183872818897854342657,
    1154883629183904219628342947329,59649589127497217,5704689200685129054721}
  have hT : T ⊆ S := by simp [T, Finset.insert_subset_iff, hpS,hqS,h3039846423062017,
    h1502669183872818897854342657,h1154883629183904219628342947329,hF,hF2]
  have hTsize : T.card = 7 := by decide +kernel
  have h7 : 7 ≤ S.card := hTsize ▸ Finset.card_le_card hT
  have hno7 : ¬7 ∣ padicValNat 2 n := by
    intro hd
    have h896 : padicValNat 2 n % 1792 = 896 :=
      mod_mul_two_pow (k := 128) (d := 7) ⟨7, by decide⟩ hamod (by decide) hd
    have h10753 := seed_repeats (d := 896) hn hS hsmall ha h896 prime_10753 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 283) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨_,_,_,_,_,hno19⟩ := half_order_896_restrictions hn hS hmin hcap hsmall h5 h19 h10753 hF hF2 h896
    exact hno19 ha19
  have hpe := heven 19457 hpS (by decide)
  have hqe := heven 136193 hqS (by decide)
  have hp2 := ban_component (q := 89) (d := 2) hn hsmall hp hpn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 89) (b := 19457) (a := 2) (by decide) (bitsOf 2 2) (by decide +kernel) (by decide +kernel))
  have hp4 := ban_component (q := 17) (d := 4) hn hsmall hp hpn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 17) (b := 19457) (a := 4) (by decide) (bitsOf 4 3) (by decide +kernel) (by decide +kernel))
  have hp128 := ban_component (q := 257) (d := 128) hn hsmall hp hpn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 257) (b := 19457) (a := 128) (by decide) (bitsOf 128 8) (by decide +kernel) (by decide +kernel))
  have hq2 := ban_component (q := 13) (d := 2) hn hsmall hq hqn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 13) (b := 136193) (a := 2) (by decide) (bitsOf 2 2) (by decide +kernel) (by decide +kernel))
  have hq8 := ban_component (q := 17) (d := 8) hn hsmall hq hqn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 17) (b := 136193) (a := 8) (by decide) (bitsOf 8 4) (by decide +kernel) (by decide +kernel))
  have hq16 := ban_component (q := 257) (d := 16) hn hsmall hq hqn
    (by norm_num) (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 257) (b := 136193) (a := 16) (by decide) (bitsOf 16 5) (by decide +kernel) (by decide +kernel))
  have hq32 := ban_component (q := 1217) (d := 32) hn hsmall hq hqn
    prime_1217 (by decide) (by decide) (by decide)
    (dvd_pow_add_one_bits (p := 1217) (b := 136193) (a := 32) (by decide) (bitsOf 32 6) (by decide +kernel) (by decide +kernel))
  have hp256 : n.factorization 19457 % 512 ≠ 256 := by
    intro he
    have hn7681 := component_dvd hn hp hpn prime_7681 (by decide) (lift_odd_dvd (d := 256) he (dvd_pow_add_one_bits (p := 7681) (b := 19457) (a := 256) (by decide) (bitsOf 256 9) (by decide +kernel) (by decide +kernel)))
    have h7681 := banned_simple_successor hn hS hsmall prime_7681 (by decide) hn7681
      (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide) (by decide)
    have hc : (insert 7681 T).card = 8 := by decide +kernel
    have h8 : 8 ≤ S.card := hc ▸ Finset.card_le_card (Finset.insert_subset h7681 hT)
    have htriple : ({7681,19457,136193} : Finset ℕ) ⊆ S :=
      Finset.insert_subset h7681 (Finset.insert_subset hpS (Finset.singleton_subset_iff.mpr hqS))
    have hbad := subset_weight htriple h8 hdom hcap
    norm_num [Finset.prod_insert] at hbad
  exact ⟨h7,hno7,hpS,hqS,h3039846423062017,h1502669183872818897854342657,
    h1154883629183904219628342947329,eight_dvd_residue hpe hp2 hp4,hp128,hp256,
    second_2432_residue hqe hq2 hq8 hq16 hq32⟩


def H1 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, Repeats n S →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, weight S z ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      SmallAllowed n →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
      4 ≤ S.card →
      (∃ d : ℕ, (r, d) ∈ [(125441, 6272)] ∧ padicValNat 2 n % (2*d) = d) →
      (12 ≤ S.card ∧ S.card ≤ 15 ∧ ¬147 ∣ padicValNat 2 n ∧ 10753 ∈ S ∧
    8916124673 ∈ S ∧ 395386249362843649 ∈ S ∧
    (n.factorization 125441 % 16 = 8 ∨ 128 ∣ n.factorization 125441) ∧
    8 ∣ n.factorization 8916124673 ∧ n.factorization 8916124673 % 128 ≠ 64 ∧
    n.factorization 8916124673 % 256 ≠ 128 ∧
    32 ∣ n.factorization 395386249362843649 ∧ n.factorization 10753 % 4096 ≠ 2048) →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, Repeats n S →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, weight S z ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      SmallAllowed n →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
      4 ≤ S.card →
      (∃ d : ℕ, (r, d) ∈ [(19457, 2432), (136193, 2432)] ∧ padicValNat 2 n % (2*d) = d) →
      (7 ≤ S.card ∧ ¬7 ∣ padicValNat 2 n ∧ 19457 ∈ S ∧ 136193 ∈ S ∧
    3039846423062017 ∈ S ∧ 1502669183872818897854342657 ∈ S ∧ 1154883629183904219628342947329 ∈ S ∧
    8 ∣ n.factorization 19457 ∧ n.factorization 19457 % 256 ≠ 128 ∧
    n.factorization 19457 % 512 ≠ 256 ∧
    (n.factorization 136193 % 8 = 4 ∨ 64 ∣ n.factorization 136193)) →
      padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, Repeats n S →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, weight S z ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      SmallAllowed n →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
      4 ≤ S.card →
      (∃ d : ℕ, (r, d) ∈ [(36353, 9088), (45569, 11392), (51713, 12928), (70657, 2944), (76289, 19072), (113153, 28288), (155137, 12928), (183809, 45952), (211457, 7552), (219649, 18304), (226817, 56704)] ∧ padicValNat 2 n % (2*d) = d) →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1.H3 := by
  intro hOne hTwo hThree r
  obtain ⟨A1,b1⟩ := hOne r
  obtain ⟨A2,b2⟩ := hTwo r
  obtain ⟨A3,b3⟩ := hThree r
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hnsq S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 hc4 hcase
  have heven := (hN S (fun _ hp => hp)
    (fun p hp => ⟨((hS p).mp hp).1, hmin p hp⟩) hcap).2
  obtain ⟨d,hpair,hres⟩ := hcase
  let keep1 : List (ℕ × ℕ) := [(125441, 6272)]
  let keep2 : List (ℕ × ℕ) := [(19457, 2432), (136193, 2432)]
  let keep3 : List (ℕ × ℕ) := [(36353, 9088), (45569, 11392), (51713, 12928), (70657, 2944), (76289, 19072), (113153, 28288), (155137, 12928), (183809, 45952), (211457, 7552), (219649, 18304), (226817, 56704)]
  have table : ∀ p ∈ ([(17921, 4480), (19457, 2432), (36353, 9088), (45569, 11392), (51713, 12928), (70657, 2944), (76289, 19072), (113153, 28288), (125441, 6272), (136193, 2432), (155137, 12928), (161281, 4480), (183809, 45952), (211457, 7552), (219649, 18304), (226817, 56704)] : List (ℕ × ℕ)),
      p ∈ keep1 ∨ p ∈ keep2 ∨ p ∈ keep3 ∨ p.2 = 4480 := by decide +kernel
  rcases table (r,d) hpair with h1 | h2 | h3' | hd
  · have hd : d = 6272 := (show ∀ p ∈ keep1, p.2 = 6272 by decide +kernel) (r,d) h1
    subst d
    have hs := half_order_6272 hn hS hmin hcap hsmall h5 h19 hF hF2 heven hres
    exact (b1 n hn hnsq S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 hc4 ⟨_,h1,hres⟩ hs).trans
      (le_max_left _ _)
  · have hd : d = 2432 := (show ∀ p ∈ keep2, p.2 = 2432 by decide +kernel) (r,d) h2
    subst d
    have hs := half_order_2432 hn hS hmin hcap hsmall h5 h19 hF hF2 heven hres
    exact (b2 n hn hnsq S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 hc4 ⟨_,h2,hres⟩ hs).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (b3 n hn hnsq S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 hc4 ⟨_,h3',hres⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · change d = 4480 at hd
    subst d
    obtain ⟨h896, ha5, haPos⟩ := coefficients_4480 hres
    have h10753 := seed_repeats (d := 896) hn hS hsmall haPos h896 prime_10753 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 283) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨_,_,_,hno5,_,_⟩ := half_order_896_restrictions hn hS hmin hcap hsmall h5 h19 h10753 hF hF2 h896
    exact False.elim (hno5 ha5)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
