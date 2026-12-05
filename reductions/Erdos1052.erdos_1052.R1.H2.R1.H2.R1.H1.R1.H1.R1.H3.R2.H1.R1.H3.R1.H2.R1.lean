import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1

/-!
In the seventh Fermat number branch, the two-adic exponent cannot be
divisible by 15, 63, or 231. The first two exclusions follow from the
half-order 1920 and 896 constraints. For 231, seven additional forced
repeated primes together with the nine known at half-order 896 give a
support of size at least sixteen. The weights at 10753 and 118273 then
exceed the allowed product. Four of the thirteen half-orders are ruled out.

The extra prime candidates come from https://factordb.com/. All primality
and divisibility assertions are checked by Lean.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H2_R1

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

private theorem prime_23569921 : Nat.Prime 23569921 := by
  refine lucas_table 23569921 13 [(2,9), (3,3), (5,1), (11,1), (31,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_52937 : Nat.Prime 52937 := by
  refine lucas_table 52937 5 [(2,3), (13,1), (509,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_85329633085441 : Nat.Prime 85329633085441 := by
  refine lucas_table 85329633085441 14 [(2,11), (3,1), (5,1), (137,1), (383,1), (52937,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_52937

private theorem prime_52673 : Nat.Prime 52673 := by
  refine lucas_table 52673 3 [(2,6), (823,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1896229 : Nat.Prime 1896229 := by
  refine lucas_table 1896229 2 [(2,2), (3,2), (52673,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_52673

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_table 18533742247 6 [(2,1), (3,3), (181,1), (1896229,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1896229

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_table 116503103764643 2 [(2,1), (7,1), (449,1), (18533742247,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_18533742247

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_table 59649589127497217 3 [(2,9), (116503103764643,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_116503103764643

private theorem prime_4909 : Nat.Prime 4909 := by
  refine lucas_table 4909 6 [(2,2), (3,1), (409,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_14083481 : Nat.Prime 14083481 := by
  refine lucas_table 14083481 3 [(2,3), (5,1), (17,1), (139,1), (149,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 8192 in
private theorem prime_3288416281349499632641 : Nat.Prime 3288416281349499632641 := by
  refine lucas_table 3288416281349499632641 19 [(2,10), (3,1), (5,1), (7,1), (11,1), (37,1), (71,1), (223,1), (337,1), (14083481,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_14083481

private theorem prime_3229 : Nat.Prime 3229 := by
  refine lucas_table 3229 6 [(2,2), (3,1), (269,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_71821 : Nat.Prime 71821 := by
  refine lucas_table 71821 2 [(2,2), (3,3), (5,1), (7,1), (19,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_675979253 : Nat.Prime 675979253 := by
  refine lucas_table 675979253 3 [(2,2), (13,1), (181,1), (71821,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_71821

private theorem prime_55042286654779 : Nat.Prime 55042286654779 := by
  refine lucas_table 55042286654779 7 [(2,1), (3,1), (41,1), (331,1), (675979253,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_675979253

set_option maxRecDepth 8192 in
private theorem prime_945929930653739550435841 : Nat.Prime 945929930653739550435841 := by
  refine lucas_table 945929930653739550435841 19 [(2,9), (3,3), (5,1), (7,1), (11,1), (3229,1), (55042286654779,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3229
  · exact prime_55042286654779

private theorem prime_6961 : Nat.Prime 6961 := by
  refine lucas_table 6961 13 [(2,4), (3,1), (5,1), (29,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3812929517 : Nat.Prime 3812929517 := by
  refine lucas_table 3812929517 2 [(2,2), (11,1), (59,1), (211,1), (6961,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6961

private theorem prime_897601 : Nat.Prime 897601 := by
  refine lucas_table 897601 14 [(2,6), (3,1), (5,2), (11,1), (17,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_15140717 : Nat.Prime 15140717 := by
  refine lucas_table 15140717 2 [(2,2), (23,1), (199,1), (827,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3391520609 : Nat.Prime 3391520609 := by
  refine lucas_table 3391520609 3 [(2,5), (7,1), (15140717,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_15140717

private theorem prime_6088464580318019 : Nat.Prime 6088464580318019 := by
  refine lucas_table 6088464580318019 2 [(2,1), (897601,1), (3391520609,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · exact prime_897601
  · exact prime_3391520609

set_option maxRecDepth 8192 in
private theorem prime_17242531691460629809 : Nat.Prime 17242531691460629809 := by
  refine lucas_table 17242531691460629809 7 [(2,4), (3,1), (59,1), (6088464580318019,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6088464580318019

set_option maxRecDepth 8192 in
private theorem prime_1614314787081310005237817 : Nat.Prime 1614314787081310005237817 := by
  refine lucas_table 1614314787081310005237817 7 [(2,3), (3,1), (47,1), (83,1), (17242531691460629809,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_17242531691460629809

set_option maxRecDepth 8192 in
private theorem prime_349621839326921795694385454593 : Nat.Prime 349621839326921795694385454593 := by
  refine lucas_table 349621839326921795694385454593 5 [(2,9), (3,2), (47,1), (1614314787081310005237817,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1614314787081310005237817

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

private theorem prime_2683 : Nat.Prime 2683 := by
  refine lucas_table 2683 2 [(2,1), (3,2), (149,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_127951 : Nat.Prime 127951 := by
  refine lucas_table 127951 3 [(2,1), (3,1), (5,2), (853,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1823 : Nat.Prime 1823 := by
  refine lucas_table 1823 5 [(2,1), (911,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_473981 : Nat.Prime 473981 := by
  refine lucas_table 473981 2 [(2,2), (5,1), (13,1), (1823,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1823

private theorem prime_18193902879301 : Nat.Prime 18193902879301 := by
  refine lucas_table 18193902879301 2 [(2,2), (3,1), (5,2), (127951,1), (473981,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_127951
  · exact prime_473981

private theorem prime_4481 : Nat.Prime 4481 := by
  refine lucas_table 4481 3 [(2,7), (5,1), (7,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8963 : Nat.Prime 8963 := by
  refine lucas_table 8963 2 [(2,1), (4481,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_4481

private theorem prime_9907 : Nat.Prime 9907 := by
  refine lucas_table 9907 2 [(2,1), (3,1), (13,1), (127,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_22909481779 : Nat.Prime 22909481779 := by
  refine lucas_table 22909481779 2 [(2,1), (3,1), (43,1), (8963,1), (9907,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8963
  · exact prime_9907

private theorem prime_599266224375083 : Nat.Prime 599266224375083 := by
  refine lucas_table 599266224375083 2 [(2,1), (11,1), (29,1), (41,1), (22909481779,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_22909481779

private theorem prime_125845907118767431 : Nat.Prime 125845907118767431 := by
  refine lucas_table 125845907118767431 3 [(2,1), (3,1), (5,1), (7,1), (599266224375083,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_599266224375083

set_option maxRecDepth 8192 in
private theorem prime_50371820661280557468591822606083 : Nat.Prime 50371820661280557468591822606083 := by
  refine lucas_table 50371820661280557468591822606083 2 [(2,1), (11,1), (18193902879301,1), (125845907118767431,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_18193902879301
  · exact prime_125845907118767431

set_option maxRecDepth 8192 in
private theorem prime_5189667641633884250428103426001434457601 : Nat.Prime 5189667641633884250428103426001434457601 := by
  refine lucas_table 5189667641633884250428103426001434457601 11 [(2,9), (3,1), (5,2), (2683,1), (50371820661280557468591822606083,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2683
  · exact prime_50371820661280557468591822606083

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

private theorem prime_2161 : Nat.Prime 2161 := by
  refine lucas_table 2161 23 [(2,4), (3,3), (5,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_60509 : Nat.Prime 60509 := by
  refine lucas_table 60509 2 [(2,2), (7,1), (2161,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2161

private theorem prime_726109 : Nat.Prime 726109 := by
  refine lucas_table 726109 2 [(2,2), (3,1), (60509,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_60509

private theorem prime_495206339 : Nat.Prime 495206339 := by
  refine lucas_table 495206339 2 [(2,1), (11,1), (31,1), (726109,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_726109

private theorem prime_3121 : Nat.Prime 3121 := by
  refine lucas_table 3121 7 [(2,4), (3,1), (5,1), (13,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7691 : Nat.Prime 7691 := by
  refine lucas_table 7691 2 [(2,1), (5,1), (769,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_15383 : Nat.Prime 15383 := by
  refine lucas_table 15383 5 [(2,1), (7691,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · exact prime_7691

private theorem prime_949131101 : Nat.Prime 949131101 := by
  refine lucas_table 949131101 2 [(2,2), (5,2), (617,1), (15383,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_15383

private theorem prime_884977 : Nat.Prime 884977 := by
  refine lucas_table 884977 5 [(2,4), (3,1), (103,1), (179,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8761272301 : Nat.Prime 8761272301 := by
  refine lucas_table 8761272301 7 [(2,2), (3,2), (5,2), (11,1), (884977,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_884977

set_option maxRecDepth 8192 in
private theorem prime_66524768201671467209 : Nat.Prime 66524768201671467209 := by
  refine lucas_table 66524768201671467209 3 [(2,3), (949131101,1), (8761272301,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · exact prime_949131101
  · exact prime_8761272301

private theorem prime_119311 : Nat.Prime 119311 := by
  refine lucas_table 119311 3 [(2,1), (3,1), (5,1), (41,1), (97,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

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

private theorem prime_439492153 : Nat.Prime 439492153 := by
  refine lucas_table 439492153 10 [(2,3), (3,1), (11,1), (677,1), (2459,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2459

private theorem prime_2273 : Nat.Prime 2273 := by
  refine lucas_table 2273 3 [(2,5), (71,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1691113 : Nat.Prime 1691113 := by
  refine lucas_table 1691113 5 [(2,3), (3,1), (31,1), (2273,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2273

private theorem prime_27852631111 : Nat.Prime 27852631111 := by
  refine lucas_table 27852631111 7 [(2,1), (3,3), (5,1), (61,1), (1691113,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1691113

private theorem prime_14783 : Nat.Prime 14783 := by
  refine lucas_table 14783 5 [(2,1), (19,1), (389,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6652351 : Nat.Prime 6652351 := by
  refine lucas_table 6652351 6 [(2,1), (3,2), (5,2), (14783,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_14783

private theorem prime_361329096917 : Nat.Prime 361329096917 := by
  refine lucas_table 361329096917 2 [(2,2), (37,1), (367,1), (6652351,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6652351

private theorem prime_40123 : Nat.Prime 40123 := by
  refine lucas_table 40123 2 [(2,1), (3,3), (743,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_18938057 : Nat.Prime 18938057 := by
  refine lucas_table 18938057 3 [(2,3), (59,1), (40123,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_40123

private theorem prime_52274642984873 : Nat.Prime 52274642984873 := by
  refine lucas_table 52274642984873 3 [(2,3), (7,1), (11,1), (4481,1), (18938057,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4481
  · exact prime_18938057

set_option maxRecDepth 8192 in
private theorem prime_1054369591746980719012335693168393564449456027067610687031 : Nat.Prime 1054369591746980719012335693168393564449456027067610687031 := by
  refine lucas_table 1054369591746980719012335693168393564449456027067610687031 11 [(2,1), (5,1), (7,1), (13,1), (97,1), (433,1), (119311,1), (439492153,1), (27852631111,1), (361329096917,1), (52274642984873,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_119311
  · exact prime_439492153
  · exact prime_27852631111
  · exact prime_361329096917
  · exact prime_52274642984873

set_option maxRecDepth 8192 in
private theorem prime_682903246656598566441741132722599149164735938797642314940046667267680752881513216029271 : Nat.Prime 682903246656598566441741132722599149164735938797642314940046667267680752881513216029271 := by
  refine lucas_table 682903246656598566441741132722599149164735938797642314940046667267680752881513216029271 7 [(2,1), (5,1), (29,1), (31,1), (347,1), (3121,1), (66524768201671467209,1), (1054369591746980719012335693168393564449456027067610687031,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3121
  · exact prime_66524768201671467209
  · exact prime_1054369591746980719012335693168393564449456027067610687031

set_option maxRecDepth 8192 in
private theorem prime_262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921 : Nat.Prime 262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921 := by
  refine lucas_table 262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921 19 [(2,9), (3,1), (5,1), (101,1), (495206339,1), (682903246656598566441741132722599149164735938797642314940046667267680752881513216029271,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_495206339
  · exact prime_682903246656598566441741132722599149164735938797642314940046667267680752881513216029271

set_option maxRecDepth 8192 in
private theorem prime_524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 : Nat.Prime 524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 := by
  refine lucas_table 524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 17 [(2,10), (3,1), (5,1), (101,1), (495206339,1), (682903246656598566441741132722599149164735938797642314940046667267680752881513216029271,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_495206339
  · exact prime_682903246656598566441741132722599149164735938797642314940046667267680752881513216029271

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem no_half_order_1920 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : Repeats n S)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, weight S p ≤ 2101 / 2097) (hsmall : SmallAllowed n)
    (h5 : 5 ∣ n) (hr : 7681 ∈ S) (hF : 5704689200685129054721 ∈ S)
    (hres : padicValNat 2 n % (2*1920) = 1920) : False := by
  have hcardMax : S.card ≤ 11 := by
    have hw := weight_num_bound (fun p hp => (hmin p hp).2) hcap hr
    by_contra! h
    have hh : (12 : ℚ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hw, hh]
  have hmin128 : ∀ p ∈ S, 128 ≤ p := fun p hp => (hmin p hp).1
  have hseed {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^1920+1) : p ∣ n :=
    seed_member hn (by omega) hres hp hp2 hd
  have force {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^1920+1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqSmall : q < 1899) (hqAllowed : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783))
      (hsrc : q ∣ p+1) : p ∈ S :=
    repeat_from_forbidden hn hS hp hp2 (hseed hp hp2 hd) hq hq2 hsrc
      (fun hnq => hqAllowed (hsmall q hq hnq hqSmall))
  have h23569921 : 23569921 ∈ S := force prime_23569921 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  have h85329633085441 : 85329633085441 ∈ S := force prime_85329633085441 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 107) (by decide) (by decide) (by decide) (by decide +kernel)
  have h59649589127497217 : 59649589127497217 ∈ S := force prime_59649589127497217 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 733) (by decide) (by decide) (by decide) (by decide +kernel)
  have h945929930653739550435841 : 945929930653739550435841 ∈ S := force prime_945929930653739550435841 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 229) (by decide) (by decide) (by decide) (by decide +kernel)
  have h7771646317471635593256655841281 : 7771646317471635593256655841281 ∈ S := force prime_7771646317471635593256655841281 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 131) (by decide) (by decide) (by decide) (by decide +kernel)
  have h5189667641633884250428103426001434457601 : 5189667641633884250428103426001434457601 ∈ S := force prime_5189667641633884250428103426001434457601 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide) (by decide +kernel)
  have h331192380488114152600457428497953408512758882817 : 331192380488114152600457428497953408512758882817 ∈ S := force prime_331192380488114152600457428497953408512758882817 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 67) (by decide) (by decide) (by decide) (by decide +kernel)
  let fixed : Finset ℕ := {7681, 23569921, 85329633085441, 59649589127497217, 5704689200685129054721, 945929930653739550435841, 7771646317471635593256655841281, 5189667641633884250428103426001434457601, 331192380488114152600457428497953408512758882817}
  have hfixed : fixed ⊆ S := by
    simp [fixed, Finset.insert_subset_iff, hr, hF, h23569921, h85329633085441, h59649589127497217, h945929930653739550435841, h7771646317471635593256655841281, h5189667641633884250428103426001434457601, h331192380488114152600457428497953408512758882817]
  have hcard9 : 9 ≤ S.card := by
    have he : fixed.card = 9 := by decide +kernel
    exact he ▸ Finset.card_le_card hfixed
  have hsmall4909 : 4909 ∉ S := by
    intro hp
    have hw := weight_num_bound (fun p hp => (hmin p hp).2) hcap hp
    have hh : (9 : ℚ) ≤ S.card := by exact_mod_cast hcard9
    linarith only [hw, hh]
  have hp328 : 3288416281349499632641 ∈ S := by
    have hp := prime_3288416281349499632641
    have hpn := hseed hp (by decide) (by decide +kernel)
    refine member_after_excluding_simple hn.2.ne' hS hp (by decide) hpn ?_
    intro he
    have hq := prime_4909
    have hqn := next_prime hn hp hpn he hq (by decide) (by decide +kernel)
    have hqe := simple_factorization hn.2.ne' hS hq (by decide) hqn hsmall4909
    have hb := next_prime hn hq hqn hqe (by norm_num : Nat.Prime 491) (by decide) (by decide)
    have hf := hsmall 491 (by norm_num) hb (by decide)
    norm_num at hf
  let forced : Finset ℕ := insert 3288416281349499632641 fixed
  have hforced : forced ⊆ S := Finset.insert_subset hp328 hfixed
  have hcard10 : forced.card = 10 := by decide +kernel
  have first : ∃ u ∈ S, u = 349621839326921795694385454593 ∨ u = 3812929517 := by
    by_cases hp : 349621839326921795694385454593 ∈ S
    · exact ⟨_, hp, Or.inl rfl⟩
    have hprime := prime_349621839326921795694385454593
    have hpn := hseed hprime (by decide) (by decide +kernel)
    have he := simple_factorization hn.2.ne' hS hprime (by decide) hpn hp
    have hq := prime_3812929517
    have hqn := next_prime hn hprime hpn he hq (by decide) (by decide +kernel)
    exact ⟨_, charge_repeats hn hS hmin128 h5 hq (by decide) (by decide) hqn (by decide), Or.inr rfl⟩
  have second : ∃ v ∈ S, v = 524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 ∨ v = 262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921 := by
    by_cases hp : 524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841 ∈ S
    · exact ⟨_, hp, Or.inl rfl⟩
    have hprime := prime_524635847938112176040548626359015641335717319795577238127219153509345963788958780049722044676645411841
    have hpn := hseed hprime (by decide) (by decide +kernel)
    have he := simple_factorization hn.2.ne' hS hprime (by decide) hpn hp
    have hq := prime_262317923969056088020274313179507820667858659897788619063609576754672981894479390024861022338322705921
    have hqn := next_prime hn hprime hpn he hq (by decide) (by decide +kernel)
    have hno11 : ¬ 11 ∣ n := by
      intro hz
      have hf := hsmall 11 (by norm_num) hz (by decide)
      norm_num at hf
    exact ⟨_, repeat_from_forbidden hn hS hq (by decide) hqn (by norm_num : Nat.Prime 11)
      (by decide) (by decide +kernel) hno11, Or.inr rfl⟩
  obtain ⟨u, hu, huCases⟩ := first
  obtain ⟨v, hv, hvCases⟩ := second
  have huOut : u ∉ forced := by rcases huCases with rfl | rfl <;> decide +kernel
  have hvOut : v ∉ forced := by rcases hvCases with rfl | rfl <;> decide +kernel
  have huv : u ≠ v := by rcases huCases with rfl | rfl <;> rcases hvCases with rfl | rfl <;> decide
  have h := card_add_two hforced hcard10 hu hv huOut hvOut huv
  omega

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

private theorem prime_444929 : Nat.Prime 444929 := by
  refine lucas_table 444929 3 [(2,9), (11,1), (79,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_92641 : Nat.Prime 92641 := by
  refine lucas_table 92641 11 [(2,5), (3,1), (5,1), (193,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1233948474881 : Nat.Prime 1233948474881 := by
  refine lucas_table 1233948474881 13 [(2,9), (5,1), (11,2), (43,1), (92641,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_92641

private theorem prime_118273 : Nat.Prime 118273 := by
  refine lucas_table 118273 5 [(2,9), (3,1), (7,1), (11,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num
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

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem excluded_multipliers {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hcap : ∏ p ∈ S, ((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ)) ≤ 2101/2097)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 1899 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=991 ∨ p=1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hF : 59649589127497217 ∈ S) (hF2 : 5704689200685129054721 ∈ S)
    (ha : padicValNat 2 n % 256 = 128) :
    ¬15 ∣ padicValNat 2 n ∧ ¬63 ∣ padicValNat 2 n ∧ ¬231 ∣ padicValNat 2 n := by
  have seed {d p : ℕ} (hres : padicValNat 2 n % (2*d) = d) (hp : p.Prime)
      (hp2 : p ≠ 2) (hd : p ∣ 2^d+1) : p ∣ n := seed_member hn (by omega) hres hp hp2 hd
  have force {d p q : ℕ} (hres : padicValNat 2 n % (2*d) = d)
      (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^d+1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqSmall : q < 1899) (hqAllowed : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783))
      (hsrc : q ∣ p+1) : p ∈ S :=
    repeat_from_forbidden hn hS hp hp2 (seed hres hp hp2 hd) hq hq2 hsrc
      (fun hnq => hqAllowed (hsmall q hq hnq hqSmall))
  have force10753 (hres : padicValNat 2 n % (2*896) = 896) : 10753 ∈ S :=
    force hres prime_10753 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 283) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · intro h15
    have hres : padicValNat 2 n % (2*1920) = 1920 := by omega
    have hp := force hres prime_7681 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide) (by decide)
    exact no_half_order_1920 hn hS hmin hcap hsmall h5 hp hF2 hres
  · intro h63
    have hres : padicValNat 2 n % (2*896) = 896 := by omega
    obtain ⟨_,_,_,_,h9,_⟩ := half_order_896_restrictions hn hS hmin hcap hsmall h5 h19
      (force10753 hres) hF hF2 hres
    exact h9 (by omega)
  · intro h231
    have h896 : padicValNat 2 n % (2*896) = 896 := by omega
    have h1408 : padicValNat 2 n % (2*1408) = 1408 := by omega
    have h2688 : padicValNat 2 n % (2*2688) = 2688 := by omega
    have h29568 : padicValNat 2 n % (2*29568) = 29568 := by omega
    have h10753 := force10753 h896
    obtain ⟨hbase,_,_,_,_,_⟩ := half_order_896_restrictions hn hS hmin hcap hsmall h5 h19 h10753 hF hF2 h896
    have hmin128 : ∀ p ∈ S, 128 ≤ p := fun p hp => (hmin p hp).1
    have repeat_charge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
        (hd : p ∣ 2^1408+1) (hmod : p%3=2) : p ∈ S :=
      charge_repeats hn hS hmin128 h5 hp hp2 hp5 (seed h1408 hp hp2 hd) hmod
    have h444 := repeat_charge prime_444929 (by decide) (by decide) (by decide +kernel) (by decide)
    have h123 := repeat_charge prime_1233948474881 (by decide) (by decide) (by decide +kernel) (by decide)
    have h118 := force h29568 prime_118273 (by decide)
      (dvd_pow_add_one_bits (by decide) (bitsOf 29568 15) (by decide +kernel) (by decide +kernel))
      (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide)
    have h496 := force h2688 prime_496957441 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 331) (by decide) (by decide) (by decide) (by decide)
    have h270 := force h2688 prime_2709729793 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 149) (by decide) (by decide) (by decide) (by decide)
    have h244 := force h2688 prime_244268424828298753 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide)
    have h919 := force h2688 prime_91943664049807747052780771329 (by decide) (by decide +kernel)
      (by norm_num : Nat.Prime 29) (by decide) (by decide) (by decide) (by decide)
    let T : Finset ℕ := {118273,444929,1233948474881,496957441,2709729793,
      244268424828298753,91943664049807747052780771329}
    have hT : T ⊆ S := by
      simp [T, Finset.insert_subset_iff, h118, h444, h123, h496, h270, h244, h919]
    have h16 : 16 ≤ S.card := by
      have hc : (({10753, 48919385089, 59649589127497217, 39257233394241687553, 5704689200685129054721, 328516339886958171419482857961643272193, 12914340854285079433782775726161803964147713, 77338582801985556033595814340666648061420033, 229129451218312636212271855141890456413162628857895305855807471764733953} : Finset ℕ) ∪ T).card = 16 := by decide +kernel
      exact hc ▸ Finset.card_le_card (Finset.union_subset hbase hT)
    have hpair : ({10753,118273} : Finset ℕ) ⊆ S := Finset.insert_subset h10753 (Finset.singleton_subset_iff.mpr h118)
    have hbad := subset_weight hpair h16 (fun p hp => (hmin p hp).2) hcap
    norm_num [Finset.prod_insert] at hbad

def H1 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
      4 ≤ S.card → ¬15 ∣ padicValNat 2 n → ¬63 ∣ padicValNat 2 n → ¬231 ∣ padicValNat 2 n →
      (∃ d : ℕ, (r, d) ∈ [(18433, 1152), (133633, 33408), (170497, 42624), (202753, 12672), (211969, 26496), (216577, 54144), (235009, 19584)] ∧ padicValNat 2 n % (2*d) = d) →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
      59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
      n.factorization 59649589127497217 % 128 ≠ 64 →
      n.factorization 59649589127497217 % 256 ≠ 128 →
      5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
      4 ≤ S.card → ¬15 ∣ padicValNat 2 n → ¬63 ∣ padicValNat 2 n → ¬231 ∣ padicValNat 2 n →
      (∃ d : ℕ, (r, d) ∈ [(26113, 6528), (58369, 7296)] ∧ padicValNat 2 n % (2*d) = d) →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1.H2 := by
  intro hOne hTwo r
  obtain ⟨A1,b1⟩ := hOne r
  obtain ⟨A2,b2⟩ := hTwo r
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsq S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 hc4 hcase
  obtain ⟨h15,h63,h231⟩ := excluded_multipliers hn hS hmin hcap hsmall h5 h19 hF hF2 hmod
  obtain ⟨d,hpair,hres⟩ := hcase
  let keep1 : List (ℕ × ℕ) := [(18433, 1152), (133633, 33408), (170497, 42624), (202753, 12672), (211969, 26496), (216577, 54144), (235009, 19584)]
  let keep2 : List (ℕ × ℕ) := [(26113, 6528), (58369, 7296)]
  let removed : List (ℕ × ℕ) := [(15361, 1920), (32257, 8064), (118273, 29568), (138241, 17280)]
  have hdiv : d ∣ padicValNat 2 n := by
    refine ⟨2*(padicValNat 2 n / (2*d))+1, ?_⟩
    have he := Nat.div_add_mod (padicValNat 2 n) (2*d)
    rw [hres] at he
    nlinarith only [he]
  have hnot : (r,d) ∉ removed := by
    intro hh
    have hsmall_table : ∀ p ∈ removed, 15 ∣ p.2 ∨ 63 ∣ p.2 ∨ 231 ∣ p.2 := by decide +kernel
    rcases hsmall_table (r,d) hh with hh | hh | hh
    · exact h15 (hh.trans hdiv)
    · exact h63 (hh.trans hdiv)
    · exact h231 (hh.trans hdiv)
  have htable : ∀ p ∈ ([(15361, 1920), (18433, 1152), (26113, 6528), (32257, 8064), (58369, 7296), (118273, 29568), (133633, 33408), (138241, 17280), (170497, 42624), (202753, 12672), (211969, 26496), (216577, 54144), (235009, 19584)] : List (ℕ × ℕ)), p ∈ keep1 ++ keep2 ∨ p ∈ removed := by decide +kernel
  have hkept := List.mem_append.mp ((htable (r,d) hpair).resolve_right hnot)
  rcases hkept with h1 | h2
  · exact (b1 n hn hnsq S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 hc4 h15 h63 h231
      ⟨d,h1,hres⟩).trans (le_max_left _ _)
  · exact (b2 n hn hnsq S hS hmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 hc4 h15 h63 h231
      ⟨d,h2,hres⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H2_R1
