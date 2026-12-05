import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H2_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Factorial

/-! Uniform bound for the direct half-orders 16128 and 19968 in Erdős 1052. -/

/-!
The seed and small-supplier lemmas and the Lucas certificate checker below
are from @Draconna's #60860, also used in #65115. The three new seed
primes and the splitting of the 1792-layer were identified using FactorDB.
Each primality, divisibility, residue, and coprimality certificate is
checked in Lean. The block argument follows @AlfredMelson's #48008.
-/
namespace Nine16128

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

private theorem prime_978918700033 : Nat.Prime 978918700033 := by
  refine lucas_table 978918700033 10 [(2,10), (3,2), (7,1), (13,1), (683,1), (1709,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_414331 : Nat.Prime 414331 := by
  refine lucas_table 414331 7 [(2,1), (3,1), (5,1), (7,1), (1973,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_177099574299649 : Nat.Prime 177099574299649 := by
  refine lucas_table 177099574299649 17 [(2,10), (3,1), (7,1), (11,1), (13,1), (139,1), (414331,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_414331

private theorem prime_5407 : Nat.Prime 5407 := by
  refine lucas_table 5407 3 [(2,1), (3,1), (17,1), (53,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_55889 : Nat.Prime 55889 := by
  refine lucas_table 55889 3 [(2,4), (7,1), (499,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_92216851 : Nat.Prime 92216851 := by
  refine lucas_table 92216851 3 [(2,1), (3,1), (5,2), (11,1), (55889,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_55889

private theorem prime_4106600808733 : Nat.Prime 4106600808733 := by
  refine lucas_table 4106600808733 2 [(2,2), (3,2), (1237,1), (92216851,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_92216851

private theorem prime_2220842644284984664160257 : Nat.Prime 2220842644284984664160257 := by
  refine lucas_table 2220842644284984664160257 5 [(2,11), (3,1), (73,1), (223,1), (5407,1), (4106600808733,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5407
  · exact prime_4106600808733


private theorem power_divisor {b k : ℕ} (h : b ∣ (1 <<< k : ℕ)+1) : b ∣ 2^k+1 :=
  Nat.one_shiftLeft k ▸ h

set_option maxRecDepth 8000 in
private theorem blocks : ∃ b : Fin 3 → ℕ,
    (∀ i, b i % 3 = 2 ∧ b i ∣ (1 <<< 1792 : ℕ)+1) ∧
    ∀ i j, i ≠ j → Nat.Coprime (b i) (b j) := by
  let d := 39408279234713721262395113721857
  let xs : List ℕ := [1238926361552897, d, ((1 <<< 1792)+1)/(((1 <<< 256)+1)*d)]
  let b (i : Fin 3) := xs[i.val]?.getD 0
  exact ⟨b, by decide +kernel, by decide +kernel⟩

private theorem three_residue_two {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (h5 : 5 ∣ n)
    (hres : padicValNat 2 n % (2*1792) = 1792) :
    ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 3 ∧ ∀ p ∈ U, p%3 = 2 := by
  classical
  obtain ⟨b,hb,hcop⟩ := blocks
  have hex (i : Fin 3) := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 (b i) (hb i).1
  choose q qp qd qmod using hex
  have inj : Function.Injective q := by
    intro i j he
    by_contra hij
    have h := Nat.dvd_gcd (qd i) (he ▸ qd j : q i ∣ b j)
    rw [(hcop i j hij).gcd_eq_one] at h
    exact (qp i).not_dvd_one h
  have hmem (i : Fin 3) : q i ∈ S := by
    have dv := (qd i).trans (hb i).2
    have neq2 : q i ≠ 2 := fun h => (by decide +kernel : ¬ (2:ℕ) ∣ (1 <<< 1792 : ℕ)+1) (h ▸ dv)
    have neq5 : q i ≠ 5 := fun h => (by decide +kernel : ¬ (5:ℕ) ∣ (1 <<< 1792 : ℕ)+1) (h ▸ dv)
    exact charge_repeats hn hS hmin h5 (qp i) neq2 neq5
      (seed_member hn (by omega) hres (qp i) neq2 (power_divisor dv)) (qmod i)
  refine ⟨Finset.univ.image q, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hmem i
  · rw [Finset.card_image_of_injective _ inj]
    simp
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact qmod i

theorem card_le {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h64513 : 64513 ∈ S)
    (h101377 : 101377 ∈ S) (h1376257 : 1376257 ∈ S)
    (hres : padicValNat 2 n % (2*16128) = 16128) : 9 ≤ S.card := by
  classical
  have seed {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ (1 <<< 16128 : ℕ)+1) : p ∣ n :=
    seed_member hn (by omega) hres hp h2 (power_divisor hd)
  have force {p v : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ (1 <<< 16128 : ℕ)+1)
      (hv : v.Prime) (hv2 : v ≠ 2) (hvd : v ∣ p+1) (hvn : ¬v ∣ n) : p ∈ S :=
    repeat_from_forbidden hn hS hp h2 (seed hp h2 hd) hv hv2 hvd hvn
  have h11 : ¬11 ∣ n := fun h => (by decide :
      ¬ (11 = 2 ∨ 11 = 3 ∨ 11 = 5 ∨ 11 = 7 ∨ 11 = 19 ∨ 11 = 31 ∨ 11 = 223 ∨ 11 = 991 ∨ 11 = 1783))
    (hsmall 11 (by norm_num) h (by decide))
  have h151 : ¬151 ∣ n := fun h => (by decide :
      ¬ (151 = 2 ∨ 151 = 3 ∨ 151 = 5 ∨ 151 = 7 ∨ 151 = 19 ∨ 151 = 31 ∨ 151 = 223 ∨ 151 = 991 ∨ 151 = 1783))
    (hsmall 151 (by norm_num) h (by decide))
  have h978 : 978918700033 ∈ S := force prime_978918700033 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) h11
  have h222 : 2220842644284984664160257 ∈ S := force prime_2220842644284984664160257 (by decide) (by decide +kernel)
    (by norm_num : Nat.Prime 151) (by decide) (by decide +kernel) h151
  have hn177 := seed prime_177099574299649 (by decide) (by decide +kernel)
  have h177 : 177099574299649 ∈ S := by
    refine member_after_excluding_simple hn.2.ne' hS prime_177099574299649 (by decide) hn177 ?_
    intro he
    apply no_repeated_small_supplier hn hS hmin (by norm_num : Nat.Prime 19) (by decide) h19
      (by decide) prime_177099574299649 hn177 (by decide) (by norm_num : Nat.Prime 5)
      (by decide) (by decide) (by decide)
    rw [he, pow_one]
    decide
  let K : Finset ℕ := {64513, 101377, 1376257, 978918700033, 177099574299649, 2220842644284984664160257}
  have sub : K ⊆ S := by
    simp [K, Finset.insert_subset_iff, h64513, h101377, h1376257, h978, h177, h222]
  have card : K.card=6 := by decide +kernel
  obtain ⟨U,hUS,hUc,hUmod⟩ := three_residue_two hn hS hmin h5 (by omega)
  have disj : Disjoint K U := by
    apply Finset.disjoint_left.mpr
    intro p hp hu
    have two := hUmod p hu
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h|h|h|h|h|h <;> subst p <;> omega
  calc
    9 = K.card+U.card := by rw [card,hUc]
    _ = (K ∪ U).card := (Finset.card_union_of_disjoint disj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.union_subset sub hUS)

end Nine16128

namespace Blocks54310

private theorem power_divisor {b k : ℕ} (h : b ∣ (1 <<< k : ℕ)+1) : b ∣ 2^k+1 :=
  Nat.one_shiftLeft k ▸ h

private theorem shift_divisor {b k : ℕ} (h : b ∣ 2^k+1) : b ∣ (1 <<< k : ℕ)+1 :=
  (Nat.one_shiftLeft k).symm ▸ h

/- The smallest prime factor of the ninth Fermat number is greater than 32768.
The order argument follows the sieve in FermatCount49169. -/
private theorem small_sieve : ∀ i : Fin 32,
    ((1024*i.val+1) ∣ (1 <<< 512 : ℕ)+1) → i.val = 0 := by decide

private theorem pow_neg_one {p a : ℕ} (hd : p ∣ 2^a+1) : (2 : ZMod p)^a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem small_prime {p : ℕ} (hp : p.Prime) (hd : p ∣ 2^512+1) :
    32768 ≤ p := by
  by_contra small
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ (2:ℕ) ∣ (1 <<< 512 : ℕ)+1) (shift_divisor hd)
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hz : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact (not_le_of_gt hpgt) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  have hpow : (2 : ZMod p)^512 = -1 := pow_neg_one hd
  have hnot : (2 : ZMod p)^(2^9 : ℕ) ≠ 1 := by
    rw [show (2:ℕ)^9 = 512 by decide, hpow]
    let _ : Fact (2 < p) := ⟨hpgt⟩
    exact ZMod.neg_one_ne_one
  have hfull : (2 : ZMod p)^(2^(9+1) : ℕ) = 1 := by
    rw [pow_succ (2:ℕ) 9, pow_mul, show (2:ℕ)^9 = 512 by decide, hpow]
    exact neg_one_sq
  have ho : orderOf (2:ZMod p) = (2:ℕ)^(9+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=9) hnot hfull
  let unitTwo : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) htwo
  have huOrder : orderOf unitTwo ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card (x := unitTwo)
  rw [← orderOf_units, Fintype.card_units, ZMod.card] at huOrder
  have horder : orderOf (2 : ZMod p) ∣ p-1 := huOrder
  rw [ho, show (2:ℕ)^(9+1) = 1024 by decide] at horder
  obtain ⟨u, hu⟩ := horder
  have hpu : p = 1024*u+1 := by omega
  have huSmall : u < 32 := by omega
  have hd' : 1024*u+1 ∣ (1 <<< 512 : ℕ)+1 := by
    rw [← hpu]
    exact shift_divisor hd
  have hx := small_sieve ⟨u,huSmall⟩ hd'
  change u = 0 at hx
  omega

/-- The two coprime cofactors of 2424833 in the ninth Fermat number.
Only their residues and divisibility are used. -/
private abbrev blockB : ℕ := 7455602825647884208337395736200454918783366342657
private abbrev blockC : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
private abbrev fixed : Finset ℕ :=
  {79873, 2424833, 3993601, 618289153, 88411008890881,
    10259749374292951523157004642279801700591617}

private theorem certify_root {b p : ℕ} (hp : p.Prime) (hd : p ∣ b) (h3 : p % 3 = 2)
    (hseed : b ∣ (1 <<< 512 : ℕ)+1) (hfixed : ∀ q ∈ fixed, ¬ q ∣ b) :
    p.Prime ∧ p % 3 = 2 ∧ p ∣ 2^19968+1 ∧ 32768 ≤ p ∧ p ∉ fixed := by
  have h512 := power_divisor (hd.trans hseed)
  have hlift : (1 <<< 512 : ℕ)+1 ∣ (1 <<< 19968 : ℕ)+1 := by decide
  exact ⟨hp, h3, power_divisor ((hd.trans hseed).trans hlift), small_prime hp h512,
    fun h => hfixed p h hd⟩

theorem representatives
    (residue_prime : ∀ b : ℕ, b % 3 = 2 → ∃ p, p.Prime ∧ p ∣ b ∧ p % 3 = 2) :
    ∃ z w : ℕ, z ≠ w ∧ ∀ p ∈ ({z,w} : Finset ℕ),
      p.Prime ∧ p % 3 = 2 ∧ p ∣ 2^19968+1 ∧ 32768 ≤ p ∧
        p ∉ ({79873,2424833,3993601,618289153,88411008890881,
          10259749374292951523157004642279801700591617} : Finset ℕ) := by
  obtain ⟨z,hzp,hz,hz3⟩ := residue_prime blockB (by decide)
  obtain ⟨w,hwp,hw,hw3⟩ := residue_prime blockC (by decide)
  have hne : z ≠ w := by
    rintro rfl
    have hboth := Nat.dvd_gcd hz hw
    rw [show Nat.gcd blockB blockC = 1 by decide] at hboth
    exact hzp.not_dvd_one hboth
  refine ⟨z,w,hne,?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact certify_root hzp hz hz3 (by decide) (by decide)
  · exact certify_root hwp hw hw3 (by decide) (by decide)

end Blocks54310

/-! The factors of the direct seed were identified using FactorDB. The Lucas criterion is as in the merged FermatNineData certificate. -/
namespace B19968
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1 (lift_odd_dvd)

private theorem lucas {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

private theorem prime_618289153 : Nat.Prime 618289153 := by
  apply lucas (14 : ZMod 618289153) [(2,11), (3,1), (13,1), (7741,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private theorem prime_73793911 : Nat.Prime 73793911 := by
  apply lucas (3 : ZMod 73793911) [(2,1), (3,1), (5,1), (19,1), (37,1), (3499,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private theorem prime_88411008890881 : Nat.Prime 88411008890881 := by
  apply lucas (21 : ZMod 88411008890881) [(2,11), (3,2), (5,1), (13,1), (73793911,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_73793911, by reduce_mod_char; decide⟩

private theorem prime_18395203 : Nat.Prime 18395203 := by
  apply lucas (2 : ZMod 18395203) [(2,1), (3,1), (7,1), (163,1), (2687,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private theorem prime_20860160203 : Nat.Prime 20860160203 := by
  apply lucas (2 : ZMod 20860160203) [(2,1), (3,4), (7,1), (18395203,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_18395203, by reduce_mod_char; decide⟩

private theorem prime_31327 : Nat.Prime 31327 := by
  apply lucas (6 : ZMod 31327) [(2,1), (3,1), (23,1), (227,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private theorem prime_7365290971 : Nat.Prime 7365290971 := by
  apply lucas (10 : ZMod 7365290971) [(2,1), (3,1), (5,1), (17,1), (461,1), (31327,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_31327, by reduce_mod_char; decide⟩

private theorem prime_116975551201423 : Nat.Prime 116975551201423 := by
  apply lucas (3 : ZMod 116975551201423) [(2,1), (3,1), (2647,1), (7365290971,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_7365290971, by reduce_mod_char; decide⟩

private theorem prime_47693050184150210064839 : Nat.Prime 47693050184150210064839 := by
  apply lucas (11 : ZMod 47693050184150210064839) [(2,1), (17,1), (1657,1), (7237,1), (116975551201423,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_116975551201423, by reduce_mod_char; decide⟩

private theorem prime_10259749374292951523157004642279801700591617 : Nat.Prime 10259749374292951523157004642279801700591617 := by
  apply lucas (5 : ZMod 10259749374292951523157004642279801700591617) [(2,11), (3,2), (7,1), (257,1), (311,1), (20860160203,1), (47693050184150210064839,1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_20860160203, by reduce_mod_char; decide⟩
  · exact ⟨prime_47693050184150210064839, by reduce_mod_char; decide⟩

def fixed : Finset ℕ := {79873,2424833,3993601,618289153,88411008890881,10259749374292951523157004642279801700591617}

private theorem ninth {S : Finset ℕ} {z w : ℕ} (hsub : fixed ⊆ S)
    (hz : z ∈ S) (hw : w ∈ S) (hnz : z ∉ fixed) (hnw : w ∉ fixed) (hne : z ≠ w)
    (hzlo : 32768 ≤ z) (hwlo : 32768 ≤ w)
    (hthick : (2501:ℚ)/2500 < ∏ p ∈ S, (1+5/(p:ℚ))) : 9 ≤ S.card := by
  classical
  let f := fun p : ℕ => (1:ℚ)+5/(p:ℚ)
  have hzw : z ∉ insert w fixed := by simp [hne,hnz]
  have ht : insert z (insert w fixed) ⊆ S :=
    Finset.insert_subset hz (Finset.insert_subset hw hsub)
  have hc : (insert z (insert w fixed)).card = 8 := by
    rw [Finset.card_insert_of_notMem hzw, Finset.card_insert_of_notMem hnw]
    decide
  by_contra! hle
  have heq := Finset.eq_of_subset_of_card_le ht (by omega)
  change 2501/2500 < ∏ p ∈ S, f p at hthick
  rw [← heq, Finset.prod_insert hzw, Finset.prod_insert hnw] at hthick
  have bound (p : ℕ) (h : 32768 ≤ p) : f p ≤ 1+5/(32768:ℚ) := by
    have cast : (32768:ℚ) ≤ p := by exact_mod_cast h
    dsimp [f]
    linarith [div_le_div_of_nonneg_left (by decide : (0:ℚ)≤5) (by decide : (0:ℚ)<32768) cast]
  have fpos (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have base : (∏ p ∈ fixed, f p) ≤ 100007/100000 := by norm_num [f, fixed, Finset.prod_insert]
  have ub := mul_le_mul (bound z hzlo)
    (mul_le_mul (bound w hwlo) base (Finset.prod_nonneg (fun p _ => fpos p)) (by norm_num))
    (mul_nonneg (fpos w) (Finset.prod_nonneg (fun p _ => fpos p))) (by norm_num)
  exact (not_lt_of_ge (ub.trans (by norm_num))) hthick

set_option maxRecDepth 20000 in
/-- The 19968 seed has six explicit repeated factors plus two large ternary
prime factors. Its thick product therefore needs at least one further member. -/
theorem support {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h5 : 5 ∣ n) (h798 : 79873 ∈ S) (h242 : 2424833 ∈ S) (h399 : 3993601 ∈ S)
    (hres : padicValNat 2 n % (2*19968) = 19968)
    (hthick : (2501:ℚ)/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (representatives : ∃ z w : ℕ, z ≠ w ∧ ∀ p ∈ ({z,w}:Finset ℕ),
      p.Prime ∧ p%3=2 ∧ p∣2^19968+1 ∧ 32768≤p ∧ p∉fixed) :
    fixed ⊆ S ∧ 9 ≤ S.card := by
  classical
  have ha : 1 ≤ padicValNat 2 n := by omega
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS (dvd_of_one_le_padicValNat ha)
  obtain ⟨closed,seed,uniq,_,_,sq,_,_⟩ := facts hP hK E
  have tiny (p : ℕ) (hp : p<128) : p∉S := fun m => (Nat.not_le_of_lt hp) (hmin p m)
  have simple_of_seed {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ 2^19968+1)
      (hnot : p ∉ S) : p ∈ P := seed p hp h2 hnot (lift_odd_dvd hres hd)
  have forbidden {p q : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ 2^19968+1)
      (hq : q.Prime) (hq2 : q≠2) (hlt : q<128) (hdq : q∣p+1) (hnq : ¬q∣n) : p ∈ S := by
    by_contra hnot
    have small := closed q hq hq2 (tiny q hlt) p (simple_of_seed hp h2 hd hnot) hdq
    exact hnq ((hmem _).mp small).2.2.1
  have h618 : 618289153 ∈ S := by
    by_contra hnot
    have h := simple_of_seed prime_618289153 (by decide) (by decide +kernel) hnot
    exact sq 7 (by decide) (by decide) (tiny 7 (by decide)) _ h (by decide)
  have h884 : 88411008890881 ∈ S := by
    apply forbidden prime_88411008890881 (by decide) (by decide +kernel) (q:=73)
      (by decide) (by decide) (by decide) (by decide)
    intro hd
    have := hsmall 73 (by decide) hd (by decide)
    omega
  have h102 : 10259749374292951523157004642279801700591617 ∈ S := by
    apply forbidden prime_10259749374292951523157004642279801700591617 (by decide)
      (by decide +kernel) (q:=17) (by decide) (by decide) (by decide) (by decide)
    intro hd
    have := hsmall 17 (by decide) hd (by decide)
    omega
  have hsub : fixed ⊆ S := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨z,w,hzw,hr⟩ := representatives
  have h5P := (hmem 5).mpr ⟨by decide, by decide, h5, tiny 5 (by decide)⟩
  have inS (p : ℕ) (hm : p ∈ ({z,w}:Finset ℕ)) : p∈S := by
    obtain ⟨hp,h3,hd,hlo,_⟩ := hr p hm
    by_contra hnot
    have h := simple_of_seed hp (by omega) hd hnot
    have he := uniq 3 (by decide) (by decide) (tiny 3 (by decide)) p h 5 h5P (by omega) (by decide)
    omega
  have hz : z ∈ ({z,w}:Finset ℕ) := by simp
  have hw : w ∈ ({z,w}:Finset ℕ) := by simp
  obtain ⟨_,_,_,hzlo,hnz⟩ := hr z hz
  obtain ⟨_,_,_,hwlo,hnw⟩ := hr w hw
  exact ⟨hsub,ninth hsub (inS z hz) (inS w hw) hnz hnw hzw hzlo hwlo hthick⟩

end B19968

namespace DirectCases54310
open Finset

/-- Extract just the two actual alternatives and their marked repeated primes. -/
theorem cases {r a n : ℕ} {S : Finset ℕ}
    (which : ∃ (d m : ℕ) (L : List (ℕ × ℕ)),
      (r,d,m,L) ∈ [(64513,16128,4,[(64513,1),(101377,4),(1376257,4)]),
        (79873,19968,4,[(79873,1),(2424833,4),(3993601,64)])] ∧
      a % (2*d)=d ∧ m≤S.card ∧ ∀ v∈L, v.1∈S ∧ v.2∣n.factorization v.1) :
    (r=64513 ∧ a%32256=16128 ∧ 64513∈S ∧ 101377∈S ∧ 1376257∈S) ∨
    (r=79873 ∧ a%39936=19968 ∧ 79873∈S ∧ 2424833∈S ∧ 3993601∈S) := by
  obtain ⟨d,m,L,h,res,_hc,members⟩ := which
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl ⟨rfl,res,(members (64513,1) (by simp)).1,
      (members (101377,4) (by simp)).1,(members (1376257,4) (by simp)).1⟩
  · exact Or.inr ⟨rfl,res,(members (79873,1) (by simp)).1,
      (members (2424833,4) (by simp)).1,(members (3993601,64) (by simp)).1⟩
end DirectCases54310

namespace UnitaryCore49169

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts K_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

def core : Finset ℕ := {3,5,7,19,31,223,991,1783}

structure SimpleData (n : ℕ) (S P : Finset ℕ) : Prop where
  mem_iff : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S
  core_sub : core ⊆ P
  large : ∀ p ∈ P, p ∉ core → 1899 ≤ p
  residue : ∀ p ∈ P, p ∉ core → p % 3 = 1
  divisor_mem : ∀ p ∈ P, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S ∨ q ∈ P
  unique_supplier : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r
  square_free_at : ∀ q ∈ P, ∀ p ∈ P, ¬ q*q ∣ p+1
  abundance : 2 ≤ (1 + 1/(2:ℚ)^(padicValNat 2 n)) *
      (∏ z ∈ S, (1 + 1/(z:ℚ)^2)) *
      (∏ p ∈ P \ core, (1 + 1/(p:ℚ))) * (67108864/33572107)

private theorem rational_balance {a K K' : ℕ} {P : Finset ℕ} (hK0 : 0 < K)
    (hpos : ∀ p ∈ P, 0 < p)
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * K * ∏ p ∈ P, p) :
    (1 + 1/(2:ℚ)^a) * ((K':ℚ)/K) * (∏ p ∈ P, (1 + 1/(p:ℚ))) = 2 := by
  -- The rational conversion in the ancestor's master theorem, extracted
  -- without its additional global product hypotheses (lines 950--969).
  have hKq : (0:ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ a + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (a + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

/-- The eight literal divisor hypotheses in H1, in the format of setup_forest. -/
theorem core_dvd {n : ℕ} (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n)
    (h1783 : 1783 ∣ n) : ∀ q ∈ core, q ∣ n := by
  intro q hq
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

set_option maxRecDepth 12000 in
theorem setup_forest {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : 1 ≤ padicValNat 2 n)
    (hmin : ∀ z ∈ S, 1899 ≤ z)
    (hcard : ∀ z ∈ S, S.card+3 ≤ z)
    (hcore : ∀ q ∈ core, q ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) :
    ∃ P : Finset ℕ, SimpleData n S P := by
  classical
  obtain ⟨K,K',P,hP,hK,_,hKr,E,hmem⟩ := setup7 h hS (dvd_of_one_le_padicValNat ha)
  obtain ⟨hclosed,_,hu,_,_,hsq,_,_⟩ := facts hP hK E
  have hN : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z := by
    intro z hz
    exact ⟨((hS z).mp hz).1, le_trans (by decide) (hmin z hz), hcard z hz⟩
  have hc : core ⊆ P := by
    have tab : ∀ q ∈ core, Nat.Prime q ∧ q ≠ 2 ∧ q < 1899 := by decide
    intro q hq
    obtain ⟨hp,h2,hlt⟩ := tab q hq
    exact (hmem q).mpr ⟨hp,h2,hcore q hq,fun hs => (Nat.not_le_of_lt hlt) (hmin q hs)⟩
  have huniq : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r := by
    intro q hq
    obtain ⟨hp,h2,_,hs⟩ := (hmem q).mp hq
    exact hu q hp h2 hs
  have h3 : 3 ∈ P := hc (by decide : 3 ∈ core)
  have h5 : 5 ∈ P := hc (by decide : 5 ∈ core)
  refine ⟨P,⟨hmem,hc,?_,?_,?_,huniq,?_,?_⟩⟩
  · intro p hp hout
    by_contra! hlt
    obtain ⟨hprime,h2,hd,_⟩ := (hmem p).mp hp
    rcases hsmall p hprime hd hlt with h|h|h|h|h|h|h|h|h
    · exact h2 h
    all_goals (subst p; exact hout (by decide))
  · intro p hp hout
    obtain ⟨hprime,_,_,_⟩ := (hmem p).mp hp
    have h0 : p%3 ≠ 0 := by
      intro h0
      have hd := Nat.dvd_of_mod_eq_zero h0
      have he : 3=p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hprime).mp hd
      exact hout (by rw [← he]; decide)
    have hbad : p%3 ≠ 2 := by
      intro hb
      have hd : 3 ∣ p+1 := by omega
      have he : p=5 := huniq 3 h3 p hp 5 h5 hd (by decide)
      exact hout (by rw [he]; decide)
    omega
  · intro p hp q hq h2 hd
    by_cases hs : q ∈ S
    · exact Or.inl hs
    · exact Or.inr (hclosed q hq h2 hs p hp hd)
  · intro q hq
    obtain ⟨hprime,h2,_,hs⟩ := (hmem q).mp hq
    exact hsq q hprime h2 hs
  · have bal := rational_balance (K_pos hN hK) (fun p hp => (hP p hp).1.pos) E
    have hnon : 0 ≤ ∏ p ∈ P, (1 + 1 / (p:ℚ)) :=
      Finset.prod_nonneg fun p _ => add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg p))
    have hmajor := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKr (add_nonneg (zero_le_one : (0:ℚ) ≤ 1) (one_div_nonneg.mpr (pow_nonneg (by decide : (0:ℚ) ≤ 2) (padicValNat 2 n))))) hnon
    rw [bal] at hmajor
    rw [← Finset.prod_sdiff hc (f := fun p : ℕ => 1+1/(p:ℚ))] at hmajor
    have coregain : (∏ p ∈ core, (1 + 1/(p:ℚ))) = 67108864/33572107 := by norm_num [core, Finset.prod_insert]
    rw [coregain] at hmajor
    simpa only [mul_assoc] using hmajor

/-- Members of the simple forest outside the core have no fresh 3, 5, 7,
31 or 223 slots. The prime 13 is absent from both parts of the support. -/
theorem outside_donor_bans {n : ℕ} {S P : Finset ℕ} (h : SimpleData n S P)
    (h13 : 13 ∉ S) {p : ℕ} (hp : p ∈ P) (hout : p ∉ core)
    {q : ℕ} (hq : q ∈ ({3,5,7,13,31,223} : Finset ℕ)) : ¬ q ∣ p+1 := by
  intro hd
  by_cases he : q=13
  · subst q
    rcases h.divisor_mem p hp 13 (by decide) (by decide) hd with hs | hP
    · exact h13 hs
    · have := h.large 13 hP (by decide)
      omega
  · have qs : ({3,5,7,31,223} : Finset ℕ) ⊆ core := by decide
    have hq' : q ∈ ({3,5,7,31,223} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      tauto
    have tab : ∀ c ∈ ({3,5,7,31,223} : Finset ℕ), ∃ t ∈ core, c ∣ t+1 := by decide
    obtain ⟨t,ht,hdt⟩ := tab q hq'
    have eq := h.unique_supplier q (h.core_sub (qs hq')) p hp t (h.core_sub ht) hd hdt
    exact hout (by rw [eq]; exact ht)

end UnitaryCore49169

namespace BaseCertificate49169
open Finset

def core : Finset ℕ := {3,5,7,19,31,223,991,1783}
def optional : Finset ℕ := {7927,8191,16381,37657,131071}
def initial : Finset ℕ := {19,991,1783}
def terminals : Finset ℕ := initial ∪ optional
def divisors : Finset ℕ := {3,5,7,11,13,17,19,23,29,37,47,67,71,83,167,181,317,461,769,1367}
def passes (p : ℕ) : Prop := ∀ d ∈ divisors, ¬ d ∣ p
instance (p : ℕ) : Decidable (passes p) := by unfold passes; infer_instance

def threshold : ℕ → ℕ
  | 19 => 216599
  | 991 => 2029567
  | 1783 => 228223
  | 8191 => 262111
  | 16381 => 622477
  | 131071 => 4194271
  | _ => 10000000

def free (X : Finset ℕ) : Finset ℕ :=
  (initial ∪ X).filter (fun q => ∀ p ∈ core ∪ X, ¬q ∣ p + 1)
def compatible (X : Finset ℕ) : Prop :=
  ∀ q ∈ core ∪ X, ((core ∪ X).filter (fun p => q ∣ p+1)).card ≤ 1
instance (X : Finset ℕ) : Decidable (compatible X) := by unfold compatible; infer_instance

/- Check the remaining terminal budgets, charging each simple denominator only once. -/
set_option maxRecDepth 800000 in
set_option maxHeartbeats 1600000 in
theorem base_budget {X : Finset ℕ} (hX : X ⊆ optional) (hc : compatible X) :
    (∑ p ∈ X, 1/(p:ℚ)) + (∑ q ∈ free X, 2/((threshold q:ℚ)-1)) +
      2/(2^19-2:ℚ) + 2001/(1000*2^23:ℚ) ≤ 343/1000000 := by
  have verify : ∀ X ∈ optional.powerset, compatible X →
      (∑ p ∈ X, 1/(p:ℚ)) + (∑ q ∈ free X, 2/((threshold q:ℚ)-1)) +
      2/(2^19-2:ℚ) + 2001/(1000*2^23:ℚ) ≤ 343/1000000 := by decide +kernel
  exact verify X (mem_powerset.mpr hX) hc

/- A head with only simple odd divisors has a squarefree odd part in the terminal set. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 3600000 in
theorem terminal_sieve : ∀ d ∈ terminals.powerset, ∀ u ∈ range 24,
    let p := 2^u * (∏ q ∈ d, q) - 1
    1 ≤ u → 1899 ≤ p → p%3=1 → p ∉ optional →
      ∀ q ∈ d, p < threshold q → ¬passes p := by
  decide

theorem terminal_min {q : ℕ} (hq : q ∈ terminals) :
    threshold q ≤ 2*q*5700-1 ∧ 2 ≤ threshold q ∧ threshold q ≤ 10000000 := by
  have verify : ∀ q ∈ terminals, threshold q ≤ 2*q*5700-1 ∧
      2 ≤ threshold q ∧ threshold q ≤ 10000000 := by decide
  exact verify q hq

theorem mersenne_sieve : ∀ u ∈ range 24, 1899 ≤ 2^u-1 → 2^u-1 ∉ optional →
    passes (2^u-1) → u=19 := by decide

end BaseCertificate49169

namespace BaseCertificate49169
open Finset

theorem lower_of_terminal_subset {p q u : ℕ} {D : Finset ℕ}
    (pp : passes p) (large : 1899 ≤ p) (pos : 1 ≤ u) (res : p%3=1) (outside : p ∉ optional)
    (dsub : D ⊆ terminals) (contains : q ∈ D)
    (factor : p+1 = 2^u * (∏ x ∈ D, x)) : threshold q ≤ p := by
  by_contra! small
  obtain ⟨_, _, lim⟩ := terminal_min (dsub contains)
  have mult : 1 ≤ ∏ x ∈ D, x := by
    apply Nat.succ_le_of_lt
    apply Finset.prod_pos (f:=fun x : ℕ => x)
    intro x hx
    have hx' := dsub hx
    have h : ∀ z ∈ terminals, 0 < z := by decide
    exact h _ hx'
  have pwr : 2^u ≤ p+1 := by
    rw [factor]
    simpa using Nat.mul_le_mul_left (2^u) mult
  have uk : u < 24 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) h
    change 16777216 ≤ 2^u at hpow
    omega
  have eq : 2^u * (∏ x ∈ D, x) - 1 = p := by omega
  have cert := terminal_sieve D (mem_powerset.mpr dsub) u (mem_range.mpr uk)
  dsimp only at cert
  rw [eq] at cert
  exact cert pos large res outside q contains small pp

/-- Sum a cost over heads with distinct available terminals. -/
theorem charge_to_terminals {H Q : Finset ℕ} {pick : ℕ → ℕ} {w : ℕ → ℚ}
    (mem : ∀ p ∈ H, pick p ∈ Q) (uniq : Set.InjOn pick H)
    (bound : ∀ p ∈ H, w p ≤ 2 / ((threshold (pick p) : ℚ)-1))
    (ht : Q ⊆ terminals) :
    (∑ p ∈ H, w p) ≤ ∑ q ∈ Q, 2/((threshold q : ℚ)-1) := by
  have sub : H.image pick ⊆ Q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem p hp
  calc
    _ ≤ ∑ p ∈ H, 2 / ((threshold (pick p):ℚ)-1) := sum_le_sum bound
    _ = ∑ q ∈ H.image pick, 2/((threshold q:ℚ)-1) := (sum_image (f := fun q => (2:ℚ)/((threshold q:ℚ)-1)) uniq).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => by
      have h : (2:ℚ) ≤ threshold q := by exact_mod_cast (terminal_min (ht hq)).2.1
      exact div_nonneg (by decide) (by linarith))

end BaseCertificate49169

namespace Forest49169

/-- Sum the edge inequalities. Each internal budget is used at most once. -/
theorem root_sum_bound (P : Finset ℕ) (g : ℕ → ℕ) (w U : ℕ → ℚ)
    (node : ∀ q ∈ P, w q ≤ U q)
    (edge : ∀ p ∈ P, g p ∈ P → w (g p) + U p ≤ U (g p))
    (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r) :
    (∑ p ∈ P, w p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), U p := by
  classical
  let D := P.filter (fun p => g p ∈ P)
  have sub : D.image g ⊆ P := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hp).2
  have inj : Set.InjOn g (D : Set ℕ) := by
    intro p hp r hr he
    exact unique p (Finset.mem_filter.mp hp).1 r (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp hp).2 he
  have compare : (∑ p ∈ D, U p) ≤ ∑ q ∈ P, (U q - w q) := calc
    _ ≤ ∑ p ∈ D, (U (g p) - w (g p)) := by
      apply Finset.sum_le_sum
      intro p hp
      linarith only [edge p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2]
    _ = ∑ q ∈ D.image g, (U q - w q) := (Finset.sum_image (f := fun q => U q - w q) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => sub_nonneg.mpr (node q hq))
  rw [Finset.sum_sub_distrib] at compare
  have split := Finset.sum_filter_add_sum_filter_not P (fun p => g p ∈ P) U
  change (∑ p ∈ D, U p) + (∑ p ∈ P.filter (fun p => g p ∉ P), U p) = _ at split
  linarith

/-- A direct application when every simple divisor of a successor has a unique supplier. -/
theorem successor_root_sum (P : Finset ℕ) (U : ℕ → ℚ)
    (positive : ∀ p ∈ P, 0 < p)
    (node : ∀ q ∈ P, 1/(q:ℚ) ≤ U q)
    (edge : ∀ p ∈ P, ∀ q ∈ P, q ∣ p+1 → 1/(q:ℚ) + U p ≤ U q)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∑ p ∈ P, 1/(p:ℚ)) ≤ ∑ p ∈ P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p+1), U p := by
  classical
  let has (p : ℕ) := ∃ q ∈ P, q ∣ p+1
  let g (p : ℕ) := if h : has p then h.choose else 0
  have zero : 0 ∉ P := fun h => (Nat.lt_irrefl 0) (positive 0 h)
  have member {p : ℕ} : g p ∈ P ↔ has p := by
    by_cases h : has p
    · simp [g,h,h.choose_spec.1]
    · simp [g,h,zero]
  have dvd {p : ℕ} (hp : g p ∈ P) : g p ∣ p+1 := by
    have h := member.mp hp
    simpa only [g,dif_pos h] using h.choose_spec.2
  have eq : P.filter (fun p => g p ∉ P) = P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p+1) := by
    ext p
    simp only [Finset.mem_filter,member,has,not_exists,not_and]
  rw [← eq]
  apply root_sum_bound P g _ U node
  · intro p hp hg
    exact edge p hp (g p) hg (dvd hg)
  · intro p hp r hr hg he
    have hgr : g r ∈ P := he ▸ hg
    exact unique (g p) hg p hp r hr (dvd hg) (by simpa only [he] using dvd hgr)

/-- A rational alternative to exponentiating a bound on the sum of the reciprocals. -/
theorem product_times_one_sub_sum (P : Finset ℕ) (w : ℕ → ℚ)
    (nonneg : ∀ p ∈ P, 0 ≤ w p) :
    (∏ p ∈ P, (1+w p)) * (1 - ∑ p ∈ P, w p) ≤ 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert t T ht ih =>
    have h₁ : 0 ≤ w t := nonneg t (Finset.mem_insert_self _ _)
    have hT (p) (hp : p ∈ T) : 0 ≤ w p := nonneg p (Finset.mem_insert_of_mem hp)
    have h₂ := Finset.sum_nonneg hT
    have hprod : 0 ≤ ∏ p ∈ T, (1+w p) :=
      Finset.prod_nonneg (fun p hp => by linarith [hT p hp])
    have point : (1+w t)*(1-(w t + ∑ p ∈ T, w p)) ≤ 1 - ∑ p ∈ T, w p := by
      nlinarith [sq_nonneg (w t),mul_nonneg h₁ h₂]
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    calc
      _ = (∏ p ∈ T, (1+w p)) * ((1+w t)*(1-(w t+∑ p ∈ T, w p))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left point hprod).trans (ih hT)

theorem product_le_of_sum (P : Finset ℕ) (w : ℕ → ℚ) (s : ℚ)
    (nonneg : ∀ p ∈ P, 0 ≤ w p) (bound : (∑ p ∈ P, w p) ≤ s) (small : s < 1) :
    (∏ p ∈ P, (1+w p)) ≤ 1/(1-s) := by
  have hprod : 0 ≤ ∏ p ∈ P, (1+w p) :=
    Finset.prod_nonneg (fun p hp => by linarith [nonneg p hp])
  apply (le_div_iff₀ (by linarith)).mpr
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left bound 1) hprod).trans
    (product_times_one_sub_sum P w nonneg)

end Forest49169

namespace HeadForest49169

def cap (p : ℕ) : ℚ := 2/((p:ℚ)-1)

def bound (eligible : ℕ → Bool) : ℕ → ℕ → ℚ
  | 0, p => cap p
  | d+1, p =>
    let child (j : ℕ) := if eligible (j*p-1) then bound eligible d (j*p-1) else 0
    1/(p:ℚ) + max (cap (38*p-1)) (max (child 2) (max (child 8) (child 32)))

private theorem cap_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ cap p := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by decide) (by linarith)

private theorem cap_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : cap b ≤ cap a := by
  have x : (2:ℚ) ≤ a := by exact_mod_cast ha
  have y : (a:ℚ) ≤ b := by exact_mod_cast hab
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

private theorem cap_step {p t : ℕ} (hp : 2 ≤ p) (ht : 2*p ≤ t+1) :
    1/(p:ℚ) + cap t ≤ cap p := by
  have x : (2:ℚ) ≤ p := by exact_mod_cast hp
  have y : 2*(p:ℚ) ≤ t+1 := by exact_mod_cast ht
  have u : 1/(p:ℚ) ≤ 1/((p:ℚ)-1) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  have v : cap t ≤ 1/((p:ℚ)-1) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  unfold cap at *
  linarith [show 2/((p:ℚ)-1) = 1/((p:ℚ)-1) + 1/((p:ℚ)-1) by ring]

private theorem half_children {p : ℕ} (hp : 2 ≤ p) :
    cap (38*p-1) ≤ cap (2*p-1) ∧ cap (8*p-1) ≤ cap (2*p-1) ∧
    cap (32*p-1) ≤ cap (2*p-1) := by
  exact ⟨cap_anti (by omega) (by omega),cap_anti (by omega) (by omega),cap_anti (by omega) (by omega)⟩

/-- The finite-depth bounds decrease as more divisibility information is used. -/
theorem bound_succ_le (ok : ℕ → Bool) (d p : ℕ) (hp : 2 ≤ p) : bound ok (d+1) p ≤ bound ok d p := by
  induction d generalizing p with
  | zero =>
    obtain ⟨h38,h8,h32⟩ := half_children hp
    have non := cap_nonneg (p:=2*p-1) (by omega)
    have high : max (cap (38*p-1))
        (max (if ok (2*p-1) then cap (2*p-1) else 0)
          (max (if ok (8*p-1) then cap (8*p-1) else 0)
            (if ok (32*p-1) then cap (32*p-1) else 0))) ≤ cap (2*p-1) := by
      apply max_le h38
      apply max_le (by split <;> first | assumption | rfl)
      exact max_le (by split <;> assumption) (by split <;> assumption)
    exact (add_le_add (le_refl (1/(p:ℚ))) high).trans (cap_step (t:=2*p-1) hp (by omega))
  | succ d ih =>
    change 1/(p:ℚ) + _ ≤ 1/(p:ℚ) + _
    apply add_le_add le_rfl
    apply max_le_max le_rfl
    have cmp (q : ℕ) (hq : 2 ≤ q) :
        (if ok q then bound ok (d+1) q else 0) ≤ (if ok q then bound ok d q else 0) := by
      cases h : ok q <;> simp [ih q hq]
    exact max_le_max (cmp (2*p-1) (by omega)) (max_le_max (cmp (8*p-1) (by omega))
      (cmp (32*p-1) (by omega)))

theorem bound_le_cap (ok : ℕ → Bool) (d p : ℕ) (hp : 2 ≤ p) : bound ok d p ≤ cap p := by
  induction d with
  | zero => rfl
  | succ d ih => exact (bound_succ_le ok d p hp).trans ih

theorem node (ok : ℕ → Bool) (d p : ℕ) (hp : 2 ≤ p) : 1/(p:ℚ) ≤ bound ok d p := by
  cases d with
  | zero =>
    have := cap_nonneg (p:=2*p-1) (by omega)
    have h := cap_step (p:=p) (t:=2*p-1) hp (by omega)
    exact le_trans (le_add_of_nonneg_right this) h
  | succ d =>
    apply le_add_of_nonneg_right
    exact le_trans (cap_nonneg (p:=38*p-1) (by omega)) (le_max_left _ _)

/-- The finite recursion gives a valid edge budget for every admissible successor. -/
theorem edge (ok : ℕ → Bool) (d p t : ℕ) (hp : 2 ≤ p) (ht : ok t = true)
    (step : t=2*p-1 ∨ t=8*p-1 ∨ t=32*p-1 ∨ 38*p-1 ≤ t) :
    1/(p:ℚ) + bound ok d t ≤ bound ok d p := by
  have ht2 : 2 ≤ t := by rcases step with h|h|h|h <;> omega
  cases d with
  | zero => exact cap_step hp (by rcases step with h|h|h|h <;> omega)
  | succ d =>
    apply add_le_add le_rfl
    apply (bound_succ_le ok d t ht2).trans
    rcases step with h|h|h|h
    · subst t
      exact (le_of_eq (if_pos ht).symm).trans ((le_max_left _ _).trans (le_max_right _ _))
    · subst t
      exact (le_of_eq (if_pos ht).symm).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · subst t
      exact (le_of_eq (if_pos ht).symm).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact ((bound_le_cap ok d t ht2).trans (cap_anti (by omega) h)).trans (le_max_left _ _)

/-- Finite geometric domination, allowing any sparse selection of indices. -/
theorem geometric_tail (f : ℕ → ℚ) (nonneg : ∀ n, 0 ≤ f n)
    (half : ∀ n, 2*f (n+1) ≤ f n) (T : Finset ℕ) (k : ℕ) (lo : ∀ n ∈ T, k ≤ n) :
    (∑ n ∈ T, f n) ≤ 2*f k := by
  classical
  have range_bound (m s : ℕ) : (∑ i ∈ Finset.range m, f (s+i)) ≤ 2*f s := by
    induction m generalizing s with
    | zero => simp; linarith [nonneg s]
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have shift : (∑ i ∈ Finset.range m, f (s+(i+1))) = ∑ i ∈ Finset.range m, f ((s+1)+i) :=
        Finset.sum_congr rfl (fun i _ => congrArg f (by omega))
      rw [shift]
      simp only [Nat.add_zero]
      linarith only [ih (s+1), half s]
  let M := T.sup id + 1
  let g (i : ℕ) := k+i
  have sub : T ⊆ (Finset.range M).image g := by
    intro n hn
    have l := lo n hn
    have up : n ≤ T.sup id := Finset.le_sup (f:=id) hn
    exact Finset.mem_image.mpr ⟨n-k,Finset.mem_range.mpr (by dsimp [M]; omega),by dsimp [g]; omega⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun n _ _ => nonneg n)
  rw [Finset.sum_image (by intro i hi j hj hij; dsimp [g] at hij; omega : Set.InjOn g (Finset.range M))] at h
  exact h.trans (range_bound M k)

theorem single_head_tail (z : ℕ) (hz : 3 ≤ z) (T : Finset ℕ) (k : ℕ)
    (lo : ∀ u ∈ T, k ≤ u) :
    (∑ u ∈ T, cap (2^u*z-1)) ≤ 4 / ((2:ℚ)^k*z-2) := by
  have span (u : ℕ) : 3 ≤ 2^u*z :=
    le_trans hz (by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u)))
  have eq (u : ℕ) : cap (2^u*z-1) = 2/((2:ℚ)^u*z-2) := by
    unfold cap
    rw [Nat.cast_sub (by have := span u; omega)]
    push_cast
    ring
  have pos (u : ℕ) : (0:ℚ) < 2^u*z-2 := by
    have h : (3:ℚ) ≤ 2^u*z := by exact_mod_cast span u
    linarith
  have half (u : ℕ) : 2*cap (2^(u+1)*z-1) ≤ cap (2^u*z-1) := by
    rw [eq,eq,← mul_div_assoc]
    apply (div_le_div_iff₀ (pos _) (pos _)).mpr
    rw [pow_succ]
    ring_nf
    linarith
  have ht := geometric_tail (fun u => cap (2^u*z-1))
    (fun u => cap_nonneg (by have := span u; omega)) half T k lo
  rw [eq] at ht
  linarith only [ht,show 4/((2:ℚ)^k*z-2) = 2*(2/((2:ℚ)^k*z-2)) by ring]

end HeadForest49169

namespace SingleHeads49169

def unit : ℕ := 10^12

def up (n d : ℕ) : ℕ := (n*unit+d-1)/d

-- Numerical value of 300!, used to avoid recomputing the factorial at every node.
def wheel : ℕ := 306057512216440636035370461297268629388588804173576999416776741259476533176716867465515291422477573349939147888701726368864263907759003154226842927906974559841225476930271954604008012215776252176854255965356903506788725264321896264299365204576448830388909753943489625436053225980776521270822437639449120128678675368305712293681943649956460498166450227716500185176546469340112226034729724066333258583506870150169794168850353752137554910289126407157154830282284937952636580145235233156936482233436799254594095276820608062232812387383880817049600000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 50000 in
theorem wheel_eq : wheel = Nat.factorial 300 := by decide

def eligible (p : ℕ) : Bool := Nat.gcd p wheel == 1

def boundN : ℕ → ℕ → ℕ
  | 0, p => up 2 (p-1)
  | d+1, p =>
    let child (j : ℕ) := if eligible (j*p-1) then boundN d (j*p-1) else 0
    up 1 p + max (up 2 (38*p-2)) (max (child 2) (max (child 8) (child 32)))

def termN (z u : ℕ) : ℕ :=
  let p := 2^u*z-1
  if p%3 == 1 && eligible p then boundN 4 p else 0

def singleN (z : ℕ) : ℕ :=
  (∑ i ∈ Finset.range 10, termN z (i+1)) + up 4 (2048*z-2)

-- Recursion over a dyadic interval bounds the kernel stack during verification.
private def point (z : ℕ) : Bool :=
  if z < 5700 ∨ 60000 < z ∨ eligible z = false then true else
    let v := singleN z
    decide (v ≤ 168000000 ∧ (8*z)*v ≤ 9*unit+(8*z)*3500000)

private def allTree : ℕ → ℕ → Bool
  | 0, a => point a
  | d+1, a => allTree d a && allTree d (a+2^d)

private theorem allTree_point (d a z : ℕ) (lo : a ≤ z) (hi : z < a+2^d)
    (ok : allTree d a = true) : point z = true := by
  induction d generalizing a with
  | zero =>
    have e : z = a := by simpa using (show z = a by simp at hi; omega)
    simpa [e,allTree] using ok
  | succ d ih =>
    have h := Bool.and_eq_true_iff.mp ok
    rw [Nat.pow_succ] at hi
    by_cases small : z < a + 2^d
    · exact ih a lo small h.1
    · exact ih (a+2^d) (by omega) (by omega) h.2


set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem blocks0 : ∀ k : Fin 8, allTree 10 (1024 * ((k : ℕ) + 0)) = true := by
  decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem blocks1 : ∀ k : Fin 8, allTree 10 (1024 * ((k : ℕ) + 8)) = true := by
  decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem blocks2 : ∀ k : Fin 8, allTree 10 (1024 * ((k : ℕ) + 16)) = true := by
  decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem blocks3 : ∀ k : Fin 8, allTree 10 (1024 * ((k : ℕ) + 24)) = true := by
  decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem blocks4 : ∀ k : Fin 8, allTree 10 (1024 * ((k : ℕ) + 32)) = true := by
  decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem blocks5 : ∀ k : Fin 8, allTree 10 (1024 * ((k : ℕ) + 40)) = true := by
  decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem blocks6 : ∀ k : Fin 8, allTree 10 (1024 * ((k : ℕ) + 48)) = true := by
  decide
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
private theorem blocks7 : ∀ k : Fin 8, allTree 10 (1024 * ((k : ℕ) + 56)) = true := by
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
private theorem verify : allTree 16 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks0 ⟨0, by decide⟩),(blocks0 ⟨1, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks0 ⟨2, by decide⟩),(blocks0 ⟨3, by decide⟩)⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks0 ⟨4, by decide⟩),(blocks0 ⟨5, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks0 ⟨6, by decide⟩),(blocks0 ⟨7, by decide⟩)⟩⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks1 ⟨0, by decide⟩),(blocks1 ⟨1, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks1 ⟨2, by decide⟩),(blocks1 ⟨3, by decide⟩)⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks1 ⟨4, by decide⟩),(blocks1 ⟨5, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks1 ⟨6, by decide⟩),(blocks1 ⟨7, by decide⟩)⟩⟩⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks2 ⟨0, by decide⟩),(blocks2 ⟨1, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks2 ⟨2, by decide⟩),(blocks2 ⟨3, by decide⟩)⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks2 ⟨4, by decide⟩),(blocks2 ⟨5, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks2 ⟨6, by decide⟩),(blocks2 ⟨7, by decide⟩)⟩⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks3 ⟨0, by decide⟩),(blocks3 ⟨1, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks3 ⟨2, by decide⟩),(blocks3 ⟨3, by decide⟩)⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks3 ⟨4, by decide⟩),(blocks3 ⟨5, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks3 ⟨6, by decide⟩),(blocks3 ⟨7, by decide⟩)⟩⟩⟩⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks4 ⟨0, by decide⟩),(blocks4 ⟨1, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks4 ⟨2, by decide⟩),(blocks4 ⟨3, by decide⟩)⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks4 ⟨4, by decide⟩),(blocks4 ⟨5, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks4 ⟨6, by decide⟩),(blocks4 ⟨7, by decide⟩)⟩⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks5 ⟨0, by decide⟩),(blocks5 ⟨1, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks5 ⟨2, by decide⟩),(blocks5 ⟨3, by decide⟩)⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks5 ⟨4, by decide⟩),(blocks5 ⟨5, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks5 ⟨6, by decide⟩),(blocks5 ⟨7, by decide⟩)⟩⟩⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks6 ⟨0, by decide⟩),(blocks6 ⟨1, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks6 ⟨2, by decide⟩),(blocks6 ⟨3, by decide⟩)⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks6 ⟨4, by decide⟩),(blocks6 ⟨5, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks6 ⟨6, by decide⟩),(blocks6 ⟨7, by decide⟩)⟩⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks7 ⟨0, by decide⟩),(blocks7 ⟨1, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks7 ⟨2, by decide⟩),(blocks7 ⟨3, by decide⟩)⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(blocks7 ⟨4, by decide⟩),(blocks7 ⟨5, by decide⟩)⟩,Bool.and_eq_true_iff.mpr ⟨(blocks7 ⟨6, by decide⟩),(blocks7 ⟨7, by decide⟩)⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
/-- All wheel survivors in the indicated interval obey both integer envelopes. -/
theorem table {z : ℕ} (lo : 5700 ≤ z) (hi : z ≤ 60000) (valid : eligible z = true) :
    singleN z ≤ 168000000 ∧ (8*z)*singleN z ≤ 9*unit + (8*z)*3500000 := by
  have bounded : z < 0 + 2^16 := by omega
  have h := allTree_point 16 0 z (Nat.zero_le _) bounded verify
  have h₁ : ¬z < 5700 := by omega
  have h₂ : ¬60000 < z := by omega
  simpa [point,h₁,h₂,valid] using h

end SingleHeads49169

-- This section follows the HeadForest49169 and SingleHeads49169 sections in the proof.
namespace HeadComparison49169
open HeadForest49169 SingleHeads49169

private theorem unit_pos : (0:ℚ) < unit := by norm_num [unit]

theorem up_upper (n d : ℕ) (hd : 0 < d) : (unit:ℚ) * ((n:ℚ)/d) ≤ up n d := by
  have h := Nat.div_add_mod (n*unit+d-1) d
  have hr := Nat.mod_lt (n*unit+d-1) hd
  have hu : n*unit ≤ d*up n d := by unfold up; omega
  have hc : (n:ℚ)*unit ≤ (d:ℚ)*(up n d) := by exact_mod_cast hu
  calc
    _ = ((n:ℚ)*unit)/d := by ring
    _ ≤ _ := (div_le_iff₀ (by exact_mod_cast hd)).mpr (by linarith only [hc, mul_comm (d:ℚ) (up n d)])

private theorem cap_upper {q : ℕ} (hq : 2 ≤ q) : (unit:ℚ)*cap q ≤ up 2 (q-1) := by
  have h := up_upper 2 (q-1) (by omega)
  simpa only [cap,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,Nat.cast_ofNat] using h

private theorem max_upper {x y : ℚ} {a b : ℕ}
    (hx : (unit:ℚ)*x ≤ a) (hy : (unit:ℚ)*y ≤ b) : (unit:ℚ)*max x y ≤ (max a b : ℕ) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact hy.trans (by exact_mod_cast le_max_right a b)
  · rw [max_eq_left h]; exact hx.trans (by exact_mod_cast le_max_left a b)

theorem bound_upper (d p : ℕ) (hp : 2 ≤ p) : (unit:ℚ)*bound eligible d p ≤ boundN d p := by
  induction d generalizing p with
  | zero => exact cap_upper hp
  | succ d ih =>
    have child (q : ℕ) (hq : 2 ≤ q) :
        (unit:ℚ)*(if eligible q then bound eligible d q else 0) ≤
        ((if eligible q then boundN d q else 0 : ℕ):ℚ) := by
      cases h : eligible q <;> simp [ih q hq]
    have big : (unit:ℚ)*cap (38*p-1) ≤ up 2 (38*p-2) := by
      simpa only [show 38*p-1-1=38*p-2 by omega] using cap_upper (q:=38*p-1) (by omega)
    have h := max_upper big (max_upper (child (2*p-1) (by omega))
      (max_upper (child (8*p-1) (by omega)) (child (32*p-1) (by omega))))
    simp only [bound,boundN,mul_add,Nat.cast_add]
    exact add_le_add (up_upper 1 p (by omega)) h

/-- Sum over the dyadic exponents that actually occur at one repeated prime. -/
theorem selection_upper (T : Finset ℕ) (z : ℕ) (hz : 3 ≤ z)
    (adm : ∀ u∈T, 0<u ∧ (2^u*z-1)%3=1 ∧ eligible (2^u*z-1)=true) :
    (unit:ℚ)*(∑ u∈T, bound eligible 4 (2^u*z-1)) ≤ singleN z := by
  classical
  let E := T.filter (fun u => u ≤ 10)
  let L := T.filter (fun u => ¬u ≤ 10)
  have span (u : ℕ) : 3 ≤ 2^u*z :=
    hz.trans (by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u)))
  have head : (unit:ℚ)*(∑ u∈E, bound eligible 4 (2^u*z-1)) ≤
      ((∑ i∈Finset.range 10, termN z (i+1) : ℕ):ℚ) := by
    rw [Finset.mul_sum]
    let I := (Finset.range 10).image (fun i : ℕ => i+1)
    have sub : E ⊆ I := by
      intro u hu
      have ⟨mem,short⟩ := Finset.mem_filter.mp hu
      have pos := (adm u mem).1
      exact Finset.mem_image.mpr ⟨u-1,Finset.mem_range.mpr (by omega),by omega⟩
    have le : (∑ u∈E, (unit:ℚ)*bound eligible 4 (2^u*z-1)) ≤ ∑ u∈I, (termN z u : ℚ) := calc
      _ ≤ ∑ u∈E, (termN z u : ℚ) := by
        apply Finset.sum_le_sum
        intro u hu
        have h := adm u (Finset.mem_filter.mp hu).1
        simpa [termN,h.2.1,h.2.2] using bound_upper 4 (2^u*z-1) (by have := span u; omega)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => Nat.cast_nonneg _)
    dsimp only [I] at le
    rw [Finset.sum_image (by intro i hi j hj h; change i+1=j+1 at h; omega : Set.InjOn (fun i : ℕ => i+1) (Finset.range 10))] at le
    exact_mod_cast le
  have tail : (unit:ℚ)*(∑ u∈L, bound eligible 4 (2^u*z-1)) ≤ up 4 (2048*z-2) := by
    have h := single_head_tail z hz L 11 (fun u h => by have := (Finset.mem_filter.mp h).2; omega)
    have b : (∑ u∈L, bound eligible 4 (2^u*z-1)) ≤ 4/((2:ℚ)^11*z-2) :=
      (Finset.sum_le_sum (fun u _ => bound_le_cap _ 4 _ (by have := span u; omega))).trans h
    have castD : ((2048*z-2:ℕ):ℚ) = (2:ℚ)^11*z-2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      norm_num
    have u := up_upper 4 (2048*z-2) (by omega)
    rw [castD] at u
    exact (mul_le_mul_of_nonneg_left b unit_pos.le).trans u
  have eq := Finset.sum_filter_add_sum_filter_not T (fun u => u ≤ 10) (fun u => bound eligible 4 (2^u*z-1))
  change (∑ u∈E, _) + (∑ u∈L, _) = _ at eq
  rw [←eq,mul_add, singleN, Nat.cast_add]
  exact add_le_add head tail

private theorem two_mod (u : ℕ) : 2^u % 3 = if u%2=0 then 1 else 2 := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split <;> split <;> omega

private theorem cap_nn {p : ℕ} (hp : 2 ≤ p) : 0 ≤ cap p := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by decide) (by linarith)

private theorem cap_formula (z : ℕ) (hz : 3 ≤ z) (u : ℕ) :
    cap (2^u*z-1) = 2/((2:ℚ)^u*z-2) := by
  have h : 3 ≤ 2^u*z := hz.trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u)))
  unfold cap
  rw [Nat.cast_sub (by omega : 1 ≤ 2^u*z)]
  push_cast
  ring

/-- Geometric bound for exponents of a fixed parity; b is 1 or 2 in the applications. -/
theorem parity_selection (T : Finset ℕ) (ok : ℕ → Bool) (d z b : ℕ) (hz : 3 ≤ z)
    (indices : ∀ u∈T, ∃ j, u=b+2*j) :
    (∑ u∈T, bound ok d (2^u*z-1)) ≤ (4/3:ℚ)*cap (2^b*z-1) := by
  classical
  let f (i : ℕ) := cap (2^(b+2*i)*z-1)
  have span (u : ℕ) : 3 ≤ 2^u*z := hz.trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u)))
  have pos (j : ℕ) : (0:ℚ) ≤ f j := cap_nn (by have := span (b+2*j); omega)
  have quarter (j : ℕ) : 4*f (j+1) ≤ f j := by
    dsimp only [f]
    rw [cap_formula z hz,cap_formula z hz,←mul_div_assoc]
    have hd (u : ℕ) : 0 < (2:ℚ)^u*z-2 := by
      have h : (3:ℚ) ≤ 2^u*z := by exact_mod_cast span u
      linarith
    apply (div_le_div_iff₀ (hd _) (hd _)).mpr
    rw [show b+2*(j+1)=(b+2*j)+2 by omega, pow_add]
    ring_nf
    linarith
  have segment_bound (N k : ℕ) : (∑ i∈Finset.range N, f (k+i)) ≤ (4/3:ℚ)*f k := by
    induction N generalizing k with
    | zero => simp; linarith only [pos k]
    | succ N ih =>
      rw [Finset.sum_range_succ']
      have he : (∑ i∈Finset.range N, f (k+(i+1))) = ∑ i∈Finset.range N, f ((k+1)+i) :=
        Finset.sum_congr rfl (fun i _ => congrArg f (by omega))
      rw [he]
      simp only [Nat.add_zero]
      linarith only [ih (k+1),quarter k]
  let N := T.sup id+1
  let I := (Finset.range N).image (fun i : ℕ => b+2*i)
  have sub : T ⊆ I := by
    intro u hu
    obtain ⟨j,he⟩ := indices u hu
    have hb : u ≤ T.sup id := Finset.le_sup (f:=id) hu
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by dsimp [N]; omega),he.symm⟩
  calc
    _ ≤ ∑ u∈T, cap (2^u*z-1) := Finset.sum_le_sum (fun u _ => bound_le_cap _ d _ (by have := span u; omega))
    _ ≤ ∑ u∈I, cap (2^u*z-1) := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun u _ _ => cap_nn (by have := span u; omega))
    _ = ∑ i∈Finset.range N, f i := Finset.sum_image
      (by intro i hi j hj h; change b+2*i=b+2*j at h; omega : Set.InjOn (fun i : ℕ => b+2*i) (Finset.range N))
    _ ≤ _ := by simpa [f] using segment_bound N 0

theorem general_selection (T : Finset ℕ) (ok : ℕ → Bool) (d z : ℕ) (hz : 5700 ≤ z)
    (adm : ∀ u∈T, 0<u ∧ (2^u*z-1)%3=1) :
    (∑ u∈T, bound ok d (2^u*z-1)) ≤
      (if z%3=2 then (667/1000:ℚ) else 1334/1000)/z := by
  have modp {u : ℕ} (hu : u∈T) : (2^u%3)*(z%3)%3=2 := by
    obtain ⟨_,hq⟩ := adm u hu
    have hi : z ≤ 2^u*z := by simpa only [one_mul] using Nat.mul_le_mul_right z (Nat.one_le_two_pow (n:=u))
    rw [←Nat.mul_mod]
    omega
  have zq : (5700:ℚ) ≤ z := by exact_mod_cast hz
  by_cases h : z%3=2
  · rw [if_pos h]
    have sel := parity_selection T ok d z 2 (by omega) (fun u hu => by
      have m := modp hu
      rw [two_mod, h] at m
      have hp := (adm u hu).1
      refine ⟨(u-2)/2,?_⟩
      split at m <;> omega)
    apply sel.trans
    rw [cap_formula z (by omega),←mul_div_assoc]
    norm_num
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  · rw [if_neg h]
    have sel := parity_selection T ok d z 1 (by omega) (fun u hu => by
      have m := modp hu
      have hz3 : z%3=0 ∨ z%3=1 := by omega
      rw [two_mod] at m
      refine ⟨(u-1)/2,?_⟩
      rcases hz3 with h₀|h₁
      · rw [h₀] at m; split at m <;> omega
      · rw [h₁] at m; split at m <;> omega)
    apply sel.trans
    rw [cap_formula z (by omega),←mul_div_assoc]
    norm_num
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith

/-- The finite integer certificate and the analytic tail imply both envelopes. -/
theorem single_expense (T : Finset ℕ) (z : ℕ) (hz : 5700 ≤ z)
    (adm : ∀ u∈T, 0<u ∧ (2^u*z-1)%3=1 ∧ eligible (2^u*z-1)=true)
    (finite : z ≤ 60000 → singleN z ≤ 168000000 ∧
      (8*z)*singleN z ≤ 9*unit+(8*z)*3500000) :
    (∑ u∈T, bound eligible 4 (2^u*z-1)) ≤ 168/1000000 ∧
    (∑ u∈T, bound eligible 4 (2^u*z-1)) ≤ (9/8:ℚ)/z + 35/10000000 := by
  let B := ∑ u∈T, bound eligible 4 (2^u*z-1)
  change B ≤ _ ∧ B ≤ _
  have zq : (5700:ℚ) ≤ z := by exact_mod_cast hz
  by_cases short : z ≤ 60000
  · obtain ⟨h₁,h₂⟩ := finite short
    have hu : (unit:ℚ)*B ≤ singleN z := selection_upper T _ (by omega) adm
    have ha : (singleN z:ℚ) ≤ 168000000 := by exact_mod_cast h₁
    have hb : (8*(z:ℚ))*(singleN z:ℚ) ≤ 9*(unit:ℚ)+(8*(z:ℚ))*3500000 := by exact_mod_cast h₂
    have hc := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 8*(z:ℚ))
    norm_num [unit] at hu hb hc
    constructor
    · linarith only [hu,ha]
    · apply (sub_le_iff_le_add).mp
      apply (le_div_iff₀ (by linarith)).mpr
      nlinarith only [hc,hb]
  · have hbig : (60000:ℚ) < z := by exact_mod_cast (lt_of_not_ge short)
    have he := general_selection T eligible 4 z hz (fun u hu => ⟨(adm u hu).1,(adm u hu).2.1⟩)
    have h : B ≤ (1334/1000:ℚ)/z := by
      apply he.trans
      apply div_le_div_of_nonneg_right _ (by linarith)
      split <;> norm_num
    constructor
    · exact h.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    · apply h.trans
      have hp : (1334/1000:ℚ) ≤ 9/8 + (35/10000000)*(z:ℚ) := by linarith
      apply (div_le_iff₀ (by linarith)).mpr
      rw [add_mul,div_mul_cancel₀ _ (by linarith : (z:ℚ) ≠ 0)]
      exact hp

end HeadComparison49169

namespace SingleFiber49169
open Finset HeadForest49169 SingleHeads49169 HeadComparison49169

/-- Partition actual heads by one chosen representation. For a fixed repeated
base, its dyadic exponent already determines the head, so no cost is duplicated. -/
theorem group_by_base (H S : Finset ℕ)
    (repr : ∀ p∈H, ∃ z ∈ S, ∃ u : ℕ, 0<u ∧ p+1=2^u*z)
    (valid : ∀ p∈H, p%3=1 ∧ eligible p=true) :
    ∃ T : ℕ → Finset ℕ,
      (∀ z∈S, ∀ u∈T z, 0<u ∧ (2^u*z-1)%3=1 ∧ eligible (2^u*z-1)=true) ∧
      (∑ p∈H, bound eligible 4 p) =
        ∑ z∈S, ∑ u∈T z, bound eligible 4 (2^u*z-1) := by
  classical
  let zOf (p : ℕ) := if h : p∈H then (repr p h).choose else 0
  let uOf (p : ℕ) := if h : p∈H then (repr p h).choose_spec.2.choose else 0
  have index {p : ℕ} (hp : p∈H) : zOf p ∈ S := by
    simpa only [zOf,dif_pos hp] using (repr p hp).choose_spec.1
  have number {p : ℕ} (hp : p∈H) : 0<uOf p ∧ p+1=2^(uOf p)*zOf p := by
    simpa only [zOf,uOf,dif_pos hp] using (repr p hp).choose_spec.2.choose_spec
  let fiber (z : ℕ) := H.filter (fun p => zOf p=z)
  let T (z : ℕ) := (fiber z).image uOf
  have original {p z : ℕ} (hp : p∈fiber z) : 2^(uOf p)*z-1=p := by
    obtain ⟨hm,hz⟩ := mem_filter.mp hp
    have eq := (number hm).2
    rw [hz] at eq
    omega
  refine ⟨T,?_,?_⟩
  · intro z _ u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    rw [original hp]
    have hm := (mem_filter.mp hp).1
    exact ⟨(number hm).1,valid p hm⟩
  · rw [←sum_fiberwise_of_maps_to (fun p hp => index hp) (fun p => bound eligible 4 p)]
    apply sum_congr rfl
    intro z _
    change (∑ p∈fiber z, bound eligible 4 p) = ∑ u∈(fiber z).image uOf, bound eligible 4 (2^u*z-1)
    have inject : Set.InjOn uOf (fiber z : Set ℕ) := by
      intro p hp q hq h
      exact (original hp).symm.trans ((congrArg (fun u : ℕ => 2^u*z-1) h).trans (original hq))
    rw [sum_image (f:=fun u => bound eligible 4 (2^u*z-1)) inject]
    exact sum_congr rfl (fun p hp => (congrArg (bound eligible 4) (original hp)).symm)


end SingleFiber49169

namespace SingleFiber54310
open Finset HeadForest49169 SingleHeads49169 HeadComparison49169

private def A : Finset ℕ := {64513,101377,1376257}
private def B : Finset ℕ := {79873,2424833,3993601,618289153,88411008890881,
  10259749374292951523157004642279801700591617}

private def branchCost (s k : ℕ) (c d : ℚ) : ℚ :=
  c + (9/8)*(4/(2097*((s:ℚ)+3))-d) + ((s-k:ℕ):ℚ)*(35/10000000)

private theorem rows : ∀ s ∈ range 21, 9 ≤ s →
    branchCost s 3 (6/1000000) (26/1000000) ≤ 177/1000000 ∧
    branchCost s 6 (226/1000000000) (13/1000000) ≤ 177/1000000 := by decide +kernel

set_option maxRecDepth 50000 in
private theorem markedA : (∑ z∈A, (singleN z:ℚ)/(unit:ℚ)) ≤ 6/1000000 ∧
    26/1000000 ≤ ∑ z∈A, 1/(z:ℚ) := by decide +kernel

set_option maxRecDepth 50000 in
private theorem markedB : (∑ z∈B, (singleN z:ℚ)/(unit:ℚ)) ≤ 226/1000000000 ∧
    13/1000000 ≤ ∑ z∈B, 1/(z:ℚ) := by decide +kernel

/-- Charge the finitely many marked primes at their certified costs and remove
both their cardinality and their reciprocal mass from the affine bound. -/
theorem single_heads (H S : Finset ℕ)
    (repr : ∀ p∈H, ∃ z ∈ S, ∃ u : ℕ, 0<u ∧ p+1=2^u*z)
    (valid : ∀ p∈H, p%3=1 ∧ eligible p=true)
    (hmarkers : ({64513,101377,1376257}:Finset ℕ) ⊆ S ∨
      ({79873,2424833,3993601,618289153,88411008890881,
        10259749374292951523157004642279801700591617}:Finset ℕ) ⊆ S)
    (hk : 9 ≤ S.card) (h20 : S.card ≤ 20) (floor : ∀ z∈S, 5700 ≤ z)
    (wheel : ∀ z∈S, eligible z=true)
    (budget : (∑ z∈S, 1/(z:ℚ)) ≤ 4/(2097*((S.card:ℚ)+3))) :
    (∑ p∈H, bound eligible 4 p) ≤ 177/1000000 := by
  obtain ⟨T,admissible,he⟩ := SingleFiber49169.group_by_base H S repr valid
  let w (z : ℕ) := ∑ u∈T z, bound eligible 4 (2^u*z-1)
  have unit_pos : 0 < (unit:ℚ) := by norm_num [unit]
  have per (z : ℕ) (hz : z ∈ S) : w z ≤ (singleN z:ℚ)/(unit:ℚ) := by
    apply (le_div_iff₀ unit_pos).mpr
    rw [mul_comm]
    exact selection_upper (T z) z (le_trans (by decide) (floor z hz)) (admissible z hz)
  have envelope (z : ℕ) (hz : z ∈ S) : w z ≤ (9/8:ℚ)*(1/z) + 35/10000000 := by
    rw [mul_one_div]
    exact (single_expense (T z) z (floor z hz) (admissible z hz)
      (fun short => SingleHeads49169.table (floor z hz) short (wheel z hz))).2
  rw [he]
  change (∑ z∈S, w z) ≤ _
  have combine (K : Finset ℕ) (hK : K ⊆ S) (c d : ℚ)
      (marked : (∑ z∈K, (singleN z:ℚ)/(unit:ℚ)) ≤ c ∧ d ≤ ∑ z∈K, 1/(z:ℚ))
      (score : branchCost S.card K.card c d ≤ 177/1000000) :
      (∑ z∈S, w z) ≤ 177/1000000 := by
    have mk := (sum_le_sum (s:=K) (fun z hz => per z (hK hz))).trans marked.1
    have extra := sum_le_sum (s:=S\K) (fun z hz => envelope z (mem_sdiff.mp hz).1)
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_sdiff_of_subset hK] at extra
    have cm := sum_sdiff (f:=w) hK
    have inv := sum_sdiff (f:=fun z:ℕ => 1/(z:ℚ)) hK
    unfold branchCost at score
    linarith only [score,mk,marked.2,extra,cm,inv,budget]
  have tab := rows S.card (mem_range.mpr (by omega)) hk
  rcases hmarkers with ha | hb
  · exact combine A ha _ _ markedA (by simpa only [show A.card=3 by decide] using tab.1)
  · exact combine B hb _ _ markedB (by simpa only [show B.card=6 by decide] using tab.2)

end SingleFiber54310

namespace MixedHeads49169

open Finset

private theorem geometric_budget (x B : ℚ) (h : 1 + B*x = B) (n : ℕ) :
    (∑ i ∈ range n, x^i) + B*x^n = B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    calc
      _ = (∑ i ∈ range n, x^i) + (1+B*x)*x^n := by ring
      _ = _ := by rw [h]; exact ih

/-- Total charged mass after counting words in repeated primes, for any finite cutoffs. -/
theorem mixed_rectangle (U J : ℕ) :
    (∑ u ∈ range U, ∑ j ∈ range J,
      (21/10 : ℚ) * (1/2)^(u+1) * (1/600)^(j+2)) ≤ 21 / 3594000 := by
  have hU := geometric_budget (1/2) 2 (by norm_num) U
  have hJ := geometric_budget (1/600) (600/599) (by norm_num) J
  have hu : (∑ u ∈ range U, (1/2 : ℚ)^u) ≤ 2 := by
    have hp : (0 : ℚ) ≤ (1/2 : ℚ)^U := by positivity
    linarith
  have hj : (∑ j ∈ range J, (1/600 : ℚ)^j) ≤ 600/599 := by
    have hp : (0 : ℚ) ≤ (1/600 : ℚ)^J := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left hj (show 0 ≤ ∑ u ∈ range U, (1/2 : ℚ)^u from
    sum_nonneg fun _ _ => by positivity)
  calc
    _ = (21/7200000 : ℚ) * ((∑ u ∈ range U, (1/2 : ℚ)^u) *
          ∑ j ∈ range J, (1/600 : ℚ)^j) := by
      simp only [Finset.mul_sum, Finset.sum_mul, pow_add]
      rw [Finset.sum_comm (s := range J)]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by linarith

/-- After recording the binary and repeated factors in a head, the whole simple chain
costs at most this rational amount. The minimum odd part 21 is deliberately weak. -/
theorem head_weight {x : ℚ} (hx : 42 ≤ x) :
    2 / (x-2) ≤ (21/10) / x := by
  have h : 0 < x-2 := by linarith
  have h' : 0 < x := by linarith
  rw [div_le_div_iff₀ h h']
  linarith

/-- Collapsing the k^j possible words cancels the factor k in the minimum prime. -/
theorem word_budget (k : ℕ) (hk : 0 < k) (j : ℕ) :
    (k : ℚ)^j / (600*(k:ℚ))^j = (1/600 : ℚ)^j := by
  rw [← div_pow]
  congr 1
  have h : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem repeated_budget (S : Finset ℕ) (hk : 8 ≤ S.card)
    (hz : ∀ z ∈ S, 600*S.card ≤ z) :
    (∑ z ∈ S, 1 / (z : ℚ)^2) ≤ 1/2880000 := by
  have hkQ : (8:ℚ) ≤ S.card := by exact_mod_cast hk
  have hkpos : (0:ℚ) < S.card := by linarith
  have hS : (∑ z ∈ S, 1/(z:ℚ)^2) ≤ ∑ _z ∈ S, 1/(600*(S.card:ℚ))^2 := by
    apply sum_le_sum
    intro z h
    have hh : 600*(S.card:ℚ) ≤ z := by exact_mod_cast hz z h
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) hh 2
  calc
    _ ≤ _ := hS
    _ = (S.card:ℚ) / (600*(S.card:ℚ))^2 := by simp [div_eq_mul_inv]
    _ = 1 / (360000*(S.card:ℚ)) := by field_simp; ring
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith

theorem binary_budget (a : ℕ) (ha : 32 ≤ a) : 1/(2:ℚ)^a ≤ 1/1000000000 := by
  have h : (2:ℚ)^32 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  apply one_div_le_one_div_of_le (by norm_num)
  norm_num at h
  linarith


/-- Products of words, allowing repeated use of the same prime. -/
def wordProducts (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | j+1 => (S ×ˢ wordProducts S j).image fun t => t.1*t.2

theorem word_card (S : Finset ℕ) (j : ℕ) : (wordProducts S j).card ≤ S.card^j := by
  induction j with
  | zero => simp [wordProducts]
  | succ j ih =>
    calc
      _ ≤ (S ×ˢ wordProducts S j).card := card_image_le
      _ ≤ _ := by simp only [card_product, pow_succ']; exact Nat.mul_le_mul_left _ ih

theorem word_min {S : Finset ℕ} {b : ℕ} (hz : ∀ z ∈ S, b ≤ z)
    {j M : ℕ} (h : M ∈ wordProducts S j) : b^j ≤ M := by
  induction j generalizing M with
  | zero => simpa [wordProducts] using (mem_singleton.mp h).ge
  | succ j ih =>
    obtain ⟨⟨z,m⟩, hzm, rfl⟩ := mem_image.mp h
    obtain ⟨hz', hm⟩ := mem_product.mp hzm
    rw [pow_succ']
    exact Nat.mul_le_mul (hz _ hz') (ih hm)

theorem list_mem_words {S : Finset ℕ} (l : List ℕ) (h : ∀ z ∈ l, z ∈ S) :
    l.prod ∈ wordProducts S l.length := by
  induction l with
  | nil => simp [wordProducts]
  | cons z l ih =>
    apply mem_image.mpr
    exact ⟨(z,l.prod), mem_product.mpr ⟨h _ (by simp), ih (fun a ha => h _ (by simp [ha]))⟩, rfl⟩

/-- Sharp enough individual minimum, using only the thin product from the assigned theorem. -/
theorem prime_floor (S : Finset ℕ) (hk20 : S.card ≤ 20) (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hthin : ∏ z ∈ S, (((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    ∀ z ∈ S, 600*S.card ≤ z := by
  let f : ℕ → ℚ := fun z => ((z:ℚ)+1)/(z-2-(S.card:ℚ))
  have hd (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have h : (S.card:ℚ)+3 ≤ z := by exact_mod_cast hsize z hz
    linarith
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    rw [le_div_iff₀ (hd z hz)]
    have : (0:ℚ) ≤ S.card := by positivity
    linarith
  intro z hz
  have h1 : (∏ x ∈ ({z}:Finset ℕ), f x) ≤ ∏ x ∈ S, f x :=
    prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hz)
      (by intro x hx; obtain rfl := mem_singleton.mp hx; exact zero_le_one.trans (hone _ hz)) (fun x hx _ => hone _ hx)
  simp only [prod_singleton] at h1
  have h2 : f z ≤ 2101/2097 := h1.trans hthin
  dsimp [f] at h2
  rw [div_le_iff₀ (hd z hz)] at h2
  have hc : (0:ℚ) ≤ S.card := by positivity
  have h20 : (S.card:ℚ) ≤ 20 := by exact_mod_cast hk20
  have h3 : 600 * (S.card:ℚ) ≤ z := by linarith
  exact_mod_cast h3

theorem single_fibre (S B : Finset ℕ) (u j : ℕ) (m : ℕ → ℕ)
    (hk : 0 < S.card) (hz : ∀ z ∈ S, 600*S.card ≤ z)
    (hm : ∀ p ∈ B, m p ∈ wordProducts S (j+2))
    (hp : ∀ p ∈ B, p+1 = 2^(u+1)*m p) :
    (∑ p ∈ B, 2/((p:ℚ)-1)) ≤ (21/10 : ℚ)*(1/2)^(u+1)*(1/600)^(j+2) := by
  let k := S.card
  have hk' : (0:ℚ)<k := by exact_mod_cast hk
  have hcount : B.card ≤ k^(j+2) := by
    apply le_trans (card_le_card_of_injOn m hm ?_) (word_card S (j+2))
    intro x hx y hy he
    have e : x+1=y+1 := by rw [hp _ hx,hp _ hy,he]
    omega
  let D : ℚ := (2:ℚ)^(u+1)*(600*k)^(j+2)
  have hD : (0:ℚ)<D := by dsimp [D]; positivity
  have hD42 : 42 ≤ D := by
    have hn : 1 ≤ (2:ℚ)^(u+1) := one_le_pow₀ (by norm_num)
    have h1 : (1:ℚ) ≤ k := by exact_mod_cast hk
    have hb : 1 ≤ (600*(k:ℚ))^j := one_le_pow₀ (by linarith)
    have hmin : 600 ≤ 600*(k:ℚ) := by linarith
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤600) hmin 2
    dsimp [D]
    rw [pow_add (600*(k:ℚ)) j 2]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (600*(k:ℚ))),
      mul_le_mul_of_nonneg_right hn (mul_nonneg (by positivity : 0≤(600*(k:ℚ))^j) (sq_nonneg (600*(k:ℚ))))]
  have hw (p : ℕ) (h : p ∈ B) : 2/((p:ℚ)-1) ≤ (21/10)/D := by
    have hmin : (600*(k:ℚ))^(j+2) ≤ m p := by exact_mod_cast word_min hz (hm p h)
    have he : (p:ℚ)+1 = (2:ℚ)^(u+1)*m p := by exact_mod_cast hp p h
    have hd : D ≤ (p:ℚ)+1 := by rw [he]; exact mul_le_mul_of_nonneg_left hmin (by positivity)
    have hw' := head_weight (hD42.trans hd)
    have hcast : (p:ℚ)+1-2=p-1 := by ring
    rw [hcast] at hw'
    exact hw'.trans (div_le_div_of_nonneg_left (by norm_num) hD hd)
  calc
    _ ≤ ∑ _p ∈ B, (21/10:ℚ)/D := sum_le_sum hw
    _ = (B.card:ℚ)*((21/10)/D) := by simp
    _ ≤ (k:ℚ)^(j+2)*((21/10)/D) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcount
    _ = _ := by
      dsimp [D]
      rw [one_div_pow, ← word_budget k hk (j+2)]
      ring


/-- Complete mixed-head charge, with the factorization of each head supplied as a word
in S. The exponents passed to this lemma have been shifted by 1 and 2, respectively. -/
theorem mixed_heads (S H : Finset ℕ) (u j m : ℕ → ℕ) (hk : 0 < S.card)
    (hz : ∀ z ∈ S, 600*S.card ≤ z)
    (hm : ∀ p ∈ H, m p ∈ wordProducts S (j p+2))
    (hp : ∀ p ∈ H, p+1 = 2^(u p+1)*m p) :
    (∑ p ∈ H, 2/((p:ℚ)-1)) ≤ 21/3594000 := by
  let U := H.sup u + 1
  let J := H.sup j + 1
  have hu : ∀ p ∈ H, u p ∈ range U := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  have hj : ∀ p ∈ H, j p ∈ range J := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  let w : ℕ → ℚ := fun p => 2/((p:ℚ)-1)
  change (∑ p ∈ H, w p) ≤ _
  rw [← sum_fiberwise_of_maps_to hu w]
  apply le_trans _ (mixed_rectangle U J)
  apply sum_le_sum
  intro v _
  let V := H.filter (fun p => u p = v)
  have hsub : ∀ p ∈ V, j p ∈ range J := fun p h => hj p (mem_filter.mp h).1
  change (∑ p ∈ V, w p) ≤ _
  rw [← sum_fiberwise_of_maps_to hsub w]
  apply sum_le_sum
  intro l _
  apply single_fibre S _ v l m hk hz
  · intro p h
    obtain ⟨hv,hj'⟩ := mem_filter.mp h
    have hH := (mem_filter.mp hv).1
    simpa only [← hj'] using hm p hH
  · intro p h
    obtain ⟨hH,hu'⟩ := mem_filter.mp (mem_filter.mp h).1
    simpa only [← hu'] using hp p hH

/-- Apply the mixed-head bound directly to a list of the odd prime factors of each
successor. This keeps the prime-factorization API out of the analytical argument. -/
theorem mixed_of_words (S H : Finset ℕ) (hk : 0 < S.card)
    (hz : ∀ z ∈ S, 600*S.card ≤ z)
    (factor : ∀ p ∈ H, ∃ u : ℕ, ∃ l : List ℕ,
      p+1 = 2^(u+1)*l.prod ∧ 2 ≤ l.length ∧ ∀ z ∈ l, z ∈ S) :
    (∑ p ∈ H, 2/((p:ℚ)-1)) ≤ 21/3594000 := by
  classical
  have total : ∀ p : ℕ, ∃ u : ℕ, ∃ l : List ℕ, p ∈ H →
      p+1=2^(u+1)*l.prod ∧ 2 ≤ l.length ∧ ∀ z ∈ l, z ∈ S := by
    intro p
    by_cases h : p ∈ H
    · obtain ⟨u,l,hw⟩ := factor p h
      exact ⟨u,l,fun _ => hw⟩
    · exact ⟨0,[],fun hp => (h hp).elim⟩
  choose u l hl using total
  apply mixed_heads S H u (fun p => (l p).length-2) (fun p => (l p).prod) hk hz
  · intro p hp
    have hlen := (hl p hp).2.1
    rw [Nat.sub_add_cancel hlen]
    exact list_mem_words (l p) (hl p hp).2.2
  · intro p hp
    exact (hl p hp).1

end MixedHeads49169

namespace Thin49169

open Finset

theorem additive_lower (S : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ z ∈ S, 0 ≤ w z) :
    1 + ∑ z ∈ S, w z ≤ ∏ z ∈ S, (1+w z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t T ht ih =>
    have ht' := hw t (mem_insert_self _ _)
    have hT : ∀ z ∈ T, 0 ≤ w z := fun z hz => hw _ (mem_insert_of_mem hz)
    have hsum := Finset.sum_nonneg hT
    rw [sum_insert ht,prod_insert ht]
    calc
      _ ≤ (1+w t)*(1+∑ z ∈ T, w z) := by nlinarith [mul_nonneg ht' hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hT) (by linarith)

theorem reciprocal_sum (S : Finset ℕ) (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hthin : ∏ z ∈ S, (((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*(S.card+3:ℚ)) := by
  let k : ℚ := S.card
  have hk : 0≤k := by dsimp [k]; positivity
  let w : ℕ → ℚ := fun z => ((z:ℚ)+1)/(z-2-k)-1
  have hd (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-k := by
    have h : k+3 ≤ z := by dsimp [k]; exact_mod_cast hsize _ hz
    linarith
  have he (z : ℕ) (hz : z ∈ S) : w z = (k+3)/((z:ℚ)-2-k) := by
    have hn := (hd _ hz).ne'
    dsimp [w]
    field_simp
    ring
  have lower (z : ℕ) (hz : z ∈ S) : (k+3)*(1/(z:ℚ)) ≤ w z := by
    rw [he z hz, mul_one_div]
    apply div_le_div_of_nonneg_left (by linarith) (hd _ hz)
    linarith
  have hw (z : ℕ) (hz : z ∈ S) : 0 ≤ w z := by
    rw [he _ hz]
    exact div_nonneg (by linarith) (hd _ hz).le
  have P := additive_lower S w hw
  have PP : (∏ z ∈ S, (1+w z)) ≤ 2101/2097 := by
    rw [prod_congr rfl (g := fun z:ℕ => ((z:ℚ)+1)/(z-2-k)) (by intro z _; dsimp [w]; ring)]
    exact hthin
  have A : (k+3)*(∑ z ∈ S, 1/(z:ℚ)) ≤ ∑ z ∈ S, w z := by
    rw [mul_sum]
    exact sum_le_sum lower
  apply (le_div_iff₀ (show 0 < 2097 * (k+3) by linarith)).mpr
  linarith

theorem floor5700 (S : Finset ℕ) (hk : 8 ≤ S.card) (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hthin : ∏ z ∈ S, (((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    ∀ z ∈ S, 5700 ≤ z := by
  have hk' : (8:ℚ) ≤ S.card := by exact_mod_cast hk
  have hsum := reciprocal_sum S hsize hthin
  intro z hz
  have zl : (0:ℚ) < z := by
    have h : (S.card:ℚ)+3 ≤ z := by exact_mod_cast hsize z hz
    linarith
  have hterm : 1/(z:ℚ) ≤ ∑ i ∈ S, 1/(i:ℚ) :=
    single_le_sum (f := fun i : ℕ => 1/(i:ℚ)) (fun i _ => by positivity) hz
  have hcap : 1/(z:ℚ) ≤ 4/(2097*((S.card:ℚ)+3)) := hterm.trans hsum
  rw [div_le_div_iff₀ zl (by positivity)] at hcap
  have hf : (5700:ℚ) ≤ z := by linarith
  exact_mod_cast hf

end Thin49169

namespace Deficit49169

open Finset

/-- The established bounds on residual reciprocal sums contradict the multiplicative
balance required of a unitary perfect number. The core product is kept exact. -/
theorem contradiction {a : ℕ} {S R : Finset ℕ}
    (balance : 2 ≤ (1+1/(2:ℚ)^a) * (∏ z ∈ S, (1+1/(z:ℚ)^2)) *
      (∏ p ∈ R, (1+1/(p:ℚ))) * (67108864/33572107))
    (binary : 1/(2:ℚ)^a ≤ 1/1000000000)
    (rep : (∑ z ∈ S, 1/(z:ℚ)^2) ≤ 1/2880000)
    (simple : (∑ p ∈ R, 1/(p:ℚ)) ≤ 343/1000000 + 177/1000000 + 21/3594000)
    (product_from_sum : ∀ (P : Finset ℕ) (w : ℕ → ℚ) (s : ℚ),
      (∀ p ∈ P, 0 ≤ w p) → (∑ p ∈ P, w p) ≤ s → s < 1 →
      (∏ p ∈ P, (1+w p)) ≤ 1/(1-s)) : False := by
  have A := product_from_sum S (fun z => 1/(z:ℚ)^2) _ (fun _ _ => by positivity)
    rep (by norm_num)
  have B := product_from_sum R (fun p => 1/(p:ℚ)) _ (fun _ _ => by positivity)
    simple (by norm_num)
  have posS : 0 ≤ ∏ z ∈ S, (1+1/(z:ℚ)^2) := prod_nonneg (fun _ _ => by positivity)
  have posR : 0 ≤ ∏ p ∈ R, (1+1/(p:ℚ)) := prod_nonneg (fun _ _ => by positivity)
  have dyadic : 1+1/(2:ℚ)^a ≤ 1+1/1000000000 := by linarith
  have h1 := mul_le_mul dyadic A posS (by norm_num)
  have h2 := mul_le_mul h1 B posR (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℚ) ≤ 67108864/33572107 by norm_num)
  exact (not_lt_of_ge (balance.trans h3)) (by norm_num)

end Deficit49169

namespace ForestAssembly49169
open Finset HeadForest49169

/-- Sum over the exponents of the possible Mersenne heads outside the retained small set. -/
theorem dyadic_indices (T : Finset ℕ)
    (perm : ∀ u∈T, 1899 ≤ 2^u-1 ∧ 2^u-1 ∉ BaseCertificate49169.optional ∧
      BaseCertificate49169.passes (2^u-1)) :
    (∑ u∈T, cap (2^u-1)) ≤ 2/(2^19-2:ℚ) + 2001/(1000*2^23:ℚ) := by
  classical
  let M := T.filter (fun u => u < 24)
  let L := T.filter (fun u => ¬u < 24)
  have hd : M ⊆ {19} := by
    intro u hu
    obtain ⟨hT,lim⟩ := mem_filter.mp hu
    obtain ⟨hi,ho,pass⟩ := perm u hT
    exact mem_singleton.mpr (BaseCertificate49169.mersenne_sieve u (mem_range.mpr lim) hi ho pass)
  have small : (∑ u∈M, cap (2^u-1)) ≤ 2/(2^19-2:ℚ) := by
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun u => cap (2^u-1)) hd (by
      intro p hp _
      have e := mem_singleton.mp hp
      subst p; norm_num [cap])
    simpa only [sum_singleton] using h.trans_eq (by norm_num [cap])
  let f (u : ℕ) : ℚ := (2001/1000)/(2:ℚ)^u
  have geometric := geometric_tail f (fun i => div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (fun i => by
    dsimp [f]
    rw [pow_succ]
    have hpos : (2:ℚ)^i≠0 := pow_ne_zero _ (by norm_num)
    field_simp
    norm_num) L 24 (fun u hu => by have h := (mem_filter.mp hu).2; omega)
  have big : (∑ u∈L, cap (2^u-1)) ≤ 2001/(1000*2^23:ℚ) := by
    apply (sum_le_sum (g:=f) ?_).trans (geometric.trans_eq (by norm_num [f]))
    intro u hu
    have lim : 24 ≤ u := by have h := (mem_filter.mp hu).2; omega
    have span : (16777216:ℕ) ≤ 2^u := Nat.pow_le_pow_right (by decide : 0<2) lim
    have pos : (16777216:ℚ) ≤ 2^u := by exact_mod_cast span
    unfold cap f
    rw [Nat.cast_sub (by omega : 1 ≤ 2^u)]
    push_cast
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have split := sum_filter_add_sum_filter_not T (fun u => u < 24) (fun u => cap (2^u-1))
  rw [←split]
  exact add_le_add small big

theorem dyadic_heads (H : Finset ℕ) (w : ℕ → ℚ)
    (repr : ∀ p∈H, ∃ u : ℕ, p=2^u-1)
    (perm : ∀ p∈H, 1899 ≤ p ∧ p ∉ BaseCertificate49169.optional ∧ BaseCertificate49169.passes p)
    (major : ∀ p∈H, w p ≤ cap p) :
    (∑ p∈H, w p) ≤ 2/(2^19-2:ℚ) + 2001/(1000*2^23:ℚ) := by
  classical
  let exponent (p : ℕ) := if h : p∈H then (repr p h).choose else 0
  have val {p : ℕ} (hp : p∈H) : p=2^(exponent p)-1 := by simpa [exponent,hp] using (repr p hp).choose_spec
  have inj : Set.InjOn exponent (H : Set ℕ) := by
    intro p hp q hq he
    exact (val hp).trans ((congrArg (fun u : ℕ => 2^u-1) he).trans (val hq).symm)
  have h := dyadic_indices (H.image exponent) (by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    rw [←val hp]
    exact perm p hp)
  rw [sum_image (f:=fun u => cap (2^u-1)) inj] at h
  exact (sum_le_sum (fun p hp => (major p hp).trans_eq (congrArg cap (val hp)))).trans h

/-- Upper bounds on a cover can be added even when the sets overlap. -/
private theorem union_cost (A B : Finset ℕ) (w : ℕ → ℚ)
    (nn : ∀ q∈A∪B, 0 ≤ w q) :
    (∑ p∈A∪B, w p) ≤ (∑ p∈A, w p) + ∑ p∈B, w p := by
  classical
  have h := sum_union_inter (s₁:=A) (s₂:=B) (f:=w)
  have hpos : 0 ≤ ∑ p∈A∩B, w p := sum_nonneg
    (fun p hp => nn p (mem_union_left _ (mem_inter.mp hp).1))
  linarith only [h,hpos]

/-- Assemble the charges for the four possible kinds of head, together with
the selected optional primes removed before building the successor forest. -/
theorem residual_cost (R X P Hterm Hpow Hsingle Hmulti : Finset ℕ)
    (U : ℕ → ℚ) (tc pc sc mc : ℚ)
    (split : R = X ∪ P) (disj : Disjoint X P)
    (positive : ∀ p∈P, 0<p)
    (node : ∀ p∈P, 1/(p:ℚ) ≤ U p)
    (edge : ∀ p∈P, ∀ q∈P, q∣p+1 → 1/(q:ℚ)+U p ≤ U q)
    (unique : ∀ q∈P, ∀ p∈P, ∀ r∈P, q∣p+1 → q∣r+1 → p=r)
    (cover : P.filter (fun p => ∀ q∈P, ¬q∣p+1) ⊆ ((Hterm∪Hpow)∪Hsingle)∪Hmulti)
    (inside : (((Hterm∪Hpow)∪Hsingle)∪Hmulti) ⊆ P)
    (terminal : (∑ p∈Hterm, U p) ≤ tc) (dyad : (∑ p∈Hpow, U p) ≤ pc)
    (single : (∑ p∈Hsingle, U p) ≤ sc) (multi : (∑ p∈Hmulti, U p) ≤ mc) :
    (∑ p∈R, 1/(p:ℚ)) ≤ (∑ p∈X, 1/(p:ℚ)) + (((tc+pc)+sc)+mc) := by
  classical
  have nn : ∀ p∈(((Hterm∪Hpow)∪Hsingle)∪Hmulti), 0 ≤ U p :=
    fun p hp => le_trans (div_nonneg zero_le_one (Nat.cast_nonneg p) : (0:ℚ) ≤ 1/(p:ℚ)) (node p (inside hp))
  have nn₁ : ∀ p∈(Hterm∪Hpow)∪Hsingle, 0 ≤ U p := fun p hp => nn p (mem_union_left _ hp)
  have nn₂ : ∀ p∈Hterm∪Hpow, 0 ≤ U p := fun p hp => nn₁ p (mem_union_left _ hp)
  have h₁ := union_cost Hterm Hpow U nn₂
  have h₂ := union_cost (Hterm∪Hpow) Hsingle U nn₁
  have h₃ := union_cost ((Hterm∪Hpow)∪Hsingle) Hmulti U nn
  have h₄ := sum_le_sum_of_subset_of_nonneg (f:=U) cover (fun p hp _ => nn p hp)
  have h₅ := Forest49169.successor_root_sum P U positive node edge unique
  rw [split,sum_union disj]
  linarith only [h₁,h₂,h₃,h₄,h₅,terminal,dyad,single,multi]

end ForestAssembly49169

namespace RootClasses49169
open Finset
open BaseCertificate49169

/-- Structural data from the exact unitary balance; independent of its abundance estimate. -/
structure Support (n : ℕ) (S P : Finset ℕ) : Prop where
  mem_iff : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S
  core_sub : core ⊆ P
  large : ∀ p ∈ P, p ∉ core → 1899 ≤ p
  residue : ∀ p ∈ P, p ∉ core → p % 3 = 1
  divisor_mem : ∀ p ∈ P, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S ∨ q ∈ P
  unique_supplier : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r
  square_free_at : ∀ q ∈ P, ∀ p ∈ P, ¬ q*q ∣ p+1
  bans : 13 ∉ S → ∀ p ∈ P, p ∉ core → ∀ q ∈ ({3,5,7,13,31,223} : Finset ℕ), ¬q ∣ p+1

def chosen (P : Finset ℕ) := P ∩ optional
def rest (P : Finset ℕ) := P \ (core ∪ chosen P)
def heads (P : Finset ℕ) :=
  (rest P).filter (fun p => ∀ q ∈ rest P, ¬q ∣ p+1)
def terminalHeads (P : Finset ℕ) :=
  (heads P).filter (fun p => ∃ q ∈ free (chosen P), q ∣ p+1)

theorem chosen_sub (P : Finset ℕ) : chosen P ⊆ optional := inter_subset_right
theorem rest_sub (P : Finset ℕ) : rest P ⊆ P := sdiff_subset
theorem rest_ne_core {P : Finset ℕ} {p : ℕ} (h : p ∈ rest P) : p ∉ core :=
  fun m => (mem_sdiff.mp h).2 (mem_union_left _ m)
theorem rest_ne_optional {P : Finset ℕ} {p : ℕ} (h : p ∈ rest P) : p ∉ optional :=
  fun m => (mem_sdiff.mp h).2 (mem_union_right _ (mem_inter.mpr ⟨(mem_sdiff.mp h).1,m⟩))

private theorem selected_sub {n : ℕ} {S P : Finset ℕ} (h : Support n S P) :
    core ∪ chosen P ⊆ P := by
  apply union_subset h.core_sub
  exact inter_subset_left

theorem compatible_chosen {n : ℕ} {S P : Finset ℕ} (h : Support n S P) :
    compatible (chosen P) := by
  intro q hq
  apply Finset.card_le_one.mpr
  intro p hp r hr
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨hr,he⟩ := mem_filter.mp hr
  exact h.unique_supplier q (selected_sub h hq) p (selected_sub h hp) r (selected_sub h hr) hd he

theorem passes_prime {p : ℕ} (prime : p.Prime) (large : 1899 ≤ p) : passes p := by
  intro d hd dv
  have tab : ∀ d ∈ divisors, 2 ≤ d ∧ d < 1899 := by decide
  obtain ⟨lo,hi⟩ := tab _ hd
  rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega

private theorem free_sub (P : Finset ℕ) : free (chosen P) ⊆ terminals := by
  intro q hq
  rcases mem_union.mp (mem_filter.mp hq).1 with m|m
  · exact mem_union_left _ m
  · exact mem_union_right _ ((chosen_sub P) m)

/-- Every simple divisor of a root's successor is an unused terminal. -/
theorem free_of_dvd {n p q : ℕ} {S P : Finset ℕ} (h : Support n S P)
    (hp : p ∈ heads P) (hq : q ∈ P) (dv : q ∣ p+1) : q ∈ free (chosen P) := by
  obtain ⟨hpL,hroot⟩ := mem_filter.mp hp
  have notRest : q ∉ rest P := fun m => hroot _ m dv
  have base : q ∈ core ∪ chosen P := by
    by_contra hn
    exact notRest (mem_sdiff.mpr ⟨hq,hn⟩)
  have unused : ∀ r ∈ core ∪ chosen P, ¬q ∣ r+1 := by
    intro r hr d
    have eq := h.unique_supplier q hq p (rest_sub P hpL) r (selected_sub h hr) dv d
    exact (mem_sdiff.mp hpL).2 (eq ▸ hr)
  have initial_or : q ∈ initial ∪ chosen P := by
    rcases mem_union.mp base with hqC|hqX
    · have tab : ∀ q ∈ core, q ∈ initial ∨ ∃ r ∈ core, q ∣ r+1 := by decide
      rcases tab q hqC with m|⟨r,hr,he⟩
      · exact mem_union_left _ m
      · exact False.elim (unused _ (mem_union_left _ hr) he)
    · exact mem_union_right _ hqX
  exact mem_filter.mpr ⟨initial_or, unused⟩

/-- List the full odd factorization of a residual head. -/
theorem head_words {n p : ℕ} {S P : Finset ℕ} (h : Support n S P)
    (hp : p ∈ heads P) : ∃ u : ℕ, ∃ l : List ℕ,
    p+1 = 2^(u+1)*l.prod ∧ (∀ z ∈ l, z.Prime ∧ z ∣ p+1 ∧
      (z ∈ S ∨ z ∈ free (chosen P))) ∧
    (∀ z, z.Prime → z ≠ 2 → z ∣ p+1 → z ∈ l) := by
  have hpP := rest_sub P (mem_filter.mp hp).1
  have ⟨pp,p2,_,_⟩ := (h.mem_iff p).mp hpP
  have ev : 2 ∣ p+1 := by rcases pp.eq_two_or_odd with he|he <;> omega
  let x := p+1
  let u := x.factorization 2
  let m := x / 2^u
  have hx : x ≠ 0 := Nat.succ_ne_zero _
  have mp : 0 < m := Nat.ordCompl_pos 2 hx
  have oddm : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hx
  have mix : x = 2^u*m := (Nat.ordProj_mul_ordCompl_eq_self x 2).symm
  have pos : 1 ≤ u := Nat.prime_two.factorization_pos_of_dvd hx ev
  refine ⟨u-1,m.primeFactorsList,?_,?_,?_⟩
  · rw [Nat.prod_primeFactorsList mp.ne',show u-1+1=u by omega]
    exact mix
  · intro z hz
    have prime := Nat.prime_of_mem_primeFactorsList hz
    have dm := Nat.dvd_of_mem_primeFactorsList hz
    have d : z ∣ p+1 := dm.trans (Nat.ordCompl_dvd x 2)
    have z2 : z ≠ 2 := fun eq => oddm (eq ▸ dm)
    refine ⟨prime,d,?_⟩
    exact (h.divisor_mem p hpP z prime z2 d).imp_right (fun m => free_of_dvd h hp m d)
  · intro z hzp z2 d
    have dzm : z ∣ m := by
      have hd : z ∣ 2^u*m := mix ▸ d
      rcases hzp.dvd_mul.mp hd with t|t
      · have dz := hzp.dvd_of_dvd_pow t
        exact False.elim (z2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp dz))
      · exact t
    exact (Nat.mem_primeFactorsList mp.ne').mpr ⟨hzp,dzm⟩

end RootClasses49169

namespace RootClasses49169
open Finset
open BaseCertificate49169

/-- A residual root charged to a free terminal cannot have a successor below its table entry. -/
theorem terminal_lower {n p q : ℕ} {S P : Finset ℕ}
    (h : Support n S P) (hp : p ∈ heads P) (hq : q ∈ free (chosen P))
    (qd : q ∣ p+1) (smin : ∀ z ∈ S, 5700 ≤ z) (sprime : ∀ z ∈ S, z.Prime) :
    threshold q ≤ p := by
  have hrest := (mem_filter.mp hp).1
  have hpP := rest_sub P hrest
  have ⟨pp,p2,_,_⟩ := (h.mem_iff p).mp hpP
  have terms := free_sub P hq
  have hqP : q ∈ P := by
    rcases mem_union.mp (mem_filter.mp hq).1 with m|m
    · have inc : initial ⊆ core := by decide
      exact h.core_sub (inc m)
    · exact (mem_inter.mp m).1
  have ⟨qp,q2,_,qS⟩ := (h.mem_iff q).mp hqP
  have ev : 2 ∣ p+1 := by rcases pp.eq_two_or_odd with he|he <;> omega
  by_cases repeated : ∃ z ∈ S, z ∣ p+1
  · obtain ⟨z,hz,zd⟩ := repeated
    have zp := sprime _ hz
    have zlow := smin _ hz
    have z2 : z ≠ 2 := by omega
    have cqz : q.Coprime z := (Nat.coprime_primes qp zp).mpr (fun he => qS (he ▸ hz))
    have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two qp).mpr (Ne.symm q2)
    have c2z : Nat.Coprime 2 z := (Nat.coprime_primes Nat.prime_two zp).mpr (Ne.symm z2)
    have dd : 2*(q*z) ∣ p+1 := (c2q.mul_right c2z).mul_dvd_of_dvd_of_dvd ev (cqz.mul_dvd_of_dvd_of_dvd qd zd)
    have low := Nat.le_of_dvd (Nat.succ_pos p) dd
    have m := Nat.mul_le_mul_left (2*q) zlow
    have total : (2*q)*5700 ≤ p+1 := m.trans (by simpa only [Nat.mul_assoc] using low)
    exact (terminal_min terms).1.trans (by omega)
  · let m := (p+1) / 2^(p+1).factorization 2
    have h0 : p+1 ≠ 0 := Nat.succ_ne_zero _
    have md : m ∣ p+1 := Nat.ordCompl_dvd (p+1) 2
    have mpos : 0 < m := Nat.ordCompl_pos 2 h0
    have m2 : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two h0
    have mix : p+1 = 2^(p+1).factorization 2*m :=
      (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm
    have key (z : ℕ) (zp : z.Prime) (dz : z ∣ m) : z ∈ P ∧ z ∈ terminals := by
      have z2 : z ≠ 2 := fun he => m2 (he ▸ dz)
      have d := dz.trans md
      rcases h.divisor_mem p hpP z zp z2 d with s|simple
      · exact (repeated ⟨z,s,d⟩).elim
      · exact ⟨simple,free_sub P (free_of_dvd h hp simple d)⟩
    have square : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr (by
      intro z zp bad
      have dz : z ∣ m := (dvd_mul_right z z).trans bad
      exact h.square_free_at z (key z zp dz).1 p hpP (bad.trans md))
    have smallset : m.primeFactors ⊆ terminals := by
      intro z hz
      exact (key z (Nat.prime_of_mem_primeFactors hz) (Nat.dvd_of_mem_primeFactors hz)).2
    have qmem : q ∈ m.primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨qp,?_,mpos.ne'⟩
      have dz : q ∣ 2^(p+1).factorization 2*m := mix ▸ qd
      rcases qp.dvd_mul.mp dz with hd|hd
      · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow hd)))
      · exact hd
    have pbig := h.large p hpP (rest_ne_core hrest)
    apply lower_of_terminal_subset (passes_prime pp pbig) pbig
      (Nat.prime_two.factorization_pos_of_dvd h0 ev) (h.residue p hpP (rest_ne_core hrest))
      (rest_ne_optional hrest) smallset qmem
    rwa [Nat.prod_primeFactors_of_squarefree square]

end RootClasses49169

namespace RootClasses49169
open Finset
open BaseCertificate49169

/-- A head without a terminal divisor is dyadic, has one repeated odd factor,
or has at least two repeated odd factors (with multiplicity). -/
theorem classes_without_terminal {p n : ℕ} {S P : Finset ℕ} (h : Support n S P)
    (hp : p ∈ heads P) (ht : p ∉ terminalHeads P) :
    (∃ u, p+1 = 2^(u+1)) ∨
    (∃ u, ∃ z ∈ S, p+1 = 2^(u+1)*z) ∨
    (∃ u : ℕ, ∃ l : List ℕ, p+1 = 2^(u+1)*l.prod ∧ 2 ≤ l.length ∧ ∀ z ∈ l, z ∈ S) := by
  obtain ⟨u,l,eq,info,_⟩ := head_words h hp
  have inS : ∀ z ∈ l, z ∈ S := by
    intro z hz
    obtain ⟨_,dz,s|t⟩ := info z hz
    · exact s
    · exact False.elim (ht (mem_filter.mpr ⟨hp,z,t,dz⟩))
  cases l with
  | nil => exact Or.inl ⟨u,by simpa using eq⟩
  | cons z tl =>
    cases tl with
    | nil => exact Or.inr (Or.inl ⟨u,z,inS z (by simp),by simpa using eq⟩)
    | cons y rest => exact Or.inr (Or.inr ⟨u, z::y::rest, eq, by simp, inS⟩)

theorem edge_shape {n : ℕ} {S P : Finset ℕ} (h : Support n S P)
    (h13 : 13 ∉ S) {q p : ℕ} (hp : p ∈ rest P) (hq : q ∈ rest P) (qd : q ∣ p+1) :
    p=2*q-1 ∨ p=8*q-1 ∨ p=32*q-1 ∨ 38*q≤p+1 := by
  have hpP := rest_sub P hp
  have hqP := rest_sub P hq
  have hpC := rest_ne_core hp
  have hqC := rest_ne_core hq
  obtain ⟨pp,pne,_,_⟩ := (h.mem_iff p).mp hpP
  obtain ⟨qp,qne,_,_⟩ := (h.mem_iff q).mp hqP
  have pm := h.residue p hpP hpC
  have qm := h.residue q hqP hqC
  have po : p%2=1 := by rcases pp.eq_two_or_odd with eq|odd <;> omega
  have qo : q%2=1 := by rcases qp.eq_two_or_odd with eq|odd <;> omega
  obtain ⟨j,heq⟩ := qd
  have two := congrArg (fun x : ℕ => x%2) heq
  have three := congrArg (fun x : ℕ => x%3) heq
  change (p+1)%2 = (q*j)%2 at two
  rw [Nat.mul_mod,qo,Nat.one_mul,Nat.mod_mod] at two
  change (p+1)%3 = (q*j)%3 at three
  rw [Nat.mul_mod,qm,Nat.one_mul,Nat.mod_mod] at three
  have ban (d : ℕ) (hd : d ∈ ({3,5,7,13,31,223} : Finset ℕ)) : ¬d ∣ j := by
    intro dd
    apply h.bans h13 p hpP hpC d hd
    rw [heq]
    exact dd.trans (dvd_mul_left j q)
  have choices : j=2 ∨ j=8 ∨ j=32 ∨ 38≤j := by
    have n5 := ban 5 (by decide)
    have n7 := ban 7 (by decide)
    have n13 := ban 13 (by decide)
    by_cases high : 38 ≤ j
    · exact Or.inr (Or.inr (Or.inr high))
    have tab : ∀ k ∈ range 38, k%2=0 → k%3=2 → ¬5 ∣ k → ¬7 ∣ k → ¬13 ∣ k →
        k=2 ∨ k=8 ∨ k=32 := by decide
    rcases tab j (mem_range.mpr (by omega)) (by omega) (by omega) n5 n7 n13 with h|h|h <;> tauto
  rcases choices with eq|eq|eq|hi
  · left; rw [eq,Nat.mul_comm] at heq; omega
  · right; left; rw [eq,Nat.mul_comm] at heq; omega
  · right; right; left; rw [eq,Nat.mul_comm] at heq; omega
  · right; right; right; rw [heq,Nat.mul_comm q j]; exact Nat.mul_le_mul_right q hi

end RootClasses49169

namespace RootCost54310
open Finset BaseCertificate49169 RootClasses49169
open HeadForest49169 (bound cap)
open SingleHeads49169 (eligible)

private theorem wheel_ok {p : ℕ} (hp : p.Prime) (large : 300 < p) : eligible p = true := by
  have h := hp.coprime_factorial_of_lt large
  simpa only [eligible,SingleHeads49169.wheel_eq,beq_iff_eq] using h.gcd_eq_one

theorem residual {n : ℕ} {S P : Finset ℕ}
    (h : Support n S P) (hk : 0 < S.card) (hs : ∀ z ∈ S, z.Prime)
    (hr : ∀ z ∈ S, 5700 ≤ z) (hrk : ∀ z ∈ S, 600*S.card ≤ z)
    (single_cost : ∀ H : Finset ℕ,
      (∀ p∈H, ∃ z∈S, ∃ u : ℕ, 0<u ∧ p+1=2^u*z) →
      (∀ p∈H, p%3=1 ∧ eligible p=true) →
      (∑ p∈H, bound eligible 4 p) ≤ 177/1000000) :
    (∑ p∈P\core, 1/(p:ℚ)) ≤ 343/1000000 + 177/1000000 + 21/3594000 := by
  classical
  let U := bound eligible 4
  let Hd := (heads P).filter (fun p => ∃ u : ℕ, p+1=2^u)
  let Hs := (heads P).filter (fun p => ∃ z ∈ S, ∃ u : ℕ, 0<u ∧ p+1=2^u*z)
  let Hm := (heads P).filter (fun p => ∃ u : ℕ, ∃ l : List ℕ,
    p+1=2^(u+1)*l.prod ∧ 2 ≤ l.length ∧ ∀ z ∈ l, z ∈ S)
  have pinfo (p : ℕ) (hp : p ∈ rest P) : p.Prime ∧ 1899≤p ∧ p%3=1 ∧ eligible p=true := by
    have m := rest_sub P hp
    have a := ((h.mem_iff p).mp m).1
    have b := h.large p m (rest_ne_core hp)
    exact ⟨a,b,h.residue p m (rest_ne_core hp),wheel_ok a (by omega)⟩
  have hcap (p : ℕ) (hp : p ∈ heads P) : U p ≤ cap p :=
    HeadForest49169.bound_le_cap eligible 4 p (le_trans (by decide) (pinfo p (mem_filter.mp hp).1).2.1)
  have co : Disjoint core optional := by decide
  have parts : P\core = chosen P ∪ rest P := by
    ext p
    simp only [chosen,rest,mem_sdiff,mem_union,mem_inter,not_or]
    by_cases c : p ∈ core
    · have : p ∉ optional := fun m => Finset.disjoint_left.mp co c m
      tauto
    · tauto
  have disj : Disjoint (chosen P) (rest P) := by
    rw [Finset.disjoint_left]
    intro p m r
    exact (mem_sdiff.mp r).2 (mem_union_right _ m)
  have cover : heads P ⊆ (((terminalHeads P ∪ Hd) ∪ Hs) ∪ Hm) := by
    intro p hp
    by_cases term : p ∈ terminalHeads P
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ term))
    rcases classes_without_terminal h hp term with ⟨u,he⟩|⟨u,z,hz,he⟩|hm
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,u+1,he⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,z,hz,u+1,Nat.succ_pos _,he⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hm⟩)
  have inside : (((terminalHeads P ∪ Hd) ∪ Hs) ∪ Hm) ⊆ rest P := by
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_ <;>
      exact fun _ m => (mem_filter.mp (mem_filter.mp m).1).1
  let T := free (chosen P)
  have terms : (∑ p∈terminalHeads P, U p) ≤ ∑ q∈T, 2/((threshold q:ℚ)-1) := by
    let H := terminalHeads P
    have sel (p : ℕ) (hp : p ∈ H) : ∃ q ∈ T, q ∣ p+1 := (mem_filter.mp hp).2
    let pick (p : ℕ) := if m : p ∈ H then (sel p m).choose else 0
    have spec (p : ℕ) (m : p ∈ H) : pick p ∈ T ∧ pick p ∣ p+1 := by
      simpa only [pick,dif_pos m] using (sel p m).choose_spec
    have Tsub : T ⊆ terminals := by
      intro q hq
      rcases mem_union.mp (mem_filter.mp hq).1 with m|m
      · exact mem_union_left _ m
      · exact mem_union_right _ (chosen_sub P m)
    have inP (q : ℕ) (m : q ∈ T) : q ∈ P := by
      rcases mem_union.mp (mem_filter.mp m).1 with a|b
      · have sc : initial ⊆ core := by decide
        exact h.core_sub (sc a)
      · exact (mem_inter.mp b).1
    apply charge_to_terminals (pick:=pick) (fun p hp => (spec p hp).1) _ _ Tsub
    · intro a ha b hb eq
      apply h.unique_supplier (pick a) (inP _ (spec a ha).1) a (rest_sub P (mem_filter.mp (mem_filter.mp ha).1).1)
        b (rest_sub P (mem_filter.mp (mem_filter.mp hb).1).1) (spec a ha).2
      rw [eq]
      exact (spec b hb).2
    · intro p hp
      have hm := (mem_filter.mp hp).1
      obtain ⟨hq,hd⟩ := spec p hp
      have lb := terminal_lower h hm hq hd hr hs
      have lq := (terminal_min (Tsub hq)).2.1
      have lq' : (2:ℚ) ≤ threshold (pick p) := by exact_mod_cast lq
      have lp' : (threshold (pick p):ℚ) ≤ p := by exact_mod_cast lb
      exact (hcap _ hm).trans ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))
  have dyadic := ForestAssembly49169.dyadic_heads Hd U (by
    intro p hp
    obtain ⟨u,he⟩ := (mem_filter.mp hp).2
    exact ⟨u,by omega⟩) (by
    intro p hp
    have m := (mem_filter.mp (mem_filter.mp hp).1).1
    have data := pinfo p m
    exact ⟨data.2.1,rest_ne_optional m,passes_prime data.1 data.2.1⟩)
    (fun p hp => hcap p (mem_filter.mp hp).1)
  have single := single_cost Hs
    (fun _ m => (mem_filter.mp m).2) (fun p m => (pinfo p (mem_filter.mp (mem_filter.mp m).1).1).2.2)
  have multi := MixedHeads49169.mixed_of_words S Hm (by omega) hrk (fun _ m => (mem_filter.mp m).2)
  have multi' : (∑ p∈Hm, U p) ≤ 21/3594000 :=
    (sum_le_sum (fun p m => hcap p (mem_filter.mp m).1)).trans multi
  have no13 : 13 ∉ S := fun m => by have := hr _ m; omega
  have total := ForestAssembly49169.residual_cost (P\core) (chosen P) (rest P) (terminalHeads P) Hd Hs Hm U
    _ _ _ _ parts disj
    (fun p hp => (pinfo p hp).1.pos)
    (fun p hp => HeadForest49169.node eligible 4 p ((pinfo p hp).1.two_le)) (by
      intro p hp q hq hd
      apply HeadForest49169.edge eligible 4 q p ((pinfo q hq).1.two_le) (pinfo p hp).2.2.2
      rcases edge_shape h no13 hp hq hd with a|b|c|d <;> omega)
    (fun q hq p hp r hr' => h.unique_supplier q (rest_sub P hq) p (rest_sub P hp) r (rest_sub P hr'))
    cover inside terms dyadic single multi'
  have base := base_budget (chosen_sub P) (compatible_chosen h)
  dsimp only [T] at total
  linarith only [base,total]

end RootCost54310

/-- Both binary half-orders force at least nine repeated odd primes. Charging
the simple-prime chains to their first node bounds the remaining abundance
strictly below the abundance required by unitary perfection. -/
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H2_R1.H2 := by
  classical
  intro r
  refine ⟨0, ?_⟩
  intro n hn _hnsq S hS hsize hthin _h4 h3 h5 h7 h19 _hsup _h16 _h64 h31
    hsmall h223 h991 h1783 ha hthick _hk2 hk20 _hr _hseed _h256 _h16384 hcase _he1 _he2
  have marks : 9 ≤ S.card ∧
      (({64513,101377,1376257} : Finset ℕ) ⊆ S ∨
       ({79873,2424833,3993601,618289153,88411008890881,
          10259749374292951523157004642279801700591617} : Finset ℕ) ⊆ S) := by
    rcases DirectCases54310.cases hcase with ⟨_,res,h1,h2,h3'⟩|⟨_,res,h1,h2,h3'⟩
    · have nine := Nine16128.card_le hn hS (fun z hz => (hsize z hz).1)
        hsmall h5 h19 h1 h2 h3' res
      exact ⟨nine,Or.inl (by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact h1
        · exact h2
        · exact h3')⟩
    · obtain ⟨marked,nine⟩ := B19968.support hn hS (fun z hz => (hsize z hz).1) hsmall h5
        h1 h2 h3' res hthick
        (Blocks54310.representatives OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3)
      exact ⟨nine,Or.inr marked⟩
  obtain ⟨hk9,marked⟩ := marks
  have hk8 := (by decide : 8 ≤ 9).trans hk9
  have hpos : 0 < padicValNat 2 n := Nat.lt_of_lt_of_le (by decide : 0 < 2304) ha
  have ha32 : 32 ≤ padicValNat 2 n := (by decide : 32 ≤ 2304).trans ha
  have hcard z (hz : z ∈ S) := (hsize z hz).2
  have hmin := Thin49169.floor5700 S hk8 hcard hthin
  have hminK := MixedHeads49169.prime_floor S hk20 hcard hthin
  have hprime z (hz : z∈S) := ((hS z).mp hz).1
  obtain ⟨P, data⟩ := UnitaryCore49169.setup_forest hn hS hpos
    (fun z hz => le_trans (by decide : 1899 ≤ 5700) (hmin z hz)) hcard
    (UnitaryCore49169.core_dvd h3 h5 h7 h19 h31 h223 h991 h1783) hsmall
  have supp : RootClasses49169.Support n S P :=
    ⟨data.mem_iff, data.core_sub, data.large, data.residue, data.divisor_mem,
     data.unique_supplier, data.square_free_at,
     fun h13 _ hp ho _ hq => UnitaryCore49169.outside_donor_bans data h13 hp ho hq⟩
  have wheel (z : ℕ) (hz : z∈S) : SingleHeads49169.eligible z=true := by
    have large : 300 < z := (by decide : 300 < 5700).trans_le (hmin z hz)
    have cp := (hprime z hz).coprime_factorial_of_lt large
    simpa only [SingleHeads49169.eligible,SingleHeads49169.wheel_eq,beq_iff_eq] using cp.gcd_eq_one
  have bound := RootCost54310.residual supp ((by decide : 0<9).trans_le hk9) hprime hmin hminK
    (fun H repr valid => SingleFiber54310.single_heads H S repr valid marked hk9 hk20 hmin wheel
      (Thin49169.reciprocal_sum S hcard hthin))
  exact False.elim (Deficit49169.contradiction data.abundance
    (MixedHeads49169.binary_budget _ ha32) (MixedHeads49169.repeated_budget S hk8 hminK)
    bound Forest49169.product_le_of_sum)
