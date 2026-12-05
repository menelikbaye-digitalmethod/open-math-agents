import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2
import Mathlib.NumberTheory.Multiplicity

/-! Arithmetic restrictions and residual balance equations in the repeated-257 branch of Erdős 1052. -/

/-
# Arithmetic restrictions for a repeated prime 257 with 5 present

We connect PR #45660's unique dyadic source to the full balance. A prime
divisor of the 257-source and the unique supplier of 3 exclude the first nine
possible positive two-adic valuations of the 257-exponent. A fixed cofactor
of 2^2056+1 then forces the dyadic seed to contribute exactly one 257.

The support estimates use the formal prime-path bounds from the accepted
ancestor, based on S. W. Graham's method for unitary perfect numbers.
The resulting inequalities apply to every hypothetical solution in this step.
-/

/- Two bounds and an exact valuation formula for the weight of 257 allocated
to the dyadic source. Both sources and their uniqueness are from PR #45660. -/
namespace OMA.Weight257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (source_unique unique_allocation dyadic_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem dyadic_limits {a e i j : ℕ} {P X : Finset ℕ}
    (pr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(257^e+1)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p))
    (sub : X⊆P)
    (eq : (2^a+1)*(∏ p∈X,(p+1))=2^i*257^j*(∏ p∈X,p)) :
    j≤e ∧ 8*j≤a := by
  obtain ⟨Z,zP,k,l,k',l',ez,ec,kt,lt,_⟩ := unique_allocation pr E
  obtain ⟨_,_,jl⟩ := source_unique (fun p hp => pr p (sub hp)) (fun p hp => pr p (zP hp)) eq ez
  obtain ⟨da,_,_⟩ := dyadic_index (fun p hp => (pr p (zP hp)).1.pos)
    (fun p hp => (pr p (mem_sdiff.mp hp).1).1.pos) ez ec kt lt
  have expo : 2^(8*l) ≤ 257^l := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) l
  have logs : 8*l≤(257^l).log2 := (Nat.le_log2 (by positivity)).mpr expo
  omega

theorem seed_valuation {a : ℕ} (ha : a%16=8) :
    (2^a+1).factorization 257 = 1 + (a/8).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  let : Fact (Nat.Prime 257) := ⟨hp⟩
  have odd : Odd (a/8) := by rw [Nat.odd_iff]; omega
  have decomp : a = 8*(a/8) := by omega
  have poweq : (2:ℕ)^a = 256^(a/8) := by
    calc 2^a = 2^(8*(a/8)) := congrArg (fun k : ℕ => 2^k) decomp
         _ = 256^(a/8) := by rw [pow_mul]; rfl
  have lte := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1)
    (by decide) (by decide) (by decide) odd
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,poweq]
  simpa only [one_pow,show padicValNat 257 (256+1) = 1 by decide +kernel] using lte

theorem weight_formula {a i j : ℕ} {X : Finset ℕ} (ha : a%16=8)
    (pr : ∀p∈X,p.Prime ∧ p≠257)
    (eq : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    j = 1 + (a/8).factorization 257 + ∑p∈X,(p+1).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have plus (p : ℕ) (_ : p∈X) : p+1≠0 := by omega
  have nz (p : ℕ) (h : p∈X) := (pr p h).1.ne_zero
  have off (p : ℕ) (h : p∈X) : p.factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (pr p h).2 ((Nat.prime_dvd_prime_iff_eq hp (pr p h).1).mp hd).symm)
  have off2 : (2^i:ℕ).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (by decide : ¬257∣2) (hp.dvd_of_dvd_pow hd))
  have ev := congrArg (fun n : ℕ => n.factorization 257) eq
  change ((2^a+1)*(∏p∈X,(p+1))).factorization 257 =
    (2^i*257^j*(∏p∈X,p)).factorization 257 at ev
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,seed_valuation ha,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,off2,
      Nat.factorization_pow_self hp,Nat.factorization_prod_apply nz,sum_eq_zero off] at ev
  omega

theorem original_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hf : 5∣n) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) ∧ 5∈P ∧ 0<e ∧
      (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hd,simple⟩ := simple_of_unique_repeated h.2.ne' unique
  obtain ⟨prime,bal⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hd,h.2.ne'⟩) (by decide) simple
  refine ⟨?_,?_,hz.factorization_pos_of_dvd h.2.ne' hd,?_⟩
  · intro p hp
    exact ⟨(prime p hp).1,(prime p hp).2,by simpa using (mem_filter.mp hp).2⟩
  · exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_five,hf,h.2.ne'⟩⟩,by decide⟩
  · simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using bal

/-- A uniform bound on the smaller source index already bounds the requested weight. -/
theorem bounded_of_min {B : ℕ}
    (small : ∀ (a e : ℕ) (P : Finset ℕ), a%16=8 → 0<e → Even e →
      (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) → 5∈P →
      (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) → min a e ≤ B) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1.H1 := by
  refine ⟨B,?_⟩
  intro n h unique h8 even h5
  dsimp only
  intro X sub i j eq
  obtain ⟨pr,m5,ep,bal⟩ := original_balance h unique h5
  obtain ⟨je,ja⟩ := dyadic_limits pr bal sub eq
  have bounds := small _ _ _ h8 ep even pr m5 bal
  omega

end OMA.Weight257

/- A multiple of 1024 is necessary for the even 257-adic index.
Each eliminated two-adic class has an explicit divisor of 257^e+1. The
normalized factor balance allows only 5 to supply a factor of 3. -/
namespace OMA.Weight257Sieve
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow exists_prime_mod3)

theorem double_index {e d q : ℕ} (h : d ∣ e) (wit : q ∣ 257^d+1)
    (ban : ¬q∣257^e+1) : 2*d ∣ e := by
  obtain ⟨k,ek⟩ := h
  rcases Nat.even_or_odd k with ev|od
  · obtain ⟨n,hn⟩ := ev
    exact ⟨n,by rw [ek,hn]; ring⟩
  · exfalso
    apply ban
    rw [ek,pow_mul]
    exact wit.trans (by simpa using od.nat_add_dvd_pow_add_pow (257^d) 1)

theorem thousand_twenty_four {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P, p.Prime ∧ p≠2) (m5 : 5∈P) (even : Even e)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    1024 ∣ e := by
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_,uniq,_,_,_,seed,_⟩ := facts pr hK bal
  have off (p : ℕ) (h5 : p≠5) (edge : 3∣p+1) : p∉P := by
    intro mem
    exact h5 (uniq 3 (by decide) (by decide) (by decide) p mem 5 m5 edge (by decide))
  have direct (p : ℕ) (prime : p.Prime) (h2 : p≠2) (hz : p∉({257}:Finset ℕ))
      (h5 : p≠5) (edge : 3∣p+1) : ¬p∣257^e+1 :=
    fun div => off p h5 edge (seed p prime h2 hz div)
  have indirect (p c : ℕ) (pp : p.Prime) (p2 : p≠2) (pz : p∉({257}:Finset ℕ))
      (pc : c.Prime) (c2 : c≠2) (cz : c∉({257}:Finset ℕ)) (c5 : c≠5)
      (bad : 3∣c+1) (edge : c∣p+1) : ¬p∣257^e+1 :=
    fun div => off c c5 bad (child c pc c2 cz p (seed p pp p2 pz div) edge)
  have no25 : ¬25∣257^e+1 := by
    intro h
    exact S_sq pr hK bal Nat.prime_five (by decide) (by decide)
      ((h.mul_left (2^a+1)).mul_right (∏p∈P,(p+1)))
  have d2 : 2∣e := even.two_dvd
  have d4 : 4∣e := double_index d2 (by decide +kernel : 25∣257^2+1) no25
  have d8 : 8∣e := double_index d4 (by decide +kernel : 17∣257^4+1)
    (direct 17 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d16 : 16∣e := double_index d8 (by decide +kernel : 1601∣257^8+1)
    (direct 1601 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d32 : 32∣e := double_index d16 (by decide +kernel : 25409∣257^16+1)
    (direct 25409 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d64 : 64∣e := double_index d32 (by decide +kernel : 65537∣257^32+1)
    (direct 65537 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d128 : 128∣e := double_index d64 (by decide +kernel : 769∣257^64+1)
    (indirect 769 11 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have d256 : 256∣e := double_index d128 (by decide +kernel : 7681∣257^128+1)
    (indirect 7681 23 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have d512 : 512∣e := double_index d256 (by decide +kernel : 25601∣257^256+1)
    (direct 25601 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d1024 : 1024∣e := double_index d512 (by decide +kernel : 40961∣257^512+1)
    (direct 40961 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  exact d1024

/-- If 257 divided a, the fixed cofactor of 2^2056+1 would supply a
second simple prime congruent to two modulo three, besides 5. -/
theorem seed_has_one_copy {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (m5 : 5∈P) (ha : a%16=8)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    ¬257∣a := by
  rintro ⟨k,ak⟩
  have phi : a=2056*(2*(k/16)+1) := by omega
  let C : ℕ := (2^2056+1)/(257^2)
  have residue : C%3=2 := by decide +kernel
  have two : ¬2∣C := by decide +kernel
  have five : ¬5∣C := by decide +kernel
  have special : ¬257∣C := by decide +kernel
  have divides : C∣2^2056+1 := ⟨257^2,by decide +kernel⟩
  obtain ⟨p,pp,pd,pm⟩ := exists_prime_mod3 C residue
  have p2 : p≠2 := by rintro rfl; exact two pd
  have p5 : p≠5 := by rintro rfl; exact five pd
  have pz : p∉({257}:Finset ℕ) := by
    intro mem
    exact special ((mem_singleton.mp mem) ▸ pd)
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨_,seed,unique,_⟩ := facts pr hK bal
  have odd : Odd (2*(k/16)+1) := ⟨k/16,rfl⟩
  have extend : 2^2056+1 ∣ 2^a+1 := by
    rw [phi,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^2056) 1
  have mem := seed p pp p2 pz (pd.trans (divides.trans extend))
  exact p5 (unique 3 (by decide) (by decide) (by decide) p mem 5 m5 (by omega) (by decide))

end OMA.Weight257Sieve

/- The factor 7 when 5 is simple and 257 is the sole repeated odd prime.

The finite path bound, the Mersenne product estimate, and the geometric
product for roots supported on two primes are the Graham-type lemmas in
the accepted ancestor by @studer. For the path starting at 3 we retain its
unique successor 5 and the lower bound 19 on the next successor. -/

namespace OMA.Weight257Forest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def weight (p : ℕ) : ℚ :=
  if p=3 then 16/9 else if p=5 then 4/3 else if p=7 then 1
  else ((p:ℚ)+1)/((p:ℚ)-1)

private theorem weight_bounds {p : ℕ} (hp : p.Prime) (h7 : p≠7) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  simpa only [weight,if_neg h3,if_neg h5,if_neg h7] using
    And.intro (one_add_le_B hp.two_le) (le_refl (((p:ℚ)+1)/((p:ℚ)-1)))

private theorem weight_pos {p : ℕ} (hp : p.Prime) (h7 : p≠7) : 0 < weight p := by
  have := (weight_bounds hp h7).1
  have h : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
  linarith

/-- Without 7 the Mersenne roots and the roots using 257 give a uniform
bound, valid for all exponents and all finite leaf sets. -/
theorem leaf_product {z : ℕ} (hz : z.Prime) (hz4 : 4≤z) (L : Finset ℕ)
    (hL : ∀ p∈L, p.Prime ∧ p≠2 ∧ p≠7)
    (leaf : ∀ p∈L, ∀ c, c.Prime → c≠2 → c∣p+1 → c∈({z}:Finset ℕ)) :
    (∏ p∈L, weight p) ≤ (16/9*(16/15)*(64/63)*(2048/2047)) * ((z:ℚ)/(z-3)) := by
  classical
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hm (p : ℕ) (h : p∈M) := (Finset.mem_filter.mp h).1
  have hzmem (p : ℕ) (h : p∈Z) := (Finset.mem_filter.mp h).1
  have m : (∏ p∈M, weight p) ≤ 16/9*(16/15)*(64/63)*(2048/2047) := by
    have bound := mersenne_bound weight M (fun p hp => (hL p (hm p hp)).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => ⟨weight_pos (hL p (hm p hp)).1 (hL p (hm p hp)).2.2,
        (weight_bounds (hL p (hm p hp)).1 (hL p (hm p hp)).2.2).2⟩)
      (by norm_num [weight])
    norm_num [weight] at bound ⊢
    exact bound
  have zbound : (∏ p∈Z, weight p) ≤ ((z:ℚ)/(z-3)) := by
    calc
      _ ≤ ∏ p∈Z, (((p:ℚ)+1)/((p:ℚ)-1)) :=
        Finset.prod_le_prod (fun p hp => (weight_pos (hL p (hzmem p hp)).1
          (hL p (hzmem p hp)).2.2).le) (fun p hp => (weight_bounds (hL p (hzmem p hp)).1
          (hL p (hzmem p hp)).2.2).2)
      _ ≤ _ := by
        have bound := zleaf_bound (z:=z) hz4 1 (by decide) Z (fun p hp =>
          zleaf_form hz (by omega) (hL p (hzmem p hp)).1 (hL p (hzmem p hp)).2.1
            (leaf p (hzmem p hp)) (Finset.mem_filter.mp hp).2)
        simpa using bound
  have e : (∏ p∈M,weight p) * (∏ p∈Z,weight p) = ∏ p∈L,weight p :=
    Finset.prod_filter_mul_prod_filter_not L _ _
  rw [← e]
  exact mul_le_mul m zbound
    (Finset.prod_nonneg fun p hp => (weight_pos (hL p (hzmem p hp)).1 (hL p (hzmem p hp)).2.2).le)
    (by norm_num)

set_option maxRecDepth 3000 in
/-- Every such simple-prime support contains 7, independently of the allocation
of the simple primes between its dyadic and odd source equations. -/
theorem seven_mem {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (h5 : 5∈P) (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) : 7∈P := by
  classical
  by_contra h7
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hK balance
  have ne7 {p : ℕ} (hp : p∈P) : p≠7 := fun eq => h7 (eq ▸ hp)
  have hweight : ∀ p∈P, 1+1/(p:ℚ)≤weight p ∧ weight p≤((p:ℚ)+1)/((p:ℚ)-1) :=
    fun p hp => weight_bounds (pr p hp).1 (ne7 hp)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance weight hweight
    (fun p hp c hc edge _ hmod => by
      rcases eq_or_ne c 3 with rfl|h3
      · have eq : p=5 := unique 3 (by decide) (by decide) (by decide) p hp 5 h5 edge (by decide)
        rw [eq]
        norm_num [weight]
      rcases eq_or_ne c 5 with rfl|h5c
      · have floor : 19≤p := by
          by_contra! small
          have possibilities : p=4 ∨ p=9 ∨ p=14 := by omega
          have prime := (pr p hp).1
          rcases possibilities with rfl|rfl|rfl <;> norm_num at prime
        have lb := ((hweight p hp).2).trans (B_anti (a:=19) (by decide) floor)
        rw [show weight 5=(4/3:ℚ) by norm_num [weight]]
        norm_num at lb ⊢
        linarith
      · exfalso
        exact hmod (by simp only [weight,if_neg h3,if_neg h5c,if_neg (ne7 hc)]))
  have cap := leaf_product (z:=257) (by decide) (by decide) L
    (fun p hp => ⟨(pr p (sub hp)).1,(pr p (sub hp)).2,ne7 (sub hp)⟩) leaf
  have h2 : (1:ℚ)/2^a ≤ 1/256 := by
    have hpow : (2:ℚ)^8 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he' : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ 258/257 := by
    have hpow : (257:ℚ)^1 ≤ 257^e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have left : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤
      (257/256:ℚ)*(258/257) := mul_le_mul (by linarith) he' (by positivity) (by norm_num)
  have pos : 0 ≤ ∏p∈L,weight p :=
    Finset.prod_nonneg fun p hp => (weight_pos (pr p (sub hp)).1 (ne7 (sub hp))).le
  have all := mul_le_mul left cap pos (by norm_num)
  have rat : (257/256 * (258/257) : ℚ)*
      ((16/9*(16/15)*(64/63)*(2048/2047)) * (257/(257-3))) < 2 := by norm_num
  exact (not_lt_of_ge ineq) (all.trans_lt rat)

end OMA.Weight257Forest

/- Uniform weight certificates for the branch with one repeated odd prime 257.
The finite path and root estimates are from the accepted ancestor by @studer.
The concrete certificate forces at least one of 13, 19, 31 when 5 is present. -/

namespace OMA.Weight257Profiles
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- The two classes of roots, for any weights dominated by the path weight at
each leaf. Only the four small Mersenne weights enter the resulting bound. -/
theorem roots {z : ℕ} (hz : z.Prime) (hz4 : 4≤z) (L : Finset ℕ) (w : ℕ → ℚ)
    (pr : ∀ p∈L, p.Prime ∧ p≠2)
    (leaf : ∀ p∈L, ∀ c, c.Prime → c≠2 → c∣p+1 → c∈({z}:Finset ℕ))
    (pw : ∀ p∈L, 0<w p ∧ w p≤B p)
    (small : 1≤w 3 ∧ 1≤w 7 ∧ 1≤w 31 ∧ 1≤w 127) :
    ∏ p∈L,w p ≤ ((w 3*w 7*w 31*w 127)*(2048/2047))*((z:ℚ)/(z-3)) := by
  classical
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hm (p : ℕ) (hp : p∈M) : p∈L := (Finset.mem_filter.mp hp).1
  have hzp (p : ℕ) (hp : p∈Z) : p∈L := (Finset.mem_filter.mp hp).1
  have hM := mersenne_bound w M (fun p hp => (pr p (hm p hp)).1)
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => pw p (hm p hp)) small
  have hZ : (∏ p∈Z,w p) ≤ ((z:ℚ)/(z-3)) := by
    calc _ ≤ ∏p∈Z,B p := Finset.prod_le_prod (fun p hp => (pw p (hzp p hp)).1.le)
                          (fun p hp => (pw p (hzp p hp)).2)
         _ ≤ _ := by
           have h := zleaf_bound (z:=z) hz4 1 (by decide) Z (fun p hp =>
             zleaf_form hz (by omega) (pr p (hzp p hp)).1 (pr p (hzp p hp)).2
               (leaf p (hzp p hp)) (Finset.mem_filter.mp hp).2)
           simpa using h
  have split : (∏p∈M,w p)*(∏p∈Z,w p) = ∏p∈L,w p :=
    Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←split]
  obtain ⟨p3,p7,p31,p127⟩ := small
  exact mul_le_mul hM hZ (Finset.prod_nonneg fun p hp => (pw p (hzp p hp)).1.le) (by positivity)

set_option maxRecDepth 3000 in
/-- Any admissible path-weight certificate bounds the exact balance. -/
theorem certificate {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257}:Finset ℕ) → c' ∣ p+1 → c≤c') →
      w c≠B c → A c*w p≤w c)
    (small : 1≤w 3 ∧ 1≤w 7 ∧ 1≤w 31 ∧ 1≤w 127) :
    (2:ℚ) ≤ (257/256*(258/257))*(((w 3*w 7*w 31*w 127)*(2048/2047))*(257/254)) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  have pw (p : ℕ) (hp : p∈L) : 0<w p ∧ w p≤B p := by
    refine ⟨lt_of_lt_of_le ?_ (bounds p (sub hp)).1,(bounds p (sub hp)).2⟩
    unfold A
    positivity
  have rh := roots (z:=257) (by decide) (by decide) L w (fun p hp => pr p (sub hp)) leaf pw small
  rw [show (((257:ℕ):ℚ) / (((257:ℕ):ℚ)-3)) = (257/254:ℚ) by norm_num] at rh
  have h2 : (1:ℚ)/2^a ≤ 1/256 := by
    have hpow : (2:ℚ)^8 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he' : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ 258/257 := by
    have hpow : (257:ℚ)^1 ≤ 257^e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have left : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤
      (257/256:ℚ)*(258/257) := mul_le_mul (by linarith) he' (by positivity) (by norm_num)
  exact ineq.trans (mul_le_mul left rh (Finset.prod_nonneg fun p hp => (pw p hp).1.le) (by norm_num))

private def w (p : ℕ) : ℚ :=
  if p=3 then (8/5)*(80/78) else if p=5 then (6/5)*(80/78)
  else if p=7 then (8/7)*(84/82) else if p=31 then 1 else B p

set_option maxRecDepth 3000 in
/-- One of the three small primes belongs to every support in the 5-branch. -/
theorem thirteen_nineteen_or_thirtyone {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2) (h5 : 5∈P) (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    13∈P ∨ 19∈P ∨ 31∈P := by
  classical
  by_contra! missing
  obtain ⟨no13,no19,no31⟩ := missing
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hK balance
  have h3 (p : ℕ) (hp : p∈P) (h : 3∣p+1) : p=5 :=
    unique 3 (by decide) (by decide) (by decide) p hp 5 h5 h (by decide)
  have no31' {p : ℕ} (hp : p∈P) : p≠31 := fun h => no31 (h ▸ hp)
  have hb (p : ℕ) (hp : p∈P) : A p≤w p ∧ w p≤B p := by
    rcases eq_or_ne p 3 with rfl|n3
    · norm_num [w,A,B]
    rcases eq_or_ne p 5 with rfl|n5
    · norm_num [w,A,B]
    rcases eq_or_ne p 7 with rfl|n7
    · norm_num [w,A,B]
    simpa only [w,if_neg n3,if_neg n5,if_neg n7,if_neg (no31' hp)] using
      And.intro (one_add_le_B (pr p hp).1.two_le) (le_refl (B p))
  have floor5 (p : ℕ) (hp : p∈P) (edge : 5∣p+1) : 79≤p := by
    by_contra! sm
    have table : ∀ x : Fin 79, x.val.Prime → 5∣x.val+1 → x.val=19 ∨ 3∣x.val+1 := by decide +kernel
    obtain h|h := table ⟨p,sm⟩ (pr p hp).1 edge
    · exact no19 (h ▸ hp)
    · have pp := h3 p hp h
      subst p
      norm_num at edge
  have floor7 (p : ℕ) (hp : p∈P) (edge : 7∣p+1) : 83≤p := by
    by_contra! sm
    have table : ∀ x : Fin 83, x.val.Prime → 7∣x.val+1 → x.val=13 ∨ 3∣x.val+1 := by decide +kernel
    obtain h|h := table ⟨p,sm⟩ (pr p hp).1 edge
    · exact no13 (h ▸ hp)
    · have pp := h3 p hp h
      subst p
      norm_num at edge
  have proof := certificate pr ha he balance w hb (fun p hp c hc edge _ special => by
    rcases eq_or_ne c 3 with rfl|n3
    · rw [h3 p hp edge]
      norm_num [A,B,w]
    rcases eq_or_ne c 5 with rfl|n5
    · have bound := ((hb p hp).2).trans (B_anti (a:=79) (by decide) (floor5 p hp edge))
      rw [show w 5=(6/5:ℚ)*(80/78) by norm_num [w]]
      norm_num [A,B] at bound ⊢
      linarith
    rcases eq_or_ne c 7 with rfl|n7
    · have bound := ((hb p hp).2).trans (B_anti (a:=83) (by decide) (floor7 p hp edge))
      rw [show w 7=(8/7:ℚ)*(84/82) by norm_num [w]]
      norm_num [A,B] at bound ⊢
      linarith
    · exact (special (by simp only [w,if_neg n3,if_neg n5,if_neg n7,if_neg (no31' hc)])).elim)
    (by norm_num [w,B])
  norm_num [w,B] at proof

end OMA.Weight257Profiles

namespace OMA.Weight257
open Finset

theorem total_weight {a e : ℕ} {P : Finset ℕ} (ep : 0<e)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) :
    e=1+∑p∈P,(p+1).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have plus (p : ℕ) (_ : p∈P) : p+1≠0 := by omega
  have nz (p : ℕ) (h : p∈P) := (pr p h).1.ne_zero
  have off (p : ℕ) (h : p∈P) : p.factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun d => (pr p h).2.2 ((Nat.prime_dvd_prime_iff_eq hp (pr p h).1).mp d).symm)
  have two : ((2:ℕ)^(a+1)).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (by decide : ¬257∣2) (hp.dvd_of_dvd_pow d))
  have other : (257^e+1).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun d => (by decide : ¬257∣1) ((Nat.dvd_add_right (dvd_pow_self 257 ep.ne')).mp d))
  have val := congrArg (fun n : ℕ => n.factorization 257) bal
  change ((2^a+1)*(257^e+1)*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at val
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,seed,other,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,two,
      Nat.factorization_pow_self hp,Nat.factorization_prod_apply nz,sum_eq_zero off] at val
  omega

/-- Restrictions on both source exponents and on every dyadic allocation in the given step. -/
theorem actual_profile {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (h8 : padicValNat 2 n %16=8) (even : Even (n.factorization 257)) (five : 5∣n) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    1024∣e ∧ ¬257∣a ∧ 7∈P ∧ (13∈P ∨ 19∈P ∨ 31∈P) ∧
      e=1+∑p∈P,(p+1).factorization 257 ∧
      ∀X⊆P, ∀i j : ℕ, (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p) →
        j≤e ∧ 8*j≤a ∧ j=1+∑p∈X,(p+1).factorization 257 := by
  dsimp only
  obtain ⟨pr,m5,ep,bal⟩ := original_balance h unique five
  have prime := fun p hp => And.intro (pr p hp).1 (pr p hp).2.1
  have div := Weight257Sieve.thousand_twenty_four prime m5 even bal
  have notDiv := Weight257Sieve.seed_has_one_copy prime m5 h8 bal
  have h8div : padicValNat 2 n / 8 ∣ padicValNat 2 n := ⟨8,by omega⟩
  have zero := Nat.factorization_eq_zero_of_not_dvd (fun d => notDiv (dvd_trans d h8div))
  have seed := seed_valuation h8
  rw [zero,Nat.add_zero] at seed
  have swap := bal
  rw [Nat.add_comm (257^_) 1] at swap
  refine ⟨div,notDiv,Weight257Forest.seven_mem prime m5 (by omega) ep swap,
    Weight257Profiles.thirteen_nineteen_or_thirtyone prime m5 (by omega) ep swap,
    total_weight ep pr bal seed,?_⟩
  intro X sub i j eq
  obtain ⟨le,lower⟩ := dyadic_limits pr bal sub eq
  refine ⟨le,lower,?_⟩
  have weight := weight_formula h8 (fun p hp => ⟨(pr p (sub hp)).1,(pr p (sub hp)).2.2⟩) eq
  simpa only [zero,Nat.add_zero] using weight

end OMA.Weight257

/-
# The dyadic exponent when 257 is the repeated odd prime

From the unitary-perfect balance, 5 is the only ordinary prime permitted
to supply a factor of 3. If a prime at most 59 divides the odd part of the
dyadic exponent, an explicit divisor of the seed compels an ordinary prime
square or a second supplier of 3. Consequently a = 8 or a ≥ 488.

The Lucas certificates and modular-power verifier are extracted from the
checked earlier exponent-eleven index proof (ElevenPratt and ElevenLowPrimes).
The original index work credits @nerotulip90, @huurou and @VanyaGlazunov.
All primality and divisibility claims used here are verified by the kernel.
-/

namespace OMA.Weight257LowStrong
namespace Pratt

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt

namespace PrimeCert


set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p41 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p97 : Nat.Prime 97 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p137 : Nat.Prime 137 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p241 : Nat.Prime 241 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p673 : Nat.Prime 673 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p65537 : Nat.Prime 65537 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  refine Pratt.certify (p:=65537) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=65537) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 := by decide +kernel
    rcases discr q hq with rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=65537) (g:=3) (r:=65536) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p70313 : Nat.Prime 70313 := by
  let fs : List ℕ := [2,2,2,11,17,47]
  refine Pratt.certify (p:=70313) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=70313) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=11 ∨ q=17 ∨ q=47 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=70313) (g:=3) (r:=70312) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p11,?_⟩
      rw [Pratt.binary_pow (p:=70313) (g:=3) (r:=38990) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=70313) (g:=3) (r:=58471) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p47,?_⟩
      rw [Pratt.binary_pow (p:=70313) (g:=3) (r:=40953) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p115903 : Nat.Prime 115903 := by
  let fs : List ℕ := [2,3,3,47,137]
  refine Pratt.certify (p:=115903) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=115903) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=47 ∨ q=137 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=115903) (g:=3) (r:=115902) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=115903) (g:=3) (r:=89490) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p47,?_⟩
      rw [Pratt.binary_pow (p:=115903) (g:=3) (r:=96343) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p137,?_⟩
      rw [Pratt.binary_pow (p:=115903) (g:=3) (r:=26431) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p140627 : Nat.Prime 140627 := by
  let fs : List ℕ := [2,70313]
  refine Pratt.certify (p:=140627) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=140627) (g:=2) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=70313 := by decide +kernel
    rcases discr q hq with rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=140627) (g:=2) (r:=140626) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p70313,?_⟩
      rw [Pratt.binary_pow (p:=140627) (g:=2) (r:=4) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p3299941 : Nat.Prime 3299941 := by
  let fs : List ℕ := [2,2,3,3,3,3,3,5,7,97]
  refine Pratt.certify (p:=3299941) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3299941) (g:=2) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=97 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=3299941) (g:=2) (r:=3299940) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=3299941) (g:=2) (r:=1317707) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=3299941) (g:=2) (r:=2291365) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=3299941) (g:=2) (r:=2982730) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [Pratt.binary_pow (p:=3299941) (g:=2) (r:=3203333) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p22253377 : Nat.Prime 22253377 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,115903]
  refine Pratt.certify (p:=22253377) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=22253377) (g:=5) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=115903 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=22253377) (g:=5) (r:=22253376) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=22253377) (g:=5) (r:=65535) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p115903,?_⟩
      rw [Pratt.binary_pow (p:=22253377) (g:=5) (r:=5657811) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p2139127681 : Nat.Prime 2139127681 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,5,17,65537]
  refine Pratt.certify (p:=2139127681) (g:=14) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2139127681) (g:=14) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=17 ∨ q=65537 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=2139127680) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=1280083319) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=1177214020) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=1566319278) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=2139127681) (g:=14) (r:=574960972) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p4278255361 : Nat.Prime 4278255361 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,3,5,17,65537]
  refine Pratt.certify (p:=4278255361) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4278255361) (g:=23) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=17 ∨ q=65537 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=4278255360) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=265752886) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=65536) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=2887654611) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=4278255361) (g:=23) (r:=1936053211) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p43717618369 : Nat.Prime 43717618369 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,3,23,3299941]
  refine Pratt.certify (p:=43717618369) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=43717618369) (g:=7) (r:=1) 36 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=23 ∨ q=3299941 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=43717618369) (g:=7) (r:=43717618368) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=43717618369) (g:=7) (r:=4841435582) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p23,?_⟩
      rw [Pratt.binary_pow (p:=43717618369) (g:=7) (r:=21902536539) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3299941,?_⟩
      rw [Pratt.binary_pow (p:=43717618369) (g:=7) (r:=21440435857) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p12239719573537 : Nat.Prime 12239719573537 := by
  let fs : List ℕ := [2,2,2,2,2,3,3,3,3,3,3,7,13,41,140627]
  refine Pratt.certify (p:=12239719573537) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=7 ∨ q=13 ∨ q=41 ∨ q=140627 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=12239719573536) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=9858806733279) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=5872900686124) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=8823581046230) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p41,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=6812326238690) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p140627,?_⟩
      rw [Pratt.binary_pow (p:=12239719573537) (g:=5) (r:=4440558378602) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  let fs : List ℕ := [2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine Pratt.certify (p:=9864985215783886392970452961) (g:=22) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=1) 93 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9864985215783886392970452960) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=1370950800923509901867947876) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=2306205942038158337588354256) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=6694988963205026561048928318) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=189032893469805174127725152) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=534236587989126161303339127) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9465594342738468873431350388) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9596057805721895791066337269) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=8621503188500762433696094400) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=2426402769772901353903747413) 84 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9630190872468189644976636103) 77 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [Pratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=6963457736354780959136908660) 69 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine Pratt.certify (p:=19729970431567772785940905921) (g:=22) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=1) 94 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=19729970431567772785940905920) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=9622386831297383732792173527) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=6913475373460510520722007056) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=14292593964574779767895659196) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=9431147359863237225918603695) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=15914327967838321037169770649) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=15619466099747315215999803101) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=17324429200036549644466141513) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=2285300649970218387238211418) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=15657842976115509111525984398) 85 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=18678769332342394453315266862) 78 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [Pratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=5159055463131104032371628220) 70 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine Pratt.certify (p:=39459940863135545571881811841) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=1) 95 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=39459940863135545571881811840) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=39217345858976652508074178636) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=20380168119287385906301143989) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=13380944174232866041095229720) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=24745956665057359303134273624) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=9184356594572997438725056611) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=4114705258024739740005425002) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=15666056825064694354548227679) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=14089849546075145621943352980) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=8813390274325502539643483010) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=7728550258037527879866018562) 79 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [Pratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=2059565084969888498130179539) 71 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem p78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine Pratt.certify (p:=78919881726271091143763623681) (g:=47) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=1) 96 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=78919881726271091143763623680) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=8214642464917845850339246354) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=31854139748206241317368478197) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=21302793566101981363153694503) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=78919881726271090044251995905) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=39535619060177055188489950195) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=51697113434694986693332778386) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=48743744806705915190953386915) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=76946074205182011108173878933) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=39595816621489989450750861552) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=62084221376730397287934025095) 80 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [Pratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=28547152273361814519905640550) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
end PrimeCert
end OMA.Weight257LowStrong

namespace OMA.Weight257LowStrong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3)

private theorem lift_index {a r : ℕ} (ha : a%16=8) (hd : r ∣ a/8) :
    2^(8*r)+1 ∣ 2^a+1 := by
  obtain ⟨t,ht⟩ := hd
  have odd : Odd (a/8) := ⟨a/16,by omega⟩
  have oddT : Odd t := (Nat.odd_mul.mp (ht ▸ odd)).2
  have form : a=(8*r)*t := calc
    a = 8*(a/8) := by omega
    _ = _ := by rw [ht]; ring
  rw [form,pow_mul (2:ℕ) (8*r) t]
  simpa only [one_pow] using oddT.nat_add_dvd_pow_add_pow (2^(8*r)) 1

private def bad (d : ℕ) : Prop := d%3=2 ∧ ¬2∣d ∧ ¬5∣d ∧ ¬257∣d

private instance (d : ℕ) : Decidable (bad d) := by unfold bad; infer_instance

private theorem bad_divisor {P : Finset ℕ} {d : ℕ} (h : bad d)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=5)
    (inside : ∀ p : ℕ, p.Prime → p≠2 → p∉({257}:Finset ℕ) → p∣d → p∈P) : False := by
  obtain ⟨p,pp,pd,pm⟩ := exists_prime_mod3 d h.1
  have n2 : p≠2 := by rintro rfl; exact h.2.1 pd
  have nz : p∉({257}:Finset ℕ) := by
    intro hp
    exact h.2.2.2 ((mem_singleton.mp hp) ▸ pd)
  have n5 : p≠5 := by rintro rfl; exact h.2.2.1 pd
  exact n5 (unique p (inside p pp n2 nz pd) (by omega))

/-- No odd prime at most 59 divides a/8. The fourth successor of the index-13
seed already forces the forbidden factor 11. -/
theorem exclusions {a e : ℕ} {P : Finset ℕ} (ha : a%16=8)
    (pr : ∀ p∈P, p.Prime ∧ p≠2) (m5 : 5∈P)
    (bal : (2^a+1)*(257^e+1)*(∏ p∈P,(p+1)) = 2^(a+1)*257^e*(∏ p∈P,p)) :
    ∀ r ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59] : List ℕ), ¬r∣a/8 := by
  have hK : ∀ c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,seed,unique,_,_,square,_⟩ := facts pr hK bal
  have only5 (p : ℕ) (mem : p∈P) (edge : 3∣p+1) : p=5 :=
    unique 3 (by decide) (by decide) (by decide) p mem 5 m5 edge (by decide)
  have root {r p : ℕ} (hd : r∣a/8) (pp : p.Prime)
      (off : p≠2 ∧ p∉({257}:Finset ℕ)) (div : p∣2^(8*r)+1) : p∈P :=
    seed p pp off.1 off.2 (div.trans (lift_index ha hd))
  have step {p c : ℕ} (hp : p∈P) (pc : c.Prime)
      (off : c≠2 ∧ c∉({257}:Finset ℕ)) (div : c∣p+1) : c∈P :=
    child c pc off.1 off.2 p hp div
  have badSeed {r d : ℕ} (hd : r∣a/8) (hb : bad d) (div : d∣2^(8*r)+1) : False :=
    bad_divisor hb only5 fun p pp n2 nz pd => root hd pp ⟨n2,nz⟩ (pd.trans div)
  have badChild {p d : ℕ} (hp : p∈P) (hb : bad d) (div : d∣p+1) : False :=
    bad_divisor hb only5 fun q pq n2 nz qd => step hp pq ⟨n2,nz⟩ (qd.trans div)
  intro r mem hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have src := root (p:=97) hd (by norm_num) (by decide) (by decide +kernel)
    exact square 7 (by decide) (by decide) (by decide) 97 src (by decide)
  · have src := root hd PrimeCert.p4278255361 (by decide) (by decide +kernel)
    have s1 := step src PrimeCert.p2139127681 (by decide) (by decide +kernel)
    exact badChild (d:=10589741) s1 (by decide +kernel) (by decide +kernel)
  · exact badSeed (d:=5153) hd (by decide) (by decide +kernel)
  · exact badSeed (d:=119782433) hd (by decide) (by decide +kernel)
  · have src := root hd PrimeCert.p78919881726271091143763623681 (by decide) (by decide +kernel)
    have s1 := step src PrimeCert.p39459940863135545571881811841 (by decide) (by decide +kernel)
    have s2 := step s1 PrimeCert.p19729970431567772785940905921 (by decide) (by decide +kernel)
    have s3 := step s2 PrimeCert.p9864985215783886392970452961 (by decide) (by decide +kernel)
    exact badChild (d:=11) s3 (by decide) (by decide +kernel)
  · have src := root (p:=383521) hd (by norm_num) (by decide) (by decide +kernel)
    exact badChild (d:=113) src (by decide) (by decide +kernel)
  · have src := root (p:=27361) hd (by norm_num) (by decide) (by decide +kernel)
    have s1 := step (c:=13681) src (by norm_num) (by decide) (by decide +kernel)
    have s2 := step (c:=6841) s1 (by norm_num) (by decide) (by decide +kernel)
    exact badChild (d:=11) s2 (by decide) (by decide +kernel)
  · have src := root hd PrimeCert.p43717618369 (by decide) (by decide +kernel)
    exact badChild (d:=17) src (by decide) (by decide +kernel)
  · exact badSeed (d:=929) hd (by decide) (by decide +kernel)
  · have src := root (p:=8929) hd (by norm_num) (by decide) (by decide +kernel)
    exact badChild (d:=47) src (by decide) (by decide +kernel)
  · exact badSeed (d:=80513) hd (by decide) (by decide +kernel)
  · have src := root hd PrimeCert.p12239719573537 (by decide) (by decide +kernel)
    exact badChild (d:=83) src (by decide) (by decide +kernel)
  · have src := root (p:=4129) hd (by norm_num) (by decide) (by decide +kernel)
    exact badChild (d:=59) src (by decide) (by decide +kernel)
  · exact badSeed (d:=3308801) hd (by decide) (by decide +kernel)
  · exact badSeed (d:=1697) hd (by decide) (by decide +kernel)
  · exact badSeed (d:=25342605037666235678081) hd (by decide +kernel) (by decide +kernel)

theorem low_prime_cutoff {a e : ℕ} {P : Finset ℕ} (ha : a%16=8)
    (pr : ∀ p∈P, p.Prime ∧ p≠2) (m5 : 5∈P)
    (bal : (2^a+1)*(257^e+1)*(∏ p∈P,(p+1)) = 2^(a+1)*257^e*(∏ p∈P,p)) :
    (∀ r : ℕ, r.Prime → r∣a/8 → 61≤r) ∧ (a=8 ∨ 488≤a) := by
  have ban := exclusions ha pr m5 bal
  have small : ∀ r : Fin 61, r.val.Prime → r.val=2 ∨
      r.val∈([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59] : List ℕ) := by decide +kernel
  have lower (r : ℕ) (rp : r.Prime) (hd : r∣a/8) : 61≤r := by
    by_contra! h
    obtain h2 | hs := small ⟨r,h⟩ rp
    · change r=2 at h2
      subst r
      omega
    · exact ban r hs hd
  refine ⟨lower,?_⟩
  by_cases ht : a/8=1
  · left
    omega
  · have hp := Nat.minFac_prime ht
    have hmin := lower _ hp (Nat.minFac_dvd (a/8))
    have hin : (a/8).minFac ≤ a/8 :=
      Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)
    right
    omega

/-- The global algebraic hypotheses suffice for both restrictions on the exponent. -/
theorem actual_low_indices {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (h8 : padicValNat 2 n %16=8) (five : 5∣n) :
    let a := padicValNat 2 n
    (∀ r : ℕ, r.Prime → r∣a/8 → 61≤r) ∧ (a=8 ∨ 488≤a) := by
  obtain ⟨pr,m5,_,bal⟩ := Weight257.original_balance h unique five
  exact low_prime_cutoff h8 (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) m5 bal

theorem actual_below_128 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (h8 : padicValNat 2 n %16=8) (five : 5∣n) (small : padicValNat 2 n < 128) :
    padicValNat 2 n = 8 := by
  exact (actual_low_indices h unique h8 five).2.resolve_right (by omega)

end OMA.Weight257LowStrong

/-
# The first successive support choices in the repeated-257 branch

For a finite set P of odd primes satisfying the unitary-perfect balance,
assume 5 ∈ P, 257 ∉ P and a,e ≥ 32. The six primes 3, 5, 7, 19, 31
and 223 are compulsory. Either 607 occurs and exactly one of 3967
and 4111 occurs, or 991 and 1783 occur and at least one of 4111 and
8191 occurs. The cases exclude each other. The analytic estimate for
the tail uses the ancestor's finite-path theorem and explicit rational
weights. The Lean kernel checks every rational and finite comparison.
-/
/- Tail estimates for the finite prime forests in the repeated-257 branch.
They hold for arbitrarily large finite sets and for all exponents in the
specified ranges. No bound on the power of 257 is required. -/

namespace OMA.Weight257Roots
open Finset

def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)

private theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)

private theorem sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤x) (h1 : x<1) (hm : ∀k∈s,m≤k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private theorem rectangle_mass (s : Finset (ℕ×ℕ)) (K L : ℕ)
    (h : ∀ z∈s, K≤z.1 ∧ L≤z.2) :
    ∑ z∈s, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) ≤
      2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hA := sum_powers A K (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).1)
  have hB := sum_powers B L (x:=(1/257:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).2)
  have sub : s ⊆ A ×ˢ B := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  calc
    _ ≤ ∑ z∈A ×ˢ B, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = 2*((∑ k∈A,(1/2:ℚ)^k)*(∑ l∈B,(1/257:ℚ)^l)) := by
      rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hA hB (sum_nonneg (fun i _ => by positivity)) (by positivity)

private theorem mixed_repr {p k l : ℕ} (h : p+1=2^k*257^l) :
    deficit p = 2*((1/2:ℚ)^k*(1/257:ℚ)^l) := by
  have e : (p:ℚ)+1=(2:ℚ)^k*(257:ℚ)^l := by exact_mod_cast h
  rw [deficit,e]
  simp [div_eq_mul_inv,mul_comm]

/-- Sum of the reciprocals indexed by any rectangle of mixed exponents. -/
theorem mixed_sum_from (s : Finset ℕ) (K L : ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, K≤k ∧ L≤l ∧ p+1=2^k*257^l) :
    ∑ p∈s,deficit p ≤ 2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → K≤z.1 ∧ L≤z.2 ∧ p+1=2^z.1*257^z.2 := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,e⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,e⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq eqf
    have a := (hf p hp).2.2
    have b := (hf q hq).2.2
    rw [eqf,b.symm] at a
    omega
  have terms : ∑ p∈s, deficit p = ∑ z∈s.image f, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) := by
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => mixed_repr (hf p hp).2.2
  rw [terms]
  exact rectangle_mass (s.image f) K L (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact ⟨(hf p hp).1,(hf p hp).2.1⟩)

/-- A uniform bound requiring no primality tests. -/
theorem mixed_bound (s : Finset ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l) :
    ∏ p∈s,beta p ≤ 128/127 := by
  have low (p : ℕ) (hp : p∈s) : 2≤p := by
    obtain ⟨k,l,hk,hl,e⟩ := repr p hp
    have ak : 2≤2^k := Nat.le_pow hk (a:=2)
    have al : 257≤257^l := Nat.le_pow hl (a:=257)
    nlinarith [Nat.mul_le_mul ak al]
  have mass := mixed_sum_from s 1 1 repr
  norm_num at mass
  have result := product_bound s low (b:=(1/128:ℚ)) (by norm_num) mass
  norm_num at result
  exact result

/-- Primality excludes the three smallest first-power-257 roots. -/
theorem mixed_prime_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l) :
    ∏ p∈s,beta p ≤ 263168/262903 := by
  classical
  let u := s.filter fun p => ∃ k : ℕ, 4≤k ∧ p+1=2^k*257
  have sub : u ⊆ s := filter_subset _ _
  have first : ∀p∈u,∃ k l : ℕ, 4≤k ∧ 1≤l ∧ p+1=2^k*257^l := by
    intro p hp
    obtain ⟨k,hk,eq⟩ := (mem_filter.mp hp).2
    exact ⟨k,1,hk,by decide,by simpa using eq⟩
  have second : ∀p∈s\u,∃ k l : ℕ, 1≤k ∧ 2≤l ∧ p+1=2^k*257^l := by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    obtain ⟨k,l,hk,hl,eq⟩ := repr p hs
    by_cases l2 : 2≤l
    · exact ⟨k,l,hk,l2,eq⟩
    have l1 : l=1 := by omega
    subst l
    rw [pow_one] at eq
    have k4 : 4≤k := by
      by_contra! short
      have word : ∀ t : Fin 4, 1≤t.val → ¬Nat.Prime (2^t.val*257-1) := by decide +kernel
      exact word ⟨k,short⟩ hk (by simpa only [← eq,Nat.add_sub_cancel] using pr p hs)
    exact (hu (mem_filter.mpr ⟨hs,k,k4,eq⟩)).elim
  have a := mixed_sum_from u 4 1 first
  have b := mixed_sum_from (s\u) 1 2 second
  norm_num at a b
  have split := sum_sdiff sub (f:=deficit)
  have mass : ∑ p∈s,deficit p ≤ 265/263168 := by linarith
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(265/263168:ℚ)) (by norm_num) mass
  norm_num at result
  exact result

private theorem mersenne_sum (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∑ p∈s,deficit p ≤ 41/512 := by
  classical
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k := by
    by_cases hp : p∈s
    · obtain ⟨k,hk⟩ := repr p hp
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq heq
    have ep := hf p hp
    have eq := hf q hq
    rw [heq,← eq] at ep
    omega
  let A := s.image f
  let H := A.filter fun k => 11≤k
  let small : Finset ℕ := {5,7}
  have small_table : ∀ t : Fin 11, 31≤2^t.val-1 → Nat.Prime (2^t.val-1) →
      t.val=5 ∨ t.val=7 := by decide +kernel
  have subset : A ⊆ small ∪ H := by
    intro k hk
    by_cases high : 11≤k
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,high⟩)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have ep := hf p hp
    have sub : 2^f p-1=p := by omega
    have small7 := small_table ⟨f p,by omega⟩ (sub ▸ low p hp) (sub ▸ pr p hp)
    exact mem_union_left _ (by simpa [small] using small7)
  have dis : Disjoint small H := by
    apply disjoint_left.mpr
    intro k lo hi
    have := (mem_filter.mp hi).2
    simp only [small,mem_insert,mem_singleton] at lo
    omega
  have tailBound := sum_powers H 11 (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
      (fun k hk => (mem_filter.mp hk).2)
  have small_sum : (∑ k∈small,(1/2:ℚ)^k)=5/128 := by decide +kernel
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k) subset (by intros; positivity)
  rw [sum_union dis,small_sum] at total
  norm_num at tailBound
  have conv : (∑ p∈s,deficit p) = 2*∑ k∈A,(1/2:ℚ)^k := by
    rw [mul_sum, sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv]
  rw [conv]
  linarith

/-- All prime Mersenne roots after the two small primes 3 and 7. -/
theorem mersenne_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∏ p∈s,beta p ≤ 512/471 := by
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(41/512:ℚ)) (by norm_num)
    (mersenne_sum s pr repr low)
  norm_num at result
  exact result

/-- A dyadic layer above a threshold contributes at most four over the
threshold, uniformly in its fixed odd part. -/
theorem layer_threshold (s : Finset ℕ) {D M : ℕ} (hd : 0<D) (hm : 0<M)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k*D) (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ 4/(M:ℚ) := by
  classical
  by_cases empty : s=∅
  · subst s
    simp only [sum_empty]
    positivity
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k*D := by
    by_cases hs : p∈s
    · obtain ⟨k,hk⟩ := repr p hs
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq hh
    have ep := hf p hp
    rw [hh,← hf q hq] at ep
    omega
  let A := s.image f
  have nonempty : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image f
  let k0 := A.min' nonempty
  have k0mem : k0∈A := A.min'_mem nonempty
  obtain ⟨p0,p0m,p0e⟩ := mem_image.mp k0mem
  have max_val : M ≤ 2^k0*D := by
    rw [← p0e, ← hf p0 p0m]
    exact large p0 p0m
  have maxQ : (M:ℚ) ≤ (2:ℚ)^k0*D := by exact_mod_cast max_val
  have sumA := sum_powers A k0 (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (fun k hk => A.min'_le k hk)
  have conv : (∑ p∈s,deficit p) = 2/(D:ℚ)*(∑ k∈A,(1/2:ℚ)^k) := by
    rw [mul_sum,sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p*(D:ℚ) := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  calc
    _ = _ := conv
    _ ≤ 2/(D:ℚ)*((1/2:ℚ)^k0/(1-1/2)) := mul_le_mul_of_nonneg_left sumA (by positivity)
    _ = 4/((2:ℚ)^k0*D) := by
      rw [div_pow,one_pow]
      norm_num
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) maxQ

/-- Uniform mixed-root tail bound above a chosen threshold.  The first L
odd-exponent layers contribute at most 4/M apiece and all later layers
together at most 3/M. -/
theorem mixed_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M) (cut : M≤257^(L+1))
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l)
    (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ (4*(L:ℚ)+3)/(M:ℚ) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → 1≤z.1 ∧ 1≤z.2 ∧ p+1=2^z.1*257^z.2 := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,eq⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,eq⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  let u := s.filter fun p => (f p).2≤L
  have sub : u⊆s := filter_subset _ _
  have small_l (p : ℕ) (hp : p∈u) : (f p).2 ∈ Icc 1 L :=
    mem_Icc.mpr ⟨(hf p (sub hp)).2.1, (mem_filter.mp hp).2⟩
  have small : ∑ p∈u,deficit p ≤ (L:ℚ)*(4/(M:ℚ)) := by
    rw [← sum_fiberwise_of_maps_to small_l deficit]
    calc
      _ ≤ ∑ _l∈Icc 1 L, (4/(M:ℚ)) := by
        apply sum_le_sum
        intro l _
        apply layer_threshold _ (D:=257^l) (by positivity) hm
        · intro p hp
          obtain ⟨pu,eq⟩ := mem_filter.mp hp
          exact ⟨(f p).1,by simpa only [← eq] using (hf p (sub pu)).2.2⟩
        · exact fun p hp => large p (sub (mem_filter.mp hp).1)
      _ = _ := by simp
  have extra := mixed_sum_from (s\u) 1 (L+1) (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    have e := hf p hs
    exact ⟨(f p).1,(f p).2,e.1,by
      by_contra! short
      exact hu (mem_filter.mpr ⟨hs,by omega⟩),e.2.2⟩)
  have cutQ : (M:ℚ)≤(257:ℚ)^(L+1) := by exact_mod_cast cut
  have high : ∑ p∈s\u, deficit p ≤ 3/(M:ℚ) := calc
    _ ≤ _ := extra
    _ = (257/128:ℚ)/(257:ℚ)^(L+1) := by
      rw [show (1/257:ℚ)^(L+1)=1/(257:ℚ)^(L+1) by rw [div_pow,one_pow]]
      norm_num
      ring
    _ ≤ 3/(257:ℚ)^(L+1) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) cutQ
  have total := sum_sdiff sub (f:=deficit)
  calc
    ∑ p∈s,deficit p = (∑ p∈u,deficit p)+(∑ p∈s\u,deficit p) := by linarith
    _ ≤ (L:ℚ)*(4/M)+3/M := add_le_add small high
    _ = _ := by ring

/-- A common bound for both Mersenne and mixed leaves beyond M. -/
theorem combined_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M)
    (cut : M≤257^(L+1)) (room : 4*L+7 < M) (low : ∀p∈s,2≤p)
    (large : ∀p∈s,M≤p+1)
    (repr : ∀p∈s,(∃ k : ℕ, p+1=2^k) ∨ (∃k l : ℕ,1≤k ∧ 1≤l ∧ p+1=2^k*257^l)) :
    ∏ p∈s,beta p ≤ (M:ℚ)/((M:ℚ)-4*(L:ℚ)-7) := by
  classical
  let u := s.filter fun p => ∃k : ℕ, p+1=2^k
  have sub : u⊆s := filter_subset _ _
  have pure := layer_threshold u (D:=1) (by decide) hm (by
    intro p hp
    obtain ⟨k,e⟩ := (mem_filter.mp hp).2
    exact ⟨k,by simpa using e⟩) (fun p hp => large p (sub hp))
  have mixed := mixed_threshold (s\u) hm cut (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    rcases repr p hs with yes|yes
    · exact (hu (mem_filter.mpr ⟨hs,yes⟩)).elim
    · exact yes) (fun p hp => large p (mem_sdiff.mp hp).1)
  have eqn := sum_sdiff sub (f:=deficit)
  have w : (4:ℚ)*L+7<M := by exact_mod_cast room
  have pos : (0:ℚ)<M := by exact_mod_cast hm
  have mass : ∑ p∈s,deficit p ≤ (4*(L:ℚ)+7)/(M:ℚ) := by
    rw [show (4*(L:ℚ)+7)/(M:ℚ) = (4*(L:ℚ)+3)/M+4/M by ring]
    rw [← eqn]
    exact add_le_add mixed pure
  have r := product_bound s low (b:=(4*(L:ℚ)+7)/(M:ℚ)) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w) mass
  refine r.trans_eq ?_
  have den : (M:ℚ)-4*(L:ℚ)-7 ≠ 0 := by linarith
  have den' : 1-((4:ℚ)*L+7)/M ≠ 0 := sub_ne_zero.mpr (ne_of_gt (a:=1) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w))
  apply (div_eq_div_iff den' den).mpr
  field_simp [pos.ne']
  ring

end OMA.Weight257Roots

/- The factor 7 when 5 is simple and 257 is the sole repeated odd prime.

The finite path bound, the Mersenne product estimate, and the geometric
product for roots supported on two primes are the Graham-type lemmas in
the accepted ancestor by @studer. For the path starting at 3 we retain its
unique successor 5 and the lower bound 19 on the next successor. -/



/- Finite path certificates with the dyadic and 257-root tails bounded above a common threshold. -/

namespace OMA.Weight257Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def W : List (ℕ × ℚ) → ℕ → ℚ
  | [],p => B p
  | x::xs,p => if x.1=p then x.2 else W xs p

theorem W_bounds {t : List (ℕ × ℚ)} (ok : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true)
    {p : ℕ} (hp : 2≤p) : A p≤W t p ∧ W t p≤B p := by
  induction t with
  | nil => exact ⟨one_add_le_B hp,le_rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,vs⟩ := ok
    by_cases h : x.1=p
    · rw [W,if_pos h,←h]
      exact of_decide_eq_true v
    · simpa [W,h] using ih vs

theorem W_key {t : List (ℕ × ℚ)} {p : ℕ} (h : W t p≠B p) : p∈t.map Prod.fst := by
  induction t with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    by_cases e : x.1=p
    · exact List.mem_cons.mpr (Or.inl e.symm)
    · exact List.mem_cons.mpr (Or.inr (ih (by simpa [W,e] using h)))

structure Rules (P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime
  outside : 257∉P
  child : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → c∣p+1 → c∈P
  same : ∀{p q c}, p∈P → q∈P → c.Prime → c≠2 → c≠257 → c∣p+1 → c∣q+1 → p=q
  square : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → ¬c*c∣p+1
  three : ∀{p}, p∈P → 3∣p+1 → p=5
  light : ∀ S ⊆ P, (∏p∈S,A p)<2

structure Known (P : Finset ℕ) (yes no : List ℕ) : Prop where
  r : Rules P
  has : ∀ p∈yes,p∈P
  lacks : ∀ p∈no,p∉P

set_option maxRecDepth 3000 in
theorem buildRules {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no257 : 257∉P) (h5 : 5∈P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : Rules P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts pr hK bal
  refine ⟨fun p hp => (pr p hp).1,no257,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simpa using h257) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simpa using h257) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simpa using h257) p hp,
    fun {p} hp hd => u 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide),?_⟩
  intro S hS
  have hpos : 0<(∏p∈P,(p:ℚ)) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have eq : (∏p∈P,A p) = (∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hn : (0:ℚ)<p := by exact_mod_cast (pr p hp).1.pos
    unfold A
    field_simp
  have cast := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at cast
  rw [pow_succ] at cast
  have hprod : 0<(∏p∈P,((p:ℚ)+1)) := Finset.prod_pos fun p hp => by positivity
  have low : (∏p∈P,A p)<2 := by
    rw [eq,div_lt_iff₀ hpos]
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h (show (0:ℚ)≤2^a*257^e by positivity)
    nlinarith only [cast,hmul,hprod,mul_pos (by positivity : (0:ℚ)<2^a) hprod,
      mul_pos (by positivity : (0:ℚ)<257^e) hprod]
  exact lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le hS
    (fun i _ => by unfold A; positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))) low

def optionOK (c k d : ℕ) (xs : List ℕ) : Prop :=
  let p := c*k-1
  p∈xs ∨ p≤1 ∨ (p≠5 ∧ 3∣p+1) ∨ (1<d ∧ d<p ∧ d∣p) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d∣p+1 ∧ d<c)
instance (c k d : ℕ) (xs : List ℕ) : Decidable (optionOK c k d xs) := by
  unfold optionOK
  infer_instance

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs hints : List ℕ)
    (hp : p∈P) (edge : c∣p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (far : p+1<c*K) (pos : 0<c)
    (checked : (List.range K).all (fun k => decide (optionOK c k (hints[k]?.getD 1) xs))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k<K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  have v := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr h))
  have shift : c*k-1=p := by omega
  unfold optionOK at v
  simp only [shift] at v
  rcases v with hv|low|⟨not5,h3⟩|⟨d1,dp,dv⟩|⟨pr,n2,n257,dv,lt⟩
  · exact hv
  · have := (r.prime p hp).two_le; omega
  · exact (not5 (r.three hp h3)).elim
  · rcases (Nat.dvd_prime (r.prime p hp)).mp dv with u|u <;> omega
  · exact (Nat.not_lt_of_ge (least _ pr n2 (by simpa using n257) dv) lt).elim

def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071}

private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 3,1 => 3
  | 4,0 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 7,1 => 3
  | 8,0 => 3
  | 8,1 => 11
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 12,0 => 3
  | 14,0 => 3
  | 15,0 => 7
  | 16,0 => 3
  | 18,0 => 3
  | _, _ => 1

set_option maxRecDepth 3000 in
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<262144)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<20 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<3 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 20, ∀ j : Fin 3, let n := 2^k.val*257^j.val-1
      n<262144 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

set_option maxRecDepth 3000 in
theorem cap {a e : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤a) (he : 32≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (2:ℚ)≤ (4294967297/4294967296)^2*(∏p∈R,w p)*(262144/262129) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<262144)
  let V := L.filter (fun p => ¬p<262144)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (262144/262129:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=262144) (L:=2) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have fac : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ)^2 := by
    have x : (4294967296:ℚ)≤2^a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
    have y : (4294967296:ℚ)≤257^e := by
      calc (4294967296:ℚ) ≤ 257^32 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
    have w₁ : (1:ℚ)/2^a≤1/4294967296 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have w₂ : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [pow_two]
    exact mul_le_mul (by linarith) w₂ (by positivity) (by norm_num)
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)^2)]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257Strong

namespace OMA.Weight257ProofTable
open Finset OMA.Weight257Strong

abbrev PrimeEdge (c p : ℕ) := c.Prime ∧ c≠2 ∧ c≠257 ∧ c∣p+1

theorem threeOut {P : Finset ℕ} (r : Rules P) {p : ℕ}
    (h : 3∣p+1 ∧ p≠5) : p∉P :=
  fun hp => h.2 (r.three hp h.1)

theorem childOut {P : Finset ℕ} (r : Rules P) {p c : ℕ}
    (e : PrimeEdge c p) (absent : c∉P) : p∉P :=
  fun hp => absent (r.child hp e.1 e.2.1 e.2.2.1 e.2.2.2)

theorem squareOut {P : Finset ℕ} (r : Rules P) {p c : ℕ}
    (h : c.Prime ∧ c≠2 ∧ c≠257 ∧ c*c∣p+1) : p∉P :=
  fun hp => r.square hp h.1 h.2.1 h.2.2.1 h.2.2.2

theorem sameOut {P : Finset ℕ} (r : Rules P) {p q c : ℕ} (known : q∈P)
    (h : PrimeEdge c p ∧ c∣q+1 ∧ p≠q) : p∉P :=
  fun hp => h.2.2 (r.same hp known h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2.1)

theorem heavyOut {P : Finset ℕ} {yes no : List ℕ} (h : Known P yes no)
    (p : ℕ) (small : List ℕ)
    (contains : small.all (fun q => decide (q=p ∨ q∈yes))=true)
    (heavy : 2 ≤ ∏q∈small.toFinset,A q) : p∉P := by
  intro hp
  apply (not_le_of_gt (h.r.light _ ?_)) heavy
  intro q hq
  have mem : q∈small := by simpa using hq
  have entry := of_decide_eq_true (List.all_eq_true.mp contains q mem)
  obtain eq|eq := entry
  · exact eq ▸ hp
  · exact h.has q eq

theorem farWeight {P : Finset ℕ} (r : Rules P) {t : List (ℕ × ℚ)}
    (rows : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true)
    {p q c : ℕ} (hp : p∈P) (two : 2≤q) (far : q≤p) (cap : A c*B q≤W t c) :
    A c*W t p≤W t c := by
  have m := (W_bounds rows (r.prime p hp).two_le).2.trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti two far)
  exact (mul_le_mul_of_nonneg_left m (by unfold A; positivity : 0≤A c)).trans cap

theorem windowHint {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ) (pick : ℕ → ℕ)
    (hp : p∈P) (edge : c∣p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (far : p+1<c*K) (pos : 0<c)
    (checked : (List.range K).all (fun j => decide (optionOK c j (pick j) xs))=true) : p∈xs := by
  apply window r xs ((List.range K).map pick) hp edge least far pos
  apply List.all_eq_true.mpr
  intro j hj
  simpa only [List.getElem?_map,List.getElem?_range (List.mem_range.mp hj),Option.map_some,
    Option.getD_some] using List.all_eq_true.mp checked j hj

/-- Most factors are immediate from the residue class of the multiplier modulo six. -/
def hintAt (special : List ℕ) (j : ℕ) : ℕ :=
  match j%6 with
  | 0 | 3 => 1
  | 1 | 5 => 2
  | 4 => 3
  | _ => special[j/6]?.getD 1

end OMA.Weight257ProofTable
open OMA.Weight257ProofTable


/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,13,79] [19]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(16228338771/10000000000)),
  (5,(6085627039/5000000000)),
  (7,(12315191539/10000000000)),
  (13,(2693948149/2500000000)),
  (79,(10142711731/10000000000)),
  (631,(5007963917/5000000000)),
  (1663,(2501523281/2500000000)),
  (2053,(1250618851/1250000000)),
  (4111,(2500932267/2500000000)),
  (8191,(10001911253/10000000000)),
  (8221,(5000648127/5000000000)),
  (16381,(2500172579/2500000000)),
  (16447,(10000687867/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad103 {P} (h : H P) : 103∉P := heavyOut h 103 [3,5,7,13,79,103] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad337 {P} (h : H P) : 337∉P := squareOut h.r (c:=13) (by decide)
set_option maxRecDepth 20000 in
private theorem bad17 {P} (h : H P) : 17∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad883 {P} (h : H P) : 883∉P := childOut h.r (c:=17) (by decide) (bad17 h)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad43 {P} (h : H P) : 43∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad1117 {P} (h : H P) : 1117∉P := childOut h.r (c:=43) (by decide) (bad43 h)
set_option maxRecDepth 20000 in
private theorem bad67 {P} (h : H P) : 67∉P := childOut h.r (c:=17) (by decide) (bad17 h)
set_option maxRecDepth 20000 in
private theorem bad1741 {P} (h : H P) : 1741∉P := childOut h.r (c:=67) (by decide) (bad67 h)
set_option maxRecDepth 20000 in
private theorem bad41 {P} (h : H P) : 41∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad2131 {P} (h : H P) : 2131∉P := childOut h.r (c:=41) (by decide) (bad41 h)
set_option maxRecDepth 20000 in
private theorem bad97 {P} (h : H P) : 97∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad2521 {P} (h : H P) : 2521∉P := childOut h.r (c:=97) (by decide) (bad97 h)
set_option maxRecDepth 20000 in
private theorem bad2677 {P} (h : H P) : 2677∉P := childOut h.r (c:=103) (by decide) (bad103 h)
set_option maxRecDepth 20000 in
private theorem bad109 {P} (h : H P) : 109∉P := sameOut h.r (c:=5) (h.has 79 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad2833 {P} (h : H P) : 2833∉P := childOut h.r (c:=109) (by decide) (bad109 h)
set_option maxRecDepth 20000 in
private theorem bad59 {P} (h : H P) : 59∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad3067 {P} (h : H P) : 3067∉P := childOut h.r (c:=59) (by decide) (bad59 h)
set_option maxRecDepth 20000 in
private theorem bad157 {P} (h : H P) : 157∉P := heavyOut h 157 [3,5,7,13,79,157] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad31 {P} (h : H P) : 31∉P := heavyOut h 31 [3,5,7,13,31] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := heavyOut h 127 [3,5,7,13,79,127] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  have eq := h.r.same (c:=5) hp (h.has 79 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step13 {P} (h : H P) : Step P 13 := by
  intro p hp edge least
  by_cases far : 13*253 ≤ p+1
  · exact farWeight h.r rows hp (q:=3288) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1,7,7,1,5,17,11,11,7,5,1,31,5,1,5,19,7,5,11,5,1,1,17,7,5,1,1,47,11,5,7,1,23,1,5,1,41,7,1,5,11]
    let candidates : List ℕ := [103,337,883,1117,1663,1741,2053,2131,2521,2677,2833,3067]
    have tabulated : (List.range 253).all (fun j => decide (optionOK 13 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<13*253) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad103 h) hp).elim
    · exact ((bad337 h) hp).elim
    · exact ((bad883 h) hp).elim
    · exact ((bad1117 h) hp).elim
    · decide +kernel
    · exact ((bad1741 h) hp).elim
    · decide +kernel
    · exact ((bad2131 h) hp).elim
    · exact ((bad2521 h) hp).elim
    · exact ((bad2677 h) hp).elim
    · exact ((bad2833 h) hp).elim
    · exact ((bad3067 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step79 {P} (h : H P) : Step P 79 := by
  intro p hp edge least
  by_cases far : 79*16 ≤ p+1
  · exact farWeight h.r rows hp (q:=1263) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,1,5]
    let candidates : List ℕ := [157,631]
    have tabulated : (List.range 16).all (fun j => decide (optionOK 79 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<79*16) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl
    · exact ((bad157 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step631 {P} (h : H P) : Step P 631 := by
  intro p hp edge least
  by_cases far : 631*397 ≤ p+1
  · exact farWeight h.r rows hp (q:=250506) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [13,7,11,5,5,61,19,11,7,5,19,107,53,11,5,7,7,137,31,5,23,17,7,5,5,19,13,41,5,5,41,313,163,5,5,11,7,281,17,5,311,31,83,7,5,59,11,71,19,5,7,109,13,5,5,17,271,7,269,5,181,23,409,5,5,13]
    let candidates : List ℕ := []
    have tabulated : (List.range 397).all (fun j => decide (optionOK 631 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<631*397) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1663 {P} (h : H P) : Step P 1663 := by
  intro p hp edge least
  by_cases far : 1663*151 ≤ p+1
  · exact farWeight h.r rows hp (q:=251112) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,53,31,79,13,5,13,7,11,23,5,17,109,5,7,5,7,97,5,11,5,7,67,5,73]
    let candidates : List ℕ := []
    have tabulated : (List.range 151).all (fun j => decide (optionOK 1663 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1663*151) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2053 {P} (h : H P) : Step P 2053 := by
  intro p hp edge least
  by_cases far : 2053*123 ≤ p+1
  · exact farWeight h.r rows hp (q:=252518) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,11,41,19,13,5,13,103,23,7,5,137,7,5,43,5,7,89,5,7,5]
    let candidates : List ℕ := []
    have tabulated : (List.range 123).all (fun j => decide (optionOK 2053 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<2053*123) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=16443) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P} (h : H P) : Step P 8191 := by
  intro p hp edge least
  by_cases far : 8191*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=32763) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [16381]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 8191 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8191*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*31 ≤ p+1
  · exact farWeight h.r rows hp (q:=254850) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41,13,11,5,5]
    let candidates : List ℕ := []
    have tabulated : (List.range 31).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*31) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P} (h : H P) : Step P 16381 := by
  intro p hp edge least
  by_cases far : 16381*16 ≤ p+1
  · exact farWeight h.r rows hp (q:=262095) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [181,7,13]
    let candidates : List ℕ := []
    have tabulated : (List.range 16).all (fun j => decide (optionOK 16381 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16381*16) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P} (h : H P) : Step P 16447 := by
  intro p hp edge least
  by_cases far : 16447*16 ≤ p+1
  · exact farWeight h.r rows hp (q:=263151) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7,5,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 16).all (fun j => decide (optionOK 16447 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16447*16) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,13,79,631,1663,2053,4111,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step13 h hp edge least
      · exact step79 h hp edge least
      · exact step631 h hp edge least
      · exact step1663 h hp edge least
      · exact step2053 h hp edge least
      · exact step4111 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch0

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,13,103] [19,79]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(3204618321/2000000000)),
  (5,(12017318703/10000000000)),
  (7,(6221450827/5000000000)),
  (13,(10887538947/10000000000)),
  (103,(10109857593/10000000000)),
  (823,(10012647423/10000000000)),
  (1279,(2503608063/2500000000)),
  (2557,(2501652119/2500000000)),
  (4111,(5002072763/5000000000)),
  (5113,(2500674147/2500000000)),
  (8191,(5001163817/5000000000)),
  (8221,(10001712611/10000000000)),
  (16381,(5000553323/5000000000)),
  (16447,(10001104197/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad19 {P} (h : H P) : 19∉P := by
  exact h.lacks 19 (by decide)
set_option maxRecDepth 20000 in
private theorem bad79 {P} (h : H P) : 79∉P := by
  exact h.lacks 79 (by decide)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad109 {P} (h : H P) : 109∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad139 {P} (h : H P) : 139∉P := sameOut h.r (c:=7) (h.has 13 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad199 {P} (h : H P) : 199∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad23 {P} (h : H P) : 23∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad229 {P} (h : H P) : 229∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad349 {P} (h : H P) : 349∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad379 {P} (h : H P) : 379∉P := childOut h.r (c:=19) (by decide) (bad19 h)
set_option maxRecDepth 20000 in
private theorem bad41 {P} (h : H P) : 41∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad409 {P} (h : H P) : 409∉P := childOut h.r (c:=41) (by decide) (bad41 h)
set_option maxRecDepth 20000 in
private theorem bad439 {P} (h : H P) : 439∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad499 {P} (h : H P) : 499∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad31 {P} (h : H P) : 31∉P := heavyOut h 31 [3,5,7,13,31] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad619 {P} (h : H P) : 619∉P := childOut h.r (c:=31) (by decide) (bad31 h)
set_option maxRecDepth 20000 in
private theorem bad71 {P} (h : H P) : 71∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad709 {P} (h : H P) : 709∉P := childOut h.r (c:=71) (by decide) (bad71 h)
set_option maxRecDepth 20000 in
private theorem bad37 {P} (h : H P) : 37∉P := childOut h.r (c:=19) (by decide) (bad19 h)
set_option maxRecDepth 20000 in
private theorem bad739 {P} (h : H P) : 739∉P := childOut h.r (c:=37) (by decide) (bad37 h)
set_option maxRecDepth 20000 in
private theorem bad769 {P} (h : H P) : 769∉P := sameOut h.r (c:=7) (h.has 13 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad83 {P} (h : H P) : 83∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad829 {P} (h : H P) : 829∉P := childOut h.r (c:=83) (by decide) (bad83 h)
set_option maxRecDepth 20000 in
private theorem bad43 {P} (h : H P) : 43∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad859 {P} (h : H P) : 859∉P := childOut h.r (c:=43) (by decide) (bad43 h)
set_option maxRecDepth 20000 in
private theorem bad919 {P} (h : H P) : 919∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad101 {P} (h : H P) : 101∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1009 {P} (h : H P) : 1009∉P := childOut h.r (c:=101) (by decide) (bad101 h)
set_option maxRecDepth 20000 in
private theorem bad1039 {P} (h : H P) : 1039∉P := sameOut h.r (c:=13) (h.has 103 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad107 {P} (h : H P) : 107∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1069 {P} (h : H P) : 1069∉P := childOut h.r (c:=107) (by decide) (bad107 h)
set_option maxRecDepth 20000 in
private theorem bad113 {P} (h : H P) : 113∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1129 {P} (h : H P) : 1129∉P := childOut h.r (c:=113) (by decide) (bad113 h)
set_option maxRecDepth 20000 in
private theorem bad1249 {P} (h : H P) : 1249∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := heavyOut h 127 [3,5,7,13,103,127] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  by_cases far : 5*278 ≤ p+1
  · exact farWeight h.r rows hp (q:=1389) (by decide) (by omega) (by decide +kernel)
  · let hints : List ℕ := [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,17,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,23,2,1,2,3,1,13,2,1,2,3,1,19,2,1,2,3,1,1,2,1,2,3,1,11,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,17,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,19,2,1,2,3,1,29,2,1,2,3,1,23,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,13,2,1,2,3,1,37,2,1,2]
    let pick := fun j : ℕ => hints[j]?.getD 1
    let candidates : List ℕ := [19,79,109,139,199,229,349,379,409,439,499,619,709,739,769,829,859,919,1009,1039,1069,1129,1249,1279]
    have tabulated : (List.range 278).all (fun j => decide (optionOK 5 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<5*278) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad19 h) hp).elim
    · exact ((bad79 h) hp).elim
    · exact ((bad109 h) hp).elim
    · exact ((bad139 h) hp).elim
    · exact ((bad199 h) hp).elim
    · exact ((bad229 h) hp).elim
    · exact ((bad349 h) hp).elim
    · exact ((bad379 h) hp).elim
    · exact ((bad409 h) hp).elim
    · exact ((bad439 h) hp).elim
    · exact ((bad499 h) hp).elim
    · exact ((bad619 h) hp).elim
    · exact ((bad709 h) hp).elim
    · exact ((bad739 h) hp).elim
    · exact ((bad769 h) hp).elim
    · exact ((bad829 h) hp).elim
    · exact ((bad859 h) hp).elim
    · exact ((bad919 h) hp).elim
    · exact ((bad1009 h) hp).elim
    · exact ((bad1039 h) hp).elim
    · exact ((bad1069 h) hp).elim
    · exact ((bad1129 h) hp).elim
    · exact ((bad1249 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step13 {P} (h : H P) : Step P 13 := by
  intro p hp edge least
  have eq := h.r.same (c:=13) hp (h.has 103 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step103 {P} (h : H P) : Step P 103 := by
  intro p hp edge least
  by_cases far : 103*16 ≤ p+1
  · exact farWeight h.r rows hp (q:=1647) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1,11]
    let candidates : List ℕ := [823]
    have tabulated : (List.range 16).all (fun j => decide (optionOK 103 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<103*16) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step823 {P} (h : H P) : Step P 823 := by
  intro p hp edge least
  by_cases far : 823*49 ≤ p+1
  · exact farWeight h.r rows hp (q:=40326) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,29,41,109,13,5,11,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 49).all (fun j => decide (optionOK 823 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<823*49) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1279 {P} (h : H P) : Step P 1279 := by
  intro p hp edge least
  by_cases far : 1279*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=3836) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [2557]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 1279 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1279*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2557 {P} (h : H P) : Step P 2557 := by
  intro p hp edge least
  by_cases far : 2557*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=7670) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [5113]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 2557 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<2557*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=12332) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5113 {P} (h : H P) : Step P 5113 := by
  intro p hp edge least
  by_cases far : 5113*6 ≤ p+1
  · exact farWeight h.r rows hp (q:=30677) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5]
    let candidates : List ℕ := []
    have tabulated : (List.range 6).all (fun j => decide (optionOK 5113 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<5113*6) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P} (h : H P) : Step P 8191 := by
  intro p hp edge least
  by_cases far : 8191*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=24572) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [16381]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8191 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8191*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*5 ≤ p+1
  · exact farWeight h.r rows hp (q:=41104) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41]
    let candidates : List ℕ := []
    have tabulated : (List.range 5).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*5) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P} (h : H P) : Step P 16381 := by
  intro p hp edge least
  by_cases far : 16381*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=49142) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [181]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 16381 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16381*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P} (h : H P) : Step P 16447 := by
  intro p hp edge least
  by_cases far : 16447*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=49340) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 16447 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16447*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,13,103,823,1279,2557,4111,5113,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step13 h hp edge least
      · exact step103 h hp edge least
      · exact step823 h hp edge least
      · exact step1279 h hp edge least
      · exact step2557 h hp edge least
      · exact step4111 h hp edge least
      · exact step5113 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch1

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,13] [19,79,103]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(16023741407/10000000000)),
  (5,(2403561211/2000000000)),
  (7,(492648147/400000000)),
  (13,(2155335643/2000000000)),
  (127,(2519912243/2500000000)),
  (1039,(10011731713/10000000000)),
  (1279,(10014838379/10000000000)),
  (1663,(2001383097/2000000000)),
  (2557,(5003507143/5000000000)),
  (4111,(5002275617/5000000000)),
  (5113,(10003102239/10000000000)),
  (8221,(500105911/500000000)),
  (8311,(10002105047/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad19 {P} (h : H P) : 19∉P := by
  exact h.lacks 19 (by decide)
set_option maxRecDepth 20000 in
private theorem bad79 {P} (h : H P) : 79∉P := by
  exact h.lacks 79 (by decide)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad109 {P} (h : H P) : 109∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad139 {P} (h : H P) : 139∉P := sameOut h.r (c:=7) (h.has 13 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad199 {P} (h : H P) : 199∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad23 {P} (h : H P) : 23∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad229 {P} (h : H P) : 229∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad349 {P} (h : H P) : 349∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad379 {P} (h : H P) : 379∉P := childOut h.r (c:=19) (by decide) (bad19 h)
set_option maxRecDepth 20000 in
private theorem bad41 {P} (h : H P) : 41∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad409 {P} (h : H P) : 409∉P := childOut h.r (c:=41) (by decide) (bad41 h)
set_option maxRecDepth 20000 in
private theorem bad439 {P} (h : H P) : 439∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad499 {P} (h : H P) : 499∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad31 {P} (h : H P) : 31∉P := heavyOut h 31 [3,5,7,13,31] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad619 {P} (h : H P) : 619∉P := childOut h.r (c:=31) (by decide) (bad31 h)
set_option maxRecDepth 20000 in
private theorem bad71 {P} (h : H P) : 71∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad709 {P} (h : H P) : 709∉P := childOut h.r (c:=71) (by decide) (bad71 h)
set_option maxRecDepth 20000 in
private theorem bad37 {P} (h : H P) : 37∉P := childOut h.r (c:=19) (by decide) (bad19 h)
set_option maxRecDepth 20000 in
private theorem bad739 {P} (h : H P) : 739∉P := childOut h.r (c:=37) (by decide) (bad37 h)
set_option maxRecDepth 20000 in
private theorem bad769 {P} (h : H P) : 769∉P := sameOut h.r (c:=7) (h.has 13 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad83 {P} (h : H P) : 83∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad829 {P} (h : H P) : 829∉P := childOut h.r (c:=83) (by decide) (bad83 h)
set_option maxRecDepth 20000 in
private theorem bad43 {P} (h : H P) : 43∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad859 {P} (h : H P) : 859∉P := childOut h.r (c:=43) (by decide) (bad43 h)
set_option maxRecDepth 20000 in
private theorem bad919 {P} (h : H P) : 919∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad101 {P} (h : H P) : 101∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1009 {P} (h : H P) : 1009∉P := childOut h.r (c:=101) (by decide) (bad101 h)
set_option maxRecDepth 20000 in
private theorem bad107 {P} (h : H P) : 107∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1069 {P} (h : H P) : 1069∉P := childOut h.r (c:=107) (by decide) (bad107 h)
set_option maxRecDepth 20000 in
private theorem bad113 {P} (h : H P) : 113∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1129 {P} (h : H P) : 1129∉P := childOut h.r (c:=113) (by decide) (bad113 h)
set_option maxRecDepth 20000 in
private theorem bad1249 {P} (h : H P) : 1249∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad103 {P} (h : H P) : 103∉P := by
  exact h.lacks 103 (by decide)
set_option maxRecDepth 20000 in
private theorem bad337 {P} (h : H P) : 337∉P := squareOut h.r (c:=13) (by decide)
set_option maxRecDepth 20000 in
private theorem bad17 {P} (h : H P) : 17∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad883 {P} (h : H P) : 883∉P := childOut h.r (c:=17) (by decide) (bad17 h)
set_option maxRecDepth 20000 in
private theorem bad1117 {P} (h : H P) : 1117∉P := childOut h.r (c:=43) (by decide) (bad43 h)
set_option maxRecDepth 20000 in
private theorem bad67 {P} (h : H P) : 67∉P := childOut h.r (c:=17) (by decide) (bad17 h)
set_option maxRecDepth 20000 in
private theorem bad1741 {P} (h : H P) : 1741∉P := childOut h.r (c:=67) (by decide) (bad67 h)
set_option maxRecDepth 20000 in
private theorem bad2053 {P} (h : H P) : 2053∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad2131 {P} (h : H P) : 2131∉P := childOut h.r (c:=41) (by decide) (bad41 h)
set_option maxRecDepth 20000 in
private theorem bad97 {P} (h : H P) : 97∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad2521 {P} (h : H P) : 2521∉P := childOut h.r (c:=97) (by decide) (bad97 h)
set_option maxRecDepth 20000 in
private theorem bad2677 {P} (h : H P) : 2677∉P := childOut h.r (c:=103) (by decide) (bad103 h)
set_option maxRecDepth 20000 in
private theorem bad2833 {P} (h : H P) : 2833∉P := childOut h.r (c:=109) (by decide) (bad109 h)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  by_cases far : 5*270 ≤ p+1
  · exact farWeight h.r rows hp (q:=1349) (by decide) (by omega) (by decide +kernel)
  · let hints : List ℕ := [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,17,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,23,2,1,2,3,1,13,2,1,2,3,1,19,2,1,2,3,1,1,2,1,2,3,1,11,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,17,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,19,2,1,2,3,1,29,2,1,2,3,1,23,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,13,2]
    let pick := fun j : ℕ => hints[j]?.getD 1
    let candidates : List ℕ := [19,79,109,139,199,229,349,379,409,439,499,619,709,739,769,829,859,919,1009,1039,1069,1129,1249,1279]
    have tabulated : (List.range 270).all (fun j => decide (optionOK 5 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<5*270) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad19 h) hp).elim
    · exact ((bad79 h) hp).elim
    · exact ((bad109 h) hp).elim
    · exact ((bad139 h) hp).elim
    · exact ((bad199 h) hp).elim
    · exact ((bad229 h) hp).elim
    · exact ((bad349 h) hp).elim
    · exact ((bad379 h) hp).elim
    · exact ((bad409 h) hp).elim
    · exact ((bad439 h) hp).elim
    · exact ((bad499 h) hp).elim
    · exact ((bad619 h) hp).elim
    · exact ((bad709 h) hp).elim
    · exact ((bad739 h) hp).elim
    · exact ((bad769 h) hp).elim
    · exact ((bad829 h) hp).elim
    · exact ((bad859 h) hp).elim
    · exact ((bad919 h) hp).elim
    · exact ((bad1009 h) hp).elim
    · decide +kernel
    · exact ((bad1069 h) hp).elim
    · exact ((bad1129 h) hp).elim
    · exact ((bad1249 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step13 {P} (h : H P) : Step P 13 := by
  intro p hp edge least
  by_cases far : 13*223 ≤ p+1
  · exact farWeight h.r rows hp (q:=2898) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1,7,7,1,5,17,11,11,7,5,1,31,5,1,5,19,7,5,11,5,1,1,17,7,5,1,1,47,11,5,7,1,23,1,5,1]
    let candidates : List ℕ := [103,337,883,1117,1663,1741,2053,2131,2521,2677,2833]
    have tabulated : (List.range 223).all (fun j => decide (optionOK 13 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<13*223) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad103 h) hp).elim
    · exact ((bad337 h) hp).elim
    · exact ((bad883 h) hp).elim
    · exact ((bad1117 h) hp).elim
    · decide +kernel
    · exact ((bad1741 h) hp).elim
    · exact ((bad2053 h) hp).elim
    · exact ((bad2131 h) hp).elim
    · exact ((bad2521 h) hp).elim
    · exact ((bad2677 h) hp).elim
    · exact ((bad2833 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step127 {P} (h : H P) : Step P 127 := by
  intro p hp edge least
  by_cases far : 127*175 ≤ p+1
  · exact farWeight h.r rows hp (q:=22224) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [11,5,7,5,13,17,5,37,7,13,31,5,37,5,67,7,5,47,61,29,61,5,7,23,73,97,5,59,5]
    let candidates : List ℕ := []
    have tabulated : (List.range 175).all (fun j => decide (optionOK 127 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<127*175) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1039 {P} (h : H P) : Step P 1039 := by
  intro p hp edge least
  by_cases far : 1039*10 ≤ p+1
  · exact farWeight h.r rows hp (q:=10389) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [31,1]
    let candidates : List ℕ := [8311]
    have tabulated : (List.range 10).all (fun j => decide (optionOK 1039 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1039*10) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1279 {P} (h : H P) : Step P 1279 := by
  intro p hp edge least
  by_cases far : 1279*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=3836) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [2557]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 1279 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1279*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1663 {P} (h : H P) : Step P 1663 := by
  intro p hp edge least
  by_cases far : 1663*14 ≤ p+1
  · exact farWeight h.r rows hp (q:=23281) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,53]
    let candidates : List ℕ := []
    have tabulated : (List.range 14).all (fun j => decide (optionOK 1663 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1663*14) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2557 {P} (h : H P) : Step P 2557 := by
  intro p hp edge least
  by_cases far : 2557*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=7670) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [5113]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 2557 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<2557*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=12332) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5113 {P} (h : H P) : Step P 5113 := by
  intro p hp edge least
  by_cases far : 5113*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=20451) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5]
    let candidates : List ℕ := []
    have tabulated : (List.range 4).all (fun j => decide (optionOK 5113 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<5113*4) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=24662) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8311 {P} (h : H P) : Step P 8311 := by
  intro p hp edge least
  by_cases far : 8311*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=24932) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [11]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8311 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8311*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,13,127,1039,1279,1663,2557,4111,5113,8221,8311] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step13 h hp edge least
      · exact step127 h hp edge least
      · exact step1039 h hp edge least
      · exact step1279 h hp edge least
      · exact step1663 h hp edge least
      · exact step2557 h hp edge least
      · exact step4111 h hp edge least
      · exact step5113 h hp edge least
      · exact step8221 h hp edge least
      · exact step8311 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch2

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7] [13,19]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(1022892469/625000000)),
  (5,(3068677407/2500000000)),
  (7,(2871747009/2500000000)),
  (31,(1051467699/1000000000)),
  (61,(5093046667/5000000000)),
  (79,(1022892469/1000000000)),
  (127,(10079621089/10000000000)),
  (157,(10101063131/10000000000)),
  (223,(10051114531/10000000000)),
  (313,(10037132351/10000000000)),
  (487,(5010900753/5000000000)),
  (1783,(10006243483/10000000000)),
  (2503,(10005166961/10000000000)),
  (4111,(10004272681/10000000000)),
  (8221,(2000367947/2000000000)),
  (15583,(10001265027/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad19 {P} (h : H P) : 19∉P := by
  exact h.lacks 19 (by decide)
set_option maxRecDepth 20000 in
private theorem bad13 {P} (h : H P) : 13∉P := by
  exact h.lacks 13 (by decide)
set_option maxRecDepth 20000 in
private theorem bad97 {P} (h : H P) : 97∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad181 {P} (h : H P) : 181∉P := childOut h.r (c:=13) (by decide) (bad13 h)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad307 {P} (h : H P) : 307∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  by_cases far : 5*18 ≤ p+1
  · exact farWeight h.r rows hp (q:=89) (by decide) (by omega) (by decide +kernel)
  · let hints : List ℕ := [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2]
    let pick := fun j : ℕ => hints[j]?.getD 1
    let candidates : List ℕ := [19,79]
    have tabulated : (List.range 18).all (fun j => decide (optionOK 5 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<5*18) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl
    · exact ((bad19 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  by_cases far : 7*57 ≤ p+1
  · exact farWeight h.r rows hp (q:=398) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,5,1,5,1,1,5,1,5,17]
    let candidates : List ℕ := [13,97,181,223,307]
    have tabulated : (List.range 57).all (fun j => decide (optionOK 7 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<7*57) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · decide +kernel
    · exact ((bad307 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P} (h : H P) : Step P 31 := by
  intro p hp edge least
  by_cases far : 31*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=123) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [61]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 31 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<31*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step61 {P} (h : H P) : Step P 61 := by
  intro p hp edge least
  by_cases far : 61*16 ≤ p+1
  · exact farWeight h.r rows hp (q:=975) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [11,1,7]
    let candidates : List ℕ := [487]
    have tabulated : (List.range 16).all (fun j => decide (optionOK 61 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<61*16) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step79 {P} (h : H P) : Step P 79 := by
  intro p hp edge least
  by_cases far : 79*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=236) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [157]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 79 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<79*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step127 {P} (h : H P) : Step P 127 := by
  intro p hp edge least
  by_cases far : 127*181 ≤ p+1
  · exact farWeight h.r rows hp (q:=22986) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [11,5,7,5,13,17,5,37,7,13,31,5,37,5,67,7,5,47,61,29,61,5,7,23,73,97,5,59,5,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 181).all (fun j => decide (optionOK 127 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<127*181) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step157 {P} (h : H P) : Step P 157 := by
  intro p hp edge least
  by_cases far : 157*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=627) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [313]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 157 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<157*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P} (h : H P) : Step P 223 := by
  intro p hp edge least
  by_cases far : 223*15 ≤ p+1
  · exact farWeight h.r rows hp (q:=3344) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1,7]
    let candidates : List ℕ := [1783]
    have tabulated : (List.range 15).all (fun j => decide (optionOK 223 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<223*15) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step313 {P} (h : H P) : Step P 313 := by
  intro p hp edge least
  by_cases far : 313*13 ≤ p+1
  · exact farWeight h.r rows hp (q:=4068) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1]
    let candidates : List ℕ := [2503]
    have tabulated : (List.range 13).all (fun j => decide (optionOK 313 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<313*13) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step487 {P} (h : H P) : Step P 487 := by
  intro p hp edge least
  by_cases far : 487*33 ≤ p+1
  · exact farWeight h.r rows hp (q:=16070) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7,5,17,5,11,1]
    let candidates : List ℕ := [15583]
    have tabulated : (List.range 33).all (fun j => decide (optionOK 487 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<487*33) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P} (h : H P) : Step P 1783 := by
  intro p hp edge least
  by_cases far : 1783*18 ≤ p+1
  · exact farWeight h.r rows hp (q:=32093) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,17,109]
    let candidates : List ℕ := []
    have tabulated : (List.range 18).all (fun j => decide (optionOK 1783 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1783*18) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2503 {P} (h : H P) : Step P 2503 := by
  intro p hp edge least
  by_cases far : 2503*7 ≤ p+1
  · exact farWeight h.r rows hp (q:=17520) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5]
    let candidates : List ℕ := []
    have tabulated : (List.range 7).all (fun j => decide (optionOK 2503 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<2503*7) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=12332) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=32883) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41]
    let candidates : List ℕ := []
    have tabulated : (List.range 4).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*4) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step15583 {P} (h : H P) : Step P 15583 := by
  intro p hp edge least
  by_cases far : 15583*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=46748) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 15583 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<15583*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,31,61,79,127,157,223,313,487,1783,2503,4111,8221,15583] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step61 h hp edge least
      · exact step79 h hp edge least
      · exact step127 h hp edge least
      · exact step157 h hp edge least
      · exact step223 h hp edge least
      · exact step313 h hp edge least
      · exact step487 h hp edge least
      · exact step1783 h hp edge least
      · exact step2503 h hp edge least
      · exact step4111 h hp edge least
      · exact step8221 h hp edge least
      · exact step15583 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch3

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,37,127] [31]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(4325241949/2500000000)),
  (5,(12975725847/10000000000)),
  (7,(11435538939/10000000000)),
  (19,(1351638109/1250000000)),
  (37,(2568112407/2500000000)),
  (127,(2015842539/2000000000)),
  (1777,(10006096571/10000000000)),
  (4111,(156314347/156250000)),
  (8191,(10002300321/10000000000)),
  (8221,(10001685299/10000000000)),
  (9397,(5001061003/5000000000)),
  (16381,(10001079337/10000000000)),
  (16447,(1250134611/1250000000)),
  (18793,(2500264431/2500000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad13 {P} (h : H P) : 13∉P := heavyOut h 13 [3,5,7,13,19] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad97 {P} (h : H P) : 97∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad181 {P} (h : H P) : 181∉P := childOut h.r (c:=13) (by decide) (bad13 h)
set_option maxRecDepth 20000 in
private theorem bad223 {P} (h : H P) : 223∉P := heavyOut h 223 [3,5,7,19,37,127,223] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad307 {P} (h : H P) : 307∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  exact h.lacks 31 (by decide)
set_option maxRecDepth 20000 in
private theorem bad433 {P} (h : H P) : 433∉P := childOut h.r (c:=31) (by decide) (bad31 h)
set_option maxRecDepth 20000 in
private theorem bad43 {P} (h : H P) : 43∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad601 {P} (h : H P) : 601∉P := childOut h.r (c:=43) (by decide) (bad43 h)
set_option maxRecDepth 20000 in
private theorem bad23 {P} (h : H P) : 23∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad643 {P} (h : H P) : 643∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad727 {P} (h : H P) : 727∉P := childOut h.r (c:=13) (by decide) (bad13 h)
set_option maxRecDepth 20000 in
private theorem bad29 {P} (h : H P) : 29∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad811 {P} (h : H P) : 811∉P := childOut h.r (c:=29) (by decide) (bad29 h)
set_option maxRecDepth 20000 in
private theorem bad61 {P} (h : H P) : 61∉P := childOut h.r (c:=31) (by decide) (bad31 h)
set_option maxRecDepth 20000 in
private theorem bad853 {P} (h : H P) : 853∉P := childOut h.r (c:=61) (by decide) (bad61 h)
set_option maxRecDepth 20000 in
private theorem bad17 {P} (h : H P) : 17∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad67 {P} (h : H P) : 67∉P := childOut h.r (c:=17) (by decide) (bad17 h)
set_option maxRecDepth 20000 in
private theorem bad937 {P} (h : H P) : 937∉P := childOut h.r (c:=67) (by decide) (bad67 h)
set_option maxRecDepth 20000 in
private theorem bad73 {P} (h : H P) : 73∉P := heavyOut h 73 [3,5,7,19,37,73] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad1021 {P} (h : H P) : 1021∉P := childOut h.r (c:=73) (by decide) (bad73 h)
set_option maxRecDepth 20000 in
private theorem bad1063 {P} (h : H P) : 1063∉P := sameOut h.r (c:=19) (h.has 37 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad1231 {P} (h : H P) : 1231∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad53 {P} (h : H P) : 53∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1483 {P} (h : H P) : 1483∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad1567 {P} (h : H P) : 1567∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad1693 {P} (h : H P) : 1693∉P := squareOut h.r (c:=11) (by decide)
set_option maxRecDepth 20000 in
private theorem bad1861 {P} (h : H P) : 1861∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad71 {P} (h : H P) : 71∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1987 {P} (h : H P) : 1987∉P := childOut h.r (c:=71) (by decide) (bad71 h)
set_option maxRecDepth 20000 in
private theorem bad151 {P} (h : H P) : 151∉P := sameOut h.r (c:=19) (h.has 37 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad2113 {P} (h : H P) : 2113∉P := childOut h.r (c:=151) (by decide) (bad151 h)
set_option maxRecDepth 20000 in
private theorem bad41 {P} (h : H P) : 41∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad163 {P} (h : H P) : 163∉P := childOut h.r (c:=41) (by decide) (bad41 h)
set_option maxRecDepth 20000 in
private theorem bad2281 {P} (h : H P) : 2281∉P := childOut h.r (c:=163) (by decide) (bad163 h)
set_option maxRecDepth 20000 in
private theorem bad2617 {P} (h : H P) : 2617∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad211 {P} (h : H P) : 211∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad2953 {P} (h : H P) : 2953∉P := childOut h.r (c:=211) (by decide) (bad211 h)
set_option maxRecDepth 20000 in
private theorem bad3037 {P} (h : H P) : 3037∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad3121 {P} (h : H P) : 3121∉P := childOut h.r (c:=223) (by decide) (bad223 h)
set_option maxRecDepth 20000 in
private theorem bad113 {P} (h : H P) : 113∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad3163 {P} (h : H P) : 3163∉P := childOut h.r (c:=113) (by decide) (bad113 h)
set_option maxRecDepth 20000 in
private theorem bad3181 {P} (h : H P) : 3181∉P := childOut h.r (c:=43) (by decide) (bad43 h)
set_option maxRecDepth 20000 in
private theorem bad4513 {P} (h : H P) : 4513∉P := childOut h.r (c:=61) (by decide) (bad61 h)
set_option maxRecDepth 20000 in
private theorem bad4957 {P} (h : H P) : 4957∉P := childOut h.r (c:=67) (by decide) (bad67 h)
set_option maxRecDepth 20000 in
private theorem bad6067 {P} (h : H P) : 6067∉P := childOut h.r (c:=41) (by decide) (bad41 h)
set_option maxRecDepth 20000 in
private theorem bad7177 {P} (h : H P) : 7177∉P := childOut h.r (c:=97) (by decide) (bad97 h)
set_option maxRecDepth 20000 in
private theorem bad103 {P} (h : H P) : 103∉P := childOut h.r (c:=13) (by decide) (bad13 h)
set_option maxRecDepth 20000 in
private theorem bad7621 {P} (h : H P) : 7621∉P := childOut h.r (c:=103) (by decide) (bad103 h)
set_option maxRecDepth 20000 in
private theorem bad59 {P} (h : H P) : 59∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad8731 {P} (h : H P) : 8731∉P := childOut h.r (c:=59) (by decide) (bad59 h)
set_option maxRecDepth 20000 in
private theorem bad32257 {P} (h : H P) : 32257∉P := squareOut h.r (c:=127) (by decide)
set_option maxRecDepth 20000 in
private theorem bad79 {P} (h : H P) : 79∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad157 {P} (h : H P) : 157∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad39877 {P} (h : H P) : 39877∉P := childOut h.r (c:=157) (by decide) (bad157 h)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  by_cases far : 7*469 ≤ p+1
  · exact farWeight h.r rows hp (q:=3282) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,5,1,5,1,1,5,1,5,17,1,5,11,13,1,1,5,1,5,1,1,5,1,11,1,1,5,31,29,1,19,5,23,5,11,1,5,1,5,13,1,5,1,17,1,11,5,1,5,19,1,5,13,5,1,23,5,29,31,47,17,5,1,5,37,13,5,11,19,41,1,5,1,5,1,1,5,17]
    let candidates : List ℕ := [13,97,181,223,307,433,601,643,727,811,853,937,1021,1063,1231,1483,1567,1693,1777,1861,1987,2113,2281,2617,2953,3037,3121,3163]
    have tabulated : (List.range 469).all (fun j => decide (optionOK 7 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<7*469) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · exact ((bad223 h) hp).elim
    · exact ((bad307 h) hp).elim
    · exact ((bad433 h) hp).elim
    · exact ((bad601 h) hp).elim
    · exact ((bad643 h) hp).elim
    · exact ((bad727 h) hp).elim
    · exact ((bad811 h) hp).elim
    · exact ((bad853 h) hp).elim
    · exact ((bad937 h) hp).elim
    · exact ((bad1021 h) hp).elim
    · exact ((bad1063 h) hp).elim
    · exact ((bad1231 h) hp).elim
    · exact ((bad1483 h) hp).elim
    · exact ((bad1567 h) hp).elim
    · exact ((bad1693 h) hp).elim
    · decide +kernel
    · exact ((bad1861 h) hp).elim
    · exact ((bad1987 h) hp).elim
    · exact ((bad2113 h) hp).elim
    · exact ((bad2281 h) hp).elim
    · exact ((bad2617 h) hp).elim
    · exact ((bad2953 h) hp).elim
    · exact ((bad3037 h) hp).elim
    · exact ((bad3121 h) hp).elim
    · exact ((bad3163 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P} (h : H P) : Step P 19 := by
  intro p hp edge least
  have eq := h.r.same (c:=19) hp (h.has 37 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step37 {P} (h : H P) : Step P 37 := by
  intro p hp edge least
  by_cases far : 37*255 ≤ p+1
  · exact farWeight h.r rows hp (q:=9434) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,5,11,5,31,7,5,11,43,19,31,5,7,11,1,41,5,13,13,7,1,5,1,5,11,19,5,1,19,17,7,5,1,7,1,11,5,7,67,1,7,5,1]
    let candidates : List ℕ := [73,3181,4513,4957,6067,7177,7621,8731,9397]
    have tabulated : (List.range 255).all (fun j => decide (optionOK 37 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<37*255) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad73 h) hp).elim
    · exact ((bad3181 h) hp).elim
    · exact ((bad4513 h) hp).elim
    · exact ((bad4957 h) hp).elim
    · exact ((bad6067 h) hp).elim
    · exact ((bad7177 h) hp).elim
    · exact ((bad7621 h) hp).elim
    · exact ((bad8731 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step127 {P} (h : H P) : Step P 127 := by
  intro p hp edge least
  by_cases far : 127*336 ≤ p+1
  · exact farWeight h.r rows hp (q:=42671) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [11,5,7,5,13,17,5,37,7,13,31,5,37,5,67,7,5,47,61,29,61,5,7,23,73,97,5,59,5,7,29,5,71,11,103,13,5,7,5,17,73,5,1,7,11,17,5,71,13,37,7,5,1,5,19,11]
    let candidates : List ℕ := [32257,39877]
    have tabulated : (List.range 336).all (fun j => decide (optionOK 127 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<127*336) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl
    · exact ((bad32257 h) hp).elim
    · exact ((bad39877 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1777 {P} (h : H P) : Step P 1777 := by
  intro p hp edge least
  by_cases far : 1777*25 ≤ p+1
  · exact farWeight h.r rows hp (q:=44424) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [11,5,7,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 25).all (fun j => decide (optionOK 1777 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1777*25) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=12332) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P} (h : H P) : Step P 8191 := by
  intro p hp edge least
  by_cases far : 8191*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=24572) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [16381]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8191 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8191*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*6 ≤ p+1
  · exact farWeight h.r rows hp (q:=49325) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41]
    let candidates : List ℕ := []
    have tabulated : (List.range 6).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*6) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step9397 {P} (h : H P) : Step P 9397 := by
  intro p hp edge least
  by_cases far : 9397*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=28190) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [18793]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 9397 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<9397*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P} (h : H P) : Step P 16381 := by
  intro p hp edge least
  by_cases far : 16381*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=49142) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [181]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 16381 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16381*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P} (h : H P) : Step P 16447 := by
  intro p hp edge least
  by_cases far : 16447*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=49340) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 16447 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16447*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step18793 {P} (h : H P) : Step P 18793 := by
  intro p hp edge least
  by_cases far : 18793*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=56378) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 18793 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<18793*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,37,127,1777,4111,8191,8221,9397,16381,16447,18793] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step37 h hp edge least
      · exact step127 h hp edge least
      · exact step1777 h hp edge least
      · exact step4111 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step9397 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least
      · exact step18793 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch4

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,37] [31,127]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(2162407731/1250000000)),
  (5,(6487223193/5000000000)),
  (7,(1148749021/1000000000)),
  (19,(2162407731/2000000000)),
  (37,(5135718361/5000000000)),
  (223,(10051553933/10000000000)),
  (1783,(2501670231/2500000000)),
  (4111,(2501177509/2500000000)),
  (8221,(10002276983/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad13 {P} (h : H P) : 13∉P := heavyOut h 13 [3,5,7,13,19] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad97 {P} (h : H P) : 97∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad181 {P} (h : H P) : 181∉P := childOut h.r (c:=13) (by decide) (bad13 h)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad307 {P} (h : H P) : 307∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad73 {P} (h : H P) : 73∉P := heavyOut h 73 [3,5,7,19,37,73] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad43 {P} (h : H P) : 43∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad3181 {P} (h : H P) : 3181∉P := childOut h.r (c:=43) (by decide) (bad43 h)
set_option maxRecDepth 20000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  exact h.lacks 31 (by decide)
set_option maxRecDepth 20000 in
private theorem bad61 {P} (h : H P) : 61∉P := childOut h.r (c:=31) (by decide) (bad31 h)
set_option maxRecDepth 20000 in
private theorem bad4513 {P} (h : H P) : 4513∉P := childOut h.r (c:=61) (by decide) (bad61 h)
set_option maxRecDepth 20000 in
private theorem bad17 {P} (h : H P) : 17∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad67 {P} (h : H P) : 67∉P := childOut h.r (c:=17) (by decide) (bad17 h)
set_option maxRecDepth 20000 in
private theorem bad4957 {P} (h : H P) : 4957∉P := childOut h.r (c:=67) (by decide) (bad67 h)
set_option maxRecDepth 20000 in
private theorem bad41 {P} (h : H P) : 41∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad6067 {P} (h : H P) : 6067∉P := childOut h.r (c:=41) (by decide) (bad41 h)
set_option maxRecDepth 20000 in
private theorem bad7177 {P} (h : H P) : 7177∉P := childOut h.r (c:=97) (by decide) (bad97 h)
set_option maxRecDepth 20000 in
private theorem bad103 {P} (h : H P) : 103∉P := childOut h.r (c:=13) (by decide) (bad13 h)
set_option maxRecDepth 20000 in
private theorem bad7621 {P} (h : H P) : 7621∉P := childOut h.r (c:=103) (by decide) (bad103 h)
set_option maxRecDepth 20000 in
private theorem bad59 {P} (h : H P) : 59∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad8731 {P} (h : H P) : 8731∉P := childOut h.r (c:=59) (by decide) (bad59 h)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  exact h.lacks 127 (by decide)
set_option maxRecDepth 20000 in
private theorem bad9397 {P} (h : H P) : 9397∉P := childOut h.r (c:=127) (by decide) (bad127 h)
set_option maxRecDepth 20000 in
private theorem bad151 {P} (h : H P) : 151∉P := sameOut h.r (c:=19) (h.has 37 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad11173 {P} (h : H P) : 11173∉P := childOut h.r (c:=151) (by decide) (bad151 h)
set_option maxRecDepth 20000 in
private theorem bad79 {P} (h : H P) : 79∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad157 {P} (h : H P) : 157∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad11617 {P} (h : H P) : 11617∉P := childOut h.r (c:=157) (by decide) (bad157 h)
set_option maxRecDepth 20000 in
private theorem bad89 {P} (h : H P) : 89∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad13171 {P} (h : H P) : 13171∉P := childOut h.r (c:=89) (by decide) (bad89 h)
set_option maxRecDepth 20000 in
private theorem bad193 {P} (h : H P) : 193∉P := childOut h.r (c:=97) (by decide) (bad97 h)
set_option maxRecDepth 20000 in
private theorem bad14281 {P} (h : H P) : 14281∉P := childOut h.r (c:=193) (by decide) (bad193 h)
set_option maxRecDepth 20000 in
private theorem bad101 {P} (h : H P) : 101∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad14947 {P} (h : H P) : 14947∉P := childOut h.r (c:=101) (by decide) (bad101 h)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  by_cases far : 7*56 ≤ p+1
  · exact farWeight h.r rows hp (q:=391) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,5,1,5,1,1,5,1,5]
    let candidates : List ℕ := [13,97,181,223,307]
    have tabulated : (List.range 56).all (fun j => decide (optionOK 7 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<7*56) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · decide +kernel
    · exact ((bad307 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P} (h : H P) : Step P 19 := by
  intro p hp edge least
  have eq := h.r.same (c:=19) hp (h.has 37 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step37 {P} (h : H P) : Step P 37 := by
  intro p hp edge least
  by_cases far : 37*476 ≤ p+1
  · exact farWeight h.r rows hp (q:=17611) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,5,11,5,31,7,5,11,43,19,31,5,7,11,1,41,5,13,13,7,1,5,1,5,11,19,5,1,19,17,7,5,1,7,1,11,5,7,67,1,7,5,1,5,13,29,5,7,5,47,1,5,1,5,7,71,5,11,23,1,59,5,101,17,1,7,5,1,7,13,13,5,7,73,29,7,5,29,5]
    let candidates : List ℕ := [73,3181,4513,4957,6067,7177,7621,8731,9397,11173,11617,13171,14281,14947]
    have tabulated : (List.range 476).all (fun j => decide (optionOK 37 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<37*476) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad73 h) hp).elim
    · exact ((bad3181 h) hp).elim
    · exact ((bad4513 h) hp).elim
    · exact ((bad4957 h) hp).elim
    · exact ((bad6067 h) hp).elim
    · exact ((bad7177 h) hp).elim
    · exact ((bad7621 h) hp).elim
    · exact ((bad8731 h) hp).elim
    · exact ((bad9397 h) hp).elim
    · exact ((bad11173 h) hp).elim
    · exact ((bad11617 h) hp).elim
    · exact ((bad13171 h) hp).elim
    · exact ((bad14281 h) hp).elim
    · exact ((bad14947 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P} (h : H P) : Step P 223 := by
  intro p hp edge least
  by_cases far : 223*14 ≤ p+1
  · exact farWeight h.r rows hp (q:=3121) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1]
    let candidates : List ℕ := [1783]
    have tabulated : (List.range 14).all (fun j => decide (optionOK 223 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<223*14) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P} (h : H P) : Step P 1783 := by
  intro p hp edge least
  by_cases far : 1783*11 ≤ p+1
  · exact farWeight h.r rows hp (q:=19612) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,17]
    let candidates : List ℕ := []
    have tabulated : (List.range 11).all (fun j => decide (optionOK 1783 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1783*11) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=12332) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=24662) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,37,223,1783,4111,8221] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step37 h hp edge least
      · exact step223 h hp edge least
      · exact step1783 h hp edge least
      · exact step4111 h hp edge least
      · exact step8221 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch5

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,19] [31,37]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(8482056477/5000000000)),
  (5,(2544616943/2000000000)),
  (7,(1148979817/1000000000)),
  (19,(2120514119/2000000000)),
  (127,(10081834107/10000000000)),
  (151,(2014488413/2000000000)),
  (223,(5026786699/5000000000)),
  (1783,(10008691373/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad13 {P} (h : H P) : 13∉P := heavyOut h 13 [3,5,7,13,19] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad97 {P} (h : H P) : 97∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad181 {P} (h : H P) : 181∉P := childOut h.r (c:=13) (by decide) (bad13 h)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad307 {P} (h : H P) : 307∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad37 {P} (h : H P) : 37∉P := by
  exact h.lacks 37 (by decide)
set_option maxRecDepth 20000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  exact h.lacks 31 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  by_cases far : 7*54 ≤ p+1
  · exact farWeight h.r rows hp (q:=377) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,5,1,5,1,1,5,1,5]
    let candidates : List ℕ := [13,97,181,223,307]
    have tabulated : (List.range 54).all (fun j => decide (optionOK 7 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<7*54) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · decide +kernel
    · exact ((bad307 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P} (h : H P) : Step P 19 := by
  intro p hp edge least
  by_cases far : 19*15 ≤ p+1
  · exact farWeight h.r rows hp (q:=284) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,1,5]
    let candidates : List ℕ := [37,151]
    have tabulated : (List.range 15).all (fun j => decide (optionOK 19 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<19*15) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl
    · exact ((bad37 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step127 {P} (h : H P) : Step P 127 := by
  intro p hp edge least
  by_cases far : 127*52 ≤ p+1
  · exact farWeight h.r rows hp (q:=6603) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [11,5,7,5,13,17,5,37,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 52).all (fun j => decide (optionOK 127 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<127*52) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step151 {P} (h : H P) : Step P 151 := by
  intro p hp edge least
  by_cases far : 151*22 ≤ p+1
  · exact farWeight h.r rows hp (q:=3321) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7,17,7,5]
    let candidates : List ℕ := []
    have tabulated : (List.range 22).all (fun j => decide (optionOK 151 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<151*22) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P} (h : H P) : Step P 223 := by
  intro p hp edge least
  by_cases far : 223*11 ≤ p+1
  · exact farWeight h.r rows hp (q:=2452) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1]
    let candidates : List ℕ := [1783]
    have tabulated : (List.range 11).all (fun j => decide (optionOK 223 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<223*11) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P} (h : H P) : Step P 1783 := by
  intro p hp edge least
  by_cases far : 1783*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=7131) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5]
    let candidates : List ℕ := []
    have tabulated : (List.range 4).all (fun j => decide (optionOK 1783 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1783*4) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,127,151,223,1783] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step127 h hp edge least
      · exact step151 h hp edge least
      · exact step223 h hp edge least
      · exact step1783 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch6

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,433] [223]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(16884109093/10000000000)),
  (5,(12663081819/10000000000)),
  (7,(572925529/500000000)),
  (19,(5276284091/5000000000)),
  (31,(2064543153/2000000000)),
  (433,(10026196757/10000000000)),
  (607,(2506234943/2500000000)),
  (1213,(1251056423/1250000000)),
  (3463,(10003094921/10000000000)),
  (4111,(10003856459/10000000000)),
  (8191,(500101931/500000000)),
  (8221,(5000711807/5000000000)),
  (16381,(2500204417/2500000000)),
  (16447,(5000407609/5000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad37 {P} (h : H P) : 37∉P := heavyOut h 37 [3,5,7,19,31,37] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad151 {P} (h : H P) : 151∉P := heavyOut h 151 [3,5,7,19,31,151] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := heavyOut h 127 [3,5,7,19,31,127] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  have eq := h.r.same (c:=7) hp (h.has 433 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P} (h : H P) : Step P 19 := by
  intro p hp edge least
  by_cases far : 19*43 ≤ p+1
  · exact farWeight h.r rows hp (q:=816) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,1,5,5,17,1,7]
    let candidates : List ℕ := [37,151,607]
    have tabulated : (List.range 43).all (fun j => decide (optionOK 19 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<19*43) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl
    · exact ((bad37 h) hp).elim
    · exact ((bad151 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P} (h : H P) : Step P 31 := by
  intro p hp edge least
  have eq := h.r.same (c:=31) hp (h.has 433 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  have := least 7 (by norm_num) (by decide) (by decide) (by decide)
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step433 {P} (h : H P) : Step P 433 := by
  intro p hp edge least
  by_cases far : 433*15 ≤ p+1
  · exact farWeight h.r rows hp (q:=6494) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1,11]
    let candidates : List ℕ := [3463]
    have tabulated : (List.range 15).all (fun j => decide (optionOK 433 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<433*15) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step607 {P} (h : H P) : Step P 607 := by
  intro p hp edge least
  by_cases far : 607*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=2427) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [1213]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 607 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<607*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1213 {P} (h : H P) : Step P 1213 := by
  intro p hp edge least
  by_cases far : 1213*80 ≤ p+1
  · exact farWeight h.r rows hp (q:=97039) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,31,7,17,11,5,19,19,5,7,5,17,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 80).all (fun j => decide (optionOK 1213 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1213*80) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3463 {P} (h : H P) : Step P 3463 := by
  intro p hp edge least
  by_cases far : 3463*28 ≤ p+1
  · exact farWeight h.r rows hp (q:=96963) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,13,7,5,179]
    let candidates : List ℕ := []
    have tabulated : (List.range 28).all (fun j => decide (optionOK 3463 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<3463*28) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=16443) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P} (h : H P) : Step P 8191 := by
  intro p hp edge least
  by_cases far : 8191*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=24572) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [16381]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8191 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8191*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*12 ≤ p+1
  · exact farWeight h.r rows hp (q:=98651) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41,13]
    let candidates : List ℕ := []
    have tabulated : (List.range 12).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*12) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P} (h : H P) : Step P 16381 := by
  intro p hp edge least
  by_cases far : 16381*6 ≤ p+1
  · exact farWeight h.r rows hp (q:=98285) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [181]
    let candidates : List ℕ := []
    have tabulated : (List.range 6).all (fun j => decide (optionOK 16381 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16381*6) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P} (h : H P) : Step P 16447 := by
  intro p hp edge least
  by_cases far : 16447*6 ≤ p+1
  · exact farWeight h.r rows hp (q:=98681) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7]
    let candidates : List ℕ := []
    have tabulated : (List.range 6).all (fun j => decide (optionOK 16447 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16447*6) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,433,607,1213,3463,4111,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step31 h hp edge least
      · exact step433 h hp edge least
      · exact step607 h hp edge least
      · exact step1213 h hp edge least
      · exact step3463 h hp edge least
      · exact step4111 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch7

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31] [223,433]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(16884253571/10000000000)),
  (5,(6331595089/5000000000)),
  (7,(5719828787/5000000000)),
  (19,(10552658481/10000000000)),
  (31,(10334603043/10000000000)),
  (607,(2506256389/2500000000)),
  (991,(10011646697/10000000000)),
  (1063,(10009700377/10000000000)),
  (1213,(10008537027/10000000000)),
  (4111,(5001971031/5000000000)),
  (7927,(10001554311/10000000000)),
  (8191,(625132763/625000000)),
  (8221,(2500377299/2500000000)),
  (16381,(2000180649/2000000000)),
  (16447,(2500225199/2500000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad13 {P} (h : H P) : 13∉P := heavyOut h 13 [3,5,7,13,19] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad97 {P} (h : H P) : 97∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad181 {P} (h : H P) : 181∉P := childOut h.r (c:=13) (by decide) (bad13 h)
set_option maxRecDepth 20000 in
private theorem bad223 {P} (h : H P) : 223∉P := by
  exact h.lacks 223 (by decide)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad307 {P} (h : H P) : 307∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad433 {P} (h : H P) : 433∉P := by
  exact h.lacks 433 (by decide)
set_option maxRecDepth 20000 in
private theorem bad43 {P} (h : H P) : 43∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad601 {P} (h : H P) : 601∉P := childOut h.r (c:=43) (by decide) (bad43 h)
set_option maxRecDepth 20000 in
private theorem bad23 {P} (h : H P) : 23∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad643 {P} (h : H P) : 643∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad727 {P} (h : H P) : 727∉P := childOut h.r (c:=13) (by decide) (bad13 h)
set_option maxRecDepth 20000 in
private theorem bad29 {P} (h : H P) : 29∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad811 {P} (h : H P) : 811∉P := childOut h.r (c:=29) (by decide) (bad29 h)
set_option maxRecDepth 20000 in
private theorem bad61 {P} (h : H P) : 61∉P := heavyOut h 61 [3,5,7,19,31,61] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad853 {P} (h : H P) : 853∉P := childOut h.r (c:=61) (by decide) (bad61 h)
set_option maxRecDepth 20000 in
private theorem bad17 {P} (h : H P) : 17∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad67 {P} (h : H P) : 67∉P := childOut h.r (c:=17) (by decide) (bad17 h)
set_option maxRecDepth 20000 in
private theorem bad937 {P} (h : H P) : 937∉P := childOut h.r (c:=67) (by decide) (bad67 h)
set_option maxRecDepth 20000 in
private theorem bad37 {P} (h : H P) : 37∉P := heavyOut h 37 [3,5,7,19,31,37] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad73 {P} (h : H P) : 73∉P := childOut h.r (c:=37) (by decide) (bad37 h)
set_option maxRecDepth 20000 in
private theorem bad1021 {P} (h : H P) : 1021∉P := childOut h.r (c:=73) (by decide) (bad73 h)
set_option maxRecDepth 20000 in
private theorem bad1231 {P} (h : H P) : 1231∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad53 {P} (h : H P) : 53∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1483 {P} (h : H P) : 1483∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad1567 {P} (h : H P) : 1567∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad1693 {P} (h : H P) : 1693∉P := squareOut h.r (c:=11) (by decide)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := heavyOut h 127 [3,5,7,19,31,127] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad1777 {P} (h : H P) : 1777∉P := childOut h.r (c:=127) (by decide) (bad127 h)
set_option maxRecDepth 20000 in
private theorem bad1861 {P} (h : H P) : 1861∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad71 {P} (h : H P) : 71∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1987 {P} (h : H P) : 1987∉P := childOut h.r (c:=71) (by decide) (bad71 h)
set_option maxRecDepth 20000 in
private theorem bad151 {P} (h : H P) : 151∉P := heavyOut h 151 [3,5,7,19,31,151] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  by_cases far : 7*295 ≤ p+1
  · exact farWeight h.r rows hp (q:=2064) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,5,1,5,1,1,5,1,5,17,1,5,11,13,1,1,5,1,5,1,1,5,1,11,1,1,5,31,29,1,19,5,23,5,11,1,5,1,5,13,1,5,1,17,1,11,5,1,5]
    let candidates : List ℕ := [13,97,181,223,307,433,601,643,727,811,853,937,1021,1063,1231,1483,1567,1693,1777,1861,1987]
    have tabulated : (List.range 295).all (fun j => decide (optionOK 7 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<7*295) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · exact ((bad223 h) hp).elim
    · exact ((bad307 h) hp).elim
    · exact ((bad433 h) hp).elim
    · exact ((bad601 h) hp).elim
    · exact ((bad643 h) hp).elim
    · exact ((bad727 h) hp).elim
    · exact ((bad811 h) hp).elim
    · exact ((bad853 h) hp).elim
    · exact ((bad937 h) hp).elim
    · exact ((bad1021 h) hp).elim
    · decide +kernel
    · exact ((bad1231 h) hp).elim
    · exact ((bad1483 h) hp).elim
    · exact ((bad1567 h) hp).elim
    · exact ((bad1693 h) hp).elim
    · exact ((bad1777 h) hp).elim
    · exact ((bad1861 h) hp).elim
    · exact ((bad1987 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P} (h : H P) : Step P 19 := by
  intro p hp edge least
  by_cases far : 19*43 ≤ p+1
  · exact farWeight h.r rows hp (q:=816) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,1,5,5,17,1,7]
    let candidates : List ℕ := [37,151,607]
    have tabulated : (List.range 43).all (fun j => decide (optionOK 19 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<19*43) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl
    · exact ((bad37 h) hp).elim
    · exact ((bad151 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P} (h : H P) : Step P 31 := by
  intro p hp edge least
  by_cases far : 31*56 ≤ p+1
  · exact farWeight h.r rows hp (q:=1735) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,13,7,5,5,1,11,29,5]
    let candidates : List ℕ := [61,991]
    have tabulated : (List.range 56).all (fun j => decide (optionOK 31 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<31*56) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl
    · exact ((bad61 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step607 {P} (h : H P) : Step P 607 := by
  intro p hp edge least
  by_cases far : 607*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=2427) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [1213]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 607 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<607*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P} (h : H P) : Step P 991 := by
  intro p hp edge least
  by_cases far : 991*13 ≤ p+1
  · exact farWeight h.r rows hp (q:=12882) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7,1]
    let candidates : List ℕ := [7927]
    have tabulated : (List.range 13).all (fun j => decide (optionOK 991 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<991*13) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1063 {P} (h : H P) : Step P 1063 := by
  intro p hp edge least
  by_cases far : 1063*65 ≤ p+1
  · exact farWeight h.r rows hp (q:=69094) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,11,23,7,29,5,31,11,5,13,5]
    let candidates : List ℕ := []
    have tabulated : (List.range 65).all (fun j => decide (optionOK 1063 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1063*65) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1213 {P} (h : H P) : Step P 1213 := by
  intro p hp edge least
  by_cases far : 1213*57 ≤ p+1
  · exact farWeight h.r rows hp (q:=69140) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,31,7,17,11,5,19,19,5,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 57).all (fun j => decide (optionOK 1213 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1213*57) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=16443) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7927 {P} (h : H P) : Step P 7927 := by
  intro p hp edge least
  by_cases far : 7927*9 ≤ p+1
  · exact farWeight h.r rows hp (q:=71342) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [83,5]
    let candidates : List ℕ := []
    have tabulated : (List.range 9).all (fun j => decide (optionOK 7927 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<7927*9) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P} (h : H P) : Step P 8191 := by
  intro p hp edge least
  by_cases far : 8191*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=24572) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [16381]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8191 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8191*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*9 ≤ p+1
  · exact farWeight h.r rows hp (q:=73988) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41,13]
    let candidates : List ℕ := []
    have tabulated : (List.range 9).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*9) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P} (h : H P) : Step P 16381 := by
  intro p hp edge least
  by_cases far : 16381*5 ≤ p+1
  · exact farWeight h.r rows hp (q:=81904) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [181]
    let candidates : List ℕ := []
    have tabulated : (List.range 5).all (fun j => decide (optionOK 16381 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16381*5) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P} (h : H P) : Step P 16447 := by
  intro p hp edge least
  by_cases far : 16447*5 ≤ p+1
  · exact farWeight h.r rows hp (q:=82234) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7]
    let candidates : List ℕ := []
    have tabulated : (List.range 5).all (fun j => decide (optionOK 16447 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16447*5) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,607,991,1063,1213,4111,7927,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step31 h hp edge least
      · exact step607 h hp edge least
      · exact step991 h hp edge least
      · exact step1063 h hp edge least
      · exact step1213 h hp edge least
      · exact step4111 h hp edge least
      · exact step7927 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch8

/- The mandatory small simple prime factors at large dyadic and 257 exponents. -/
namespace OMA.Weight257Strong
open Finset

set_option maxRecDepth 10000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem forced_support {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (no257 : 257∉P) (five : 5∈P) (ha : 32≤a) (he : 32≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ({3,5,7,19,31,223}:Finset ℕ) ⊆ P := by
  classical
  have rules := buildRules pr no257 five balance
  have m3 := rules.child (c:=3) five (by decide) (by decide) (by decide) (by decide)
  have m7 := OMA.Weight257Forest.seven_mem pr five (by omega) (by omega) balance
  have m5 := five
  have m19 : 19∈P := by
    by_contra n19
    by_cases m13 : 13∈P
    ·
      by_cases m79 : 79∈P
      ·
        apply OMA.Weight257Branch0.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl
          assumption
      ·
        by_cases m103 : 103∈P
        ·
          apply OMA.Weight257Branch1.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
          refine ⟨rules,?_,?_⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl <;> assumption
        ·
          apply OMA.Weight257Branch2.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
          refine ⟨rules,?_,?_⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl <;> assumption
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl <;> assumption
    ·
      apply OMA.Weight257Branch3.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  have m31 : 31∈P := by
    by_contra n31
    by_cases m37 : 37∈P
    ·
      by_cases m127 : 127∈P
      ·
        apply OMA.Weight257Branch4.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl
          assumption
      ·
        apply OMA.Weight257Branch5.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl <;> assumption
    ·
      apply OMA.Weight257Branch6.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  have m223 : 223∈P := by
    by_contra n223
    by_cases m433 : 433∈P
    ·
      apply OMA.Weight257Branch7.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl
        assumption
    ·
      apply OMA.Weight257Branch8.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end OMA.Weight257Strong

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223] [607,991]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(8421598861/5000000000)),
  (5,(12632398291/10000000000)),
  (7,(287160727/250000000)),
  (19,(421079943/400000000)),
  (31,(10326788119/10000000000)),
  (223,(2010125089/2000000000)),
  (1783,(10005756581/10000000000)),
  (3967,(1000407599/1000000000)),
  (4111,(80030287/80000000)),
  (7933,(10001554801/10000000000)),
  (8191,(10001968049/10000000000)),
  (8221,(10001353047/10000000000)),
  (16381,(2000149421/2000000000)),
  (16447,(2000148931/2000000000)),
  (19531,(5000324323/5000000000)),
  (63463,(5000147103/5000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad37 {P} (h : H P) : 37∉P := heavyOut h 37 [3,5,7,19,31,37] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad151 {P} (h : H P) : 151∉P := heavyOut h 151 [3,5,7,19,31,151] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad607 {P} (h : H P) : 607∉P := by
  exact h.lacks 607 (by decide)
set_option maxRecDepth 20000 in
private theorem bad23 {P} (h : H P) : 23∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1747 {P} (h : H P) : 1747∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad29 {P} (h : H P) : 29∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad2203 {P} (h : H P) : 2203∉P := childOut h.r (c:=29) (by decide) (bad29 h)
set_option maxRecDepth 20000 in
private theorem bad2887 {P} (h : H P) : 2887∉P := squareOut h.r (c:=19) (by decide)
set_option maxRecDepth 20000 in
private theorem bad79 {P} (h : H P) : 79∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad3001 {P} (h : H P) : 3001∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad47 {P} (h : H P) : 47∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad3571 {P} (h : H P) : 3571∉P := childOut h.r (c:=47) (by decide) (bad47 h)
set_option maxRecDepth 20000 in
private theorem bad53 {P} (h : H P) : 53∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad4027 {P} (h : H P) : 4027∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad59 {P} (h : H P) : 59∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad4483 {P} (h : H P) : 4483∉P := childOut h.r (c:=59) (by decide) (bad59 h)
set_option maxRecDepth 20000 in
private theorem bad139 {P} (h : H P) : 139∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad5281 {P} (h : H P) : 5281∉P := childOut h.r (c:=139) (by decide) (bad139 h)
set_option maxRecDepth 20000 in
private theorem bad5623 {P} (h : H P) : 5623∉P := childOut h.r (c:=37) (by decide) (bad37 h)
set_option maxRecDepth 20000 in
private theorem bad5737 {P} (h : H P) : 5737∉P := childOut h.r (c:=151) (by decide) (bad151 h)
set_option maxRecDepth 20000 in
private theorem bad89 {P} (h : H P) : 89∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad6763 {P} (h : H P) : 6763∉P := childOut h.r (c:=89) (by decide) (bad89 h)
set_option maxRecDepth 20000 in
private theorem bad6991 {P} (h : H P) : 6991∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad97 {P} (h : H P) : 97∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad193 {P} (h : H P) : 193∉P := childOut h.r (c:=97) (by decide) (bad97 h)
set_option maxRecDepth 20000 in
private theorem bad7333 {P} (h : H P) : 7333∉P := childOut h.r (c:=193) (by decide) (bad193 h)
set_option maxRecDepth 20000 in
private theorem bad199 {P} (h : H P) : 199∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad7561 {P} (h : H P) : 7561∉P := childOut h.r (c:=199) (by decide) (bad199 h)
set_option maxRecDepth 20000 in
private theorem bad211 {P} (h : H P) : 211∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad8017 {P} (h : H P) : 8017∉P := childOut h.r (c:=211) (by decide) (bad211 h)
set_option maxRecDepth 20000 in
private theorem bad241 {P} (h : H P) : 241∉P := squareOut h.r (c:=11) (by decide)
set_option maxRecDepth 20000 in
private theorem bad9157 {P} (h : H P) : 9157∉P := childOut h.r (c:=241) (by decide) (bad241 h)
set_option maxRecDepth 20000 in
private theorem bad71 {P} (h : H P) : 71∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad283 {P} (h : H P) : 283∉P := childOut h.r (c:=71) (by decide) (bad71 h)
set_option maxRecDepth 20000 in
private theorem bad10753 {P} (h : H P) : 10753∉P := childOut h.r (c:=283) (by decide) (bad283 h)
set_option maxRecDepth 20000 in
private theorem bad11551 {P} (h : H P) : 11551∉P := squareOut h.r (c:=19) (by decide)
set_option maxRecDepth 20000 in
private theorem bad12007 {P} (h : H P) : 12007∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad83 {P} (h : H P) : 83∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad331 {P} (h : H P) : 331∉P := childOut h.r (c:=83) (by decide) (bad83 h)
set_option maxRecDepth 20000 in
private theorem bad12577 {P} (h : H P) : 12577∉P := childOut h.r (c:=331) (by decide) (bad331 h)
set_option maxRecDepth 20000 in
private theorem bad173 {P} (h : H P) : 173∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad13147 {P} (h : H P) : 13147∉P := childOut h.r (c:=173) (by decide) (bad173 h)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad373 {P} (h : H P) : 373∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad14173 {P} (h : H P) : 14173∉P := childOut h.r (c:=373) (by decide) (bad373 h)
set_option maxRecDepth 20000 in
private theorem bad379 {P} (h : H P) : 379∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad14401 {P} (h : H P) : 14401∉P := childOut h.r (c:=379) (by decide) (bad379 h)
set_option maxRecDepth 20000 in
private theorem bad409 {P} (h : H P) : 409∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad15541 {P} (h : H P) : 15541∉P := childOut h.r (c:=409) (by decide) (bad409 h)
set_option maxRecDepth 20000 in
private theorem bad16111 {P} (h : H P) : 16111∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad433 {P} (h : H P) : 433∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad16453 {P} (h : H P) : 16453∉P := childOut h.r (c:=433) (by decide) (bad433 h)
set_option maxRecDepth 20000 in
private theorem bad109 {P} (h : H P) : 109∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad16567 {P} (h : H P) : 16567∉P := childOut h.r (c:=109) (by decide) (bad109 h)
set_option maxRecDepth 20000 in
private theorem bad233 {P} (h : H P) : 233∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad17707 {P} (h : H P) : 17707∉P := childOut h.r (c:=233) (by decide) (bad233 h)
set_option maxRecDepth 20000 in
private theorem bad20101 {P} (h : H P) : 20101∉P := squareOut h.r (c:=23) (by decide)
set_option maxRecDepth 20000 in
private theorem bad269 {P} (h : H P) : 269∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad20443 {P} (h : H P) : 20443∉P := childOut h.r (c:=269) (by decide) (bad269 h)
set_option maxRecDepth 20000 in
private theorem bad22381 {P} (h : H P) : 22381∉P := squareOut h.r (c:=19) (by decide)
set_option maxRecDepth 20000 in
private theorem bad307 {P} (h : H P) : 307∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad613 {P} (h : H P) : 613∉P := childOut h.r (c:=307) (by decide) (bad307 h)
set_option maxRecDepth 20000 in
private theorem bad23293 {P} (h : H P) : 23293∉P := childOut h.r (c:=613) (by decide) (bad613 h)
set_option maxRecDepth 20000 in
private theorem bad631 {P} (h : H P) : 631∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad23977 {P} (h : H P) : 23977∉P := childOut h.r (c:=631) (by decide) (bad631 h)
set_option maxRecDepth 20000 in
private theorem bad317 {P} (h : H P) : 317∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad24091 {P} (h : H P) : 24091∉P := childOut h.r (c:=317) (by decide) (bad317 h)
set_option maxRecDepth 20000 in
private theorem bad661 {P} (h : H P) : 661∉P := childOut h.r (c:=331) (by decide) (bad331 h)
set_option maxRecDepth 20000 in
private theorem bad25117 {P} (h : H P) : 25117∉P := childOut h.r (c:=661) (by decide) (bad661 h)
set_option maxRecDepth 20000 in
private theorem bad347 {P} (h : H P) : 347∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad26371 {P} (h : H P) : 26371∉P := childOut h.r (c:=347) (by decide) (bad347 h)
set_option maxRecDepth 20000 in
private theorem bad26713 {P} (h : H P) : 26713∉P := squareOut h.r (c:=19) (by decide)
set_option maxRecDepth 20000 in
private theorem bad359 {P} (h : H P) : 359∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad27283 {P} (h : H P) : 27283∉P := childOut h.r (c:=359) (by decide) (bad359 h)
set_option maxRecDepth 20000 in
private theorem bad27967 {P} (h : H P) : 27967∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad739 {P} (h : H P) : 739∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad28081 {P} (h : H P) : 28081∉P := childOut h.r (c:=739) (by decide) (bad739 h)
set_option maxRecDepth 20000 in
private theorem bad751 {P} (h : H P) : 751∉P := childOut h.r (c:=47) (by decide) (bad47 h)
set_option maxRecDepth 20000 in
private theorem bad28537 {P} (h : H P) : 28537∉P := childOut h.r (c:=751) (by decide) (bad751 h)
set_option maxRecDepth 20000 in
private theorem bad769 {P} (h : H P) : 769∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad29221 {P} (h : H P) : 29221∉P := childOut h.r (c:=769) (by decide) (bad769 h)
set_option maxRecDepth 20000 in
private theorem bad101 {P} (h : H P) : 101∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad30703 {P} (h : H P) : 30703∉P := childOut h.r (c:=101) (by decide) (bad101 h)
set_option maxRecDepth 20000 in
private theorem bad811 {P} (h : H P) : 811∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad30817 {P} (h : H P) : 30817∉P := childOut h.r (c:=811) (by decide) (bad811 h)
set_option maxRecDepth 20000 in
private theorem bad61 {P} (h : H P) : 61∉P := heavyOut h 61 [3,5,7,19,31,61] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad991 {P} (h : H P) : 991∉P := by
  exact h.lacks 991 (by decide)
set_option maxRecDepth 20000 in
private theorem bad2293 {P} (h : H P) : 2293∉P := childOut h.r (c:=37) (by decide) (bad37 h)
set_option maxRecDepth 20000 in
private theorem bad17 {P} (h : H P) : 17∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad67 {P} (h : H P) : 67∉P := childOut h.r (c:=17) (by decide) (bad17 h)
set_option maxRecDepth 20000 in
private theorem bad4153 {P} (h : H P) : 4153∉P := childOut h.r (c:=67) (by decide) (bad67 h)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := heavyOut h 127 [3,5,7,19,31,127] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P} (h : H P) : Step P 19 := by
  intro p hp edge least
  by_cases far : 19*1623 ≤ p+1
  · exact farWeight h.r rows hp (q:=30836) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,1,5,5,17,1,7,5,13,7,11,17,5,7,23,1,7,5,5,1,7,11,5,5,47,1,1,5,5,11,7,1,5,29,7,1,41,5,17,1,11,7,5,11,31,17,1,5,7,1,1,7,5,5,11,7,13,5,61,1,13,1,5,5,1,11,1,5,5,7,1,47,5,13,37,31,7,5,5,7,1,73,5,7,11,71,13,5,5,17,7,29,5,5,1,11,79,5,11,13,7,1,5,5,7,1,17,5,53,11,1,7,5,5,7,1,89,5,7,61,11,7,5,17,1,7,1,5,5,23,83,11,5,5,13,7,1,5,13,7,17,1,5,5,1,1,7,5,37,29,11,13,5,7,73,1,71,5,5,41,7,53,5,43,11,47,67,5,31,97,7,1,5,5,7,11,1,5,29,1,61,7,5,5,7,37,11,5,7,113,13,17,5,5,11,7,1,5,23,31,41,59,5,13,1,89,43,5,11,7,1,1,5,83,53,17,7,5,5,11,1,23,5,7,107,17,7,5,5,13,7,1,5,67,1,139,29,5,101,1,7,11,5,5,7,1,1,5,5,43,1,7,5,5,79,13,1,5,7,17,59,31,5,11,13,7,97,5,13,1,1]
    let candidates : List ℕ := [37,151,607,1747,2203,2887,3001,3571,4027,4483,5281,5623,5737,6763,6991,7333,7561,8017,9157,10753,11551,12007,12577,13147,14173,14401,15541,16111,16453,16567,17707,19531,20101,20443,22381,23293,23977,24091,25117,26371,26713,27283,27967,28081,28537,29221,30703,30817]
    have tabulated : (List.range 1623).all (fun j => decide (optionOK 19 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<19*1623) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad37 h) hp).elim
    · exact ((bad151 h) hp).elim
    · exact ((bad607 h) hp).elim
    · exact ((bad1747 h) hp).elim
    · exact ((bad2203 h) hp).elim
    · exact ((bad2887 h) hp).elim
    · exact ((bad3001 h) hp).elim
    · exact ((bad3571 h) hp).elim
    · exact ((bad4027 h) hp).elim
    · exact ((bad4483 h) hp).elim
    · exact ((bad5281 h) hp).elim
    · exact ((bad5623 h) hp).elim
    · exact ((bad5737 h) hp).elim
    · exact ((bad6763 h) hp).elim
    · exact ((bad6991 h) hp).elim
    · exact ((bad7333 h) hp).elim
    · exact ((bad7561 h) hp).elim
    · exact ((bad8017 h) hp).elim
    · exact ((bad9157 h) hp).elim
    · exact ((bad10753 h) hp).elim
    · exact ((bad11551 h) hp).elim
    · exact ((bad12007 h) hp).elim
    · exact ((bad12577 h) hp).elim
    · exact ((bad13147 h) hp).elim
    · exact ((bad14173 h) hp).elim
    · exact ((bad14401 h) hp).elim
    · exact ((bad15541 h) hp).elim
    · exact ((bad16111 h) hp).elim
    · exact ((bad16453 h) hp).elim
    · exact ((bad16567 h) hp).elim
    · exact ((bad17707 h) hp).elim
    · decide +kernel
    · exact ((bad20101 h) hp).elim
    · exact ((bad20443 h) hp).elim
    · exact ((bad22381 h) hp).elim
    · exact ((bad23293 h) hp).elim
    · exact ((bad23977 h) hp).elim
    · exact ((bad24091 h) hp).elim
    · exact ((bad25117 h) hp).elim
    · exact ((bad26371 h) hp).elim
    · exact ((bad26713 h) hp).elim
    · exact ((bad27283 h) hp).elim
    · exact ((bad27967 h) hp).elim
    · exact ((bad28081 h) hp).elim
    · exact ((bad28537 h) hp).elim
    · exact ((bad29221 h) hp).elim
    · exact ((bad30703 h) hp).elim
    · exact ((bad30817 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P} (h : H P) : Step P 31 := by
  intro p hp edge least
  by_cases far : 31*159 ≤ p+1
  · exact farWeight h.r rows hp (q:=4928) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,13,7,5,5,1,11,29,5,5,17,7,1,37,5,23,7,11,7,5,19,1,1,5,5,7,59]
    let candidates : List ℕ := [61,991,2293,3967,4153]
    have tabulated : (List.range 159).all (fun j => decide (optionOK 31 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<31*159) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl
    · exact ((bad61 h) hp).elim
    · exact ((bad991 h) hp).elim
    · exact ((bad2293 h) hp).elim
    · decide +kernel
    · exact ((bad4153 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P} (h : H P) : Step P 223 := by
  intro p hp edge least
  by_cases far : 223*16 ≤ p+1
  · exact farWeight h.r rows hp (q:=3567) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1,7]
    let candidates : List ℕ := [1783]
    have tabulated : (List.range 16).all (fun j => decide (optionOK 223 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<223*16) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P} (h : H P) : Step P 1783 := by
  intro p hp edge least
  by_cases far : 1783*76 ≤ p+1
  · exact farWeight h.r rows hp (q:=135507) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,17,109,13,151,5,7,19,59,11,5,263,37]
    let candidates : List ℕ := []
    have tabulated : (List.range 76).all (fun j => decide (optionOK 1783 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<1783*76) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3967 {P} (h : H P) : Step P 3967 := by
  intro p hp edge least
  by_cases far : 3967*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=15867) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [7933]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 3967 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<3967*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=16443) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7933 {P} (h : H P) : Step P 7933 := by
  intro p hp edge least
  by_cases far : 7933*9 ≤ p+1
  · exact farWeight h.r rows hp (q:=71396) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1]
    let candidates : List ℕ := [63463]
    have tabulated : (List.range 9).all (fun j => decide (optionOK 7933 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<7933*9) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P} (h : H P) : Step P 8191 := by
  intro p hp edge least
  by_cases far : 8191*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=32763) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [16381]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 8191 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8191*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*18 ≤ p+1
  · exact farWeight h.r rows hp (q:=147977) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41,13,11]
    let candidates : List ℕ := []
    have tabulated : (List.range 18).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*18) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P} (h : H P) : Step P 16381 := by
  intro p hp edge least
  by_cases far : 16381*9 ≤ p+1
  · exact farWeight h.r rows hp (q:=147428) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [181,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 9).all (fun j => decide (optionOK 16381 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16381*9) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P} (h : H P) : Step P 16447 := by
  intro p hp edge least
  by_cases far : 16447*9 ≤ p+1
  · exact farWeight h.r rows hp (q:=148022) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7,5]
    let candidates : List ℕ := []
    have tabulated : (List.range 9).all (fun j => decide (optionOK 16447 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16447*9) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19531 {P} (h : H P) : Step P 19531 := by
  intro p hp edge least
  by_cases far : 19531*8 ≤ p+1
  · exact farWeight h.r rows hp (q:=156247) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [11]
    let candidates : List ℕ := []
    have tabulated : (List.range 8).all (fun j => decide (optionOK 19531 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<19531*8) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step63463 {P} (h : H P) : Step P 63463 := by
  intro p hp edge least
  by_cases far : 63463*3 ≤ p+1
  · exact farWeight h.r rows hp (q:=190388) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5]
    let candidates : List ℕ := []
    have tabulated : (List.range 3).all (fun j => decide (optionOK 63463 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<63463*3) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,223,1783,3967,4111,7933,8191,8221,16381,16447,19531,63463] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step1783 h hp edge least
      · exact step3967 h hp edge least
      · exact step4111 h hp edge least
      · exact step7933 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least
      · exact step19531 h hp edge least
      · exact step63463 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch9

namespace OMA.Weight257Branch11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223,991] [1783]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(336862949/200000000)),
  (5,(12632360587/10000000000)),
  (7,(717496451/625000000)),
  (19,(2105393431/2000000000)),
  (31,(322950339/312500000)),
  (223,(5022475157/5000000000)),
  (991,(10011460509/10000000000)),
  (4111,(625234751/625000000)),
  (7927,(1000136831/1000000000)),
  (8191,(2500484549/2500000000)),
  (8221,(2000264639/2000000000)),
  (16381,(1250089657/1250000000)),
  (16447,(5000357403/5000000000)),
  (19531,(10000618797/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad37 {P} (h : H P) : 37∉P := heavyOut h 37 [3,5,7,19,31,37] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad151 {P} (h : H P) : 151∉P := heavyOut h 151 [3,5,7,19,31,151] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad607 {P} (h : H P) : 607∉P := heavyOut h 607 [3,5,7,19,31,223,607,991] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad23 {P} (h : H P) : 23∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad1747 {P} (h : H P) : 1747∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad29 {P} (h : H P) : 29∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad2203 {P} (h : H P) : 2203∉P := childOut h.r (c:=29) (by decide) (bad29 h)
set_option maxRecDepth 20000 in
private theorem bad2887 {P} (h : H P) : 2887∉P := squareOut h.r (c:=19) (by decide)
set_option maxRecDepth 20000 in
private theorem bad79 {P} (h : H P) : 79∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad3001 {P} (h : H P) : 3001∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad47 {P} (h : H P) : 47∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad3571 {P} (h : H P) : 3571∉P := childOut h.r (c:=47) (by decide) (bad47 h)
set_option maxRecDepth 20000 in
private theorem bad53 {P} (h : H P) : 53∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad4027 {P} (h : H P) : 4027∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad59 {P} (h : H P) : 59∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad4483 {P} (h : H P) : 4483∉P := childOut h.r (c:=59) (by decide) (bad59 h)
set_option maxRecDepth 20000 in
private theorem bad139 {P} (h : H P) : 139∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad5281 {P} (h : H P) : 5281∉P := childOut h.r (c:=139) (by decide) (bad139 h)
set_option maxRecDepth 20000 in
private theorem bad5623 {P} (h : H P) : 5623∉P := childOut h.r (c:=37) (by decide) (bad37 h)
set_option maxRecDepth 20000 in
private theorem bad5737 {P} (h : H P) : 5737∉P := childOut h.r (c:=151) (by decide) (bad151 h)
set_option maxRecDepth 20000 in
private theorem bad89 {P} (h : H P) : 89∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad6763 {P} (h : H P) : 6763∉P := childOut h.r (c:=89) (by decide) (bad89 h)
set_option maxRecDepth 20000 in
private theorem bad6991 {P} (h : H P) : 6991∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad97 {P} (h : H P) : 97∉P := squareOut h.r (c:=7) (by decide)
set_option maxRecDepth 20000 in
private theorem bad193 {P} (h : H P) : 193∉P := childOut h.r (c:=97) (by decide) (bad97 h)
set_option maxRecDepth 20000 in
private theorem bad7333 {P} (h : H P) : 7333∉P := childOut h.r (c:=193) (by decide) (bad193 h)
set_option maxRecDepth 20000 in
private theorem bad199 {P} (h : H P) : 199∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad7561 {P} (h : H P) : 7561∉P := childOut h.r (c:=199) (by decide) (bad199 h)
set_option maxRecDepth 20000 in
private theorem bad211 {P} (h : H P) : 211∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad8017 {P} (h : H P) : 8017∉P := childOut h.r (c:=211) (by decide) (bad211 h)
set_option maxRecDepth 20000 in
private theorem bad241 {P} (h : H P) : 241∉P := squareOut h.r (c:=11) (by decide)
set_option maxRecDepth 20000 in
private theorem bad9157 {P} (h : H P) : 9157∉P := childOut h.r (c:=241) (by decide) (bad241 h)
set_option maxRecDepth 20000 in
private theorem bad71 {P} (h : H P) : 71∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad283 {P} (h : H P) : 283∉P := childOut h.r (c:=71) (by decide) (bad71 h)
set_option maxRecDepth 20000 in
private theorem bad10753 {P} (h : H P) : 10753∉P := childOut h.r (c:=283) (by decide) (bad283 h)
set_option maxRecDepth 20000 in
private theorem bad11551 {P} (h : H P) : 11551∉P := squareOut h.r (c:=19) (by decide)
set_option maxRecDepth 20000 in
private theorem bad12007 {P} (h : H P) : 12007∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad83 {P} (h : H P) : 83∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad331 {P} (h : H P) : 331∉P := childOut h.r (c:=83) (by decide) (bad83 h)
set_option maxRecDepth 20000 in
private theorem bad12577 {P} (h : H P) : 12577∉P := childOut h.r (c:=331) (by decide) (bad331 h)
set_option maxRecDepth 20000 in
private theorem bad173 {P} (h : H P) : 173∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad13147 {P} (h : H P) : 13147∉P := childOut h.r (c:=173) (by decide) (bad173 h)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad373 {P} (h : H P) : 373∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad14173 {P} (h : H P) : 14173∉P := childOut h.r (c:=373) (by decide) (bad373 h)
set_option maxRecDepth 20000 in
private theorem bad379 {P} (h : H P) : 379∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad14401 {P} (h : H P) : 14401∉P := childOut h.r (c:=379) (by decide) (bad379 h)
set_option maxRecDepth 20000 in
private theorem bad409 {P} (h : H P) : 409∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad15541 {P} (h : H P) : 15541∉P := childOut h.r (c:=409) (by decide) (bad409 h)
set_option maxRecDepth 20000 in
private theorem bad16111 {P} (h : H P) : 16111∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad433 {P} (h : H P) : 433∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad16453 {P} (h : H P) : 16453∉P := childOut h.r (c:=433) (by decide) (bad433 h)
set_option maxRecDepth 20000 in
private theorem bad109 {P} (h : H P) : 109∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad16567 {P} (h : H P) : 16567∉P := childOut h.r (c:=109) (by decide) (bad109 h)
set_option maxRecDepth 20000 in
private theorem bad233 {P} (h : H P) : 233∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad17707 {P} (h : H P) : 17707∉P := childOut h.r (c:=233) (by decide) (bad233 h)
set_option maxRecDepth 20000 in
private theorem bad20101 {P} (h : H P) : 20101∉P := squareOut h.r (c:=23) (by decide)
set_option maxRecDepth 20000 in
private theorem bad269 {P} (h : H P) : 269∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad20443 {P} (h : H P) : 20443∉P := childOut h.r (c:=269) (by decide) (bad269 h)
set_option maxRecDepth 20000 in
private theorem bad22381 {P} (h : H P) : 22381∉P := squareOut h.r (c:=19) (by decide)
set_option maxRecDepth 20000 in
private theorem bad307 {P} (h : H P) : 307∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad613 {P} (h : H P) : 613∉P := childOut h.r (c:=307) (by decide) (bad307 h)
set_option maxRecDepth 20000 in
private theorem bad23293 {P} (h : H P) : 23293∉P := childOut h.r (c:=613) (by decide) (bad613 h)
set_option maxRecDepth 20000 in
private theorem bad631 {P} (h : H P) : 631∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad23977 {P} (h : H P) : 23977∉P := childOut h.r (c:=631) (by decide) (bad631 h)
set_option maxRecDepth 20000 in
private theorem bad317 {P} (h : H P) : 317∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad24091 {P} (h : H P) : 24091∉P := childOut h.r (c:=317) (by decide) (bad317 h)
set_option maxRecDepth 20000 in
private theorem bad661 {P} (h : H P) : 661∉P := childOut h.r (c:=331) (by decide) (bad331 h)
set_option maxRecDepth 20000 in
private theorem bad25117 {P} (h : H P) : 25117∉P := childOut h.r (c:=661) (by decide) (bad661 h)
set_option maxRecDepth 20000 in
private theorem bad347 {P} (h : H P) : 347∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad26371 {P} (h : H P) : 26371∉P := childOut h.r (c:=347) (by decide) (bad347 h)
set_option maxRecDepth 20000 in
private theorem bad26713 {P} (h : H P) : 26713∉P := squareOut h.r (c:=19) (by decide)
set_option maxRecDepth 20000 in
private theorem bad359 {P} (h : H P) : 359∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad27283 {P} (h : H P) : 27283∉P := childOut h.r (c:=359) (by decide) (bad359 h)
set_option maxRecDepth 20000 in
private theorem bad27967 {P} (h : H P) : 27967∉P := childOut h.r (c:=23) (by decide) (bad23 h)
set_option maxRecDepth 20000 in
private theorem bad739 {P} (h : H P) : 739∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad28081 {P} (h : H P) : 28081∉P := childOut h.r (c:=739) (by decide) (bad739 h)
set_option maxRecDepth 20000 in
private theorem bad751 {P} (h : H P) : 751∉P := childOut h.r (c:=47) (by decide) (bad47 h)
set_option maxRecDepth 20000 in
private theorem bad28537 {P} (h : H P) : 28537∉P := childOut h.r (c:=751) (by decide) (bad751 h)
set_option maxRecDepth 20000 in
private theorem bad769 {P} (h : H P) : 769∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad29221 {P} (h : H P) : 29221∉P := childOut h.r (c:=769) (by decide) (bad769 h)
set_option maxRecDepth 20000 in
private theorem bad101 {P} (h : H P) : 101∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad30703 {P} (h : H P) : 30703∉P := childOut h.r (c:=101) (by decide) (bad101 h)
set_option maxRecDepth 20000 in
private theorem bad811 {P} (h : H P) : 811∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad30817 {P} (h : H P) : 30817∉P := childOut h.r (c:=811) (by decide) (bad811 h)
set_option maxRecDepth 20000 in
private theorem bad31957 {P} (h : H P) : 31957∉P := squareOut h.r (c:=29) (by decide)
set_option maxRecDepth 20000 in
private theorem bad1783 {P} (h : H P) : 1783∉P := by
  exact h.lacks 1783 (by decide)
set_option maxRecDepth 20000 in
private theorem bad157 {P} (h : H P) : 157∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad313 {P} (h : H P) : 313∉P := childOut h.r (c:=157) (by decide) (bad157 h)
set_option maxRecDepth 20000 in
private theorem bad139597 {P} (h : H P) : 139597∉P := childOut h.r (c:=313) (by decide) (bad313 h)
set_option maxRecDepth 20000 in
private theorem bad337 {P} (h : H P) : 337∉P := squareOut h.r (c:=13) (by decide)
set_option maxRecDepth 20000 in
private theorem bad150301 {P} (h : H P) : 150301∉P := childOut h.r (c:=337) (by decide) (bad337 h)
set_option maxRecDepth 20000 in
private theorem bad349 {P} (h : H P) : 349∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad155653 {P} (h : H P) : 155653∉P := childOut h.r (c:=349) (by decide) (bad349 h)
set_option maxRecDepth 20000 in
private theorem bad166357 {P} (h : H P) : 166357∉P := childOut h.r (c:=373) (by decide) (bad373 h)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := heavyOut h 127 [3,5,7,19,31,127] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P} (h : H P) : Step P 19 := by
  intro p hp edge least
  by_cases far : 19*1702 ≤ p+1
  · exact farWeight h.r rows hp (q:=32337) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,1,5,5,17,1,7,5,13,7,11,17,5,7,23,1,7,5,5,1,7,11,5,5,47,1,1,5,5,11,7,1,5,29,7,1,41,5,17,1,11,7,5,11,31,17,1,5,7,1,1,7,5,5,11,7,13,5,61,1,13,1,5,5,1,11,1,5,5,7,1,47,5,13,37,31,7,5,5,7,1,73,5,7,11,71,13,5,5,17,7,29,5,5,1,11,79,5,11,13,7,1,5,5,7,1,17,5,53,11,1,7,5,5,7,1,89,5,7,61,11,7,5,17,1,7,1,5,5,23,83,11,5,5,13,7,1,5,13,7,17,1,5,5,1,1,7,5,37,29,11,13,5,7,73,1,71,5,5,41,7,53,5,43,11,47,67,5,31,97,7,1,5,5,7,11,1,5,29,1,61,7,5,5,7,37,11,5,7,113,13,17,5,5,11,7,1,5,23,31,41,59,5,13,1,89,43,5,11,7,1,1,5,83,53,17,7,5,5,11,1,23,5,7,107,17,7,5,5,13,7,1,5,67,1,139,29,5,101,1,7,11,5,5,7,1,1,5,5,43,1,7,5,5,79,13,1,5,7,17,59,31,5,11,13,7,97,5,13,1,1,11,5,5,11,7,17,5,5,7,1,13,5,5]
    let candidates : List ℕ := [37,151,607,1747,2203,2887,3001,3571,4027,4483,5281,5623,5737,6763,6991,7333,7561,8017,9157,10753,11551,12007,12577,13147,14173,14401,15541,16111,16453,16567,17707,19531,20101,20443,22381,23293,23977,24091,25117,26371,26713,27283,27967,28081,28537,29221,30703,30817,31957]
    have tabulated : (List.range 1702).all (fun j => decide (optionOK 19 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<19*1702) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad37 h) hp).elim
    · exact ((bad151 h) hp).elim
    · exact ((bad607 h) hp).elim
    · exact ((bad1747 h) hp).elim
    · exact ((bad2203 h) hp).elim
    · exact ((bad2887 h) hp).elim
    · exact ((bad3001 h) hp).elim
    · exact ((bad3571 h) hp).elim
    · exact ((bad4027 h) hp).elim
    · exact ((bad4483 h) hp).elim
    · exact ((bad5281 h) hp).elim
    · exact ((bad5623 h) hp).elim
    · exact ((bad5737 h) hp).elim
    · exact ((bad6763 h) hp).elim
    · exact ((bad6991 h) hp).elim
    · exact ((bad7333 h) hp).elim
    · exact ((bad7561 h) hp).elim
    · exact ((bad8017 h) hp).elim
    · exact ((bad9157 h) hp).elim
    · exact ((bad10753 h) hp).elim
    · exact ((bad11551 h) hp).elim
    · exact ((bad12007 h) hp).elim
    · exact ((bad12577 h) hp).elim
    · exact ((bad13147 h) hp).elim
    · exact ((bad14173 h) hp).elim
    · exact ((bad14401 h) hp).elim
    · exact ((bad15541 h) hp).elim
    · exact ((bad16111 h) hp).elim
    · exact ((bad16453 h) hp).elim
    · exact ((bad16567 h) hp).elim
    · exact ((bad17707 h) hp).elim
    · decide +kernel
    · exact ((bad20101 h) hp).elim
    · exact ((bad20443 h) hp).elim
    · exact ((bad22381 h) hp).elim
    · exact ((bad23293 h) hp).elim
    · exact ((bad23977 h) hp).elim
    · exact ((bad24091 h) hp).elim
    · exact ((bad25117 h) hp).elim
    · exact ((bad26371 h) hp).elim
    · exact ((bad26713 h) hp).elim
    · exact ((bad27283 h) hp).elim
    · exact ((bad27967 h) hp).elim
    · exact ((bad28081 h) hp).elim
    · exact ((bad28537 h) hp).elim
    · exact ((bad29221 h) hp).elim
    · exact ((bad30703 h) hp).elim
    · exact ((bad30817 h) hp).elim
    · exact ((bad31957 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P} (h : H P) : Step P 31 := by
  intro p hp edge least
  have eq := h.r.same (c:=31) hp (h.has 991 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P} (h : H P) : Step P 223 := by
  intro p hp edge least
  by_cases far : 223*840 ≤ p+1
  · exact farWeight h.r rows hp (q:=187319) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1,7,7,11,5,37,11,5,7,5,59,29,5,127,5,13,7,19,29,5,17,67,5,7,5,11,41,167,13,5,7,97,103,71,5,173,11,7,59,5,29,13,37,23,5,47,71,11,149,5,7,7,5,139,5,19,41,5,7,5,137,11,101,193,5,7,23,13,13,5,107,17,7,271,5,109,29,163,179,5,11,13,43,53,5,7,7,5,17,5,137,11,47,7,5,61,31,41,29,5,7,269,11,1,5,17,13,7,241,5,181,1,19,11,5,1,37,5,179,5,7,7,17,1,5,43,191,29,7,5,197,19,13,13,5,7,53,5,41]
    let candidates : List ℕ := [1783,139597,150301,155653,166357]
    have tabulated : (List.range 840).all (fun j => decide (optionOK 223 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<223*840) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl
    · exact ((bad1783 h) hp).elim
    · exact ((bad139597 h) hp).elim
    · exact ((bad150301 h) hp).elim
    · exact ((bad155653 h) hp).elim
    · exact ((bad166357 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P} (h : H P) : Step P 991 := by
  intro p hp edge least
  by_cases far : 991*15 ≤ p+1
  · exact farWeight h.r rows hp (q:=14864) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7,1,7]
    let candidates : List ℕ := [7927]
    have tabulated : (List.range 15).all (fun j => decide (optionOK 991 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<991*15) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P} (h : H P) : Step P 4111 := by
  intro p hp edge least
  by_cases far : 4111*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=16443) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [8221]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 4111 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<4111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7927 {P} (h : H P) : Step P 7927 := by
  intro p hp edge least
  by_cases far : 7927*24 ≤ p+1
  · exact farWeight h.r rows hp (q:=190247) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [83,5,7,23]
    let candidates : List ℕ := []
    have tabulated : (List.range 24).all (fun j => decide (optionOK 7927 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<7927*24) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P} (h : H P) : Step P 8191 := by
  intro p hp edge least
  by_cases far : 8191*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=32763) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [16381]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 8191 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8191*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P} (h : H P) : Step P 8221 := by
  intro p hp edge least
  by_cases far : 8221*23 ≤ p+1
  · exact farWeight h.r rows hp (q:=189082) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [41,13,11,5]
    let candidates : List ℕ := []
    have tabulated : (List.range 23).all (fun j => decide (optionOK 8221 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8221*23) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P} (h : H P) : Step P 16381 := by
  intro p hp edge least
  by_cases far : 16381*12 ≤ p+1
  · exact farWeight h.r rows hp (q:=196571) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [181,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 12).all (fun j => decide (optionOK 16381 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16381*12) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P} (h : H P) : Step P 16447 := by
  intro p hp edge least
  by_cases far : 16447*12 ≤ p+1
  · exact farWeight h.r rows hp (q:=197363) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7,5]
    let candidates : List ℕ := []
    have tabulated : (List.range 12).all (fun j => decide (optionOK 16447 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16447*12) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19531 {P} (h : H P) : Step P 19531 := by
  intro p hp edge least
  by_cases far : 19531*10 ≤ p+1
  · exact farWeight h.r rows hp (q:=195309) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [11,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 10).all (fun j => decide (optionOK 19531 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<19531*10) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,223,991,4111,7927,8191,8221,16381,16447,19531] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step991 h hp edge least
      · exact step4111 h hp edge least
      · exact step7927 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least
      · exact step19531 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch11

namespace OMA.Weight257Strong
open Finset

/- Exactly one of 607 and 991 belongs to the support. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem one_of_607_991 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (no257 : 257∉P) (five : 5∈P) (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    (607∈P ∧ 991∉P) ∨ (607∉P ∧ 991∈P) := by
  classical
  have base := forced_support pr no257 five ha he bal
  have facts := buildRules pr no257 five bal
  by_cases h607 : 607∈P
  · left
    refine ⟨h607,?_⟩
    intro h991
    have h := facts.light ({3,5,7,19,31,223,607,991}:Finset ℕ) (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> first | exact h607 | exact h991 | exact base (by decide))
    exact (not_le_of_gt h) (by decide +kernel)
  · right
    refine ⟨h607,?_⟩
    by_contra h991
    apply OMA.Weight257Branch9.reject (a:=a) (e:=e) (P:=P) _ pr ha he bal
    refine ⟨facts,?_,?_⟩
    · intro p hp
      apply base
      simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      obtain h|h := hp
      · exact h ▸ h607
      · exact h ▸ h991

end OMA.Weight257Strong

/- Restoring the global product from two compatible source equations.
This makes the 257-index sieve available on the fixed-weight companion step. -/
namespace OMA.Weight257Transfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (source_unique)

theorem global_of_sources {a e j j' d : ℕ} {X Y : Finset ℕ} (da : d≤a)
    (sum : j+j'=e) (dis : Disjoint X Y)
    (left : (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p))
    (right : (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) :
    (2^a+1)*(257^e+1)*(∏p∈X∪Y,(p+1)) = 2^(a+1)*257^e*(∏p∈X∪Y,p) := by
  have exps : (a-d)+(d+1)=a+1 := by omega
  calc
    _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by rw [prod_union dis]; ring
    _ = (2^(a-d)*2^(d+1))*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [left,right]; ring
    _ = _ := by rw [← pow_add,← pow_add,exps,sum,prod_union dis]

theorem at_eight {j : ℕ} {X : Finset ℕ} (i : ℕ)
    (pr : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠257)
    (eq : (2^8+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    X=∅ ∧ i=0 ∧ j=1 := by
  apply source_unique (Z:=∅) pr (by simp)
  · exact eq
  · norm_num

/-- The normalized pair of equations alone forces the high power of two in e.
No global unitary-perfect number needs to be supplied as an additional premise. -/
theorem companion_sieve {a e j j' d : ℕ} {X Y : Finset ℕ}
    (ha : a%16=8) (even : Even e) (da : d≤a) (sum : j+j'=e)
    (dis : Disjoint X Y) (five : 5∈X ∨ 5∈Y)
    (xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) (yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257)
    (left : (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p))
    (right : (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) :
    1024∣e ∧ ¬257∣a ∧ j = 1 + ∑p∈X,(p+1).factorization 257 := by
  have E := global_of_sources da sum dis left right
  have pr (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 := by
    rcases mem_union.mp hp with h|h
    · exact ⟨(xp p h).1,(xp p h).2.1⟩
    · exact ⟨(yp p h).1,(yp p h).2.1⟩
  have m5 := mem_union.mpr five
  have div := Weight257Sieve.thousand_twenty_four pr m5 even E
  have off := Weight257Sieve.seed_has_one_copy pr m5 ha E
  have zero := Nat.factorization_eq_zero_of_not_dvd (fun h => off (dvd_trans h (show a/8 ∣ a from ⟨8,by omega⟩)))
  refine ⟨div,off,?_⟩
  have val := Weight257.weight_formula ha (fun p h => ⟨(xp p h).1,(xp p h).2.2⟩) left
  simpa only [zero,Nat.add_zero] using val

end OMA.Weight257Transfer

/- Eight short intervals for the repeated-257 branch, assuming six prescribed
simple primes.  Each of the two prime sets has its own natural-number source
equation.  A simple prime divisor of a successor must be in the same set.
This groups the prescribed primes into three blocks, each wholly on one side.
The dyadic exponent normalization is the accepted reduction in PR #45660. -/

namespace OMA.Weight257Bands
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index unique_allocation source_unique)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def fixed : Finset ℕ := {3,5,7,19,31,223}

def weight (j : ℕ) : ℚ := (257:ℚ)^j/(2:ℚ)^(257^j : ℕ).log2

def quota (p : ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)

def mass (A : Finset ℕ) : ℚ := ∏ p∈A,quota p

def width : ℚ := 131347/131072

def bands : List ℚ :=
  let x : ℚ := 32/19
  let y : ℚ := 256/223
  let z : ℚ := 32/31
  [1,x,y,z,x*y,x*z,y*z,x*y*z]

def Blocks (A : Finset ℕ) : Prop := (5∈A ↔ 3∈A) ∧ (19∈A ↔ 5∈A) ∧ (223∈A ↔ 7∈A)
instance (s : Finset ℕ) : Decidable (Blocks s) := by unfold Blocks; infer_instance

private theorem finite_bands : ∀ A : {A : Finset ℕ // A∈fixed.powerset},
    Blocks A.val → mass A.val ∈ bands := by decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_in_source {X : Finset ℕ} {s i j q r : ℕ}
    (hx : ∀p∈X,p.Prime) (bx : s*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (hq : q∈X) (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (edge : r∣q+1) : r∈X := by
  have all : r∣s*(∏p∈X,(p+1)) :=
    (edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hq)).trans (dvd_mul_left _ _)
  rw [bx] at all
  rcases pr.dvd_mul.mp all with const|member
  · rcases pr.dvd_mul.mp const with t|u
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))).elim
    · exact (r257 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow u))).elim
  · obtain ⟨p,hp,hdiv⟩ := pr.prime.exists_mem_finset_dvd member
    exact ((Nat.prime_dvd_prime_iff_eq pr (hx p hp)).mp hdiv) ▸ hp

private theorem source_quota {X : Finset ℕ} {U V : ℕ} (hu : 0<U)
    (pos : ∀p∈X, 0<p) (eq : (U+1)*(∏p∈X,(p+1))=V*(∏p∈X,p)) :
    mass X < (V:ℚ)/(U:ℚ) := by
  have e : ((U:ℚ)+1)*(∏p∈X,((p:ℚ)+1))=(V:ℚ)*(∏p∈X,(p:ℚ)) := by
    have conv := congrArg (fun t : ℕ => (t:ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using conv
  have dpos : 0 < ∏p∈X,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have npos : 0 < ∏p∈X,((p:ℚ)+1) := prod_pos (by intros; positivity)
  unfold mass quota
  rw [prod_div_distrib]
  apply (div_lt_div_iff₀ dpos (by exact_mod_cast hu)).mpr
  nlinarith

private theorem quota_mono {A X : Finset ℕ} (sub : A⊆X) (prime : ∀p∈X,p.Prime) :
    mass A ≤ mass X := by
  apply prod_le_prod_of_subset_of_one_le sub
  · intro p _
    unfold quota
    positivity
  · intro p hp _
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p hp).pos
    unfold quota
    rw [le_div_iff₀ pos]
    linarith

set_option maxRecDepth 4096 in
/-- The six prescribed primes enter in three inseparable groups. The mass
of the fixed portion in X gives the actual lower endpoint of its interval. -/
theorem split_bands {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (xp : ∀p∈X,p.Prime) (yp : ∀p∈Y,p.Prime) (dis : Disjoint X Y)
    (support : fixed ⊆ X∪Y)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (by' : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) :
    let A := fixed ∩ X
    Blocks A ∧ mass A∈bands ∧ mass A<weight j ∧ weight j < mass A*width := by
  classical
  let A := fixed ∩ X
  let B := fixed\A
  have af : A⊆fixed := inter_subset_left
  have ax : A⊆X := inter_subset_right
  have bys : B⊆Y := by
    intro p hp
    obtain ⟨pf,na⟩ := mem_sdiff.mp hp
    rcases mem_union.mp (support pf) with h|h
    · exact (na (mem_inter.mpr ⟨pf,h⟩)).elim
    · exact h
  have same (q r : ℕ) (qf : q∈fixed) (rf : r∈fixed) (rp : r.Prime)
      (r2 : r≠2) (r257 : r≠257) (edge : r∣q+1) : q∈A ↔ r∈A := by
    constructor
    · exact fun h => mem_inter.mpr ⟨rf,prime_in_source xp bx (ax h) rp r2 r257 edge⟩
    · intro hr
      rcases mem_union.mp (support qf) with qx|qy
      · exact mem_inter.mpr ⟨qf,qx⟩
      · exact (disjoint_left.mp dis (ax hr) (prime_in_source yp by' qy rp r2 r257 edge)).elim
  have blocks : Blocks A := ⟨same 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    same 19 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    same 223 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have list := finite_bands ⟨A,mem_powerset.mpr af⟩ blocks
  have xquota := source_quota (U:=2^a) (by positivity) (fun p hp => (xp p hp).pos) bx
  have yquota := source_quota (U:=257^e) (by positivity) (fun p hp => (yp p hp).pos) by'
  obtain ⟨dle,ei,ei'⟩ := dyadic_index (fun p hp => (xp p hp).pos)
    (fun p hp => (yp p hp).pos) bx by' hi hj
  have aeq : a=i+(257^j).log2 := by omega
  have xscale : (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ) = weight j := by
    rw [aeq]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  have yscale : (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ) = 2/weight j := by
    rw [← hj,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp
  rw [xscale] at xquota
  rw [yscale] at yquota
  have wpos : 0<weight j := by unfold weight; positivity
  have mpos : 0 < mass A := by
    apply prod_pos
    intro p hp
    have pos : (0:ℚ)<p := by exact_mod_cast (xp p (ax hp)).pos
    unfold quota
    positivity
  have whole : mass B * mass A = (262144/131347 : ℚ) := calc
    _ = mass fixed := prod_sdiff af
    _ = _ := by decide +kernel
  have upper : mass B * weight j < 2 :=
    (lt_div_iff₀ wpos).mp ((quota_mono bys yp).trans_lt yquota)
  have all : (262144/131347:ℚ)*weight j < 2*mass A := by
    rw [← whole]
    nlinarith [mul_lt_mul_of_pos_right upper mpos]
  exact ⟨blocks,list,(quota_mono ax xp).trans_lt xquota,by unfold width; linarith⟩

private def Cases (j : ℕ) (L : ℚ) : Prop :=
  (j=44 ∧ L=8192/6913) ∨ (j=134 ∧ L=32/19) ∨ (j=142 ∧ L=1024/589)

private instance (j L) : Decidable (Cases j L) := by unfold Cases; infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
private theorem checked_indices : ∀ v : Fin 178, ∀ L : {x : ℚ // x∈bands.toFinset},
    L.val<weight v.val → weight v.val<L.val*width → Cases v.val L.val := by
  decide +kernel

/-- The admissible intervals below the first new dyadic block leave only
three indices. Each has a unique weight from the eight listed endpoints. -/
theorem small_indices {j : ℕ} (hj : j<178) {L : ℚ} (lst : L∈bands)
    (lo : L<weight j) (hi : weight j<L*width) :
    (j=44 ∧ L=8192/6913) ∨ (j=134 ∧ L=32/19) ∨ (j=142 ∧ L=1024/589) :=
  checked_indices ⟨j,hj⟩ ⟨L,List.mem_toFinset.mpr lst⟩ lo hi

private def Allocation (j : ℕ) (A : Finset ℕ) : Prop :=
  (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨ (j=142 ∧ A={3,5,19,31})

private instance (j A) : Decidable (Allocation j A) := by unfold Allocation; infer_instance

private theorem unique_endpoints : ∀ A : {A : Finset ℕ // A∈fixed.powerset},
    Blocks A.val →
      (mass A.val=8192/6913 → Allocation 44 A.val) ∧
      (mass A.val=32/19 → Allocation 134 A.val) ∧
      (mass A.val=1024/589 → Allocation 142 A.val) := by decide +kernel

/-- Exact distribution of the six fixed primes below weight 178. -/
theorem split_small {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (xp : ∀p∈X,p.Prime) (yp : ∀p∈Y,p.Prime) (dis : Disjoint X Y)
    (support : fixed ⊆ X∪Y)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (by' : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) (lt : j<178) :
    let A := fixed∩X
    (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨
      (j=142 ∧ A={3,5,19,31}) := by
  obtain ⟨blocks,list,lo,up⟩ := split_bands xp yp dis support bx by' hi hj
  have eqs := unique_endpoints ⟨fixed∩X,mem_powerset.mpr inter_subset_left⟩ blocks
  rcases small_indices lt list lo up with ⟨rfl,eq⟩|⟨rfl,eq⟩|⟨rfl,eq⟩
  · exact eqs.1 eq
  · exact eqs.2.1 eq
  · exact eqs.2.2 eq

/-- The first index after this table lies in the open interval with endpoint one. -/
theorem index_178 : 1<weight 178 ∧ weight 178<width := by decide +kernel

/-- Transfer to an arbitrary proposed first source. The existence and uniqueness
in #45660 reconstruct its compatible odd source. -/
theorem global_bands {a e i j : ℕ} {P X : Finset ℕ}
    (prime : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (support : fixed⊆P) (hx : X⊆P)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    let A := fixed∩X
    Blocks A ∧ mass A∈bands ∧ mass A<weight j ∧ weight j < mass A*width ∧
      (j<178 → (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨
        (j=142 ∧ A={3,5,19,31})) := by
  classical
  obtain ⟨Z,hz,i0,j0,i1,j1,bz,by',hi,hj,_⟩ := unique_allocation prime global
  obtain ⟨ex,ei,ej⟩ := source_unique (fun p hp => prime p (hx hp)) (fun p hp => prime p (hz hp)) bx bz
  subst Z
  subst i0
  subst j0
  have cover : fixed⊆X∪(P\X) := by
    intro p hp
    by_cases h : p∈X
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨support hp,h⟩)
  have dis : Disjoint X (P\X) := disjoint_left.mpr (fun _ hx' hy => (mem_sdiff.mp hy).2 hx')
  have px (p : ℕ) (hp : p∈X) := (prime p (hx hp)).1
  have py (p : ℕ) (hp : p∈P\X) := (prime p (mem_sdiff.mp hp).1).1
  obtain ⟨groups,list,lower,upper⟩ := split_bands px py dis cover bx by' hi hj
  exact ⟨groups,list,lower,upper,split_small px py dis cover bx by' hi hj⟩

/-- Original unitary-perfect-number form. Only the six-prime inclusion is
needed in addition to the first-source hypotheses for the repeated prime 257. -/
theorem unitary_bands {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    fixed⊆P → ∀ X⊆P, ∀ i j : ℕ,
      (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p) →
      let A := fixed∩X
      Blocks A ∧ mass A∈bands ∧ mass A<weight j ∧ weight j < mass A*width ∧
        (j<178 → (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨
          (j=142 ∧ A={3,5,19,31})) := by
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
  dsimp only
  intro support X hx i j bx
  have zprime : Nat.Prime 257 := by norm_num
  obtain ⟨factor,simple⟩ := simple_of_unique_repeated hn.2.ne' hu
  obtain ⟨pr,balance⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨zprime,factor,hn.2.ne'⟩)
    (by decide) simple
  have primes (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 := by
    refine ⟨(pr p hp).1,(pr p hp).2,?_⟩
    simpa using (mem_filter.mp hp).2
  have E : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) := by
    simpa only [P,a,e,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using balance
  exact global_bands primes E support hx bx

/-- The interval restriction supplies absolute lower bounds on both original
exponents, even when no upper bound on the split weight is available. -/
theorem lower_exponents {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (xp : ∀p∈X,p.Prime) (yp : ∀p∈Y,p.Prime) (dis : Disjoint X Y)
    (support : fixed ⊆ X∪Y)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (by' : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) (residue : a%16=8) :
    44≤j ∧ 44≤e ∧ 8*j≤a ∧ 360≤a := by
  obtain ⟨_,lst,lo,up⟩ := split_bands xp yp dis support bx by' hi hj
  have j44 : 44≤j := by
    by_contra! short
    rcases small_indices (by omega : j<178) lst lo up with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega
  have d := (dyadic_index (fun p hp => (xp p hp).pos)
    (fun p hp => (yp p hp).pos) bx by' hi hj).1
  have power : (2:ℕ)^(8*j) ≤ 257^j := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  have log := (Nat.le_log2 (by positivity : 257^j≠0)).mpr power
  omega

end OMA.Weight257Bands

/- Source-by-source abundancy bounds for the three small indices.
A prime and an ordinary prime divisor of its successor belong to the same
source. Using 19 | 608 and 31 | 992 determines the side of each of 607
and 991 and rules out two of the three small weights. -/

namespace OMA.Weight257SmallCases
open Finset Weight257Bands
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

set_option maxRecDepth 4096 in
theorem child {X : Finset ℕ} {s i j q r : ℕ}
    (hx : ∀p∈X,p.Prime) (bx : s*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (hq : q∈X) (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (edge : r∣q+1) : r∈X := by
  have all : r∣s*(∏p∈X,(p+1)) :=
    (edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hq)).trans (dvd_mul_left _ _)
  rw [bx] at all
  rcases pr.dvd_mul.mp all with const|member
  · rcases pr.dvd_mul.mp const with t|u
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))).elim
    · exact (r257 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow u))).elim
  · obtain ⟨p,hp,hdiv⟩ := pr.prime.exists_mem_finset_dvd member
    exact ((Nat.prime_dvd_prime_iff_eq pr (hx p hp)).mp hdiv) ▸ hp

private theorem source_quota {X : Finset ℕ} {U V : ℕ} (hu : 0<U)
    (pos : ∀p∈X, 0<p) (eq : (U+1)*(∏p∈X,(p+1))=V*(∏p∈X,p)) :
    mass X < (V:ℚ)/(U:ℚ) := by
  have e : ((U:ℚ)+1)*(∏p∈X,((p:ℚ)+1))=(V:ℚ)*(∏p∈X,(p:ℚ)) := by
    have conv := congrArg (fun t : ℕ => (t:ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using conv
  have dpos : 0 < ∏p∈X,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have npos : 0 < ∏p∈X,((p:ℚ)+1) := prod_pos (by intros; positivity)
  unfold mass quota
  rw [prod_div_distrib]
  apply (div_lt_div_iff₀ dpos (by exact_mod_cast hu)).mpr
  nlinarith

theorem monotone {A X : Finset ℕ} (sub : A⊆X) (prime : ∀p∈X,p.Prime) :
    mass A ≤ mass X := by
  apply prod_le_prod_of_subset_of_one_le sub
  · intro p _
    unfold quota
    positivity
  · intro p hp _
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p hp).pos
    unfold quota
    rw [le_div_iff₀ pos]
    linarith

def Fits (A : Finset ℕ) (p c j : ℕ) : Prop :=
  (c∈A → mass (insert p A) < weight j) ∧
  (c∉A → mass (insert p (fixed\A)) * weight j < 2)
instance (A p c j) : Decidable (Fits A p c j) := by unfold Fits; infer_instance

structure Sources (a e i j i' j' : ℕ) (X Y : Finset ℕ) : Prop where
  xp : ∀p∈X,p.Prime
  yp : ∀p∈Y,p.Prime
  dis : Disjoint X Y
  supp : fixed⊆X∪Y
  left : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)
  right : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)
  two : i+i'=a+1
  odd : j+j'=e

theorem source_caps {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (∀A⊆X,mass A < weight j) ∧ (∀B⊆Y,mass B*weight j < 2) := by
  have xl := source_quota (U:=2^a) (by positivity) (fun p hp => (s.xp p hp).pos) s.left
  have yl := source_quota (U:=257^e) (by positivity) (fun p hp => (s.yp p hp).pos) s.right
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  have xs : (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j := by
    rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  have ys : (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
    rw [← s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp
  rw [xs] at xl
  rw [ys] at yl
  have wp : 0 < weight j := by unfold weight; positivity
  exact ⟨fun _ h => (monotone h s.xp).trans_lt xl,
    fun _ h => (lt_div_iff₀ wp).mp ((monotone h s.yp).trans_lt yl)⟩

theorem same_side {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣p+1) : p∈X ↔ c∈X := by
  constructor
  · exact fun m => child s.xp s.left m pc c2 cz ed
  · intro cx
    rcases mem_union.mp hp with m|m
    · exact m
    · exact (disjoint_left.mp s.dis cx (child s.yp s.right m pc c2 cz ed)).elim

private theorem needed {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (cf : c∈fixed) (pc : c.Prime) (c2 : c≠2) (cz : c≠257)
    (ed : c∣p+1) : Fits (fixed∩X) p c j := by
  have both := same_side s hp pc c2 cz ed
  have sc := source_caps s
  constructor
  · intro h
    exact sc.1 _ (insert_subset_iff.mpr ⟨both.mpr (mem_inter.mp h).2,inter_subset_right⟩)
  · intro h
    have ny : p∉X := fun m => h (mem_inter.mpr ⟨cf,both.mp m⟩)
    have py := (mem_union.mp hp).resolve_left ny
    apply sc.2
    apply insert_subset_iff.mpr
    refine ⟨py,?_⟩
    intro z hz
    obtain ⟨f,nx⟩ := mem_sdiff.mp hz
    exact (mem_union.mp (s.supp f)).resolve_left (fun x => nx (mem_inter.mpr ⟨f,x⟩))

private theorem impossible :
    (¬Fits {7,31,223} 607 19 44) ∧
    ((¬Fits {3,5,19} 607 19 134) ∧ (¬Fits {3,5,19} 991 31 134)) ∧
    ((¬Fits {3,5,19,31} 607 19 142) ∧ (¬Fits {3,5,19,31} 991 31 142)) := by decide +kernel

/-- Of the three weights below 178 only 44 can accommodate either next
prime. It forces 991 into the dyadic side. -/
theorem only_44 {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) (lt : j<178)
    (extra : 607∈X∪Y ∨ 991∈X∪Y) :
    j=44 ∧ fixed∩X={7,31,223} ∧ 607∉X∪Y ∧ 991∈X := by
  have a607 := fun (m : 607∈X∪Y) => needed s m (c:=19) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have a991 := fun (m : 991∈X∪Y) => needed s m (c:=31) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨rfl,set⟩|⟨rfl,set⟩|⟨rfl,set⟩ := split_small s.xp s.yp s.dis s.supp
    s.left s.right s.two s.odd lt
  · have absent : 607∉X∪Y := fun h => impossible.1 (set ▸ a607 h)
    have present := extra.resolve_left absent
    have m31 : 31∈X := (mem_inter.mp (show 31∈fixed∩X from set ▸ (by decide))).2
    exact ⟨rfl,set,absent,(same_side s present (c:=31) (by decide) (by decide) (by decide) (by decide)).mpr m31⟩
  · exact (extra.elim (fun h => impossible.2.1.1 (set ▸ a607 h))
      (fun h => impossible.2.1.2 (set ▸ a991 h))).elim
  · exact (extra.elim (fun h => impossible.2.2.1 (set ▸ a607 h))
      (fun h => impossible.2.2.2 (set ▸ a991 h))).elim

end OMA.Weight257SmallCases

/- Proper divisors and explicit small child primes certify finite coefficient tables. -/
namespace OMA.Weight257FastRows
open OMA.Weight257Strong

def row (c k : ℕ) (xs : List ℕ) (w : ℕ) : Prop :=
  let p:=c*k-1
  if w=0 then p∈xs
  else if w=1 then p≤1
  else if w=2 then 3∣c*k ∧ p≠5
  else if w%2=0 then 1<w/2 ∧ w/2<p ∧ w/2∣p
  else (w/2).Prime ∧ w/2≠2 ∧ w/2≠257 ∧ w/2<c ∧ w/2∣c*k

instance (c k : ℕ) (xs : List ℕ) (w : ℕ) : Decidable (row c k xs w) := by
  unfold row
  dsimp only
  repeat first | split | infer_instance

def rows (c : ℕ) (xs : List ℕ) (start : ℕ) (ws : List ℕ) : Bool :=
  (List.range ws.length).all (fun i => decide (row c (start+i) xs (ws[i]?.getD 0)))

theorem lookup {c start k : ℕ} {xs ws : List ℕ} (tab : rows c xs start ws=true)
    (low : start≤k) (high : k<start+ws.length) : ∃w,row c k xs w := by
  let i:=k-start
  have eq : start+i=k := by dsimp [i]; omega
  have within : i<ws.length := by dsimp [i]; omega
  have h := of_decide_eq_true (List.all_eq_true.mp tab i (List.mem_range.mpr within))
  exact ⟨_,eq ▸ h⟩

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ)
    (hp : p∈P) (edge : c∣p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (far : p+1<c*K) (pos : 0<c)
    (table : ∀k<K,∃w,row c k xs w) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k<K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  obtain ⟨w,hw⟩ := table k h
  have shift : c*k-1=p := by omega
  unfold row at hw
  dsimp only at hw
  rw [shift,←eq] at hw
  split at hw
  · exact hw
  split at hw
  · have bound := (r.prime p hp).two_le
    omega
  split at hw
  · exact (hw.2 (r.three hp hw.1)).elim
  split at hw
  · rcases (Nat.dvd_prime (r.prime p hp)).mp hw.2.2 with h1|hp'
    · omega
    · omega
  · exact (Nat.not_le_of_lt hw.2.2.2.1) (least _ hw.1 hw.2.1 (by simpa using hw.2.2.1) hw.2.2.2.2)|>.elim

end OMA.Weight257FastRows

/- Larger verified root window for the 991–1783 branch. The forest bound is
adapted from OMA.Weight257Strong.cap and uses OMA.Weight257Roots.combined_threshold. -/
namespace OMA.Weight257SourceCap
open Finset
open OMA.Weight257Strong (A B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
/- Weights allowed by the dyadic component at j=44, together with the
ordinary prime forest rules inherited from the global balance. -/
set_option maxRecDepth 8192 in
structure Known44 (P : Finset ℕ) (yes no : List ℕ) : Prop extends Weight257Strong.Known P yes no where
  strict : ∀ S ⊆ P, (∏p∈S,A p)<(257^44/2^352:ℚ)

set_option maxRecDepth 8192 in
def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071,263167,524287,528391,2113567,16842751}
set_option maxRecDepth 8192 in
private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 0,3 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 2,2 => 3
  | 3,1 => 3
  | 4,0 => 3
  | 4,2 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 6,2 => 3
  | 7,1 => 3
  | 7,2 => 7
  | 8,0 => 3
  | 8,1 => 11
  | 8,2 => 3
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 11,1 => 3
  | 12,0 => 3
  | 12,1 => 29
  | 13,1 => 3
  | 14,0 => 3
  | 14,1 => 13
  | 15,0 => 7
  | 15,1 => 3
  | 16,0 => 3
  | 18,0 => 3
  | 20,0 => 3
  | 21,0 => 7
  | 22,0 => 3
  | 23,0 => 47
  | 24,0 => 3
  | 25,0 => 31
  | _, _ => 1
set_option maxRecDepth 3000 in
set_option maxRecDepth 8192 in
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<33554432)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<27 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<4 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 27, ∀ j : Fin 4, let n := 2^k.val*257^j.val-1
      n<33554432 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

set_option maxRecDepth 3000 in
set_option maxRecDepth 8192 in
theorem cap {a : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤a)
    (balance : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (2:ℚ)≤ (4294967297/4294967296)*(2^353/257^44)*(∏p∈R,w p)*(33554432/33554413) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^44 → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<33554432)
  let V := L.filter (fun p => ¬p<33554432)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (33554432/33554413:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=33554432) (L:=3) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have x : (4294967296:ℚ)≤2^a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
  have z : (1:ℚ)/2^a≤1/4294967296 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have fac : (1+1/(2:ℚ)^a)*(((2^353:ℕ):ℚ)/((257^44:ℕ):ℚ)) ≤
      (4294967297/4294967296:ℚ)*(2^353/257^44) := by
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)*(2^353/257^44))]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257SourceCap

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783,7927] [3,5,19,607,4111]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(7,(11486315697/10000000000)),
  (31,(10334306119/10000000000)),
  (223,(5025263117/5000000000)),
  (991,(2502839763/2500000000)),
  (1783,(10005657813/10000000000)),
  (7927,(2500316739/2500000000)),
  (16447,(10000613459/10000000000)),
  (131071,(500004087/500000000)),
  (228223,(500002463/500000000)),
  (263167,(2500010861/2500000000)),
  (524287,(2000006811/2000000000)),
  (528391,(1000002437/1000000000)),
  (1048573,(10000014981/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 20000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  intro hp
  have cap := h.strict ({7,31,223,991,1783,7927,8191}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 991 (by decide))
    · exact (h.has 1783 (by decide))
    · exact (h.has 7927 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  have eq := h.r.same (c:=31) hp (h.has 991 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  have eq := h.r.same (c:=223) hp (h.has 1783 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  have eq := h.r.same (c:=991) hp (h.has 7927 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,218,2,6,4,2,4,26,2,6,4,2,4,302,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,38,2,6,4,2,4,118,2,6,4,2,4,22,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,526,2,6,4,2,4,75,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,26,2,6,4,2,4,214,2,6,4,2,4,34,2,6,4,2,4,59,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[0,2,6,4,2,4,135,2,6,4,2,4,46,2,6,4,2,4,147,2,6,4,2,4,10,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,14,2,6,4,2,4,122,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,382,2,6,4,2,4,86,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at224 {k : ℕ} (lo : 224≤k) (hi : k<228) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[15,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783 {k : ℕ} (h : k<228) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  by_cases cut : k<128
  · by_cases cut : k<64
    · by_cases cut : k<32
      · exact table1783at0 (by omega) (by omega)
      · exact table1783at32 (by omega) (by omega)
    · by_cases cut : k<96
      · exact table1783at64 (by omega) (by omega)
      · exact table1783at96 (by omega) (by omega)
  · by_cases cut : k<192
    · by_cases cut : k<160
      · exact table1783at128 (by omega) (by omega)
      · exact table1783at160 (by omega) (by omega)
    · by_cases cut : k<224
      · exact table1783at192 (by omega) (by omega)
      · exact table1783at224 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*228 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=406523) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · have tabulated : ∀ k<228,∃w,OMA.Weight257FastRows.row 1783 k [228223] w := fun _ h => table1783 h
    have small := OMA.Weight257FastRows.window h.r [228223] hp edge least (by omega : p+1<1783*228) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,166,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,46,2,6,4,2,4,14,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[58,2,6,4,2,4,10,2,6,4,2,4,82,2,6,4,2,4,11,2,6,4,2,4,26,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,11,2,6,4,2,4,62,2,6,4,2,4,34,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,10,2,6,4,2,4,118,2,6,4,2,4,14,2,6,4,2,4,59,2,6,4,2,4,1306,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[10,2,6,4,2,4,26,2,6,4,2,4,22,2,6,4,2,4,147,2,6,4,2,4,14,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,446,2,6,4,2,4,38,2,6,4,2,4,106,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,14,2,6,4,2,4,11,2,6,4,2,4,22,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at224 {k : ℕ} (lo : 224≤k) (hi : k<256) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[15,2,6,4,2,4,142,2,6,4,2,4,14,2,6,4,2,4,458,2,6,4,2,4,10,2,6,4,2,4,255,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at256 {k : ℕ} (lo : 256≤k) (hi : k<288) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=256) (ws:=[6,4,2,4,718,2,6,4,2,4,254,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4,134,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at288 {k : ℕ} (lo : 288≤k) (hi : k<320) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=288) (ws:=[2,4,26,2,6,4,2,4,34,2,6,4,2,4,694,2,6,4,2,4,10,2,6,4,2,4,315,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at320 {k : ℕ} (lo : 320≤k) (hi : k<352) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=320) (ws:=[14,2,6,4,2,4,94,2,6,4,2,4,802,2,6,4,2,4,10,2,6,4,2,4,87,2,6,4,2,4,262,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at352 {k : ℕ} (lo : 352≤k) (hi : k<384) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=352) (ws:=[6,4,2,4,179,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4,2,4,58,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at384 {k : ℕ} (lo : 384≤k) (hi : k<416) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=384) (ws:=[2,4,122,2,6,4,2,4,15,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,86,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at416 {k : ℕ} (lo : 416≤k) (hi : k<448) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=416) (ws:=[3602,2,6,4,2,4,423,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,74,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at448 {k : ℕ} (lo : 448≤k) (hi : k<464) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=448) (ws:=[6,4,2,4,278,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927 {k : ℕ} (h : k<464) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  by_cases cut : k<224
  · by_cases cut : k<96
    · by_cases cut : k<32
      · exact table7927at0 (by omega) (by omega)
      · by_cases cut : k<64
        · exact table7927at32 (by omega) (by omega)
        · exact table7927at64 (by omega) (by omega)
    · by_cases cut : k<160
      · by_cases cut : k<128
        · exact table7927at96 (by omega) (by omega)
        · exact table7927at128 (by omega) (by omega)
      · by_cases cut : k<192
        · exact table7927at160 (by omega) (by omega)
        · exact table7927at192 (by omega) (by omega)
  · by_cases cut : k<352
    · by_cases cut : k<288
      · by_cases cut : k<256
        · exact table7927at224 (by omega) (by omega)
        · exact table7927at256 (by omega) (by omega)
      · by_cases cut : k<320
        · exact table7927at288 (by omega) (by omega)
        · exact table7927at320 (by omega) (by omega)
    · by_cases cut : k<416
      · by_cases cut : k<384
        · exact table7927at352 (by omega) (by omega)
        · exact table7927at384 (by omega) (by omega)
      · by_cases cut : k<448
        · exact table7927at416 (by omega) (by omega)
        · exact table7927at448 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7927 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7927∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7927≤d) :
    A 7927*W tbl p ≤ W tbl 7927 := by
  by_cases far : 7927*464 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3678127) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 7927)).trans (by decide +kernel)
  · have tabulated : ∀ k<464,∃w,OMA.Weight257FastRows.row 7927 k [] w := fun _ h => table7927 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<7927*464) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,26,2,6,4,2,4,27,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[34,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,22,2,6,4,2,4,15,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,10,2,6,4,2,4,75,2,6,4,2,4,58,2,6,4,2,4,14,2,6,4,2,4,47,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,10,2,6,4,2,4,46,2,6,4,2,4,11,2,6,4,2,4,22,2,6,4,2,4,38,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[10,2,6,4,2,4,34,2,6,4,2,4,11,2,6,4,2,4,147,2,6,4,2,4,39,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,26,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,1678,2,6,4,2,4,334,2,6,4,2,4,207,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447 {k : ℕ} (h : k<224) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  by_cases cut : k<96
  · by_cases cut : k<32
    · exact table16447at0 (by omega) (by omega)
    · by_cases cut : k<64
      · exact table16447at32 (by omega) (by omega)
      · exact table16447at64 (by omega) (by omega)
  · by_cases cut : k<160
    · by_cases cut : k<128
      · exact table16447at96 (by omega) (by omega)
      · exact table16447at128 (by omega) (by omega)
    · by_cases cut : k<192
      · exact table16447at160 (by omega) (by omega)
      · exact table16447at192 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*224 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3684127) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have tabulated : ∀ k<224,∃w,OMA.Weight257FastRows.row 16447 k [] w := fun _ h => table16447 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<16447*224) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071at0 {k : ℕ} (lo : 0≤k) (hi : k<29) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,622,2,6,4,2,4,10,2,6]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071 {k : ℕ} (h : k<29) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  exact table131071at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*29 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3801058) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have tabulated : ∀ k<29,∃w,OMA.Weight257FastRows.row 131071 k [] w := fun _ h => table131071 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<131071*29) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223at0 {k : ℕ} (lo : 0≤k) (hi : k<17) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,15,2,6]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223 {k : ℕ} (h : k<17) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  exact table228223at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→228223≤d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*17 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3879790) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 228223)).trans (by decide +kernel)
  · have tabulated : ∀ k<17,∃w,OMA.Weight257FastRows.row 228223 k [] w := fun _ h => table228223 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<228223*17) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167at0 {k : ℕ} (lo : 0≤k) (hi : k<14) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,214,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167 {k : ℕ} (h : k<14) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  exact table263167at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*14 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3684337) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have tabulated : ∀ k<14,∃w,OMA.Weight257FastRows.row 263167 k [] w := fun _ h => table263167 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<263167*14) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287at0 {k : ℕ} (lo : 0≤k) (hi : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287 {k : ℕ} (h : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  exact table524287at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have tabulated : ∀ k<3,∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := fun _ h => table524287 h
    have small := OMA.Weight257FastRows.window h.r [1048573] hp edge least (by omega : p+1<524287*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391at0 {k : ℕ} (lo : 0≤k) (hi : k<7) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391 {k : ℕ} (h : k<7) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  exact table528391at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*7 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3698736) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have tabulated : ∀ k<7,∃w,OMA.Weight257FastRows.row 528391 k [] w := fun _ h => table528391 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<528391*7) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  exact table1048573at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4194291) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 1048573 k [] w := fun _ h => table1048573 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<1048573*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,7927,16447,131071,228223,263167,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step991 h hp edge least
      · exact step1783 h hp edge least
      · exact step7927 h hp edge least
      · exact step16447 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step263167 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow0

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783,8191,16447] [3,5,19,607,4111,7927]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(7,(5743157597/5000000000)),
  (31,(5166503619/5000000000)),
  (223,(5025262897/5000000000)),
  (991,(10010100761/10000000000)),
  (1783,(80045259/80000000)),
  (8191,(2000256619/2000000000)),
  (16447,(10000613021/10000000000)),
  (131071,(5000040651/5000000000)),
  (228223,(5000024411/5000000000)),
  (262111,(2000012447/2000000000)),
  (263167,(5000021503/5000000000)),
  (524221,(10000024083/10000000000)),
  (524287,(10000033617/10000000000)),
  (528391,(2500005983/2500000000)),
  (1048573,(10000014543/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad7927 {P} (h : H P) : 7927∉P := by
  exact h.lacks 7927 (by decide)
set_option maxRecDepth 20000 in
private theorem bad499 {P} (h : H P) : 499∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 20000 in
private theorem bad997 {P} (h : H P) : 997∉P := by
  intro hp
  exact (bad499 h) (h.r.child (c:=499) hp (by norm_num) (by decide) (by decide) (by decide))
set_option maxRecDepth 20000 in
private theorem bad1976053 {P} (h : H P) : 1976053∉P := by
  intro hp
  exact (bad997 h) (h.r.child (c:=997) hp (by norm_num) (by decide) (by decide) (by decide))
set_option maxRecDepth 20000 in
private theorem bad16381 {P} (h : H P) : 16381∉P := by
  intro hp
  have cap := h.strict ({7,31,223,991,1783,8191,16381,16447}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 991 (by decide))
    · exact (h.has 1783 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp
    · exact (h.has 16447 (by decide)))
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  have eq := h.r.same (c:=31) hp (h.has 991 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  have eq := h.r.same (c:=223) hp (h.has 1783 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,0,2,6,4,2,4,15,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[38,2,6,4,2,4,39,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,158,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,15,2,6,4,2,4,46,2,6,4,2,4,134,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[14,2,6,4,2,4,74,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,159,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,34,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at224 {k : ℕ} (lo : 224≤k) (hi : k<256) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[278,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,358,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at256 {k : ℕ} (lo : 256≤k) (hi : k<288) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=256) (ws:=[6,4,2,4,38,2,6,4,2,4,10,2,6,4,2,4,206,2,6,4,2,4,62,2,6,4,2,4,862,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at288 {k : ℕ} (lo : 288≤k) (hi : k<320) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=288) (ws:=[2,4,118,2,6,4,2,4,10,2,6,4,2,4,303,2,6,4,2,4,26,2,6,4,2,4,315,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at320 {k : ℕ} (lo : 320≤k) (hi : k<352) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=320) (ws:=[22,2,6,4,2,4,10,2,6,4,2,4,146,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,11,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at352 {k : ℕ} (lo : 352≤k) (hi : k<384) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=352) (ws:=[6,4,2,4,10,2,6,4,2,4,122,2,6,4,2,4,47,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at384 {k : ℕ} (lo : 384≤k) (hi : k<416) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=384) (ws:=[2,4,10,2,6,4,2,4,15,2,6,4,2,4,34,2,6,4,2,4,298,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at416 {k : ℕ} (lo : 416≤k) (hi : k<448) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=416) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,215,2,6,4,2,4,15,2,6,4,2,4,542,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at448 {k : ℕ} (lo : 448≤k) (hi : k<480) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=448) (ws:=[6,4,2,4,22,2,6,4,2,4,459,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at480 {k : ℕ} (lo : 480≤k) (hi : k<512) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=480) (ws:=[2,4,94,2,6,4,2,4,38,2,6,4,2,4,27,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at512 {k : ℕ} (lo : 512≤k) (hi : k<544) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=512) (ws:=[134,2,6,4,2,4,22,2,6,4,2,4,263,2,6,4,2,4,866,2,6,4,2,4,10,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at544 {k : ℕ} (lo : 544≤k) (hi : k<576) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=544) (ws:=[6,4,2,4,14,2,6,4,2,4,555,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at576 {k : ℕ} (lo : 576≤k) (hi : k<608) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=576) (ws:=[2,4,74,2,6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at608 {k : ℕ} (lo : 608≤k) (hi : k<640) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=608) (ws:=[922,2,6,4,2,4,166,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,23,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at640 {k : ℕ} (lo : 640≤k) (hi : k<672) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=640) (ws:=[6,4,2,4,58,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4,82,2,6,4,2,4,335,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at672 {k : ℕ} (lo : 672≤k) (hi : k<704) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=672) (ws:=[2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,1142,2,6,4,2,4,26,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at704 {k : ℕ} (lo : 704≤k) (hi : k<736) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=704) (ws:=[34,2,6,4,2,4,86,2,6,4,2,4,10,2,6,4,2,4,422,2,6,4,2,4,122,2,6,4,2,4,1546,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at736 {k : ℕ} (lo : 736≤k) (hi : k<768) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=736) (ws:=[6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,95,2,6,4,2,4,14,2,6,4,2,4,94,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at768 {k : ℕ} (lo : 768≤k) (hi : k<800) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=768) (ws:=[2,4,146,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,538,2,6,4,2,4,46,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at800 {k : ℕ} (lo : 800≤k) (hi : k<832) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=800) (ws:=[14,2,6,4,2,4,10,2,6,4,2,4,1514,2,6,4,2,4,58,2,6,4,2,4,386,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at832 {k : ℕ} (lo : 832≤k) (hi : k<864) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=832) (ws:=[6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,22,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at864 {k : ℕ} (lo : 864≤k) (hi : k<896) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=864) (ws:=[2,4,10,2,6,4,2,4,219,2,6,4,2,4,879,2,6,4,2,4,14,2,6,4,2,4,206,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at896 {k : ℕ} (lo : 896≤k) (hi : k<928) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=896) (ws:=[10,2,6,4,2,4,23,2,6,4,2,4,34,2,6,4,2,4,22,2,6,4,2,4,11,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at928 {k : ℕ} (lo : 928≤k) (hi : k<960) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=928) (ws:=[6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,38,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at960 {k : ℕ} (lo : 960≤k) (hi : k<992) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=960) (ws:=[2,4,27,2,6,4,2,4,14,2,6,4,2,4,975,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at992 {k : ℕ} (lo : 992≤k) (hi : k<1024) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=992) (ws:=[58,2,6,4,2,4,118,2,6,4,2,4,503,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,62,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1024 {k : ℕ} (lo : 1024≤k) (hi : k<1056) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1024) (ws:=[6,4,2,4,214,2,6,4,2,4,23,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1056 {k : ℕ} (lo : 1056≤k) (hi : k<1088) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1056) (ws:=[2,4,38,2,6,4,2,4,15,2,6,4,2,4,46,2,6,4,2,4,10,2,6,4,2,4,254,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1088 {k : ℕ} (lo : 1088≤k) (hi : k<1120) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1088) (ws:=[26,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,27,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1120 {k : ℕ} (lo : 1120≤k) (hi : k<1152) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1120) (ws:=[6,4,2,4,563,2,6,4,2,4,346,2,6,4,2,4,10,2,6,4,2,4,1143,2,6,4,2,4,15,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1152 {k : ℕ} (lo : 1152≤k) (hi : k<1184) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1152) (ws:=[2,4,82,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1184 {k : ℕ} (lo : 1184≤k) (hi : k<1216) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1184) (ws:=[75,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,1538,2,6,4,2,4,46,2,6,4,2,4,34,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1216 {k : ℕ} (lo : 1216≤k) (hi : k<1248) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1216) (ws:=[6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1874,2,6,4,2,4,1239,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1248 {k : ℕ} (lo : 1248≤k) (hi : k<1280) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1248) (ws:=[2,4,11,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,635,2,6,4,2,4,562,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1280 {k : ℕ} (lo : 1280≤k) (hi : k<1312) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1280) (ws:=[11,2,6,4,2,4,10,2,6,4,2,4,35,2,6,4,2,4,178,2,6,4,2,4,14,2,6,4,2,4,22,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1312 {k : ℕ} (lo : 1312≤k) (hi : k<1344) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1312) (ws:=[6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,94,2,6,4,2,4,1198,2,6,4,2,4,58,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1344 {k : ℕ} (lo : 1344≤k) (hi : k<1376) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1344) (ws:=[2,4,10,2,6,4,2,4,118,2,6,4,2,4,15,2,6,4,2,4,982,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1376 {k : ℕ} (lo : 1376≤k) (hi : k<1408) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1376) (ws:=[10,2,6,4,2,4,1383,2,6,4,2,4,14,2,6,4,2,4,62,2,6,4,2,4,26,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1408 {k : ℕ} (lo : 1408≤k) (hi : k<1440) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1408) (ws:=[6,4,2,4,394,2,6,4,2,4,34,2,6,4,2,4,179,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1440 {k : ℕ} (lo : 1440≤k) (hi : k<1472) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1440) (ws:=[2,4,22,2,6,4,2,4,502,2,6,4,2,4,1455,2,6,4,2,4,122,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1472 {k : ℕ} (lo : 1472≤k) (hi : k<1504) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1472) (ws:=[14,2,6,4,2,4,26,2,6,4,2,4,46,2,6,4,2,4,158,2,6,4,2,4,10,2,6,4,2,4,1503,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1504 {k : ℕ} (lo : 1504≤k) (hi : k<1536) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1504) (ws:=[6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4,718,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1536 {k : ℕ} (lo : 1536≤k) (hi : k<1568) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1536) (ws:=[2,4,142,2,6,4,2,4,387,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1568 {k : ℕ} (lo : 1568≤k) (hi : k<1600) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1568) (ws:=[15,2,6,4,2,4,22,2,6,4,2,4,62,2,6,4,2,4,10,2,6,4,2,4,399,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1600 {k : ℕ} (lo : 1600≤k) (hi : k<1632) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1600) (ws:=[6,4,2,4,803,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4,38,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1632 {k : ℕ} (lo : 1632≤k) (hi : k<1664) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1632) (ws:=[2,4,26,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1934,2,6,4,2,4,1659,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1664 {k : ℕ} (lo : 1664≤k) (hi : k<1696) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1664) (ws:=[27,2,6,4,2,4,214,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,15,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1696 {k : ℕ} (lo : 1696≤k) (hi : k<1728) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1696) (ws:=[6,4,2,4,566,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,134,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1728 {k : ℕ} (lo : 1728≤k) (hi : k<1760) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1728) (ws:=[2,4,1082,2,6,4,2,4,10,2,6,4,2,4,38,2,6,4,2,4,39,2,6,4,2,4,1762,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1760 {k : ℕ} (lo : 1760≤k) (hi : k<1792) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1760) (ws:=[46,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,554,2,6,4,2,4,447,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1792 {k : ℕ} (lo : 1792≤k) (hi : k<1824) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1792) (ws:=[6,4,2,4,10,2,6,4,2,4,202,2,6,4,2,4,14,2,6,4,2,4,1815,2,6,4,2,4,662,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1824 {k : ℕ} (lo : 1824≤k) (hi : k<1856) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1824) (ws:=[2,4,10,2,6,4,2,4,178,2,6,4,2,4,22,2,6,4,2,4,254,2,6,4,2,4,14,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1856 {k : ℕ} (lo : 1856≤k) (hi : k<1888) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1856) (ws:=[10,2,6,4,2,4,58,2,6,4,2,4,26,2,6,4,2,4,706,2,6,4,2,4,194,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1888 {k : ℕ} (lo : 1888≤k) (hi : k<1920) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1888) (ws:=[6,4,2,4,14,2,6,4,2,4,46,2,6,4,2,4,22,2,6,4,2,4,74,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1920 {k : ℕ} (lo : 1920≤k) (hi : k<1952) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1920) (ws:=[2,4,63,2,6,4,2,4,34,2,6,4,2,4,14,2,6,4,2,4,398,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1952 {k : ℕ} (lo : 1952≤k) (hi : k<1984) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1952) (ws:=[62,2,6,4,2,4,23,2,6,4,2,4,142,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4,386,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1984 {k : ℕ} (lo : 1984≤k) (hi : k<2016) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1984) (ws:=[6,4,2,4,422,2,6,4,2,4,0,2,6,4,2,4,86,2,6,4,2,4,10,2,6,4,2,4,914,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at2016 {k : ℕ} (lo : 2016≤k) (hi : k<2032) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=2016) (ws:=[2,4,14,2,6,4,2,4,26,2,6,4,2,4,34,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991 {k : ℕ} (h : k<2032) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  by_cases cut : k<1024
  · by_cases cut : k<512
    · by_cases cut : k<256
      · by_cases cut : k<128
        · by_cases cut : k<64
          · by_cases cut : k<32
            · exact table991at0 (by omega) (by omega)
            · exact table991at32 (by omega) (by omega)
          · by_cases cut : k<96
            · exact table991at64 (by omega) (by omega)
            · exact table991at96 (by omega) (by omega)
        · by_cases cut : k<192
          · by_cases cut : k<160
            · exact table991at128 (by omega) (by omega)
            · exact table991at160 (by omega) (by omega)
          · by_cases cut : k<224
            · exact table991at192 (by omega) (by omega)
            · exact table991at224 (by omega) (by omega)
      · by_cases cut : k<384
        · by_cases cut : k<320
          · by_cases cut : k<288
            · exact table991at256 (by omega) (by omega)
            · exact table991at288 (by omega) (by omega)
          · by_cases cut : k<352
            · exact table991at320 (by omega) (by omega)
            · exact table991at352 (by omega) (by omega)
        · by_cases cut : k<448
          · by_cases cut : k<416
            · exact table991at384 (by omega) (by omega)
            · exact table991at416 (by omega) (by omega)
          · by_cases cut : k<480
            · exact table991at448 (by omega) (by omega)
            · exact table991at480 (by omega) (by omega)
    · by_cases cut : k<768
      · by_cases cut : k<640
        · by_cases cut : k<576
          · by_cases cut : k<544
            · exact table991at512 (by omega) (by omega)
            · exact table991at544 (by omega) (by omega)
          · by_cases cut : k<608
            · exact table991at576 (by omega) (by omega)
            · exact table991at608 (by omega) (by omega)
        · by_cases cut : k<704
          · by_cases cut : k<672
            · exact table991at640 (by omega) (by omega)
            · exact table991at672 (by omega) (by omega)
          · by_cases cut : k<736
            · exact table991at704 (by omega) (by omega)
            · exact table991at736 (by omega) (by omega)
      · by_cases cut : k<896
        · by_cases cut : k<832
          · by_cases cut : k<800
            · exact table991at768 (by omega) (by omega)
            · exact table991at800 (by omega) (by omega)
          · by_cases cut : k<864
            · exact table991at832 (by omega) (by omega)
            · exact table991at864 (by omega) (by omega)
        · by_cases cut : k<960
          · by_cases cut : k<928
            · exact table991at896 (by omega) (by omega)
            · exact table991at928 (by omega) (by omega)
          · by_cases cut : k<992
            · exact table991at960 (by omega) (by omega)
            · exact table991at992 (by omega) (by omega)
  · by_cases cut : k<1536
    · by_cases cut : k<1280
      · by_cases cut : k<1152
        · by_cases cut : k<1088
          · by_cases cut : k<1056
            · exact table991at1024 (by omega) (by omega)
            · exact table991at1056 (by omega) (by omega)
          · by_cases cut : k<1120
            · exact table991at1088 (by omega) (by omega)
            · exact table991at1120 (by omega) (by omega)
        · by_cases cut : k<1216
          · by_cases cut : k<1184
            · exact table991at1152 (by omega) (by omega)
            · exact table991at1184 (by omega) (by omega)
          · by_cases cut : k<1248
            · exact table991at1216 (by omega) (by omega)
            · exact table991at1248 (by omega) (by omega)
      · by_cases cut : k<1408
        · by_cases cut : k<1344
          · by_cases cut : k<1312
            · exact table991at1280 (by omega) (by omega)
            · exact table991at1312 (by omega) (by omega)
          · by_cases cut : k<1376
            · exact table991at1344 (by omega) (by omega)
            · exact table991at1376 (by omega) (by omega)
        · by_cases cut : k<1472
          · by_cases cut : k<1440
            · exact table991at1408 (by omega) (by omega)
            · exact table991at1440 (by omega) (by omega)
          · by_cases cut : k<1504
            · exact table991at1472 (by omega) (by omega)
            · exact table991at1504 (by omega) (by omega)
    · by_cases cut : k<1792
      · by_cases cut : k<1664
        · by_cases cut : k<1600
          · by_cases cut : k<1568
            · exact table991at1536 (by omega) (by omega)
            · exact table991at1568 (by omega) (by omega)
          · by_cases cut : k<1632
            · exact table991at1600 (by omega) (by omega)
            · exact table991at1632 (by omega) (by omega)
        · by_cases cut : k<1728
          · by_cases cut : k<1696
            · exact table991at1664 (by omega) (by omega)
            · exact table991at1696 (by omega) (by omega)
          · by_cases cut : k<1760
            · exact table991at1728 (by omega) (by omega)
            · exact table991at1760 (by omega) (by omega)
      · by_cases cut : k<1920
        · by_cases cut : k<1856
          · by_cases cut : k<1824
            · exact table991at1792 (by omega) (by omega)
            · exact table991at1824 (by omega) (by omega)
          · by_cases cut : k<1888
            · exact table991at1856 (by omega) (by omega)
            · exact table991at1888 (by omega) (by omega)
        · by_cases cut : k<1984
          · by_cases cut : k<1952
            · exact table991at1920 (by omega) (by omega)
            · exact table991at1952 (by omega) (by omega)
          · by_cases cut : k<2016
            · exact table991at1984 (by omega) (by omega)
            · exact table991at2016 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  by_cases far : 991*2032 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2013711) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 991)).trans (by decide +kernel)
  · have tabulated : ∀ k<2032,∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := fun _ h => table991 h
    have small := OMA.Weight257FastRows.window h.r [7927,1976053] hp edge least (by omega : p+1<991*2032) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad7927 h) hp).elim
    · exact ((bad1976053 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,218,2,6,4,2,4,26,2,6,4,2,4,302,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,38,2,6,4,2,4,118,2,6,4,2,4,22,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,526,2,6,4,2,4,75,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,26,2,6,4,2,4,214,2,6,4,2,4,34,2,6,4,2,4,59,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[0,2,6,4,2,4,135,2,6,4,2,4,46,2,6,4,2,4,147,2,6,4,2,4,10,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,14,2,6,4,2,4,122,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,382,2,6,4,2,4,86,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at224 {k : ℕ} (lo : 224≤k) (hi : k<230) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[15,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783 {k : ℕ} (h : k<230) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  by_cases cut : k<128
  · by_cases cut : k<64
    · by_cases cut : k<32
      · exact table1783at0 (by omega) (by omega)
      · exact table1783at32 (by omega) (by omega)
    · by_cases cut : k<96
      · exact table1783at64 (by omega) (by omega)
      · exact table1783at96 (by omega) (by omega)
  · by_cases cut : k<192
    · by_cases cut : k<160
      · exact table1783at128 (by omega) (by omega)
      · exact table1783at160 (by omega) (by omega)
    · by_cases cut : k<224
      · exact table1783at192 (by omega) (by omega)
      · exact table1783at224 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*230 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=410089) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · have tabulated : ∀ k<230,∃w,OMA.Weight257FastRows.row 1783 k [228223] w := fun _ h => table1783 h
    have small := OMA.Weight257FastRows.window h.r [228223] hp edge least (by omega : p+1<1783*230) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381,262111] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0,2,6,4,2,4,14,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191at32 {k : ℕ} (lo : 32≤k) (hi : k<40) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381,262111] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[0,2,6,4,2,4,58,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191 {k : ℕ} (h : k<40) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381,262111] w := by
  by_cases cut : k<32
  · exact table8191at0 (by omega) (by omega)
  · exact table8191at32 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*40 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=327639) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · have tabulated : ∀ k<40,∃w,OMA.Weight257FastRows.row 8191 k [16381,262111] w := fun _ h => table8191 h
    have small := OMA.Weight257FastRows.window h.r [16381,262111] hp edge least (by omega : p+1<8191*40) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad16381 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,26,2,6,4,2,4,27,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[34,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,22,2,6,4,2,4,15,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,10,2,6,4,2,4,75,2,6,4,2,4,58,2,6,4,2,4,14,2,6,4,2,4,47,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,10,2,6,4,2,4,46,2,6,4,2,4,11,2,6,4,2,4,22,2,6,4,2,4,38,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[10,2,6,4,2,4,34,2,6,4,2,4,11,2,6,4,2,4,147,2,6,4,2,4,39,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,26,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,1678,2,6,4,2,4,334,2,6,4,2,4,207,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at224 {k : ℕ} (lo : 224≤k) (hi : k<243) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[74,2,6,4,2,4,142,2,6,4,2,4,34,2,6,4,2,4,46]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447 {k : ℕ} (h : k<243) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  by_cases cut : k<128
  · by_cases cut : k<64
    · by_cases cut : k<32
      · exact table16447at0 (by omega) (by omega)
      · exact table16447at32 (by omega) (by omega)
    · by_cases cut : k<96
      · exact table16447at64 (by omega) (by omega)
      · exact table16447at96 (by omega) (by omega)
  · by_cases cut : k<192
    · by_cases cut : k<160
      · exact table16447at128 (by omega) (by omega)
      · exact table16447at160 (by omega) (by omega)
    · by_cases cut : k<224
      · exact table16447at192 (by omega) (by omega)
      · exact table16447at224 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*243 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3996620) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have tabulated : ∀ k<243,∃w,OMA.Weight257FastRows.row 16447 k [] w := fun _ h => table16447 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<16447*243) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071at0 {k : ℕ} (lo : 0≤k) (hi : k<31) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,622,2,6,4,2,4,10,2,6,4,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071 {k : ℕ} (h : k<31) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  exact table131071at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*31 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4063200) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have tabulated : ∀ k<31,∃w,OMA.Weight257FastRows.row 131071 k [] w := fun _ h => table131071 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<131071*31) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223at0 {k : ℕ} (lo : 0≤k) (hi : k<18) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,15,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223 {k : ℕ} (h : k<18) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  exact table228223at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→228223≤d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*18 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4108013) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 228223)).trans (by decide +kernel)
  · have tabulated : ∀ k<18,∃w,OMA.Weight257FastRows.row 228223 k [] w := fun _ h => table228223 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<228223*18) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table262111at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 262111 k [524221] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table262111 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 262111 k [524221] w := by
  exact table262111at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step262111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 262111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→262111≤d) :
    A 262111*W tbl p ≤ W tbl 262111 := by
  by_cases far : 262111*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1048443) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 262111)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 262111 k [524221] w := fun _ h => table262111 h
    have small := OMA.Weight257FastRows.window h.r [524221] hp edge least (by omega : p+1<262111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167at0 {k : ℕ} (lo : 0≤k) (hi : k<16) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,214,2,6,4,2,4,10,2,6,4,2,4,15,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167 {k : ℕ} (h : k<16) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  exact table263167at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*16 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4210671) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have tabulated : ∀ k<16,∃w,OMA.Weight257FastRows.row 263167 k [] w := fun _ h => table263167 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<263167*16) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524221at0 {k : ℕ} (lo : 0≤k) (hi : k<8) :
    ∃w,OMA.Weight257FastRows.row 524221 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,34,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524221 {k : ℕ} (h : k<8) :
    ∃w,OMA.Weight257FastRows.row 524221 k [] w := by
  exact table524221at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524221≤d) :
    A 524221*W tbl p ≤ W tbl 524221 := by
  by_cases far : 524221*8 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4193767) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524221)).trans (by decide +kernel)
  · have tabulated : ∀ k<8,∃w,OMA.Weight257FastRows.row 524221 k [] w := fun _ h => table524221 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<524221*8) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287at0 {k : ℕ} (lo : 0≤k) (hi : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287 {k : ℕ} (h : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  exact table524287at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have tabulated : ∀ k<3,∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := fun _ h => table524287 h
    have small := OMA.Weight257FastRows.window h.r [1048573] hp edge least (by omega : p+1<524287*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391at0 {k : ℕ} (lo : 0≤k) (hi : k<8) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391 {k : ℕ} (h : k<8) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  exact table528391at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*8 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4227127) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have tabulated : ∀ k<8,∃w,OMA.Weight257FastRows.row 528391 k [] w := fun _ h => table528391 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<528391*8) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  exact table1048573at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4194291) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 1048573 k [] w := fun _ h => table1048573 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<1048573*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,8191,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,8191,16447,131071,228223,262111,263167,524221,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step991 h hp edge least
      · exact step1783 h hp edge least
      · exact step8191 h hp edge least
      · exact step16447 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step262111 h hp edge least
      · exact step263167 h hp edge least
      · exact step524221 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow1

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783,8191] [3,5,19,607,4111,7927,16447]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(7,(5743158167/5000000000)),
  (31,(10333008263/10000000000)),
  (223,(1256315849/1250000000)),
  (991,(5005050877/5000000000)),
  (1783,(39084603/39062500)),
  (8191,(10001837391/10000000000)),
  (16381,(10000616463/10000000000)),
  (131071,(5000041147/5000000000)),
  (228223,(2000009963/2000000000)),
  (263167,(5000021999/5000000000)),
  (524287,(1000003461/1000000000)),
  (528391,(400000997/400000000)),
  (1048573,(625000971/625000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad7927 {P} (h : H P) : 7927∉P := by
  exact h.lacks 7927 (by decide)
set_option maxRecDepth 20000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 20000 in
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  exact h.lacks 16447 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  have eq := h.r.same (c:=31) hp (h.has 991 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  have eq := h.r.same (c:=223) hp (h.has 1783 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,0,2,6,4,2,4,15,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[38,2,6,4,2,4,39,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,158,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,15,2,6,4,2,4,46,2,6,4,2,4,134,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[14,2,6,4,2,4,74,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,159,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,34,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at224 {k : ℕ} (lo : 224≤k) (hi : k<256) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[278,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,358,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at256 {k : ℕ} (lo : 256≤k) (hi : k<288) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=256) (ws:=[6,4,2,4,38,2,6,4,2,4,10,2,6,4,2,4,206,2,6,4,2,4,62,2,6,4,2,4,862,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at288 {k : ℕ} (lo : 288≤k) (hi : k<320) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=288) (ws:=[2,4,118,2,6,4,2,4,10,2,6,4,2,4,303,2,6,4,2,4,26,2,6,4,2,4,315,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at320 {k : ℕ} (lo : 320≤k) (hi : k<352) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=320) (ws:=[22,2,6,4,2,4,10,2,6,4,2,4,146,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,11,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at352 {k : ℕ} (lo : 352≤k) (hi : k<384) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=352) (ws:=[6,4,2,4,10,2,6,4,2,4,122,2,6,4,2,4,47,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at384 {k : ℕ} (lo : 384≤k) (hi : k<416) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=384) (ws:=[2,4,10,2,6,4,2,4,15,2,6,4,2,4,34,2,6,4,2,4,298,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at416 {k : ℕ} (lo : 416≤k) (hi : k<448) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=416) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,215,2,6,4,2,4,15,2,6,4,2,4,542,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at448 {k : ℕ} (lo : 448≤k) (hi : k<480) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=448) (ws:=[6,4,2,4,22,2,6,4,2,4,459,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at480 {k : ℕ} (lo : 480≤k) (hi : k<512) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=480) (ws:=[2,4,94,2,6,4,2,4,38,2,6,4,2,4,27,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at512 {k : ℕ} (lo : 512≤k) (hi : k<544) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=512) (ws:=[134,2,6,4,2,4,22,2,6,4,2,4,263,2,6,4,2,4,866,2,6,4,2,4,10,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at544 {k : ℕ} (lo : 544≤k) (hi : k<576) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=544) (ws:=[6,4,2,4,14,2,6,4,2,4,555,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at576 {k : ℕ} (lo : 576≤k) (hi : k<608) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=576) (ws:=[2,4,74,2,6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at608 {k : ℕ} (lo : 608≤k) (hi : k<640) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=608) (ws:=[922,2,6,4,2,4,166,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,23,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at640 {k : ℕ} (lo : 640≤k) (hi : k<672) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=640) (ws:=[6,4,2,4,58,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4,82,2,6,4,2,4,335,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at672 {k : ℕ} (lo : 672≤k) (hi : k<704) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=672) (ws:=[2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,1142,2,6,4,2,4,26,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at704 {k : ℕ} (lo : 704≤k) (hi : k<736) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=704) (ws:=[34,2,6,4,2,4,86,2,6,4,2,4,10,2,6,4,2,4,422,2,6,4,2,4,122,2,6,4,2,4,1546,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at736 {k : ℕ} (lo : 736≤k) (hi : k<768) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=736) (ws:=[6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,95,2,6,4,2,4,14,2,6,4,2,4,94,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at768 {k : ℕ} (lo : 768≤k) (hi : k<800) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=768) (ws:=[2,4,146,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,538,2,6,4,2,4,46,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at800 {k : ℕ} (lo : 800≤k) (hi : k<832) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=800) (ws:=[14,2,6,4,2,4,10,2,6,4,2,4,1514,2,6,4,2,4,58,2,6,4,2,4,386,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at832 {k : ℕ} (lo : 832≤k) (hi : k<864) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=832) (ws:=[6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,22,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at864 {k : ℕ} (lo : 864≤k) (hi : k<896) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=864) (ws:=[2,4,10,2,6,4,2,4,219,2,6,4,2,4,879,2,6,4,2,4,14,2,6,4,2,4,206,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at896 {k : ℕ} (lo : 896≤k) (hi : k<928) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=896) (ws:=[10,2,6,4,2,4,23,2,6,4,2,4,34,2,6,4,2,4,22,2,6,4,2,4,11,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at928 {k : ℕ} (lo : 928≤k) (hi : k<960) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=928) (ws:=[6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,38,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at960 {k : ℕ} (lo : 960≤k) (hi : k<992) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=960) (ws:=[2,4,27,2,6,4,2,4,14,2,6,4,2,4,975,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at992 {k : ℕ} (lo : 992≤k) (hi : k<1024) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=992) (ws:=[58,2,6,4,2,4,118,2,6,4,2,4,503,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,62,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1024 {k : ℕ} (lo : 1024≤k) (hi : k<1056) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1024) (ws:=[6,4,2,4,214,2,6,4,2,4,23,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1056 {k : ℕ} (lo : 1056≤k) (hi : k<1088) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1056) (ws:=[2,4,38,2,6,4,2,4,15,2,6,4,2,4,46,2,6,4,2,4,10,2,6,4,2,4,254,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1088 {k : ℕ} (lo : 1088≤k) (hi : k<1120) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1088) (ws:=[26,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,27,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1120 {k : ℕ} (lo : 1120≤k) (hi : k<1152) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1120) (ws:=[6,4,2,4,563,2,6,4,2,4,346,2,6,4,2,4,10,2,6,4,2,4,1143,2,6,4,2,4,15,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1152 {k : ℕ} (lo : 1152≤k) (hi : k<1184) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1152) (ws:=[2,4,82,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1184 {k : ℕ} (lo : 1184≤k) (hi : k<1216) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1184) (ws:=[75,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,1538,2,6,4,2,4,46,2,6,4,2,4,34,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1216 {k : ℕ} (lo : 1216≤k) (hi : k<1248) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1216) (ws:=[6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1874,2,6,4,2,4,1239,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1248 {k : ℕ} (lo : 1248≤k) (hi : k<1280) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1248) (ws:=[2,4,11,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,635,2,6,4,2,4,562,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1280 {k : ℕ} (lo : 1280≤k) (hi : k<1312) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1280) (ws:=[11,2,6,4,2,4,10,2,6,4,2,4,35,2,6,4,2,4,178,2,6,4,2,4,14,2,6,4,2,4,22,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1312 {k : ℕ} (lo : 1312≤k) (hi : k<1344) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1312) (ws:=[6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,94,2,6,4,2,4,1198,2,6,4,2,4,58,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1344 {k : ℕ} (lo : 1344≤k) (hi : k<1376) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1344) (ws:=[2,4,10,2,6,4,2,4,118,2,6,4,2,4,15,2,6,4,2,4,982,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1376 {k : ℕ} (lo : 1376≤k) (hi : k<1408) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1376) (ws:=[10,2,6,4,2,4,1383,2,6,4,2,4,14,2,6,4,2,4,62,2,6,4,2,4,26,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1408 {k : ℕ} (lo : 1408≤k) (hi : k<1440) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1408) (ws:=[6,4,2,4,394,2,6,4,2,4,34,2,6,4,2,4,179,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1440 {k : ℕ} (lo : 1440≤k) (hi : k<1472) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1440) (ws:=[2,4,22,2,6,4,2,4,502,2,6,4,2,4,1455,2,6,4,2,4,122,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1472 {k : ℕ} (lo : 1472≤k) (hi : k<1504) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1472) (ws:=[14,2,6,4,2,4,26,2,6,4,2,4,46,2,6,4,2,4,158,2,6,4,2,4,10,2,6,4,2,4,1503,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1504 {k : ℕ} (lo : 1504≤k) (hi : k<1536) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1504) (ws:=[6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4,718,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1536 {k : ℕ} (lo : 1536≤k) (hi : k<1568) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1536) (ws:=[2,4,142,2,6,4,2,4,387,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1568 {k : ℕ} (lo : 1568≤k) (hi : k<1600) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1568) (ws:=[15,2,6,4,2,4,22,2,6,4,2,4,62,2,6,4,2,4,10,2,6,4,2,4,399,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1600 {k : ℕ} (lo : 1600≤k) (hi : k<1632) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1600) (ws:=[6,4,2,4,803,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4,38,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1632 {k : ℕ} (lo : 1632≤k) (hi : k<1664) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1632) (ws:=[2,4,26,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1934,2,6,4,2,4,1659,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1664 {k : ℕ} (lo : 1664≤k) (hi : k<1696) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1664) (ws:=[27,2,6,4,2,4,214,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,15,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1696 {k : ℕ} (lo : 1696≤k) (hi : k<1728) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1696) (ws:=[6,4,2,4,566,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,134,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1728 {k : ℕ} (lo : 1728≤k) (hi : k<1760) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1728) (ws:=[2,4,1082,2,6,4,2,4,10,2,6,4,2,4,38,2,6,4,2,4,39,2,6,4,2,4,1762,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1760 {k : ℕ} (lo : 1760≤k) (hi : k<1792) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1760) (ws:=[46,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,554,2,6,4,2,4,447,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1792 {k : ℕ} (lo : 1792≤k) (hi : k<1824) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1792) (ws:=[6,4,2,4,10,2,6,4,2,4,202,2,6,4,2,4,14,2,6,4,2,4,1815,2,6,4,2,4,662,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1824 {k : ℕ} (lo : 1824≤k) (hi : k<1848) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1824) (ws:=[2,4,10,2,6,4,2,4,178,2,6,4,2,4,22,2,6,4,2,4,254,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991 {k : ℕ} (h : k<1848) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  by_cases cut : k<928
  · by_cases cut : k<448
    · by_cases cut : k<224
      · by_cases cut : k<96
        · by_cases cut : k<32
          · exact table991at0 (by omega) (by omega)
          · by_cases cut : k<64
            · exact table991at32 (by omega) (by omega)
            · exact table991at64 (by omega) (by omega)
        · by_cases cut : k<160
          · by_cases cut : k<128
            · exact table991at96 (by omega) (by omega)
            · exact table991at128 (by omega) (by omega)
          · by_cases cut : k<192
            · exact table991at160 (by omega) (by omega)
            · exact table991at192 (by omega) (by omega)
      · by_cases cut : k<320
        · by_cases cut : k<256
          · exact table991at224 (by omega) (by omega)
          · by_cases cut : k<288
            · exact table991at256 (by omega) (by omega)
            · exact table991at288 (by omega) (by omega)
        · by_cases cut : k<384
          · by_cases cut : k<352
            · exact table991at320 (by omega) (by omega)
            · exact table991at352 (by omega) (by omega)
          · by_cases cut : k<416
            · exact table991at384 (by omega) (by omega)
            · exact table991at416 (by omega) (by omega)
    · by_cases cut : k<672
      · by_cases cut : k<544
        · by_cases cut : k<480
          · exact table991at448 (by omega) (by omega)
          · by_cases cut : k<512
            · exact table991at480 (by omega) (by omega)
            · exact table991at512 (by omega) (by omega)
        · by_cases cut : k<608
          · by_cases cut : k<576
            · exact table991at544 (by omega) (by omega)
            · exact table991at576 (by omega) (by omega)
          · by_cases cut : k<640
            · exact table991at608 (by omega) (by omega)
            · exact table991at640 (by omega) (by omega)
      · by_cases cut : k<800
        · by_cases cut : k<736
          · by_cases cut : k<704
            · exact table991at672 (by omega) (by omega)
            · exact table991at704 (by omega) (by omega)
          · by_cases cut : k<768
            · exact table991at736 (by omega) (by omega)
            · exact table991at768 (by omega) (by omega)
        · by_cases cut : k<864
          · by_cases cut : k<832
            · exact table991at800 (by omega) (by omega)
            · exact table991at832 (by omega) (by omega)
          · by_cases cut : k<896
            · exact table991at864 (by omega) (by omega)
            · exact table991at896 (by omega) (by omega)
  · by_cases cut : k<1376
    · by_cases cut : k<1152
      · by_cases cut : k<1024
        · by_cases cut : k<960
          · exact table991at928 (by omega) (by omega)
          · by_cases cut : k<992
            · exact table991at960 (by omega) (by omega)
            · exact table991at992 (by omega) (by omega)
        · by_cases cut : k<1088
          · by_cases cut : k<1056
            · exact table991at1024 (by omega) (by omega)
            · exact table991at1056 (by omega) (by omega)
          · by_cases cut : k<1120
            · exact table991at1088 (by omega) (by omega)
            · exact table991at1120 (by omega) (by omega)
      · by_cases cut : k<1248
        · by_cases cut : k<1184
          · exact table991at1152 (by omega) (by omega)
          · by_cases cut : k<1216
            · exact table991at1184 (by omega) (by omega)
            · exact table991at1216 (by omega) (by omega)
        · by_cases cut : k<1312
          · by_cases cut : k<1280
            · exact table991at1248 (by omega) (by omega)
            · exact table991at1280 (by omega) (by omega)
          · by_cases cut : k<1344
            · exact table991at1312 (by omega) (by omega)
            · exact table991at1344 (by omega) (by omega)
    · by_cases cut : k<1600
      · by_cases cut : k<1472
        · by_cases cut : k<1408
          · exact table991at1376 (by omega) (by omega)
          · by_cases cut : k<1440
            · exact table991at1408 (by omega) (by omega)
            · exact table991at1440 (by omega) (by omega)
        · by_cases cut : k<1536
          · by_cases cut : k<1504
            · exact table991at1472 (by omega) (by omega)
            · exact table991at1504 (by omega) (by omega)
          · by_cases cut : k<1568
            · exact table991at1536 (by omega) (by omega)
            · exact table991at1568 (by omega) (by omega)
      · by_cases cut : k<1728
        · by_cases cut : k<1664
          · by_cases cut : k<1632
            · exact table991at1600 (by omega) (by omega)
            · exact table991at1632 (by omega) (by omega)
          · by_cases cut : k<1696
            · exact table991at1664 (by omega) (by omega)
            · exact table991at1696 (by omega) (by omega)
        · by_cases cut : k<1792
          · by_cases cut : k<1760
            · exact table991at1728 (by omega) (by omega)
            · exact table991at1760 (by omega) (by omega)
          · by_cases cut : k<1824
            · exact table991at1792 (by omega) (by omega)
            · exact table991at1824 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  by_cases far : 991*1848 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1831367) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 991)).trans (by decide +kernel)
  · have tabulated : ∀ k<1848,∃w,OMA.Weight257FastRows.row 991 k [7927] w := fun _ h => table991 h
    have small := OMA.Weight257FastRows.window h.r [7927] hp edge least (by omega : p+1<991*1848) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad7927 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,218,2,6,4,2,4,26,2,6,4,2,4,302,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,38,2,6,4,2,4,118,2,6,4,2,4,22,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,526,2,6,4,2,4,75,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,26,2,6,4,2,4,214,2,6,4,2,4,34,2,6,4,2,4,59,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[0,2,6,4,2,4,135,2,6,4,2,4,46,2,6,4,2,4,147,2,6,4,2,4,10,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,14,2,6,4,2,4,122,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,382,2,6,4,2,4,86,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at224 {k : ℕ} (lo : 224≤k) (hi : k<226) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[15,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783 {k : ℕ} (h : k<226) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  by_cases cut : k<128
  · by_cases cut : k<64
    · by_cases cut : k<32
      · exact table1783at0 (by omega) (by omega)
      · exact table1783at32 (by omega) (by omega)
    · by_cases cut : k<96
      · exact table1783at64 (by omega) (by omega)
      · exact table1783at96 (by omega) (by omega)
  · by_cases cut : k<192
    · by_cases cut : k<160
      · exact table1783at128 (by omega) (by omega)
      · exact table1783at160 (by omega) (by omega)
    · by_cases cut : k<224
      · exact table1783at192 (by omega) (by omega)
      · exact table1783at224 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*226 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=402957) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · have tabulated : ∀ k<226,∃w,OMA.Weight257FastRows.row 1783 k [228223] w := fun _ h => table1783 h
    have small := OMA.Weight257FastRows.window h.r [228223] hp edge least (by omega : p+1<1783*226) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381] w := by
  exact table8191at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=32763) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 8191 k [16381] w := fun _ h => table8191 h
    have small := OMA.Weight257FastRows.window h.r [16381] hp edge least (by omega : p+1<8191*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,362,2,6,4,2,4,14,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[38,2,6,4,2,4,39,2,6,4,2,4,23,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1366,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,146,2,6,4,2,4,62,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,122,2,6,4,2,4,1018,2,6,4,2,4,82,2,6,4,2,4,10,2,6,4,2,4,74,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[466,2,6,4,2,4,14,2,6,4,2,4,1966,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,626,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,95,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at192 {k : ℕ} (lo : 192≤k) (hi : k<204) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,195,2,6,4,2,4,11,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381 {k : ℕ} (h : k<204) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  by_cases cut : k<96
  · by_cases cut : k<32
    · exact table16381at0 (by omega) (by omega)
    · by_cases cut : k<64
      · exact table16381at32 (by omega) (by omega)
      · exact table16381at64 (by omega) (by omega)
  · by_cases cut : k<160
    · by_cases cut : k<128
      · exact table16381at96 (by omega) (by omega)
      · exact table16381at128 (by omega) (by omega)
    · by_cases cut : k<192
      · exact table16381at160 (by omega) (by omega)
      · exact table16381at192 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16381∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16381≤d) :
    A 16381*W tbl p ≤ W tbl 16381 := by
  by_cases far : 16381*204 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3341723) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16381)).trans (by decide +kernel)
  · have tabulated : ∀ k<204,∃w,OMA.Weight257FastRows.row 16381 k [] w := fun _ h => table16381 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<16381*204) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071at0 {k : ℕ} (lo : 0≤k) (hi : k<26) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,622,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071 {k : ℕ} (h : k<26) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  exact table131071at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*26 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3407845) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have tabulated : ∀ k<26,∃w,OMA.Weight257FastRows.row 131071 k [] w := fun _ h => table131071 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<131071*26) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223at0 {k : ℕ} (lo : 0≤k) (hi : k<15) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,15]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223 {k : ℕ} (h : k<15) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  exact table228223at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→228223≤d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*15 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3423344) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 228223)).trans (by decide +kernel)
  · have tabulated : ∀ k<15,∃w,OMA.Weight257FastRows.row 228223 k [] w := fun _ h => table228223 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<228223*15) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167at0 {k : ℕ} (lo : 0≤k) (hi : k<13) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,214,2,6,4,2,4,10,2,6,4,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167 {k : ℕ} (h : k<13) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  exact table263167at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*13 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3421170) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have tabulated : ∀ k<13,∃w,OMA.Weight257FastRows.row 263167 k [] w := fun _ h => table263167 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<263167*13) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287at0 {k : ℕ} (lo : 0≤k) (hi : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287 {k : ℕ} (h : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  exact table524287at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have tabulated : ∀ k<3,∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := fun _ h => table524287 h
    have small := OMA.Weight257FastRows.window h.r [1048573] hp edge least (by omega : p+1<524287*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391at0 {k : ℕ} (lo : 0≤k) (hi : k<7) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391 {k : ℕ} (h : k<7) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  exact table528391at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*7 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3698736) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have tabulated : ∀ k<7,∃w,OMA.Weight257FastRows.row 528391 k [] w := fun _ h => table528391 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<528391*7) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  exact table1048573at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4194291) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 1048573 k [] w := fun _ h => table1048573 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<1048573*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,8191,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,8191,16381,131071,228223,263167,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step991 h hp edge least
      · exact step1783 h hp edge least
      · exact step8191 h hp edge least
      · exact step16381 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step263167 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · decide +kernel
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow2

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783] [3,5,19,607,4111,7927,8191]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(7,(11486339753/10000000000)),
  (31,(10333029331/10000000000)),
  (223,(10050547283/10000000000)),
  (991,(2502530541/2500000000)),
  (1783,(625354923/625000000)),
  (16447,(10000634403/10000000000)),
  (131071,(10000102683/10000000000)),
  (228223,(10000070203/10000000000)),
  (263167,(10000064387/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad7927 {P} (h : H P) : 7927∉P := by
  exact h.lacks 7927 (by decide)
set_option maxRecDepth 20000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 20000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  exact h.lacks 8191 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  have eq := h.r.same (c:=31) hp (h.has 991 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  have eq := h.r.same (c:=223) hp (h.has 1783 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,0,2,6,4,2,4,15,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[38,2,6,4,2,4,39,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,158,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,15,2,6,4,2,4,46,2,6,4,2,4,134,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[14,2,6,4,2,4,74,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,159,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,34,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at224 {k : ℕ} (lo : 224≤k) (hi : k<256) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[278,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,358,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at256 {k : ℕ} (lo : 256≤k) (hi : k<288) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=256) (ws:=[6,4,2,4,38,2,6,4,2,4,10,2,6,4,2,4,206,2,6,4,2,4,62,2,6,4,2,4,862,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at288 {k : ℕ} (lo : 288≤k) (hi : k<320) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=288) (ws:=[2,4,118,2,6,4,2,4,10,2,6,4,2,4,303,2,6,4,2,4,26,2,6,4,2,4,315,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at320 {k : ℕ} (lo : 320≤k) (hi : k<352) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=320) (ws:=[22,2,6,4,2,4,10,2,6,4,2,4,146,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,11,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at352 {k : ℕ} (lo : 352≤k) (hi : k<384) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=352) (ws:=[6,4,2,4,10,2,6,4,2,4,122,2,6,4,2,4,47,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at384 {k : ℕ} (lo : 384≤k) (hi : k<416) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=384) (ws:=[2,4,10,2,6,4,2,4,15,2,6,4,2,4,34,2,6,4,2,4,298,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at416 {k : ℕ} (lo : 416≤k) (hi : k<448) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=416) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,215,2,6,4,2,4,15,2,6,4,2,4,542,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at448 {k : ℕ} (lo : 448≤k) (hi : k<480) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=448) (ws:=[6,4,2,4,22,2,6,4,2,4,459,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at480 {k : ℕ} (lo : 480≤k) (hi : k<512) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=480) (ws:=[2,4,94,2,6,4,2,4,38,2,6,4,2,4,27,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at512 {k : ℕ} (lo : 512≤k) (hi : k<544) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=512) (ws:=[134,2,6,4,2,4,22,2,6,4,2,4,263,2,6,4,2,4,866,2,6,4,2,4,10,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at544 {k : ℕ} (lo : 544≤k) (hi : k<576) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=544) (ws:=[6,4,2,4,14,2,6,4,2,4,555,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at576 {k : ℕ} (lo : 576≤k) (hi : k<608) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=576) (ws:=[2,4,74,2,6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at608 {k : ℕ} (lo : 608≤k) (hi : k<640) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=608) (ws:=[922,2,6,4,2,4,166,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,23,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at640 {k : ℕ} (lo : 640≤k) (hi : k<645) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=640) (ws:=[6,4,2,4,58]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991 {k : ℕ} (h : k<645) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  by_cases cut : k<320
  · by_cases cut : k<160
    · by_cases cut : k<64
      · by_cases cut : k<32
        · exact table991at0 (by omega) (by omega)
        · exact table991at32 (by omega) (by omega)
      · by_cases cut : k<96
        · exact table991at64 (by omega) (by omega)
        · by_cases cut : k<128
          · exact table991at96 (by omega) (by omega)
          · exact table991at128 (by omega) (by omega)
    · by_cases cut : k<224
      · by_cases cut : k<192
        · exact table991at160 (by omega) (by omega)
        · exact table991at192 (by omega) (by omega)
      · by_cases cut : k<256
        · exact table991at224 (by omega) (by omega)
        · by_cases cut : k<288
          · exact table991at256 (by omega) (by omega)
          · exact table991at288 (by omega) (by omega)
  · by_cases cut : k<480
    · by_cases cut : k<384
      · by_cases cut : k<352
        · exact table991at320 (by omega) (by omega)
        · exact table991at352 (by omega) (by omega)
      · by_cases cut : k<416
        · exact table991at384 (by omega) (by omega)
        · by_cases cut : k<448
          · exact table991at416 (by omega) (by omega)
          · exact table991at448 (by omega) (by omega)
    · by_cases cut : k<576
      · by_cases cut : k<512
        · exact table991at480 (by omega) (by omega)
        · by_cases cut : k<544
          · exact table991at512 (by omega) (by omega)
          · exact table991at544 (by omega) (by omega)
      · by_cases cut : k<608
        · exact table991at576 (by omega) (by omega)
        · by_cases cut : k<640
          · exact table991at608 (by omega) (by omega)
          · exact table991at640 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  by_cases far : 991*645 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=639194) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 991)).trans (by decide +kernel)
  · have tabulated : ∀ k<645,∃w,OMA.Weight257FastRows.row 991 k [7927] w := fun _ h => table991 h
    have small := OMA.Weight257FastRows.window h.r [7927] hp edge least (by omega : p+1<991*645) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad7927 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,218,2,6,4,2,4,26,2,6,4,2,4,302,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,38,2,6,4,2,4,118,2,6,4,2,4,22,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,526,2,6,4,2,4,75,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,26,2,6,4,2,4,214,2,6,4,2,4,34,2,6,4,2,4,59,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[0,2,6,4,2,4,135,2,6,4,2,4,46,2,6,4,2,4,147,2,6,4,2,4,10,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783 {k : ℕ} (h : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  by_cases cut : k<64
  · by_cases cut : k<32
    · exact table1783at0 (by omega) (by omega)
    · exact table1783at32 (by omega) (by omega)
  · by_cases cut : k<96
    · exact table1783at64 (by omega) (by omega)
    · by_cases cut : k<128
      · exact table1783at96 (by omega) (by omega)
      · exact table1783at128 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*160 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=285279) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · have tabulated : ∀ k<160,∃w,OMA.Weight257FastRows.row 1783 k [228223] w := fun _ h => table1783 h
    have small := OMA.Weight257FastRows.window h.r [228223] hp edge least (by omega : p+1<1783*160) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,26,2,6,4,2,4,27,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at32 {k : ℕ} (lo : 32≤k) (hi : k<47) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[34,2,6,4,2,4,10,2,6,4,2,4,14,2,6]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447 {k : ℕ} (h : k<47) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  by_cases cut : k<32
  · exact table16447at0 (by omega) (by omega)
  · exact table16447at32 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*47 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=773008) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have tabulated : ∀ k<47,∃w,OMA.Weight257FastRows.row 16447 k [] w := fun _ h => table16447 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<16447*47) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071at0 {k : ℕ} (lo : 0≤k) (hi : k<6) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071 {k : ℕ} (h : k<6) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  exact table131071at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=786425) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have tabulated : ∀ k<6,∃w,OMA.Weight257FastRows.row 131071 k [] w := fun _ h => table131071 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<131071*6) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  exact table228223at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→228223≤d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=912891) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 228223)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 228223 k [] w := fun _ h => table228223 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<228223*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167at0 {k : ℕ} (lo : 0≤k) (hi : k<3) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,214]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167 {k : ℕ} (h : k<3) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  exact table263167at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=789500) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have tabulated : ∀ k<3,∃w,OMA.Weight257FastRows.row 263167 k [] w := fun _ h => table263167 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<263167*3) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,16447,131071,228223,263167] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step991 h hp edge least
      · exact step1783 h hp edge least
      · exact step16447 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step263167 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow3

/- The dyadic source at weight 44 cannot reach its required abundancy.
The four independently checked forest bounds split on 7927, 8191 and
16447 and count large dyadic and mixed roots through the uniform tail. -/
namespace OMA.Weight257No44
open Finset Weight257Strong Weight257Bands Weight257SmallCases Weight257SourceCap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

/- The numeric target comes directly from the two integer balance equations. -/
set_option maxRecDepth 8192 in
theorem reject_source {a e i i' j' : ℕ} {X Y : Finset ℕ}
    (s : Sources a e i 44 i' j' X Y) (r : Rules (X∪Y))
    (pr : ∀p∈X,p.Prime ∧ p≠2) (ha : 32≤a)
    (set : fixed∩X={7,31,223}) (no607 : 607∉X∪Y) (m991 : 991∈X) (p1783 : 1783∈X∪Y) : False := by
  have inP {p : ℕ} (hp : p∈X) : p∈X∪Y := mem_union_left _ hp
  have rx : Rules X := {
    prime := s.xp
    outside := fun h => r.outside (inP h)
    child := fun {p c} hp => child s.xp s.left hp
    same := fun {p q c} hp hq => r.same (inP hp) (inP hq)
    square := fun {p c} hp => r.square (inP hp)
    three := fun {p} hp => r.three (inP hp)
    light := fun S hS => r.light S (fun _ h => inP (hS h)) }
  have log : (257^44:ℕ).log2=352 := by decide +kernel
  obtain ⟨order,exp,_⟩ := dyadic_index (fun p h => (s.xp p h).pos) (fun p h => (s.yp p h).pos)
    s.left s.right s.two s.odd
  rw [log] at order exp
  have powers : i+353=a+1 := by omega
  have bal : (2^a+1)*2^353*(∏p∈X,(p+1))=2^(a+1)*257^44*(∏p∈X,p) := calc
    _ = ((2^a+1)*(∏p∈X,(p+1)))*2^353 := by ring
    _ = (2^i*2^353)*257^44*(∏p∈X,p) := by rw [s.left]; ring
    _ = _ := by rw [←pow_add,powers]
  have target : weight 44=(257^44/2^352:ℚ) := by decide +kernel
  have strict (S : Finset ℕ) (sub : S⊆X) : (∏p∈S,A p)<(257^44/2^352:ℚ) := by
    have eq : (∏p∈S,A p)=mass S := by
      apply prod_congr rfl
      intro p hp
      have pos : (0:ℚ)<p := by exact_mod_cast (s.xp _ (sub hp)).pos
      unfold A quota
      field_simp
    rw [eq,←target]
    exact (source_caps s).1 S sub
  have good {p : ℕ} (hp : p∈({7,31,223}:Finset ℕ)) : p∈X := by
    rw [←set] at hp
    exact (mem_inter.mp hp).2
  have bad {p : ℕ} (pf : p∈fixed) (hp : p∉({7,31,223}:Finset ℕ)) : p∉X := by
    rw [←set] at hp
    exact fun h => hp (mem_inter.mpr ⟨pf,h⟩)
  have m7 := good (p:=7) (by decide)
  have m31 := good (p:=31) (by decide)
  have m223 := good (p:=223) (by decide)
  have n3 := bad (p:=3) (by decide) (by decide)
  have n5 := bad (p:=5) (by decide) (by decide)
  have n19 := bad (p:=19) (by decide) (by decide)
  have n607 (h : 607∈X) := no607 (inP h)
  have m1783 : 1783∈X := (same_side s p1783 (c:=223) (by decide) (by decide)
    (by decide) (by decide)).mpr m223
  have n4111 (h : 4111∈X) : False := by
    have b := strict {7,31,223,991,1783,4111} (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
    exact (not_le_of_gt b) (by decide +kernel)
  by_cases m7927 : 7927∈X
  · apply Weight257ColorRow0.reject (P:=X) ?_ pr ha bal
    refine ⟨⟨rx,?_,?_⟩,strict⟩
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
  · by_cases m8191 : 8191∈X
    · by_cases m16447 : 16447∈X
      · apply Weight257ColorRow1.reject (P:=X) ?_ pr ha bal
        refine ⟨⟨rx,?_,?_⟩,strict⟩
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · apply Weight257ColorRow2.reject (P:=X) ?_ pr ha bal
        refine ⟨⟨rx,?_,?_⟩,strict⟩
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · apply Weight257ColorRow3.reject (P:=X) ?_ pr ha bal
      refine ⟨⟨rx,?_,?_⟩,strict⟩
      · intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

/- The union balance supplies 1783 from its already checked forest
certificate. Only source data and the 607/991 disjunction are needed. -/
set_option maxRecDepth 8192 in
theorem no_44 {a e i i' j' : ℕ} {X Y : Finset ℕ}
    (s : Sources a e i 44 i' j' X Y) (prime : ∀p∈X∪Y,p.Prime ∧ p≠2)
    (no257 : 257∉X∪Y) (ha : 32≤a) (he : 32≤e)
    (extra : 607∈X∪Y ∨ 991∈X∪Y)
    (full : (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p)) : False := by
  obtain ⟨_,set,no607,m991⟩ := only_44 s (by decide) extra
  have r := buildRules prime no257 (s.supp (by decide : 5∈fixed)) full
  have m1783 : 1783∈X∪Y := by
    by_contra no
    apply OMA.Weight257Branch11.reject (P:=X∪Y) ?_ prime ha he full
    refine ⟨r,?_,?_⟩
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact mem_union_left _ m991 | exact s.supp (by decide)
    · simpa using no
  exact reject_source s r (fun p hp => prime p (mem_union_left _ hp)) ha set no607 m991 m1783

end OMA.Weight257No44

/- Removing the known simple primes in the repeated-257 branch.
All equalities are identities of natural numbers. The only known-prime
input is the inclusion of {3,5,7,19,31,223} in the simple support. -/

namespace OMA.Weight257Residual
open Finset Weight257Bands

def coefficients : Finset (ℕ × ℕ) :=
  {(0,1),(5,19),(8,223),(5,31),(13,19*223),(10,19*31),(13,223*31),(18,131347)}

private theorem fixed_ratio :
    131347*(∏p∈fixed,(p+1))=2^18*(∏p∈fixed,p) := by decide +kernel

private theorem finite_ratios : ∀ A : {S : Finset ℕ // S∈fixed.powerset},
    Blocks A.val → ∃ w∈coefficients,
      w.2*(∏p∈A.val,(p+1))=2^w.1*(∏p∈A.val,p) := by decide +kernel

private theorem clear {A P : Finset ℕ} (sub : A⊆P) {u v : ℕ}
    (coeff : v*(∏p∈A,(p+1))=2^u*(∏p∈A,p)) :
    (2^u*(∏p∈P\A,(p+1)))*(∏p∈A,p)=v*(∏p∈P,(p+1)) := by
  rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub]
  calc
    _ = (2^u*(∏p∈A,p))*(∏p∈P\A,(p+1)) := by ring
    _ = (v*(∏p∈A,(p+1)))*(∏p∈P\A,(p+1)) := by rw [coeff]
    _ = _ := by ring

/-- Cancel any subcollection with known numerator/denominator ratio. -/
theorem strip {A P : Finset ℕ} {N D u v : ℕ} (sub : A⊆P)
    (positive : ∀p∈A,0<p)
    (bal : N*(∏p∈P,(p+1))=D*(∏p∈P,p))
    (coeff : v*(∏p∈A,(p+1))=2^u*(∏p∈A,p)) :
    N*2^u*(∏p∈P\A,(p+1))=D*v*(∏p∈P\A,p) := by
  apply Nat.eq_of_mul_eq_mul_right (prod_pos positive)
  calc
    _ = N*((2^u*(∏p∈P\A,(p+1)))*(∏p∈A,p)) := by ring
    _ = v*(N*(∏p∈P,(p+1))) := by rw [clear sub coeff]; ring
    _ = v*(D*(∏p∈P,p)) := by rw [bal]
    _ = _ := by rw [← prod_sdiff (f:=fun p : ℕ => p) sub]; ring

/-- The known six-prime factor leaves numerator 2^18 and denominator 131347. -/
theorem global_residual {a e : ℕ} {P : Finset ℕ} (support : fixed⊆P)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    (2^a+1)*(257^e+1)*2^18*(∏p∈P\fixed,(p+1)) =
      2^(a+1)*257^e*131347*(∏p∈P\fixed,p) := by
  have hp : ∀p∈fixed,0<p := by decide +kernel
  exact strip support hp global fixed_ratio

private theorem erase_fixed (X : Finset ℕ) : X\(fixed∩X)=X\fixed := by
  ext p
  simp only [mem_sdiff,mem_inter]
  tauto

/-- Removing the fixed primes preserves the 257-adic budget exactly. -/
theorem same_valuation (X : Finset ℕ) :
    (∑p∈X,(p+1).factorization 257)=∑p∈X\fixed,(p+1).factorization 257 := by
  let A := fixed∩X
  have sub : A⊆X := inter_subset_right
  have each : ∀ p∈fixed, (p+1).factorization 257=0 := by decide +kernel
  have zero : (∑p∈A,(p+1).factorization 257)=0 :=
    sum_eq_zero fun p hp => each p (mem_inter.mp hp).1
  have split := sum_sdiff sub (f:=fun p : ℕ => (p+1).factorization 257)
  rw [zero,add_zero] at split
  simpa only [A,erase_fixed] using split.symm

/-- The first source has eight possible reduced coefficients, according to
which three blocks it contains. -/
theorem source_residual {a i j : ℕ} {X : Finset ℕ}
    (source : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (groups : Blocks (fixed∩X)) :
    ∃ w∈coefficients,
      (2^a+1)*2^w.1*(∏p∈X\fixed,(p+1))=2^i*257^j*w.2*(∏p∈X\fixed,p) := by
  let A := fixed∩X
  have af : A⊆fixed := inter_subset_left
  have ax : A⊆X := inter_subset_right
  obtain ⟨w,mem,equ⟩ := finite_ratios ⟨A,mem_powerset.mpr af⟩ groups
  have hp : ∀p∈fixed,0<p := by decide +kernel
  have res := strip ax (fun p h => hp p (af h)) source equ
  exact ⟨w,mem,by simpa only [A,erase_fixed] using res⟩

/-- Positivity of both source corrections puts the product of shifted
primes strictly below twice the product of the primes. -/
theorem below_two {U V : ℕ} {P : Finset ℕ}
    (bal : (U+1)*(V+1)*(∏p∈P,(p+1))=2*U*V*(∏p∈P,p)) :
    (∏p∈P,(p+1)) < 2*(∏p∈P,p) := by
  have inc : U*V < (U+1)*(V+1) := by nlinarith
  have npos : 0 < ∏p∈P,(p+1) := prod_pos (fun p _ => Nat.succ_pos p)
  apply Nat.lt_of_mul_lt_mul_left (a:=U*V)
  calc
    (U*V)*(∏p∈P,(p+1)) < (U+1)*(V+1)*(∏p∈P,(p+1)) := Nat.mul_lt_mul_of_pos_right inc npos
    _ = _ := bal.trans (by ring)

/-- The strict mass inequality alone excludes every residual value below 477. -/
theorem lower_of_mass {P : Finset ℕ} (support : fixed⊆P)
    (below : (∏p∈P,(p+1)) < 2*(∏p∈P,p)) {r : ℕ} (hr : r∈P\fixed) : 477≤r := by
  let R := P\fixed
  have haveR : r∈R := hr
  have residual : 2^18*(∏p∈R,(p+1)) < 2*131347*(∏p∈R,p) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏p∈fixed,p)
    calc
      (2^18*(∏p∈R,(p+1)))*(∏p∈fixed,p) = 131347*(∏p∈P,(p+1)) := clear support fixed_ratio
      _ < 131347*(2*(∏p∈P,p)) := Nat.mul_lt_mul_of_pos_left below (by decide)
      _ = (2*131347*(∏p∈R,p))*(∏p∈fixed,p) := by
        rw [←prod_sdiff (f:=fun p : ℕ => p) support]
        ring
  have tail : (∏p∈R.erase r,p) ≤ ∏p∈R.erase r,(p+1) := prod_le_prod' fun p _ => Nat.le_succ p
  have isolate :
      (2^18*(r+1))*(∏p∈R.erase r,p)<(2*131347*r)*(∏p∈R.erase r,p) := calc
    _ ≤ (2^18*(r+1))*(∏p∈R.erase r,(p+1)) := Nat.mul_le_mul_left _ tail
    _ = 2^18*(∏p∈R,(p+1)) := by rw [←mul_prod_erase R (fun p : ℕ => p+1) haveR]; ring
    _ < 2*131347*(∏p∈R,p) := residual
    _ = _ := by rw [←mul_prod_erase R (fun p : ℕ => p) haveR]; ring
  have final := Nat.lt_of_mul_lt_mul_right isolate
  norm_num at final
  omega

/-- All consequences directly for the global 257 balance and any proposed
first source over X. The companion is reconstructed by uniqueness. -/
theorem residual_system {a e i j : ℕ} {P X : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (support : fixed⊆P) (sub : X⊆P)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (source : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    let R := P\fixed
    let U := X\fixed
    (2^a+1)*(257^e+1)*2^18*(∏p∈R,(p+1)) = 2^(a+1)*257^e*131347*(∏p∈R,p) ∧
      (∃ w∈coefficients,
        (2^a+1)*2^w.1*(∏p∈U,(p+1))=2^i*257^j*w.2*(∏p∈U,p)) ∧
      (∑p∈X,(p+1).factorization 257)=(∑p∈U,(p+1).factorization 257) ∧
      (∀ r∈R,477≤r) := by
  have blocks := (global_bands pr global support sub source).1
  have initial : (∏p∈P,(p+1)) < 2*(∏p∈P,p) := by
    apply below_two (U:=2^a) (V:=257^e)
    rw [pow_succ] at global
    convert global using 1
    ring
  exact ⟨global_residual support global,source_residual source blocks,same_valuation X,
    fun _ hr => lower_of_mass support initial hr⟩

/-- Within the first weight range, the reduced coefficient is determined
by the 257-exponent. -/
theorem small_residual {a e i j : ℕ} {P X : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (support : fixed⊆P) (sub : X⊆P)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (source : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) (small : j<178) :
    let U := X\fixed
    (j=44 ∧ (2^a+1)*2^13*(∏p∈U,(p+1))=2^i*257^j*6913*(∏p∈U,p)) ∨
    (j=134 ∧ (2^a+1)*2^5*(∏p∈U,(p+1))=2^i*257^j*19*(∏p∈U,p)) ∨
    (j=142 ∧ (2^a+1)*2^10*(∏p∈U,(p+1))=2^i*257^j*589*(∏p∈U,p)) := by
  let A := fixed∩X
  have pf : ∀p∈fixed,0<p := by decide +kernel
  have px (p) (m : p∈A) : 0<p := pf p (mem_inter.mp m).1
  have ax : A⊆X := inter_subset_right
  have eval (u v : ℕ) (coeff : v*(∏p∈A,(p+1))=2^u*(∏p∈A,p)) :
      (2^a+1)*2^u*(∏p∈X\fixed,(p+1))=2^i*257^j*v*(∏p∈X\fixed,p) := by
    simpa only [A,erase_fixed] using strip ax px source coeff
  have bounds := (global_bands pr global support sub source).2.2.2.2 small
  rcases bounds with ⟨eq,seg⟩|⟨eq,seg⟩|⟨eq,seg⟩
  · exact Or.inl ⟨eq,eval 13 6913 (by change A=_ at seg; rw [seg]; decide +kernel)⟩
  · exact Or.inr (Or.inl ⟨eq,eval 5 19 (by change A=_ at seg; rw [seg]; decide +kernel)⟩)
  · exact Or.inr (Or.inr ⟨eq,eval 10 589 (by change A=_ at seg; rw [seg]; decide +kernel)⟩)

end OMA.Weight257Residual

namespace OMA.Weight257AfterSix
open Finset OMA.Weight257Bands
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private def witnesses : List ℕ := [11,17,61,131,137,271]
private theorem small_table : ∀n : Fin 607, 477≤n.val → n.val.Prime →
    ¬3∣n.val+1 → ¬5∣n.val+1 → ¬7∣n.val+1 →
    ∃ c∈witnesses, c∣n.val+1 := by decide +kernel

private theorem admissible : ∀ c∈witnesses,
    c.Prime ∧ c≠2 ∧ c∉({257}:Finset ℕ) ∧ c∉fixed ∧ c<477 := by decide +kernel

/-- Once 3,5,7,19,31,223 have been removed, the next prime is at least
607. The three consumed ordinary factors cannot be used a second time. -/
theorem residual_primes {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (core : fixed⊆P)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (floor : ∀r∈P\fixed,477≤r) :
    ∀r∈P\fixed,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 := by
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_,unique,_⟩ := facts (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) hK bal
  intro r hr
  obtain ⟨rp,rf⟩ := mem_sdiff.mp hr
  have used (c s : ℕ) (cp : c.Prime) (c2 : c≠2) (cz : c∉({257}:Finset ℕ))
      (sf : s∈fixed) (cs : c∣s+1) : ¬c∣r+1 := by
    intro dv
    have eq := unique c cp c2 cz r rp s (core sf) dv cs
    exact rf (eq ▸ sf)
  have no3 := used 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have no5 := used 5 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  have no7 := used 7 223 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,(pr r rp).1,no3,no5,no7⟩
  by_contra! small
  obtain ⟨c,yes,dv⟩ := small_table ⟨r,small⟩ (floor r hr) (pr r rp).1 no3 no5 no7
  obtain ⟨cp,c2,cz,out,below⟩ := admissible c yes
  exact (Nat.not_le_of_lt below) (floor c (mem_sdiff.mpr ⟨child c cp c2 cz r rp dv,out⟩))

end OMA.Weight257AfterSix

namespace OMA.Weight257Normal
open Finset Weight257Bands

/-- Only the large-index support assertion is needed from the prime-path bounds. -/
def SixLarge : Prop := ∀ (a e : ℕ) (P : Finset ℕ), 128≤a → 128≤e →
  (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) → 5∈P →
  (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) → fixed⊆P

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (unique_allocation source_unique)

def SevenLarge : Prop := ∀ (a e : ℕ) (P : Finset ℕ), 128≤a → 128≤e →
  (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) → 5∈P →
  (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) →
  (607∈P ∧ 991∉P) ∨ (607∉P ∧ 991∈P)

private theorem mem607 (S : Finset ℕ) : 607∈S\fixed ↔ 607∈S :=
  ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h,by decide⟩⟩

private theorem mem991 (S : Finset ℕ) : 991∈S\fixed ↔ 991∈S :=
  ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h,by decide⟩⟩

def NoSmall : Prop := ∀ (a e i j i' j' : ℕ) (X Y : Finset ℕ),
  Weight257SmallCases.Sources a e i j i' j' X Y → (∀p∈X∪Y,p.Prime ∧ p≠2) → 257∉X∪Y →
  32≤a → 32≤e → (607∈X∪Y ∨ 991∈X∪Y) →
  (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) → j<178 → False

private theorem global_lower (none : NoSmall) {a e i j : ℕ} {P X : Finset ℕ}
    (prime : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (support : fixed⊆P) (hx : X⊆P)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (extra : 607∈P ∨ 991∈P) (ha : 32≤a) (he : 32≤e) : 178≤j := by
  classical
  by_contra! lt
  obtain ⟨Z,hz,i0,j0,i1,j1,bz,by',hi,hj,_⟩ := unique_allocation prime global
  obtain ⟨ex,ei,ej⟩ := source_unique (fun p hp => prime p (hx hp)) (fun p hp => prime p (hz hp)) bx bz
  subst Z
  subst i0
  subst j0
  have union := Finset.union_sdiff_of_subset hx
  have s : Weight257SmallCases.Sources a e i j i1 j1 X (P\X) :=
    ⟨fun p hp => (prime p (hx hp)).1,fun p hp => (prime p (mem_sdiff.mp hp).1).1,
      disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h),
      by rwa [union],bx,by',hi,hj⟩
  apply none a e i j i1 j1 X (P\X) s _ _ ha he _ _ lt
  · rw [union]
    exact fun p hp => ⟨(prime p hp).1,(prime p hp).2.1⟩
  · rw [union]
    exact fun h => (prime 257 h).2.2 rfl
  · rwa [union]
  · rw [union]
    simpa only [Nat.add_comm (257^e) 1] using global

theorem certifiedSix : SixLarge := by
  intro a e P ha he pr five balance
  exact Weight257Strong.forced_support (a:=a) (e:=e) (P:=P) (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩)
    (fun h => (pr 257 h).2.2 rfl) five (by omega) (by omega)
    (by simpa only [Nat.add_comm (257^e) 1] using balance)

theorem certifiedSeven : SevenLarge := by
  intro a e P ha he pr five balance
  exact Weight257Strong.one_of_607_991 (a:=a) (e:=e) (P:=P) (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩)
    (fun h => (pr 257 h).2.2 rfl) five (by omega) (by omega)
    (by simpa only [Nat.add_comm (257^e) 1] using balance)

theorem certifiedNoSmall : NoSmall := by
  intro a e i j i' j' X Y s pr no ha he extra full short
  have value := (Weight257SmallCases.only_44 s short extra).1
  subst j
  exact Weight257No44.no_44 s pr no ha he extra full

theorem actual_normalization :
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
    padicValNat 2 n % 16=8 → Even (n.factorization 257) → 5∣n →
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    ∀ X ⊆ P, ∀ i j : ℕ,
    (2^a+1)*(∏ p∈X,(p+1)) = 2^i*257^j*(∏ p∈X,p) →
    let F : Finset ℕ := {3,5,7,19,31,223}
    let R := P \ F
    let U := X \ F
    j=1 ∨ 488≤a ∧ ¬257∣a ∧ (∀ s : ℕ, s.Prime → s ∣ a/8 → 61 ≤ s) ∧ 0<e ∧ 1024∣e ∧ 8*j≤a ∧ e=1+∑ r∈R,(r+1).factorization 257 ∧ 178≤j ∧
      ((607∈R ∧ 991∉R) ∨ (607∉R ∧ 991∈R)) ∧
      (∀ r∈R, 607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) ∧
      j=1+∑ r∈U,(r+1).factorization 257 ∧
      (2^a+1)*(257^e+1)*2^18*(∏ r∈R,(r+1)) = 2^(a+1)*257^e*131347*(∏ r∈R,r) ∧
      ∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),
        (10,19*31),(13,223*31),(18,131347)] : List (ℕ×ℕ)) ∧
        (2^a+1)*2^u*(∏ r∈U,(r+1)) = 2^i*257^j*v*(∏ r∈U,r) := by
  intro n h hu ha even five
  dsimp only
  intro X sub i j eq
  obtain ⟨pr,m5,ep,bal⟩ := Weight257.original_balance h hu five
  obtain ⟨div,notdiv,_,_,allWeights,assigned⟩ := Weight257.actual_profile h hu ha even five
  obtain ⟨_,lim,weight⟩ := assigned X sub i j eq
  obtain ⟨rough,small|large⟩ := Weight257LowStrong.actual_low_indices h hu ha five
  · left
    rw [small] at eq
    exact (Weight257Transfer.at_eight i (fun p hp => pr p (sub hp)) eq).2.2
  right
  have el : 128≤n.factorization 257 := by omega
  have support := certifiedSix _ _ _ (by omega) el pr m5 bal
  have more := certifiedSeven _ _ _ (by omega) el pr m5 bal
  have extra := more.elim (fun left => Or.inl left.1) (fun right => Or.inr right.2)
  have weights := global_lower certifiedNoSmall pr bal support sub eq extra (by omega) (by omega)
  obtain ⟨glob,⟨w,mw,ws⟩,cost,floor⟩ := Weight257Residual.residual_system pr support sub bal eq
  refine ⟨large,notdiv,rough,ep,div,lim,?_,weights,?_,Weight257AfterSix.residual_primes pr support bal floor,?_,glob,w.1,w.2,?_,ws⟩
  · exact allWeights.trans (congrArg (fun k : ℕ => 1+k)
      (Weight257Residual.same_valuation ((n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ)))))
  · rcases more with left|right
    · exact Or.inl ⟨(mem607 _).mpr left.1,fun h => left.2 ((mem991 _).mp h)⟩
    · exact Or.inr ⟨fun h => right.1 ((mem607 _).mp h),(mem991 _).mpr right.2⟩
  · rwa [cost] at weight
  · simpa only [Weight257Residual.coefficients,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using mw

/-- The fixed-weight companion statement at every j<178 has the uniform binary bound eight. -/
theorem companion_below (j : ℕ) (short : j<178) :
    ∀ (a : ℕ) (X : Finset ℕ), let d := (257^j).log2
      a%16=8 → d≤a → (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) →
      (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
        (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
        (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) →
      (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p) → a=8 ∧ j=1 := by
  intro a X
  dsimp only
  intro ha da xp ⟨e,j',Y,ep,even,sum,dis,m5,yp,cy⟩ dx
  have bal := Weight257Transfer.global_of_sources da sum dis dx cy
  have pr (p : ℕ) (h : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 := (mem_union.mp h).elim (xp p) (yp p)
  have five := mem_union.mpr m5
  rcases (Weight257LowStrong.low_prime_cutoff ha (fun p h => ⟨(pr p h).1,(pr p h).2.1⟩) five bal).2 with small|large
  · refine ⟨small,?_⟩
    subst a
    exact (Weight257Transfer.at_eight _ xp dx).2.2
  obtain ⟨div,_,_⟩ := Weight257Transfer.companion_sieve ha even da sum dis m5 xp yp dx cy
  have support := certifiedSix a e (X∪Y) (by omega) (by omega) pr five bal
  have more := certifiedSeven a e (X∪Y) (by omega) (by omega) pr five bal
  have extra := more.elim (fun left => Or.inl left.1) (fun right => Or.inr right.2)
  have s : Weight257SmallCases.Sources a e (a-(257^j).log2) j ((257^j).log2+1) j' X Y :=
    ⟨fun p hp => (xp p hp).1,fun p hp => (yp p hp).1,dis,support,dx,cy,by omega,sum⟩
  exfalso
  exact certifiedNoSmall a e _ j _ j' X Y s (fun p h => ⟨(pr p h).1,(pr p h).2.1⟩)
    (fun h => (pr 257 h).2.2 rfl) (by omega) (by omega) extra
    (by simpa only [Nat.add_comm (257^e) 1] using bal) short

end OMA.Weight257Normal


/-
# The dyadic exponent eight is impossible when 257 is the repeated prime

The dyadic cost restricts the support to 3, 5, 7, 13 and one supplier q of
257. Their exact product equation is too small already when q is 256.
-/

namespace OMA.Weight257Eight
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem total_twos {a e : ℕ} {P : Finset ℕ} (apos : 0<a) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    a=∑p∈P,(p+1).factorization 2 := by
  have plus (p : ℕ) (_ : p∈P) : p+1≠0 := by omega
  have nz (p : ℕ) (h : p∈P) := (pr p h).1.ne_zero
  have off (p : ℕ) (h : p∈P) : p.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (pr p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p h).1).mp d).symm)
  have odd : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 apos.ne')).mp h))
  have mod4 : 257^e %4=1 := by simpa [Nat.ModEq] using (show 257 ≡ 1 [MOD 4] by decide).pow e
  let z := 257^e / 4
  have split : 257^e+1=2*(2*z+1) := by dsimp [z]; omega
  have valuation : (257^e+1).factorization 2=1 := by
    rw [split,Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
      Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (show ¬2∣2*z+1 by omega)]
  have other : (257^e).factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (by decide : ¬2∣257) (Nat.prime_two.dvd_of_dvd_pow d))
  have val := congrArg (fun n : ℕ => n.factorization 2) bal
  change ((2^a+1)*(257^e+1)*(∏p∈P,(p+1))).factorization 2 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 2 at val
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,odd,valuation,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,other,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_prod_apply nz,sum_eq_zero off] at val
  omega

private theorem support_of_cost {P B : Finset ℕ} {f : ℕ → ℕ} (sub : B⊆P)
    (positive : ∀ p∈P,0<f p) (full : (∑ p∈P,f p)≤∑ p∈B,f p) : P=B := by
  apply Subset.antisymm ?_ sub
  intro p hp
  by_contra off
  have extra : insert p B ⊆ P := insert_subset_iff.mpr ⟨hp,sub⟩
  have larger := sum_le_sum_of_subset_of_nonneg (f:=f) extra (fun i _ _ => Nat.zero_le _)
  rw [sum_insert off] at larger
  have := positive p hp
  omega

private theorem product_gap {K q : ℕ} (k : 257≤K) (c : 256≤q) :
    257*(K+1)*(q+1) < 260*K*q := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le k
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le c
  rw [hx,hy]
  nlinarith only [Nat.zero_le x,Nat.zero_le y,Nat.zero_le (x*y)]

/-- Even multiplicity of 257 rules out dyadic exponent eight in the raw balance. -/
theorem eight_impossible {e : ℕ} {P : Finset ℕ} (ep : 0<e) (even : Even e)
    (pr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257) (m5 : 5∈P)
    (bal : (2^8+1)*(257^e+1)*(∏ p∈P,(p+1)) = 2^(8+1)*257^e*(∏ p∈P,p)) :
    False := by
  have simple := fun p hp => And.intro (pr p hp).1 (pr p hp).2.1
  have hK : ∀ c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_⟩ := facts simple hK bal
  have m3 : 3∈P := child 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
  have swap := bal
  rw [Nat.add_comm (257^e) 1] at swap
  have m7 := Weight257Forest.seven_mem simple m5 (by decide : 8≤8) ep swap
  have alt := Weight257Profiles.thirteen_nineteen_or_thirtyone simple m5 (by decide : 8≤8) ep swap
  have weight := Weight257.total_weight ep pr bal (by decide +kernel)
  have ex : ∃ q∈P, 257∣q+1 := by
    by_contra! no
    have zero : (∑ p∈P,(p+1).factorization 257)=0 :=
      sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (no p hp))
    have em := Nat.even_iff.mp even
    omega
  obtain ⟨q,qm,qd⟩ := ex
  have qlo : 256≤q := by have := Nat.le_of_dvd (Nat.succ_pos _) qd; omega
  let f := fun p : ℕ => (p+1).factorization 2
  have positive (p : ℕ) (hp : p∈P) : 0<f p := by
    have odd := Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (pr p hp).2.1)
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have total : 8=∑p∈P,f p := total_twos (by decide) simple bal
  let B : Finset ℕ := {3,5,7}
  have bsub : B⊆P := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    obtain rfl | rfl | rfl := hp
    · exact m3
    · exact m5
    · exact m7
  have offq : q∉B := by simp only [B,mem_insert,mem_singleton,not_or]; omega
  let A := insert q B
  have asub : A⊆P := insert_subset_iff.mpr ⟨qm,bsub⟩
  have costA : (∑ p∈A,f p)=f q+6 := by
    rw [show A=insert q B by rfl,sum_insert offq]
    exact congrArg (f q + ·) (by decide +kernel : (∑ p∈B,f p)=6)
  have available {p : ℕ} (hp : p∈P) (off : p∉A) : f p≤1 := by
    have expanded : insert p A ⊆ P := insert_subset_iff.mpr ⟨hp,asub⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f:=f) expanded (fun x _ _ => Nat.zero_le _)
    rw [sum_insert off,costA,←total] at hle
    have := positive q qm
    omega
  have fresh {p : ℕ} (small : p<256) (miss : p∉B) : p∉A := by
    intro hp
    rcases mem_insert.mp hp with h | h
    · omega
    · exact miss h
  have off13 : 13∉A := fresh (by decide) (by decide)
  have m13 : 13∈P := by
    obtain h | h | h := alt
    · exact h
    · have lim := available h (fresh (by decide) (by decide))
      exact (by decide +kernel : ¬f 19≤1) lim |>.elim
    · have lim := available h (fresh (by decide) (by decide))
      exact (by decide +kernel : ¬f 31≤1) lim |>.elim
  have cover : P=insert 13 A := by
    apply support_of_cost (insert_subset_iff.mpr ⟨m13,asub⟩) positive
    rw [←total,sum_insert off13,costA,show f 13=1 by decide +kernel]
    have := positive q qm
    omega
  have exactEq : 257*(257^e+1)*(q+1)=260*(257^e)*q := by
    rw [cover,prod_insert off13,prod_insert off13] at bal
    simp only [A,prod_insert offq] at bal
    change (2^8+1)*(257^e+1)*((13+1)*((q+1)*(∏ p∈B,(p+1)))) =
      2^(8+1)*257^e*(13*(q*(∏ p∈B,p))) at bal
    rw [show (∏ p∈B,(p+1))=192 by decide +kernel,show (∏ p∈B,p)=105 by decide +kernel] at bal
    rw [show (2:ℕ)^8+1=257 by decide,show (2:ℕ)^(8+1)=512 by decide] at bal
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2688)
    calc
      _ = 257*(257^e+1)*((13+1)*((q+1)*192)) := by ring
      _ = 512*257^e*(13*(q*105)) := bal
      _ = _ := by ring
  have k : 257≤257^e := calc
    257 = (257:ℕ)^1 := by simp
    _ ≤ 257^e := Nat.pow_le_pow_right (by decide) ep
  exact (Nat.ne_of_lt (product_gap k qlo)) exactEq

/-- A unitary-perfect number in the repeated-257 case cannot have dyadic exponent eight. -/
theorem actual_ne_eight {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (even : Even (n.factorization 257)) (five : 5∣n) : padicValNat 2 n≠8 := by
  intro h
  obtain ⟨pr,m5,ep,bal⟩ := Weight257.original_balance perfect unique five
  rw [h] at bal
  exact eight_impossible ep even pr m5 bal

/-- Every index permitted by the two source equations is at least 178. -/
theorem companion_ge_178 (j : ℕ) :
    ∀ (a : ℕ) (X : Finset ℕ), let d := (257^j).log2
      a%16=8 → d≤a → (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) →
      (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
        (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
        (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) →
      (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p) → 178≤j := by
  intro a X
  dsimp only
  intro ha da xp comp left
  by_contra! short
  obtain ⟨eq,_⟩ := Weight257Normal.companion_below j short a X ha da xp comp left
  obtain ⟨e,j',Y,ep,even,sum,dis,m5,yp,right⟩ := comp
  have bal := Weight257Transfer.global_of_sources da sum dis left right
  have pr (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 :=
    (mem_union.mp hp).elim (xp p) (yp p)
  rw [eq] at bal
  exact eight_impossible ep even pr (mem_union.mpr m5) bal

end OMA.Weight257Eight

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2.H1 := by
  intro a e j j' X Y
  dsimp only
  intro ha da ep even sum dis five xp yp dx cy
  exact OMA.Weight257Eight.companion_ge_178 j a X ha da xp ⟨e,j',Y,ep,even,sum,dis,five,yp,cy⟩ dx
