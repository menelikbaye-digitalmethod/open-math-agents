import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Prime-power indices of the binary successor on the 4398180729727 branch

Write a = v₂(n) = 16u with u odd. The small prime divisors allowed by the
branch give 93 modular obstructions. For each forbidden divisor d of u, a
modulus q coprime to the allowed product satisfies 2^(16d) = -1 mod q.
Odd powering would force q to divide n. A kernel-checked enumeration leaves
80 possible values for any 131-smooth divisor of u, all at most 14849067203.
Thus a is at most 237585075248 when u itself is 131-smooth. The obstruction
at 65537² limits the binary contribution to v₆₅₅₃₇(n) to two. The permitted
simple odd primes through 10^16 supply at most nine more copies.

For each remaining prime power p^j dividing u, evaluating a cyclotomic
polynomial gives a seed prime q > 10^16 of exact binary order 32p^j.
Distinct levels give distinct primes. At most 121 can repeat in n. Every
other such prime is supplied exclusively by the binary component and satisfies
192p^j ∣ q-1. The two open estimates concern first-level indices and the
number of these simple levels for each fixed large prime.

Some numerical moduli were located using the Cunningham Project factor tables.
The kernel checks every modular identity. The primitive-root argument adapts
the project's FivePrimePowerIndex argument to order 32p^j.
-/

-- Credit: @davidiach
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R2
open Finset
open Polynomial
open scoped Classical

theorem modularPower {q : ℕ} (P : ℕ → ℕ → ℕ) (h0 : ∀ e, P 0 e = 1%q)
    (hs : ∀ f e, P (f+1) e = ((P f (e/16))^16 * 2^(e%16))%q) :
    ∀ f e : ℕ, e < 16^f → P f e ≡ 2^e [MOD q] := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e=0 := by simpa using he
    subst e
    simpa [h0] using Nat.mod_modEq 1 q
  | succ f ih =>
    intro e he
    have hquot : e/16 < 16^f := (Nat.div_lt_iff_lt_mul (by decide : 0<16)).mpr (by simpa [pow_succ] using he)
    rw [hs]
    have h := ((ih (e/16) hquot).pow 16).mul_right (2^(e%16))
    have hsplit : e/16*16+e%16=e := by omega
    exact (Nat.mod_modEq _ _).trans (by simpa [←pow_mul, ←pow_add, hsplit] using h)

theorem forbidden {n u d q M : ℕ} (hn : n ≠ 0) (odd : Odd u) (hd : d ∣ u)
    (seed : 2^(16*u)+1 ∣ n) (small : ∀ p ∈ n.primeFactors, p ≤ 10^(16:ℕ) → p ∣ M)
    (hq : 1<q) (hcut : q≤10^(16:ℕ)) (hcop : Nat.Coprime q M)
    (hmod : 2^(16*d) ≡ q-1 [MOD q]) : False := by
  have hm : ((2:ZMod q)^(16*d)) = -1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    push_cast at h
    rw [Nat.cast_sub (by omega : 1≤q), ZMod.natCast_self, Nat.cast_one, zero_sub] at h
    exact h
  obtain ⟨v,hv⟩ := hd
  have oddv : Odd v := (Nat.odd_mul.mp (hv ▸ odd)).2
  have z : ((2^(16*u)+1:ℕ):ZMod q) = 0 := by
    push_cast
    rw [hv, ← Nat.mul_assoc, pow_mul, hm, oddv.neg_one_pow, neg_add_cancel]
  have hit := ((ZMod.natCast_eq_zero_iff _ _).mp z).trans seed
  have pp := Nat.minFac_prime (by omega : q ≠ 1)
  have pq := Nat.minFac_dvd q
  have pm := small q.minFac (Nat.mem_primeFactors.mpr ⟨pp,pq.trans hit,hn⟩)
    ((Nat.le_of_dvd (by omega) pq).trans hcut)
  exact pp.not_dvd_one (hcop ▸ Nat.dvd_gcd pq pm)

theorem certified {n u M : ℕ} (hn : n ≠ 0) (odd : Odd u) (seed : 2^(16*u)+1 ∣ n)
    (small : ∀ p ∈ n.primeFactors, p ≤ 10^(16:ℕ) → p ∣ M)
    (rows : List (ℕ × ℕ)) (check :
      let P (q : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1%q)
        (fun _ prev e => (prev (e/16)^16*2^(e%16))%q)
      rows.all (fun (row : ℕ × ℕ) => (1 < row.2) && (row.2 ≤ 10^(16:ℕ)) &&
        (Nat.gcd row.2 M == 1) && (16*row.1 < 16^(16:ℕ)) && (P row.2 16 (16*row.1) == row.2-1)) = true) :
    ∀ row ∈ rows, ¬row.1 ∣ u := by
  intro row hr hd
  let P (q : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1%q)
    (fun _ prev e => (prev (e/16)^16*2^(e%16))%q)
  have facts := (List.all_eq_true.mp check) row hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at facts
  obtain ⟨⟨⟨⟨hq,hcut⟩,hcop⟩,hfit⟩,hval⟩ := facts
  apply forbidden hn odd hd seed small hq hcut hcop
  have h := modularPower (P row.2) (fun _ => rfl) (fun _ _ => rfl) 16 (16*row.1) hfit
  change P row.2 16 (16*row.1) = row.2-1 at hval
  rw [hval] at h
  exact h.symm

theorem divisor_grid (ps : List (ℕ×ℕ)) (pr : ∀ pe ∈ ps, pe.1.Prime) (bad : List (ℕ×ℕ)) :
    ∀ v : ℕ, v ∣ (ps.map (fun (pe : ℕ×ℕ) => pe.1^pe.2)).prod →
      (∀ row ∈ bad, ¬row.1 ∣ v) →
      v ∈ ps.foldr (fun pe tail => ((List.range (pe.2+1)).flatMap
        (fun j => tail.map (fun z => pe.1^j*z))).filter
          (fun t => bad.all (fun row => t%row.1 != 0))) [1] := by
  induction ps with
  | nil => intro v hv _; simpa using hv
  | cons pe ps ih =>
    intro v hv clean
    simp only [List.map_cons,List.prod_cons] at hv
    obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul hv
    obtain ⟨j,hj,hja⟩ := (Nat.dvd_prime_pow (pr pe (by simp))).mp ha
    have bv : b ∣ v := hab ▸ dvd_mul_left _ _
    have hb' := ih (fun z hz => pr z (List.mem_cons_of_mem _ hz)) b hb
      (fun r hr d => clean r hr (d.trans bv))
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨b,hb',?_⟩⟩,?_⟩
    · rw [←hja,hab]
    · exact List.all_eq_true.mpr (fun row hr => by simpa [Nat.dvd_iff_mod_eq_zero] using clean row hr)

theorem restricted_divisor {u C v : ℕ} (odd : Odd u) (hv : v ∣ u) (hC : C ≠ 0)
    (sm : ∀ p ∈ v.primeFactors, p ≤ 131)
    (exc : ∀ p < 132, p.Prime → p ≠ 2 → ¬p^(C.factorization p+1) ∣ u) : v ∣ C := by
  have hupos : 0 < u := odd.pos
  have hvz : v ≠ 0 := by intro h; subst v; simp at hv; omega
  apply (Nat.factorization_le_iff_dvd hvz hC).mp
  intro p
  by_cases has : p ∈ v.primeFactors
  · obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp has
    have hp2 : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat (div.trans hv)
    by_contra! h
    exact exc p (Nat.lt_succ_of_le (sm p has)) prime hp2
      (((prime.pow_dvd_iff_le_factorization hvz).mpr h).trans hv)
  · rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using has : p ∉ v.factorization.support)]
    exact Nat.zero_le _

/- Explicitly restrict every 131-smooth divisor of the odd part of the binary exponent. -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16000 in
theorem smooth_trace {n u : ℕ} (hn : n ≠ 0) (odd : Odd u) (seed : 2^(16*u)+1 ∣ n)
    (small : ∀ p ∈ n.primeFactors, p ≤ 10^16 → p ∣ 163334488921513708693565292211646586333061075911608563509564926833509649491848375153443786285153911589668395831583919581550597739013500940860681687421475019135247382029461082092792247065970853842370905744802822745737161999179658062721990653047590) :
    (¬65537^2 ∣ u) ∧ ∀ v : ℕ, v ∣ u → (∀ p ∈ v.primeFactors, p ≤ 131) →
      v ∈ ([1, 37, 59, 71, 79, 89, 101, 103, 107, 113, 127, 1369, 2183, 2627, 3293, 3737, 3959, 4189, 4699, 5609, 5959, 6241, 6313, 6319, 6667, 7031, 7493, 7597, 7979, 8453, 9523, 10033, 10403, 10609, 11021, 11303, 11413, 11449, 12091, 13081, 13589, 16129, 50653, 80771, 121841, 220483, 233581, 233803, 281089, 352351, 418211, 423613, 448223, 596773, 673367, 676133, 713369, 904471, 1071509, 1073531, 1092727, 1135163, 1209421, 1274191, 1293737, 1347343, 1399667, 1435481, 1454023, 1725803, 2048383, 110365427, 114867817, 116921789, 138776329, 144165701, 153596467, 161822257, 219176981, 14849067203] : List ℕ) := by
  let pure : List (ℕ×ℕ) := [(3, 193), (5, 414721), (7, 449), (11, 5304641),
    (13, 928513), (17, 5441), (19, 7798338113), (23, 76392570609857),
    (29, 748264961), (31, 5953), (1874161, 7676563457), (41, 7873),
    (43, 2753), (47, 4087873), (3481, 8688577), (61, 361526017),
    (67, 107201), (5041, 334883713), (73, 4673), (493039, 349718479169),
    (83, 15937), (7921, 33965249), (97, 155201), (10201, 15294644929),
    (112550881, 108048845761), (1225043, 35202835649), (109, 6977), (12769, 196949057),
    (260144641, 1365239075969), (131, 67073), (4295098369, 9895906642177), (53, 528209783809)]
  let mixed : List (ℕ×ℕ) := [(2923, 187073), (4181, 535169), (6077, 134958017), (7171, 170727169),
    (8023, 513473), (8137, 3645377), (8927, 6284609), (8989, 4027073),
    (9017, 8656321), (9167, 8213633), (10057, 27033217), (10807, 2766593),
    (12827, 48434753), (14351, 1836929), (138269, 17698433), (141007, 631711361),
    (146483, 731243137), (154993, 39678209), (173863, 44508929), (194287, 12434369),
    (270581, 4623688129), (372821, 3913129217), (443111, 567182081), (499201, 127795457),
    (502793, 1608937601), (555449, 604328513), (600163, 38410433), (630341, 121025473),
    (666877, 1579164737), (667787, 22266689729), (752317, 15455600449), (792607, 2891430337),
    (801751, 3437908289), (812879, 5254449857), (892937, 1200107329), (1018961, 782562049),
    (1179247, 134717177281), (1661287, 9675335489), (2988527, 2295188737), (3596363, 6674849729),
    (4508117, 6058909249), (25016921, 187326704449), (40430899, 2587577537), (53112797, 1057157111489),
    (53363789, 2424850572161), (75790171, 8585510570881), (120854597, 38673471041), (128273419, 24628496449),
    (136338437, 8298102629569), (182306087, 583379478401), (184660921, 4644591484993), (8301447019, 531292609217),
    (3811, 1177324609), (4661, 1159507649), (5251, 1579164737), (7313, 4623688129),
    (11639, 13139965441), (97199, 195393317761), (277241, 92443239041), (675491, 239804708929),
    (951611, 791679448897)]
  let allowed : List ℕ := [1, 37, 59, 71, 79, 89, 101, 103, 107, 113, 127, 1369, 2183, 2627, 3293, 3737, 3959, 4189, 4699, 5609, 5959, 6241, 6313, 6319, 6667, 7031, 7493, 7597, 7979, 8453, 9523, 10033, 10403, 10609, 11021, 11303, 11413, 11449, 12091, 13081, 13589, 16129, 50653, 80771, 121841, 220483, 233581, 233803, 281089, 352351, 418211, 423613, 448223, 596773, 673367, 676133, 713369, 904471, 1071509, 1073531, 1092727, 1135163, 1209421, 1274191, 1293737, 1347343, 1399667, 1435481, 1454023, 1725803, 2048383, 110365427, 114867817, 116921789, 138776329, 144165701, 153596467, 161822257, 219176981, 14849067203]
  let ps : List (ℕ×ℕ) := [(37, 3), (59, 1), (71, 1), (79, 2),
    (89, 1), (101, 1), (103, 3), (107, 2),
    (113, 1), (127, 3)]
  let C : ℕ := 34470686399523111080199169995343061
  have noPure := certified hn odd seed small pure (by dsimp only [pure]; decide +kernel)
  have noMixed := certified hn odd seed small mixed (by dsimp only [mixed]; decide +kernel)
  refine ⟨noPure (4295098369, 9895906642177) (by dsimp only [pure]; decide +kernel),?_⟩
  intro v hv sm
  have certs : ∀ p < 132, p.Prime → p ≠ 2 →
      ∃ row ∈ pure, row.1=p^(C.factorization p+1) := by dsimp only [C,pure]; decide +kernel
  have exc (p) (hp : p<132) (prime : p.Prime) (not2 : p≠2) : ¬p^(C.factorization p+1) ∣ u := by
    obtain ⟨row,hr,he⟩ := certs p hp prime not2
    rw [←he]; exact noPure row hr
  have div := restricted_divisor odd hv (C:=C) (by decide) sm exc
  have eqC : (ps.map (fun (pe : ℕ×ℕ) => pe.1^pe.2)).prod=C := by dsimp only [C,ps]; decide +kernel
  rw [←eqC] at div
  have inside := divisor_grid ps (by dsimp only [ps]; decide +kernel) mixed v div
    (fun row hr d => noMixed row hr (d.trans hv))
  let grid := ps.foldr (fun pe tail => ((List.range (pe.2+1)).flatMap
    (fun j => tail.map (fun z => pe.1^j*z))).filter
      (fun t => mixed.all (fun row => t%row.1 != 0))) [1]
  change v ∈ grid at inside
  have audit : grid.all (fun t => allowed.contains t) = true := by
    dsimp only [grid,ps,mixed,allowed]; decide +kernel
  exact List.contains_iff_mem.mp ((List.all_eq_true.mp audit) v inside)

theorem trace_bounds {n u : ℕ} (hn : n≠0) (odd : Odd u) (seed : 2^(16*u)+1∣n)
    (small : ∀p∈n.primeFactors, p≤10^16 → p∣163334488921513708693565292211646586333061075911608563509564926833509649491848375153443786285153911589668395831583919581550597739013500940860681687421475019135247382029461082092792247065970853842370905744802822745737161999179658062721990653047590) :
    (¬65537^2∣u) ∧ (∀v : ℕ, v∣u → (∀p∈v.primeFactors,p≤131) → v≤14849067203) ∧
      ∀p : ℕ, p.Prime → p≤131 → ¬p^4∣u := by
  obtain ⟨exc,trace⟩ := smooth_trace hn odd seed small
  let values : List ℕ := [1, 37, 59, 71, 79, 89, 101, 103, 107, 113, 127, 1369, 2183, 2627, 3293, 3737, 3959, 4189, 4699, 5609, 5959, 6241, 6313, 6319, 6667, 7031, 7493, 7597, 7979, 8453, 9523, 10033, 10403, 10609, 11021, 11303, 11413, 11449, 12091, 13081, 13589, 16129, 50653, 80771, 121841, 220483, 233581, 233803, 281089, 352351, 418211, 423613, 448223, 596773, 673367, 676133, 713369, 904471, 1071509, 1073531, 1092727, 1135163, 1209421, 1274191, 1293737, 1347343, 1399667, 1435481, 1454023, 1725803, 2048383, 110365427, 114867817, 116921789, 138776329, 144165701, 153596467, 161822257, 219176981, 14849067203]
  have bounded : ∀v∈values,v≤14849067203 := by dsimp only [values]; decide +kernel
  have noPower : ∀p < 132, 2≤p → p^4 ∉ values := by dsimp only [values]; decide +kernel
  refine ⟨exc,fun v hv sv => bounded v (trace v hv sv),?_⟩
  intro p hp top hd
  apply noPower p (by omega) hp.two_le (trace _ hd ?_)
  intro z hz
  have prime := Nat.prime_of_mem_primeFactors hz
  have d := prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hz)
  rwa [(Nat.prime_dvd_prime_iff_eq prime hp).mp d]

theorem primitive_level {p k : ℕ} (hp : p.Prime) (hF : p ≠ 65537) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^(16*p^k)+1 ∧ orderOf (2:ZMod q) = 32*p^k := by
  have hpos : 0 < p^k := pow_pos hp.pos _
  have hc : 1 < ((cyclotomic (32*p^k) ℤ).eval 2).natAbs :=
    sub_one_lt_natAbs_cyclotomic_eval (q:=2) (by omega) (by decide)
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hc.ne'
  let : Fact q.Prime := ⟨hq⟩
  have hr : IsRoot (cyclotomic (32*p^k) (ZMod q)) 2 := by
    have ev := cyclotomic.eval_apply (2:ℤ) (32*p^k) (Int.castRingHom (ZMod q))
    rw [IsRoot.def]
    change (cyclotomic (32*p^k) (ZMod q)).eval 2 = 0
    rw [show (2:ZMod q)=(Int.castRingHom (ZMod q)) (2:ℤ) by simp,ev]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact Int.dvd_natAbs.mp (by exact_mod_cast hd)
  have hcq : Nat.Coprime 2 q := coprime_of_root_cyclotomic (by positivity : 0<32*p^k) hr
  have hq2 : ¬q∣2 := (hq.coprime_iff_not_dvd).mp hcq.symm
  have hq32 : ¬q∣32 := fun h => hq2 (hq.dvd_of_dvd_pow (show q ∣ 2^5 by simpa using h))
  have hqp : q ≠ p := by
    rintro rfl
    let : NeZero ((32:ℕ):ZMod q) := NeZero.of_not_dvd (ZMod q) hq32
    rw [Nat.mul_comm] at hr
    have prim : IsPrimitiveRoot (2:ZMod q) 32 :=
      (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p:=q) (k:=k)).mp hr
    have n1 : (2:ZMod q)^16 ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [←prim.eq_orderOf] at this
      norm_num at this
    have sq : ((2:ZMod q)^16)^2=1 := by rw [←pow_mul]; exact prim.pow_eq_one
    have neg := (sq_eq_one_iff.mp sq).resolve_left n1
    have ze : ((65537:ℕ):ZMod q)=0 := by
      rw [show (65537:ℕ)=2^16+1 by decide, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, neg]
      simp
    exact hF ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 65537)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp ze))
  have hn : ¬q ∣ 32*p^k := by
    intro d
    rcases hq.dvd_mul.mp d with h|h
    · exact hq32 h
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
  let : NeZero ((32*p^k:ℕ):ZMod q) := NeZero.of_not_dvd (ZMod q) hn
  have ho := (isRoot_cyclotomic_iff.mp hr).eq_orderOf.symm
  have n1 : (2:ZMod q)^(16*p^k) ≠ 1 := by
    intro h
    have d := orderOf_dvd_of_pow_eq_one h
    rw [ho] at d
    have := Nat.le_of_dvd (by positivity : 0 < 16*p^k) d
    omega
  have sq : ((2:ZMod q)^(16*p^k))^2=1 := by
    rw [←pow_mul, show 16*p^k*2=32*p^k by ring, ←ho, pow_orderOf_eq_one]
  have neg := (sq_eq_one_iff.mp sq).resolve_left n1
  refine ⟨q,hq,(ZMod.natCast_eq_zero_iff _ _).mp ?_,ho⟩
  push_cast
  rw [neg]; ring

theorem branch_profile {n : ℕ} {S : Finset ℕ} (_nz : n ≠ 0)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (far : ∀ z∈S \ ({65537,2478250459649,9113387193240421672340993}:Finset ℕ), 10^16<z)
    (W : Finset ℕ) (hw : W = n.primeFactors.filter (fun q => q≠2 ∧ ¬q^2∣n ∧ q≤10^16 ∧
      q∉({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}:Finset ℕ)))
    (cap : W ⊆ ({131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023}:Finset ℕ) ∪ {4398113619967, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087})
    (absent : 4398113619967 ∉ W) : ∀ p ∈ n.primeFactors, p ≤ 10^16 →
      p ∈ ([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087] : List ℕ) := by
  intro p mem cut
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp mem
  by_cases h2 : p=2
  · simp [h2]
  by_cases hrep : p^2∣n
  · have inS := (hs p).mpr ⟨prime,h2,hrep⟩
    have core : p∈({65537,2478250459649,9113387193240421672340993}:Finset ℕ) := by
      by_contra no
      exact Nat.not_lt_of_ge cut (far p (mem_sdiff.mpr ⟨inS,no⟩))
    simp only [mem_insert,mem_singleton] at core
    rcases core with rfl|rfl|rfl <;> first | decide | norm_num at cut
  by_cases lo : p∈({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}:Finset ℕ)
  · have incl : ∀ z∈({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}:Finset ℕ), z∈([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]:List ℕ) := by decide +kernel
    exact incl p lo
  have inW : p∈W := hw ▸ mem_filter.mpr ⟨mem,h2,hrep,cut,lo⟩
  have other : ∀ z ∈ (({131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023}:Finset ℕ) ∪ {4398113619967, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087}), z≠4398113619967 →
      z∈([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]:List ℕ) := by decide +kernel
  exact other p (cap inW) (fun e => absent (e ▸ inW))

theorem seed_divides {n a u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (phase : a%32=16)
    (ha : padicValNat 2 n=a) (shape : a=16*u) : 2^(16*u)+1 ∣ n := by
  have evenN : 2∣n := dvd_of_one_le_padicValNat (show 1≤padicValNat 2 n by omega)
  have h := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q)
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenN,hn.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,Nat.factorization_def n Nat.prime_two,ha] at h
  have ev := dvd_pow_self (2:ℕ) (show a ≠ 0 by omega)
  have odd : Odd (2^a+1) := Nat.odd_iff.mpr (by omega)
  rw [←shape]
  exact (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left (by simpa [Nat.add_comm] using h)

theorem exclusive_seed {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (evenN : 2∣n)
    (hq : q.Prime) (q2 : q≠2) (simple : ¬q^2∣n)
    (hit : q∣2^padicValNat 2 n+1) :
    ∀ r∈n.primeFactors, r≠2 → ¬q∣1+r^n.factorization r := by
  intro r hr hr2 other
  have base : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenN,hn.2.ne'⟩
  have hb : q ∣ 1+2^n.factorization 2 := by simpa [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hit
  have both : q*q ∣ 2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      ←Finset.mul_prod_erase _ _ base, ←Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hr2,hr⟩), ←mul_assoc]
    exact (mul_dvd_mul hb other).mul_right _
  have cop := (hq.eq_two_or_odd'.resolve_left q2).coprime_two_right
  exact simple ((cop.pow_left 2).dvd_of_dvd_mul_left (by simpa [pow_two] using both))

theorem two_periods {q t : ℕ} (hq : q.Prime) (q2 : q ≠ 2) (ord : orderOf (2:ZMod q)=32*t) :
    64*t ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have nz : (2:ZMod q)≠0 := by
    rw [←Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have divides := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at divides
  have eight : 8∣q-1 := (dvd_mul_of_dvd_left (by decide : 8∣32) t).trans divides
  have even : 2∣q-1 := (by decide : 2∣8).trans eight
  have twice := Nat.mul_div_cancel' even
  have mod8 : q%8=1 := by have := hq.two_le; omega
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl mod8)
  have nx : x ≠ 0 := fun z => nz (by simpa [z] using hx)
  have half : (2:ZMod q)^((q-1)/2)=1 := by
    rw [hx,←sq,←pow_mul,twice,ZMod.pow_card_sub_one_eq_one nx]
  obtain ⟨j,hj⟩ := orderOf_dvd_of_pow_eq_one half
  refine ⟨j,?_⟩
  calc q-1 = 2*((q-1)/2) := twice.symm
    _ = 64*t*j := by rw [hj,ord]; ring

theorem smooth_bound_all {u V K : ℕ} (hu : u ≠ 0) (hK : 0<K)
    (sm : ∀ p∈u.primeFactors, p≤K) (cap : ∀ p∈u.primeFactors, u.factorization p≤V) :
    u ≤ (K^V)^(K+1) := by
  have sub : u.primeFactors ⊆ range (K+1) := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (sm p hp))
  have cnt := card_le_card sub
  rw [card_range] at cnt
  rw [←Nat.prod_factorization_pow_eq_self hu]
  calc (∏ p∈u.primeFactors,p^u.factorization p) ≤ (K^V)^u.primeFactors.card := by
          rw [←prod_const]
          apply prod_le_prod'
          intro p hp
          exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (cap p hp)).trans
            (Nat.pow_le_pow_left (sm p hp) _)
    _ ≤ (K^V)^(K+1) := Nat.pow_le_pow_right (pow_pos hK _) cnt

theorem oddSeedFactor {u d n : ℕ} (odd : Odd u) (dv : d ∣ u) (hs : 2^(16*u)+1 ∣ n) :
    2^(16*d)+1 ∣ n := by
  obtain ⟨v,hv⟩ := dv
  have ov : Odd v := (Nat.odd_mul.mp (hv ▸ odd)).2
  rw [hv, ←Nat.mul_assoc, pow_mul] at hs
  exact (show (2^(16*d):ℕ)+1 ∣ (2^(16*d))^v+1 from by
    simpa using ov.nat_add_dvd_pow_add_pow (2^(16*d)) 1).trans hs

theorem large_primitive {q p k u : ℕ} (hq : q.Prime) (hp : p.Prime) (hk : 0 < k)
    (odd : Odd u) (hit : q ∣ 2^(16*u)+1) (ord : orderOf (2:ZMod q)=32*p^k)
    (profile : q ≤ 10^16 → q ∈ ([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087] : List ℕ)) :
    10^16 < q := by
  by_contra! le
  have mem := profile le
  have q2 : q≠2 := by
    rintro rfl
    have hpos : 0 < u := odd.pos
    have dv := dvd_pow_self (2:ℕ) (by omega : 16*u ≠ 0)
    omega
  let : Fact q.Prime := ⟨hq⟩
  have nz : (2:ZMod q)≠0 := by
    rw [←Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have d := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at d
  have ds : 32 ∣ q-1 := (dvd_mul_right 32 (p^k)).trans d
  have finite : ∀ z ∈ ([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087] : List ℕ), 32∣z-1 →
      z=65537 ∨ z=1769281 ∨ z=2478250459649 := by decide +kernel
  have root : (65536:ZMod q)^u = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at z
    rw [pow_mul] at z
    rw [show (65536:ZMod q) = 2^16 by norm_num]
    linear_combination z
  rcases finite q mem ds with z|z|z
  · subst q
    have pw : (2:ZMod 65537)^32=1 := by reduce_mod_char
    have ho := orderOf_dvd_of_pow_eq_one pw
    rw [ord] at ho
    have h1 : 1<p^k := one_lt_pow' hp.one_lt hk.ne'
    have := Nat.le_of_dvd (by decide : 0<32) ho
    omega
  · subst q
    have pw : (65536:ZMod 1769281)^27645=1 := by reduce_mod_char
    have h := congrArg (fun x : ZMod 1769281 => x^27645) root
    rw [←pow_mul, Nat.mul_comm, pow_mul, pw, one_pow] at h
    norm_num at h
    exact nz (by linear_combination h)
  · subst q
    have pw : (65536:ZMod 2478250459649)^19361331716=-1 := by reduce_mod_char
    have h := congrArg (fun x : ZMod 2478250459649 => x^19361331716) root
    rw [←pow_mul, Nat.mul_comm, pow_mul, pw, odd.neg_one_pow] at h
    norm_num at h
    exact nz (by linear_combination -h)

theorem simple_residue {n q t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (five : 5∣n) (threeSq : ¬3^2∣n) (fiveSq : ¬5^2∣n)
    (hq : q.Prime) (hit : q∣n) (simple : ¬q^2∣n) (large : 5<q)
    (period : 64*t∣q-1) (t3 : Nat.Coprime 3 t) : 192*t ∣ q-1 := by
  have exponent {p : ℕ} (hp : p.Prime) (dp : p∣n) (s : ¬p^2∣n) : n.factorization p=1 := by
    have lo := hp.factorization_pos_of_dvd hn.2.ne' dp
    have hi := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr s
    omega
  have good : q%3=1 := by
    have ne0 : q%3 ≠ 0 := by
      intro h
      have eq := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    by_contra ne1
    have hq3 : 3∣1+q := by omega
    have f5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,hn.2.ne'⟩
    have fq : q∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hit,hn.2.ne'⟩
    have both : 3*3∣2*n := by
      rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
        ←Finset.mul_prod_erase _ _ f5,←Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨by omega,fq⟩),
        ←mul_assoc, exponent (by decide : Nat.Prime 5) five fiveSq, exponent hq hit simple, pow_one,pow_one]
      exact ((mul_dvd_mul (by decide : 3∣1+5) hq3).mul_right _)
    exact threeSq ((show Nat.Coprime (3^2) 2 by decide).dvd_of_dvd_mul_left both)
  have d3 : 3∣q-1 := by omega
  have cop : Nat.Coprime 3 (64*t) := (by decide : Nat.Coprime 3 64).mul_right t3
  have full := cop.mul_dvd_of_dvd_of_dvd d3 period
  simpa only [←Nat.mul_assoc] using full

theorem level_witness {n u p j : ℕ} (dn : n ≠ 0) (odd : Odd u) (seed : 2^(16*u)+1∣n)
    (profile : ∀z∈n.primeFactors, z≤10^16 → z ∈ ([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]:List ℕ))
    (hp : p.Prime) (different : p≠65537) (pos : 0<j) (dv : p^j∣u) :
    ∃ q∈n.primeFactors, 10^16<q ∧ q∣2^(16*u)+1 ∧ 64*p^j∣q-1 ∧ orderOf (2:ZMod q)=32*p^j := by
  obtain ⟨q,pr,root,ord⟩ := primitive_level (k:=j) hp different
  have all := oddSeedFactor odd dv (dvd_refl (2^(16*u)+1))
  have hit := root.trans all
  have mem := Nat.mem_primeFactors.mpr ⟨pr,hit.trans seed,dn⟩
  have large := large_primitive pr hp pos odd hit ord (profile q mem)
  exact ⟨q,mem,large,hit,two_periods pr (by omega) ord,ord⟩

theorem exponent_budget {n u p D : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd u) (seed : 2^(16*u)+1∣n) (phase : padicValNat 2 n=16*u)
    (five : 5∣n) (threeSq : ¬3^2∣n) (fiveSq : ¬5^2∣n)
    (hs : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (profile : ∀z∈n.primeFactors, z≤10^16 → z ∈ ([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]:List ℕ))
    (hp : p.Prime) (big : 131<p) (different : p≠65537)
    (bound : ∀ J : Finset ℕ, (∀j∈J, 0<j ∧ ∃q∈n.primeFactors, 10^16<q ∧ ¬q^2∣n ∧
      q∣2^(16*u)+1 ∧ 192*p^j∣q-1 ∧ orderOf (2:ZMod q)=32*p^j ∧
      ∀r∈n.primeFactors, r≠2 → ¬q∣1+r^n.factorization r) → J.card≤D) :
    u.factorization p ≤ S.card+D := by
  classical
  let e := u.factorization p
  let I := Icc 1 e
  have roots (j) (hj : j∈I) :
      ∃q∈n.primeFactors, 10^16<q ∧ q∣2^(16*u)+1 ∧ 64*p^j∣q-1 ∧ orderOf (2:ZMod q)=32*p^j := by
    obtain ⟨pos,le⟩ := mem_Icc.mp hj
    exact level_witness hn.2.ne' odd seed profile hp different pos
      ((hp.pow_dvd_iff_le_factorization odd.pos.ne').mpr le)
  let f (j : ℕ) := if hj : j∈I then (roots j hj).choose else 0
  have data (j) (hj : j∈I) : f j∈n.primeFactors ∧ 10^16<f j ∧ f j∣2^(16*u)+1 ∧
      64*p^j∣f j-1 ∧ orderOf (2:ZMod (f j))=32*p^j := by
    have use (z : ℕ) (eq : z=(roots j hj).choose) : z∈n.primeFactors ∧ 10^16<z ∧
        z∣2^(16*u)+1 ∧ 64*p^j∣z-1 ∧ orderOf (2:ZMod z)=32*p^j := by
      subst z
      exact (roots j hj).choose_spec
    exact use (f j) (dif_pos hj)
  let R := I.filter fun j => f j∈S
  let U := I.filter fun j => f j∉S
  have repeat_le : R.card ≤ S.card := by
    apply card_le_card_of_injOn f
    · intro j hj
      exact (mem_filter.mp hj).2
    · intro j hj k hk eq
      have a := (data j (mem_filter.mp hj).1).2.2.2.2
      have b := (data k (mem_filter.mp hk).1).2.2.2.2
      change f j=f k at eq
      rw [eq,b] at a
      apply (Nat.pow_right_injective hp.one_lt)
      change p^j=p^k
      omega
  have distinct_le : U.card ≤ D := by
    apply bound
    intro j hj
    obtain ⟨inside,miss⟩ := mem_filter.mp hj
    obtain ⟨mem,large,hit,per,ord⟩ := data j inside
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp mem
    have simple : ¬(f j)^2∣n := fun sq => miss ((hs _).mpr ⟨pr,by omega,sq⟩)
    have cop : Nat.Coprime 3 p := (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)
    have step := simple_residue hn five threeSq fiveSq pr div simple (by omega) per (cop.pow_right j)
    have evenN : 2∣n := dvd_of_one_le_padicValNat
      (show 1 ≤ padicValNat 2 n by have := odd.pos; omega)
    exact ⟨(mem_Icc.mp inside).1, f j,mem,large,simple,hit,step,ord,
      exclusive_seed hn evenN pr (by omega) simple (phase ▸ hit)⟩
  have eq := card_filter_add_card_filter_not (s:=I) (fun j => f j∈S)
  change R.card+U.card=I.card at eq
  have sz : I.card=e := by simp [I,Nat.card_Icc]
  omega

theorem total_odd_value {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : ¬r∣2) :
    (∑ z∈n.primeFactors, (1+z^n.factorization z).factorization r) = n.factorization r := by
  have bal := congrArg (fun m : ℕ => m.factorization r) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  simp only [Nat.factorization_prod_apply (show ∀ z ∈ n.primeFactors, 1+z^n.factorization z ≠ 0
      by intros; positivity), Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hr,zero_add] at bal
  exact bal

set_option maxRecDepth 4000 in
theorem fermat_supply {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hu : Odd u)
    (shape : padicValNat 2 n=16*u) (exc : ¬65537^2∣u) (need : n.factorization 65537%512=256)
    (profile : ∀z∈n.primeFactors, z≤10^16 → z∈([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]:List ℕ)) :
    245 ≤ ∑z∈(n.primeFactors.erase 2).filter (fun z => 10^16<z ∨ z^2∣n),
      (1+z^n.factorization z).factorization 65537 := by
  classical
  have prime : Nat.Prime 65537 := by norm_num
  let : Fact (Nat.Prime 65537) := ⟨prime⟩
  let f (z : ℕ) := (1+z^n.factorization z).factorization 65537
  have e2 : f 2≤2 := by
    have lift := padicValNat.pow_add_pow (x:=2^16) (y:=1)
      (prime.odd_of_ne_two (by decide)) (by decide : 65537∣2^16+1)
      (by decide : ¬65537∣2^16) hu
    rw [one_pow,←pow_mul,show (2:ℕ)^16+1=65537 by decide,padicValNat_self] at lift
    have low := mt (prime.pow_dvd_iff_le_factorization hu.pos.ne').mpr exc
    rw [Nat.factorization_def u prime] at low
    dsimp [f]
    rw [Nat.factorization_def _ prime,Nat.factorization_def n Nat.prime_two,shape,add_comm 1, lift]
    omega
  let small := (n.primeFactors.erase 2).filter fun z => ¬ (10^16<z ∨ z^2∣n)
  let K := ([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]:List ℕ).toFinset
  let w (z : ℕ) := if z=262147 ∨ z=4503668346847231 then 1 else
    if z=34360786951 ∨ z=9007474134745087 then 2 else if z=4503805788946447 then 3 else 0
  have cert : ∀z∈K, ¬65537^(w z+1)∣1+z := by dsimp only [K,w]; decide +kernel
  have budget : (∑z∈K,w z)=9 := by dsimp only [K,w]; decide +kernel
  have sub : small ⊆ K := by
    intro z hz
    obtain ⟨hs,hc⟩ := mem_filter.mp hz
    exact List.mem_toFinset.mpr (profile z (mem_of_mem_erase hs) (by omega))
  have tiny : ∑z∈small,f z ≤ 9 := by
    calc _ ≤ ∑z∈small,w z := by
          apply sum_le_sum
          intro z hz
          obtain ⟨mem,rest⟩ := mem_filter.mp hz
          obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem_of_mem_erase mem)
          have h0 := pr.factorization_pos_of_dvd hn.2.ne' dv
          have h2 := mt (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr
            (fun sq => rest (Or.inr sq))
          have one : n.factorization z=1 := by omega
          have hcut := mt (prime.pow_dvd_iff_le_factorization (by omega : 1+z≠0)).mpr (cert z (sub hz))
          dsimp only [f]; rw [one,pow_one]; omega
      _ ≤ ∑z∈K,w z := sum_le_sum_of_subset sub
      _ = 9 := budget
  have all : (∑z∈n.primeFactors,f z)=n.factorization 65537 :=
    total_odd_value hn (by decide : ¬65537∣2)
  have mem : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    dvd_of_one_le_padicValNat (by have := hu.pos; omega),hn.2.ne'⟩
  rw [←add_sum_erase _ _ mem] at all
  have cut := sum_filter_add_sum_filter_not (n.primeFactors.erase 2) (fun z => 10^16<z ∨ z^2∣n) f
  change 245 ≤ ∑z∈(n.primeFactors.erase 2).filter (fun z => 10^16<z ∨ z^2∣n),f z
  change _ + (∑z∈small,f z) = _ at cut
  omega

/-- Bound prime indices of first-order witnesses above the tabulated range.
Each witness is a prime divisor of the binary component successor. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → a%32=16 → n.factorization 65537%512=256 →
    32∣n.factorization 2478250459649 → 32∣n.factorization 9113387193240421672340993 →
    4398180729727∣n → (245 ≤ ∑z∈(n.primeFactors.erase 2).filter (fun z => 10^16<z ∨ z^2∣n),
      (1+z^n.factorization z).factorization 65537) →
    (n.primeFactors.filter fun z => z≠2 ∧ z^2∣n).card ≤ 121 →
    (∀ z∈n.primeFactors, z≤10^16 → z∈([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]:List ℕ)) →
    ∀ p : ℕ, p.Prime → 131<p → p≠65537 → ∀q∈n.primeFactors, 10^16<q →
      q∣2^a+1 → 64*p∣q-1 → orderOf (2:ZMod q)=32*p → p≤K

/-- For a fixed remaining prime index, bound how many distinct power levels
can receive a simple odd prime supplied exclusively by the binary component. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 131<p → p≠65537 → ∃D : ℕ,
    ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → a%32=16 → n.factorization 65537%512=256 →
    32∣n.factorization 2478250459649 → 32∣n.factorization 9113387193240421672340993 →
    4398180729727∣n → (245 ≤ ∑z∈(n.primeFactors.erase 2).filter (fun z => 10^16<z ∨ z^2∣n),
      (1+z^n.factorization z).factorization 65537) →
    (n.primeFactors.filter fun z => z≠2 ∧ z^2∣n).card ≤ 121 →
    (∀ z∈n.primeFactors, z≤10^16 → z∈([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]:List ℕ)) →
    ∀ J : Finset ℕ, (∀ j∈J, 0<j ∧ ∃q∈n.primeFactors, 10^16<q ∧ ¬q^2∣n ∧
      q∣2^a+1 ∧ 192*p^j∣q-1 ∧ orderOf (2:ZMod q)=32*p^j ∧
      ∀ r∈n.primeFactors, r≠2 → ¬q∣1+r^n.factorization r) → J.card≤D

theorem cap_size (S : Finset ℕ) (mem : 65537 ∈ S) (well : ∀ z∈S,S.card+3≤z)
    (cap : (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097) : S.card ≤ 121 := by
  let f (z : ℕ) : ℚ := (z+1)/(z-2-(S.card:ℚ))
  have ge {z} (hz : z∈S) : 1≤f z := by
    have room : (S.card:ℚ)+3≤z := by exact_mod_cast well z hz
    have non : (0:ℚ) ≤ S.card := by positivity
    apply (le_div_iff₀ (by linarith : 0<(z:ℚ)-2-S.card)).mpr
    linarith
  have rest := Finset.one_le_prod (s:=S.erase 65537) (f:=f) (fun z hz => ge (mem_of_mem_erase hz))
  have base : f 65537 ≤ ∏ z∈S,f z := by
    calc f 65537 = f 65537*1 := by simp
      _ ≤ f 65537*∏z∈S.erase 65537,f z := mul_le_mul_of_nonneg_left rest ((by norm_num : (0:ℚ)≤1).trans (ge mem))
      _ = _ := mul_prod_erase _ _ mem
  have top := base.trans cap
  change ((65537:ℚ)+1)/(65537-2-(S.card:ℚ)) ≤ 2101/2097 at top
  have room : (S.card:ℚ)+3≤65537 := by exact_mod_cast well 65537 mem
  have cross := (div_le_iff₀ (by linarith : 0<(65537:ℚ)-2-S.card)).mp top
  have cut : (S.card:ℚ)<122 := by linarith
  have small : S.card<122 := by exact_mod_cast cut
  omega

theorem bounded_small_height {e H : ℕ} (h : ¬4≤e) : e≤121+H+3 := by omega
theorem bounded_fermat_height {e H : ℕ} (h : ¬2≤e) : e≤121+H+3 := by omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2
  obtain ⟨K,hK⟩ := h1
  let M := max K 65537
  let height (p : ℕ) := if h : p.Prime ∧ 131<p ∧ p≠65537 then
    (h2 p h.1 h.2.1 h.2.2).choose else 0
  let H := (range (M+1)).sup height
  let V := 121+H+3
  refine ⟨16*((M^V)^(M+1)),?_⟩
  intro n S a v P R coreSet L E W B wellFun capFun
  intro hn _ hs well cap factors _ _ _ _ _ phase _ f256 _ ep er core far _
    _ _ _ _ _ _ _ _ _ fmem _ _ wcap selected
  let u := a/16
  have rem : a%32=16 := phase
  have shape : a=16*u := by dsimp [u]; omega
  have odd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have seed := seed_divides hn rem (show padicValNat 2 n=a from rfl) shape
  have prof := branch_profile hn.2.ne' hs far W rfl wcap selected.2
  have card := cap_size S fmem (fun z hz => (well z hz).2) cap
  have eqS : (n.primeFactors.filter fun z => z≠2 ∧ z^2∣n) = S := by
    ext z
    rw [hs,mem_filter]
    constructor
    · rintro ⟨mem,ne,dv⟩
      exact ⟨Nat.prime_of_mem_primeFactors mem,ne,dv⟩
    · rintro ⟨pr,ne,dv⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self z (by decide : 2≠0)).trans dv,hn.2.ne'⟩,ne,dv⟩
  have rc : (n.primeFactors.filter fun z => z≠2 ∧ z^2∣n).card≤121 := eqS ▸ card
  have special : 4398180729727∣n := Nat.dvd_of_mem_primeFactors (mem_filter.mp selected.1).1
  have divisorProfile (p) (mem : p∈n.primeFactors) (cut : p≤10^16) : p∣163334488921513708693565292211646586333061075911608563509564926833509649491848375153443786285153911589668395831583919581550597739013500940860681687421475019135247382029461082092792247065970853842370905744802822745737161999179658062721990653047590 := by
    have d := List.dvd_prod (prof p mem cut)
    have val : ([2, 65537, 2478250459649, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023, 4398180729727, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]:List ℕ).prod = 163334488921513708693565292211646586333061075911608563509564926833509649491848375153443786285153911589668395831583919581550597739013500940860681687421475019135247382029461082092792247065970853842370905744802822745737161999179658062721990653047590 := by decide +kernel
    rwa [val] at d
  obtain ⟨fermat,_,low⟩ := trace_bounds hn.2.ne' odd seed divisorProfile
  have flow := fermat_supply hn odd shape fermat f256 prof
  have primeBound := hK n hn phase f256 ep er special flow rc prof
  have five : 5∣n := factors 5 (by decide)
  have smallSq {p : ℕ} (pr : p.Prime) (ne : p ≠ 2) (cut : p<128) : ¬p^2∣n :=
    fun dv => (Nat.not_le_of_gt cut) (well p ((hs p).mpr ⟨pr,ne,dv⟩)).1
  have allp (p) (mem : p∈u.primeFactors) : p≤M := by
    by_cases b : 131<p
    · by_cases f : p=65537
      · subst p; exact le_max_right _ _
      have pr := Nat.prime_of_mem_primeFactors mem
      have div1 : p^1 ∣ u := by rw [pow_one]; exact Nat.dvd_of_mem_primeFactors mem
      have wit := level_witness (p:=p) (j:=1) hn.2.ne' odd seed prof pr f Nat.zero_lt_one div1
      obtain ⟨q,mq,lq,hit,per,ord⟩ := wit
      rw [pow_one] at per ord
      have hseed : q ∣ 2^a+1 := by rw [shape]; exact hit
      exact (primeBound p pr b f q mq lq hseed per ord).trans (le_max_left _ _)
    · exact (le_of_not_gt b).trans ((by decide : 131≤65537).trans (le_max_right _ _))
  have levels (p) (mem : p∈u.primeFactors) : u.factorization p≤V := by
    have pr := Nat.prime_of_mem_primeFactors mem
    by_cases b : 131<p
    · by_cases f : p=65537
      · subst p
        have e := mt (pr.pow_dvd_iff_le_factorization odd.pos.ne').mpr fermat
        exact bounded_fermat_height e
      have hh : p.Prime ∧ 131<p ∧ p≠65537 := ⟨pr,b,f⟩
      have hi : height p ≤ H := le_sup (f:=height) (mem_range.mpr (Nat.lt_succ_of_le (allp p mem)))
      have ht : height p = (h2 p pr b f).choose := dif_pos hh
      have bound := (h2 p pr b f).choose_spec n hn phase f256 ep er special flow rc prof
      have e := exponent_budget hn odd seed shape five (smallSq (by decide) (by decide) (by decide))
        (smallSq (by decide) (by decide) (by decide)) hs prof pr b f (D:=height p) (by
          rw [ht,←shape]
          exact bound)
      exact e.trans ((Nat.add_le_add card hi).trans (Nat.le_add_right _ 3))
    · have e := mt (pr.pow_dvd_iff_le_factorization odd.pos.ne').mpr (low p pr (le_of_not_gt b))
      exact bounded_small_height e
  have pos : 0<M := lt_of_lt_of_le (by decide : 0<65537) (le_max_right _ _)
  change a ≤ _
  rw [shape]
  exact Nat.mul_le_mul_left 16 (smooth_bound_all odd.pos.ne' pos allp levels)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R2
