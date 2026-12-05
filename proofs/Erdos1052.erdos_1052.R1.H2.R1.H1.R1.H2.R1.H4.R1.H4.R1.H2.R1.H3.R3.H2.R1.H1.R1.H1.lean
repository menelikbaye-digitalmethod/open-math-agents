import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R1
import Mathlib

/-!
# Binary-exponent bound in the 1783-present repeated-257 support

For source allocation at most 177, the given support is impossible. An exponent below 40 must equal 24, for which the binary seed forces the forbidden ordinary prime 97. The proof
keeps the two seed components separate, classifies all possible ordinary primes up
to 100000000 and bounds every larger path by its terminal. Seven ternary splits
rule out the remaining three allocations with exact rational arithmetic.

The source-valuation calculation adapts @jakearlen879 (#52736), building on
@lewiszou. The ordinary forest and path bounds are from @adammcarter (#1834). The registered fixed support is from @albertmorenos (#47647). The seven-prime support
cutoff was also obtained by @Draconna (#53038). @tctx recorded the two-source
ratio and finite forest approach in the neighboring reduced-support branch.
-/


namespace Allocation177

open Finset

/- Add the products that use a new prime factor, provided they stay under the cutoff. -/
def adjoin (B a : ℕ) (xs : List ℕ) : List ℕ :=
  xs ++ (xs.filter (fun t => t*a ≤ B)).map (fun t => t*a)

def bounded (B : ℕ) (xs : List ℕ) (base : List ℕ) : List ℕ :=
  match xs with
  | [] => base
  | a :: t => adjoin B a (bounded B t base)

theorem subset_product {B b : ℕ} {xs base : List ℕ} (hb : b ∈ base) (S : Finset ℕ)
    (hsub : S ⊆ xs.toFinset) (hpos : ∀ p ∈ S, 0 < p) (hsmall : b * ∏ p ∈ S,p ≤ B) :
    b * ∏ p ∈ S,p ∈ bounded B xs base := by
  classical
  induction xs generalizing S with
  | nil =>
    have : S = ∅ := by simpa using hsub
    simpa [bounded,this] using hb
  | cons a l ih =>
    rw [bounded,adjoin,List.mem_append]
    by_cases ha : a ∈ S
    · have htail : S.erase a ⊆ l.toFinset := by
        intro v hv
        obtain ⟨hne,hm⟩ := mem_erase.mp hv
        simpa [List.toFinset_cons,hne] using hsub hm
      have eq : (b * ∏ p ∈ S.erase a,p)*a = b * ∏ p ∈ S,p := by
        rw [mul_assoc,Finset.prod_erase_mul _ _ ha]
      have sm : b * ∏ p ∈ S.erase a,p ≤ B :=
        (Nat.le_mul_of_pos_right _ (hpos a ha)).trans (eq.trans_le hsmall)
      right
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
        ⟨ih _ htail (fun p hp => hpos p (mem_of_mem_erase hp)) sm,by simpa [eq] using hsmall⟩,eq⟩
    · left
      apply ih S _ hpos hsmall
      intro p hp
      have ne : p ≠ a := fun eq => ha (eq ▸ hp)
      simpa [List.toFinset_cons,ne] using hsub hp

/- Each ordinary divisor of q+1 is simple, since the unitary equality supplies it at most once. -/
theorem list_factorization {M : ℕ} (hM : 0 < M) (W : List ℕ)
    (hcover : ∀ p ∈ M.primeFactors, p ≠ 2 → p ≠ 257 → p ∈ W)
    (hsimple : ∀ p ∈ M.primeFactors, p ≠ 2 → p ≠ 257 → ¬ p^2 ∣ M) :
    ∃ S : Finset ℕ, S ⊆ W.toFinset ∧ (∀ p ∈ S, 0 < p) ∧
      M = (2^M.factorization 2 * 257^M.factorization 257) * ∏ p ∈ S,p := by
  classical
  let S := (M.primeFactors.erase 2).erase 257
  have small {p} (hp : p ∈ S) : p ∈ M.primeFactors ∧ p ≠ 2 ∧ p ≠ 257 := by
    obtain ⟨h257,h2,h⟩ := (by simpa [S, Finset.mem_erase] using hp :
      p ≠ 257 ∧ p ≠ 2 ∧ p ∈ M.primeFactors)
    exact ⟨h,h2,h257⟩
  refine ⟨S,fun p hp => List.mem_toFinset.mpr (hcover p (small hp).1 (small hp).2.1 (small hp).2.2),?_,?_⟩
  · exact fun p hp => (Nat.prime_of_mem_primeFactors (small hp).1).pos
  let f := fun p : ℕ => p^M.factorization p
  have prod := (Nat.prod_primeFactors_pow_factorization hM.ne').symm
  change (∏ p ∈ M.primeFactors, f p) = M at prod
  have peel (p : ℕ) (F : Finset ℕ) (h : p ∈ F ∨ M.factorization p = 0) :
      (∏ w ∈ F, f w) = f p * ∏ w ∈ F.erase p, f w := by
    rcases h with hp | hf
    · exact (Finset.mul_prod_erase F f hp).symm
    · by_cases hp : p ∈ F
      · exact (Finset.mul_prod_erase F f hp).symm
      · simp [Finset.erase_eq_of_notMem hp,f,hf]
  have case2 : 2∈M.primeFactors ∨ M.factorization 2=0 := by
    by_cases h : 2∈M.primeFactors
    · exact Or.inl h
    · exact Or.inr (Finsupp.notMem_support_iff.mp h)
  have case257 : 257∈M.primeFactors.erase 2 ∨ M.factorization 257=0 := by
    by_cases h : 257∈M.primeFactors
    · exact Or.inl (Finset.mem_erase.mpr ⟨by decide,h⟩)
    · exact Or.inr (Finsupp.notMem_support_iff.mp h)
  apply Eq.trans prod.symm
  rw [peel 2 _ case2,peel 257 _ case257]
  rw [mul_assoc]
  apply congrArg (fun x : ℕ => f 2 * x)
  apply congrArg (fun x : ℕ => f 257 * x)
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := small hp
  have pr := Nat.prime_of_mem_primeFactors hp'.1
  have h1 := pr.dvd_iff_one_le_factorization hM.ne' |>.mp (Nat.dvd_of_mem_primeFactors hp'.1)
  have h2 : ¬ 2 ≤ M.factorization p := fun h =>
    hsimple p hp'.1 hp'.2.1 hp'.2.2 ((pr.pow_dvd_iff_le_factorization hM.ne').mpr h)
  simp only [f, show M.factorization p=1 by omega, pow_one]

end Allocation177

namespace Allocation177
open Finset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def possible : List ℕ := [3, 5, 7, 19, 31, 223, 991, 1783, 3967, 4111, 7927, 7933, 8191, 8221, 16381, 16447, 19531, 32887, 37657, 61441, 63463, 63487, 75391, 126943, 131071, 156217, 228223, 253951, 262111, 263071, 263167, 312397, 491527, 507901, 524221, 524287, 528391, 602983, 622477, 1015423, 1019713, 1048447, 1048573, 1052287, 1210921, 1244953, 2029567, 2031103, 2096893, 2104567, 2113567, 2411593, 2421841, 2499943, 2499967, 2509861, 2968711, 3809341, 4074991, 4095037, 4194271, 4209151, 4226107, 4843681, 4843687, 4980127, 4998823, 4998943, 4999933, 7074943, 7864447, 8123383, 8126401, 8126431, 8418271, 8451187, 9345073, 9640447, 9648997, 9650023, 9687361, 9687367, 9960217, 9996703, 9997951, 11459431, 11874847, 15729151, 15744961, 16248703, 16248823, 16249951, 16252801, 16252861, 16294021, 16310401, 16315423, 16316353, 16777183, 16842751, 16904431, 17345023, 18678367, 19278463, 19296817, 19374727, 19999543, 22913353, 29212543, 29326783, 30474673, 32505727, 32505793, 32620801, 33548287, 33554167, 33673207, 37355743, 38593573, 38737351, 39845887, 56599303, 64946143, 65003713, 65011447, 65176087, 65241601, 65241607, 67108351, 67346143, 67593061, 72377497, 74760583, 74787871, 77181823, 77181913, 77483443, 77498887, 77499007, 79682047, 80311471, 88810597, 92029957]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def free : List ℕ := [19, 31, 991, 1783, 3967, 4111, 7927, 7933, 8191, 8221, 16381, 16447, 19531, 32887, 37657, 61441, 63463, 63487, 75391, 126943, 131071, 156217, 228223, 253951, 262111, 263071, 263167, 312397, 491527, 507901, 524221, 524287, 528391, 602983, 622477, 1015423, 1019713, 1048447, 1048573, 1052287, 1210921, 1244953, 2029567, 2031103, 2096893, 2104567, 2113567, 2411593, 2421841, 2499943, 2499967, 2509861, 2968711, 3809341, 4074991, 4095037, 4194271, 4209151, 4226107, 4843681, 4843687, 4980127, 4998823, 4998943, 4999933, 7074943, 7864447, 8123383, 8126401, 8126431, 8418271, 8451187, 9345073, 9640447, 9648997, 9650023, 9687361, 9687367, 9960217, 9996703, 9997951, 11459431, 11874847, 15729151, 15744961, 16248703, 16248823, 16249951, 16252801, 16252861, 16294021, 16310401, 16315423, 16316353, 16777183, 16842751, 16904431, 17345023, 18678367, 19278463, 19296817, 19374727, 19999543, 22913353, 29212543, 29326783, 30474673, 32505727, 32505793, 32620801, 33548287, 33554167, 33673207, 37355743, 38593573, 38737351, 39845887, 56599303, 64946143, 65003713, 65011447, 65176087, 65241601, 65241607, 67108351, 67346143, 67593061, 72377497, 74760583, 74787871, 77181823, 77181913, 77483443, 77498887, 77499007, 79682047, 80311471, 88810597, 92029957]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def core : List ℕ := [3, 5, 7, 19, 31, 223, 1783]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def claimed : List ℕ := [3, 5, 7, 223]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def excluded : List ℕ := [13, 37, 61, 127, 151, 607]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def divisors : List ℕ := [3, 5, 7, 11, 13, 17, 29, 19, 23, 37, 47, 41, 83, 43, 31, 89, 67, 397, 53, 727, 103, 223, 61, 193, 283, 227, 107, 137, 71, 59, 181, 191, 179, 1747, 6287, 109, 1831, 659, 139, 1117, 449, 443, 967, 463, 1447, 761, 587, 211, 131, 3769, 1051, 3947, 3593, 4783, 769, 233, 1231, 1531, 1367, 829, 149, 241, 1709, 1483, 2677, 541, 467, 1607, 1777, 1567, 313, 1543, 643, 683, 4027, 1237, 1321, 509, 419, 163, 167, 317, 1031, 1699, 113, 3407, 4591, 73, 5179, 353, 487, 1733, 127, 421, 461, 263, 607, 547, 79, 2909]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def cutoff : ℕ := 100000000


end Allocation177

namespace Allocation177
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def starts : List ℕ := (List.range 26).flatMap (fun i =>
  ((List.range 4).map (fun j => 2^(i+1) * 257^j)).filter (fun t => t ≤ cutoff+1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def universeCheck (m : ℕ) : Bool :=
  let q := m-1
  q < 651 || possible.contains q || excluded.contains q ||
    divisors.any (fun d => 1<d && d<q && q%d==0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked_universe : (bounded (cutoff+1) free starts).all universeCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem free_of_possible {r : ℕ} (hr : r ∈ possible) (hn : r ∉ claimed) : r ∈ free := by
  have finite : possible.all (fun q => claimed.contains q || free.contains q) := by decide +kernel
  simpa [hn] using List.all_eq_true.mp finite r hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem large_cover {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hSmall : ∀ q ∈ P, q ∈ core ∨ 651 ≤ q)
    (hExclude : ∀ q ∈ P, q ∉ excluded)
    (hShift : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ q+1 → r ∈ P)
    (hOnce : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → ¬r^2 ∣ q+1)
    (hOcc : ∀ q ∈ P, q ∉ core → ∀ r ∈ claimed, ¬ r∣q+1) :
    ∀ q ∈ P, q ≤ cutoff → q ∈ possible := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq hB
    by_cases hcore : q ∈ core
    · have core_mem : core.all (fun x => possible.contains x) = true := by decide +kernel
      simpa using List.all_eq_true.mp core_mem q hcore
    have hlo : 651 ≤ q := (hSmall q hq).resolve_left hcore
    have divSmall {r : ℕ} (hr : r ∈ (q+1).primeFactors) (h2 : r ≠ 2) (hz : r ≠ 257) : r ∈ free := by
      have pr := Nat.prime_of_mem_primeFactors hr
      have hd := Nat.dvd_of_mem_primeFactors hr
      have rp := hShift q hq r pr h2 hz hd
      have rr : r < q := by
        have qodd := (hP q hq).1.odd_of_ne_two (hP q hq).2
        have hdiv2 : 2 ∣ q+1 := even_iff_two_dvd.mp qodd.add_one
        have two : 2*r ∣ q+1 := (pr.coprime_iff_not_dvd.mpr (fun hd2 =>
          h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hd2))).symm.mul_dvd_of_dvd_of_dvd hdiv2 hd
        have le := Nat.le_of_dvd (Nat.succ_pos q) two
        have := pr.two_le
        omega
      exact free_of_possible (ih r rr rp (rr.le.trans hB)) (fun hn => hOcc q hq hcore r hn hd)
    have sq {r} (hr : r ∈ (q+1).primeFactors) (h2 : r ≠ 2) (hz : r ≠ 257) :=
      hOnce q hq r (Nat.prime_of_mem_primeFactors hr) h2 hz
    obtain ⟨S,hS,hSpos,hfact⟩ := list_factorization (M := q+1) (by omega) free
      (fun _ h h2 hz => divSmall h h2 hz) (fun _ h h2 hz => sq h h2 hz)
    let k := (q+1).factorization 2
    let j := (q+1).factorization 257
    have seedEq : q+1 = 2^k*257^j*∏ r∈S,r := hfact
    have pp : 0 < ∏r∈S,r := Finset.prod_pos hSpos
    have bound : 2^k*257^j ≤ cutoff+1 := by
      have le := Nat.le_mul_of_pos_right (2^k*257^j) pp
      omega
    have k1 : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp
      (even_iff_two_dvd.mp ((hP q hq).1.odd_of_ne_two (hP q hq).2).add_one)
    have boundNum : 2^k*257^j ≤ 100000001 := by simpa [cutoff] using bound
    have k27 : k < 27 := by
      by_contra! bad
      have big := Nat.pow_le_pow_right (by decide : 0<2) bad
      have le := Nat.le_mul_of_pos_right (2^k) (by positivity : 0<257^j)
      omega
    have j4 : j < 4 := by
      by_contra! bad
      have big := Nat.pow_le_pow_right (by decide : 0<257) bad
      have le := Nat.le_mul_of_pos_left (257^j) (by positivity : 0<2^k)
      omega
    have seed : 2^k*257^j ∈ starts := by
      refine List.mem_flatMap.mpr ⟨k-1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr j4,?_⟩,by simpa using bound⟩
      congr 2
      omega
    have all := subset_product (B:=cutoff+1) seed S hS hSpos (by omega : 2^k*257^j*∏r∈S,r ≤ cutoff+1)
    rw [←seedEq] at all
    have valid := List.all_eq_true.mp checked_universe (q+1) all
    simp only [universeCheck,Nat.add_sub_cancel, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at valid
    rcases valid with ((lo|mem)|ex)|⟨d,hd,⟨d1,dq⟩,dvd⟩
    · omega
    · exact mem
    · exact False.elim (hExclude _ hq ex)
    · have divisor := ((hP q hq).1.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero dvd))
      omega

end Allocation177


namespace Allocation177
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def leafRatio (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def primeRatio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

private def endpoint : ℕ := 100000000

/- A fixed 257-adic row of leaves is separated by a factor of two. -/
private theorem row_tail (S : Finset ℕ) (u : ℕ)
    (hB : ∀ q ∈ S, endpoint < q)
    (hrow : ∀ q ∈ S, ∃ k, q+1 = 2^k*u) :
    ∏ q ∈ S, leafRatio q ≤ (100000001:ℚ)/99999997 := by
  rw [show (100000001:ℚ)/99999997 = (((100000000:ℕ):ℚ)+1) / (((100000000:ℕ):ℚ)-3) by norm_num]
  apply tail_bound S.card S 100000000 rfl (by decide)
    (fun q hq => (hB q hq).le)
  intro q hq r hr hlt
  obtain ⟨k,hk⟩ := hrow q hq
  obtain ⟨l,hl⟩ := hrow r hr
  have hkl : k < l := by
    by_contra! bad
    have le := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) bad)
    omega
  have le := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega))
  rw [pow_succ] at le
  linarith

/- Terminals with no ordinary child split into four thin rows and one geometric remainder. -/
private theorem pure_tail (S : Finset ℕ) (hB : ∀ q ∈ S, endpoint < q)
    (hpure : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ q+1 = 2^k*257^j) :
    ∏ q ∈ S, leafRatio q ≤ ((100000001:ℚ)/99999997)^4*(257^4/(257^4-3)) := by
  classical
  choose! K J hk using hpure
  let cell := fun q => min (J q) 4
  let fibers := fun i => S.filter (fun q => cell q = i)
  have hsmall (i : ℕ) (hi : i < 4) : ∏q ∈ fibers i, leafRatio q ≤ (100000001:ℚ)/99999997 := by
    apply row_tail _ (257^i) (fun q hq => hB _ (mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hqS,he⟩ := mem_filter.mp hq
    change min (J q) 4 = i at he
    have hji : J q = i := by omega
    exact ⟨K q, by rw [←hji]; exact (hk q hqS).2⟩
  have hlarge : ∏q ∈ fibers 4, leafRatio q ≤ (257:ℚ)^4/(257^4-3) := by
    apply zleaf_bound (z:=257) (by decide) 4 (by decide)
    intro q hq
    obtain ⟨hqS,he⟩ := mem_filter.mp hq
    change min (J q) 4 = 4 at he
    exact ⟨K q,J q,(hk q hqS).1,by omega,(hk q hqS).2⟩
  have hpos (i : ℕ) : 0 ≤ ∏q ∈ fibers i, leafRatio q := by
    apply Finset.prod_nonneg
    intro q hq
    apply B_nonneg
    have := hB q (mem_filter.mp hq).1
    change 100000000 < q at this
    omega
  have combined : ∏i ∈ range 5, (∏q ∈ fibers i, leafRatio q) ≤
      ∏i ∈ range 5, (if i = 4 then (257:ℚ)^4/(257^4-3) else (100000001:ℚ)/99999997) := by
    apply Finset.prod_le_prod (fun i _ => hpos i)
    intro i hi
    split_ifs with eq
    · subst i; exact hlarge
    · exact hsmall i (by have := mem_range.mp hi; omega)
  have eq := Finset.prod_fiberwise_of_maps_to (s:=S) (t:=range 5) (g:=cell)
    (fun q _ => mem_range.mpr (show min (J q) 4 < 5 by omega)) leafRatio
  change (∏i ∈ range 5, ∏q ∈ fibers i, leafRatio q) = _ at eq
  rw [←eq]
  refine combined.trans_eq ?_
  norm_num [Finset.prod_range_succ]

/- All paths beyond the cutoff terminate either at a bounded ordinary prime or on a pure row.
The gains of the former are charged to distinct bounded ordinary primes. -/
theorem large_tail (P W : Finset ℕ) (hW : W.card ≤ 143)
    (hcover : ∀ p∈P, p ≤ endpoint → p ∈ W)
    (hP : ∀ q∈P, q.Prime ∧ q≠2)
    (hShift : ∀ q∈P, ∀ r : ℕ, r.Prime → r≠2 → r≠257 → r∣q+1 → r∈P)
    (hOnce : ∀ r : ℕ, r.Prime → r≠2 → r≠257 → ∀ p∈P,∀ q∈P, r∣p+1 → r∣q+1 → p=q) :
    ∏q ∈ P.filter (fun q => 100000000 < q), primeRatio q ≤ (250001:ℚ)/250000 := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({257} : Finset ℕ)
  let Q := P.filter (fun q => endpoint < q)
  let L := Q.filter (fun q => g q ∉ Q)
  let R := L.filter (fun q => g q ≠ 1)
  let Z := L.filter (fun q => g q = 1)
  have qP {q : ℕ} (h : q ∈ Q) : q ∈ P := (mem_filter.mp h).1
  have qB {q : ℕ} (h : q ∈ Q) : endpoint < q := (mem_filter.mp h).2
  have gprime {q} (h : g q ≠ 1) : (g q).Prime ∧ g q ≠ 2 ∧ g q ≠ 257 := by
    simpa using (hg q).2.2.1 h
  have ginj {q r} (hq : q∈P) (hr : r∈P) (hn : g q ≠ 1) (eq : g q = g r) : q = r := by
    obtain ⟨pr,n2,nz⟩ := gprime hn
    exact hOnce _ pr n2 nz _ hq _ hr (hg q).1 (eq ▸ (hg r).1)
  have hpath : ∏q∈Q,primeRatio q ≤ ∏q∈L,leafRatio q := by
    apply path_bound g leafRatio Q.card Q rfl (fun p hp => (hP p (qP hp)).1.pos)
    · intro p hp hc
      have pc := hP _ (qP hc)
      have pp := hP _ (qP hp)
      have := two_mul_le pc.1 pc.2 pp.1 pp.2 (hg p).1
      have := pc.1.two_le
      omega
    · intro q hq r hr hgr he
      exact ginj (qP hq) (qP hr) (fun ee => Nat.not_prime_one (ee ▸ (hP _ (qP hgr)).1)) he
    · intro q hq
      exact one_add_le_B (hP q (qP hq)).1.two_le
    · intro p hp hc
      have pc := hP _ (qP hc)
      have pp := hP _ (qP hp)
      exact B_step pc.1.two_le (two_mul_le pc.1 pc.2 pp.1 pp.2 (hg p).1)
  have into (q : ℕ) (hq : q ∈ R) : g q ∈ W := by
    obtain ⟨hqL,hn⟩ := mem_filter.mp hq
    obtain ⟨hqQ,hgQ⟩ := mem_filter.mp hqL
    obtain ⟨pr,n2,nz⟩ := gprime hn
    have whole := hShift _ (qP hqQ) _ pr n2 nz (hg q).1
    apply hcover _ whole
    by_contra! bad
    exact hgQ (mem_filter.mpr ⟨whole,bad⟩)
  have nR : R.card ≤ 143 := by
    have hinj : Set.InjOn g (R : Set ℕ) := by
      intro p hp q hq ee
      exact ginj (qP (mem_filter.mp (mem_filter.mp hp).1).1)
        (qP (mem_filter.mp (mem_filter.mp hq).1).1) (mem_filter.mp hp).2 ee
    have within : R.image g ⊆ W := by
      intro r hr
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      exact into q hq
    exact (Finset.card_image_of_injOn hinj ▸ Finset.card_le_card within).trans hW
  have Rbd : ∏q∈R,leafRatio q ≤ ((100000001:ℚ)/99999999)^143 := by
    apply prod_le_pow_of_card (by norm_num) _ nR
    intro q hq
    have hqb := qB (mem_filter.mp (mem_filter.mp hq).1).1
    change 100000000 < q at hqb
    exact ⟨B_nonneg (by omega), (B_anti (a:=100000000) (b:=q) (by decide) (by omega)).trans_eq (by norm_num)⟩
  have Zbd := pure_tail Z (fun q hq => qB (mem_filter.mp (mem_filter.mp hq).1).1) (by
    intro q hq
    obtain ⟨hqL,hgone⟩ := mem_filter.mp hq
    have hqP := qP (mem_filter.mp hqL).1
    obtain ⟨k,j,e⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
      (fun c hc h2 hd => Finset.mem_singleton.mp ((hg q).2.1 hgone c hc h2 hd))
    refine ⟨k,j,?_,e⟩
    by_contra! bad
    have k0 : k = 0 := by omega
    rw [k0,pow_zero,one_mul] at e
    have even : 2 ∣ q+1 := even_iff_two_dvd.mp ((hP q hqP).1.odd_of_ne_two (hP q hqP).2).add_one
    exact (by decide : ¬2∣257) (Nat.prime_two.dvd_of_dvd_pow (e ▸ even)))
  have parts : (∏q∈R,leafRatio q) * (∏q∈Z,leafRatio q) = ∏q∈L,leafRatio q := by
    simpa [R,Z] using (Finset.prod_filter_mul_prod_filter_not L (fun q => g q ≠ 1) leafRatio)
  change ∏q∈Q,primeRatio q ≤ _
  rw [←parts] at hpath
  refine hpath.trans ((mul_le_mul Rbd Zbd ?_ (by positivity)).trans ?_)
  · apply prod_nonneg
    intro q hq
    have := qB (mem_filter.mp (mem_filter.mp hq).1).1
    change 100000000 < q at this
    exact B_nonneg (by omega)
  · decide +kernel
end Allocation177

namespace Allocation177
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def edges (q : ℕ) : List ℕ := (([(5, [3]),(19, [5]),(223, [7]),(991, [31]),(1783, [223]),(3967, [31]),(7927, [991]),(7933, [3967]),(8221, [4111]),(16381, [8191]),(19531, [19]),(32887, [4111]),(37657, [19, 991]),(61441, [31, 991]),(63463, [7933]),(63487, [31]),(75391, [19, 31]),(126943, [3967]),(156217, [19, 4111]),(228223, [1783]),(253951, [31]),(262111, [8191]),(263071, [8221]),(312397, [19, 8221]),(491527, [61441]),(507901, [253951]),(524221, [262111]),(602983, [19, 3967]),(622477, [19, 16381]),(1015423, [7933]),(1019713, [31, 16447]),(1048447, [8191]),(1048573, [524287]),(1052287, [8221]),(1210921, [31, 19531]),(1244953, [622477]),(2029567, [991]),(2031103, [3967]),(2096893, [1048447]),(2104567, [263071]),(2411593, [19, 63463]),(2421841, [1210921]),(2499943, [19, 16447]),(2499967, [19531]),(2509861, [19]),(2968711, [19, 19531]),(3809341, [31, 61441]),(4074991, [991]),(4095037, [31]),(4194271, [131071]),(4209151, [8221]),(4226107, [4111]),(4843681, [2421841]),(4843687, [31, 19531]),(4980127, [19, 8191]),(4998823, [19, 32887]),(4998943, [156217]),(4999933, [2499967]),(7074943, [31, 1783]),(7864447, [61441]),(8123383, [1015423]),(8126401, [31, 131071]),(8126431, [253951]),(8418271, [263071]),(8451187, [8221]),(9345073, [19, 31, 7933]),(9640447, [19, 991]),(9648997, [19, 31, 8191]),(9650023, [19, 63487]),(9687361, [4843681]),(9687367, [1210921]),(9960217, [19, 262111]),(9996703, [312397]),(9997951, [19, 4111]),(11459431, [19, 75391]),(11874847, [19, 19531]),(15729151, [31, 991]),(15744961, [31, 253951]),(16248703, [126943]),(16248823, [2031103]),(16249951, [31, 16381]),(16252801, [8126401]),(16252861, [8126431]),(16294021, [991, 8221]),(16310401, [31, 263071]),(16315423, [31, 16447]),(16316353, [31, 263167]),(16777183, [524287]),(16904431, [4111]),(17345023, [19, 1783]),(18678367, [19, 31, 991]),(19278463, [19, 7927]),(19296817, [19, 31, 16381]),(19374727, [2421841]),(19999543, [2499943]),(22913353, [19, 602983]),(29212543, [228223]),(29326783, [1783]),(30474673, [31, 491527]),(32505727, [253951]),(32505793, [31, 524287]),(32620801, [16310401]),(33548287, [16381]),(33554167, [4194271]),(33673207, [4209151]),(37355743, [31, 37657]),(38593573, [31, 622477]),(38737351, [19, 31, 8221]),(39845887, [19]),(56599303, [31, 228223]),(64946143, [2029567]),(65003713, [31, 1048447]),(65011447, [8126431]),(65176087, [991, 8221]),(65241601, [32620801]),(65241607, [31, 263071]),(67108351, [131071]),(67346143, [2104567]),(67593061, [4111, 8221]),(72377497, [19, 31, 61441]),(74760583, [9345073]),(74787871, [31, 75391]),(77181823, [602983]),(77181913, [19, 2031103]),(77483443, [19, 3967]),(77498887, [9687361]),(77499007, [31, 19531]),(79682047, [19, 8191]),(80311471, [19531]),(88810597, [19, 31, 75391]),(92029957, [19, 2421841])] : List (ℕ × List ℕ)).lookup q).getD []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def desc (q : ℕ) : List ℕ := (([(3, [3]),(5, [3, 5]),(7, [7]),(19, [3, 5, 19]),(31, [31]),(223, [7, 223]),(991, [31, 991]),(1783, [7, 223, 1783]),(3967, [31, 3967]),(4111, [4111]),(7927, [31, 991, 7927]),(7933, [31, 3967, 7933]),(8191, [8191]),(8221, [4111, 8221]),(16381, [8191, 16381]),(16447, [16447]),(19531, [3, 5, 19, 19531]),(32887, [4111, 32887]),(37657, [3, 5, 19, 31, 991, 37657]),(61441, [31, 991, 61441]),(63463, [31, 3967, 7933, 63463]),(63487, [31, 63487]),(75391, [3, 5, 19, 31, 75391]),(126943, [31, 3967, 126943]),(131071, [131071]),(156217, [3, 5, 19, 4111, 156217]),(228223, [7, 223, 1783, 228223]),(253951, [31, 253951]),(262111, [8191, 262111]),(263071, [4111, 8221, 263071]),(263167, [263167]),(312397, [3, 5, 19, 4111, 8221, 312397]),(491527, [31, 991, 61441, 491527]),(507901, [31, 253951, 507901]),(524221, [8191, 262111, 524221]),(524287, [524287]),(528391, [528391]),(602983, [3, 5, 19, 31, 3967, 602983]),(622477, [3, 5, 19, 8191, 16381, 622477]),(1015423, [31, 3967, 7933, 1015423]),(1019713, [31, 16447, 1019713]),(1048447, [8191, 1048447]),(1048573, [524287, 1048573]),(1052287, [4111, 8221, 1052287]),(1210921, [3, 5, 19, 31, 19531, 1210921]),(1244953, [3, 5, 19, 8191, 16381, 622477, 1244953]),(2029567, [31, 991, 2029567]),(2031103, [31, 3967, 2031103]),(2096893, [8191, 1048447, 2096893]),(2104567, [4111, 8221, 263071, 2104567]),(2113567, [2113567]),(2411593, [3, 5, 19, 31, 3967, 7933, 63463, 2411593]),(2421841, [3, 5, 19, 31, 19531, 1210921, 2421841]),(2499943, [3, 5, 19, 16447, 2499943]),(2499967, [3, 5, 19, 19531, 2499967]),(2509861, [3, 5, 19, 2509861]),(2968711, [3, 5, 19, 19531, 2968711]),(3809341, [31, 991, 61441, 3809341]),(4074991, [31, 991, 4074991]),(4095037, [31, 4095037]),(4194271, [131071, 4194271]),(4209151, [4111, 8221, 4209151]),(4226107, [4111, 4226107]),(4843681, [3, 5, 19, 31, 19531, 1210921, 2421841, 4843681]),(4843687, [3, 5, 19, 31, 19531, 4843687]),(4980127, [3, 5, 19, 8191, 4980127]),(4998823, [3, 5, 19, 4111, 32887, 4998823]),(4998943, [3, 5, 19, 4111, 156217, 4998943]),(4999933, [3, 5, 19, 19531, 2499967, 4999933]),(7074943, [7, 31, 223, 1783, 7074943]),(7864447, [31, 991, 61441, 7864447]),(8123383, [31, 3967, 7933, 1015423, 8123383]),(8126401, [31, 131071, 8126401]),(8126431, [31, 253951, 8126431]),(8418271, [4111, 8221, 263071, 8418271]),(8451187, [4111, 8221, 8451187]),(9345073, [3, 5, 19, 31, 3967, 7933, 9345073]),(9640447, [3, 5, 19, 31, 991, 9640447]),(9648997, [3, 5, 19, 31, 8191, 9648997]),(9650023, [3, 5, 19, 31, 63487, 9650023]),(9687361, [3, 5, 19, 31, 19531, 1210921, 2421841, 4843681, 9687361]),(9687367, [3, 5, 19, 31, 19531, 1210921, 9687367]),(9960217, [3, 5, 19, 8191, 262111, 9960217]),(9996703, [3, 5, 19, 4111, 8221, 312397, 9996703]),(9997951, [3, 5, 19, 4111, 9997951]),(11459431, [3, 5, 19, 31, 75391, 11459431]),(11874847, [3, 5, 19, 19531, 11874847]),(15729151, [31, 991, 15729151]),(15744961, [31, 253951, 15744961]),(16248703, [31, 3967, 126943, 16248703]),(16248823, [31, 3967, 2031103, 16248823]),(16249951, [31, 8191, 16381, 16249951]),(16252801, [31, 131071, 8126401, 16252801]),(16252861, [31, 253951, 8126431, 16252861]),(16294021, [31, 991, 4111, 8221, 16294021]),(16310401, [31, 4111, 8221, 263071, 16310401]),(16315423, [31, 16447, 16315423]),(16316353, [31, 263167, 16316353]),(16777183, [524287, 16777183]),(16842751, [16842751]),(16904431, [4111, 16904431]),(17345023, [3, 5, 7, 19, 223, 1783, 17345023]),(18678367, [3, 5, 19, 31, 991, 18678367]),(19278463, [3, 5, 19, 31, 991, 7927, 19278463]),(19296817, [3, 5, 19, 31, 8191, 16381, 19296817]),(19374727, [3, 5, 19, 31, 19531, 1210921, 2421841, 19374727]),(19999543, [3, 5, 19, 16447, 2499943, 19999543]),(22913353, [3, 5, 19, 31, 3967, 602983, 22913353]),(29212543, [7, 223, 1783, 228223, 29212543]),(29326783, [7, 223, 1783, 29326783]),(30474673, [31, 991, 61441, 491527, 30474673]),(32505727, [31, 253951, 32505727]),(32505793, [31, 524287, 32505793]),(32620801, [31, 4111, 8221, 263071, 16310401, 32620801]),(33548287, [8191, 16381, 33548287]),(33554167, [131071, 4194271, 33554167]),(33673207, [4111, 8221, 4209151, 33673207]),(37355743, [3, 5, 19, 31, 991, 37657, 37355743]),(38593573, [3, 5, 19, 31, 8191, 16381, 622477, 38593573]),(38737351, [3, 5, 19, 31, 4111, 8221, 38737351]),(39845887, [3, 5, 19, 39845887]),(56599303, [7, 31, 223, 1783, 228223, 56599303]),(64946143, [31, 991, 2029567, 64946143]),(65003713, [31, 8191, 1048447, 65003713]),(65011447, [31, 253951, 8126431, 65011447]),(65176087, [31, 991, 4111, 8221, 65176087]),(65241601, [31, 4111, 8221, 263071, 16310401, 32620801, 65241601]),(65241607, [31, 4111, 8221, 263071, 65241607]),(67108351, [131071, 67108351]),(67346143, [4111, 8221, 263071, 2104567, 67346143]),(67593061, [4111, 8221, 67593061]),(72377497, [3, 5, 19, 31, 991, 61441, 72377497]),(74760583, [3, 5, 19, 31, 3967, 7933, 9345073, 74760583]),(74787871, [3, 5, 19, 31, 75391, 74787871]),(77181823, [3, 5, 19, 31, 3967, 602983, 77181823]),(77181913, [3, 5, 19, 31, 3967, 2031103, 77181913]),(77483443, [3, 5, 19, 31, 3967, 77483443]),(77498887, [3, 5, 19, 31, 19531, 1210921, 2421841, 4843681, 9687361, 77498887]),(77499007, [3, 5, 19, 31, 19531, 77499007]),(79682047, [3, 5, 19, 8191, 79682047]),(80311471, [3, 5, 19, 19531, 80311471]),(88810597, [3, 5, 19, 31, 75391, 88810597]),(92029957, [3, 5, 19, 31, 19531, 1210921, 2421841, 92029957])] : List (ℕ × List ℕ)).lookup q).getD []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def labels : List ℕ := [3, 5, 7, 19, 31, 223, 991, 1783, 3967, 4111, 7927, 7933, 8191, 8221, 16381, 16447, 19531, 32887, 37657, 61441, 63463, 63487, 75391, 126943, 131071, 156217, 228223, 253951, 262111, 263071, 263167, 312397, 491527, 524287, 602983, 622477, 1015423, 1048447, 1210921, 2029567, 2031103, 2104567, 2421841, 2499943, 2499967, 4194271, 4209151, 4843681, 8126401, 8126431, 9345073, 9687361, 16310401, 32620801]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def weightProd (S : Finset ℕ) : ℚ := ∏q∈S, (1+1/(q:ℚ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def seedError : ℚ := 1000000000001/1000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def largeError : ℚ := 250001/250000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def witness (p q r : ℕ) : Bool := r != 2 && r != 257 && (p+1)%r==0 &&
  (q+1)%r==0 && labels.contains r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def conflict (S : Finset ℕ) : Bool := decide (∃p∈S,∃q∈S,p≠q ∧
  (edges p).any (witness p q) = true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def compatible (S O N : Finset ℕ) (aim : ℚ) (q : ℕ) : Bool :=
  let D := (desc q).toFinset
  decide (Disjoint D O ∧ Disjoint D N ∧ conflict (S∪O∪D) = false ∧ weightProd (S∪D) < aim)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def upperCheck (S O N : Finset ℕ) (aim : ℚ) (pool : List ℕ) : Bool :=
  possible.all (fun q => pool.contains q || !(compatible S O N aim q)) &&
    decide (seedError * (weightProd pool.toFinset * largeError) < aim)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
abbrev Closed (X : Finset ℕ) := ∀q∈X,∀r:ℕ,r.Prime → r≠2 → r≠257 → r∣q+1 → r∈X
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
abbrev Unique (P : Finset ℕ) := ∀r:ℕ,r.Prime → r≠2 → r≠257 → ∀p∈P,∀q∈P,r∣p+1 → r∣q+1 → p=q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
inductive Policy where
  | clash
  | lowLeft
  | lowRight
  | upLeft (pool : List ℕ)
  | upRight (pool : List ℕ)
  | split (q : ℕ) (left right absent : Policy)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def checked (x y : ℚ) (A B N : Finset ℕ) : Policy → Bool
  | .clash => decide (¬Disjoint A B ∨ ¬Disjoint (A∪B) N ∨ conflict (A∪B) = true)
  | .lowLeft => decide (x ≤ weightProd A)
  | .lowRight => decide (y ≤ weightProd B)
  | .upLeft s => upperCheck A B N x s
  | .upRight s => upperCheck B A N y s
  | .split q left right absent => possible.contains q &&
    checked x y (A∪(desc q).toFinset) B N left &&
    checked x y A (B∪(desc q).toFinset) N right &&
    checked x y A B (insert q N) absent

end Allocation177

namespace Allocation177
open Finset

/- Trial division needs only potential divisors through the square root. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def trial (q : ℕ) : Bool := 1<q && (List.range (q.sqrt+1)).all
  (fun m => m≤1 || q%m != 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem prime_of_trial {q : ℕ} (ok : trial q=true) : q.Prime := by
  have parts := Bool.and_eq_true_iff.mp ok
  have lo : 1<q := of_decide_eq_true parts.1
  by_contra bad
  have sq := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega : 0<q) bad)
  have m := List.all_eq_true.mp parts.2 q.minFac (List.mem_range.mpr (by omega))
  have mpos := (Nat.minFac_prime (show q≠1 by omega)).two_le
  have dv := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q)
  simpa [show ¬ q.minFac ≤ 1 by omega,dv] using m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem label_prime {q : ℕ} (hm : q∈labels) : q.Prime := by
  have checked : labels.all trial = true := by decide +kernel
  exact prime_of_trial (List.all_eq_true.mp checked q hm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def pathCheck (q r : ℕ) : Bool := r == q || (edges q).any (fun s =>
  s < q && possible.contains s && s != 2 && s != 257 && (q+1)%s==0 &&
    (desc s).contains r && labels.contains s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem paths_checked : possible.all (fun q => (desc q).all (pathCheck q)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem descendants_closed {X : Finset ℕ}
    (h : ∀ q ∈ X, ∀ r : ℕ, r.Prime → r≠2 → r≠257 → r∣q+1 → r∈X) :
    ∀ q ∈ possible, q∈X → ∀r∈desc q, r∈X := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hw hq r hr
    have v := List.all_eq_true.mp (List.all_eq_true.mp paths_checked q hw) r hr
    simp only [pathCheck,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
      List.contains_iff_mem,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at v
    rcases v with eq | ⟨s,_,⟨⟨⟨⟨⟨hs,sw⟩,sn⟩,sz⟩,sd⟩,sr⟩,sp⟩
    · simpa [eq] using hq
    · exact ih s hs sw (h q hq s (label_prime sp) sn sz (Nat.dvd_of_mod_eq_zero sd)) r sr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem weight_mono {S T : Finset ℕ} (h : S⊆T) : weightProd S ≤ weightProd T := by
  apply Finset.prod_le_prod_of_subset_of_one_le h (fun q _ => by positivity)
  intro q _ _
  have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem weight_pos (S : Finset ℕ) : 0 < weightProd S :=
  Finset.prod_pos fun _ _ => by positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem conflict_false {P V : Finset ℕ} (h : V⊆P) (uniq : Unique P) : conflict V = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨p,hp,q,hq,ne,hany⟩ := of_decide_eq_true yes
  obtain ⟨r,_,bad⟩ := List.any_eq_true.mp hany
  simp only [witness,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at bad
  obtain ⟨⟨⟨⟨n2,nz⟩,dp⟩,dq⟩,pr⟩ := bad
  exact ne (uniq r (label_prime pr) n2 nz p (h hp) q (h hq) (Nat.dvd_of_mod_eq_zero dp) (Nat.dvd_of_mod_eq_zero dq))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem upper_impossible {P X Y S O N : Finset ℕ} {aim : ℚ} {pool : List ℕ}
    (subX : X⊆P) (subY : Y⊆P) (dis : Disjoint X Y)
    (hs : S⊆X) (ho : O⊆Y) (hn : Disjoint P N)
    (cl : Closed X) (uniq : Unique P)
    (hw : ∀q∈P,q≤cutoff → q∈possible)
    (lo : weightProd X < aim) (hi : aim ≤ seedError*weightProd X)
    (tail : weightProd (P.filter (fun q => cutoff<q)) ≤ largeError)
    (hc : upperCheck S O N aim pool = true) : False := by
  have chk := Bool.and_eq_true_iff.mp hc
  have small : X.filter (fun q => q≤cutoff) ⊆ pool.toFinset := by
    intro q hq
    obtain ⟨hqX,qB⟩ := mem_filter.mp hq
    have wq := hw q (subX hqX) qB
    have pure : (desc q).toFinset ⊆ X := by
      intro r hr
      exact descendants_closed cl q wq hqX r (List.mem_toFinset.mp hr)
    have good : compatible S O N aim q = true := by
      apply decide_eq_true
      refine ⟨Finset.disjoint_left.mpr (fun r hr he => Finset.disjoint_left.mp dis (pure hr) (ho he)),
        Finset.disjoint_left.mpr (fun r hr he => Finset.disjoint_left.mp hn (subX (pure hr)) he),
        conflict_false ?_ uniq, (weight_mono (union_subset hs pure)).trans_lt lo⟩
      exact union_subset (union_subset (hs.trans subX) (ho.trans subY)) (pure.trans subX)
    have accepted := List.all_eq_true.mp chk.1 q wq
    simpa [good] using accepted
  have big : X.filter (fun q => cutoff<q) ⊆ P.filter (fun q => cutoff<q) := by
    intro q hq
    exact mem_filter.mpr ⟨subX (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have parts : weightProd (X.filter (fun q => q≤cutoff)) * weightProd (X.filter (fun q => cutoff<q)) = weightProd X := by
    simpa [weightProd] using Finset.prod_filter_mul_prod_filter_not X (fun q => q≤cutoff) (fun q => (1+1/(q:ℚ)))
  have upper := mul_le_mul (weight_mono small) ((weight_mono big).trans tail) (weight_pos _).le (weight_pos _).le
  rw [parts] at upper
  have le := hi.trans (mul_le_mul_of_nonneg_left upper (by norm_num [seedError]))
  exact (not_lt_of_ge le) (of_decide_eq_true chk.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked_impossible {P X Y : Finset ℕ} {x y : ℚ} (plan : Policy)
    (part : X∪Y=P) (dis : Disjoint X Y) (cx : Closed X) (cy : Closed Y) (uniq : Unique P)
    (hw : ∀q∈P,q≤cutoff → q∈possible)
    (lx : weightProd X < x) (ly : weightProd Y < y)
    (ux : x ≤ seedError*weightProd X) (uy : y ≤ seedError*weightProd Y)
    (tail : weightProd (P.filter (fun q => cutoff<q)) ≤ largeError)
    {A B N : Finset ℕ} (ha : A⊆X) (hb : B⊆Y) (hn : Disjoint P N) (ok : checked x y A B N plan = true) : False := by
  have sx : X⊆P := part ▸ subset_union_left
  have sy : Y⊆P := part ▸ subset_union_right
  induction plan generalizing A B N with
  | clash =>
    rcases of_decide_eq_true ok with cl | no | bad
    · exact cl (Finset.disjoint_left.mpr (fun r hr hz => Finset.disjoint_left.mp dis (ha hr) (hb hz)))
    · exact no (Finset.disjoint_left.mpr (fun r hr hz => Finset.disjoint_left.mp hn
        (union_subset (ha.trans sx) (hb.trans sy) hr) hz))
    · have cf := conflict_false (union_subset (ha.trans sx) (hb.trans sy)) uniq
      simp [cf] at bad
  | lowLeft => exact (not_le_of_gt ((weight_mono ha).trans_lt lx)) (of_decide_eq_true ok)
  | lowRight => exact (not_le_of_gt ((weight_mono hb).trans_lt ly)) (of_decide_eq_true ok)
  | upLeft pool => exact upper_impossible sx sy dis ha hb hn cx uniq hw lx ux tail ok
  | upRight pool => exact upper_impossible sy sx dis.symm hb ha hn cy uniq hw ly uy tail ok
  | split q left right absent il ir ino =>
    simp only [checked,Bool.and_eq_true,List.contains_iff_mem] at ok
    obtain ⟨⟨⟨wq,hl⟩,hr⟩,hno⟩ := ok
    by_cases qx : q∈X
    · apply il (union_subset ha ?_) hb hn hl
      intro r h
      exact descendants_closed cx q wq qx r (List.mem_toFinset.mp h)
    by_cases qy : q∈Y
    · apply ir ha (union_subset hb ?_) hn hr
      intro r h
      exact descendants_closed cy q wq qy r (List.mem_toFinset.mp h)
    apply ino ha hb _ hno
    apply Finset.disjoint_left.mpr
    intro r hr h
    rcases mem_insert.mp h with eq | old
    · subst r
      rw [←part,mem_union] at hr
      exact hr.elim qx qy
    · exact Finset.disjoint_left.mp hn hr old

end Allocation177


namespace Allocation177

def picked (i : ℕ) (a b c : ℕ) : ℕ :=
  (if 4 ≤ i then a else 1) * (if i / 2 % 2 = 1 then b else 1) *
    (if i % 2 = 1 then c else 1)

def permits (d i : ℕ) : Bool :=
  decide (picked i 32 2048 32 * 257 ^ d < picked i 19 1783 31 * 2 ^ (8*d+1) ∧
    picked (7-i) 32 2048 32 * 2 ^ (8*d+1) < 2 * picked (7-i) 19 1783 31 * 257 ^ d)

def selected (d i : ℕ) : Bool :=
  (d == 44 && i == 4) || (d == 134 && i == 3) || (d == 142 && i == 2)

set_option maxRecDepth 2048 in
theorem census : (List.range 178).all (fun d => d == 0 ||
    (List.range 8).all (fun i => !(permits d i) || selected d i)) := by decide +kernel

theorem survivors {d i : ℕ} (hd : 1 ≤ d) (hD : d ≤ 177) (hi : i < 8)
    (hp : permits d i) :
    (d = 44 ∧ i = 4) ∨ (d = 134 ∧ i = 3) ∨ (d = 142 ∧ i = 2) := by
  have h := List.all_eq_true.mp census d (List.mem_range.mpr (by omega))
  have e0 : (d == 0) = false := by simp [show d ≠ 0 by omega]
  rw [e0] at h
  have u := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa [selected, hp, or_assoc] using u

theorem charge {d h : ℕ} (hd : 1 ≤ d) (hD : d ≤ 177)
    (hlo : 257 ^ d < 2 ^ h) (hhi : 2 ^ h < 2 * 257 ^ d) : h = 8*d+1 := by
  have finite : ∀ x ∈ List.range 178, (257 : ℕ)^x < 2^(8*x+1) := by decide +kernel
  have lim := finite d (List.mem_range.mpr (by omega))
  have base : 2^(8*d) ≤ (257:ℕ)^d := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have less : 8*d < h := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) bad
    omega
  have strict : (2:ℕ)^h < 2^(8*d+2) := by
    calc
      (2:ℕ)^h < 2 * 257^d := hhi
      _ < 2 * 2^(8*d+1) := by omega
      _ = 2^(8*d+2) := by rw [show 8*d+2 = (8*d+1)+1 by omega, pow_succ]; omega
  have upper : h < 8*d+2 := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) bad
    omega
  omega

end Allocation177

namespace Allocation177
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def groupLeft : Finset ℕ := {3,5,19}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def groupRight : Finset ℕ := {7,223,1783}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def groupSingle : Finset ℕ := {31}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def initial (i : ℕ) : Finset ℕ := ((if 4 ≤ i then groupLeft else ∅) ∪
  (if i / 2 % 2 = 1 then groupRight else ∅)) ∪ (if i % 2 = 1 then groupSingle else ∅)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def aim (d : ℕ) : ℚ := (2:ℚ)^(8*d+1)/257^d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def otherAim (d : ℕ) : ℚ := (2*(257:ℚ)^d)/2^(8*d+1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem small_products : ∀i∈List.range 8,
    weightProd (initial i) = (picked i 32 2048 32 : ℚ)/(picked i 19 1783 31 : ℕ) ∧
    0<picked i 19 1783 31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem permit_of_initial {d i : ℕ} (hi : i<8)
    (hl : weightProd (initial i) < aim d)
    (hr : weightProd (initial (7-i)) < otherAim d) : permits d i := by
  obtain ⟨et,pt⟩ := small_products i (List.mem_range.mpr hi)
  obtain ⟨es,ps⟩ := small_products (7-i) (List.mem_range.mpr (by omega))
  rw [et] at hl
  rw [es] at hr
  have lt := (div_lt_div_iff₀ (by exact_mod_cast pt) (by positivity : (0:ℚ)<257^d)).mp hl
  have rt := (div_lt_div_iff₀ (by exact_mod_cast ps) (by positivity : (0:ℚ)<2^(8*d+1))).mp hr
  apply decide_eq_true
  constructor
  · rw [mul_comm ((2:ℚ)^(8*d+1))] at lt
    exact_mod_cast lt
  · have castR : ((picked (7-i) 32 2048 32:ℕ):ℚ)*2^(8*d+1) <
        2*((picked (7-i) 19 1783 31:ℕ):ℚ)*257^d := by linarith only [rt]
    exact_mod_cast castR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def policy44 : Policy := (.split 991 .clash (.split 4111 (.split 7927 .clash (.upRight [7, 31, 223, 991, 1783, 7927, 16447, 131071, 228223, 263167, 524287, 528391, 1048573, 2113567, 4194271, 16777183, 16842751, 29212543, 29326783, 33554167, 67108351]) (.split 8191 .lowLeft (.split 16381 .clash (.upRight [7, 31, 223, 991, 1783, 8191, 16381, 131071, 228223, 263167, 524287, 528391, 1048573, 2029567, 2113567, 4074991, 4194271, 16777183, 16842751, 29212543, 29326783, 33548287, 33554167, 64946143, 67108351]) (.upRight [7, 31, 223, 991, 1783, 8191, 16447, 131071, 228223, 262111, 263167, 524221, 524287, 528391, 1048447, 1048573, 2029567, 2096893, 2113567, 4074991, 4194271, 16777183, 16842751, 29212543, 29326783, 33554167, 64946143, 67108351])) (.upRight [7, 31, 223, 991, 1783, 16447, 131071, 228223, 263167, 524287, 528391, 1048573, 2029567, 2113567, 4074991, 4194271, 16777183, 16842751, 29212543, 29326783, 33554167, 64946143, 67108351]))) .lowRight (.split 7927 .clash (.upRight [7, 31, 223, 991, 1783, 7927, 16447, 131071, 228223, 263167, 524287, 528391, 1048573, 2113567, 4194271, 16777183, 16842751, 29212543, 29326783, 33554167, 67108351]) (.split 8191 (.upRight [7, 31, 223, 991, 1783, 16447, 131071, 228223, 263167, 524287, 528391, 1048573, 2029567, 2113567, 4074991, 4194271, 16777183, 16842751, 29212543, 29326783, 33554167, 64946143, 67108351]) (.upLeft [3, 5, 19, 16447, 19531, 131071, 263167, 524287, 528391, 1048573, 2113567, 2499943, 2499967, 2509861, 4194271, 4999933, 16777183, 16842751, 19999543, 33554167, 39845887, 67108351, 80311471]) (.upLeft [3, 5, 19, 16447, 19531, 131071, 263167, 524287, 528391, 1048573, 2113567, 2499943, 2499967, 2509861, 4194271, 4999933, 16777183, 16842751, 19999543, 33554167, 39845887, 67108351, 80311471])))) (.upRight [7, 31, 223, 1783, 3967, 4111, 7933, 8191, 8221, 16381, 16447, 32887, 63463, 63487, 126943, 131071, 228223, 253951, 262111, 263071, 263167, 507901, 524221, 524287, 528391, 1015423, 1019713, 1048447, 1048573, 1052287, 2031103, 2096893, 2104567, 2113567, 4095037, 4194271, 4209151, 4226107, 7074943, 8123383, 8126401, 8126431, 8418271, 8451187, 16248703, 16248823, 16249951, 16252801, 16252861, 16310401, 16315423, 16316353, 16777183, 16842751, 16904431, 29212543, 29326783, 32505727, 32505793, 32620801, 33548287, 33554167, 33673207, 56599303, 65003713, 65011447, 65241601, 65241607, 67108351, 67346143]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem verified44 : checked (aim 44) (otherAim 44) (initial 4) (initial 3) ∅ policy44 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def policy134 : Policy := (.upRight [3, 5, 19, 4111, 8191, 8221, 16381, 16447, 19531, 32887, 131071, 156217, 262111, 263071, 263167, 312397, 524221, 524287, 528391, 622477, 1048447, 1048573, 1052287, 1244953, 2096893, 2104567, 2113567, 2499943, 2499967, 2509861, 4194271, 4209151, 4226107, 4980127, 4998823, 4998943, 4999933, 8418271, 8451187, 9960217, 9996703, 9997951, 16777183, 16842751, 16904431, 19999543, 33548287, 33554167, 33673207, 39845887, 67108351, 67346143, 79682047, 80311471])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem verified134 : checked (aim 134) (otherAim 134) (initial 3) (initial 4) ∅ policy134 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def policy142 : Policy := (.upLeft [7, 223, 1783, 4111, 8191, 8221, 16381, 16447, 32887, 131071, 228223, 262111, 263071, 263167, 524221, 524287, 528391, 1048447, 1048573, 1052287, 2096893, 2104567, 2113567, 4194271, 4209151, 4226107, 8418271, 8451187, 16777183, 16842751, 16904431, 29212543, 29326783, 33548287, 33554167, 33673207, 67108351, 67346143])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem verified142 : checked (aim 142) (otherAim 142) (initial 2) (initial 5) ∅ policy142 = true := by decide +kernel

end Allocation177

/-!
The source-component construction and its valuation identity below are adapted from
@jakearlen879's parent PR #52736, which credits the earlier binary-component construction
and @lewiszou's seed valuation. We retain both sides of the identity and prove that
every ordinary edge preserves its component in both directions.
-/
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
namespace Allocation177.Source
private def beta (p : ℕ) : ℚ := 1 + 1/p
private def weight (p : ℕ) : ℕ := (p+1).factorization 2
private theorem beta_nonneg (p : ℕ) : (0:ℚ) ≤ beta p := by
  unfold beta
  positivity

private def fromRepeatedSeed (P : Finset ℕ) (e p : ℕ) : Prop :=
  ∃ q ∈ P, q ∣ 1+257^e ∧
    Relation.ReflTransGen (fun r s => r ∈ P ∧ s ∈ P ∧ s ∣ r+1) q p

private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr

private theorem beta_as_div (p : ℕ) (hp : 0<p) :
    beta p = ((p:ℚ)+1)/(p:ℚ) := by
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold beta
  field_simp

private theorem product_ratio {T : Finset ℕ} (hT : ∀ p∈T, p.Prime) :
    (∏ p∈T,beta p) = (∏ p∈T,((p:ℚ)+1))/(∏ p∈T,(p:ℚ)) := by
  rw [← Finset.prod_div_distrib]
  exact prod_congr rfl fun p hp => beta_as_div p (hT p hp).pos

private theorem beta_one_le (p : ℕ) : (1:ℚ) ≤ beta p := by
  unfold beta
  linarith [(show 0 ≤ (1:ℚ)/(p:ℚ) by positivity)]

theorem full_abundance {P : Finset ℕ} {a e : ℕ} (hP : ∀p∈P,p.Prime)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p)) : ∏p∈P,beta p < 2 := by
  let A : ℚ := (2:ℚ)^a
  let C : ℚ := (257:ℚ)^e
  have Ecast : (A+1)*(1+C)*(∏p∈P,((p:ℚ)+1)) = 2*A*C*(∏p∈P,(p:ℚ)) := by
    simpa only [A,C,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_prod,pow_succ',mul_assoc] using congrArg (fun z : ℕ => (z:ℚ)) E
  have hPnz : ∏p∈P,(p:ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hP p hp).ne_zero
  have hA : 0<A := by dsimp [A]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hc : 0 < (A+1)*(1+C) := by positivity
  have hweighted : (A+1)*(1+C)*(∏p∈P,beta p) = 2*A*C := by
    rw [product_ratio hP, ← mul_div_assoc, div_eq_iff hPnz]
    exact Ecast
  apply (mul_lt_mul_iff_left₀ hc).mp
  rw [mul_comm (∏ p∈P, beta p), hweighted]
  nlinarith

private theorem balance_ratio {T : Finset ℕ} {c d : ℕ} (hp : ∀p∈T,p.Prime)
    (h : c*(∏p∈T,(p+1)) = d*(∏p∈T,p)) :
    (c:ℚ)*(∏p∈T,beta p) = (d:ℚ) := by
  have hn : ∏p∈T,(p:ℚ) ≠0 :=
    Finset.prod_ne_zero_iff.mpr fun p hin => by exact_mod_cast (hp p hin).ne_zero
  rw [product_ratio hp, ←mul_div_assoc, div_eq_iff hn]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_prod]
    using congrArg (fun z : ℕ => (z:ℚ)) h

noncomputable def repeatedDescendants (P : Finset ℕ) (e : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fromRepeatedSeed P e)


set_option maxRecDepth 1024 in
theorem source_sides {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (hSeed : (2^a+1).factorization 257=1) :
    let T := repeatedDescendants P e
    let U := P \ T
    let d := 1 + ∑p∈U,(p+1).factorization 257
    ∃ h : ℕ, (2:ℚ)^h/(257:ℚ)^d = (1+1/(257:ℚ)^e)*(∏p∈T,beta p) ∧
      2*(257:ℚ)^d/(2:ℚ)^h = (1+1/(2:ℚ)^a)*(∏p∈U,beta p) ∧
      (∀p∈P, ∀q∈P, q∣p+1 → (p∈T ↔ q∈T)) := by
  classical
  let C := 1+257^e
  let T := repeatedDescendants P e
  have sub : T⊆P := Finset.filter_subset _ _
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift, _, once, _, _, _, root, exclusive⟩ := facts primeP core E
  have hRoot {p : ℕ} (hp : p∈P) (hd : p∣C) : p∈T :=
    mem_filter.mpr ⟨hp,p,hp,hd,Relation.ReflTransGen.refl⟩
  have hShift {p q : ℕ} (hp : p∈T) (hq : q∈P) (hd : q∣p+1) : q∈T := by
    obtain ⟨hpP,r,hr,hrC,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,hr,hrC,path.tail ⟨hpP,hq,hd⟩⟩
  have hin {q : ℕ} (hq : q∈T) : q∣C ∨ ∃ p∈T,q∣p+1 := by
    obtain ⟨_,r,hr,hrC,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hrC
    | tail prev step => exact Or.inr ⟨_,mem_filter.mpr ⟨step.1,r,hr,hrC,prev⟩,step.2.2⟩
  let X := C * ∏p∈T,(p+1)
  have hC : C≠0 := by dsimp [C]; positivity
  have hTprod : ∏p∈T,(p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hX : X≠0 := mul_ne_zero hC hTprod
  have supp (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp257 : p≠257) : p∣X ↔ p∈T := by
    constructor
    · intro hd
      rcases hp.dvd_mul.mp hd with d | d
      · exact hRoot (root p hp hp2 (excl hp257) d) d
      · obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
        exact hShift hr (shift p hp hp2 (excl hp257) r (sub hr) hrd) hrd
    · intro h
      rcases hin h with d | ⟨r,hr,rd⟩
      · exact d.mul_right _
      · exact (rd.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hr)).mul_left C
  have hXdiv : X ∣ (2^a+1)*C*(∏p∈P,(p+1)) := mul_dvd_mul
    (dvd_mul_left C (2^a+1)) (prod_dvd_prod_of_subset T P (fun p : ℕ => p+1) sub)
  have hSimple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro hd
    obtain ⟨pr,ne2,nez⟩ := hP p (sub hp)
    exact S_sq primeP core E pr ne2 (excl nez) ((by simpa only [pow_two] using hd : p*p∣X).trans hXdiv)
  have hgroup := grouped hX (fun p hp => hP p (sub hp)) supp hSimple
  have hC257 : ¬257∣C := by
    dsimp [C]
    rw [add_comm,Nat.dvd_add_right (dvd_pow_self 257 he.ne')]
    decide
  have hCmod : C%4=2 := by
    dsimp [C]
    rw [Nat.add_mod,Nat.pow_mod,show (257:ℕ)%4=1 by decide,one_pow]
    decide
  have hC2d : 2∣C := Nat.dvd_of_mod_eq_zero (by omega)
  have hC2 : C.factorization 2=1 := by
    have lo := (Nat.prime_two.dvd_iff_one_le_factorization hC).mp hC2d
    have hi : ¬2 ≤ C.factorization 2 := by
      intro h
      have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization hC).mpr h
      change 4∣C at h4
      omega
    omega
  have fac257 := congrArg (fun x : ℕ => x.factorization 257) E
  have hPprod : ∏p∈P,(p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hPlain : ∏p∈P,p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hNo : 257∉P := fun hp => (hP 257 hp).2.2 rfl
  change ((2^a+1)*C*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at fac257
  rw [Nat.factorization_mul (by positivity : (2^a+1)*C ≠ 0) hPprod,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) hC,Finsupp.add_apply,
    hSeed,Nat.factorization_eq_zero_of_not_dvd hC257,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity : 2^(a+1)*257^e ≠ 0) hPlain,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^(a+1) ≠ 0) (by positivity : 257^e ≠ 0),
    Finsupp.add_apply, fact_pow_apply Nat.prime_two, fact_pow_apply hz,
    fact_prod_primes (fun p hp => (hP p hp).1) 257,
    if_neg hNo] at fac257
  norm_num at fac257
  have hX2 : X.factorization 2=(∑p∈T,weight p)+1 := by
    dsimp only [X,weight]
    rw [Nat.factorization_mul hC hTprod,Finsupp.add_apply,hC2,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),add_comm]
  have hX257 : X.factorization 257=∑p∈T,(p+1).factorization 257 := by
    dsimp only [X]
    rw [Nat.factorization_mul hC hTprod,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hC257,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),zero_add]
  rw [hX2,hX257] at hgroup
  let d := 1 + ∑ p∈P\T,(p+1).factorization 257
  have combined := Finset.sum_sdiff (s₁:=T) (s₂:=P) (f:=fun r : ℕ => (r+1).factorization 257) sub
  have de : d≤e := by dsimp [d]; omega
  have val : (∑p∈T,(p+1).factorization 257)=e-d := by dsimp [d]; omega
  rw [val] at hgroup
  have hB : (∏ p∈T,beta p) < 2 :=
    (prod_le_prod_of_subset_of_one_le sub (fun p _ => beta_nonneg p)
      (fun p _ _ => beta_one_le p)).trans_lt (full_abundance (fun p hp => (hP p hp).1) E)
  have part := balance_ratio (fun p hp => (hP p (sub hp)).1) hgroup
  have balanceQ : (∏ p∈T,beta p)*(1+(257:ℚ)^e) =
      (2:ℚ)^((∑p∈T,(p+1).factorization 2)+1)*(257:ℚ)^(e-d) := by
    simpa only [C,weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      mul_comm (1+(257:ℚ)^e)] using part

  let U := P \ T
  let h := (∑p∈T,(p+1).factorization 2)+1
  let A := (2:ℚ)^a
  let Z := (257:ℚ)^e
  let D := (257:ℚ)^d
  let H := (2:ℚ)^h
  let bx := ∏p∈T,beta p
  let byy := ∏p∈U,beta p
  have hA : 0<A := by dsimp [A]; positivity
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hH : 0<H := by dsimp [H]; positivity
  have leftRaw : bx*(1+Z)*D = H*Z := by
    change (∏p∈T,beta p)*(1+(257:ℚ)^e)*(257:ℚ)^d = (2:ℚ)^h*(257:ℚ)^e
    rw [balanceQ,mul_assoc,←pow_add,Nat.sub_add_cancel de]
  have leftResult : H/D=(1+1/Z)*bx := by
    field_simp [ne_of_gt hD,ne_of_gt hZ]
    linear_combination -leftRaw
  have allcast : (A+1)*(1+Z)*(∏p∈P,((p:ℚ)+1)) = 2*A*Z*(∏p∈P,(p:ℚ)) := by
    simpa only [A,Z,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_prod,pow_succ',mul_assoc] using congrArg (fun z : ℕ => (z:ℚ)) E
  have pne : ∏p∈P,(p:ℚ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hP p hp).1.ne_zero
  have both : (A+1)*(1+Z)*(∏p∈P,beta p) = 2*A*Z := by
    rw [product_ratio (fun p hp => (hP p hp).1), ←mul_div_assoc, div_eq_iff pne]
    exact allcast
  have splitprod : bx*byy=∏p∈P,beta p :=
    (mul_comm _ _).trans (Finset.prod_sdiff (f:=beta) sub)
  rw [←splitprod] at both
  have allResult : ((1+1/Z)*bx)*((1+1/A)*byy)=2 := by
    field_simp [ne_of_gt hA,ne_of_gt hZ]
    linear_combination both
  rw [←leftResult] at allResult
  have rightResult : 2*D/H=(1+1/A)*byy := by
    field_simp [ne_of_gt hD,ne_of_gt hA] at allResult
    field_simp [ne_of_gt hH,ne_of_gt hA]
    linear_combination -allResult
  refine ⟨h,leftResult,rightResult,?_⟩
  intro p hp q hq hd
  refine ⟨fun t => hShift t hq hd,?_⟩
  intro hqt
  rcases hin hqt with seed | ⟨r,hr,hqr⟩
  · exact False.elim ((exclusive q (hP q hq).1 (hP q hq).2.1 (excl (hP q hq).2.2) seed p hp) hd)
  · have eq := once q (hP q hq).1 (hP q hq).2.1 (excl (hP q hq).2.2)
        p hp r (sub hr) hd hqr
    exact eq ▸ hr

private theorem seed_check_prime : Nat.Prime 346637541139803649 := by
  refine lucas_primality _ (17 : ZMod 346637541139803649)
    (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 346637541139803649 - 1 =
      [2^9, 3^2, 7^1, 107^1, 257^1, 3221^1, 121327^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
      reduce_mod_char
      decide

/-
The fact that the binary seed has exactly one factor of 257 in this
residue class is already used by @lewiszou's registered reduction.
This shorter verification uses a single successor-square obstruction.
https://github.com/lefttosolve2/open-math-agents/commit/bc11e83b9796f4ba127a6cc5d1d0c01032cf87cb
-/
theorem binary_seed_valuation {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p)) (ha : a%16=8) :
    (2^a+1).factorization 257 = 1 := by
  have hz : Nat.Prime 257 := by norm_num
  have hCore (p : ℕ) (hp : p.Prime) (hd : p∣257^e) : p∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp hz).mp (hp.dvd_of_dvd_pow hd))
  obtain ⟨_,root,_,_,_,square,_,_⟩ := facts hP hCore E
  have haFree : ¬257∣a := by
    rintro ⟨k,hk⟩
    have hkmod : k%16=8 := by
      simpa only [hk,Nat.mul_mod 257 k 16,show 257%16=1 by decide,one_mul,Nat.mod_mod] using ha
    have form : a=4112*(k/16)+2056 := by omega
    have face : a%(2*2056)=2056 := by rw [form]; omega
    have hsource : 1+2^2056 ∣ 2^a+1 := by
      simpa only [add_comm (2^a) 1] using one_add_pow_dvd_of_odd_mul (z:=2) face
    have hs : 346637541139803649 ∣ 1+2^2056 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      reduce_mod_char
    have hm := root _ seed_check_prime (by decide) (by decide) (hs.trans hsource)
    exact square 5 (by norm_num) (by decide) (by decide) _ hm (by decide)
  let m := a/8
  have ma : a=8*m := by dsimp [m]; omega
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hmFree : ¬257∣m := fun h => haFree (ma ▸ h.mul_left 8)
  letI : Fact (Nat.Prime 257) := ⟨hz⟩
  have vl := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1)
    (by decide) (by decide) (by decide) hm
  have ae : 2^a+1=256^m+1^m := by rw [ma,pow_mul,one_pow]; rfl
  rw [Nat.factorization_def _ hz, ae, vl, show 256+1=257 by decide,
    padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd hmFree, add_zero]

end Allocation177.Source


namespace Allocation177
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

/- The fixed ordinary primes form three inseparable blocks. -/
set_option maxRecDepth 1200 in
set_option maxHeartbeats 2000000 in
theorem choose_initial {P X Y : Finset ℕ} (part : X∪Y=P) (dis : Disjoint X Y)
    (forced : ∀q∈core, q∈P)
    (edge : ∀p∈P,∀q∈P,q∣p+1 → (p∈X ↔ q∈X)) :
    ∃i : ℕ, i< 8 ∧ initial i⊆X ∧ initial (7-i)⊆Y := by
  have ny {q : ℕ} (hq : q∈P) : q∈Y ↔ q∉X := by
    refine ⟨fun y x => Finset.disjoint_left.mp dis x y,?_⟩
    rw [←part,mem_union] at hq
    exact fun h => hq.resolve_left h
  have x5 := edge 5 (forced _ (by decide)) 3 (forced _ (by decide)) (by decide)
  have x19 := (edge 19 (forced _ (by decide)) 5 (forced _ (by decide)) (by decide)).trans x5
  have x223 := edge 223 (forced _ (by decide)) 7 (forced _ (by decide)) (by decide)
  have x1783 := (edge 1783 (forced _ (by decide)) 223 (forced _ (by decide)) (by decide)).trans x223
  have y3 := ny (forced 3 (by decide))
  have y5 := (ny (forced 5 (by decide))).trans x5.not
  have y19 := (ny (forced 19 (by decide))).trans x19.not
  have y7 := ny (forced 7 (by decide))
  have y223 := (ny (forced 223 (by decide))).trans x223.not
  have y1783 := (ny (forced 1783 (by decide))).trans x1783.not
  have y31 := ny (forced 31 (by decide))
  by_cases aa : 3∈X <;> by_cases bb : 7∈X <;> by_cases cc : 31∈X
  · refine ⟨7,by decide,?_,?_⟩ <;>
      simp [initial,groupLeft,groupRight,groupSingle,union_subset_iff,insert_subset_iff,singleton_subset_iff,x5,x19,x223,x1783,y3,y5,y19,y7,y223,y1783,y31,aa,bb,cc]
  · refine ⟨6,by decide,?_,?_⟩ <;>
      simp [initial,groupLeft,groupRight,groupSingle,union_subset_iff,insert_subset_iff,singleton_subset_iff,x5,x19,x223,x1783,y3,y5,y19,y7,y223,y1783,y31,aa,bb,cc]
  · refine ⟨5,by decide,?_,?_⟩ <;>
      simp [initial,groupLeft,groupRight,groupSingle,union_subset_iff,insert_subset_iff,singleton_subset_iff,x5,x19,x223,x1783,y3,y5,y19,y7,y223,y1783,y31,aa,bb,cc]
  · refine ⟨4,by decide,?_,?_⟩ <;>
      simp [initial,groupLeft,groupRight,groupSingle,union_subset_iff,insert_subset_iff,singleton_subset_iff,x5,x19,x223,x1783,y3,y5,y19,y7,y223,y1783,y31,aa,bb,cc]
  · refine ⟨3,by decide,?_,?_⟩ <;>
      simp [initial,groupLeft,groupRight,groupSingle,union_subset_iff,insert_subset_iff,singleton_subset_iff,x5,x19,x223,x1783,y3,y5,y19,y7,y223,y1783,y31,aa,bb,cc]
  · refine ⟨2,by decide,?_,?_⟩ <;>
      simp [initial,groupLeft,groupRight,groupSingle,union_subset_iff,insert_subset_iff,singleton_subset_iff,x5,x19,x223,x1783,y3,y5,y19,y7,y223,y1783,y31,aa,bb,cc]
  · refine ⟨1,by decide,?_,?_⟩ <;>
      simp [initial,groupLeft,groupRight,groupSingle,union_subset_iff,insert_subset_iff,singleton_subset_iff,x5,x19,x223,x1783,y3,y5,y19,y7,y223,y1783,y31,aa,bb,cc]
  · refine ⟨0,by decide,?_,?_⟩ <;>
      simp [initial,groupLeft,groupRight,groupSingle,union_subset_iff,insert_subset_iff,singleton_subset_iff,x5,x19,x223,x1783,y3,y5,y19,y7,y223,y1783,y31,aa,bb,cc]

/- The fixed seven-prime minimum is the support cutoff identified by @Draconna. -/
set_option maxRecDepth 1200 in
set_option maxHeartbeats 2000000 in
private theorem core_floor {P : Finset ℕ} (hP : ∀q∈P,q.Prime) (fixed : ∀q∈core,q∈P)
    (total : weightProd P< 2) : ∀q∈P,q∈core ∨ 651≤ q := by
  intro q hq
  by_cases hnew : q∈core
  · exact Or.inl hnew
  right
  by_contra! bad
  have fixedsub : core.toFinset ⊆ P := fun r hr => fixed r (List.mem_toFinset.mp hr)
  have hconst : weightProd core.toFinset = 2097152/1050187 := by decide +kernel
  have upper := (weight_mono (insert_subset hq fixedsub)).trans_lt total
  change weightProd (insert q core.toFinset)< 2 at upper
  rw [weightProd,prod_insert (by simpa using hnew)] at upper
  change (1+1/(q:ℚ))*weightProd core.toFinset < 2 at upper
  rw [hconst] at upper
  have positive : (0:ℚ)< q := by exact_mod_cast (hP q hq).pos
  have small : (q:ℚ)≤ 650 := by exact_mod_cast (show q≤ 650 by omega)
  have inv := one_div_le_one_div_of_le positive small
  linarith

set_option maxRecDepth 1200 in
set_option maxHeartbeats 2000000 in
private theorem seed_bounds {b k : ℕ} (pos : 0< b) (big : 1000000000000 ≤ b^k) :
    1< (1+1/(b:ℚ)^k) ∧ (1+1/(b:ℚ)^k)≤ seedError := by
  have bound : (1000000000000:ℚ)≤ (b:ℚ)^k := by exact_mod_cast big
  have bpos : 0< (b:ℚ) := by exact_mod_cast pos
  have pospow : 0< (b:ℚ)^k := pow_pos bpos _
  refine ⟨by linarith [one_div_pos.mpr pospow],?_⟩
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℚ)< 1000000000000) bound
  unfold seedError
  linarith

set_option maxRecDepth 4096 in
set_option maxRecDepth 1200 in
set_option maxHeartbeats 2000000 in
theorem exclude_large {P : Finset ℕ} {a e : ℕ}
    (prs : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : a%16=8) (amin : 24≤ a) (he : 0< e) (et : e%32=0)
    (fixed : ∀ q∈core,q∈P) (absent : ∀q∈P,q∉excluded)
    (budget : 1 + ∑p∈P\Source.repeatedDescendants P e,(p+1).factorization 257 ≤ 177) : False := by
  classical
  let X := Source.repeatedDescendants P e
  let Y := P \ X
  let d := 1+∑p∈Y,(p+1).factorization 257
  have dpos : 1≤ d := by dsimp [d]; omega
  have dbd : d≤ 177 := budget
  have sx : X⊆P := filter_subset _ _
  have sy : Y⊆P := sdiff_subset
  have part : X∪Y=P := union_sdiff_of_subset sx
  have dis : Disjoint X Y := disjoint_sdiff
  have p0 (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(prs p hp).1,(prs p hp).2.1⟩
  have pz : Nat.Prime 257 := by norm_num
  have nz (p : ℕ) (pr : p.Prime) (hd : p∣257^e) : p∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr pz).mp (pr.dvd_of_dvd_pow hd))
  obtain ⟨sh,binary,unique,_,_,squares,_,_⟩ := facts p0 nz E
  have shift : Closed P := fun q hq r pr n2 nr dv => sh r pr n2 (by simpa using nr) q hq dv
  have once : Unique P := fun r pr n2 nr => unique r pr n2 (by simpa using nr)
  have noSquare (q : ℕ) (hq : q∈P) (r : ℕ) (pr : r.Prime) (n2 : r≠2) (nr : r≠257) :
      ¬r^2∣q+1 := by simpa only [pow_two] using squares r pr n2 (by simpa using nr) q hq
  have occ (q : ℕ) (hq : q∈P) (qnew : q∉core) (r : ℕ) (hr : r∈claimed) : ¬r∣q+1 := by
    have used (s : ℕ) (hs : s∈core) (pr : r.Prime) (n2 : r≠2) (nr : r≠257)
        (hd : r∣s+1) (bad : r∣q+1) : False := qnew ((once r pr n2 nr q hq s (fixed s hs) bad hd) ▸ hs)
    simp [claimed] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact used 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact used 19 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact used 223 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact used 1783 (by decide) (by decide) (by decide) (by decide) (by decide)
  have total : weightProd P< 2 := Source.full_abundance (fun p hp => (prs p hp).1) E
  have floor := core_floor (fun p hp => (prs p hp).1) fixed total
  have high : 40≤ a := by
    by_contra! low
    have aa : a=24 := by omega
    have ordinary := binary 97 (by decide) (by decide) (by decide)
      (show 97∣2^a+1 by rw [aa]; decide)
    exact (by decide : ¬651≤ 97) ((floor 97 ordinary).resolve_left (by decide))
  have hw := large_cover p0 floor absent shift noSquare occ
  have tail : weightProd (P.filter (fun q => cutoff< q)) ≤ largeError :=
    large_tail P possible.toFinset (by decide +kernel) (fun p hp hb => List.mem_toFinset.mpr (hw p hp hb)) p0 shift once
  obtain ⟨h,li,ri,edge⟩ := Source.source_sides prs E he (Source.binary_seed_valuation p0 E ha)
  change (2:ℚ)^h/(257:ℚ)^d=(1+1/(257:ℚ)^e)*weightProd X at li
  change 2*(257:ℚ)^d/(2:ℚ)^h=(1+1/(2:ℚ)^a)*weightProd Y at ri
  have ex : Closed X := fun p hp r pr n2 nz hd =>
    (edge p (sx hp) r (shift p (sx hp) r pr n2 nz hd) hd).mp hp
  have ey : Closed Y := by
    intro p hp r pr n2 nz hd
    have rp := shift p (sy hp) r pr n2 nz hd
    exact mem_sdiff.mpr ⟨rp, fun rx => (mem_sdiff.mp hp).2 ((edge p (sy hp) r rp hd).mpr rx)⟩
  obtain ⟨i,hi,ix,iy⟩ := choose_initial part dis fixed edge
  have e32 : 32≤ e := by omega
  have eSeed := seed_bounds (by decide : 0< 257) ((show 1000000000000≤ 257^32 by decide).trans
    (Nat.pow_le_pow_right (by decide) e32))
  have aSeed := seed_bounds (by decide : 0< 2) ((show 1000000000000≤ 2^40 by decide).trans
    (Nat.pow_le_pow_right (by decide) high))
  have atLeast (S : Finset ℕ) : 1≤ weightProd S := by
    have := weight_mono (empty_subset S)
    simpa [weightProd] using this
  have wx : 0< weightProd X := by linarith [atLeast X]
  have wy : 0< weightProd Y := by linarith [atLeast Y]
  have lx : weightProd X < (2:ℚ)^h/(257:ℚ)^d := by
    rw [li]
    simpa using mul_lt_mul_of_pos_right eSeed.1 wx
  have ly : weightProd Y < 2*(257:ℚ)^d/(2:ℚ)^h := by
    rw [ri]
    simpa using mul_lt_mul_of_pos_right aSeed.1 wy
  have ux : (2:ℚ)^h/(257:ℚ)^d ≤ seedError*weightProd X := by
    rw [li]
    exact mul_le_mul_of_nonneg_right eSeed.2 wx.le
  have uy : 2*(257:ℚ)^d/(2:ℚ)^h ≤ seedError*weightProd Y := by
    rw [ri]
    exact mul_le_mul_of_nonneg_right aSeed.2 wy.le
  have lo := (atLeast X).trans_lt lx
  have other := (atLeast Y).trans_lt ly
  have loh : (257:ℚ)^d < (2:ℚ)^h := by simpa using (lt_div_iff₀ (by positivity)).mp lo
  have hih : (2:ℚ)^h < 2*(257:ℚ)^d := by simpa using (lt_div_iff₀ (by positivity)).mp other
  have heq := charge dpos dbd (by exact_mod_cast loh) (by exact_mod_cast hih)
  subst h
  have permit := permit_of_initial hi ((weight_mono ix).trans_lt lx) ((weight_mono iy).trans_lt ly)
  have close {t : Policy} (ok : checked (aim d) (otherAim d) (initial i) (initial (7-i)) ∅ t = true) :=
    checked_impossible t part dis ex ey once hw lx ly ux uy tail ix iy (Finset.disjoint_empty_right P) ok
  rcases survivors dpos dbd hi permit with ⟨ed,ei⟩ | ⟨ed,ei⟩ | ⟨ed,ei⟩
  · apply close (t:=policy44); simpa only [ed,ei] using verified44
  · apply close (t:=policy134); simpa only [ed,ei] using verified134
  · apply close (t:=policy142); simpa only [ed,ei] using verified142

end Allocation177

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open Allocation177

set_option maxRecDepth 2400 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R1.H1 := by
  classical
  intro e
  refine ⟨0,?_⟩
  intro n present no607 budget eqe
  obtain ⟨up,unique,modE,modA,amin,n3,n5,n7,no13,n19,n31,no37,no61,no127,no151,n223,n1783⟩ := present
  have pr257 : Nat.Prime 257 := by norm_num
  obtain ⟨zn,simple⟩ := simple_of_unique_repeated up.2.ne' unique
  have zpf := Nat.mem_primeFactors.mpr ⟨pr257,zn,up.2.ne'⟩
  obtain ⟨primeP,E⟩ := kernel_balance_one up zpf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have epos := pr257.factorization_pos_of_dvd up.2.ne' zn
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({257}:Finset ℕ))
  have prs (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(primeP p hp).1,(primeP p hp).2, fun eq => (mem_filter.mp hp).2 (mem_singleton.mpr eq)⟩
  have enter (q : ℕ) (pr : q.Prime) (n2 : q≠2) (nz : q≠257) (div : q∣n) : q∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pr,div,up.2.ne'⟩⟩,by simpa using nz⟩
  have fixed : ∀q∈core,q∈P := by
    intro q hq
    simp [core] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply enter _ (by norm_num) (by decide) (by decide) <;> assumption
  have absent : ∀q∈P,q∉excluded := by
    intro q hq he
    have dvd := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hq).1)
    simp [excluded] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  exact False.elim (exclude_large prs E modA amin epos modE fixed absent budget)

