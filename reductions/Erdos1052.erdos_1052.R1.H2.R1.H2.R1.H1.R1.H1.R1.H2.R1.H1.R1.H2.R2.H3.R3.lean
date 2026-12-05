import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2
import Mathlib.Tactic.NormNum.Prime

-- Credit: @natepol88-stack
-- Uses note #227332

/-!
The finite hypothesis tests ordered pairs of primes in the two donor intervals
for divisibility of a Fermat quotient. The second hypothesis requires a third
source prime at least 117804, distinct from the two classified simple primes.

For a closed pair x,y, each repeated prime receives one copy from its simple
source. The other copies can only come from the other repeated prime: an odd
period certificate excludes the binary component. LTE and the finite test give
e_x ≤ 2 + v_x(e_y) and the reverse inequality. The larger exponent is at most
12, so both exponents are 2. Now xy divides 1+x²+y², strictly between 2xy and
3xy, which is impossible.

The shared-donor cutoff and abundance contradiction are due to @NHLOCAL
(PR 53278). The distinct-donor classification is from PR 48701 and the
three-prime capacity and binary divisibility test are from PR 50355.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
theorem shared_window_donor {a b z : ℕ} (hab : a < b)
    (ha : (a+1 = 2*z ∧ z%3=1) ∨ (a+1 = 4*z ∧ z%3=2) ∨ (a+3=4*z ∧ z%3=1))
    (hb : (b+1 = 2*z ∧ z%3=1) ∨ (b+1 = 4*z ∧ z%3=2) ∨ (b+3=4*z ∧ z%3=1))
    (hz : 25000 ≤ z) (hi : b < 126943) (lo : 100000 ≤ b) :
    a + 1 = 2*z ∧ b = 2*a-1 ∧ 25001 ≤ z ∧ z ≤ 31736 ∧ z%3 = 1 := by
  omega
theorem donor_capacity {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (cap : (1+5/(x:ℚ))*(1+5/(y:ℚ)) ≤ 5001/5000) :
    25000*(x+y)+125000 ≤ x*y := by
  have hx' : (0:ℚ) < x := by exact_mod_cast hx
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  field_simp at cap
  exact_mod_cast (show (25000:ℚ)*((x:ℚ)+y)+125000 ≤ x*y by linarith only [cap])

theorem donor_floor {x y : ℕ} (hy : y ≤ 63472)
    (cap : 25000*(x+y)+125000 ≤ x*y) : 41249 ≤ x := by
  by_contra! h
  nlinarith [Nat.sub_add_cancel (show x ≤ 41248 by omega),
    Nat.mul_le_mul (show x ≤ 41248 by omega) (show y ≤ 63472 by omega)]
private theorem budget {S T : Finset ℕ} (hthin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000)
    (hT : T ⊆ S) : ∏ z ∈ T, (1+5/(z:ℚ)) ≤ 5001/5000 := by
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le hT (fun z _ => by positivity) ?_) hthin
  intro z _ _
  have : (0:ℚ) ≤ 5 / (z:ℚ) := by positivity
  linarith

namespace FermatBlocks

theorem odd_block_residue {p b : ℕ} (hp : 1 < p)
    (hb : 2^b % p = p-1) (hc : 2^(2*b) % p = 1) (k : ℕ) :
    2^((2*b)*k+b) % p = p-1 := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    have ex : (2*b)*(k+1)+b = ((2*b)*k+b)+(2*b) := by ring
    rw [ex, pow_add, Nat.mul_mod, ih, hc, Nat.mul_one]
    exact Nat.mod_eq_of_lt (by omega)

theorem exclude_odd_block {a n b p : ℕ} (hp : 1 < p) (hc : Nat.Coprime p 2)
    (hb : 2^b % p = p-1) (hperiod : 2^(2*b) % p = 1)
    (seed : 2^a+1 ∣ 2*n) (absent : ¬p∣n) (k : ℕ) :
    a ≠ (2*b)*k+b := by
  intro ha
  have hr : 2^a%p=p-1 := ha ▸ odd_block_residue hp hb hperiod k
  have hd : p ∣ 2^a+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hr, Nat.mod_eq_of_lt hp, Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.mod_self]
  exact absent (hc.dvd_of_dvd_mul_left (hd.trans seed))

theorem divisible_64 {a n : ℕ} (seed : 2^a+1 ∣ 2*n) (h16 : 16 ∣ a)
    (h32 : a % 64 ≠ 32) (absent : ¬65537∣n) : 64 ∣ a := by
  by_contra bad
  have ex : a = (2*16)*(a/32)+16 := by omega
  exact exclude_odd_block (by decide : 1 < 65537) (by decide)
    (by decide +kernel : 2^16 % 65537 = 65537-1) (by decide +kernel) seed absent (a/32) ex

end FermatBlocks
namespace ThinDonor

theorem budget {S T : Finset ℕ} (hthin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000)
    (hT : T ⊆ S) : ∏ z ∈ T, (1+5/(z:ℚ)) ≤ 5001/5000 := by
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le hT (fun z _ => by positivity) ?_) hthin
  intro z _ _
  have h : (0:ℚ) ≤ 5 / (z:ℚ) := by positivity
  linarith

theorem weight {z B : ℕ} (hz : 0 < z) (hB : z ≤ B) :
    1+5/(B:ℚ) ≤ 1+5/(z:ℚ) := by
  have hz' : (0:ℚ) < z := by exact_mod_cast hz
  exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) hz' (by exact_mod_cast hB)) _

theorem double {S : Finset ℕ} {x y t : ℕ}
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000)
    (floorS : ∀ z ∈ S, 25000 ≤ z)
    (hx : x ∈ S) (hy : y ∈ S) (ht : t ∈ S)
    (hb1 : x ≤ 63472) (hb2 : y ≤ 63472) (hxy : x ≠ y)
    (hxt : x ≠ t) (hyt : y ≠ t) : 117804 ≤ t := by
  by_contra! h
  have bt : t ≤ 117803 := by omega
  have pos {z} (hz : z ∈ S) : 0 < z := lt_of_lt_of_le (by decide : 0 < 25000) (floorS z hz)
  have cap := budget thin (T := {x,y,t})
    (Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr ht)))
  rw [Finset.prod_insert (by simp [hxy,hxt]), Finset.prod_pair hyt] at cap
  have wyt := mul_le_mul (weight (pos hy) hb2) (weight (pos ht) bt) (by positivity) (by positivity)
  have w := mul_le_mul (weight (pos hx) hb1) wyt (by positivity) (by positivity)
  have bad := le_trans w cap
  norm_num at bad

end ThinDonor
namespace SharedDonorBound

/- The shared donor classification is the H1 hypothesis of PR 48701 (see note 227332).
The largest compatible donor is 30859. -/

theorem core_info : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p.Prime ∧ p≠2 ∧ p≤19423 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem cutoff {z : ℕ} (hi : z≤31736) (hz : z.Prime) (hm : z%3=1)
    (hA : (2*z-1).Prime) (hB : (4*z-3).Prime) : z≤30859 := by
  by_contra! h
  let t : Fin 877 := ⟨z-30860, by omega⟩
  have tab : ∀ i : Fin 877, let w := 30860+i.val
      w%3=1 → w.minFac=w → (2*w-1).minFac=2*w-1 → (4*w-3).minFac≠4*w-3 := by
    decide +kernel
  have eq : 30860+t.val=z := by dsimp [t]; omega
  have test := tab t
  dsimp only at test
  rw [eq] at test
  exact test hm hz.minFac_eq hA.minFac_eq hB.minFac_eq

theorem enlarge {a b C D : ℕ} (ab : a≤b) (h : (a+1)*C<a*D) :
    (b+1)*C<b*D := by
  have cd : C≤D := by
    by_contra! bad
    have le := Nat.mul_le_mul_left a bad.le
    rw [Nat.add_mul] at h
    omega
  have e : a+(b-a)=b := by omega
  have e' : a+1+(b-a)=b+1 := by omega
  calc
    (b+1)*C = (a+1)*C+(b-a)*C := by rw [←Nat.add_mul,e']
    _ < a*D+(b-a)*D := Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_left _ cd)
    _ = b*D := by rw [←Nat.add_mul,e]

end SharedDonorBound
set_option maxHeartbeats 1000000 in
private theorem shared_bound : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    (∃ z ∈ S, 25001 ≤ z ∧ z ≤ 31736 ∧ z%3=1 ∧ window (2*z-1) ∧ window (4*z-3) ∧
      ∀ q, window q → q=2*z-1 ∨ q=4*z-3) →
    padicValNat 2 n ≤ A := by

  refine ⟨0,?_⟩
  intro n hn hns S hS had hprod h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hf h8191 h79 h163 h194 hexc
  dsimp only
  rintro ⟨z,hz,lo,hi,hm,⟨⟨agl,ap,ad,ans⟩,ahi⟩,⟨⟨bgl,bp,bd,bns⟩,bhi⟩,_⟩
  exfalso
  have cap := SharedDonorBound.cutoff hi ((hS z).mp hz).1 hm ap bp
  let a := 2*z-1
  let b := 4*z-3
  have amax : a≤61717 := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 cap) 1
  have bmax : b≤123433 := Nat.sub_le_sub_right (Nat.mul_le_mul_left 4 cap) 3
  have ab : a ≠ b := by dsimp only [a,b]; clear * - lo; omega
  have ev : 2∣n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨K,K',P,hP,hK,hKK,_,E,mem⟩ := setup7 hn hS ev
  have kp := K_pos (fun t ht => ⟨((hS t).mp ht).1,had t ht⟩) hK
  let core : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  have data : ∀p∈core, Nat.Prime p ∧ p≠2 ∧ p≤19423 := by
    exact SharedDonorBound.core_info
  have divides : ∀p∈core, p∣n := by
    intro p hp
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have dc : core ⊆ P := by
    intro p hp
    obtain ⟨pp,p2,small⟩ := data p hp
    exact (mem p).mpr ⟨pp,p2,divides p hp,fun ps => (by decide : ¬25000≤19423) ((hf p ps).trans small)⟩
  have ain : a∈P := (mem a).mpr ⟨ap,ne_of_gt (lt_of_le_of_lt (by decide : 2≤19423) agl),ad,fun h => ans ((hS a).mp h).2.2⟩
  have bin : b∈P := (mem b).mpr ⟨bp,ne_of_gt (lt_of_le_of_lt (by decide : 2≤19423) bgl),bd,fun h => bns ((hS b).mp h).2.2⟩
  have na : a∉core := fun h => (not_lt_of_ge (data a h).2.2) agl
  have nb : b∉core := fun h => (not_lt_of_ge (data b h).2.2) bgl
  have naa : a∉insert b core := by simp [ab,na]
  have lt := S_abund hP kp hKK E (Finset.insert_subset ain (Finset.insert_subset bin dc))
  rw [Finset.prod_insert naa,Finset.prod_insert nb,Finset.prod_insert naa,Finset.prod_insert nb] at lt
  have num : (∏p∈core,(p+1)) = 10566546700345005834240 := by dsimp only [core]; decide +kernel
  have den : (∏p∈core,p) = 5283401127708738688395 := by dsimp only [core]; decide +kernel
  rw [num,den] at lt
  have first : (a+1)*((b+1)*10566546700345005834240)<a*(2*(b*5283401127708738688395)) := by simpa only [mul_assoc,mul_comm,mul_left_comm] using lt
  have upA := SharedDonorBound.enlarge amax first
  have second : (b+1)*((61717+1)*10566546700345005834240)<b*(2*(61717*5283401127708738688395)) := by simpa only [mul_assoc,mul_comm,mul_left_comm] using upA
  have upB := SharedDonorBound.enlarge bmax second
  exact (by decide +kernel : ¬ ((123433+1)*((61717+1)*10566546700345005834240)<123433*(2*(61717*5283401127708738688395)))) upB
lemma source_valuation_bound {p q a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : 1 < q) (hcop : q.Coprime p) (ha : a ≠ 0) :
    (q ^ a + 1).factorization p ≤ (q ^ (p - 1) - 1).factorization p + a.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two hp2
  have hflt : p ∣ q ^ (p - 1) - 1 := by
    have hmod := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at hmod
    exact hmod.symm.dvd'
  have hpow : 1 < q^(p - 1) := Nat.one_lt_pow (by have := hp.two_le; omega) hq
  have hpos : 1 < (q ^ (p - 1) : ℕ)^ a := Nat.one_lt_pow ha hpow
  have hlte := padicValNat.pow_sub_pow (x := q ^ (p - 1)) (y := 1) hodd hpow hflt
    (hp.coprime_iff_not_dvd.mp (hcop.symm.pow_right (p - 1))) ha
  simp only [one_pow] at hlte
  have hd : q ^ a + 1 ∣ (q ^ (p - 1) : ℕ)^ a - 1 := by
    obtain ⟨k,hk⟩ := hp.even_sub_one hp2
    have h1 : q ^ a + 1 ∣ (q ^ a : ℕ)^ 2-1 := by
      refine ⟨q ^ a - 1, ?_⟩
      have h := Nat.pow_two_sub_pow_two (q ^ a) 1
      simpa [Nat.mul_comm] using h
    have h2 : (q ^ a : ℕ)^ 2-1 ∣ ((q ^ a : ℕ)^ 2)^ k-1 := by
      simpa using (Nat.sub_dvd_pow_sub_pow (x := (q ^ a : ℕ)^ 2) (y := 1) (n := k))
    have he : (q ^ (p - 1) : ℕ)^ a = ((q ^ a : ℕ)^ 2)^ k := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, hk]
      congr 1
      ring
    rw [he]
    exact h1.trans h2
  have hle := (Nat.factorization_le_iff_dvd (by positivity) (by omega : (q ^ (p - 1) : ℕ)^ a - 1 ≠ 0)).mpr hd p
  simpa only [Nat.factorization_def _ hp, hlte] using hle




set_option maxRecDepth 6000 in
theorem odd_period {z : ℕ} (lo : 41249 ≤ z) (hi : z ≤ 63472)
    (h3 : z%3=1) (hz : z.Prime) (hpair : (2*z-1).Prime) :
    ∃ t : ℕ, Odd t ∧ 2^(64*t) ≡ 1 [MOD z] := by
  by_cases special : 128 ∣ z-1
  · obtain ⟨k,hk⟩ := special
    have eq : z = 128*k+1 := by omega
    have hclass : z=43777 ∨ z=45697 ∨ z=53377 ∨ z=57601 ∨ z=60289 := by
      let i : Fin 174 := ⟨k-322, by omega⟩
      have cert : ∀ j : Fin 174, let w := 128*(322+j.val)+1
          w % 3=1 → w.minFac=w → (2*w-1).minFac=2*w-1 →
          w=43777 ∨ w=45697 ∨ w=53377 ∨ w=57601 ∨ w=60289 := by decide +kernel
      have hw : 128*(322+i.val)+1=z := by dsimp [i]; omega
      have H := cert i
      dsimp only at H
      rw [hw] at H
      exact H h3 hz.minFac_eq hpair.minFac_eq
    rcases hclass with rfl|rfl|rfl|rfl|rfl
    · exact ⟨171, by decide, by decide +kernel⟩
    · exact ⟨357, by decide, by decide +kernel⟩
    · exact ⟨417, by decide, by decide +kernel⟩
    · exact ⟨225, by decide, by decide +kernel⟩
    · exact ⟨471, by decide, by decide +kernel⟩
  · obtain ⟨j,t,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : z-1≠0)
    have hj : j≤6 := by
      by_contra! large
      have div := pow_dvd_pow 2 (show 7≤j by omega)
      exact special (eq ▸ dvd_mul_of_dvd_left div t)
    have div : z-1 ∣ 64*t := by
      rw [eq]
      exact mul_dvd_mul (pow_dvd_pow 2 (show j≤6 from hj)) (dvd_refl t)
    obtain ⟨k,hk⟩ := div
    have cop : Nat.Coprime 2 z := (Nat.coprime_primes Nat.prime_two hz).mpr (by omega)
    have H := Nat.ModEq.pow_totient cop
    rw [Nat.totient_prime hz] at H
    exact ⟨t,odd,by simpa only [hk,pow_mul,one_pow] using H.pow k⟩

theorem donor_not_seed {a z : ℕ} (ha : 64∣a) (lo : 41249≤z) (hi : z≤63472)
    (hz3 : z%3=1) (hp : z.Prime) (hpair : (2*z-1).Prime) : ¬ z∣2^a+1 := by
  obtain ⟨t,ht,period⟩ := odd_period lo hi hz3 hp hpair
  obtain ⟨k,hk⟩ := ha
  intro hd
  have zdiv : z∣2^(a*t)+1 := hd.trans (by
    simpa only [pow_mul,one_pow] using Odd.nat_add_dvd_pow_add_pow (2^a) 1 ht)
  have eq : a*t=(64*t)*k := by rw [hk]; ring
  have H : 2^(a*t) ≡ 1 [MOD z] := by
    rw [eq,pow_mul]; simpa only [one_pow] using period.pow k
  have H2 := (H.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr zdiv)
  have div : z∣2 := Nat.modEq_zero_iff_dvd.mp H2
  have := Nat.le_of_dvd (by decide : 0<2) div
  omega


theorem only_pair_bound {n z t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : z.Prime) (lo : 41249 ≤ z) (ts : t≤63472)
    (simple : n.factorization (2*z-1)=1)
    (sources : ∀ q∈n.primeFactors, z ∣ 1+q^n.factorization q → q=2*z-1 ∨ q=t) :
    n.factorization z ≤ 1+(1+t^n.factorization t).factorization z := by
  classical
  let f := fun q : ℕ => 1+q^n.factorization q
  let D := n.primeFactors.filter fun q => z∣f q
  have sub : D ⊆ {2*z-1,t} := by
    intro q h
    obtain ⟨hq,hd⟩ := Finset.mem_filter.mp h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using sources q hq hd
  have htwo : ¬z∣2 := fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  have zero : ∀ q : ℕ, f q ≠ 0 := fun q => by dsimp only [f]; omega
  have hprod : ∏ q ∈ n.primeFactors, f q = 2*n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have one : (f (2*z-1)).factorization z=1 := by
    dsimp only [f]
    rw [simple, pow_one, show 1+(2*z-1)=2*z by omega,
      Nat.factorization_mul (by decide) hp.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd htwo,zero_add]
    exact hp.factorization_self
  calc
    n.factorization z = (2*n).factorization z := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd htwo,zero_add]
    _ = ∑ q ∈ n.primeFactors, (f q).factorization z := by
      rw [←hprod, Nat.factorization_prod_apply (fun q _ => zero q)]
    _ = ∑ q ∈ D, (f q).factorization z := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hnot
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hnot (Finset.mem_filter.mpr ⟨hq,hd⟩))
    _ ≤ ∑ q ∈ ({2*z-1,t}:Finset ℕ), (f q).factorization z :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [Finset.sum_pair (by omega : 2*z-1 ≠ t),one]



theorem quadratic_absorption {E W k : ℕ} (hk : 2^k ≤ E) (hE : E ≤ W*(k+1)) :
    E ≤ 2*W*(W+1) := by
  have square (j : ℕ) : j*j ≤ 2*2^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      by_cases small : j ≤ 2
      · interval_cases j <;> decide
      · have hprod := Nat.mul_le_mul (by omega : 3 ≤ j) (by omega : 1 ≤ j-2)
        have hmul := Nat.mul_le_mul_left j (by omega : 3 ≤ j)
        rw [pow_succ]
        nlinarith
  have hk' : k ≤ 2*W+1 := by
    by_contra! bad
    have h := Nat.mul_le_mul_left k (by omega : 2*W+2 ≤ k)
    nlinarith [square k]
  nlinarith [Nat.mul_le_mul_left W hk']


theorem no_mutual_squares {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x<y) (h2 : y<2*x)
    (h1 : x ∣ 1+y^2) (h2' : y ∣ 1+x^2) : False := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hxy.le
  have hnum : x*y ∣ (1+x^2+y^2) := by
    have hxx : x∣x^2 := dvd_pow_self _ (by decide)
    have hyy : y∣y^2 := dvd_pow_self _ (by decide)
    exact ((Nat.coprime_primes hx hy).mpr hxy.ne).mul_dvd_of_dvd_of_dvd
      (by simpa only [Nat.add_right_comm 1] using dvd_add h1 hxx) (dvd_add h2' hyy)
  have small : d<x := by omega
  have sq := Nat.mul_self_lt_mul_self small
  have xpos := hx.two_le
  have gap : d*d+1 < x*y := by
    have dp : 0<d := by omega
    have pos := Nat.mul_pos (by omega : 0<x) dp
    nlinarith [hd]
  have hlo : 2*(x*y)<1+x^2+y^2 := by nlinarith [hd]
  have hhi : 1+x^2+y^2<3*(x*y) := by nlinarith [hd]
  obtain ⟨k,hk⟩ := hnum
  by_cases low : k≤2
  · have := Nat.mul_le_mul_left (x*y) low; omega
  · have := Nat.mul_le_mul_left (x*y) (by omega : 3≤k); omega

theorem closed_pair {x y ex ey : ℕ} (hx : x.Prime) (hy : y.Prime)
    (lo : 41249≤x) (xy : x<y) (hi : y≤63472)
    (ex2 : 2≤ex) (ey2 : 2≤ey)
    (cx : ex ≤ 1+(1+y^ey).factorization x)
    (cy : ey ≤ 1+(1+x^ex).factorization y)
    (vx : (1+y^ey).factorization x ≤ 1+ey.factorization x)
    (vy : (1+x^ex).factorization y ≤ 1+ex.factorization y) : False := by
  let E := max ex ey
  let k := Nat.log 2 E
  have ep : 0<E := lt_of_lt_of_le (by omega : 0<ex) (le_max_left _ _)
  have bx : ey.factorization x ≤ k := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left hx.two_le _).trans
     ((Nat.le_of_dvd (by omega : 0<ey) (Nat.ordProj_dvd ey x)).trans (le_max_right ex ey)))
  have by' : ex.factorization y ≤ k := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left hy.two_le _).trans
     ((Nat.le_of_dvd (by omega : 0<ex) (Nat.ordProj_dvd ex y)).trans (le_max_left ex ey)))
  have small : E ≤ 12 := by
    apply quadratic_absorption (W:=2) (Nat.pow_log_le_self 2 ep.ne')
    have emax : E ≤ k+2 := max_le (by omega) (by omega)
    omega
  have exb := (le_max_left ex ey).trans small
  have eyb := (le_max_right ex ey).trans small
  have ax : ey.factorization x=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => by have := Nat.le_of_dvd (by omega : 0<ey) h; omega)
  have ay : ex.factorization y=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => by have := Nat.le_of_dvd (by omega : 0<ex) h; omega)
  have es : ex=2 := by omega
  have et : ey=2 := by omega
  apply no_mutual_squares hx hy xy (by omega)
  · by_contra h
    rw [et,Nat.factorization_eq_zero_of_not_dvd h] at cx
    omega
  · by_contra h
    rw [es,Nat.factorization_eq_zero_of_not_dvd h] at cy
    omega


theorem large_supplier {n x y : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hx : x∈S) (hy : y∈S) (lo : 41249≤x) (xy : x<y) (hi : y≤63472)
    (xm : x%3=1) (ym : y%3=1) (h64 : 64∣padicValNat 2 n)
    (wx : (2*x-1).Prime ∧ 2*x-1∣n ∧ ¬(2*x-1)^2∣n)
    (wy : (2*y-1).Prime ∧ 2*y-1∣n ∧ ¬(2*y-1)^2∣n)
    (cut : ∀ q∈S, x≠q → y≠q → 117804≤q)
    (allw : ∀ q, (19423<q ∧ q.Prime ∧ q∣n ∧ ¬q^2∣n) ∧ q<126943 → q=2*x-1 ∨ q=2*y-1)
    (normal : ∀ z t : ℕ, 41249≤z → z≤63472 → z%3=1 → z.Prime → (2*z-1).Prime →
      41249≤t → t≤63472 → t%3=1 → t.Prime → (2*t-1).Prime → z≠t → ¬ z^2∣t^(z-1)-1) :
    ∃ q∈n.primeFactors, 117804≤q ∧ q≠2*x-1 ∧ q≠2*y-1 ∧
      (x∣1+q^n.factorization q ∨ y∣1+q^n.factorization q) := by
  classical
  have xp := ((hS x).mp hx).1
  have yp := ((hS y).mp hy).1
  have ex := (xp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS x).mp hx).2.2
  have ey := (yp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS y).mp hy).2.2
  have simple {q : ℕ} (pq : q.Prime) (d : q∣n) (h : ¬q^2∣n) : n.factorization q=1 := by
    have pos := pq.factorization_pos_of_dvd hn.2.ne' d
    have top : ¬2≤n.factorization q := fun H => h ((pq.pow_dvd_iff_le_factorization hn.2.ne').mpr H)
    omega
  have swx := simple wx.1 wx.2.1 wx.2.2
  have swy := simple wy.1 wy.2.1 wy.2.2
  have xseed := donor_not_seed h64 lo (xy.le.trans hi) xm xp wx.1
  have yseed := donor_not_seed h64 (lo.trans xy.le) hi ym yp wy.1
  by_contra no
  have cover {q : ℕ} (hq : q∈n.primeFactors)
      (src : x∣1+q^n.factorization q ∨ y∣1+q^n.factorization q) :
      q=x ∨ q=y ∨ q=2*x-1 ∨ q=2*y-1 := by
    by_cases a : q=2*x-1
    · exact Or.inr (Or.inr (Or.inl a))
    by_cases b : q=2*y-1
    · exact Or.inr (Or.inr (Or.inr b))
    have below : q<117804 := by
      by_contra! high
      exact no ⟨q,hq,high,a,b,src⟩
    by_cases hb : q=2
    · subst q
      rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at src
      exact (src.elim xseed yseed).elim
    have pq := Nat.prime_of_mem_primeFactors hq
    have dq := Nat.dvd_of_mem_primeFactors hq
    by_cases qs : q∈S
    · by_cases hqx : q=x
      · exact Or.inl hqx
      by_cases hqy : q=y
      · exact Or.inr (Or.inl hqy)
      exact (not_le_of_gt below (cut q qs (Ne.symm hqx) (Ne.symm hqy))).elim
    have sq : ¬q^2∣n := fun h => qs ((hS q).mpr ⟨pq,hb,h⟩)
    by_cases small : q≤19423
    · rw [simple pq dq sq,pow_one] at src
      rcases src with h|h <;> have hh := Nat.le_of_dvd (Nat.zero_lt_succ q : 0<q+1) (by simpa only [Nat.add_comm] using h) <;> clear * - hh lo xy small <;> omega
    exact Or.inr (Or.inr (allw q ⟨⟨Nat.lt_of_not_ge small,pq,dq,sq⟩,below.trans (by decide)⟩))
  have narrow {z t q : ℕ} (pz : z.Prime) (pt : t.Prime) (zlo : 41249≤z) (tlo : 41249≤t)
      (ne : z≠t) (ez : 2≤n.factorization z) (simpT : n.factorization (2*t-1)=1)
      (src : z∣1+q^n.factorization q) (hcase : q=z ∨ q=t ∨ q=2*z-1 ∨ q=2*t-1) :
      q=2*z-1 ∨ q=t := by
    rcases hcase with self | ht | hw | other
    · subst q
      have dz : z∣z^n.factorization z := dvd_pow_self z (by clear * - ez; omega)
      exact (pz.not_dvd_one ((Nat.dvd_add_left dz).mp src)).elim
    · exact Or.inr ht
    · exact Or.inl hw
    · subst q
      rw [simpT,pow_one,show 1+(2*t-1)=2*t by clear * - tlo; omega] at src
      rcases pz.dvd_mul.mp src with h | h
      · have := Nat.le_of_dvd (by decide : 0<2) h; clear * - this zlo; omega
      · exact (ne ((Nat.prime_dvd_prime_iff_eq pz pt).mp h)).elim
  have cx := only_pair_bound hn xp lo hi swx (fun q hq src =>
    narrow xp yp lo (lo.trans xy.le) xy.ne ex swy src (cover hq (Or.inl src)))
  have cy := only_pair_bound hn yp (lo.trans xy.le) (xy.le.trans hi) swy (fun q hq src =>
    narrow yp xp (lo.trans xy.le) lo xy.ne.symm ey swx src (by
      rcases cover hq (Or.inr src) with h|h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))))
  have val {z t : ℕ} (pz : z.Prime) (pt : t.Prime) (lz : 41249≤z)
      (ht : n.factorization t≠0) (ne : z≠t) (reg : ¬z^2∣t^(z-1)-1) :
      (1+t^n.factorization t).factorization z ≤ 1+(n.factorization t).factorization z := by
    have big := Nat.one_lt_pow (by clear * - lz; omega : z-1≠0) pt.one_lt
    have defect : (t^(z-1)-1).factorization z ≤ 1 := by
      by_contra! bad
      exact reg ((pz.pow_dvd_iff_le_factorization (by clear * - big; omega)).mpr (by clear * - bad; omega))
    have h := source_valuation_bound pz (by clear * - lz; omega) pt.one_lt
      ((Nat.coprime_primes pt pz).mpr ne.symm) ht
    rw [Nat.add_comm] at h
    clear * - h defect
    omega
  exact closed_pair xp yp lo xy hi ex ey cx cy
    (val xp yp lo (by clear * - ey; omega) xy.ne (normal x y lo (xy.le.trans hi) xm xp wx.1 (by omega) hi ym yp wy.1 xy.ne))
    (val yp xp (lo.trans xy.le) (by clear * - ex; omega) xy.ne.symm
      (normal y x (by omega) hi ym yp wy.1 lo (xy.le.trans hi) xm xp wx.1 xy.ne.symm))


/-- Finite test on the 238 possible prime donors. -/
def H1 : Prop := ∀ z t : ℕ, 41249≤z → z≤63472 → z%3=1 → z.Prime → (2*z-1).Prime →
    41249≤t → t≤63472 → t%3=1 → t.Prime → (2*t-1).Prime → z≠t → ¬ z^2∣t^(z-1)-1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    (∃ x ∈ S, ∃ y ∈ S, 41249 ≤ x ∧ x < y ∧ y ≤ 63472 ∧ x%3=1 ∧ y%3=1 ∧
      25000*(x+y)+125000 ≤ x*y ∧ window (2*x-1) ∧ window (2*y-1) ∧ 100000 ≤ 2*y-1 ∧
      (∀ q, window q → q=2*x-1 ∨ q=2*y-1) ∧ 64 ∣ padicValNat 2 n ∧
      ∃ q∈n.primeFactors, 117804≤q ∧ q≠2*x-1 ∧ q≠2*y-1 ∧
        (x∣1+q^n.factorization q ∨ y∣1+q^n.factorization q)) →
    padicValNat 2 n ≤ A
set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2.H3 := by
  classical
  rintro normal ⟨B,hB⟩
  obtain ⟨A,hA⟩ := shared_bound
  refine ⟨max A B, ?_⟩
  intro n hn sq S hs had prod h4 h3 h5 h7 h19 allN h16 h64 h31 h223 h607 h3967 h48 thin floor h8191 h7933 h16381 h19423 small extra window classified pair
  obtain ⟨a,b,⟨wa,la,x,hx,ux,sx⟩,⟨wb,lb,y,hy,uy,sy⟩,hab,hb,last⟩ := pair
  have hi : b < 126943 := wb.2
  have hx0 := floor x hx
  have hy0 := floor y hy
  by_cases eq : x=y
  · subst y
    obtain ⟨ax,ba,lx,ux',xm⟩ := shared_window_donor (z := x) hab (sx.imp_right (fun h => h.imp_right (fun t => ⟨t.1,t.2.1⟩))) (sy.imp_right (fun h => h.imp_right (fun t => ⟨t.1,t.2.1⟩))) hx0 hi hb
    have ea : a = 2*x-1 := by clear * - ax; omega
    have eb : b = 4*x-3 := by clear * - ax ba; omega
    refine le_trans ?_ (le_max_left A B)
    apply hA n hn sq S hs had prod h4 h3 h5 h7 h19 allN h16 h64 h31 h223 h607 h3967 h48 thin floor h8191 h7933 h16381 h19423 small
    exact ⟨x,hx,lx,ux',xm,ea ▸ wa,eb ▸ wb,fun q hq => by simpa [← ea,← eb] using last q hq⟩
  · have ht := budget thin (T := {x,y}) (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    rw [Finset.prod_pair eq] at ht
    have cap := donor_capacity (by clear * - hx0; omega : 0<x) (by clear * - hy0; omega : 0<y) ht
    have lx := donor_floor uy cap
    have ly := donor_floor ux (by simpa [Nat.add_comm,Nat.mul_comm] using cap)
    have ha : a < 126943 := wa.2
    have ea : a = 2*x-1 := by clear * - sx ha lx; rcases sx with s|s|s <;> omega
    have eb : b = 2*y-1 := by clear * - sy hi ly; rcases sy with s|s|s <;> omega
    have xm : x%3=1 := by clear * - sx ha lx; rcases sx with s|s|s <;> omega
    have ym : y%3=1 := by clear * - sy hi ly; rcases sy with s|s|s <;> omega
    have ordered : x<y := by clear * - ea eb hab; omega
    have cutoff (t : ℕ) (ht : t∈S) (xt : x≠t) (yt : y≠t) : 117804≤t :=
      ThinDonor.double thin floor hx hy ht ux uy eq xt yt
    have hnot : ¬ 65537∣n := by
      intro h
      have no : 65537∉S := fun ht => by
        have bound := cutoff 65537 ht (by clear * - ux; omega) (by clear * - uy; omega)
        exact (by decide : ¬ 117804 ≤ 65537) bound
      have fp : Nat.Prime 65537 := by norm_num
      have nsq : ¬65537^2∣n := fun hd => no ((hs 65537).mpr ⟨fp,by decide,hd⟩)
      have w : window 65537 := ⟨⟨by decide,fp,h,nsq⟩,by decide⟩
      rcases last 65537 w with ha | hb'
      · clear * - ha ea lx; omega
      · clear * - hb' eb ly; omega
    have d2n : 2∣n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
    have f2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2n,hn.2.ne'⟩
    have seed : 2^padicValNat 2 n+1∣2*n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
      have hh := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) f2
      simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hh
    have block := FermatBlocks.divisible_64 seed h16 h64 hnot
    have wx : window (2*x-1) := ea ▸ wa
    have wy : window (2*y-1) := eb ▸ wb
    have original : ∀ q, window q → q=2*x-1 ∨ q=2*y-1 := by
      intro q hq
      simpa only [←ea,←eb] using last q hq
    have remote := large_supplier hn hs hx hy lx ordered uy xm ym block wx.1.2 wy.1.2 cutoff original normal
    refine le_trans ?_ (le_max_right A B)
    apply hB n hn sq S hs had prod h4 h3 h5 h7 h19 allN h16 h64 h31 h223 h607 h3967 h48 thin floor h8191 h7933 h16381 h19423 small
    exact ⟨x,hx,y,hy,lx,ordered,uy,xm,ym,cap,wx,wy,by clear * - eb hb; omega,original,block,remote⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R3
