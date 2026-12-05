import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

/-!
# A largest-prime-factor bound for the Fermat level

Write u = t+3. The odd number 2^u-1 is the exponent left after removing
a factor of two from the Fermat prime's successor. If all its prime factors
are at most K, lifting the exponent shows that 2^u-1 divides (2^(K!)-1)u.
It therefore suffices to bound its largest prime factor p.

For p > 3 the quotient W(p) = (2^p+1)/3 contributes to the seed.
A prime W(p) supplies 4W(p-2). For a composite W(p), each of its prime
factors r has multiplicative order ord_r(2) = 2p and can be expanded with
its cofactor still present. The hypotheses bound p in these two cases.
Thirty-five explicit collisions exclude further divisibility classes of u.
-/

-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R2

private theorem square_le (u : ℕ) (hu : 5 ≤ u) : u^2 < 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u h ih =>
    rw [pow_succ (2:ℕ) u]
    nlinarith [Nat.mul_self_le_mul_self h]

/-- If all primes dividing 2^u-1 are at most K, then
2^u-1 divides u times the fixed integer 2^(K!)-1. -/
theorem smooth_mersenne {K u : ℕ} (hu : 0 < u)
    (smooth : ∀ p ∈ (2^u-1 : ℕ).primeFactors, p ≤ K) :
    2^u-1 ∣ (2^K.factorial-1)*u := by
  let N := K.factorial
  have n0 : 0 < N := Nat.factorial_pos _
  have twoBig {v : ℕ} (hv : 0 < v) : 1 < (2:ℕ)^v := one_lt_pow₀ (by decide) hv.ne'
  have mpos : 0 < 2^u-1 := by have := twoBig hu; omega
  have cpos : 0 < 2^N-1 := by have := twoBig n0; omega
  apply (Nat.factorization_le_iff_dvd mpos.ne' (Nat.mul_pos cpos hu).ne').mp
  intro p
  by_cases hp : p ∈ (2^u-1 : ℕ).primeFactors
  · have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have p2 : p ≠ 2 := by
      rintro rfl
      have ev := dvd_pow_self 2 hu.ne'
      have := twoBig hu
      omega
    have nod : ¬ p ∣ 2 := fun d => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)
    letI : Fact p.Prime := ⟨pr⟩
    have unit : (2 : ZMod p) ≠ 0 := fun h => nod ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h))
    have dN : p-1 ∣ N := Nat.dvd_factorial (by have := pr.two_le; omega) (by have := smooth p hp; omega)
    obtain ⟨k,hk⟩ := dN
    have modN : (1:ℕ) ≡ 2^N [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      push_cast
      rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one unit,one_pow]
    have dp := (Nat.modEq_iff_dvd' (le_of_lt (twoBig n0))).mp modN
    have grow : (2^u-1 : ℕ) ∣ (2^N)^u-1 := by
      have h := Nat.sub_dvd_pow_sub_pow (2^u) 1 N
      simpa only [one_pow,←pow_mul,Nat.mul_comm u N] using h
    have large : 1 < (2^N)^u := one_lt_pow₀ (twoBig n0) hu.ne'
    have vle := (Nat.factorization_le_iff_dvd mpos.ne' (by omega : (2^N)^u-1≠0)).mpr grow p
    have eqn := padicValNat.pow_sub_pow (pr.odd_of_ne_two p2) (twoBig n0) dp
      (fun d => nod (pr.dvd_of_dvd_pow d)) hu.ne'
    simp only [one_pow] at eqn
    change (2^u-1 : ℕ).factorization p ≤ ((2^N-1)*u).factorization p
    rw [Nat.factorization_mul cpos.ne' hu.ne',Finsupp.add_apply]
    simpa only [Nat.factorization_def _ pr,eqn] using vle
  · have hz : (2^u-1 : ℕ).factorization p = 0 := by
      by_contra z
      exact hp (Finsupp.mem_support_iff.mpr z)
    simp [hz]

theorem level_bound_of_smooth {K u : ℕ} (hu : 0 < u)
    (smooth : ∀ p ∈ (2^u-1 : ℕ).primeFactors, p ≤ K) :
    u ≤ max 4 (2^K.factorial) := by
  by_contra! bad
  have a : 4 < u := lt_of_le_of_lt (le_max_left ..) bad
  have b : 2^K.factorial < u := lt_of_le_of_lt (le_max_right ..) bad
  have sq := square_le u (by omega)
  have cp : 0 < 2^K.factorial-1 := by
    have h : 1 < (2:ℕ)^K.factorial := one_lt_pow₀ (by decide) (Nat.factorial_pos K).ne'
    omega
  have le := Nat.le_of_dvd (Nat.mul_pos cp hu) (smooth_mersenne hu smooth)
  have lt := Nat.mul_lt_mul_of_pos_right (show 2^K.factorial-1 < u by omega) hu
  nlinarith [show 2^u-1+1 = 2^u by have := Nat.two_pow_pos u; omega]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1 (canonical_pair support_from_completion from_period)

theorem fits_dvd :
  let Fits (D : ℕ) := ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
    ∃ k : ℕ, D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q
  ∀ {D E : ℕ} (d : D ∣ E) (h : Fits E),
    Fits D := by
  intro Fits D E d h
  obtain ⟨S,ps,k,hd⟩ := h
  exact ⟨S,ps,k,((mul_dvd_mul d dvd_rfl).trans hd)⟩

/-- Consume a prime root. Its successor inherits the remaining slots, and
the prime cannot also divide the cofactor. -/
theorem expand :
  let Fits (D : ℕ) := ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
    ∃ k : ℕ, D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q
  ∀ {r E : ℕ} (hr : r.Prime) (big : 3<r) (ep : 0<E) (fits : Fits (r*E)),
    Fits ((r+1)*E) ∧ ¬r∣E := by
  intro Fits r E hr big ep fits
  classical
  obtain ⟨S,ps,k,hd⟩ := fits
  have nz := Nat.mul_pos hr.pos ep
  have mem := (support_from_completion ps hd).1 r
    (Nat.mem_primeFactors.mpr ⟨hr,dvd_mul_right ..,nz.ne'⟩) big
  let T := S.erase r
  have rest : ∀ q ∈ T, q.Prime ∧ 3<q := fun q h => ps q (Finset.mem_of_mem_erase h)
  have src := Finset.prod_erase_mul S (fun q : ℕ => q+1) mem
  have dst := Finset.prod_erase_mul S (fun q : ℕ => q) mem
  rw [←src,←dst] at hd
  have reduced : ((r+1)*E)*(∏q∈T,(q+1)) ∣ 2^k*3^764*∏q∈T,q := by
    apply Nat.dvd_of_mul_dvd_mul_left hr.pos
    convert hd using 1 <;> dsimp [T] <;> ring
  refine ⟨⟨T,rest,k,reduced⟩,fun rd => ?_⟩
  have back := (support_from_completion rest reduced).1 r (Nat.mem_primeFactors.mpr
    ⟨hr,rd.mul_left _,(Nat.mul_pos (Nat.succ_pos _) ep).ne'⟩) big
  exact Finset.notMem_erase r S back

private theorem triple :
  let W (n : ℕ) := (2^n+1)/3
  ∀ {n : ℕ} (ho : Odd n),
    3*W n = 2^n+1 := by
  intro W n ho
  have dv := ho.nat_add_dvd_pow_add_pow 2 1
  simp only [one_pow] at dv
  exact Nat.mul_div_cancel' dv

private theorem wbig :
  let W (n : ℕ) := (2^n+1)/3
  ∀ {n : ℕ} (hn : 5 ≤ n),
    3 < W n := by
  intro W n hn
  have h := Nat.pow_le_pow_right (by decide : 0<2) hn
  dsimp [W]
  omega

private theorem predecessor :
  let W (n : ℕ) := (2^n+1)/3
  ∀ {n : ℕ} (ho : Odd n) (hn : 5 ≤ n),
    W n + 1 = 4 * W (n-2) := by
  intro W n ho hn
  have odd : Odd (n-2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
  have eqn : (2:ℕ)^n = 2^(n-2)*4 := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ n by omega),pow_add]
    rfl
  have h : 3*W n=2^n+1 := triple ho
  have h' : 3*W (n-2)=2^(n-2)+1 := triple odd
  omega

/-- A run of prime quotients moves the root down by two indices at each step. -/
theorem shift_run :
  let B : ℕ := 3^764+1
  let Fits (D : ℕ) := ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
    ∃ k : ℕ, D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q
  let W (n : ℕ) := (2^n+1)/3
  ∀ {n : ℕ} (ho : Odd n) (fit : Fits (B*(2^n+1))) (j : ℕ) (large : 2*j+3 ≤ n) (run : ∀ i < j, (W (n-2*i)).Prime),
    Fits (B*(2^(n-2*j)+1)) := by
  intro B Fits W n ho fit j large run
  induction j with
  | zero => simpa using fit
  | succ j ih =>
    let d := n-2*j
    have odd : Odd d := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; dsimp [d]; omega)
    have size : 5 ≤ d := by dsimp [d]; omega
    have old := ih (by omega) (fun i hi => run i (by omega))
    have src : Fits (W d*(3*B)) := by
      convert old using 1
      change W d*(3*B)=B*(2^d+1)
      rw [←triple odd]; ring
    have ex := (expand (run j (by omega)) (wbig size) (by dsimp [B]; positivity : 0<3*B) src).1
    rw [predecessor odd size] at ex
    have odd' : Odd (d-2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
    have id : n-2*(j+1)=d-2 := by dsimp [d]; omega
    rw [id,←triple odd']
    apply fits_dvd _ ex
    use 4
    ring

private theorem clash_sound :
  let Fits (D : ℕ) := ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
    ∃ k : ℕ, D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q
  let clash (rs : List ℕ) := rs.foldr (fun (r : ℕ) (next : ℕ → Bool) (D : ℕ) =>
    decide (3 < r ∧ r ∣ D) && (decide (r ∣ D/r) || next ((r+1)*(D/r))))
    (fun _ => false)
  ∀ (rs : List ℕ) (D : ℕ) (pos : 0<D) (primes : ∀ a∈rs, a.Prime) (check : clash rs D = true),
    ¬ Fits D := by
  intro Fits clash rs D pos primes check
  induction rs generalizing D with
  | nil => simp [clash] at check
  | cons r rs ih =>
    simp only [clash,List.foldr_cons,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at check
    obtain ⟨⟨rg,rd⟩,bad⟩ := check
    have hr := primes r List.mem_cons_self
    have eqn : r*(D/r) = D := Nat.mul_div_cancel' rd
    have dp : 0 < D/r := Nat.div_pos (Nat.le_of_dvd pos rd) hr.pos
    intro fit
    obtain ⟨next,no⟩ := expand hr rg dp (eqn.symm ▸ fit)
    exact bad.elim no (fun h => ih _ (Nat.mul_pos (Nat.succ_pos r) dp) (fun a ha => primes a (List.mem_cons_of_mem _ ha)) h next)

private theorem row_sound :
  let B : ℕ := 3^764+1
  let Fits (D : ℕ) := ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
    ∃ k : ℕ, D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q
  let clash (rs : List ℕ) := rs.foldr (fun (r : ℕ) (next : ℕ → Bool) (D : ℕ) =>
    decide (3 < r ∧ r ∣ D) && (decide (r ∣ D/r) || next ((r+1)*(D/r))))
    (fun _ => false)
  let Row (k m q n r : ℕ) (trace : List ℕ) := m ∣ 2^k-1 ∧ q ∣ 2^m+1 ∧
    (if n=0 then r ∣ B else n ∣ 2^k-1 ∧ r ∣ 2^n+1 ∧ q.Coprime r) ∧
    0<q*r ∧ clash trace (q*r)=true
  ∀ {u k m q n r : ℕ} {tr : List ℕ} (row : Row k m q n r tr) (primes : ∀ a∈tr, a.Prime) (up : 0<u) (h : Fits (((2^(2^u)+1)+1)*B)),
    ¬k∣u := by
  intro B Fits clash Row u k m q n r tr row primes up h
  intro ku
  obtain ⟨dm,dq,other,pos,cl⟩ := row
  have first := from_period ku dm dq up
  apply clash_sound tr _ pos primes cl
  apply fits_dvd _ h
  by_cases n0 : n=0
  · simp only [n0,if_pos] at other
    exact mul_dvd_mul first other
  · simp only [n0,if_false] at other
    obtain ⟨dn,dr,cop⟩ := other
    exact (cop.mul_dvd_of_dvd_of_dvd first (from_period ku dn dr up)).mul_right _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem collision_periods :
  let B : ℕ := 3^764+1
  let Fits (D : ℕ) := ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
    ∃ k : ℕ, D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q
  let extra : Finset ℕ := {6,9,14,21,25,33,34,47,69,74,77,86,119,123,131,143,146,155,158,161,166,183,185,201,221,226,233,237,239,249,253,259,274,285,298}
  ∀ {u : ℕ} (up : 0<u) (h : Fits (((2^(2^u)+1)+1)*B)),
    ∀ k∈extra, ¬k∣u := by
  intro B Fits extra u up h
  intro k hk
  simp only [extra,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_sound (m:=21) (q:=5419) (n:=9) (r:=19)
      (tr:=[5419, 271, 19, 17, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=73) (q:=1753) (n:=7) (r:=43)
      (tr:=[1753, 877, 439, 43, 11]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=381) (q:=3049) (n:=0) (r:=1)
      (tr:=[3049, 61, 31, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=337) (q:=21569) (n:=0) (r:=1)
      (tr:=[21569, 719, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=55831) (q:=334987) (n:=0) (r:=41)
      (tr:=[334987, 1009, 101, 83, 41, 17, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=623) (q:=59809) (n:=0) (r:=1)
      (tr:=[59809, 5981, 997, 499, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=131073) (q:=262147) (n:=0) (r:=41)
      (tr:=[262147, 65537, 331, 83, 41, 11, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=4513) (q:=153443) (n:=0) (r:=1)
      (tr:=[153443, 673, 337, 19, 13]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=329) (q:=659) (n:=7) (r:=43)
      (tr:=[659, 43, 11]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=669) (q:=247531) (n:=0) (r:=1)
      (tr:=[247531, 3257, 181, 19, 13, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=11303) (q:=67819) (n:=89) (r:=179)
      (tr:=[67819, 3391, 179, 53, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=1293) (q:=43963) (n:=0) (r:=1)
      (tr:=[43963, 379, 29, 19, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=239) (q:=340337) (n:=0) (r:=41)
      (tr:=[340337, 433, 131, 41, 31, 11, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=93569) (q:=187139) (n:=0) (r:=1)
      (tr:=[187139, 3119, 13, 7, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=263) (q:=1579) (n:=0) (r:=1)
      (tr:=[1579, 79, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=188393) (q:=376787) (n:=0) (r:=41)
      (tr:=[376787, 1847, 41, 17, 11, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=1317) (q:=13171) (n:=0) (r:=1)
      (tr:=[13171, 89, 37, 19, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=9641) (q:=173539) (n:=0) (r:=1)
      (tr:=[173539, 8677, 4339, 31, 7, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=8061) (q:=64489) (n:=0) (r:=1)
      (tr:=[64489, 6449, 43, 11, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=5969) (q:=11939) (n:=0) (r:=1)
      (tr:=[11939, 199, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=499) (q:=163673) (n:=0) (r:=1)
      (tr:=[163673, 433, 31, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=367) (q:=2203) (n:=0) (r:=1)
      (tr:=[2203, 29, 19, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=6913) (q:=290347) (n:=0) (r:=1)
      (tr:=[290347, 2503, 313, 157, 79, 29, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=1609) (q:=16091) (n:=0) (r:=1)
      (tr:=[16091, 149, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=1327) (q:=7963) (n:=0) (r:=1)
      (tr:=[7963, 181, 13, 11, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=227) (q:=297371) (n:=0) (r:=1)
      (tr:=[297371, 24781, 12391, 1549, 31, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=1399) (q:=33577) (n:=0) (r:=1)
      (tr:=[33577, 163, 103, 41, 13, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=18809) (q:=37619) (n:=0) (r:=1)
      (tr:=[37619, 19, 11, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=479) (q:=38321) (n:=479) (r:=3833)
      (tr:=[38321, 3833, 2129, 71]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=1169) (q:=2339) (n:=0) (r:=41)
      (tr:=[2339, 41, 13, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=529) (q:=17987) (n:=0) (r:=1)
      (tr:=[17987, 1499, 5]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=28321) (q:=453137) (n:=0) (r:=1)
      (tr:=[453137, 10789, 83, 13, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=3291) (q:=131641) (n:=0) (r:=1)
      (tr:=[131641, 9403, 2351, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=41447) (q:=331577) (n:=0) (r:=1)
      (tr:=[331577, 109, 13]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> norm_num1) up h
  · exact row_sound (m:=1193) (q:=324497) (n:=0) (r:=1)
      (tr:=[324497, 54083, 4507, 23, 7]) (by decide +kernel) (by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl <;> norm_num1) up h

/-- Any divisor of an odd index supplies a smaller binary seed. -/
theorem divisor_seed {n d : ℕ} (ho : Odd n) (hd : d ∣ n) :
    2^d+1 ∣ (2^n+1 : ℕ) := by
  obtain ⟨k,hk⟩ := hd
  have odd := (Nat.odd_mul.mp (hk ▸ ho)).2
  simpa only [one_pow,←pow_mul,←hk] using odd.nat_add_dvd_pow_add_pow (2^d) 1

/-- Every prime factor of the quotient at a prime index above three has
order exactly twice the index. -/
theorem quotient_order :
  let W (n : ℕ) := (2^n+1)/3
  ∀ {p r : ℕ} (hp : p.Prime) (pg : 3<p) (hr : r.Prime) (rd : r ∣ W p),
    3<r ∧ orderOf (2 : ZMod r) = 2*p ∧ 2*p ∣ r-1 := by
  intro W p r hp pg hr rd
  have odd := hp.odd_of_ne_two (by omega)
  have tr := triple odd
  have dv : r ∣ 2^p+1 := tr ▸ rd.mul_left 3
  have not2 : r ≠ 2 := by
    rintro rfl
    have h := dvd_pow_self 2 hp.ne_zero
    omega
  have not3 : r ≠ 3 := by
    rintro rfl
    have d9 : 3^2 ∣ (2^p+1 : ℕ) := by rw [←tr,pow_two]; exact Nat.mul_dvd_mul_left _ rd
    have lo := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp d9
    have n3 : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
    have v := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) odd
    rw [one_pow,padicValNat.eq_zero_of_not_dvd n3] at v
    rw [Nat.factorization_def _ Nat.prime_three] at lo
    change 2 ≤ padicValNat 3 (2^p+1) at lo
    rw [v] at lo
    norm_num at lo
  have big : 3<r := by have := hr.two_le; omega
  letI : Fact r.Prime := ⟨hr⟩
  have two : (2 : ZMod r) ≠ 0 := by
    intro z
    have e := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast z)
    exact not2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp e)
  have neg : (2 : ZMod r)^p = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr dv
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have n1 : (-1 : ZMod r) ≠ 1 := fun h => two (by linear_combination -h)
  have ord2 : orderOf ((2 : ZMod r)^p) = 2 := by
    apply orderOf_eq_prime
    · rw [neg]; norm_num
    · rw [neg]; exact n1
  let a := orderOf (2 : ZMod r)
  let d := a.gcd p
  have quot : a/d = 2 := (orderOf_pow' (2 : ZMod r) hp.ne_zero).symm.trans ord2
  have eqn : a = 2*d := by rw [←quot,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have dp : d=p := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right a p) |>.resolve_left (by
    intro e
    change d=1 at e
    have ord : orderOf (2 : ZMod r)=2 := by change a=2; rw [eqn,e,mul_one]
    have z := pow_orderOf_eq_one (2 : ZMod r)
    rw [ord] at z
    have zero : ((3:ℕ) : ZMod r)=0 := by linear_combination z
    exact not3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 r).mp zero)))
  rw [dp] at eqn
  exact ⟨big,eqn,eqn ▸ ZMod.orderOf_dvd_card_sub_one two⟩

/-- Bound prime indices with prime quotient, using every divisor exposed
by repeatedly removing a prime quotient and descending by two. -/
def H1 : Prop :=
  let B : ℕ := 3^764+1
  let Fits (D : ℕ) := ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
    ∃ k : ℕ, D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q
  let W (n : ℕ) := (2^n+1)/3
  let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
  let extra : Finset ℕ := {6,9,14,21,25,33,34,47,69,74,77,86,119,123,131,143,146,155,158,161,166,183,185,201,221,226,233,237,239,249,253,259,274,285,298}
  let PassesOrder (p : ℕ) := ∀ k ∈ periods ∪ extra, ¬ k ∣ orderOf (2 : ZMod p)
  let Leading (p : ℕ) := ∃ u : ℕ, 3 ≤ u ∧ (2^(2^u)+1 : ℕ).Prime ∧
    p ∣ 2^u-1 ∧ ∀ r ∈ (2^u-1 : ℕ).primeFactors, r ≤ p
  ∃ P : ℕ, ∀ p : ℕ, p.Prime → 3<p → Leading p → PassesOrder p →
  (W p).Prime →
  (∀ j : ℕ, 2*j+3 ≤ p → (∀ i<j, (W (p-2*i)).Prime) →
    ∀ d : ℕ, d ∣ p-2*j → Fits (B*(2^d+1))) → p≤P

/-- Bound prime indices with a composite quotient. Every prime factor r
can be replaced by r+1 independently, retaining the budget with its
cofactor present. The cofactor is coprime to r. -/
def H2 : Prop :=
  let B : ℕ := 3^764+1
  let Fits (D : ℕ) := ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
    ∃ k : ℕ, D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q
  let W (n : ℕ) := (2^n+1)/3
  let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
  let extra : Finset ℕ := {6,9,14,21,25,33,34,47,69,74,77,86,119,123,131,143,146,155,158,161,166,183,185,201,221,226,233,237,239,249,253,259,274,285,298}
  let PassesOrder (p : ℕ) := ∀ k ∈ periods ∪ extra, ¬ k ∣ orderOf (2 : ZMod p)
  let Leading (p : ℕ) := ∃ u : ℕ, 3 ≤ u ∧ (2^(2^u)+1 : ℕ).Prime ∧
    p ∣ 2^u-1 ∧ ∀ r ∈ (2^u-1 : ℕ).primeFactors, r ≤ p
  ∃ P : ℕ, ∀ p : ℕ, p.Prime → 3<p → Leading p → PassesOrder p →
  ¬(W p).Prime →
  (∀ r ∈ (W p).primeFactors, 2*p ∣ r-1 ∧ orderOf (2 : ZMod r)=2*p ∧
    1 < W p/r ∧ r.Coprime (W p/r) ∧ Fits ((r+1)*(3*B*(W p/r)))) → p≤P

section

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.H1 := by
  let B : ℕ := 3^764+1
  let Fits (D : ℕ) := ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
    ∃ k : ℕ, D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q
  let W (n : ℕ) := (2^n+1)/3
  let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
  let extra : Finset ℕ := {6,9,14,21,25,33,34,47,69,74,77,86,119,123,131,143,146,155,158,161,166,183,185,201,221,226,233,237,239,249,253,259,274,285,298}
  let PassesOrder (p : ℕ) := ∀ k ∈ periods ∪ extra, ¬ k ∣ orderOf (2 : ZMod p)
  let Leading (p : ℕ) := ∃ u : ℕ, 3 ≤ u ∧ (2^(2^u)+1 : ℕ).Prime ∧
    p ∣ 2^u-1 ∧ ∀ r ∈ (2^u-1 : ℕ).primeFactors, r ≤ p
  classical
  rintro ⟨P,hP⟩ ⟨Q,hQ⟩
  let K := max 3 (max P Q)
  refine ⟨max 4 (2^K.factorial),?_⟩
  intro t
  let u := t+3
  let F := 2^(2^u)+1
  change F.Prime → _
  intro fprime sieve sep budget cx cy
  have up : 0<u := by dsimp [u]; omega
  have ub : 3≤u := by dsimp [u]; omega
  have fp : 0<F := Nat.succ_pos _
  have fb : 3<F := by
    have e := Nat.pow_le_pow_right (by decide : 0<2) ub
    have e' := Nat.pow_le_pow_right (by decide : 0<2) e
    change 3 < 2^(2^u)+1
    omega
  have bp : 0<B := Nat.succ_pos (3^764)
  have full : Fits (F*B) := (canonical_pair (b:=764) fp bp).mpr ⟨sep,budget,cx,cy⟩
  have next := (expand fprime fb bp full).1
  let M := 2^u-1
  have mlarge : 1<M := by
    have e := Nat.pow_le_pow_right (by decide : 0<2) ub
    dsimp [M]; omega
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show M≠1 by omega)
  have ne : M.primeFactors.Nonempty := ⟨q,Nat.mem_primeFactors.mpr ⟨hq,qd,by omega⟩⟩
  let p := M.primeFactors.max' ne
  have pm : p∈M.primeFactors := Finset.max'_mem _ ne
  have pr := Nat.prime_of_mem_primeFactors pm
  have pd := Nat.dvd_of_mem_primeFactors pm
  have top (r : ℕ) (hr : r∈M.primeFactors) : r≤p := Finset.le_max' _ _ hr
  have bound : p ≤ K := by
    by_cases small : p≤3
    · exact small.trans (le_max_left ..)
    have big : 3<p := by omega
    have odd := pr.odd_of_ne_two (by omega)
    have lead : Leading p := ⟨u,ub,fprime,pd,top⟩
    have modEq := (Nat.modEq_iff_dvd' (Nat.two_pow_pos u)).mpr pd
    have modZ := (ZMod.natCast_eq_natCast_iff ..).mpr modEq
    have ord : orderOf (2 : ZMod p) ∣ u := orderOf_dvd_of_pow_eq_one (by simpa using modZ.symm)
    have test : PassesOrder p := by
      intro k hk d
      rcases Finset.mem_union.mp hk with old|new
      · exact sieve k old (d.trans ord)
      · exact collision_periods up next k new (d.trans ord)
    have dv := from_period (k:=u) (m:=p) (r:=2^p+1) dvd_rfl pd dvd_rfl up
    have base : Fits (B*(2^p+1)) := by
      rw [mul_comm]
      exact fits_dvd (mul_dvd_mul dv dvd_rfl) next
    by_cases wp : (W p).Prime
    · have chain (j : ℕ) (large : 2*j+3≤p) (run : ∀ i<j, (W (p-2*i)).Prime)
          (d : ℕ) (dd : d∣p-2*j) : Fits (B*(2^d+1)) := by
        have o : Odd (p-2*j) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
        exact fits_dvd (Nat.mul_dvd_mul_left B (divisor_seed o dd)) (shift_run odd base j large run)
      exact (hP p pr big lead test wp chain).trans ((le_max_left ..).trans (le_max_right ..))
    · apply le_trans (hQ p pr big lead test wp ?_) ((le_max_right ..).trans (le_max_right ..))
      intro r hr
      have rp := Nat.prime_of_mem_primeFactors hr
      have rd := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨rg,ro,cong⟩ := quotient_order pr big rp rd
      let v := W p / r
      have rv : r*v = W p := Nat.mul_div_cancel' rd
      have wpos : 3 < W p := wbig (by have := Nat.odd_iff.mp odd; omega)
      have vpos : 0 < v := Nat.div_pos (Nat.le_of_dvd (by omega : 0<W p) rd) rp.pos
      have vne : v ≠ 1 := by
        intro h
        rw [h,mul_one] at rv
        exact wp (rv ▸ rp)
      have vp : 1<v := lt_of_le_of_ne vpos (Ne.symm vne)
      have src : Fits (r*(3*B*v)) := by
        convert base using 1
        have tr : 3*W p=2^p+1 := triple odd
        rw [←tr,←rv]
        ring
      obtain ⟨fit,nod⟩ := expand rp rg (by positivity : 0 < 3*B*v) src
      exact ⟨cong,ro,vp,rp.coprime_iff_not_dvd.mpr (fun h => nod (h.mul_left _)),fit⟩
  have h := level_bound_of_smooth up (fun r hr => (top r hr).trans bound)
  dsimp [u] at h
  omega

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R2
