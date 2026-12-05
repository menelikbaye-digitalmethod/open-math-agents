import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2

/-!
Refine the high dyadic branch of the repeated-41 exponent. This is a reduction
of the uniform a-bound, not a proof of that bound or of Erdos #1052.

Further exact witnesses for levels 32 and 34 are included, found by modular
scans and verified below in the kernel. Seven modular witnesses are retained from @jerryttuyan's public PR #57827.
The profiles at levels 39, 52, 60, 62 also appear in @Acelogic's earlier public
task-board note #264126; those four profiles are credited as prior work. The earlier profiles at
levels 52 and 60 and successor-chain method also appear in
@mitchell-finance's public note 241478.
The modular fold proof is adapted from PR #57827. The composite-divisor
argument reuses the merged ancestors' prime-factor, source, and uniqueness
lemmas, and the parent OMA.FortyOneLevels.no_three_supplier theorem.
Eight numerical witnesses need no primality assumption; the ninth, for
level 34, has an explicit checked Lucas certificate.
No assertion of historical novelty is made for the factor witnesses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow exists_prime_mod3 kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem pow_bit {p b k r s v : ℕ} (h : (b : ZMod p)^k = (r : ℕ))
    (hr : (r*r*b^v)%p = s%p) : (b : ZMod p)^(2*k+v) = (s : ℕ) := by
  rw [pow_add,mul_comm 2 k,pow_mul,h,pow_two]
  norm_cast
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hr

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem pow_fold {p b : ℕ} (bits : List ℕ) {k r : ℕ}
    (h : (b : ZMod p)^k = (r : ℕ)) :
    (b : ZMod p)^(bits.foldl (fun n v => 2*n+v) k) =
      ((bits.foldl (fun x v => (x*x*b^v)%p) r : ℕ) : ZMod p) := by
  induction bits generalizing k r with
  | nil => simpa using h
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih (pow_bit h (by rw [Nat.mod_mod]))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_from_certificate (p k : ℕ) (bits : List ℕ)
    (he : bits.foldl (fun n v => 2*n+v) 0 = 2^k)
    (hv : (bits.foldl (fun x v => (x*x*41^v)%p) 1 + 1)%p = 0) :
    (41 : ZMod p)^(2^k) + 1 = 0 := by
  have h := pow_fold bits (by simp : (41 : ZMod p)^0 = ((1 : ℕ) : ZMod p))
  rw [he] at h
  simp only [Nat.cast_ofNat] at h
  rw [h]
  have hz := (ZMod.natCast_eq_zero_iff
    (bits.foldl (fun x v => (x*x*41^v)%p) 1 + 1) p).mpr (Nat.dvd_of_mod_eq_zero hv)
  push_cast at hz
  exact hz

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem composite_obstruction {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+41^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*41^e*(∏ p ∈ P, p))
    (ha : a%4=2) (hd : F ∣ 1+41^e) (h3 : F%3=2)
    (h2 : ¬2 ∣ F) (h5 : ¬5 ∣ F) (h41 : ¬41 ∣ F) : False := by
  obtain ⟨q,hq,hqF,hq3⟩ := exists_prime_mod3 F h3
  have q2 : q ≠ 2 := fun eq => h2 (eq ▸ hqF)
  have q5 : q ≠ 5 := fun eq => h5 (eq ▸ hqF)
  have q41 : q ≠ 41 := fun eq => h41 (eq ▸ hqF)
  obtain ⟨_,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have qP := seed q hq q2 (by simpa using q41) (hqF.trans hd)
  exact OMA.FortyOneLevels.no_three_supplier hP E ha qP q5 (by omega)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem exclude_level {a e k F : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+41^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*41^e*(∏ p ∈ P, p))
    (ha : a%4=2) (root : (41 : ZMod F)^(2^k)+1=0)
    (h3 : F%3=2) (h2 : ¬2 ∣ F) (h5 : ¬5 ∣ F) (h41 : ¬41 ∣ F) :
    e%(2^(k+1)) ≠ 2^k := by
  intro he
  exact composite_obstruction hP E ha (OMA.FortyOneLevels.root_to_core he root) h3 h2 h5 h41

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_31 : (41 : ZMod 60266981097473)^(2^31)+1=0 := by
  exact root_from_certificate 60266981097473 31 (1 :: List.replicate 31 0)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_32 : (41 : ZMod 352927762043895809)^(2^32)+1=0 := by
  exact root_from_certificate 352927762043895809 32 (1 :: List.replicate 32 0)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_36 : (41 : ZMod 21498063663136769)^(2^36)+1=0 := by
  exact root_from_certificate 21498063663136769 36 (1 :: List.replicate 36 0)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_39 : (41 : ZMod 8702634533847041)^(2^39)+1=0 := by
  exact root_from_certificate 8702634533847041 39 (1 :: List.replicate 39 0)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_45 : (41 : ZMod 6705015420224536577)^(2^45)+1=0 := by
  exact root_from_certificate 6705015420224536577 45 (1 :: List.replicate 45 0)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_52 : (41 : ZMod 180143985094819841)^(2^52)+1=0 := by
  exact root_from_certificate 180143985094819841 52 (1 :: List.replicate 52 0)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_60 : (41 : ZMod 219055085875300925441)^(2^60)+1=0 := by
  exact root_from_certificate 219055085875300925441 60 (1 :: List.replicate 60 0)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_62 : (41 : ZMod 47168324596475323482113)^(2^62)+1=0 := by
  exact root_from_certificate 47168324596475323482113 62 (1 :: List.replicate 62 0)
    (by decide +kernel) (by decide +kernel)

/- The level 34 prime was found by a bounded modular scan. Its primality
and source relation were independently checked in OMA.Repeated41T34; the
certificate below uses the present modular fold and the public Lucas theorem. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem lucas_power_1 : (11 : ZMod 6250414366261249)^6250414366261248 = ((1 : ℕ) : ZMod 6250414366261249) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := pow_fold bits (by simp : (11 : ZMod 6250414366261249)^0 = ((1 : ℕ) : ZMod 6250414366261249))
  have he : bits.foldl (fun n v => 2*n+v) 0 = 6250414366261248 := by decide +kernel
  have hv : bits.foldl (fun x v => (x*x*11^v)%6250414366261249) 1 = 1 := by decide +kernel
  rw [he,hv] at h
  simpa only [Nat.cast_ofNat] using h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem lucas_power_2 : (11 : ZMod 6250414366261249)^3125207183130624 = ((6250414366261248 : ℕ) : ZMod 6250414366261249) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := pow_fold bits (by simp : (11 : ZMod 6250414366261249)^0 = ((1 : ℕ) : ZMod 6250414366261249))
  have he : bits.foldl (fun n v => 2*n+v) 0 = 3125207183130624 := by decide +kernel
  have hv : bits.foldl (fun x v => (x*x*11^v)%6250414366261249) 1 = 6250414366261248 := by decide +kernel
  rw [he,hv] at h
  simpa only [Nat.cast_ofNat] using h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem lucas_power_3 : (11 : ZMod 6250414366261249)^2083471455420416 = ((5680880429317012 : ℕ) : ZMod 6250414366261249) := by
  let bits : List ℕ := [1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := pow_fold bits (by simp : (11 : ZMod 6250414366261249)^0 = ((1 : ℕ) : ZMod 6250414366261249))
  have he : bits.foldl (fun n v => 2*n+v) 0 = 2083471455420416 := by decide +kernel
  have hv : bits.foldl (fun x v => (x*x*11^v)%6250414366261249) 1 = 5680880429317012 := by decide +kernel
  rw [he,hv] at h
  simpa only [Nat.cast_ofNat] using h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem lucas_power_60637 : (11 : ZMod 6250414366261249)^103079215104 = ((3838639282577918 : ℕ) : ZMod 6250414366261249) := by
  let bits : List ℕ := [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := pow_fold bits (by simp : (11 : ZMod 6250414366261249)^0 = ((1 : ℕ) : ZMod 6250414366261249))
  have he : bits.foldl (fun n v => 2*n+v) 0 = 103079215104 := by decide +kernel
  have hv : bits.foldl (fun x v => (x*x*11^v)%6250414366261249) 1 = 3838639282577918 := by decide +kernel
  rw [he,hv] at h
  simpa only [Nat.cast_ofNat] using h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem prime_34 : Nat.Prime 6250414366261249 := by
  apply lucas_primality 6250414366261249 (11 : ZMod 6250414366261249)
  · simpa using lucas_power_1
  · intro q hq hd
    rw [show 6250414366261249-1 = 2^35*3*60637 by decide] at hd
    rcases hq.dvd_mul.mp hd with hh | h60637
    · rcases hq.dvd_mul.mp hh with h2 | h3
      · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        subst q
        rw [show (6250414366261249-1)/2 = 3125207183130624 by decide,lucas_power_2]
        decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp h3
        subst q
        rw [show (6250414366261249-1)/3 = 2083471455420416 by decide,lucas_power_3]
        decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 60637)).mp h60637
      subst q
      rw [show (6250414366261249-1)/60637 = 103079215104 by decide,lucas_power_60637]
      decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem root_34 : (41 : ZMod 6250414366261249)^(2^34)+1=0 := by
  exact root_from_certificate 6250414366261249 34 (1 :: List.replicate 34 0)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem exclude_34 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+41^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*41^e*(∏ p ∈ P, p)) :
    e%(2^35) ≠ 2^34 := by
  intro he
  obtain ⟨_,_,_,_,_,square,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have qP := seed 6250414366261249 prime_34 (by decide) (by simp)
    (OMA.FortyOneLevels.root_to_core he root_34)
  exact square 5 (by norm_num) (by decide) (by simp) 6250414366261249 qP (by decide)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem excluded_levels {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+41^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*41^e*(∏ p ∈ P, p))
    (ha : a%4=2) :
    ∀ k ∈ ({31, 32, 34, 36, 39, 45, 52, 60, 62} : Finset ℕ), e%(2^(k+1)) ≠ 2^k := by
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_level hP E ha root_31 (by decide) (by decide) (by decide) (by decide)
  · exact exclude_level hP E ha root_32 (by decide) (by decide) (by decide) (by decide)
  · exact exclude_34 hP E
  · exact exclude_level hP E ha root_36 (by decide) (by decide) (by decide) (by decide)
  · exact exclude_level hP E ha root_39 (by decide) (by decide) (by decide) (by decide)
  · exact exclude_level hP E ha root_45 (by decide) (by decide) (by decide) (by decide)
  · exact exclude_level hP E ha root_52 (by decide) (by decide) (by decide) (by decide)
  · exact exclude_level hP E ha root_60 (by decide) (by decide) (by decide) (by decide)
  · exact exclude_level hP E ha root_62 (by decide) (by decide) (by decide) (by decide)

/-- The first surviving dyadic level, exactly 30. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) →
    n.factorization 41 % 2147483648 = 1073741824 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

/-- All remaining levels are at least 33, with seven further exclusions. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) →
    8589934592 ∣ n.factorization 41 →
    (∀ k ∈ ({34, 36, 39, 45, 52, 60, 62} : Finset ℕ),
      n.factorization 41 % (2^(k+1)) ≠ 2^k) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hs he h20 h28 ha
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf : 41 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have excluded := excluded_levels hP E ha
  by_cases h30 : n.factorization 41 % 2147483648 = 1073741824
  · exact (hA n hn hs h30 h20 h28 ha).trans (le_max_left A B)
  have h31 : n.factorization 41 % 4294967296 ≠ 2147483648 :=
    by simpa using excluded 31 (by decide)
  have z30 : n.factorization 41 % 1073741824 = 0 := Nat.mod_eq_zero_of_dvd he
  have z31 : n.factorization 41 % 2147483648 = 0 :=
    OMA.FortyOneLevels.dyadic_step (by decide) z30 h30
  have z32 : n.factorization 41 % 4294967296 = 0 :=
    OMA.FortyOneLevels.dyadic_step (by decide) z31 h31
  have h32 : n.factorization 41 % 8589934592 ≠ 4294967296 :=
    by simpa using excluded 32 (by decide)
  have z33 : n.factorization 41 % 8589934592 = 0 :=
    OMA.FortyOneLevels.dyadic_step (by decide) z32 h32
  have high : 8589934592 ∣ n.factorization 41 := Nat.dvd_of_mod_eq_zero z33
  have remaining : ∀ k ∈ ({34, 36, 39, 45, 52, 60, 62} : Finset ℕ),
      n.factorization 41 % (2^(k+1)) ≠ 2^k := by
    intro k hk
    exact excluded k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))
  exact (hB n hn hs high remaining h20 h28 ha).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H2_R1
