import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2
/-! A finite sieve for the sole repeated odd prime in the branch with 13 absent.
The proof uses S. W. Graham's unitary-divisor setting, Adam Carter's prime-forest
inequality and Jiho Lee's product bounds from the merged parent. -/

namespace SmallIndependent

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen facts kernel_balance_one prime_dvd_prime_pow one_add_le_B mersenne_bound
   two_pow_of_no_odd_prime one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2
  (far_step close_17 nx7_no13 nx31_no35 nx61_no35 nx127_no35 zleaf_form
   zleaf_peel_bound prod_subset_one_le)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
/-- The exact rational inequality for the prime choices outside the five survivors. -/
theorem four_leaf_table (z : ℕ) (hz : z.Prime) (lo : 11 ≤ z) (hi : z < 211)
    (h13 : z ≠ 13) (eligible : z ∉ ({11,17,19,31,37} : Finset ℕ)) :
    let C := ({2*z-1,4*z-1,8*z-1,16*z-1} : Finset ℕ).filter Nat.Prime
    let X := ∏ q ∈ C, ((q : ℚ) + 1) / ((q : ℚ) - 1)
    let u : ℚ := z
    (19623 / 10000 : ℚ) * (1 + 1 / u^2) *
      (X * ((16*u / (16*u - 2)) * (u^2 / (u^2 - 3)))) < 2 := by
  by_cases large : 79 ≤ z
  · let C := ({2*z-1,4*z-1,8*z-1,16*z-1} : Finset ℕ).filter Nat.Prime
    let B (q : ℕ) : ℚ := ((q : ℚ)+1)/((q : ℚ)-1)
    have posC (q : ℕ) (hq : q∈C) : 0 ≤ B q :=
      (by positivity : (0 : ℚ) ≤ 1+1/(q : ℚ)).trans (one_add_le_B (mem_filter.mp hq).2.two_le)
    have pair (u v : ℕ) (hu : 157≤u) (hv : 631≤v) (hne : u≠v) (sub : C ⊆ {u,v}) :
        ∏ q ∈ C, B q ≤ (158/156)*(632/630) := by
      have oneB (q : ℕ) (hq : q∈({u,v} : Finset ℕ)) : 1 ≤ B q := by
        have hq2 : 2≤q := by
          simp only [mem_insert,mem_singleton] at hq
          rcases hq with rfl|rfl <;> omega
        exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(q : ℚ))).trans (one_add_le_B hq2)
      refine (prod_subset_one_le sub posC oneB).trans ?_
      rw [prod_pair hne]
      exact mul_le_mul ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (by decide) hu).trans (by norm_num))
        ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (by decide) hv).trans (by norm_num))
        ((by norm_num : (0 : ℚ) ≤ 1).trans (oneB v (by simp))) (by norm_num)
    have nod3 (q : ℕ) (hq : q.Prime) (gt : 3<q) : ¬3∣q := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    have xbound : ∏ q ∈ C, B q ≤ (158/156)*(632/630) := by
      by_cases residue : z%3=1
      · apply pair (2*z-1) (8*z-1) (by omega) (by omega) (by omega)
        intro q hq
        obtain ⟨raw,prime⟩ := mem_filter.mp hq
        simp only [mem_insert,mem_singleton] at raw ⊢
        rcases raw with rfl|rfl|rfl|rfl <;> first | tauto | exact False.elim (nod3 _ prime (by omega) (by omega))
      · have z2 : z%3=2 := by have := nod3 z hz (by omega); omega
        apply pair (4*z-1) (16*z-1) (by omega) (by omega) (by omega)
        intro q hq
        obtain ⟨raw,prime⟩ := mem_filter.mp hq
        simp only [mem_insert,mem_singleton] at raw ⊢
        rcases raw with rfl|rfl|rfl|rfl <;> first | tauto | exact False.elim (nod3 _ prime (by omega) (by omega))
    have zq : (79 : ℚ) ≤ z := by exact_mod_cast large
    have zsq : (79 : ℚ)^2 ≤ (z : ℚ)^2 := by gcongr
    have seed : 1+1/(z : ℚ)^2 ≤ 1+1/(79 : ℚ)^2 :=
      add_le_add_right (one_div_le_one_div_of_le (by norm_num) zsq) 1
    have tail1 : 16*(z : ℚ)/(16*(z : ℚ)-2) ≤ 1264/1262 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have tail2 : (z : ℚ)^2/((z : ℚ)^2-3) ≤ 6241/6238 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    have tnonneg : 0 ≤ (z : ℚ)^2/((z : ℚ)^2-3) := div_nonneg (by positivity) (by nlinarith)
    have t1nonneg : 0 ≤ 16*(z : ℚ)/(16*(z : ℚ)-2) := div_nonneg (by positivity) (by linarith)
    have tails := mul_le_mul tail1 tail2 tnonneg (by norm_num)
    have extra := mul_le_mul xbound tails (mul_nonneg t1nonneg tnonneg) (by norm_num)
    refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left seed (by norm_num : (0 : ℚ)≤19623/10000))
      extra (mul_nonneg (prod_nonneg posC) (mul_nonneg t1nonneg tnonneg)) (by norm_num)) ?_
    norm_num
  · have members : z=23 ∨ z=29 ∨ z=41 ∨ z=43 ∨ z=47 ∨ z=53 ∨ z=59 ∨ z=61 ∨ z=67 ∨ z=71 ∨ z=73 := by
      have sieve : ∀ i : Fin 79, i.val.Prime → 11 ≤ i.val → i.val ≠ 13 →
          i.val ∉ ({11,17,19,31,37} : Finset ℕ) →
          i.val=23 ∨ i.val=29 ∨ i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨
          i.val=61 ∨ i.val=67 ∨ i.val=71 ∨ i.val=73 := by decide +kernel
      exact sieve ⟨z,by omega⟩ hz lo h13 eligible
    rcases members with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [Finset.filter_insert, Finset.filter_singleton, Finset.prod_insert]

/-- Four exact candidate leaves account for the small box in the telescoping estimate. -/
theorem four_leaf_product {z : ℕ} (hz : z.Prime) (lo : 11 ≤ z) {S : Finset ℕ} {β : ℕ → ℚ}
    (primes : ∀ q ∈ S, q.Prime)
    (weights : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (shape : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2^k * z^j) :
    let C := ({2*z-1,4*z-1,8*z-1,16*z-1} : Finset ℕ).filter Nat.Prime
    let X := ∏ q ∈ C, ((q : ℚ) + 1) / ((q : ℚ) - 1)
    ∏ q ∈ S, β q ≤ X * ((16*(z : ℚ) / (16*(z : ℚ) - 2)) * ((z : ℚ)^2 / ((z : ℚ)^2 - 3))) := by
  dsimp only
  let C := ({2*z-1,4*z-1,8*z-1,16*z-1} : Finset ℕ).filter Nat.Prime
  let B := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  let T := S.filter (fun q => padicValNat z (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 4)
  have : Fact z.Prime := ⟨hz⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have sub : T ⊆ C := by
    intro q hq
    obtain ⟨hqS, hzq, h2q⟩ := mem_filter.mp hq
    obtain ⟨k, j, hk, _, hkj⟩ := shape q hqS
    rw [hkj, padicValNat_mul_pow_right k j (by omega : z ≠ 2)] at hzq
    rw [hkj, padicValNat_mul_pow_left k j (by omega : 2 ≠ z)] at h2q
    rw [hzq, pow_one] at hkj
    apply mem_filter.mpr
    refine ⟨?_, primes q hqS⟩
    simp only [mem_insert, mem_singleton]
    interval_cases k <;> norm_num at hkj <;> omega
  have oneB (q : ℕ) (hq : q ∈ C) : 1 ≤ B q :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(q : ℚ))).trans
      (one_add_le_B (mem_filter.mp hq).2.two_le)
  have Xpos : 0 ≤ ∏ q ∈ C, B q := prod_nonneg fun q hq => (oneB q hq).trans' (by norm_num)
  refine zleaf_peel_bound hz (by omega) S β (∏ q ∈ C, B q) weights shape ?_ Xpos
  calc
    ∏ q ∈ T, β q ≤ ∏ q ∈ T, B q :=
      prod_le_prod (fun q hq => (weights q (mem_filter.mp hq).1).1)
        (fun q hq => (weights q (mem_filter.mp hq).1).2)
    _ ≤ ∏ q ∈ C, B q :=
      prod_subset_one_le sub (fun q hq => (oneB q (sub hq)).trans' (by norm_num)) oneB


end SmallIndependent
namespace RefinedSmall

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen facts kernel_balance_one prime_dvd_prime_pow one_add_le_B mersenne_bound
   two_pow_of_no_odd_prime one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2
  (far_step close_17 nx7_no13 nx31_no35 nx61_no35 nx127_no35 zleaf_form
   zleaf_peel_bound prod_subset_one_le)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2 (zleaf_box_bound nx73_no37)

/-- In the 37 case, sieve seven binary exponents and sharpen the weight at 73. -/
theorem leaf37 (S : Finset ℕ) (β : ℕ → ℚ) (prime : ∀ q ∈ S, q.Prime)
    (wt : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ)+1)/((q : ℚ)-1))
    (shape : ∀ q ∈ S, ∃ k j : ℕ, 1≤k ∧ 1≤j ∧ q+1=2^k*37^j)
    (w73 : β 73 = (74/73)*(1460/1458)) :
    ∏ q ∈ S, β q ≤ ((74/73)*(1460/1458))*(4736/4733)*(1369/1366) := by
  let U := S.filter (fun q => padicValNat 37 (q+1)=1)
  let V := S.filter (fun q => ¬padicValNat 37 (q+1)=1)
  let A := U.filter (fun q => padicValNat 2 (q+1)<8)
  let B := U.filter (fun q => ¬padicValNat 2 (q+1)<8)
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have extract (q : ℕ) (hq : q∈S) :
      1≤padicValNat 2 (q+1) ∧ 1≤padicValNat 37 (q+1) ∧
      q+1=2^(padicValNat 2 (q+1))*37^(padicValNat 37 (q+1)) := by
    obtain ⟨k,j,hk,hj,eq⟩ := shape q hq
    rw [eq, padicValNat_mul_pow_right k j (by decide : 37≠2),
      padicValNat_mul_pow_left k j (by decide : 2≠37)]
    exact ⟨hk,hj,rfl⟩
  have small {q k : ℕ} (hp : q.Prime) (ka : 1≤k) (kb : k<8) (kq : q+1=2^k*37) : q=73 := by
    interval_cases k <;> norm_num at kq
    · omega
    · obtain rfl : q=147 := by omega
      exact absurd hp (by norm_num)
    · obtain rfl : q=295 := by omega
      exact absurd hp (by norm_num)
    · obtain rfl : q=591 := by omega
      exact absurd hp (by norm_num)
    · obtain rfl : q=1183 := by omega
      exact absurd hp (by norm_num)
    · obtain rfl : q=2367 := by omega
      exact absurd hp (by norm_num)
    · obtain rfl : q=4735 := by omega
      exact absurd hp (by norm_num)
  have asub : A ⊆ {73} := by
    intro q hq
    obtain ⟨hU,hk⟩ := mem_filter.mp hq
    obtain ⟨hS,hj⟩ := mem_filter.mp hU
    obtain ⟨kl,_,eq⟩ := extract q hS
    rw [hj, pow_one] at eq
    exact mem_singleton.mpr (small (prime q hS) kl hk eq)
  have low : ∏ q ∈ A, β q ≤ (74/73)*(1460/1458) := by
    have b := prod_subset_one_le (f:=β) asub (fun q hq => (wt q (mem_filter.mp (mem_filter.mp hq).1).1).1)
      (fun q hq => by obtain rfl := mem_singleton.mp hq; rw [w73]; norm_num)
    simpa [w73] using b
  have high : ∏ q ∈ B, β q ≤ 4736/4733 := by
    refine (zleaf_box_bound (z:=37) (k0:=8) (j0:=1) (by decide) (by decide) (by decide) (by decide) B β
      (fun q hq => wt q (mem_filter.mp (mem_filter.mp hq).1).1) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨hU,hk⟩ := mem_filter.mp hq
    obtain ⟨hS,hj⟩ := mem_filter.mp hU
    obtain ⟨_,_,eq⟩ := extract q hS
    exact ⟨_,_,by omega,by omega,eq⟩
  have rest : ∏ q ∈ V, β q ≤ 1369/1366 := by
    refine (zleaf_box_bound (z:=37) (k0:=1) (j0:=2) (by decide) (by decide) (by decide) (by decide) V β
      (fun q hq => wt q (mem_filter.mp hq).1) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨hS,hj⟩ := mem_filter.mp hq
    obtain ⟨kl,jl,eq⟩ := extract q hS
    exact ⟨_,_,kl,by omega,eq⟩
  have sep : (∏ q ∈ S, β q) = (∏ q ∈ U, β q)*(∏ q ∈ V, β q) := (prod_filter_mul_prod_filter_not S _ β).symm
  have sepU : (∏ q ∈ U, β q) = (∏ q ∈ A, β q)*(∏ q ∈ B, β q) := (prod_filter_mul_prod_filter_not U _ β).symm
  rw [sep,sepU]
  exact mul_le_mul (mul_le_mul low high (prod_nonneg fun q hq => (wt q (mem_filter.mp (mem_filter.mp hq).1).1).1) (by norm_num))
    rest (prod_nonneg fun q hq => (wt q (mem_filter.mp hq).1).1) (by norm_num)

end RefinedSmall
namespace SmallNineteen
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem double_factor {k e : ℕ} (hk : 0<k) (div : k∣e) (no : e%(2*k)≠k) : 2*k∣e := by
  obtain ⟨t,rfl⟩ := div
  rcases Nat.even_or_odd t with ⟨u,hu⟩|⟨u,hu⟩
  · exact ⟨u,by rw [hu]; ring⟩
  · apply False.elim (no _)
    rw [hu,show k*(2*u+1)=k+(2*k)*u by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- A seed obstruction for each of the first eight possible 2-adic orders of the exponent. -/
theorem kernel_exponent {m e : ℕ} {P : Finset ℕ}
    (pP : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^m+1)*(1+19^e)*(∏ p∈P, (p+1))=2^(m+1)*19^e*∏ p∈P,p)
    (m4 : m%4=2) (h5 : 5∈P) (h13 : 13∉P) : 256∣e := by
  have hz : Nat.Prime 19 := by decide
  have ed (k p : ℕ) (hit : p∣1+19^k) (h : e%(2*k)=k) : p∣1+19^e :=
    hit.trans (one_add_pow_dvd_of_odd_mul h)
  have five : 5∣2^m+1 := by
    simpa [add_comm] using (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2) m4)
  obtain ⟨cl,_,uniq,binary,_,sq,seed,_⟩ := facts pP (prime_dvd_prime_pow hz) E
  have hop (q p : ℕ) (hq : q.Prime) (qn : q≠2 ∧ q≠19) (hp : p∈P) (hit : q∣p+1) : q∈P :=
    cl q hq qn.1 (by simpa using qn.2) p hp hit
  have enter (q : ℕ) (hq : q.Prime) (qn : q≠2 ∧ q≠19) (hit : q∣1+19^e) : q∈P :=
    seed q hq qn.1 (by simpa using qn.2) hit
  have fP := binary 5 (by decide) (by decide) (by decide) five
  have no1 : e%2≠1 := by
    intro h
    exact S_sq pP (prime_dvd_prime_pow hz) E (by decide : Nat.Prime 5) (by decide) (by decide)
      ((mul_dvd_mul five (ed 1 5 (by decide) h)).mul_right _)
  have no2 : e%4≠2 := by
    intro h
    have p := enter 181 (by norm_num) (by decide) (ed 2 _ (by norm_num) h)
    exact h13 (hop 13 181 (by decide) (by decide) p (by decide))
  have no4 : e%8≠4 := by
    intro h
    have p := enter 17 (by decide) (by decide) (ed 4 _ (by norm_num) h)
    exact sq 3 (by decide) (by decide) (by decide) 17 p (by decide)
  have no8 : e%16≠8 := by
    intro h
    have p := enter 15073 (by norm_num) (by decide) (ed 8 _ (by norm_num) h)
    have q := hop 7537 15073 (by norm_num) (by decide) p (by norm_num)
    have r := hop 3769 7537 (by norm_num) (by decide) q (by norm_num)
    exact fP _ r (by norm_num)
  have no16 : e%32≠16 := by
    intro h
    have p := enter 97 (by norm_num) (by decide) (ed 16 _ (by norm_num) h)
    exact sq 7 (by decide) (by decide) (by decide) 97 p (by decide)
  have no32 : e%64≠32 := by
    intro h
    have p := enter 151681 (by norm_num) (by decide) (ed 32 _ (by norm_num) h)
    have q := hop 149 151681 (by norm_num) (by decide) p (by norm_num)
    exact fP _ q (by norm_num)
  have no64 : e%128≠64 := by
    intro h
    have p := enter 36097 (by norm_num) (by decide) (ed 64 _ (by norm_num) h)
    have q := hop 18049 36097 (by norm_num) (by decide) p (by norm_num)
    exact fP _ q (by norm_num)
  have no128 : e%256≠128 := by
    intro h
    have p := enter 257 (by norm_num) (by decide) (ed 128 _ (by norm_num) h)
    exact (by decide : 257≠5) (uniq 3 (by decide) (by decide) (by decide) 257 p 5 h5 (by decide) (by decide))
  have h2 : 2∣e := double_factor (by decide : 0<1)  (one_dvd e) no1
  have h4 : 4∣e := double_factor (by decide : 0<2) h2 no2
  have h8 : 8∣e := double_factor (by decide : 0<4) h4 no4
  have h16 : 16∣e := double_factor (by decide : 0<8) h8 no8
  have h32 : 32∣e := double_factor (by decide : 0<16) h16 no16
  have h64 : 64∣e := double_factor (by decide : 0<32) h32 no32
  have h128 : 128∣e := double_factor (by decide : 0<64) h64 no64
  have h256 : 256∣e := double_factor (by decide : 0<128) h128 no128
  exact h256

theorem exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    (m4 : padicValNat 2 n%4=2) (h5 : 5∣n) (h13 : ¬13∣n) : 256∣n.factorization 19 := by
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨pP,E⟩ := kernel_balance_one hn (z:=19) (Nat.mem_primeFactors.mpr ⟨by decide,zd,hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact kernel_exponent pP E m4 (mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.2.ne'⟩⟩,by decide⟩) (fun h => h13 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1)))

end SmallNineteen
namespace SmallForce

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen facts kernel_balance_one prime_dvd_prime_pow one_add_le_B mersenne_bound
   two_pow_of_no_odd_prime one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2
  (far_step close_17 nx7_no13 nx31_no35 nx61_no35 nx127_no35 zleaf_form
   zleaf_peel_bound prod_subset_one_le)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2 (zleaf_box_bound nx73_no37)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2 (nx37_no3)

private theorem row {j t : ℕ} (hj : 1≤j) (ht : 1≤t) (S C : Finset ℕ) (β : ℕ→ℚ)
    (wt : ∀ q∈S, 0≤β q ∧ β q≤((q:ℚ)+1)/((q:ℚ)-1))
    (one : ∀ q∈C, 1≤β q)
    (shape : ∀ q∈S, ∃ k, 1≤k ∧ q+1=2^k*19^j)
    (low : ∀ q∈S, ∀ k, 1≤k → k<t → q+1=2^k*19^j → q∈C) :
    ∏ q∈S,β q ≤ (∏ q∈C,β q)*((2^(t-1)*(19:ℚ)^j)/(2^(t-1)*(19:ℚ)^j-3)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let A := S.filter (fun q => padicValNat 2 (q+1)<t)
  let B := S.filter (fun q => ¬padicValNat 2 (q+1)<t)
  have extk {q : ℕ} (hq : q∈S) : 1≤padicValNat 2 (q+1) ∧ q+1=2^(padicValNat 2 (q+1))*19^j := by
    obtain ⟨k,hk,eq⟩ := shape q hq
    rw [eq, padicValNat_mul_pow_left k j (by decide : 2≠19)]
    exact ⟨hk,rfl⟩
  have sub : A⊆C := by
    intro q hq
    obtain ⟨hs,kt⟩ := mem_filter.mp hq
    exact low q hs _ (extk hs).1 kt (extk hs).2
  have tot := prod_subset_one_le sub (fun q hq => (wt q (mem_filter.mp hq).1).1) one
  have far := zleaf_box_bound (z:=19) (k0:=t) (j0:=j) (by decide) (by decide) ht hj B β
    (fun q hq => wt q (mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hs,kt⟩ := mem_filter.mp hq
      exact ⟨_,j,by omega,le_rfl,(extk hs).2⟩)
  change ∏ q∈S,β q ≤ _
  rw [←prod_filter_mul_prod_filter_not S (fun q => padicValNat 2 (q+1)<t) β]
  exact mul_le_mul tot far (prod_nonneg fun q hq => (wt q (mem_filter.mp hq).1).1)
    (prod_nonneg fun q hq => (one q hq).trans' (by norm_num))

private theorem root19_one {k q : ℕ} (hp : q.Prime) (hk : 1≤k) (kt : k<8) (eq : q+1=2^k*19^1) :
    q∈({37,151,607}:Finset ℕ) := by
  simp only [mem_insert, mem_singleton]
  interval_cases k <;> norm_num at eq
  · omega
  · obtain rfl : q=75 := by omega
    exact absurd hp (by norm_num)
  · omega
  · obtain rfl : q=303 := by omega
    exact absurd hp (by norm_num)
  · omega
  · obtain rfl : q=1215 := by omega
    exact absurd hp (by norm_num)
  · obtain rfl : q=2431 := by omega
    exact absurd hp (by norm_num)

private theorem root19_two {k q : ℕ} (hp : q.Prime) (hk : 1≤k) (kt : k<3) (eq : q+1=2^k*19^2) : False := by
  interval_cases k <;> norm_num at eq
  · obtain rfl : q=721 := by omega
    exact absurd hp (by norm_num)
  · obtain rfl : q=1443 := by omega
    exact absurd hp (by norm_num)

theorem leaf19 (S : Finset ℕ) (β : ℕ→ℚ) (hp : ∀ q∈S, q.Prime)
    (wt : ∀ q∈S, 0≤β q ∧ β q≤((q:ℚ)+1)/((q:ℚ)-1))
    (shape : ∀ q∈S, ∃ k j, 1≤k ∧ 1≤j ∧ q+1=2^k*19^j)
    (g37 : 1≤β 37) (g151 : β 151=(152/151)*(604/602)) (g607 : β 607=608/606) :
    ∏ q∈S, β q ≤ β 37*((152/151)*(604/602))*(608/606)*(2432/2429)*(1444/1441)*(6859/6856) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let A := S.filter (fun q => padicValNat 19 (q+1)=1)
  let T := S.filter (fun q => ¬padicValNat 19 (q+1)=1)
  let B := T.filter (fun q => padicValNat 19 (q+1)=2)
  let V := T.filter (fun q => ¬padicValNat 19 (q+1)=2)
  have ex (q : ℕ) (hq : q∈S) :
      ∃ k j, 1≤k ∧ 1≤j ∧ q+1=2^k*19^j ∧ j=padicValNat 19 (q+1) := by
    obtain ⟨k,j,hk,hj,e⟩ := shape q hq
    exact ⟨k,j,hk,hj,e,by rw [e,padicValNat_mul_pow_right k j (by decide : 19≠2)]⟩
  have u : ∏ q∈A,β q ≤ β 37*((152/151)*(604/602))*(608/606)*(2432/2429) := by
    refine (row (j:=1) (t:=8) (by decide) (by decide) A {37,151,607} β (fun q hq => wt q (mem_filter.mp hq).1) ?_ ?_ ?_).trans ?_
    · intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl
      · exact g37
      · rw [g151]; norm_num
      · rw [g607]; norm_num
    · intro q hq
      obtain ⟨hs,hj⟩ := mem_filter.mp hq
      obtain ⟨k,j,hk,_,e,ej⟩ := ex q hs
      exact ⟨k,hk,by simpa [ej.trans hj] using e⟩
    · intro q hq
      exact fun _ => root19_one (hp q (mem_filter.mp hq).1)
    · norm_num [Finset.prod_insert, g151,g607]
      ring_nf
      rfl
  have v : ∏ q∈B,β q ≤ 1444/1441 := by
    refine (row (j:=2) (t:=3) (by decide) (by decide) B ∅ β (fun q hq => wt q (mem_filter.mp (mem_filter.mp hq).1).1)
      (by simp) ?_ ?_).trans (by norm_num)
    · intro q hq
      obtain ⟨hT,hj⟩ := mem_filter.mp hq
      obtain ⟨k,j,hk,_,e,ej⟩ := ex q (mem_filter.mp hT).1
      exact ⟨k,hk,by simpa [ej.trans hj] using e⟩
    · intro q hq k hk kt eq
      exact (root19_two (hp q (mem_filter.mp (mem_filter.mp hq).1).1) hk kt eq).elim
  have x : ∏ q∈V,β q ≤ 6859/6856 := by
    refine (zleaf_box_bound (z:=19) (k0:=1) (j0:=3) (by decide) (by decide) (by decide) (by decide) V β
      (fun q hq => wt q (mem_filter.mp (mem_filter.mp hq).1).1) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨hT,n2⟩ := mem_filter.mp hq
    obtain ⟨hs,n1⟩ := mem_filter.mp hT
    obtain ⟨k,j,hk,hj,e,ej⟩ := ex q hs
    exact ⟨k,j,hk,by omega,e⟩
  have split : (∏ q∈S,β q)=(∏ q∈A,β q)*(∏ q∈T,β q) := (prod_filter_mul_prod_filter_not S _ β).symm
  have splitT : (∏ q∈T,β q)=(∏ q∈B,β q)*(∏ q∈V,β q) := (prod_filter_mul_prod_filter_not T _ β).symm
  rw [split,splitT,←mul_assoc]
  have b0 : 0≤β 37 := g37.trans' (by norm_num)
  exact mul_le_mul (mul_le_mul u v (prod_nonneg fun q hq => (wt q (mem_filter.mp (mem_filter.mp hq).1).1).1) (by positivity))
    x (prod_nonneg fun q hq => (wt q (mem_filter.mp (mem_filter.mp hq).1).1).1) (by positivity)


theorem kernel_exclude {a e z : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (lo : 11≤z) (hi : z<211) (z13 : z≠13) (nz : z∉P)
    (miss : z≠11 ∧ z≠17 ∧ (z=19 → 31∉P ∨ 37∉P))
    (he : 2≤e) (he4 : z=19 → 4≤e) (ha : 17 ≤ a) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a + 1) * (1 + z^e) * (∏ p ∈ P, (p + 1)) =
      2^(a + 1) * z^e * (∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (five : ∀ p ∈ P, ¬5 ∣ p + 1) (absent : 13 ∉ P)
    (thirteen : ∀ p ∈ P, ¬13 ∣ p + 1) (square : ∀ p ∈ P, ¬49 ∣ p + 1) : False := by

  let b7 : ℚ := (8 / 7) * (224 / 222)
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := if 31∈P then (32/31)*b61 else 1
  let b73 : ℚ := (74/73)*(1460/1458)
  let b37 : ℚ := if 37∈P then (38/37)*b73 else 1
  let b151 : ℚ := (152/151)*(604/602)
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β (p : ℕ) : ℚ :=
    if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7
    else if p = 31 then b31 else if p=37 then b37 else if p = 61 then b61 else if p = 73 then b73 else if p = 127 then b127 else if p=151 then b151
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have ordinary (p : ℕ) (h : p ∉ ({3,5,7,31,37,61,73,127,151} : Finset ℕ)) :
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [β, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2]
  have weights (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    as_aux_lemma =>
      by_cases h : p ∈ ({3,5,7,31,37,61,73,127,151} : Finset ℕ)
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num [β]
        · norm_num [β]
        · norm_num [β,b7]
        · norm_num [β,b31,b61,hp]
        · norm_num [β,b37,b73,hp]
        · norm_num [β,b61]
        · norm_num [β,b73]
        · norm_num [β,b127]
        · norm_num [β,b151]
      · rw [ordinary p h]
        exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have transition (p : ℕ) (hp : p ∈ P) (c : ℕ) (hc : c ∈ P) (hd : c ∣ p + 1)
      (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({z} : Finset ℕ) → r ∣ p + 1 → c ≤ r)
      (special : β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    as_aux_lemma =>
      have hcases : c ∈ ({3,5,7,31,37,61,73,127,151} : Finset ℕ) := by
        by_contra h
        exact special (ordinary c h)
      have noc3 (hlt : 3 < c) : ¬ 3 ∣ p + 1 :=
        fun hh => Nat.not_le_of_lt hlt (hmin 3 (by decide) (by decide) (by simp; omega) hh)
      have upper := (weights p hp).2
      have hprime := (hP p hp).1
      have no5 := five p hp
      simp only [mem_insert, mem_singleton] at hcases
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain rfl := three p hp hd
        norm_num [β]
      · exact False.elim (no5 hd)
      · have hlarge := nx7_no13 hprime (fun h => absent (h ▸ hp)) hd
          (noc3 (by decide)) no5 (thirteen p hp) (square p hp)
        exact far_step (N := 223) (by decide) hlarge upper (by norm_num [β, b7])
      · rcases nx31_no35 hprime hd (noc3 (by decide)) no5 with rfl | hfar
        · norm_num [β, b31, b61, hc]
        · exact far_step (N := 433) (by decide) hfar upper (by norm_num [β, b31, b61, hc])
      · rcases nx37_no3 hprime hd (noc3 (by decide)) with rfl|far
        · norm_num [β,b37,b73,hc]
        · exact far_step (N:=739) (by decide) far upper (by norm_num [β,b37,b73,hc])
      · exact far_step (N := 487) (by decide)
          (nx61_no35 hprime hd (noc3 (by decide)) no5) upper (by norm_num [β, b61])
      · have noc7 : ¬ 7∣p+1 := fun h =>
          Nat.not_le_of_lt (by decide : 7<73) (hmin 7 (by decide) (by decide) (by simp; omega) h)
        exact far_step (N:=1459) (by decide) (nx73_no37 hprime hd (noc3 (by decide)) noc7) upper
          (by norm_num [β,b73])
      · exact far_step (N := 1777) (by decide)
          (nx127_no35 hprime hd (noc3 (by decide)) no5) upper (by norm_num [β, b127])
      · have min151 {p : ℕ} (prime : p.Prime) (dv : 151∣p+1) : 603≤p := by
          obtain ⟨j,eq⟩ := dv
          by_contra! sm
          have hi : j<4 := by omega
          interval_cases j
          · omega
          · obtain rfl : p=150 := by omega
            exact absurd prime (by norm_num)
          · obtain rfl : p=301 := by omega
            exact absurd prime (by norm_num)
          · obtain rfl : p=452 := by omega
            exact absurd prime (by norm_num)
        exact far_step (N:=603) (by decide) (min151 hprime hd) upper (by norm_num [β,b151])
  obtain ⟨L, sub, leaves, bound⟩ := master_gen hP (prime_dvd_prime_pow hz)
    (pow_pos hz.pos e) balance β weights transition
  have leaf (q : ℕ) (hq : q ∈ L) (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ q + 1) :
      r = z := mem_singleton.mp (leaves q hq r hr h2 hd)
  have positive (q : ℕ) (hq : q ∈ L) : 0 < β q :=
    lt_of_lt_of_le (by positivity) (weights q (sub hq)).1
  let S := L.filter (fun q => z ∣ q + 1)
  let T := L.filter (fun q => ¬ z ∣ q + 1)
  let M : ℚ := ((8/5)*b7*b31*b127)*(2048/2047)
  have sm_prod : ∏ q ∈ T, β q ≤ M := by
    refine (mersenne_bound β T (fun q hq => (hP q (sub (mem_filter.mp hq).1)).1) ?_ ?_ ?_).trans ?_
    · intro q hq
      obtain ⟨hqL, hno⟩ := mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun r hr h2 hd => hno (leaf q hqL r hr h2 hd ▸ hd))
    · intro q hq
      have hqL := (mem_filter.mp hq).1
      exact ⟨positive q hqL, (weights q (sub hqL)).2⟩
    · by_cases t : 31∈P <;> norm_num [t,β, b7, b31, b61, b73, b127]
    · by_cases t : 31∈P <;> norm_num [t,β, b7, b31, b61, b73, b127, M]

  let C := ({2*z-1,4*z-1,8*z-1,16*z-1}:Finset ℕ).filter Nat.Prime
  let X := ∏ q∈C, ((q:ℚ)+1)/((q:ℚ)-1)
  let Z0 := X*((16*(z:ℚ)/(16*(z:ℚ)-2))*((z:ℚ)^2/((z:ℚ)^2-3)))
  let Z19 := b37*((152/151)*(604/602))*(608/606)*(2432/2429)*(1444/1441)*(6859/6856)
  let Z : ℚ := if z=19 then Z19 else if z=31 then (62/60)*((496/494)*(961/958)) else if z=37 then ((74/73)*(1460/1458))*(4736/4733)*(1369/1366) else Z0
  have hpS q (hq : q∈S) := (hP q (sub (mem_filter.mp hq).1)).1
  have wt q (hq : q∈S) : 0≤β q ∧ β q≤((q:ℚ)+1)/((q:ℚ)-1) :=
    ⟨(positive q (mem_filter.mp hq).1).le,(weights q (sub (mem_filter.mp hq).1)).2⟩
  have shape := zleaf_form hz (by omega : 7≤z) hP sub leaf
  have hzS : ∏ q∈S,β q≤Z := by
    by_cases n19 : z=19
    · subst z
      have good : 1≤β 37 := by by_cases h : 37∈P <;> norm_num [β,b37,b73,h]
      exact leaf19 S β hpS wt shape good (by norm_num [β,b151]) (by norm_num [β])
    by_cases n31 : z=31
    · subst z
      refine (SmallIndependent.four_leaf_product hz lo hpS wt shape).trans ?_
      change _ ≤ (62/60:ℚ)*((496/494)*(961/958))
      norm_num [Finset.filter_insert, Finset.filter_singleton, Finset.prod_insert]
    by_cases n37 : z=37
    · subst z
      exact RefinedSmall.leaf37 S β hpS wt shape (by norm_num [β,b73])
    simpa only [Z,if_neg n19,if_neg n31,if_neg n37] using (SmallIndependent.four_leaf_product hz lo hpS wt shape)
  have nzS : 0 ≤ ∏ q ∈ S, β q := prod_nonneg fun q hq => (positive q (mem_filter.mp hq).1).le
  have hZ : 0 ≤ Z := nzS.trans hzS
  have all_prod : ∏ q ∈ L, β q ≤ M * Z := by
    calc
      ∏ q ∈ L, β q = (∏ q ∈ T, β q) * ∏ q ∈ S, β q := by
        rw [mul_comm]
        exact (prod_filter_mul_prod_filter_not L (fun q => z ∣ q + 1) β).symm
      _ ≤ _ := mul_le_mul sm_prod hzS nzS (by by_cases h : 31∈P <;> norm_num [M,b7,b31,b61,b127,h])
  let exp : ℕ := if z=19 then 4 else 2
  have enough : exp≤e := by by_cases h : z=19
                            · simpa [exp,h] using he4 h
                            · simpa [exp,h] using he
  have hzQ : (1 : ℚ) ≤ z := by exact_mod_cast (show 1≤z by omega)
  have hK : ((1 + z^e : ℕ) : ℚ) / ((z^e : ℕ) : ℚ) ≤ 1 + 1/(z : ℚ)^exp := by
    push_cast
    rw [add_div, div_self (by positivity), add_comm]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hzQ enough)) 1
  have main : (2 : ℚ) ≤ (1 + 1/(2 : ℚ)^a) * (1 + 1/(z : ℚ)^exp) * (M * Z) :=
    bound.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) all_prod
      (prod_nonneg fun q hq => (positive q hq).le) (by positivity))
  apply close_17 ha main (by positivity) (mul_nonneg (by by_cases h : 31∈P <;> norm_num [M,b7,b31,b61,b127,h]) hZ)
  by_cases n19 : z=19
  · subst z
    rcases miss.2.2 rfl with h|h
    · by_cases t : 37∈P <;> norm_num [exp,M,Z,Z19,b7,b31,b61,b127,b37,b73,h,t]
    · by_cases t : 31∈P <;> norm_num [exp,M,Z,Z19,b7,b31,b61,b127,b37,b73,h,t]
  by_cases n31 : z=31
  · subst z
    norm_num [M,Z,exp,b7,b31,b61,b127,nz]
  by_cases n37 : z=37
  · subst z
    by_cases h : 31∈P <;> norm_num [M,Z,exp,b7,b31,b61,b127,h]
  have outside : z∉({11,17,19,31,37}:Finset ℕ) := by
    simp [miss.1,miss.2.1,n19,n31,n37]
  have zz : Z=Z0 := by simp [Z,n19,n31,n37]
  have e2 : exp=2 := by simp [exp,n19]
  rw [zz,e2]
  have h0 : 0≤Z0 := by simpa [zz] using hZ
  calc
    (1+1/(2:ℚ)^17)*(1+1/(z:ℚ)^2)*(M*Z0) = ((1+1/(2:ℚ)^17)*M)*(1+1/(z:ℚ)^2)*Z0 := by ring
    _ ≤ (19623/10000:ℚ)*(1+1/(z:ℚ)^2)*Z0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by by_cases h : 31∈P <;> norm_num [M,b7,b31,b61,b127,h]) (by positivity)) h0
    _ < 2 := SmallIndependent.four_leaf_table z hz lo hi z13 outside

theorem classify {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz11 : 11≤z) (hi : z<211) (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (ha : 17≤padicValNat 2 n) (hmod : padicValNat 2 n%4=2) (h5 : 5∣n) (h13 : ¬13∣n) :
    z=11 ∨ z=17 ∨ (z=19 ∧ 31∣n ∧ 37∣n) := by
  by_contra bad
  obtain ⟨divz, simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz13 : z ≠ 13 := fun h => h13 (h ▸ divz)
  have zpf := Nat.mem_primeFactors.mpr ⟨hz, divz, hn.2.ne'⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one hn zpf (by omega) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hzz : p ≠ z) :
      p ∈ P ↔ p ∣ n := by
    simp [P, hp, h2, hzz, Nat.mem_primeFactors, hn.2.ne']
  have e2 := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs z).mpr rfl).2.2
  have h5P := (memP 5 (by decide) (by decide) (by omega)).mpr h5
  have h13P : 13 ∉ P := fun hp => h13 ((memP 13 (by decide) (by decide) (Ne.symm hz13)).mp hp)
  obtain ⟨closed, _, unique, binary, _, nonsquare, _, _⟩ :=
    facts primes (prime_dvd_prime_pow hz) balance
  have seed : 5 ∣ 2^padicValNat 2 n + 1 := by
    simpa [add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) hmod)
  have zn : z∉P := by simp [P]
  have miss : z≠11 ∧ z≠17 ∧ (z=19 → 31∉P ∨ 37∉P) := by
    refine ⟨fun h => bad (Or.inl h), fun h => bad (Or.inr (Or.inl h)),?_⟩
    intro eq
    by_cases h : 31∈P
    · exact Or.inr fun t => bad (Or.inr (Or.inr ⟨eq,(memP 31 (by decide) (by decide) (by omega)).mp h,
        (memP 37 (by decide) (by decide) (by omega)).mp t⟩))
    · exact Or.inl h
  have four : z=19 → 4≤n.factorization z := by
    rintro rfl
    have d := SmallNineteen.exponent hn hs hmod h5 h13
    have := Nat.le_of_dvd (show 0<n.factorization 19 by omega) d
    omega
  refine kernel_exclude hz hz11 hi hz13 zn miss e2 four ha primes balance ?_ ?_ h13P ?_ ?_
  · exact fun p hp hd => unique 3 (by decide) (by decide) (by simp; omega) p hp 5 h5P hd (by decide)
  · exact binary 5 (by decide) (by decide) (by simp; omega) seed
  · exact fun p hp hd => h13P (closed 13 (by decide) (by decide) (by simpa using Ne.symm hz13) p hp hd)
  · exact nonsquare 7 (by decide) (by decide) (by simp; omega)


end SmallForce

namespace No13Eleven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen mersenne_bound prime_dvd_prime_pow two_pow_of_no_odd_prime one_add_le_B facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2 (zleaf_box_bound zleaf_form close_17 far_step nx7_no13 nx61_no35 nx127_no35)

private theorem no_factor {n d : ℕ} (prime : n.Prime) (cert : 1 < d ∧ d < n ∧ d ∣ n) : False := by
  rcases prime.eq_one_or_self_of_dvd d cert.2.2 with a|a <;> omega

set_option maxRecDepth 100000 in
private theorem eleven_leaf_bound {S : Finset ℕ} {β : ℕ → ℚ}
    (prime : ∀ q ∈ S, q.Prime)
    (form : ∀ q ∈ S, ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*11^j)
    (weights : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (a43 : 1 ≤ β 43) (a241 : 1 ≤ β 241) (a967 : 1 ≤ β 967) :
    ∏ q ∈ S, β q ≤ β 43*β 241*β 967*(5632/5629)*(1331/1328) := by
  classical
  let k : ℕ → ℕ := fun q => if h : q ∈ S then (form q h).choose else 0
  let j : ℕ → ℕ := fun q => if h : q ∈ S then ((form q h).choose_spec).choose else 0
  have kj (q : ℕ) (h : q ∈ S) : 1 ≤ k q ∧ 1 ≤ j q ∧ q+1=2^(k q)*11^(j q) := by
    simpa [k,j,h] using ((form q h).choose_spec).choose_spec
  let U := S.filter (fun q => k q < 10)
  let V := S.filter (fun q => ¬k q < 10)
  let W := U.filter (fun q => j q < 3)
  let Y := U.filter (fun q => ¬j q < 3)
  have uv : (∏q ∈ S, β q)=(∏q ∈ U, β q)*(∏q ∈ V, β q) := (prod_filter_mul_prod_filter_not S _ β).symm
  have wy : (∏q ∈ U, β q)=(∏q ∈ W, β q)*(∏q ∈ Y, β q) := (prod_filter_mul_prod_filter_not U _ β).symm
  have hu : U⊆S := filter_subset _ _
  have hv : V⊆S := filter_subset _ _
  have hw : W⊆U := filter_subset _ _
  have hy : Y⊆U := filter_subset _ _
  have w : ∏q ∈ W, β q ≤ β 43*β 241*β 967 := by
    have sub : W ⊆ ({43,241,967}:Finset ℕ) := by
      intro q h
      obtain ⟨kl,jl,eq⟩ := kj q (hu (hw h))
      have ku := (mem_filter.mp (hw h)).2
      have ju := (mem_filter.mp h).2
      let f (i l : ℕ) := ([0,2,2,0,3,0,0,0,3,0,3,0,3,5,3,0,3,7,3,19,3,0,3,17,3,5,3,7,3,41] : List ℕ)[3*i+l]?.getD 0
      have table : ∀ i : Fin 10, ∀ l : Fin 3, 1 ≤ i.val → 1 ≤ l.val →
          let q := 2^i.val*11^l.val-1
          let d := f i.val l.val
          q ∈ ({43,241,967}:Finset ℕ) ∨ (1 < d ∧ d < q ∧ d ∣ q) := by decide +kernel
      have eq' : 2^(k q)*11^(j q)-1=q := by omega
      have t := table ⟨k q,ku⟩ ⟨j q,ju⟩ kl jl
      change _ ∈ ({43,241,967}:Finset ℕ) ∨ (1 < _ ∧ _ < 2^(k q)*11^(j q)-1 ∧ _ ∣ 2^(k q)*11^(j q)-1) at t
      rw [eq'] at t
      exact t.resolve_right (no_factor (prime q (hu (hw h))))
    have est := Finset.prod_le_prod_of_subset_of_one_le (f:=β) sub
      (fun q h => (weights q (hu (hw h))).1) (fun q h _ => by
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> assumption)
    simpa [mul_assoc, mul_left_comm, mul_comm] using est
  have v : ∏q ∈ V, β q ≤ 5632/5629 := by
    apply (zleaf_box_bound (z:=11) (k0:=10) (j0:=1) (by decide) (by decide) (by decide) (by decide) V β
      (fun q h => weights q (hv h)) (fun q h => ⟨k q,j q,by have := (mem_filter.mp h).2; omega,(kj q (hv h)).2⟩)).trans
    norm_num
  have y : ∏q ∈ Y, β q ≤ 1331/1328 := by
    apply (zleaf_box_bound (z:=11) (k0:=1) (j0:=3) (by decide) (by decide) (by decide) (by decide) Y β
      (fun q h => weights q (hu (hy h))) (fun q h => ⟨k q,j q,(kj q (hu (hy h))).1,by have := (mem_filter.mp h).2; omega,(kj q (hu (hy h))).2.2⟩)).trans
    norm_num
  rw [uv, wy]
  have t := mul_le_mul w y (prod_nonneg fun q h => (weights q (hu (hy h))).1) (by positivity)
  have a := mul_le_mul t v (prod_nonneg fun q h => (weights q (hv h)).1) (by positivity)
  linarith only [a]


set_option maxRecDepth 100000 in
private theorem next31 {p : ℕ} (prime : p.Prime) (hit : 31 ∣ p+1)
    (n3 : ¬3 ∣ p+1) (n5 : ¬5 ∣ p+1) (n7 : ¬7 ∣ p+1) : p=61 ∨ 991 ≤ p := by
  by_contra! h
  obtain ⟨k,hk⟩ := hit
  let f (i : ℕ) := ([0,2,0,2,3,2,5,2,13,2,3,2,7,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,0,2] : List ℕ)[i]?.getD 0
  have cert : ∀ i : Fin 32, 1 ≤ i.val → ¬3 ∣ 31*i.val → ¬5 ∣ 31*i.val → ¬7 ∣ 31*i.val →
    let q := 31*i.val-1
    let d := f i.val
    q=61 ∨ (1 < d ∧ d < q ∧ d ∣ q) := by decide +kernel
  have eq : 31*k-1=p := by omega
  have kl : 1 ≤ k := by omega
  have t := cert ⟨k, by omega⟩ kl (hk ▸ n3) (hk ▸ n5) (hk ▸ n7)
  change 31*k-1=61 ∨ (1 < f k ∧ f k < 31*k-1 ∧ f k ∣ 31*k-1) at t
  rw [eq] at t
  exact h.1 (t.resolve_right (no_factor prime))

set_option maxRecDepth 100000 in
private theorem next43 {p : ℕ} (prime : p.Prime) (hit : 43 ∣ p+1)
    (n3 : ¬3 ∣ p+1) (n5 : ¬5 ∣ p+1) (n7 : ¬7 ∣ p+1) (n13 : ¬13 ∣ p+1) : 3181 ≤ p := by
  by_contra! h
  obtain ⟨k,hk⟩ := hit
  let f (i : ℕ) := ([0,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,7,2,23,2,3,2,5,2,31,2,3,2,0,2,7,2,3,2,11,2,29,2,3,2,0,2,5,2,3,2,0,2,37,2,3,2,5,2] : List ℕ)[i]?.getD 0
  have cert : ∀ i : Fin 74, 1 ≤ i.val → ¬3 ∣ 43*i.val → ¬5 ∣ 43*i.val → ¬7 ∣ 43*i.val → ¬13 ∣ 43*i.val →
    let q := 43*i.val-1
    let d := f i.val
    (1 < d ∧ d < q ∧ d ∣ q) := by decide +kernel
  have eq : 43*k-1=p := by omega
  have kl : 1 ≤ k := by omega
  have t := cert ⟨k, by omega⟩ kl (hk ▸ n3) (hk ▸ n5) (hk ▸ n7) (hk ▸ n13)
  change 1 < f k ∧ f k < 43*k-1 ∧ f k ∣ 43*k-1 at t
  rw [eq] at t
  exact no_factor prime t

set_option maxHeartbeats 1200000 in
theorem forced_three {m e : ℕ} {P : Finset ℕ} (large : 17 ≤ m) (even : Even e) (he : 2 ≤ e)
    (hp : ∀ q ∈ P, q.Prime ∧ q≠2)
    (balance : (2^m+1)*(1+11^e)*(∏ p ∈ P,(p+1))=2^(m+1)*11^e*(∏ p ∈ P,p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5) (five : ∀ p ∈ P, ¬5 ∣ p+1)
    (h13 : 13 ∉ P) (z13 : ∀ p ∈ P, ¬13 ∣ p+1) (z49 : ∀ p ∈ P, ¬49 ∣ p+1) :
    31 ∈ P ∧ 43 ∈ P ∧ 61 ∈ P := by
  classical
  let t61 : ℚ := if e=2 then 62/61 else (62/61)*(488/486)
  let t31 : ℚ := if 31 ∈ P then (32/31)*(if 61 ∈ P then t61 else 992/990) else 1
  let t43 : ℚ := if 43 ∈ P then (44/43)*(3182/3180) else 1
  let t7 : ℚ := (8/7)*(224/222)
  let t127 : ℚ := (128/127)*(1778/1776)
  let β (q : ℕ) : ℚ := if q=3 then 8/5 else if q=5 then 6/5 else if q=7 then t7 else
    if q=31 then t31 else if q=43 then t43 else if q=61 then t61 else
    if q=127 then t127 else ((q:ℚ)+1)/((q:ℚ)-1)
  let special : Finset ℕ := {3,5,7,31,43,61,127}
  have ordinary (p : ℕ) (ne : p ∉ special) : β p=((p:ℚ)+1)/((p:ℚ)-1) := by
    simp only [special,mem_insert,mem_singleton,not_or] at ne
    simp [β,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1,ne.2.2.2.2.1,ne.2.2.2.2.2.1,ne.2.2.2.2.2.2]
  have weights (p : ℕ) (h : p ∈ P) : 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    as_aux_lemma =>
      by_cases ins : p ∈ special
      · simp only [special,mem_insert,mem_singleton] at ins
        rcases ins with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | norm_num [β,t7,t127,t31,t43,t61,h]; done
                | by_cases h61 : 61 ∈ P <;> by_cases e2 : e=2 <;> norm_num [β,t7,t127,t31,t43,t61,h,h61,e2]
      · rw [ordinary p ins]
        exact ⟨one_add_le_B (hp p h).1.two_le,le_rfl⟩
  have hz : Nat.Prime 11 := by decide
  obtain ⟨_,_,_,_,_,_,root,avoid⟩ := facts hp (prime_dvd_prime_pow hz) balance
  have root61 (e2 : e=2) : 61 ∈ P := root 61 (by decide) (by decide) (by decide) (by rw [e2]; decide)
  have never61 (e2 : e=2) (p : ℕ) (h : p ∈ P) := avoid 61 (by decide) (by decide) (by decide)
    (show 61 ∣ 1+11^e by rw [e2]; decide) p h
  have transition (p : ℕ) (h : p ∈ P) (c : ℕ) (ch : c ∈ P) (hit : c ∣ p+1)
      (minimal : ∀ r : ℕ, r.Prime → r≠2 → r ∉ ({11}:Finset ℕ) → r ∣ p+1 → c ≤ r)
      (different : β c≠((c:ℚ)+1)/((c:ℚ)-1)) : (1+1/(c:ℚ))*β p ≤ β c := by
    as_aux_lemma =>
      have mem : c ∈ special := by by_contra n; exact different (ordinary c n)
      have forbid (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠11) (lt : r<c) : ¬r ∣ p+1 :=
        fun hd => Nat.not_le_of_lt lt (minimal r pr r2 (by simpa using rz) hd)
      have no3 := forbid 3 (by decide) (by decide) (by decide)
      have no7 := forbid 7 (by decide) (by decide) (by decide)
      have good := (weights p h).2
      have pp := (hp p h).1
      simp only [special,mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · obtain rfl := three p h hit
        norm_num [β]
      · exact False.elim (five p h hit)
      · have bound := nx7_no13 pp (fun eq => h13 (eq ▸ h)) hit (no3 (by decide)) (five p h) (z13 p h) (z49 p h)
        exact far_step (N:=223) (by decide) bound good (by norm_num [β,t7])
      · rcases next31 pp hit (no3 (by decide)) (five p h) (no7 (by decide)) with rfl|high
        · by_cases e2 : e=2 <;> norm_num [β,t31,t61,ch,h,e2]
        · apply far_step (N:=991) (by decide) high good
          by_cases h61 : 61 ∈ P <;> by_cases e2 : e=2 <;> norm_num [β,t31,t61,ch,h61,e2]
      · have bound := next43 pp hit (no3 (by decide)) (five p h) (no7 (by decide)) (z13 p h)
        exact far_step (N:=3181) (by decide) bound good (by norm_num [β,t43,ch])
      · by_cases e2 : e=2
        · exact False.elim (never61 e2 p h hit)
        · have bound := nx61_no35 pp hit (no3 (by decide)) (five p h)
          exact far_step (N:=487) (by decide) bound good (by norm_num [β,t61,e2])
      · have bound := nx127_no35 pp hit (no3 (by decide)) (five p h)
        exact far_step (N:=1777) (by decide) bound good (by norm_num [β,t127])
  obtain ⟨S,sub,leaf,global⟩ := master_gen hp (prime_dvd_prime_pow hz) (pow_pos hz.pos e) balance β weights transition
  let U := S.filter (fun q => 11 ∣ q+1)
  let V := S.filter (fun q => ¬11 ∣ q+1)
  have u : U⊆S := filter_subset _ _
  have v : V⊆S := filter_subset _ _
  have positive {q : ℕ} (h : q ∈ P) : 0 < β q := lt_of_lt_of_le (by positivity) (weights q h).1
  have eval31 : β 31=t31 := by norm_num [β]
  have gt31 : 1 ≤ t31 := by
    by_cases h31 : 31 ∈ P <;> by_cases h61 : 61 ∈ P <;> by_cases e2 : e=2 <;> norm_num [t31,t61,h31,h61,e2]
  have M : ∏q ∈ V,β q ≤ ((8/5)*t7*t31*t127)*(2048/2047) := by
    apply (mersenne_bound β V (fun q h => (hp q (sub (v h))).1) ?_
      (fun q h => ⟨positive (sub (v h)),(weights q (sub (v h))).2⟩) ?_).trans
    · norm_num [β]
    · intro q h
      apply two_pow_of_no_odd_prime
      intro r pr r2 hd
      have eq := mem_singleton.mp (leaf q (v h) r pr r2 hd)
      exact (mem_filter.mp h).2 (eq ▸ hd)
    · norm_num [β,t7,t127,gt31]
  have nz : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c≠2 → c ∣ q+1 → c=11 :=
    fun q h c pr r2 hd => mem_singleton.mp (leaf q h c pr r2 hd)
  have Z : ∏q ∈ U,β q ≤ t43*(242/240)*(968/966)*(5632/5629)*(1331/1328) := by
    have q43 : 1 ≤ β 43 := by by_cases h43 : 43 ∈ P <;> norm_num [β,t43,h43]
    have bound := eleven_leaf_bound (S:=U) (β:=β) (fun q h => (hp q (sub (u h))).1)
      (zleaf_form hz (by decide) hp sub nz)
      (fun q h => ⟨(positive (sub (u h))).le,(weights q (sub (u h))).2⟩) q43 (by norm_num [β]) (by norm_num [β])
    simpa only [show β 43=t43 by norm_num [β], show β 241=242/240 by norm_num [β],
      show β 967=968/966 by norm_num [β]] using bound
  have total : ∏ q ∈ S,β q ≤ (((8/5)*t7*t31*t127)*(2048/2047))*(t43*(242/240)*(968/966)*(5632/5629)*(1331/1328)) := by
    rw [←prod_filter_mul_prod_filter_not S (fun q => 11 ∣ q+1)]
    exact (mul_comm _ _).trans_le (mul_le_mul M Z (prod_nonneg fun q h => (positive (sub (u h))).le) (by positivity))
  by_contra missing
  have expBound {a : ℕ} (ha : a ≤ e) : ((1+11^e : ℕ):ℚ)/((11^e:ℕ):ℚ) ≤ 1+1/(11:ℚ)^a := by
    push_cast
    rw [add_div,div_self (by positivity),add_comm]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)) 1
  have major {a : ℕ} (ha : a ≤ e) :
      (2:ℚ) ≤ (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^a)*
      ((((8/5)*t7*t31*t127)*(2048/2047))*(t43*(242/240)*(968/966)*(5632/5629)*(1331/1328))) :=
    global.trans (mul_le_mul (mul_le_mul_of_nonneg_left (expBound ha) (by positivity)) total
      (prod_nonneg fun q h => (positive (sub h)).le) (by positivity))
  have t43p : 0 ≤ t43 := by by_cases h43 : 43 ∈ P <;> norm_num [t43,h43]
  have nonneg : 0 ≤  (((8/5)*t7*t31*t127)*(2048/2047))*(t43*(242/240)*(968/966)*(5632/5629)*(1331/1328)) := by
    have h31p : 0 ≤ t31 := by linarith
    dsimp [t7,t127]
    positivity
  by_cases e2 : e=2
  · have yes61 := root61 e2
    apply close_17 large (major he) (by positivity) nonneg
    by_cases h31 : 31 ∈ P <;> by_cases h43 : 43 ∈ P <;>
      first | exact False.elim (missing ⟨h31,h43,yes61⟩)
            | norm_num [t7,t127,t31,t43,t61,h31,h43,yes61,e2]
  · obtain ⟨j,eq⟩ := even
    have four : 4 ≤ e := by omega
    apply close_17 large (major four) (by positivity) nonneg
    by_cases h31 : 31 ∈ P <;> by_cases h43 : 43 ∈ P <;> by_cases h61 : 61 ∈ P <;>
      first | exact False.elim (missing ⟨h31,h43,h61⟩)
            | norm_num [t7,t127,t31,t43,t61,h31,h43,h61,e2]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Three further simple prime divisors are compulsory in the repeated-11 case. -/
theorem forced_divisors {n : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (even : Even (n.factorization 11)) (large : 17 ≤ padicValNat 2 n)
    (binary : padicValNat 2 n % 4 = 2) (d5 : 5 ∣ n) (n13 : ¬13 ∣ n) :
    31 ∣ n ∧ 43 ∣ n ∧ 61 ∣ n := by
  have hz : Nat.Prime 11 := by decide
  obtain ⟨d11,simple⟩ := simple_of_unique_repeated unitary.2.ne' unique
  obtain ⟨hp,balance⟩ := kernel_balance_one unitary (Nat.mem_primeFactors.mpr ⟨hz,d11,unitary.2.ne'⟩)
    (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({11} : Finset ℕ))
  have dvd_of_mem {q : ℕ} (h : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1)
  have f : 5 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five,d5,unitary.2.ne'⟩⟩,by decide⟩
  obtain ⟨child,_,exclusive,seed,_,squarefree,_,_⟩ := facts hp (prime_dvd_prime_pow hz) balance
  have three (p : ℕ) (h : p ∈ P) (c : 3 ∣ p+1) :=
    exclusive 3 Nat.prime_three (by decide) (by decide) p h 5 f c (by decide)
  have five := seed 5 Nat.prime_five (by decide) (by decide) (five_dvd_two_pow_add_one binary)
  have no13 : 13 ∉ P := fun h => n13 (dvd_of_mem h)
  have avoid13 (p : ℕ) (h : p ∈ P) (c : 13 ∣ p+1) : False :=
    no13 (child 13 (by decide) (by decide) (by decide) p h c)
  have even_ge_two := (hz.pow_dvd_iff_le_factorization unitary.2.ne').mp ((unique 11).mpr rfl).2.2
  have ⟨h31,h43,h61⟩ := forced_three large even even_ge_two hp balance three five no13 avoid13
    (squarefree 7 (by decide) (by decide) (by decide))
  exact ⟨dvd_of_mem h31,dvd_of_mem h43,dvd_of_mem h61⟩

end No13Eleven

namespace No13Eleven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen mersenne_bound prime_dvd_prime_pow two_pow_of_no_odd_prime one_add_le_B facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2 (zleaf_form close_17 far_step)

private theorem child_cut {c N p : ℕ} {D A : Finset ℕ} (pp : p.Prime) (pc : c ∣ p+1)
    (p13 : p ≠ 13) (hc : 0 < c) (avoid : ∀ r ∈ D, ¬r ∣ p+1)
    (w : List ℕ)
    (cert : ∀ i : Fin (N/c+2), 1 ≤ i.val → c*i.val-1 ≠ 13 →
      (∀ r ∈ D, ¬r ∣ c*i.val) →
      let q := c*i.val-1
      let f := w[i.val]?.getD 0
      q ∈ A ∨ N ≤ q ∨ (1 < f ∧ f < q ∧ f ∣ q)) :
    p ∈ A ∨ N ≤ p := by
  by_cases h : N ≤ p
  · exact Or.inr h
  · obtain ⟨k,hk⟩ := pc
    have eq : c*k-1=p := by omega
    have hk1 : 1 ≤ k := by
      by_contra! h0
      have zero : k=0 := by omega
      rw [zero,mul_zero] at hk
      omega
    have kN : k ≤ N/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm,←hk]; omega)
    have t := cert ⟨k,by omega⟩ hk1 (eq.symm ▸ p13) (fun r h => hk ▸ avoid r h)
    change c*k-1 ∈ A ∨ N ≤ c*k-1 ∨ (1 < _ ∧ _ < c*k-1 ∧ _ ∣ c*k-1) at t
    rw [eq] at t
    rcases t with a|b|f
    · exact Or.inl a
    · exact Or.inr b
    · exact False.elim (no_factor pp f)

private theorem avoid_square_leaf {m : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p≠2)
    (bal : (2^m+1)*(1+11^2)*(∏p ∈ P,(p+1))=2^(m+1)*11^2*(∏p ∈ P,p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5) (in43 : 43 ∈ P) {q : ℕ} (q43 : q≠43)
    (q121 : 121 ∣ q+1) : q ∉ P := by
  classical
  intro inq
  have hz : Nat.Prime 11 := by decide
  have no11 : 11 ∉ P := fun h => by have := three 11 h (by decide); omega
  have noProd : ¬11 ∣ ∏p ∈ P,p := by
    intro hd
    obtain ⟨p,h,d⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp hd
    exact no11 (((Nat.prime_dvd_prime_iff_eq hz (hp p h).1).mp d).symm ▸ h)
  have d : 1331 ∣ ∏p ∈ P,(p+1) := by
    have sub : ({43,q}:Finset ℕ) ⊆ P := by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl <;> assumption
    have prod := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub
    have small := mul_dvd_mul (show 11 ∣ 43+1 by decide) q121
    apply dvd_trans (show 1331 ∣ (43+1)*(q+1) from small)
    simpa [q43.symm] using prod
  have hit := d.mul_left ((2^m+1)*(1+11^2))
  rw [bal] at hit
  have normal : 121*11 ∣ 121*(2^(m+1)*(∏p ∈ P,p)) := by
    simpa only [show 121*11=1331 by decide,show 11^2=121 by decide,mul_left_comm,mul_assoc,mul_comm] using hit
  have factor := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<121) normal
  rcases hz.dvd_mul.mp factor with u|u
  · exact (by decide : ¬11 ∣ 2) (hz.dvd_of_dvd_pow u)
  · exact noProd u

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 100000 in
theorem forced_127 {m e : ℕ} {P : Finset ℕ} (large : 17 ≤ m) (even : Even e) (he : 2 ≤ e)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (balance : (2^m+1)*(1+11^e)*(∏ p ∈ P,(p+1))=2^(m+1)*11^e*(∏ p ∈ P,p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5) (five : ∀ p ∈ P, ¬5 ∣ p+1)
    (h13 : 13 ∉ P) (z13 : ∀ p ∈ P, ¬13 ∣ p+1) (z49 : ∀ p ∈ P, ¬49 ∣ p+1) :
    127 ∈ P := by
  classical
  by_contra absent
  have hz : Nat.Prime 11 := by decide
  have h43 := (forced_three large even he hp balance three five h13 z13 z49).2.1
  have absent121 {q : ℕ} (hE : e=2) (ne : q≠43) (h : 121 ∣ q+1) : q ∉ P := by
    apply avoid_square_leaf hp (hE ▸ balance) three h43 ne h
  have avoid61 (hE : e=2) :=
    (facts hp (prime_dvd_prime_pow hz) balance).2.2.2.2.2.2.2 61 (by decide) (by decide)
      (by decide) (show 61 ∣ 1+11^e by rw [hE]; decide)
  let s (p : ℕ) := ((p:ℚ)+1)/(p:ℚ)
  let B (p : ℕ) := ((p:ℚ)+1)/((p:ℚ)-1)
  let β (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
    if p=5 then 6/5 else
    if p=7 then s 7*s 223*B 1783 else
    if p=31 then s 31*(if e=2 then s 61 else s 61*s 487*B 15583) else
    if p=43 then s 43*B 3181 else
    if p=61 then (if e=2 then s 61 else s 61*s 487*B 15583) else
    if p=127 then 1 else
    if p=223 then s 223*B 1783 else
    if p=241 then (if e=2 then 1 else s 241*B 9157) else
    if p=307 then s 307*s 613*B 4903 else
    if p=487 then s 487*B 15583 else
    if p=613 then s 613*B 4903 else
    if p=967 ∧ e=2 then 1 else B p
  let special : Finset ℕ := {3,5,7,31,43,61,127,223,241,307,487,613,967}
  have generic (c : ℕ) (n : c ∉ special) : β c=B c := by
    simp only [special,mem_insert,mem_singleton,not_or] at n
    rcases n with ⟨a,b,d,e,f,g,h,i,j,k,l,m,n967⟩
    simp [β,a,b,d,e,f,g,h,i,j,k,l,m,n967]
  have weights (p : ℕ) (h : p ∈ P) : 1+1/(p:ℚ) ≤ β p ∧ β p ≤ B p := by
    as_aux_lemma =>
      by_cases member : p ∈ special
      · simp only [special,mem_insert,mem_singleton] at member
        rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | exact False.elim (absent h) | norm_num [β,s,B]; done
                | by_cases hE : e=2 <;>
                  first | exact False.elim (absent121 hE (by decide) (by decide) h)
                        | norm_num [β,s,B,hE]
      · rw [generic p member]
        exact ⟨one_add_le_B (hp p h).1.two_le,le_rfl⟩
  have transition (p : ℕ) (h : p ∈ P) (c : ℕ) (ch : c ∈ P) (hit : c ∣ p+1)
      (minimal : ∀ r : ℕ, r.Prime → r≠2 → r ∉ ({11}:Finset ℕ) → r ∣ p+1 → c ≤ r)
      (different : β c≠B c) : (1+1/(c:ℚ))*β p ≤ β c := by
    as_aux_lemma =>
      have member : c ∈ special := by by_contra n; exact different (generic c n)
      have forbid (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠11) (lt : r<c) : ¬r ∣ p+1 :=
        fun hd => Nat.not_le_of_lt lt (minimal r pr r2 (by simpa using rz) hd)
      have no3 := forbid 3 (by decide) (by decide) (by decide)
      have no7 := forbid 7 (by decide) (by decide) (by decide)
      have pp := (hp p h).1
      have good := (weights p h).2
      have p13 : p≠13 := fun eq => h13 (eq ▸ h)
      have us (hc : 7 < c) (r : ℕ) (mem : r ∈ ({3,5,7,13}:Finset ℕ)) : ¬r ∣ p+1 := by
        simp only [mem_insert,mem_singleton] at mem
        rcases mem with rfl|rfl|rfl|rfl
        · exact no3 (by omega)
        · exact five p h
        · exact no7 hc
        · exact z13 p h
      have cut {N : ℕ} {A : Finset ℕ} (gt : 7 < c)
         (w : List ℕ)
         (cert : ∀ i : Fin (N/c+2), 1 ≤ i.val → c*i.val-1 ≠ 13 →
          (∀ r ∈ ({3,5,7,13}:Finset ℕ), ¬r ∣ c*i.val) →
          let q := c*i.val-1
          let f := w[i.val]?.getD 0
          q ∈ A ∨ N ≤ q ∨ (1 < f ∧ f < q ∧ f ∣ q)) :=
        child_cut pp hit p13 (by omega : 0 < c) (us gt) w cert
      simp only [special,mem_insert,mem_singleton] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · obtain rfl := three p h hit
        norm_num [β,s,B]
      · exact False.elim (five p h hit)
      · have forbidden (r : ℕ) (mem : r ∈ ({3,5,13,49}:Finset ℕ)) : ¬r ∣ p+1 := by
          simp only [mem_insert,mem_singleton] at mem
          rcases mem with rfl|rfl|rfl|rfl
          · exact no3 (by decide)
          · exact five p h
          · exact z13 p h
          · exact z49 p h
        rcases child_cut (N:=400) (A:={223,307}) pp hit p13 (by decide) forbidden [0,2,0,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,11,2,0,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,13,2,17,2,3] (by decide +kernel) with ins|ge
        · simp only [mem_insert,mem_singleton] at ins
          rcases ins with rfl|rfl <;> norm_num [β,s,B]
        · exact far_step (N:=400) (by decide) ge good (by norm_num [β,s,B])
      · rcases next31 pp hit (no3 (by decide)) (five p h) (no7 (by decide)) with rfl|ge
        · by_cases hE : e=2 <;> norm_num [β,s,B,hE]
        · apply far_step (N:=991) (by decide) ge good
          by_cases hE : e=2 <;> norm_num [β,s,B,hE]
      · have ge := next43 pp hit (no3 (by decide)) (five p h) (no7 (by decide)) (z13 p h)
        exact far_step (N:=3181) (by decide) ge good (by norm_num [β,s,B])
      · by_cases hE : e=2
        · exact False.elim (avoid61 hE p h hit)
        rcases cut (N:=1001) (A:={487}) (by decide) [0,2,11,2,3,2,5,2,0,2,3,2,17,2,0,2,3,2] (by decide +kernel) with ins|ge
        · obtain rfl := mem_singleton.mp ins
          norm_num [β,s,B,hE]
        · exact far_step (N:=1001) (by decide) ge good (by norm_num [β,s,B,hE])
      · exact False.elim (absent ch)
      · have ge := (cut (N:=1783) (A:=∅) (by decide) [0,2,5,2,3,2,7,2,0] (by decide +kernel)).resolve_left (notMem_empty p)
        exact far_step (N:=1783) (by decide) ge good (by norm_num [β,s,B])
      · by_cases hE : e=2
        · exact False.elim (absent121 hE (by decide) (by decide) ch)
        have ge := (cut (N:=9157) (A:=∅) (by decide) [0,2,13,2,3,2,5,2,41,2,3,2,7,2,0,2,3,2,0,2,61,2,3,2,0,2,5,2,3,2,0,2,11,2,3,2,5,2,0] (by decide +kernel)).resolve_left (notMem_empty p)
        exact far_step (N:=9157) (by decide) ge good (by norm_num [β,s,B,hE])
      · rcases cut (N:=1300) (A:={613}) (by decide) [0,2,0,2,3,2] (by decide +kernel) with ins|ge
        · obtain rfl := mem_singleton.mp ins
          norm_num [β,s,B]
        · exact far_step (N:=1300) (by decide) ge good (by norm_num [β,s,B])
      · have ge := (cut (N:=15583) (A:=∅) (by decide) [0,2,7,2,3,2,23,2,5,2,3,2,0,2,17,2,3,2,5,2,0,2,3,2,13,2,11,2,3,2,7,2,0] (by decide +kernel)).resolve_left (notMem_empty p)
        exact far_step (N:=15583) (by decide) ge good (by norm_num [β,s,B])
      · have ge := (cut (N:=4903) (A:=∅) (by decide) [0,2,5,2,3,2,0,2,0] (by decide +kernel)).resolve_left (notMem_empty p)
        exact far_step (N:=4903) (by decide) ge good (by norm_num [β,s,B])
      · by_cases hE : e=2
        · exact False.elim (absent121 hE (by decide) (by decide) ch)
        · exact False.elim (different (by norm_num [β,hE]))
  obtain ⟨S,sub,leaf,global⟩ := master_gen hp (prime_dvd_prime_pow hz) (pow_pos hz.pos e) balance β weights transition
  let U := S.filter (fun q => 11 ∣ q+1)
  let V := S.filter (fun q => ¬11 ∣ q+1)
  have u : U⊆S := filter_subset _ _
  have v : V⊆S := filter_subset _ _
  have positive {q : ℕ} (h : q ∈ P) : 0 < β q := lt_of_lt_of_le (by positivity) (weights q h).1
  have nz : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c≠2 → c ∣ q+1 → c=11 :=
    fun q h c pr r2 hd => mem_singleton.mp (leaf q h c pr r2 hd)
  have M := mersenne_bound β V (fun q h => (hp q (sub (v h))).1)
    (fun q h => two_pow_of_no_odd_prime (fun r pr r2 hd =>
      (mem_filter.mp h).2 ((nz q (v h) r pr r2 hd) ▸ hd)))
    (fun q h => ⟨positive (sub (v h)),(weights q (sub (v h))).2⟩) (by by_cases hE : e=2 <;> norm_num [β,s,B,hE])
  have Z := eleven_leaf_bound (S:=U) (β:=β) (fun q h => (hp q (sub (u h))).1)
    (zleaf_form hz (by decide) hp sub nz)
    (fun q h => ⟨(positive (sub (u h))).le,(weights q (sub (u h))).2⟩)
    (by norm_num [β,s,B]) (by by_cases hE : e=2 <;> norm_num [β,s,B,hE])
    (by by_cases hE : e=2 <;> norm_num [β,s,B,hE])
  have total := mul_le_mul Z M (prod_nonneg fun q h => (positive (sub (v h))).le)
    (by by_cases hE : e=2 <;> norm_num [β,s,B,hE])
  change (∏ q ∈ U,β q)*(∏ q ∈ V,β q) ≤ _ at total
  rw [prod_filter_mul_prod_filter_not] at total
  have expBound {a : ℕ} (ha : a ≤ e) : ((1+11^e : ℕ):ℚ)/((11^e:ℕ):ℚ) ≤ 1+1/(11:ℚ)^a := by
    push_cast
    rw [add_div,div_self (by positivity),add_comm]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)) 1
  by_cases hE : e=2
  · apply close_17 large (global.trans (mul_le_mul (mul_le_mul_of_nonneg_left (expBound he) (by positivity))
      total (prod_nonneg fun q h => (positive (sub h)).le) (by positivity)))
      (by positivity) (by norm_num [β,s,B,hE]) (by norm_num [β,s,B,hE])
  · obtain ⟨j,hj⟩ := even
    have four : 4 ≤ e := by omega
    apply close_17 large (global.trans (mul_le_mul (mul_le_mul_of_nonneg_left (expBound four) (by positivity))
      total (prod_nonneg fun q h => (positive (sub h)).le) (by positivity)))
      (by positivity) (by norm_num [β,s,B,hE]) (by norm_num [β,s,B,hE])

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one five_dvd_two_pow_add_one facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The Mersenne prime 127 must also divide the unitary perfect number. -/
theorem forced_divisor_127 {n : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (even : Even (n.factorization 11)) (large : 17 ≤ padicValNat 2 n)
    (binary : padicValNat 2 n % 4 = 2) (d5 : 5 ∣ n) (n13 : ¬13 ∣ n) :
    127 ∣ n := by
  have hz : Nat.Prime 11 := by decide
  obtain ⟨d11,simple⟩ := simple_of_unique_repeated unitary.2.ne' unique
  obtain ⟨hp,balance⟩ := kernel_balance_one unitary (Nat.mem_primeFactors.mpr ⟨hz,d11,unitary.2.ne'⟩)
    (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({11} : Finset ℕ))
  have dvd_of_mem {q : ℕ} (h : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1)
  have f : 5 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five,d5,unitary.2.ne'⟩⟩,by decide⟩
  obtain ⟨child,_,exclusive,seed,_,squarefree,_,_⟩ := facts hp (prime_dvd_prime_pow hz) balance
  have three (p : ℕ) (h : p ∈ P) (c : 3 ∣ p+1) :=
    exclusive 3 Nat.prime_three (by decide) (by decide) p h 5 f c (by decide)
  have five := seed 5 Nat.prime_five (by decide) (by decide) (five_dvd_two_pow_add_one binary)
  have no13 : 13 ∉ P := fun h => n13 (dvd_of_mem h)
  have avoid13 (p : ℕ) (h : p ∈ P) (c : 13 ∣ p+1) : False :=
    no13 (child 13 (by decide) (by decide) (by decide) p h c)
  have ge2 := (hz.pow_dvd_iff_le_factorization unitary.2.ne').mp ((unique 11).mpr rfl).2.2
  exact dvd_of_mem (forced_127 large even ge2 hp balance three five no13 avoid13
    (squarefree 7 (by decide) (by decide) (by decide)))

end No13Eleven

namespace Small17
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen facts kernel_balance_one prime_dvd_prime_pow one_add_le_B mersenne_bound
   two_pow_of_no_odd_prime one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2
  (far_step close_17 zleaf_form zleaf_box_bound zleaf_fixed_j_bound prod_subset_one_le)

theorem split_bound {T : Finset ℕ} (p : ℕ → Prop) [DecidablePred p] {β : ℕ → ℚ}
    (nonneg : ∀ q ∈ T, 0 ≤ β q) {X Y : ℚ}
    (hx : ∏ q ∈ T.filter p, β q ≤ X) (hy : ∏ q ∈ T.filter (fun q => ¬p q), β q ≤ Y) :
    ∏ q ∈ T, β q ≤ X*Y := by
  rw [← prod_filter_mul_prod_filter_not T p β]
  exact mul_le_mul hx hy (prod_nonneg fun q hq => nonneg q (mem_filter.mp hq).1)
    ((prod_nonneg fun q hq => nonneg q (mem_filter.mp hq).1).trans hx)

theorem grid {q k j : ℕ} (prime : q.Prime) (hk : 1 ≤ k)
    (box : (j=1 ∧ k≤12) ∨ (j=2 ∧ k≤8) ∨ (j=3 ∧ k≤4)) (eqn : q+1=2^k*17^j) :
    q ∈ ({67,271,577,1087,2311,78607} : Finset ℕ) := by
  obtain rfl : q = 2^k*17^j-1 := by omega
  rcases box with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · interval_cases k
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · decide
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · decide
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · decide
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 179) (by decide) (by decide) (by decide) prime)
  · interval_cases k
    · decide
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · decide
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 71) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
  · interval_cases k
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 43) (by decide) (by decide) (by decide) prime)
    · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) prime)
    · decide

theorem exceptional {S : Finset ℕ} {β : ℕ → ℚ}
    (primes : ∀ q ∈ S, q.Prime)
    (weights : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ)+1)/((q : ℚ)-1))
    (one : ∀ q ∈ ({67,271,577,1087,2311,78607} : Finset ℕ), 1 ≤ β q)
    (shape : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*17^j) :
    ∏ q ∈ S, β q ≤ (∏ q ∈ ({67,271,577,1087,2311,78607} : Finset ℕ), β q) *
      ((69632/69630) * ((73984/73982) * ((78608/78606) * (83521/83518)))) := by
  let V : Finset ℕ := {67,271,577,1087,2311,78607}
  let U := S.filter (fun q => q ∉ V)
  let J := fun q : ℕ => padicValNat 17 (q+1)
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have form (q : ℕ) (hq : q ∈ U) :
      ∃ k, 1 ≤ k ∧ 1 ≤ J q ∧ q+1=2^k*17^(J q) := by
    obtain ⟨k,j,hk,hj,eqn⟩ := shape q (mem_filter.mp hq).1
    have eqj : J q = j := by
      dsimp [J]
      rw [eqn, padicValNat_mul_pow_right k j (by decide : 17 ≠ 2)]
    exact ⟨k,hk,eqj.symm ▸ hj,eqj.symm ▸ eqn⟩
  have fiber {T : Finset ℕ} (sub : T ⊆ U) {j k0 : ℕ} (hj : 1 ≤ j) (hk0 : 1 ≤ k0)
      (val : ∀ q ∈ T, J q = j)
      (small : ∀ k : ℕ, k < k0 → (j=1 ∧ k≤12) ∨ (j=2 ∧ k≤8) ∨ (j=3 ∧ k≤4)) :
      ∏ q ∈ T, β q ≤ ((2 : ℚ)^(k0-1)*17^j)/((2 : ℚ)^(k0-1)*17^j-2) := by
    apply zleaf_fixed_j_bound (z := 17) (by decide) (by decide) hk0 hj T β
      (fun q hq => weights q (mem_filter.mp (sub hq)).1)
    intro q hq
    obtain ⟨k,hk,_,eqn⟩ := form q (sub hq)
    rw [val q hq] at eqn
    refine ⟨k,?_,eqn⟩
    by_contra! hbad
    exact (mem_filter.mp (sub hq)).2 (grid (primes q (mem_filter.mp (sub hq)).1) hk (small k hbad) eqn)
  let U2 := U.filter (fun q => J q ≠ 1)
  let U3 := U2.filter (fun q => J q ≠ 2)
  let U4 := U3.filter (fun q => J q ≠ 3)
  have incl2 : U2 ⊆ U := filter_subset _ _
  have incl3 : U3 ⊆ U := (filter_subset _ _).trans incl2
  have incl4 : U4 ⊆ U := (filter_subset _ _).trans incl3
  have posU (q : ℕ) (hq : q ∈ U) := (weights q (mem_filter.mp hq).1).1
  have fourth : ∏ q ∈ U4, β q ≤ 83521/83518 := by
    refine (zleaf_box_bound (z := 17) (k0 := 1) (j0 := 4) (by decide) (by decide)
      (by decide) (by decide) U4 β (fun q hq => weights q (mem_filter.mp (incl4 hq)).1) ?_).trans ?_
    · intro q hq
      obtain ⟨k,hk,hj,eqn⟩ := form q (incl4 hq)
      have h3 := (mem_filter.mp hq).2
      have h2 := (mem_filter.mp (mem_filter.mp hq).1).2
      have h1 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
      exact ⟨k,J q,hk,by omega,eqn⟩
    · norm_num
  have third : ∏ q ∈ U3.filter (fun q => J q = 3), β q ≤ 78608/78606 := by
    refine (fiber ((filter_subset _ _).trans incl3) (j:=3) (k0:=5)
      (by decide) (by decide) (fun q hq => (mem_filter.mp hq).2) (by intros; omega)).trans ?_
    norm_num
  have second : ∏ q ∈ U2.filter (fun q => J q = 2), β q ≤ 73984/73982 := by
    refine (fiber ((filter_subset _ _).trans incl2) (j:=2) (k0:=9)
      (by decide) (by decide) (fun q hq => (mem_filter.mp hq).2) (by intros; omega)).trans ?_
    norm_num
  have first : ∏ q ∈ U.filter (fun q => J q = 1), β q ≤ 69632/69630 := by
    refine (fiber (filter_subset _ _) (j:=1) (k0:=13) (by decide) (by decide)
      (fun q hq => (mem_filter.mp hq).2) (by intros; omega)).trans ?_
    norm_num
  have rest := split_bound (fun q => J q = 1) posU first
    (split_bound (fun q => J q = 2) (fun q hq => posU q (incl2 hq)) second
      (split_bound (fun q => J q = 3) (fun q hq => posU q (incl3 hq)) third fourth))
  refine split_bound (fun q => q ∈ V) (fun q hq => (weights q hq).1) ?_ rest
  exact prod_subset_one_le (fun q hq => (mem_filter.mp hq).2)
    (fun q hq => (weights q (mem_filter.mp hq).1).1) one

theorem sieve {c N p : ℕ} {A : Finset ℕ} (hc : 0<c) (hp : p.Prime) (p13 : p ≠ 13)
    (hd : c ∣ p+1) (mod6 : (p+1)%6=2) (h5 : ¬5∣p+1) (h11 : ¬11∣p+1) (h13 : ¬13∣p+1) (h49 : ¬49∣p+1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({17} : Finset ℕ) → r ∣ p+1 → c ≤ r)
    (tab : ∀ i : Fin (N/c+1), let k:=i.val; let n:=c*k;
      n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
      (∀ r ∈ (k.primeFactors.erase 2).erase 17, c ≤ r) → (n-1).Prime → n-1 ∈ A ∨ N≤n-1) :
    p ∈ A ∨ N≤p := by
  by_cases hbig : N≤p
  · exact Or.inr hbig
  obtain ⟨k,eqn⟩ := hd
  have hk : k≤N/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm, ← eqn]; omega)
  have ans := tab ⟨k,by omega⟩
  change (c*k)%6=2 → c*k-1 ≠ 13 → ¬5∣c*k → ¬11∣c*k → ¬13∣c*k → ¬49∣c*k →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, c≤r) → (c*k-1).Prime → c*k-1 ∈ A ∨ N≤c*k-1 at ans
  rw [← eqn] at ans
  simp only [Nat.add_sub_cancel] at ans
  refine ans mod6 p13 h5 h11 h13 h49 ?_ hp
  intro r hr
  obtain ⟨r17,hr⟩ := mem_erase.mp hr
  obtain ⟨r2,hr⟩ := mem_erase.mp hr
  apply hmin r (Nat.prime_of_mem_primeFactors hr) r2 (by simpa using r17)
  rw [eqn]
  exact (Nat.dvd_of_mem_primeFactors hr).trans (dvd_mul_left k c)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table7 : ∀ i : Fin (433/7+1), let k:=i.val; let n:=7*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 7 ≤ r) → (n-1).Prime →
    n-1 ∈ ({223} : Finset ℕ) ∨ 433≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 9 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (ne13 (by decide))
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim (no49 (by decide))
  · exact False.elim (no5 (by decide))
  · exact False.elim (no13 (by decide))
  · decide
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim (no11 (by decide))
  · exact False.elim (no5 (by decide))
  · exact False.elim (no49 (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table31 : ∀ i : Fin (433/31+1), let k:=i.val; let n:=31*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 31 ≤ r) → (n-1).Prime →
    n-1 ∈ ({61} : Finset ℕ) ∨ 433≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 1 := by norm_num at hk; omega
  interval_cases t
  · decide
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) prime)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table61 : ∀ i : Fin (1000/61+1), let k:=i.val; let n:=61*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 61 ≤ r) → (n-1).Prime →
    n-1 ∈ ({487} : Finset ℕ) ∨ 1000≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 2 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) prime)
  · decide
  · exact False.elim ((by decide : ¬ 61 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table67 : ∀ i : Fin (4000/67+1), let k:=i.val; let n:=67*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 67 ≤ r) → (n-1).Prime →
    n-1 ∈ ({2143} : Finset ℕ) ∨ 4000≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 9 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) prime)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 67 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim (no13 (by decide))
  · decide
  · exact False.elim ((by decide : ¬ 67 ≤ 19) (least 19 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no11 (by decide))
  · exact False.elim (no5 (by decide))
  · exact False.elim ((by decide : ¬ 67 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table127 : ∀ i : Fin (32257/127+1), let k:=i.val; let n:=127*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 127 ≤ r) → (n-1).Prime →
    n-1 ∈ (∅ : Finset ℕ) ∨ 32257≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 41 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) prime)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 127 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim (no13 (by decide))
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 127 ≤ 19) (least 19 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no11 (by decide))
  · exact False.elim (no5 (by decide))
  · exact False.elim ((by decide : ¬ 127 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 31) (least 31 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 127 ≤ 37) (least 37 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim ((by decide : ¬ 127 ≤ 43) (least 43 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 23) (least 23 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no49 (by decide))
  · exact False.elim (no13 (by decide))
  · exact False.elim (no5 (by decide))
  · exact False.elim ((by decide : ¬ 127 ≤ 29) (least 29 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 61) (least 61 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 127 ≤ 67) (least 67 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim ((by decide : ¬ 127 ≤ 73) (least 73 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 19) (least 19 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 79) (least 79 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 41) (least 41 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim (no11 (by decide))
  · exact False.elim (no13 (by decide))
  · exact False.elim ((by decide : ¬ 127 ≤ 47) (least 47 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 97) (least 97 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim ((by decide : ¬ 127 ≤ 103) (least 103 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 53) (least 53 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 109) (least 109 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim ((by decide : ¬ 127 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim ((by decide : ¬ 127 ≤ 59) (least 59 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no11 (by decide))
  · exact False.elim ((by decide : ¬ 127 ≤ 31) (least 31 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table223 : ∀ i : Fin (3300/223+1), let k:=i.val; let n:=223*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 223 ≤ r) → (n-1).Prime →
    n-1 ∈ ({1783} : Finset ℕ) ∨ 3300≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 2 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · decide
  · exact False.elim ((by decide : ¬ 223 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table271 : ∀ i : Fin (1000/271+1), let k:=i.val; let n:=271*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 271 ≤ r) → (n-1).Prime →
    n-1 ∈ ({541} : Finset ℕ) ∨ 1000≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 0 := by norm_num at hk; omega
  interval_cases t
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table487 : ∀ i : Fin (15583/487+1), let k:=i.val; let n:=487*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 487 ≤ r) → (n-1).Prime →
    n-1 ∈ (∅ : Finset ℕ) ∨ 15583≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 4 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) prime)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 487 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim (no13 (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table541 : ∀ i : Fin (7000/541+1), let k:=i.val; let n:=541*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 541 ≤ r) → (n-1).Prime →
    n-1 ∈ ({4327} : Finset ℕ) ∨ 7000≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 1 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide) prime)
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table577 : ∀ i : Fin (2400/577+1), let k:=i.val; let n:=577*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 577 ≤ r) → (n-1).Prime →
    n-1 ∈ ({1153} : Finset ℕ) ∨ 2400≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 0 := by norm_num at hk; omega
  interval_cases t
  · decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table1087 : ∀ i : Fin (60000/1087+1), let k:=i.val; let n:=1087*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 1087 ≤ r) → (n-1).Prime →
    n-1 ∈ (∅ : Finset ℕ) ∨ 60000≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 8 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 41) (by decide) (by decide) (by decide) prime)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 1087 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim (no13 (by decide))
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 1087 ≤ 19) (least 19 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no11 (by decide))
  · exact False.elim (no5 (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table1153 : ∀ i : Fin (30000/1153+1), let k:=i.val; let n:=1153*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 1153 ≤ r) → (n-1).Prime →
    n-1 ∈ (∅ : Finset ℕ) ∨ 30000≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 4 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 1153 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))
  · exact False.elim (no5 (by decide))
  · exact False.elim (no13 (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table1783 : ∀ i : Fin (30000/1783+1), let k:=i.val; let n:=1783*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 1783 ≤ r) → (n-1).Prime →
    n-1 ∈ (∅ : Finset ℕ) ∨ 30000≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 2 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) prime)
  · exact False.elim ((by decide : ¬ 1783 ≤ 7) (least 7 (by norm_num [Finset.mem_erase, Nat.mem_primeFactors])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table2143 : ∀ i : Fin (30000/2143+1), let k:=i.val; let n:=2143*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 2143 ≤ r) → (n-1).Prime →
    n-1 ∈ (∅ : Finset ℕ) ∨ 30000≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 1 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) prime)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) prime)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem table4327 : ∀ i : Fin (30000/4327+1), let k:=i.val; let n:=4327*k;
    n%6=2 → n-1 ≠ 13 → ¬5∣n → ¬11∣n → ¬13∣n → ¬49∣n →
    (∀ r ∈ (k.primeFactors.erase 2).erase 17, 4327 ≤ r) → (n-1).Prime →
    n-1 ∈ (∅ : Finset ℕ) ∨ 30000≤n-1 := by
  rintro ⟨k,hk⟩
  dsimp only
  intro mod6 ne13 no5 no11 no13 no49 least prime
  have reduced : k % 6 = 2 := by omega
  obtain ⟨t,rfl⟩ : ∃ t, k=6*t+2 := ⟨k/6,by omega⟩
  have bound : t ≤ 0 := by norm_num at hk; omega
  interval_cases t
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) prime)

theorem limit {a e : ℕ} {P : Finset ℕ} (he : 4 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+17^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*17^e*(∏ p ∈ P,p))
    (three : ∀ p ∈ P, 3∣p+1 → p=5) (five : ∀ p ∈ P, ¬5∣p+1)
    (absent : 13∉P) (eleven : ∀ p ∈ P, ¬11∣p+1) (thirteen : ∀ p ∈ P, ¬13∣p+1)
    (square : ∀ p ∈ P, ¬49∣p+1) : a < 17 := by
  by_contra! ha
  let β (q : ℕ) : ℚ :=
    if q = 3 then 8 / 5 else
    if q = 5 then 6 / 5 else
    if q = 7 then 61442048 / 53488217 else
    if q = 31 then 8192 / 7791 else
    if q = 61 then 7936 / 7791 else
    if q = 67 then 65282176 / 64287857 else
    if q = 127 then 127 / 126 else
    if q = 223 then 53761792 / 53488217 else
    if q = 271 then 130564352 / 129805673 else
    if q = 487 then 7808 / 7791 else
    if q = 541 then 130084336 / 129805673 else
    if q = 577 then 34681156 / 34588847 else
    if q = 1087 then 65281088 / 65218913 else
    if q = 1153 then 34621154 / 34588847 else
    if q = 1783 then 53521784 / 53488217 else
    if q = 2143 then 64322144 / 64287857 else
    if q = 4327 then 129844328 / 129805673 else
    ((q : ℚ)+1)/((q : ℚ)-1)
  have ordinary (q : ℕ) (hq : q ∉ ({3,5,7,31,61,67,127,223,271,487,541,577,1087,1153,1783,2143,4327} : Finset ℕ)) : β q = ((q : ℚ)+1)/((q : ℚ)-1) := by
    simp only [mem_insert,mem_singleton,not_or] at hq
    rcases hq with ⟨h3,h5,h7,h31,h61,h67,h127,h223,h271,h487,h541,h577,h1087,h1153,h1783,h2143,h4327⟩
    simp [β, h3, h5, h7, h31, h61, h67, h127, h223, h271, h487, h541, h577,
      h1087, h1153, h1783, h2143, h4327]
  have weights (p : ℕ) (hp : p∈P) : 1+1/(p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    as_aux_lemma =>
      by_cases hh : p ∈ ({3,5,7,31,61,67,127,223,271,487,541,577,1087,1153,1783,2143,4327} : Finset ℕ)
      · simp only [mem_insert,mem_singleton] at hh
        rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [β]
      · rw [ordinary p hh]
        exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have step (p : ℕ) (hp : p∈P) (c : ℕ) (_ : c∈P) (hd : c∣p+1)
      (hmin : ∀ r : ℕ, r.Prime → r≠2 → r∉({17} : Finset ℕ) → r∣p+1 → c≤r)
      (sp : β c ≠ ((c : ℚ)+1)/((c : ℚ)-1)) : (1+1/(c : ℚ))*β p ≤ β c := by
    as_aux_lemma =>
      have mod6 (hc : 7≤c) : (p+1)%6=2 := by
        have hcp := Nat.le_of_dvd (by omega : 0<p+1) hd
        obtain ⟨v,hv⟩ := (hP p hp).1.odd_of_ne_two (hP p hp).2
        have nod : ¬3∣p := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h
          omega
        have nod' : ¬3∣p+1 := fun h => by have := three p hp h; omega
        omega
      have hh : c∈({3,5,7,31,61,67,127,223,271,487,541,577,1087,1153,1783,2143,4327} : Finset ℕ) := by
        by_contra nope
        exact sp (ordinary c nope)
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain rfl := three p hp hd
        norm_num [β]
      · exact False.elim (five p hp hd)
      · rcases sieve (c:=7) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table7
            with small | far
        · obtain rfl := mem_singleton.mp small
          norm_num [β]
        · exact far_step (N:=433) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=31) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table31
            with small | far
        · obtain rfl := mem_singleton.mp small
          norm_num [β]
        · exact far_step (N:=433) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=61) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table61
            with small | far
        · obtain rfl := mem_singleton.mp small
          norm_num [β]
        · exact far_step (N:=1000) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=67) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table67
            with small | far
        · obtain rfl := mem_singleton.mp small
          norm_num [β]
        · exact far_step (N:=4000) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=127) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table127
            with small | far
        · exact False.elim (notMem_empty _ small)
        · exact far_step (N:=32257) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=223) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table223
            with small | far
        · obtain rfl := mem_singleton.mp small
          norm_num [β]
        · exact far_step (N:=3300) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=271) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table271
            with small | far
        · obtain rfl := mem_singleton.mp small
          norm_num [β]
        · exact far_step (N:=1000) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=487) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table487
            with small | far
        · exact False.elim (notMem_empty _ small)
        · exact far_step (N:=15583) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=541) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table541
            with small | far
        · obtain rfl := mem_singleton.mp small
          norm_num [β]
        · exact far_step (N:=7000) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=577) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table577
            with small | far
        · obtain rfl := mem_singleton.mp small
          norm_num [β]
        · exact far_step (N:=2400) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=1087) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table1087
            with small | far
        · exact False.elim (notMem_empty _ small)
        · exact far_step (N:=60000) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=1153) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table1153
            with small | far
        · exact False.elim (notMem_empty _ small)
        · exact far_step (N:=30000) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=1783) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table1783
            with small | far
        · exact False.elim (notMem_empty _ small)
        · exact far_step (N:=30000) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=2143) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table2143
            with small | far
        · exact False.elim (notMem_empty _ small)
        · exact far_step (N:=30000) (by decide) far (weights p hp).2 (by norm_num [β])
      · rcases sieve (c:=4327) (by decide) (hP p hp).1 (fun eq => absent (eq ▸ hp)) hd
            (mod6 (by decide)) (five p hp) (eleven p hp) (thirteen p hp) (square p hp) hmin table4327
            with small | far
        · exact False.elim (notMem_empty _ small)
        · exact far_step (N:=30000) (by decide) far (weights p hp).2 (by norm_num [β])
  have hz : Nat.Prime 17 := by decide
  obtain ⟨L,sub,leaves,bound⟩ := master_gen hP (prime_dvd_prime_pow hz) (pow_pos hz.pos e) balance β weights step
  have leaf (q : ℕ) (hq : q∈L) (r : ℕ) (hr : r.Prime) (h2 : r≠2) (hd : r∣q+1) :
      r=17 := mem_singleton.mp (leaves q hq r hr h2 hd)
  have positive (q : ℕ) (hq : q∈L) : 0<β q := lt_of_lt_of_le (by positivity) (weights q (sub hq)).1
  let S := L.filter (fun q => 17∣q+1)
  let T := L.filter (fun q => ¬17∣q+1)
  have mer := mersenne_bound β T (fun q hq => (hP q (sub (mem_filter.mp hq).1)).1)
    (fun q hq => by
      obtain ⟨hqL,hno⟩ := mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun r hr h2 hd => hno (leaf q hqL r hr h2 hd ▸ hd)))
    (fun q hq => ⟨positive q (mem_filter.mp hq).1,(weights q (sub (mem_filter.mp hq).1)).2⟩)
    (by norm_num [β])
  have exc := exceptional (S:=S) (β:=β) (fun q hq => (hP q (sub (mem_filter.mp hq).1)).1)
    (fun q hq => ⟨(positive q (mem_filter.mp hq).1).le,(weights q (sub (mem_filter.mp hq).1)).2⟩)
    (by intro q hq; simp only [mem_insert,mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [β])
    (zleaf_form hz (by decide) hP sub leaf)
  have all_prod := split_bound (fun q => 17∣q+1) (fun q hq => (positive q hq).le) exc mer
  have hK : ((1+17^e : ℕ) : ℚ) / ((17^e : ℕ) : ℚ) ≤ 1+1/(17 : ℚ)^4 := by
    push_cast
    rw [add_div,div_self (by positivity),add_comm]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)) 1
  have main := bound.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) all_prod
    (prod_nonneg fun q hq => (positive q hq).le) (by positivity))
  apply close_17 ha main (by norm_num)
  · norm_num [β,Finset.prod_insert]
  · norm_num [β,Finset.prod_insert]

/-- The original exponent in the 17 case is at most 16. -/
theorem small_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (par : Even (n.factorization 17))
    (a4 : padicValNat 2 n%4=2) (h5 : 5∣n) (h13 : ¬13∣n) : padicValNat 2 n<17 := by
  have hz : Nat.Prime 17 := by decide
  obtain ⟨divz,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have zpf := Nat.mem_primeFactors.mpr ⟨hz,divz,hn.2.ne'⟩
  obtain ⟨primes,balance⟩ := kernel_balance_one hn zpf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have memP (p : ℕ) (hp : p.Prime) (h2 : p≠2) (h17 : p≠17) : p∈P ↔ p∣n := by
    simp [P,hp,h2,h17,Nat.mem_primeFactors,hn.2.ne']
  have h5P := (memP 5 (by decide) (by decide) (by decide)).mpr h5
  have h13P : 13 ∉ P := fun h => h13 ((memP 13 (by decide) (by decide) (by decide)).mp h)
  have seed : 5∣2^padicValNat 2 n+1 := by
    simpa [add_comm] using (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2) a4)
  obtain ⟨closed,_,unique,binary,_,square,_,_⟩ := facts primes (prime_dvd_prime_pow hz) balance
  have three : ∀ p∈P, 3∣p+1 → p=5 := fun p hp hd =>
    unique 3 (by decide) (by decide) (by decide) p hp 5 h5P hd (by decide)
  have n11 : 11 ∉ P := fun h => by have := three 11 h (by decide); omega
  have e2 := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 17).mpr rfl).2.2
  have e4 : 4 ≤ n.factorization 17 := by
    by_contra! low
    obtain ⟨t,ht⟩ := par
    have eqe : n.factorization 17 = 2 := by omega
    have other : 5∣1+17^(n.factorization 17) := by rw [eqe]; decide
    exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.S_sq primes (prime_dvd_prime_pow hz)
      balance (c:=5) (by decide) (by decide) (by decide)) ((Nat.mul_dvd_mul seed other).mul_right _)
  exact limit e4 primes balance three (binary 5 (by decide) (by decide) (by decide) seed) h13P
    (fun p hp hd => n11 (closed 11 (by decide) (by decide) (by decide) p hp hd))
    (fun p hp hd => h13P (closed 13 (by decide) (by decide) (by decide) p hp hd))
    (square 7 (by decide) (by decide) (by decide))

end Small17

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬3 ∣ 1+11^n.factorization 11 →
    3∣n → 5∣n → 7∣n → ¬13∣n →
    Even (n.factorization 11) → 31∣n → 43∣n → 61∣n → (127∣n) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬3 ∣ 1+19^n.factorization 19 →
    3∣n → 5∣n → 7∣n → ¬13∣n →
    256∣n.factorization 19 → 31∣n → 37∣n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨A,eleven⟩ := h1
  obtain ⟨B,nineteen⟩ := h2
  let K := max 16 (max A B)
  refine ⟨K,?_⟩
  intro n hn z hz lo hi hs parity a20 a28 a4 cop h3 h5 h7 h13
  have sk : 16≤K := le_max_left _ _
  have ak : A≤K := (le_max_left _ _).trans (le_max_right _ _)
  have bk : B≤K := (le_max_right _ _).trans (le_max_right _ _)
  by_cases sm : padicValNat 2 n<17
  · exact (show padicValNat 2 n≤16 by omega).trans sk
  have lg : 17≤padicValNat 2 n := Nat.le_of_not_gt sm
  obtain rfl|rfl|⟨rfl,p,q⟩ := SmallForce.classify hn hz lo hi hs lg a4 h5 h13
  · have par := parity (by decide)
    obtain ⟨p,q,r⟩ := No13Eleven.forced_divisors hn hs par lg a4 h5 h13
    exact (eleven n hn hs a20 (a28 (by decide)) a4 cop h3 h5 h7 h13 par p q r (No13Eleven.forced_divisor_127 hn hs par lg a4 h5 h13)).trans ak
  · exact (sm (Small17.small_bound hn hs (parity (by decide)) a4 h5 h13)).elim
  · have div := SmallNineteen.exponent hn hs a4 h5 h13
    exact (nineteen n hn hs a20 (a28 (by decide)) a4 cop h3 h5 h7 h13 div p q).trans bk

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1
