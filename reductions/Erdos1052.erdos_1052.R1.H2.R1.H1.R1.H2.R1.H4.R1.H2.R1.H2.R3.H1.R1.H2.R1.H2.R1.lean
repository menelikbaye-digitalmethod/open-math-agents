import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1

/-!
# A compulsory fourth supplier on the large-supplier branch at eleven

The ordinary-prime successor forest in the 223 branch contains 1783 or 1933.
To establish H1, the finite prefix through 199999 has 21 permitted primes if
both are absent. Its abundance times the explicit upper tail is less than two.
H2 records the consequences in the present large-supplier setting. The donor
for 967 excludes 1933, so 1783 is present. Both prime-power seeds are sums of
a square and one, hence 1783 must have its own ordinary donor. The original
multiplier cover then permits precisely eight candidate values below 78450216.
The 1783 donor also precludes 9811 from supplying 223.

The successor-tail estimate and prefix certificate method are due to @Dolcruz
and @AlfredMelson. The bounded multiplier method is due to @CodeWhale44.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1 (supplier)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1 (cover prime_list donors)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
private theorem small1783 {p k : ℕ} (hp : p.Prime) (hk : p+1=1783*k) (bound : k<43999)
    (allowed : ∀ t, t.Prime → t∣k → t∈([2, 11, 43, 127, 241, 967, 5323, 5503, 8191, 16381, 30271]:List ℕ))
    (square : ∀t : ℕ,t.Prime → t≠2 → t≠11 → ¬t*t ∣ p+1) :
    p∈([153337, 228223, 1811527, 18553897, 27615103, 28984447, 37970767, 54798721]:List ℕ) := by
  have km := cover [2, 11, 43, 127, 241, 967, 5323, 5503, 8191, 16381, 30271] [1, 2, 4, 8, 11, 16, 22, 32, 43, 44, 64, 86, 88, 121, 127, 128, 172, 176, 241, 242, 254, 256, 344, 352, 473, 482, 484, 508, 512, 688, 704, 946, 964, 967, 968, 1016, 1024, 1331, 1376, 1397, 1408, 1849, 1892, 1928, 1934, 1936, 2032, 2048, 2651, 2662, 2752, 2794, 2816, 3698, 3784, 3856, 3868, 3872, 4064, 4096, 5203, 5302, 5323, 5324, 5461, 5503, 5504, 5588, 5632, 7396, 7568, 7712, 7736, 7744, 8128, 8191, 8192, 10363, 10406, 10604, 10637, 10646, 10648, 10922, 11006, 11008, 11176, 11264, 14641, 14792, 15136, 15367, 15424, 15472, 15488, 16129, 16256, 16381, 16382, 16384, 20339, 20726, 20812, 21208, 21274, 21292, 21296, 21844, 22012, 22016, 22352, 22528, 29161, 29282, 29584, 30271, 30272, 30607, 30734, 30848, 30944, 30976, 32258, 32512, 32762, 32764, 32768, 40678, 41452, 41581, 41624, 42416, 42548, 42584, 42592, 43688] 43999 (by decide) (by decide +kernel) k (by omega) bound allowed
  have eq : 1783*k-1=p := by omega
  have row := prime_list 1783 [153337, 228223, 1811527, 6593533, 18553897, 27615103, 28984447, 37970767, 54798721] [1, 2, 4, 8, 11, 16, 22, 32, 43, 44, 64, 86, 88, 121, 127, 128, 172, 176, 241, 242, 254, 256, 344, 352, 473, 482, 484, 508, 512, 688, 704, 946, 964, 967, 968, 1016, 1024, 1331, 1376, 1397, 1408, 1849, 1892, 1928, 1934, 1936, 2032, 2048, 2651, 2662, 2752, 2794, 2816, 3698, 3784, 3856, 3868, 3872, 4064, 4096, 5203, 5302, 5323, 5324, 5461, 5503, 5504, 5588, 5632, 7396, 7568, 7712, 7736, 7744, 8128, 8191, 8192, 10363, 10406, 10604, 10637, 10646, 10648, 10922, 11006, 11008, 11176, 11264, 14641, 14792, 15136, 15367, 15424, 15472, 15488, 16129, 16256, 16381, 16382, 16384, 20339, 20726, 20812, 21208, 21274, 21292, 21296, 21844, 22012, 22016, 22352, 22528, 29161, 29282, 29584, 30271, 30272, 30607, 30734, 30848, 30944, 30976, 32258, 32512, 32762, 32764, 32768, 40678, 41452, 41581, 41624, 42416, 42548, 42584, 42592, 43688] [(1,2),(2,5),(4,3),(8,17),(11,2),(16,3),(22,3),(32,5),(43,2),(44,19),(64,3),(86,0),(88,3),(121,2),(127,2),(128,0),(172,3),(176,13),(241,2),(242,5),(254,11),(256,3),(344,577),(352,3),(473,2),(482,5),(484,3),(508,3),(512,5),(688,3),(704,79),(946,3),(964,3),(967,2),(968,23),(1016,0),(1024,3),(1331,2),(1376,11),(1397,2),(1408,3),(1849,2),(1892,5),(1928,7),(1934,23),(1936,3),(2032,3),(2048,13),(2651,2),(2662,3),(2752,3),(2794,3),(2816,367),(3698,0),(3784,3),(3856,3),(3868,3),(3872,5),(4064,1453),(4096,3),(5203,2),(5302,3),(5323,2),(5324,13),(5461,2),(5503,2),(5504,719),(5588,83),(5632,3),(7396,3),(7568,19),(7712,5),(7736,199),(7744,3),(8128,3),(8191,2),(8192,5),(10363,2),(10406,0),(10604,31),(10637,2),(10646,19),(10648,3),(10922,5),(11006,67),(11008,3),(11176,3),(11264,37),(14641,2),(14792,5),(15136,3),(15367,2),(15424,3),(15472,3),(15488,0),(16129,2),(16256,0),(16381,2),(16382,5),(16384,3),(20339,2),(20726,751),(20812,3),(21208,3),(21274,3),(21292,3),(21296,0),(21844,3),(22012,3),(22016,13),(22352,5),(22528,3),(29161,2),(29282,5),(29584,3),(30271,2),(30272,5),(30607,2),(30734,0),(30848,59),(30944,11),(30976,3),(32258,1231),(32512,3),(32762,5),(32764,3),(32768,29),(40678,3),(41452,3),(41581,2),(41624,17),(42416,7),(42548,593),(42584,7),(42592,3),(43688,181)] (by decide +kernel) (by decide +kernel) km (eq ▸ hp)
  rw [eq] at row
  simp only [List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact (square 43 (by norm_num) (by decide) (by decide) (by decide)).elim

private theorem avoid1783 (z e : ℕ) (he : e%4=2) : ¬1783∣z^e+1 := by
  let _ : Fact (Nat.Prime 1783) := ⟨by norm_num⟩
  intro hd
  have eq : e=e/2*2 := by omega
  rw [eq,pow_mul] at hd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zero
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left zero) (by decide)

private theorem consequences (pair : ∀ (P : Finset ℕ) (a b : ℕ), (∀ p∈P, p.Prime ∧ p≠2) →
  11∉P → 13∉P → 223∈P → 20≤a → 6≤b → a%4=2 → b%4=2 →
  (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) → 1783∈P ∨ 1933∈P) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (h6 : 6≤n.factorization 11) (hb : n.factorization 11%4=2)
    (ha : padicValNat 2 n%4=2) (a20 : 20≤padicValNat 2 n) (no13 : ¬13∣n) (d223 : 223∣n)
    (donor : ∃x : ℕ,x.Prime ∧ x∣n ∧ n.factorization x=1 ∧ 967∣x+1 ∧ 680767≤x) :
    1783∣n ∧ ¬1933∣n ∧ ¬9811∣n ∧ ∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 1783∣p+1 ∧
      (p∈([153337, 228223, 1811527, 18553897, 27615103, 28984447, 37970767, 54798721]:List ℕ) ∨ 78450216≤p) := by
  classical
  let a := padicValNat 2 n
  let b := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  obtain ⟨h11,simples⟩ := simple_of_unique_repeated hn.2.ne' hu
  have mem11 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem11 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) at E
  change ∀p∈P,p.Prime ∧ p≠2 at hP
  have put (p : ℕ) (pr : p.Prime) (d : p∣n) (ne2 : p≠2) (ne11 : p≠11) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne2,Nat.mem_primeFactors.mpr ⟨pr,d,hn.2.ne'⟩⟩,by simpa using ne11⟩
  have unput {p : ℕ} (m : p∈P) : p∈n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp m).1
  have n11 : 11∉P := fun m => (Finset.mem_filter.mp m).2 (Finset.mem_singleton_self _)
  have n13 : 13∉P := fun m => no13 (Nat.dvd_of_mem_primeFactors (unput m))
  have c223 := put 223 (by norm_num) d223 (by decide) (by decide)
  obtain ⟨owner,op,ond,_,owns,large⟩ := donor
  have ownerP := put owner op ond (by omega) (by omega)
  obtain ⟨child,_,unique,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  have n1933 : 1933∉P := by
    intro hit
    have := unique 967 (by norm_num) (by decide) (by decide) owner ownerP 1933 hit owns (by decide)
    omega
  have hit1783 := (pair P a b hP n11 n13 c223 a20 h6 ha hb E).resolve_right n1933
  have n9811 : 9811∉P := fun hit => (by decide : 9811≠1783)
    (unique 223 (by norm_num) (by decide) (by decide) 9811 hit 1783 hit1783 (by decide) (by decide))
  obtain ⟨p,pm,pd⟩ := supplier (by norm_num : Nat.Prime 1783) hit1783 (avoid1783 2 a ha) (avoid1783 11 b hb) E
  have pp := (hP p pm).1
  have pn := Nat.dvd_of_mem_primeFactors (unput pm)
  have big : 223<p := by have := Nat.le_of_dvd (Nat.succ_pos p) pd; omega
  refine ⟨Nat.dvd_of_mem_primeFactors (unput hit1783), fun d => n1933 (put 1933 (by norm_num) d (by decide) (by decide)),
    fun d => n9811 (put 9811 (by norm_num) d (by decide) (by decide)),p,pp,pn,simples p (unput pm) (by omega) (by omega),pd,?_⟩
  obtain ⟨general,square⟩ := donors hn hu h6 hb ha (by omega) no13 d223 p pp pn big
  obtain ⟨k,hk⟩ := pd
  by_cases hi : k<43999
  · left
    apply small1783 pp hk hi _ square
    intro t tp tk
    have kp : 0<k := by omega
    have dp : t∣p+1 := hk ▸ tk.trans (dvd_mul_left k 1783)
    have narrow := general t tp dp (lt_of_le_of_lt (Nat.le_of_dvd kp tk) hi)
    have n223 : t≠223 := by
      rintro rfl
      have eq := unique 223 (by norm_num) (by decide) (by decide) p pm 1783 hit1783 dp (by decide)
      rw [eq] at hk
      omega
    have n1783 : t≠1783 := by
      rintro rfl
      exact square 1783 (by norm_num) (by decide) (by decide) (hk ▸ Nat.mul_dvd_mul_left 1783 tk)
    have n19 : t≠1933 := by rintro rfl; exact n1933 (child 1933 tp (by decide) (by decide) p pm dp)
    have n98 : t≠9811 := by rintro rfl; exact n9811 (child 9811 tp (by decide) (by decide) p pm dp)
    have rows : ([2,11,43,127,223,241,967,1783,1933,5323,5503,8191,9811,16381,30271]:List ℕ).all
        (fun x => decide (x≠223 → x≠1783 → x≠1933 → x≠9811 →
          x∈([2,11,43,127,241,967,5323,5503,8191,16381,30271]:List ℕ))) = true := by decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp rows t narrow)) n223 n1783 n19 n98
  · right; omega

def H1 : Prop := ∀ (P : Finset ℕ) (a b : ℕ), (∀ p∈P, p.Prime ∧ p≠2) →
  11∉P → 13∉P → 223∈P → 20≤a → 6≤b → a%4=2 → b%4=2 →
  (2^a+1)*(1+11^b)*(∏p∈P,(p+1))=2^(a+1)*11^b*(∏p∈P,p) → 1783∈P ∨ 1933∈P

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 240283 ≤ p) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧ 58321 ≤ p) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 967 ∣ p+1 ∧ 680767 ≤ p) →
    ((∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 5587872 ≤ p) ∨ (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 241∣p+1 ∧ 10603758 ≤ p) ∨ (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 967∣p+1 ∧ 42547032 ≤ p)) →
    (1783∣n ∧ ¬1933∣n ∧ ¬9811∣n ∧ ∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 1783∣p+1 ∧
      (p∈([153337, 228223, 1811527, 18553897, 27615103, 28984447, 37970767, 54798721]:List ℕ) ∨ 78450216≤p)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1.H2 := by
  rintro pair ⟨A,rest⟩
  refine ⟨max A 20,?_⟩
  intro n hn hu h6 hb ha ar20 ar28 h7 no13 a14 d127 d223 d241 d967 s127 s241 s967 high
  by_cases h : 20≤padicValNat 2 n
  · exact (rest n hn hu h6 hb ha ar20 ar28 h7 no13 a14 d127 d223 d241 d967 s127 s241 s967 high
      (consequences pair hn hu h6 hb ha h no13 d223 s967)).trans (le_max_left _ _)
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge h)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1
