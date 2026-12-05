import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1

/-!
# First simple prime supplying a repeated factor in the 607 branch

Write S for the repeated odd prime divisors and P for the simple odd
prime divisors. Some p in S other than 65537 has a simple supplier q.
If p is 1 modulo 3 then q+1=2p and p<150000. If p is 2 modulo 3 then
q+1=4p and p<50000. In this step p cannot divide the binary component.
The component at q supplies exactly one copy of p. The balance identity
forces a second odd prime component distinct from p and q to supply p.

If all such suppliers are absent then their first two binary exponents
are unavailable. The geometric fiber bound then applies at 4p. For
65537 check the first six exponents separately. The path comparison
requires more than 130 millionths in leaf weights. For cardinalities
3 through 14, an Euler product and the admissibility inequality rule
this out. For cardinality two, admissibility gives p at least 2735,
and the refined bound is strictly below 130 millionths.

The Mersenne and small-prime path estimates follow the checked 607
reductions. The final finite maximum reduces the uniform exponent
bound to bounds for individual primes with the indicated simple supplier.
The two kernel-checked tables contain 1548 and 552 entries respectively.
-/

namespace Feeder607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

theorem not_prime_of_mul {p a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : p = a * b) : ¬ p.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

theorem mersenne_small19 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 2147483647) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h17 : k < 17
  · have hq17 : q < 131071 := by
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases mersenne_small7 hq hk hq17 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hklo : 17 ≤ k := by omega
    interval_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 87381) (by decide) (by decide) (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 349525) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 299593) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 1398101) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 5592405) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 31) (b := 1082401) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 22369621) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 19173961) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 89478485) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 233) (b := 2304167) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 357913941) (by decide) (by decide) (by omega))

theorem mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆
        ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small19 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
      · exact h8
      · exact h17
      · exact h19)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
    exact ⟨ha, by omega⟩
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnT : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hM : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hmul := mul_le_mul hsmall htail hnnT hM
  rw [hsplit] at hmul
  linarith

theorem child_eight {p c : ℕ} (hc : c=19423 ∨ c=37633) (hp : p.Prime)
    (d : c ∣ p+1) (no3 : ¬3 ∣ p+1) : 8*c-1 ≤ p := by
  obtain ⟨k,eq⟩ := d
  by_contra! small
  have pv : p=c*k-1 := by omega
  have pp : (c*k-1).Prime := pv ▸ hp
  rw [eq] at no3
  rcases hc with rfl | rfl
  · have cap : k≤7 := by omega
    interval_cases k <;> try norm_num at pp <;> try norm_num at no3
  · have cap : k≤7 := by omega
    interval_cases k <;> try norm_num at pp <;> try norm_num at no3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem window607 (k : ℕ) (lo : 33 ≤ k) (hi : k ≤ 52) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r<53 ∧ r∣k ∧ r≠223 ∧ r≠607 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 43, 47]
  have good : L.all (fun r => decide (r.Prime ∧ r≠2 ∧ r<53 ∧ r≠223 ∧ r≠607)) = true := by decide +kernel
  have scan : (List.range' 33 20).all (fun t => L.any (fun r => t%r==0)) = true := by decide +kernel
  have mem : k ∈ List.range' 33 20 := List.mem_range'.mpr ⟨k-33,by omega,by omega⟩
  obtain ⟨r,rin,d⟩ := List.any_eq_true.mp (List.all_eq_true.mp scan _ mem)
  obtain ⟨rp,n2,lt,n223,n607⟩ := of_decide_eq_true (List.all_eq_true.mp good _ rin)
  exact ⟨r,rp,n2,lt,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp d),n223,n607⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem window31 (k : ℕ) (lo : 1215 ≤ k) (hi : k ≤ 1612) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r<1613 ∧ r∣k ∧ r≠223 ∧ r≠607 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 79, 83, 89, 97, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609]
  have good : L.all (fun r => decide (r.Prime ∧ r≠2 ∧ r<1613 ∧ r≠223 ∧ r≠607)) = true := by decide +kernel
  have scan : (List.range' 1215 398).all (fun t => L.any (fun r => t%r==0)) = true := by decide +kernel
  have mem : k ∈ List.range' 1215 398 := List.mem_range'.mpr ⟨k-1215,by omega,by omega⟩
  obtain ⟨r,rin,d⟩ := List.any_eq_true.mp (List.all_eq_true.mp scan _ mem)
  obtain ⟨rp,n2,lt,n223,n607⟩ := of_decide_eq_true (List.all_eq_true.mp good _ rin)
  exact ⟨r,rp,n2,lt,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp d),n223,n607⟩


set_option maxHeartbeats 1800000 in
theorem kernel_lower_bound {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
  intro z hz
  have h1le : ∀ w ∈ S, w ∉ ({z} : Finset ℕ) →
      (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw _
    have hwq : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have h0le : ∀ w ∈ ({z} : Finset ℕ),
      (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    exact div_nonneg (by positivity) (by linarith)
  have hsub : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz) h0le h1le
  rw [Finset.prod_singleton] at hsub
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := hsub.trans hadm2
  have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hmul := (div_le_iff₀ (by linarith : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ))).mp hle
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hlin






end Feeder607

namespace Feeder607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
theorem nonneg {u : ℕ} (hu : 3 ≤ u) : 0 ≤ (if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) := by
  have b : (3:ℚ) ≤ u := by exact_mod_cast hu
  split_ifs <;> apply div_nonneg (by norm_num) (by linarith)

theorem weight_le (u : ℕ) (hu : 3 ≤ u) : (if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) ≤ (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) := by
  have b : (3:ℚ) ≤ u := by exact_mod_cast hu
  by_cases f : u=65537
  · subst u; norm_num
  rw [if_neg f]
  by_cases cut : u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000))
  · rw [if_pos cut]
    split_ifs <;> apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  · rw [if_neg cut]

theorem fermat_fiber (Q : Finset ℕ) (prime : ∀ q ∈ Q,q.Prime)
    (data : ∀ q ∈ Q,(q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*65537) :
    ∏ q ∈ Q,(((q:ℚ)+1)/(q-1)) ≤ 1+7789/1000000000 := by
  let f (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)
  have tail : ∏ q ∈ Q.erase 262147,f q ≤ 1+(2/(3*(64*65537)-2):ℚ) := by
    have z := fiber3 (show 3≤64*65537 by decide) (show (64*65537)%3≠0 by decide) (Q.erase 262147)
    apply le_trans (z ?_) (by norm_num)
    intro q mem
    obtain ⟨diff,inside⟩ := Finset.mem_erase.mp mem
    obtain ⟨mod,k,positive,eq⟩ := data q inside
    have pr : Nat.Prime (2^k*65537-1) := by simpa only [←eq,Nat.add_sub_cancel] using prime q inside
    have ge : 6<k := by
      by_contra! small
      clear * - pr positive small eq diff
      interval_cases k <;> try norm_num at pr <;> norm_num at eq <;> omega
    refine ⟨mod,k-6,by omega,?_⟩
    change q+1=2^(k-6)*(2^6*65537)
    rwa [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : 6≤k)]
  change ∏ q ∈ Q,f q ≤ _
  by_cases present : 262147 ∈ Q
  · rw [←Finset.mul_prod_erase _ _ present]
    have up := mul_le_mul_of_nonneg_left tail (by norm_num [f] : 0≤f 262147)
    exact up.trans (by norm_num [f])
  · rw [Finset.erase_eq_of_notMem present] at tail
    exact tail.trans (by norm_num)

theorem fiber {u : ℕ} (hu : 3≤u) (hm : u%3≠0) (Q : Finset ℕ)
    (missing : u.Prime → u≠65537 → (u<150000 ∧ (u%3=1 ∨ u<50000)) → ∀q∈Q,q+1≠2*u ∧ q+1≠4*u)
    (prime : ∀ q∈Q,q.Prime)
    (data : ∀ q∈Q,(q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*u) :
    ∏ q∈Q,(((q:ℚ)+1)/(q-1)) ≤ 1+(if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) := by
  by_cases f : u=65537
  · subst u
    simpa only [if_pos rfl,if_true] using fermat_fiber Q prime data
  rw [if_neg f]
  by_cases cut : u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000))
  · rw [if_pos cut]
    have b := fiber3 (show 3≤4*u by omega) (show (4*u)%3≠0 by omega) Q
    have shift (q : ℕ) (mq : q∈Q) : (q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*(4*u) := by
      obtain ⟨mod,k,lo,eq⟩ := data q mq
      obtain ⟨n2,n4⟩ := missing cut.1 f cut.2 q mq
      have ge : 3≤k := by
        by_contra! low
        clear * - lo low eq n2 n4
        interval_cases k <;> simp_all
      refine ⟨mod,k-2,by omega,?_⟩
      change q+1=2^(k-2)*(2^2*u)
      rwa [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : 2≤k)]
    simpa only [show (4*u)%3=u%3 by omega,Nat.cast_mul,Nat.cast_ofNat,←mul_assoc,
      show (3:ℚ)*4=12 by norm_num] using b shift
  · simpa only [if_neg cut] using fiber3 hu hm Q data

end Feeder607

namespace Feeder607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
theorem nleaf_adjusted {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))) ≤ D)
    (L : Finset ℕ)
    (missing : ∀ u∈N,u≠65537 → (u<150000 ∧ (u%3=1 ∨ u<50000)) → ∀ q∈L,q+1≠2*u ∧ q+1≠4*u)
    (prime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))) := fun u hu' => nonneg (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun pp ne lt q hq => missing u ((h3 u hu').2.2.2.2 u pp (dvd_refl u)) ne lt q (Finset.mem_filter.mp hq).1) (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, ((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - ((if z=65537 then (7789/1000000000:ℚ) else if z.Prime ∧ (z<150000 ∧ (z%3=1 ∨ z<50000)) then (if z%3=1 then 4/(12*(z:ℚ)-4) else 2/(12*(z:ℚ)-2)) else (if z%3=1 then 4/(3*(z:ℚ)-4) else 2/(3*(z:ℚ)-2))))) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => ((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := nonneg (by have := big h; omega)
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    apply (weight_le u (by have := big h; omega)).trans
    norm_num [c] at est ⊢
    exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-((if z=65537 then (7789/1000000000:ℚ) else if z.Prime ∧ (z<150000 ∧ (z%3=1 ∨ z<50000)) then (if z%3=1 then 4/(12*(z:ℚ)-4) else 2/(12*(z:ℚ)-2)) else (if z%3=1 then 4/(3*(z:ℚ)-4) else 2/(3*(z:ℚ)-2)))))) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-((if z=65537 then (7789/1000000000:ℚ) else if z.Prime ∧ (z<150000 ∧ (z%3=1 ∨ z<50000)) then (if z%3=1 then 4/(12*(z:ℚ)-4) else 2/(12*(z:ℚ)-2)) else (if z%3=1 then 4/(3*(z:ℚ)-4) else 2/(3*(z:ℚ)-2))))) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

theorem master_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (missing : ∀ u∈N,u≠65537 → (u<150000 ∧ (u%3=1 ∨ u<50000)) → ∀ q∈P,q+1≠2*u ∧ q+1≠4*u)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_adjusted (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun u mu ne lt q hq => missing u mu ne lt q (hLP q (Finset.mem_filter.mp hq).1)) (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem node_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (missing : ∀ u∈N,u≠65537 → (u<150000 ∧ (u%3=1 ∨ u<50000)) → ∀ q∈P,q+1≠2*u ∧ q+1≠4*u)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))) ≤
        130 / 1000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) else
      if p = 607 then 608 / 607 * (19424 / 19423 * (155384 / 155382)) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (50001 / 49999) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 19423 then 19424/19423*(155384/155382) else
      if p = 37633 then 37634/37633*(301064/301062) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19423 * (155384 / 155382)) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (50001 / 49999) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b19423 : β 19423 = 19424/19423*(155384/155382) := by rw [hβ]; norm_num
  have b37633 : β 37633 = 37634/37633*(301064/301062) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 19423 → c ≠ 37633 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e8191, if_neg e16381, if_neg e19423, if_neg e37633, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381; · subst e16381; rw [b16381]; norm_num
    by_cases e19423 : p = 19423; · subst e19423; rw [b19423]; norm_num
    by_cases e37633 : p = 37633; · subst e37633; rw [b37633]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_adjusted hP hN missing hK hKr hNb (130 / 1000000)
    (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      by_cases eqp : p=19423
      · subst p; rw [b607,b19423]; norm_num
      · have stronger : 32000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 33 ≤ k ∧ k ≤ 52 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,_⟩ := window607 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 607)
          have mn := hmin r rp r2 (big_notMem hNb (lt_trans rl (by decide))) rp1
          clear * - mn rl
          omega
        rw [b607]
        exact step_ge (t:=32000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      by_cases eqp : p=37633
      · subst p; rw [b31,b37633]; norm_num
      · have stronger : 50000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 1215 ≤ k ∧ k ≤ 1612 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,r223,r607⟩ := window31 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 31)
          have out := big_notMem hNb (lt_trans rl (by decide))
          have rP := S1 r rp r2 out p hp rp1
          have mn := hmin r rp r2 out rp1
          have n31 : r≠31 := by
            rintro rfl
            have sq : 31*31 ∣ p+1 := eq ▸ (Nat.mul_dvd_mul_left 31 rd)
            exact S4b 31 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp sq
          have wide := gap r rP (by clear * - mn; omega) (by clear * - mn; omega)
            (by clear * - mn; omega) (by clear * - mn; omega) n31 r223 r607
          clear * - wide rl
          omega
        rw [b31]
        exact step_ge (t:=50000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e19423 : c = 19423
    · subst e19423
      have bound := child_eight (Or.inl rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b19423]
      exact step_ge (t:=155383) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e37633 : c = 37633
    · subst e37633
      have bound := child_eight (Or.inr rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b37633]
      exact step_ge (t:=301063) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · rw [b3, b7, b31, b127, b8191, hβ 131071, hβ 524287]; norm_num






end Feeder607

namespace Feeder607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
theorem reciprocal_gap (S : Finset ℕ) (large : ∀ p ∈ S, 3 ≤ p) :
    (1-∑ p ∈ S,1/(p:ℚ))*(∏ p ∈ S,(p:ℚ)/(p-1)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T out ih =>
    have lb : (3:ℚ)≤p := by exact_mod_cast large p (Finset.mem_insert_self _ _)
    have dp : 0<(p:ℚ)-1 := by linarith
    have pp : 0<(p:ℚ) := by linarith
    have smaller (q : ℕ) (hq : q∈T) : 3≤q := large q (Finset.mem_insert_of_mem hq)
    have pos : 0 ≤ ∏ q ∈ T,(q:ℚ)/(q-1) := by
      apply Finset.prod_nonneg
      intro q h
      have b : (3:ℚ) ≤ q := by exact_mod_cast smaller q h
      exact div_nonneg (by positivity) (by linarith)
    have s : 0 ≤ ∑ q ∈ T,1/(q:ℚ) := Finset.sum_nonneg (fun q _ => by positivity)
    have id : (1-1/(p:ℚ))*(p/(p-1))=1 := by field_simp <;> ring
    rw [Finset.sum_insert out,Finset.prod_insert out]
    calc
      _ ≤ ((1-∑ q ∈ T,1/(q:ℚ))*(1-1/(p:ℚ)))*((p/(p-1))*∏ q ∈ T,(q:ℚ)/(q-1)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (div_nonneg pp.le dp.le) pos)
        nlinarith only [mul_nonneg s (show (0:ℚ)≤1/p by positivity)]
      _ = (1-∑ q ∈ T,1/(q:ℚ))*(∏ q ∈ T,(q:ℚ)/(q-1)) := by
        rw [show ∀ x y : ℚ, (x*(1-1/(p:ℚ)))*((p/(p-1))*y)=x*y from fun x y => by
          calc _ = (x*y)*((1-1/(p:ℚ))*(p/(p-1))) := by ring
               _ = _ := by rw [id,mul_one]]
      _ ≤ _ := ih smaller

theorem mixed_error (S : Finset ℕ) (three : 3≤S.card)
    (adm : ∀ z ∈ S,S.card+3 ≤ z)
    (prod : ∏ p ∈ S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S,(z:ℚ)/(z-1))-1-∑ z ∈ S,1/(z:ℚ)) ≤ 1/5000000 := by
  intro c
  let E := ∏ z ∈ S,(z:ℚ)/(z-1)
  let s := ∑ z ∈ S,1/(z:ℚ)
  have big (z : ℕ) (hz : z∈S) : 3≤z := by have := adm z hz; omega
  have pos : 1≤E := Finset.one_le_prod (fun p hp => by
    have b : (3:ℚ)≤p := by exact_mod_cast big p hp
    exact (one_le_div (by linarith)).mpr (by linarith))
  have gap : (1-s)*E≤1 := reciprocal_gap S big
  have eb := euler_bound adm prod
  have kq : (3:ℚ)≤S.card := by exact_mod_cast three
  have t : E-1 ≤ 4/(2097*6:ℚ) := eb.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  change c*(E-1-s) ≤ _
  by_cases small : s ≤ E-1
  · have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => by positivity)
    have sq := mul_le_mul t (small.trans t) hs (by norm_num : (0:ℚ)≤4/(2097*6))
    have rest : E-1-s ≤ (4/(2097*6:ℚ))^2 := by nlinarith only [gap,sq]
    exact (mul_le_mul_of_nonneg_left rest (by norm_num [c])).trans (by norm_num [c])
  · have hn : E-1-s≤0 := by linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num [c]) hn).trans (by norm_num)

theorem rate_error {z : ℕ} (large : 2626 ≤ z) (w wF : ℚ) :
    ((4/3*(7866/7862):ℚ)*((z:ℚ)/(z-1)*(65537/65536)-1)-(((4/3*(7866/7862):ℚ)/z-w)+((4/3*(7866/7862):ℚ)/65537-wF))) ≤ w+wF+1/4000000 := by
  have b : (2626:ℚ) ≤ z := by exact_mod_cast large
  have d : 0 < (z:ℚ)-1 := by linarith
  have pos : (0:ℚ) < z := by linarith
  have algebra : ((4/3*(7866/7862):ℚ)*((z:ℚ)/(z-1)*(65537/65536)-1)-(((4/3*(7866/7862):ℚ)/z-w)+((4/3*(7866/7862):ℚ)/65537-wF))) = w+wF+(4/3*(7866/7862):ℚ)*
      (1/((z:ℚ)*(z-1)) + 1/(65537*65536) + 1/((z-1)*65536)) := by
     
    field_simp
    ring
  have term1 : 1/((z:ℚ)*(z-1)) ≤ 1/(2626*2625:ℚ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact mul_le_mul b (by linarith) (by norm_num) pos.le
  have term2 : 1/(((z:ℚ)-1)*65536) ≤ 1/(2625*65536:ℚ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  rw [algebra]
  norm_num at term1 term2 ⊢
  linarith only [term1,term2]

theorem other_weight {p : ℕ} (hp : p.Prime) (big : 2622≤p) (ne : p≠65537) :
    (if p=65537 then (7789/1000000000:ℚ) else if p.Prime ∧ (p<150000 ∧ (p%3=1 ∨ p<50000)) then (if p%3=1 then 4/(12*(p:ℚ)-4) else 2/(12*(p:ℚ)-2)) else (if p%3=1 then 4/(3*(p:ℚ)-4) else 2/(3*(p:ℚ)-2))) ≤ 334/1000*(1/(p:ℚ)) + 67/10000000 := by
  have b : (2622:ℚ)≤p := by exact_mod_cast big
  have pos : (0:ℚ)<p := by linarith
  rw [if_neg ne]
  by_cases small : (p<150000 ∧ (p%3=1 ∨ p<50000))
  · rw [if_pos ⟨hp,small⟩]
    have rate : (4:ℚ)/(12*p-4) ≤ (334/1000)*(1/p) := by
      rw [show (334/1000:ℚ)*(1/p)=(334/1000)/p by ring]
      apply (div_le_div_iff₀ (by linarith) pos).mpr
      linarith only [b]
    split_ifs
    · linarith only [rate]
    · have lower : (2:ℚ)/(12*p-2) ≤ 4/(12*p-4) := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; linarith only [b]
      linarith only [rate,lower]
  · rw [if_neg (fun h => small h.2)]
    by_cases m : p%3=1
    · have geN : 150000 ≤ p := by
        by_contra! low
        exact small ⟨low,Or.inl m⟩
      have ge : (150000:ℚ)≤p := by exact_mod_cast geN
      have inv : 1/(p:ℚ) ≤ 1/150000 := one_div_le_one_div_of_le (by norm_num) ge
      rw [if_pos m]
      have rate : (4:ℚ)/(3*p-4) ≤ (1334/1000)*(1/p) := by
        rw [show (1334/1000:ℚ)*(1/p)=(1334/1000)/p by ring]
        apply (div_le_div_iff₀ (by linarith) pos).mpr; linarith only [ge]
      linarith only [rate,inv]
    · have geN : 50000 ≤ p := by
        by_contra! low
        exact small ⟨by omega,Or.inr low⟩
      have ge : (50000:ℚ)≤p := by exact_mod_cast geN
      have inv : 1/(p:ℚ) ≤ 1/50000 := one_div_le_one_div_of_le (by norm_num) ge
      rw [if_neg m]
      have rate : (2:ℚ)/(3*p-2) ≤ (668/1000)*(1/p) := by
        rw [show (668/1000:ℚ)*(1/p)=(668/1000)/p by ring]
        apply (div_le_div_iff₀ (by linarith) pos).mpr; linarith only [ge]
      linarith only [rate,inv]

theorem pair_weight {p : ℕ} (hp : p.Prime) (big : 2735≤p) (ne : p≠65537) :
    (if p=65537 then (7789/1000000000:ℚ) else if p.Prime ∧ (p<150000 ∧ (p%3=1 ∨ p<50000)) then (if p%3=1 then 4/(12*(p:ℚ)-4) else 2/(12*(p:ℚ)-2)) else (if p%3=1 then 4/(3*(p:ℚ)-4) else 2/(3*(p:ℚ)-2))) ≤ 4/(12*2735-4) := by
  have b : (2735:ℚ)≤p := by exact_mod_cast big
  rw [if_neg ne]
  by_cases small : (p<150000 ∧ (p%3=1 ∨ p<50000))
  · rw [if_pos ⟨hp,small⟩]
    split_ifs <;> apply (div_le_iff₀ (by linarith)).mpr <;> linarith only [b]
  · rw [if_neg (fun h => small h.2)]
    have geN : 50000≤p := by by_contra! low; exact small ⟨by omega,Or.inr low⟩
    have ge : (50000:ℚ)≤p := by exact_mod_cast geN
    split_ifs <;> apply (div_le_iff₀ (by linarith)).mpr <;> linarith only [ge]

theorem two_floor {p : ℕ} (big : 2622 ≤ p)
    (budget : (((p:ℚ)+1)/(p-4))*(65538/65533) ≤ 2101/2097) : 2735 ≤ p := by
  by_contra! low
  have b : (2622:ℚ) ≤ p := by exact_mod_cast big
  have q : (p:ℚ) ≤ 2734 := by exact_mod_cast (show p≤2734 by omega)
  have h : (2735/2730:ℚ) ≤ ((p:ℚ)+1)/(p-4) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith only [q]
  linarith only [budget,h]

theorem total_bound (k : ℕ) (lo : 3≤k) (hi : k≤14) :
    (334/1000:ℚ)*(4/(2097*((k:ℚ)+3))-1/65537)+((k:ℚ)-1)*67/10000000+
        7789/1000000000+1/5000000 ≤ 130/1000000 := by
  interval_cases k <;> norm_num

end Feeder607

namespace Feeder607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
set_option maxHeartbeats 450000 in
theorem incompatible {S : Finset ℕ} (two : 2≤S.card) (mF : 65537 ∈ S)
    (hadm1 : ∀ p ∈ S, 128≤p ∧ S.card+3≤p)
    (hadm2 : ∏ p ∈ S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (lower : ∀ p∈S,p.Prime ∧ 2622≤p)
    (need : ∀ B : Finset ℕ, B⊆S → 130/1000000 <
      (4/3*(7866/7862):ℚ)*((∏ z∈S,(z:ℚ)/(z-1))-1) -
      ∑ z∈B,((4/3*(7866/7862):ℚ)/z-(if z=65537 then (7789/1000000000:ℚ) else if z.Prime ∧ (z<150000 ∧ (z%3=1 ∨ z<50000)) then (if z%3=1 then 4/(12*(z:ℚ)-4) else 2/(12*(z:ℚ)-2)) else (if z%3=1 then 4/(3*(z:ℚ)-4) else 2/(3*(z:ℚ)-2))))) : False := by
  let c : ℚ := 4/3*(7866/7862)
  let w (u : ℕ) : ℚ := (if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))
  change ∀ B : Finset ℕ, B⊆S → 130/1000000 < c*((∏ z∈S,(z:ℚ)/(z-1))-1)-(∑ z∈B,(c/z-w z)) at need
  have wf : w 65537 = 7789/1000000000 := by simp only [w,if_pos rfl,if_true]
  have cardLim : S.card ≤ 14 := by
    by_contra! ge
    have hlow := need {65537} (Finset.singleton_subset_iff.mpr mF)
    rw [Finset.sum_singleton,wf] at hlow
    have estimate := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
    have gq : (15:ℚ) ≤ S.card := by exact_mod_cast ge
    have bd : 4/(2097*((S.card:ℚ)+3)) ≤ (4/(2097*18):ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have up := mul_le_mul_of_nonneg_left (estimate.trans bd) (show 0≤c by norm_num [c])
    norm_num [c] at hlow up
    linarith only [hlow,up]
  have allB := need S (Finset.Subset.refl S)
  by_cases three : 3≤S.card
  · have err := mixed_error S three (fun z hz => (hadm1 z hz).2) hadm2
    let E := ∏ z ∈ S,(z:ℚ)/(z-1)
    let s := ∑ z ∈ S,1/(z:ℚ)
    have price (p : ℕ) (hp : p∈S.erase 65537) : w p ≤ (334/1000:ℚ)*(1/(p:ℚ))+67/10000000 := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
      exact other_weight (lower p mem).1 (lower p mem).2 ne
    have priced := Finset.sum_le_sum price
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at priced
    have pc := Finset.add_sum_erase (f:=fun z : ℕ => 1/(z:ℚ)) _ mF
    have wc := Finset.add_sum_erase (f:=w) _ mF
    have ct : ((S.erase 65537).card:ℚ)=(S.card:ℚ)-1 := by
      rw [Finset.card_erase_of_mem mF,Nat.cast_sub (by omega : 1≤S.card),Nat.cast_one]
    rw [ct] at priced
    have weights : ∑ p ∈ S,w p ≤ 7789/1000000000+(334/1000)*(s-1/65537)+((S.card:ℚ)-1)*(67/10000000) := by
      rw [wf] at wc
      dsimp [s]
      norm_num only [Nat.cast_ofNat] at pc
      linarith only [priced,pc,wc]
    have id : ∑ z ∈ S,c/z=c*s := by simp [s,Finset.mul_sum,div_eq_mul_inv]
    rw [Finset.sum_sub_distrib,id] at allB
    change 130/1000000 < c*(E-1)-(c*s-∑ z ∈ S,w z) at allB
    change c*(E-1-s) ≤ 1/5000000 at err
    have rest : (c-334/1000)*(E-1-s) ≤ 1/5000000 := by
      dsimp [c] at err ⊢
      linarith only [err]
    have eb : E-1 ≤ 4/(2097*((S.card:ℚ)+3)) := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
    have total := total_bound S.card three cardLim
    dsimp only [c] at allB rest
    linarith only [allB,rest,weights,eb,total]
  · have eq2 : S.card=2 := by clear * - three two; omega
    have size : 0 < (S.erase 65537).card := by rw [Finset.card_erase_of_mem mF,eq2]; decide
    obtain ⟨p,pm⟩ := Finset.card_pos.mp size
    obtain ⟨ne,mp⟩ := Finset.mem_erase.mp pm
    have sub : ({p,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,mp,mF]
    have eq : S={p,65537} := (Finset.eq_of_subset_of_card_le sub (by simp [eq2,ne])).symm
    have nmem : p ∉ ({65537}:Finset ℕ) := by simp [ne]
    have budget := hadm2
    rw [eq2,eq] at budget
    simp only [Finset.prod_insert nmem,Finset.prod_singleton,Nat.cast_ofNat] at budget
    have normed : (((p:ℚ)+1)/(p-4))*(65538/65533) ≤ 2101/2097 := by
      convert budget using 2 <;> ring
    have low := two_floor (lower p mp).2 normed
    have wp := pair_weight (lower p mp).1 low ne
    rw [eq] at allB
    simp only [Finset.prod_insert nmem,Finset.prod_singleton,Finset.sum_insert nmem,Finset.sum_singleton,Nat.cast_ofNat,wf] at allB
    have er := rate_error (by clear * - low; omega : 2626 ≤ p) (w p) (7789/1000000000)
    change w p ≤ 4/(12*2735-4) at wp
    norm_num [c] at allB er
    linarith only [allB,er,wp]

end Feeder607

namespace Feeder607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
theorem companion_floor {S : Finset ℕ} {p : ℕ} (mp : p∈S) (ne : p≠65537) (mF : 65537∈S)
    (two : 2≤S.card) (hadm1 : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (hadm2 : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097) : 2735≤p := by
  let v (z : ℕ) := ((z:ℚ)+1)/((z:ℚ)-2-S.card)
  have den (z : ℕ) (mz : z∈S) : 0<(z:ℚ)-2-S.card := by
    have b : (S.card:ℚ)+3≤z := by exact_mod_cast (hadm1 z mz).2
    linarith
  have vb (z : ℕ) (mz : z∈S) : 1≤v z := by
    apply (one_le_div (den z mz)).mpr
    have h := Nat.cast_nonneg (α:=ℚ) S.card
    linarith
  have vw (z : ℕ) (mz : z∈S) : ((z:ℚ)+1)/(z-4) ≤ v z := by
    have k : (2:ℚ) ≤ S.card := by exact_mod_cast two
    exact div_le_div_of_nonneg_left (by positivity) (den z mz) (by linarith)
  have sub : ({p,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,mp,mF]
  have total := (Finset.prod_le_prod_of_subset_of_one_le (f:=v) sub
    (fun z mz => (vb z (sub mz)).trans' zero_le_one) (fun z mz _ => vb z mz)).trans hadm2
  rw [Finset.prod_insert (show p ∉ ({65537}:Finset ℕ) by simp [ne]),Finset.prod_singleton] at total
  have low := kernel_lower_bound hadm1 hadm2 p mp
  apply two_floor (by clear * - low two; omega)
  have fixed := vw 65537 mF
  norm_num only [Nat.cast_ofNat] at fixed
  have ff : (65538/65533:ℚ) ≤ v 65537 := by convert fixed using 1 <;> norm_num
  exact (mul_le_mul (vw p mp) ff (by norm_num) ((vb p mp).trans' zero_le_one)).trans total

set_option maxRecDepth 64000 in
set_option maxHeartbeats 30000000 in
theorem supplier_lists : ∃ A B : List ℕ, A.length=1548 ∧ B.length=552 ∧
    (∀ p : ℕ, 2735≤p → p<150000 → p≠65537 → p%3=1 → p.Prime → (2*p-1).Prime → p∈A) ∧
    (∀ p : ℕ, 2735≤p → p<50000 → p≠65537 → p%3=2 → p.Prime → (4*p-1).Prime → p∈B) := by
  let W : ℕ := 2577426147548683169379880845613862450845254401055092509543183257270179188707233718999293223417932941038924189941484105421516996015467418326179536384362799440729804187886824533414953001905801090622787969540076319408964006230
  have wd : W ∣ Nat.factorial 547 := by decide +kernel
  have pass (p : ℕ) (hp : p.Prime) (big : 547<p) : Nat.gcd p W=1 :=
    hp.coprime_iff_not_dvd.mpr (fun d => big.not_ge (hp.dvd_factorial.mp (d.trans wd)))
  let block (r m lim b : ℕ) : List ℕ :=
    (((List.range' (100*b) 100).map (fun j => 6*j+r)).filter (fun p =>
      decide (2735≤p ∧ p<lim ∧ p≠65537) && (Nat.gcd p W==1) && (Nat.gcd (m*p-1) W==1)))
  let A := (List.range 250).flatMap (block 1 2 150000)
  let B := (List.range 84).flatMap (block 5 4 50000)
  refine ⟨A,B,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro p lo hi ne m pr q
    have odd : ¬2∣p := fun h => (by omega : 2≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h)
    have eq : 6*(p/6)+1=p := by omega
    apply List.mem_flatMap.mpr
    refine ⟨p/6/100,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact List.mem_map.mpr ⟨p/6,List.mem_range'.mpr ⟨(p/6)%100,by omega,by omega⟩,eq⟩
    · simp only [decide_eq_true (show 2735≤p ∧ p<150000 ∧ p≠65537 from ⟨lo,hi,ne⟩),
        pass p pr (by omega),pass _ q (by omega),beq_self_eq_true,Bool.true_and]
  · intro p lo hi ne m pr q
    have odd : ¬2∣p := fun h => (by omega : 2≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h)
    have eq : 6*(p/6)+5=p := by omega
    apply List.mem_flatMap.mpr
    refine ⟨p/6/100,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact List.mem_map.mpr ⟨p/6,List.mem_range'.mpr ⟨(p/6)%100,by omega,by omega⟩,eq⟩
    · simp only [decide_eq_true (show 2735≤p ∧ p<50000 ∧ p≠65537 from ⟨lo,hi,ne⟩),
        pass p pr (by omega),pass _ q (by omega),beq_self_eq_true,Bool.true_and]

end Feeder607

namespace Feeder607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
theorem supplier_residue {p q : ℕ} (eq : q+1=2*p ∨ q+1=4*p)
    (n3 : ¬3∣q) (n31 : ¬3∣q+1) :
    ((p%3=1 ∧ q+1=2*p) ∨ (p%3=2 ∧ q+1=4*p)) := by
  have m0 : q%3≠0 := fun h => n3 (Nat.dvd_of_mod_eq_zero h)
  have m2 : q%3≠2 := by
    intro h
    apply n31
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,h]
  have mq : q%3=1 := by omega
  have classes : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
  rcases eq with eq|eq
  · left; refine ⟨?_,eq⟩
    have m := congrArg (·%3) eq
    change (q+1)%3=(2*p)%3 at m
    rw [Nat.add_mod,Nat.mul_mod,mq] at m
    rcases classes with r|r|r
    · norm_num [r] at m
    · exact r
    · norm_num [r] at m
  · right; refine ⟨?_,eq⟩
    have m := congrArg (·%3) eq
    change (q+1)%3=(4*p)%3 at m
    rw [Nat.add_mod,Nat.mul_mod,mq] at m
    rcases classes with r|r|r
    · norm_num [r] at m
    · norm_num [r] at m
    · exact r

set_option maxHeartbeats 500000 in
theorem simple_supplier {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hadm2 : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 →
        q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (hn3967 : ¬3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (two : 2≤S.card) (fermat : 65537^2 ∣ n) :
    ∃ p ∈ S, p≠65537 ∧ (p<150000 ∧ (p%3=1 ∨ p<50000)) ∧ ∃ q : ℕ, q.Prime ∧ n.factorization q=1 ∧
      ((p%3=1 ∧ q+1=2*p) ∨ (p%3=2 ∧ q+1=4*p)) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlt : q<2100) (hne : q≠2) : q ∈ P :=
    (hmem q).mpr ⟨hq,hne,hd,big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p+1) : p=19 :=
    unique 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs (p : ℕ) (hp : p ∈ P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    obtain ⟨prime,ne,d,_⟩ := (hmem p).mp hp
    have listed := small p prime d (lt_trans lt (by decide))
    clear * - listed ne lt
    omega
  have mF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have lower (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2622 ≤ p := by
    have floor := kernel_lower_bound hadm1 hadm2 p hp
    refine ⟨(hNS p hp).1,?_⟩
    clear * - two floor
    omega
  by_contra none
  have missing (p : ℕ) (mp : p∈S) (diff : p≠65537) (lt : (p<150000 ∧ (p%3=1 ∨ p<50000))) (q : ℕ) (mq : q∈P) :
      q+1≠2*p ∧ q+1≠4*p := by
    have qinfo := (hmem q).mp mq
    have sq : ¬q^2 ∣ n := fun d => qinfo.2.2.2 ((hS q).mpr ⟨qinfo.1,qinfo.2.1,d⟩)
    have exponent : n.factorization q=1 := by
      have low := qinfo.1.factorization_pos_of_dvd h.2.ne' qinfo.2.2.1
      have up := mt ((qinfo.1.pow_dvd_iff_le_factorization h.2.ne').mpr) sq
      clear * - low up
      omega
    have contradict (eq : q+1=2*p ∨ q+1=4*p) : False := by
      have big := (lower p mp).2
      have lq : 5<q := by clear * - big eq; omega
      have n3 : ¬3∣q := fun d => (by clear * - lq; omega : 3≠q) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) qinfo.1).mp d)
      have n31 : ¬3∣q+1 := fun d => lq.ne' (T3 q mq d)
      exact none ⟨p,mp,diff,lt,q,qinfo.1,exponent,supplier_residue eq n3 n31⟩
    exact ⟨fun e => contradict (Or.inl e),fun e => contradict (Or.inr e)⟩
  let c : ℚ := 4/3*(7866/7862)
  let w (u : ℕ) : ℚ := (if u=65537 then (7789/1000000000:ℚ) else if u.Prime ∧ (u<150000 ∧ (u%3=1 ∨ u<50000)) then (if u%3=1 then 4/(12*(u:ℚ)-4) else 2/(12*(u:ℚ)-2)) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))
  have need (B : Finset ℕ) (inc : B ⊆ S) :
      130/1000000 < c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-(∑ z ∈ B,(c/z-w z)) := by
    by_contra! bound
    have sb (U : Finset ℕ) (sm : ∀ u ∈ U, u≠0 ∧ u≠1 ∧ ∀ d : ℕ, d.Prime → d ∣ u → d ∈ S) :
        ∑ u ∈ U, w u ≤ 130/1000000 := (discounted_sum lower inc U sm).trans bound
    exact node_adjusted hP hNS missing hK hKr hKK1 hNb sb E (le_trans (by decide : 20≤48) h48) T3 T5 hs
      (mem 3 (by norm_num) h3 (by decide) (by decide)) m5 (mem 7 (by norm_num) h7 (by decide) (by decide))
      m19 (mem 31 (by norm_num) h31 (by decide) (by decide)) (mem 223 (by norm_num) h223 (by decide) (by decide))
      (mem 607 (by norm_num) h607 (by decide) (by decide)) (fun hp => hn3967 ((hmem 3967).mp hp).2.2.1)
  exact incompatible two mF hadm1 hadm2 lower need
end Feeder607

namespace Feeder607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
/-- Once the first simple supplier contributes exactly one copy of p,
the remaining odd components must contain a second, distinct supplier. -/
theorem second_source {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (odd : p≠2) (square : p^2 ∣ n)
    (outside : ¬p ∣ 2^padicValNat 2 n+1) (hq : q.Prime)
    (simple : n.factorization q=1) (shape : q+1=2*p ∨ q+1=4*p) :
    ∃ t ∈ n.primeFactors, t≠2 ∧ t≠p ∧ t≠q ∧ p ∣ t^n.factorization t+1 := by
  have qpos : 0<n.factorization q := by omega
  have qmem := Nat.mem_primeFactors.mpr ⟨hq,Nat.dvd_of_factorization_pos qpos.ne',h.2.ne'⟩
  let R := ∏ t ∈ n.primeFactors.erase q,(1+t^n.factorization t)
  have total : p^2 ∣ (1+q)*R := by
    have d : p^2 ∣ 2*n := square.trans (dvd_mul_left n 2)
    rw [←prod_eq_two_mul h,←Finset.mul_prod_erase _ _ qmem,simple,pow_one] at d
    exact d
  have split (k : ℕ) (eq : q+1=k*p) (cop : ¬p∣k) : p∣R := by
    have e : (1+q)*R=p*(k*R) := by rw [Nat.add_comm 1 q,eq]; ring
    rw [e,pow_two] at total
    exact (hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos total)).resolve_left cop
  have div : p∣R := by
    have n2 : ¬p∣2 := fun d => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
    rcases shape with eq|eq
    · exact split 2 eq n2
    · exact split 4 eq (fun d => n2 (hp.dvd_of_dvd_pow (show p∣2^2 from d)))
  obtain ⟨t,mt,dt⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp div
  obtain ⟨tq,mem⟩ := Finset.mem_erase.mp mt
  rw [Nat.add_comm] at dt
  have t2 : t≠2 := by
    intro equal
    subst t
    rw [Nat.factorization_def n Nat.prime_two] at dt
    exact outside dt
  have tp : t≠p := by
    intro equal
    subst t
    have e := hp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have pd : p∣p^n.factorization p := dvd_pow_self _ e.ne'
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right pd).mpr dt)
  exact ⟨t,mem,t2,tp,tq,dt⟩

end Feeder607

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R2

def H1 : Prop :=
  ∀ p : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    (∀ r ∈ S, r ≠ 65537 → r < 2000000 → ¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    p ∈ S → p ≠ 65537 → p < 150000 → p % 3 = 1 →
    (2*p-1).Prime → n.factorization (2*p-1)=1 →
    (∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ p ∧ t ≠ 2*p-1 ∧ p ∣ t^n.factorization t+1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ p : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    (∀ r ∈ S, r ≠ 65537 → r < 2000000 → ¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    p ∈ S → p ≠ 65537 → p < 50000 → p % 3 = 2 →
    (4*p-1).Prime → n.factorization (4*p-1)=1 →
    (∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ p ∧ t ≠ 4*p-1 ∧ p ∣ t^n.factorization t+1) → padicValNat 2 n ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.H2 := by
  classical
  intro one two
  obtain ⟨L1,L2,_,_,mem1,mem2⟩ := Feeder607.supplier_lists
  let A1 (p : ℕ) := Classical.choose (one p)
  let A2 (p : ℕ) := Classical.choose (two p)
  refine ⟨max (L1.toFinset.sup A1) (L2.toFinset.sup A2),?_⟩
  intro n h hsq S hs adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 small h607 h223 h3967
    h48 thick card limit phase fermat no3 no7 h80 _ absent
  obtain ⟨p,mp,ne,lt,q,pr,ex,res⟩ := Feeder607.simple_supplier h hs adm prod h3 h5 h7 h19
    h31 small h607 h223 h3967 h48 card fermat
  have mF : 65537 ∈ S := (hs _).mpr ⟨by norm_num,by decide,fermat⟩
  have floor := Feeder607.companion_floor mp ne mF card adm prod
  have info := (hs p).mp mp
  have outside := absent p mp ne (lt_trans lt.1 (by decide : 150000<2000000))
  have otherSource := Feeder607.second_source h info.1 info.2.1 info.2.2 outside pr ex (res.imp And.right And.right)
  rcases res with ⟨p1,q1⟩|⟨p2,q2⟩
  · have eq : 2*p-1=q := by rw [←q1,Nat.add_sub_cancel]
    have b := Classical.choose_spec (one p) n h hsq S hs adm prod h4 h3 h5 h7 h19 univ h16 h64 h31
      small h607 h223 h3967 h48 thick card limit phase fermat no3 no7 h80 absent mp ne lt.1 p1 (eq.symm ▸ pr) (eq.symm ▸ ex) (eq.symm ▸ otherSource)
    have in1 := mem1 p floor lt.1 ne p1 ((hs p).mp mp).1 (eq.symm ▸ pr)
    exact (b.trans (Finset.le_sup (f:=A1) (List.mem_toFinset.mpr in1))).trans (le_max_left _ _)
  · have eq : 4*p-1=q := by rw [←q2,Nat.add_sub_cancel]
    have low := lt.2.resolve_left (by clear * - p2; omega)
    have b := Classical.choose_spec (two p) n h hsq S hs adm prod h4 h3 h5 h7 h19 univ h16 h64 h31
      small h607 h223 h3967 h48 thick card limit phase fermat no3 no7 h80 absent mp ne low p2 (eq.symm ▸ pr) (eq.symm ▸ ex) (eq.symm ▸ otherSource)
    have in2 := mem2 p floor low ne p2 ((hs p).mp mp).1 (eq.symm ▸ pr)
    exact (b.trans (Finset.le_sup (f:=A2) (List.mem_toFinset.mpr in2))).trans (le_max_right _ _)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R2
