import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R2

/-!
In this branch 13 divides the sum 1 + 5^e. The prime 13 appears only once in n,
so it cannot also divide the successor of a simple prime of n. For odd binary
exponents at least 13, the finite Graham weight estimate below forces 103 to
divide n. Its successor is 104 = 8 · 13, giving the contradiction.

The single-source and path-weight lemmas come from the merged ancestor reductions
of Erdős 1052. The proof uses the geometric estimate credited below.
-/

namespace OddFiveStructure

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

lemma odd_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) :
    let P := (n.primeFactors.erase 2).erase 5
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 5 ∉ P ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 5 ^ n.factorization 5) * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 5 ^ n.factorization 5 * ∏ p ∈ P, p := by
  have hsupp : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 5 := by
    ext p
    simp [and_comm]
  simpa only [hsupp] using setup hn hs

lemma three_budget {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
       2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ha : Odd a) : 3 ∈ P ∧ (∀ p ∈ P, ¬ 3 ∣ p + 1) ∧
      ∀ p ∈ P, p ≠ 3 → p % 3 = 1 := by
  obtain ⟨_, mem, _, exclusive, _, _, _, _⟩ := facts hP (hK5 e) E
  have h3 := three_dvd_two_pow_add_one (Nat.odd_iff.mp ha)
  have hstop := exclusive 3 Nat.prime_three (by decide) (by decide) h3
  refine ⟨mem 3 Nat.prime_three (by decide) (by decide) h3, hstop, ?_⟩
  intro p hp hp3
  have h0 : ¬ 3 ∣ p := fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd).symm
  have h2 := hstop p hp
  omega

lemma root_shape {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 1)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) :
    ∃ i j : ℕ, 0 < i ∧ Odd (i + j) ∧ q + 1 = 2 ^ i * 5 ^ j := by
  let i := (q + 1).factorization 2
  let j := (q + 1).factorization 5
  have hqodd := hq.eq_two_or_odd.resolve_left hq2
  have hi : 0 < i := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have hsub : (q + 1).primeFactors ⊆ ({2, 5} : Finset ℕ) := by
    intro c hc
    by_cases hc2 : c = 2
    · simp [hc2]
    · have hc5 := hs c (Nat.prime_of_mem_primeFactors hc) hc2 (Nat.dvd_of_mem_primeFactors hc)
      simp [hc5]
  have heq : q + 1 = 2 ^ i * 5 ^ j := by
    calc
      q + 1 = ∏ c ∈ (q + 1).primeFactors, c ^ (q + 1).factorization c :=
        Nat.prod_primeFactors_pow_factorization (by omega)
      _ = ∏ c ∈ ({2, 5} : Finset ℕ), c ^ (q + 1).factorization c := by
        apply Finset.prod_subset hsub
        intro c _ hc
        have hz : (q + 1).factorization c = 0 := Finsupp.notMem_support_iff.mp hc
        simp [hz]
      _ = 2 ^ i * 5 ^ j := by simp [i, j]
  refine ⟨i, j, hi, ?_, heq⟩
  by_contra h
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
  have hsum : i + j = 2 * k := by omega
  have hmod : Nat.ModEq 3 (q + 1) 1 := calc
    q + 1 ≡ 2 ^ i * 5 ^ j [MOD 3] := by rw [heq]
    _ ≡ 2 ^ i * 2 ^ j [MOD 3] := ((show Nat.ModEq 3 5 2 by decide).pow j).mul_left _
    _ ≡ (2 ^ 2) ^ k [MOD 3] := by rw [← pow_add, hsum, pow_mul]
    _ ≡ 1 [MOD 3] := by simpa using (show Nat.ModEq 3 (2 ^ 2) 1 by decide).pow k
  change (q + 1) % 3 = 1 % 3 at hmod
  omega

end OddFiveStructure

-- Adapted from the geometric strip estimate and finite table of @Pixelstorm44
-- in the merged sibling reduction ending H3.R1.H2.R1.H2.R3.
namespace OMA.GrahamTailLarge

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open Finset

theorem smoothStrip {L : Finset ℕ} {v J : ℕ} (hJ : 4 ≤ v * 5^J)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ J ≤ j ∧ q+1 = 2^k * (v * 5^j)) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((v : ℚ)*5^J) / ((v : ℚ)*5^J-3) := by
  classical
  choose! K I spec using form
  have big (q) (hq : q ∈ L) : 4 ≤ v * 5 ^ I q :=
    hJ.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by decide) (spec q hq).2.1))
  rw [← Finset.prod_fiberwise_of_maps_to (g := I) (t := L.image I)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have fiber (j) (hj : j ∈ L.image I) :
      ∏ q ∈ L.filter (fun q => I q = j), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((v : ℚ)*5^j) / ((v : ℚ)*5^j-2) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    have est := fiber_bound (u := v * 5^I q) (by have := big q hq; omega)
      (L.filter (fun p => I p = I q)) (fun p hp => by
        obtain ⟨hpL,he⟩ := Finset.mem_filter.mp hp
        exact ⟨K p,(spec p hpL).1, he ▸ (spec p hpL).2.2⟩)
    simpa using est
  apply (Finset.prod_le_prod (fun j hj => Finset.prod_nonneg fun q hq => ?_) fiber).trans
  · have hg := geom_bound (z := 5) (c := 2) (v := v) (by decide) _ (L.image I) J rfl hJ
      (fun j hj => by obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj; exact (spec q hq).2.1)
    norm_num at hg ⊢
    exact hg
  · have hqL := (Finset.mem_filter.mp hq).1
    have h1 := spec q hqL
    have h2 := big q hqL
    have h3 : 1 ≤ 2^K q := Nat.one_le_pow _ _ (by decide)
    have h4 := Nat.mul_le_mul_right (v*5^I q) h3
    exact B_nonneg (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem smallSmooth {q k j : ℕ} (hq : q.Prime) (_h5 : q ≠ 5) (_hk : 1 ≤ k)
    (hk' : k ≤ 13) (hj : j < 7) (he : q+1 = 2^k*5^j) : q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ) := by
  let listed : List ℕ := [3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999]
  let witnesses : List ℕ := [2,3,7,11,17,19,23,29,31,79,263,719,2411,7937]
  have cert : ∀ k : Fin 14, ∀ j : Fin 7,
      let p := 2^k.val*5^j.val-1
      p ∈ listed ∨ p ≤ 1 ∨ witnesses.any (fun r => 1 < r && r < p && p % r == 0) := by
    decide +kernel
  have eq : 2^k*5^j-1 = q := by omega
  have h := cert ⟨k,by omega⟩ ⟨j,hj⟩
  change 2^k*5^j-1 ∈ listed ∨ _ at h
  simp only [eq] at h
  rcases h with h|h|h
  · simpa only [listed, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using h
  · have := hq.two_le; omega
  · obtain ⟨r,_,hr⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hr.2) with h | h <;> omega

theorem headTail {P L : Finset ℕ} (hLP : L ⊆ P)
    (hp : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q+1 = 2^k * 5^j)
    (β : ℕ → ℚ) (hb : ∀ q ∈ L, 1 ≤ β q ∧ β q ≤ (((q : ℚ) + 1) / ((q : ℚ) - 1)))
    (hall : ∀ q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ), 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ).filter (· ∈ P), β q) * (8192/8189) * (78125/78122) := by
  classical
  choose! K I spec using form
  let A := L.filter (fun q => I q < 7)
  let B := A.filter (fun q => K q ≤ 13)
  have bh : B ⊆ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ).filter (· ∈ P) := by
    intro q hq
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp (show q ∈ A.filter _ from hq)
    obtain ⟨hl,hj⟩ := Finset.mem_filter.mp (show q ∈ L.filter _ from ha)
    exact Finset.mem_filter.mpr ⟨smallSmooth (hp q hl).1 (hp q hl).2.2
      (spec q hl).1 hk hj (spec q hl).2,(hLP hl)⟩
  have bEst := Finset.prod_le_prod_of_subset_of_one_le (f := β) bh
    (fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp (bh hq)).1))
    (fun q hq _ => hall q (Finset.mem_filter.mp hq).1)
  have est {T : Finset ℕ} (hT : T ⊆ L) : ∏ q ∈ T, β q ≤ ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_le_prod (fun q hq => (zero_le_one.trans (hb q (hT hq)).1)) (fun q hq => (hb q (hT hq)).2)
  have stripK : ∏ q ∈ A.filter (fun q => ¬ K q ≤ 13), β q ≤ 8192/8189 := by
    apply (est ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
    have h := smoothStrip (L := A.filter (fun q => ¬ K q ≤ 13)) (v:=8192) (J:=0) (by decide)
      (fun q hq => by
        obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hq
        have hl := (Finset.mem_filter.mp (show q ∈ L.filter _ from ha)).1
        refine ⟨K q-13,I q,by omega,Nat.zero_le _,?_⟩
        rw [(spec q hl).2]
        have ek : K q = (K q - 13) + 13 := by omega
        conv_lhs => rw [ek, pow_add]
        ring)
    norm_num at h ⊢
    exact h
  have stripJ : ∏ q ∈ L.filter (fun q => ¬ I q < 7), β q ≤ 78125/78122 := by
    apply (est (Finset.filter_subset _ _)).trans
    have h := smoothStrip (L := L.filter (fun q => ¬ I q < 7)) (v:=1) (J:=7) (by decide)
      (fun q hq => by
        obtain ⟨hl,hj⟩ := Finset.mem_filter.mp hq
        exact ⟨K q,I q,(spec q hl).1,by omega,by simpa using (spec q hl).2⟩)
    norm_num at h ⊢
    exact h
  have nn {T : Finset ℕ} (hT : T ⊆ L) : 0 ≤ ∏ q ∈ T, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hb q (hT hq)).1
  have headnn : 0 ≤ ∏ q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ).filter (· ∈ P), β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp hq).1)
  have s1 := Finset.prod_filter_mul_prod_filter_not L (fun q => I q < 7) β
  have s2 := Finset.prod_filter_mul_prod_filter_not A (fun q => K q ≤ 13) β
  change (∏ q ∈ B, β q) * _ = ∏ q ∈ A, β q at s2
  change (∏ q ∈ A, β q) * _ = _ at s1
  rw [← s1, ← s2]
  exact mul_le_mul (mul_le_mul bEst stripK (nn ((Finset.filter_subset _ _).trans
    (Finset.filter_subset _ _))) headnn) stripJ (nn (Finset.filter_subset _ _)) (by positivity)

end OMA.GrahamTailLarge

namespace OMA.OddFive

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B B_anti two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem force103 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : 6 ≤ n.factorization 5) (ha : 12 ≤ padicValNat 2 n)
    (ho : Odd (padicValNat 2 n)) : 103 ∣ n := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).erase 5
  obtain ⟨hP, h5, E⟩ := OddFiveStructure.odd_balance hn hs
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  change 5 ∉ P at h5
  change (2^a + 1) * (1 + 5^e) * ∏ p ∈ P, (p+1) =
    2^(a+1) * 5^e * ∏ p ∈ P, p at E
  obtain ⟨_, stop, residues⟩ := OddFiveStructure.three_budget hP E ho
  let R : List ℕ := [3,7,13,19,31,37,61,73,79,103,127,157,181,199,313,397,487,499,631,739,823,853,997,1021,1249,1279,1447,1459,1777,1993,1999,2503,2539,2557,2917,4999,5023,5077,5113,5119,6823,6907]
  let A : Finset ℕ := {3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999}
  let T : List ℕ := [103]
  let W := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  let u := fun q : ℕ => 1+1/(q:ℚ)
  let table : List (ℕ × ℚ) := [(3,4/3),(7,1244347/1000000),(13,1088803/1000000),(19,548617/500000),(31,32861/31250),(37,260593/250000),(61,1018691/1000000),(73,1014941/1000000),(79,255719/250000),(103,1011031/1000000),(127,252131/250000),(157,101009/100000),(181,251563/250000),(199,12599/12500),(313,1003697/1000000),(397,3134/3125),(487,50113/50000),(499,501793/500000),(823,1001309/1000000),(853,1001357/1000000),(997,500789/500000),(1021,40049/40000),(1249,1000881/1000000),(1279,50071/50000),(1447,1000723/1000000),(1459,200209/200000),(1777,250161/250000),(1993,500287/500000),(1999,500313/500000),(2503,2001/2000),(2539,1000607/1000000),(2557,1000637/1000000),(2917,1000359/1000000),(4999,1000211/1000000),(5077,1000213/1000000),(5113,200049/200000),(5119,500103/500000),(6823,125023/125000)]
  let alterations (x : ℕ) : List (ℕ × ℚ) := if x = 103 then [(7,19351/15625),(13,135457/125000),(103,52/51),(823,412/411)] else []
  let val (x q : ℕ) := if q ∈ R then ((alterations x ++ table).lookup q).getD (W q) else W q
  let caps : List (ℕ × ℕ) := [(3,2),(7,8),(13,20),(19,8),(31,8),(37,8),(61,20),(73,26),(79,8),(103,20),(127,26),(157,8),(181,20),(199,8),(313,14),(397,20),(487,26),(499,8),(823,32),(853,14),(997,8),(1021,14),(1249,26),(1279,8),(1447,50),(1459,8),(1777,20),(1993,20),(1999,14),(2503,14),(2539,8),(2557,8),(2917,50),(4999,44),(5077,32),(5113,14),(5119,44),(6823,14)]
  let updates (x : ℕ) : List (ℕ × ℕ) := if x = 103 then [(13,26),(103,2),(823,2)] else []
  let cap (x q : ℕ) := ((updates x ++ caps).lookup q).getD 2
  let witnesses : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,59,97,107,109,149,227,269,347]
  have checkedRows : ∀ x ∈ T, ∀ q ∈ R, u q ≤ val x q ∧ val x q ≤ W q := by decide +kernel
  have checkedLimits : ∀ x ∈ T, ∀ q ∈ R, 2 ≤ cap x q ∧ cap x q ≤ 51 := by decide +kernel
  have checkedEdges : ∀ x ∈ T, ∀ q ∈ R, q ≠ 3 →
      u q * W (cap x q*q-1) ≤ val x q ∧
      ∀ i : Fin 9, 6*i.val+2 < cap x q →
        let p := q*(6*i.val+2)-1
        p = x ∨ u q * val x p ≤ val x q ∨
          witnesses.any (fun d => 1 < d && d < p && p % d == 0) := by decide +kernel
  have checkedHall : ∀ x ∈ T, ∀ q ∈ A, 1 ≤ val x q := by decide +kernel
  have checkedBound : ∀ x ∈ T,
    ((8193/8192)*(15626/15625):ℚ) *
    (((∏ q ∈ A, val x q)*(8192/8189))*(78125/78122)) < 2 := by decide +kernel
  have force (x : ℕ) (xt : x ∈ T) : x ∣ n := by
    by_contra missing
    let b := val x
    have rows := checkedRows x xt
    have limits := checkedLimits x xt
    have edges := checkedEdges x xt
    have hall := checkedHall x xt
    have weights {q : ℕ} (hq : 2 ≤ q) : u q ≤ b q ∧ b q ≤ W q := by
      by_cases h : q ∈ R
      · exact rows q h
      · simpa only [b, val, if_neg h] using And.intro (one_add_le_B hq) (le_refl (W q))
    have edge {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
        (hne : b c ≠ W c) : u c * b p ≤ b c := by
      have inc : c ∈ R := by by_contra h; exact hne (by simp [b,val,h])
      have nc : c ≠ 3 := fun h => stop p hp (h ▸ hd)
      have cp := (hP c hc).1
      have pp := (hP p hp).1
      have dbl := two_mul_le cp (hP c hc).2 pp (hP p hp).2 hd
      have np : p ≠ 3 := by intro h; have := cp.two_le; have := (hP c hc).2; omega
      obtain ⟨k,hk⟩ := hd
      have u0 : 0 ≤ u c := by dsimp [u]; positivity
      have hcap := limits c inc
      by_cases high : cap x c ≤ k
      · have big : cap x c*c-1 ≤ p := by
          have := Nat.mul_le_mul_left c high
          rw [Nat.mul_comm (cap x c) c]
          omega
        have hcc : 2 ≤ cap x c*c-1 := by
          have step := Nat.mul_le_mul (show 2 ≤ cap x c from hcap.1) cp.two_le
          omega
        have hw := (weights pp.two_le).2.trans (B_anti hcc big)
        exact (mul_le_mul_of_nonneg_left hw u0).trans (edges c inc nc).1
      · have k2 : 2 ≤ k := by
          by_contra! small
          have := Nat.mul_le_mul_left c (show k ≤ 1 by omega)
          simp only [Nat.mul_one] at this
          have := cp.two_le
          omega
        have eq : c*k-1=p := by omega
        have q2 := (hP c hc).1.odd_of_ne_two (hP c hc).2
        have p2 := (hP p hp).1.odd_of_ne_two (hP p hp).2
        have hpar := congrArg (fun z : ℕ => z%2) hk
        have hmod := congrArg (fun z : ℕ => z%3) hk
        change (p+1)%2=(c*k)%2 at hpar
        change (p+1)%3=(c*k)%3 at hmod
        rw [Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp p2, Nat.odd_iff.mp q2] at hpar
        rw [Nat.add_mod, Nat.mul_mod, residues p hp np, residues c hc nc] at hmod
        simp at hpar hmod
        have ik : k = 6*((k-2)/6)+2 := by omega
        let i : Fin 9 := ⟨(k-2)/6, by omega⟩
        have ie : 6*i.val+2=k := ik.symm
        have ed := (edges c inc nc).2 i (by rw [ie]; omega)
        simp only [ie, eq] at ed
        rcases ed with hit | done_edge | witness
        · exact False.elim (missing (hit ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))))
        · exact done_edge
        · obtain ⟨d,_,hd⟩ := List.any_eq_true.mp witness
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hd
          rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero hd.2) with h | h <;> omega
    obtain ⟨L,hLP,leaves,hmain⟩ := master_gen hP (hK5 e) (by positivity) E b
      (fun p hp => weights (hP p hp).1.two_le)
      (fun p hp c hc hd _ hne => edge hp hc hd hne)
    have shape (q : ℕ) (hq : q ∈ L) : ∃ i j : ℕ, 1 ≤ i ∧ q+1 = 2^i*5^j := by
      have hp := hP q (hLP hq)
      by_cases h : q = 3
      · exact ⟨2,0,by decide,by norm_num [h]⟩
      · obtain ⟨i,j,hi,_,hij⟩ := OddFiveStructure.root_shape hp.1 hp.2 (residues q (hLP hq) h)
          (fun c hc hc2 hd => Finset.mem_singleton.mp (leaves q hq c hc hc2 hd))
        exact ⟨i,j,hi,hij⟩
    have b1 {q : ℕ} (hq : q ∈ P) : 1 ≤ b q :=
      (show 1 ≤ u q from le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(q:ℚ))).trans (weights (hP q hq).1.two_le).1
    have bound := GrahamTailLarge.headTail hLP
      (fun q h => ⟨(hP q (hLP h)).1,(hP q (hLP h)).2,fun heq => h5 (heq ▸ hLP h)⟩)
      shape b (fun q h => ⟨b1 (hLP h),(weights (hP q (hLP h)).1.two_le).2⟩) hall
    have two : 1+1/(2:ℚ)^a ≤ 8193/8192 := by
      have lim : (8192:ℚ) ≤ 2^a := pow_le_pow_right₀ (a:=(2:ℚ)) (by norm_num) (show 13 ≤ a by have := Nat.odd_iff.mp ho; change 12 ≤ a at ha; omega)
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<8192) lim]
    have five : ((1+5^e : ℕ) : ℚ) / ((5^e : ℕ) : ℚ) ≤ 15626/15625 := by
      have lim := Nat.pow_le_pow_right (by decide : 0<5) (show 6 ≤ e from he)
      have lim' : (15625:ℚ) ≤ (5^e : ℕ) := by exact_mod_cast (show 15625 ≤ 5^e by norm_num at lim; omega)
      push_cast at lim' ⊢
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have nn : 0 ≤ ∏ q ∈ L, b q := Finset.prod_nonneg fun q h => zero_le_one.trans (b1 (hLP h))
    have need := hmain.trans (mul_le_mul (mul_le_mul two five (by positivity) (by norm_num))
      bound nn (by norm_num))

    have drop : ∏ q ∈ A.filter (· ∈ P), b q ≤ ∏ q ∈ A, b q :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
        (fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp hq).1))
        (fun q hq _ => hall q hq)
    change 2 ≤ ((8193/8192)*(15626/15625):ℚ)*
      (((∏ q ∈ A.filter (· ∈ P), b q)*(8192/8189))*(78125/78122)) at need
    have fail := checkedBound x xt
    change ((8193/8192)*(15626/15625):ℚ)*
      (((∏ q ∈ A, b q)*(8192/8189))*(78125/78122)) < 2 at fail
    linarith
  exact force 103 (by decide)

end OMA.OddFive

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R2.H1 := by
  refine ⟨11, ?_⟩
  intro n hn hs he _ _ _ _ _ _ he4 _ _ _ ha _
  by_contra! hlarge
  have h103 := OMA.OddFive.force103 hn hs (by omega) hlarge ha
  have hp : 103 ∈ (n.primeFactors.erase 2).erase 5 := by
    apply Finset.mem_erase.mpr
    refine ⟨by decide, Finset.mem_erase.mpr ⟨by decide, ?_⟩⟩
    exact Nat.mem_primeFactors.mpr ⟨by norm_num, h103, hn.2.ne'⟩
  obtain ⟨hP, _, E⟩ := OddFiveStructure.odd_balance hn hs
  have hcore : 13 ∣ 1 + 5 ^ n.factorization 5 :=
    (by decide : 13 ∣ 1 + 5 ^ 2).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
        (z := 5) (e0 := 2) he4)
  obtain ⟨_, _, _, _, _, _, _, hsingle⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 (n.factorization 5)) E
  exact hsingle 13 (by decide) (by decide) (by decide) hcore 103 hp (by decide)
