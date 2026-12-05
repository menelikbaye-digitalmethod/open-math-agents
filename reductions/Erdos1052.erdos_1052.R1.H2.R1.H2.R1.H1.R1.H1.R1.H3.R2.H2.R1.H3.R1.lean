import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
Separate a cardinality estimate for the set of repeated odd prime divisors
from an exponent bound with restricted binary divisors. The known off-seed
member of the kernel leaves at most six slots for binary divisors that are
two modulo three. Seven pairwise coprime factors in each of three binary
layers rule out the corresponding exponent classes.

The Mersenne path method is due to @sanchan. A written exact certificate for
the analytic child is in desk notes 229823, 229827 and 229841. The parent
multiple-supplier step is due to @Pixelstorm44.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1

/- Seven disjoint residue-two divisors obstruct a small repeated-prime kernel. -/
namespace NovemberThickFermat

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem seven_blocks : ∃ d : Fin 7 → ℕ,
    (∀ i, d i % 3=2 ∧ d i ∣ 2^4096+1) ∧
    ∀ i j, i≠j → Nat.Coprime (d i) (d j) := by
  rw [← Nat.one_shiftLeft]
  let xs : List ℕ := [114689,26017793,63766529,190274191361,1256132134125569,
    568630647535356955169033410940867804839360742060818433]
  let d (i : Fin 7) := (xs ++ [((1 <<< 4096)+1)/xs.prod])[i.val]?.getD 0
  exact ⟨d,by decide,by decide⟩

theorem seven_card {S : Finset ℕ} {r a c : ℕ}
    (blocks : ∃ d : Fin 7 → ℕ, (∀ i, d i%3=2 ∧ d i ∣ 2^c+1) ∧ ∀ i j, i≠j → Nat.Coprime (d i) (d j))
    (ha : a%(2*c)=c)
    (hr : r∈S) (hoff : ¬ r∣2^a+1)
    (hS : ∀ q : ℕ, q.Prime → q%3=2 → q ∣ 2^a+1 → q∈S) : 8≤S.card := by
  classical
  have hf : 2^c+1 ∣ 2^a+1 := by
    have he : a=c*(2*(a/(2*c))+1) := by
      calc
        a = a % (2*c) + (2*c)*(a/(2*c)) := (Nat.mod_add_div ..).symm
        _ = _ := by rw [ha]; ring
    have ho : Odd (2*(a/(2*c))+1) := ⟨a/(2*c),by ring⟩
    rw [he]
    simpa only [pow_mul, one_pow] using ho.nat_add_dvd_pow_add_pow (2^c) 1
  obtain ⟨d,hd,hcop⟩ := blocks
  have hex (i : Fin 7) := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 (d i) (hd i).1
  choose q hp hqd hres using hex
  have hseed (i : Fin 7) : q i ∣ 2^a+1 := (hqd i).trans ((hd i).2.trans hf)
  have hmap : Set.MapsTo q (Finset.univ : Finset (Fin 7)) (S.erase r) := by
    intro i _
    refine Finset.mem_erase.mpr ⟨?_,hS _ (hp i) (hres i) (hseed i)⟩
    rintro hi
    exact hoff (hi ▸ hseed i)
  have hinj : Function.Injective q := by
    intro i j h
    by_contra hij
    have he := Nat.dvd_gcd (hqd i) (h ▸ hqd j : q i ∣ d j)
    rw [(hcop i j hij).gcd_eq_one] at he
    exact (hp i).not_dvd_one he
  have hc := Finset.card_le_card_of_injOn q hmap hinj.injOn
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem hr] at hc
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7


theorem seed_mem {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (ha : 0 < padicValNat 2 n) (h4 : 4 ∣ padicValNat 2 n) :
    ∀ z : ℕ, z.Prime → z%3=2 → z ∣ 2^(padicValNat 2 n)+1 → z∈S := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ha
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 h hS h2
  obtain ⟨_,S5,S2,_,_,_,_,_⟩ := facts hP hK E
  have h5P : 5 ∈ P := (hmem 5).mpr ⟨by decide,by decide,h5, fun hm => by have := hbig 5 hm; omega⟩
  intro z hzp hz3 hzd
  by_contra hnot
  have hz2 : z ≠ 2 := by
    rintro rfl
    have hd : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 ha.ne'
    have := (Nat.dvd_add_right hd).mp hzd
    omega
  have hzP := S5 z hzp hz2 hnot hzd
  have heq := S2 3 Nat.prime_three (by decide) (fun hm => by have := hbig 3 hm; omega)
    z hzP 5 h5P (by omega : 3 ∣ z+1) (by decide)
  subst z
  obtain ⟨k,hk⟩ := h4
  rw [hk,pow_mul] at hzd
  have hm : (2^4)^k ≡ 1 [MOD 5] :=
    ((show 2^4 ≡ 1 [MOD 5] by decide).pow k).trans (by rw [one_pow])
  change (2^4)^k % 5 = 1 at hm
  omega

theorem seed_card {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hbig : ∀ z ∈ S, 128 ≤ z)
    (h5 : 5 ∣ n) (ha : 0 < padicValNat 2 n) (h4 : 4 ∣ padicValNat 2 n)
    (hr : r∈S) (hoff : ¬r ∣ 2^(padicValNat 2 n)+1) (hcard : S.card≤7) :
    (((2^(padicValNat 2 n)+1).primeFactors).filter (fun q => q%3=2)).card ≤ 6 := by
  have hsub : ((2^(padicValNat 2 n)+1).primeFactors.filter (fun q => q%3=2)) ⊆ S.erase r := by
    intro q hq
    obtain ⟨hf,h3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hf
    exact Finset.mem_erase.mpr ⟨fun he => hoff (he ▸ hd),seed_mem hn hS hbig h5 ha h4 q hp h3 hd⟩
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hr] at hh
  omega

theorem omit12 {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hbig : ∀ z ∈ S, 128 ≤ z)
    (h5 : 5 ∣ n) (hr : r∈S) (hoff : ¬r ∣ 2^(padicValNat 2 n)+1) (hcard : S.card≤7) :
    padicValNat 2 n % 8192 ≠ 4096 := by
  intro ha
  have h8 := seven_card seven_blocks ha hr hoff (seed_mem h hS hbig h5 (by omega) (by omega))
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem blocks_12400 : ∃ d : Fin 7 → ℕ,
    (∀ i, d i % 3=2 ∧ d i ∣ 2^12400+1) ∧
    ∀ i j, i≠j → Nat.Coprime (d i) (d j) := by
  rw [← Nat.one_shiftLeft]
  let b1 : ℕ := ((1 <<< (16*1))+1)
  let b5 : ℕ := ((1 <<< (16*5))+1)/(b1)
  let b25 : ℕ := ((1 <<< (16*25))+1)/(b1*b5)
  let b31 : ℕ := ((1 <<< (16*31))+1)/(b1)
  let b155 : ℕ := ((1 <<< (16*155))+1)/(b1*b5*b31)
  let b775 : ℕ := ((1 <<< (16*775))+1)/(b1*b5*b25*b31*b155)
  let xs : List ℕ := [19841,b155/19841,251969,b31/251969,3174401,b775/3174401]
  let d (i : Fin 7) := (xs ++ [((1 <<< 12400)+1)/xs.prod])[i.val]?.getD 0
  exact ⟨d,by decide,by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem blocks_24640 : ∃ d : Fin 7 → ℕ,
    (∀ i, d i%3=2 ∧ d i ∣ 2^24640+1) ∧ ∀ i j, i≠j → Nat.Coprime (d i) (d j) := by
  rw [← Nat.one_shiftLeft]
  let b1 : ℕ := ((1 <<< (64*1))+1)
  let b5 : ℕ := ((1 <<< (64*5))+1)/(b1)
  let b7 : ℕ := ((1 <<< (64*7))+1)/(b1)
  let b11 : ℕ := ((1 <<< (64*11))+1)/(b1)
  let b55 : ℕ := ((1 <<< (64*55))+1)/(b1*b5*b11)
  let b77 : ℕ := ((1 <<< (64*77))+1)/(b1*b7*b11)
  let xs : List ℕ := [14081,b55/14081,98561,b77/98561,286721,b5/286721]
  let d (i : Fin 7) := (xs ++ [((1 <<< 24640)+1)/xs.prod])[i.val]?.getD 0
  exact ⟨d,by decide,by decide⟩

theorem omit_two {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hbig : ∀ z ∈ S, 128 ≤ z)
    (h5 : 5 ∣ n) (hr : r∈S) (hoff : ¬r ∣ 2^(padicValNat 2 n)+1) (hcard : S.card≤7) :
    padicValNat 2 n % 24800 ≠ 12400 ∧ padicValNat 2 n % 49280 ≠ 24640 := by
  constructor <;> intro ha
  · have hh:=seven_card blocks_12400 ha hr hoff (seed_mem h hS hbig h5 (by omega) (by omega))
    omega
  · have hh:=seven_card blocks_24640 ha hr hoff (seed_mem h hS hbig h5 (by omega) (by omega))
    omega

end NovemberThickFermat

/-- The analytic estimate on the repeated odd prime divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n → S.card ≤ 20 → S.card ≤ 7

/-- The exponent bound after the binary divisor count and three congruence exclusions. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 7 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (2 ≤ D.card ∧ D.card ≤ n.factorization r ∧ (∀ p ∈ D, ¬ r ∣ n.factorization p) ∧
      n.factorization r = ∑ p ∈ D, padicValNat r (p^(r-1)-1)) → let a := padicValNat 2 n
    ((2^a+1).primeFactors.filter (fun q => q%3=2)).card ≤ 6 →
    a%8192 ≠ 4096 → a%24800 ≠ 12400 → a%49280 ≠ 24640 → a ≤ A

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro analytic residual r hrlt
  obtain ⟨A,hA⟩ := residual r hrlt
  refine ⟨A,?_⟩
  intro n hn hsq S hS hfloor hfat h4 h3 h5 h7 h19 hsup h16 h64 h31 hsmall h223 h991 h1783 h48 hthick h20 hr hoff D hD
  have hcard := analytic n hn S hS hfloor hfat h3 h5 h7 h19 h31 hsmall h223 h991 h1783 h48 h20
  have hbig (z) (hz : z ∈ S) : 128 ≤ z := (hfloor z hz).1
  have hseed := NovemberThickFermat.seed_card hn hS hbig h5 (lt_of_lt_of_le (by decide : 0 < 48) h48) h4 hr hoff hcard
  have first := NovemberThickFermat.omit12 hn hS hbig h5 hr hoff hcard
  obtain ⟨second,third⟩ := NovemberThickFermat.omit_two hn hS hbig h5 hr hoff hcard
  exact hA n hn hsq S hS hfloor hfat h4 h3 h5 h7 h19 hsup h16 h64 h31 hsmall h223 h991 h1783 h48 hthick hcard hr hoff hD hseed first second third

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1
