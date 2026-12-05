import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
For an odd binary exponent a, each prime factor with residue two modulo three,
counted with multiplicity, supplies a distinct prime divisor of the binary
seed. These witnesses and the fixed shifts at 5 and 41 charge the same three-adic
budget. Thus only the sizes of the bad primes and the prime powers with residue-one
base require new bounds. The former are detected by least factors of the alternating
quotient at prime index. No bound on the size of the ternary cofactor is used.

Credit for the general ledger: our event notes 207659, 207661, 207663, 207664.
The parent gives the odd-exponent exclusion for 5.
-/
-- uses note #207659
-- uses note #207661
-- uses note #207663
-- uses note #207664
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

-- Only the full prime powers with residue-one base are bounded here.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 2 = 1 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 7 ∣ n → 41 ∣ n → ¬ 13 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 5 ∣ q+1 ∧ ¬ 25 ∣ q+1) →
    ∀ p ∈ (padicValNat 2 n).primeFactors, p % 3 = 1 →
      p ^ (padicValNat 2 n).factorization p ≤ A

-- For each residue-two index that occurs, find a small divisor of its own
-- alternating quotient. The full binary exponent may contain other indices.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 2 = 1 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 7 ∣ n → 41 ∣ n → ¬ 13 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 5 ∣ q+1 ∧ ¬ 25 ∣ q+1) →
    ∀ p ∈ (padicValNat 2 n).primeFactors, p % 3 = 2 →
      ((2^p+1)/3).minFac ≤ A

theorem quotient_residue {x k : ℕ} (ho : Odd k) (hx : 3∣x+1) :
    (x^k+1)/(x+1) ≡ k [MOD 3] := by
  let z := (x^k+1)/(x+1)
  have hdiv : x+1 ∣ x^k+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  have he : (x+1)*z = x^k+1 := Nat.mul_div_cancel' hdiv
  have hgeom := geom_sum_mul (-(x:ℤ)) k
  rw [ho.neg_pow] at hgeom
  have he' : ((x:ℤ)+1)*(z:ℤ) = (x:ℤ)^k+1 := by exact_mod_cast he
  have heq : ((∑ i ∈ Finset.range k, (-(x:ℤ))^i) - (z:ℤ))*((x:ℤ)+1) = 0 := by
    linear_combination -hgeom - he'
  have hsum := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (by positivity))
  have hsum' := congrArg (Int.castRingHom (ZMod 3)) hsum
  simp only [map_sum,map_pow,map_neg,Int.coe_castRingHom,Int.cast_natCast] at hsum'
  have hx' := (ZMod.natCast_eq_zero_iff _ _).mpr hx
  push_cast at hx'
  have hy : -(x : ZMod 3)=1 := by linear_combination -hx'
  change z ≡ k [MOD 3]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [hy] using hsum'.symm



theorem witnesses (L : List ℕ) (ho : Odd L.prod)
    (hsq : ∀ p, p.Prime → p%3=2 → ¬p*p ∣ 2^L.prod+1) :
    ∃ T : Finset ℕ, T.card=(L.filter (fun p => p%3=2)).length ∧ ∀ p∈T, p.Prime ∧ p%3=2 ∧ p ∣ 2^L.prod+1 := by
  classical
  induction L with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons k L ih =>
    rw [List.prod_cons] at *
    obtain ⟨hk,hL⟩ := Nat.odd_mul.mp ho
    let x := 2^L.prod
    have he : 2^(k*L.prod) = x^k := by rw [Nat.mul_comm,pow_mul]
    have hd : x+1 ∣ x^k+1 := by simpa using hk.nat_add_dvd_pow_add_pow x 1
    obtain ⟨T,hcard,hT⟩ := ih hL (fun p hp hmod hd' => hsq p hp hmod (he ▸ hd'.trans hd))
    have hTall : ∀ p∈T, p.Prime ∧ p%3=2 ∧ p ∣ 2^(k*L.prod)+1 := by
      intro p hp
      exact ⟨(hT p hp).1,(hT p hp).2.1,he ▸ (hT p hp).2.2.trans hd⟩
    by_cases hbad : k%3=2
    · have hmod := quotient_residue hk (three_dvd_two_pow_add_one (Nat.odd_iff.mp hL))
      change ((x^k+1)/(x+1))%3 = k%3 at hmod
      obtain ⟨p,hp,hpd,hp3⟩ := exists_prime_mod3 _ (hmod.trans hbad)
      have hsplit := Nat.mul_div_cancel' hd
      have hnew : p∉T := by
        intro hpm
        apply hsq p hp hp3
        rw [he,← hsplit]
        exact mul_dvd_mul (hT p hpm).2.2 hpd
      refine ⟨insert p T,by simp [hbad,hnew,hcard] at *,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact ⟨hp,hp3,he ▸ hpd.trans (Nat.div_dvd_of_dvd hd)⟩
      · exact hTall q hq
    · exact ⟨T,by simpa [hbad] using hcard,hTall⟩

theorem odd_seed_lift {a p z : ℕ} (hp : p.Prime) (hpo : Odd p) (hs : p ∣ z^a+1) :
    a.factorization p + 1 ≤ (z^a+1).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  let e := a.factorization p
  let b := ordCompl[p] a
  let x := z^b
  have hba : b*p^e = a := by rw [Nat.mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self a p
  have hs' : p ∣ x^(p^e)+1 := by simpa only [x,← pow_mul,hba] using hs
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hs'
  push_cast at hcast
  rw [ZMod.pow_card_pow] at hcast
  have hbase : p ∣ x+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hcast)
  have hn : ¬p ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hbase)
  have hval := padicValNat.pow_add_pow hpo hbase hn (show Odd (p^e) from hpo.pow)
  simp only [one_pow] at hval
  rw [← Nat.factorization_def _ hp,← Nat.factorization_def _ hp,
    ← Nat.factorization_def _ hp,hp.factorization_pow,Finsupp.single_eq_same] at hval
  have hlow := hp.factorization_pos_of_dvd (by positivity : x+1≠0) hbase
  have hpow : x^(p^e) = z^a := by rw [← hba,pow_mul]
  rw [hpow] at hval
  change e+1 ≤ _
  omega

theorem ledger {m e j : ℕ} {P X : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hm : m % 2 = 1) (hXP : X ⊆ P) (havoid : ∀ p∈X, ¬p∣2^m+1)
    (hx : 3^j ∣ ∏ p∈X,(p+1)) :
    m.factorization 3 + (m.primeFactorsList.filter (fun p => p%3=2)).length + j + 1 ≤ e := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hm0 : m≠0 := by omega
  have hprod := Nat.prod_primeFactorsList hm0
  have seedOdd : Odd (2^m+1) := ((even_two : Even (2:ℕ)).pow_of_ne_zero hm0).add_one
  have hsq : ∀ p, p.Prime → p%3=2 → ¬p*p ∣ 2^m+1 := by
    intro p hp hp3 hd
    have hpd := (dvd_mul_right p p).trans hd
    have hp2 := seedOdd.ne_two_of_dvd_nat hpd
    exact S_sq hP hK E hp hp2 (hnz (by omega)) ((hd.mul_right _).mul_right _)
  obtain ⟨T,hcard,hT⟩ := witnesses m.primeFactorsList
    (by rw [hprod]; exact Nat.odd_iff.mpr hm) (by rw [hprod]; exact hsq)
  rw [hprod] at hT
  have hTP : T ⊆ P := by
    intro p hp
    have H := hT p hp
    exact S2 p H.1 (seedOdd.ne_two_of_dvd_nat H.2.2) (hnz (by have := H.2.1; omega)) H.2.2
  have hdis : Disjoint T X := by
    rw [Finset.disjoint_left]
    exact fun p hp hX => havoid p hX (hT p hp).2.2
  have ht : 3^T.card ∣ ∏ p∈T,(p+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by have := (hT p hp).2.1; omega)
  have hs := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : 2^m+1≠0)).mpr
    (odd_seed_lift Nat.prime_three (by decide) (three_dvd_two_pow_add_one hm))
  have hf := mul_dvd_mul hs (mul_dvd_mul ht hx)
  rw [← Finset.prod_union hdis,← pow_add,← pow_add] at hf
  by_contra! hh
  exact budget_kernel3 hP h3P E (Finset.union_subset hTP hXP)
    ((pow_dvd_pow 3 (by omega)).trans hf)

theorem index_le_factor {x q p : ℕ} (hq : q.Prime) (ho : Odd q) (hp : p.Prime)
    (hd : p ∣ (x^q+1)/(x+1)) : q ≤ p := by
  let z := (x^q+1)/(x+1)
  have hdiv : x+1 ∣ x^q+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  have he : (x+1)*z = x^q+1 := Nat.mul_div_cancel' hdiv
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let y : ZMod p := -(x : ZMod p)
  have hy : y^q = 1 := by
    have hh : ((x : ZMod p)+1)*(z : ZMod p) = (x : ZMod p)^q+1 := by
      simpa using congrArg (fun n : ℕ => (n:ZMod p)) he
    rw [hcast,mul_zero] at hh
    dsimp [y]
    rw [ho.neg_pow]
    linear_combination hh
  by_cases hy1 : y = 1
  · have hgeom := geom_sum_mul (-(x:ℤ)) q
    rw [ho.neg_pow] at hgeom
    have he' : ((x:ℤ)+1)*(z:ℤ) = (x:ℤ)^q+1 := by exact_mod_cast he
    have heq : ((∑ i ∈ Finset.range q, (-(x:ℤ))^i) - (z:ℤ))*((x:ℤ)+1) = 0 := by
      linear_combination -hgeom - he'
    have hsum : (∑ i ∈ Finset.range q, (-(x:ℤ))^i) = (z:ℤ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (by positivity))
    have hsum' := congrArg (Int.castRingHom (ZMod p)) hsum
    simp only [map_sum,map_pow,map_neg,Int.coe_castRingHom,Int.cast_natCast] at hsum'
    change (∑ i ∈ Finset.range q, y^i) = (z:ZMod p) at hsum'
    rw [hy1,hcast] at hsum'
    have hdq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp (by simpa using hsum')
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdq).symm.le
  · have horder : orderOf y = q := orderOf_eq_prime hy hy1
    have hy0 : y ≠ 0 := by rintro hz; simp [hz,zero_pow hq.ne_zero] at hy
    have hh := ZMod.orderOf_dvd_card_sub_one hy0
    rw [horder] at hh
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) hh
    omega


theorem budget764 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3=764)
    (hm : padicValNat 2 n % 2 = 1) (hn5 : 5 ∣ n) (hn41 : 41 ∣ n) :
    let a := padicValNat 2 n
    a.factorization 3 + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 761 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he,ha] at E

  let X : Finset ℕ := {5,41}
  have hxP : X ⊆ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    intro p hp
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · simp [Nat.mem_primeFactors,hn5,hn0,show Nat.Prime 5 by decide]
    · simp [Nat.mem_primeFactors,hn41,hn0,show Nat.Prime 41 by decide]
  have hxavoid : ∀ p ∈ X, ¬p ∣ 2^(padicValNat 2 n)+1 := by
    intro p hp
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.two_odd_excludes_five hm
    · intro hd
      have hK := prime_dvd_prime_pow (e := 764) Nat.prime_three
      apply S_sq hP hK E (by decide : Nat.Prime 41) (by decide) (by decide)
      exact (mul_dvd_mul hd (by decide +kernel : 41 ∣ 1+3^764)).mul_right _
  have hx : 3^2 ∣ ∏ p∈X, (p+1) := by decide +kernel
  have hb := ledger hP h3P E hm hxP hxavoid hx
  dsimp
  omega

theorem bad_multiplicity (L : List ℕ) (p : ℕ) (hp : p%3=2) :
    L.count p ≤ (L.filter (fun r => r%3=2)).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases he : x=p
    · subst x
      simp [hp,ih]
    · by_cases hx : x%3=2 <;> simp [he,hx,ih] <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨U,hU⟩ ⟨B,hB⟩
  let K := max 3 (max U B)
  let Y := max 1 (max U (K^761))
  refine ⟨Y^(K+1),?_⟩
  intro n hn hex he ho htable h5 h7 h41 h13 hsrc
  let a := padicValNat 2 n
  have ha : a ≠ 0 := by dsimp [a]; omega
  have good := hU n hn hex he ho htable h5 h7 h41 h13 hsrc
  have bad := hB n hn hex he ho htable h5 h7 h41 h13 hsrc
  have led := budget764 hn hex he ho h5 h41
  change a.factorization 3 + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 761 at led
  have hk3 : 3 ≤ K := le_max_left _ _
  have hkU : U ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hkB : B ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hYU : U ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hYK : K^761 ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  have bound (p : ℕ) (hp : p ∈ a.primeFactors) : p ≤ K ∧ p^a.factorization p ≤ Y := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases h1 : p%3=1
    · have hg := good p hp h1
      have hpos := hprime.factorization_pos_of_dvd ha (Nat.dvd_of_mem_primeFactors hp)
      have hbase : p ≤ p^a.factorization p := by
        simpa using Nat.pow_le_pow_right hprime.pos (show 1 ≤ a.factorization p by omega)
      exact ⟨hbase.trans (hg.trans hkU),hg.trans hYU⟩
    have special : p=3 ∨ p%3=2 := by
      by_cases h0 : p%3=0
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      · omega
    have hh : p ≤ K ∧ a.factorization p ≤ 761 := by
      rcases special with rfl|h2
      · exact ⟨hk3,by omega⟩
      · have hodd := (Nat.odd_iff.mpr ho).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hne : (2^p+1)/3 ≠ 1 := by
          have hpl : 3 ≤ p := by have := hprime.two_le; have := Nat.odd_iff.mp hodd; omega
          have hpow : 2^3 ≤ 2^p := Nat.pow_le_pow_right (by decide) hpl
          omega
        have hi := index_le_factor (x:=2) hprime hodd (Nat.minFac_prime hne) (Nat.minFac_dvd ((2^p+1)/3))
        have hd := bad_multiplicity a.primeFactorsList p h2
        rw [Nat.primeFactorsList_count_eq] at hd
        exact ⟨hi.trans ((bad p hp h2).trans hkB),by omega⟩
    exact ⟨hh.1,((Nat.pow_le_pow_left hh.1 _).trans (Nat.pow_le_pow_right (by omega) hh.2)).trans hYK⟩
  have hc : a.primeFactors.card ≤ K+1 := by
    simpa using Finset.card_le_card (show a.primeFactors ⊆ Finset.range (K+1) from
      fun p hp => Finset.mem_range.mpr (by have := (bound p hp).1; omega))
  calc
    a = ∏ p ∈ a.primeFactors, p^a.factorization p := Nat.prod_primeFactors_pow_factorization ha
    _ ≤ Y^a.primeFactors.card := Finset.prod_le_pow_card _ _ _ (fun p hp => (bound p hp).2)
    _ ≤ Y^(K+1) := Nat.pow_le_pow_right (by dsimp [Y]; omega) hc

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
