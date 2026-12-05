import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2
import Mathlib.NumberTheory.LucasLehmer

/-!
The binary source is (2^d+1)/3. Its residue modulo 24 forces a prime in class
19, with an ordinary child in class 2 modulo 3, or distinct source primes in
classes 11 and 17. The two configurations allow exact cancellation of two
support primes. Their residual equations contain six or five powers of 3.

The prime factors of the residual binary cofactor satisfy a weighted modulo-72
bound. Another bound restricts the ordinary prime factors of the entire
residual numerator using its residue, the next power of two and a Mersenne prime in the
surviving support. The open questions ask for uniform bounds on d in the two
reduced equations. The theorem of_parent proves the reverse implication.

Sean Trantalis supplied the four-valuation parent in PR 52040. The proof uses
Adam Carter's prime-source closure, uniqueness and forest lemmas from PR 1834.
The residue accounting, Mersenne interval and exact cancellations are new here.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1

namespace BinarySource

private theorem product_one {m : ℕ} (hm : 1 < m) (l : List ℕ)
    (h : ∀ r ∈ l, r % m = 1) : l.prod % m = 1 := by
  induction l with
  | nil => simpa using Nat.mod_eq_of_lt hm
  | cons p l ih =>
    have a := h p (by simp)
    have b := ih (fun r hr => h r (by simp [hr]))
    rw [List.prod_cons, Nat.mul_mod, a, b, one_mul, Nat.mod_eq_of_lt hm]

/-- The denominator three is exact and the resulting odd integer is 19 modulo 24. -/
theorem residue_source {d : ℕ} (large : 13 ≤ d) (odd : Odd d)
    (support : ∀ q : ℕ, q.Prime → q ∣ d → q%3=1) :
    3 * ((2^d+1)/3) = 2^d+1 ∧ ((2^d+1)/3)%24 = 19 := by
  have dm := product_one (by decide : 1 < 3) d.primeFactorsList
    (fun q hq => support q (Nat.prime_of_mem_primeFactorsList hq)
      (Nat.dvd_of_mem_primeFactorsList hq))
  rw [Nat.prod_primeFactorsList (by omega : d ≠ 0)] at dm
  have od := Nat.odd_iff.mp odd
  have repr : d = 6*(d/6)+1 := by omega
  have small : (2^d)%9=2 := by
    have base : (2^6 : ℕ) ≡ 1 [MOD 9] := by decide
    have step := (base.pow (d/6)).mul_right 2
    change 2^d ≡ 2 [MOD 9]
    simpa only [← pow_mul, ← pow_succ, ← repr, one_pow, one_mul] using step
  have eight := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show 3 ≤ d by omega))
  change 2^d % 8 = 0 at eight
  omega

private theorem prime_classes {a r : ℕ} (ha : Odd a) (hp : r.Prime)
    (hr : r ∣ 2^a+1) : r%8=1 ∨ r%8=3 := by
  let : Fact r.Prime := ⟨hp⟩
  have hr2 : r≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 ha.pos.ne'
    omega
  apply (ZMod.exists_sq_eq_neg_two_iff hr2).mp
  obtain ⟨k, hk⟩ := ha
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr hr
  push_cast at zero
  refine ⟨(2 : ZMod r)^(k+1), ?_⟩
  rw [← pow_add, show k+1+(k+1)=a+1 by omega, pow_succ]
  linear_combination -2*zero

/-- Every prime factor of the normalized source lies in one of four residue classes. -/
theorem source_classes {d q : ℕ} (hd : 13≤d) (ho : Odd d)
    (hs : ∀p : ℕ, p.Prime → p∣d → p%3=1)
    (mem : q∈((2^d+1)/3).primeFactors) :
    q%24=1 ∨ q%24=11 ∨ q%24=17 ∨ q%24=19 := by
  obtain ⟨eq,res⟩ := residue_source hd ho hs
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp mem
  have h8 := prime_classes ho prime (eq ▸ dv.mul_left 3)
  have h3 : q%3≠0 := by
    intro h
    have hS := (Nat.dvd_of_mod_eq_zero h).trans dv
    omega
  omega

/-- Dividing the shift of a class-19 source by four leaves a cofactor
with an odd prime divisor in residue class two modulo three. -/
theorem seed19_child {p : ℕ} (h : p%24=19) :
    ∃ r : ℕ, r.Prime ∧ 3<r ∧ r%3=2 ∧ r∣(p+1)/4 := by
  let x := (p+1)/4
  have hx : x%6=5 := by dsimp [x]; omega
  by_contra! fail
  have all (r : ℕ) (mem : r∈x.primeFactorsList) : r%3=1 := by
    have pr := Nat.prime_of_mem_primeFactorsList mem
    have dv := Nat.dvd_of_mem_primeFactorsList mem
    have gt : 3<r := by
      have ge:=pr.two_le
      by_contra! le
      interval_cases r <;> omega
    have not2 : r%3≠2 := fun z => fail r pr gt z dv
    have not0 : r%3≠0 := fun z => by
      have := (Nat.dvd_of_mod_eq_zero z).trans dv
      omega
    omega
  have eq := product_one (by decide : 1<3) x.primeFactorsList all
  rw [Nat.prod_primeFactorsList (by omega : x≠0)] at eq
  omega

private theorem subgroup (s : ℕ) (within : s<24) (square : s*s%24=1) (l : List ℕ)
    (coeff : ∀ r∈l, r%24=1 ∨ r%24=s) : l.prod%24=1 ∨ l.prod%24=s := by
  induction l with
  | nil => left; decide
  | cons r l ih =>
    have a := coeff r (by simp)
    have b := ih (fun p hp => coeff p (by simp [hp]))
    rw [List.prod_cons, Nat.mul_mod]
    rcases a with a|a <;> rcases b with b|b <;>
      simp [a,b,square,Nat.mod_eq_of_lt within]

/-- The normalized source either has a factor in class 19, or has
factors in each of the two distinct classes 11 and 17 modulo 24. -/
theorem root_dichotomy {d : ℕ} (large : 13 ≤ d) (odd : Odd d)
    (support : ∀ q : ℕ, q.Prime → q ∣ d → q%3=1) :
    (∃ p : ℕ, p.Prime ∧ p∣(2^d+1)/3 ∧ p%24=19) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p∣(2^d+1)/3 ∧ q∣(2^d+1)/3 ∧
      p%24=11 ∧ q%24=17) := by
  let S := (2^d+1)/3
  obtain ⟨eq,modulus⟩ := residue_source large odd support
  change 3*S=2^d+1 at eq
  change S%24=19 at modulus
  let L := S.primeFactorsList
  have product : L.prod = S := Nat.prod_primeFactorsList (by omega)
  have facts {p : ℕ} (pm : p∈L) : p.Prime ∧ p∣S :=
    ⟨Nat.prime_of_mem_primeFactorsList pm, Nat.dvd_of_mem_primeFactorsList pm⟩
  have classes {p : ℕ} (pm : p∈L) : p%24=1 ∨ p%24=11 ∨ p%24=17 ∨ p%24=19 := by
    obtain ⟨hp,dv⟩ := facts pm
    exact source_classes large odd support (Nat.mem_primeFactors.mpr ⟨hp,dv,by omega⟩)
  by_cases has : ∃ p∈L, p%24=19
  · obtain ⟨p,pm,c⟩ := has
    exact Or.inl ⟨p,(facts pm).1,(facts pm).2,c⟩
  · push Not at has
    have hit11 : ∃ p∈L, p%24=11 := by
      by_contra! no
      have only := subgroup 17 (by decide) (by decide) L (fun p pm => by
        have a := classes pm
        have b := has p pm
        have c := no p pm
        omega)
      rw [product] at only
      omega
    have hit17 : ∃ p∈L, p%24=17 := by
      by_contra! no
      have only := subgroup 11 (by decide) (by decide) L (fun p pm => by
        have a := classes pm
        have b := has p pm
        have c := no p pm
        omega)
      rw [product] at only
      omega
    obtain ⟨p,pm,p11⟩ := hit11
    obtain ⟨q,qm,q17⟩ := hit17
    exact Or.inr ⟨p,q,(facts pm).1,(facts qm).1,(facts pm).2,(facts qm).2,p11,q17⟩

end BinarySource

namespace TernaryBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)

private theorem sum_budget {d : ℕ} {T : Finset ℕ} (odd : Odd d)
    (pr : ∀ r∈T, r.Prime ∧ 3<r)
    (E : (2^d+1)*(∏ r∈T,(r+1))=2^(d-12)*3^8*(∏ r∈T,r)) :
    (∑r∈T,(r+1).factorization 3) ≤ 7 := by
  have nz : (∏r∈T,r)≠0 := Finset.prod_ne_zero_iff.mpr fun r h => (pr r h).1.ne_zero
  have sn : (∏r∈T,(r+1))≠0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  have off3 : ¬3∣∏r∈T,r := by
    intro dv
    obtain ⟨r,hr,rd⟩ := Nat.prime_three.prime.exists_mem_finset_dvd dv
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr r hr).1).mp rd
    exact (pr r hr).2.ne h
  have off2 : ¬3∣2^(d-12) := fun dv => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow dv)
  have at3 := congrArg (fun x : ℕ => x.factorization 3) E
  rw [Nat.factorization_mul (by positivity) sn,Finsupp.add_apply,
      Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r),
      Nat.factorization_mul (by positivity) nz,Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd off3,Nat.factorization_eq_zero_of_not_dvd off2,
      Nat.factorization_pow_self Nat.prime_three] at at3
  change (2^d+1).factorization 3+(∑r∈T,(r+1).factorization 3)=0+8+0 at at3
  have paid := Nat.prime_three.factorization_pos_of_dvd (n:=2^d+1) (by positivity)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  omega

private theorem marked {T : Finset ℕ} {f : ℕ → Prop} [DecidablePred f] :
    (T.filter f).card = ∑ q∈T, if f q then 1 else 0 := by simp

/-- Residues 17 and 35 modulo 72 use two threes at the root. Residues 59
and 65 have a negative child as well as a negative root. -/
theorem exceptional_weight {d : ℕ} {T : Finset ℕ} (odd : Odd d)
    (pr : ∀ r∈T, r.Prime ∧ 3<r)
    (E : (2^d+1)*(∏ r∈T,(r+1))=2^(d-12)*3^8*(∏ r∈T,r))
    (classes : ∀ q∈((2^d+1)/3).primeFactors, q%24=1 ∨ q%24=11 ∨ q%24=17 ∨ q%24=19) :
    let R:=((2^d+1)/3).primeFactors
    (R.filter (fun q => q%24≠1)).card +
      (R.filter (fun q => q%72∈({17,35,59,65}:Finset ℕ))).card ≤ 7 := by
  classical
  let R:=((2^d+1)/3).primeFactors
  let A:=R.filter (fun q => q%3=2)
  let C:=R.filter (fun q => q%24=19 ∨ q%72=59 ∨ q%72=65)
  let Dextra:=R.filter (fun q => q%72=17 ∨ q%72=35)
  let Z:=T.filter (fun q => q%3=2)
  let H:=T.filter (fun q => 9∣q+1)
  have prime {r} (h : r∈T) := (pr r h).1
  have big {r} (h : r∈T) := (pr r h).2
  have ordinary {r : ℕ} (h : 3<r) : r∉({2,3}:Finset ℕ) := by simp; omega
  have fixed (p : ℕ) (hp : p.Prime) (dv : p∣2^(d-12)*3^8) : p∈({2,3}:Finset ℕ) := by
    rcases hp.dvd_mul.mp dv with l|r
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow l)
      simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow r)
      simp [this]
  have padded : (2^0+1)*(2^d+1)*(∏r∈T,(r+1))=
      2^(0+1)*(2^(d-12)*3^8)*(∏r∈T,r) := by
    linear_combination 2*E
  obtain ⟨close,_,unique,_,_,_,seed,exclusive⟩ := facts
    (fun r h => ⟨prime h,by have := big h; omega⟩) fixed padded
  have dvdSource {q} (h : q∈R) : q∣2^d+1 :=
    (Nat.dvd_of_mem_primeFactors h).trans (Nat.div_dvd_of_dvd (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd)))
  have root {q} (m : q∈R) : q∈T := by
    have high : 3<q := by
      have p:=Nat.prime_of_mem_primeFactors m
      have ge:=p.two_le
      rcases classes q m with c|c|c|c <;> omega
    exact seed q (Nat.prime_of_mem_primeFactors m) (by omega) (ordinary high) (dvdSource m)
  have sub : A⊆Z := fun q h => Finset.mem_filter.mpr ⟨root (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have subH : Dextra⊆H := by
    intro q h
    obtain ⟨mq,oddval⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨root mq,by rcases oddval with v|v <;> omega⟩
  have bonus (q j : ℕ) (div : j∣q+1) (o : (q+1)/j%2=1) (v : (q+1)/j%3=2) :
      ∃ r, r.Prime ∧ 3<r ∧ r%3=2 ∧ r∣q+1 := by
    obtain ⟨r,rp,dr,md⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ v
    have ne : r≠2 := by rintro rfl; omega
    have high:=rp.two_le
    exact ⟨r,rp,by omega,md,dr.trans (Nat.div_dvd_of_dvd div)⟩
  have choice {q} (m : q∈C) : ∃r∈Z, r∣q+1 := by
    obtain ⟨rr,c⟩ := Finset.mem_filter.mp m
    have witness : ∃r, r.Prime ∧ 3<r ∧ r%3=2 ∧ r∣q+1 := by
      rcases c with c|c|c
      · exact bonus q 4 (by omega) (by omega) (by omega)
      · exact bonus q 12 (by omega) (by omega) (by omega)
      · exact bonus q 6 (by omega) (by omega) (by omega)
    obtain ⟨r,rp,big,mdv,dv⟩ := witness
    exact ⟨r,Finset.mem_filter.mpr ⟨close r rp (by omega) (ordinary big) q (root rr) dv,mdv⟩,dv⟩
  let pick (q : ℕ) := if h:q∈C then (choice h).choose else 0
  have chosen {q} (h:q∈C) : pick q∈Z ∧ pick q∣q+1 := by
    simpa only [pick,dif_pos h] using (choice h).choose_spec
  have inj : Set.InjOn pick (↑C : Set ℕ) := by
    intro x hx y hy eq
    have hx' := (chosen hx)
    have hy' := (chosen hy)
    have m := (Finset.mem_filter.mp hx'.1).1
    have h := big m
    exact unique _ (prime m) (by omega) (ordinary h) x (root (Finset.mem_filter.mp hx).1)
      y (root (Finset.mem_filter.mp hy).1) hx'.2 (eq.symm ▸ hy'.2)
  have disj : Disjoint A (C.image pick) := by
    apply Finset.disjoint_left.mpr
    intro q ha im
    obtain ⟨u,uc,eq⟩ := Finset.mem_image.mp im
    have mq := (Finset.mem_filter.mp ha).1
    have tr := root mq
    have gt := big tr
    exact exclusive q (prime tr) (by omega) (ordinary gt) (dvdSource mq)
      u (root (Finset.mem_filter.mp uc).1) (eq ▸ (chosen uc).2)
  have both : A∪C.image pick⊆Z := by
    intro q h
    rcases Finset.mem_union.mp h with a|c
    · exact sub a
    obtain ⟨i,im,eq⟩ := Finset.mem_image.mp c
    exact eq ▸ (chosen im).1
  have cnt := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injOn inj] at cnt
  have split : (R.filter (fun q => q%24≠1)).card +
      (R.filter (fun q => q%72∈({17,35,59,65}:Finset ℕ))).card=A.card+C.card+Dextra.card := by
    dsimp only [A,C,Dextra]
    rw [marked,marked,marked,marked,marked,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have cl:=classes q hq
    simp only [Finset.mem_insert,Finset.mem_singleton]
    split_ifs <;> omega
  have available : Z.card+H.card ≤ ∑r∈T,(r+1).factorization 3 := by
    dsimp only [Z,H]
    rw [marked,marked,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases hd : 9∣r+1
    · have high := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp
          (show 3^2∣r+1 from hd)
      simp only [if_pos hd]
      split_ifs <;> omega
    · simp only [if_neg hd,add_zero]
      split_ifs with hr
      · exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) (by omega)
      · exact Nat.zero_le _
  change (R.filter (fun q => q%24≠1)).card + (R.filter (fun q => q%72∈({17,35,59,65}:Finset ℕ))).card≤7
  rw [split]
  exact (Nat.add_le_add cnt (Finset.card_le_card subH)).trans (available.trans (sum_budget odd pr E))

end TernaryBudget

namespace MersenneLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime)

private theorem quadruple_tail (L : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (minimum : ∀ q ∈ L, a ≤ q) (gap : ∀ q ∈ L, ∀ s ∈ L, q < s → 4*q+3 ≤ s) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-2) := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp only [prod_empty,le_div_iff₀ (by linarith : (0:ℚ) < a-2)]
      linarith
    let m := L.min' hn
    have hm := L.min'_mem hn
    have ham := minimum m hm
    have hm' : (a:ℚ) ≤ m := by exact_mod_cast ham
    have big : 4 ≤ 4*m+3 := by omega
    have tail := ih (L.erase m) (Finset.erase_ssubset hm) (4*m+3) big
      (fun q h => gap m hm q (mem_of_mem_erase h)
        (lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun q hq s hs => gap q (mem_of_mem_erase hq) s (mem_of_mem_erase hs))
    rw [←Finset.mul_prod_erase L _ hm]
    have positive : (0:ℚ) ≤ ((m:ℚ)+1)/(m-1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ ((m:ℚ)+1)/(m-1) * ((((4*m+3:ℕ):ℚ)+1)/(((4*m+3:ℕ):ℚ)-2)) :=
        mul_le_mul_of_nonneg_left tail positive
      _ ≤ ((m:ℚ)+1)/(m-2) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [sq_nonneg (m:ℚ)]
      _ ≤ ((a:ℚ)+1)/(a-2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem component_one_factor {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S,p.Prime) (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) {m : ℕ} (hm : m ∈ S) :
    r*(m+1) ≤ 2^u*m := by
  have comp : (∏ p ∈ S.erase m,p) ≤ ∏ p ∈ S.erase m,(p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have pos : 0 < ∏ p ∈ S.erase m,p := Finset.prod_pos fun p h => (pr p (mem_of_mem_erase h)).pos
  rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hm,←Finset.mul_prod_erase S (fun p : ℕ => p) hm] at bal
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ (r*(m+1))*(∏ p ∈ S.erase m,(p+1)) := Nat.mul_le_mul_left _ comp
       _ = _ := by simpa only [mul_assoc] using bal

/-- A charge-free isolated component forces a specific odd Mersenne index. -/
theorem zero_terminal {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 3 < p) (strict : r < 2^u)
    (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) :
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 2^k-1 ∈ S ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u := by
  classical
  have p2 (p) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have clean : ∀ p : ℕ, p.Prime → p ∣ 2^u → p ∈ ({2} : Finset ℕ) := by
    intro p pp dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
  have identity : (2^0+1)*r*(∏ p ∈ S,(p+1))=2^(0+1)*(2^u)*(∏ p ∈ S,p) := by
    calc _ = 2*(r*(∏ p ∈ S,(p+1))) := by ring
         _ = _ := by rw [bal]; ring
  obtain ⟨L,sub,leaves,bound⟩ := master_gen p2 clean (by positivity) identity
    (fun q => ((q:ℚ)+1)/(q-1:ℚ)) (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have sq : (r:ℚ) < (2:ℚ)^u := by exact_mod_cast strict
  have scaled : (2:ℚ)^u ≤ r*(∏ q ∈ L,((q:ℚ)+1)/(q-1:ℚ)) := by
    norm_num only [pow_zero,div_one,one_add_one_eq_two,Nat.cast_pow,Nat.cast_ofNat] at bound
    field_simp at bound
    linarith
  have hn : L.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [eq] at scaled
    linarith
  have shape (q) (hq : q ∈ L) : ∃ k : ℕ, k.Prime ∧ Odd k ∧ q+1=2^k := by
    obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=q+1) (by
      intro c pc c2 dv
      exact c2 (mem_singleton.mp (leaves q hq c pc c2 dv)))
    have eq : 2^k-1=q := by omega
    have kp : k.Prime := Nat.Prime.of_mersenne (by simpa only [mersenne,eq] using (pr q (sub hq)).1)
    refine ⟨k,kp,kp.odd_of_ne_two ?_,hk⟩
    rintro rfl
    have := (pr q (sub hq)).2
    norm_num at hk
    omega
  let m := L.min' hn
  have hm : m ∈ L := L.min'_mem hn
  have m4 : 4 ≤ m := (pr _ (sub hm)).2
  obtain ⟨k,kp,ko,mk⟩ := shape m hm
  have spread (q) (hq : q ∈ L) (s) (hs : s ∈ L) (lt : q < s) : 4*q+3 ≤ s := by
    obtain ⟨j,_,oj,ej⟩ := shape q hq
    obtain ⟨k,_,ok,ek⟩ := shape s hs
    have jk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have skip : j+2 ≤ k := by obtain ⟨b,hb⟩ := oj; obtain ⟨c,hc⟩ := ok; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) skip
    rw [pow_add] at power
    norm_num at power
    omega
  have tail := quadruple_tail L m m4 (fun q hq => L.min'_le _ hq) spread
  have one := component_one_factor (fun p h => (pr p h).1) bal (sub hm)
  have total := scaled.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg r))
  have m4q : 4 ≤ (m:ℚ) := by exact_mod_cast m4
  rw [←mul_div_assoc,le_div_iff₀ (by linarith)] at total
  have weak : 2^u*(m-2) ≤ r*(m+1) := by
    exact_mod_cast (by simpa only [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] using total :
      (2:ℚ)^u*((m-2:ℕ):ℚ) ≤ r*(m+1))
  have rep := Nat.sub_add_cancel strict.le
  have cutoff := Nat.sub_add_cancel (show 2 ≤ m by omega)
  have placed : 2^k-1 = m := by omega
  refine ⟨k,kp,ko,(by rw [placed]; exact sub hm),?_,?_⟩
  · rw [←mk]
    nlinarith only [one,rep,congrArg (fun z : ℕ => z*(m+1)) rep]
  · rw [←mk]
    nlinarith only [weak,rep,congrArg (fun z : ℕ => z*(m+1)) rep,congrArg (fun z : ℕ => 2^u*z) cutoff]

theorem index_unique {b z j k : ℕ} (positive : 0 < b) (oj : Odd j) (ok : Odd k)
    (jl : b ≤ z*2^j) (ju : z*2^j ≤ 3*b) (kl : b ≤ z*2^k) (ku : z*2^k ≤ 3*b) : j=k := by
  have no {s t : ℕ} (os : Odd s) (ot : Odd t) (low : b ≤ z*2^s) (high : z*2^t ≤ 3*b) : ¬s < t := by
    intro h
    obtain ⟨a,ha⟩ := os
    obtain ⟨c,hc⟩ := ot
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+2 ≤ t by omega)
    rw [pow_add] at p
    have mul := Nat.mul_le_mul_left z p
    rw [←mul_assoc] at mul
    norm_num at mul
    omega
  exact le_antisymm (Nat.le_of_not_gt (no ok oj kl ju)) (Nat.le_of_not_gt (no oj ok jl ku))

private theorem split_sources {X Y M : ℕ} (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (bal : X*Y*(∏ p ∈ T,(p+1)) = M*(∏ p ∈ T,p)) :
    ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
      X*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ Y*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
  classical
  induction T using Finset.strongInductionOn generalizing X Y with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅,Subset.rfl,∅,Subset.rfl,X,Y,by simpa using bal,by simp,by simp⟩
    let q := T.max' hn
    let D := T.erase q
    have hq : q ∈ T := T.max'_mem hn
    have pq := (pr q hq).1
    have small : D ⊂ T := Finset.erase_ssubset hq
    have unspent : ¬q ∣ ∏ p ∈ T,(p+1) := by
      intro hit
      obtain ⟨p,hp,dv⟩ := pq.prime.exists_mem_finset_dvd hit
      have upper : p ≤ q := T.le_max' p hp
      have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pq (by have := (pr q hq).2; omega)
        (pr p hp).1 (by have := (pr p hp).2; omega) dv
      have := pq.two_le
      omega
    have qright : q ∣ M*(∏ p ∈ T,p) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    have parent : q ∣ X*Y := (pq.dvd_mul.mp (bal.symm ▸ qright)).resolve_right unspent
    have peel (c b : ℕ) (equation : (q*c)*b*(∏ p ∈ T,(p+1))=M*(∏ p ∈ T,p)) :
        ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
          (q*c)*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ b*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
      have next : (c*(q+1))*b*(∏ p ∈ D,(p+1))=M*(∏ p ∈ D,p) := by
        apply Nat.eq_of_mul_eq_mul_left pq.pos
        calc _ = (q*c)*b*(∏ p ∈ T,(p+1)) := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p+1) hq]; dsimp [D]; ring
             _ = _ := equation
             _ = _ := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p) hq]; dsimp [D]; ring
      obtain ⟨A,aD,C,cD,j,k,cost,left,right⟩ := ih D small (fun p hp => pr p (small.le hp)) next
      have fresh : q ∉ A := by intro hit; exact (Finset.notMem_erase q T) (aD hit)
      refine ⟨insert q A,Finset.insert_subset_iff.mpr ⟨hq,aD.trans small.le⟩,C,cD.trans small.le,j,k,cost,?_,right⟩
      rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
      linear_combination q*left
    rcases pq.dvd_mul.mp parent with ⟨c,eq⟩ | ⟨c,eq⟩
    · subst X
      exact peel c Y bal
    · subst Y
      obtain ⟨C,cT,A,aT,k,j,cost,right,left⟩ := peel c X (by simpa only [Nat.mul_comm X (q*c)] using bal)
      exact ⟨A,aT,C,cT,j,k,by simpa only [Nat.mul_comm] using cost,left,right⟩

private theorem divide_terminal {j k a b : ℕ} (total : j*k=2^a*3^b) :
    ∃ x y : ℕ, y ≤ b ∧ j=2^x*3^y ∧ k=2^(a-x)*3^(b-y) := by
  have d : j ∣ 2^a*3^b := total ▸ dvd_mul_right j k
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul d
  obtain ⟨x,xa,fx⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨y,yb,gy⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dg
  have je : j=2^x*3^y := by simpa only [fx,gy] using fg
  refine ⟨x,y,yb,je,Nat.eq_of_mul_eq_mul_left (show 0 < j by rw [je]; positivity) ?_⟩
  rw [total,je]
  calc _ = 2^(x+(a-x))*3^(y+(b-y)) := by rw [Nat.add_sub_of_le xa,Nat.add_sub_of_le yb]
       _ = _ := by rw [pow_add,pow_add]; ring


private theorem product_residue (xs : List ℕ) (one : ∀ p ∈ xs,p%3=1) : xs.prod%3=1 := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    rw [List.prod_cons,Nat.mul_mod,one p (by simp),
      ih (fun r hr => one r (List.mem_cons_of_mem _ hr))]

/-- In a component with dyadic terminal every source prime is 1 modulo 3 and avoids 3 modulo 8. -/
theorem zero_residues {r u : ℕ} {S : Finset ℕ} (pr : ∀ p ∈ S,p.Prime ∧ 3 < p)
    (rr : r.Prime) (big : 3 < r) (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) :
    r%3=1 ∧ r%8≠3 := by
  have mem {t : ℕ} (pt : t.Prime) (nt : t≠2) (dv : t ∣ r*(∏ p ∈ S,(p+1))) : t∈S := by
    rw [bal] at dv
    have d2 : ¬t ∣ 2^u := fun h => nt ((Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp (pt.dvd_of_dvd_pow h))
    obtain ⟨p,hp,div⟩ := pt.prime.exists_mem_finset_dvd ((pt.dvd_mul.mp dv).resolve_left d2)
    exact (Nat.prime_dvd_prime_iff_eq pt (pr p hp).1).mp div ▸ hp
  have mod3 {p : ℕ} (hp : p∈S) : p%3=1 := by
    have neq : ¬3∣p := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp dv
      have := (pr p hp).2
      omega
    have nplus : ¬3∣p+1 := by
      intro dv
      have three := mem Nat.prime_three (by decide) (dvd_mul_of_dvd_right
        (dv.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) hp)) _)
      have := (pr 3 three).2
      omega
    omega
  have sr := mem rr (by omega) (dvd_mul_right _ _)
  refine ⟨mod3 sr,?_⟩
  intro em
  let z := (r+1)/4
  have ze : r+1=4*z := by dsimp [z]; omega
  have zo : z%2=1 := by dsimp [z]; omega
  have zc : z%3=2 := by have := mod3 sr; omega
  have pos : z ≠ 0 := by omega
  have one : ∀ p ∈ z.primeFactorsList,p%3=1 := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactorsList hp
    have dv := Nat.dvd_of_mem_primeFactorsList hp
    have ne : p ≠ 2 := by intro e; subst p; omega
    have divides : p ∣ r+1 := by rw [ze]; exact dvd_mul_of_dvd_right dv _
    exact mod3 (mem pp ne (dvd_mul_of_dvd_right
      (divides.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) sr)) _))
  have contra := product_residue z.primeFactorsList one
  rw [Nat.prod_primeFactorsList pos] at contra
  omega

/-- At most b distinct prime divisors of the source can fail any of the three charge-free tests. -/
theorem root_scarcity_with_residue {X a b : ℕ} {T R : Finset ℕ} (pr : ∀ p ∈ T,p.Prime ∧ 3 < p)
    (bal : X*(∏ p ∈ T,(p+1))=2^a*3^b*(∏ p ∈ T,p))
    (roots : ∀ r ∈ R, r.Prime ∧ 3 < r ∧ r ∣ X)
    (bad : ∀ r ∈ R, ¬(r%3=1 ∧ r%8≠3 ∧ ∃ u k : ℕ, r < 2^u ∧ 2^u < 2*r ∧ k.Prime ∧ Odd k ∧ 2^k-1 ∈ T ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u)) : R.card ≤ b := by
  classical
  induction R using Finset.induction_on generalizing X T a b with
  | empty => simp
  | @insert r R nr ih =>
    have rr := roots r (mem_insert_self _ _)
    obtain ⟨Z,piece⟩ := rr.2.2
    obtain ⟨A,subA,C,subC,j,k,cost,part,rest⟩ := split_sources T pr (by rwa [←piece] : r*Z*(∏ p ∈ T,(p+1))=2^a*3^b*(∏ p ∈ T,p))
    obtain ⟨u,v,vb,jf,kf⟩ := divide_terminal cost
    have spent : 0 < v := by
      by_contra! v0
      have j2 : j=2^u := by simp [jf,show v=0 by omega]
      have peq : r*(∏ p ∈ A,(p+1))=2^u*(∏ p ∈ A,p) := j2 ▸ part
      have den : 0 < ∏ p ∈ A,p := Finset.prod_pos fun p hp => (pr p (subA hp)).1.pos
      have more : (∏ p ∈ A,p) ≤ ∏ p ∈ A,(p+1) := Finset.prod_le_prod' fun p _ => Nat.le_succ p
      have cut := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left r more).trans peq.le) den
      have strict : r < 2^u := by
        apply lt_of_le_of_ne cut
        intro eq
        have dv2 : r ∣ 2^u := by rw [←eq]
        have two := (Nat.prime_dvd_prime_iff_eq rr.1 Nat.prime_two).mp (rr.1.dvd_of_dvd_pow dv2)
        have := rr.2.1
        omega
      obtain ⟨j0,hp,odd,member,low,high⟩ := zero_terminal (fun p h => pr p (subA h)) strict peq
      have jj : 3 ≤ j0 := by have two := hp.two_le; obtain ⟨z,hz⟩ := odd; omega
      have pow : 8 ≤ 2^j0 := Nat.pow_le_pow_right (by decide : 0<2) jj
      have mul := Nat.mul_le_mul_left (2^u-r) pow
      have near : 2^u < 2*r := by omega
      obtain ⟨r3,r8⟩ := zero_residues (fun p h => pr p (subA h)) rr.1 rr.2.1 peq
      exact bad r (mem_insert_self _ _) ⟨r3,r8,u,j0,strict,near,hp,odd,subA member,low,high⟩
    have next : ∀ s ∈ R, s.Prime ∧ 3 < s ∧ s ∣ Z := by
      intro s hs
      obtain ⟨sp,big,dv⟩ := roots s (mem_insert_of_mem hs)
      rw [piece] at dv
      refine ⟨sp,big,(sp.dvd_mul.mp dv).resolve_left ?_⟩
      intro div
      have eq := (Nat.prime_dvd_prime_iff_eq sp rr.1).mp div
      exact nr (eq ▸ hs)
    have inherited : ∀ s ∈ R, ¬(s%3=1 ∧ s%8≠3 ∧ ∃ u j : ℕ, s < 2^u ∧ 2^u < 2*s ∧ j.Prime ∧ Odd j ∧ 2^j-1 ∈ C ∧
        2^u ≤ (2^u-s)*2^j ∧ (2^u-s)*2^j ≤ 3*2^u) := by
      rintro s hs ⟨r3,r8,u,j,a1,a2,p,o,h,b1,b2⟩
      exact bad s (mem_insert_of_mem hs) ⟨r3,r8,u,j,a1,a2,p,o,subC h,b1,b2⟩
    have remaining := ih (fun p h => pr p (subC h)) (kf ▸ rest) next inherited
    rw [Finset.card_insert_of_notMem nr]
    omega

/-- At most b distinct prime divisors of the source can lack a compatible Mersenne leaf. -/
theorem root_scarcity {X a b : ℕ} {T R : Finset ℕ} (pr : ∀ p ∈ T,p.Prime ∧ 3 < p)
    (bal : X*(∏ p ∈ T,(p+1))=2^a*3^b*(∏ p ∈ T,p))
    (roots : ∀ r ∈ R, r.Prime ∧ 3 < r ∧ r ∣ X)
    (bad : ∀ r ∈ R, ¬∃ u k : ℕ, r < 2^u ∧ 2^u < 2*r ∧ k.Prime ∧ Odd k ∧ 2^k-1 ∈ T ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u) : R.card ≤ b := by
  exact root_scarcity_with_residue pr bal roots (fun r hr h => bad r hr h.2.2)

/-- For binary roots the congruence and the dyadic deficit are simultaneous in one budget. -/
theorem root_scarcity_binary {X a b : ℕ} {T R : Finset ℕ} (pr : ∀ p ∈ T,p.Prime ∧ 3 < p)
    (bal : X*(∏ p ∈ T,(p+1))=2^a*3^b*(∏ p ∈ T,p))
    (roots : ∀ r ∈ R, r.Prime ∧ 3 < r ∧ r ∣ X)
    (binary : ∀ r ∈ R,r%8=1 ∨ r%8=3)
    (bad : ∀ r ∈ R, ¬(r%24=1 ∧ ∃ u k : ℕ, r < 2^u ∧ 2^u < 2*r ∧ k.Prime ∧ Odd k ∧ 2^k-1 ∈ T ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u)) : R.card ≤ b := by
  apply root_scarcity_with_residue pr bal roots
  rintro r hr ⟨h3,h8,hw⟩
  have rem := binary r hr
  exact bad r hr ⟨by omega,hw⟩
end MersenneLeaves

open Finset

/-- For a prime above three, a factor of the input must be a member of the squarefree support. -/
private theorem member_of_dvd {p a b X : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (big : 3 < p) (prime : ∀ r ∈ T, r.Prime)
    (h : p ∣ X) (balance : X = 2^a * 3^b * (∏ r ∈ T, r)) : p ∈ T := by
  rw [balance] at h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
      omega
  · obtain ⟨r, hr, div⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (Nat.prime_dvd_prime_iff_eq hp (prime r hr)).mp div ▸ hr

/-- Remove two distinct marked support vertices. -/
private theorem unmark {T : Finset ℕ} {p r : ℕ} (hp : p ∈ T) (hr : r ∈ T)
    (_diff : p ≠ r) :
    ∃ U : Finset ℕ, p ∉ U ∧ r ∉ U ∧ insert p (insert r U) = T := by
  refine ⟨(T.erase p).erase r, ?_, Finset.notMem_erase _ _, ?_⟩
  · simp
  · ext x
    by_cases h : x=p
    · subst x; simp [hp]
    by_cases j : x=r
    · subst x; simp [hr]
    simp [h,j]

/-- Cancelling the two marked primes and their certified terminal powers is reversible. -/
private theorem cancel_two {A B C G X p r : ℕ} {U : Finset ℕ}
    (hp : 0<p) (hr : 0<r) (hc : 0<C) (diff : p≠r) (hnp : p∉U) (hnr : r∉U)
    (source : A*((p+1)*(r+1)) = C*(p*r)*X) (terminal : B=C*G) :
    A * (∏ z ∈ insert p (insert r U), (z+1)) = B * (∏ z ∈ insert p (insert r U), z) ↔
      X * (∏ z ∈ U, (z+1)) = G * (∏ z ∈ U, z) := by
  have hn : p ∉ insert r U := by simp [diff,hnp]
  rw [Finset.prod_insert hn, Finset.prod_insert hnr, Finset.prod_insert hn, Finset.prod_insert hnr]
  have lhs : A*((p+1)*((r+1)*(∏ z ∈ U, (z+1)))) = (C*(p*r))*(X*(∏ z ∈ U, (z+1))) := by
    calc _ = (A*((p+1)*(r+1)))*(∏ z ∈ U, (z+1)) := by ac_rfl
         _ = _ := by rw [source]; ac_rfl
  rw [lhs,terminal,show C*G*(p*(r*(∏ z ∈ U, z))) = (C*(p*r))*(G*(∏ z ∈ U, z)) by ac_rfl]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hc (Nat.mul_pos hp hr)), congrArg _⟩

/-- The successive factors on a class-19 root and its child remove three twos and two threes. -/
theorem chain_balance {d p r s v w : ℕ} {U : Finset ℕ} (large : 15≤d)
    (hp : 0<p) (hr : 0<r) (diff : p≠r) (outp : p∉U) (outr : r∉U)
    (seed : 2^d+1=3*p*s) (edge : p+1=4*r*v) (last : r+1=6*w) :
    (2^d+1) * (∏ z ∈ insert p (insert r U), (z+1)) =
        2^(d-12)*3^8 * (∏ z ∈ insert p (insert r U), z) ↔
      s*v*w * (∏ z ∈ U, (z+1)) = 2^(d-15)*3^6 * (∏ z ∈ U,z) := by
  apply cancel_two (C:=72) hp hr (by decide) diff outp outr
  · rw [seed,edge,last]; ring
  · rw [show d-12=3+(d-15) by omega,pow_add]; ring

/-- Two distinct roots in the classes 11 and 17 remove three twos and three threes. -/
theorem pair_balance {d p r s v w : ℕ} {U : Finset ℕ} (large : 15≤d)
    (hp : 0<p) (hr : 0<r) (diff : p≠r) (outp : p∉U) (outr : r∉U)
    (seed : 2^d+1=3*(p*r)*s) (leftShift : p+1=12*v) (rightShift : r+1=6*w) :
    (2^d+1) * (∏ z ∈ insert p (insert r U), (z+1)) =
        2^(d-12)*3^8 * (∏ z ∈ insert p (insert r U), z) ↔
      s*v*w * (∏ z ∈ U, (z+1)) = 2^(d-15)*3^5 * (∏ z ∈ U,z) := by
  apply cancel_two (C:=216) hp hr (by decide) diff outp outr
  · rw [seed,leftShift,rightShift]; ring
  · rw [show d-12=3+(d-15) by omega,pow_add]; ring

/-- Removing a class-19 prime leaves cofactor 1 modulo 24. -/
private theorem cofactor19 {Y p s : ℕ} (hy : Y%24=19) (hp : p%24=19) (eq : Y=p*s) :
    s%24=1 := by
  rw [eq,Nat.mul_mod,hp] at hy
  omega

/-- The same cofactor class holds after removing a class-11 and class-17 pair. -/
private theorem cofactor_pair {Y p q s : ℕ} (hy : Y%24=19) (hp : p%24=11)
    (hq : q%24=17) (eq : Y=p*q*s) : s%24=1 := by
  rw [eq,Nat.mul_mod,Nat.mul_mod p q,hp,hq] at hy
  norm_num1 at hy
  omega

/-- Removing t distinguished exceptional primes decreases the count of residual
exceptional roots by exactly the number removed, as an upper bound. -/
private theorem remainder_count {Y s : ℕ} {D : Finset ℕ} (Ypos : Y≠0) (dvd : s∣Y)
    (marked : ∀ q ∈ D, q ∈ Y.primeFactors ∧ q%24≠1 ∧ ¬q∣s)
    (budget : (Y.primeFactors.filter (fun q => q%24≠1)).card +
      (Y.primeFactors.filter (fun q => q%72∈({17,35,59,65}:Finset ℕ))).card ≤ 7) :
    (s.primeFactors.filter (fun q => q%24≠1)).card +
      (s.primeFactors.filter (fun q => q%72∈({17,35,59,65}:Finset ℕ))).card + D.card ≤ 7 := by
  let A := s.primeFactors.filter (fun q => q%24≠1)
  let B := Y.primeFactors.filter (fun q => q%24≠1)
  have dis : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro q hq hd
    exact (marked q hd).2.2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)
  have inc : A ∪ D ⊆ B := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · obtain ⟨m,c⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors m,
        (Nat.dvd_of_mem_primeFactors m).trans dvd,Ypos⟩,c⟩
    · exact mem_filter.mpr ⟨(marked q h).1,(marked q h).2.1⟩
  have first : A.card+D.card≤B.card := by
    rw [←card_union_of_disjoint dis]
    exact card_le_card inc
  have second : (s.primeFactors.filter (fun q => q%72∈({17,35,59,65}:Finset ℕ))).card ≤
      (Y.primeFactors.filter (fun q => q%72∈({17,35,59,65}:Finset ℕ))).card := by
    apply card_le_card
    intro q h
    obtain ⟨m,c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors m,
      (Nat.dvd_of_mem_primeFactors m).trans dvd,Ypos⟩,c⟩
  change A.card + _ + D.card ≤ 7
  change B.card + _ ≤ 7 at budget
  omega

/-- A removed prime cannot occur again in the numerator of the remaining balance. -/
private theorem missing_cofactor {s v w d b p : ℕ} {U : Finset ℕ} (hp : p.Prime)
    (big : 3<p) (out : p∉U) (prime : ∀q∈U,q.Prime)
    (balance : s*v*w*(∏z∈U,(z+1))=2^d*3^b*(∏z∈U,z)) : ¬p∣s := by
  intro h
  exact out (member_of_dvd hp big prime (((h.mul_right v).mul_right w).mul_right _) balance)

/-- With 7 removed, the least possible Mersenne exponent is five. Apart from at
most b exceptions, a prime divisor r of the residual source lies in the top
three thirty-seconds below the next power of two, with a compatible Mersenne
prime in the same surviving support. -/
theorem residual_window {X a b : ℕ} {U Q : Finset ℕ} (pr : ∀ z ∈ U, z.Prime ∧ 3<z)
    (seven : 7∉U) (bal : X*(∏ z ∈ U,(z+1))=2^a*3^b*(∏ z ∈ U,z))
    (roots : ∀ r ∈ Q, r.Prime ∧ 3<r ∧ r∣X)
    (outside : ∀ r ∈ Q, ¬(r%3=1 ∧ r%8≠3 ∧ ∃ u k : ℕ, r<2^u ∧ 2^u<2*r ∧ 29*2^u≤32*r ∧
      k.Prime ∧ Odd k ∧ 5≤k ∧ 2^k-1∈U ∧ 2^u≤(2^u-r)*2^k ∧ (2^u-r)*2^k≤3*2^u)) :
    Q.card≤b := by
  apply MersenneLeaves.root_scarcity_with_residue pr bal roots
  rintro r hr ⟨mod3,mod8,u,k,rl,ru,kp,ko,mersenne,low,high⟩
  have k5 : 5≤k := by
    by_contra! h
    have kk := kp.two_le
    obtain ⟨t,ht⟩ := ko
    have eq : k=3 := by omega
    rw [eq] at mersenne
    exact seven mersenne
  have pow := Nat.pow_le_pow_right (by decide : 0<2) k5
  have mul := Nat.mul_le_mul_left (2^u-r) pow
  change (2^u-r)*32 ≤ (2^u-r)*2^k at mul
  have narrow : 29*2^u≤32*r := by omega
  exact outside r hr ⟨mod3,mod8,u,k,rl,ru,narrow,kp,ko,k5,mersenne,low,high⟩

/-- A single class-19 binary prime has a child congruent to two modulo three.
After both are removed the remaining balance has six powers of three. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 32 ≤ d → Odd d → (∀ a : ℕ, a.Prime → a ∣ d → a%3=1) →
    ∀ (p r s v w : ℕ) (U : Finset ℕ),
    p%24=19 → r%3=2 → p≠r → p∉U → r∉U →
    (∀ z ∈ insert p (insert r U), z.Prime ∧ 3<z ∧ z∉({7,17,67,83,331,661}:Finset ℕ)) →
    2^d+1=3*p*s → p+1=4*r*v → r+1=6*w →
    s%24=1 → v%6=1 →
    (s.primeFactors.filter (fun z => z%24≠1)).card +
      (s.primeFactors.filter (fun z => z%72∈({17,35,59,65}:Finset ℕ))).card≤6 →
    (∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime ∧ 3<l ∧ l∣s*v*w) →
      (∀ l ∈ Q, ¬(l%3=1 ∧ l%8≠3 ∧ ∃ u k : ℕ, l<2^u ∧ 2^u<2*l ∧ 29*2^u≤32*l ∧ k.Prime ∧ Odd k ∧
        5≤k ∧ 2^k-1∈U ∧ 2^u≤(2^u-l)*2^k ∧ (2^u-l)*2^k≤3*2^u)) → Q.card≤6) →
    s*v*w*(∏ z ∈ U,(z+1))=2^(d-15)*3^6*(∏ z ∈ U,z) → d ≤ L

/-- Distinct class-11 and class-17 binary primes leave five powers of three. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 32 ≤ d → Odd d → (∀ a : ℕ, a.Prime → a ∣ d → a%3=1) →
    ∀ (p q s v w : ℕ) (U : Finset ℕ),
    p%24=11 → q%24=17 → p≠q → p∉U → q∉U →
    (∀ z ∈ insert p (insert q U), z.Prime ∧ 3<z ∧ z∉({7,17,67,83,331,661}:Finset ℕ)) →
    2^d+1=3*(p*q)*s → p+1=12*v → q+1=6*w →
    s%24=1 → v%2=1 → w%4=3 →
    (s.primeFactors.filter (fun z => z%24≠1)).card +
      (s.primeFactors.filter (fun z => z%72∈({17,35,59,65}:Finset ℕ))).card≤5 →
    (∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime ∧ 3<l ∧ l∣s*v*w) →
      (∀ l ∈ Q, ¬(l%3=1 ∧ l%8≠3 ∧ ∃ u k : ℕ, l<2^u ∧ 2^u<2*l ∧ 29*2^u≤32*l ∧ k.Prime ∧ Odd k ∧
        5≤k ∧ 2^k-1∈U ∧ 2^u≤(2^u-l)*2^k ∧ (2^u-l)*2^k≤3*2^u)) → Q.card≤5) →
    s*v*w*(∏ z ∈ U,(z+1))=2^(d-15)*3^5*(∏ z ∈ U,z) → d ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2.H4 := by
  classical
  rintro ⟨L₁,h₁⟩ ⟨L₂,h₂⟩
  refine ⟨max 31 (max L₁ L₂), ?_⟩
  intro d large odd factors T allowed bal
  by_cases small : d≤31
  · exact small.trans (le_max_left _ _)
  have hd : 32≤d := by omega
  let Y := (2^d+1)/3
  obtain ⟨he,hy⟩ := BinarySource.residue_source large odd factors
  change 3*Y=2^d+1 at he
  change Y%24=19 at hy
  have nz : Y≠0 := by omega
  have primes (z : ℕ) (hz : z∈T) := (allowed z hz).1
  have seed_mem {p : ℕ} (hp : p.Prime) (big : 3<p) (div : p∣Y) : p∈T :=
    member_of_dvd hp big primes (((he ▸ (div.mul_left 3))).mul_right _) bal
  have seven := TernaryBudget.exceptional_weight odd (fun z hz => ⟨primes z hz,(allowed z hz).2.1⟩)
    bal (fun _ h => BinarySource.source_classes large odd factors h)
  change (Y.primeFactors.filter (fun z => z%24≠1)).card +
    (Y.primeFactors.filter (fun z => z%72∈({17,35,59,65}:Finset ℕ))).card≤7 at seven
  rcases BinarySource.root_dichotomy large odd factors with h|h
  · obtain ⟨p,hp,divP,clsP⟩ := h
    change p∣Y at divP
    have bigP : 3<p := by omega
    have mP := seed_mem hp bigP divP
    obtain ⟨r,hr,bigR,clsR,divR⟩ := BinarySource.seed19_child clsP
    have neq : p≠r := by omega
    have shift4 : 4*((p+1)/4)=p+1 := by omega
    have rd : r∣p+1 := shift4 ▸ divR.mul_left 4
    have mR : r∈T := member_of_dvd hr bigR primes
      ((rd.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) mP)).mul_left _) bal
    obtain ⟨s,hs⟩ := divP
    obtain ⟨v,hv⟩ := divR
    have edge : p+1=4*r*v := by rw [←shift4,hv]; ring
    have vclass : v%6=1 := by
      have relation : (r*v)%6=5 := by omega
      rw [Nat.mul_mod] at relation
      have ro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
      have r5 : r%6=5 := by omega
      rw [r5] at relation
      omega
    have ro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    let w := (r+1)/6
    have last : r+1=6*w := by dsimp [w]; omega
    have src : 2^d+1=3*p*s := by rw [←he,hs]; ring
    obtain ⟨U,op,orr,back⟩ := unmark mP mR neq
    have ok (z : ℕ) (hz : z∈insert p (insert r U)) := allowed z (back ▸ hz)
    have up (z : ℕ) (hz : z∈U) := (ok z (mem_insert_of_mem (mem_insert_of_mem hz))).1
    have rest (z : ℕ) (hz : z∈U) := ok z (mem_insert_of_mem (mem_insert_of_mem hz))
    have seven_out : 7∉U := fun h => (rest 7 h).2.2 (by decide)
    have red := (chain_balance (by omega : 15≤d) hp.pos hr.pos neq op orr src edge last).mp
      (by simpa only [back] using bal)
    have free := missing_cofactor hp bigP op up red
    have ym : p∈Y.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,⟨s,hs⟩,nz⟩
    have num := remainder_count (D:={p}) nz
      (show s∣Y by rw [hs]; exact dvd_mul_left _ _)
      (by intro z hz; have eq := mem_singleton.mp hz; subst z; exact ⟨ym,by omega,free⟩) seven
    simp only [Finset.card_singleton] at num
    exact (h₁ d hd odd factors p r s v w U clsP clsR neq op orr ok src edge last
      (cofactor19 hy clsP hs) vclass (by omega)
      (fun _ roots out => residual_window (fun z hz => ⟨up z hz,(rest z hz).2.1⟩)
        seven_out red roots out) red).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨p,q,hp,hq,divP,divQ,clsP,clsQ⟩ := h
    change p∣Y at divP
    change q∣Y at divQ
    have bigP : 3<p := by omega
    have bigQ : 3<q := by omega
    have neq : p≠q := by omega
    have mP := seed_mem hp bigP divP
    have mQ := seed_mem hq bigQ divQ
    have cop := Nat.coprime_primes hp hq |>.mpr neq
    obtain ⟨s,hs⟩ := cop.mul_dvd_of_dvd_of_dvd divP divQ
    let v := (p+1)/12
    let w := (q+1)/6
    have ls : p+1=12*v := by dsimp [v]; omega
    have rs : q+1=6*w := by dsimp [w]; omega
    have vclass : v%2=1 := by omega
    have wclass : w%4=3 := by omega
    have src : 2^d+1=3*(p*q)*s := by rw [←he,hs]; ring
    obtain ⟨U,op,oq,back⟩ := unmark mP mQ neq
    have ok (z : ℕ) (hz : z∈insert p (insert q U)) := allowed z (back ▸ hz)
    have up (z : ℕ) (hz : z∈U) := (ok z (mem_insert_of_mem (mem_insert_of_mem hz))).1
    have rest (z : ℕ) (hz : z∈U) := ok z (mem_insert_of_mem (mem_insert_of_mem hz))
    have seven_out : 7∉U := fun h => (rest 7 h).2.2 (by decide)
    have red := (pair_balance (by omega : 15≤d) hp.pos hq.pos neq op oq src ls rs).mp
      (by simpa only [back] using bal)
    have mp : p∈Y.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,divP,nz⟩
    have mq : q∈Y.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,divQ,nz⟩
    have marks (z : ℕ) (hz : z∈({p,q} : Finset ℕ)) : z∈Y.primeFactors ∧ z%24≠1 ∧ ¬z∣s := by
      rcases Finset.mem_insert.mp hz with h | h
      · subst z; exact ⟨mp,by omega,missing_cofactor hp bigP op up red⟩
      · have eq := mem_singleton.mp h; subst z
        exact ⟨mq,by omega,missing_cofactor hq bigQ oq up red⟩
    have cnt := remainder_count nz (show s∣Y by rw [hs]; exact dvd_mul_left _ _) marks seven
    have two : ({p,q}:Finset ℕ).card=2 := by simp [neq]
    rw [two] at cnt
    exact (h₂ d hd odd factors p q s v w U clsP clsQ neq op oq ok src ls rs
      (cofactor_pair hy clsP clsQ hs) vclass wclass (by omega)
      (fun _ roots out => residual_window (fun z hz => ⟨up z hz,(rest z hz).2.1⟩)
        seven_out red roots out) red).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The two questions have exact completions. Every residual solution lifts to
an original support by putting back the marked vertices. -/
theorem of_parent (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2.H4) : H1 ∧ H2 := by
  obtain ⟨L,bound⟩ := parent
  constructor
  · refine ⟨L,?_⟩
    intro d hd ho hs p r s v w U _ _ different op orr allow seed edge last _ _ _ _ bal
    have pp := (allow p (mem_insert_self _ _)).1
    have rp := (allow r (mem_insert_of_mem (mem_insert_self _ _))).1
    exact bound d (by omega) ho hs (insert p (insert r U)) allow
      ((chain_balance (by omega : 15≤d) pp.pos rp.pos different op orr seed edge last).mpr bal)
  · refine ⟨L,?_⟩
    intro d hd ho hs p q s v w U _ _ different op oq allow seed ls rs _ _ _ _ _ bal
    have pp := (allow p (mem_insert_self _ _)).1
    have qp := (allow q (mem_insert_of_mem (mem_insert_self _ _))).1
    exact bound d (by omega) ho hs (insert p (insert q U)) allow
      ((pair_balance (by omega : 15≤d) pp.pos qp.pos different op oq seed ls rs).mpr bal)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1
