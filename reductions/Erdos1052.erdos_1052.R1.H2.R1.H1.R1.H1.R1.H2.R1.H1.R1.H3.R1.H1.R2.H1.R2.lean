import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2

/-!
The prime multiplier is one modulo three. After removing 257, each prime
divisor of the dyadic source is larger than the multiplier. If four source
divisors were two modulo three, removing them would leave a closed forest
of ternary cost at most two with abundance within 2⁻⁵⁰ of 187353/131072.
H1 is the finite exclusion for that forest. The source is squarefree and
one modulo three, so its number of negative residues is even. H2 and H3
retain the original inequalities with respectively zero and two such primes.
In the two-prime case the total ternary valuation of their successors is at most three.
The nine-prime normalization is from @VestigeClub's reduction #49794.
-/

namespace E11PrimeRootArithmetic
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exponent_lt_root {p q : ℕ} (pp : p.Prime) (odd : Odd p) (qp : q.Prime)
    (not257 : q ≠ 257) (divisor : q ∣ 2^(8*p)+1) : p < q := by
  let : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := -(2:ZMod q)^8
  have hx : x^p=1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr divisor
    push_cast at h
    rw [pow_mul] at h
    dsimp only [x]
    rw [odd.neg_pow]
    linear_combination -h
  have nontrivial : x ≠ 1 := by
    intro eq
    have div : q ∣ 257 := (ZMod.natCast_eq_zero_iff _ q).mp (by
      dsimp only [x] at eq
      norm_num at eq ⊢
      linear_combination -eq)
    exact not257 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 257)).mp div)
  have nz : x ≠ 0 := by
    intro zero
    rw [zero,zero_pow pp.ne_zero] at hx
    exact zero_ne_one hx
  have ord : orderOf x = p := by
    rcases (Nat.dvd_prime pp).mp (orderOf_dvd_iff_pow_eq_one.mpr hx) with small | full
    · have div : orderOf x ∣ 1 := by rw [small]
      exact False.elim (nontrivial (by simpa using orderOf_dvd_iff_pow_eq_one.mp div))
    · exact full
  have r := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at r
  have q2:=qp.two_le
  exact Nat.lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0<q-1) r) (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem negative_roots_even {S : ℕ} (squarefree : Squarefree S)
    (mod3 : S%3=1) : Even (S.primeFactors.filter (fun q => 3 ∣ q+1)).card := by
  classical
  let roots:=S.primeFactors
  let Z:=roots.filter (fun q=>3∣q+1)
  have small (q : ℕ) (hq : q∈roots) : q%3=1 ∨ q%3=2 := by
    by_contra! bad
    have rem := Nat.mod_lt q (by decide : 0<3)
    have dq : 3∣q := Nat.dvd_of_mod_eq_zero (by omega)
    have ds := dq.trans (Nat.dvd_of_mem_primeFactors hq)
    have := Nat.mod_eq_zero_of_dvd ds
    omega
  have negative (q : ℕ) (hq : q∈Z) : (q:ZMod 3) = -1 := by
    obtain ⟨_,hd⟩:=mem_filter.mp hq
    have z: ((q+1:ℕ):ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at z
    linear_combination z
  have positive (q : ℕ) (hq : q∈roots\Z) : (q:ZMod 3)=1 := by
    obtain ⟨mem,out⟩:=mem_sdiff.mp hq
    have residue : q%3=1 := by
      rcases small q mem with yes|no
      · exact yes
      · apply False.elim
        apply out
        exact mem_filter.mpr ⟨mem,Nat.dvd_of_mod_eq_zero (by omega)⟩
    exact_mod_cast (ZMod.natCast_eq_natCast_iff q 1 3).mpr (by simpa [Nat.ModEq] using residue)
  have prodneg : (∏q∈Z,(q:ZMod 3))=(-1)^Z.card := by
    calc _ = ∏_q∈Z,(-1:ZMod 3) := prod_congr rfl negative
         _ = _ := by simp
  have prodpos : (∏q∈roots\Z,(q:ZMod 3))=1 := prod_eq_one positive
  have whole : (∏q∈roots,(q:ZMod 3))=1 := by
    rw [←Nat.cast_prod]
    change ((∏q∈S.primeFactors,q : ℕ):ZMod 3)=1
    rw [Nat.prod_primeFactors_of_squarefree squarefree]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff S 1 3).mpr (by simpa [Nat.ModEq] using mod3)
  have combined := prod_sdiff (f:=fun q : ℕ=>(q:ZMod 3)) (s₁:=Z) (s₂:=roots) (filter_subset _ _)
  rw [prodpos,prodneg,whole,one_mul] at combined
  rcases Nat.even_or_odd Z.card with even|odd
  · exact even
  · rw [odd.neg_one_pow] at combined
    exact False.elim ((by decide : (-1:ZMod 3)≠1) combined)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem removal_window {T H : Finset ℕ} {A : ℚ} (many : H.card ≤ 6)
    (large : ∀q∈H,2^60≤q)
    (balance : (∏q∈T,(((q:ℚ)+1)/q)) * (∏q∈H,(((q:ℚ)+1)/q))=A)
    (lower : 187353/131072-1/(2:ℚ)^60≤A)
    :
    187353/131072-1/(2:ℚ)^50 ≤ ∏q∈T,(((q:ℚ)+1)/q) := by
  let k : ℚ:=1+1/(2:ℚ)^60
  have k1 : 1≤k := by dsimp [k]; norm_num
  have small : (∏q∈H,(((q:ℚ)+1)/q))≤k^6 := by
    calc _ ≤ ∏_q∈H,k := by
           apply prod_le_prod (fun q _=>by positivity)
           intro q hq
           have big : (2:ℚ)^60≤(q:ℚ) := by exact_mod_cast large q hq
           have pos : 0<(q:ℚ) := by linarith
           change ((q:ℚ)+1)/q≤1+1/(2:ℚ)^60
           rw [div_le_iff₀ pos]
           nlinarith only [big]
         _ = k^H.card := by simp
         _ ≤ k^6 := pow_le_pow_right₀ k1 many
  have pos : 0≤∏q∈T,(((q:ℚ)+1)/q) := prod_nonneg (fun q _=>by positivity)
  have combined := mul_le_mul_of_nonneg_left small pos
  rw [balance] at combined
  dsimp [k] at combined
  norm_num at lower combined ⊢
  linarith

end E11PrimeRootArithmetic
namespace E11PrimeRootArithmetic
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem original_window {a : ℕ} (large : 62≤a) (R : Finset ℕ)
    (positive : ∀q∈R,0<q)
    (balance : (2^a+1)*2^18*(∏q∈R,(q+1))=2^(a+1)*(3^6*257)*(∏q∈R,q)) :
    187353/131072-1/(2:ℚ)^60≤∏q∈R,(((q:ℚ)+1)/q) ∧
    (∏q∈R,(((q:ℚ)+1)/q))≤187353/131072 := by
  let X : ℚ:=(2:ℚ)^a
  let A : ℚ:=∏q∈R,(((q:ℚ)+1)/q)
  have denom : 0<(∏q∈R,(q:ℚ)) := prod_pos fun q hq=>by exact_mod_cast positive q hq
  have eq : ((2:ℚ)^a+1)*2^18*(∏q∈R,((q:ℚ)+1))=(2:ℚ)^(a+1)*(3^6*257)*(∏q∈R,(q:ℚ)) := by
    have h:=congrArg (fun x : ℕ=>(x:ℚ)) balance
    push_cast at h
    norm_num at h ⊢
    exact h
  have formula : A*(X+1)=187353/131072*X := by
    dsimp only [A,X]
    rw [prod_div_distrib]
    field_simp
    rw [pow_succ (2:ℚ) a] at eq
    norm_num at eq
    nlinarith only [eq]
  have xlarge : (2:ℚ)^62≤X := pow_le_pow_right₀ (by norm_num) large
  have xpos : 0<X+1 := by dsimp [X]; positivity
  have fraction : A=(187353/131072*X)/(X+1) := (eq_div_iff xpos.ne').mpr formula
  rw [show (∏q∈R,(((q:ℚ)+1)/q))=A from rfl,fraction]
  constructor
  · apply (le_div_iff₀ xpos).mpr
    norm_num at xlarge ⊢
    linarith
  · apply (div_le_iff₀ xpos).mpr
    linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem at_most_two_roots {p S : ℕ} (R : Finset ℕ)
    (pp : p.Prime) (po : Odd p) (large : 2^60≤p)
    (source : S*257=2^(8*p)+1) (sf : Squarefree S) (smod : S%3=1)
    (valid : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (banned : Disjoint R ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ)) (five : 5∈R)
    (root : ∀q∈S.primeFactors,q∈R)
    (separate : ∀q∈S.primeFactors,∀r∈R,¬q∣r+1)
    (closed : ∀r∈R,∀q,q.Prime→q≠2→q≠3→q∣r+1→q∈R)
    (unique : ∀ q ∈ R, ∀ r ∈ R, ∀ t ∈ R, q ∣ r+1 → q ∣ t+1 → r = t)
    (simple : ∀r∈R,∀q,q.Prime→q≠2→q≠3→q∣r+1→¬q^2∣r+1)
    (cost : (∑q∈R,(q+1).factorization 3)≤6)
    (bal : (2^(8*p)+1)*2^18*(∏q∈R,(q+1))=2^(8*p+1)*(3^6*257)*(∏q∈R,q))
    (numerical : ∀ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ q≠3) →
      Disjoint T ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) → 5∈T →
      (∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→q∈T) →
      (∀ q ∈ T, ∀ r ∈ T, ∀ t ∈ T, q ∣ r+1 → q ∣ t+1 → r = t) →
      (∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→¬q^2∣r+1) →
      ((∑q∈T,(q+1).factorization 3)≤2) →
      187353/131072-1/(2:ℚ)^50≤(∏q∈T,(((q:ℚ)+1)/q)) →
      (∏q∈T,(((q:ℚ)+1)/q))≤187353/131072+1/(2:ℚ)^50 → False) :
    (S.primeFactors.filter (fun q=>3∣q+1)).card=0 ∨
      ((S.primeFactors.filter (fun q=>3∣q+1)).card=2 ∧
       (∑q∈S.primeFactors.filter (fun t=>3∣t+1),(q+1).factorization 3)≤3) := by
  classical
  let H:=S.primeFactors.filter (fun q=>3∣q+1)
  let T:=R\H
  have hR : H⊆R := fun q hq=>root q (mem_filter.mp hq).1
  have tr : T⊆R := sdiff_subset
  have sizes (q : ℕ) (hq : q∈H) : 2^60≤q := by
    obtain ⟨src,_⟩:=mem_filter.mp hq
    have qr:=root q src
    have n257 : q≠257 := by
      intro eq
      subst q
      exact disjoint_left.mp banned qr (by decide)
    have dq : q∣2^(8*p)+1 := source ▸ (Nat.dvd_of_mem_primeFactors src).mul_right 257
    exact large.trans (exponent_lt_root pp po (valid q qr).1 n257 dq).le
  have marked : H.card≤∑q∈H,(q+1).factorization 3 := by
    calc _ = ∑_q∈H,1 := by simp
         _ ≤ _ := sum_le_sum fun q hq=>Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hq).2
  have charges := sum_sdiff (f:=fun q : ℕ=>(q+1).factorization 3) hR
  change (∑q∈T,(q+1).factorization 3)+_=_ at charges
  have six : H.card≤6 := by omega
  have even : Even H.card := negative_roots_even sf smod
  have smallCost : (∑q∈H,(q+1).factorization 3)≤3 := by
    by_contra! atLeastFour
    have cut := original_window (by norm_num at large; omega : 62≤8*p) R
      (fun q hq=>(valid q hq).1.pos) bal
    have retained := removal_window (T:=T) (H:=H) six sizes
      (prod_sdiff (f:=fun q:ℕ=>((q:ℚ)+1)/q) hR) cut.1
    have monotone : (∏q∈T,(((q:ℚ)+1)/q))≤∏q∈R,(((q:ℚ)+1)/q) := by
      apply prod_le_prod_of_subset_of_one_le tr (fun q _=>by positivity)
      intro q hq _
      have pos : 0<(q:ℚ) := by exact_mod_cast (valid q hq).1.pos
      exact (one_le_div pos).mpr (by linarith)
    apply numerical T (fun q hq=>valid q (tr hq)) (banned.mono_left tr) ?_ ?_
      (fun q hq r hr t ht=>unique q (tr hq) r (tr hr) t (tr ht))
      (fun r hr=>simple r (tr hr)) (by omega) retained (by linarith [cut.2])
    · apply mem_sdiff.mpr ⟨five,?_⟩
      intro inside
      have absurd:=sizes 5 inside
      norm_num at absurd
    · intro r hr q qp q2 q3 d
      refine mem_sdiff.mpr ⟨closed r (tr hr) q qp q2 q3 d,?_⟩
      intro bad
      exact separate q (mem_filter.mp bad).1 r (tr hr) d
  change H.card=0 ∨ (H.card=2 ∧ (∑q∈H,(q+1).factorization 3)≤3)
  have count : H.card=0 ∨ H.card=2 := by obtain ⟨k,hk⟩:=even; omega
  exact count.imp_right (fun two=>⟨two,smallCost⟩)

end E11PrimeRootArithmetic
namespace E11PrimeRootArithmetic
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem normalized_source_data {p S : ℕ} {R : Finset ℕ} (pp : p.Prime)
    (source : S*257=2^(8*p)+1)
    (minor : ∀q, q.Prime → q≠2 → q≠3 → q∣S → q∈R)
    (apart : ∀q∈R, q∣S → ∀t∈R, ¬q∣t+1)
    (square : ∀q∈R, ¬q*q∣S) :
    Squarefree S ∧ S%3=1 ∧ (∀q∈S.primeFactors,q∈R) ∧
      (∀q∈S.primeFactors,∀t∈R,¬q∣t+1) := by
  have pp0:=pp.pos
  have tw : (2:ℕ)∣2^(8*p) := dvd_pow_self 2 (by omega : 8*p≠0)
  have n2 : ¬2∣S := by
    intro dv
    have bad : 2∣2^(8*p)+1 := source ▸ dv.mul_right 257
    omega
  have rem : (2^(8*p))%3=1 := by
    have z : (2:ZMod 3)^(8*p)=1 := by
      rw [pow_mul,show (2:ZMod 3)^8=1 by decide,one_pow]
    have zz := (ZMod.natCast_eq_natCast_iff (2^(8*p)) 1 3).mp (by push_cast; exact z)
    simpa [Nat.ModEq] using zz
  have smod : S%3=1 := by
    have z := congrArg (fun x : ℕ=>x%3) source
    change (S*257)%3=(2^(8*p)+1)%3 at z
    rw [Nat.mul_mod, Nat.add_mod, rem] at z
    norm_num at z
    have table : ∀ t : Fin 3, (t.val*2)%3=2 → t.val=1 := by decide
    apply table ⟨S%3,Nat.mod_lt _ (by decide)⟩
    simpa using z
  have n3 : ¬3∣S := by
    intro d
    have h:=Nat.mod_eq_zero_of_dvd d
    rw [smod] at h
    exact (by decide : ¬ (1:ℕ)=0) h
  have root (q : ℕ) (qp : q.Prime) (d : q∣S) : q∈R := by
    exact minor q qp (fun e=>n2 (e ▸ d)) (fun e=>n3 (e ▸ d)) d
  have sf : Squarefree S := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q qp rep
    have dq : q∣S := (dvd_mul_right q q).trans rep
    exact square q (root q qp dq) rep
  have roots : ∀q∈S.primeFactors,q∈R := fun q h=>root q (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
  exact ⟨sf,smod,roots,fun q hq=>apart q (roots q hq) (Nat.dvd_of_mem_primeFactors hq)⟩

end E11PrimeRootArithmetic

namespace E11PrimeSourceBridge
open E11EightMod48
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (h8 : a%16=8) : ({7,17,67,83,331,661,257,43,11} : Finset ℕ) ⊆ P ∧ (∀ p∈P, ¬257 ∣ p+1) := by
  let s := 2*(a/16)+1
  have ha : a=8*s := by dsimp [s]; omega
  have odd : Odd s := ⟨a/16,rfl⟩
  have hd : 257∣2^a+1 := ⟨(fun u : ℕ => (2^(8*u)+1)/257) s,by rw [ha]; exact (ElevenEight.initial_form odd).symm.trans (Nat.mul_comm _ _)⟩
  obtain ⟨child,seed2,_,consumed,_,_,seed3,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have p67 := seed3 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 := seed3 661 (by norm_num) (by decide) (by decide) (by decide)
  have p331 := child 331 (by norm_num) (by decide) (by decide) _ p661 (by decide)
  have p83 := child 83 (by norm_num) (by decide) (by decide) _ p331 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p83 (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p67 (by decide)
  have p257 := seed2 257 (by norm_num) (by decide) (by decide) hd
  have p43 := child 43 (by norm_num) (by decide) (by decide) _ p257 (by decide)
  have p11 := child 11 (by norm_num) (by decide) (by decide) _ p43 (by decide)
  refine ⟨?_,consumed 257 (by norm_num) (by decide) (by decide) hd⟩
  simp [insert_subset_iff, *]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem saturated_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^18*∏ p ∈ R,(p+1) = 2^(a+1)*(3^6*257)*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 6 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*(3^6*257)*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
  have hnq (p : ℕ) (hp : p ∈ R) := (hR p hp).1.ne_zero
  have hnp : (∏ p ∈ R,p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ R) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hR q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hz : ∑ q ∈ R, q.factorization 3 = 0 := sum_eq_zero hq0
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, show ((3^6*257 : ℕ).factorization 3) = 6 by decide +kernel, htwo, hz] at v
  simpa using v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem normalized_from_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (h8 : padicValNat 2 n % 16 = 8) :
    ∃ S R, ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^(padicValNat 2 n)+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^((padicValNat 2 n)+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨sub,consumed⟩ := forced_subset hP bal h8
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ ({7,17,67,83,331,661,257,43,11} : Finset ℕ)
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^18*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*(3^6*257)*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),(p+1)) = 24626369560117248 := by decide +kernel
    have den : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),p) = 17600441976049009 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^11)*((∏ p ∈ R,(p+1))*24626369560117248) =
      2^(padicValNat 2 n+1)*3^11*((∏ p ∈ R,p)*17600441976049009) at bal
    nlinarith only [bal]

  let a:=padicValNat 2 n
  let s:=2*(a/16)+1
  have ha : a=8*s := by dsimp [s,a] at *; omega
  have odd : Odd s := ⟨a/16,rfl⟩
  let S := (fun u : ℕ => (2^(8*u)+1)/257) s
  have ss : S*257=2^a+1 := by rw [ha]; exact ElevenEight.initial_form odd
  have no3 (p : ℕ) (hp : p∈R) : p≠3 := fun eq => (hR p hp).2.2 (mem_insert.mpr (Or.inl eq))
  refine ⟨S,R,⟨fun p hp => ⟨(hR p hp).1,(hR p hp).2.1,no3 p hp⟩,?_,?_,ss,?_,?_⟩⟩
  · apply disjoint_left.mpr
    intro p hp banned
    exact (hR p hp).2.2 ((show ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)=insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ) by decide +kernel) ▸ banned)
  · have five := EightPublicFive.five_dvd_unitary n hn unique he
    have prime : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,five,hn0⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,prime⟩,by decide⟩,by decide⟩
  · change (2^a+1)*2^18*(∏p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏p∈R,p) at E
    rw [←ss] at E
    nlinarith only [E]
  · exact saturated_three_budget (fun p hp => ⟨(hR p hp).1,no3 p hp⟩) E

end E11PrimeSourceBridge

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2
open Finset

def H1 : Prop :=
  ∀ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ q≠3) →
      Disjoint T ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) → 5∈T →
      (∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→q∈T) →
      (∀ q ∈ T, ∀ r ∈ T, ∀ t ∈ T, q ∣ r+1 → q ∣ t+1 → r = t) →
      (∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→¬q^2∣r+1) →
      ((∑q∈T,(q+1).factorization 3)≤2) →
      187353/131072-1/(2:ℚ)^50≤(∏q∈T,(((q:ℚ)+1)/q)) →
      (∏q∈T,(((q:ℚ)+1)/q))≤187353/131072+1/(2:ℚ)^50 → False

def H2 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a=padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    a % 16 = 8 →
    262 ≤ a →
    (∀ d,1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2 * d) ≠ d) →
    a % 48 = 8 →
    (∀ d ∈ (({536,712,776,824,856,1384,1432,1544,1688,1784,1816,1864,1912,2056,2104,2168,2216,2536,2648,2824,3064,3176,3272,3352,3544} : Finset ℕ) ∪
      {3592,3704,3832,3896,4024,4184,4376,4568,4856,4904,5128,5384,5608,5752,6008,6056,6152,6296,6568,6856,7016,7048,7096,7256,7528} ∪
      {7768,8104,8728,9208,9544,9704,9784,9832,9896,10264,10312,10424,11416,11768,11864,11992,12088,12424,12472,12536,12568,12664,12968,13016,13256} ∪
      {13336,13544,13768,13864,13928,14216,14296,14648,14984,15032,15256,15304,15464,15608,15944,16504,16648,16712,16792,17032,17096,17944,18152,18248,18344} ∪
      {18376,18472,18488,18712,18968,19144,19192,19288,19336,19384,19672,19736,19816,20248,20312,20392,20408,20728,21464,21496,21592,21752,21832,21928,22216} ∪
      {22312,22552,23032,23272,23336,23752,23992,24088,24664,24872,24952,25016,25336,25624,25864,26008,26504,26584,26648,26872,27128,27304,27656,27688,27736} ∪
      {27752,27928,28328,28648,28664,28856,28936,29416,29528,29576,29768,29816,30232,30344,30424,30568,30664,30776,31048,31544,31912,32216,32744,33496,33848} ∪
      {33928,34088,34184,34312,34792,35176,35272,35704,36104,36728,36776,36968,37112,37256,37288,37768,37784,38392,38408,38648,39448,39496,39896,39992}),
      a % (2 * d) ≠ d) →
    p.Prime → p%3=1 →
    a=8*p → 2^60≤p →
    (((2^a+1)/257).primeFactors.filter (fun q=>3∣q+1)).card=0 → a≤A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a=padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    a % 16 = 8 →
    262 ≤ a →
    (∀ d,1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2 * d) ≠ d) →
    a % 48 = 8 →
    (∀ d ∈ (({536,712,776,824,856,1384,1432,1544,1688,1784,1816,1864,1912,2056,2104,2168,2216,2536,2648,2824,3064,3176,3272,3352,3544} : Finset ℕ) ∪
      {3592,3704,3832,3896,4024,4184,4376,4568,4856,4904,5128,5384,5608,5752,6008,6056,6152,6296,6568,6856,7016,7048,7096,7256,7528} ∪
      {7768,8104,8728,9208,9544,9704,9784,9832,9896,10264,10312,10424,11416,11768,11864,11992,12088,12424,12472,12536,12568,12664,12968,13016,13256} ∪
      {13336,13544,13768,13864,13928,14216,14296,14648,14984,15032,15256,15304,15464,15608,15944,16504,16648,16712,16792,17032,17096,17944,18152,18248,18344} ∪
      {18376,18472,18488,18712,18968,19144,19192,19288,19336,19384,19672,19736,19816,20248,20312,20392,20408,20728,21464,21496,21592,21752,21832,21928,22216} ∪
      {22312,22552,23032,23272,23336,23752,23992,24088,24664,24872,24952,25016,25336,25624,25864,26008,26504,26584,26648,26872,27128,27304,27656,27688,27736} ∪
      {27752,27928,28328,28648,28664,28856,28936,29416,29528,29576,29768,29816,30232,30344,30424,30568,30664,30776,31048,31544,31912,32216,32744,33496,33848} ∪
      {33928,34088,34184,34312,34792,35176,35272,35704,36104,36728,36776,36968,37112,37256,37288,37768,37784,38392,38408,38648,39448,39496,39896,39992}),
      a % (2 * d) ≠ d) →
    p.Prime → p%3=1 →
    a=8*p → 2^60≤p →
    (((2^a+1)/257).primeFactors.filter (fun q=>3∣q+1)).card=2 ∧ (∑q∈((2^a+1)/257).primeFactors.filter (fun t=>3∣t+1),(q+1).factorization 3)≤3 → a≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2.H1 := by
  rintro numerical ⟨B,zeroRoots⟩ ⟨C,twoRoots⟩
  refine ⟨max (8*2^60) (max B C),?_⟩
  intro n p a exponent perfect repeated eleven level lower sieve residue extra prime mod3 form
  by_cases large : 2^60≤p
  · have po : Odd p := prime.odd_of_ne_two (by omega)
    obtain ⟨S,R,h⟩:=E11PrimeSourceBridge.normalized_from_unitary perfect repeated eleven (by simpa only [←exponent] using level)
    rw [←exponent,form] at h
    have src : S*257=2^(8*p)+1 := h.2.2.2.1
    obtain ⟨root,closed,unique,separate,square,simple,_⟩:=E11EightMod48.ElevenEight.forest_rules h
    obtain ⟨sf,smod,roots,free⟩:=E11PrimeRootArithmetic.normalized_source_data prime src root separate square
    have full : (2^(8*p)+1)*2^18*(∏q∈R,(q+1))=2^(8*p+1)*(3^6*257)*(∏q∈R,q) := by
      calc _ = 257*(S*2^18*(∏q∈R,(q+1))) := by rw [←src]; ring
           _ = _ := by rw [h.2.2.2.2.1]; ring
    have counts:=E11PrimeRootArithmetic.at_most_two_roots R prime po large src sf smod h.1 h.2.1
      h.2.2.1 roots free closed unique simple h.2.2.2.2.2 full numerical
    have named : (2^a+1)/257=S := by
      rw [form,←src]
      exact Nat.mul_div_cancel _ (by decide)
    rw [←named] at counts
    rcases counts with zero|two
    · exact (zeroRoots n p a exponent perfect repeated eleven level lower sieve residue extra
        prime mod3 form large zero).trans ((le_max_left B C).trans (le_max_right _ _))
    · exact (twoRoots n p a exponent perfect repeated eleven level lower sieve residue extra
        prime mod3 form large two).trans ((le_max_right B C).trans (le_max_right _ _))
  · exact (show a≤8*2^60 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2
