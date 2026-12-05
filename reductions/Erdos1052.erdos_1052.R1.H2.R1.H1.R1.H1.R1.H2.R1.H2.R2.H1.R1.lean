import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-!
# Residual balances with 11 in the exponent-thirteen branch

The initial saturation is from @npnelson's #41677. The finite-forest bounds used in
the support refinement are from @adammcarter and the merged Graham reductions.
@kyoka20 pointed out the distinction between a seed 11 and an 11 supplied by a
successor. The split of the two dyadic factors extends the allocation in #45660.
A putative seed 11 would produce a forest with only one unit of 3-valuation.
The kernel-checked finite gap above 33/32 rules it out. All four hypotheses
therefore concern actual successors and have a further compulsory prime removed.
-/

/- Canonical exponent-13 remainder for the branch containing 11. The forced
chain and its numerical cancellation are adapted from npnelson's #41677,
`OMA.E1052.Thirteen.saturated`. Retaining the concrete remainder before
existential elimination also proves membership of 11. -/
namespace ThirteenEleven

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

private theorem forced_in_kernel {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) : ({5,7,13,17,19,103,617,398581} : Finset ℕ) ⊆ P := by
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have p398581 := seed 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p19 := child 19 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p617 := child 617 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p103 := child 103 (by norm_num) (by decide) (by decide) _ p617 (by decide)
  have p13 := child 13 (by norm_num) (by decide) (by decide) _ p103 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p13 (by decide)
  have p5 := child 5 (by norm_num) (by decide) (by decide) _ p19 (by decide)
  simp [insert_subset_iff, *]

theorem saturated_with_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) (h11 : 11 ∣ n) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧ 11 ∈ R ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      ((2^(padicValNat 2 n)+1)*2^15*∏ p ∈ R,(p+1) = 2^(padicValNat 2 n+1)*3^9*∏ p ∈ R,p) := by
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
  let forced : Finset ℕ := {5,7,13,17,19,103,617,398581}
  have sub : forced ⊆ _ := forced_in_kernel hP bal
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ forced
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 forced := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^15*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*3^9*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ forced,(p+1)) = 6197424864583680 := by decide +kernel
    have den : (∏ p ∈ forced,p) = 3722655948517415 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^13)*((∏ p ∈ R,(p+1))*6197424864583680) =
      2^(padicValNat 2 n+1)*3^13*((∏ p ∈ R,p)*3722655948517415) at bal
    nlinarith only [bal]
  have keep : 11 ∈ R := by
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,?_⟩,by decide⟩,by decide⟩
    exact Nat.mem_primeFactors.mpr ⟨by norm_num,h11,hn0⟩
  exact ⟨R,fun _ hp => mem_of_mem_erase (mem_filter.mp (sdiff_subset hp)).1,keep,hR,E⟩


end ThirteenEleven

/- The maximum-prime partition and its uniqueness specialize the proof from
RGerhardt-Pressmind's #45660 to the external primes 2 and 3. -/
namespace ThirteenEleven
open Finset

lemma allocate_powers {U V b e : ℕ} (E : U*V=2^b*3^e) :
    ∃ i j i' j' : ℕ, U=2^i*3^j ∧ V=2^i'*3^j' ∧ i+i'=b ∧ j+j'=e := by
  have divides : U∣2^b*3^e := E ▸ dvd_mul_right U V
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hv
  have ib : i+(b-i)=b := by omega
  have je : j+(e-j)=e := by omega
  refine ⟨i,j,b-i,e-j,rfl,?_,ib,je⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*3^j)
  calc (2^i*3^j)*V = 2^b*3^e := E
       _ = (2^i*3^j)*(2^(b-i)*3^(e-j)) := by
         conv_lhs => rw [← ib, ← je, pow_add, pow_add]
         ring

lemma allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : U*V*(∏ p ∈ P, (p+1))=2^b*3^e*(∏ p ∈ P, p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*3^j*(∏ p ∈ X, p) ∧
      V*(∏ p ∈ P \ X, (p+1))=2^i'*3^j'*(∏ p ∈ P \ X, p) ∧
      i+i'=b ∧ j+j'=e := by
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    simpa using (show ∃ X ⊆ (∅ : Finset ℕ), ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*3^j*(∏ p ∈ X, p) ∧
      V=2^i'*3^j' ∧ i+i'=b ∧ j+j'=e from by
      obtain ⟨i,j,i',j',hU,hV,hb,he⟩ := allocate_powers (by simpa using E)
      exact ⟨∅,by simp,i,j,i',j',by simpa using hU,hV,hb,he⟩)
  | insert p S hlt ih =>
    have hps : p∉S := fun h => (lt_irrefl p) (hlt p h)
    have hp := (hP p (Finset.mem_insert_self ..)).1
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p (Finset.mem_insert_self ..)).2.1)
    have hs : ∀ t ∈ S, t.Prime ∧ t≠2 ∧ t≠3 := fun t ht => hP t (Finset.mem_insert_of_mem ht)
    simp only [Finset.prod_insert hps] at E
    have rest : ¬p ∣ ∏ t ∈ S, (t+1) := by
      intro hd
      obtain ⟨t,ht,htd⟩ := hp.prime.exists_mem_finset_dvd hd
      have htlt := hlt t ht
      have to_ := Nat.odd_iff.mp ((hs t ht).1.odd_of_ne_two (hs t ht).2.1)
      have tle := Nat.le_of_dvd (Nat.succ_pos t) htd
      omega
    have not_next : ¬p∣p+1 := fun H => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp H))
    have hd : p∣U*V*((p+1)*∏ t ∈ S, (t+1)) := by
      rw [E]
      exact (dvd_mul_right p _).mul_left _
    have left_or_right := hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right
      (fun H => (hp.dvd_mul.mp H).elim not_next rest))
    have reduce {A B : ℕ}
        (H : (p*A)*B*((p+1)*∏ t ∈ S, (t+1))=2^b*3^e*(p*∏ t ∈ S, t)) :
        (A*(p+1))*B*(∏ t ∈ S, (t+1))=2^b*3^e*(∏ t ∈ S, t) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa only [mul_assoc,mul_comm,mul_left_comm] using H
    rcases left_or_right with ⟨u,rfl⟩|⟨v,rfl⟩
    · obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs (reduce E)
      have hpx : p∉X := fun H => hps (hX H)
      have comp : insert p S \ insert p X = S \ X := by
        ext t
        simp only [Finset.mem_sdiff,Finset.mem_insert]
        by_cases eq : t=p
        · subst t; simp [hps]
        · simp [eq]
      refine ⟨insert p X,Finset.insert_subset_insert p hX,i,j,i',j',?_,?_,hb,he⟩
      · simp only [Finset.prod_insert hpx]
        simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hU
      · simpa only [comp] using hV
    · have swapped : (p*v)*U*((p+1)*∏ t ∈ S, (t+1))=2^b*3^e*(p*∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using E
      have back : U*(v*(p+1))*(∏ t ∈ S, (t+1))=2^b*3^e*(∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using reduce swapped
      obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs back
      have hpx : p∉X := fun H => hps (hX H)
      have hpc : p∉S\X := fun H => hps (Finset.mem_sdiff.mp H).1
      refine ⟨X,hX.trans (Finset.subset_insert _ _),i,j,i',j',hU,?_,hb,he⟩
      rw [Finset.insert_sdiff_of_notMem _ hpx]
      simp only [Finset.prod_insert hpc]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hV



lemma greatest_obstruction {p i j : ℕ} {A B : Finset ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (hz : p ≠ 3) (notB : p ∉ B) (bprime : ∀ q ∈ B, q.Prime)
    (aodd : ∀ q ∈ A, Odd q) (atop : ∀ q ∈ A, q≤p) :
    ¬ p ∣ 2^i*3^j*(∏ q ∈ B,q)*(∏ q ∈ A,(q+1)) := by
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact hz ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h))
    · obtain ⟨q,hq,hd⟩ := hp.prime.exists_mem_finset_dvd h
      have eq := (Nat.prime_dvd_prime_iff_eq hp (bprime q hq)).mp hd
      exact notB (eq ▸ hq)
  · obtain ⟨q,hq,hd⟩ := hp.prime.exists_mem_finset_dvd h
    have lo := Nat.le_of_dvd (Nat.succ_pos q) hd
    have hi := atop q hq
    have op := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have oq := Nat.odd_iff.mp (aodd q hq)
    have eq : q=p := by omega
    subst q
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp hd))

theorem source_unique {X Z : Finset ℕ} {U i j k l : ℕ}
    (hx : ∀ p ∈ X, p.Prime ∧ p≠2 ∧ p≠3) (hz : ∀ p ∈ Z, p.Prime ∧ p≠2 ∧ p≠3)
    (bx : U*(∏ p ∈ X,(p+1))=2^i*3^j*(∏ p ∈ X,p))
    (bz : U*(∏ p ∈ Z,(p+1))=2^k*3^l*(∏ p ∈ Z,p)) : X=Z ∧ i=k ∧ j=l := by
  let I := X∩Z
  let A := X\I
  let B := Z\I
  have ix : I⊆X := Finset.inter_subset_left
  have iz : I⊆Z := Finset.inter_subset_right
  have pa t (h : t∈A) := hx t (Finset.mem_sdiff.mp h).1
  have pb t (h : t∈B) := hz t (Finset.mem_sdiff.mp h).1
  have dis : Disjoint A B := Finset.disjoint_left.mpr (by
    intro t ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp hb).1⟩))
  have cross : 2^i*3^j*(∏ p ∈ A,p)*(∏ p ∈ B,(p+1)) =
      2^k*3^l*(∏ p ∈ B,p)*(∏ p ∈ A,(p+1)) := by
    have raw : (2^i*3^j*(∏ p ∈ X,p))*(∏ p ∈ Z,(p+1)) =
        (2^k*3^l*(∏ p ∈ Z,p))*(∏ p ∈ X,(p+1)) := by rw [← bx,← bz]; ring
    rw [← Finset.prod_sdiff (f:=fun p : ℕ => p) ix,
      ← Finset.prod_sdiff (f:=fun p : ℕ => p) iz,
      ← Finset.prod_sdiff (f:=fun p : ℕ => p+1) ix,
      ← Finset.prod_sdiff (f:=fun p : ℕ => p+1) iz] at raw
    have di : 0 < ∏ p ∈ I,p := Finset.prod_pos (fun p h => (hx p (ix h)).1.pos)
    have ni : 0 < ∏ p ∈ I,(p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos di ni)
    simpa only [A,B,mul_assoc,mul_left_comm,mul_comm] using raw
  have empty : ¬(A∪B).Nonempty := by
    intro nonempty
    let p := (A∪B).max' nonempty
    have pm : p∈A∪B := Finset.max'_mem _ _
    have top (q : ℕ) (hq : q∈A∪B) : q≤p := Finset.le_max' _ q hq
    rcases Finset.mem_union.mp pm with ha|hb
    · obtain ⟨prime,two,z⟩ := pa p ha
      have hd := ((Finset.dvd_prod_of_mem (fun q : ℕ => q) ha).mul_left (2^i*3^j)).mul_right (∏ q ∈ B,(q+1))
      rw [cross] at hd
      exact greatest_obstruction prime two z (Finset.disjoint_left.mp dis ha)
        (fun q h => (pb q h).1) (fun q h => (pa q h).1.odd_of_ne_two (pa q h).2.1)
        (fun q h => top q (Finset.mem_union_left B h)) hd
    · obtain ⟨prime,two,z⟩ := pb p hb
      have hd := ((Finset.dvd_prod_of_mem (fun q : ℕ => q) hb).mul_left (2^k*3^l)).mul_right (∏ q ∈ A,(q+1))
      rw [← cross] at hd
      exact greatest_obstruction prime two z (Finset.disjoint_left.mp dis.symm hb)
        (fun q h => (pa q h).1) (fun q h => (pb q h).1.odd_of_ne_two (pb q h).2.1)
        (fun q h => top q (Finset.mem_union_right A h)) hd
  have eq : X=Z := by
    ext p
    constructor
    · intro h
      by_contra off
      exact empty ⟨p,Finset.mem_union_left B (Finset.mem_sdiff.mpr ⟨h,fun hi => off (iz hi)⟩)⟩
    · intro h
      by_contra off
      exact empty ⟨p,Finset.mem_union_right A (Finset.mem_sdiff.mpr ⟨h,fun hi => off (ix hi)⟩)⟩
  subst Z
  have pos : 0 < ∏ p ∈ X,p := Finset.prod_pos (fun p h => (hx p h).1.pos)
  have equal_weights := Nat.eq_of_mul_eq_mul_right pos (bx.symm.trans bz)
  have factor (c d : ℕ) : (2^c*3^d).factorization =
      Finsupp.single 2 c + Finsupp.single 3 d := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.prime_two.factorization_pow,
      (by norm_num : Nat.Prime 3).factorization_pow]
  have f := congrArg Nat.factorization equal_weights
  rw [factor,factor] at f
  have two := congrArg (fun g : ℕ →₀ ℕ => g 2) f
  have z := congrArg (fun g : ℕ →₀ ℕ => g 3) f
  exact ⟨rfl,by simpa using two,by simpa using z⟩

theorem pool_valuation {S : Finset ℕ} {D i j : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏ p∈S,(p+1))=2^i*3^j*(∏ p∈S,p)) (r : ℕ) :
    D.factorization r + (∑ p∈S,(p+1).factorization r) =
      (if r=2 then i else 0) + (if r=3 then j else 0) + (if r∈S then 1 else 0) := by
  have den : (∏ p∈S,p) ≠ 0 := (Finset.prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏ p∈S,(p+1)) ≠ 0 := (Finset.prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*3^j*(∏ p∈S,p) := by positivity
  rw [← bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,
      Nat.factorization_mul (a:=2^i*3^j) (by positivity) den,
      Nat.factorization_mul (a:=2^i) (by positivity) (by positivity),
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑ p∈S, p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑ p∈S, p.factorization r) = ∑ p∈S, (if p=r then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,add_assoc,eq_comm] using values

theorem source_divisor {S : Finset ℕ} {D i j c : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏ p∈S,(p+1))=2^i*3^j*(∏ p∈S,p))
    (hc : c.Prime) (h2 : c ≠ 2) (h3 : c ≠ 3) (div : c∣D) : c∈S := by
  have td : c ∣ D*(∏ p∈S,(p+1)) := div.mul_right _
  rw [bal] at td
  rcases hc.dvd_mul.mp td with pw|pd
  · rcases hc.dvd_mul.mp pw with t|t
    · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow t)))
    · exact False.elim (h3 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow t)))
  · obtain ⟨p,hp,d⟩ := hc.prime.exists_mem_finset_dvd pd
    exact ((Nat.prime_dvd_prime_iff_eq hc (pr p hp)).mp d).symm ▸ hp

theorem seed_product (u : ℕ) :
    (2^u+1)*((2^(5*u)+1)/(2^u+1)) = 2^(5*u)+1 := by
  apply Nat.mul_div_cancel' 
  rw [Nat.mul_comm 5 u,pow_mul]
  simpa only [one_pow] using (by decide : Odd 5).nat_add_dvd_pow_add_pow (2^u) 1

theorem eleven_in_second_source {u : ℕ} (odd : Odd u) (no5 : ¬5∣u) :
    11 ∣ (2^(5*u)+1)/(2^u+1) := by
  have all : 11 ∣ 2^(5*u)+1 := by
    rw [pow_mul]
    exact (by decide : 11∣2^5+1).trans
      (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^5) 1)
  have notfirst : ¬11∣2^u+1 := by
    intro h
    have small : 2^u ≡ 2^(u%10) [MOD 11] := by
      calc 2^u = (2^10)^(u/10)*2^(u%10) := by rw [← pow_mul,← pow_add]; congr 1; omega
           _ ≡ 1^(u/10)*2^(u%10) [MOD 11] :=
             ((show 2^10 ≡ 1 [MOD 11] by decide).pow _).mul_right _
           _ = _ := by simp
    have d := Nat.modEq_zero_iff_dvd.mp ((small.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
    have lookup : ∀ t : Fin 10, 11∣2^t.val+1 → t.val=5 := by decide
    have m : u%10=5 := lookup ⟨u%10,by omega⟩ d
    exact no5 ⟨2*(u/10)+1,by omega⟩
  rw [← seed_product u] at all
  exact ((by decide : Nat.Prime 11).dvd_mul.mp all).resolve_left notfirst

theorem forest_split {R : Finset ℕ} {u : ℕ} (odd : Odd u) (no5 : ¬5∣u)
    (pr : ∀ p∈R, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^(5*u)+1)*2^15*(∏ p∈R,(p+1))=2^(5*u+1)*3^9*(∏ p∈R,p)) :
    ∃ X ⊆ R, ∃ i j k l : ℕ, 11∈R\X ∧
      (2^u+1)*(∏ p∈X,(p+1))=2^i*3^j*(∏ p∈X,p) ∧
      ((2^(5*u)+1)/(2^u+1))*(∏ p∈R\X,(p+1))=2^k*3^l*(∏ p∈R\X,p) ∧
      i+k=5*u-14 ∧ j+l=9 := by
  have raw : (2^(5*u)+1)*2^15*(∏ p∈R,(p+1))=2^(5*u+1)*3^9*(∏ p∈R,p) := E
  have v := pool_valuation (fun q h => (pr q h).1) raw 2
  have n2 : 2∉R := fun h => (pr 2 h).2.1 rfl
  have fv : ((2^(5*u)+1)*2^15).factorization 2 =
      (2^(5*u)+1).factorization 2+15 := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two]
  simp only [fv,n2,if_false,if_true,add_zero,show ¬(2:ℕ)=3 by decide] at v
  have norm : 5*u+1 = 15+(5*u-14) := by omega
  have neutral : (2^u+1)*((2^(5*u)+1)/(2^u+1))*(∏ p∈R,(p+1)) =
      2^(5*u-14)*3^9*(∏ p∈R,p) := by
    rw [seed_product]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^15)
    conv_rhs at E => rw [norm,pow_add]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using E
  obtain ⟨X,hX,i,j,k,l,bx,cy,sum2,sum3⟩ := allocation pr neutral
  have elev := source_divisor (fun p h => (pr p (Finset.mem_sdiff.mp h).1).1)
    cy (by decide : Nat.Prime 11) (by decide) (by decide) (eleven_in_second_source odd no5)
  exact ⟨X,hX,i,j,k,l,elev,bx,cy,sum2,sum3⟩

/-- In a single source every external-prime successor stays in the same set,
has at most one supplier, and occurs there to the first power. -/
theorem forest_facts {S : Finset ℕ} {D i j : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏ p∈S,(p+1))=2^i*3^j*(∏ p∈S,p))
    {c : ℕ} (hc : c.Prime) (h2 : c≠2) (h3 : c≠3) :
    (∀ p∈S, c∣p+1 → c∈S) ∧
    (∀ p∈S, ∀ q∈S, c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ¬c*c∣p+1) ∧
    (c∣D → ∀ p∈S, ¬c∣p+1) := by
  have v := pool_valuation pr bal c
  simp only [h2,h3,if_false,zero_add] at v
  have tot : D.factorization c + (∑ p∈S,(p+1).factorization c) ≤ 1 := by
    rw [v]
    split <;> omega
  have lower (p : ℕ) (hp : p∈S) : (p+1).factorization c ≤ ∑ q∈S,(q+1).factorization c :=
    Finset.single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  have val (p : ℕ) (h : c∣p+1) : 0 < (p+1).factorization c :=
    hc.factorization_pos_of_dvd (Nat.succ_ne_zero _) h
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp edge
    by_contra off
    simp only [off,if_false] at v
    have := lower p hp
    have := val p edge
    omega
  · intro p hp q hq ep eq
    by_contra ne
    have qr : q∈S.erase p := Finset.mem_erase.mpr ⟨Ne.symm ne,hq⟩
    have qrle := Finset.single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := Finset.sum_erase_add S (fun r : ℕ => (r+1).factorization c) hp
    have := val p ep
    have := val q eq
    omega
  · intro p hp sqd
    have h : 2 ≤ (p+1).factorization c := (hc.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp
      (show c^2 ∣ p+1 by simpa [sq] using sqd)
    have := lower p hp
    omega
  · intro sd p hp edge
    have nz : D ≠ 0 := by
      intro dz
      rw [dz,zero_mul] at bal
      have den : 0 < ∏ q∈S,q := Finset.prod_pos fun q h => (pr q h).pos
      have : 0 < 2^i*3^j*(∏ q∈S,q) := by positivity
      omega
    have := hc.factorization_pos_of_dvd nz sd
    have := val p edge
    have := lower p hp
    omega

/-- Remove the compulsory 11 from its source, including its 12 successor.
An allocation of two ternary powers leaves at most one on the remaining shifts. -/
theorem erase_eleven {S : Finset ℕ} {D i j : ℕ}
    (pr : ∀ p∈S, p.Prime ∧ p≠3) (h11 : 11∈S) (hd : 11∣D)
    (bal : D*(∏ p∈S,(p+1))=2^i*3^j*(∏ p∈S,p)) :
    (D/11)*12*(∏ p∈S.erase 11,(p+1))=2^i*3^j*(∏ p∈S.erase 11,p) ∧
    D.factorization 3 + (∑ p∈S.erase 11,(p+1).factorization 3) + 1 = j ∧
    (j=2 → (∑ p∈S.erase 11,(p+1).factorization 3) ≤ 1) := by
  have v := pool_valuation (fun p h => (pr p h).1) bal 3
  have off : 3∉S := fun h => (pr 3 h).2 rfl
  have split := Finset.sum_erase_add S (fun p : ℕ => (p+1).factorization 3) h11
  norm_num [off] at v split
  have one : (12 : ℕ).factorization 3 = 1 := by
    have lo := Nat.prime_three.factorization_pos_of_dvd (by decide : 12 ≠ 0) (by decide)
    have hi : ¬2 ≤ (12 : ℕ).factorization 3 := fun h => (by decide : ¬3^2 ∣ 12)
      ((Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 12 ≠ 0)).mpr h)
    omega
  rw [one] at split
  refine ⟨?_,by omega,fun _ => by omega⟩
  have a := Finset.mul_prod_erase S (fun p : ℕ => p+1) h11
  have b := Finset.mul_prod_erase S (fun p : ℕ => p) h11
  rw [← a,← b] at bal
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<11)
  have divided : 11*(D/11)=D := Nat.mul_div_cancel' hd
  calc 11*(D/11*12*(∏ p∈S.erase 11,(p+1))) = 11*(D/11)*(12*(∏ p∈S.erase 11,(p+1))) := by ring
       _ = D*(12*(∏ p∈S.erase 11,(p+1))) := by rw [divided]
       _ = 2^i*3^j*(11*∏ p∈S.erase 11,p) := bal
       _ = _ := by ring

/-- After removing 11, the remaining forest is still closed even at the prime
11, since its single occurrence already belongs to the source. -/
theorem erased_forest_facts {S : Finset ℕ} {D i j : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏ p∈S,(p+1))=2^i*3^j*(∏ p∈S,p)) (hd : 11 ∣ D) :
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S.erase 11, c∣p+1 → c∈S.erase 11) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S.erase 11, ∀ q∈S.erase 11,
      c∣p+1 → c∣q+1 → p=q) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S.erase 11, ¬c*c∣p+1) ∧
    (∀ p∈S.erase 11, ¬11∣p+1) := by
  have no := (forest_facts pr bal (by decide : Nat.Prime 11) (by decide) (by decide)).2.2.2 hd
  refine ⟨?_,?_,?_,fun p h => no p (mem_of_mem_erase h)⟩
  · intro c hc h2 h3 p hp edge
    have mem := mem_of_mem_erase hp
    have ne : c≠11 := by rintro rfl; exact no p mem edge
    exact mem_erase.mpr ⟨ne,(forest_facts pr bal hc h2 h3).1 p mem edge⟩
  · intro c hc h2 h3 p hp q hq
    exact (forest_facts pr bal hc h2 h3).2.1 p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)
  · intro c hc h2 h3 p hp
    exact (forest_facts pr bal hc h2 h3).2.2.1 p (mem_of_mem_erase hp)

/-- Following the unique supplier strictly increases the prime until the
finite forest reaches a divisor of its own source. -/
theorem source_or_unique_parent {S : Finset ℕ} {D i j : ℕ}
    (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏ p∈S,(p+1))=2^i*3^j*(∏ p∈S,p)) {p : ℕ} (hp : p∈S) :
    (p∣D ∧ ∀ q∈S, ¬p∣q+1) ∨
    (¬p∣D ∧ ∃! q : ℕ, q∈S ∧ p<q ∧ p∣q+1) := by
  obtain ⟨pp,p2,p3⟩ := pr p hp
  obtain ⟨_,uniq,_,root⟩ := forest_facts (fun t h => (pr t h).1) bal pp p2 p3
  by_cases isRoot : p∣D
  · exact Or.inl ⟨isRoot,root isRoot⟩
  have total := (Finset.dvd_prod_of_mem (fun r : ℕ => r) hp).mul_left (2^i*3^j)
  rw [← bal] at total
  obtain ⟨q,hq,edge⟩ := pp.prime.exists_mem_finset_dvd ((pp.dvd_mul.mp total).resolve_left isRoot)
  obtain ⟨pq,q2,_⟩ := pr q hq
  have op := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have oq := Nat.odd_iff.mp (pq.odd_of_ne_two q2)
  have limit := Nat.le_of_dvd (Nat.succ_pos q) edge
  have ne : p≠q := by
    rintro rfl
    exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp edge)
  exact Or.inr ⟨isRoot,q,⟨hq,by omega,edge⟩,fun r h => uniq r h.1 q hq h.2.2 edge⟩

end ThirteenEleven

/- The two source weights when 11 divides the dyadic seed in the 3¹³ case. -/
namespace ThirteenPhase

/-- In the half-open interval just above 1, only the normalized seventh power of 3 fits. -/
theorem dyadic_interval {u i j : ℕ} (hj : j≤9) (lo : 2^u<2^i*3^j) (hi : 8*(2^i*3^j)<9*2^u) :
    j=7 ∧ i+11=u := by
  let d := Nat.log 2 (3^j)
  have low : 2^d ≤ 3^j := Nat.pow_log_le_self 2 (by positivity)
  have high : 3^j < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have blo : 2^(i+d) ≤ 2^i*3^j := by rw [pow_add]; exact Nat.mul_le_mul_left _ low
  have bhi : 2^i*3^j < 2^(i+d+1) := by
    rw [Nat.add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left high (by positivity)
  have lh : u < i+d+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lo.trans bhi)
  have hh : i+d < u+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_succ]
    omega
  have same : u=i+d := by omega
  rw [same,pow_add] at lo hi
  have nlo : 2^d<3^j := lt_of_mul_lt_mul_left' lo
  have nhi : 8*3^j<9*2^d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using hi
  have finite : ∀ x : Fin 10, let v := Nat.log 2 (3^x.val)
      2^v<3^x.val → 8*3^x.val<9*2^v → x.val=7 ∧ v=11 := by decide +kernel
  obtain ⟨jj,dd⟩ := finite ⟨j,by omega⟩ nlo nhi
  exact ⟨jj, by change d=11 at dd; omega⟩

/-- The complementary source, after removing the isolated prime 11, has a narrow
weight window with the lower endpoint 33/32 excluded. -/
theorem phases {u i j k l : ℕ} {X Y : ℚ} (hu : 32≤u) (hi : i+k=5*u-14) (hj : j+l=9)
    (xb : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : 2^14*((2:ℚ)^(5*u)+1)*X*Y=3^9*2^(5*u))
    (hx : 1≤X) (hy : 12/11≤Y) :
    j=7 ∧ l=2 ∧ i+11=u ∧ k+3=4*u ∧
    (33:ℚ)/32 < Y*(11/12) ∧ Y*(11/12) ≤ (33/32)*(1+1/(2:ℚ)^32) := by
  let K : ℚ := 2^u
  have kpos : 0<K := by dsimp [K]; positivity
  have k32 : (4294967296:ℚ) ≤ K := by
    change (2:ℚ)^32 ≤ 2^u
    exact pow_le_pow_right₀ (by norm_num) hu
  have exp : (2:ℚ)^(5*u)=K^5 := by rw [Nat.mul_comm,pow_mul]
  rw [exp] at total
  change (K+1)*X=2^i*3^j at xb
  have total' : 16384*(K^5+1)*X*Y=19683*K^5 := by norm_num at total ⊢; exact total
  have xypos : 0<X*Y := mul_pos (by linarith) (by norm_num at hy; linarith)
  have xybound : X*Y < 19683/16384 := by
    by_contra! h
    have h' : 0≤16384*(X*Y)-19683 := by linarith
    nlinarith only [total',xypos,mul_nonneg (by positivity : 0≤K^5) h']
  have xbound : X < 111/100 := by
    have h := mul_le_mul_of_nonneg_left hy (by linarith : 0≤X)
    linarith
  have one : K < 2^i*3^j := by
    nlinarith only [xb, mul_nonneg (by positivity : 0≤K+1) (sub_nonneg.mpr hx)]
  have nine : 8*(2^i*3^j) < 9*K := by
    have h := mul_lt_mul_of_pos_left xbound (by positivity : 0<K+1)
    nlinarith only [h,k32,xb]
  change (2:ℚ)^u < 2^i*3^j at one
  change 8*((2:ℚ)^i*3^j) < 9*2^u at nine
  have o : 2^u<2^i*3^j := by exact_mod_cast one
  have n : 8*(2^i*3^j)<9*2^u := by exact_mod_cast nine
  obtain ⟨jj,ii⟩ := dyadic_interval (by omega) o n
  have bx : 2048*(K+1)*X=K*2187 := by
    have kap : K = (2:ℚ)^i*2048 := by
      change (2:ℚ)^u = 2^i*2048
      rw [←ii,pow_add]; norm_num
    rw [jj] at xb
    norm_num at xb
    linear_combination 2048*xb-2187*kap
  have id0 : K*(8*(K^5+1)*Y-9*(K^5+K^4))=0 := by
    linear_combination (K+1)/2187*total'-(8/2187)*(K^5+1)*Y*bx
  have id1 := sub_eq_zero.mp ((mul_eq_zero.mp id0).resolve_left kpos.ne')
  have k4 : 1<K^4 := one_lt_pow₀ (by linarith) (by decide)
  have hlarge : (4294967296:ℚ)*K^4 ≤ K^5 := by
    have z := mul_le_mul_of_nonneg_right k32 (by positivity : 0≤K^4)
    linear_combination z
  refine ⟨jj,by omega,ii,by omega,?_,?_⟩
  · by_contra! h
    have z := mul_le_mul_of_nonneg_left h (by positivity : 0≤K^5+1)
    nlinarith only [z,id1,k4]
  · by_contra! h
    norm_num at h
    have z := mul_lt_mul_of_pos_left h (by positivity : 0<K^5+1)
    nlinarith only [z,id1,hlarge]

end ThirteenPhase

/- Transfer the multiplicative weights of the two prime supports to rational scalars. -/
namespace ThirteenPhase
open Finset


lemma weight_one_le (S : Finset ℕ) : 1≤(fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) S := by
  dsimp only
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) ih

lemma weight_times_base {S : Finset ℕ} (pos : ∀ p ∈ S, 0<p) :
    (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) S * ((∏ p∈S,p : ℕ):ℚ) = ((∏ p∈S,(p+1) : ℕ):ℚ) := by
  dsimp only
  push_cast
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  field_simp

lemma scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀ p∈S, 0<p)
    (E : D*(∏ p∈S,(p+1))=N*(∏ p∈S,p)) : (D:ℚ)*(fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) S=N := by
  have nz : ((∏ p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc, weight_times_base pos]
  exact_mod_cast E

lemma wt_sdiff {X R : Finset ℕ} (h : X⊆R) : (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) X * (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) (R\X)=(fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) R := by
  rw [mul_comm]
  exact prod_sdiff (f:=fun p : ℕ => (1+1/(p:ℚ))) h

lemma eleven_weight {Y : Finset ℕ} (h : 11∈Y) : (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) Y = (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) (Y.erase 11)*(12/11) := by
  have src := Finset.prod_erase_mul (s:=Y) (f:=fun p : ℕ => (1+1/(p:ℚ))) h
  change _ = (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) Y at src
  rw [←src]
  norm_num

/-- The C-forest with 11 removed is the only support needed for the one-charge check. -/
theorem window {u i j k l : ℕ} {R X : Finset ℕ} (hu : 32≤u) (sub : X⊆R)
    (pr : ∀ p∈R, p.Prime) (hel : 11∈R\X)
    (glob : (2^(5*u)+1)*2^15*(∏ p∈R,(p+1))=2^(5*u+1)*3^9*(∏ p∈R,p))
    (first : (2^u+1)*(∏ p∈X,(p+1))=2^i*3^j*(∏ p∈X,p))
    (hi : i+k=5*u-14) (hj : j+l=9) :
    j=7 ∧ l=2 ∧ i+11=u ∧ k+3=4*u ∧
    (33:ℚ)/32 < (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) ((R\X).erase 11) ∧
    (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) ((R\X).erase 11) ≤ (33/32)*(1+1/(2:ℚ)^32) := by
  have bx := scalar (fun p h => (pr p (sub h)).pos) first
  push_cast at bx
  have g := scalar (fun p h => (pr p h).pos) glob
  push_cast at g
  rw [pow_succ] at g
  have total : (2:ℚ)^14*(2^(5*u)+1)*(fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) X*(fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) (R\X)=3^9*2^(5*u) := by
    rw [mul_assoc,wt_sdiff sub]
    linear_combination g/2
  have ys := eleven_weight hel
  have yl (Y : Finset ℕ) := weight_one_le Y
  have yw : 12/11 ≤ (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) (R\X) := by rw [ys]; linarith [yl ((R\X).erase 11)]
  obtain ⟨a,b,c,d,e,f⟩ := phases hu hi hj bx total (yl X) yw
  rw [ys] at e f
  exact ⟨a,b,c,d,by linarith,by linarith⟩

end ThirteenPhase

/- The small forbidden residue classes needed for an 11-seed. -/
namespace ThirteenPhase

lemma eleven_seed_index {a : ℕ} (hd : 11∣2^a+1) : a%10=5 := by
  have cycle : 2^a ≡ 2^(a%10) [MOD 11] := by
    calc 2^a = (2^10)^(a/10)*2^(a%10) := by
              rw [←pow_mul,←pow_add]; congr 1; omega
         _ ≡ 1^(a/10)*2^(a%10) [MOD 11] :=
              ((show 2^10 ≡ 1 [MOD 11] by decide).pow _).mul_right _
         _ = _ := by simp
  have small := Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have table : ∀ t : Fin 10, 11∣2^t.val+1 → t.val=5 := by
    intro ⟨t,ht⟩; dsimp; interval_cases t <;> norm_num
  exact table ⟨a%10,by omega⟩ small


lemma large_odd_core {a : ℕ} (floor : 16≤a) (ban : ∀ d∈({9,11,13,15,17,19,21,25,29,35,115,155} : Finset ℕ), a%(2*d)≠d)
    (seed : 11∣2^a+1) : ∃ u : ℕ, a=5*u ∧ Odd u ∧ ¬5∣u ∧ 32≤u := by
  have mod := eleven_seed_index seed
  let u := a/5
  have f : a=5*u := by dsimp [u]; omega
  have odd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have no : ¬5∣u := by
    have avoid := ban 25 (by decide)
    rintro ⟨k,hk⟩
    have um := Nat.odd_iff.mp odd
    omega
  refine ⟨u,f,odd,no,?_⟩
  by_contra! sm
  have table : ∀ i : Fin 32, 16≤5*i.val → Odd i.val →
      ∃ d∈({9,11,13,15,17,19,21,25,29,35,115,155} : Finset ℕ), (5*i.val)%(2*d)=d := by decide +kernel
  obtain ⟨d,mem,bad⟩ := table ⟨u,sm⟩ (show 16≤5*u by omega) odd
  exact ban d mem (by simpa only [f] using bad)

end ThirteenPhase

/- The fixed, one-charge finite forest forced by any putative 11-seed. -/
namespace ThirteenPhase
open Finset

/-- An 11-seed with an admissible exponent would realize this universal forest gap. -/
theorem one_charge_witness {a : ℕ} {R : Finset ℕ} (floor : 16≤a)
    (ban : ∀ d∈({9,11,13,15,17,19,21,25,29,35,115,155} : Finset ℕ), a%(2*d)≠d)
    (pr : ∀ p∈R, p.Prime ∧ p≠2 ∧ p≠3)
    (glob : (2^a+1)*2^15*(∏ p∈R,(p+1))=2^(a+1)*3^9*(∏ p∈R,p))
    (seed : 11∣2^a+1) : ∃ S : Finset ℕ,
    (∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, c∣p+1 → c∈S) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, ∀ q∈S, c∣p+1 → c∣q+1 → p=q) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, ¬c*c∣p+1) ∧
    (∑ p∈S,(p+1).factorization 3)≤1 ∧
    (33:ℚ)/32 < (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) S ∧ (fun S : Finset ℕ => ∏ p∈S, (1+1/(p:ℚ))) S ≤ (33/32)*(1+1/(2:ℚ)^32) := by
  obtain ⟨u,form,odd,no5,hu⟩ := large_odd_core floor ban seed
  subst a
  obtain ⟨X,sub,i,j,k,l,hel,first,last,hi,hj⟩ := ThirteenEleven.forest_split odd no5 pr glob
  obtain ⟨_,two,_,_,low,high⟩ := window hu sub (fun p h => (pr p h).1) hel glob first hi hj
  have eleven := ThirteenEleven.eleven_in_second_source odd no5
  have base (p : ℕ) (hp : p∈R\X) := pr p (Finset.sdiff_subset hp)
  obtain ⟨child,uniq,square,_⟩ := ThirteenEleven.erased_forest_facts (fun p h => (base p h).1) last eleven
  have cost := (ThirteenEleven.erase_eleven (fun p h => ⟨(base p h).1,(base p h).2.2⟩) hel eleven last).2.2 two
  exact ⟨(R\X).erase 11,fun p h => base p (Finset.mem_of_mem_erase h),child,uniq,square,cost,low,high⟩

end ThirteenPhase

/- The saturated equation is due to npnelson (#41677). Three levels of
Graham predecessors suffice to remove 43 as a separate residual option.
The finite certificate checks the predecessor weights with kernel arithmetic. -/
namespace OMA.E1052.Thirteen
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B step_ge)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen mersenne_bound zleaf_form)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem residual_three {a : ℕ} {R : Finset ℕ} (ha : 14 ≤ a)
    (primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (balance : (2^a+1)*2^15*(∏ p ∈ R, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ R, p))
    (budget : (∑ p ∈ R, (p+1).factorization 3) ≤ 9) :
    23 ∈ R ∨ 31 ∈ R ∨ 47 ∈ R := by
  classical
  let ratio (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)
  let weight (p : ℕ) : ℚ :=
    if p = 11 then 22427/20000 else
    if p = 43 then 10279041/10000000 else
    if p = 53 then 2566337/2500000 else
    if p = 71 then 254717/250000 else
    if p = 107 then 81/80 else
    if p = 127 then 10093459/10000000 else
    if p = 191 then 1257093/1250000 else
    if p = 211 then 629703/625000 else
    if p = 257 then 5022713/5000000 else
    if p = 283 then 1004717/1000000 else
    if p = 383 then 627451/625000 else
    if p = 421 then 10027723/10000000 else
    if p = 761 then 10014603/10000000 else ratio p
  let cut (p : ℕ) : ℕ :=
    if p = 11 then 73 else
    if p = 43 then 442 else
    if p = 53 then 267 else
    if p = 71 then 425 else
    if p = 107 then 641 else
    if p = 127 then 1371 else
    if p = 191 then 4583 else
    if p = 211 then 723 else
    if p = 257 then 3083 else
    if p = 283 then 1697 else
    if p = 383 then 1531 else
    if p = 421 then 5051 else
    if p = 761 then 13696 else 2
  let special : Finset ℕ := {11,43,53,71,107,127,191,211,257,283,383,421,761}
  let slope : ℚ := 251/250
  let bonus (p : ℕ) : ℚ :=
    if p = 11 then 1116883/1000000 else
    if p = 53 then 1014315/1000000 else
    if p = 71 then 1010766/1000000 else
    if p = 107 then 1000447/1000000 else
    if p = 191 then 1001668/1000000 else 1
  have generic {c : ℕ} (hc : c ∉ special) : weight c = ratio c := by
    simp only [special, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨h11,h43,h53,h71,h107,h127,h191,h211,h257,h283,h383,h421,h761⟩ := hc
    simp [weight, h11, h43, h53, h71, h107, h127, h191, h211, h257, h283, h383, h421, h761]
  have wb {p : ℕ} (hp : p.Prime) :
      1 + 1/(p:ℚ) ≤ weight p ∧ weight p ≤ ratio p := by
    by_cases hs : p ∈ special
    · simp only [special, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals norm_num [weight, ratio]
    · rw [generic hs]
      exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  have bonus_one (p : ℕ) : 1 ≤ bonus p := by
    unfold bonus
    split_ifs <;> norm_num

  have small_leaf_certificate :
      ∀ k : Fin 10, ∀ j : Fin 7, 0 < k.val → 0 < j.val →
      let q := 2^k.val * 3^j.val - 1
      q < 501 → q.Prime → q ∉ ({5,17,23,47} : Finset ℕ) →
      weight q ≤ bonus q * slope^j.val := by
    dsimp [weight, ratio, bonus, slope]
    decide +kernel

  have leaf_ratio {q k j : ℕ} (hq : q.Prime) (avoid : q ∉ ({5,17,23,47} : Finset ℕ))
      (hk : 1 ≤ k) (hj : 1 ≤ j) (eq : q+1 = 2^k * 3^j) :
      weight q ≤ bonus q * slope^((q+1).factorization 3) := by
    have jle : j ≤ (q+1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (eq ▸ dvd_mul_left _ _)
    have sm : weight q ≤ bonus q * slope^j := by
      by_cases low : q < 501
      · have hk' : k < 10 := by
          by_contra! h
          have a := Nat.pow_le_pow_right (by decide : 0 < 2) h
          have b : 2^k ≤ 2^k * 3^j := Nat.le_mul_of_pos_right _ (by positivity)
          omega
        have hj' : j < 7 := by
          by_contra! h
          have a := Nat.pow_le_pow_right (by decide : 0 < 3) h
          have b : 3^j ≤ 2^k * 3^j := Nat.le_mul_of_pos_left _ (by positivity)
          omega
        have h := small_leaf_certificate ⟨k,hk'⟩ ⟨j,hj'⟩ hk hj
        simpa only [← eq, Nat.add_sub_cancel] using h
          (by simpa only [← eq, Nat.add_sub_cancel] using low)
          (by simpa only [← eq, Nat.add_sub_cancel] using hq)
          (by simpa only [← eq, Nat.add_sub_cancel] using avoid)
      · have b := B_anti (by decide : 2 ≤ 501) (by omega : 501 ≤ q)
        calc weight q ≤ ratio q := (wb hq).2
             _ ≤ slope := b.trans_eq (by norm_num [slope])
             _ ≤ slope^j := by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ slope) hj
             _ ≤ bonus q * slope^j := le_mul_of_one_le_left (by positivity) (bonus_one q)
    exact sm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : 1 ≤ slope) jle) (by linarith [bonus_one q]))

  have bonus_product (S : Finset ℕ) :
      (∏ q ∈ S, bonus q) ≤ (1116883/1000000)*(1014315/1000000)*(1010766/1000000)*(1000447/1000000)*(1001668/1000000) := by
    let T : Finset ℕ := {11,53,71,107,191}
    have keep : (∏ q ∈ S ∩ T, bonus q) = ∏ q ∈ S, bonus q := by
      refine Finset.prod_subset Finset.inter_subset_left ?_
      intro q hS hnot
      have outside : q ∉ T := fun h => hnot (Finset.mem_inter.mpr ⟨hS,h⟩)
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at outside
      simp [bonus, outside.1, outside.2.1, outside.2.2.1, outside.2.2.2.1, outside.2.2.2.2]
    rw [← keep]
    apply (Finset.prod_le_prod_of_subset_of_one_le (f := bonus) Finset.inter_subset_right
      (fun q _ => (by linarith [bonus_one q] : 0 ≤ bonus q)) (fun q _ _ => bonus_one q)).trans
    norm_num [T, Finset.prod_insert, bonus]

  by_contra! absent
  have hprime (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 := ⟨(primes p hp).1,(primes p hp).2.1⟩
  have avoid (p : ℕ) (hp : p ∈ R) : p ∉ ({5,17,23,47} : Finset ℕ) := by
    have exc := (primes p hp).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at exc ⊢
    exact ⟨exc.2.1, exc.2.2.2.2.1, fun e => absent.1 (e ▸ hp), fun e => absent.2.2 (e ▸ hp)⟩
  have cut_bounds {c : ℕ} (hc : c ∈ special) :
      2 ≤ cut c ∧ cut c < c*26 ∧
      (1+1/(c:ℚ))*(((cut c:ℚ)+1)/((cut c:ℚ)-1)) ≤ weight c := by
    simp only [special, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [cut, weight, ratio]
  let exceptions : Finset (ℕ × ℕ) := {(11,43),(43,257),(53,211),(71,283),(127,761),(211,421)}
  have near_cases {c : ℕ} (hc : c ∈ special) : ∀ i : Fin 26, let p := c*i.val-1
      p < cut c → (11 ∣ p+1 → c ≤ 11) → p.Prime → (c,p) ∈ exceptions := by
    simp only [special, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have near_weight {c p : ℕ} (edge : (c,p) ∈ exceptions) :
      (1+1/(c:ℚ))*weight p ≤ weight c := by
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at edge
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num [weight, ratio]
  obtain ⟨L, sub, leaf, mass⟩ := master_gen (N := {3}) (K := 3^9) (K' := 2^15) hprime
    (fun q hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      (hq.dvd_of_dvd_pow hd))) (by decide) balance weight
    (fun p hp => wb (hprime p hp).1) (by
      intro p hp c _ hdvd hmin hne
      have prime := (hprime p hp).1
      have upper := (wb prime).2
      by_cases hc : c ∈ special
      · obtain ⟨h2,h26,hbound⟩ := cut_bounds hc
        by_cases far : cut c ≤ p
        · exact step_ge h2 far upper hbound
        obtain ⟨k,hk⟩ := hdvd
        have small : k < 26 := by
          by_contra! larger
          have := Nat.mul_le_mul_left c larger
          omega
        have pv : c*k-1 = p := by omega
        have l := near_cases hc ⟨k,small⟩
        dsimp only at l
        rw [pv] at l
        exact near_weight (l (by omega) (fun h => hmin 11 (by decide) (by decide) (by decide) h) prime)
      · exact (hne (generic hc)).elim)
  let M := L.filter (fun q => ∃ j : ℕ, q+1 = 2^j)
  let U := L.filter (fun q => ¬∃ j : ℕ, q+1 = 2^j)
  let mw (q : ℕ) : ℚ := if q ∈ ({3,7,31} : Finset ℕ) then 1 else weight q
  have mval {q : ℕ} (hq : q ∈ M) : mw q = weight q := by
    have hr := sub (Finset.mem_filter.mp hq).1
    have exc := (primes q hr).2.2
    have hn31 : q ≠ 31 := fun e => absent.2.1 (e ▸ hr)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at exc
    simp [mw, exc.1, exc.2.2.1, hn31]
  have wpos (q : ℕ) (hq : q ∈ R) : 0 < weight q := lt_of_lt_of_le (by positivity) (wb (hprime q hq).1).1
  have mers_w : (∏ q ∈ M, weight q) ≤ (10093459/10000000)*(2048/2047) := by
    rw [← Finset.prod_congr rfl (fun q hq => mval hq)]
    have b := mersenne_bound mw M
      (fun q hq => (hprime q (sub (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => by
        rw [mval hq]
        exact ⟨wpos q (sub (Finset.mem_filter.mp hq).1), (wb (hprime q (sub (Finset.mem_filter.mp hq).1)).1).2⟩)
      (by norm_num [mw, weight, ratio])
    norm_num [mw, weight, ratio] at b ⊢
    exact b
  have smooth :
      (∏ q ∈ U, weight q) ≤ (1116883/1000000)*(1014315/1000000)*(1010766/1000000)*(1000447/1000000)*(1001668/1000000)*slope^9 := by
    have us : U ⊆ R := (Finset.filter_subset ..).trans sub
    calc
      (∏ q ∈ U, weight q) ≤ ∏ q ∈ U, (bonus q * slope^((q+1).factorization 3)) := by
        apply Finset.prod_le_prod (fun q hq => (wpos q (us hq)).le)
        intro q hq
        obtain ⟨hqL, hm⟩ := Finset.mem_filter.mp hq
        obtain ⟨k,j,hk,hj,eq⟩ := zleaf_form Nat.prime_three (by decide)
          (hprime q (us hq)).1 (hprime q (us hq)).2 (leaf q hqL) hm
        exact leaf_ratio (hprime q (us hq)).1 (avoid q (us hq)) hk hj eq
      _ = (∏ q ∈ U, bonus q) * slope^(∑ q ∈ U, (q+1).factorization 3) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul (bonus_product _) (pow_le_pow_right₀ (by norm_num : 1 ≤ slope)
        ((Finset.sum_le_sum_of_subset us).trans budget)) (by positivity) (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ j : ℕ, q+1 = 2^j) weight] at mass
  have total := mul_le_mul mers_w smooth
    (Finset.prod_nonneg (fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le)) (by norm_num)
  have pow : (2:ℚ)^14 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have upper := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^14) pow
  have sz := mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_left upper 1)
    (by norm_num : (0:ℚ) ≤ ((2^15:ℕ):ℚ)/(3^9:ℕ))) total
    (mul_nonneg (Finset.prod_nonneg fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le)
      (Finset.prod_nonneg fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le))
    (by norm_num)
  rw [add_comm (1 / (2:ℚ)^a) 1] at sz
  have impossible := mass.trans sz
  norm_num [slope] at impossible


end OMA.E1052.Thirteen

/- Apply the three-prime alternative using just the saturated equation.
The valuation estimates used here are adapted from npnelson’s #41677. -/
namespace OMA.E1052.Thirteen
open Finset

private theorem triple_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^15*∏ p ∈ R,(p+1) = 2^(a+1)*3^9*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 9 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*3^9*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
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
    Nat.factorization_prod_apply hnq, Nat.factorization_pow_self Nat.prime_three, htwo, hz] at v
  simpa using v

theorem residual_three_from_balance {a : ℕ} {R : Finset ℕ}
    (primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (balance : (2^a+1)*2^15*(∏ p ∈ R, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ R, p)) :
    23 ∈ R ∨ 31 ∈ R ∨ 47 ∈ R := by
  have hd : 2^15 ∣ 2^(a+1)*3^9*∏ q ∈ R, q := by
    rw [← balance]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hnq (q : ℕ) (hq : q ∈ R) := (primes q hq).1.ne_zero
  have hnp : (∏ q ∈ R, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by norm_num : 2^15 ≠ 0) (by positivity)).mpr hd 2
  have hz : ∑ q ∈ R, q.factorization 2 = 0 := Finset.sum_eq_zero fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (primes q hq).2.1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (primes q hq).1).mp hd).symm)
  have h3 : (3^9).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, Nat.factorization_pow_self Nat.prime_two, hz, h3] at v
  refine residual_three (by omega) primes balance (triple_three_budget ?_ balance)
  intro p hp
  exact ⟨(primes p hp).1, fun e => (primes p hp).2.2 (Finset.mem_insert.mpr (Or.inl e))⟩

end OMA.E1052.Thirteen

/- Exact successor cancellation in the exponent-thirteen remainder. -/
namespace ThirteenEleven

open Finset

theorem erase_member_balance {T : Finset ℕ} {m U V : ℕ} (hm : m∈T)
    (E : U*(∏ p∈T,(p+1)) = V*(∏ p∈T,p)) :
    U*(m+1)*(∏ p∈T.erase m,(p+1)) = V*m*(∏ p∈T.erase m,p) := by
  rw [← Finset.mul_prod_erase T (fun p : ℕ => p+1) hm,
      ← Finset.mul_prod_erase T (fun p : ℕ => p) hm] at E
  simpa only [mul_assoc] using E

theorem strip43 {T : Finset ℕ} {F a : ℕ} (hm : 43∈T)
    (E : F*2^17*(∏ p∈T,(p+1)) = 2^(a+1)*(3^8*11)*(∏ p∈T,p)) :
    F*2^19*(∏ p∈T.erase 43,(p+1)) = 2^(a+1)*(3^8*43)*(∏ p∈T.erase 43,p) := by
  have erased := erase_member_balance hm E
  nlinarith only [erased]

theorem strip31 {T : Finset ℕ} {F a : ℕ} (hm : 31∈T)
    (E : F*2^17*(∏ p∈T,(p+1)) = 2^(a+1)*(3^8*11)*(∏ p∈T,p)) :
    F*2^22*(∏ p∈T.erase 31,(p+1)) = 2^(a+1)*(3^8*11*31)*(∏ p∈T.erase 31,p) := by
  have erased := erase_member_balance hm E
  nlinarith only [erased]

theorem strip23 {T : Finset ℕ} {F a : ℕ} (hm : 23∈T)
    (E : F*2^17*(∏ p∈T,(p+1)) = 2^(a+1)*(3^8*11)*(∏ p∈T,p)) :
    F*2^20*(∏ p∈T.erase 23,(p+1)) = 2^(a+1)*(3^7*11*23)*(∏ p∈T.erase 23,p) := by
  have erased := erase_member_balance hm E
  nlinarith only [erased]

theorem strip47 {T : Finset ℕ} {F a : ℕ} (hm : 47∈T)
    (E : F*2^17*(∏ p∈T,(p+1)) = 2^(a+1)*(3^8*11)*(∏ p∈T,p)) :
    F*2^21*(∏ p∈T.erase 47,(p+1)) = 2^(a+1)*(3^7*11*47)*(∏ p∈T.erase 47,p) := by
  have erased := erase_member_balance hm E
  nlinarith only [erased]

private theorem eleven_free_rhs {T : Finset ℕ} {a k : ℕ} (pr : ∀ p∈T, p.Prime)
    (off : 11∉T) (nk : ¬11∣k) : ¬11∣2^(a+1)*k*(∏ p∈T,p) := by
  have hp : Nat.Prime 11 := by decide
  intro h
  rcases hp.dvd_mul.mp h with scaled|den
  · rcases hp.dvd_mul.mp scaled with two|coeff
    · exact (by decide : ¬11∣2) (hp.dvd_of_dvd_pow two)
    · exact nk coeff
  · obtain ⟨p,mem,pd⟩ := hp.prime.exists_mem_finset_dvd den
    exact off (((Nat.prime_dvd_prime_iff_eq hp (pr p mem)).mp pd).symm ▸ mem)

/-- Exactly one successor must supply 11 when the initial source does not. -/
theorem eleven_supplier_unique {T : Finset ℕ} {F a : ℕ}
    (pr : ∀ p∈T,p.Prime) (off : 11∉T) (seed : ¬11∣F)
    (E : F*2^17*(∏ p∈T,(p+1)) = 2^(a+1)*(3^8*11)*(∏ p∈T,p)) :
    ∃! p : ℕ, p∈T ∧ 11∣p+1 := by
  have hp : Nat.Prime 11 := by decide
  have scaled : F*2^17*(∏ p∈T,(p+1)) = 11*(2^(a+1)*3^8*(∏ p∈T,p)) := by rw [E]; ring
  have one : 11∣F*2^17*(∏ p∈T,(p+1)) := scaled ▸ dvd_mul_right _ _
  have two : ¬11*11∣F*2^17*(∏ p∈T,(p+1)) := by
    rw [scaled]
    exact fun h => eleven_free_rhs pr off (by decide : ¬11∣3^8)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<11) h)
  have right := (hp.dvd_mul.mp one).resolve_left (fun hd =>
    (hp.dvd_mul.mp hd).elim seed (by decide : ¬11∣2^17))
  obtain ⟨p,mem,pd⟩ := hp.prime.exists_mem_finset_dvd right
  refine ⟨p,⟨mem,pd⟩,?_⟩
  rintro q ⟨mq,qd⟩
  by_contra ne
  have sub : ({q,p} : Finset ℕ) ⊆ T := by
    exact Finset.insert_subset_iff.mpr ⟨mq,Finset.singleton_subset_iff.mpr mem⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r+1) sub
  rw [Finset.prod_pair ne] at both
  exact two (((mul_dvd_mul qd pd).trans both).mul_left _)

/-- The successor 44 accounts for the entire 11 on the right. -/
theorem strip43_no_eleven {T : Finset ℕ} {F a : ℕ}
    (pr : ∀ p∈T,p.Prime) (off : 11∉T) (hm : 43∈T)
    (E : F*2^17*(∏ p∈T,(p+1)) = 2^(a+1)*(3^8*11)*(∏ p∈T,p)) :
    ¬11∣F ∧ ∀ p∈T.erase 43, ¬11∣p+1 := by
  have clean := eleven_free_rhs (a:=a) (T:=T.erase 43) (fun p h => pr p (Finset.mem_of_mem_erase h))
    (fun h => off (Finset.mem_of_mem_erase h)) (by decide : ¬11∣3^8*43)
  rw [← strip43 hm E] at clean
  refine ⟨fun seed => clean ((seed.mul_right _).mul_right _),?_⟩
  intro p h edge
  exact clean ((edge.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) h)).mul_left _)

end ThirteenEleven

/- Bookkeeping for removing the source 11 and one further compulsory factor. -/
namespace ThirteenPhase
open Finset

lemma erase_eleven_balance {a : ℕ} {R : Finset ℕ} (eleven : 11∈R)
    (E : (2^a+1)*2^15*(∏ p∈R,(p+1))=2^(a+1)*3^9*(∏ p∈R,p)) :
    (2^a+1)*2^17*(∏ p∈R.erase 11,(p+1))=2^(a+1)*(3^8*11)*(∏ p∈R.erase 11,p) := by
  have shifted := mul_prod_erase R (fun p : ℕ => p+1) eleven
  have den := mul_prod_erase R (fun p : ℕ => p) eleven
  rw [←shifted,←den] at E
  nlinarith only [E]

lemma inherit_supplier {T : Finset ℕ} {m : ℕ} (no : ¬11∣m+1)
    (sup : ∃! p : ℕ, p∈T ∧ 11∣p+1) : ∃! q : ℕ, q∈T.erase m ∧ 11∣q+1 := by
  obtain ⟨q,⟨mem,div⟩,one⟩ := sup
  have ne : q≠m := by rintro rfl; exact no div
  exact ⟨q,⟨Finset.mem_erase.mpr ⟨ne,mem⟩,div⟩,fun z hm => one z ⟨Finset.mem_of_mem_erase hm.1,hm.2⟩⟩

end ThirteenPhase

/- The residual forest of the tenth-cyclotomic seed, after 11 is removed.
The graph path and Mersenne estimates in the merged ancestor are @adammcarter's.
The squarefree subproduct argument is @aroth01's; the finite successor sieve
adapts @physbuzz's construction. Here 3 has budget at most one and can absorb
at most one path endpoint. The 100000 cutoff, the 55-prime cover, the 234 budget-
compatible initial segments, and their terminal rational inequalities are new.
All coefficients and proper factors are checked by Lean's kernel. -/

namespace PhiTenLaw
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32768 in
theorem metric {S : Finset ℕ}
    (prime : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, c∣p+1 → c∈S)
    (unique : ∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, ∀ q∈S, c∣p+1 → c∣q+1 → p=q)
    (budget : (∑ p∈S, (p+1).factorization 3)≤1)
    (upper : (∏ p∈S, (1+1/(p:ℚ)))≤((33:ℚ)/32)*(1+1/(2:ℚ)^32)) :
    (∀ p∈S, 32<p) ∧ (∀ p∈S, ∀ q∈S, 3∣p+1 → 3∣q+1 → p=q) ∧ (let T:=S.filter (·≤100000)
    (∏ p∈S, (1+1/(p:ℚ))) ≤ (∏ p∈T, (1+1/(p:ℚ)))*
      ((100002:ℚ)/100000)^(T.card+1)*((100002:ℚ)/99998)) := by
  let weight (P : Finset ℕ) : ℚ := ∏ p∈P, (1+1/(p:ℚ))
  let cap : ℚ := (33/32)*(1+1/2^32)
  change weight S≤cap at upper
  have weight_mono {T S : Finset ℕ} (ss : T ⊆ S) : weight T ≤ weight S := by
    apply Finset.prod_le_prod_of_subset_of_one_le ss
    · intro p _
      positivity
    · intro p _ _
      have : 0 ≤ 1 / (p:ℚ) := by positivity
      linarith

  have large {p : ℕ} (hp : p∈S) : 32<p := by
    by_contra! no
    have ne : p≠32 := by rintro rfl; exact (by norm_num : ¬Nat.Prime 32) (prime _ hp).1
    have p' : (p:ℚ) ≤ 31 := by exact_mod_cast (show p≤31 by omega)
    have pp : (0:ℚ)<p := by exact_mod_cast (prime _ hp).1.pos
    have low := (weight_mono (Finset.singleton_subset_iff.mpr hp)).trans upper
    simp only [weight,Finset.prod_singleton] at low
    have e : (1:ℚ)/31 ≤ 1/p := one_div_le_one_div_of_le pp p'
    norm_num [cap] at low
    simp only [one_div] at e
    linarith

  have three_unique {p q : ℕ} (hp : p∈S) (hq : q∈S)
      (dp : 3∣p+1) (dq : 3∣q+1) : p=q := by
    by_contra ne
    have ss : ({p,q}:Finset ℕ) ⊆ S := by simpa [Finset.insert_subset_iff] using And.intro hp hq
    have sum := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ => (p+1).factorization 3) ss
      (fun _ _ _ => Nat.zero_le _)).trans budget
    rw [Finset.sum_pair ne] at sum
    have := Nat.prime_three.factorization_pos_of_dvd (by omega) dp
    have := Nat.prime_three.factorization_pos_of_dvd (by omega) dq
    omega

  have frontier :
      let T:=S.filter (·≤100000)
      weight S ≤ weight T*((100002:ℚ)/100000)^(T.card+1)*((100002:ℚ)/99998) := by
    classical
    let T:=S.filter (·≤100000)
    let U:=S.filter (fun q => ¬q≤100000)
    let β:=fun q:ℕ => ((q:ℚ)+1)/(q-1)
    obtain ⟨g,hg⟩:=exists_child (∅:Finset ℕ)
    let R:=U.filter (fun q => g q ∉ U)
    have up {q} (hq : q∈U) := (mem_filter.mp hq).1
    have big {q} (hq : q∈U) : 100001≤q := by have := (mem_filter.mp hq).2; omega
    have ru {q} (hq : q∈R) := (mem_filter.mp hq).1
    have cp {q} (hq : q∈S) (hn : g q≠1) : (g q).Prime ∧ g q≠2 ∧ 2*g q≤q+1 := by
      obtain ⟨pr,n2,_⟩ := (hg q).2.2.1 hn
      exact ⟨pr,n2,two_mul_le pr n2 (prime _ hq).1 (prime _ hq).2.1 (hg q).1⟩
    have none {q} (hq : g q∈U) : g q≠1 := (prime _ (up hq)).1.ne_one
    have inj {p q} (hp : p∈U) (hq : q∈U) (hn : g p≠1) (e : g p=g q) : p=q := by
      obtain ⟨pr,n2,_⟩:=cp (up hp) hn
      by_cases three : g p=3
      · exact three_unique (up hp) (up hq) (three ▸ (hg p).1) ((e.symm.trans three) ▸ (hg q).1)
      · exact unique _ pr n2 three _ (up hp) _ (up hq) (hg p).1 (e ▸ (hg q).1)
    have path : (∏ q ∈ U, (1+1/(q:ℚ))) ≤ ∏ q ∈ R, β q := by
      apply path_bound g β U.card U rfl (fun q hq => (prime q (up hq)).1.pos)
      · intro q hq hgu
        obtain ⟨pr,_,hh⟩:=cp (up hq) (none hgu)
        have := pr.two_le
        omega
      · exact fun _ hp _ hq hgu eq => inj hp hq (none hgu) eq
      · exact fun q hq => one_add_le_B (prime q (up hq)).1.two_le
      · intro q hq hgu
        obtain ⟨pr,_,hh⟩:=cp (up hq) (none hgu)
        exact B_step pr.two_le hh
    let A:=R.filter (fun q => g q≠1)
    let D:=R.filter (fun q => ¬g q≠1)
    have maps {q} (hq : q∈A) : g q∈insert 3 T := by
      obtain ⟨hr,hn⟩:=mem_filter.mp hq
      obtain ⟨pr,n2,_⟩:=cp (up (ru hr)) hn
      by_cases eq : g q=3
      · simp [eq]
      · have cs:=child _ pr n2 eq q (up (ru hr)) (hg q).1
        have co : ¬ g q∈U := (mem_filter.mp hr).2
        have le : g q≤100000 := by by_contra no; exact co (mem_filter.mpr ⟨cs,no⟩)
        exact mem_insert_of_mem (mem_filter.mpr ⟨cs,le⟩)
    have injA : Set.InjOn g (↑A : Set ℕ) :=
      fun _ hp _ hq e => inj (ru (mem_filter.mp hp).1) (ru (mem_filter.mp hq).1) (mem_filter.mp hp).2 e
    have cardA : A.card≤T.card+1 := calc
      _=(A.image g).card := (Finset.card_image_of_injOn injA).symm
      _≤(insert 3 T).card := Finset.card_le_card (fun _ hv => by
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
        exact maps hq)
      _≤_ := Finset.card_insert_le _ _
    have nonneg {q} (hq : q∈R) : 0≤β q := by
      have t : (2:ℚ)≤q := by exact_mod_cast (prime _ (up (ru hq))).1.two_le
      exact div_nonneg (by positivity) (by linarith)
    have massA : (∏ q∈A, β q) ≤ ((100002:ℚ)/100000)^(T.card+1) := calc
      _ ≤ ∏ _q∈A, ((100002:ℚ)/100000) := Finset.prod_le_prod
        (fun _ hq => nonneg (mem_filter.mp hq).1)
        (fun _ hq => by
          apply (B_anti (a:=100001) (by decide) (big (ru (mem_filter.mp hq).1))).trans
          norm_num)
      _ = _ ^ A.card := by rw [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) cardA
    have shape {q} (hd : q∈D) : ∃ k, q+1=2^k := by
      obtain ⟨hr,hn⟩:=mem_filter.mp hd
      obtain ⟨k,d,no,hd⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
      have on : d=1 := by
        by_contra ne
        have pr:=Nat.minFac_prime ne
        have dv:=Nat.minFac_dvd d
        have n2 : d.minFac≠2 := fun eq => no (eq ▸ dv)
        have bad: d.minFac∈(∅:Finset ℕ) := (hg q).2.1 (not_not.mp hn) _ pr n2 (hd ▸ dv.mul_left _)
        simp at bad
      exact ⟨k,by simpa [on] using hd⟩
    have massD : (∏ q∈D, β q) ≤ ((100002:ℚ)/99998) := by
      apply (tail_bound D.card D 100001 rfl (by decide) (fun _ hq => big (ru (mem_filter.mp hq).1)) ?_).trans
      · norm_num
      · intro q hq r hr hqr
        obtain ⟨k,hk⟩:=shape hq
        obtain ⟨l,hl⟩:=shape hr
        have kl : k<l := by
          by_contra! no
          have := Nat.pow_le_pow_right (by decide : 0<2) no
          omega
        have t:=Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤l by omega)
        rw [pow_succ] at t
        omega
    have all : (∏ q∈U, (1+1/(q:ℚ))) ≤ ((100002:ℚ)/100000)^(T.card+1)*((100002:ℚ)/99998) := by
      apply path.trans
      rw [←Finset.prod_filter_mul_prod_filter_not R (fun q => g q≠1) β]
      exact mul_le_mul massA massD (Finset.prod_nonneg fun _ hq => nonneg (mem_filter.mp hq).1) (by positivity)
    have split := Finset.prod_filter_mul_prod_filter_not S (fun q => q≤100000) (fun q => (1+1/(q:ℚ)))
    change weight S ≤ weight T * _ ^ (T.card+1) * _
    rw [mul_assoc]
    change weight S ≤ weight T * (((100002:ℚ)/100000)^(T.card+1)*((100002:ℚ)/99998))
    dsimp only [weight]
    rw [←split]
    exact mul_le_mul_of_nonneg_left all (Finset.prod_nonneg fun _ _ => by positivity)
  exact ⟨fun _ hp => large hp, fun _ hp _ hq => three_unique hp hq, frontier⟩
end PhiTenLaw

namespace PhiTenLaw
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32768 in
theorem finite {S : Finset ℕ}
    (prime : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, c∣p+1 → c∈S)
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, ¬c*c∣p+1)
    (budget : (∑ p∈S, (p+1).factorization 3)≤1)
    (low32 : ∀ p∈S, 32<p) : ∀ q∈S, q≤100000 → q∈([47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047] : List ℕ) := by
  let subProdsLe (N : ℕ) (s : List ℕ) : List ℕ :=
    s.foldr (fun c t => t ++ (t.map (fun d => c*d)).filter (fun d => decide (d≤N))) [1]
  have subCons (N c : ℕ) (s : List ℕ) : subProdsLe N (c::s)=
      subProdsLe N s ++ ((subProdsLe N s).map (fun d=>c*d)).filter (fun d=>decide (d≤N)) := rfl
  have mem_subProdsLe (N : ℕ) (l : List ℕ) : (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
      d ∈ subProdsLe N l := by
    induction l with
    | nil =>
      intro _ d hd _
      rw [List.prod_nil, Nat.dvd_one] at hd
      rw [hd]
      exact List.mem_singleton.mpr rfl
    | cons c t ih =>
      intro hl d hd hdN
      have hc : c.Prime := hl c List.mem_cons_self
      have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rw [List.prod_cons] at hd
      rw [subCons]
      rw [List.mem_append, List.mem_filter, List.mem_map]
      by_cases hcd : c ∣ d
      · obtain ⟨d', rfl⟩ := hcd
        have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
        exact Or.inr ⟨⟨d', ih ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
          decide_eq_true hdN⟩
      · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
        rw [mul_comm] at hd
        exact Or.inl (ih ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)
  have dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
      (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
    rcases k with _ | _ | k
    · rw [pow_zero]
      exact one_dvd _
    · rw [zero_add, pow_one] at hck ⊢
      exact h c hc hck
    · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)




  have cover_of_sieve
      (A : List ℕ) (pa : ∀ c∈A, c.Prime)
      (test : ∀ d∈subProdsLe 100001 A, ∀ i<17, ∀ j<2,
          let q:=2^i*3^j*d-1
          q≤100000 → 32<q → q.Prime → q∈A) :
      ∀ q∈S, q≤100000 → q∈A := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hq hB
      obtain ⟨pr,n2,_⟩:=prime q hq
      obtain ⟨i,u,hu,e1⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
      have u0 : u≠0 := by rintro rfl; simp at e1
      obtain ⟨j,d,hd,e2⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=u) u0 3 (by decide)
      have eqn : q+1=2^i*3^j*d := by rw [e1,e2]; ring
      have dd : d∣q+1 := ⟨2^i*3^j,by rw [eqn]; ring⟩
      have exclusive (c : ℕ) (hcd : c∣d) : c≠2 ∧ c≠3 :=
        ⟨fun e => hu (by rw [e2]; exact (e ▸ hcd).mul_left _), fun e => hd (e ▸ hcd)⟩
      have candidates (c : ℕ) (hc : c.Prime) (hcd : c∣d) : c∈A := by
        obtain ⟨hc2,hc3⟩:=exclusive c hcd
        have hcp:=hcd.trans dd
        have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hc hc2 pr n2 hcp
        have := hc.two_le
        exact ih c (by omega) (child c hc hc2 hc3 q hq hcp) (by omega)
      have dt:=dvd_of_primes (D:=A.prod) (d:=d)
        (fun c hc cc => by
          obtain ⟨hc2,hc3⟩:=exclusive c ((Dvd.intro c rfl : c∣c*c).trans cc)
          exact square c hc hc2 hc3 q hq (cc.trans dd))
        (fun c hc cd => List.dvd_prod (candidates c hc cd))
      have inD:=mem_subProdsLe 100001 A pa d dt ((Nat.le_of_dvd (by omega) dd).trans (by omega))
      have idv : 2^i∣q+1 := ⟨3^j*d,by rw [eqn];ring⟩
      have jdv : 3^j∣q+1 := ⟨2^i*d,by rw [eqn];ring⟩
      have il : i<17 := by
        by_contra! no
        have e:=(Nat.pow_le_pow_right (by decide : 0<2) no).trans (Nat.le_of_dvd (by omega) idv)
        norm_num at e
        omega
      have jl : j<2 := by
        have e:=(Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp jdv
        have f:=Finset.single_le_sum (f:=fun t:ℕ => (t+1).factorization 3) (fun _ _=>Nat.zero_le _) hq
        exact (e.trans (f.trans budget)).trans_lt (by decide)
      have chk:=test d inD i il j jl
      dsimp only at chk
      rw [show 2^i*3^j*d-1=q by omega] at chk
      exact chk hB (low32 _ hq) pr

  let compositeWitness (f : List ℕ) (q : ℕ) : Bool :=
    f.any fun r => decide (1<r ∧ r<q) && (q%r==0)
  have composite_excludes {q : ℕ} {f : List ℕ} (hp : q.Prime)
      (hh : compositeWitness f q=true) : False := by
    obtain ⟨r,_,hr⟩:=List.any_eq_true.mp hh
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
    obtain ⟨⟨_,hlt⟩,hz⟩:=hr
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with e|e <;> omega
  let goodRow (A f : List ℕ) (d : ℕ) : Bool :=
    (List.range 17).all fun i => (List.range 2).all fun j =>
      let q:=2^i*3^j*d-1
      if q≤100000 ∧ 32<q ∧ q∉A then compositeWitness f q else true

  have checked_cover
      (A : List ℕ) (pa : ∀ c∈A, c.Prime)
      (test : ∀ d∈subProdsLe 100001 A, ∃ f, goodRow A f d=true) :
      ∀ q∈S, q≤100000 → q∈A := by
    apply cover_of_sieve A pa
    intro d hd i hit j hjt q hb hl hp
    by_contra no
    obtain ⟨f,hf⟩:=test d hd
    have check:=List.all_eq_true.mp (List.all_eq_true.mp hf i (List.mem_range.mpr hit))
      j (List.mem_range.mpr hjt)
    change (if q≤100000 ∧ 32<q ∧ q∉A then compositeWitness f q else true)=true at check
    rw [if_pos ⟨hb,hl,no⟩] at check
    exact composite_excludes hp check


  let candidates : List ℕ := [47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]

  have prime47 : Nat.Prime 47 := by norm_num

  have prime127 : Nat.Prime 127 := by norm_num

  have prime191 : Nat.Prime 191 := by norm_num

  have prime281 : Nat.Prime 281 := by norm_num

  have prime383 : Nat.Prime 383 := by norm_num

  have prime563 : Nat.Prime 563 := by norm_num

  have prime751 : Nat.Prime 751 := by norm_num

  have prime761 : Nat.Prime 761 := by norm_num

  have prime1123 : Nat.Prime 1123 := by norm_num

  have prime1523 : Nat.Prime 1523 := by norm_num

  have prime1531 : Nat.Prime 1531 := by norm_num

  have prime2251 : Nat.Prime 2251 := by norm_num

  have prime2297 : Nat.Prime 2297 := by norm_num

  have prime3061 : Nat.Prime 3061 := by norm_num

  have prime3371 : Nat.Prime 3371 := by norm_num

  have prime4583 : Nat.Prime 4583 := by norm_num

  have prime6007 : Nat.Prime 6007 := by norm_num

  have prime6091 : Nat.Prime 6091 := by norm_num

  have prime6121 : Nat.Prime 6121 := by norm_num

  have prime6143 : Nat.Prime 6143 := by norm_num

  have prime6737 : Nat.Prime 6737 := by norm_num

  have prime8191 : Nat.Prime 8191 := by norm_num

  have prime9007 : Nat.Prime 9007 := by norm_num

  have prime9011 : Nat.Prime 9011 := by norm_num

  have prime9137 : Nat.Prime 9137 := by norm_num

  have prime9187 : Nat.Prime 9187 := by norm_num

  have prime12241 : Nat.Prime 12241 := by norm_num

  have prime13487 : Nat.Prime 13487 := by norm_num

  have prime13781 : Nat.Prime 13781 := by norm_num

  have prime16381 : Nat.Prime 16381 := by norm_num

  have prime18013 : Nat.Prime 18013 := by norm_num

  have prime18047 : Nat.Prime 18047 := by norm_num

  have prime18371 : Nat.Prime 18371 := by norm_num

  have prime24481 : Nat.Prime 24481 := by norm_num

  have prime24571 : Nat.Prime 24571 := by norm_num

  have prime26947 : Nat.Prime 26947 := by norm_num

  have prime26951 : Nat.Prime 26951 := by norm_num

  have prime27011 : Nat.Prime 27011 := by norm_num

  have prime36527 : Nat.Prime 36527 := by norm_num

  have prime36551 : Nat.Prime 36551 := by norm_num

  have prime36671 : Nat.Prime 36671 := by norm_num

  have prime36767 : Nat.Prime 36767 := by norm_num

  have prime36857 : Nat.Prime 36857 := by norm_num

  have prime48767 : Nat.Prime 48767 := by norm_num

  have prime48991 : Nat.Prime 48991 := by norm_num

  have prime53861 : Nat.Prime 53861 := by norm_num

  have prime53951 : Nat.Prime 53951 := by norm_num

  have prime55127 : Nat.Prime 55127 := by norm_num

  have prime72031 : Nat.Prime 72031 := by norm_num

  have prime73091 : Nat.Prime 73091 := by norm_num

  have prime73327 : Nat.Prime 73327 := by norm_num

  have prime73483 : Nat.Prime 73483 := by norm_num

  have prime79241 : Nat.Prime 79241 := by norm_num

  have prime97927 : Nat.Prime 97927 := by norm_num

  have prime98047 : Nat.Prime 98047 := by norm_num

  have candidates_prime : ∀ q∈candidates, q.Prime := by
    intro q hq
    simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime47
    · exact prime127
    · exact prime191
    · exact prime281
    · exact prime383
    · exact prime563
    · exact prime751
    · exact prime761
    · exact prime1123
    · exact prime1523
    · exact prime1531
    · exact prime2251
    · exact prime2297
    · exact prime3061
    · exact prime3371
    · exact prime4583
    · exact prime6007
    · exact prime6091
    · exact prime6121
    · exact prime6143
    · exact prime6737
    · exact prime8191
    · exact prime9007
    · exact prime9011
    · exact prime9137
    · exact prime9187
    · exact prime12241
    · exact prime13487
    · exact prime13781
    · exact prime16381
    · exact prime18013
    · exact prime18047
    · exact prime18371
    · exact prime24481
    · exact prime24571
    · exact prime26947
    · exact prime26951
    · exact prime27011
    · exact prime36527
    · exact prime36551
    · exact prime36671
    · exact prime36767
    · exact prime36857
    · exact prime48767
    · exact prime48991
    · exact prime53861
    · exact prime53951
    · exact prime55127
    · exact prime72031
    · exact prime73091
    · exact prime73327
    · exact prime73483
    · exact prime79241
    · exact prime97927
    · exact prime98047

  have products0 : subProdsLe 100001 []=[1] := rfl

  have products1 : subProdsLe 100001 [98047]=[1,98047] := by
    rw [subCons,products0]
    decide +kernel

  have products2 : subProdsLe 100001 [97927,98047]=[1,98047,97927] := by
    rw [subCons,products1]
    decide +kernel

  have products3 : subProdsLe 100001 [79241,97927,98047]=[1,98047,97927,79241] := by
    rw [subCons,products2]
    decide +kernel

  have products4 : subProdsLe 100001 [73483,79241,97927,98047]=[1,98047,97927,79241,73483] := by
    rw [subCons,products3]
    decide +kernel

  have products5 : subProdsLe 100001 [73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327] := by
    rw [subCons,products4]
    decide +kernel

  have products6 : subProdsLe 100001 [73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091] := by
    rw [subCons,products5]
    decide +kernel

  have products7 : subProdsLe 100001 [72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031] := by
    rw [subCons,products6]
    decide +kernel

  have products8 : subProdsLe 100001 [55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127] := by
    rw [subCons,products7]
    decide +kernel

  have products9 : subProdsLe 100001 [53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951] := by
    rw [subCons,products8]
    decide +kernel

  have products10 : subProdsLe 100001 [53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861] := by
    rw [subCons,products9]
    decide +kernel

  have products11 : subProdsLe 100001 [48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991] := by
    rw [subCons,products10]
    decide +kernel

  have products12 : subProdsLe 100001 [48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767] := by
    rw [subCons,products11]
    decide +kernel

  have products13 : subProdsLe 100001 [36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857] := by
    rw [subCons,products12]
    decide +kernel

  have products14 : subProdsLe 100001 [36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767] := by
    rw [subCons,products13]
    decide +kernel

  have products15 : subProdsLe 100001 [36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671] := by
    rw [subCons,products14]
    decide +kernel

  have products16 : subProdsLe 100001 [36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551] := by
    rw [subCons,products15]
    decide +kernel

  have products17 : subProdsLe 100001 [36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527] := by
    rw [subCons,products16]
    decide +kernel

  have products18 : subProdsLe 100001 [27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011] := by
    rw [subCons,products17]
    decide +kernel

  have products19 : subProdsLe 100001 [26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951] := by
    rw [subCons,products18]
    decide +kernel

  have products20 : subProdsLe 100001 [26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947] := by
    rw [subCons,products19]
    decide +kernel

  have products21 : subProdsLe 100001 [24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571] := by
    rw [subCons,products20]
    decide +kernel

  have products22 : subProdsLe 100001 [24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481] := by
    rw [subCons,products21]
    decide +kernel

  have products23 : subProdsLe 100001 [18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371] := by
    rw [subCons,products22]
    decide +kernel

  have products24 : subProdsLe 100001 [18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047] := by
    rw [subCons,products23]
    decide +kernel

  have products25 : subProdsLe 100001 [18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013] := by
    rw [subCons,products24]
    decide +kernel

  have products26 : subProdsLe 100001 [16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381] := by
    rw [subCons,products25]
    decide +kernel

  have products27 : subProdsLe 100001 [13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781] := by
    rw [subCons,products26]
    decide +kernel

  have products28 : subProdsLe 100001 [13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487] := by
    rw [subCons,products27]
    decide +kernel

  have products29 : subProdsLe 100001 [12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241] := by
    rw [subCons,products28]
    decide +kernel

  have products30 : subProdsLe 100001 [9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187] := by
    rw [subCons,products29]
    decide +kernel

  have products31 : subProdsLe 100001 [9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137] := by
    rw [subCons,products30]
    decide +kernel

  have products32 : subProdsLe 100001 [9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011] := by
    rw [subCons,products31]
    decide +kernel

  have products33 : subProdsLe 100001 [9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007] := by
    rw [subCons,products32]
    decide +kernel

  have products34 : subProdsLe 100001 [8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191] := by
    rw [subCons,products33]
    decide +kernel

  have products35 : subProdsLe 100001 [6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737] := by
    rw [subCons,products34]
    decide +kernel

  have products36 : subProdsLe 100001 [6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143] := by
    rw [subCons,products35]
    decide +kernel

  have products37 : subProdsLe 100001 [6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121] := by
    rw [subCons,products36]
    decide +kernel

  have products38 : subProdsLe 100001 [6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091] := by
    rw [subCons,products37]
    decide +kernel

  have products39 : subProdsLe 100001 [6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007] := by
    rw [subCons,products38]
    decide +kernel

  have products40 : subProdsLe 100001 [4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583] := by
    rw [subCons,products39]
    decide +kernel

  have products41 : subProdsLe 100001 [3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371] := by
    rw [subCons,products40]
    decide +kernel

  have products42 : subProdsLe 100001 [3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061] := by
    rw [subCons,products41]
    decide +kernel

  have products43 : subProdsLe 100001 [2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297] := by
    rw [subCons,products42]
    decide +kernel

  have products44 : subProdsLe 100001 [2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251] := by
    rw [subCons,products43]
    decide +kernel

  have products45 : subProdsLe 100001 [1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531] := by
    rw [subCons,products44]
    decide +kernel

  have products46 : subProdsLe 100001 [1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523] := by
    rw [subCons,products45]
    decide +kernel

  have products47 : subProdsLe 100001 [1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523,1123] := by
    rw [subCons,products46]
    decide +kernel

  have products48 : subProdsLe 100001 [761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523,1123,761] := by
    rw [subCons,products47]
    decide +kernel

  have products49 : subProdsLe 100001 [751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523,1123,761,751] := by
    rw [subCons,products48]
    decide +kernel

  have products50 : subProdsLe 100001 [563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523,1123,761,751,563] := by
    rw [subCons,products49]
    decide +kernel

  have products51 : subProdsLe 100001 [383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523,1123,761,751,563,383] := by
    rw [subCons,products50]
    decide +kernel

  have products52 : subProdsLe 100001 [281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523,1123,761,751,563,383,281] := by
    rw [subCons,products51]
    decide +kernel

  have products53 : subProdsLe 100001 [191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523,1123,761,751,563,383,281,191,73153,53671] := by
    rw [subCons,products52]
    decide +kernel

  have products54 : subProdsLe 100001 [127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523,1123,761,751,563,383,281,191,73153,53671,127,96647,95377,71501,48641,35687,24257] := by
    rw [subCons,products53]
    decide +kernel

  have products55 : subProdsLe 100001 [47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]=[1,98047,97927,79241,73483,73327,73091,72031,55127,53951,53861,48991,48767,36857,36767,36671,36551,36527,27011,26951,26947,24571,24481,18371,18047,18013,16381,13781,13487,12241,9187,9137,9011,9007,8191,6737,6143,6121,6091,6007,4583,3371,3061,2297,2251,1531,1523,1123,761,751,563,383,281,191,73153,53671,127,96647,95377,71501,48641,35687,24257,47,71957,71581,52781,35767,35297,26461,18001,13207,8977,5969] := by
    rw [subCons,products54]
    decide +kernel

  have row1 : goodRow candidates [3,5,7,11,13,23,37,197] 1=true := by decide +kernel

  have row98047 : goodRow candidates [2] 98047=true := by decide +kernel

  have row97927 : goodRow candidates [2] 97927=true := by decide +kernel

  have row79241 : goodRow candidates [2] 79241=true := by decide +kernel

  have row73483 : goodRow candidates [2] 73483=true := by decide +kernel

  have row73327 : goodRow candidates [2] 73327=true := by decide +kernel

  have row73091 : goodRow candidates [2] 73091=true := by decide +kernel

  have row72031 : goodRow candidates [2] 72031=true := by decide +kernel

  have row55127 : goodRow candidates [2] 55127=true := by decide +kernel

  have row53951 : goodRow candidates [2] 53951=true := by decide +kernel

  have row53861 : goodRow candidates [2] 53861=true := by decide +kernel

  have row48991 : goodRow candidates [2,13] 48991=true := by decide +kernel

  have row48767 : goodRow candidates [2,3] 48767=true := by decide +kernel

  have row36857 : goodRow candidates [2,3] 36857=true := by decide +kernel

  have row36767 : goodRow candidates [2,3] 36767=true := by decide +kernel

  have row36671 : goodRow candidates [2,3] 36671=true := by decide +kernel

  have row36551 : goodRow candidates [2,3] 36551=true := by decide +kernel

  have row36527 : goodRow candidates [2,3] 36527=true := by decide +kernel

  have row27011 : goodRow candidates [2,3] 27011=true := by decide +kernel

  have row26951 : goodRow candidates [2,3] 26951=true := by decide +kernel

  have row26947 : goodRow candidates [2,7] 26947=true := by decide +kernel

  have row24571 : goodRow candidates [2,3,157] 24571=true := by decide +kernel

  have row24481 : goodRow candidates [2,3,11] 24481=true := by decide +kernel

  have row18371 : goodRow candidates [2,3] 18371=true := by decide +kernel

  have row18047 : goodRow candidates [2,3,37] 18047=true := by decide +kernel

  have row18013 : goodRow candidates [2,3,5] 18013=true := by decide +kernel

  have row16381 : goodRow candidates [2,3,5,181] 16381=true := by decide +kernel

  have row13781 : goodRow candidates [2,3,5,199] 13781=true := by decide +kernel

  have row13487 : goodRow candidates [2,3,19,73] 13487=true := by decide +kernel

  have row12241 : goodRow candidates [2,3,5] 12241=true := by decide +kernel

  have row9187 : goodRow candidates [2,3,5,11,19] 9187=true := by decide +kernel

  have row9137 : goodRow candidates [2,3,7,13] 9137=true := by decide +kernel

  have row9011 : goodRow candidates [2,3,5,7] 9011=true := by decide +kernel

  have row9007 : goodRow candidates [2,3,5,13] 9007=true := by decide +kernel

  have row8191 : goodRow candidates [2,3,5,7,227] 8191=true := by decide +kernel

  have row6737 : goodRow candidates [2,3,7,83] 6737=true := by decide +kernel

  have row6143 : goodRow candidates [2,3,5,7] 6143=true := by decide +kernel

  have row6121 : goodRow candidates [2,3,5,7,23] 6121=true := by decide +kernel

  have row6091 : goodRow candidates [2,3,5,7,13] 6091=true := by decide +kernel

  have row6007 : goodRow candidates [2,3,5,11,23,41] 6007=true := by decide +kernel

  have row4583 : goodRow candidates [2,3,5,23,31] 4583=true := by decide +kernel

  have row3371 : goodRow candidates [2,3,5,17,19,97] 3371=true := by decide +kernel

  have row3061 : goodRow candidates [2,3,5,7,13,23,47] 3061=true := by decide +kernel

  have row2297 : goodRow candidates [2,3,11,43] 2297=true := by decide +kernel

  have row2251 : goodRow candidates [2,3,5,7,11,89] 2251=true := by decide +kernel

  have row1531 : goodRow candidates [2,3,5,7,37,43] 1531=true := by decide +kernel

  have row1523 : goodRow candidates [2,3,5,7,11,41] 1523=true := by decide +kernel

  have row1123 : goodRow candidates [2,3,5,13,19] 1123=true := by decide +kernel

  have row761 : goodRow candidates [2,3,5,7,17,23,113] 761=true := by decide +kernel

  have row751 : goodRow candidates [2,3,5,7,11,19,67,97] 751=true := by decide +kernel

  have row563 : goodRow candidates [2,3,5,7,11,59,61,137] 563=true := by decide +kernel

  have row383 : goodRow candidates [2,3,5,7,11,31,127] 383=true := by decide +kernel

  have row281 : goodRow candidates [2,3,5,7,11] 281=true := by decide +kernel

  have row191 : goodRow candidates [2,3,5,7,17,29,71,89] 191=true := by decide +kernel

  have row73153 : goodRow candidates [2] 73153=true := by decide +kernel

  have row53671 : goodRow candidates [2] 53671=true := by decide +kernel

  have row127 : goodRow candidates [2,3,5,7,11,17,37,73] 127=true := by decide +kernel

  have row96647 : goodRow candidates [2] 96647=true := by decide +kernel

  have row95377 : goodRow candidates [2] 95377=true := by decide +kernel

  have row71501 : goodRow candidates [2] 71501=true := by decide +kernel

  have row48641 : goodRow candidates [2,3] 48641=true := by decide +kernel

  have row35687 : goodRow candidates [2,3] 35687=true := by decide +kernel

  have row24257 : goodRow candidates [2,3,7] 24257=true := by decide +kernel

  have row47 : goodRow candidates [2,3,5,7,11,13,17,31,53] 47=true := by decide +kernel

  have row71957 : goodRow candidates [2] 71957=true := by decide +kernel

  have row71581 : goodRow candidates [2] 71581=true := by decide +kernel

  have row52781 : goodRow candidates [2] 52781=true := by decide +kernel

  have row35767 : goodRow candidates [2,7] 35767=true := by decide +kernel

  have row35297 : goodRow candidates [2,3] 35297=true := by decide +kernel

  have row26461 : goodRow candidates [2,11] 26461=true := by decide +kernel

  have row18001 : goodRow candidates [2,3,7] 18001=true := by decide +kernel

  have row13207 : goodRow candidates [2,3,61] 13207=true := by decide +kernel

  have row8977 : goodRow candidates [2,3,5,13] 8977=true := by decide +kernel

  have row5969 : goodRow candidates [2,3,5,41,43,59] 5969=true := by decide +kernel

  have finite_cover : ∀ q∈S, q≤100000 → q∈candidates := by
    apply checked_cover candidates candidates_prime
    intro d hd
    change d∈subProdsLe 100001 [47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047] at hd
    rw [products55] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,row1⟩
    · exact ⟨_,row98047⟩
    · exact ⟨_,row97927⟩
    · exact ⟨_,row79241⟩
    · exact ⟨_,row73483⟩
    · exact ⟨_,row73327⟩
    · exact ⟨_,row73091⟩
    · exact ⟨_,row72031⟩
    · exact ⟨_,row55127⟩
    · exact ⟨_,row53951⟩
    · exact ⟨_,row53861⟩
    · exact ⟨_,row48991⟩
    · exact ⟨_,row48767⟩
    · exact ⟨_,row36857⟩
    · exact ⟨_,row36767⟩
    · exact ⟨_,row36671⟩
    · exact ⟨_,row36551⟩
    · exact ⟨_,row36527⟩
    · exact ⟨_,row27011⟩
    · exact ⟨_,row26951⟩
    · exact ⟨_,row26947⟩
    · exact ⟨_,row24571⟩
    · exact ⟨_,row24481⟩
    · exact ⟨_,row18371⟩
    · exact ⟨_,row18047⟩
    · exact ⟨_,row18013⟩
    · exact ⟨_,row16381⟩
    · exact ⟨_,row13781⟩
    · exact ⟨_,row13487⟩
    · exact ⟨_,row12241⟩
    · exact ⟨_,row9187⟩
    · exact ⟨_,row9137⟩
    · exact ⟨_,row9011⟩
    · exact ⟨_,row9007⟩
    · exact ⟨_,row8191⟩
    · exact ⟨_,row6737⟩
    · exact ⟨_,row6143⟩
    · exact ⟨_,row6121⟩
    · exact ⟨_,row6091⟩
    · exact ⟨_,row6007⟩
    · exact ⟨_,row4583⟩
    · exact ⟨_,row3371⟩
    · exact ⟨_,row3061⟩
    · exact ⟨_,row2297⟩
    · exact ⟨_,row2251⟩
    · exact ⟨_,row1531⟩
    · exact ⟨_,row1523⟩
    · exact ⟨_,row1123⟩
    · exact ⟨_,row761⟩
    · exact ⟨_,row751⟩
    · exact ⟨_,row563⟩
    · exact ⟨_,row383⟩
    · exact ⟨_,row281⟩
    · exact ⟨_,row191⟩
    · exact ⟨_,row73153⟩
    · exact ⟨_,row53671⟩
    · exact ⟨_,row127⟩
    · exact ⟨_,row96647⟩
    · exact ⟨_,row95377⟩
    · exact ⟨_,row71501⟩
    · exact ⟨_,row48641⟩
    · exact ⟨_,row35687⟩
    · exact ⟨_,row24257⟩
    · exact ⟨_,row47⟩
    · exact ⟨_,row71957⟩
    · exact ⟨_,row71581⟩
    · exact ⟨_,row52781⟩
    · exact ⟨_,row35767⟩
    · exact ⟨_,row35297⟩
    · exact ⟨_,row26461⟩
    · exact ⟨_,row18001⟩
    · exact ⟨_,row13207⟩
    · exact ⟨_,row8977⟩
    · exact ⟨_,row5969⟩


  exact finite_cover
end PhiTenLaw

namespace PhiTenLaw
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32768 in
theorem bounded {S : Finset ℕ}
    (prime : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, c∣p+1 → c∈S)
    (uniq3 : ∀ p∈S, ∀ q∈S, 3∣p+1 → 3∣q+1 → p=q)
    (upper : (∏ p∈S, (1+1/(p:ℚ)))≤((33:ℚ)/32)*(1+1/(2:ℚ)^32))
    (covered : ∀ q∈S, q≤100000 → q∈([47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047] : List ℕ)) : let T:=S.filter (·≤100000)
    (∏ p∈T, (1+1/(p:ℚ)))*((100002:ℚ)/100000)^(T.card+1)*
      ((100002:ℚ)/99998)≤33/32 := by
  let weight (P : Finset ℕ) : ℚ := ∏ p∈P, (1+1/(p:ℚ))
  let cap : ℚ := (33/32)*(1+1/2^32)
  change weight S≤cap at upper
  let numer (l : List ℕ) : ℕ := l.foldr (fun p n => (p+1)*n) 1
  let denom (l : List ℕ) : ℕ := l.foldr (fun p n => p*n) 1
  have weight_mono {T S : Finset ℕ} (ss : T ⊆ S) : weight T ≤ weight S := by
    apply Finset.prod_le_prod_of_subset_of_one_le ss
    · intro p _
      positivity
    · intro p _ _
      have : 0 ≤ 1 / (p:ℚ) := by positivity
      linarith
  have denom_pos {l : List ℕ} (h : ∀ p∈l, 0<p) : 0<denom l := by
    induction l with
    | nil => decide
    | cons p l ih => exact Nat.mul_pos (h _ List.mem_cons_self) (ih (fun _ hx=>h _ (List.mem_cons_of_mem _ hx)))

  have weight_list {l : List ℕ} (nd : l.Nodup) (h : ∀ p∈l, 0<p) :
      weight l.toFinset=(numer l : ℚ)/denom l := by
    induction l with
    | nil => norm_num [weight,numer,denom]
    | cons p l ih =>
      obtain ⟨pn,wn⟩:=List.nodup_cons.mp nd
      have hp : (0:ℚ)<p := by exact_mod_cast h _ List.mem_cons_self
      have hl : ∀ x∈l, 0<x := fun x hx=>h x (List.mem_cons_of_mem _ hx)
      have hd : (0:ℚ)<denom l := by exact_mod_cast denom_pos hl
      have i:=ih wn hl
      change (∏ q∈(p::l).toFinset, (1+1/(q:ℚ)))=_
      rw [List.toFinset_cons,Finset.prod_insert (by simpa using pn)]
      change (1+1/(p:ℚ))*weight l.toFinset=_
      rw [i]
      change _ = (((p+1)*numer l:ℕ):ℚ)/((p*denom l:ℕ):ℚ)
      push_cast
      field_simp

  let smallEnough (l : List ℕ) : Bool :=
    decide ((32*2^32)*numer l≤(33*(1+2^32))*denom l)
  have small_of_cap {l : List ℕ} (nd : l.Nodup) (h : ∀ p∈l, 0<p) (b : weight l.toFinset≤cap) :
      smallEnough l=true := by
    have hd : (0:ℚ)<denom l := by exact_mod_cast denom_pos h
    rw [weight_list nd h,div_le_iff₀ hd] at b
    norm_num [cap] at b
    change decide (_≤_)=true
    apply decide_eq_true
    exact_mod_cast (show (32*2^32:ℚ)*(numer l:ℚ) ≤ (33*(1+2^32):ℚ)*denom l by linarith)

  let affordable (p : ℕ) (l : List ℕ) : Bool :=
    ((p+1)%3!=0) || l.all (fun q => (q+1)%3!=0)
  let canAdd (r : (ℕ × List ℕ)) (l : List ℕ) : Bool :=
    r.2.all (fun c => l.contains c) && affordable r.1 l && smallEnough (r.1::l)
  let extend (r : (ℕ × List ℕ)) (prev : List (List ℕ)) : List (List ℕ) :=
    prev ++ ((prev.filter (canAdd r)).map (r.1::·))
  let states (rs : List (ℕ × List ℕ)) : List (List ℕ) := rs.foldr extend [[]]
  let honest (ls : List (ℕ × List ℕ)) : Bool :=
    List.rec (motive:=fun _=>Bool) true (fun r rs ih =>
      r.2.all (fun c => (rs.map Prod.fst).contains c && (c != 2) && (c != 3) && ((r.1+1)%c==0)) && ih) ls

  have actual_state (rs : List (ℕ × List ℕ))
      (valid : honest rs=true) (pr : ∀ q∈rs.map Prod.fst, q.Prime) (nd : (rs.map Prod.fst).Nodup) :
      (rs.map Prod.fst).filter (fun q => decide (q∈S)) ∈ states rs := by
    induction rs with
    | nil => simp [states]
    | cons r rs ih =>
      rcases r with ⟨p,cs⟩
      obtain ⟨facts,ht⟩:=Bool.and_eq_true_iff.mp valid
      have nodup' : p∉rs.map Prod.fst ∧ (rs.map Prod.fst).Nodup := List.nodup_cons.mp nd
      have prtail : ∀ q∈rs.map Prod.fst, q.Prime := fun q hq => pr q (List.mem_cons_of_mem p hq)
      let v:=(rs.map Prod.fst).filter (fun q => decide (q∈S))
      have prev : v∈states rs := ih ht prtail nodup'.2
      have vm {q : ℕ} : q∈v ↔ q∈rs.map Prod.fst ∧ q∈S := by simp [v]
      by_cases hp : p∈S
      · have perm : cs.all (fun c=>v.contains c)=true := by
          apply List.all_eq_true.mpr
          intro c hc
          have spec:=List.all_eq_true.mp facts c hc
          simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, beq_iff_eq] at spec
          obtain ⟨⟨⟨hc',ne2⟩,ne3⟩,dvd⟩:=spec
          apply List.contains_iff_mem.mpr
          exact vm.mpr ⟨hc',child _ (prtail _ hc') ne2 ne3 p hp (Nat.dvd_of_mod_eq_zero dvd)⟩
        have vnd : v.Nodup := nodup'.2.filter _
        have pn : p∉v := fun pv=>nodup'.1 (vm.mp pv).1
        have complete : ∀ q∈p::v, q∈S := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl|hv
          · exact hp
          · exact (vm.mp hv).2
        have fit : smallEnough (p::v)=true := small_of_cap (List.nodup_cons.mpr ⟨pn,vnd⟩)
          (fun q hq=>(prime _ (complete q hq)).1.pos)
          ((weight_mono (fun q hq=>complete q (List.mem_toFinset.mp hq))).trans upper)
        have funds : affordable p v=true := by
          change ((p+1)%3 != 0 || v.all (fun q => (q+1)%3 != 0))=true
          by_cases pd : (p+1)%3=0
          · simp only [pd,show ((0:ℕ) != 0) = false by decide,Bool.false_or]
            apply List.all_eq_true.mpr
            intro q hv
            apply bne_iff_ne.mpr
            intro qd
            have eq:=uniq3 _ hp _ (vm.mp hv).2 (Nat.dvd_of_mod_eq_zero pd) (Nat.dvd_of_mod_eq_zero qd)
            exact pn (eq ▸ hv)
          · simp [bne_iff_ne.mpr pd]
        have incl : canAdd (p,cs) v=true := by simp only [canAdd,perm,funds,fit,Bool.and_self]
        change (p::rs.map Prod.fst).filter _ ∈ extend (p,cs) (states rs)
        simp only [List.filter_cons,decide_eq_true hp,↓reduceIte]
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨prev,incl⟩,rfl⟩
      · change (p::rs.map Prod.fst).filter _ ∈ extend (p,cs) (states rs)
        simp only [List.filter_cons,decide_eq_false hp,Bool.false_eq_true,↓reduceIte]
        exact List.mem_append_left _ prev

  let boundaryOK (l : List ℕ) : Bool :=
    decide (32*numer l*100002^(l.length+1)*100002≤33*denom l*100000^(l.length+1)*99998)
  have boundary_bound {l : List ℕ} (nd : l.Nodup) (h : ∀ p∈l, 0<p)
      (hb : boundaryOK l=true) : weight l.toFinset*((100002:ℚ)/100000)^(l.toFinset.card+1)*
        ((100002:ℚ)/99998) ≤ (33:ℚ)/32 := by
    have hd : (0:ℚ)<denom l := by exact_mod_cast denom_pos h
    have nc : l.toFinset.card=l.length := List.toFinset_card_of_nodup nd
    have hb' : 32*numer l*100002^(l.length+1)*100002≤33*denom l*100000^(l.length+1)*99998 :=
      of_decide_eq_true hb
    have hq : (32:ℚ)*(numer l:ℚ)*100002^(l.length+1)*100002≤33*(denom l:ℚ)*100000^(l.length+1)*99998 := by
      exact_mod_cast hb'
    rw [weight_list nd h,nc,div_pow]
    have t : (0:ℚ)<100000^(l.length+1) := by positivity
    field_simp [hd.ne',t.ne']
    nlinarith [hq]
  let candidates : List ℕ := [47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]

  have prime47 : Nat.Prime 47 := by norm_num

  have prime127 : Nat.Prime 127 := by norm_num

  have prime191 : Nat.Prime 191 := by norm_num

  have prime281 : Nat.Prime 281 := by norm_num

  have prime383 : Nat.Prime 383 := by norm_num

  have prime563 : Nat.Prime 563 := by norm_num

  have prime751 : Nat.Prime 751 := by norm_num

  have prime761 : Nat.Prime 761 := by norm_num

  have prime1123 : Nat.Prime 1123 := by norm_num

  have prime1523 : Nat.Prime 1523 := by norm_num

  have prime1531 : Nat.Prime 1531 := by norm_num

  have prime2251 : Nat.Prime 2251 := by norm_num

  have prime2297 : Nat.Prime 2297 := by norm_num

  have prime3061 : Nat.Prime 3061 := by norm_num

  have prime3371 : Nat.Prime 3371 := by norm_num

  have prime4583 : Nat.Prime 4583 := by norm_num

  have prime6007 : Nat.Prime 6007 := by norm_num

  have prime6091 : Nat.Prime 6091 := by norm_num

  have prime6121 : Nat.Prime 6121 := by norm_num

  have prime6143 : Nat.Prime 6143 := by norm_num

  have prime6737 : Nat.Prime 6737 := by norm_num

  have prime8191 : Nat.Prime 8191 := by norm_num

  have prime9007 : Nat.Prime 9007 := by norm_num

  have prime9011 : Nat.Prime 9011 := by norm_num

  have prime9137 : Nat.Prime 9137 := by norm_num

  have prime9187 : Nat.Prime 9187 := by norm_num

  have prime12241 : Nat.Prime 12241 := by norm_num

  have prime13487 : Nat.Prime 13487 := by norm_num

  have prime13781 : Nat.Prime 13781 := by norm_num

  have prime16381 : Nat.Prime 16381 := by norm_num

  have prime18013 : Nat.Prime 18013 := by norm_num

  have prime18047 : Nat.Prime 18047 := by norm_num

  have prime18371 : Nat.Prime 18371 := by norm_num

  have prime24481 : Nat.Prime 24481 := by norm_num

  have prime24571 : Nat.Prime 24571 := by norm_num

  have prime26947 : Nat.Prime 26947 := by norm_num

  have prime26951 : Nat.Prime 26951 := by norm_num

  have prime27011 : Nat.Prime 27011 := by norm_num

  have prime36527 : Nat.Prime 36527 := by norm_num

  have prime36551 : Nat.Prime 36551 := by norm_num

  have prime36671 : Nat.Prime 36671 := by norm_num

  have prime36767 : Nat.Prime 36767 := by norm_num

  have prime36857 : Nat.Prime 36857 := by norm_num

  have prime48767 : Nat.Prime 48767 := by norm_num

  have prime48991 : Nat.Prime 48991 := by norm_num

  have prime53861 : Nat.Prime 53861 := by norm_num

  have prime53951 : Nat.Prime 53951 := by norm_num

  have prime55127 : Nat.Prime 55127 := by norm_num

  have prime72031 : Nat.Prime 72031 := by norm_num

  have prime73091 : Nat.Prime 73091 := by norm_num

  have prime73327 : Nat.Prime 73327 := by norm_num

  have prime73483 : Nat.Prime 73483 := by norm_num

  have prime79241 : Nat.Prime 79241 := by norm_num

  have prime97927 : Nat.Prime 97927 := by norm_num

  have prime98047 : Nat.Prime 98047 := by norm_num

  have candidates_prime : ∀ q∈candidates, q.Prime := by
    intro q hq
    simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime47
    · exact prime127
    · exact prime191
    · exact prime281
    · exact prime383
    · exact prime563
    · exact prime751
    · exact prime761
    · exact prime1123
    · exact prime1523
    · exact prime1531
    · exact prime2251
    · exact prime2297
    · exact prime3061
    · exact prime3371
    · exact prime4583
    · exact prime6007
    · exact prime6091
    · exact prime6121
    · exact prime6143
    · exact prime6737
    · exact prime8191
    · exact prime9007
    · exact prime9011
    · exact prime9137
    · exact prime9187
    · exact prime12241
    · exact prime13487
    · exact prime13781
    · exact prime16381
    · exact prime18013
    · exact prime18047
    · exact prime18371
    · exact prime24481
    · exact prime24571
    · exact prime26947
    · exact prime26951
    · exact prime27011
    · exact prime36527
    · exact prime36551
    · exact prime36671
    · exact prime36767
    · exact prime36857
    · exact prime48767
    · exact prime48991
    · exact prime53861
    · exact prime53951
    · exact prime55127
    · exact prime72031
    · exact prime73091
    · exact prime73327
    · exact prime73483
    · exact prime79241
    · exact prime97927
    · exact prime98047
  let rows0 : List (ℕ × List ℕ) := []
  let v0 : List ℕ := []
  let stage0 : List (List ℕ) := [v0]
  have enum0 : states rows0=stage0 := rfl

  let rows1 : List (ℕ × List ℕ) := (47,[])::rows0

  let v1 : List ℕ := 47::v0

  let stage1 : List (List ℕ) := stage0 ++ [v1]

  have enum1 : states rows1=stage1 := by
    change extend (47,[]) (states rows0)=stage1
    rw [enum0]
    decide +kernel

  let rows2 : List (ℕ × List ℕ) := (127,[])::rows1

  let v2 : List ℕ := 127::v0

  let v3 : List ℕ := 127::v1

  let stage2 : List (List ℕ) := stage1 ++ [v2,v3]

  have enum2 : states rows2=stage2 := by
    change extend (127,[]) (states rows1)=stage2
    rw [enum1]
    decide +kernel

  let rows3 : List (ℕ × List ℕ) := (191,[])::rows2

  let v4 : List ℕ := 191::v0

  let v5 : List ℕ := 191::v2

  let stage3 : List (List ℕ) := stage2 ++ [v4,v5]

  have enum3 : states rows3=stage3 := by
    change extend (191,[]) (states rows2)=stage3
    rw [enum2]
    decide +kernel

  let rows4 : List (ℕ × List ℕ) := (281,[47])::rows3

  let stage4 : List (List ℕ) := stage3 ++ []

  have enum4 : states rows4=stage4 := by
    change extend (281,[47]) (states rows3)=stage4
    rw [enum3]
    decide +kernel

  let rows5 : List (ℕ × List ℕ) := (383,[])::rows4

  let v6 : List ℕ := 383::v0

  let v7 : List ℕ := 383::v2

  let stage5 : List (List ℕ) := stage4 ++ [v6,v7]

  have enum5 : states rows5=stage5 := by
    change extend (383,[]) (states rows4)=stage5
    rw [enum4]
    decide +kernel

  let rows6 : List (ℕ × List ℕ) := (563,[47])::rows5

  let stage6 : List (List ℕ) := stage5 ++ []

  have enum6 : states rows6=stage6 := by
    change extend (563,[47]) (states rows5)=stage6
    rw [enum5]
    decide +kernel

  let rows7 : List (ℕ × List ℕ) := (751,[47])::rows6

  let v8 : List ℕ := 751::v1

  let v9 : List ℕ := 751::v3

  let stage7 : List (List ℕ) := stage6 ++ [v8,v9]

  have enum7 : states rows7=stage7 := by
    change extend (751,[47]) (states rows6)=stage7
    rw [enum6]
    decide +kernel

  let rows8 : List (ℕ × List ℕ) := (761,[127])::rows7

  let v10 : List ℕ := 761::v2

  let stage8 : List (List ℕ) := stage7 ++ [v10]

  have enum8 : states rows8=stage8 := by
    change extend (761,[127]) (states rows7)=stage8
    rw [enum7]
    decide +kernel

  let rows9 : List (ℕ × List ℕ) := (1123,[281])::rows8

  let stage9 : List (List ℕ) := stage8 ++ []

  have enum9 : states rows9=stage9 := by
    change extend (1123,[281]) (states rows8)=stage9
    rw [enum8]
    decide +kernel

  let rows10 : List (ℕ × List ℕ) := (1523,[127])::rows9

  let v11 : List ℕ := 1523::v2

  let stage10 : List (List ℕ) := stage9 ++ [v11]

  have enum10 : states rows10=stage10 := by
    change extend (1523,[127]) (states rows9)=stage10
    rw [enum9]
    decide +kernel

  let rows11 : List (ℕ × List ℕ) := (1531,[383])::rows10

  let v12 : List ℕ := 1531::v6

  let v13 : List ℕ := 1531::v7

  let stage11 : List (List ℕ) := stage10 ++ [v12,v13]

  have enum11 : states rows11=stage11 := by
    change extend (1531,[383]) (states rows10)=stage11
    rw [enum10]
    decide +kernel

  let rows12 : List (ℕ × List ℕ) := (2251,[563])::rows11

  let stage12 : List (List ℕ) := stage11 ++ []

  have enum12 : states rows12=stage12 := by
    change extend (2251,[563]) (states rows11)=stage12
    rw [enum11]
    decide +kernel

  let rows13 : List (ℕ × List ℕ) := (2297,[383])::rows12

  let stage13 : List (List ℕ) := stage12 ++ []

  have enum13 : states rows13=stage13 := by
    change extend (2297,[383]) (states rows12)=stage13
    rw [enum12]
    decide +kernel

  let rows14 : List (ℕ × List ℕ) := (3061,[1531])::rows13

  let v14 : List ℕ := 3061::v12

  let v15 : List ℕ := 3061::v13

  let stage14 : List (List ℕ) := stage13 ++ [v14,v15]

  have enum14 : states rows14=stage14 := by
    change extend (3061,[1531]) (states rows13)=stage14
    rw [enum13]
    decide +kernel

  let rows15 : List (ℕ × List ℕ) := (3371,[281])::rows14

  let stage15 : List (List ℕ) := stage14 ++ []

  have enum15 : states rows15=stage15 := by
    change extend (3371,[281]) (states rows14)=stage15
    rw [enum14]
    decide +kernel

  let rows16 : List (ℕ × List ℕ) := (4583,[191])::rows15

  let stage16 : List (List ℕ) := stage15 ++ []

  have enum16 : states rows16=stage16 := by
    change extend (4583,[191]) (states rows15)=stage16
    rw [enum15]
    decide +kernel

  let rows17 : List (ℕ × List ℕ) := (6007,[751])::rows16

  let v16 : List ℕ := 6007::v8

  let v17 : List ℕ := 6007::v9

  let stage17 : List (List ℕ) := stage16 ++ [v16,v17]

  have enum17 : states rows17=stage17 := by
    change extend (6007,[751]) (states rows16)=stage17
    rw [enum16]
    decide +kernel

  let rows18 : List (ℕ × List ℕ) := (6091,[1523])::rows17

  let v18 : List ℕ := 6091::v11

  let stage18 : List (List ℕ) := stage17 ++ [v18]

  have enum18 : states rows18=stage18 := by
    change extend (6091,[1523]) (states rows17)=stage18
    rw [enum17]
    decide +kernel

  let rows19 : List (ℕ × List ℕ) := (6121,[3061])::rows18

  let v19 : List ℕ := 6121::v14

  let v20 : List ℕ := 6121::v15

  let stage19 : List (List ℕ) := stage18 ++ [v19,v20]

  have enum19 : states rows19=stage19 := by
    change extend (6121,[3061]) (states rows18)=stage19
    rw [enum18]
    decide +kernel

  let rows20 : List (ℕ × List ℕ) := (6143,[])::rows19

  let v21 : List ℕ := 6143::v0

  let v22 : List ℕ := 6143::v2

  let stage20 : List (List ℕ) := stage19 ++ [v21,v22]

  have enum20 : states rows20=stage20 := by
    change extend (6143,[]) (states rows19)=stage20
    rw [enum19]
    decide +kernel

  let rows21 : List (ℕ × List ℕ) := (6737,[1123])::rows20

  let stage21 : List (List ℕ) := stage20 ++ []

  have enum21 : states rows21=stage21 := by
    change extend (6737,[1123]) (states rows20)=stage21
    rw [enum20]
    decide +kernel

  let rows22 : List (ℕ × List ℕ) := (8191,[])::rows21

  let v23 : List ℕ := 8191::v0

  let v24 : List ℕ := 8191::v1

  let v25 : List ℕ := 8191::v2

  let v26 : List ℕ := 8191::v3

  let v27 : List ℕ := 8191::v4

  let v28 : List ℕ := 8191::v5

  let v29 : List ℕ := 8191::v6

  let v30 : List ℕ := 8191::v7

  let v31 : List ℕ := 8191::v8

  let v32 : List ℕ := 8191::v9

  let v33 : List ℕ := 8191::v10

  let v34 : List ℕ := 8191::v11

  let v35 : List ℕ := 8191::v12

  let v36 : List ℕ := 8191::v13

  let v37 : List ℕ := 8191::v14

  let v38 : List ℕ := 8191::v15

  let v39 : List ℕ := 8191::v16

  let v40 : List ℕ := 8191::v17

  let v41 : List ℕ := 8191::v18

  let v42 : List ℕ := 8191::v19

  let v43 : List ℕ := 8191::v20

  let v44 : List ℕ := 8191::v21

  let v45 : List ℕ := 8191::v22

  let stage22 : List (List ℕ) := stage21 ++ [v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45]

  have enum22 : states rows22=stage22 := by
    change extend (8191,[]) (states rows21)=stage22
    rw [enum21]
    decide +kernel

  let rows23 : List (ℕ × List ℕ) := (9007,[563])::rows22

  let stage23 : List (List ℕ) := stage22 ++ []

  have enum23 : states rows23=stage23 := by
    change extend (9007,[563]) (states rows22)=stage23
    rw [enum22]
    decide +kernel

  let rows24 : List (ℕ × List ℕ) := (9011,[751])::rows23

  let stage24 : List (List ℕ) := stage23 ++ []

  have enum24 : states rows24=stage24 := by
    change extend (9011,[751]) (states rows23)=stage24
    rw [enum23]
    decide +kernel

  let rows25 : List (ℕ × List ℕ) := (9137,[1523])::rows24

  let stage25 : List (List ℕ) := stage24 ++ []

  have enum25 : states rows25=stage25 := by
    change extend (9137,[1523]) (states rows24)=stage25
    rw [enum24]
    decide +kernel

  let rows26 : List (ℕ × List ℕ) := (9187,[2297])::rows25

  let stage26 : List (List ℕ) := stage25 ++ []

  have enum26 : states rows26=stage26 := by
    change extend (9187,[2297]) (states rows25)=stage26
    rw [enum25]
    decide +kernel

  let rows27 : List (ℕ × List ℕ) := (12241,[6121])::rows26

  let v46 : List ℕ := 12241::v19

  let v47 : List ℕ := 12241::v20

  let v48 : List ℕ := 12241::v42

  let v49 : List ℕ := 12241::v43

  let stage27 : List (List ℕ) := stage26 ++ [v46,v47,v48,v49]

  have enum27 : states rows27=stage27 := by
    change extend (12241,[6121]) (states rows26)=stage27
    rw [enum26]
    decide +kernel

  let rows28 : List (ℕ × List ℕ) := (13487,[281])::rows27

  let stage28 : List (List ℕ) := stage27 ++ []

  have enum28 : states rows28=stage28 := by
    change extend (13487,[281]) (states rows27)=stage28
    rw [enum27]
    decide +kernel

  let rows29 : List (ℕ × List ℕ) := (13781,[2297])::rows28

  let stage29 : List (List ℕ) := stage28 ++ []

  have enum29 : states rows29=stage29 := by
    change extend (13781,[2297]) (states rows28)=stage29
    rw [enum28]
    decide +kernel

  let rows30 : List (ℕ × List ℕ) := (16381,[8191])::rows29

  let v50 : List ℕ := 16381::v23

  let v51 : List ℕ := 16381::v24

  let v52 : List ℕ := 16381::v25

  let v53 : List ℕ := 16381::v26

  let v54 : List ℕ := 16381::v27

  let v55 : List ℕ := 16381::v28

  let v56 : List ℕ := 16381::v29

  let v57 : List ℕ := 16381::v30

  let v58 : List ℕ := 16381::v31

  let v59 : List ℕ := 16381::v32

  let v60 : List ℕ := 16381::v33

  let v61 : List ℕ := 16381::v34

  let v62 : List ℕ := 16381::v35

  let v63 : List ℕ := 16381::v36

  let v64 : List ℕ := 16381::v37

  let v65 : List ℕ := 16381::v38

  let v66 : List ℕ := 16381::v39

  let v67 : List ℕ := 16381::v40

  let v68 : List ℕ := 16381::v41

  let v69 : List ℕ := 16381::v42

  let v70 : List ℕ := 16381::v43

  let v71 : List ℕ := 16381::v44

  let v72 : List ℕ := 16381::v45

  let v73 : List ℕ := 16381::v48

  let v74 : List ℕ := 16381::v49

  let stage30 : List (List ℕ) := stage29 ++ [v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74]

  have enum30 : states rows30=stage30 := by
    change extend (16381,[8191]) (states rows29)=stage30
    rw [enum29]
    decide +kernel

  let rows31 : List (ℕ × List ℕ) := (18013,[9007])::rows30

  let stage31 : List (List ℕ) := stage30 ++ []

  have enum31 : states rows31=stage31 := by
    change extend (18013,[9007]) (states rows30)=stage31
    rw [enum30]
    decide +kernel

  let rows32 : List (ℕ × List ℕ) := (18047,[47])::rows31

  let stage32 : List (List ℕ) := stage31 ++ []

  have enum32 : states rows32=stage32 := by
    change extend (18047,[47]) (states rows31)=stage32
    rw [enum31]
    decide +kernel

  let rows33 : List (ℕ × List ℕ) := (18371,[1531])::rows32

  let stage33 : List (List ℕ) := stage32 ++ []

  have enum33 : states rows33=stage33 := by
    change extend (18371,[1531]) (states rows32)=stage33
    rw [enum32]
    decide +kernel

  let rows34 : List (ℕ × List ℕ) := (24481,[12241])::rows33

  let v75 : List ℕ := 24481::v46

  let v76 : List ℕ := 24481::v47

  let v77 : List ℕ := 24481::v48

  let v78 : List ℕ := 24481::v49

  let v79 : List ℕ := 24481::v73

  let v80 : List ℕ := 24481::v74

  let stage34 : List (List ℕ) := stage33 ++ [v75,v76,v77,v78,v79,v80]

  have enum34 : states rows34=stage34 := by
    change extend (24481,[12241]) (states rows33)=stage34
    rw [enum33]
    decide +kernel

  let rows35 : List (ℕ × List ℕ) := (24571,[6143])::rows34

  let v81 : List ℕ := 24571::v21

  let v82 : List ℕ := 24571::v22

  let v83 : List ℕ := 24571::v44

  let v84 : List ℕ := 24571::v45

  let v85 : List ℕ := 24571::v71

  let v86 : List ℕ := 24571::v72

  let stage35 : List (List ℕ) := stage34 ++ [v81,v82,v83,v84,v85,v86]

  have enum35 : states rows35=stage35 := by
    change extend (24571,[6143]) (states rows34)=stage35
    rw [enum34]
    decide +kernel

  let rows36 : List (ℕ × List ℕ) := (26947,[6737])::rows35

  let stage36 : List (List ℕ) := stage35 ++ []

  have enum36 : states rows36=stage36 := by
    change extend (26947,[6737]) (states rows35)=stage36
    rw [enum35]
    decide +kernel

  let rows37 : List (ℕ × List ℕ) := (26951,[1123])::rows36

  let stage37 : List (List ℕ) := stage36 ++ []

  have enum37 : states rows37=stage37 := by
    change extend (26951,[1123]) (states rows36)=stage37
    rw [enum36]
    decide +kernel

  let rows38 : List (ℕ × List ℕ) := (27011,[2251])::rows37

  let stage38 : List (List ℕ) := stage37 ++ []

  have enum38 : states rows38=stage38 := by
    change extend (27011,[2251]) (states rows37)=stage38
    rw [enum37]
    decide +kernel

  let rows39 : List (ℕ × List ℕ) := (36527,[761])::rows38

  let stage39 : List (List ℕ) := stage38 ++ []

  have enum39 : states rows39=stage39 := by
    change extend (36527,[761]) (states rows38)=stage39
    rw [enum38]
    decide +kernel

  let rows40 : List (ℕ × List ℕ) := (36551,[1523])::rows39

  let stage40 : List (List ℕ) := stage39 ++ []

  have enum40 : states rows40=stage40 := by
    change extend (36551,[1523]) (states rows39)=stage40
    rw [enum39]
    decide +kernel

  let rows41 : List (ℕ × List ℕ) := (36671,[191])::rows40

  let stage41 : List (List ℕ) := stage40 ++ []

  have enum41 : states rows41=stage41 := by
    change extend (36671,[191]) (states rows40)=stage41
    rw [enum40]
    decide +kernel

  let rows42 : List (ℕ × List ℕ) := (36767,[383])::rows41

  let stage42 : List (List ℕ) := stage41 ++ []

  have enum42 : states rows42=stage42 := by
    change extend (36767,[383]) (states rows41)=stage42
    rw [enum41]
    decide +kernel

  let rows43 : List (ℕ × List ℕ) := (36857,[6143])::rows42

  let stage43 : List (List ℕ) := stage42 ++ []

  have enum43 : states rows43=stage43 := by
    change extend (36857,[6143]) (states rows42)=stage43
    rw [enum42]
    decide +kernel

  let rows44 : List (ℕ × List ℕ) := (48767,[127])::rows43

  let v87 : List ℕ := 48767::v2

  let v88 : List ℕ := 48767::v25

  let v89 : List ℕ := 48767::v52

  let stage44 : List (List ℕ) := stage43 ++ [v87,v88,v89]

  have enum44 : states rows44=stage44 := by
    change extend (48767,[127]) (states rows43)=stage44
    rw [enum43]
    decide +kernel

  let rows45 : List (ℕ × List ℕ) := (48991,[1531])::rows44

  let v90 : List ℕ := 48991::v12

  let v91 : List ℕ := 48991::v13

  let v92 : List ℕ := 48991::v14

  let v93 : List ℕ := 48991::v15

  let v94 : List ℕ := 48991::v19

  let v95 : List ℕ := 48991::v20

  let v96 : List ℕ := 48991::v35

  let v97 : List ℕ := 48991::v36

  let v98 : List ℕ := 48991::v37

  let v99 : List ℕ := 48991::v38

  let v100 : List ℕ := 48991::v42

  let v101 : List ℕ := 48991::v43

  let v102 : List ℕ := 48991::v46

  let v103 : List ℕ := 48991::v47

  let v104 : List ℕ := 48991::v48

  let v105 : List ℕ := 48991::v49

  let v106 : List ℕ := 48991::v62

  let v107 : List ℕ := 48991::v63

  let v108 : List ℕ := 48991::v64

  let v109 : List ℕ := 48991::v65

  let v110 : List ℕ := 48991::v69

  let v111 : List ℕ := 48991::v70

  let v112 : List ℕ := 48991::v73

  let v113 : List ℕ := 48991::v74

  let v114 : List ℕ := 48991::v75

  let v115 : List ℕ := 48991::v76

  let v116 : List ℕ := 48991::v77

  let v117 : List ℕ := 48991::v78

  let v118 : List ℕ := 48991::v79

  let v119 : List ℕ := 48991::v80

  let stage45 : List (List ℕ) := stage44 ++ [v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119]

  have enum45 : states rows45=stage45 := by
    change extend (48991,[1531]) (states rows44)=stage45
    rw [enum44]
    decide +kernel

  let rows46 : List (ℕ × List ℕ) := (53861,[47,191])::rows45

  let stage46 : List (List ℕ) := stage45 ++ []

  have enum46 : states rows46=stage46 := by
    change extend (53861,[47,191]) (states rows45)=stage46
    rw [enum45]
    decide +kernel

  let rows47 : List (ℕ × List ℕ) := (53951,[281])::rows46

  let stage47 : List (List ℕ) := stage46 ++ []

  have enum47 : states rows47=stage47 := by
    change extend (53951,[281]) (states rows46)=stage47
    rw [enum46]
    decide +kernel

  let rows48 : List (ℕ × List ℕ) := (55127,[2297])::rows47

  let stage48 : List (List ℕ) := stage47 ++ []

  have enum48 : states rows48=stage48 := by
    change extend (55127,[2297]) (states rows47)=stage48
    rw [enum47]
    decide +kernel

  let rows49 : List (ℕ × List ℕ) := (72031,[2251])::rows48

  let stage49 : List (List ℕ) := stage48 ++ []

  have enum49 : states rows49=stage49 := by
    change extend (72031,[2251]) (states rows48)=stage49
    rw [enum48]
    decide +kernel

  let rows50 : List (ℕ × List ℕ) := (73091,[6091])::rows49

  let stage50 : List (List ℕ) := stage49 ++ []

  have enum50 : states rows50=stage50 := by
    change extend (73091,[6091]) (states rows49)=stage50
    rw [enum49]
    decide +kernel

  let rows51 : List (ℕ × List ℕ) := (73327,[4583])::rows50

  let stage51 : List (List ℕ) := stage50 ++ []

  have enum51 : states rows51=stage51 := by
    change extend (73327,[4583]) (states rows50)=stage51
    rw [enum50]
    decide +kernel

  let rows52 : List (ℕ × List ℕ) := (73483,[18371])::rows51

  let stage52 : List (List ℕ) := stage51 ++ []

  have enum52 : states rows52=stage52 := by
    change extend (73483,[18371]) (states rows51)=stage52
    rw [enum51]
    decide +kernel

  let rows53 : List (ℕ × List ℕ) := (79241,[47,281])::rows52

  let stage53 : List (List ℕ) := stage52 ++ []

  have enum53 : states rows53=stage53 := by
    change extend (79241,[47,281]) (states rows52)=stage53
    rw [enum52]
    decide +kernel

  let rows54 : List (ℕ × List ℕ) := (97927,[12241])::rows53

  let v120 : List ℕ := 97927::v46

  let v121 : List ℕ := 97927::v47

  let v122 : List ℕ := 97927::v48

  let v123 : List ℕ := 97927::v49

  let v124 : List ℕ := 97927::v73

  let v125 : List ℕ := 97927::v74

  let v126 : List ℕ := 97927::v75

  let v127 : List ℕ := 97927::v76

  let v128 : List ℕ := 97927::v77

  let v129 : List ℕ := 97927::v78

  let v130 : List ℕ := 97927::v79

  let v131 : List ℕ := 97927::v80

  let v132 : List ℕ := 97927::v102

  let v133 : List ℕ := 97927::v103

  let v134 : List ℕ := 97927::v104

  let v135 : List ℕ := 97927::v105

  let v136 : List ℕ := 97927::v112

  let v137 : List ℕ := 97927::v113

  let v138 : List ℕ := 97927::v114

  let v139 : List ℕ := 97927::v115

  let v140 : List ℕ := 97927::v116

  let v141 : List ℕ := 97927::v117

  let v142 : List ℕ := 97927::v118

  let v143 : List ℕ := 97927::v119

  let stage54 : List (List ℕ) := stage53 ++ [v120,v121,v122,v123,v124,v125,v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143]

  have enum54 : states rows54=stage54 := by
    change extend (97927,[12241]) (states rows53)=stage54
    rw [enum53]
    decide +kernel

  let rows55 : List (ℕ × List ℕ) := (98047,[383])::rows54

  let v144 : List ℕ := 98047::v6

  let v145 : List ℕ := 98047::v7

  let v146 : List ℕ := 98047::v12

  let v147 : List ℕ := 98047::v13

  let v148 : List ℕ := 98047::v14

  let v149 : List ℕ := 98047::v15

  let v150 : List ℕ := 98047::v19

  let v151 : List ℕ := 98047::v20

  let v152 : List ℕ := 98047::v29

  let v153 : List ℕ := 98047::v30

  let v154 : List ℕ := 98047::v35

  let v155 : List ℕ := 98047::v36

  let v156 : List ℕ := 98047::v37

  let v157 : List ℕ := 98047::v38

  let v158 : List ℕ := 98047::v42

  let v159 : List ℕ := 98047::v43

  let v160 : List ℕ := 98047::v46

  let v161 : List ℕ := 98047::v47

  let v162 : List ℕ := 98047::v48

  let v163 : List ℕ := 98047::v49

  let v164 : List ℕ := 98047::v56

  let v165 : List ℕ := 98047::v57

  let v166 : List ℕ := 98047::v62

  let v167 : List ℕ := 98047::v63

  let v168 : List ℕ := 98047::v64

  let v169 : List ℕ := 98047::v65

  let v170 : List ℕ := 98047::v69

  let v171 : List ℕ := 98047::v70

  let v172 : List ℕ := 98047::v73

  let v173 : List ℕ := 98047::v74

  let v174 : List ℕ := 98047::v75

  let v175 : List ℕ := 98047::v76

  let v176 : List ℕ := 98047::v77

  let v177 : List ℕ := 98047::v78

  let v178 : List ℕ := 98047::v79

  let v179 : List ℕ := 98047::v80

  let v180 : List ℕ := 98047::v90

  let v181 : List ℕ := 98047::v91

  let v182 : List ℕ := 98047::v92

  let v183 : List ℕ := 98047::v93

  let v184 : List ℕ := 98047::v94

  let v185 : List ℕ := 98047::v95

  let v186 : List ℕ := 98047::v96

  let v187 : List ℕ := 98047::v97

  let v188 : List ℕ := 98047::v98

  let v189 : List ℕ := 98047::v99

  let v190 : List ℕ := 98047::v100

  let v191 : List ℕ := 98047::v101

  let v192 : List ℕ := 98047::v102

  let v193 : List ℕ := 98047::v103

  let v194 : List ℕ := 98047::v104

  let v195 : List ℕ := 98047::v105

  let v196 : List ℕ := 98047::v106

  let v197 : List ℕ := 98047::v107

  let v198 : List ℕ := 98047::v108

  let v199 : List ℕ := 98047::v109

  let v200 : List ℕ := 98047::v110

  let v201 : List ℕ := 98047::v111

  let v202 : List ℕ := 98047::v112

  let v203 : List ℕ := 98047::v113

  let v204 : List ℕ := 98047::v114

  let v205 : List ℕ := 98047::v115

  let v206 : List ℕ := 98047::v116

  let v207 : List ℕ := 98047::v117

  let v208 : List ℕ := 98047::v118

  let v209 : List ℕ := 98047::v119

  let v210 : List ℕ := 98047::v120

  let v211 : List ℕ := 98047::v121

  let v212 : List ℕ := 98047::v122

  let v213 : List ℕ := 98047::v123

  let v214 : List ℕ := 98047::v124

  let v215 : List ℕ := 98047::v125

  let v216 : List ℕ := 98047::v126

  let v217 : List ℕ := 98047::v127

  let v218 : List ℕ := 98047::v128

  let v219 : List ℕ := 98047::v129

  let v220 : List ℕ := 98047::v130

  let v221 : List ℕ := 98047::v131

  let v222 : List ℕ := 98047::v132

  let v223 : List ℕ := 98047::v133

  let v224 : List ℕ := 98047::v134

  let v225 : List ℕ := 98047::v135

  let v226 : List ℕ := 98047::v136

  let v227 : List ℕ := 98047::v137

  let v228 : List ℕ := 98047::v138

  let v229 : List ℕ := 98047::v139

  let v230 : List ℕ := 98047::v140

  let v231 : List ℕ := 98047::v141

  let v232 : List ℕ := 98047::v142

  let v233 : List ℕ := 98047::v143

  let stage55 : List (List ℕ) := stage54 ++ [v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162,v163,v164,v165,v166,v167,v168,v169,v170,v171,v172,v173,v174,v175,v176,v177,v178,v179,v180,v181,v182,v183,v184,v185,v186,v187,v188,v189,v190,v191,v192,v193,v194,v195,v196,v197,v198,v199,v200,v201,v202,v203,v204,v205,v206,v207,v208,v209,v210,v211,v212,v213,v214,v215,v216,v217,v218,v219,v220,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233]

  have enum55 : states rows55=stage55 := by
    change extend (98047,[383]) (states rows54)=stage55
    rw [enum54]
    decide +kernel

  have rows_map : rows55.map Prod.fst=candidates.reverse := by decide +kernel

  have honest_all : honest rows55=true := by decide +kernel

  have nodup_all : (rows55.map Prod.fst).Nodup := by decide +kernel

  have ends1 : stage1.all boundaryOK=true := by
    change (stage0 ++ _).all boundaryOK=true
    rw [List.all_append,show stage0.all boundaryOK=true by decide +kernel]
    decide +kernel

  have ends2 : stage2.all boundaryOK=true := by
    change (stage1 ++ _).all boundaryOK=true
    rw [List.all_append,ends1]
    decide +kernel

  have ends3 : stage3.all boundaryOK=true := by
    change (stage2 ++ _).all boundaryOK=true
    rw [List.all_append,ends2]
    decide +kernel

  have ends4 : stage4.all boundaryOK=true := by
    change (stage3 ++ _).all boundaryOK=true
    rw [List.all_append,ends3]
    decide +kernel

  have ends5 : stage5.all boundaryOK=true := by
    change (stage4 ++ _).all boundaryOK=true
    rw [List.all_append,ends4]
    decide +kernel

  have ends6 : stage6.all boundaryOK=true := by
    change (stage5 ++ _).all boundaryOK=true
    rw [List.all_append,ends5]
    decide +kernel

  have ends7 : stage7.all boundaryOK=true := by
    change (stage6 ++ _).all boundaryOK=true
    rw [List.all_append,ends6]
    decide +kernel

  have ends8 : stage8.all boundaryOK=true := by
    change (stage7 ++ _).all boundaryOK=true
    rw [List.all_append,ends7]
    decide +kernel

  have ends9 : stage9.all boundaryOK=true := by
    change (stage8 ++ _).all boundaryOK=true
    rw [List.all_append,ends8]
    decide +kernel

  have ends10 : stage10.all boundaryOK=true := by
    change (stage9 ++ _).all boundaryOK=true
    rw [List.all_append,ends9]
    decide +kernel

  have ends11 : stage11.all boundaryOK=true := by
    change (stage10 ++ _).all boundaryOK=true
    rw [List.all_append,ends10]
    decide +kernel

  have ends12 : stage12.all boundaryOK=true := by
    change (stage11 ++ _).all boundaryOK=true
    rw [List.all_append,ends11]
    decide +kernel

  have ends13 : stage13.all boundaryOK=true := by
    change (stage12 ++ _).all boundaryOK=true
    rw [List.all_append,ends12]
    decide +kernel

  have ends14 : stage14.all boundaryOK=true := by
    change (stage13 ++ _).all boundaryOK=true
    rw [List.all_append,ends13]
    decide +kernel

  have ends15 : stage15.all boundaryOK=true := by
    change (stage14 ++ _).all boundaryOK=true
    rw [List.all_append,ends14]
    decide +kernel

  have ends16 : stage16.all boundaryOK=true := by
    change (stage15 ++ _).all boundaryOK=true
    rw [List.all_append,ends15]
    decide +kernel

  have ends17 : stage17.all boundaryOK=true := by
    change (stage16 ++ _).all boundaryOK=true
    rw [List.all_append,ends16]
    decide +kernel

  have ends18 : stage18.all boundaryOK=true := by
    change (stage17 ++ _).all boundaryOK=true
    rw [List.all_append,ends17]
    decide +kernel

  have ends19 : stage19.all boundaryOK=true := by
    change (stage18 ++ _).all boundaryOK=true
    rw [List.all_append,ends18]
    decide +kernel

  have ends20 : stage20.all boundaryOK=true := by
    change (stage19 ++ _).all boundaryOK=true
    rw [List.all_append,ends19]
    decide +kernel

  have ends21 : stage21.all boundaryOK=true := by
    change (stage20 ++ _).all boundaryOK=true
    rw [List.all_append,ends20]
    decide +kernel

  have ends22 : stage22.all boundaryOK=true := by
    change (stage21 ++ _).all boundaryOK=true
    rw [List.all_append,ends21]
    decide +kernel

  have ends23 : stage23.all boundaryOK=true := by
    change (stage22 ++ _).all boundaryOK=true
    rw [List.all_append,ends22]
    decide +kernel

  have ends24 : stage24.all boundaryOK=true := by
    change (stage23 ++ _).all boundaryOK=true
    rw [List.all_append,ends23]
    decide +kernel

  have ends25 : stage25.all boundaryOK=true := by
    change (stage24 ++ _).all boundaryOK=true
    rw [List.all_append,ends24]
    decide +kernel

  have ends26 : stage26.all boundaryOK=true := by
    change (stage25 ++ _).all boundaryOK=true
    rw [List.all_append,ends25]
    decide +kernel

  have ends27 : stage27.all boundaryOK=true := by
    change (stage26 ++ _).all boundaryOK=true
    rw [List.all_append,ends26]
    decide +kernel

  have ends28 : stage28.all boundaryOK=true := by
    change (stage27 ++ _).all boundaryOK=true
    rw [List.all_append,ends27]
    decide +kernel

  have ends29 : stage29.all boundaryOK=true := by
    change (stage28 ++ _).all boundaryOK=true
    rw [List.all_append,ends28]
    decide +kernel

  have ends30 : stage30.all boundaryOK=true := by
    change (stage29 ++ _).all boundaryOK=true
    rw [List.all_append,ends29]
    decide +kernel

  have ends31 : stage31.all boundaryOK=true := by
    change (stage30 ++ _).all boundaryOK=true
    rw [List.all_append,ends30]
    decide +kernel

  have ends32 : stage32.all boundaryOK=true := by
    change (stage31 ++ _).all boundaryOK=true
    rw [List.all_append,ends31]
    decide +kernel

  have ends33 : stage33.all boundaryOK=true := by
    change (stage32 ++ _).all boundaryOK=true
    rw [List.all_append,ends32]
    decide +kernel

  have ends34 : stage34.all boundaryOK=true := by
    change (stage33 ++ _).all boundaryOK=true
    rw [List.all_append,ends33]
    decide +kernel

  have ends35 : stage35.all boundaryOK=true := by
    change (stage34 ++ _).all boundaryOK=true
    rw [List.all_append,ends34]
    decide +kernel

  have ends36 : stage36.all boundaryOK=true := by
    change (stage35 ++ _).all boundaryOK=true
    rw [List.all_append,ends35]
    decide +kernel

  have ends37 : stage37.all boundaryOK=true := by
    change (stage36 ++ _).all boundaryOK=true
    rw [List.all_append,ends36]
    decide +kernel

  have ends38 : stage38.all boundaryOK=true := by
    change (stage37 ++ _).all boundaryOK=true
    rw [List.all_append,ends37]
    decide +kernel

  have ends39 : stage39.all boundaryOK=true := by
    change (stage38 ++ _).all boundaryOK=true
    rw [List.all_append,ends38]
    decide +kernel

  have ends40 : stage40.all boundaryOK=true := by
    change (stage39 ++ _).all boundaryOK=true
    rw [List.all_append,ends39]
    decide +kernel

  have ends41 : stage41.all boundaryOK=true := by
    change (stage40 ++ _).all boundaryOK=true
    rw [List.all_append,ends40]
    decide +kernel

  have ends42 : stage42.all boundaryOK=true := by
    change (stage41 ++ _).all boundaryOK=true
    rw [List.all_append,ends41]
    decide +kernel

  have ends43 : stage43.all boundaryOK=true := by
    change (stage42 ++ _).all boundaryOK=true
    rw [List.all_append,ends42]
    decide +kernel

  have ends44 : stage44.all boundaryOK=true := by
    change (stage43 ++ _).all boundaryOK=true
    rw [List.all_append,ends43]
    decide +kernel

  have ends45 : stage45.all boundaryOK=true := by
    change (stage44 ++ _).all boundaryOK=true
    rw [List.all_append,ends44]
    decide +kernel

  have ends46 : stage46.all boundaryOK=true := by
    change (stage45 ++ _).all boundaryOK=true
    rw [List.all_append,ends45]
    decide +kernel

  have ends47 : stage47.all boundaryOK=true := by
    change (stage46 ++ _).all boundaryOK=true
    rw [List.all_append,ends46]
    decide +kernel

  have ends48 : stage48.all boundaryOK=true := by
    change (stage47 ++ _).all boundaryOK=true
    rw [List.all_append,ends47]
    decide +kernel

  have ends49 : stage49.all boundaryOK=true := by
    change (stage48 ++ _).all boundaryOK=true
    rw [List.all_append,ends48]
    decide +kernel

  have ends50 : stage50.all boundaryOK=true := by
    change (stage49 ++ _).all boundaryOK=true
    rw [List.all_append,ends49]
    decide +kernel

  have ends51 : stage51.all boundaryOK=true := by
    change (stage50 ++ _).all boundaryOK=true
    rw [List.all_append,ends50]
    decide +kernel

  have ends52 : stage52.all boundaryOK=true := by
    change (stage51 ++ _).all boundaryOK=true
    rw [List.all_append,ends51]
    decide +kernel

  have ends53 : stage53.all boundaryOK=true := by
    change (stage52 ++ _).all boundaryOK=true
    rw [List.all_append,ends52]
    decide +kernel

  have ends54 : stage54.all boundaryOK=true := by
    change (stage53 ++ _).all boundaryOK=true
    rw [List.all_append,ends53]
    decide +kernel

  have ends55 : stage55.all boundaryOK=true := by
    change (stage54 ++ _).all boundaryOK=true
    rw [List.all_append,ends54]
    decide +kernel


  let l:=(rows55.map Prod.fst).filter (fun q => decide (q∈S))
  let T:=S.filter (·≤100000)
  have maps {q : ℕ} : q∈rows55.map Prod.fst ↔ q∈candidates := by rw [rows_map]; simp
  have bound : ∀ q∈candidates, q≤100000 := by
    have hb : candidates.all (·≤100000)=true := by decide +kernel
    exact fun q hq=>of_decide_eq_true (List.all_eq_true.mp hb q hq)
  have lm {q : ℕ} : q∈l ↔ q∈candidates ∧ q∈S := by simp [l,maps]
  have eqT : l.toFinset=T := by
    ext q
    simp only [List.mem_toFinset,Finset.mem_filter,lm,T]
    exact ⟨fun hh=>⟨hh.2,bound q hh.1⟩,fun hh=>⟨covered q hh.1 hh.2,hh.1⟩⟩
  have state : l∈stage55 := by
    rw [←enum55]
    exact actual_state rows55 honest_all
      (fun q hq=>candidates_prime q (maps.mp hq)) nodup_all
  have check:=List.all_eq_true.mp ends55 l state
  have small:=boundary_bound (nodup_all.filter (fun q=>decide (q∈S)))
    (fun p hp=>(prime p (lm.mp hp).2).1.pos) check
  change weight l.toFinset * _ ^ (l.toFinset.card+1) * _ ≤ _ at small
  rw [eqT] at small
  exact small
end PhiTenLaw

namespace PhiTenLaw
open Finset
theorem impossible_explicit {S : Finset ℕ}
    (prime : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, c∣p+1 → c∈S)
    (unique : ∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, ∀ q∈S, c∣p+1 → c∣q+1 → p=q)
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S, ¬c*c∣p+1)
    (budget : (∑ p∈S, (p+1).factorization 3)≤1)
    (lower : (33:ℚ)/32 < (∏ p∈S, (1+1/(p:ℚ))))
    (upper : (∏ p∈S, (1+1/(p:ℚ)))≤((33:ℚ)/32)*(1+1/(2:ℚ)^32)) : False := by
  obtain ⟨low32,uniq3,frontier⟩:=metric prime child unique budget upper
  have support:=finite prime child square budget low32
  exact (not_lt_of_ge (frontier.trans (bounded prime child uniq3 upper support))) lower
end PhiTenLaw

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
open Finset
/-- 43 pays the entire factor of 11 in the normalized equation. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^19*(∏ p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏ p∈U,p) →
    (∀ p∈U, ¬11∣p+1) → (23∈U ∨ 31∈U ∨ 47∈U) → a≤M

/-- 31 contributes five factors of two; the exceptional 11 has one supplier. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^22*(∏ p∈U,(p+1))=2^(a+1)*(3^8*11*31)*(∏ p∈U,p) →
    (∃! q : ℕ, q∈U ∧ 11∣q+1) → a≤M

/-- Removing 23 spends one 3 and leaves exponent seven for the remaining successors. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p) →
    (∃! q : ℕ, q∈U ∧ 11∣q+1) → a≤M

/-- Removing 47 spends one 3 and leaves exponent seven for the remaining successors. -/
def H4 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠47 ∧ p≠43 ∧ p≠31 ∧ p≠23 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^21*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*47)*(∏ p∈U,p) →
    (∃! q : ℕ, q∈U ∧ 11∣q+1) → a≤M

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨L,case43⟩ ⟨M,case31⟩ ⟨N,case23⟩ ⟨O,case47⟩
  refine ⟨max 16 (max L (max M (max N O))),?_⟩
  intro n hn unique he b₁ b₂ b₃ h11
  let a := padicValNat 2 n
  change a≤_ 
  by_cases floor : 16≤a
  swap
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge floor)).trans (le_max_left _ _)
  obtain ⟨R,_,keep,pr,E⟩ := ThirteenEleven.saturated_with_eleven hn unique he h11
  change (2^a+1)*2^15*(∏ p∈R,(p+1))=2^(a+1)*3^9*(∏ p∈R,p) at E
  have allBan : ∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d := by
    intro d hd
    rw [Finset.mem_union,Finset.mem_union] at hd
    rcases hd with (h|h)|h
    · exact b₁ d h
    · exact b₂ d h
    · exact b₃ d h
  have few : ∀ d∈({9,11,13,15,17,19,21,25,29,35,115,155} : Finset ℕ), a%(2*d)≠d := fun d hd =>
    allBan d ((show ({9,11,13,15,17,19,21,25,29,35,115,155} : Finset ℕ)⊆((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)) by decide +kernel) hd)
  have rpr (p : ℕ) (hp : p∈R) : p.Prime ∧ p≠2 ∧ p≠3 := by
    refine ⟨(pr p hp).1,(pr p hp).2.1,?_⟩
    rintro rfl
    exact (pr 3 hp).2.2 (by decide)
  have no : ¬11∣2^a+1 := by
    intro bad
    obtain ⟨S,prime,child,uniq,square,cost,lo,hi⟩ := ThirteenPhase.one_charge_witness floor few rpr E bad
    exact PhiTenLaw.impossible_explicit prime child uniq square cost lo hi
  let T := R.erase 11
  have baseEq := ThirteenPhase.erase_eleven_balance keep E
  have off11 : 11∉T := Finset.notMem_erase 11 R
  have tp : ∀ p∈T, p.Prime := fun p h => (pr p (Finset.mem_of_mem_erase h)).1
  have supply := ThirteenEleven.eleven_supplier_unique tp off11 no baseEq
  have three := OMA.E1052.Thirteen.residual_three_from_balance pr E
  have membership {p : ℕ} (not11 : p≠11) : p∈T ↔ p∈R := by simp [T,not11]
  have make {m p : ℕ} (h : p∈T.erase m) :
      p.Prime ∧ p≠2 ∧ p≠m ∧ p≠11 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ) := by
    obtain ⟨xm,xt⟩ := Finset.mem_erase.mp h
    obtain ⟨xe,xr⟩ := Finset.mem_erase.mp xt
    exact ⟨(pr p xr).1,(pr p xr).2.1,xm,xe,(pr p xr).2.2⟩
  have triT : 23∈T ∨ 31∈T ∨ 47∈T := by
    rcases three with h|h|h
    · exact Or.inl ((membership (by decide : 23≠11)).mpr h)
    · exact Or.inr (Or.inl ((membership (by decide : 31≠11)).mpr h))
    · exact Or.inr (Or.inr ((membership (by decide : 47≠11)).mpr h))
  by_cases a43 : 43∈T
  · have bound := case43 a (T.erase 43) floor allBan (fun p hp => by
      obtain ⟨hp₁,hp₂,hm,h₁₁,off⟩ := make hp
      exact ⟨hp₁,hp₂,h₁₁,hm,off⟩) no (ThirteenEleven.strip43 a43 baseEq) (ThirteenEleven.strip43_no_eleven tp off11 a43 baseEq).2 (by
      rcases triT with h|h|h
      · exact Or.inl (Finset.mem_erase.mpr ⟨by decide,h⟩)
      · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨by decide,h⟩))
      · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨by decide,h⟩)))
    exact bound.trans ((le_max_left L _).trans (le_max_right 16 (max L (max M (max N O)))))
  by_cases a31 : 31∈T
  · have bound := case31 a (T.erase 31) floor allBan (fun p hp => by
      obtain ⟨hp₁,hp₂,hm,h₁₁,off⟩ := make hp
      have h₄₃ : p≠43 := by rintro rfl; exact a43 (Finset.mem_of_mem_erase hp)
      exact ⟨hp₁,hp₂,h₁₁,hm,h₄₃,off⟩) no (ThirteenEleven.strip31 a31 baseEq) (ThirteenPhase.inherit_supplier (m:=31) (by decide) supply)
    exact bound.trans ((le_max_left M _).trans ((le_max_right L (max M (max N O))).trans (le_max_right 16 (max L (max M (max N O))))))
  have pair : 23∈T ∨ 47∈T := triT.elim Or.inl (fun h => Or.inr (h.resolve_left a31))
  by_cases a23 : 23∈T
  · have bound := case23 a (T.erase 23) floor allBan (fun p hp => by
      obtain ⟨hp₁,hp₂,hm,h₁₁,off⟩ := make hp
      have h43 : p≠43 := by rintro rfl; exact a43 (Finset.mem_of_mem_erase hp)
      have h31 : p≠31 := by rintro rfl; exact a31 (Finset.mem_of_mem_erase hp)
      exact ⟨hp₁,hp₂,h₁₁,hm,h43,h31,off⟩) no (ThirteenEleven.strip23 a23 baseEq)
      (ThirteenPhase.inherit_supplier (m:=23) (by decide) supply)
    exact bound.trans ((le_max_left N O).trans ((le_max_right M (max N O)).trans ((le_max_right L (max M (max N O))).trans (le_max_right 16 (max L (max M (max N O)))))))
  · have bound := case47 a (T.erase 47) floor allBan (fun p hp => by
      obtain ⟨hp₁,hp₂,hm,h₁₁,off⟩ := make hp
      have h43 : p≠43 := by rintro rfl; exact a43 (Finset.mem_of_mem_erase hp)
      have h31 : p≠31 := by rintro rfl; exact a31 (Finset.mem_of_mem_erase hp)
      have h23 : p≠23 := by rintro rfl; exact a23 (Finset.mem_of_mem_erase hp)
      exact ⟨hp₁,hp₂,h₁₁,hm,h43,h31,h23,off⟩) no (ThirteenEleven.strip47 (pair.resolve_left a23) baseEq)
      (ThirteenPhase.inherit_supplier (m:=47) (by decide) supply)
    exact bound.trans ((le_max_right N O).trans ((le_max_right M (max N O)).trans ((le_max_right L (max M (max N O))).trans (le_max_right 16 (max L (max M (max N O)))))))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
