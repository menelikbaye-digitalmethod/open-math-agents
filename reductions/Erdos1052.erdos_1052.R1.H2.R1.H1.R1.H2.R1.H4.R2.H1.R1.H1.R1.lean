import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1

/-! Split the 5-branch with repeated prime 257 into balances for its two sources.
Each solution splits uniquely into disjoint sets of simple primes. The first
step bounds the 257-exponent assigned to the 2-source. For each fixed admissible
exponent, the second step bounds the normalized dyadic equation. Its odd
companion is independent of the unknown dyadic exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Uniformly bound the unique 257-exponent in the first source balance of the 5-branch. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
    padicValNat 2 n % 16=8 → Even (n.factorization 257) → 5∣n →
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ))
    ∀ X ⊆ P, ∀ i j : ℕ,
      (2^a+1)*(∏ p ∈ X,(p+1))=2^i*257^j*(∏ p ∈ X,p) → j≤J

/-- At each fixed weight, bound the normalized dyadic source equation over those
simple-prime sets admitting a disjoint odd companion in the 5-branch. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ A : ℕ, ∀ (a : ℕ) (X : Finset ℕ),
    let d := (257^j).log2
    a%16=8 → d≤a →
    (∀ p ∈ X, p.Prime ∧ p≠2 ∧ p≠257) →
    (∃ (e j' : ℕ) (Y : Finset ℕ),
      0 < e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧ (5∈X ∨ 5∈Y) ∧
      (∀ p ∈ Y, p.Prime ∧ p≠2 ∧ p≠257) ∧
      (257^e+1)*(∏ p ∈ Y, (p+1))=2^(d+1)*257^j'*(∏ p ∈ Y, p)) →
    (2^a+1)*(∏ p ∈ X, (p+1))=2^(a-d)*257^j*(∏ p ∈ X, p) →
    a≤A



lemma allocate_powers {U V b e : ℕ} (E : U*V=2^b*257^e) :
    ∃ i j i' j' : ℕ, U=2^i*257^j ∧ V=2^i'*257^j' ∧ i+i'=b ∧ j+j'=e := by
  have divides : U∣2^b*257^e := E ▸ dvd_mul_right U V
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 257)).mp hv
  have ib : i+(b-i)=b := by omega
  have je : j+(e-j)=e := by omega
  refine ⟨i,j,b-i,e-j,rfl,?_,ib,je⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*257^j)
  calc (2^i*257^j)*V = 2^b*257^e := E
       _ = (2^i*257^j)*(2^(b-i)*257^(e-j)) := by
         conv_lhs => rw [← ib, ← je, pow_add, pow_add]
         ring

lemma allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠257)
    (E : U*V*(∏ p ∈ P, (p+1))=2^b*257^e*(∏ p ∈ P, p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*257^j*(∏ p ∈ X, p) ∧
      V*(∏ p ∈ P \ X, (p+1))=2^i'*257^j'*(∏ p ∈ P \ X, p) ∧
      i+i'=b ∧ j+j'=e := by
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    simpa using (show ∃ X ⊆ (∅ : Finset ℕ), ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*257^j*(∏ p ∈ X, p) ∧
      V=2^i'*257^j' ∧ i+i'=b ∧ j+j'=e from by
      obtain ⟨i,j,i',j',hU,hV,hb,he⟩ := allocate_powers (by simpa using E)
      exact ⟨∅,by simp,i,j,i',j',by simpa using hU,hV,hb,he⟩)
  | insert p S hlt ih =>
    have hps : p∉S := fun h => (lt_irrefl p) (hlt p h)
    have hp := (hP p (Finset.mem_insert_self ..)).1
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p (Finset.mem_insert_self ..)).2.1)
    have hs : ∀ t ∈ S, t.Prime ∧ t≠2 ∧ t≠257 := fun t ht => hP t (Finset.mem_insert_of_mem ht)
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
        (H : (p*A)*B*((p+1)*∏ t ∈ S, (t+1))=2^b*257^e*(p*∏ t ∈ S, t)) :
        (A*(p+1))*B*(∏ t ∈ S, (t+1))=2^b*257^e*(∏ t ∈ S, t) := by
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
    · have swapped : (p*v)*U*((p+1)*∏ t ∈ S, (t+1))=2^b*257^e*(p*∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using E
      have back : U*(v*(p+1))*(∏ t ∈ S, (t+1))=2^b*257^e*(∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using reduce swapped
      obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs back
      have hpx : p∉X := fun H => hps (hX H)
      have hpc : p∉S\X := fun H => hps (Finset.mem_sdiff.mp H).1
      refine ⟨X,hX.trans (Finset.subset_insert _ _),i,j,i',j',hU,?_,hb,he⟩
      rw [Finset.insert_sdiff_of_notMem _ hpx]
      simp only [Finset.prod_insert hpc]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hV



lemma greatest_obstruction {p i j : ℕ} {A B : Finset ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (hz : p ≠ 257) (notB : p ∉ B) (bprime : ∀ q ∈ B, q.Prime)
    (aodd : ∀ q ∈ A, Odd q) (atop : ∀ q ∈ A, q≤p) :
    ¬ p ∣ 2^i*257^j*(∏ q ∈ B,q)*(∏ q ∈ A,(q+1)) := by
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact hz ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp (hp.dvd_of_dvd_pow h))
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
    (hx : ∀ p ∈ X, p.Prime ∧ p≠2 ∧ p≠257) (hz : ∀ p ∈ Z, p.Prime ∧ p≠2 ∧ p≠257)
    (bx : U*(∏ p ∈ X,(p+1))=2^i*257^j*(∏ p ∈ X,p))
    (bz : U*(∏ p ∈ Z,(p+1))=2^k*257^l*(∏ p ∈ Z,p)) : X=Z ∧ i=k ∧ j=l := by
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
  have cross : 2^i*257^j*(∏ p ∈ A,p)*(∏ p ∈ B,(p+1)) =
      2^k*257^l*(∏ p ∈ B,p)*(∏ p ∈ A,(p+1)) := by
    have raw : (2^i*257^j*(∏ p ∈ X,p))*(∏ p ∈ Z,(p+1)) =
        (2^k*257^l*(∏ p ∈ Z,p))*(∏ p ∈ X,(p+1)) := by rw [← bx,← bz]; ring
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
      have hd := ((Finset.dvd_prod_of_mem (fun q : ℕ => q) ha).mul_left (2^i*257^j)).mul_right (∏ q ∈ B,(q+1))
      rw [cross] at hd
      exact greatest_obstruction prime two z (Finset.disjoint_left.mp dis ha)
        (fun q h => (pb q h).1) (fun q h => (pa q h).1.odd_of_ne_two (pa q h).2.1)
        (fun q h => top q (Finset.mem_union_left B h)) hd
    · obtain ⟨prime,two,z⟩ := pb p hb
      have hd := ((Finset.dvd_prod_of_mem (fun q : ℕ => q) hb).mul_left (2^k*257^l)).mul_right (∏ q ∈ A,(q+1))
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
  have factor (c d : ℕ) : (2^c*257^d).factorization =
      Finsupp.single 2 c + Finsupp.single 257 d := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.prime_two.factorization_pow,
      (by norm_num : Nat.Prime 257).factorization_pow]
  have f := congrArg Nat.factorization equal_weights
  rw [factor,factor] at f
  have two := congrArg (fun g : ℕ →₀ ℕ => g 2) f
  have z := congrArg (fun g : ℕ →₀ ℕ => g 257) f
  exact ⟨rfl,by simpa using two,by simpa using z⟩

/-- A global split exists. Even its first source balance determines its support
and both its exponents; the total exponents then determine the other two. -/
theorem unique_allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠257)
    (E : U*V*(∏ p ∈ P,(p+1))=2^b*257^e*(∏ p ∈ P,p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X,(p+1))=2^i*257^j*(∏ p ∈ X,p) ∧
      V*(∏ p ∈ P \ X,(p+1))=2^i'*257^j'*(∏ p ∈ P \ X,p) ∧
      i+i'=b ∧ j+j'=e ∧
      ∀ Z ⊆ P, ∀ k l k' l' : ℕ,
        U*(∏ p ∈ Z,(p+1))=2^k*257^l*(∏ p ∈ Z,p) → k+k'=b → l+l'=e →
        Z=X ∧ k=i ∧ l=j ∧ k'=i' ∧ l'=j' := by
  obtain ⟨X,hx,i,j,i',j',bx,by',hb,he⟩ := allocation hP E
  refine ⟨X,hx,i,j,i',j',bx,by',hb,he,?_⟩
  intro Z hz k l k' l' bz hbk hle
  obtain ⟨xz,ik,jl⟩ := source_unique (fun p hp => hP p (hz hp)) (fun p hp => hP p (hx hp)) bz bx
  exact ⟨xz,ik,jl,by omega,by omega⟩

lemma strict_source {u t : ℕ} {S : Finset ℕ} (pos : ∀ p ∈ S, 0 < p)
    (h : (u+1)*(∏ p ∈ S, (p+1))=t*(∏ p ∈ S, p)) : u<t := by
  have den := Finset.prod_pos pos
  have inc : (∏ p ∈ S,p) ≤ ∏ p ∈ S,(p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  apply Nat.lt_of_mul_lt_mul_right (a:=∏ p ∈ S,p)
  exact ((Nat.mul_lt_mul_right den).mpr (Nat.lt_succ_self u)).trans_le
    ((Nat.mul_le_mul_left (u+1) inc).trans_eq h)

lemma dyadic_index {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (xp : ∀ p∈X, 0 < p) (yp : ∀ p∈Y, 0 < p)
    (bx : (2^a+1)*(∏ p ∈ X,(p+1))=2^i*257^j*(∏ p ∈ X,p))
    (by' : (257^e+1)*(∏ p ∈ Y,(p+1))=2^i'*257^j'*(∏ p ∈ Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) :
    (257^j).log2≤a ∧ i=a-(257^j).log2 ∧ i'=(257^j).log2+1 := by
  have lhs := strict_source xp bx
  have rhs := strict_source yp by'
  rw [← hj,pow_add] at rhs
  have top : 257^j < 2^i' := Nat.lt_of_mul_lt_mul_right rhs
  have ip : 0 < i' := by
    by_contra! H
    have iz : i'=0 := by omega
    rw [iz,pow_zero] at top
    have : 0 < 257^j := by positivity
    omega
  have il : i≤a := by omega
  let d := a-i
  have ad : a=i+d := by dsimp [d]; omega
  have id' : i'=d+1 := by dsimp [d]; omega
  rw [ad,pow_add] at lhs
  have bot : 2^d < 257^j := Nat.lt_of_mul_lt_mul_left lhs
  rw [id'] at top
  have nd : (257^j).log2=d := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_eq_of_pow_le_of_lt_pow bot.le top
  rw [nd]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1.H1 := by
  rintro ⟨J,hJ⟩ h₂
  classical
  unfold H2 at h₂
  choose A hA using h₂
  refine ⟨(Finset.range (J+1)).sup A,?_⟩
  intro n hn hu ha he h5
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p ∈ ({257}:Finset ℕ))
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hu
  obtain ⟨hp,balance⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by decide) simple
  have prime (p : ℕ) (h : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 := by
    refine ⟨(hp p h).1,(hp p h).2,?_⟩
    simpa using (Finset.mem_filter.mp h).2
  have E : (2^a+1)*(257^e+1)*(∏ p ∈ P,(p+1))=2^(a+1)*257^e*(∏ p ∈ P,p) := by
    simpa only [P,a,e,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using balance
  obtain ⟨X,hXP,i,j,i',j',bx,by',hi,hj,_⟩ := unique_allocation prime E
  have hjb := hJ n hn hu ha he h5 X hXP i j bx
  have xp (p : ℕ) (h : p∈X) := prime p (hXP h)
  have yp (p : ℕ) (h : p∈P \ X) := prime p (Finset.mem_sdiff.mp h).1
  obtain ⟨da,ie,id'⟩ := dyadic_index (fun p h => (xp p h).1.pos) (fun p h => (yp p h).1.pos) bx by' hi hj
  have epos : 0 < e := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have five : 5∈P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h5,hn.2.ne'⟩⟩,by decide⟩
  have hab := hA j a X ha da xp (by
    refine ⟨e,j',P \ X,epos,he,hj,?_,?_,yp,?_⟩
    · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
    · by_cases hx : 5∈X
      · exact Or.inl hx
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨five,hx⟩)
    · simpa only [id'] using by') (by simpa only [ie] using bx)
  exact hab.trans (Finset.le_sup (f:=A) (Finset.mem_range.mpr (by omega)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1
