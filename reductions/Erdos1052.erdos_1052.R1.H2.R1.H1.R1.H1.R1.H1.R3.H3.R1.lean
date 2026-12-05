import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3
-- Credit: @drdedge

/-! Splitting the seed at an odd multiple of T partitions the prime-successor balance into two components with a total of five copies of 3. One- and two-charge exclusions are encoded by H1. A complementary component of charge zero fails the Mersenne tail bound. When T is a power of 2 the first possible parent of an exceptional terminal is excluded modulo 11. For a ≥ 10000, these facts force large dyadic multiples to be powers of 2 and odd exponents to be prime. The three remaining cases retain the ancestor's original sieve.

The Graham path bound is from the merged reductions. The component trees for H1 were independently checked at charges one and two. -/

namespace SevenFrontier
open Finset

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

end SevenFrontier

namespace SevenFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end SevenFrontier

/-! The initial balance uses only the exponent of 3 and squarefreeness away from 2 and 3. -/
namespace SevenComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 2000000 in
theorem stripped {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7) :
    let a:=padicValNat 2 n
    ∃P : Finset ℕ,(∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) ∧
      (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) := by
  classical
  dsimp only
  rw [←Nat.factorization_def n Nat.prime_two]
  let a:=n.factorization 2
  have nn := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2≤n.factorization r := fun g => r3 ((kernel r).mp
      ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [seven] at E
  change (2^a+1)*(1+3^7)*(∏p∈Q,(p+1))=2^(a+1)*3^7*∏p∈Q,p at E
  have F := facts hp (prime_dvd_three_pow (e:=7)) E
  have down {p q : ℕ} (pP:p∈Q) (pq:q.Prime) (n2:q≠2) (n3:q≠3) (d:q∣p+1) : q∈Q :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p547 : 547∈Q := F.2.2.2.2.2.2.1 547 (by norm_num) (by decide) (by decide) (by decide)
  have p137 := down (q:=137) p547 (by norm_num) (by decide) (by decide) (by decide)
  have p23 := down (q:=23) p137 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {23,137,547}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I,insert_subset_iff,p547,p137,p23]
  have balance : (2^a+1)*256*(∏q∈P,(q+1)) = 2^(a+1)*243*∏q∈P,q := by
    rw [←prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at E
    change (2^a+1)*(1+3^7)*((∏q∈P,(q+1))*(∏q∈I,(q+1))) =
      2^(a+1)*3^7*((∏q∈P,q)*(∏q∈I,q)) at E
    have va : (∏q∈I,(q+1))=1814976 := by decide +kernel
    have vb : (∏q∈I,q)=1723597 := by decide +kernel
    rw [va,vb] at E
    apply Nat.eq_of_mul_eq_mul_left (n:=15512373) (by decide)
    linear_combination E
  refine ⟨P,?_,balance⟩
  intro p h
  obtain ⟨hQ,hI⟩ := mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p≠3 := by simpa using (mem_filter.mp hQ).2
  exact ⟨pr.1,by omega,hI⟩

end SevenComponents

/-! Partition the prime successors according to two factors of the external source. -/
namespace SevenComponents
open Finset

theorem partition_source (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 3<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

end SevenComponents

/-! Identify the dyadic normalization of both source components. -/
namespace SevenComponents
open Finset


theorem levels {h : ℕ} (hh:h≤5) :
    2^(((3^h:ℕ).log2))≤3^h ∧ 3^h<2^(((3^h:ℕ).log2)+1) ∧ ((3^h:ℕ).log2) + ((3^(5-h):ℕ).log2)=7 := by
  interval_cases h <;> decide +kernel

theorem dyadic_split {C D a : ℕ} (eq : C*D=2^(a-7)*3^5) :
    ∃ u h : ℕ,u≤a-7 ∧ h≤5 ∧ C=2^u*3^h ∧ D=2^(a-7-u)*3^(5-h) := by
  have cd : C∣2^(a-7)*3^5 := eq ▸ dvd_mul_right C D
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul cd
  obtain ⟨u,hu,fu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨h,hh,gh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dg
  rw [fu,gh] at fg
  refine ⟨u,h,hu,hh,fg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=2^u*3^h) (by positivity)
  conv_lhs => rw [←fg,eq]
  have x : 2^(a-7)=2^u*2^(a-7-u) := by rw [←pow_add]; congr 1; omega
  have y : 3^5=3^h*3^(5-h) := by rw [←pow_add]; congr 1; omega
  rw [x,y]; ring

theorem source_le {F C : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (eq : F*(∏q∈P,(q+1))=C*(∏q∈P,q)) : F≤C := by
  have inc : (∏q∈P,q)≤∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq eq) (prod_pos pr)

theorem normalized {T a G u h : ℕ} (hh:h≤5) (tbig : 100≤T) (ta:T≤a)
    (factor : (2^T+1)*G=2^a+1) (lo : 2^T+1≤2^u*3^h)
    (hi : (2^u*3^h)*G≤2^(a-7)*3^5) : u+((3^h:ℕ).log2)=T := by
  obtain ⟨low,high,_⟩:=levels hh
  have ga : 0<G := by
    by_contra! e
    have z:G=0 := by omega
    simp [z] at factor
  have pa : (128:ℕ)*2^(a-7)=2^a := by
    calc 128*2^(a-7) = 2^(7+(a-7)) := by rw [pow_add]; norm_num
         _ = 2^a := by congr 1; omega
  have up : 128*(2^u*3^h)<243*(2^T+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=G)
    have high' := Nat.mul_le_mul_left 128 hi
    calc 128*(2^u*3^h)*G ≤ 2^a*243 := by
           calc _ = 128*((2^u*3^h)*G) := by ring
                _ ≤ 128*(2^(a-7)*3^5) := high'
                _ = 2^a*243 := by rw [←pa]; ring
         _ < 243*(2^T+1)*G := by nlinarith only [factor]
  apply Nat.le_antisymm
  · by_contra! more
    have lead : 2^(T+1)≤2^(u+((3^h:ℕ).log2)) := Nat.pow_le_pow_right (by decide) more
    have cmp := Nat.mul_le_mul_left (2^u) low
    rw [pow_add 2 u (((3^h:ℕ).log2))] at lead
    have zz : 32≤(2:ℕ)^T := (by decide : 32≤2^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ] at lead
    omega
  · by_contra! less
    have lead : 2^(u+(((3^h:ℕ).log2)+1))≤2^T := Nat.pow_le_pow_right (by decide) (by omega)
    have cmp:=Nat.mul_lt_mul_of_pos_left high (by positivity : 0<2^u)
    rw [pow_add] at lead
    omega

theorem source_errors {T a G : ℕ} (big:100≤T) (le:T≤a)
    (factor : (2^T+1)*G=2^a+1) :
    0<G ∧ (2:ℚ)^T ≤ (1+1/(2:ℚ)^100)*((2:ℚ)^T+1) ∧
    (2:ℚ)^T+1 ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^T ∧
    (2:ℚ)^(a-T) ≤ (1+1/(2:ℚ)^100)*G ∧
    (G:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^(a-T) := by
  let Z : ℕ := 2^T
  let Y : ℕ := 2^(a-T)
  have za : Z*Y=2^a := by dsimp [Y,Z]; rw [←pow_add]; congr 1; omega
  rw [←za] at factor
  change (Z+1)*G=Z*Y+1 at factor
  have g : 0<G := by
    by_contra! bad
    have hg:G=0 := by omega
    simp [hg] at factor
  have yy : 0<Y := by dsimp [Y]; positivity
  have bound : (2:ℕ)^100≤Z := Nat.pow_le_pow_right (by decide) big
  have eq : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have bnd : (2:ℚ)^100≤Z := by exact_mod_cast bound
  have zy : (0:ℚ)<Z := by dsimp [Z]; positivity
  have gy : G≤Y := by nlinarith only [factor,yy]
  have gyQ : (G:ℚ)≤Y := by exact_mod_cast gy
  have diff : 0≤(Y:ℚ)-G := sub_nonneg.mpr gyQ
  have diffZ:=mul_nonneg (sub_nonneg.mpr bnd) diff
  change 0<G ∧ (2:ℚ)^T≤_ ∧ _ ∧ _ ∧ _
  have zq : (Z:ℚ)=(2:ℚ)^T := by dsimp [Z]; push_cast; rfl
  have yq : (Y:ℚ)=(2:ℚ)^(a-T) := by dsimp [Y]; push_cast; rfl
  rw [←zq,←yq]
  refine ⟨g,?_,?_,?_,?_⟩
  · nlinarith only [zy]
  · linarith only [bnd]
  · nlinarith only [eq,diffZ]
  · linarith only [gyQ,show (0:ℚ)≤Y by positivity]

end SevenComponents

/-! A complementary component with zero ternary charge. -/
namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_zero_complement {T G Y : ℕ} {P : Finset ℕ}
    (large : 6≤T) (composite : ¬(T+1).Prime)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^6).trans (Nat.pow_le_pow_right (by decide) large)
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice W
    (fun q h=>⟨one_add_le_B (pr q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM (q) (hq:q∈L) : ∃k:ℕ,T+2≤k ∧ k%2=1 ∧ q+1=2^k := by
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := fun e=>composite (e ▸ pk)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤T+2) allM
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,W q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^6).trans (Nat.pow_le_pow_right (by decide) large))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have strong : 3/(4*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-3 by linarith),
      mul_nonneg (sub_nonneg.mpr z8) (le_of_lt zp),zp]
  have denom : 0<3*(4*(Z:ℚ)-2) := by linarith
  have weak : (8:ℚ)/(3*(4*(Z:ℚ)-2))<3/(4*(Z:ℚ)) := by
    rw [div_lt_div_iff₀ denom (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+2)=4*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  linarith only [gap,tail,strong,weak]

end SevenComponents

/-! The first possible parent of the exceptional Mersenne terminal is divisible by 11. -/
namespace SevenComponents

theorem dyadic_cycle (r : ℕ) : 2^(r+1)%30=
    (if r%4=0 then 2 else if r%4=1 then 4 else if r%4=2 then 8 else 16) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    have hr:=Nat.mod_lt r (by decide:0<4)
    rcases (by omega : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3) with h|h|h|h <;>
      simp [h,Nat.add_mod]

theorem first_parent_mod {r T : ℕ} (rpos : 0<r) (large : 100≤T) (dy : T=2^r)
    (prime : (T+1).Prime) : (2:ZMod 11)^(T+2)=3 := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt rpos)
  have e:=dyadic_cycle s
  rw [←dy] at e
  have h3 : T%3≠2 := by
    intro h
    have d : 3∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have f:3=T+1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d
    omega
  have h5 : T%5≠4 := by
    intro h
    have d : 5∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have f:5=T+1 := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp d
    omega
  have h30 : T%30=16 := by
    have x := Nat.mod_mod_of_dvd T (by decide : 3∣30)
    have y := Nat.mod_mod_of_dvd T (by decide : 5∣30)
    split at e <;> first | (rw [e] at x; norm_num at x; omega) | skip
    split at e <;> first | (rw [e] at y; norm_num at y; omega) | skip
    split at e <;> first | (rw [e] at x; norm_num at x; omega) | assumption
  have h10 := Nat.mod_mod_of_dvd T (by decide : 10∣30)
  rw [h30] at h10
  have exponent : T+2=10*(T/10)+8 := by omega
  rw [exponent,pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,one_mul]
  decide

end SevenComponents

/-! A complementary component with zero ternary charge. -/
namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_dyadic_zero {T G Y r : ℕ} {P : Finset ℕ}
    (rpos : 0<r) (large : 100≤T) (dy : T=2^r)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  by_cases composite : ¬(T+1).Prime
  · exact no_zero_complement (by omega) composite big factor pr power balance
  have primeT := Classical.not_not.1 composite
  have residue := first_parent_mod rpos large dy primeT
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^6).trans (Nat.pow_le_pow_right (by decide) (by omega : 6≤T))
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  let Q : ℕ := 2*Z-1
  have Qeq : Q+1=2*Z := by dsimp [Q]; omega
  have q4 : 4≤Q := by omega
  have mod3 (p) (hp:p∈P) : p%3=1 := by
    have no3 (t) (ht:t∈P) : ¬3∣t := fun dv=>by
      have e:3=t := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr t ht).1).mp dv
      have g:3<t := (pr t ht).2
      omega
    have neg : ¬3∣p+1 := by
      intro dv
      have divides := dv.trans ((dvd_prod_of_mem (fun v:ℕ=>v+1) hp).trans (dvd_mul_left _ G))
      rw [balance] at divides
      rcases Nat.prime_three.dvd_mul.mp divides with d|d
      · exact (by decide : 3∉({2}:Finset ℕ)) (only2 _ Nat.prime_three d)
      · obtain ⟨q,hq,dq⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
        exact no3 q hq dq
    have := no3 p hp
    omega
  have parents (p : ℕ) (pP:p∈P) (qP:Q∈P) (d:Q∣p+1) : 8*Q-1≤p := by
    obtain ⟨k,eq⟩:=d
    have p3:=mod3 p pP
    have q3:=mod3 Q qP
    have pOdd := (pr p pP).1.mod_two_eq_one_iff_ne_two.mpr (pp p pP).2
    have qOdd := (pr Q qP).1.mod_two_eq_one_iff_ne_two.mpr (pp Q qP).2
    have pa := congrArg (·%2) eq
    have pb := congrArg (·%3) eq
    simp only [Nat.add_mod,Nat.mul_mod,pOdd,qOdd,Nat.mod_mod,one_mul] at pa
    simp only [Nat.add_mod,Nat.mul_mod,p3,q3,Nat.mod_mod,one_mul] at pb
    by_cases big8 : 8≤k
    · have le : 8*Q≤p+1 := by simpa only [mul_comm 8 Q,eq] using Nat.mul_le_mul_left Q big8
      omega
    have k2 : k=2 := by omega
    rw [k2] at eq
    have peq : p+3=2^(T+2) := by rw [pow_add]; change p+3=Z*4; omega
    have cast := congrArg (fun v:ℕ=>(v:ZMod 11)) peq
    push_cast at cast
    rw [residue] at cast
    have dv : 11∣p := (ZMod.natCast_eq_zero_iff p 11).mp (by linear_combination cast)
    have e : 11=p := (Nat.prime_dvd_prime_iff_eq (by decide) (pr p pP).1).mp dv
    have gt:=floorP p pP
    have zz : 16≤Z := (by decide : 16≤2^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  let B : ℕ→ℚ := fun p=> if p=Q then 1+5/(4*(Q:ℚ)-1) else W p
  have qbound : (4:ℚ)≤Q := by exact_mod_cast q4
  have qbpos : (0:ℚ)<Q := by linarith
  have denomQ : 0<4*(Q:ℚ)-1 := by linarith
  have bEq : 1+5/(4*(Q:ℚ)-1)=(4*(Q:ℚ)+4)/(4*(Q:ℚ)-1) := by
    rw [show 4*(Q:ℚ)+4=(4*(Q:ℚ)-1)+5 by ring,add_div,div_self (ne_of_gt denomQ)]
  have bin (p) (hp:p∈P) : 1+1/(p:ℚ)≤B p ∧ B p≤W p := by
    by_cases same:p=Q
    · subst p
      simp only [B,if_true,ite_true]
      dsimp [W]
      constructor
      · apply add_le_add_right
        rw [div_le_div_iff₀ qbpos denomQ]; linarith
      · rw [bEq,div_le_div_iff₀ denomQ (by linarith)]; nlinarith
    · simpa [B,same,W] using (And.intro (one_add_le_B (pr p hp).1.two_le) (le_refl (W p)))
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice B bin (by
    intro p hp c hc dv _ small
    have same:c=Q := by by_contra different; exact small (by simp [B,W,different])
    subst c
    have pbound : 8*(Q:ℚ)-1≤(p:ℚ) := by
      have m:=parents p hp hc dv
      have a : 8*Q≤p+1 := by omega
      have ar : 8*(Q:ℚ)≤p+1 := by exact_mod_cast a
      linarith
    have use := (bin p hp).2
    have inc : 0≤1+1/(Q:ℚ) := by positivity
    apply (mul_le_mul_of_nonneg_left use inc).trans
    simp only [B,if_true,ite_true]
    dsimp [W]
    rw [show 1+1/(Q:ℚ)=((Q:ℚ)+1)/Q by rw [add_div,div_self (ne_of_gt qbpos)]]
    rw [bEq]
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    nlinarith only [mul_nonneg (by linarith : 0≤(Q:ℚ)+1) (sub_nonneg.mpr pbound)])
  have allM (q) (hq:q∈L.erase Q) : ∃k:ℕ,T+3≤k ∧ k%2=1 ∧ q+1=2^k := by
    have qo:=ne_of_mem_erase hq
    have hq:=mem_of_mem_erase hq
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := by
      intro ex
      rw [ex,pow_succ] at eq
      change q+1=Z*2 at eq
      exact qo (by omega)
    have ev : T%2=0 := by
      apply Nat.mod_eq_zero_of_dvd
      rw [dy]; exact dvd_pow_self 2 (by omega)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤T+3) allM
  have wt (q) (hq:q∈L) : 1≤B q := by
    apply le_trans _ (bin q (sub hq)).1
    linarith [show (0:ℚ)≤1/q by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,B q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have sumE : (∑q∈L.erase Q,(B q-1))=∑q∈L.erase Q,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub (mem_of_mem_erase hq))).2
    simp only [B,if_neg (ne_of_mem_erase hq),W]
    field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  have sumB : (∑q∈L,(B q-1)) ≤ 5/(4*(Q:ℚ)-1)+∑q∈L.erase Q,2/((q:ℚ)-1) := by
    by_cases h:Q∈L
    · calc _ = (B Q-1)+(∑q∈L.erase Q,(B q-1)) := (add_sum_erase _ _ h).symm
           _ ≤ _ := by rw [sumE]; simp [B]
    · rw [erase_eq_of_notMem h] at sumE ⊢
      rw [sumE]; linarith [div_nonneg (by norm_num : (0:ℚ)≤5) denomQ.le]
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^6).trans (Nat.pow_le_pow_right (by decide) (by omega : 6≤T)))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have z100 : (100:ℚ)≤Z := by exact_mod_cast ((by decide : 100≤(2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have strong : 49/(50*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-49 by linarith),
      mul_nonneg (sub_nonneg.mpr z100) (le_of_lt zp),zp]
  have qp : (Q:ℚ)+1=2*Z := by exact_mod_cast Qeq
  have p1 : (5:ℚ)/(4*(Q:ℚ)-1)≤16/(25*(Z:ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have p2 : (8:ℚ)/(3*(8*(Z:ℚ)-2))≤17/(50*(Z:ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+3)=8*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  have cap : (16:ℚ)/(25*(Z:ℚ))+17/(50*(Z:ℚ))=49/(50*(Z:ℚ)) := by field_simp; ring
  linarith only [p1,p2,tail,sumB,gap,cap,strong]

end SevenComponents

namespace SevenComponents
open Finset

theorem multiplier_bound (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {T n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (tbig : 100≤T) (zero : ∀ (G Y : ℕ) (P : Finset ℕ), 2^T≤Y → (2^T+1)*G=2^T*Y+1 →
    (∀p∈P,p.Prime ∧ 3<p) → (∃v:ℕ,Y=2^v) → G*(∏p∈P,(p+1))=Y*(∏p∈P,p) → False)
    (res : padicValNat 2 n%(2*T)=T) : padicValNat 2 n ≤ T := by
  classical
  let a:=padicValNat 2 n
  change a%(2*T)=T at res
  change a≤T
  by_contra! greater
  let m:=a/(2*T)
  have hm : a=T*(2*m+1) := by
    have id:=Nat.mod_add_div a (2*T)
    rw [res] at id
    change T+2*T*m=a at id
    linear_combination -id
  have posm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro m0
    simp only [m0,mul_zero,zero_add,mul_one] at hm
    exact (Nat.ne_of_gt greater) hm
  have long : 3*T≤a := by nlinarith only [hm,Nat.mul_le_mul_left T posm]
  obtain ⟨P,pr,balance⟩:=stripped perfect rep seven
  change (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) at balance
  have raw : (2^a+1)*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by
    have pow : (2:ℕ)^(a+1)=256*2^(a-7) := by
      calc 2^(a+1)=2^(8+(a-7)) := by congr 1; omega
           _=256*2^(a-7) := by rw [pow_add]; norm_num
    rw [pow] at balance
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<256)
    linear_combination balance
  have fdiv : 2^T+1∣2^a+1 := by
    have odd : Odd (2*m+1) := ⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow (2^T) 1
    simpa only [one_pow,←pow_mul,←hm] using d
  obtain ⟨G,fac⟩:=fdiv
  have eqFG : (2^T+1)*G*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by rw [←fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P (2^T+1) G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2^u*3^h)*G ≤ 2^(a-7)*3^5 := (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized hh tbig greater.le fac.symm fl upper
  have compnorm : a-7-u + ((3^(5-h):ℕ).log2)=a-T := by have := (levels hh).2.2; omega
  obtain ⟨gp,fl,fu,gl,gu⟩ := source_errors tbig greater.le fac.symm
  have ex (h u t F : ℕ) (S : Finset ℕ) (choice : h=1 ∨ h=2) (norm : u+((3^h:ℕ).log2)=t)
      (pos : 0<F) (lo : (2:ℚ)^t≤(1+1/(2:ℚ)^100)*F) (hi : (F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^t)
      (sp:∀p∈S,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
      (e:F*(∏q∈S,(q+1))=2^u*3^h*(∏q∈S,q)) : False := by
    apply unfeasible h t F S choice pos lo hi sp
    rw [←norm,pow_add]
    change F*2^(((3^h:ℕ).log2))*(∏q∈S,(q+1))=2^u*2^(((3^h:ℕ).log2))*3^h*(∏q∈S,q)
    linear_combination 2^(((3^h:ℕ).log2))*e
  have lf := fun ch => ex h u T (2^T+1) L ch norm (by positivity) (by exact_mod_cast fl) (by exact_mod_cast fu) (fun p hp=>pr p (lp hp)) left
  have rf := fun ch => ex (5-h) (a-7-u) (a-T) G R ch compnorm gp gl gu (fun p hp=>pr p (rp hp)) right
  have hzero (hz:h=0) : False := by
    subst h
    have ll : ((3^0:ℕ).log2)=0 := by decide
    rw [ll,Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
    omega
  have hfiv (hh5:h=5) : False := by
    subst h
    have l0 : ((3^(5-5):ℕ).log2)=0 := by decide
    rw [l0,Nat.add_zero] at compnorm
    simp only [Nat.sub_self,pow_zero,mul_one,compnorm] at right
    have twoT : T≤a-T := by omega
    have ff : (2^T+1)*G=2^T*2^(a-T)+1 := by rw [←pow_add,show T+(a-T)=a by omega]; exact fac.symm
    exact zero G _ R (Nat.pow_le_pow_right (by decide) twoT) ff
        (fun p hp=>⟨(pr p (rp hp)).1,(pr p (rp hp)).2.1⟩) ⟨_,rfl⟩ right
  interval_cases h
  · exact hzero rfl
  · exact lf (by decide)
  · exact lf (by decide)
  · exact rf (by decide)
  · exact rf (by decide)
  · exact hfiv rfl

theorem multiple_residue {a T k : ℕ} (pos:0<T) (odd:Odd k) (fact:a=T*k) : a%(2*T)=T := by
  obtain ⟨j,hj⟩:=odd
  rw [fact,hj,show T*(2*j+1)=T+(2*T)*j by ring,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem high_power_of_component_tables (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {n : ℕ} (perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (pos:0<padicValNat 2 n) (high:128∣padicValNat 2 n) :
    ∃ r : ℕ,7≤r ∧ padicValNat 2 n=2^r := by
  let a:=padicValNat 2 n
  let r:=a.factorization 2
  have hr : 7≤r := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt pos)).mp high
  let T:=2^r
  have t100 : 100≤T := (by decide : 100≤2^7).trans (Nat.pow_le_pow_right (by decide) hr)
  let k:=a/T
  have fac : a=T*k := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have nd : ¬2∣k := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt pos)
  have od : Odd k := by rw [Nat.odd_iff]; omega
  have bound := multiplier_bound unfeasible perfect rep seven t100
    (fun _ _ _=>no_dyadic_zero (by omega : 0<r) t100 (rfl:T=2^r)) (multiple_residue (by omega) od fac)
  exact ⟨r,hr,Nat.le_antisymm bound (Nat.le_of_dvd pos ⟨k,fac⟩)⟩

theorem odd_prime_of_component_tables (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {n : ℕ} (perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (large:10000≤padicValNat 2 n) (odd:Odd (padicValNat 2 n)) : (padicValNat 2 n).Prime := by
  let a:=padicValNat 2 n
  change a.Prime
  change 10000≤a at large
  by_contra comp
  let p:=a.minFac
  let T:=a/p
  have pp : p.Prime := Nat.minFac_prime (by omega : a≠1)
  have fac : a=T*p := (Nat.div_mul_cancel (Nat.minFac_dvd a)).symm
  have pT : p≤T := by
    have small := Nat.minFac_sq_le_self (by omega : 0<a) comp
    change p^2≤a at small
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    rw [←fac,←pow_two]; exact small
  have t100 : 100≤T := by
    by_contra! low
    have lim := Nat.mul_le_mul (by omega : T≤99) (pT.trans (by omega : T≤99))
    omega
  have oa := Nat.odd_iff.mp odd
  change a%2=1 at oa
  rw [fac,Nat.mul_mod] at oa
  have tmod : T%2=1 := by
    by_contra! bad
    have e : T%2=0 := by omega
    simp [e] at oa
  have pmod : p%2=1 := by rw [tmod,one_mul,Nat.mod_mod] at oa; exact oa
  have com : ¬(T+1).Prime := by
    intro hp
    have d:2∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d
    omega
  have upper := multiplier_bound unfeasible perfect rep seven t100
    (fun _ _ _=>no_zero_complement (by omega) com) (multiple_residue (by omega) (Nat.odd_iff.mpr pmod) fac)
  change a≤T at upper
  have bigger := Nat.mul_le_mul_left T pp.two_le
  omega

end SevenComponents

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1

/-- Components with one or two powers of three cannot realize these near-dyadic balances. -/
def H1 : Prop :=
  ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False

/-- The large dyadic exponents which are themselves powers of two. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
      (∃r : ℕ,7≤r ∧ padicValNat 2 n=2^r) →
    padicValNat 2 n ≤ A

/-- The odd prime exponents. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
      (Odd (padicValNat 2 n) ∧ (padicValNat 2 n).Prime) →
    padicValNat 2 n ≤ A

/-- The remaining even exponents have small dyadic valuation and satisfy the factor exclusion. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
      (Even (padicValNat 2 n) ∧ ¬128∣padicValNat 2 n ∧
      ∀T : ℕ,100≤T → ¬(T+1).Prime → padicValNat 2 n%(2*T)=T → padicValNat 2 n≤T) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3.H3 := by
  rintro table ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max 10000 (max B (max C D)),?_⟩
  intro n perfect rep seven sieve
  let a:=padicValNat 2 n
  change a≤_
  by_cases small : a≤10000
  · exact small.trans (le_max_left _ _)
  have large : 10000≤a := by omega
  by_cases high : 128∣a
  · have power := SevenComponents.high_power_of_component_tables table perfect rep seven (show 0<a by omega) high
    exact (hB n perfect rep seven sieve power).trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases odd : Odd a
  · have prime := SevenComponents.odd_prime_of_component_tables table perfect rep seven large odd
    exact (hC n perfect rep seven sieve ⟨odd,prime⟩).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have even : Even a := (Nat.even_or_odd a).resolve_right odd
  have factors (T : ℕ) (big:100≤T) (np:¬(T+1).Prime) (res:a%(2*T)=T) : a≤T :=
    SevenComponents.multiplier_bound table perfect rep seven big (fun _ _ _ => SevenComponents.no_zero_complement (by omega) np) res
  exact (hD n perfect rep seven sieve ⟨even,high,factors⟩).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1
