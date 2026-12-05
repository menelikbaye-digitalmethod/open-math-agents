import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The bounded-horizon carry estimate after comparable cubic factors are removed.
For every B ≥ 2^4096 the same error allowance absorbs semiprime rows,
nonsquarefree rows, and every row on which one residual can be written
as p*r*s with p prime and both r,s between p and 2p. The argument uses
a clipped congruence count for cubics, independently of digit conditions.
The remaining parameter range is finite by the original logarithmic horizon.
The official parent supplies the progression coefficients and congruence count.

Credit: @JinhyeokYun -/

namespace SquareSieveBounds396
open Finset Real


theorem chebyshev_band {l u h : ℕ} (hl : 2^h ≤ l) :
    h*(((Finset.Ioc l u).filter Nat.Prime)).card ≤ 2*u := by
  have htwo : 0 < Real.log 2 := log_pos (by norm_num)
  have four : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  have sub : ((Finset.Ioc l u).filter Nat.Prime) ⊆ ((Finset.Ioc 0 u).filter Nat.Prime) := by
    intro p hp
    obtain ⟨b,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,(mem_Ioc.mp b).2⟩,pr⟩
  have point (p : ℕ) (hp : p ∈ ((Finset.Ioc l u).filter Nat.Prime)) : h*log 2 ≤ log p := by
    have hp2 := hl.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le
    have cast : (2:ℝ)^h ≤ p := by exact_mod_cast hp2
    simpa [log_pow] using log_le_log (by positivity : 0 < (2:ℝ)^h) cast
  have posWeight (p : ℕ) (hp : p ∈ ((Finset.Ioc 0 u).filter Nat.Prime)) (_ : p ∉ ((Finset.Ioc l u).filter Nat.Prime)) : 0 ≤ log p :=
    log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  have low := (sum_le_sum point).trans (sum_le_sum_of_subset_of_nonneg sub posWeight)
  have upper := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg u)
  simp only [Chebyshev.theta,Nat.floor_natCast,four] at upper
  change (∑ p ∈ ((Finset.Ioc 0 u).filter Nat.Prime), log p) ≤ _ at upper
  simp only [sum_const,nsmul_eq_mul] at low
  have cast : (h:ℝ)*(((Finset.Ioc l u).filter Nat.Prime)).card ≤ 2*u := by
    apply (le_of_mul_le_mul_right (a:=log 2) _ htwo)
    nlinarith [low.trans upper]
  exact_mod_cast cast


private theorem dyadic_tail {B : ℕ} (big : 2^4096 ≤ B) (d : ℕ) :
    (∑ p ∈ ((Finset.Ioc B (B*2^d)).filter Nat.Prime), (1/(p:ℝ)^2)) + 1/(512*(B*2^d:ℕ):ℝ) ≤ 1/(512*(B:ℝ)) := by
  have bp : 0 < B := (pow_pos (by decide) _).trans_le big
  induction d with
  | zero => simp
  | succ d ih =>
    let U := B*2^d
    have up : 0 < U := Nat.mul_pos bp (pow_pos (by decide) _)
    have bu : B ≤ U := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    have bigU : 2^4096 ≤ U := big.trans bu
    have next : B*2^(d+1)=2*U := by dsimp [U]; ring
    have pieces : ((Finset.Ioc B (2*U)).filter Nat.Prime) = ((Finset.Ioc B U).filter Nat.Prime) ∪ ((Finset.Ioc U (2*U)).filter Nat.Prime) := by
      ext p
      constructor
      · intro hp
        obtain ⟨b,pr⟩ := mem_filter.mp hp
        obtain ⟨lo,hi⟩ := mem_Ioc.mp b
        by_cases mid : p ≤ U
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,mid⟩,pr⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hi⟩,pr⟩)
      · intro hp
        rcases mem_union.mp hp with left | right
        · obtain ⟨m,pr⟩ := mem_filter.mp left
          obtain ⟨lo,hi⟩ := mem_Ioc.mp m
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,by omega⟩,pr⟩
        · obtain ⟨m,pr⟩ := mem_filter.mp right
          obtain ⟨lo,hi⟩ := mem_Ioc.mp m
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hi⟩,pr⟩
    have disj : Disjoint (((Finset.Ioc B U).filter Nat.Prime)) (((Finset.Ioc U (2*U)).filter Nat.Prime)) := by
      apply disjoint_left.mpr
      intro p left right
      have l := (mem_Ioc.mp (mem_filter.mp left).1).2
      have r := (mem_Ioc.mp (mem_filter.mp right).1).1
      omega
    have cnt := chebyshev_band (u:=2*U) bigU
    have realCnt : (4096:ℝ)*(((Finset.Ioc U (2*U)).filter Nat.Prime)).card ≤ 2*(2*(U:ℝ)) := by exact_mod_cast cnt
    have ur : (0:ℝ) < U := by exact_mod_cast up
    have term (p : ℕ) (mem : p ∈ ((Finset.Ioc U (2*U)).filter Nat.Prime)) : (1/(p:ℝ)^2) ≤ 1/(U:ℝ)^2 := by
      have ul : (U:ℝ) ≤ p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp mem).1).1.le
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ur.le ul 2)
    have sums := sum_le_sum term
    simp only [sum_const,nsmul_eq_mul] at sums
    have block : (∑ p ∈ ((Finset.Ioc U (2*U)).filter Nat.Prime), (1/(p:ℝ)^2)) ≤ 1/(1024*(U:ℝ)) := by
      apply sums.trans
      field_simp
      nlinarith [mul_nonneg ur.le (sub_nonneg.mpr realCnt)]
    rw [next,pieces,sum_union disj]
    change (∑ p ∈ ((Finset.Ioc B U).filter Nat.Prime), (1/(p:ℝ)^2))+1/(512*(U:ℝ)) ≤ _ at ih
    push_cast
    have half : 1/(512*(2*(U:ℝ))) = 1/(1024*(U:ℝ)) := by ring
    have whole : 1/(512*(U:ℝ)) = 2*(1/(1024*(U:ℝ))) := by ring
    rw [half]
    rw [whole] at ih
    linarith

theorem tail {B : ℕ} (big : 2^4096 ≤ B) (Y : ℕ) :
    (∑ p ∈ ((Finset.Ioc B Y).filter Nat.Prime), (1/(p:ℝ)^2)) ≤ 1/(512*(B:ℝ)) := by
  have bp : 0<B := (pow_pos (by decide) _).trans_le big
  have cover : Y ≤ B*2^Y := (Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_left _ bp)
  have sub : ((Finset.Ioc B Y).filter Nat.Prime) ⊆ ((Finset.Ioc B (B*2^Y)).filter Nat.Prime) := by
    intro p hp
    obtain ⟨b,hprime⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp b
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,u.trans cover⟩,hprime⟩
  have mono := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)^2) sub
    (fun i _ _ => by positivity)
  exact mono.trans ((le_add_of_nonneg_right (by positivity)).trans (dyadic_tail big Y))

private theorem factorial_big {B : ℕ} (big : 2^4096 ≤ B) : 2^(128*B) ≤ B.factorial := by
  have gap := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 194 ≤ 4096)
  have known := gap.trans big
  have four : (2:ℕ)^194 = 4*2^192 := by norm_num
  have base : 2^192 ≤ B/3 := by omega
  have mul : 128*B ≤ 192*(B-B/3) := by omega
  calc
    _ ≤ 2^(192*(B-B/3)) := Nat.pow_le_pow_right (by decide) mul
    _ = (2^192)^(B-B/3) := pow_mul _ _ _
    _ ≤ (B/3)^(B-B/3) := Nat.pow_le_pow_left base _
    _ ≤ (B/3).factorial*(B/3)^(B-B/3) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ B.factorial := Nat.factorial_mul_pow_sub_le_factorial (by omega)

theorem prime_error {A B T : ℕ} (big : 2^4096 ≤ B) (fac : B.factorial ≤ A)
    (size : 1024*A ≤ T) : 512*B*(((Finset.Ioc B (Nat.sqrt (A*T))).filter Nat.Prime)).card ≤ T := by
  let Y := Nat.sqrt (A*T)
  let Z := 2^(64*B)
  have ap : 0<A := (Nat.factorial_pos B).trans_le fac
  have ay : A ≤ Y := Nat.le_sqrt'.mpr (by nlinarith [Nat.mul_le_mul_left A (show A≤T by omega)])
  have ybound : 32*Y ≤ T := by
    have root : Y^2 ≤ A*T := Nat.sqrt_le' _
    have atb := Nat.mul_le_mul_right T size
    by_contra! bad
    have lt := pow_lt_pow_left₀ bad (Nat.zero_le T) (by decide : 2 ≠ 0)
    nlinarith
  have zs : Z^2 ≤ Y := by
    calc
      Z^2 = 2^(128*B) := by dsimp [Z]; rw [←pow_mul]; congr 1; ring
      _ ≤ Y := ((factorial_big big).trans fac).trans ay
  have cb : 64*B ≤ Z := Nat.lt_two_pow_self.le
  have low : 32*B*(((Finset.Ioc B Z).filter Nat.Prime)).card ≤ Y := by
    have cnt : (((Finset.Ioc B Z).filter Nat.Prime)).card ≤ Z := by
      exact (card_filter_le _ _).trans (by simp)
    calc
      _ ≤ Z*Z := Nat.mul_le_mul (by omega) cnt
      _ ≤ Y := by simpa [pow_two] using zs
  have hi := chebyshev_band (l:=Z) (u:=Y) (show 2^(64*B) ≤ Z from le_rfl)
  have total : (((Finset.Ioc B Y).filter Nat.Prime)).card ≤ (((Finset.Ioc B Z).filter Nat.Prime)).card+(((Finset.Ioc Z Y).filter Nat.Prime)).card := by
    apply (card_le_card (show ((Finset.Ioc B Y).filter Nat.Prime) ⊆ ((Finset.Ioc B Z).filter Nat.Prime) ∪ ((Finset.Ioc Z Y).filter Nat.Prime) from ?_)).trans (card_union_le _ _)
    intro p hp
    obtain ⟨b,pr⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp b
    by_cases cp : p ≤ Z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,cp⟩,pr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,u⟩,pr⟩)
  change 512*B*(((Finset.Ioc B Y).filter Nat.Prime)).card ≤ T
  nlinarith [Nat.mul_le_mul_left (32*B) total]

end SquareSieveBounds396

namespace FactorialHorizon396

theorem binary_factorial (k : ℕ) : 2^((k-2)*2^k) ≤ (2^k).factorial := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let b := 2^k
    have bp : 0 < b := pow_pos (by decide) _
    have next : 2^(k+1)=2*b := by dsimp [b]; ring
    have expo : (k+1-2)*(2*b) ≤ (k-2)*b + k*b := by
      have scal : (k+1-2)*2 ≤ (k-2)+k := by omega
      nlinarith only [Nat.mul_le_mul_right b scal]
    calc
      _ = 2^((k+1-2)*(2*b)) := by rw [next]
      _ ≤ 2^((k-2)*b+k*b) := Nat.pow_le_pow_right (by decide) expo
      _ = 2^((k-2)*b)*b^b := by rw [pow_add,pow_mul (2:ℕ) k b]
      _ ≤ b.factorial*b^b := Nat.mul_le_mul_right _ ih
      _ ≤ (2*b).factorial := by
        have h := Nat.factorial_mul_pow_sub_le_factorial (n:=b) (m:=2*b) (by omega)
        simpa only [show 2*b-b=b by omega] using h
      _ = _ := by rw [next]

theorem factorial_lower (B : ℕ) : 2^((Nat.log 2 B-2)*B) ≤ B.factorial := by
  by_cases zero : B=0
  · simp [zero]
  let k := Nat.log 2 B
  let b := 2^k
  have cut : b≤B := Nat.pow_log_le_self 2 zero
  have restore : b+(B-b)=B := by omega
  have exp : (k-2)*B ≤ (k-2)*b+k*(B-b) := by
    have ie := Nat.mul_le_mul_right (B-b) (show k-2≤k by omega)
    calc
      _ = (k-2)*b+(k-2)*(B-b) := by rw [←Nat.mul_add,restore]
      _ ≤ _ := Nat.add_le_add_left ie _
  calc
    _ ≤ 2^((k-2)*b+k*(B-b)) := Nat.pow_le_pow_right (by decide) exp
    _ = 2^((k-2)*b)*b^(B-b) := by rw [pow_add,pow_mul (2:ℕ) k (B-b)]
    _ ≤ b.factorial*b^(B-b) := Nat.mul_le_mul_right _ (binary_factorial k)
    _ ≤ _ := Nat.factorial_mul_pow_sub_le_factorial cut

end FactorialHorizon396

namespace UniformPair396
open Finset SquareSieveBounds396 FactorialHorizon396

private theorem triple_exp {n : ℕ} (hn : 4≤n) : 3*n ≤ 2^n := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le hn
  subst n
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4+(k+1)=(4+k)+1 by omega,pow_succ]
    omega

theorem prime_cut {B Y : ℕ} (bp : 0<B) (big : 2^(4000*B)≤Y) :
    1000*B*(((Finset.Ioc B Y).filter Nat.Prime)).card ≤ Y := by
  let Z := 2^(3000*B)
  have tiny : 3000*B ≤ 2^(1000*B) := (show 3000*B = 3*(1000*B) by ring) ▸ triple_exp (by omega)
  have lc : (((Finset.Ioc B Z).filter Nat.Prime)).card ≤ Z := (card_filter_le _ _).trans (by simp)
  have lo : 3000*B*(((Finset.Ioc B Z).filter Nat.Prime)).card ≤ Y := calc
    _ ≤ 2^(1000*B)*2^(3000*B) := Nat.mul_le_mul tiny lc
    _ = 2^(4000*B) := by rw [←pow_add]; congr 1; ring
    _ ≤ Y := big
  have hi := chebyshev_band (l:=Z) (u:=Y) (show 2^(3000*B)≤Z from le_rfl)
  have total : (((Finset.Ioc B Y).filter Nat.Prime)).card ≤ (((Finset.Ioc B Z).filter Nat.Prime)).card+(((Finset.Ioc Z Y).filter Nat.Prime)).card := by
    apply (card_le_card (show ((Finset.Ioc B Y).filter Nat.Prime) ⊆ ((Finset.Ioc B Z).filter Nat.Prime) ∪ ((Finset.Ioc Z Y).filter Nat.Prime) from ?_)).trans (card_union_le _ _)
    intro p hp
    obtain ⟨band,pr⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp band
    by_cases cp : p≤Z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,cp⟩,pr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,u⟩,pr⟩)
  nlinarith only [lo,hi,Nat.mul_le_mul_left (3000*B) total]

theorem clipped {A T Y p h : ℕ} (ap : 0<A) (yp : 0<Y) (sq : Y^2 ≤ 2*A*T)
    (hT : h*p≤T) (hA : h*A≤36*p) : h ≤ 9*T/Y := by
  apply (Nat.le_div_iff_mul_le yp).mpr
  by_cases large : Y≤9*p
  · nlinarith only [Nat.mul_le_mul_left h large,hT]
  · apply Nat.le_of_mul_le_mul_right (c:=A) _ ap
    nlinarith only [Nat.mul_le_mul_right Y hA,Nat.mul_le_mul_left Y (show 9*p≤Y by omega),sq,
      Nat.zero_le (A*T)]

theorem quadratic {A B T : ℕ} (fac : B.factorial≤A) (hB : 2^4096≤B) (hT : 1024*A≤T)
    (c : ℕ → ℕ) (U : Finset ℕ)
    (cop : ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B<p → p.Coprime (c i))
    (cover : ∀ u ∈ U, ∃ i ∈ range 18, ∃ p : ℕ, p.Prime ∧ B<p ∧
      p^2≤2*A*T ∧ A*(u+1)≤36*p^2 ∧ u<T ∧ c i*(u+1)≡1 [MOD p]) :
    4*B*U.card≤T := by
  classical
  let Y := Nat.sqrt (2*A*T)
  let P := ((Finset.Ioc B Y).filter Nat.Prime)
  let N := fun p => min T (36*p^2/A)
  let hit (i p : ℕ) := (range (N p)).filter fun u => c i*(u+1) ≡ 1 [MOD p]
  have ap : 0<A := (Nat.factorial_pos _).trans_le fac
  have ay : A≤Y := Nat.le_sqrt'.mpr (by nlinarith [Nat.mul_le_mul_left A (show A≤T by omega)])
  have yp := ap.trans_le ay
  have sq : Y^2 ≤ 2*A*T := Nat.sqrt_le' _
  have yt : Y≤T := by
    have b := Nat.mul_le_mul_right T hT
    by_contra! bad
    nlinarith [pow_lt_pow_left₀ bad (Nat.zero_le T) (by decide : 2≠0)]
  have bp : 0<B := (pow_pos (by decide) _).trans_le hB
  have log := (Nat.le_log_iff_pow_le (by decide : 1<2) bp.ne').mpr hB
  have exp : 2^(4000*B)≤Y := (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B
    (show 4000 ≤ Nat.log 2 B-2 by omega))).trans ((factorial_lower B).trans (fac.trans ay))
  have dens := prime_cut bp exp
  change 1000*B*P.card≤Y at dens
  have inc : U ⊆ (range 18).biUnion fun i => P.biUnion (hit i) := by
    intro u hu
    obtain ⟨i,hi,p,pr,b,sq,cut,ut,cong⟩ := cover u hu
    have pm : p∈P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨b,Nat.le_sqrt'.mpr sq⟩,pr⟩
    have us : u+1≤36*p^2/A := (Nat.le_div_iff_mul_le ap).mpr (by simpa only [Nat.mul_comm] using cut)
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨p,pm,mem_filter.mpr ⟨mem_range.mpr (lt_min ut (by omega)),cong⟩⟩⟩
  have each (i : ℕ) (hi : i∈range 18) (p : ℕ) (hp : p∈P) : (hit i p).card ≤ 9*T/Y+1 := by
    obtain ⟨band,pr⟩ := mem_filter.mp hp
    apply (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.congruence_count (c i) (N p) p (cop i hi p pr (mem_Ioc.mp band).1)).trans
    apply Nat.add_le_add_right
    apply clipped ap yp sq ((Nat.div_mul_le_self _ _).trans (min_le_left ..))
    have cap : N p/p ≤ (36*p^2/A)/p := Nat.div_le_div_right (min_le_right ..)
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm A p,←Nat.div_div_eq_div_mul,show 36*p^2=(36*p)*p by ring,Nat.mul_div_cancel _ pr.pos] at cap
    exact (Nat.le_div_iff_mul_le ap).mp cap
  have row (i : ℕ) (hi : i∈range 18) : (P.biUnion (hit i)).card ≤ P.card*(9*T/Y+1) := by
    apply card_biUnion_le.trans ((sum_le_sum (each i hi)).trans_eq ?_)
    simp
  have cnt : U.card ≤ 18*(P.card*(9*T/Y+1)) := calc
    _ ≤ _ := (card_le_card inc).trans card_biUnion_le
    _ ≤ ∑ _i ∈ range 18, P.card*(9*T/Y+1) := sum_le_sum row
    _ = _ := by simp
  have div := Nat.div_mul_le_self (9*T) Y
  have low := Nat.mul_le_mul_right (9*T/Y+1) dens
  nlinarith only [low,cnt,Nat.mul_le_mul_left (4*B) cnt,div,yt]

end UniformPair396

namespace UniformSemiprimes396
open Finset
open scoped Classical

theorem semiprime_rows (B T : ℕ) (big : 2^4096≤B) :
    let M := 2431*Nat.factorial 18
    let A := M*B.factorial
    let n (u : ℕ) := M*(B.factorial*(u+1))-1
    let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
    let S := (range T).filter fun u => ∀ i ∈ range 18, ∀ p : ℕ,
      p.Prime → B<p → p∣q u i → p^2≤n u+n u
    let U := S.filter fun u => ∃ i < 18, ∃ p w : ℕ, p.Prime ∧ w.Prime ∧ p*w=q u i
    1024*A≤T → 4*B*U.card≤T := by
  classical
  intro M A n q S U size
  let c := fun i => M/(i+1)*B.factorial
  have h35 : 35 ≤ B := (le_trans (by decide : 35≤2^6) (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 6≤4096))).trans big
  have fac : B.factorial≤A := Nat.le_mul_of_pos_left _ (by decide : 0<2431*Nat.factorial 18)
  apply UniformPair396.quadratic fac big size c
  · intro i hi p pr b
    have cp := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.coprime_sq_coeff h35 hi pr b
    exact cp.of_dvd_left (dvd_pow_self _ (by decide : 2≠0))
  · intro u hu
    simp only [U,mem_filter] at hu
    obtain ⟨us,i,hi,p,w,pr,wp,pw⟩ := hu
    have ih := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i (mem_range.mpr hi)
    have cm : (i+1)*(M/(i+1))=M := ih.1
    have val : 0<q u i := pw ▸ Nat.mul_pos pr.pos wp.pos
    have left : 0<c i := Nat.mul_pos (show 0<M/(i+1) by have : 2≤M/(i+1) := ih.2.1; omega) (Nat.factorial_pos _)
    have pos : 0 < c i*(u+1) := Nat.mul_pos left (show 0<u+1 by omega)
    have linear : A*(u+1) = (i+1)*(q u i+1) := by
      have positive : 0 < M/(i+1)*(B.factorial*(u+1)) := by simpa only [c,Nat.mul_assoc] using pos
      have eq : q u i+1 = M/(i+1)*(B.factorial*(u+1)) := Nat.sub_add_cancel (by omega)
      rw [eq,←Nat.mul_assoc,cm]; exact Nat.mul_assoc ..
    let z := max p w
    have prime : z.Prime ∧ z∣q u i := by
      rcases le_total p w with l | l
      · simp only [z,max_eq_right l]; exact ⟨wp,pw ▸ dvd_mul_left w p⟩
      · simp only [z,max_eq_left l]; exact ⟨pr,⟨w,pw.symm⟩⟩
    have zb := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.rough_of_factorial_step (mem_range.mpr hi)
      (Nat.mem_primeFactors.mpr ⟨prime.1,prime.2,val.ne'⟩)
    have sq := (mem_filter.mp us).2 i (mem_range.mpr hi) z prime.1 zb prime.2
    have ut := mem_range.mp (mem_filter.mp us).1
    have nt : n u≤A*T := calc
      _ ≤ M*(B.factorial*(u+1)) := Nat.sub_le _ _
      _ = A*(u+1) := (Nat.mul_assoc ..).symm
      _ ≤ A*T := Nat.mul_le_mul_left _ (by omega)
    have zz : q u i≤z^2 := by rw [←pw,pow_two]; exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)
    refine ⟨i,mem_range.mpr hi,z,prime.1,zb,by nlinarith,?_,ut,?_⟩
    · rw [linear]
      have upper := Nat.mul_le_mul (show i+1≤18 by omega) (show q u i+1≤z^2+1 by omega)
      nlinarith [show 0<z^2 from pow_pos prime.1.pos _]
    · apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' pos).mpr
      simpa only [c,Nat.mul_assoc] using prime.2

end UniformSemiprimes396

namespace BalancedTriples396
open Finset SquareSieveBounds396 FactorialHorizon396
open scoped Classical

private theorem clipped {A T Y p h : ℕ} (ap : 0<A) (yp : 0<Y) (cube : Y^3≤A*T)
    (ht : h*p≤T) (ha : h*A≤90*p^2) : h≤5*T/Y := by
  apply (Nat.le_div_iff_mul_le yp).mpr
  by_cases large : Y≤5*p
  · nlinarith only [Nat.mul_le_mul_left h large,ht]
  · apply Nat.le_of_mul_le_mul_right (c:=A) _ ap
    have pow := Nat.pow_le_pow_left (show 5*p≤Y by omega) 2
    nlinarith only [Nat.mul_le_mul_right Y ha,Nat.mul_le_mul_right Y pow,cube]

theorem cubic {A B T : ℕ} (fac : B.factorial≤A) (big : 2^4096≤B) (span : A≤T)
    (c : ℕ → ℕ) (U : Finset ℕ)
    (cop : ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B<p → p.Coprime (c i))
    (cover : ∀ u ∈ U, ∃ i ∈ range 18, ∃ p : ℕ, p.Prime ∧ B<p ∧
      p^3≤A*T ∧ A*(u+1)≤90*p^3 ∧ u<T ∧ c i*(u+1)≡1 [MOD p]) :
    6*B*U.card≤T := by
  classical
  let Y := Nat.nthRoot 3 (A*T)
  let P := ((Finset.Ioc B Y).filter Nat.Prime)
  let N := fun p => min T (90*p^3/A)
  let hit (i p : ℕ) := (range (N p)).filter fun u => c i*(u+1) ≡ 1 [MOD p]
  have ap : 0<A := (Nat.factorial_pos _).trans_le fac
  have enough : 100≤B := (le_trans (by decide : 100≤2^7)
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 7≤4096))).trans big
  have log := (Nat.le_log_iff_pow_le (by decide : 1<2) (show B≠0 by omega)).mpr big
  have exp : 2^(4050*B)≤A := (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B
    (show 4050 ≤ Nat.log 2 B-2 by omega))).trans ((factorial_lower B).trans fac)
  have hor : 2^(2700*B)≤Y := by
    apply (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr
    calc
      _ = 2^(4050*B)*2^(4050*B) := by rw [←pow_mul,←pow_add]; congr 1; ring
      _ ≤ _ := Nat.mul_le_mul exp (exp.trans span)
  have yp : 0<Y := (pow_pos (by decide) _).trans_le hor
  have cube : Y^3≤A*T := Nat.pow_nthRoot_le (Or.inl (by decide : 3≠0))
  have yt : Y≤T := by
    apply Nat.lt_succ_iff.mp ((Nat.nthRoot_lt_iff (by decide : 3≠0)).mpr ?_)
    nlinarith only [Nat.mul_le_mul_right T span,Nat.zero_le (T^3),Nat.zero_le (T^2),Nat.zero_le T]
  let b := 2*B/3
  have bl : b≤B := by dsimp [b]; omega
  have cap := UniformPair396.prime_cut (show 0<b by dsimp [b]; omega)
    ((Nat.pow_le_pow_right (by decide : 0<2) (show 4000*b≤2700*B by dsimp [b]; omega)).trans hor)
  have pin : P ⊆ ((Finset.Ioc b Y).filter Nat.Prime) := by
    intro p hp
    obtain ⟨band,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨bl.trans_lt (mem_Ioc.mp band).1,(mem_Ioc.mp band).2⟩,pr⟩
  have dens : 650*B*P.card≤Y :=
    (Nat.mul_le_mul (show 650*B≤1000*b by dsimp [b]; omega) (card_le_card pin)).trans cap
  have inc : U ⊆ (range 18).biUnion fun i => P.biUnion (hit i) := by
    intro u hu
    obtain ⟨i,hi,p,pr,large,upper,cut,ut,cong⟩ := cover u hu
    have pm : p∈P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨large,(Nat.le_nthRoot_iff (by decide : 3≠0)).mpr upper⟩,pr⟩
    have us : u+1≤90*p^3/A := (Nat.le_div_iff_mul_le ap).mpr (by simpa only [Nat.mul_comm] using cut)
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨p,pm,mem_filter.mpr ⟨mem_range.mpr (lt_min ut (by omega)),cong⟩⟩⟩
  have each (i : ℕ) (hi : i∈range 18) (p : ℕ) (hp : p∈P) : (hit i p).card ≤ 5*T/Y+1 := by
    obtain ⟨band,pr⟩ := mem_filter.mp hp
    apply (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.congruence_count (c i) (N p) p (cop i hi p pr (mem_Ioc.mp band).1)).trans
    apply Nat.add_le_add_right
    apply clipped ap yp cube ((Nat.div_mul_le_self _ _).trans (min_le_left ..))
    have cut : N p/p ≤ (90*p^3/A)/p := Nat.div_le_div_right (min_le_right ..)
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm A p,←Nat.div_div_eq_div_mul,show 90*p^3=(90*p^2)*p by ring,Nat.mul_div_cancel _ pr.pos] at cut
    exact (Nat.le_div_iff_mul_le ap).mp cut
  have row (i : ℕ) (hi : i∈range 18) : (P.biUnion (hit i)).card ≤ P.card*(5*T/Y+1) := by
    apply card_biUnion_le.trans ((sum_le_sum (each i hi)).trans_eq ?_)
    simp
  have cnt : U.card ≤ 18*(P.card*(5*T/Y+1)) := calc
    _ ≤ _ := (card_le_card inc).trans card_biUnion_le
    _ ≤ ∑ _i ∈ range 18, P.card*(5*T/Y+1) := sum_le_sum row
    _ = _ := by simp
  have div := Nat.div_mul_le_self (5*T) Y
  have low := Nat.mul_le_mul_right (5*T/Y+1) dens
  nlinarith only [low,Nat.mul_le_mul_left (6*B) cnt,div,yt]

theorem comparable_rows (B T : ℕ) (big : 2^4096≤B) :
    let M := 2431*Nat.factorial 18
    let A := M*B.factorial
    let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
    let U := (range T).filter fun u => ∃ i<18, ∃ p r s : ℕ, p.Prime ∧ p≤r ∧ p ≤ s ∧
      r≤2*p ∧ s≤2*p ∧ p*r*s=q u i
    A≤T → 6*B*U.card≤T := by
  classical
  intro M A q U span
  let c := fun i => M/(i+1)*B.factorial
  have h35 : 35 ≤ B := (le_trans (by decide : 35≤2^6) (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 6≤4096))).trans big
  have fac : B.factorial≤A := Nat.le_mul_of_pos_left _ (by decide : 0<2431*Nat.factorial 18)
  apply cubic fac big span c
  · intro i hi p pr b
    have cp := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.coprime_sq_coeff h35 hi pr b
    exact cp.of_dvd_left (dvd_pow_self _ (by decide : 2≠0))
  · intro u hu
    simp only [U,mem_filter] at hu
    obtain ⟨ut,i,hi,p,r,s,pr,rl,sl,ru,su,eq⟩ := hu
    have small : p^3≤q u i := by
      rw [←eq,show p^3=p*p*p by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left p rl) sl
    have large : q u i≤4*p^3 := by
      rw [←eq]; calc
        _ ≤ p*(2*p)*(2*p) := Nat.mul_le_mul (Nat.mul_le_mul_left p ru) su
        _ = _ := by ring
    have val : 0<q u i := (pow_pos pr.pos _).trans_le small
    have pd : p∣q u i := ⟨r*s,by rw [←eq,Nat.mul_assoc]⟩
    have pb := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.rough_of_factorial_step (mem_range.mpr hi)
      (Nat.mem_primeFactors.mpr ⟨pr,pd,val.ne'⟩)
    have ih := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i (mem_range.mpr hi)
    have cm : (i+1)*(M/(i+1))=M := ih.1
    have left : 0<c i := Nat.mul_pos (show 0<M/(i+1) by have : 2≤M/(i+1) := ih.2.1; omega) (Nat.factorial_pos _)
    have pos : 0 < c i*(u+1) := Nat.mul_pos left (show 0<u+1 by omega)
    have linear : A*(u+1) = (i+1)*(q u i+1) := by
      have positive : 0 < M/(i+1)*(B.factorial*(u+1)) := by simpa only [c,Nat.mul_assoc] using pos
      have eq : q u i+1 = M/(i+1)*(B.factorial*(u+1)) := Nat.sub_add_cancel (by omega)
      rw [eq,←Nat.mul_assoc,cm]; exact Nat.mul_assoc ..
    have ut' := mem_range.mp ut
    have horiz : q u i≤A*T := calc
      _ ≤ (i+1)*(q u i+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
      _ = A*(u+1) := linear.symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    refine ⟨i,mem_range.mpr hi,p,pr,pb,small.trans horiz,?_,ut',?_⟩
    · rw [linear]
      have upper := Nat.mul_le_mul (show i+1≤18 by omega) (show q u i+1≤4*p^3+1 by omega)
      nlinarith only [upper,show 0<p^3 from pow_pos pr.pos _]
    · apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' pos).mpr
      simpa only [c,Nat.mul_assoc] using pd

end BalancedTriples396

namespace BalancedResidual396
open Finset SquareSieveBounds396
open scoped Classical

theorem square (B T : ℕ) (big : 2^4096≤B) :
    let M := 2431*Nat.factorial 18
    let A := M*B.factorial
    let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
    let E := (range T).filter fun u => ∃ i<18, ¬Squarefree (q u i)
    1024*A≤T → 12*B*E.card≤T := by
  classical
  intro M A q E size
  have B35 : 35 ≤ B := (le_trans (by decide : 35 ≤ 2^6)
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 6≤4096))).trans big
  have Bp : 0 < B := by omega
  have Ap : B.factorial ≤ A := Nat.le_mul_of_pos_left _ (by decide : 0 < 2431*Nat.factorial 18)
  let Y := Nat.sqrt (A*T)
  let P := ((Finset.Ioc B Y).filter Nat.Prime)
  let c := fun i => M/(i+1)*B.factorial
  let hit := fun i p => (range T).filter (fun u => c i*(u+1) ≡ 1 [MOD p^2])
  let all := (range 18).biUnion fun i => P.biUnion (hit i)
  have subset : E ⊆ all := by
    intro u hu
    simp only [E,mem_filter] at hu
    obtain ⟨ut,i,ib,nsq⟩ := hu
    have ui := mem_range.mp ut
    have hi := mem_range.mpr ib
    have coeff := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i hi
    have hpq : 0 < q u i := by
      have one : 0 < B.factorial*(u+1) := Nat.mul_pos (Nat.factorial_pos _) (by omega)
      have low := Nat.le_mul_of_pos_right (M/(i+1)) one
      change 0 < M/(i+1)*(B.factorial*(u+1))-1
      have lower : 2 ≤ M/(i+1) := coeff.2.1
      omega
    have hbad := mt Nat.squarefree_iff_prime_squarefree.mpr nsq
    push Not at hbad
    obtain ⟨p,prime,sqdiv⟩ := hbad
    have hd : p^2 ∣ q u i := by simpa only [pow_two] using sqdiv
    have pf := Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self _ (by decide : 2≠0)).trans hd,hpq.ne'⟩
    have hpB := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.rough_of_factorial_step hi pf
    have ht : q u i ≤ A*T := calc
      q u i ≤ M/(i+1)*(B.factorial*(u+1)) := Nat.sub_le _ _
      _ ≤ M*(B.factorial*T) := Nat.mul_le_mul (Nat.div_le_self ..) (Nat.mul_le_mul_left _ (by omega))
      _ = A*T := (Nat.mul_assoc ..).symm
    have upper : p ≤ Y := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hpq hd).trans ht)
    apply mem_biUnion.mpr
    refine ⟨i,hi,mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB,upper⟩,prime⟩,?_⟩⟩
    apply mem_filter.mpr
    refine ⟨ut,Nat.ModEq.symm ?_⟩
    have pos : 1 ≤ c i*(u+1) := by
      have lower : 2 ≤ M/(i+1) := coeff.2.1
      have cp : 0 < c i := Nat.mul_pos (show 0<M/(i+1) by omega) (Nat.factorial_pos _)
      exact Nat.mul_pos cp (by omega)
    apply (Nat.modEq_iff_dvd' pos).mpr
    simpa only [c,Nat.mul_assoc] using hd
  have row (i : ℕ) (hi : i ∈ range 18) : (P.biUnion (hit i)).card ≤
      (∑ p ∈ P, T/p^2)+P.card := by
    calc
      _ ≤ ∑ p ∈ P, (hit i p).card := card_biUnion_le
      _ ≤ ∑ p ∈ P, (T/p^2+1) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨band,prime⟩ := mem_filter.mp hp
        exact OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.congruence_count (c i) T (p^2)
          (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.coprime_sq_coeff B35 hi prime (mem_Ioc.mp band).1)
      _ = _ := by simp [sum_add_distrib]
  have eb : E.card ≤ 18*((∑ p ∈ P, T/p^2)+P.card) := calc
    _ ≤ all.card := card_le_card subset
    _ ≤ ∑ i ∈ range 18, (P.biUnion (hit i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range 18, ((∑ p ∈ P, T/p^2)+P.card) := sum_le_sum row
    _ = _ := by simp
  have sumBound : ((∑ p ∈ P, T/p^2:ℕ):ℝ) ≤ (T:ℝ)/(512*(B:ℝ)) := calc
    _ = ∑ p ∈ P, ((T/p^2:ℕ):ℝ) := Nat.cast_sum ..
    _ ≤ ∑ p ∈ P, (T:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p _
      calc
        _ ≤ (T:ℝ)/((p^2:ℕ):ℝ) := Nat.cast_div_le
        _ = (T:ℝ)*(1/(p:ℝ)^2) := by simp [div_eq_mul_inv]
    _ = (T:ℝ)*∑ p ∈ P, (1/(p:ℝ)^2) := (mul_sum ..).symm
    _ ≤ (T:ℝ)*(1/(512*(B:ℝ))) := mul_le_mul_of_nonneg_left (tail big Y) (by positivity)
    _ = _ := by ring
  have pos : 0 < (512:ℝ)*B := by positivity
  have large := (le_div_iff₀ pos).mp sumBound
  have err := prime_error big Ap size
  change 512*B*P.card ≤ T at err
  have divs : 512*B*∑ p ∈ P, T/p^2 ≤ T := by
    exact_mod_cast (show (512:ℝ)*B*((∑ p ∈ P, T/p^2:ℕ):ℝ) ≤ T by linarith)
  nlinarith [Nat.mul_le_mul_left (12*B) eb]

theorem residual (B T : ℕ) (large : 2^4096≤B) :
    let M := 2431*Nat.factorial 18
    let A := M*B.factorial
    let n (u : ℕ) := M*(B.factorial*(u+1))-1
    let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
    let S := (range T).filter fun u => ∀ i ∈ range 18, ∀ p : ℕ,
      p.Prime → B<p → p∣q u i → p^2≤n u+n u
    let E := (range T).filter fun u => ∃ i<18, ¬Squarefree (q u i)
    let V := (range T).filter fun u => ∃ i<18, ∃ p r s : ℕ, p.Prime ∧ p≤r ∧ p ≤ s ∧
      r≤2*p ∧ s≤2*p ∧ p*r*s=q u i
    36*(T/B+Nat.sqrt (A*T)+1)<S.card → ∀ P C : Finset ℕ,
      (∀ u ∈ P, u∈S ∧ ∃ i<18, ∃ p w : ℕ, p.Prime ∧ w.Prime ∧ p*w=q u i) →
      ((C \ E) \ V).card + T/B ≤ S.card/2 →
      (P \ C).card + ((C \ E).card + (C∩E).card) + T/(2*B) ≤ S.card/2 := by
  classical
  intro M A n q S E V dense P C data residual
  have cap : S.card≤T := (card_filter_le ..).trans (card_range T).le
  have low : 36*(Nat.sqrt (A*T)+1)≤T :=
    (Nat.mul_le_mul_left 36 (Nat.add_le_add_right (Nat.le_add_left _ (T/B)) 1)).trans (dense.le.trans cap)
  have span : 1024*A≤T := by
    apply Nat.le_of_mul_le_mul_right (c:=T) _ (by omega)
    nlinarith only [Nat.pow_le_pow_left low 2,Nat.lt_succ_sqrt' (A*T),Nat.zero_le (A*T)]
  let U := S.filter fun u => ∃ i<18, ∃ p w : ℕ, p.Prime ∧ w.Prime ∧ p*w=q u i
  have inc : P ⊆ U := by
    intro u hu
    simp only [U,mem_filter]
    exact data u hu
  have budget := UniformSemiprimes396.semiprime_rows B T large span
  change 4*B*U.card≤T at budget
  have sq := square B T large span
  change 12*B*E.card≤T at sq
  have cub := BalancedTriples396.comparable_rows B T large (show A≤T by omega)
  change 6*B*V.card≤T at cub
  have bp : 0<B := (pow_pos (by decide) _).trans_le large
  have pcap : (P \ C).card ≤ U.card := card_le_card (sdiff_subset.trans inc)
  have ecap : (C∩E).card ≤ E.card := card_le_card inter_subset_right
  have vcap : ((C \ E)∩V).card ≤ V.card := card_le_card inter_subset_right
  have split := card_sdiff_add_card_inter (C \ E) V
  have half : (P \ C).card+(C∩E).card+((C \ E)∩V).card ≤ T/(2*B) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*B)).mpr
    nlinarith only [budget,sq,cub,Nat.mul_le_mul_left (4*B) pcap,
      Nat.mul_le_mul_left (12*B) ecap,Nat.mul_le_mul_left (6*B) vcap]
  have floor : 2*(T/(2*B)) ≤ T/B := by
    apply (Nat.le_div_iff_mul_le bp).mpr
    nlinarith only [Nat.div_mul_le_self T (2*B)]
  omega

end BalancedResidual396

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ B T : ℕ, B<2^4096 →
  let M := 2431 * Nat.factorial 18
  let A := M*B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let S := (range T).filter fun u => ∀ i∈range 18, ∀ p : ℕ,
    p.Prime → B < p → p∣q u i → p^2 ≤ n u+n u
  let h := 2*Nat.log 2 B+15
  let digits (u i p w : ℕ) : Prop := T < p^h ∧ p^2 ≤ n u ∧
    Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j < Nat.log p (n u)-1, 2*((((i+1)*w)/p^j)%p) < p
  let pairs := S.filter fun u => ∃ i < 18, ∃ p w : ℕ, p.Prime ∧ B < p ∧ w.Prime ∧ B < w ∧
    p ≤ (i+1)*w ∧ w ≤ 2*(i+1)*p ∧ p*w=q u i ∧ digits u i p w
  let triples := S.filter fun u => ∃ i < 18, ∃ p r s : ℕ, p.Prime ∧ B < p ∧ r.Prime ∧ B < r ∧
    r ≤ s ∧ p*(r*s)=q u i ∧ digits u i p (r*s)
  let C : ℕ := 20*2736
  let cell := fun j : ℕ => (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p∣q u i ∧ p^(j+2) ≤ 1024*n u ∧ n u ≤ 1024*p^(j+2)
  let deep := fun m => ((range (2*h)).filter (fun j=>m ≤ j)).biUnion cell
  let E := (range T).filter (fun u => ∃ i < 18, ¬Squarefree (q u i))
  Nat.log B.factorial T < 7*(72*C+20) →
  (69 ≤ B ∧ (216 < B ∨ (Real.log ((A*T:ℕ):ℝ))^2 < 40000*(A:ℝ))) →
  36*(T/B+Nat.sqrt (A*T)+1) < S.card →
  (∀ m ≤ 2*h, m=0 ∨ 2^(2*(16*m*C+2*(m+8))+1) ≤ B →
    T < (if m=0 then 2*B else 4*B)*(deep m).card) →
  (2^(748800*B) ≤ T → 4*B*(pairs\triples).card ≤ T) →
  (∀ J, 4096 ≤ J → 2^J ≤ B → 4*B*E.card ≤ T) →
  (pairs\triples).card+((triples\E).card+(triples∩E).card)+T/(2*B) ≤ S.card/2

def H2 : Prop := ∀ B T : ℕ, 2^4096≤B →
  let M := 2431 * Nat.factorial 18
  let A := M*B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let S := (range T).filter fun u => ∀ i∈range 18, ∀ p : ℕ,
    p.Prime → B < p → p∣q u i → p^2 ≤ n u+n u
  let h := 2*Nat.log 2 B+15
  let digits (u i p w : ℕ) : Prop := T < p^h ∧ p^2 ≤ n u ∧
    Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j < Nat.log p (n u)-1, 2*((((i+1)*w)/p^j)%p) < p
  let triples := S.filter fun u => ∃ i < 18, ∃ p r s : ℕ, p.Prime ∧ B < p ∧ r.Prime ∧ B < r ∧
    r ≤ s ∧ p*(r*s)=q u i ∧ digits u i p (r*s)
  let C : ℕ := 20*2736
  let cell := fun j : ℕ => (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p∣q u i ∧ p^(j+2) ≤ 1024*n u ∧ n u ≤ 1024*p^(j+2)
  let deep := fun m => ((range (2*h)).filter (fun j=>m ≤ j)).biUnion cell
  let E := (range T).filter (fun u => ∃ i < 18, ¬Squarefree (q u i))
  let V := (range T).filter fun u => ∃ i<18, ∃ p r s : ℕ, p.Prime ∧ p≤r ∧ p ≤ s ∧
    r≤2*p ∧ s≤2*p ∧ p*r*s=q u i
  Nat.log B.factorial T < 7*(72*C+20) →
  (69 ≤ B ∧ (216 < B ∨ (Real.log ((A*T:ℕ):ℝ))^2 < 40000*(A:ℝ))) →
  36*(T/B+Nat.sqrt (A*T)+1) < S.card →
  (∀ m ≤ 2*h, m=0 ∨ 2^(2*(16*m*C+2*(m+8))+1) ≤ B →
    T < (if m=0 then 2*B else 4*B)*(deep m).card) →
  ((triples \ E) \ V).card + T/B ≤ S.card/2

theorem bounded_box {B T K : ℕ} (small : B<2^4096) (base : 69≤B) (positive : 0<T)
    (hor : Nat.log B.factorial T<K) : T<(2^4096).factorial^K := by
  have bp : 1<B.factorial := (show 1<Nat.factorial 2 by decide).trans_le (Nat.factorial_le (by omega))
  exact ((Nat.log_lt_iff_lt_pow bp positive.ne').mp hor).trans_le
    (Nat.pow_le_pow_left (Nat.factorial_le small.le) K)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  classical
  intro finite core B T M A n q S h digits pairs triples C cell deep E horizon feasible dense deepHyp single rep
  by_cases big : 2^4096≤B
  · apply BalancedResidual396.residual B T big dense pairs triples
    · intro u hu
      simp only [pairs,mem_filter] at hu
      obtain ⟨us,i,hi,p,w,pp,_pb,wp,_wb,_c1,_c2,pw,_digits⟩ := hu
      exact ⟨us,i,hi,p,w,pp,wp,pw⟩
    · exact core B T big horizon feasible dense deepHyp
  · exact finite B T (Nat.lt_of_not_ge big) horizon feasible dense deepHyp single rep


end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
