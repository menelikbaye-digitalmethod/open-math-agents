import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun

/-! Squarefree exceptions among the eighteen residuals of reduction #89759.
The prime-square contribution is summed over dyadic prime bands. The
rounding term uses the factorial coefficient to make the count of
eligible primes small enough uniformly down to the stated endpoint. -/

namespace SquareSieveBounds396
open Finset Real

def primeBand (l u : ℕ) := (Ioc l u).filter Nat.Prime

theorem chebyshev_band {l u h : ℕ} (hl : 2^h ≤ l) :
    h*(primeBand l u).card ≤ 2*u := by
  have htwo : 0 < Real.log 2 := log_pos (by norm_num)
  have four : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  have sub : primeBand l u ⊆ primeBand 0 u := by
    intro p hp
    obtain ⟨b,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,(mem_Ioc.mp b).2⟩,pr⟩
  have point (p : ℕ) (hp : p ∈ primeBand l u) : h*log 2 ≤ log p := by
    have hp2 := hl.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le
    have cast : (2:ℝ)^h ≤ p := by exact_mod_cast hp2
    simpa [log_pow] using log_le_log (by positivity : 0 < (2:ℝ)^h) cast
  have posWeight (p : ℕ) (hp : p ∈ primeBand 0 u) (_ : p ∉ primeBand l u) : 0 ≤ log p :=
    log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  have low := (sum_le_sum point).trans (sum_le_sum_of_subset_of_nonneg sub posWeight)
  have upper := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg u)
  simp only [Chebyshev.theta,Nat.floor_natCast,four] at upper
  change (∑ p ∈ primeBand 0 u, log p) ≤ _ at upper
  simp only [sum_const,nsmul_eq_mul] at low
  have cast : (h:ℝ)*(primeBand l u).card ≤ 2*u := by
    apply (le_of_mul_le_mul_right (a:=log 2) _ htwo)
    nlinarith [low.trans upper]
  exact_mod_cast cast

noncomputable def weight (p : ℕ) : ℝ := 1/(p:ℝ)^2

private theorem dyadic_tail {B : ℕ} (big : 2^4096 ≤ B) (d : ℕ) :
    (∑ p ∈ primeBand B (B*2^d), weight p) + 1/(512*(B*2^d:ℕ):ℝ) ≤ 1/(512*(B:ℝ)) := by
  have bp : 0 < B := (pow_pos (by decide) _).trans_le big
  induction d with
  | zero => simp [primeBand]
  | succ d ih =>
    let U := B*2^d
    have up : 0 < U := Nat.mul_pos bp (pow_pos (by decide) _)
    have bu : B ≤ U := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    have bigU : 2^4096 ≤ U := big.trans bu
    have next : B*2^(d+1)=2*U := by dsimp [U]; ring
    have pieces : primeBand B (2*U) = primeBand B U ∪ primeBand U (2*U) := by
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
    have disj : Disjoint (primeBand B U) (primeBand U (2*U)) := by
      apply disjoint_left.mpr
      intro p left right
      have l := (mem_Ioc.mp (mem_filter.mp left).1).2
      have r := (mem_Ioc.mp (mem_filter.mp right).1).1
      omega
    have cnt := chebyshev_band (u:=2*U) bigU
    have realCnt : (4096:ℝ)*(primeBand U (2*U)).card ≤ 2*(2*(U:ℝ)) := by exact_mod_cast cnt
    have ur : (0:ℝ) < U := by exact_mod_cast up
    have term (p : ℕ) (mem : p ∈ primeBand U (2*U)) : weight p ≤ 1/(U:ℝ)^2 := by
      have ul : (U:ℝ) ≤ p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp mem).1).1.le
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ur.le ul 2)
    have sums := sum_le_sum term
    simp only [sum_const,nsmul_eq_mul] at sums
    have block : (∑ p ∈ primeBand U (2*U), weight p) ≤ 1/(1024*(U:ℝ)) := by
      apply sums.trans
      field_simp
      nlinarith [mul_nonneg ur.le (sub_nonneg.mpr realCnt)]
    rw [next,pieces,sum_union disj]
    change (∑ p ∈ primeBand B U, weight p)+1/(512*(U:ℝ)) ≤ _ at ih
    push_cast
    have half : 1/(512*(2*(U:ℝ))) = 1/(1024*(U:ℝ)) := by ring
    have whole : 1/(512*(U:ℝ)) = 2*(1/(1024*(U:ℝ))) := by ring
    rw [half]
    rw [whole] at ih
    linarith

theorem tail {B : ℕ} (big : 2^4096 ≤ B) (Y : ℕ) :
    (∑ p ∈ primeBand B Y, weight p) ≤ 1/(512*(B:ℝ)) := by
  have bp : 0<B := (pow_pos (by decide) _).trans_le big
  have cover : Y ≤ B*2^Y := (Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_left _ bp)
  have sub : primeBand B Y ⊆ primeBand B (B*2^Y) := by
    intro p hp
    obtain ⟨b,hprime⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp b
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,u.trans cover⟩,hprime⟩
  have mono := sum_le_sum_of_subset_of_nonneg (f:=weight) sub
    (fun i _ _ => by dsimp [weight]; positivity)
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
    (size : 1024*A ≤ T) : 512*B*(primeBand B (Nat.sqrt (A*T))).card ≤ T := by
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
  have low : 32*B*(primeBand B Z).card ≤ Y := by
    have cnt : (primeBand B Z).card ≤ Z := by
      exact (card_filter_le _ _).trans (by simp)
    calc
      _ ≤ Z*Z := Nat.mul_le_mul (by omega) cnt
      _ ≤ Y := by simpa [pow_two] using zs
  have hi := chebyshev_band (l:=Z) (u:=Y) (show 2^(64*B) ≤ Z from le_rfl)
  have total : (primeBand B Y).card ≤ (primeBand B Z).card+(primeBand Z Y).card := by
    apply (card_le_card (show primeBand B Y ⊆ primeBand B Z ∪ primeBand Z Y from ?_)).trans (card_union_le _ _)
    intro p hp
    obtain ⟨b,pr⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp b
    by_cases cp : p ≤ Z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,cp⟩,pr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,u⟩,pr⟩)
  change 512*B*(primeBand B Y).card ≤ T
  nlinarith [Nat.mul_le_mul_left (32*B) total]

end SquareSieveBounds396

namespace SquareSieveTarget396
open Finset SquareSieveBounds396

theorem squarefree_exception :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro B T M A q E J jbig jb size
  have lowerPower {a j : ℕ} (h : a ≤ j) (cap : (2:ℕ)^j ≤ B) : 2^a ≤ B :=
    (Nat.pow_le_pow_right (by decide) h).trans cap
  have big := lowerPower jbig jb
  have B35 : 35 ≤ B := (le_trans (by decide : 35 ≤ 2^6)
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 6≤4096))).trans big
  have Bp : 0 < B := by omega
  have Ap : B.factorial ≤ A := Nat.le_mul_of_pos_left _ (by decide : 0 < 2431*Nat.factorial 18)
  let Y := Nat.sqrt (A*T)
  let P := primeBand B Y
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
    _ ≤ ∑ p ∈ P, (T:ℝ)*weight p := by
      apply sum_le_sum
      intro p _
      calc
        _ ≤ (T:ℝ)/((p^2:ℕ):ℝ) := Nat.cast_div_le
        _ = (T:ℝ)*weight p := by simp [weight,div_eq_mul_inv]
    _ = (T:ℝ)*∑ p ∈ P, weight p := (mul_sum ..).symm
    _ ≤ (T:ℝ)*(1/(512*(B:ℝ))) := mul_le_mul_of_nonneg_left (tail big Y) (by positivity)
    _ = _ := by ring
  have pos : 0 < (512:ℝ)*B := by positivity
  have large := (le_div_iff₀ pos).mp sumBound
  have err := prime_error big Ap size
  change 512*B*P.card ≤ T at err
  have divs : 512*B*∑ p ∈ P, T/p^2 ≤ T := by
    exact_mod_cast (show (512:ℝ)*B*((∑ p ∈ P, T/p^2:ℕ):ℝ) ≤ T by linarith)
  nlinarith [Nat.mul_le_mul_left (4*B) eb]

end SquareSieveTarget396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  SquareSieveTarget396.squarefree_exception
