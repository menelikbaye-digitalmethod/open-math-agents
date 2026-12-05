import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @JinhyeokYun

/-! Divisor switching and a quadratic-band sieve for the eighteen residuals of #89759.
The larger of the two prime factors controls both the modulus and the length
of its progression. A single Chebyshev estimate bounds all the prime-pair rows. -/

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

end SquareSieveBounds396

namespace CofactorSieve396
open Finset SquareSieveBounds396

theorem prime_count {B Y : ℕ} (hy : 2^(200000*B) ≤ Y) :
    20000*B*(primeBand B Y).card ≤ Y := by
  let Z := 2^(100000*B)
  have zs : Z^2 ≤ Y := by
    simpa only [Z,←pow_mul,show 100000*B*2=200000*B by ring] using hy
  have cb : 100000*B ≤ Z := Nat.lt_two_pow_self.le
  have lc : (primeBand B Z).card ≤ Z := (card_filter_le _ _).trans (by simp)
  have low : 100000*B*(primeBand B Z).card ≤ Y :=
    (Nat.mul_le_mul cb lc).trans (by simpa [pow_two] using zs)
  have high := chebyshev_band (l:=Z) (u:=Y) (show 2^(100000*B) ≤ Z from le_rfl)
  have total : (primeBand B Y).card ≤ (primeBand B Z).card+(primeBand Z Y).card := by
    apply (card_le_card (show primeBand B Y ⊆ primeBand B Z ∪ primeBand Z Y from ?_)).trans (card_union_le _ _)
    intro p hp
    obtain ⟨b,pr⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp b
    by_cases cp : p ≤ Z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,cp⟩,pr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,u⟩,pr⟩)
  nlinarith [Nat.mul_le_mul_left (100000*B) total]

theorem quadratic_sieve {A B T : ℕ} (ap : 0<A) (size : 1024*A ≤ T)
    (huge : 2^(748800*B) ≤ T) (coeff : ℕ → ℕ) (U : Finset ℕ)
    (cop : ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B<p → p.Coprime (coeff i))
    (cover : ∀ u ∈ U, ∃ i ∈ range 18, ∃ p : ℕ, p.Prime ∧ B<p ∧
      p^2 ≤ 2*A*T ∧ A*(u+1) ≤ 36*p^2 ∧ coeff i*(u+1) ≡ 1 [MOD p]) :
    4*B*U.card ≤ T := by
  classical
  let Y := Nat.sqrt (2*A*T)
  let P := primeBand B Y
  let hit (i p : ℕ) := (range (36*p^2/A)).filter fun u => coeff i*(u+1) ≡ 1 [MOD p]
  have subset : U ⊆ (range 18).biUnion fun i => P.biUnion (hit i) := by
    intro u hu
    obtain ⟨i,hi,p,pr,b,sq,cut,cong⟩ := cover u hu
    have pm : p ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨b,Nat.le_sqrt'.mpr sq⟩,pr⟩
    have point : u+1 ≤ 36*p^2/A := (Nat.le_div_iff_mul_le ap).mpr (by simpa [Nat.mul_comm] using cut)
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨p,pm,mem_filter.mpr ⟨mem_range.mpr (by omega),cong⟩⟩⟩
  have each (i : ℕ) (hi : i∈range 18) (p : ℕ) (hp : p∈P) :
      (hit i p).card ≤ 36*Y/A+1 := by
    obtain ⟨band,pr⟩ := mem_filter.mp hp
    obtain ⟨b,pY⟩ := mem_Ioc.mp band
    have cnt := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.congruence_count
      (coeff i) (36*p^2/A) p (cop i hi p pr b)
    apply cnt.trans
    apply Nat.add_le_add_right
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm A p, ←Nat.div_div_eq_div_mul,
      show 36*p^2 = (36*p)*p by ring, Nat.mul_div_cancel _ pr.pos]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ pY)
  have row (i : ℕ) (hi : i∈range 18) : (P.biUnion (hit i)).card ≤ P.card*(36*Y/A+1) := by
    calc
      _ ≤ ∑ p ∈ P, (hit i p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ P, (36*Y/A+1) := sum_le_sum (each i hi)
      _ = _ := by simp
  have count : U.card ≤ 18*(P.card*(36*Y/A+1)) := calc
    _ ≤ _ := card_le_card subset
    _ ≤ ∑ i ∈ range 18, (P.biUnion (hit i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range 18, P.card*(36*Y/A+1) := sum_le_sum row
    _ = _ := by simp
  have sq : Y^2 ≤ 2*A*T := Nat.sqrt_le' _
  have cap : Y ≤ T := by
    have bound := Nat.mul_le_mul_right T (show 2*A ≤ T by omega)
    by_contra! bad
    nlinarith [pow_lt_pow_left₀ bad (Nat.zero_le T) (by decide : 2≠0)]
  have hy : 2^(200000*B) ≤ Y := Nat.le_sqrt'.mpr (by
    rw [←pow_mul]
    have ex := Nat.pow_le_pow_right (by decide : 0<2) (show 200000*B*2 ≤ 748800*B by omega)
    exact (ex.trans huge).trans (Nat.le_mul_of_pos_left T (by omega)))
  have small := prime_count hy
  change 20000*B*P.card ≤ Y at small
  have div := Nat.div_mul_le_self (36*Y) A
  have share : A*(36*Y/A+1) ≤ 36*Y+A := by nlinarith
  have twice : (20000*B*P.card)*(A*(36*Y/A+1)) ≤ Y*(36*Y+A) :=
    Nat.mul_le_mul small share
  have last : 4*B*U.card*A ≤ T*A := by
    have times := Nat.mul_le_mul_right (4*B*A) count
    have ya := Nat.mul_le_mul_right A cap
    nlinarith
  exact Nat.le_of_mul_le_mul_right last ap

end CofactorSieve396

namespace CofactorTarget396
open Finset CofactorSieve396

theorem switch_and_sieve :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro B T M A n q S h digits R pairs triples B69 size
  let c := fun i => M/(i+1)*B.factorial
  have ap : 0 < A := Nat.mul_pos (by decide : 0<2431*Nat.factorial 18) (Nat.factorial_pos B)
  have coef (i : ℕ) (hi : i<18) := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i (mem_range.mpr hi)
  have affine {u i : ℕ} (hi : i<18) :
      A*(u+1) = (i+1)*(q u i+1) ∧ n u = (i+1)*q u i+i ∧ 0<q u i := by
    have step : (i+1)*(M/(i+1))=M := (coef i hi).1
    have lower : 2≤M/(i+1) := (coef i hi).2.1
    have pos : 0 < B.factorial*(u+1) := Nat.mul_pos (Nat.factorial_pos B) (by omega)
    have two := Nat.le_mul_of_pos_right (M/(i+1)) pos
    have eq : q u i+1 = M/(i+1)*(B.factorial*(u+1)) := Nat.sub_add_cancel (by omega)
    have lift : A*(u+1) = (i+1)*(q u i+1) := by rw [eq,←Nat.mul_assoc,step]; exact Nat.mul_assoc .. 
    have ns : n u+1 = A*(u+1) := calc
      n u+1 = M*(B.factorial*(u+1)) :=
        Nat.sub_add_cancel (Nat.mul_pos (show 0<M by decide) pos)
      _ = A*(u+1) := (Nat.mul_assoc ..).symm
    have qpos : 0<q u i := by omega
    refine ⟨lift,?_,qpos⟩
    nlinarith
  have rough {u i p : ℕ} (hi : i<18) (pr : p.Prime) (dvd : p ∣ q u i) : B<p :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.rough_of_factorial_step (mem_range.mpr hi)
      (Nat.mem_primeFactors.mpr ⟨pr,dvd,(affine (u:=u) hi).2.2.ne'⟩)
  have partition : R = pairs ∪ triples := by
    ext u
    constructor
    · intro hu
      simp only [R,mem_filter] at hu
      obtain ⟨us,i,hi,p,pr,b,div,good⟩ := hu
      let w := q u i/p
      have pw : p*w=q u i := Nat.mul_div_cancel' div
      have ws : 0<w := Nat.pos_of_ne_zero (by
        intro zero
        rw [zero,mul_zero] at pw
        exact (affine (u:=u) hi).2.2.ne' pw.symm)
      have site := (affine (u:=u) hi).2.1
      have bound : p^2 ≤ n u := good.2.1
      have lower : p ≤ (i+1)*w := by
        by_contra! bad
        have ne := Nat.mul_le_mul_left p (show (i+1)*w+1≤p by omega)
        rw [←pw] at site
        nlinarith
      have wone : w≠1 := by intro bad; rw [bad,mul_one] at lower; omega
      have wd : w ∣ q u i := pw ▸ dvd_mul_left w p
      by_cases wp : w.Prime
      · have wb := rough hi wp wd
        have sq : w^2 ≤ n u+n u := (mem_filter.mp us).2 i (mem_range.mpr hi) w wp wb wd
        have upper : w ≤ 2*(i+1)*p := by
          by_contra! bad
          have ne := Nat.mul_le_mul_left w (show 2*(i+1)*p+1 ≤ w by omega)
          rw [←pw] at site
          nlinarith
        apply mem_union_left
        simp only [pairs,mem_filter]
        exact ⟨us,i,hi,p,w,pr,b,wp,wb,lower,upper,pw,good⟩
      · let r := w.minFac
        let s := w/r
        have rp : r.Prime := Nat.minFac_prime wone
        have rd : r∣w := Nat.minFac_dvd w
        have rs : r*s=w := Nat.mul_div_cancel' rd
        have rsle : r ≤ s := by
          have sq := Nat.minFac_sq_le_self ws wp
          change r^2 ≤ w at sq
          rw [←rs,pow_two] at sq
          exact Nat.le_of_mul_le_mul_left sq rp.pos
        apply mem_union_right
        simp only [triples,mem_filter]
        exact ⟨us,i,hi,p,r,s,pr,b,rp,rough hi rp (rd.trans wd),rsle,by rwa [rs],by rwa [rs]⟩
    · intro inU
      simp only [R,mem_filter]
      rcases mem_union.mp inU with up | ut
      · simp only [pairs,mem_filter] at up
        obtain ⟨us,i,hi,p,w,pr,b,_,_,_,_,pw,good⟩ := up
        refine ⟨us,i,hi,p,pr,b,⟨w,pw.symm⟩,?_⟩
        simpa only [←pw,Nat.mul_div_cancel_left _ pr.pos] using good
      · simp only [triples,mem_filter] at ut
        obtain ⟨us,i,hi,p,r,s,pr,b,_,_,_,pw,good⟩ := ut
        refine ⟨us,i,hi,p,pr,b,⟨r*s,pw.symm⟩,?_⟩
        simpa only [←pw,Nat.mul_div_cancel_left _ pr.pos] using good
  refine ⟨by rw [partition,card_sdiff_add_card],?_⟩
  intro huge
  apply quadratic_sieve ap size huge c
  · intro i hi p pr b
    have cp := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.coprime_sq_coeff (show 35 ≤ B by omega) hi pr b
    exact cp.of_dvd_left (dvd_pow_self _ (by decide : 2≠0))
  · intro u hu
    have up := (mem_sdiff.mp hu).1
    simp only [pairs,mem_filter] at up
    obtain ⟨us,i,hi,p,w,pr,b,wp,wb,_,_,pw,_⟩ := up
    let z := max p w
    have prop : z.Prime ∧ B<z ∧ z∣q u i := by
      rcases le_total p w with h | h
      · simp only [z,max_eq_right h]
        exact ⟨wp,wb,pw ▸ dvd_mul_left w p⟩
      · simp only [z,max_eq_left h]
        exact ⟨pr,b,⟨w,pw.symm⟩⟩
    have qs : q u i≤z^2 := by rw [←pw,pow_two]; exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)
    have uu := mem_range.mp (mem_filter.mp us).1
    have nbound : n u ≤ A*T := calc
      n u ≤ M*(B.factorial*(u+1)) := Nat.sub_le _ _
      _ = A*(u+1) := (Nat.mul_assoc ..).symm
      _ ≤ A*T := Nat.mul_le_mul_left _ (by omega)
    have sq := (mem_filter.mp us).2 i (mem_range.mpr hi) z prop.1 prop.2.1 prop.2.2
    refine ⟨i,mem_range.mpr hi,z,prop.1,prop.2.1,by nlinarith,?_,?_⟩
    · rw [(affine (u:=u) hi).1]
      have prod := Nat.mul_le_mul (show i+1≤18 by omega) (show q u i+1≤z^2+1 by omega)
      have zpos := prop.1.pos
      nlinarith [show 0<z^2 from pow_pos zpos _]
    · have pos := (affine (u:=u) hi).2.2
      change 0<M/(i+1)*(B.factorial*(u+1))-1 at pos
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (show 1 ≤ c i*(u+1) by dsimp only [c]; rw [Nat.mul_assoc]; omega)).mpr
      simpa only [c,Nat.mul_assoc] using prop.2.2

end CofactorTarget396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  CofactorTarget396.switch_and_sieve
