import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3
import Mathlib

/-! A coherent small-prime center rules out long Jacobsthal gaps, uniformly
in all the other residue classes. For every fixed M≥1, from any center s
divisible by the primes p≤x/M, a prime x<q≤W(M)x has s+q coprime to x#.
The proof uses Chebyshev's inequalities and a finite wheel of small totient
density. The remaining first-half intervals avoid all such inner centers. -/
namespace OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2
open Finset Nat Real Filter

/-- Starting at a coherent center, a linear window contains a prime translate
surviving every prime up to x. This hypothesis is proved below. -/
def H1 : Prop := ∀ M : ℕ, 1≤M → ∃ W : ℕ, 0<W ∧ ∃ X : ℕ, ∀ x≥X, ∀ s : ℕ,
    (∀ p∈primesLE x, M*p≤x → p∣s) → ∃ q∈primesLE (W*x), x<q ∧ (s+q).Coprime (primorial x)

/-- The residual first-half intervals contain no point, with a full fixed
linear window on its right, divisible by all the primes up to x/M. -/
def H2 : Prop := ∃ M : ℕ, 1≤M ∧ ∀ W : ℕ, 0<W → ∀ ε > (0:ℝ), ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x:ℝ)^(1+ε)⌉₊
    ∀ b : ℕ, L^3<b^2 → 2*b+L<primorial x →
      (∀ c : ℕ, c+W*x≤L → ∃ p∈primesLE x, M*p≤x ∧ ¬p∣b+c) →
      ∃ m∈Icc 1 L, (b+m).Coprime (primorial x)

private theorem class_capacity {S : Finset ℕ} {L H M : ℕ}
    (bounds : ∀ n∈S, L≤n ∧ n≤H) (same : ∀ n∈S, ∀ m∈S, n ≡ m [MOD M]) :
    S.card ≤ (H-L)/M+1 := by
  let f := fun n : ℕ => (n-L)/M
  have mp : Set.MapsTo f S (range ((H-L)/M+1)) := by
    intro n hn
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (bounds n hn).2 L))
  have inj : (S : Set ℕ).InjOn f := by
    intro n hn m hm eql
    have nL := (bounds n hn).1
    have mL := (bounds m hm).1
    have co : n-L ≡ m-L [MOD M] := Nat.ModEq.add_left_cancel' L
      (by simpa only [Nat.add_sub_of_le nL,Nat.add_sub_of_le mL,Nat.add_sub_cancel_left,
        Nat.add_sub_of_le] using same n hn m hm)
    change (n-L)%M=(m-L)%M at co
    change (n-L)/M=(m-L)/M at eql
    have h : n-L=m-L := by rw [←Nat.mod_add_div (n-L) M,co,eql,Nat.mod_add_div]
    omega
  simpa only [card_range] using card_le_card_of_injOn f mp inj

/-- A finite inequality independent of the exceptional residues. If a covers
[1,y] and agrees with b off E, primes x<q≤H test the available interval b+q.
Each exceptional p can cover at most φ(W)(1+⌊(H-x-1)/(Wp)⌋) such primes. -/
theorem test_capacity {x b H W : ℕ} (a : ℕ → ℕ) (E : Finset ℕ)
    (cover : ∀ q∈primesLE H \ primesLE x, ∃ p≤x, p.Prime ∧ b+q ≡ a p [MOD p])
    (align : ∀ p∈primesLE x, p∉E → a p ≡ b [MOD p])
    (wheel : 0<W ∧ W≤x) (cw : ∀ p∈E, W.Coprime p)
    (xh : x≤H) :
    primeCounting H-primeCounting x ≤ ∑ p∈E, W.totient*((H-(x+1))/(W*p)+1) := by
  classical
  let S := primesLE H \ primesLE x
  let units := (range W).filter fun r => W.Coprime r
  let hits := fun p => S.filter fun q => b+q ≡ a p [MOD p]
  have prime_data {q : ℕ} (hq : q∈S) : q.Prime ∧ x<q ∧ q≤H := by
    obtain ⟨ok,miss⟩ := mem_sdiff.mp hq
    obtain ⟨qH,qp⟩ := mem_primesLE.mp ok
    exact ⟨qp,lt_of_not_ge fun h => miss (mem_primesLE.mpr ⟨h,qp⟩),qH⟩
  have all : S ⊆ E.biUnion hits := by
    intro q hq
    obtain ⟨qp,xq,qH⟩ := prime_data hq
    obtain ⟨p,px,pp,hit⟩ := cover q hq
    have exc : p∈E := by
      by_contra miss
      have same := hit.trans (align p (mem_primesLE.mpr ⟨px,pp⟩) miss)
      have d : p ∣ q := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' b
        (by simpa only [Nat.add_zero] using same))
      rcases qp.eq_one_or_self_of_dvd _ d with eq|eq <;> have := pp.one_lt <;> omega
    exact mem_biUnion.mpr ⟨p,exc,mem_filter.mpr ⟨hq,hit⟩⟩
  have cap (p : ℕ) (hp : p∈E) : (hits p).card≤W.totient*((H-(x+1))/(W*p)+1) := by
    let fiber := fun r => (hits p).filter fun q => q%W=r
    have sub : hits p ⊆ units.biUnion fiber := by
      intro q hq
      have ds := prime_data (mem_filter.mp hq).1
      have co : q.Coprime W := ds.1.coprime_iff_not_dvd.mpr
        (fun h => (Nat.le_of_dvd wheel.1 h).not_gt (wheel.2.trans_lt ds.2.1))
      have cq := (ZMod.coprime_mod_iff_coprime q W).mpr co
      exact mem_biUnion.mpr ⟨q%W,mem_filter.mpr ⟨mem_range.mpr (mod_lt _ wheel.1),cq.symm⟩,
        mem_filter.mpr ⟨hq,rfl⟩⟩
    have each (r : ℕ) : (fiber r).card ≤ (H-(x+1))/(W*p)+1 := by
      apply class_capacity
      · intro n hn
        have ds := prime_data (mem_filter.mp (mem_filter.mp hn).1).1
        exact ⟨ds.2.1,ds.2.2⟩
      · intro n hn m hm
        obtain ⟨hnp,hnr⟩ := mem_filter.mp hn
        obtain ⟨hmp,hmr⟩ := mem_filter.mp hm
        exact (Nat.modEq_and_modEq_iff_modEq_mul (cw p hp)).mp
          ⟨hnr.trans hmr.symm,Nat.ModEq.add_left_cancel' b ((mem_filter.mp hnp).2.trans (mem_filter.mp hmp).2.symm)⟩
    calc (hits p).card ≤ (units.biUnion fiber).card := card_le_card sub
         _ ≤ ∑ r∈units, (fiber r).card := card_biUnion_le
         _ ≤ ∑ _r∈units, ((H-(x+1))/(W*p)+1) := sum_le_sum fun r _ => each r
         _ = _ := by simp [units,Nat.totient_eq_card_coprime]
  calc primeCounting H-primeCounting x = S.card := by
         rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting]
         exact (card_sdiff_of_subset (Nat.primesLE_mono xh)).symm
       _ ≤ (E.biUnion hits).card := card_le_card all
       _ ≤ ∑ p∈E, (hits p).card := card_biUnion_le
       _ ≤ _ := sum_le_sum cap

private theorem ratio (s : Finset Nat.Primes) :
    (1+∑ p∈s, (1/(p.val:ℝ)))*(Nat.totient (∏ p∈s, p.val):ℝ) ≤ (∏ p∈s, (p.val:ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s fresh ih =>
    let w := ∏ q∈s, q.val
    have nd : ¬p.val∣w := by
      intro hd
      obtain ⟨q,hq,d⟩ := (p.property.prime.dvd_finsetProd_iff (fun t : Nat.Primes => t.val)).mp hd
      obtain ee|ee := q.property.eq_one_or_self_of_dvd _ d
      · exact p.property.ne_one ee
      · exact fresh (by rwa [show p=q from Subtype.ext ee])
    have pos : 0<(p.val:ℝ) := by exact_mod_cast p.property.pos
    have rat : (1/(p.val:ℝ))*(p.val-1)≤1 := by
      rw [one_div,←div_eq_inv_mul]; apply (div_le_iff₀ pos).mpr; linarith
    have sp : 0≤∑ q∈s, (1/(q.val:ℝ)) := by positivity
    have le : (1+1/(p.val:ℝ)+∑ q∈s, (1/(q.val:ℝ)))*(p.val-1) ≤
        p.val*(1+∑ q∈s, (1/(q.val:ℝ))) := by nlinarith only [rat,sp]
    have pc : ((p.val-1:ℕ):ℝ)=(p.val:ℝ)-1 := by rw [Nat.cast_sub p.property.one_le,Nat.cast_one]
    rw [sum_insert fresh,prod_insert fresh,prod_insert fresh,Nat.totient_mul_of_prime_of_not_dvd p.property nd,Nat.cast_mul,pc]
    rw [←add_assoc,←mul_assoc]
    calc _ ≤ ((p.val:ℝ)*(1+∑ q∈s, (1/(q.val:ℝ))))*Nat.totient w :=
                mul_le_mul_of_nonneg_right le (by positivity)
         _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih pos.le

/-- Fixed integer wheels can have reduced-residue density smaller than any prescribed reciprocal. -/
theorem thin_wheel (C : ℕ) : ∃ W : ℕ, 0<W ∧ C*W.totient<W := by
  classical
  obtain ⟨s,hs⟩ : ∃ s : Finset Nat.Primes, (C:ℝ)<∑ p∈s, (1/(p.val:ℝ)) := by
    by_contra! bound
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) bound)
  let W := ∏ p∈s, p.val
  have Wp : 0<W := Finset.prod_pos fun p _ => p.property.pos
  have tpos : 0<(W.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr Wp)
  have r := ratio s
  rw [←Nat.cast_prod] at r
  change (1+∑ p∈s, (1/(p.val:ℝ)))*(W.totient:ℝ) ≤ (W:ℝ) at r
  refine ⟨W,Wp,?_⟩
  exact_mod_cast (mul_lt_mul_of_pos_right (show (C:ℝ)<1+∑ p∈s, (1/(p.val:ℝ)) by linarith) tpos).trans_le r

private theorem pi_log_upper {n : ℕ} (hn : 2≤n) : (n.primeCounting:ℝ)*Real.log n≤8*n := by
  have h1 : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hlog := log_pos h1
  have sq : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have u := Chebyshev.pi_le_log4_mul_div h1
  rw [Nat.floor_natCast,Real.log_sqrt (by positivity)] at u
  have u' : (n.primeCounting:ℝ)*Real.log n ≤ 2*Real.log 4*n+Real.sqrt n*Real.log n := by
    have a := mul_le_mul_of_nonneg_right u hlog.le
    field_simp [hlog.ne'] at a ⊢; nlinarith
  have sl : Real.log n≤2*Real.sqrt n := by have := Real.log_le_sub_one_of_pos sq; rw [Real.log_sqrt (by positivity)] at this; linarith
  have sl' := mul_le_mul_of_nonneg_left sl sq.le
  have l4 : Real.log 4≤3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), mul_le_mul_of_nonneg_right l4 (Nat.cast_nonneg n)]

private theorem pi_log_lower {n : ℕ} (hn : 64≤n) : (n:ℝ)≤4*(n.primeCounting:ℝ)*Real.log n := by
  have h64 : 64≤(n:ℝ) := by exact_mod_cast hn
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by linarith)
  have id : Real.log ((n:ℝ)+1)=Real.log (((n:ℝ)+1)/8)+Real.log 8 := by rw [Real.log_div (by positivity) (by norm_num)]; ring
  have le : Real.log ((n:ℝ)+1)≤(n:ℝ)/4 := by
    rw [id]; linarith [Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/8 by positivity),
      Real.log_le_sub_one_of_pos (by norm_num : 0<(8:ℝ))]
  have h := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge n)
  have l2 : (1:ℝ)/2≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg n)]

/-- Uniform crude Chebyshev comparison for a fixed scaling factor K. -/
theorem scale_count (K x : ℕ) (one : 1≤K) (large : 64≤x) (kx : K≤x) :
    K*x.primeCounting ≤ 64*(K*x).primeCounting := by
  have yx : x≤K*x := by simpa only [one_mul] using Nat.mul_le_mul_right x one
  have low := pi_log_lower (large.trans yx)
  have up := pi_log_upper (n:=x) (by omega)
  have X : 1<(x:ℝ) := by exact_mod_cast (show 1<x by omega)
  have Kp : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have KL : Real.log (K:ℝ)≤Real.log x := Real.log_le_log Kp (by exact_mod_cast kx)
  rw [Nat.cast_mul,Real.log_mul Kp.ne' (by positivity)] at low
  have aa := mul_le_mul_of_nonneg_left up Kp.le
  have bb := mul_le_mul_of_nonneg_left KL (Nat.cast_nonneg ((K*x).primeCounting))
  have rr : ((K:ℝ)*x.primeCounting)*Real.log x ≤ (64*((K*x).primeCounting:ℝ))*Real.log x := by nlinarith only [aa,bb,low]
  exact_mod_cast le_of_mul_le_mul_right rr (Real.log_pos X)

/-- An unconditional linear bound near the full primorial of the smaller primes. -/
theorem near_center : H1 := by
  classical
  intro M hM
  obtain ⟨W,hW,thin⟩ := thin_wheel (128*(M+2))
  refine ⟨W,hW,max 64 (M*W),?_⟩
  intro x hx s center
  have x64 : 64≤x := (le_max_left ..).trans hx
  have mx : M*W≤x := (le_max_right ..).trans hx
  have wx : W≤x := (by simpa only [one_mul] using Nat.mul_le_mul_right W hM : W≤M*W).trans mx
  have xh : x≤W*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤W from hW)
  let E := (primesLE x).filter fun p => x<M*p
  have align (p : ℕ) (hp : p∈primesLE x) (out : p∉E) : 0 ≡ s [MOD p] := by
    apply Nat.ModEq.symm
    apply Nat.modEq_zero_iff_dvd.mpr
    exact center p hp (le_of_not_gt fun large => out (mem_filter.mpr ⟨hp,large⟩))
  have cop (p : ℕ) (hp : p∈E) : W.Coprime p := by
    obtain ⟨prime,large⟩ := mem_filter.mp hp
    have wp : W<p := lt_of_not_ge fun bad => (Nat.mul_le_mul_left M bad).trans mx |>.not_gt large
    exact ((mem_primesLE.mp prime).2.coprime_iff_not_dvd.mpr fun d => (Nat.le_of_dvd hW d).not_gt wp).symm
  by_contra none
  have hit (q : ℕ) (hq : q∈primesLE (W*x) \ primesLE x) : ∃ p≤x, p.Prime ∧ s+q ≡ 0 [MOD p] := by
    obtain ⟨high,out⟩ := mem_sdiff.mp hq
    have xq : x<q := lt_of_not_ge fun le => out (mem_primesLE.mpr ⟨le,(mem_primesLE.mp high).2⟩)
    have ncp : ¬(s+q).Coprime (primorial x) := fun good => none ⟨q,high,xq,good⟩
    obtain ⟨p,pp,ps,px⟩ := Nat.Prime.not_coprime_iff_dvd.mp ncp
    exact ⟨p,pp.dvd_primorial_iff.mp px,pp,Nat.modEq_zero_iff_dvd.mpr ps⟩
  have need := test_capacity (fun _ => 0) E hit align ⟨hW,wx⟩ cop xh
  have each (p : ℕ) (hp : p∈E) : (W*x-(x+1))/(W*p)≤M := by
    have big := (mem_filter.mp hp).2.le
    apply Nat.div_le_of_le_mul
    calc W*x-(x+1) ≤ W*x := Nat.sub_le ..
         _ ≤ W*(M*p) := Nat.mul_le_mul_left _ big
         _ = (W*p)*M := by ring
  have bound : (∑ p∈E, W.totient*((W*x-(x+1))/(W*p)+1)) ≤ x.primeCounting*(W.totient*(M+1)) := by
    calc _ ≤ ∑ _p∈E, W.totient*(M+1) :=
               sum_le_sum fun p hp => Nat.mul_le_mul_left _ (Nat.succ_le_succ (each p hp))
         _ = E.card*(W.totient*(M+1)) := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ (by rw [←Nat.primesLE_card_eq_primeCounting]; exact card_le_card (filter_subset _ _))
  have limit : (W*x).primeCounting≤x.primeCounting*(1+W.totient*(M+1)) := by
    rw [Nat.mul_add,Nat.mul_one]; have t := need.trans bound; omega
  have lower := scale_count W x hW x64 wx
  have sq : W*x.primeCounting≤(64*(1+W.totient*(M+1)))*x.primeCounting := by
    calc _ ≤ 64*(W*x).primeCounting := lower
         _ ≤ 64*(x.primeCounting*(1+W.totient*(M+1))) := Nat.mul_le_mul_left 64 limit
         _ = _ := by ring
  have xp : 0<x.primeCounting := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    exact card_pos.mpr ⟨2,mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩
  have tpos := Nat.totient_pos.mpr hW
  have impossible := Nat.le_of_mul_le_mul_right sq xp
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R3.H2 := by
  classical
  intro hcenter hrest
  obtain ⟨M,hM,remote⟩ := hrest
  obtain ⟨W,hW,X,near⟩ := hcenter M hM
  intro ε hε
  filter_upwards [remote W hW ε hε,eventually_ge_atTop X] with x far xx
  let L := ⌈(x:ℝ)^(1+ε)⌉₊
  intro b b1 b2
  by_cases good : ∃ c : ℕ, c+W*x≤L ∧ ∀ p∈primesLE x, M*p≤x → p∣b+c
  · obtain ⟨c,room,aligned⟩ := good
    obtain ⟨q,hq,xq,safe⟩ := near x xx (b+c) aligned
    obtain ⟨cap,_⟩ := mem_primesLE.mp hq
    exact ⟨c+q,mem_Icc.mpr ⟨by omega,(Nat.add_le_add_left cap c).trans room⟩,by simpa only [Nat.add_assoc] using safe⟩
  · apply far b b1 b2
    intro c room
    by_contra! all
    exact good ⟨c,room,all⟩
end OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2
