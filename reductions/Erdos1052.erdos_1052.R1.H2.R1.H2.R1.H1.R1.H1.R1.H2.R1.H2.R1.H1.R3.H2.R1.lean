import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3

/-! A path of simple odd primes can be arbitrarily long. At each link the next
prime plus one is a power of two times the previous prime. It suffices here
to bound small terminal primes and small single-child primes missed by one
such path. Both counts use X=(a+2)(1+floor(log2(a+2))), where a=v_2(n).
The path need not have bounded length or bounded multipliers.

For every positive rational u/v, some integer floor(2^k*u/v)+1 is odd and
composite. An odd intermediate dyadic prefix of a prime path must instead
be prime. This gives a one-sided rational gap for the abundancy of all
finite paths and any bounded number of further prime powers. The proof
works for changing odd cores. In a unitary perfect number, the omitted
components must then have uniformly positive reciprocal mass. A linear
cutoff with a coefficient depending on the allowed count suffices.
For admissible sets of repeated primes, a large set has vanishing total
reciprocal mass and a bounded set may be included among the extra factors.

The fixed-core infinite single-chain obstruction was proved by @manolosake.
The finite forest count and the two-scale treatment of repeated components
follow @Rexarrior, PR #45732. The balance and component-count lemmas are
from @adammcarter's reduction R1 and Subbarao and Warren (1966). -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H2_R1

namespace Arithmetic
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod prod_primeFactors_pow_self)

theorem oddQuotientDrops {x v : ℕ} (hv : 0<v) (odd : Odd ((2*x)/v)) :
    (2*x)%v < x%v := by
  let r := x%v
  have rv : r<v := Nat.mod_lt _ hv
  have rep : 2*x=2*r+(2*(x/v))*v := by
    have h:=Nat.mod_add_div x v
    dsimp [r]
    nlinarith only [h]
  have full : v≤2*r := by
    by_contra! lo
    rw [rep,Nat.add_mul_div_right _ _ hv,Nat.div_eq_of_lt lo,zero_add] at odd
    obtain ⟨u,hu⟩ := odd
    omega
  rw [rep,Nat.add_mul_mod_self_right,Nat.mod_eq_sub_mod full,Nat.mod_eq_of_lt (by omega)]
  change 2*r-v<r
  omega

theorem evenQuotientAfter (u t : ℕ) {v : ℕ} (hv : 0<v) :
    ∃k : ℕ,t≤k ∧ Even ((2^k*u)/v) := by
  by_contra! miss
  have drop (i : ℕ) : (2^(t+(i+1))*u)%v < (2^(t+i)*u)%v := by
    have od := (Nat.even_or_odd ((2^(t+(i+1))*u)/v)).resolve_left (miss _ (by omega))
    rw [show t+(i+1)=t+i+1 by omega,pow_succ',Nat.mul_assoc] at od ⊢
    exact oddQuotientDrops hv od
  have bound (i : ℕ) : (2^(t+i)*u)%v+i≤(2^t*u)%v := by
    induction i with
    | zero => simp
    | succ i ih => have h:=drop i; omega
  have b:=bound v
  have m:=Nat.mod_lt (2^t*u) hv
  omega

theorem oddCompositeFloor (u v tail : ℕ) (hu : 0<u) (hv : 0<v) :
    ∃k : ℕ,tail≤k ∧ Odd ((2^k*u)/v+1) ∧ ¬Nat.Prime ((2^k*u)/v+1) := by
  obtain ⟨s,w,ow,hvRep⟩:=Nat.exists_eq_two_pow_mul_odd hv.ne'
  obtain ⟨k,hk,ev⟩:=evenQuotientAfter u (tail+v+s+1) hv
  let x:=2^k*u
  let p:=x/v+1
  have xp : v≤x := by
    have b:=Nat.lt_two_pow_self (n:=k)
    have z:=Nat.le_mul_of_pos_right (2^k) hu
    omega
  have pbig : 1<p := by have :=Nat.div_pos xp hv; dsimp [p]; omega
  have op : Odd p := ev.add_one
  let h:=(w*p).totient
  have hp : 0<h := Nat.totient_pos.mpr (Nat.mul_pos ow.pos (by omega : 0<p))
  have factor : w*p ∣ 2^h-1 :=
    (Nat.modEq_iff_dvd' (by have := Nat.two_pow_pos h; omega : 1≤2^h)).mp
      (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (ow.mul op))).symm
  obtain ⟨j,hj⟩:=factor
  have pow : 2^h=1+w*p*j := by have := Nat.two_pow_pos h; omega
  have jpos : 0<j := by
    have one : 1<2^h := one_lt_pow₀ (by decide) hp.ne'
    by_contra! bad
    have eq : j=0 := by omega
    simp [eq] at pow
    omega
  obtain ⟨l,hl⟩ : ∃l : ℕ,k=s+1+l := ⟨k-(s+1),by omega⟩
  let m:=2^l*u
  have xpos : x=2^s*2*m := by dsimp only [x,m]; rw [hl,pow_add,pow_succ]; ring
  have mpos : 0 < m := Nat.mul_pos (Nat.two_pow_pos l) hu
  have big : 2^(k+h)*u=x+(2*p*(m*j))*v := by
    calc
      _ = x*2^h := by dsimp [x]; rw [pow_add]; ring
      _ = _ := by rw [pow,xpos,hvRep]; ring
  have cp : 2^(k+h)*u/v+1 = p*(1+2*(m*j)) := by
    rw [big,Nat.add_mul_div_right _ _ hv]
    dsimp only [p]
    ring
  refine ⟨k+h,by omega,?_,?_⟩
  · rw [cp]
    exact op.mul ⟨m*j,by omega⟩
  · rw [cp]
    intro pr
    have fac := Nat.dvd_mul_right p (1+2*(m*j))
    have hmj := Nat.mul_pos mpos jpos
    have bigp : p < p*(1+2*(m*j)) := by
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < 1+2*(m*j) by omega) (show 0 < p by omega)
    rcases (Nat.dvd_prime pr).mp fac with o|e <;> omega

theorem basePrefixes {p : ℕ} (pp : p.Prime) : (fun s r : ℕ => ∀d ≤ s,∀w : ℕ,Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime) 0 p := by
  intro d hd w ow lo hi
  have dz : d=0 := by omega
  subst d
  simp only [pow_zero,Nat.mul_one] at lo hi
  obtain rfl : w=p := by omega
  exact pp

theorem stepPrefixes {s r t : ℕ} (old : (fun s r : ℕ => ∀d ≤ s,∀w : ℕ,Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime) s r) (step : t=2*r ∨ t+1=2*r)
    (last : Odd t → t.Prime) : (fun s r : ℕ => ∀d ≤ s,∀w : ℕ,Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime) (s+1) t := by
  intro d hd w ow lo hi
  cases d with
  | zero =>
    simp only [pow_zero,Nat.mul_one] at lo hi
    obtain rfl : w=t := by omega
    exact last ow
  | succ d =>
    apply old d (by omega) w ow
    · rw [pow_succ,←Nat.mul_assoc] at lo
      rcases step with h|h <;> omega
    · rw [pow_succ,←Nat.mul_assoc] at hi
      rcases step with h|h <;> omega

theorem zeroPrefixes {s r : ℕ} (old : (fun s r : ℕ => ∀d ≤ s,∀w : ℕ,Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime) s r) (m : ℕ) : (fun s r : ℕ => ∀d ≤ s,∀w : ℕ,Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime) (s+m) (2^m*r) := by
  induction m with
  | zero => simpa using old
  | succ m ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact stepPrefixes ih (Or.inl rfl) (by rintro ⟨j,hj⟩; omega)

theorem primeStepPrefixes {s r t j : ℕ} (old : (fun s r : ℕ => ∀d ≤ s,∀w : ℕ,Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime) s r) (positive : 0 < j) (tp : t.Prime)
    (step : t+1=2^j*r) : (fun s r : ℕ => ∀d ≤ s,∀w : ℕ,Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime) (s+j) t := by
  obtain ⟨m,hm⟩ : ∃m : ℕ,j=m+1 := ⟨j-1,by omega⟩
  rw [hm,pow_succ',Nat.mul_assoc] at step
  rw [hm]
  exact stepPrefixes (zeroPrefixes old m) (Or.inr step) (fun _=>tp)

theorem witnessCut {u v k s r : ℕ} (hv : 0 < v) (good : (fun s r : ℕ => ∀d ≤ s,∀w : ℕ,Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime) s r)
    (od : Odd (2^k*u/v+1)) (bad : ¬Nat.Prime (2^k*u/v+1)) (above : 2^s*u < r*v) :
    (2^k*u/v+1)*2^s < 2^k*r := by
  let w:=2^k*u/v+1
  change w*2^s < 2^k*r
  by_cases ord : k ≤ s
  · obtain ⟨d,hd⟩ : ∃d : ℕ,s=k+d := ⟨s-k,by omega⟩
    have low : (w-1)*2^d < r := by
      have b := Nat.div_mul_le_self (2^k*u) v
      have bv : (w-1)*2^d*v ≤ 2^s*u := by
        dsimp [w]
        rw [hd,pow_add]
        calc
          (2^k*u/v)*2^d*v = (2^k*u/v*v)*2^d := by ring
          _ ≤ _ := (Nat.mul_le_mul_right (2^d) b).trans_eq (by ring)
      exact Nat.lt_of_mul_lt_mul_right (bv.trans_lt above)
    have high : w*2^d < r := by
      by_contra! no
      exact bad (good d (by omega) w od low no)
    rw [hd,pow_add]
    calc
      w*(2^k*2^d) = 2^k*(w*2^d) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left high (Nat.two_pow_pos k)
  · obtain ⟨d,hd⟩ : ∃d : ℕ,k=s+(d+1) := ⟨k-s-1,by omega⟩
    let z:=2^(d+1)*r
    have upper : 2^k*u < z*v := by
      rw [hd,pow_add]
      calc
        (2^s*2^(d+1))*u = 2^(d+1)*(2^s*u) := by ring
        _ < _ := (Nat.mul_lt_mul_of_pos_left above (Nat.two_pow_pos _)).trans_eq (by dsimp [z]; ring)
    have zmore := (Nat.div_lt_iff_lt_mul hv).mpr upper
    have ez : Even z := by dsimp [z]; rw [pow_succ',Nat.mul_assoc]; exact ⟨_,two_mul _⟩
    have wz : w < z := by
      obtain ⟨i,hi⟩ := od
      obtain ⟨j,hj⟩ := ez
      dsimp only [w] at ⊢
      omega
    calc
      w*2^s < z*2^s := Nat.mul_lt_mul_of_pos_right wz (Nat.two_pow_pos _)
      _ = _ := by dsimp [z]; rw [hd,pow_add]; ring

theorem endpointSeparation (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    ∃ δ : ℚ, 0<δ ∧ ∀ s r : ℕ, (fun s r : ℕ => ∀d ≤ s,∀w : ℕ,Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime) s r →
      (u:ℚ)/v < (r:ℚ)/2^s → (u:ℚ)/v+δ ≤ (r:ℚ)/2^s := by
  obtain ⟨k,_,od,bad⟩:=oddCompositeFloor u v 0 hu hv
  let w:=2^k*u/v+1
  have pos : (0:ℚ) < v := by exact_mod_cast hv
  have below : (u:ℚ)/v < (w:ℚ)/2^k := by
    apply (div_lt_div_iff₀ pos (by positivity)).mpr
    have b := Nat.lt_mul_div_succ (2^k*u) hv
    change 2^k*u < v*w at b
    exact_mod_cast (by simpa only [Nat.mul_comm] using b : u*2^k < w*v)
  refine ⟨(w:ℚ)/2^k-(u:ℚ)/v,sub_pos.mpr below,?_⟩
  intro s r good close
  have h := (div_lt_div_iff₀ pos (by positivity : (0:ℚ) < 2^s)).mp close
  have a : 2^s*u < r*v := by
    rw [Nat.mul_comm (2^s)]
    exact_mod_cast h
  have cut := witnessCut hv good od bad a
  change w*2^s < 2^k*r at cut
  have upper : (w:ℚ)/2^k < (r:ℚ)/2^s := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm] using cut : w*2^s < r*2^k)
  linarith

theorem positiveFraction {x : ℚ} (pos : 0<x) : ∃u v : ℕ,0<u ∧ 0<v ∧ x=(u:ℚ)/v := by
  have num := Rat.num_pos.mpr pos
  have h : (x.num.natAbs:ℤ)=x.num := Int.natAbs_of_nonneg num.le
  refine ⟨x.num.natAbs,x.den,?_,x.den_pos,?_⟩
  · exact_mod_cast (h ▸ num : (0:ℤ)<x.num.natAbs)
  · rw [←Int.cast_natCast,h,x.num_div_den]

/- A finite prime path, multiplied by at most K other abundancy factors, has a
uniform gap below every rational target, even when all the bases vary. -/
set_option maxHeartbeats 4500000 in
theorem extendedRatioGap (bound : ℕ) (target : ℚ) :
    ∃δ : ℚ,0 < δ ∧ ∀L C : List ℕ,(∀p∈L,p.Prime ∧ p≠2) → L.IsChain (fun p q : ℕ => ∃j : ℕ, 0 < j ∧ q+1=2^j*p) →
    C.length ≤ bound → let v:=(L.map (fun p : ℕ => 1+((p:ℚ)⁻¹))).prod*(C.map (fun p : ℕ => 1+((p:ℚ)⁻¹))).prod
    v < target → v ≤ target-δ := by
  let pathFactor (p : ℕ) : ℚ := 1+(p:ℚ)⁻¹

  let pathLink (p q : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ q+1=2^j*p

  let pathCap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

  have capAntitone {p q : ℕ} (hp : 1 < p) (pq : p ≤ q) : pathCap q ≤ pathCap p := by
    have pp : (1:ℚ) < p := by exact_mod_cast hp
    have le : (p:ℚ) ≤ q := by exact_mod_cast pq
    apply (div_le_div_iff₀ (by linarith : (0:ℚ) < q-1) (by linarith : (0:ℚ) < p-1)).mpr
    nlinarith

  have pairCap {p q : ℕ} (hp : 1 < p) (edge : pathLink p q) : pathFactor p*pathCap q ≤ pathCap p := by
    obtain ⟨j,jp,eq⟩ := edge
    have power : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ j)
    have low := (Nat.mul_le_mul_right p power).trans_eq eq.symm
    have pp : (1:ℚ) < p := by exact_mod_cast hp
    have qq : (1:ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    have rel : 2*(p:ℚ) ≤ q+1 := by exact_mod_cast low
    have fp : pathFactor p = ((p:ℚ)+1)/p := by dsimp [pathFactor]; field_simp
    have tail : pathCap q ≤ (p:ℚ)/((p:ℚ)-1) := by
      apply (div_le_div_iff₀ (by linarith : (0:ℚ) < q-1) (by linarith : (0:ℚ) < p-1)).mpr
      nlinarith only [rel]
    calc
      _ ≤ pathFactor p*((p:ℚ)/((p:ℚ)-1)) := mul_le_mul_of_nonneg_left tail (by unfold pathFactor; positivity)
      _ = pathCap p := by rw [fp]; unfold pathCap; field_simp

  have wholePathCap {p : ℕ} {xs : List ℕ} (large : ∀q∈p::xs,1 < q) (chain : (p::xs).IsChain pathLink) :
      ((p::xs).map pathFactor).prod ≤ pathCap p := by
    induction xs generalizing p with
    | nil =>
      have hp := large p (by simp)
      have pp : (1:ℚ) < p := by exact_mod_cast hp
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      have fp : pathFactor p = ((p:ℚ)+1)/p := by dsimp [pathFactor]; field_simp
      rw [fp]
      apply (div_le_div_iff₀ (by linarith : (0:ℚ)<p) (by linarith : (0:ℚ)<p-1)).mpr
      nlinarith
    | cons q xs ih =>
      obtain ⟨edge,tail⟩:=List.isChain_cons_cons.mp chain
      have cap := ih (p:=q) (fun v h=>large v (List.mem_cons_of_mem _ h)) tail
      calc
        _ = pathFactor p*((q::xs).map pathFactor).prod := by rfl
        _ ≤ pathFactor p*pathCap q := mul_le_mul_of_nonneg_left cap (by unfold pathFactor; positivity)
        _ ≤ _ := pairCap (large p (by simp)) edge

  let PrimePrefixes (s r : ℕ) : Prop :=
    ∀ d ≤ s, ∀ w : ℕ, Odd w → (w-1)*2^d < r → r ≤ w*2^d → w.Prime

  have pathEndpoint {p s : ℕ} {xs : List ℕ} (old : PrimePrefixes s p)
      (pr : ∀q∈p::xs,q.Prime) (chain : (p::xs).IsChain pathLink) :
      ∃ d r : ℕ, PrimePrefixes (s+d) r ∧ 0 < r ∧ (xs.map pathFactor).prod*(r:ℚ)=(p:ℚ)*2^d := by
    induction xs generalizing p s with
    | nil => exact ⟨0,p,by simpa using old,(pr p (by simp)).pos,by simp⟩
    | cons q xs ih =>
      obtain ⟨edge,tail⟩:=List.isChain_cons_cons.mp chain
      obtain ⟨e,ep,step⟩:=edge
      have qp:=pr q (by simp)
      obtain ⟨d,r,good,rpos,eq⟩:=ih (primeStepPrefixes old ep qp step)
        (fun t h=>pr t (List.mem_cons_of_mem _ h)) tail
      refine ⟨e+d,r,by simpa only [Nat.add_assoc] using good,rpos,?_⟩
      have q0 : (q:ℚ)≠0 := by exact_mod_cast qp.ne_zero
      have hq : pathFactor q*(q:ℚ)=q+1 := by unfold pathFactor; field_simp
      have stepq : (q:ℚ)+1=2^e*p := by exact_mod_cast step
      simp only [List.map_cons,List.prod_cons]
      rw [mul_assoc,eq,←mul_assoc,hq,stepq,pow_add]
      ring

  have fixedStartGap (p : ℕ) (X : ℚ) (pos : 0<X) : ∃η : ℚ, 0<η ∧ ∀xs : List ℕ,
      (∀q∈p::xs,q.Prime) → (p::xs).IsChain pathLink → ((p::xs).map pathFactor).prod < X →
      ((p::xs).map pathFactor).prod ≤ X-η := by
    let U:ℚ:=(p:ℚ)+1
    have u0 : 0<U := by dsimp [U]; positivity
    have pu : 0<U/X := div_pos u0 pos
    obtain ⟨u,v,up,vp,frac⟩:=positiveFraction pu
    obtain ⟨ε,ep,cut⟩:=endpointSeparation u v up vp
    let Z:=U/X+ε
    have zpos : 0<Z := add_pos pu ep
    have mul : U/X*X=U := div_mul_cancel₀ U pos.ne'
    have gap : U/Z<X := (div_lt_iff₀ zpos).mpr (by
      dsimp [Z]
      nlinarith only [mul,mul_pos pos ep])
    refine ⟨X-U/Z,sub_pos.mpr gap,?_⟩
    intro xs pr chain less
    have pp:=pr p (by simp)
    obtain ⟨d,r,good,rp,eq⟩:=pathEndpoint (basePrefixes pp) pr chain
    simp only [Nat.zero_add] at good
    let z:ℚ:=(r:ℚ)/2^d
    let P:=((p::xs).map pathFactor).prod
    have z0 : 0<z := by dsimp [z]; positivity
    have p0 : (p:ℚ)≠0 := by exact_mod_cast pp.ne_zero
    have Pz : P*z=U := by
      change (pathFactor p*(xs.map pathFactor).prod)*((r:ℚ)/2^d)=(p:ℚ)+1
      have mulp : pathFactor p*(p:ℚ)=p+1 := by unfold pathFactor; field_simp
      calc
        _ = pathFactor p*((xs.map pathFactor).prod*(r:ℚ))/2^d := by ring
        _ = _ := by rw [eq,←mul_assoc,mulp]; field_simp
    have belowX : U/X<z := (div_lt_iff₀ pos).mpr (by nlinarith only [Pz,mul_lt_mul_of_pos_right less z0])
    rw [frac] at belowX
    have zle : Z≤z := by dsimp [Z]; rw [frac]; exact cut d r good belowX
    have Ppos : 0≤P := by by_contra! h; nlinarith only [Pz,u0,mul_neg_of_neg_of_pos h z0]
    have upper : P≤U/Z := (le_div_iff₀ zpos).mpr ((mul_le_mul_of_nonneg_left zle Ppos).trans_eq Pz)
    change P≤X-(X-U/Z)
    linarith

  let OneSidedGap (A : ℚ → Prop) (X : ℚ) : Prop :=
    ∃η : ℚ,0 < η ∧ ∀x : ℚ,A x → x < X → x ≤ X-η

  have finiteGaps {P : ℕ → ℚ → Prop} {X : ℚ} (each : ∀i : ℕ,OneSidedGap (P i) X) (m : ℕ) :
      ∃η : ℚ,0 < η ∧ ∀i ≤ m,∀x : ℚ,P i x → x < X → x ≤ X-η := by
    induction m with
    | zero =>
      obtain ⟨η,pos,rest⟩:=each 0
      refine ⟨η,pos,?_⟩
      intro i hi
      obtain rfl : i=0 := by omega
      exact rest
    | succ m ih =>
      obtain ⟨d,pos,sm⟩:=ih
      obtain ⟨e,ep,bg⟩:=each (m+1)
      refine ⟨min d e,lt_min pos ep,?_⟩
      intro i hi x px under
      by_cases lim : i ≤ m
      · exact (sm i lim x px under).trans (by linarith [min_le_left d e])
      · obtain rfl : i=m+1 := by omega
        exact (bg x px under).trans (by linarith [min_le_right d e])

  have listFactorOne (L : List ℕ) : 1 ≤ (L.map pathFactor).prod := by
    induction L with
    | nil => simp
    | cons p xs ih =>
      have one : 1 ≤ pathFactor p := le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg p))
      simpa only [List.map_cons,List.prod_cons,one_mul] using mul_le_mul one ih (by norm_num : (0:ℚ)≤1) (by linarith)

  let IsPathProduct (x : ℚ) : Prop :=
    ∃L : List ℕ,(∀p∈L,p.Prime ∧ p≠2) ∧ L.IsChain pathLink ∧ x=(L.map pathFactor).prod

  have allPathGap (X : ℚ) : OneSidedGap IsPathProduct X := by
    by_cases gt : 1 < X
    · have pos : 0 < X := by linarith
      let P (p : ℕ) (x : ℚ) := ∃xs : List ℕ,(∀q∈p::xs,q.Prime ∧ q≠2) ∧
        (p::xs).IsChain pathLink ∧ x=((p::xs).map pathFactor).prod
      have each (p : ℕ) : OneSidedGap (P p) X := by
        obtain ⟨δ,dpos,rule⟩:=fixedStartGap p X pos
        refine ⟨δ,dpos,?_⟩
        rintro x ⟨xs,pr,chain,rfl⟩ less
        exact rule xs (fun q h=>(pr q h).1) chain less
      obtain ⟨m,hm⟩:=exists_nat_gt (1+4/(X-1))
      obtain ⟨δ,d0,rule⟩:=finiteGaps each m
      refine ⟨min δ ((X-1)/2),lt_min d0 (by linarith),?_⟩
      rintro x ⟨L,pr,chain,rfl⟩ less
      cases L with
      | nil => simp only [List.map_nil,List.prod_nil]; linarith [min_le_right δ ((X-1)/2)]
      | cons p xs =>
        by_cases small : p ≤ m
        · have gap:=rule p small _ ⟨xs,pr,chain,rfl⟩ less
          linarith [min_le_left δ ((X-1)/2)]
        · have pm : (m:ℚ) < p := by exact_mod_cast (show m < p by omega)
          have wide : 4/(X-1) < (p:ℚ)-1 := by linarith
          have cost := (div_lt_iff₀ (by linarith : 0 < X-1)).mp wide
          have hpos : (1:ℚ)<p := by exact_mod_cast (pr p (by simp)).1.one_lt
          have upper := wholePathCap (fun q mem=>(pr q mem).1.one_lt) chain
          have ceiling : pathCap p ≤ (X+1)/2 := by
            apply (div_le_iff₀ (by linarith : (0:ℚ) < p-1)).mpr
            nlinarith only [cost]
          linarith [min_le_right δ ((X-1)/2)]
    · refine ⟨1,by norm_num,?_⟩
      rintro x ⟨L,_,_,rfl⟩ less
      linarith [listFactorOne L]

  have adjoiningGap (A : ℚ → Prop) (one : ∀x,A x → 1 ≤ x) (separated : ∀X : ℚ,OneSidedGap A X)
      (X : ℚ) : OneSidedGap (fun y=>∃x : ℚ,∃p : ℕ,A x ∧ y=x*pathFactor p) X := by
    by_cases gt : 1 < X
    · have pos : 0 < X := by linarith
      obtain ⟨d,dp,away⟩:=separated X
      let P (p : ℕ) (y : ℚ) := ∃x : ℚ,A x ∧ y=x*pathFactor p
      have mass (p : ℕ) : 1 ≤ pathFactor p := le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg p))
      have each (p : ℕ) : OneSidedGap (P p) X := by
        have fpos := lt_of_lt_of_le (by norm_num : (0:ℚ)<1) (mass p)
        obtain ⟨η,ep,rule⟩:=separated (X/pathFactor p)
        refine ⟨η,ep,?_⟩
        rintro y ⟨x,xa,rfl⟩ less
        have hx:=rule x xa ((lt_div_iff₀ fpos).mpr less)
        have h := mul_le_mul_of_nonneg_right hx fpos.le
        have scaled := div_mul_cancel₀ X fpos.ne'
        nlinarith only [h,scaled,mul_nonneg ep.le (sub_nonneg.mpr (mass p))]
      obtain ⟨m,hm⟩:=exists_nat_gt (2*X/d)
      obtain ⟨e,ep,finite⟩:=finiteGaps each m
      refine ⟨min e (d/2),lt_min ep (by linarith),?_⟩
      rintro y ⟨x,p,xa,rfl⟩ less
      by_cases small : p ≤ m
      · have b:=finite p small _ ⟨x,xa,rfl⟩ less
        linarith [min_le_left e (d/2)]
      · have px : (m:ℚ)<p := by exact_mod_cast (show m < p by omega)
        have ppos : (0:ℚ)<p := by exact_mod_cast (show 0 < p by omega)
        have pbig := (div_lt_iff₀ dp).mp (hm.trans px)
        have xle := one x xa
        have mono := mul_le_mul_of_nonneg_left (mass p) (by linarith : 0≤x)
        rw [mul_one] at mono
        have under := mono.trans_lt less
        have below:=away x xa under
        have tiny : x/(p:ℚ) < d/2 := (div_lt_iff₀ ppos).mpr (by nlinarith only [pbig,under])
        change x*(1+(p:ℚ)⁻¹) ≤ _
        rw [mul_add,mul_one,←div_eq_mul_inv]
        linarith [min_le_right e (d/2)]
    · refine ⟨1,by norm_num,?_⟩
      rintro y ⟨x,p,xa,rfl⟩ less
      have h := mul_le_mul (one x xa) (show 1 ≤ pathFactor p from le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg p)))
        (by norm_num : (0:ℚ)≤1) (by linarith [one x xa])
      norm_num at h
      linarith

  let PathWithExtras (K : ℕ) (v : ℚ) : Prop :=
    ∃ (L C : List ℕ), (∀p∈L,p.Prime ∧ p≠2) ∧ L.IsChain pathLink ∧ C.length ≤ K ∧
      v=(L.map pathFactor).prod*(C.map pathFactor).prod

  have boundedExtraGap (K : ℕ) : ∀ X : ℚ,OneSidedGap (PathWithExtras K) X := by
    induction K with
    | zero =>
      intro X
      obtain ⟨δ,dp,rule⟩:=allPathGap X
      refine ⟨δ,dp,?_⟩
      rintro _ ⟨L,C,pr,chain,size,rfl⟩ less
      obtain rfl : C=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
      simp only [List.map_nil,List.prod_nil,mul_one] at less ⊢
      exact rule _ ⟨L,pr,chain,rfl⟩ less
    | succ K ih =>
      intro X
      have one (x : ℚ) (h : PathWithExtras K x) : 1 ≤ x := by
        obtain ⟨L,C,_,_,_,rfl⟩:=h
        simpa only [mul_one] using mul_le_mul (listFactorOne L) (listFactorOne C)
          (by norm_num : (0:ℚ)≤1) ((by norm_num : (0:ℚ)≤1).trans (listFactorOne L))
      obtain ⟨δ,dp,rule⟩:=adjoiningGap _ one ih X
      refine ⟨δ,dp,?_⟩
      rintro _ ⟨L,C,pr,chain,size,rfl⟩ less
      apply rule _ _ less
      cases C with
      | nil =>
        refine ⟨(L.map pathFactor).prod,0,⟨L,[],pr,chain,by simp,by simp⟩,?_⟩
        simp [pathFactor]
      | cons p ts =>
        refine ⟨(L.map pathFactor).prod*(ts.map pathFactor).prod,p,⟨L,ts,pr,chain,by simpa using size,rfl⟩,?_⟩
        simp only [List.map_cons,List.prod_cons]
        ring
  obtain ⟨δ,dp,rule⟩:=boundedExtraGap bound target
  refine ⟨δ,dp,?_⟩
  intro L C pr chain size
  dsimp only
  intro less
  exact rule _ ⟨L,C,pr,chain,size,rfl⟩ less

theorem finiteUnionBound (T : Finset ℕ) (f : ℕ → ℚ) (non : ∀p∈T,0 ≤ f p) (cap : ∀p∈T,f p ≤ 1) :
    1-∑p∈T,f p ≤ ∏p∈T,(1-f p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have ns (p : ℕ) (pt : p∈T) := non p (Finset.mem_insert_of_mem pt)
    have b:=ih ns (fun p pt=>cap p (Finset.mem_insert_of_mem pt))
    have pos := non a (Finset.mem_insert_self _ _)
    have le := cap a (Finset.mem_insert_self _ _)
    have s0 := Finset.sum_nonneg ns
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    nlinarith only [mul_nonneg pos s0,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr le)]

theorem unitaryRatio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏p∈n.primeFactors,(fun p : ℕ => 1+((p:ℚ)⁻¹)) (p^n.factorization p))=2 := by
  let pathFactor (p : ℕ) : ℚ := 1+(p:ℚ)⁻¹
  obtain ⟨pos,total⟩:=sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod pos.ne'] at total
  have num : (∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p))=2*n := by exact_mod_cast total
  have den : (∏p∈n.primeFactors,(p:ℚ)^n.factorization p)=n := by exact_mod_cast prod_primeFactors_pow_self pos.ne'
  have quotient (p : ℕ) (hp : p∈n.primeFactors) : pathFactor (p^n.factorization p) =
      (1+(p:ℚ)^n.factorization p)/((p:ℚ)^n.factorization p) := by
    have hp0 : (0:ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    simp only [pathFactor,Nat.cast_pow]
    field_simp
    ring
  rw [Finset.prod_congr rfl quotient,Finset.prod_div_distrib,num,den]
  have nz : (n:ℚ)≠0 := by exact_mod_cast pos.ne'
  field_simp

theorem selectedMass (K : ℕ) : ∃ε : ℚ,0 < ε ∧ ∀{n : ℕ},Erdos1052.IsUnitaryPerfect n → 2∈n.primeFactors →
    ∀ (L : List ℕ) (D : Finset ℕ),L.Nodup → L.IsChain (fun p q : ℕ => ∃j : ℕ, 0 < j ∧ q+1=2^j*p) →
    (∀p∈L,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1) →
    D ⊆ n.primeFactors.erase 2 → Disjoint L.toFinset D → D.card ≤ K →
    ε ≤ ∑p∈n.primeFactors\(L.toFinset∪D),(((p:ℚ)^n.factorization p)+1)⁻¹ := by
  let pathFactor (p : ℕ) : ℚ := 1+(p:ℚ)⁻¹
  let pathLink (p q : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ q+1=2^j*p
  let PathWithExtras (K : ℕ) (v : ℚ) : Prop :=
    ∃ (L C : List ℕ), (∀p∈L,p.Prime ∧ p≠2) ∧ L.IsChain pathLink ∧ C.length ≤ K ∧
      v=(L.map pathFactor).prod*(C.map pathFactor).prod
  classical
  obtain ⟨δ,dp,rule⟩:=extendedRatioGap K 2
  refine ⟨δ/2,by linarith,?_⟩
  intro n hn n2 L D nod chain mem ds dis count
  let C:=L.toFinset
  let U:=C∪D
  let E:=n.primeFactors\U
  let f (p : ℕ):=pathFactor (p^n.factorization p)
  let g (p : ℕ):ℚ:=((p:ℚ)^n.factorization p+1)⁻¹
  let F:=∏p∈U,f p
  let R:=∏p∈E,f p
  have subset : U⊆n.primeFactors := by
    intro p hp
    rcases Finset.mem_union.mp hp with hc|hd
    · exact (mem p (List.mem_toFinset.mp hc)).1
    · exact (Finset.mem_erase.mp (ds hd)).2
  have twoE : 2∈E := Finset.mem_sdiff.mpr ⟨n2,by
    intro h
    rcases Finset.mem_union.mp h with c|d
    · exact (mem 2 (List.mem_toFinset.mp c)).2.1 rfl
    · exact (Finset.mem_erase.mp (ds d)).1 rfl⟩
  have one (p : ℕ) : 1 ≤ f p := le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg _))
  have fp (A : Finset ℕ) : 1 ≤ ∏p∈A,f p := Finset.one_le_prod (fun p _=>one p)
  have FF : 0<F := lt_of_lt_of_le (by norm_num : (0:ℚ)<1) (fp U)
  have two : 1 < f 2 := by
    unfold f pathFactor
    push_cast
    exact lt_add_of_pos_right _ (by positivity)
  have RR : 1<R := by
    change 1 < ∏p∈E,f p
    rw [←Finset.mul_prod_erase E f twoE]
    exact two.trans_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (fp (E.erase 2)) (by linarith [one 2] : 0 ≤ f 2))
  have full := Finset.prod_inter_mul_prod_sdiff n.primeFactors U f
  rw [Finset.inter_eq_right.mpr subset] at full
  change F*R=∏p∈n.primeFactors,f p at full
  rw [show (∏p∈n.primeFactors,f p)=2 from unitaryRatio hn] at full
  have less : F<2 := by nlinarith only [full,mul_pos FF (sub_pos.mpr RR)]
  have simple (p : ℕ) (h : p∈C) : f p=pathFactor p := by
    dsimp only [f]
    rw [(mem p (List.mem_toFinset.mp h)).2.2,pow_one]
  have legal : PathWithExtras K F := by
    refine ⟨L,D.toList.map (fun p=>p^n.factorization p),fun q h=>⟨Nat.prime_of_mem_primeFactors (mem q h).1,(mem q h).2.1⟩,chain,by simpa using count,?_⟩
    change (∏p∈C∪D,f p)=_
    rw [Finset.prod_union dis,Finset.prod_congr rfl simple,List.prod_toFinset pathFactor nod,List.map_map]
    change _= (L.map pathFactor).prod*(D.toList.map f).prod
    rw [Finset.prod_map_toList]
  have gap : F≤2-δ := by
    obtain ⟨LL,CC,pr,ch,sz,eq⟩:=legal
    rw [eq] at less ⊢
    exact rule LL CC pr ch sz less
  have pos (p : ℕ) (hp : p∈E) : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
  have cap (p : ℕ) (hp : p∈E) : g p ≤ 1 := by
    have ax : (0:ℚ) < (p:ℚ)^n.factorization p := pow_pos (pos p hp) _
    exact (inv_le_one₀ (by linarith : (0:ℚ)<(p:ℚ)^n.factorization p+1)).mpr (by linarith)
  have union:=finiteUnionBound E g (fun p _=>by dsimp [g]; positivity) cap
  have each (p : ℕ) (hp : p∈E) : 1-g p=(f p)⁻¹ := by
    have p0:=(pos p hp).ne'
    have pow0 := pow_ne_zero (n.factorization p) p0
    unfold f g pathFactor
    push_cast
    field_simp
    ring
  rw [Finset.prod_congr rfl each,Finset.prod_inv_distrib] at union
  change 1-∑p∈E,g p ≤ R⁻¹ at union
  have rat : R⁻¹=F/2 := by field_simp [show R≠0 by linarith]; linarith
  rw [rat] at union
  change δ/2 ≤ ∑p∈E,g p
  linarith

theorem linearTail {n M : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mp : 0 < M)
    (E : Finset ℕ) (sub : E⊆n.primeFactors) (two : 2∈E)
    (large : ∀p∈E.erase 2,M*(n.factorization 2+2) ≤ p^n.factorization p) :
    (∑p∈E,((p:ℚ)^n.factorization p+1)⁻¹) ≤ ((n.factorization 2:ℚ)+1)⁻¹+(M:ℚ)⁻¹ := by
  let a:=n.factorization 2
  let g (p : ℕ) : ℚ:=((p:ℚ)^n.factorization p+1)⁻¹
  have nn : (0:ℚ) ≤ a := Nat.cast_nonneg _
  have zp : (0:ℚ) < a+2 := by linarith
  have mq : (0:ℚ) < M := by exact_mod_cast mp
  have pw : (a:ℚ)+1 ≤ (2:ℚ)^a := by exact_mod_cast (show a+1 ≤ 2^a from Nat.lt_two_pow_self)
  have seed : g 2 ≤ ((a:ℚ)+1)⁻¹ := by
    apply inv_anti₀ (by linarith : (0:ℚ)<a+1)
    change (a:ℚ)+1 ≤ (2:ℚ)^a+1
    linarith
  have point (p : ℕ) (hp : p∈E.erase 2) : g p ≤ ((M:ℚ)*(a+2))⁻¹ := by
    apply inv_anti₀ (mul_pos mq zp)
    have b : (M:ℚ)*(a+2) ≤ (p:ℚ)^n.factorization p := by exact_mod_cast large p hp
    change (M:ℚ)*(a+2) ≤ (p:ℚ)^n.factorization p+1
    linarith
  have count := (Finset.card_le_card ((Finset.erase_subset 2 E).trans sub)).trans
    (OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn)
  rw [←Nat.factorization_def n Nat.prime_two] at count
  have cq : ((E.erase 2).card:ℚ) ≤ (a:ℚ)+2 := by exact_mod_cast count
  have summ:=Finset.sum_le_sum point
  rw [Finset.sum_const,nsmul_eq_mul] at summ
  have lim:=mul_le_mul_of_nonneg_right cq (inv_nonneg.mpr (mul_pos mq zp).le)
  have cancel : ((a:ℚ)+2)*((M:ℚ)*(a+2))⁻¹=(M:ℚ)⁻¹ := by field_simp
  rw [cancel] at lim
  change (∑p∈E,g p) ≤ ((a:ℚ)+1)⁻¹+(M:ℚ)⁻¹
  rw [←Finset.add_sum_erase E g two]
  linarith only [seed,summ,lim]

theorem linearWindowLoss (K : ℕ) : ∃ε : ℚ, 0 < ε ∧ ∀{n M : ℕ},Erdos1052.IsUnitaryPerfect n →
    2∈n.primeFactors → 0 < M → ∀ (L : List ℕ) (Z : Finset ℕ),L.Nodup → L.IsChain (fun p q : ℕ => ∃j : ℕ, 0 < j ∧ q+1=2^j*p) →
    (∀p∈L,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1) → 2∉Z →
    ((((n.primeFactors.erase 2)\L.toFinset)\Z).filter (fun p=>p^n.factorization p < M*(n.factorization 2+2))).card ≤ K →
    ε ≤ ((n.factorization 2:ℚ)+1)⁻¹+(M:ℚ)⁻¹ + ∑p∈Z,((p:ℚ)^n.factorization p+1)⁻¹ := by
  classical
  obtain ⟨ε,ep,rule⟩:=selectedMass K
  refine ⟨ε,ep,?_⟩
  intro n M hn n2 mp L Z nod chain mem no2 count
  let a:=n.factorization 2
  let C:=L.toFinset
  let D:=(((n.primeFactors.erase 2)\C)\Z).filter (fun p=>p^n.factorization p < M*(a+2))
  let E:=n.primeFactors\(C∪D)
  let g (p : ℕ) : ℚ:=((p:ℚ)^n.factorization p+1)⁻¹
  have sub : D⊆n.primeFactors.erase 2 := fun p hp=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1
  have dis : Disjoint C D := Finset.disjoint_left.mpr (fun p pc pd=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp pd).1).1).2 pc)
  have seed : 2∈E := Finset.mem_sdiff.mpr ⟨n2,by
    intro h
    rcases Finset.mem_union.mp h with hc|hd
    · exact (mem 2 (List.mem_toFinset.mp hc)).2.1 rfl
    · exact (Finset.mem_erase.mp (sub hd)).1 rfl⟩
  have loss:=rule hn n2 L D nod chain mem sub dis count
  change ε ≤ ∑p∈E,g p at loss
  have cut := linearTail hn mp (E\Z) (Finset.sdiff_subset.trans Finset.sdiff_subset)
    (Finset.mem_sdiff.mpr ⟨seed,no2⟩) (by
      intro p hp
      obtain ⟨p2,pv⟩:=Finset.mem_erase.mp hp
      obtain ⟨pe,pz⟩:=Finset.mem_sdiff.mp pv
      obtain ⟨pn,absent⟩:=Finset.mem_sdiff.mp pe
      by_contra! small
      have pc : p∉C := fun present=>absent (Finset.mem_union_left _ present)
      have pd : p∈D := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨p2,pn⟩,pc⟩,pz⟩,small⟩
      exact absent (Finset.mem_union_right _ pd))
  have hz : (∑p∈E∩Z,g p) ≤ ∑p∈Z,g p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _=>by dsimp [g]; positivity)
  have decomp:=Finset.sum_inter_add_sum_sdiff E Z g
  change ∑p∈E\Z,g p ≤ ((a:ℚ)+1)⁻¹+(M:ℚ)⁻¹ at cut
  change ε ≤ ((a:ℚ)+1)⁻¹+(M:ℚ)⁻¹+∑p∈Z,g p
  linarith only [loss,cut,hz,decomp]

theorem chooseMassScale {ε : ℚ} (ep : 0 < ε) : ∃N : ℕ,0 < N ∧ 3*(N:ℚ)⁻¹ < ε := by
  obtain ⟨N,b⟩:=exists_nat_gt (1+3/ε)
  have room : 3/ε < N := by linarith
  have pos : (0:ℚ)<N := lt_trans (div_pos (by norm_num) ep) room
  refine ⟨N,by exact_mod_cast pos,?_⟩
  rw [←div_eq_mul_inv]
  exact (div_lt_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ ep).mp room])

theorem basicLinearWindow (K : ℕ) : ∃M A : ℕ,0 < M ∧ ∀{n : ℕ},Erdos1052.IsUnitaryPerfect n →
    ∀L : List ℕ,L.Nodup → L.IsChain (fun p q : ℕ => ∃j : ℕ, 0 < j ∧ q+1=2^j*p) → (∀p∈L,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1) →
    (((n.primeFactors.erase 2)\L.toFinset).filter (fun p=>p^n.factorization p < M*(n.factorization 2+2))).card ≤ K →
    n.factorization 2 ≤ A := by
  obtain ⟨ε,ep,rule⟩:=linearWindowLoss K
  obtain ⟨M,mp,room⟩:=chooseMassScale ep
  refine ⟨M,M,mp,?_⟩
  intro n hn L nod chain mem count
  by_contra! large
  have n2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have res:=rule (M:=M) hn n2 mp L ∅ nod chain mem (by simp) (by simpa using count)
  simp only [Finset.sum_empty,add_zero] at res
  have mq : (0:ℚ)<M := by exact_mod_cast mp
  have low : (M:ℚ) ≤ n.factorization 2+1 := by exact_mod_cast (show M ≤ n.factorization 2+1 by omega)
  have small:=inv_anti₀ mq low
  linarith only [room,res,small,inv_pos.mpr mq]

theorem repeatedReciprocal {n : ℕ} (Z : Finset ℕ) (nonempty : 0 < Z.card)
    (prop : ∀p∈Z,Z.card ≤ p ∧ 2 ≤ n.factorization p) :
    (∑p∈Z,((p:ℚ)^n.factorization p+1)⁻¹) ≤ (Z.card:ℚ)⁻¹ := by
  have zp : (0:ℚ)<Z.card := by exact_mod_cast nonempty
  have point (p : ℕ) (pm : p∈Z) : ((p:ℚ)^n.factorization p+1)⁻¹ ≤ ((Z.card:ℚ)^2)⁻¹ := by
    obtain ⟨lo,e⟩:=prop p pm
    have pz : (Z.card:ℚ) ≤ p := by exact_mod_cast lo
    have p1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have step : (Z.card:ℚ)^2 ≤ (p:ℚ)^2 := by nlinarith only [sq_nonneg ((p:ℚ)-Z.card),mul_nonneg zp.le (sub_nonneg.mpr pz)]
    have high := pow_le_pow_right₀ p1 e
    exact inv_anti₀ (sq_pos_of_pos zp) (by linarith only [step,high])
  have h:=Finset.sum_le_sum point
  rw [Finset.sum_const,nsmul_eq_mul] at h
  have simpl : (Z.card:ℚ)*((Z.card:ℚ)^2)⁻¹=(Z.card:ℚ)⁻¹ := by field_simp
  simpa only [simpl] using h

theorem admissibleLinearWindow (K : ℕ) : ∃M A : ℕ,0 < M ∧ ∀{n : ℕ},Erdos1052.IsUnitaryPerfect n →
    ∀(L : List ℕ) (Z : Finset ℕ),L.Nodup → L.IsChain (fun p q : ℕ => ∃j : ℕ, 0 < j ∧ q+1=2^j*p) →
    (∀p∈L,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1) →
    2∉Z → (∀p∈Z,Z.card ≤ p ∧ 2 ≤ n.factorization p) →
    ((((n.primeFactors.erase 2)\L.toFinset)\Z).filter (fun p=>p^n.factorization p < M*(n.factorization 2+2))).card ≤ K →
    n.factorization 2 ≤ A := by
  classical
  obtain ⟨ε,ep,loss⟩:=linearWindowLoss K
  obtain ⟨N,np,room⟩:=chooseMassScale ep
  obtain ⟨m,B,mp,bound⟩:=basicLinearWindow (K+N)
  let M:=max m N
  refine ⟨M,max N B,lt_of_lt_of_le np (le_max_right _ _),?_⟩
  intro n hn L Z nod chain mem n2z prop count
  let a:=n.factorization 2
  let base:=(n.primeFactors.erase 2)\L.toFinset
  let small:=(base\Z).filter (fun p=>p^n.factorization p < M*(a+2))
  change small.card ≤ K at count
  by_cases zlo : Z.card ≤ N
  · have sub : base.filter (fun p=>p^n.factorization p < m*(a+2))⊆small∪Z := by
      intro p hp
      obtain ⟨pbase,sz⟩:=Finset.mem_filter.mp hp
      by_cases pz : p∈Z
      · exact Finset.mem_union_right _ pz
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨pbase,pz⟩,
          sz.trans_le (Nat.mul_le_mul_right _ (le_max_left _ _))⟩)
    have total := ((Finset.card_le_card sub).trans (Finset.card_union_le small Z)).trans (Nat.add_le_add count zlo)
    exact (bound hn L nod chain mem total).trans (le_max_right _ _)
  · by_contra! high
    have aN : N < a := lt_of_le_of_lt (le_max_left _ _) high
    have n2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; change a≠0; omega
    have mpos : 0 < M := lt_of_lt_of_le np (le_max_right _ _)
    have result := loss hn n2 mpos L Z nod chain mem n2z count
    have rep := repeatedReciprocal Z (by omega) prop
    have nq : (0:ℚ)<N := by exact_mod_cast np
    have c1:=inv_anti₀ nq (show (N:ℚ) ≤ (a:ℚ)+1 by exact_mod_cast (show N ≤ a+1 by omega))
    have c2:=inv_anti₀ nq (show (N:ℚ) ≤ M by exact_mod_cast (show N ≤ M from le_max_right _ _))
    have c3:=inv_anti₀ nq (show (N:ℚ) ≤ Z.card by exact_mod_cast (show N ≤ Z.card by omega))
    change ε ≤ ((a:ℚ)+1)⁻¹+(M:ℚ)⁻¹+_ at result
    linarith only [room,c1,c2,c3,result,rep]

theorem admissibleLogWindow (K : ℕ) : ∃A : ℕ,∀{n : ℕ},Erdos1052.IsUnitaryPerfect n →
    ∀(L : List ℕ) (Z : Finset ℕ),L.Nodup → L.IsChain (fun p q : ℕ => ∃j : ℕ, 0 < j ∧ q+1=2^j*p) →
    (∀p∈L,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1) →
    2∉Z → (∀p∈Z,Z.card ≤ p ∧ 2 ≤ n.factorization p) →
    ((((n.primeFactors.erase 2)\L.toFinset)\Z).filter (fun p=>p^n.factorization p <
      (Nat.log2 (n.factorization 2+2)+1)*(n.factorization 2+2))).card ≤ K → n.factorization 2 ≤ A := by
  obtain ⟨M,A,_,linear⟩:=admissibleLinearWindow K
  refine ⟨max A (2^M),?_⟩
  intro n hn L Z nod chain mem z2 prop count
  by_cases low : n.factorization 2 ≤ 2^M
  · exact low.trans (le_max_right _ _)
  have ml : M ≤ Nat.log2 (n.factorization 2+2) := (Nat.le_log2 (by omega)).mpr (by omega)
  apply (linear hn L Z nod chain mem z2 prop ?_).trans (le_max_left _ _)
  apply (Finset.card_le_card ?_).trans count
  intro p hp
  obtain ⟨keep,sz⟩:=Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨keep,sz.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

set_option maxHeartbeats 900000 in
theorem forestCount {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h2 : 2 ∣ n) (X : ℕ) :
    let child := fun p : ℕ => ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S))
    let V := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p < X)
    V.card ≤ 2 * (V.filter (fun p => (child p).card = 0)).card +
      (V.filter (fun p => (child p).card = 1)).card := by
  classical
  let child := fun p : ℕ => ((p + 1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S))
  let V := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p < X)
  change V.card ≤ 2 * (V.filter (fun p => (child p).card = 0)).card +
    (V.filter (fun p => (child p).card = 1)).card
  obtain ⟨K, K', P, pP, hK, -, -, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts pP hK E
  have hn0 := h.2.ne'
  have inP {p : ℕ} (hp : p ∈ V) : p ∈ P := by
    obtain ⟨hpf, hp2, he, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hpn, _⟩ := Nat.mem_primeFactors.mp hpf
    refine (hmem p).mpr ⟨hpr, hp2, hpn, ?_⟩
    intro hpS
    have hge := (hpr.pow_dvd_iff_le_factorization hn0).mp ((hS p).mp hpS).2.2
    clear * - he hge
    omega
  have child_mem {p q : ℕ} (hp : p ∈ V) (hq : q ∈ child p) : q ∈ V := by
    obtain ⟨hqpf, hq2, hqS⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqpf
    have hpP := inP hp
    obtain ⟨_, _, hqn, _⟩ := (hmem q).mp (S1 q hqp hq2 hqS p hpP hqd)
    have hpos := hqp.factorization_pos_of_dvd hn0 hqn
    have hlt : ¬ 2 ≤ n.factorization q := fun he =>
      hqS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    have hpX := (Finset.mem_filter.mp hp).2.2.2
    have hle := two_mul_le hqp hq2 (pP p hpP).1 (pP p hpP).2 hqd
    have hqmin := hqp.two_le
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩,
      hq2, by omega, by omega⟩
  have disjoint : (V : Set ℕ).PairwiseDisjoint child := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro q hq hqr
    obtain ⟨hqpf, hq2, hqS⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqpf
    have hqdr := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hqr).1
    exact hne (S2 q hqp hq2 hqS p (inP hp) r (inP hr) hqd hqdr)
  have edgeCount : (∑ p ∈ V, (child p).card) ≤ V.card := by
    rw [← Finset.card_biUnion disjoint]
    apply Finset.card_le_card
    intro q hq
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
    exact child_mem hp hqp
  have arithmetic (s : Finset ℕ) :
      2 * s.card ≤ 2 * (s.filter (fun p => (child p).card = 0)).card +
        (s.filter (fun p => (child p).card = 1)).card +
        ∑ p ∈ s, (child p).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have hnotZero : p ∉ s.filter (fun q => (child q).card = 0) :=
        fun hmem' => hp (Finset.mem_filter.mp hmem').1
      have hnotOne : p ∉ s.filter (fun q => (child q).card = 1) :=
        fun hmem' => hp (Finset.mem_filter.mp hmem').1
      simp only [Finset.filter_insert, Finset.sum_insert hp, Finset.card_insert_of_notMem hp]
      split_ifs <;> (try simp only [Finset.card_insert_of_notMem hnotZero, Finset.card_insert_of_notMem hnotOne]) <;> omega
  have hcount := arithmetic V
  omega

end Arithmetic

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
     Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    let X := (Nat.log2 (a+2)+1)*(a+2)
    let V := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1 ∧ p<X)
    let child := fun p : ℕ => (p+1).primeFactors.filter (fun q=>q≠2 ∧ q∉S)
    (V.filter (fun p=>(child p).card=0)).card ≤ A

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
     Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    let X := (Nat.log2 (a+2)+1)*(a+2)
    let V := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1 ∧ p<X)
    let child := fun p : ℕ => (p+1).primeFactors.filter (fun q=>q≠2 ∧ q∉S)
    ∃L : List ℕ,L.Nodup ∧ L.IsChain (fun p q : ℕ => ∃j : ℕ, 0 < j ∧ q+1=2^j*p) ∧
    (∀p∈L,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1) ∧
    ((V.filter (fun p=>(child p).card=1))\L.toFinset).card ≤ B

section
set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3.H2 := by
  classical
  rintro ⟨A,leaves⟩ ⟨B,paths⟩
  obtain ⟨G,control⟩ := Arithmetic.admissibleLogWindow (2*A+B)
  refine ⟨G+2,?_⟩
  intro n hn nsq S hS adm rate h4 h3 h5 h7 h19 stable h16 h64 h31 h223 h607 h3967 h48 thin hmin h8191 h7933 h19423 gap
  have ep : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have div2 : 2∣n := Nat.dvd_of_factorization_pos (by rw [ep]; exact (lt_of_lt_of_le (by decide : 0<48) h48).ne')
  have term:=leaves n hn nsq S hS adm rate h4 h3 h5 h7 h19 stable h16 h64 h31 h223 h607 h3967 h48 thin hmin h8191 h7933 h19423 gap
  obtain ⟨L,nod,chain,members,off⟩:=paths n hn nsq S hS adm rate h4 h3 h5 h7 h19 stable h16 h64 h31 h223 h607 h3967 h48 thin hmin h8191 h7933 h19423 gap
  rw [←ep] at term off
  let a:=n.factorization 2
  let X:=(Nat.log2 (a+2)+1)*(a+2)
  let V:=n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1 ∧ p<X)
  let child (p : ℕ):=(p+1).primeFactors.filter (fun q=>q≠2 ∧ q∉S)
  let U:=V.filter (fun p=>(child p).card=1)
  let C:=L.toFinset
  change (V.filter (fun p=>(child p).card=0)).card ≤ A at term
  change (U\C).card ≤ B at off
  have forest:=Arithmetic.forestCount hn hS div2 X
  change V.card ≤ 2*(V.filter (fun p=>(child p).card=0)).card+U.card at forest
  have incl : U⊆V := Finset.filter_subset _ _
  have add:=Finset.card_sdiff_add_card_eq_card incl
  have other : (V\U).card ≤ 2*A := by
    clear * - term forest add
    omega
  have outside : V\C⊆(V\U)∪(U\C) := by
    intro p hp
    obtain ⟨pv,pc⟩:=Finset.mem_sdiff.mp hp
    by_cases pu : p∈U
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨pu,pc⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨pv,pu⟩)
  have size := ((Finset.card_le_card outside).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add other off)
  have not2 : 2∉S := fun h=>((hS 2).mp h).2.1 rfl
  have props (p : ℕ) (hp : p∈S) : S.card ≤ p ∧ 2 ≤ n.factorization p := by
    obtain ⟨pr,_,square⟩ := (hS p).mp hp
    exact ⟨le_trans (Nat.le_add_right S.card 3) (adm p hp).2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mp square⟩
  have subset : ((((n.primeFactors.erase 2)\C)\S).filter (fun p=>p^n.factorization p<X))⊆V\C := by
    intro p hp
    obtain ⟨base,small⟩:=Finset.mem_filter.mp hp
    obtain ⟨rem,ps⟩:=Finset.mem_sdiff.mp base
    obtain ⟨pm,pc⟩:=Finset.mem_sdiff.mp rem
    obtain ⟨p2,pn⟩:=Finset.mem_erase.mp pm
    have pr:=Nat.prime_of_mem_primeFactors pn
    have no : ¬p^2∣n := fun sq=>ps ((hS p).mpr ⟨pr,p2,sq⟩)
    have hi:=mt (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr no
    have lo:=pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
    have e1 : n.factorization p=1 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)) lo
    rw [e1,pow_one] at small
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨pn,p2,e1,small⟩,pc⟩
  have bounded:=control hn L S nod chain members not2 props ((Finset.card_le_card subset).trans size)
  have count:=OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  rw [←ep] at count
  exact (Finset.card_filter_le ..).trans (count.trans (Nat.add_le_add_right bounded 2))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H2_R1
