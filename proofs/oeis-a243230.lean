import OMAStatements.S_oeis_a243230

/-! Barker's generating function for isoscent sequences.
Track the last letter and the difference between that letter and the largest
permitted next letter. Equal steps, rises and descents give the kernel equation.
Substitution at the kernel root yields the generating function for a fixed
number of ascents. All polynomial identities below are checked in Lean. -/

namespace OMA.Isoscent
open Finset OMA.S_oeis_a243230

private structure Site where
  last : ℕ
  slack : ℕ
  rises : ℕ

private def step {R : Type*} [CommRing R] : Module.End R (Site → R) where
  toFun f s := f ⟨s.last,s.slack+1,s.rises⟩ +
    ∑ k ∈ range s.last, f ⟨k,s.last+s.slack-k,s.rises⟩ +
    ∑ k ∈ range s.slack, f ⟨s.last+k+1,s.slack-1-k,s.rises+1⟩
  map_add' f g := by
    funext s
    simp only [Pi.add_apply,sum_add_distrib]
    abel
  map_smul' c f := by
    funext s
    simp [mul_add,mul_sum]

private def weight {R : Type*} [CommRing R] (j : ℕ) (u v : R) (s : Site) :=
  if s.rises=j then u^s.last*v^s.slack else 0

def P {R : Type*} [CommRing R] (d j : ℕ) (u v : R) : R :=
  (step^d) (weight j u v) ⟨0,1,0⟩

theorem P_initial {R : Type*} [CommRing R] (j : ℕ) (u v : R) :
    P 0 j u v=if j=0 then v else 0 := by simp [P,weight,eq_comm]

private theorem down {R : Type*} [CommRing R] (i b : ℕ) (u v : R) :
    (u-v)*(∑ k ∈ range i, u^k*v^(i+b-k))=v*(u^i*v^b-v^(i+b)) := by
  have e : ∑ k ∈ range i, u^k*v^(i+b-k) =
      (∑ k ∈ range i,u^k*v^(i-1-k))*v^(b+1) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro k hk
    have h := mem_range.mp hk
    rw [show i+b-k=(i-1-k)+(b+1) by omega,pow_add,mul_assoc]
  rw [e,←mul_assoc,mul_comm (u-v),geom_sum₂_mul,pow_add,pow_succ]
  ring

private theorem up {R : Type*} [CommRing R] (i b : ℕ) (u v : R) :
    (u-v)*(∑ k ∈ range b, u^(i+k+1)*v^(b-1-k))=u*(u^(i+b)-u^i*v^b) := by
  have e : ∑ k ∈ range b, u^(i+k+1)*v^(b-1-k) =
      u^(i+1)*(∑ k ∈ range b,u^k*v^(b-1-k)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [show i+k+1=(i+1)+k by omega,pow_add,mul_assoc]
  rw [e,←mul_assoc,mul_comm (u-v),mul_assoc,mul_comm (u-v),geom_sum₂_mul,pow_add,pow_succ]
  ring

private theorem advance_weight {R : Type*} [CommRing R] (j : ℕ) (u v : R) :
    (u-v) • step (weight j u v) =
    ((u-v)*v) • weight j u v + v • (weight j u v-weight j v v) +
    (if j=0 then 0 else u • (weight (j-1) u u-weight (j-1) u v)) := by
  funext s
  obtain ⟨i,b,h⟩ := s
  cases j with
  | zero =>
    by_cases e : h=0
    · simp [step,weight,e,pow_succ,←pow_add,mul_add,down]
      ring
    · simp [step,weight,e]
  | succ j =>
    by_cases e : h=j+1
    · have ne : h≠j := by omega
      simp [step,weight,e,pow_succ,←pow_add,mul_add,down]
      ring
    · by_cases f : h=j
      · simp [step,weight,f,←pow_add,up]
      · simp [step,weight,e,f]

theorem P_step {R : Type*} [CommRing R] (d j : ℕ) (u v : R) :
    (u-v)*P (d+1) j u v=(u-v)*v*P d j u v + v*(P d j u v-P d j v v) +
      (if j=0 then 0 else u*(P d (j-1) u u-P d (j-1) u v)) := by
  have e := congrArg (fun f : Site → R => (step^d) f ⟨0,1,0⟩) (advance_weight j u v)
  by_cases hj : j=0 <;>
    simpa only [P,pow_succ,Module.End.mul_apply,hj,if_true,if_false,map_add,map_sub,map_smul,
      map_zero,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] using e

private theorem list_range_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ k ∈ range n,f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ]

private theorem ways_split (d i b t j : ℕ) (span : i+b=t+1) :
    ways (d+1) i t j = ways d i (t+1) j + (∑ k ∈ range i,ways d k t j) +
      (∑ k ∈ range b,if j=0 then 0 else ways d (i+k+1) t (j-1)) := by
  let f (k : ℕ) := if i<k then (if j=0 then 0 else ways d k t (j-1)) else
    ways d k (if k=i then t+1 else t) j
  rw [ways,list_range_sum]
  change ∑ k ∈ range (t+2),f k=_
  rw [show t+2=i+1+b by omega,sum_range_add,sum_range_succ]
  have lo : ∑ k ∈ range i,f k=∑ k ∈ range i,ways d k t j := by
    apply sum_congr rfl
    intro k hk
    have lt := mem_range.mp hk
    simp [f,lt.ne,not_lt_of_ge lt.le]
  have hi : ∑ k ∈ range b,f (i+1+k)=∑ k ∈ range b,if j=0 then 0 else ways d (i+k+1) t (j-1) := by
    apply sum_congr rfl
    intro k _
    have gt : i < i+1+k := by omega
    have eq : i+1+k = i+k+1 := by omega
    dsimp only [f]
    rw [if_pos gt,eq]
  rw [lo,hi]
  simp [f,add_comm]

private def value {R : Type*} [CommRing R] (d j i b h : ℕ) : R :=
  (step^d) (weight j 1 1) ⟨i,b,h⟩

private theorem value_succ {R : Type*} [CommRing R] (d j i b h : ℕ) :
    value (R:=R) (d+1) j i b h = value d j i (b+1) h +
    (∑ k ∈ range i,value d j k (i+b-k) h) +
    (∑ k ∈ range b,value d j (i+k+1) (b-1-k) (h+1)) := by
  simp [value,pow_succ',Module.End.mul_apply,step]

private theorem missed {R : Type*} [CommRing R] (d j i b h : ℕ) (past : j<h) :
    value (R:=R) d j i b h=0 := by
  induction d generalizing i b h with
  | zero => simp [value,weight,past.ne']
  | succ d ih =>
    rw [value_succ]
    simp [fun x y => ih x y h past,fun x y => ih x y (h+1) (by omega)]

private theorem value_ways {R : Type*} [CommRing R] (d i b t h j : ℕ) (span : i+b=t+1) :
    value (R:=R) d (h+j) i b h=(ways d i t j : ℕ) := by
  induction d generalizing i b t h j with
  | zero =>
    by_cases e : j=0 <;> simp [value,weight,ways,e]
  | succ d ih =>
    rw [value_succ,ways_split d i b t j span,ih i (b+1) (t+1) h j (by omega)]
    push_cast
    have downSum : (∑ k ∈ range i,value (R:=R) d (h+j) k (i+b-k) h)=
        ∑ k ∈ range i,(ways d k t j : R) := by
      apply sum_congr rfl
      intro k hk
      have lt := mem_range.mp hk
      exact ih _ _ _ _ _ (by omega)
    rw [downSum]
    congr 1
    apply sum_congr rfl
    intro k hk
    have lt := mem_range.mp hk
    cases j with
    | zero => simpa using missed (R:=R) d h (i+k+1) (b-1-k) (h+1) (by omega)
    | succ j =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      rw [show h+(j+1)=(h+1)+j by omega]
      exact ih _ _ _ _ _ (by omega)

theorem P_one {R : Type*} [CommRing R] (d j : ℕ) :
    P d j (1:R) 1=(ways d 0 0 j : ℕ) := by
  simpa [P,value] using value_ways (R:=R) d 0 1 0 0 j rfl

theorem P_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d j : ℕ) (u v : R) :
    f (P d j u v)=P d j (f u) (f v) := by
  have commute (g : Site → R) (s : Site) : f (step g s)=step (fun x => f (g x)) s := by
    simp [step,map_sum]
  have go (l : ℕ) (s : Site) :
      f ((step^l) (weight j u v) s)=(step^l) (weight j (f u) (f v)) s := by
    induction l generalizing s with
    | zero => by_cases h : s.rises=j <;> simp [weight,h]
    | succ l ih =>
      simp only [pow_succ',Module.End.mul_apply]
      rw [commute,show (fun s => f ((step^l) (weight j u v) s)) = (step^l) (weight j (f u) (f v)) from funext ih]
  exact go d _

end OMA.Isoscent

namespace OMA.Isoscent
open Finset PowerSeries

private noncomputable def prefixSum {R : Type*} [CommRing R] (w : ℕ → PowerSeries R) (N : ℕ) :=
  ∑ i ∈ range N, X^i*w i

noncomputable def diagonal {R : Type*} [CommRing R] (w : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun d => coeff d (prefixSum w (d+1)))

private theorem coeff_cutoff {R : Type*} [CommRing R] (w : ℕ → PowerSeries R)
    {d N : ℕ} (less : d<N) : coeff d (diagonal w)=coeff d (prefixSum w N) := by
  rw [diagonal,coeff_mk]
  simp only [prefixSum,map_sum]
  apply sum_subset (range_mono less) 
  intro i _ outside
  rw [coeff_X_pow_mul',if_neg]
  simpa [mem_range] using outside

theorem diagonal_add {R : Type*} [CommRing R] (w z : ℕ → PowerSeries R) :
    diagonal (fun d => w d+z d)=diagonal w+diagonal z := by
  apply PowerSeries.ext
  intro n
  simp [diagonal,prefixSum,mul_add,sum_add_distrib]

theorem diagonal_sub {R : Type*} [CommRing R] (w z : ℕ → PowerSeries R) :
    diagonal (fun d => w d-z d)=diagonal w-diagonal z := by
  apply PowerSeries.ext
  intro n
  simp [diagonal,prefixSum,mul_sub,sum_sub_distrib]

theorem diagonal_mul {R : Type*} [CommRing R] (c : PowerSeries R) (w : ℕ → PowerSeries R) :
    diagonal (fun d => c*w d)=c*diagonal w := by
  apply PowerSeries.ext
  intro n
  rw [coeff_cutoff _ (Nat.lt_succ_self n)]
  have pull : prefixSum (fun d => c*w d) (n+1)=c*prefixSum w (n+1) := by
    simp only [prefixSum,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [pull,coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  have bound := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_cutoff w (show p.2 < n+1 by omega)]

theorem diagonal_zero {R : Type*} [CommRing R] :
    diagonal (fun _ => (0:PowerSeries R))=0 := by
  ext n
  simp [diagonal,prefixSum]

private theorem prefix_succ {R : Type*} [CommRing R] (w : ℕ → PowerSeries R) (n : ℕ) :
    prefixSum w (n+1)=w 0+X*prefixSum (fun d => w (d+1)) n := by
  simp only [prefixSum,sum_range_succ',pow_zero,one_mul,mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

theorem diagonal_cons {R : Type*} [CommRing R] (w : ℕ → PowerSeries R) :
    diagonal w=w 0+X*diagonal (fun d => w (d+1)) := by
  apply PowerSeries.ext
  intro n
  rw [diagonal,coeff_mk,prefix_succ,map_add,map_add]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => simp [coeff_succ_X_mul,diagonal]

noncomputable def F {R : Type*} [CommRing R] (j : ℕ) (u v : PowerSeries R) : PowerSeries R :=
  diagonal (fun d => P d j u v)

theorem F_kernel {R : Type*} [CommRing R] (j : ℕ) (u v : PowerSeries R) :
    (u-v)*(F j u v-(if j=0 then v else 0)) =
      X*((u-v)*v*F j u v+v*(F j u v-F j v v)+
         (if j=0 then 0 else u*(F (j-1) u u-F (j-1) u v))) := by
  have start := diagonal_cons (fun d => P d j u v)
  rw [P_initial] at start
  have tail : F j u v-(if j=0 then v else 0)=X*diagonal (fun d => P (d+1) j u v) := by
    dsimp only [F]
    rw [start]
    abel
  have lifted := congrArg diagonal (funext (fun d => P_step d j u v))
  rw [tail,mul_left_comm]
  congr 1
  by_cases zero : j=0 <;>
    simpa only [F,zero,if_true,if_false,diagonal_add,diagonal_sub,diagonal_mul,diagonal_zero] using lifted

theorem F_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (j : ℕ) (u v : PowerSeries R) :
    PowerSeries.map f (F j u v)=F j (PowerSeries.map f u) (PowerSeries.map f v) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map]
  simp only [F,diagonal,coeff_mk]
  rw [← coeff_map]
  simp [prefixSum,P_map]

theorem F_one_coeff {R : Type*} [CommRing R] (j n : ℕ) :
    coeff n (F j (1:PowerSeries R) 1)=(OMA.S_oeis_a243230.ways n 0 0 j : ℕ) := by
  rw [F,diagonal,coeff_mk]
  simp only [prefixSum,P_one,map_sum]
  rw [sum_eq_single n]
  · simp [coeff_X_pow_mul']
  · intro i hi ne
    rw [coeff_X_pow_mul',if_pos (by have := mem_range.mp hi; omega)]
    have nz : n-i≠0 := by have := mem_range.mp hi; omega
    rw [← map_natCast (C : R →+* PowerSeries R) _,coeff_C]
    simp [nz]
  · simp

theorem X_F_one {R : Type*} [CommRing R] (j : ℕ) :
    X*F j (1:PowerSeries R) 1=PowerSeries.mk (fun n => match n with
      | 0 => 0
      | d+1 => (OMA.S_oeis_a243230.ways d 0 0 j : R)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => rw [coeff_succ_X_mul,coeff_mk,F_one_coeff]

end OMA.Isoscent

open PowerSeries
open scoped PowerSeries

namespace OMA.Isoscent
abbrev Ser := PowerSeries ℚ
def compatible (f : Ser → Ser) : Prop := ∀ N u w : _, (X:Ser)^N ∣ u-w → (X:Ser)^N ∣ f u-f w

theorem compatible_const (a : Ser) : compatible (fun _ => a) :=
  fun _ _ _ _ => by simp
theorem compatible_id : compatible id := fun _ _ _ h => h
theorem compatible_add {f g : Ser → Ser} (hf : compatible f) (hg : compatible g) :
    compatible (fun u => f u+g u) := by
  intro N u w h
  convert dvd_add (hf N u w h) (hg N u w h) using 1
  ring
theorem compatible_sub {f g : Ser → Ser} (hf : compatible f) (hg : compatible g) :
    compatible (fun u => f u-g u) := by
  intro N u w h
  convert dvd_sub (hf N u w h) (hg N u w h) using 1
  ring
theorem compatible_mul {f g : Ser → Ser} (hf : compatible f) (hg : compatible g) :
    compatible (fun u => f u*g u) := by
  intro N u w h
  have h1 := dvd_mul_of_dvd_left (hf N u w h) (g u)
  have h2 := dvd_mul_of_dvd_right (hg N u w h) (f w)
  convert dvd_add h1 h2 using 1
  ring

theorem remove_exception {f : Ser → Ser} (hf : compatible f) (s : Ser)
    (others : ∀ z ≠ s, f z=0) : ∀ z, f z=0 := by
  intro z
  by_cases h : z=s
  · subst z
    ext n
    have nz : s + (X:Ser)^(n+1) ≠ s := by exact fun h => (pow_ne_zero (n+1) (X_ne_zero : (X:Ser)≠0)) (add_eq_left.mp h)
    have hd := hf (n+1) (s+X^(n+1)) s (by simp)
    rw [others _ nz,zero_sub] at hd
    have hc := X_pow_dvd_iff.mp hd n (by omega)
    simpa using hc
  · exact others z h

theorem extend_root (s : Ser) {f g : Ser → Ser}
    (hf : compatible f) (hg : compatible g)
    (eq : ∀ u, (u-s)*f u=(u-s)*g u) : ∀ u, f u=g u := by
  have e := remove_exception (f := fun u => f u - g u) (compatible_sub hf hg) s (by
    intro u h
    exact sub_eq_zero.mpr (mul_left_cancel₀ (sub_ne_zero.mpr h) (eq u)))
  simpa only [sub_eq_zero] using e

end OMA.Isoscent

namespace OMA.Isoscent
open PowerSeries

theorem P_congr_mod {R : Type*} [CommRing R] (d j : ℕ) {t u v w z : R}
    (hu : t∣u-w) (hv : t∣v-z) : t∣P d j u v-P d j w z := by
  let I : Ideal R := Ideal.span {t}
  let f := Ideal.Quotient.mk I
  have criterion (x y : R) : f x=f y ↔ t∣x-y :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  apply (criterion _ _).mp
  rw [P_map,P_map,(criterion _ _).mpr hu,(criterion _ _).mpr hv]

theorem F_congr_mod {R : Type*} [CommRing R] (j : ℕ) {t u v w z : PowerSeries R}
    (hu : t∣u-w) (hv : t∣v-z) : t∣F j u v-F j w z := by
  classical
  choose g hg using (fun d : ℕ => P_congr_mod d j hu hv)
  refine ⟨diagonal g,?_⟩
  rw [F,F,←diagonal_sub,←diagonal_mul]
  exact congrArg diagonal (funext hg)

theorem compatible_F {f g : Ser → Ser} (j : ℕ) (hf : compatible f) (hg : compatible g) :
    compatible (fun u => F j (f u) (g u)) :=
  fun N u w h => F_congr_mod j (hf N u w h) (hg N u w h)

theorem compatible_F_left (j : ℕ) (v : Ser) : compatible (fun u => F j u v) :=
  compatible_F j compatible_id (compatible_const v)

theorem compatible_F_right (j : ℕ) (u : Ser) : compatible (fun v => F j u v) :=
  compatible_F j (compatible_const u) compatible_id

theorem compatible_F_diag (j : ℕ) : compatible (fun u => F j u u) :=
  compatible_F j compatible_id compatible_id

end OMA.Isoscent

namespace OMA.Isoscent
open Polynomial

theorem compatible_eval (p : Polynomial Ser) : compatible (fun u => p.eval u) :=
  fun _ u w h => h.trans (Polynomial.sub_dvd_eval_sub u w p)

theorem divided_derivative (s : Ser) (p q : Polynomial Ser) {f : Ser → Ser} (hf : compatible f)
    (identity : ∀ u, (u-s)*q.eval u*f u=p.eval u-p.eval s) :
    q.eval s*f s=p.derivative.eval s := by
  let D := p /ₘ (Polynomial.X-Polynomial.C s)
  have factor (u : Ser) : (u-s)*D.eval u=p.eval u-p.eval s := by
    have h := congrArg (Polynomial.eval u) (Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic p s)
    simpa only [D,Polynomial.modByMonic_X_sub_C_eq_C_eval,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C] using h
  have atRoot : D.eval s=p.derivative.eval s := by
    have h := congrArg (Polynomial.eval s)
      (Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative p s)
    simpa [D] using h
  have equal := extend_root s (compatible_mul (compatible_eval q) hf) (compatible_eval D)
    (fun u => by rw [←mul_assoc,identity,factor])
  exact (equal s).trans atRoot

theorem rational_divided_derivative (s : Ser) (p q : Polynomial Ser) {f : Ser → Ser} (hf : compatible f)
    (identity : ∀ u, (u-s)*q.eval u*q.eval s*f u=p.eval u*q.eval s-p.eval s*q.eval u) :
    q.eval s^2*f s=p.derivative.eval s*q.eval s-p.eval s*q.derivative.eval s := by
  let h := divided_derivative s (p*Polynomial.C (q.eval s)-Polynomial.C (p.eval s)*q)
    (q*Polynomial.C (q.eval s)) hf
  have eq := h (fun u => by simpa [mul_assoc] using identity u)
  simpa [Polynomial.derivative_mul,pow_two] using eq

end OMA.Isoscent

namespace OMA.Isoscent
open PowerSeries

noncomputable def leading (v : Ser) : Ser := 1-X*v
noncomputable def root (v : Ser) : Ser := v+X*v*(leading v)⁻¹

theorem leading_inv (v : Ser) : leading v*(leading v)⁻¹=1 :=
  PowerSeries.mul_inv_cancel _ (by simp [leading])

theorem root_eq (v : Ser) : leading v*(root v-v)=X*v := by
  dsimp only [root]
  rw [add_sub_cancel_left]
  calc
    leading v*(X*v*(leading v)⁻¹) = X*v*(leading v*(leading v)⁻¹) := by ring
    _ = X*v := by rw [leading_inv,mul_one]

private theorem kernel_poly (u v : Ser) :
    leading v*(u-root v)=(u-v)-X*((u-v)*v+v) := by
  calc
    leading v*(u-root v) = leading v*(u-v)-leading v*(root v-v) := by ring
    _ = _ := by rw [root_eq]; unfold leading; ring

private theorem zero_relation (u v : Ser) : leading v*(u-root v)*F 0 u v =
    (u-v)*v-X*v*F 0 v v := by
  have h := F_kernel 0 u v
  simp only [if_true,add_zero] at h
  rw [kernel_poly]
  linear_combination h

theorem level0 (u v : Ser) : leading v*F 0 u v=v := by
  have h := zero_relation (root v) v
  simp only [sub_self,mul_zero,zero_mul] at h
  apply extend_root (root v) (compatible_mul (compatible_const _) (compatible_F_left 0 v)) (compatible_const v) _ u
  intro z
  linear_combination zero_relation z v - h

private theorem succ_relation (j : ℕ) (u v : Ser) :
    leading v*(u-root v)*F (j+1) u v =
      X*(u*(F j u u-F j u v)-v*F (j+1) v v) := by
  have h := F_kernel (j+1) u v
  simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,sub_zero] at h
  rw [kernel_poly]
  linear_combination h

theorem level_diag (j : ℕ) (v : Ser) :
    v*F (j+1) v v=root v*(F j (root v) (root v)-F j (root v) v) := by
  have h := succ_relation j (root v) v
  simp only [sub_self,mul_zero,zero_mul] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (X_ne_zero : (X:Ser)≠0))).symm

theorem level_succ (j : ℕ) (u v : Ser) :
    leading v*(u-root v)*F (j+1) u v =
      X*(u*(F j u u-F j u v)-root v*(F j (root v) (root v)-F j (root v) v)) := by
  rw [succ_relation,level_diag]

end OMA.Isoscent

namespace OMA.Isoscent
open PowerSeries

noncomputable def pairDen (q : Ser → Ser → Ser) (u v : Ser) := q u u*q u v

noncomputable def pairNum (p q : Ser → Ser → Ser) (u v : Ser) := p u u*q u v-p u v*q u u

theorem certify_succ (j : ℕ) (p q A B : Ser → Ser → Ser)
    (old : ∀ u v, q u v*F j u v=p u v) (nonzero : ∀ u v, q u v≠0)
    (ca : ∀ v, compatible (fun u => A u v)) (cb : ∀ v, compatible (fun u => B u v))
    (check : ∀ u v, leading v*(u-root v)*A u v*(pairDen q u v*pairDen q (root v) v) =
      X*B u v*(u*pairNum p q u v*pairDen q (root v) v-
        root v*pairNum p q (root v) v*pairDen q u v)) :
    ∀ u v, B u v*F (j+1) u v=A u v := by
  have sd (u v : Ser) : pairNum p q u v=pairDen q u v*(F j u u-F j u v) := by
    rw [pairNum,pairDen,←old u u,←old u v]
    ring
  intro u v
  apply extend_root (root v) (compatible_mul (cb v) (compatible_F_left (j+1) v)) (ca v) _ u
  intro z
  let m := pairDen q z v*pairDen q (root v) v
  have hm : m ≠ 0 := by
    dsimp only [m,pairDen]
    exact mul_ne_zero (mul_ne_zero (nonzero _ _) (nonzero _ _)) (mul_ne_zero (nonzero _ _) (nonzero _ _))
  have hl : leading v≠0 := fun e => (zero_ne_one : (0:Ser)≠1) (by simpa [e] using leading_inv v)
  apply mul_left_cancel₀ (mul_ne_zero hm hl)
  have src := level_succ j z v
  have checked := check z v
  rw [sd,sd] at checked
  dsimp only [m]
  linear_combination (pairDen q z v*pairDen q (root v) v*B z v)*src - checked

noncomputable def num1 (u v : Ser) : Ser :=
  X*(u*leading v+X*v-X*u*v*(leading v+X))

noncomputable def den1 (u v : Ser) : Ser :=
  leading u*leading v^2*(leading v^2-v*X^2)

theorem rational1 (u v : Ser) : den1 u v*F 1 u v=num1 u v := by
  let A (z w : Ser) := (X:Ser)*(z+root w-w-X*z*root w)
  let B (z w : Ser) := leading w^2*leading z*leading (root w)
  have lc (w : Ser) : leading w≠0 := fun eq => (zero_ne_one : (0:Ser)≠1) (by simpa [eq] using leading_inv w)
  have lhs := certify_succ 0 (fun _ w => w) (fun _ w => leading w) A B level0 (fun _ w => lc w)
    (fun w => compatible_mul (compatible_const X) (compatible_sub
      (compatible_sub (compatible_add compatible_id (compatible_const _)) (compatible_const _))
      (compatible_mul (compatible_mul (compatible_const X) compatible_id) (compatible_const _))))
    (fun w => compatible_mul (compatible_mul (compatible_const _) (compatible_sub (compatible_const 1)
      (compatible_mul (compatible_const X) compatible_id))) (compatible_const _))
    (fun z w => by dsimp only [A,B,pairDen,pairNum,leading]; ring) u v
  have root_scaled : root v*leading v=v*(leading v+X) := by linear_combination root_eq v
  have root_leading : leading (root v)*leading v=leading v^2-v*X^2 := by
    dsimp only [leading] at root_scaled ⊢
    linear_combination -X*root_scaled
  have ha : A u v*leading v=num1 u v := by
    dsimp only [A,num1]
    linear_combination (X-X^2*u)*root_scaled
  have hb : B u v*leading v=den1 u v := by
    dsimp only [B,den1]
    rw [←root_leading]
    ring
  rw [←ha,←hb]
  linear_combination leading v*lhs

theorem den1_nonzero (u v : Ser) : den1 u v≠0 := by
  intro h
  have z := congrArg PowerSeries.constantCoeff h
  simp [den1,leading] at z

end OMA.Isoscent

namespace OMA.Isoscent.Special

abbrev Coeff := List ℤ

/-- Horner evaluation of a list in increasing degree. -/
def ev {R : Type*} [Ring R] (x : R) : Coeff → R
  | [] => 0
  | c::p => c + x * ev x p

private def put (a : ℤ) (p : Coeff) : Coeff := if a = 0 ∧ p = [] then [] else a::p

private def add : Coeff → Coeff → Coeff
  | [],q => q
  | a::p,[] => a::p
  | a::p,b::q => put (a+b) (add p q)

private def scale (a : ℤ) : Coeff → Coeff
  | [] => []
  | b::p => put (a*b) (scale a p)

private def mul : Coeff → Coeff → Coeff
  | [],_ => []
  | a::p,q => add (scale a q) (put 0 (mul p q))

private def power (p : Coeff) : ℕ → Coeff
  | 0 => [1]
  | n+1 => mul (power p n) p

private def shift (p : Coeff) : ℕ → Coeff
  | 0 => p
  | n+1 => put 0 (shift p n)

variable {K : Type*} [Field K]

@[simp] private lemma ev_put (x : K) (a : ℤ) (p) : ev x (put a p) = a + x*ev x p := by
  by_cases h : a = 0 ∧ p = []
  · obtain ⟨rfl,rfl⟩ := h
    simp [ev,put]
  · simp [put,h,ev]

@[simp] private lemma ev_add (x : K) (p q) : ev x (add p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [add,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add,ev]
    | cons b q => simp [add,ev,ih]; ring

@[simp] private lemma ev_scale (x : K) (a : ℤ) (p) : ev x (scale a p) = a*ev x p := by
  induction p with
  | nil => simp [scale,ev]
  | cons b p ih => simp [scale,ev,ih]; ring

@[simp] private lemma ev_mul (x : K) (p q) : ev x (mul p q) = ev x p * ev x q := by
  induction p with
  | nil => simp [mul,ev]
  | cons a p ih => simp [mul,ev,ih]; ring

@[simp] private lemma ev_power (x : K) (p n) : ev x (power p n) = (ev x p)^n := by
  induction n <;> simp [power,ev,pow_succ, *]

@[simp] private lemma ev_shift (x : K) (p n) : ev x (shift p n) = x^n*ev x p := by
  induction n <;> simp [shift,pow_succ, *]; ring

structure Term where
  c : ℤ
  i : ℕ
  j : ℕ
  k : ℕ
  deriving DecidableEq

def terms {R : Type*} [CommRing R] (x u v : R) : List Term → R
  | [] => 0
  | z::p => z.c*x^z.i*u^z.j*v^z.k + terms x u v p

structure Frac where
  num : Coeff
  den : Coeff
  deriving DecidableEq

def value (x : K) (f : Frac) : K := ev x f.num / ev x f.den

/-- All terms are homogenized to bidegree (4,11) before the substitution.
This keeps the intermediate univariate polynomials small. -/
private def hom (a b : Frac) : List Term → Coeff
  | [] => []
  | z::p => add (scale z.c (shift
      (mul (mul (power a.num z.j) (power a.den (4-z.j)))
           (mul (power b.num z.k) (power b.den (11-z.k)))) z.i)) (hom a b p)

private theorem hom_correct (x : K) (a b : Frac) (p : List Term)
    (ha : ev x a.den ≠ 0) (hb : ev x b.den ≠ 0) (h : ∀ z ∈ p, z.j ≤ 4 ∧ z.k ≤ 11) :
    ev x (hom a b p) = terms x (value x a) (value x b) p * (ev x a.den)^4 * (ev x b.den)^11 := by
  have hpow (y d : K) (hd : d ≠ 0) (i t : ℕ) (hi : i ≤ t) :
      y^i * d^(t-i) = (y/d)^i * d^t := by
    rw [div_pow, mul_comm (y^i / d^i), ← Nat.sub_add_cancel hi, pow_add]
    field_simp
    simp
  induction p with
  | nil => simp [hom,ev,terms]
  | cons z p ih =>
    obtain ⟨hj,hk⟩ := h z (by simp)
    simp only [hom,ev_add,ev_scale,ev_shift,ev_mul,ev_power,terms,
      ih (fun w hw => h w (by simp [hw])), hpow _ _ ha _ _ hj, hpow _ _ hb _ _ hk, value]
    ring

private def bounded (p : List Term) : Bool := p.all fun z => decide (z.j ≤ 4 ∧ z.k ≤ 11)

private lemma from_bounded {p : List Term} (h : bounded p = true) :
    ∀ z ∈ p, z.j ≤ 4 ∧ z.k ≤ 11 := by simpa [bounded] using h

def Regular (x : K) := ∀ p : Coeff, p.headI ≠ 0 → ev x p ≠ 0

private def certifies (f g : Frac) : Prop :=
  mul f.num g.den = mul g.num f.den ∧ f.den.headI ≠ 0 ∧ g.den.headI ≠ 0

private instance (f g : Frac) : Decidable (certifies f g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma cert_correct (x : K) (hx : Regular x) (f g : Frac) (h : certifies f g) :
    value x f = value x g := by
  apply (div_eq_div_iff (hx _ h.2.1) (hx _ h.2.2)).mpr
  simpa using congrArg (ev x) h.1

private def endpoint (a b : Frac) (p q : List Term) : Frac := ⟨hom a b p,hom a b q⟩

private lemma endpoint_correct (x : K) (hx : Regular x) (a b : Frac) (p q : List Term)
    (ha : a.den.headI ≠ 0) (hb : b.den.headI ≠ 0) (hp : bounded p = true) (hq : bounded q = true) :
    terms x (value x a) (value x b) p / terms x (value x a) (value x b) q =
    value x (endpoint a b p q) := by
  change _ = ev x (hom a b p) / ev x (hom a b q)
  rw [hom_correct _ _ _ _ (hx _ ha) (hx _ hb) (from_bounded hp),
    hom_correct _ _ _ _ (hx _ ha) (hx _ hb) (from_bounded hq)]
  simp [mul_div_mul_right _ _ (pow_ne_zero _ (hx _ hb)),
    mul_div_mul_right _ _ (pow_ne_zero _ (hx _ ha))]

private inductive Expr where
  | val : Frac → Expr
  | diff : Expr → Expr → Expr
  | plus : Expr → Expr → Expr
  | prod : Expr → Expr → Expr
  | quot : Expr → Expr → Expr

private def Expr.raw : Expr → Frac
  | .val f => f
  | .plus a b => ⟨add (mul a.raw.num b.raw.den) (mul b.raw.num a.raw.den), mul a.raw.den b.raw.den⟩
  | .diff a b => ⟨add (mul a.raw.num b.raw.den) (scale (-1) (mul b.raw.num a.raw.den)), mul a.raw.den b.raw.den⟩
  | .prod a b => ⟨mul a.raw.num b.raw.num, mul a.raw.den b.raw.den⟩
  | .quot a b => ⟨mul a.raw.num b.raw.den, mul a.raw.den b.raw.num⟩

private def Expr.eval (x : K) : Expr → K
  | .val f => value x f
  | .plus a b => a.eval x + b.eval x
  | .diff a b => a.eval x - b.eval x
  | .prod a b => a.eval x * b.eval x
  | .quot a b => a.eval x / b.eval x

private def Expr.ok : Expr → Bool
  | .val f => f.den.headI != 0
  | .plus a b | .diff a b | .prod a b | .quot a b => a.ok && b.ok && a.raw.den.headI != 0 && b.raw.den.headI != 0

private lemma Expr.correct (x : K) (hx : Regular x) (e : Expr) (h : e.ok = true) :
    e.eval x = value x e.raw := by
  induction e with
  | val => rfl
  | plus a b ia ib | diff a b ia ib | prod a b ia ib | quot a b ia ib =>
    simp [Expr.ok] at h
    rcases h with ⟨⟨⟨ha,hb⟩,hda⟩,hdb⟩
    simp only [Expr.eval,ia ha,ib hb,Expr.raw,value,ev_add,ev_scale,ev_mul,Int.cast_neg,Int.cast_one]
    first
    | solve | simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    | field_simp [hx _ hda,hx _ hdb] <;> ring

def p1 : List Term := [⟨-1,3,1,2⟩,
  ⟨1,3,1,1⟩,
  ⟨2,2,1,1⟩,
  ⟨-1,2,0,1⟩,
  ⟨-1,1,1,0⟩]

def q1 : List Term := [⟨1,5,1,4⟩,
  ⟨-1,5,1,3⟩,
  ⟨-4,4,1,3⟩,
  ⟨2,4,1,2⟩,
  ⟨-1,4,0,4⟩,
  ⟨1,4,0,3⟩,
  ⟨6,3,1,2⟩,
  ⟨-1,3,1,1⟩,
  ⟨4,3,0,3⟩,
  ⟨-2,3,0,2⟩,
  ⟨-4,2,1,1⟩,
  ⟨-6,2,0,2⟩,
  ⟨1,2,0,1⟩,
  ⟨1,1,1,0⟩,
  ⟨4,1,0,1⟩,
  ⟨-1,0,0,0⟩]

def F1 (x u v : K) : K := terms x u v p1 / terms x u v q1

def p2 : List Term := [⟨-1,13,4,8⟩,
  ⟨5,13,4,7⟩,
  ⟨-9,13,4,6⟩,
  ⟨7,13,4,5⟩,
  ⟨-2,13,4,4⟩,
  ⟨-1,13,3,9⟩,
  ⟨5,13,3,8⟩,
  ⟨-10,13,3,7⟩,
  ⟨11,13,3,6⟩,
  ⟨-7,13,3,5⟩,
  ⟨2,13,3,4⟩,
  ⟨1,13,2,9⟩,
  ⟨-4,13,2,8⟩,
  ⟨5,13,2,7⟩,
  ⟨-2,13,2,6⟩,
  ⟨8,12,4,7⟩,
  ⟨-30,12,4,6⟩,
  ⟨37,12,4,5⟩,
  ⟨-16,12,4,4⟩,
  ⟨1,12,4,3⟩,
  ⟨11,12,3,8⟩,
  ⟨-51,12,3,7⟩,
  ⟨89,12,3,6⟩,
  ⟨-72,12,3,5⟩,
  ⟨24,12,3,4⟩,
  ⟨-1,12,3,3⟩,
  ⟨1,12,2,9⟩,
  ⟨-14,12,2,8⟩,
  ⟨40,12,2,7⟩,
  ⟨-44,12,2,6⟩,
  ⟨21,12,2,5⟩,
  ⟨-4,12,2,4⟩,
  ⟨-28,11,4,6⟩,
  ⟨75,11,4,5⟩,
  ⟨-58,11,4,4⟩,
  ⟨11,11,4,3⟩,
  ⟨-52,11,3,7⟩,
  ⟨200,11,3,6⟩,
  ⟨-263,11,3,5⟩,
  ⟨131,11,3,4⟩,
  ⟨-15,11,3,3⟩,
  ⟨-10,11,2,8⟩,
  ⟨88,11,2,7⟩,
  ⟨-195,11,2,6⟩,
  ⟨167,11,2,5⟩,
  ⟨-53,11,2,4⟩,
  ⟨2,11,2,3⟩,
  ⟨-2,11,1,7⟩,
  ⟨7,11,1,6⟩,
  ⟨-7,11,1,5⟩,
  ⟨2,11,1,4⟩,
  ⟨56,10,4,5⟩,
  ⟨-100,10,4,4⟩,
  ⟨42,10,4,3⟩,
  ⟨-2,10,4,2⟩,
  ⟨140,10,3,6⟩,
  ⟨-411,10,3,5⟩,
  ⟨363,10,3,4⟩,
  ⟨-91,10,3,3⟩,
  ⟨2,10,3,2⟩,
  ⟨44,10,2,7⟩,
  ⟨-285,10,2,6⟩,
  ⟨466,10,2,5⟩,
  ⟨-258,10,2,4⟩,
  ⟨33,10,2,3⟩,
  ⟨-8,10,1,7⟩,
  ⟨38,10,1,6⟩,
  ⟨-54,10,1,5⟩,
  ⟨24,10,1,4⟩,
  ⟨-1,10,1,3⟩,
  ⟨-70,9,4,4⟩,
  ⟨75,9,4,3⟩,
  ⟨-13,9,4,2⟩,
  ⟨-238,9,3,5⟩,
  ⟨490,9,3,4⟩,
  ⟨-251,9,3,3⟩,
  ⟨22,9,3,2⟩,
  ⟨-112,9,2,6⟩,
  ⟨526,9,2,5⟩,
  ⟨-577,9,2,4⟩,
  ⟨167,9,2,3⟩,
  ⟨-5,9,2,2⟩,
  ⟨41,9,1,6⟩,
  ⟨-126,9,1,5⟩,
  ⟨99,9,1,4⟩,
  ⟨-15,9,1,3⟩,
  ⟨2,9,0,7⟩,
  ⟨-7,9,0,6⟩,
  ⟨7,9,0,5⟩,
  ⟨-2,9,0,4⟩,
  ⟨56,8,4,3⟩,
  ⟨-30,8,4,2⟩,
  ⟨1,8,4,1⟩,
  ⟨266,8,3,4⟩,
  ⟨-345,8,3,3⟩,
  ⟨80,8,3,2⟩,
  ⟨-1,8,3,1⟩,
  ⟨182,8,2,5⟩,
  ⟨-581,8,2,4⟩,
  ⟨369,8,2,3⟩,
  ⟨-38,8,2,2⟩,
  ⟨-84,8,1,5⟩,
  ⟨167,8,1,4⟩,
  ⟨-63,8,1,3⟩,
  ⟨2,8,1,2⟩,
  ⟨-10,8,0,6⟩,
  ⟨26,8,0,5⟩,
  ⟨-16,8,0,4⟩,
  ⟨1,8,0,3⟩,
  ⟨-28,7,4,2⟩,
  ⟨5,7,4,1⟩,
  ⟨-196,7,3,3⟩,
  ⟨136,7,3,2⟩,
  ⟨-8,7,3,1⟩,
  ⟨-196,7,2,4⟩,
  ⟨384,7,2,3⟩,
  ⟨-108,7,2,2⟩,
  ⟨1,7,2,1⟩,
  ⟨85,7,1,4⟩,
  ⟨-95,7,1,3⟩,
  ⟨10,7,1,2⟩,
  ⟨20,7,0,5⟩,
  ⟨-35,7,0,4⟩,
  ⟨11,7,0,3⟩,
  ⟨8,6,4,1⟩,
  ⟨92,6,3,2⟩,
  ⟨-25,6,3,1⟩,
  ⟨140,6,2,3⟩,
  ⟨-143,6,2,2⟩,
  ⟨9,6,2,1⟩,
  ⟨-40,6,1,3⟩,
  ⟨15,6,1,2⟩,
  ⟨1,6,1,1⟩,
  ⟨-20,6,0,4⟩,
  ⟨19,6,0,3⟩,
  ⟨-2,6,0,2⟩,
  ⟨-1,5,4,0⟩,
  ⟨-25,5,3,1⟩,
  ⟨1,5,3,0⟩,
  ⟨-64,5,2,2⟩,
  ⟨25,5,2,1⟩,
  ⟨3,5,1,2⟩,
  ⟨3,5,1,1⟩,
  ⟨10,5,0,3⟩,
  ⟨-2,5,0,2⟩,
  ⟨3,4,3,0⟩,
  ⟨17,4,2,1⟩,
  ⟨-1,4,2,0⟩,
  ⟨4,4,1,1⟩,
  ⟨-2,4,0,2⟩,
  ⟨-1,4,0,1⟩,
  ⟨-2,3,2,0⟩,
  ⟨-1,3,1,0⟩]

def q2 : List Term := [⟨1,15,4,11⟩,
  ⟨-5,15,4,10⟩,
  ⟨9,15,4,9⟩,
  ⟨-7,15,4,8⟩,
  ⟨2,15,4,7⟩,
  ⟨-1,15,3,11⟩,
  ⟨5,15,3,10⟩,
  ⟨-9,15,3,9⟩,
  ⟨7,15,3,8⟩,
  ⟨-2,15,3,7⟩,
  ⟨-11,14,4,10⟩,
  ⟨45,14,4,9⟩,
  ⟨-64,14,4,8⟩,
  ⟨37,14,4,7⟩,
  ⟨-7,14,4,6⟩,
  ⟨-4,14,3,11⟩,
  ⟨31,14,3,10⟩,
  ⟨-81,14,3,9⟩,
  ⟨92,14,3,8⟩,
  ⟨-45,14,3,7⟩,
  ⟨7,14,3,6⟩,
  ⟨2,14,2,11⟩,
  ⟨-10,14,2,10⟩,
  ⟨18,14,2,9⟩,
  ⟨-14,14,2,8⟩,
  ⟨4,14,2,7⟩,
  ⟨55,13,4,9⟩,
  ⟨-180,13,4,8⟩,
  ⟨196,13,4,7⟩,
  ⟨-80,13,4,6⟩,
  ⟨9,13,4,5⟩,
  ⟨44,13,3,10⟩,
  ⟨-235,13,3,9⟩,
  ⟨436,13,3,8⟩,
  ⟨-344,13,3,7⟩,
  ⟨108,13,3,6⟩,
  ⟨-9,13,3,5⟩,
  ⟨6,13,2,11⟩,
  ⟨-52,13,2,10⟩,
  ⟨144,13,2,9⟩,
  ⟨-170,13,2,8⟩,
  ⟨86,13,2,7⟩,
  ⟨-14,13,2,6⟩,
  ⟨-1,13,1,11⟩,
  ⟨5,13,1,10⟩,
  ⟨-9,13,1,9⟩,
  ⟨7,13,1,8⟩,
  ⟨-2,13,1,7⟩,
  ⟨-165,12,4,8⟩,
  ⟨420,12,4,7⟩,
  ⟨-336,12,4,6⟩,
  ⟨90,12,4,5⟩,
  ⟨-5,12,4,4⟩,
  ⟨-220,12,3,9⟩,
  ⟨885,12,3,8⟩,
  ⟨-1204,12,3,7⟩,
  ⟨656,12,3,6⟩,
  ⟨-126,12,3,5⟩,
  ⟨5,12,3,4⟩,
  ⟨-66,12,2,10⟩,
  ⟨380,12,2,9⟩,
  ⟨-744,12,2,8⟩,
  ⟨614,12,2,7⟩,
  ⟨-202,12,2,6⟩,
  ⟨18,12,2,5⟩,
  ⟨-4,12,1,11⟩,
  ⟨31,12,1,10⟩,
  ⟨-81,12,1,9⟩,
  ⟨92,12,1,8⟩,
  ⟨-45,12,1,7⟩,
  ⟨7,12,1,6⟩,
  ⟨330,11,4,7⟩,
  ⟨-630,11,4,6⟩,
  ⟨350,11,4,5⟩,
  ⟨-55,11,4,4⟩,
  ⟨1,11,4,3⟩,
  ⟨660,11,3,8⟩,
  ⟨-2010,11,3,7⟩,
  ⟨1974,11,3,6⟩,
  ⟨-710,11,3,5⟩,
  ⟨75,11,3,4⟩,
  ⟨-1,11,3,3⟩,
  ⟨330,11,2,9⟩,
  ⟨-1410,11,2,8⟩,
  ⟨2016,11,2,7⟩,
  ⟨-1152,11,2,6⟩,
  ⟨234,11,2,5⟩,
  ⟨-10,11,2,4⟩,
  ⟨44,11,1,10⟩,
  ⟨-235,11,1,9⟩,
  ⟨436,11,1,8⟩,
  ⟨-344,11,1,7⟩,
  ⟨108,11,1,6⟩,
  ⟨-9,11,1,5⟩,
  ⟨1,11,0,11⟩,
  ⟨-5,11,0,10⟩,
  ⟨9,11,0,9⟩,
  ⟨-7,11,0,8⟩,
  ⟨2,11,0,7⟩,
  ⟨-462,10,4,6⟩,
  ⟨630,10,4,5⟩,
  ⟨-224,10,4,4⟩,
  ⟨17,10,4,3⟩,
  ⟨-1320,10,3,7⟩,
  ⟨2982,10,3,6⟩,
  ⟨-2030,10,3,5⟩,
  ⟨444,10,3,4⟩,
  ⟨-21,10,3,3⟩,
  ⟨-990,10,2,8⟩,
  ⟨3180,10,2,7⟩,
  ⟨-3276,10,2,6⟩,
  ⟨1240,10,2,5⟩,
  ⟨-140,10,2,4⟩,
  ⟨2,10,2,3⟩,
  ⟨-220,10,1,9⟩,
  ⟨885,10,1,8⟩,
  ⟨-1204,10,1,7⟩,
  ⟨656,10,1,6⟩,
  ⟨-126,10,1,5⟩,
  ⟨5,10,1,4⟩,
  ⟨-11,10,0,10⟩,
  ⟨45,10,0,9⟩,
  ⟨-64,10,0,8⟩,
  ⟨37,10,0,7⟩,
  ⟨-7,10,0,6⟩,
  ⟨462,9,4,5⟩,
  ⟨-420,9,4,4⟩,
  ⟨84,9,4,3⟩,
  ⟨-2,9,4,2⟩,
  ⟨1848,9,3,6⟩,
  ⟨-2982,9,3,5⟩,
  ⟨1316,9,3,4⟩,
  ⟨-152,9,3,3⟩,
  ⟨2,9,3,2⟩,
  ⟨1980,9,2,7⟩,
  ⟨-4704,9,2,6⟩,
  ⟨3360,9,2,5⟩,
  ⟨-778,9,2,4⟩,
  ⟨40,9,2,3⟩,
  ⟨660,9,1,8⟩,
  ⟨-2010,9,1,7⟩,
  ⟨1974,9,1,6⟩,
  ⟨-710,9,1,5⟩,
  ⟨75,9,1,4⟩,
  ⟨-1,9,1,3⟩,
  ⟨55,9,0,9⟩,
  ⟨-180,9,0,8⟩,
  ⟨196,9,0,7⟩,
  ⟨-80,9,0,6⟩,
  ⟨9,9,0,5⟩,
  ⟨-330,8,4,4⟩,
  ⟨180,8,4,3⟩,
  ⟨-16,8,4,2⟩,
  ⟨-1848,8,3,5⟩,
  ⟨2010,8,3,4⟩,
  ⟨-516,8,3,3⟩,
  ⟨24,8,3,2⟩,
  ⟨-2772,8,2,6⟩,
  ⟨4704,8,2,5⟩,
  ⟨-2184,8,2,4⟩,
  ⟨270,8,2,3⟩,
  ⟨-4,8,2,2⟩,
  ⟨-1320,8,1,7⟩,
  ⟨2982,8,1,6⟩,
  ⟨-2030,8,1,5⟩,
  ⟨444,8,1,4⟩,
  ⟨-21,8,1,3⟩,
  ⟨-165,8,0,8⟩,
  ⟨420,8,0,7⟩,
  ⟨-336,8,0,6⟩,
  ⟨90,8,0,5⟩,
  ⟨-5,8,0,4⟩,
  ⟨165,7,4,3⟩,
  ⟨-45,7,4,2⟩,
  ⟨1,7,4,1⟩,
  ⟨1320,7,3,4⟩,
  ⟨-885,7,3,3⟩,
  ⟨109,7,3,2⟩,
  ⟨-1,7,3,1⟩,
  ⟨2772,7,2,5⟩,
  ⟨-3180,7,2,4⟩,
  ⟨864,7,2,3⟩,
  ⟨-44,7,2,2⟩,
  ⟨1848,7,1,6⟩,
  ⟨-2982,7,1,5⟩,
  ⟨1316,7,1,4⟩,
  ⟨-152,7,1,3⟩,
  ⟨2,7,1,2⟩,
  ⟨330,7,0,7⟩,
  ⟨-630,7,0,6⟩,
  ⟨350,7,0,5⟩,
  ⟨-55,7,0,4⟩,
  ⟨1,7,0,3⟩,
  ⟨-55,6,4,2⟩,
  ⟨5,6,4,1⟩,
  ⟨-660,6,3,3⟩,
  ⟨235,6,3,2⟩,
  ⟨-9,6,3,1⟩,
  ⟨-1980,6,2,4⟩,
  ⟨1410,6,2,3⟩,
  ⟨-186,6,2,2⟩,
  ⟨2,6,2,1⟩,
  ⟨-1848,6,1,5⟩,
  ⟨2010,6,1,4⟩,
  ⟨-516,6,1,3⟩,
  ⟨24,6,1,2⟩,
  ⟨-462,6,0,6⟩,
  ⟨630,6,0,5⟩,
  ⟨-224,6,0,4⟩,
  ⟨17,6,0,3⟩,
  ⟨11,5,4,1⟩,
  ⟨220,5,3,2⟩,
  ⟨-31,5,3,1⟩,
  ⟨990,5,2,3⟩,
  ⟨-380,5,2,2⟩,
  ⟨16,5,2,1⟩,
  ⟨1320,5,1,4⟩,
  ⟨-885,5,1,3⟩,
  ⟨109,5,1,2⟩,
  ⟨-1,5,1,1⟩,
  ⟨462,5,0,5⟩,
  ⟨-420,5,0,4⟩,
  ⟨84,5,0,3⟩,
  ⟨-2,5,0,2⟩,
  ⟨-1,4,4,0⟩,
  ⟨-44,4,3,1⟩,
  ⟨1,4,3,0⟩,
  ⟨-330,4,2,2⟩,
  ⟨52,4,2,1⟩,
  ⟨-660,4,1,3⟩,
  ⟨235,4,1,2⟩,
  ⟨-9,4,1,1⟩,
  ⟨-330,4,0,4⟩,
  ⟨180,4,0,3⟩,
  ⟨-16,4,0,2⟩,
  ⟨4,3,3,0⟩,
  ⟨66,3,2,1⟩,
  ⟨-2,3,2,0⟩,
  ⟨220,3,1,2⟩,
  ⟨-31,3,1,1⟩,
  ⟨165,3,0,3⟩,
  ⟨-45,3,0,2⟩,
  ⟨1,3,0,1⟩,
  ⟨-6,2,2,0⟩,
  ⟨-44,2,1,1⟩,
  ⟨1,2,1,0⟩,
  ⟨-55,2,0,2⟩,
  ⟨5,2,0,1⟩,
  ⟨4,1,1,0⟩,
  ⟨11,1,0,1⟩,
  ⟨-1,0,0,0⟩]

def F2 (x u v : K) : K := terms x u v p2 / terms x u v q2

def F0 (x _u v : K) : K := v / (1-x*v)
def derivU (p : List Term) : List Term := p.map fun z => ⟨z.c*(z.j:ℤ), z.i, z.j-1, z.k⟩
def derivV (p : List Term) : List Term := p.map fun z => ⟨z.c*(z.k:ℤ), z.i, z.j, z.k-1⟩
def Fu (x u v : K) : K := terms x u v (derivU p2) / terms x u v q2 - F2 x u v * (terms x u v (derivU q2) / terms x u v q2)
def Fv (x u v : K) : K := terms x u v (derivV p2) / terms x u v q2 - F2 x u v * (terms x u v (derivV q2) / terms x u v q2)
set_option maxRecDepth 5000 in
private theorem bound_p2 : bounded (p2) = true := by decide +kernel

set_option maxRecDepth 5000 in
private theorem bound_q2 : bounded (q2) = true := by decide +kernel

set_option maxRecDepth 5000 in
private theorem bound_derivUp2 : bounded (derivU p2) = true := by decide +kernel

set_option maxRecDepth 5000 in
private theorem bound_derivVp2 : bounded (derivV p2) = true := by decide +kernel

set_option maxRecDepth 5000 in
private theorem bound_derivUq2 : bounded (derivU q2) = true := by decide +kernel

set_option maxRecDepth 5000 in
private theorem bound_derivVq2 : bounded (derivV q2) = true := by decide +kernel

private def xp : Frac := ⟨[0,1],[1]⟩
private def onep : Frac := ⟨[1],[1]⟩
private def spoint : Frac := ⟨[1],[1,-1]⟩
private def tpoint : Frac := ⟨[1,-1,-1],[1,-3,2]⟩
def S (x : K) := 1/(1-x)
def kernelRoot (x v : K) := v+x*v/(1-x*v)
def T (x : K) := kernelRoot x (S x)
private lemma onep_val (x : K) : value x onep = 1 := by simp [value,onep,ev]
private lemma xp_val (x : K) : value x xp = x := by simp [value,xp,ev]
private lemma spoint_val (x : K) : value x spoint = S x := by simp [value,spoint,ev,S,sub_eq_add_neg]
private def f_spoint_spoint : Frac := ⟨[0,0,0,3,-36,179,-465,627,-278,-309,354,88,-235,24,71,-20,-3],[1,-22,215,-1226,4496,-10975,17685,-17562,8206,1595,-3012,-249,1001,18,-148,-24]⟩
set_option maxRecDepth 5000 in
private theorem cert_f_spoint_spoint : certifies (endpoint spoint spoint (p2) q2) f_spoint_spoint := by decide +kernel

private theorem f_ss_correct (x : K) (hx : Regular x) : F2 x (value x spoint) (value x spoint) = value x f_spoint_spoint := (endpoint_correct x hx _ _ _ _ (by decide) (by decide) bound_p2 bound_q2).trans (cert_correct x hx _ _ cert_f_spoint_spoint)
private def derivUp_spoint_spoint : Frac := ⟨[0,0,0,5,-106,992,-5398,18853,-43710,66216,-58935,16063,23829,-23205,-1262,10797,-2880,-2489,1163,180,-101,-12],[1,-28,358,-2763,14325,-52468,138691,-264425,353996,-307298,130124,29462,-55024,3143,18024,-3445,-3576,440,416,48]⟩
set_option maxRecDepth 5000 in
private theorem cert_derivUp_spoint_spoint : certifies (endpoint spoint spoint (derivU p2) q2) derivUp_spoint_spoint := by decide +kernel

private def derivUq_spoint_spoint : Frac := ⟨[0,-4,19,-26,7,4],[1,-6,11,-5,-2]⟩
set_option maxRecDepth 5000 in
private theorem cert_derivUq_spoint_spoint : certifies (endpoint spoint spoint (derivU q2) q2) derivUq_spoint_spoint := by decide +kernel

private def Fu_ss : Frac := ⟨[0,0,0,5,-64,352,-1079,1979,-2098,944,431,-737,220,132,-106,21],[1,-22,215,-1226,4496,-10975,17685,-17562,8206,1595,-3012,-249,1001,18,-148,-24]⟩
private def Fu_ss_e := Expr.diff (.val derivUp_spoint_spoint) (.prod (.val f_spoint_spoint) (.val derivUq_spoint_spoint))
set_option maxRecDepth 5000 in
private theorem Fu_ss_c : certifies Fu_ss_e.raw Fu_ss := by decide +kernel

private theorem Fu_ss_correct (x : K) (hx : Regular x) :
    Fu x (value x spoint) (value x spoint) = value x Fu_ss := by
  unfold Fu
  rw [(endpoint_correct x hx spoint spoint (derivU p2) q2 (by decide) (by decide) bound_derivUp2 bound_q2).trans (cert_correct x hx _ _ cert_derivUp_spoint_spoint),
    (endpoint_correct x hx spoint spoint (derivU q2) q2 (by decide) (by decide) bound_derivUq2 bound_q2).trans (cert_correct x hx _ _ cert_derivUq_spoint_spoint),f_ss_correct x hx]
  exact (Expr.correct x hx Fu_ss_e (by decide)).trans (cert_correct x hx _ _ Fu_ss_c)

private def derivVp_spoint_spoint : Frac := ⟨[0,0,0,0,-16,171,-736,1545,-1277,-861,2517,-1127,-1209,1269,-61,-296,70,11],[1,-22,215,-1226,4496,-10975,17685,-17562,8206,1595,-3012,-249,1001,18,-148,-24]⟩
set_option maxRecDepth 5000 in
private theorem cert_derivVp_spoint_spoint : certifies (endpoint spoint spoint (derivV p2) q2) derivVp_spoint_spoint := by decide +kernel

private def derivVq_spoint_spoint : Frac := ⟨[0,-11,138,-699,1805,-2397,1238,402,-476,-143,112,31],[1,-14,80,-237,374,-264,-12,88,14,-25,-6]⟩
set_option maxRecDepth 5000 in
private theorem cert_derivVq_spoint_spoint : certifies (endpoint spoint spoint (derivV q2) q2) derivVq_spoint_spoint := by decide +kernel

private def Fv_ss : Frac := ⟨[0,0,0,0,17,-415,4624,-31075,140061,-444493,1011018,-1633750,1786003,-1119374,72884,469810,-282417,-18947,4902,99217,-59148,-15413,17457,2231,-3270,-210,261,27],[1,-36,603,-6233,44448,-231446,907783,-2723636,6270615,-10967889,14146636,-12507390,6005208,618404,-2557814,549138,1048668,-563892,-219619,180212,48007,-36015,-10640,3256,1488,144]⟩
private def Fv_ss_e := Expr.diff (.val derivVp_spoint_spoint) (.prod (.val f_spoint_spoint) (.val derivVq_spoint_spoint))
set_option maxRecDepth 5000 in
private theorem Fv_ss_c : certifies Fv_ss_e.raw Fv_ss := by decide +kernel

private theorem Fv_ss_correct (x : K) (hx : Regular x) :
    Fv x (value x spoint) (value x spoint) = value x Fv_ss := by
  unfold Fv
  rw [(endpoint_correct x hx spoint spoint (derivV p2) q2 (by decide) (by decide) bound_derivVp2 bound_q2).trans (cert_correct x hx _ _ cert_derivVp_spoint_spoint),
    (endpoint_correct x hx spoint spoint (derivV q2) q2 (by decide) (by decide) bound_derivVq2 bound_q2).trans (cert_correct x hx _ _ cert_derivVq_spoint_spoint),f_ss_correct x hx]
  exact (Expr.correct x hx Fv_ss_e (by decide)).trans (cert_correct x hx _ _ Fv_ss_c)

private def f_spoint_onep : Frac := ⟨[0,0,0,3,-21,48,-21,-68,85,-10,-17],[1,-17,127,-547,1495,-2679,3114,-2182,689,121,-142,12,8]⟩
set_option maxRecDepth 5000 in
private theorem cert_f_spoint_onep : certifies (endpoint spoint onep (p2) q2) f_spoint_onep := by decide +kernel

private theorem f_s1_correct (x : K) (hx : Regular x) : F2 x (value x spoint) (value x onep) = value x f_spoint_onep := (endpoint_correct x hx _ _ _ _ (by decide) (by decide) bound_p2 bound_q2).trans (cert_correct x hx _ _ cert_f_spoint_onep)
private def derivUp_spoint_onep : Frac := ⟨[0,0,0,5,-56,240,-476,351,192,-426,140,32,1,1],[1,-18,143,-658,1931,-3738,4734,-3676,1377,120,-264,32,16]⟩
set_option maxRecDepth 5000 in
private theorem cert_derivUp_spoint_onep : certifies (endpoint spoint onep (derivU p2) q2) derivUp_spoint_onep := by decide +kernel

private def derivUq_spoint_onep : Frac := ⟨[0,-4,19,-26,7,4],[1,-6,11,-5,-2]⟩
set_option maxRecDepth 5000 in
private theorem cert_derivUq_spoint_onep : certifies (endpoint spoint onep (derivU q2) q2) derivUq_spoint_onep := by decide +kernel

private def Fu_s1 : Frac := ⟨[0,0,0,5,-54,237,-531,597,-188,-269,274,-52,-26,6,1],[1,-20,177,-909,2979,-6426,8990,-7489,2577,961,-944,-24,112,16]⟩
private def Fu_s1_e := Expr.diff (.val derivUp_spoint_onep) (.prod (.val f_spoint_onep) (.val derivUq_spoint_onep))
set_option maxRecDepth 5000 in
private theorem Fu_s1_c : certifies Fu_s1_e.raw Fu_s1 := by decide +kernel

private theorem Fu_s1_correct (x : K) (hx : Regular x) :
    Fu x (value x spoint) (value x onep) = value x Fu_s1 := by
  unfold Fu
  rw [(endpoint_correct x hx spoint onep (derivU p2) q2 (by decide) (by decide) bound_derivUp2 bound_q2).trans (cert_correct x hx _ _ cert_derivUp_spoint_onep),
    (endpoint_correct x hx spoint onep (derivU q2) q2 (by decide) (by decide) bound_derivUq2 bound_q2).trans (cert_correct x hx _ _ cert_derivUq_spoint_onep),f_s1_correct x hx]
  exact (Expr.correct x hx Fu_s1_e (by decide)).trans (cert_correct x hx _ _ Fu_s1_c)

private def f_tpoint_tpoint : Frac := ⟨[0,0,0,3,-97,1453,-13351,83916,-380444,1275719,-3181028,5807769,-7388061,5699190,-1354285,-1149798,-860876,2534934,2229245,-9311915,8651280,-346040,-5117512,3150230,476690,-1070692,130173,186291,-35838,-21348,2952,1440],[1,-44,908,-11670,104587,-693168,3514184,-13893896,43229881,-105856241,201880312,-292032245,301855297,-189276447,21993053,62782212,-18141883,-49085705,34911065,19285109,-25318602,-4992863,12549671,1011478,-4622859,-406176,1253193,229961,-217051,-77243,12198,10779,2070,135]⟩
set_option maxRecDepth 5000 in
private theorem cert_f_tpoint_tpoint : certifies (endpoint tpoint tpoint (p2) q2) f_tpoint_tpoint := by decide +kernel

private theorem f_tt_correct (x : K) (hx : Regular x) : F2 x (value x tpoint) (value x tpoint) = value x f_tpoint_tpoint := (endpoint_correct x hx _ _ _ _ (by decide) (by decide) bound_p2 bound_q2).trans (cert_correct x hx _ _ cert_f_tpoint_tpoint)
private def f_tpoint_spoint : Frac := ⟨[0,0,0,3,-67,667,-3867,14201,-32943,41389,2215,-108105,186482,-118071,-54828,133799,-43783,-62248,60019,-8790,-8675,1374,1571,-250,-84,-9],[1,-34,535,-5163,34122,-163202,581379,-1560878,3148859,-4670171,4806294,-2894802,215604,1049612,-458590,-368042,312584,61276,-97067,-13922,20163,4311,-2018,-780,-72]⟩
set_option maxRecDepth 5000 in
private theorem cert_f_tpoint_spoint : certifies (endpoint tpoint spoint (p2) q2) f_tpoint_spoint := by decide +kernel

private theorem f_ts_correct (x : K) (hx : Regular x) : F2 x (value x tpoint) (value x spoint) = value x f_tpoint_spoint := (endpoint_correct x hx _ _ _ _ (by decide) (by decide) bound_p2 bound_q2).trans (cert_correct x hx _ _ cert_f_tpoint_spoint)
private def delta := Expr.diff (.val f_spoint_spoint) (.val f_spoint_onep)
private def expr3 := Expr.prod (.prod (.val xp) (.val spoint)) delta
private def texpr := Expr.plus (.val spoint) (.quot (.prod (.val xp) (.val spoint)) (.diff (.val onep) (.prod (.val xp) (.val spoint))))
set_option maxRecDepth 5000 in
private theorem tcert : certifies texpr.raw tpoint := by decide +kernel

private lemma tpoint_val (x : K) (hx : Regular x) : value x tpoint = T x := by
  have h := (Expr.correct x hx texpr (by decide)).trans (cert_correct x hx _ _ tcert)
  simpa [texpr,Expr.eval,onep_val,xp_val,spoint_val,T,kernelRoot] using h.symm
private def dss := Expr.quot (.val tpoint) (.val spoint) |>.prod (.diff (.val f_tpoint_tpoint) (.val f_tpoint_spoint))
private def ds1 := Expr.prod (.prod (.val xp) (.val spoint)) (.plus delta (.prod (.val spoint) (.diff (.plus (.val Fu_ss) (.val Fv_ss)) (.val Fu_s1))))
private def expr4 := Expr.prod (.prod (.val xp) (.val spoint)) (.diff dss ds1)
def G3 (x : K) := x*S x*(F2 x (S x) (S x) - F2 x (S x) 1)
def G4 (x : K) := x*S x*(T x/S x*(F2 x (T x) (T x) - F2 x (T x) (S x)) -
  x*S x*(F2 x (S x) (S x)-F2 x (S x) 1 + S x*(Fu x (S x) (S x)+Fv x (S x) (S x)-Fu x (S x) 1)))
def numerator3 : Coeff := [0,0,0,0,0,0,17,-213,1118,-3135,4851,-3492,-262,1707,82,-1050,189,297,-122,11,3]
def denominator3 : Coeff := [1,-26,309,-2222,10779,-37197,93680,-173362,232960,-218316,127777,-29017,-14249,8163,3770,-3577,137,466,-52,-24]
set_option maxRecDepth 5000 in
private theorem finalCertificate3 : certifies expr3.raw ⟨numerator3,denominator3⟩ := by decide +kernel

set_option maxRecDepth 5000 in
private theorem validExpression3 : expr3.ok = true := by decide +kernel

theorem specialize3 (x : K) (hx : Regular x) :
    ev x denominator3 * G3 x = ev x numerator3 := by
  have he := (Expr.correct x hx expr3 validExpression3).trans (cert_correct x hx _ _ finalCertificate3)
  have hg : G3 x = value x (⟨numerator3,denominator3⟩ : Frac) := by
    simpa only [G3,expr3,delta,Expr.eval,← f_ss_correct x hx,← f_s1_correct x hx,onep_val,xp_val,spoint_val] using he
  rw [hg,value,mul_comm]
  exact div_mul_cancel₀ _ (hx _ (by decide))

def numerator4 : Coeff := [0,0,0,0,0,0,0,2,58,-3648,72673,-842380,6646402,-38326607,167767231,-568689800,1503499267,-3082877524,4785455208,-5266898088,3276181912,633509453,-3771906622,3792580950,-1396200816,-686750857,1195721330,-1109678200,1163509247,-851661184,47666957,460007148,-312042368,-2183667,84057866,-24458487,-9560501,5700026,307683,-694453,45182,51672,-3534,-1395,-135]
def denominator4 : Coeff := [1,-57,1554,-26972,334638,-3158840,23574426,-142674888,712559470,-2972339097,10439704839,-31024216177,78161515577,-166788018916,300189765733,-451911230534,560923363707,-560430642944,432344418200,-238055944477,79305547822,-14357218735,17318991930,-25440682071,11376401348,6346674660,-8225187839,308331385,3386455125,-1195049593,-839438174,564247881,121833441,-155876129,-7960572,30008835,-337211,-4162915,60713,382080,12936,-18000,-2160]
set_option maxRecDepth 5000 in
private theorem finalCertificate4 : certifies expr4.raw ⟨numerator4,denominator4⟩ := by decide +kernel

set_option maxRecDepth 5000 in
private theorem validExpression4 : expr4.ok = true := by decide +kernel

theorem specialize4 (x : K) (hx : Regular x) :
    ev x denominator4 * G4 x = ev x numerator4 := by
  have he := (Expr.correct x hx expr4 validExpression4).trans (cert_correct x hx _ _ finalCertificate4)
  have hg : G4 x = value x (⟨numerator4,denominator4⟩ : Frac) := by
    simpa only [G4,expr4,delta,Expr.eval,dss,ds1,← f_ss_correct x hx,← f_s1_correct x hx,← f_tt_correct x hx,← f_ts_correct x hx,← Fu_ss_correct x hx,← Fv_ss_correct x hx,← Fu_s1_correct x hx,onep_val,xp_val,spoint_val,tpoint_val x hx] using he
  rw [hg,value,mul_comm]
  exact div_mul_cancel₀ _ (hx _ (by decide))

end OMA.Isoscent.Special

namespace OMA.Isoscent
open PowerSeries
open Special (Term terms p1 q1 p2 q2)

theorem compatible_pow {f : Ser → Ser} (hf : compatible f) (n : ℕ) :
    compatible (fun u => f u^n) := by
  induction n with
  | zero => simpa using compatible_const 1
  | succ n ih => simpa only [pow_succ] using compatible_mul ih hf

theorem compatible_terms {f g h : Ser → Ser} (hf : compatible f) (hg : compatible g)
    (hh : compatible h) (l : List Term) :
    compatible (fun u => terms (f u) (g u) (h u) l) := by
  induction l with
  | nil => exact compatible_const 0
  | cons t ts ih =>
    exact compatible_add (compatible_mul (compatible_mul (compatible_mul
      (compatible_const _) (compatible_pow hf _)) (compatible_pow hg _)) (compatible_pow hh _)) ih

theorem terms_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (x u v : R) (l : List Term) :
    f (terms x u v l)=terms (f x) (f u) (f v) l := by
  induction l with
  | nil => simp [terms]
  | cons t ts ih => simp [terms,ih]

private def pureConstant (l : List Term) :=
  l.all (fun t => t.i != 0 || (t.j == 0 && t.k == 0))

private def atZero (l : List Term) : ℤ := (l.map (fun t => if t.i=0 then t.c else 0)).sum

private theorem terms_of_zero {R : Type*} [CommRing R] (u v : R) (l : List Term)
    (h : pureConstant l=true) : terms 0 u v l=(atZero l:ℤ) := by
  induction l with
  | nil => simp [terms,atZero]
  | cons t ts ih =>
    change ((t.i != 0 || (t.j == 0 && t.k == 0)) && pureConstant ts) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ht,hs⟩ := h
    by_cases hi : t.i=0
    · obtain ⟨hj,hk⟩ : t.j=0 ∧ t.k=0 := by simpa [hi] using ht
      simp [terms,atZero,hi,hj,hk,ih hs]
    · simp [terms,atZero,hi,ih hs,zero_pow hi]

theorem p1_factored (u v : Ser) : terms X u v p1= -num1 u v := by
  simp [p1,terms,num1,leading]
  ring

theorem q1_factored (u v : Ser) : terms X u v q1= -den1 u v := by
  simp [q1,terms,den1,leading]
  ring

theorem rational1_table (u v : Ser) : terms X u v q1*F 1 u v = terms X u v p1 := by
  rw [p1_factored,q1_factored,neg_mul,rational1]

theorem q1_nonzero (u v : Ser) : terms X u v q1≠0 := by
  rw [q1_factored]
  exact neg_ne_zero.mpr (den1_nonzero u v)

theorem q2_nonzero (u v : Ser) : terms X u v q2≠0 := by
  intro h
  have e := congrArg PowerSeries.constantCoeff h
  rw [terms_map,constantCoeff_X,terms_of_zero _ _ _ (by decide +kernel : pureConstant q2=true),
    show atZero q2= -1 by decide +kernel] at e
  norm_num at e

end OMA.Isoscent

namespace OMA.Isoscent
open PowerSeries Finset OMA.S_oeis_a243230

theorem coeff_ev (p : List ℤ) (n : ℕ) :
    coeff n (Special.ev (X:Ser) p) = ((p[n]?.getD 0 : ℤ) : ℚ) := by
  induction p generalizing n with
  | nil => simp [Special.ev]
  | cons c p ih =>
    cases n with
    | zero => simp [Special.ev, coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [Special.ev, map_add, coeff_succ_X_mul, ih]
      rw [← map_intCast (PowerSeries.C : ℚ →+* Ser) c, coeff_C]
      simp

private theorem list_range_to_sum (n : ℕ) (f : ℕ → ℤ) :
    ((((List.range n).map f).sum : ℤ) : ℚ) =
      ∑ k ∈ range n, (f k : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem convolution_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (equation : Special.ev (X:Ser) q * PowerSeries.mk (fun n => (a n : ℚ)) =
       Special.ev (X:Ser) p) (n : ℕ) :
    ((List.range (n+1)).map fun k => (q[k]?.getD 0)*a (n-k)).sum = p[n]?.getD 0 := by
  have e := congrArg (coeff (R:=ℚ) n) equation
  rw [coeff_mul, coeff_ev, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  simp only [coeff_ev,coeff_mk] at e
  apply Int.cast_injective (α:=ℚ)
  rw [list_range_to_sum]
  simpa using e

theorem integer_sequence_series (a : ℕ → ℤ) (j : ℕ)
    (h0 : a 0 = 0) (hs : ∀ d, a (d+1) = ways d 0 0 j) :
    X*F j (1:Ser) 1=PowerSeries.mk (fun n => (a n : ℚ)) := by
  rw [X_F_one]
  congr 1
  funext n
  cases n <;> simp [h0,hs]

end OMA.Isoscent

namespace OMA.Isoscent
open PowerSeries Special

abbrev FieldSer := FractionRing Ser
noncomputable abbrev embed : Ser →+* FieldSer := algebraMap Ser FieldSer

theorem embed_injective : Function.Injective embed := IsFractionRing.injective Ser FieldSer

theorem ev_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) (p : List ℤ) :
    f (ev x p) = ev (f x) p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih => simp [ev,ih]

theorem x_regular : Regular (embed X) := by
  intro p h
  rw [← ev_map embed (X:Ser)]
  intro e
  have e' := embed_injective (e.trans (map_zero embed).symm)
  cases p with
  | nil => simp at h
  | cons c cs =>
    have zz := congrArg PowerSeries.constantCoeff e'
    simp [ev] at zz
    simpa using h zz

theorem embed_leading (v : Ser) : embed (leading v)=1-embed X*embed v := by simp [leading]

theorem leading_mapped_ne (v : Ser) : 1-embed X*embed v ≠ 0 := by
  rw [←embed_leading]
  exact fun z => (zero_ne_one : (0:Ser)≠1) (by
    simpa [embed_injective (z.trans (map_zero embed).symm)] using leading_inv v)

theorem root_image (v : Ser) : embed (root v) = kernelRoot (embed X) (embed v) := by
  have h := congrArg embed (root_eq v)
  simp only [map_mul,map_sub,embed_leading] at h
  have r : embed (root v)-embed v = embed X*embed v/(1-embed X*embed v) :=
    (eq_div_iff (leading_mapped_ne v)).2 (by simpa only [mul_comm] using h)
  unfold kernelRoot
  linear_combination r

theorem firstRoot : embed (root 1)=S (embed X) := by
  rw [root_image,map_one]
  have hn := leading_mapped_ne 1
  simp only [map_one,mul_one] at hn
  unfold kernelRoot S
  simp only [mul_one]
  field_simp
  ring

abbrev IsLevelTwo := ∀ u v : Ser, terms X u v q2 * F 2 u v = terms X u v p2

theorem level_two_image (L : IsLevelTwo) (u v : Ser) :
    embed (F 2 u v)=F2 (embed X) (embed u) (embed v) := by
  have h := congrArg embed (L u v)
  simp only [map_mul,terms_map] at h
  have hn : terms (embed X) (embed u) (embed v) q2 ≠ 0 := by
    rw [←terms_map]
    exact fun zz => q2_nonzero u v (embed_injective (zz.trans (map_zero embed).symm))
  apply (eq_div_iff hn).2
  simpa only [mul_comm] using h

theorem three_series (L : IsLevelTwo) : ev (X:Ser) denominator3*(X * F 3 1 1) = ev X numerator3 := by
  apply embed_injective
  have g := congrArg embed (level_diag 2 1)
  simp only [one_mul,map_mul,map_sub,level_two_image L,firstRoot,map_one] at g
  simp only [map_mul,ev_map]
  rw [show embed (F 3 1 1)=_ from g]
  simpa only [G3,mul_assoc] using specialize3 _ x_regular

end OMA.Isoscent

namespace OMA.Isoscent.Special.Kernel

/-- A monomial in the power-series variable and the two markers. -/
private abbrev Key := ℕ × ℕ × ℕ
private abbrev Poly := List (Key × ℤ)
variable {R : Type*} [CommRing R]

private def mon (x u v : R) (k : Key) : R := x^k.1*u^k.2.1*v^k.2.2
private def poly (x u v : R) : Poly → R
  | [] => 0
  | (k,c)::p => c*mon x u v k + poly x u v p

private def join : Poly → Poly → Poly
  | [],q => q
  | p,[] => p
  | (k,c)::p,(l,d)::q =>
    if k = l then
      if c+d = 0 then join p q else (k,c+d)::join p q
    else if k.1 < l.1 ∨ (k.1 = l.1 ∧ (k.2.1 < l.2.1 ∨ (k.2.1 = l.2.1 ∧ k.2.2 < l.2.2))) then
      (k,c)::join p ((l,d)::q)
    else (l,d)::join ((k,c)::p) q
  termination_by p q => p.length+q.length

private lemma poly_join (x u v : R) (p q : Poly) :
    poly x u v (join p q) = poly x u v p + poly x u v q := by
  induction p,q using join.induct with
  | case1 => simp [join,poly]
  | case2 => simp [join,poly]
  | case3 c p k d q h2 ih =>
    simp [join,h2,ih,poly]
    have e : (c:R)+(d:R) = 0 := by rw [← Int.cast_add,h2,Int.cast_zero]
    linear_combination -(mon x u v k)*e
  | case4 c p k d q h2 ih =>
    simp [join,h2,ih,poly]
    ring
  | case5 k c p l d q h1 h2 ih =>
    rw [join,if_neg h1,if_pos h2,poly,ih,poly,poly]
    ring
  | case6 k c p l d q h1 h2 ih =>
    rw [join,if_neg h1,if_neg h2,poly,ih,poly,poly]
    ring

private def bump (m : Key) (c : ℤ) (p : Poly) : Poly :=
  p.map fun z => ((m.1+z.1.1,m.2.1+z.1.2.1,m.2.2+z.1.2.2),c*z.2)

private lemma poly_bump (x u v : R) (m : Key) (c : ℤ) (p : Poly) :
    poly x u v (bump m c p) = (c*mon x u v m)*poly x u v p := by
  induction p with
  | nil => simp [bump,poly]
  | cons z p ih =>
    rcases z with ⟨k,d⟩
    simp only [bump,List.map_cons,poly] at ih ⊢
    rw [ih]
    simp [mon,pow_add]
    ring

private def times : Poly → Poly → Poly
  | [],_ => []
  | (m,c)::p,q => join (bump m c q) (times p q)

private lemma poly_times (x u v : R) (p q) : poly x u v (times p q) = poly x u v p * poly x u v q := by
  induction p with
  | nil => simp [times,poly]
  | cons z p ih =>
    rcases z with ⟨k,c⟩
    simp only [times,poly_join,poly_bump,ih,poly]
    ring

private def diff (p q : Poly) := join p (bump (0,0,0) (-1) q)
private def one : Poly := [((0,0,0),1)]
private def xx : Poly := [((1,0,0),1)]
private def uu : Poly := [((0,1,0),1)]
private def vv : Poly := [((0,0,1),1)]
private def powP (p : Poly) : ℕ → Poly
  | 0 => one
  | n+1 => times p (powP p n)

@[simp] private lemma poly_diff (x u v : R) (p q) :
    poly x u v (diff p q) = poly x u v p-poly x u v q := by
  simp [diff,poly_join,poly_bump,mon,sub_eq_add_neg]

@[simp] private lemma poly_one (x u v : R) : poly x u v one = 1 := by simp [poly,mon,one]
@[simp] private lemma poly_xx (x u v : R) : poly x u v xx = x := by simp [poly,mon,xx]
@[simp] private lemma poly_uu (x u v : R) : poly x u v uu = u := by simp [poly,mon,uu]
@[simp] private lemma poly_vv (x u v : R) : poly x u v vv = v := by simp [poly,mon,vv]
@[simp] private lemma poly_pow (x u v : R) (p i) : poly x u v (powP p i) = (poly x u v p)^i := by
  induction i <;> simp [powP,poly_times,pow_succ', *]

private def raw (p : List Term) : Poly :=
  p.reverse.map fun z => ((z.i,z.j,z.k),z.c)

private lemma poly_raw (x u v : R) (p : List Term) : poly x u v (raw p) = terms x u v p := by
  have h (l : List Term) : poly x u v (l.map (fun z => ((z.i,z.j,z.k),z.c))) =
      (l.map (fun z => z.c*x^z.i*u^z.j*v^z.k)).sum := by
    induction l <;> simp [poly,mon, *]; ring
  rw [raw,h,List.map_reverse,List.sum_reverse]
  induction p <;> simp [terms, *]

private def tab_a : List Term := [⟨1,6,5,2⟩,⟨-1,6,5,1⟩,⟨-1,6,4,2⟩,⟨1,6,4,1⟩,⟨-1,6,3,4⟩,⟨1,6,3,3⟩,⟨1,6,2,4⟩,⟨-1,6,2,3⟩,⟨-2,5,5,1⟩,⟨-3,5,4,2⟩,⟨6,5,4,1⟩,⟨4,5,3,3⟩,⟨-1,5,3,2⟩,⟨-2,5,3,1⟩,⟨1,5,2,4⟩,⟨-5,5,2,3⟩,⟨2,5,2,2⟩,⟨1,4,5,0⟩,⟨6,4,4,1⟩,⟨-1,4,4,0⟩,⟨-3,4,3,2⟩,⟨-7,4,3,1⟩,⟨-4,4,2,3⟩,⟨8,4,2,2⟩,⟨-3,3,4,0⟩,⟨-2,3,3,1⟩,⟨1,3,3,0⟩,⟨5,3,2,2⟩,⟨-1,3,2,1⟩,⟨2,2,3,0⟩,⟨-2,2,2,1⟩,⟨1,2,2,0⟩,⟨-1,2,1,1⟩]
private def tab_b : List Term := [⟨1,8,4,4⟩,⟨-1,8,4,3⟩,⟨-1,8,3,4⟩,⟨1,8,3,3⟩,⟨-4,7,4,3⟩,⟨2,7,4,2⟩,⟨-4,7,3,4⟩,⟨8,7,3,3⟩,⟨-2,7,3,2⟩,⟨2,7,2,4⟩,⟨-2,7,2,3⟩,⟨6,6,4,2⟩,⟨-1,6,4,1⟩,⟨16,6,3,3⟩,⟨-14,6,3,2⟩,⟨1,6,3,1⟩,⟨6,6,2,4⟩,⟨-14,6,2,3⟩,⟨4,6,2,2⟩,⟨-1,6,1,4⟩,⟨1,6,1,3⟩,⟨-4,5,4,1⟩,⟨-24,5,3,2⟩,⟨8,5,3,1⟩,⟨-24,5,2,3⟩,⟨24,5,2,2⟩,⟨-2,5,2,1⟩,⟨-4,5,1,4⟩,⟨8,5,1,3⟩,⟨-2,5,1,2⟩,⟨1,4,4,0⟩,⟨16,4,3,1⟩,⟨-1,4,3,0⟩,⟨36,4,2,2⟩,⟨-14,4,2,1⟩,⟨16,4,1,3⟩,⟨-14,4,1,2⟩,⟨1,4,1,1⟩,⟨1,4,0,4⟩,⟨-1,4,0,3⟩,⟨-4,3,3,0⟩,⟨-24,3,2,1⟩,⟨2,3,2,0⟩,⟨-24,3,1,2⟩,⟨8,3,1,1⟩,⟨-4,3,0,3⟩,⟨2,3,0,2⟩,⟨6,2,2,0⟩,⟨16,2,1,1⟩,⟨-1,2,1,0⟩,⟨6,2,0,2⟩,⟨-1,2,0,1⟩,⟨-4,1,1,0⟩,⟨-4,1,0,1⟩,⟨1,0,0,0⟩]
private def tab_c : List Term := [⟨-2,9,0,9⟩,⟨9,9,0,8⟩,⟨-14,9,0,7⟩,⟨9,9,0,6⟩,⟨-2,9,0,5⟩,⟨12,8,0,8⟩,⟨-43,8,0,7⟩,⟨49,8,0,6⟩,⟨-19,8,0,5⟩,⟨1,8,0,4⟩,⟨-30,7,0,7⟩,⟨81,7,0,6⟩,⟨-62,7,0,5⟩,⟨12,7,0,4⟩,⟨40,6,0,6⟩,⟨-74,6,0,5⟩,⟨32,6,0,4⟩,⟨-2,6,0,3⟩,⟨-30,5,0,5⟩,⟨31,5,0,4⟩,⟨-4,5,0,3⟩,⟨12,4,0,4⟩,⟨-3,4,0,3⟩,⟨-1,4,0,2⟩,⟨-2,3,0,3⟩,⟨-1,3,0,2⟩]
private def tab_d : List Term := [⟨1,11,0,11⟩,⟨-5,11,0,10⟩,⟨9,11,0,9⟩,⟨-7,11,0,8⟩,⟨2,11,0,7⟩,⟨-11,10,0,10⟩,⟨45,10,0,9⟩,⟨-64,10,0,8⟩,⟨37,10,0,7⟩,⟨-7,10,0,6⟩,⟨55,9,0,9⟩,⟨-180,9,0,8⟩,⟨196,9,0,7⟩,⟨-80,9,0,6⟩,⟨9,9,0,5⟩,⟨-165,8,0,8⟩,⟨420,8,0,7⟩,⟨-336,8,0,6⟩,⟨90,8,0,5⟩,⟨-5,8,0,4⟩,⟨330,7,0,7⟩,⟨-630,7,0,6⟩,⟨350,7,0,5⟩,⟨-55,7,0,4⟩,⟨1,7,0,3⟩,⟨-462,6,0,6⟩,⟨630,6,0,5⟩,⟨-224,6,0,4⟩,⟨17,6,0,3⟩,⟨462,5,0,5⟩,⟨-420,5,0,4⟩,⟨84,5,0,3⟩,⟨-2,5,0,2⟩,⟨-330,4,0,4⟩,⟨180,4,0,3⟩,⟨-16,4,0,2⟩,⟨165,3,0,3⟩,⟨-45,3,0,2⟩,⟨1,3,0,1⟩,⟨-55,2,0,2⟩,⟨5,2,0,1⟩,⟨11,1,0,1⟩,⟨-1,0,0,0⟩]
private def tab_bb : List Term := [⟨1,4,4,0⟩,⟨-1,4,3,0⟩,⟨-4,3,3,0⟩,⟨2,3,2,0⟩,⟨6,2,2,0⟩,⟨-1,2,1,0⟩,⟨-4,1,1,0⟩,⟨1,0,0,0⟩]
private def tab_dd : List Term := [⟨1,7,0,7⟩,⟨-4,7,0,6⟩,⟨5,7,0,5⟩,⟨-2,7,0,4⟩,⟨-7,6,0,6⟩,⟨20,6,0,5⟩,⟨-16,6,0,4⟩,⟨3,6,0,3⟩,⟨21,5,0,5⟩,⟨-40,5,0,4⟩,⟨18,5,0,3⟩,⟨-1,5,0,2⟩,⟨-35,4,0,4⟩,⟨40,4,0,3⟩,⟨-8,4,0,2⟩,⟨35,3,0,3⟩,⟨-20,3,0,2⟩,⟨1,3,0,1⟩,⟨-21,2,0,2⟩,⟨4,2,0,1⟩,⟨7,1,0,1⟩,⟨-1,0,0,0⟩]
private def tab_g : List Term := [⟨1,2,2,0⟩,⟨-2,1,1,0⟩,⟨1,0,0,0⟩]
private def tab_h : List Term := [⟨-1,2,0,2⟩,⟨1,2,0,1⟩,⟨2,1,0,1⟩,⟨-1,0,0,0⟩]

private def diagonal : List Term → Poly
  | [] => []
  | z::p => join [((z.i,z.j+z.k,0),z.c)] (diagonal p)

private lemma poly_diagonal (x u v : R) (p : List Term) :
    poly x u v (diagonal p) = terms x u u p := by
  induction p <;> simp [diagonal,poly_join,poly,terms,mon,pow_add, *]; ring

private def L : Poly := diff one (times xx vv)
private def V : Poly := times vv (join L xx)

private def substP : List Term → Poly
  | [] => []
  | z::p => join (bump (z.i,0,z.k) z.c (times (powP V z.j) (powP L (5-z.j)))) (substP p)

private lemma poly_subst (x u v r : R) (p : List Term)
    (hr : (1-x*v)*r=v*(1-x*v+x)) (hp : ∀ z∈p, z.j ≤ 5) :
    poly x u v (substP p) = (1-x*v)^5 * terms x r v p := by
  have hpow (j : ℕ) (hj : j ≤ 5) :
      (v*(1-x*v+x))^j*(1-x*v)^(5-j) = (1-x*v)^5*r^j := by
    calc _ = (1-x*v)^(j+(5-j))*r^j := by rw [← hr, mul_pow,pow_add]; ring
         _ = _ := by rw [Nat.add_sub_of_le hj]
  induction p with
  | nil => simp [substP,poly,terms]
  | cons z p ih =>
    simp only [substP,poly_join,poly_bump,poly_times,poly_pow,
      L,V,poly_diff,poly_one,poly_xx,poly_vv,poly_join,mon,pow_zero,mul_one,terms,
      hpow z.j (hp z (by simp)),ih (fun k hk => hp k (by simp [hk]))]
    ring

set_option maxRecDepth 10000 in
private theorem pairD : (times (diagonal q1) (raw q1)) = (times (raw tab_g) (raw tab_b)) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem pairN : (times uu (diff (times (diagonal p1) (raw q1)) (times (raw p1) (diagonal q1)))) = (times (raw tab_g) (raw tab_a)) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem redQ1 : (raw q2) = (times (raw tab_b) (raw tab_dd)) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem redQ2 : (raw q2) = (times (raw tab_bb) (raw tab_d)) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem redP : (times (raw p2) (diff (times L uu) V)) = (times xx (diff (times (raw tab_a) (raw tab_dd)) (times (raw tab_c) (raw tab_bb)))) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem substA : (substP tab_a) = (times (raw tab_h) (raw tab_c)) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem substB : (substP tab_b) = (times (raw tab_h) (raw tab_d)) := by decide +kernel


private lemma table_le (p : List Term) (h : p.all (fun z => decide (z.j ≤ 5)) = true) :
    ∀ z∈p, z.j ≤ 5 := by simpa using h

/-- The homogeneous kernel identity at level two. All four old denominators
are retained. The only cancellation is by five powers of the root denominator. -/
theorem identity [IsDomain R] (x u v r : R) (hd : 1-x*v ≠ 0)
    (hr : (1-x*v)*r=v*(1-x*v+x)) :
    (1-x*v)*(u-r)*terms x u v p2*((terms x u u q1*terms x u v q1)*(terms x r r q1*terms x r v q1)) =
    x*terms x u v q2*(u*(terms x u u p1*terms x u v q1 - terms x u v p1*terms x u u q1)*
      (terms x r r q1*terms x r v q1) -
      r*(terms x r r p1*terms x r v q1 - terms x r v p1*terms x r r q1)*(terms x u u q1*terms x u v q1)) := by
  let A w := terms x w v tab_a
  let B w := terms x w v tab_b
  let G w := terms x w v tab_g
  let C := terms x u v tab_c
  let D := terms x u v tab_d
  let H := terms x u v tab_h
  let Bd := terms x u v tab_bb
  let Dd := terms x u v tab_dd
  have pd (w : R) : terms x w w q1*terms x w v q1=G w*B w := by
    simpa only [poly_times,poly_diagonal,poly_raw,G,B] using congrArg (poly x w v) pairD
  have pn (w : R) : w*(terms x w w p1*terms x w v q1 - terms x w v p1*terms x w w q1)=G w*A w := by
    simpa only [poly_times,poly_diagonal,poly_raw,poly_uu,poly_diff,G,A] using congrArg (poly x w v) pairN
  have hq1 : terms x u v q2 = B u*Dd := by
    simpa only [poly_times,poly_raw,B,Dd] using congrArg (poly x u v) redQ1
  have hq2 : terms x u v q2 = Bd*D := by
    simpa only [poly_times,poly_raw,Bd,D] using congrArg (poly x u v) redQ2
  have hP : terms x u v p2*((1-x*v)*u-v*(1-x*v+x))=x*(A u*Dd-C*Bd) := by
    simpa only [L,V,poly_times,poly_raw,poly_join,poly_diff,poly_one,poly_xx,poly_uu,poly_vv,A,C,Bd,Dd]
      using congrArg (poly x u v) redP
  have hA : (1-x*v)^5*A r=H*C := by
    simpa only [poly_subst x u v r tab_a hr (table_le _ (by decide)),poly_times,poly_raw,A,H,C]
      using congrArg (poly x u v) substA
  have hB : (1-x*v)^5*B r=H*D := by
    simpa only [poly_subst x u v r tab_b hr (table_le _ (by decide)),poly_times,poly_raw,B,H,D]
      using congrArg (poly x u v) substB
  have cross : D*A r=C*B r := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hd)
    linear_combination D*hA - C*hB
  rw [pn u,pn r,pd u,pd r]
  rw [← hr] at hP
  linear_combination (G u*B u*G r*B r)*hP -
    (x*G u*A u*G r*B r)*hq1 + (x*G r*A r*G u*B u)*hq2 +
    (x*G u*B u*G r*Bd)*cross
end OMA.Isoscent.Special.Kernel

namespace OMA.Isoscent
open PowerSeries
open Special (terms p1 q1 p2 q2)

theorem rational2_of_identity (check : ∀ u v : Ser,
    leading v*(u-root v)*terms X u v p2*
      (pairDen (terms X · · q1) u v*pairDen (terms X · · q1) (root v) v) =
    X*terms X u v q2*(u*pairNum (terms X · · p1) (terms X · · q1) u v*
      pairDen (terms X · · q1) (root v) v-
      root v*pairNum (terms X · · p1) (terms X · · q1) (root v) v*
      pairDen (terms X · · q1) u v)) :
    ∀ u v : Ser, terms X u v q2*F 2 u v=terms X u v p2 := by
  exact certify_succ 1 _ _ _ _ rational1_table q1_nonzero
    (fun v => compatible_terms (compatible_const X) compatible_id (compatible_const v) p2)
    (fun v => compatible_terms (compatible_const X) compatible_id (compatible_const v) q2) check

theorem root_clearing (v : Ser) : (1-X*v)*root v=v*(1-X*v+X) := by
  have eq := root_eq v
  dsimp only [leading] at eq
  linear_combination eq

end OMA.Isoscent

namespace OMA.Isoscent
open PowerSeries Special

theorem rational2_table (u v : Ser) : terms X u v q2*F 2 u v=terms X u v p2 := by
  apply rational2_of_identity _ u v
  intro a b
  have h : leading b≠0 := fun e => (zero_ne_one : (0:Ser)≠1)
    (by simpa [e] using leading_inv b)
  exact Special.Kernel.identity X a b (root b) h (root_clearing b)

end OMA.Isoscent

namespace OMA.Isoscent
open Special PowerSeries

theorem level_root_derivative (j : ℕ) (v : Ser) (p q : Polynomial Ser)
    (repr : ∀ u : Ser, q.eval u * (u*(F j u u-F j u v))=p.eval u) :
    (q.eval (root v))^2 * (leading v*F (j+1) (root v) v) =
      X*(p.derivative.eval (root v)*q.eval (root v)-p.eval (root v)*q.derivative.eval (root v)) := by
  have h := rational_divided_derivative (root v) (Polynomial.C (X:Ser)*p) q
    (compatible_mul (compatible_const (leading v)) (compatible_F_left (j+1) v)) (fun u => by
      simp only [Polynomial.eval_mul,Polynomial.eval_C]
      rw [← repr u, ← repr (root v)]
      linear_combination (q.eval u*q.eval (root v))*level_succ j u v)
  simp only [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.eval_mul,Polynomial.eval_C] at h
  linear_combination h

theorem sparse_derivative {R : Type*} [CommRing R] (x : R) (U V : Polynomial R) (l : List Term) :
    (terms (Polynomial.C x) U V l).derivative =
      terms (Polynomial.C x) U V (derivU l)*U.derivative +
      terms (Polynomial.C x) U V (derivV l)*V.derivative := by
  induction l with
  | nil => simp [terms,derivU,derivV]
  | cons z l ih =>
    simp only [terms,derivU,derivV,List.map_cons,Polynomial.derivative_add,Polynomial.derivative_mul,
      Polynomial.derivative_pow,Polynomial.derivative_intCast,Polynomial.derivative_C,ih,
      Int.cast_mul,Int.cast_natCast]
    simp
    ring

private theorem eval_sparse {R : Type*} [CommRing R] (t x : R) (U V : Polynomial R) (l : List Term) :
    (terms (Polynomial.C x) U V l).eval t=terms x (U.eval t) (V.eval t) l := by
  have h := terms_map (Polynomial.evalRingHom t) (Polynomial.C x) U V l
  change (terms (Polynomial.C x) U V l).eval t = terms ((Polynomial.C x).eval t) (U.eval t) (V.eval t) l at h
  simpa only [Polynomial.eval_C] using h

private theorem eval_sparse_derivative {R : Type*} [CommRing R] (t x : R) (U V : Polynomial R)
    (l : List Term) :
    (terms (Polynomial.C x) U V l).derivative.eval t =
      terms x (U.eval t) (V.eval t) (derivU l)*U.derivative.eval t+
      terms x (U.eval t) (V.eval t) (derivV l)*V.derivative.eval t := by
  simp only [sparse_derivative,Polynomial.eval_add,Polynomial.eval_mul,eval_sparse]

private theorem rational_path_slope (j : ℕ) (v : Ser) (p q : List Term)
    (ratio : ∀ u w, terms (X:Ser) u w q * F j u w = terms X u w p) :
    let r := root v
    let a := terms (X:Ser) r r p
    let b := terms (X:Ser) r r q
    let c := terms (X:Ser) r v p
    let d := terms (X:Ser) r v q
    let da := terms (X:Ser) r r (derivU p) + terms X r r (derivV p)
    let db := terms (X:Ser) r r (derivU q) + terms X r r (derivV q)
    let dc := terms (X:Ser) r v (derivU p)
    let dd := terms (X:Ser) r v (derivU q)
    (b*d)^2 * (leading v*F (j+1) r v) =
      X*((a*d-c*b+r*(da*d+a*dd-dc*b-c*db))*(b*d) - r*(a*d-c*b)*(db*d+b*dd)) := by
  let diag (l : List Term) := terms (Polynomial.C (X:Ser)) Polynomial.X Polynomial.X l
  let hor (l : List Term) := terms (Polynomial.C (X:Ser)) Polynomial.X (Polynomial.C v) l
  let P := Polynomial.X*(diag p*hor q-hor p*diag q)
  let Q := diag q*hor q
  have repr (t : Ser) : Q.eval t*(t*(F j t t-F j t v))=P.eval t := by
    simp only [P,Q,diag,hor,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      eval_sparse,Polynomial.eval_C]
    rw [← ratio t t,← ratio t v]
    ring
  have s := level_root_derivative j v P Q repr
  simp only [P,Q,diag,hor,Polynomial.derivative_mul,Polynomial.derivative_X,
    Polynomial.derivative_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,eval_sparse_derivative,eval_sparse,
    Polynomial.derivative_C,Polynomial.eval_zero,mul_one,mul_zero,add_zero,one_mul] at s
  dsimp only
  linear_combination s

private theorem fraction_slope {K : Type*} [Field K]
    (x s a b c d au av bu bv cu du k : K) (hx : 1-x≠0) (hb : b≠0) (hd : d≠0)
    (h : (b*d)^2*((1-x)*k) =
      x*((a*d-c*b+s*((au+av)*d+a*du-cu*b-c*(bu+bv)))*(b*d)
         - s*(a*d-c*b)*((bu+bv)*d+b*du))) :
    k=x*(1/(1-x))*(a/b-c/d+s*((au/b-(a/b)*(bu/b))+(av/b-(a/b)*(bv/b))-
                                      (cu/d-(c/d)*(du/d)))) := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hb hd)) hx)
  rw [mul_assoc,h]
  field_simp
  ring

theorem level_three_root_image (L : IsLevelTwo) :
    let x := embed (X:Ser)
    let s := S x
    embed (F 3 (root 1) 1) =
      x*s*(F2 x s s-F2 x s 1+s*(Fu x s s+Fv x s s-Fu x s 1)) := by
  have h := congrArg embed (rational_path_slope 2 1 p2 q2 L)
  simp only [map_mul,map_add,map_sub,map_pow,terms_map,embed_leading,firstRoot,map_one,mul_one] at h
  have nonzero (u v : Ser) : terms (embed (X:Ser)) (embed u) (embed v) q2 ≠ 0 := by
    rw [←terms_map]
    exact fun hz => q2_nonzero u v (embed_injective (hz.trans (map_zero embed).symm))
  have hb := nonzero (root 1) (root 1)
  have hd := nonzero (root 1) 1
  have hx := leading_mapped_ne 1
  simp only [firstRoot,map_one,mul_one] at hb hd hx
  exact fraction_slope _ _ _ _ _ _ _ _ _ _ _ _ _ hx hb hd h

end OMA.Isoscent

namespace OMA.Isoscent
open Special PowerSeries

def FourthDerivativeIdentity : Prop :=
  let x := embed X
  let s := S x
  embed (F 3 (root 1) 1) = x*s*(F2 x s s-F2 x s 1 + s*(Fu x s s+Fv x s s-Fu x s 1))

theorem four_series (L : IsLevelTwo) (der : FourthDerivativeIdentity) :
    ev (X:Ser) denominator4*(X*F 4 1 1) = ev X numerator4 := by
  let x := embed X
  let s := S x
  let t := T x
  have hss : embed (root (root 1))=t := by rw [root_image,firstRoot]; rfl
  have hs : s ≠ 0 := by
    have h := leading_mapped_ne 1
    simpa [s,x,S] using h
  have hd := congrArg embed (level_diag 2 (root 1))
  simp only [map_mul,map_sub,level_two_image L,hss,firstRoot] at hd
  change s*embed (F 3 (root 1) (root 1))=t*(F2 x t t - F2 x t s) at hd
  have hd' : embed (F 3 (root 1) (root 1))=t/s*(F2 x t t - F2 x t s) := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hs).2
    linear_combination hd
  have g := congrArg embed (level_diag 3 1)
  simp only [one_mul,map_mul,map_sub,firstRoot] at g
  dsimp only [FourthDerivativeIdentity] at der
  apply embed_injective
  simp only [map_mul,ev_map]
  rw [show embed (F 4 1 1)=_ from g, hd', der]
  simpa only [G4,mul_assoc,s,t,x] using specialize4 _ x_regular

end OMA.Isoscent

theorem OMA.solution : type_of% @OMA.S_oeis_a243230.main := by
  intro n
  apply OMA.Isoscent.convolution_of_series _ _ _ _ n
  rw [← OMA.Isoscent.integer_sequence_series OMA.S_oeis_a243230.a 4 rfl (fun _ => rfl)]
  exact OMA.Isoscent.four_series OMA.Isoscent.rational2_table (OMA.Isoscent.level_three_root_image OMA.Isoscent.rational2_table)
