import OMAStatements.S_oeis_a215570

/-! Proof of Kauers and Koutschan’s Conjecture 15 for Alois P. Heinz’s equal-content word counts. The weighted kernel yields a binomial coefficient formula. A change of variable converts the conjectured recurrence into the zero residue of an exact derivative involving Legendre polynomials. -/

/-!
# The marked basketball excursion for A215570

The prefix condition and multiplicities are those of Alois P. Heinz's
sequence, as registered by Sudharsan Rajendiran in #64589 for the conjecture of Kauers and Koutschan.
The kernel method for basketball walks follows Banderier, Krattenthaler,
Krinik, Kruchinin, Kruchinin, Nguyen and Wallner, *Explicit formulas for
enumeration of lattice paths*, Section 3. This file retains four step markers,
proves the equation for the actual nonnegative excursion, and takes the exact
diagonal with the stationary-letter binomial factor.
The last four sections specialize integral-domain Lagrange inversion and
perform the four-marker extraction to give the scalar coefficient formula.
-/


namespace Basket
open PowerSeries

variable {R : Type*} [CommRing R]

def agree (n : ℕ) (f g : PowerSeries R) := ∀ j < n, coeff j f = coeff j g

private theorem ar (n : ℕ) (f : PowerSeries R) : agree n f f := fun _ _ => rfl

private theorem aa {n : ℕ} {f g h k : PowerSeries R} (a : agree n f h) (b : agree n g k) :
    agree n (f+g) (h+k) := by
  intro j hj; simp only [map_add,a j hj,b j hj]

private theorem am {n : ℕ} {f g h k : PowerSeries R} (a : agree n f h) (b : agree n g k) :
    agree n (f*g) (h*k) := by
  intro j hj
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have e : i.1+i.2=j := by simpa using hi
  rw [a _ (by omega : i.1<n),b _ (by omega : i.2<n)]

private theorem ax {n : ℕ} {f g : PowerSeries R} (a : agree n f g) : agree (n+1) (X*f) (X*g) := by
  intro j hj
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ j => rw [mul_comm X, mul_comm X, coeff_succ_mul_X, coeff_succ_mul_X]; exact a _ (by omega)

private theorem fixed {ι : Type*} (F : (ι → PowerSeries R) → (ι → PowerSeries R))
    (hf : ∀ n u v, (∀ i, agree n (u i) (v i)) → ∀ i, agree (n+1) (F u i) (F v i)) :
    ∃ y, F y = y := by
  let u : ℕ → ι → PowerSeries R := Nat.rec 0 (fun _ x => F x)
  have near (n : ℕ) : ∀ i, agree n (u n i) (u (n+1) i) := by
    induction n with
    | zero => intro i j hj; omega
    | succ n ih => exact hf n _ _ ih
  have stable (n j : ℕ) (hj : j<n) (i : ι) : ∀ m, n ≤ m → coeff j (u n i)=coeff j (u m i) := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact ih.trans (near m i j (by omega))
  let y (i : ι) := PowerSeries.mk fun j => coeff j (u (j+1) i)
  have match' (n : ℕ) (i : ι) : agree n (y i) (u n i) := by
    intro j hj
    exact (coeff_mk ..).trans (stable (j+1) j (by omega) i n (by omega))
  refine ⟨y,funext fun i => PowerSeries.ext fun j => ?_⟩
  rw [show coeff j (y i) = coeff j (u (j+1) i) from coeff_mk ..]
  exact hf j y (u j) (match' j) i j (by omega)

private noncomputable def update (a b c d : PowerSeries R) (u : Fin 3 → PowerSeries R) : Fin 3 → PowerSeries R :=
  let E := 1+X*u 0
  ![X*(u 1*u 2+b*d*E^2),a+X*(a*u 0+b*E*u 2),c+X*(c*u 0+d*E*u 1)]

theorem factors (a b c d : PowerSeries R) :
    ∃ E P Q : PowerSeries R,
      E=1+P*Q+(X*b)*(X*d)*E^2 ∧ P=(X*a)*E+(X*b)*E*Q ∧ Q=(X*c)*E+(X*d)*E*P := by
  have uc (n : ℕ) (u v : Fin 3→PowerSeries R) (h : ∀ i, agree n (u i) (v i)) :
      ∀ i, agree (n+1) (update a b c d u i) (update a b c d v i) := by
    have e := aa (ar n 1) (am (ar n X) (h 0))
    intro i
    fin_cases i
    · exact ax (aa (am (h 1) (h 2)) (by rw [pow_two,pow_two]; exact am (ar n _) (am e e)))
    · exact aa (ar _ a) (ax (aa (am (ar n _) (h 0)) (am (am (ar n _) e) (h 2))))
    · exact aa (ar _ c) (ax (aa (am (ar n _) (h 0)) (am (am (ar n _) e) (h 1))))
  obtain ⟨u,hu⟩ := fixed (update a b c d) uc
  let E : PowerSeries R := 1+X*u 0
  refine ⟨E,X*u 1,X*u 2,?_,?_,?_⟩
  all_goals have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
  all_goals change X*(u 1*u 2+b*d*E^2)=u 0 at h0
  all_goals change a+X*(a*u 0+b*E*u 2)=u 1 at h1
  all_goals change c+X*(c*u 0+d*E*u 1)=u 2 at h2
  · change 1+X*u 0=_
    linear_combination -X*h0
  · change _=(X*a)*(1+X*u 0)+_
    linear_combination -X*h1
  · change _=(X*c)*(1+X*u 0)+_
    linear_combination -X*h2

end Basket


namespace Basket
open PowerSeries
noncomputable section

variable {R : Type*} [CommRing R]

/-- The four weights are indexed in order of steps −1,−2,+1,+2 when a walk
starts at the indicated height and ends at zero. -/
def step (a b c d : R) (f : ℤ → R) (h : ℤ) : R :=
  if h < 0 then 0 else a*f (h-1)+b*f (h-2)+c*f (h+1)+d*f (h+2)

def walk (a b c d : R) : ℕ → ℤ → R
  | 0 => fun h => if h=0 then 1 else 0
  | n+1 => step a b c d (walk a b c d n)

def visit (a b c d : R) (h : ℤ) : PowerSeries R := PowerSeries.mk fun n => walk a b c d n h
def excursion (a b c d : R) := visit a b c d 0

private def seq (P Q : PowerSeries R) : ℕ → PowerSeries R
  | 0 => 1
  | 1 => P
  | n+2 => P*seq P Q (n+1)+Q*seq P Q n

private def heightSeries (E P B : PowerSeries R) (h : ℤ) : PowerSeries R :=
  if h < 0 then 0 else E * seq P (B*E) h.toNat

private theorem kernel (A B C D E P Q : PowerSeries R)
    (he : E=1+P*Q+B*D*E^2) (hp : P=A*E+B*E*Q) (hq : Q=C*E+D*E*P)
    (h : ℤ) : heightSeries E P B h = (if h=0 then 1 else 0) +
      step A B C D (heightSeries E P B) h := by
  classical
  by_cases neg : h<0
  · simp [heightSeries,step,neg,show h≠0 by omega]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0≤h)
  cases n with
  | zero =>
    simp [heightSeries,step,seq]
    linear_combination he + P*hq
  | succ n =>
    cases n with
    | zero =>
      simp [heightSeries,step,seq]
      linear_combination P*he + hp + (P^2+B*E)*hq
    | succ n =>
      let S := seq P (B*E)
      have hi (j : ℕ) : heightSeries E P B (j:ℤ) = E*S j := by simp [heightSeries,S]
      have z0 : (((n+2:ℕ):ℤ)-1) = (n+1:ℕ) := by omega
      have z1 : (((n+2:ℕ):ℤ)-2) = (n:ℕ) := by omega
      have z2 : (((n+2:ℕ):ℤ)+1) = (n+3:ℕ) := by omega
      have z3 : (((n+2:ℕ):ℤ)+2) = (n+4:ℕ) := by omega
      change heightSeries E P B (n+2:ℕ) = (if ((n+2:ℕ):ℤ)=0 then 1 else 0) + _
      rw [if_neg (by omega),zero_add,step,if_neg (by omega),z0,z1,z2,z3]
      simp only [hi]
      have sub (j : ℕ) : S (j+2)=P*S (j+1)+(B*E)*S j := rfl
      linear_combination (S (n+2))*he + (S (n+1))*hp + (S (n+3))*hq +
        sub n - Q*(sub (n+1)) - (D*E)*(sub (n+2))

private theorem bump (x : R) (f : PowerSeries R) (n : ℕ) :
    coeff (n+1) ((X*PowerSeries.C x)*f) = x*coeff n f := by
  rw [mul_assoc,mul_comm X,coeff_succ_mul_X,coeff_C_mul]

theorem excursion_factors (a b c d : R) :
    let E := excursion a b c d
    let A := X*PowerSeries.C a
    let B := X*PowerSeries.C b
    let C := X*PowerSeries.C c
    let D := X*PowerSeries.C d
    ∃ P Q, E=1+P*Q+B*D*E^2 ∧ P=A*E+B*E*Q ∧ Q=C*E+D*E*P := by
  obtain ⟨E,P,Q,he,hp,hq⟩ := factors (PowerSeries.C a) (PowerSeries.C b) (PowerSeries.C c) (PowerSeries.C d)
  let G := heightSeries E P (X*PowerSeries.C b)
  have rec' := kernel (X*PowerSeries.C a) (X*PowerSeries.C b) (X*PowerSeries.C c) (X*PowerSeries.C d) E P Q he hp hq
  have coeffs (n : ℕ) : ∀ h : ℤ, coeff n (G h) = walk a b c d n h := by
    induction n with
    | zero =>
      intro h
      change coeff 0 (heightSeries E P (X*PowerSeries.C b) h) = _
      rw [rec' h]
      by_cases hneg : h < 0 <;> by_cases hzero : h = 0 <;>
        simp [step,hneg,hzero,walk, coeff_zero_eq_constantCoeff_apply]
    | succ n ih =>
      intro h
      change coeff (n+1) (heightSeries E P (X*PowerSeries.C b) h) = _
      rw [rec' h]
      by_cases hneg : h < 0
      · simp [step,hneg, show h≠0 by omega,walk]
      · simp only [step,if_neg hneg,map_add,bump,walk]
        change coeff (n+1) (if h=0 then (1:PowerSeries R) else 0)+
          (a*coeff n (G (h-1))+b*coeff n (G (h-2))+c*coeff n (G (h+1))+d*coeff n (G (h+2))) = _
        rw [ih,ih,ih,ih]
        split <;> simp [coeff_one]
  have same : excursion a b c d = E := by
    apply PowerSeries.ext
    intro n
    simpa only [excursion, visit,G,heightSeries,show ¬ (0:ℤ)<0 by decide,if_false,Int.toNat_zero,seq,mul_one]
      using ((coeff_mk n (fun j => walk a b c d j 0)).trans (coeffs n 0).symm : coeff n (excursion a b c d) = coeff n (G 0))
  dsimp only
  rw [same]
  exact ⟨P,Q,he,hp,hq⟩

theorem functional (a b c d : R) :
    let E := excursion a b c d
    let A := X*PowerSeries.C a
    let B := X*PowerSeries.C b
    let C := X*PowerSeries.C c
    let D := X*PowerSeries.C d
    (E-1-B*D*E^2)*(1-B*D*E^2)^2 = E^2*(A+B*E*C)*(C+D*E*A) := by
  let E := excursion a b c d
  let A := X*PowerSeries.C a
  let B := X*PowerSeries.C b
  let C := X*PowerSeries.C c
  let D := X*PowerSeries.C d
  obtain ⟨P,Q,he,hp,hq⟩ := excursion_factors a b c d
  change E=1+P*Q+B*D*E^2 at he
  change P=A*E+B*E*Q at hp
  change Q=C*E+D*E*P at hq
  change (E-1-B*D*E^2)*(1-B*D*E^2)^2=_
  have s : E-1-B*D*E^2=P*Q := by linear_combination he
  have p0 : P*(1-B*D*E^2)=E*(A+B*E*C) := by linear_combination hp + (B*E)*hq
  have q0 : Q*(1-B*D*E^2)=E*(C+D*E*A) := by linear_combination hq + (D*E)*hp
  rw [s]
  calc
    _ = (P*(1-B*D*E^2)) * (Q*(1-B*D*E^2)) := by ring
    _ = _ := by rw [p0,q0]; ring

end
end Basket


namespace Basket
open Finset OMA.S_oeis_a215570
abbrev Word (n : ℕ) := Fin n → Fin 5

def legal : {n : ℕ} → ℤ → Word n → Prop
  | 0, h, _ => h=0
  | _+1, h, w => 0≤h ∧ legal (h+(2-(w 0:ℤ))) (Fin.tail w)

theorem psum_next {n : ℕ} (w : Word (n+1)) (j : ℕ) :
    psum w (j+1)=(w 0:ℕ)+1+psum (Fin.tail w) j := by
  unfold psum
  rw [Fin.sum_univ_succ]
  simp [Fin.tail]

theorem legal_iff {n : ℕ} (w : Word n) (h : ℤ) :
    legal h w ↔ (∀ j ≤ n, (psum w j : ℤ) ≤ h + 3*j) ∧ (psum w n : ℤ)=h+3*n := by
  induction n generalizing h with
  | zero => simp [legal,psum]; omega
  | succ n ih =>
    change (0≤h ∧ legal (h+(2-(w 0:ℤ))) _) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h0,hp,he⟩
      refine ⟨?_,?_⟩
      · intro j hj
        cases j with
        | zero => simpa [psum] using h0
        | succ j =>
          have := hp j (by omega)
          rw [psum_next]; push_cast; omega
      · rw [psum_next]; push_cast; omega
    · rintro ⟨hp,he⟩
      refine ⟨by simpa [psum] using hp 0 (by omega),?_,?_⟩
      · intro j hj
        have hh := hp (j+1) (by omega)
        rw [psum_next] at hh; push_cast at hh; omega
      · rw [psum_next] at he; push_cast at he; omega

def mult {n : ℕ} (w : Word n) (j : Fin 5) := (univ.filter (fun i => w i = j)).card

theorem sum_all {n : ℕ} (w : Word n) :
    psum w n = ∑ j : Fin 5, mult w j * ((j:ℕ)+1) := by
  simp only [psum, Fin.is_lt, if_true, mult, Finset.card_filter,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [ite_mul]

theorem complete {n : ℕ} (w : Word (5*n)) (hw : ∀ j,mult w j = n) : psum w (5*n)=3*(5*n) := by
  rw [sum_all]
  simp [hw,Fin.sum_univ_succ]
  ring

noncomputable def paths {R : Type*} [CommRing R] (weights : Fin 5→R) (n : ℕ) (h : ℤ) : R := by
  classical
  exact ∑ w : Word n, if legal h w then ∏ i, weights (w i) else 0

theorem paths_zero {R : Type*} [CommRing R] (weights : Fin 5→R) (h : ℤ) :
    paths weights 0 h = if h=0 then 1 else 0 := by
  classical
  simp [paths,legal]

theorem paths_succ {R : Type*} [CommRing R] (weights : Fin 5→R) (n : ℕ) (h : ℤ) :
    paths weights (n+1) h = if h<0 then 0 else
      ∑ j : Fin 5, weights j * paths weights n (h+(2-(j:ℤ))) := by
  classical
  rw [paths, ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 5)).sum_comp, Fintype.sum_prod_type]
  by_cases hn : h<0
  · simp [legal,if_pos hn,show ¬0≤h by omega]
  · rw [if_neg hn]
    apply sum_congr rfl
    intro j _
    rw [paths, Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    change (if legal h (Fin.cons j w) then _ else _) = _
    simp only [legal, show 0≤h by omega, true_and,Fin.cons_zero,Fin.tail_cons,Fin.prod_univ_succ,
      Fin.consEquiv_apply,Fin.cons_succ, mul_ite,mul_zero]

end Basket


namespace Basket
open Finset Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

def marks (a b c d : R) : Fin 5 → R[X] := ![C d,C c,X,C a,C b]

private theorem below (ω : Fin 5→R) (n : ℕ) {h : ℤ} (hn : h<0) : paths ω n h = 0 := by
  cases n with
  | zero => simp [paths_zero,show h≠0 by omega]
  | succ n => simp [paths_succ,hn]

private theorem next (a b c d : R) (l z : ℕ) (h : ℤ) :
    (paths (marks a b c d) (l+1) h).coeff z =
      (if z=0 then 0 else (paths (marks a b c d) l h).coeff (z-1)) +
        step a b c d (fun k=> (paths (marks a b c d) l k).coeff z) h := by
  rw [paths_succ,step]
  by_cases neg : h<0
  · simp [neg,below _ _ neg]
  · rw [if_neg neg,if_neg neg]
    simp [Fin.sum_univ_succ,marks,Polynomial.coeff_add,Polynomial.coeff_C_mul]
    cases z <;> simp [Polynomial.coeff_X_mul] <;> ring

private theorem scale_step (a b c d x : R) (f : ℤ→R) (h : ℤ) :
    step a b c d (fun j=>x*f j) h=x*step a b c d f h := by
  by_cases neg : h<0 <;> simp [step,neg]; ring

theorem insert_holds (a b c d : R) (l z : ℕ) (h : ℤ) :
    (paths (marks a b c d) l h).coeff z = (l.choose z : R)*walk a b c d (l-z) h := by
  induction l generalizing h z with
  | zero =>
    rw [paths_zero]
    by_cases hzero : h=0 <;> cases z <;> simp [walk,Polynomial.coeff_one,hzero]
  | succ l ih =>
    rw [next]
    simp_rw [ih]
    rw [scale_step, ←walk]
    cases z with
    | zero => simp
    | succ k =>
      rw [if_neg (by omega),Nat.succ_sub_one,Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add,add_mul]
      by_cases hk : k<l
      · rw [show (l-(k+1)).succ = l-k by omega]
      · rw [Nat.choose_eq_zero_of_lt (show l<k+1 by omega)]; simp

end
end Basket


namespace Basket
noncomputable section
open Finset OMA.S_oeis_a215570

abbrev Four := MvPolynomial (Fin 4) ℤ
def var (i : Fin 4) : Four := MvPolynomial.X i
def weighted := marks (var 0) (var 1) (var 2) (var 3)
def expo : Fin 5 → Fin 4 →₀ ℕ := ![Finsupp.single 3 1,Finsupp.single 2 1,0,
  Finsupp.single 0 1,Finsupp.single 1 1]
def code : Fin 4 → Fin 5 := ![3,4,1,0]
def diag (n : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)

private theorem single_exp (i : Fin 5) (j : Fin 4) :
    expo i j = if i=code j then 1 else 0 := by fin_cases i <;> fin_cases j <;> norm_num [expo,code,Finsupp.single_apply] <;> decide

private theorem letter (v : Fin 5) : weighted v =
    Polynomial.monomial (if v=2 then 1 else 0) (MvPolynomial.monomial (expo v) (1:ℤ)) := by
  fin_cases v <;> rfl

private theorem prod_weights {l : ℕ} (w : Word l) : (∏ i,weighted (w i)) =
    Polynomial.monomial (mult w 2) (MvPolynomial.monomial (∑ i,expo (w i)) (1:ℤ)) := by
  classical
  have aux (s : Finset (Fin l)) : (∏ i ∈ s, weighted (w i)) =
      Polynomial.monomial (∑ i ∈ s, if w i=2 then 1 else 0)
        (MvPolynomial.monomial (∑ i ∈ s,expo (w i)) (1:ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s h ih =>
      rw [Finset.prod_insert h, ih,letter,Finset.sum_insert h,Finset.sum_insert h,
        Polynomial.monomial_mul_monomial,MvPolynomial.monomial_mul,one_mul]
  simpa only [mult,Finset.card_filter] using aux univ

private theorem balanced {l : ℕ} (w : Word l) (n : ℕ) :
    (∑ i, expo (w i))=diag n ↔ ∀ j : Fin 4, mult w (code j)=n := by
  have at_j (j : Fin 4) : (∑ i, expo (w i)) j = mult w (code j) := by
    simp only [Finsupp.finsetSum_apply,single_exp,mult,Finset.card_filter]
  constructor
  · intro h j
    rw [←at_j,h]
    rfl
  · intro h
    ext j
    rw [at_j,h]
    rfl

private theorem source_ok {n : ℕ} (w : Word (5*n)) :
    ((∀ i, mult w i = n) ∧ ∀ j ≤ 5*n, psum w j ≤ 3*j) ↔
      legal 0 w ∧ mult w 2=n ∧ (∑ i,expo (w i))=diag n := by
  rw [legal_iff,balanced]
  constructor
  · rintro ⟨hw,hp⟩
    refine ⟨⟨?_,?_⟩,hw 2, fun j=>hw (code j)⟩
    · intro j hj
      simpa using (show (psum w j : ℤ) ≤ 3*(j:ℤ) by exact_mod_cast hp j hj)
    · simpa using (show (psum w (5*n) : ℤ)=3*(5*(n:ℤ)) by exact_mod_cast complete w hw)
  · rintro ⟨⟨hp,he⟩, hz,hw⟩
    refine ⟨?_,?_⟩
    · intro j
      have cover : ∀ i : Fin 5, i=2 ∨ ∃ k, i=code k := by decide
      rcases cover j with rfl|⟨k,rfl⟩
      · exact hz
      · exact hw k
    · intro j hj
      have hh := hp j hj
      simp only [zero_add] at hh
      exact_mod_cast hh

theorem physical (n : ℕ) : (a n : ℤ) =
    MvPolynomial.coeff (diag n) ((paths weighted (5*n) 0).coeff n) := by
  classical
  rw [a,Finset.natCast_card_filter, paths,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
  apply sum_congr rfl
  intro w _
  change (if ((∀ i,mult w i=n) ∧ ∀ j ≤ 5*n,psum w j ≤ 3*j) then (1:ℤ) else 0)=_
  simp only [source_ok]
  by_cases h : legal 0 w
  · simp only [h,true_and,if_true,prod_weights,Polynomial.coeff_monomial]
    by_cases hz : mult w 2=n
    · simp [hz,MvPolynomial.coeff_monomial,eq_comm]
    · simp [hz]
  · simp [h]

theorem source_diagonal (n : ℕ) : (a n : ℤ) =
    ((5*n).choose n : ℤ) * MvPolynomial.coeff (diag n)
      (PowerSeries.coeff (4*n) (excursion (var 0) (var 1) (var 2) (var 3))) := by
  rw [physical,weighted,insert_holds,show 5*n-n=4*n by omega]
  rw [show (↑((5*n).choose n) : Four)=MvPolynomial.C ((5*n).choose n : ℤ) by simp]
  rw [MvPolynomial.coeff_C_mul]
  simp [excursion,visit]

end
end Basket


/-!
Lagrange inversion for a length-graded series with coefficients in a
characteristic-zero integral domain. Scalar predecessors include Volkopat's
A393850 and Laschos's A078623. This proof uses strong induction on the
coefficient degree, expanding test series into monomials.
-/
namespace BasketLag
open PowerSeries Finset
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
private theorem hass (E : PowerSeries R) : HasSubst (X*E) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private theorem finite_sub (E f : PowerSeries R) (n : ℕ) :
    coeff n (f.subst (X*E)) = ∑ k ∈ range (n+1), coeff k f * coeff n ((X*E)^k) := by
  rw [coeff_subst' (hass E)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j h
  simp only [Finset.mem_coe,Finset.mem_range]
  by_contra! bad
  apply h
  dsimp
  rw [mul_pow,coeff_X_pow_mul',if_neg (by omega),mul_zero]

private theorem probe (E Φ f : PowerSeries R) (n : ℕ)
    (hp : ∀ j ≤ n+1, ((n+1:ℕ):R)*coeff (n+1) ((X*E)^j)=
      (j:R)*coeff (n+1-j) (Φ^(n+1))) :
    ((n+1:ℕ):R)*coeff (n+1) (f.subst (X*E)) = coeff n (derivative R f * Φ^(n+1)) := by
  rw [finite_sub,Finset.mul_sum,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f:=fun i j=>coeff i (derivative R f)*coeff j (Φ^(n+1)))]
  rw [Finset.sum_range_succ']
  simp only [pow_zero,coeff_one,Nat.succ_ne_zero,if_false,mul_zero,add_zero]
  apply sum_congr rfl
  intro i hi
  have t := hp (i+1) (by simp only [mem_range] at hi; omega)
  rw [coeff_derivative]
  rw [← Nat.succ_sub_succ n i]
  push_cast at t ⊢
  linear_combination (coeff (i+1) f)*t

theorem power_coeff (E Φ : PowerSeries R) (he : E=Φ.subst (X*E)) (n k : ℕ) (hk : k≤n) :
    (n:R)*coeff n ((X*E)^k)=(k:R)*coeff (n-k) (Φ^n) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases zk : k=0
    · subst k
      cases n <;> simp
    by_cases eq : k=n
    · subst k
      rw [mul_pow,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
      have c0 : coeff 0 E=coeff 0 Φ := by
        conv_lhs => rw [he,finite_sub]
        simp
      simp only [coeff_zero_eq_constantCoeff_apply] at c0 ⊢
      rw [map_pow,map_pow,c0]
    obtain ⟨q, hq⟩ : ∃ q,n-k=q+1 := ⟨n-k-1,by omega⟩
    have hn : q+1+k=n := by omega
    have hpow : E^k=(Φ^k).subst (X*E) := by
      conv_lhs => rw [he]
      exact (subst_pow (hass E) Φ k).symm
    have t := probe E Φ (Φ^k) q (fun j hj => ih (q+1) (by omega) j hj)
    rw [←hpow,derivative_pow] at t
    have ex : k-1+(q+1)=n-1 := by omega
    have sub : (k:PowerSeries R)*Φ^(k-1)*derivative R Φ*Φ^(q+1) =
        C (k:R)*(Φ^(n-1)*derivative R Φ) := by
      rw [←map_natCast C,←ex,pow_add]
      ring
    rw [sub,coeff_C_mul] at t
    have d := congrArg (coeff q) (derivative_pow Φ n)
    rw [coeff_derivative] at d
    have sub' : (n:PowerSeries R)*Φ^(n-1)*derivative R Φ =
        C (n:R)*(Φ^(n-1)*derivative R Φ) := by rw [map_natCast]; ring
    rw [sub',coeff_C_mul] at d
    rw [mul_pow,coeff_X_pow_mul',if_pos hk,hq]
    apply mul_left_cancel₀ (show ((q+1:ℕ):R)≠0 by exact_mod_cast Nat.succ_ne_zero q)
    push_cast at t ⊢
    linear_combination (n:R)*t - (k:R)*d

theorem inversion (E Φ : PowerSeries R) (he : E=Φ.subst (X*E)) (n : ℕ) :
    ((n+1:ℕ):R)*coeff n E=coeff n (Φ^(n+1)) := by
  have h := power_coeff E Φ he (n+1) 1 (by omega)
  simpa only [pow_one,coeff_succ_X_mul,Nat.succ_sub_one,Nat.cast_one,one_mul] using h
end
end BasketLag


namespace Basket
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def phi (a b c d : R) : PowerSeries R :=
  let A := C a
  let B := C b
  let U := C c
  let D := C d
  let z := B*D*X^2
  1+z+X^2*(A+B*U*X)*(U+D*A*X)*((1-z).invOfUnit 1)^2

theorem phi_excursion (a b c d : R) :
    let E := excursion a b c d
    E=(phi a b c d).subst (X*E) := by
  let E := excursion a b c d
  let v := X*E
  let A := C a
  let B := C b
  let U := C c
  let D := C d
  let z := B*D*X^2
  let y := B*D*v^2
  let I := (1-z).invOfUnit 1
  have hv : HasSubst v := HasSubst.of_constantCoeff_zero' (by simp [v])
  let g := substAlgHom (R:=R) hv
  have gx : g X=v := substAlgHom_X hv
  have gc (r : R) : g (C r)=C r := by
    rw [show g (C r) = subst v (C r) by exact congrFun (coe_substAlgHom hv) _]
    exact subst_C r
  have gz : g z=y := by simp only [z,y,map_mul,map_pow,gx,B,D,gc]
  have hi : g I*(1-y)=1 := by
    have h : I*(1-z)=1 := invOfUnit_mul (1-z) 1 (by simp [z])
    have h' := congrArg g h
    rwa [map_mul,map_sub,map_one,gz] at h'
  have he := functional a b c d
  change (E-1-X*B*(X*D)*E^2)*(1-X*B*(X*D)*E^2)^2 = E^2*(X*A+X*B*E*(X*U))*(X*U+X*D*E*(X*A)) at he
  have eq : (E-1-y)*(1-y)^2=v^2*(A+B*U*v)*(U+D*A*v) := by
    dsimp only [y,v]
    linear_combination he
  change E = subst v (phi a b c d)
  rw [←coe_substAlgHom hv]
  change E = g (1+z+X^2*(A+B*U*X)*(U+D*A*X)*I^2)
  simp only [map_add,map_mul,map_pow,map_one,gz,gx,A,B,U,D,gc]
  rw [show v^2*(C a+C b*C c*v)*(C c+C d*C a*v)=_ from eq.symm,
    mul_assoc,←mul_pow,mul_comm (1-y),hi,one_pow,mul_one]
  ring

theorem source_phi (n : ℕ) : ((4*n+1:ℕ):ℤ)*(OMA.S_oeis_a215570.a n:ℤ) =
    ((5*n).choose n:ℤ) * MvPolynomial.coeff (diag n)
      (coeff (4*n) ((phi (var 0) (var 1) (var 2) (var 3))^(4*n+1))) := by
  have h := BasketLag.inversion _ _ (phi_excursion (var 0) (var 1) (var 2) (var 3)) (4*n)
  rw [←h, source_diagonal]
  rw [show (↑(4*n+1:ℕ):Four)=MvPolynomial.C (↑(4*n+1:ℕ):ℤ) by simp,
    MvPolynomial.coeff_C_mul]
  ring
end
end Basket

namespace Basket
namespace Marker
noncomputable section
open Finset PowerSeries
abbrev M := PowerSeries Four
abbrev ZS := PowerSeries ℤ
def x (i : Fin 4) : M := X*C (var i)
def mark (a b c d : ℕ) : M := x 0 ^ a *x 1 ^ b *x 2 ^ c *x 3 ^ d
def Z : M := x 1 * x 3
theorem hz : HasSubst Z := HasSubst.of_constantCoeff_zero' (by simp [Z,x])
def lift : ZS →ₐ[ℤ] M := substAlgHom hz
def D (n : ℕ) : M →+ ℤ := (MvPolynomial.lcoeff ℤ (diag n)).toAddMonoidHom.comp
  (coeff (4*n)).toAddMonoidHom
def vector (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a+Finsupp.single 1 b+Finsupp.single 2 c+Finsupp.single 3 d

theorem vec_eq {a b c d n : ℕ} : vector a b c d=diag n ↔
    a=n ∧ b=n ∧ c=n ∧ d=n := by
  have vals (i : Fin 4) : vector a b c d i = ![a,b,c,d] i := by
    fin_cases i <;> simp [vector,Fin.ext_iff]
  constructor
  · intro e
    have t (i : Fin 4) : ![a,b,c,d] i=n := (vals i).symm.trans (DFunLike.congr_fun e i)
    exact ⟨t 0,t 1,t 2,t 3⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    ext i
    rw [vals]
    fin_cases i <;> rfl

theorem mark_norm (a b c d : ℕ) : mark a b c d =
    C ((MvPolynomial.monomial (vector a b c d)) (1:ℤ)) * X^(a+b+c+d) := by
  have he : var 0 ^a *var 1^b*var 2^c*var 3^d = (MvPolynomial.monomial (vector a b c d)) (1:ℤ) := by
    simp only [var,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul,one_mul,vector]
  rw [←he]
  simp only [mark,x,mul_pow,pow_add,map_mul,map_pow]
  ring

theorem mark_d (n k a b c d : ℕ) :
    MvPolynomial.coeff (diag n) (coeff k (mark a b c d)) =
      if a=n ∧ b=n ∧ c=n ∧ d=n ∧ k=4*n then 1 else 0 := by
  rw [mark_norm,coeff_C_mul,coeff_X_pow]
  by_cases h : k=a+b+c+d
  · rw [if_pos h,mul_one,MvPolynomial.coeff_monomial]
    simp only [vec_eq]
    split_ifs <;> omega
  · rw [if_neg h,mul_zero,MvPolynomial.coeff_zero]
    split_ifs <;> omega

theorem lifted_monomial (f : ZS) (n a b c d : ℕ) :
    D n (mark a b c d*lift f) =
    if a=n ∧ c=n ∧ b=d ∧ b≤n then coeff (n-b) f else 0 := by
  have main : D n (mark a b c d*lift f) = ∑ q ∈ range (4*n+1),
      coeff q f * D n (mark a (b+q) c (d+q)) := by
    let k := 4*n
    let g := mark a b c d
    have expand (j : ℕ) (hj : j≤k) : coeff j (lift f) =
        ∑ q ∈ range (k+1), (coeff q f) • coeff j (Z^q) := by
      rw [lift,coe_substAlgHom,coeff_subst' hz]
      apply finsum_eq_sum_of_support_subset
      intro q h
      simp only [Finset.mem_coe,Finset.mem_range]
      by_contra! bad
      apply h
      change (coeff q f) • coeff j (Z^q)=0
      have blob : Z=X*(C (var 1)*x 3) := by simp only [Z,x]; ring
      rw [blob,mul_pow,coeff_X_pow_mul',if_neg (by omega),smul_zero]
    have hq (q : ℕ) : g*Z^q=mark a (b+q) c (d+q) := by
      simp only [g,mark,Z,mul_pow,pow_add]; ring
    change MvPolynomial.coeff (diag n) (coeff k (g*lift f))=_
    have conv (p : M) : coeff k (g*p) =
        ∑ t ∈ range (k+1), coeff t g * coeff (k-t) p := by
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f:=fun i j=>coeff i g*coeff j p)]
    rw [conv]
    simp_rw [expand _ (Nat.sub_le _ _),Finset.mul_sum,mul_smul_comm]
    rw [Finset.sum_comm]
    simp_rw [←Finset.smul_sum,←conv, hq, MvPolynomial.coeff_sum]
    simp only [D,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe, MvPolynomial.lcoeff_apply]
    apply sum_congr rfl
    intro q _
    exact (map_zsmul (MvPolynomial.lcoeff ℤ (diag n)).toAddMonoidHom _ _).trans (zsmul_eq_mul ..)
  rw [main]
  change (∑ q ∈ range (4*n+1), coeff q f * MvPolynomial.coeff (diag n)
    (coeff (4*n) (mark a (b+q) c (d+q))))=_
  simp_rw [mark_d]
  by_cases hh : a=n ∧ c=n ∧ b=d ∧ b≤n
  · rw [if_pos hh,Finset.sum_eq_single (n-b)]
    · simp [hh.1,hh.2.1,Nat.add_sub_of_le hh.2.2.2,←hh.2.2.1]
    · intro q hq he
      rw [if_neg (by omega)]; simp
    · intro hn
      exact (hn (mem_range.mpr (by omega))).elim
  · rw [if_neg hh]
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg (by omega)]; simp

end
end Marker
end Basket

namespace Basket
namespace Marker
noncomputable section
open PowerSeries Finset

def inverse : ZS := (1-X : ZS).invOfUnit 1
def core (N l : ℕ) : ZS := (1+X)^(N-l)*inverse^(2*l)
def base (n : ℕ) : ZS := (1+X)^(3*n+1)*inverse^(2*n)
def sqbin (n : ℕ) : ZS := ∑ j ∈ range (n+1), C ((n.choose j:ℤ)^2)*X^j

private theorem peel (n : ℕ) (u v p : M) (k : ℕ) : D n ((u+v)^k*p) =
    ∑ i ∈ range (k+1), (k.choose i:ℤ)*D n (u^i*v^(k-i)*p) := by
  rw [add_pow,Finset.sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [show u^i*v^(k-i)*(k.choose i:M)*p = (k.choose i) • (u^i*v^(k-i)*p) by
    rw [nsmul_eq_mul];ring,map_nsmul,nsmul_eq_mul]

def left : M := x 1*x 2+x 0
def right : M := x 3*x 0+x 2

private theorem contracted (n l : ℕ) (f : ZS) :
    D n (left^l*(right^l*lift f)) =
    if l=n then ∑ i ∈ range (n+1), (n.choose i:ℤ)^2*coeff (n-i) f else 0 := by
  rw [left,peel]
  have inside (i : ℕ) (hi : i∈range (l+1)) :
      D n ((x 1*x 2)^i*x 0^(l-i)*(right^l*lift f)) =
        if l=n then (n.choose i:ℤ)*coeff (n-i) f else 0 := by
    let p := (x 1*x 2)^i*x 0^(l-i)*lift f
    rw [show (x 1*x 2)^i*x 0^(l-i)*(right^l*lift f)=right^l*p by dsimp [p]; ring,right,peel]
    have each (j : ℕ) (hj : j∈range (l+1)) : D n ((x 3*x 0)^j*x 2^(l-j)*p) =
        if l=n ∧ j=i then coeff (n-i) f else 0 := by
      rw [show (x 3*x 0)^j*x 2^(l-j)*p=mark (l-i+j) i (l-j+i) j*lift f by
        simp only [p,mark,pow_add,mul_pow]; ring,lifted_monomial]
      simp only [mem_range] at hi hj
      have e : (l-i+j=n ∧ l-j+i=n ∧ i=j ∧ i≤n) ↔ l=n ∧ j=i := by omega
      simp only [e]
    by_cases h : l=n
    · subst l
      rw [if_pos rfl,Finset.sum_eq_single i,each i hi,if_pos ⟨rfl,rfl⟩]
      · intro j hj ne
        rw [each j hj,if_neg (by simp [ne]),mul_zero]
      · exact fun hn => (hn hi).elim
    · rw [if_neg h]
      apply sum_eq_zero
      intro j hj
      rw [each j hj,if_neg (by simp [h]),mul_zero]
  by_cases h : l=n
  · subst l
    rw [if_pos rfl]
    apply sum_congr rfl
    intro i hi
    rw [inside i hi,if_pos rfl];ring
  · rw [if_neg h]
    apply sum_eq_zero
    intro i hi
    rw [inside i hi,if_neg h,mul_zero]

private theorem X_lift : lift X=Z := substAlgHom_X hz

private theorem decomposition : phi (var 0) (var 1) (var 2) (var 3) =
    left*right*lift inverse^2 + (1+Z) := by
  have hi : (1-Z)*lift inverse=1 := by
    have h : (1-X)*inverse=1 := mul_invOfUnit (1-X) 1 (by simp)
    have h' := congrArg lift h
    rwa [map_mul,map_sub,map_one,X_lift] at h'
  have zt : C (var 1)*C (var 3)*X^2 = Z := by simp only [Z,x];ring
  rw [phi]
  rw [zt]
  have hi' : (1-Z)*(1-Z).invOfUnit 1=1 := mul_invOfUnit _ 1 (by simp [Z,x])
  have eq : (1-Z).invOfUnit 1=lift inverse := by
    linear_combination (lift inverse)*hi'-((1-Z).invOfUnit 1)*hi
  rw [eq]
  dsimp only [left,right,x]
  ring

private theorem total (n : ℕ) : D n ((phi (var 0) (var 1) (var 2) (var 3))^(4*n+1)) =
    ((4*n+1).choose n:ℤ)*(∑ i ∈ range (n+1),(n.choose i:ℤ)^2*coeff (n-i) (base n)) := by
  let N := 4*n+1
  change D n ((phi _ _ _ _) ^ N)=_
  rw [decomposition,←mul_one ((left*right*lift inverse^2+(1+Z))^N),peel]
  have each (l : ℕ) : D n ((left*right*lift inverse^2)^l*(1+Z)^(N-l)*1) =
      if l=n then ∑ i ∈ range (n+1),(n.choose i:ℤ)^2*coeff (n-i) (base n) else 0 := by
    rw [show (left*right*lift inverse^2)^l*(1+Z)^(N-l)*1 =
        left^l*(right^l*lift (core N l)) by
      simp only [core,map_mul,map_pow,map_add,map_one,X_lift,mul_pow,pow_mul,mul_one];ring,
      contracted]
    by_cases h : l=n
    · subst l
      rw [if_pos rfl,if_pos rfl,core,base, show N-n=3*n+1 by dsimp [N];omega]
    · rw [if_neg h,if_neg h]
  rw [sum_eq_single n,each n,if_pos rfl]
  · intro j _ hn
    rw [each j,if_neg hn,mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (by dsimp [N];omega))).elim

theorem scalar_formula (n : ℕ) :
    ((4*n+1:ℕ):ℤ)*(OMA.S_oeis_a215570.a n:ℤ) =
      ((5*n).choose n:ℤ)*((4*n+1).choose n:ℤ)*coeff n (sqbin n * base n) := by
  have t := source_phi n
  change _ = _ * D n _ at t
  rw [t]
  change _ * D n ((phi (var 0) (var 1) (var 2) (var 3))^(4*n+1))=_
  rw [total,mul_assoc]
  congr 2
  rw [sqbin,Finset.sum_mul,map_sum]
  apply sum_congr rfl
  intro i hi
  simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul',if_pos (show i≤n by simpa using hi)]
end
end Marker
end Basket

namespace Basket
open Finset PowerSeries
open Marker
noncomputable section
theorem scalar_rational (n : ℕ) :
    (4*(n:ℚ)+1)*(OMA.S_oeis_a215570.a n:ℚ) =
      ((5*n).choose n:ℚ)*((4*n+1).choose n:ℚ)*
      coeff n (((1+X)^(3*n+1)*((1-X)⁻¹)^(2*n))*
        ∑ j ∈ range (n+1), (C ((n.choose j:ℚ)^2)*X^j : PowerSeries ℚ)) := by
  let F := PowerSeries.map (Int.castRingHom ℚ)
  have fi : F inverse=(1-X)⁻¹ := by
    have h : inverse*(1-X)=1 := invOfUnit_mul (1-X) 1 (by simp)
    have h' := congrArg F h
    rw [map_mul,map_sub,map_one] at h'
    have fx : F X=X := map_X _
    rw [fx] at h'
    have e : (1-X : PowerSeries ℚ)*(1-X)⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simp)
    linear_combination ((1-X)⁻¹)*h'-(F inverse)*e
  have hs := congrArg (Int.castRingHom ℚ) (scalar_formula n)
  rw [map_mul,map_mul,map_mul] at hs
  simp only [map_natCast] at hs
  rw [←coeff_map] at hs
  change _=_*coeff n (F (sqbin n*base n)) at hs
  have fx : F X=X := map_X _
  have fc (z : ℤ) : F (C z)=C (z:ℚ) := map_C _ _
  have hb : F (base n)=(1+X)^(3*n+1)*((1-X)⁻¹)^(2*n) := by
    simp only [base,map_mul F,map_pow F,map_add F,map_one F,fx,fi]
  have hq : F (sqbin n) = ∑ j ∈ range (n+1), (C ((n.choose j:ℚ)^2)*X^j : PowerSeries ℚ) := by
    simp only [sqbin,map_sum F,map_mul F,map_pow F,fx,fc,Int.cast_pow,Int.cast_natCast]
  rw [map_mul F,hb,hq,mul_comm (∑ _ ∈ _,_)] at hs
  push_cast at hs
  simpa only [map_pow] using hs
end
end Basket

namespace Basketball
noncomputable section
open PowerSeries
abbrev Series := PowerSeries ℚ
abbrev der := PowerSeries.derivative ℚ

theorem residue_zero (n : ℕ) (g : Series) :
    coeff n (X * der g - C (n:ℚ) * g) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [map_sub,coeff_succ_X_mul,PowerSeries.coeff_derivative,coeff_C_mul]
    push_cast
    ring

theorem primitive (n : ℕ) (x h A B U V : Series)
    (hx : x = 1 + X) (inv : (x+1)*h=1) (dh : der h = -h^2)
    (u' : (x^2-1)*der U = n*(x*U-V))
    (v' : (x^2-1)*der V = n*(U-x*V)) :
    let D := x^2-1
    let J := (3*(n:Series)+2)*D-x*(x-1)-2*(n+3)*x^2
    let T := (x*D*der A+J*A+n*x*(x*A+B))*U +
             (x*D*der B+J*B-n*x*(A+x*B))*V
    coeff (n+3) (x^(3*n+1)*h^(n+5)*T) = 0 := by
  dsimp only
  let G := x^(3*n+2)*h^(n+4)*(A*U+B*V)
  have dx : der x = 1 := by simp [hx,der,PowerSeries.derivative_X]
  have z : (X : Series) = x-1 := by rw [hx];ring
  have hu : (x^2-1)*der U - n*(x*U-V)=0 := sub_eq_zero.mpr u'
  have hv : (x^2-1)*der V - n*(U-x*V)=0 := sub_eq_zero.mpr v'
  let Q := x^2-1
  let J := (3*(n:Series)+2)*Q-x*(x-1)-2*(n+3)*x^2
  let T := (x*Q*der A+J*A+n*x*(x*A+B))*U +
             (x*Q*der B+J*B-n*x*(A+x*B))*V
  change coeff (n+3) (x^(3*n+1)*h^(n+5)*T)=0
  have hrep : (x+1)*h^2=h := by rw [pow_two,←mul_assoc,inv,one_mul]
  have core : (x-1)*(((3*(n:Series)+2)*h-(n+4)*x*h^2)*(A*U+B*V) +
      x*h*(der A*U+A*der U+der B*V+B*der V))-(n+3)*x*h*(A*U+B*V)=h^2*T := by
    dsimp [T,J,Q]
    linear_combination
      ((x-1)*((3*(n:Series)+2)*(A*U+B*V)+x*(der A*U+A*der U+der B*V+B*der V))-
        (n+3)*x*(A*U+B*V))*hrep.symm + h^2*x*A*hu + h^2*x*B*hv
  have eqn : X*der G-C ((n+3:ℕ):ℚ)*G=x^(3*n+1)*h^(n+5)*T := by
    dsimp only [G]
    simp only [Derivation.leibniz,Derivation.leibniz_pow,map_add,dx,dh]
    push_cast
    simp only [map_add,map_natCast,map_ofNat]
    rw [z]
    simp only [show 3*n+2=3*n+1+1 by omega, show n+4=n+3+1 by omega,
      show n+5=n+3+2 by omega, pow_add, pow_one]
    linear_combination x^(3*n+1)*h^(n+3)*core
  rw [←eqn]
  exact residue_zero _ G
end
end Basketball

namespace Basketball
noncomputable section
open PowerSeries
def ca {R : Type*} [CommRing R] (N x : R) : R :=
  (-18 * (N + 1)^2 * (N + 2) * (3 * N + 4) * (3 * N + 5) * (3 * N + 7) * (65 * N^3 + 593 * N^2 + 1772 * N + 1740)) * x^0 + (-6 * (N + 1) * (N + 2) * (3 * N + 4) * (3 * N + 5) * (3 * N + 7) * (65 * N^3 + 593 * N^2 + 1772 * N + 1740)) * x^1 + (12 * (N + 1)^2 * (N + 2) * (3 * N + 5) * (3 * N + 7) * (11 * N + 16) * (65 * N^3 + 593 * N^2 + 1772 * N + 1740)) * x^2 + (12 * (N + 1) * (N + 2) * (3 * N + 7) * (9 * N^2 + 29 * N + 24) * (65 * N^3 + 593 * N^2 + 1772 * N + 1740)) * x^3 + (-2 * (3 * N + 7) * (28795 * N^8 + 479994 * N^7 + 3400850 * N^6 + 13358356 * N^5 + 31739439 * N^4 + 46529330 * N^3 + 40838076 * N^2 + 19406520 * N + 3745440)) * x^4 + (-40690 * N^8 - 715848 * N^7 - 5375384 * N^6 - 22469092 * N^5 - 57057726 * N^4 - 89852516 * N^3 - 85289400 * N^2 - 44278704 * N - 9495360) * x^5 + (196820 * N^9 + 3810864 * N^8 + 32074912 * N^7 + 153796280 * N^6 + 461961276 * N^5 + 898579480 * N^4 + 1126577424 * N^3 + 871512576 * N^2 + 372944448 * N + 65767680) * x^6 + (16 * (N + 3) * (2080 * N^7 + 31391 * N^6 + 195162 * N^5 + 645203 * N^4 + 1218034 * N^3 + 1301766 * N^2 + 717844 * N + 152240)) * x^7 + (-32 * (N + 3) * (2990 * N^8 + 50938 * N^7 + 368106 * N^6 + 1470479 * N^5 + 3540464 * N^4 + 5236877 * N^3 + 4612770 * N^2 + 2183188 * N + 414128)) * x^8 + (-32 * (N + 3) * (N + 4)^2 * (2 * N + 1) * (2 * N + 3) * (65 * N^3 + 398 * N^2 + 781 * N + 496)) * x^9 + (64 * (N + 2) * (N + 3) * (N + 4)^2 * (2 * N + 1) * (2 * N + 3) * (65 * N^3 + 398 * N^2 + 781 * N + 496)) * x^10

def cb {R : Type*} [CommRing R] (N x : R) : R :=
  (6 * N * (N + 1) * (N + 2) * (3 * N + 4) * (3 * N + 5) * (3 * N + 7) * (65 * N^3 + 593 * N^2 + 1772 * N + 1740)) * x^1 + (12 * N * (N + 1) * (N + 2) * (3 * N + 5) * (3 * N + 7) * (65 * N^3 + 593 * N^2 + 1772 * N + 1740)) * x^2 + (12 * N * (N + 2) * (3 * N + 7) * (1300 * N^6 + 19075 * N^5 + 114019 * N^4 + 355257 * N^3 + 608245 * N^2 + 542348 * N + 196716)) * x^3 + (4 * N * (N + 2) * (3 * N + 7) * (715 * N^5 + 9253 * N^4 + 46689 * N^3 + 114739 * N^2 + 137416 * N + 64428)) * x^4 + (-2 * N * (43745 * N^8 + 826074 * N^7 + 6732824 * N^6 + 30943790 * N^5 + 87728183 * N^4 + 157120520 * N^3 + 173609616 * N^2 + 108206336 * N + 29126352)) * x^5 + (-48 * N * (N + 3)^2 * (325 * N^5 + 3745 * N^4 + 16630 * N^3 + 35698 * N^2 + 37220 * N + 15152)) * x^6 + (32 * N * (N + 3) * (1430 * N^7 + 23576 * N^6 + 163263 * N^5 + 615756 * N^4 + 1366581 * N^3 + 1785786 * N^2 + 1273204 * N + 382384)) * x^7 + (32 * N * (N + 3) * (N + 4)^2 * (2 * N + 3) * (65 * N^3 + 398 * N^2 + 781 * N + 496)) * x^8 + (-64 * N * (N + 2) * (N + 3) * (N + 4)^2 * (2 * N + 3) * (65 * N^3 + 398 * N^2 + 781 * N + 496)) * x^9

def r0 {R : Type*} [CommRing R] (N x : R) : R :=
  (12 * (N + 2)^2 * (3 * N + 5) * (3 * N + 7) * (2015 * N^5 + 24428 * N^4 + 114387 * N^3 + 258294 * N^2 + 281088 * N + 118368)) * x^3 + (-24 * (N + 2)^2 * (3 * N + 5) * (3 * N + 7) * (2015 * N^5 + 24428 * N^4 + 114387 * N^3 + 258294 * N^2 + 281088 * N + 118368)) * x^5 + (4 * (N + 2) * (83525 * N^8 + 1557410 * N^7 + 12529944 * N^6 + 56837954 * N^5 + 159050327 * N^4 + 281224236 * N^3 + 306900396 * N^2 + 189042768 * N + 50336640)) * x^7 + (-64 * (N + 2) * (N + 3) * (1885 * N^7 + 31432 * N^6 + 220509 * N^5 + 843887 * N^4 + 1903259 * N^3 + 2530659 * N^2 + 1837705 * N + 562564)) * x^9 + (64 * (N + 2) * (N + 3) * (N + 4)^2 * (2 * N + 3) * (2 * N + 5) * (65 * N^3 + 398 * N^2 + 781 * N + 496)) * x^11

def r1 {R : Type*} [CommRing R] (N x : R) : R :=
  (64 * (N + 1) * (N + 2) * (N + 3)^2 * (910 * N^5 + 11032 * N^4 + 52047 * N^3 + 119686 * N^2 + 134365 * N + 58980)) * x^6 + (-64 * (N + 1) * (N + 2) * (N + 3)^2 * (910 * N^5 + 11032 * N^4 + 52047 * N^3 + 119686 * N^2 + 134365 * N + 58980)) * x^8 + (64 * (N + 1) * (N + 2) * (N + 3) * (N + 4)^2 * (2 * N + 5) * (65 * N^3 + 398 * N^2 + 781 * N + 496)) * x^10

def r2 {R : Type*} [CommRing R] (N x : R) : R :=
  (64 * (N + 1) * (N + 2)^2 * (N + 3) * (N + 4)^2 * (65 * N^3 + 398 * N^2 + 781 * N + 496)) * x^9

def w0 {R : Type*} [CommRing R] (N : R) : R := -18 * (N + 1)^2 * (N + 2) * (3 * N + 2) * (3 * N + 4) * (3 * N + 5) * (3 * N + 7) * (65 * N^3 + 593 * N^2 + 1772 * N + 1740)
def w1 {R : Type*} [CommRing R] (N : R) : R := 12 * (N + 1) * (N + 2)^2 * (3 * N + 5) * (3 * N + 7) * (2015 * N^5 + 24428 * N^4 + 114387 * N^3 + 258294 * N^2 + 281088 * N + 118368)
def w2 {R : Type*} [CommRing R] (N : R) : R := -64 * (N + 1) * (N + 2)^2 * (N + 3)^2 * (910 * N^5 + 11032 * N^4 + 52047 * N^3 + 119686 * N^2 + 134365 * N + 58980)
def w3 {R : Type*} [CommRing R] (N : R) : R := 64 * (N + 1) * (N + 2)^2 * (N + 3)^2 * (N + 4)^2 * (65 * N^3 + 398 * N^2 + 781 * N + 496)
def clear {R : Type*} [CommRing R] (N : R) : R := 9 * (N + 1) * (3 * N + 2) * (3 * N + 4) * (3 * N + 5) * (3 * N + 7)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem polynomial_identity (n : ℕ) (x U V u1 u2 u3 : Series) (dx : der x=1)
    (h1 : (n+1:Series)*u1=(2*n+1)*x*U-n*V)
    (h2 : (n+2:Series)*u2=(2*n+3)*x*u1-(n+1)*U)
    (h3 : (n+3:Series)*u3=(2*n+5)*x*u2-(n+2)*u1) :
    let D := x^2-1
    let J := (3*(n:Series)+2)*D-x*(x-1)-2*(n+3)*x^2
    let A := ca (n:Series) x
    let B := cb (n:Series) x
    w0 (n:Series)*D^3*U + w1 (n:Series)*x^3*D^2*u1 +
      w2 (n:Series)*x^6*D*u2 + w3 (n:Series)*x^9*u3 =
    (x*D*der A+J*A+n*x*(x*A+B))*U +
      (x*D*der B+J*B-n*x*(A+x*B))*V := by
  dsimp only
  have dunit : der 1=0 := PowerSeries.derivative_one
  have dnum (i : ℕ) [i.AtLeastTwo] : der (ofNat(i) : Series)=0 := Derivation.map_natCast ..
  simp only [ca,cb,w0,w1,w2,w3,Derivation.leibniz,Derivation.leibniz_pow,map_add,
    map_sub,map_neg,dx,Derivation.map_natCast,dnum, dunit, smul_eq_mul, nsmul_eq_mul, zero_mul,mul_zero,
    add_zero,zero_add]
  linear_combination (norm := (dsimp [r0,r1,r2]; ring))
    r0 (n:Series) x*h1 + r1 (n:Series) x*h2 + r2 (n:Series) x*h3

end
end Basketball

namespace Basketball
noncomputable section
open PowerSeries

def moment (x h : Series) (L : ℕ → Series) (n : ℕ) : ℚ :=
  coeff n (x^(3*n+1)*h^(n+2)*L n)

theorem shift (x h : Series) (hx : x=1+X) (hi : (x+1)*h=1)
    (L : ℕ → Series) (n i j : ℕ) (c : ℚ) :
    coeff (n+i+j)
      (x^(3*n+1)*h^(n+i+j+2)*(C c*x^(3*i)*(x^2-1)^j*L (n+i)))=
      c*moment x h L (n+i) := by
  have dd : h*(x^2-1)=X := by
    calc
      _=((x+1)*h)*(x-1) := by ring
      _=X := by rw [hi,one_mul,hx];ring
  have form : x^(3*n+1)*h^(n+i+j+2)*(C c*x^(3*i)*(x^2-1)^j*L (n+i))=
      C c*(X^j*(x^(3*(n+i)+1)*h^(n+i+2)*L (n+i))) := by
    rw [←dd,mul_pow,show n+i+j+2=(n+i+2)+j by omega,
      show 3*(n+i)+1=(3*n+1)+3*i by omega]
    simp only [pow_add]
    ring
  rw [form,coeff_C_mul,coeff_X_pow_mul,moment]

theorem moment_rec (x h : Series) (L : ℕ → Series) (hx : x=1+X)
    (hi : (x+1)*h=1) (dh : der h = -h^2) (n : ℕ) (V : Series)
    (hU : (x^2-1)*der (L n) = n*(x*L n-V))
    (hV : (x^2-1)*der V = n*(L n-x*V))
    (h1 : (n+1:Series)*L (n+1)=(2*n+1)*x*L n-n*V)
    (h2 : (n+2:Series)*L (n+2)=(2*n+3)*x*L (n+1)-(n+1)*L n)
    (h3 : (n+3:Series)*L (n+3)=(2*n+5)*x*L (n+2)-(n+2)*L (n+1)) :
    w0 (n:ℚ)*moment x h L n + w1 (n:ℚ)*moment x h L (n+1) +
    w2 (n:ℚ)*moment x h L (n+2) + w3 (n:ℚ)*moment x h L (n+3) = 0 := by
  have dx : der x=1 := by simp [hx,der,PowerSeries.derivative_X]
  have poly := polynomial_identity n x (L n) V _ _ _ dx h1 h2 h3
  have z := primitive n x h (ca (n:Series) x) (cb (n:Series) x) (L n) V hx hi dh hU hV
  dsimp only at poly z
  rw [←poly] at z
  let K := x^(3*n+1)*h^(n+5)
  let D := x^2-1
  change coeff (n+3) (K*(_+_+_+_))=0 at z
  simp only [mul_add,map_add] at z
  have q0 := shift x h hx hi L n 0 3 (w0 (n:ℚ))
  have q1 := shift x h hx hi L n 1 2 (w1 (n:ℚ))
  have q2 := shift x h hx hi L n 2 1 (w2 (n:ℚ))
  have q3 := shift x h hx hi L n 3 0 (w3 (n:ℚ))
  simp only [Nat.reduceMul,Nat.mul_zero,Nat.add_zero,Nat.mul_one, pow_zero, pow_one,
    Nat.add_assoc,Nat.reduceAdd,mul_one] at q0 q1 q2 q3
  have v0 : C (w0 (n:ℚ))=w0 (n:Series) := by simp only [w0,map_mul,map_neg,map_natCast,map_ofNat,map_one,map_pow,map_add]
  have v1 : C (w1 (n:ℚ))=w1 (n:Series) := by simp only [w1,map_mul,map_neg,map_natCast,map_ofNat,map_one,map_pow,map_add]
  have v2 : C (w2 (n:ℚ))=w2 (n:Series) := by simp only [w2,map_mul,map_neg,map_natCast,map_ofNat,map_one,map_pow,map_add]
  have v3 : C (w3 (n:ℚ))=w3 (n:Series) := by simp only [w3,map_mul,map_neg,map_natCast,map_ofNat,map_one,map_pow,map_add]
  rw [v0] at q0
  rw [v1] at q1
  rw [v2] at q2
  rw [v3] at q3
  exact q0 ▸ q1 ▸ q2 ▸ q3 ▸ z
end
end Basketball

namespace Basketball
noncomputable section
open PowerSeries

theorem mobius (h : Series) (hi : (2+X)*h=1) (f : Series) (n : ℕ) :
    coeff n (2*(2+X)^n*h*(f.subst (X*h)))=coeff n f := by
  have ok : HasSubst (X*h) := HasSubst.of_constantCoeff_zero' (by simp)
  induction n generalizing f with
  | zero =>
    have h0 := congrArg constantCoeff hi
    simp at h0
    nth_rw 1 [eq_X_mul_shift_add_const f]
    rw [subst_add ok,subst_mul ok,subst_X ok,subst_C]
    change coeff 0 (_*(_+C _))=_
    simpa [coeff_zero_eq_constantCoeff,mul_assoc] using
      congrArg (fun q : ℚ => q*constantCoeff f) h0
  | succ n ih =>
    let g := mk fun k => coeff (k+1) f
    have fs : f = X*g+C (constantCoeff f) := eq_X_mul_shift_add_const f
    conv_lhs => rw [fs,subst_add ok,subst_mul ok,subst_X ok,subst_C]
    change coeff (n+1) (2*(2+X)^(n+1)*h*(X*h*(g.subst (X*h))+C (constantCoeff f)))=_
    have form : 2*(2+X)^(n+1)*h*(X*h*(g.subst (X*h))+C (constantCoeff f))=
        X*(2*(2+X)^n*h*(g.subst (X*h)))+C (2*constantCoeff f)*(2+X)^n := by
      rw [pow_succ,show 2*((2+X)^n*(2+X))*h=2*(2+X)^n*((2+X)*h) by ring,hi,mul_one]
      simp only [map_mul,map_ofNat];ring
    rw [form,map_add,coeff_succ_X_mul,ih,coeff_C_mul]
    have small : coeff (n+1) ((2+X : Series)^n)=0 := by
      let p : Polynomial ℚ := (Polynomial.C 2+Polynomial.X)^n
      have coe : (p : Series) = (2+X)^n := by
        simp only [p, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, map_ofNat]
        have castTwo : ((2 : Polynomial ℚ) : Series) = 2 := map_ofNat Polynomial.coeToPowerSeries.ringHom 2
        rw [castTwo]
      rw [←coe,Polynomial.coeff_coe]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have bd : p.natDegree ≤ n := by
        dsimp [p]
        apply (Polynomial.natDegree_pow_le).trans
        simpa using Nat.mul_le_mul_right n
          (show (Polynomial.C (2:ℚ)+Polynomial.X).natDegree ≤ 1 by compute_degree)
      omega
    simp [small,g]

end
end Basketball

namespace Basketball
open PowerSeries
noncomputable section
def mass (n : ℕ) : ℚ :=
  4^(n+1)*(Nat.factorial (5*n):ℚ)/((Nat.factorial n:ℚ)^2*Nat.factorial (3*n+1))
def ratio (N : ℚ) : ℚ := 20*(5*N+1)*(5*N+2)*(5*N+3)*(5*N+4) /
  (3*(N+1)^2*(3*N+2)*(3*N+4))

theorem mass_step (n : ℕ) : mass (n+1) = mass n * ratio n := by
  unfold mass ratio
  rw [show 5*(n+1)=5*n+5 by omega,show 3*(n+1)+1=3*n+1+3 by omega]
  rw [Nat.factorial_succ (5*n+4),Nat.factorial_succ (5*n+3),Nat.factorial_succ (5*n+2),
    Nat.factorial_succ (5*n+1),Nat.factorial_succ (5*n),Nat.factorial_succ (3*n+1+2),
    Nat.factorial_succ (3*n+1+1),Nat.factorial_succ (3*n+1),Nat.factorial_succ n,pow_succ]
  push_cast
  have a : (Nat.factorial n:ℚ) ≠ 0 := by positivity
  have b : (Nat.factorial (3*n+1):ℚ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem source_of_moments (x h : Series) (L : ℕ→Series)
    (source : ∀ n, (OMA.S_oeis_a215570.a n:ℚ)=mass n*moment x h L n)
    (moments : ∀ n : ℕ, w0 (n:ℚ)*moment x h L n + w1 (n:ℚ)*moment x h L (n+1) +
      w2 (n:ℚ)*moment x h L (n+2) + w3 (n:ℚ)*moment x h L (n+3)=0) :
    type_of% @OMA.S_oeis_a215570.main := by
  intro n
  apply (Int.cast_injective (α:=ℚ))
  push_cast
  simp only [source]
  rw [show mass (n+3) = mass (n+2)*ratio (n+2) by simpa using mass_step (n+2),
      show mass (n+2) = mass (n+1)*ratio (n+1) by simpa using mass_step (n+1),
      show mass (n+1) = mass n*ratio n by exact mass_step n]
  have ht := moments n
  unfold w0 w1 w2 w3 at ht
  unfold ratio
  let N : ℚ := n
  let den := 9*(N+1)^2*(N+2)*(3*N+2)*(3*N+4)*(3*N+5)*(3*N+7)
  let num := 125*(5*N+1)*(5*N+2)*(5*N+3)*(5*N+4)*(5*N+6)*(5*N+7)*(5*N+8)*(5*N+9)*
    (5*N+11)*(5*N+12)*(5*N+13)*(5*N+14)
  have nz : den ≠ 0 := by dsimp [den,N]; positivity
  apply (mul_right_injective₀ nz)
  simp only [mul_zero]
  dsimp [den,N]
  linear_combination (norm := (field_simp <;> ring)) num*mass n*ht

end
end Basketball

namespace Basketball
noncomputable section
open PowerSeries Finset

def invTwoPlus : Series := (2+X : Series)⁻¹
def eulerPole : Series := (1-X : Series)⁻¹
def xplus : Series := 1+X
def half : Series := C (1/2:ℚ)
def binSum (n : ℕ) : Series :=
  ∑ j ∈ range (n+1), C ((n.choose j:ℚ)^2)*X^j
def scalarSeries (n : ℕ) : Series :=
  (1+X)^(3*n+1)*eulerPole^(2*n)*binSum n

theorem invTwoPlus_eq : (2+X)*invTwoPlus=1 :=
  PowerSeries.mul_inv_cancel _ (by simp only [map_add,map_ofNat,constantCoeff_X,add_zero];norm_num)
theorem half_eq : 2*half = 1 := by
  rw [half,←map_ofNat C,←map_mul];norm_num

theorem scalar_residue (n : ℕ) (L : ℕ→Series)
    (basis : L n = ∑ j∈range (n+1), C ((n.choose j:ℚ)^2)*(X*half)^j*
      (1+X*half)^(n-j)) :
    coeff n (scalarSeries n)=4^(n+1)*moment xplus invTwoPlus L n := by
  let h := invTwoPlus
  let q : Series := 2+X
  let x := xplus
  let b : Series := X*h
  have hq : q*h=1 := invTwoPlus_eq
  have hh := half_eq
  have subok : HasSubst b := HasSubst.of_constantCoeff_zero' (by simp [b])
  let S : Series →ₐ[ℚ] Series := PowerSeries.substAlgHom subok
  have act (f : Series) : S f = f.subst b := congrFun (coe_substAlgHom subok) f
  have sX : S X=b := (act X).trans (subst_X subok)
  have sconst (c:ℚ) : S (C c) = C c := (act (C c)).trans (subst_C _)
  have Xf : (2*h)*(X*half)=b := by dsimp [b]; linear_combination X*h*hh
  have qf : (2*h)*(1+X*half)=1 := by
    calc
      _ = (2+X)*h := by linear_combination X*h*hh
      _ = 1 := hq
  have subB : (2*h)^n*L n=S (binSum n) := by
    rw [basis,Finset.mul_sum,binSum,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have le : j≤n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    conv_lhs => lhs;rw [show n=j+(n-j) by omega,pow_add]
    simp only [map_mul,map_pow,sX,sconst]
    calc
      _ = C ((n.choose j:ℚ)^2)*((2*h)*(X*half))^j*((2*h)*(1+X*half))^(n-j) := by
        simp only [mul_pow,map_pow];ring
      _ = _ := by rw [Xf,qf,one_pow,mul_one,map_pow]
  have pos : S (1+X)=2*x*h := by
    rw [map_add,map_one,sX]
    dsimp [x,xplus,b]
    linear_combination -hq
  have neg : S (1-X) = 2*h := by
    rw [map_sub,map_one,sX]
    dsimp [b]
    linear_combination -hq
  have prod : (1-X)*eulerPole=1 := PowerSeries.mul_inv_cancel _ (by simp)
  have subPole : S eulerPole=q*half := by
    have f := congrArg S prod
    rw [map_mul,map_one,neg] at f
    calc
      S eulerPole = (q*half)*((2*h)*S eulerPole) := by
        have t : (q*half)*(2*h)=1 := by
          calc
            _=(q*h)*(2*half) := by ring
            _=1 := by rw [hq,hh,mul_one]
        rw [←mul_assoc,t,one_mul]
      _ = _ := by rw [f,mul_one]
  have single : q*(2*x*h)^3*(q*half)^2*(2*h)=4*x^3*h := by
    calc
      _ = 4*x^3*h*(q*h)^3*(2*half)^2 := by ring
      _ = _ := by rw [hq,hh];ring
  have transform : 2*q^n*h*S (scalarSeries n) =
      C ((4:ℚ)^(n+1))*(x^(3*n+1)*h^(n+2)*L n) := by
    simp only [scalarSeries,map_mul,map_pow,pos,subPole,←subB,map_ofNat]
    calc
      _=(2*h*(2*x*h))*(q*(2*x*h)^3*(q*half)^2*(2*h))^n*L n := by
        simp only [pow_succ,pow_mul,mul_pow];ring
      _=_ := by
        rw [single]
        simp only [pow_succ,pow_mul,mul_pow];ring
  have res := mobius h hq (scalarSeries n) n
  rw [←act (scalarSeries n)] at res
  change coeff n (2*q^n*h*S (scalarSeries n))=_ at res
  rw [transform,coeff_C_mul] at res
  exact res.symm
end
end Basketball

/-! Legendre polynomials at 1+X, with the predecessor at index zero set to 1. -/
namespace Basketball.Legendre
noncomputable section
open PowerSeries
abbrev x : Series := 1+X
private def pair : ℕ → Series × Series
  | 0 => (1,1)
  | n+1 => (C ((n+1:ℚ)⁻¹) * ((2*(n:Series)+1)*x*(pair n).1-n*(pair n).2),(pair n).1)
def L (n : ℕ) : Series := (pair n).1
def prev (n : ℕ) : Series := (pair n).2
@[simp] theorem L_zero : L 0=1 := rfl
@[simp] theorem prev_zero : prev 0=1 := rfl
@[simp] theorem prev_succ (n : ℕ) : prev (n+1)=L n := rfl
theorem prev_eq (n : ℕ) : prev n=L (n-1) := by cases n <;> rfl
private theorem nunit (n:ℕ) : (n+1:Series)*C ((n+1:ℚ)⁻¹)=1 := by
  have h : C (n+1:ℚ)*C ((n+1:ℚ)⁻¹)=(1:Series) := by
    rw [←map_mul,mul_inv_cancel₀ (by positivity),map_one]
  simpa only [map_add,map_natCast,map_one] using h
theorem recur (n:ℕ) : (n+1:Series)*L (n+1)=(2*n+1)*x*L n-n*prev n := by
  change (n+1:Series)*(C ((n+1:ℚ)⁻¹)*_)=_
  rw [←mul_assoc,nunit,one_mul]; rfl
theorem L_one : L 1=x := by simpa using recur 0
theorem derivatives (n:ℕ) :
    (x^2-1)*der (L n)=n*(x*L n-prev n) ∧
    (x^2-1)*der (prev n)=n*(L n-x*prev n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hu,hv⟩:=ih
    have eqn :=recur n
    have drec:=congrArg der eqn
    have dx : der x=1 := by simp [x,der,PowerSeries.derivative_X]
    have d2 : der (2:Series)=0 := Derivation.map_natCast der 2
    simp only [Derivation.leibniz,map_add,map_sub,Derivation.map_natCast,Derivation.map_one_eq_zero,
      d2,dx,smul_eq_mul,mul_zero,mul_one,add_zero] at drec
    rw [prev_succ,Nat.cast_succ]
    constructor
    · have nz : (n+1:Series)≠0 := by
        intro bad;have eqn:=nunit n;rw [bad,zero_mul] at eqn;exact zero_ne_one eqn
      apply mul_left_cancel₀ nz
      linear_combination (x^2-1)*drec + (2*(n:Series)+1)*x*hu - n*hv - (n+1)*x*eqn
    · linear_combination hu - eqn
theorem identities (n:ℕ) :
    (x^2-1)*der (L n)=n*(x*L n-prev n) ∧
    (x^2-1)*der (prev n)=n*(L n-x*prev n) ∧
    (n+1:Series)*L (n+1)=(2*n+1)*x*L n-n*prev n ∧
    (n+2:Series)*L (n+2)=(2*n+3)*x*L (n+1)-(n+1)*L n ∧
    (n+3:Series)*L (n+3)=(2*n+5)*x*L (n+2)-(n+2)*L (n+1) := by
  refine ⟨(derivatives n).1,(derivatives n).2,recur n,?_,?_⟩
  · have e:=recur (n+1)
    simp only [Nat.cast_succ,prev_succ] at e
    linear_combination e
  · have e:=recur (n+2)
    simp only [Nat.cast_add,Nat.cast_ofNat,prev_succ] at e
    linear_combination e
end
end Basketball.Legendre

namespace Basketball.Legendre
noncomputable section
open PowerSeries
theorem at_one (n:ℕ) : constantCoeff (L n)=1 ∧ constantCoeff (prev n)=1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_,ih.1⟩
    have E:=congrArg (constantCoeff (R:=ℚ)) (recur n)
    simp only [map_mul,map_add,map_sub,map_natCast,map_one,map_ofNat,x,constantCoeff_X,ih.1,ih.2] at E
    apply mul_left_cancel₀ (show (n+1:ℚ)≠0 by positivity)
    linear_combination E
private def theta (g : Series) := X*der g
private theorem theta_coeff (g : Series) (k:ℕ) : coeff k (theta g) = k*coeff k g := by
  cases k with
  | zero => simp [theta]
  | succ k => simp [theta,PowerSeries.coeff_succ_X_mul,der,coeff_derivative,mul_comm]
theorem ode (n:ℕ) : theta (theta (L n))+theta (L n)+2*der (theta (L n)) =
    C ((n:ℚ)*(n+1)) * L n := by
  obtain ⟨hu,hv⟩:=derivatives n
  have dx : der x=1 := by simp [x,der,PowerSeries.derivative_X]
  have du:=congrArg der hu
  simp only [Derivation.leibniz,map_sub,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
    Derivation.map_natCast,dx,smul_eq_mul,mul_zero,sub_zero,add_zero,mul_one,Nat.reduceSub,pow_one] at du
  have D : x^2-1≠0 := by
    rw [show x^2-1=X*(2+X:Series) by dsimp [x]; ring]
    apply mul_ne_zero PowerSeries.X_ne_zero
    intro H
    have c:=congrArg (constantCoeff (R:=ℚ)) H
    norm_num [map_ofNat] at c
  have dX : der (X:Series)=1 := PowerSeries.derivative_X
  apply mul_left_cancel₀ D
  simp only [theta,Derivation.leibniz,dX,smul_eq_mul,mul_one,map_add,map_mul,map_natCast,map_one]
  dsimp [x] at du hu hv ⊢
  linear_combination ((1+X)^2-1)*du + (n:Series)*(1+X)*hu - n*hv
theorem coeff_step (n k : ℕ) : 2*(k+1:ℚ)^2*coeff (k+1) (L n) =
    ((n:ℚ)-k)*(n+k+1)*coeff k (L n) := by
  have H:=congrArg (coeff k) (ode n)
  change _ = _ at H
  rw [show (2:Series)=C (2:ℚ) by norm_num [map_ofNat]] at H
  simp only [map_add,coeff_C_mul,theta_coeff,der,coeff_derivative,Nat.cast_succ] at H
  linear_combination H
theorem coeff_L (n k:ℕ) : coeff k (L n) =
    (n.choose k : ℚ)*((n+k).choose k : ℚ)/2^k := by
  induction k with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using (at_one n).1
  | succ k ih =>
    have step:=coeff_step n k
    rw [ih] at step
    have c1 : (n.choose (k+1):ℚ)*(k+1)=(n.choose k:ℚ)*((n:ℚ)-k) := by
      by_cases hk:k≤n
      · rw [←Nat.cast_sub hk]
        exact_mod_cast Nat.choose_succ_right_eq n k
      · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega),Nat.choose_eq_zero_of_lt (show n < k by omega)]; simp
    have c2 : (n+k+1:ℚ)*((n+k).choose k:ℚ) = ((n+(k+1)).choose (k+1):ℚ)*(k+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n+k) k
    apply mul_left_cancel₀ (show 2*(k+1:ℚ)^2≠0 by positivity)
    rw [step,pow_succ]
    have num : ((n:ℚ)-k)*(n+k+1)*(n.choose k:ℚ)*((n+k).choose k:ℚ) =
        (k+1)^2*(n.choose (k+1):ℚ)*((n+(k+1)).choose (k+1):ℚ) := by
      linear_combination ((n:ℚ)-k)*(n.choose k:ℚ)*c2 -
        (k+1)*((n+(k+1)).choose (k+1):ℚ)*c1
    calc
      _ = (((n:ℚ)-k)*(n+k+1)*(n.choose k:ℚ)*((n+k).choose k:ℚ))/2^k := by ring
      _ = _ := by rw [num]; field_simp; ring
end
end Basketball.Legendre

namespace Basketball.Legendre
noncomputable section
open PowerSeries Finset
private theorem coeff_one_add_pow (n k:ℕ) : coeff k ((1+X:Series)^n) = n.choose k := by
  have e:=Polynomial.coeff_coe ((1+Polynomial.X : Polynomial ℚ)^n) k
  simpa only [Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_X,
    Polynomial.coeff_one_add_X_pow] using e
private theorem vand (n k:ℕ) : ∑ j∈range (n+1),n.choose j*k.choose j = (n+k).choose k := by
  rw [← Nat.choose_symm_add (a:=n) (b:=k), add_comm n k, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  simp only [Nat.choose_symm (show j≤n by simpa using mem_range.mp hj)]
  exact mul_comm ..
private def F (n:ℕ) := ∑ j∈range (n+1),
  C ((n.choose j:ℚ)^2)*(X^j*(1+X:Series)^(n-j))
private theorem coeff_F (n k:ℕ) : coeff k (F n) = (n.choose k:ℚ)*((n+k).choose k:ℚ) := by
  have V : (∑ j∈range (n+1),(n.choose j:ℚ)*(k.choose j:ℚ))=((n+k).choose k:ℚ) := by
    exact_mod_cast vand n k
  rw [F,map_sum,←V,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [coeff_C_mul,coeff_X_pow_mul']
  by_cases h:j≤k
  · rw [if_pos h,coeff_one_add_pow]
    have c : (n.choose k : ℚ)*(k.choose j:ℚ)=(n.choose j:ℚ)*((n-j).choose (k-j):ℚ) := by
      exact_mod_cast Nat.choose_mul (n:=n) h
    linear_combination -(n.choose j:ℚ)*c
  · simp [h,Nat.choose_eq_zero_of_lt (by omega : k<j)]
abbrev halfX : Series := C (1/2:ℚ)*X
theorem binomial_basis (n:ℕ) : L n =
    ∑ j∈range (n+1), C ((n.choose j:ℚ)^2)*(halfX^j*(1+halfX)^(n-j)) := by
  have hc (q:ℚ) : rescale (1/2:ℚ) (C q) = C q := by
    ext i
    simp only [coeff_rescale,coeff_C]
    split_ifs with h <;> simp_all
  calc
    L n = rescale (1/2:ℚ) (F n) := by
      ext k
      rw [coeff_rescale,coeff_F,coeff_L,div_pow,one_pow]
      ring
    _ = _ := by simp only [F,map_sum,map_mul,map_pow,map_add,map_one,rescale_X,hc,halfX]
end
end Basketball.Legendre

namespace Basketball
open PowerSeries Finset
noncomputable section

theorem from_scalar
    (count : ∀ n : ℕ, (4*(n:ℚ)+1)*(OMA.S_oeis_a215570.a n:ℚ)=
      ((5*n).choose n:ℚ)*((4*n+1).choose n:ℚ)*coeff n (scalarSeries n)) :
    type_of% @OMA.S_oeis_a215570.main := by
  have hi : (xplus+1)*invTwoPlus=1 := by
    simpa only [xplus,show (1+X:Series)+1=2+X by ring] using invTwoPlus_eq
  have dh : der invTwoPlus = -invTwoPlus^2 := by
    simp only [invTwoPlus,der,PowerSeries.derivative_inv',map_add,PowerSeries.derivative_X,
      Derivation.map_natCast,show PowerSeries.derivative ℚ (2:Series)=0 from Derivation.map_natCast _ 2,
      zero_add,mul_one]
  apply source_of_moments xplus invTwoPlus Legendre.L
  · intro n
    have b := Legendre.binomial_basis n
    have basis : Legendre.L n = ∑ j∈range (n+1), C ((n.choose j:ℚ)^2)*(X*half)^j*
        (1+X*half)^(n-j) := by
      rw [b];apply sum_congr rfl;intro j hj
      dsimp only [Legendre.halfX,half];ring
    have z:=count n
    rw [scalar_residue n _ basis] at z
    have i0 := Nat.choose_mul_factorial_mul_factorial (show n≤5*n by omega)
    have i1 := Nat.choose_mul_factorial_mul_factorial (show n≤4*n+1 by omega)
    rw [show 5*n-n=4*n by omega] at i0
    rw [show 4*n+1-n=3*n+1 by omega,Nat.factorial_succ (4*n)] at i1
    have c0 := congrArg (fun k : ℕ => (k:ℚ)) i0
    have c1 := congrArg (fun k : ℕ => (k:ℚ)) i1
    push_cast at c0 c1
    unfold mass
    have fn : (Nat.factorial n:ℚ) ≠ 0 := by positivity
    have f4 : (Nat.factorial (4*n):ℚ)≠0 := by positivity
    have f3 : (Nat.factorial (3*n+1):ℚ)≠0 := by positivity
    have hx : 4*(n:ℚ)+1≠0 := by positivity
    field_simp
    apply mul_right_injective₀ (mul_ne_zero hx f4)
    linear_combination (norm := ring)
      (Nat.factorial (4*n):ℚ)*(Nat.factorial n:ℚ)^2*(Nat.factorial (3*n+1):ℚ)*z +
      (4:ℚ)^(n+1)*moment xplus invTwoPlus Legendre.L n*
      (((4*n+1).choose n:ℚ)*(Nat.factorial n:ℚ)*(Nat.factorial (3*n+1):ℚ)*c0 + (Nat.factorial (5*n):ℚ)*c1)
  · intro n
    obtain ⟨hu,hv,h1,h2,h3⟩ := Legendre.identities n
    exact moment_rec xplus invTwoPlus _ rfl hi dh n _ hu hv h1 h2 h3
end
end Basketball

theorem OMA.solution : type_of% @OMA.S_oeis_a215570.main :=
  Basketball.from_scalar Basket.scalar_rational
