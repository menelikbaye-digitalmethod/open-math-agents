import OMAStatements.S_oeis_a233592

/-!
STATUS: PARTIAL. No nonsquare positive integer has a square-root Engel
continued fraction with least preperiod four. This addresses the fourth
index in Stanislav Sykora's question (2013, p. 10) and extends the earlier
two/three-index result. The final theorem uses the actual original digit
function from registration #87575 and allows any positive period.
The continuum and matrix lemmas through first_regular were first recorded in
https://github.com/lefttosolve2/open-math-agents/pull/124488 .
The length-three trace rigidity and its application to all integer radicands
follow in namespace SykoraFour. The length-four distinguished exclusion is
a specialization of the signed norm in
https://github.com/Mapika/open-math-agents/commit/d8051af6d0baba731df7a5b9d4bc417ee81e393f .
H1 begins at word length five and H2 at word length four. The new terminal
discriminant argument proves the complete two-index conclusion whenever
(q+4)/gcd(q,4) is squarefree. Both arithmetic hypotheses apply only to
terminal digits outside that family. Both remaining implications are open.

Primary source: http://ebyte.it/stan/2013_BlazysExpansions.pdf .
-/

namespace Sykora
open OMA.S_oeis_a233592

theorem nonsquare {m d : ℕ} (hd : 0 < d) (hle : d ≤ 2*m) :
    ¬ IsSquare (m^2+d) := by
  rintro ⟨j, hj⟩
  by_cases h : j ≤ m
  · nlinarith [Nat.mul_self_le_mul_self h]
  · have := Nat.mul_self_le_mul_self (show m+1 ≤ j by omega)
    nlinarith

theorem first_digit {m d : ℕ} (hd : 0 < d) (hle : d ≤ 2*m) :
    b (m^2+d) 0 = m := by
  apply Int.floor_eq_iff.mpr
  change (m:ℝ) ≤ Real.sqrt ↑(m^2+d) ∧ Real.sqrt ↑(m^2+d) < m+1
  have H := Real.sq_sqrt (show 0 ≤ ((m^2+d:ℕ):ℝ) by positivity)
  have H' := Real.sqrt_nonneg ((m^2+d:ℕ):ℝ)
  push_cast at H H' ⊢
  have D : (d:ℝ) ≤ 2*m := by exact_mod_cast hle
  constructor <;> nlinarith [show (0:ℝ) < d by exact_mod_cast hd, sq_nonneg (Real.sqrt ((m:ℝ)^2+d) - m)]

theorem orbit {k : ℕ} (hk : 1≤k) (hns : ¬IsSquare k) (i : ℕ) :
    Irrational (r k i) ∧ 1 ≤ r k i := by
  induction i with
  | zero =>
    exact ⟨irrational_sqrt_natCast_iff.mpr hns, (Real.one_le_sqrt.mpr (by exact_mod_cast hk))⟩
  | succ i ih =>
    let a : ℤ := ⌊r k i⌋
    have h1 : 1 ≤ a := Int.le_floor.mpr (by simpa using ih.2)
    have hpos : (0:ℝ) < a := by exact_mod_cast (by omega : 0<a)
    have hne := ih.1.ne_int a
    have hdiff : 0 < r k i - a := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm hne))
    have hu : r k i - a < 1 := by have h : r k i < (a:ℝ)+1 := Int.lt_floor_add_one _; linarith
    change Irrational ((a:ℝ)/(r k i-a)) ∧ 1≤(a:ℝ)/(r k i-a)
    refine ⟨?_,(le_div_iff₀ hdiff).mpr ?_⟩
    · simpa using ((ih.1.sub_intCast a).ratCast_div (q:=(a:ℚ)) (by exact_mod_cast (ne_of_gt (by omega : 0<a))))
    · have : (1:ℝ) ≤ a := by exact_mod_cast h1
      linarith

theorem explicit_two {m d j : ℕ} (hd : 0 < d) (hle : d ≤ 2*m) (hj : d*j=2*m^2) :
    b (m^2+d) 0=m ∧ b (m^2+d) 1=j ∧
      (∀ i≥2, b (m^2+d) i=2*j) := by
  let k := m^2+d
  let z : ℝ := Real.sqrt k
  have hm : 0 < m := by omega
  have hJ : 0 < j := by
    by_contra! hn
    have hj0 : j=0 := by omega
    rw [hj0, mul_zero] at hj
    nlinarith
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj' : (0:ℝ) < j := by exact_mod_cast hJ
  have z2 : z^2=(m:ℝ)^2+d := by simpa [z,k] using Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
  have h0 := first_digit hd hle
  have fm : (m:ℝ)<z := by have := Real.sqrt_nonneg (k:ℝ); dsimp [z] at *; nlinarith
  have hP : (d:ℝ)*j=2*(m:ℝ)^2 := by exact_mod_cast hj
  have r1 : r k 1 = (m:ℝ)/(z-m) := by change (↑(b k 0):ℝ)/(z-(b k 0))= _; rw [h0]; norm_cast
  have lin : (z+m)*(z-m)=(d:ℝ) := by nlinarith
  have r1' : r k 1=(j:ℝ)+m/(z+m) := by
    rw [r1]; field_simp [ne_of_gt (sub_pos.mpr fm),ne_of_gt (show 0 < z+m by linarith)]
    linear_combination -j*lin-hP
  have δ : 0<(m:ℝ)/(z+m) := by positivity
  have δ1 : (m:ℝ)/(z+m)<1 := (div_lt_one (by linarith)).mpr (by linarith)
  have first : b k 1=j := by
    apply Int.floor_eq_iff.mpr
    push_cast; rw [r1']; constructor <;> linarith
  have r2 : r k 2=(j:ℝ)*(z+m)/m := by
    change (↑(b k 1):ℝ)/(r k 1-(b k 1))=_
    rw [first,r1']; push_cast; rw [add_sub_cancel_left]; field_simp
  have r2' : r k 2=(2*j:ℕ)+2*m/(z+m) := by
    rw [r2]; push_cast
    field_simp [ne_of_gt hm', ne_of_gt (show 0 < z+m by linarith)]
    linear_combination j*z2+hP
  have H2 : b k 2=2*j := by
    apply Int.floor_eq_iff.mpr
    push_cast; rw [r2']; push_cast
    constructor
    · have : (0:ℝ) ≤ 2*m/(z+m) := by positivity
      linarith
    · have := (div_lt_one (show (0:ℝ)<z+m by linarith)).mpr (show 2*(m:ℝ)<z+m by linarith)
      linarith
  have fixed : r k 3=r k 2 := by
    change (↑(b k 2):ℝ)/(r k 2-(b k 2))= _
    calc
      _ = (2*(j:ℝ))/(2*m/(z+m)) := by rw [H2,r2'];push_cast;rw [add_sub_cancel_left]
      _ = j*(z+m)/m := by field_simp
      _ = r k 2 := r2.symm
  refine ⟨h0,first,fun i hi=>?_⟩
  have stay : ∀ t, r k (2+t)=r k 2 := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      change (↑⌊r k (2+t)⌋:ℝ)/(r k (2+t)-⌊r k (2+t)⌋)=r k 2
      rw [ih]; exact fixed
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  change ⌊r k (2+t)⌋=_
  rw [stay]; exact H2

theorem periodic_fixed {k s : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i ≥ s, b k (i+p)=b k i) : r k (s+1)=r k s := by
  have hmon : Monotone (b k) := monotone_nat_of_le_succ (by
    intro i
    have h := orbit hk hs i
    have de : 0<r k i-(b k i) :=
      sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (h.1.ne_int _).symm)
    have upper : r k i < (b k i)+1 := Int.lt_floor_add_one _
    have hp : 0 ≤ (b k i:ℝ) := by exact_mod_cast (show 0≤b k i from Int.le_floor.mpr (by simpa using le_trans zero_le_one h.2))
    apply Int.le_floor.mpr
    change (b k i:ℝ) ≤ (b k i)/(r k i-b k i)
    exact (le_div_iff₀ de).mpr (by nlinarith [mul_nonneg hp (show 0 ≤ (b k i:ℝ)+1-r k i by linarith)]))
  obtain ⟨p,hp,H⟩ := per
  have seq (j:ℕ) : b k (s+j*p)=b k s := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,H _ (by omega),ih]
  have eq (j:ℕ) : b k (s+j)=b k s :=
    le_antisymm (calc b k (s+j) ≤ b k (s+j*p) := hmon (by nlinarith)
                      _ = b k s := seq j) (hmon (by omega))
  let z (j:ℕ) := r k (s+j)
  let A:ℝ := b k s
  have pos (i:ℕ) : 1 ≤ z i := (orbit hk hs _).2
  have bounds (j:ℕ) : A ≤ z j ∧ z j < A+1 := by
    have hh : (b k (s+j):ℝ)=A := by rw [eq]
    exact ⟨hh ▸ Int.floor_le (z j), hh ▸ Int.lt_floor_add_one (z j)⟩
  have step (j:ℕ) : z (j+1)*(z j-A)=A := by
    have gap : z j ≠ (b k (s+j):ℝ) := (orbit hk hs _).1.ne_int _
    rw [eq] at gap
    change ((b k (s+j):ℝ)/(r k (s+j)-(b k (s+j):ℝ)))*(z j-A)=A
    rw [eq]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr gap)
  let E (i:ℕ) := |z i-z (i+1)|
  have incre (j:ℕ) : 2*E j ≤ E (j+1) := by
    have h0:=step j
    have h1:=step (j+1)
    have rel : (z j-z (j+1))*(z (j+2)+1)= -(z (j+1)-z (j+2)) := by
      apply (mul_right_cancel₀ (ne_of_gt (show 0<z (j+1) by linarith [pos (j+1)])))
      linear_combination (z (j+2)+1)*h0 - (z (j+1)+1)*h1
    have q := congrArg abs rel
    rw [abs_mul,abs_neg,abs_of_nonneg (show 0≤z (j+2)+1 by linarith [pos (j+2)])] at q
    change 2*|z j-z (j+1)| ≤ |z (j+1)-z (j+2)|
    rw [←q]
    nlinarith [mul_nonneg (abs_nonneg (z j-z (j+1))) (show 0≤z (j+2)-1 by linarith [pos (j+2)])]
  have nz : E 0=0 := by
    by_contra h0
    have h : 0<E 0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have low (j:ℕ) : ((j:ℝ)+1)*E 0 ≤ E j := by
      induction j with
      | zero => simp
      | succ j ih =>
        push_cast
        nlinarith [incre j, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.le]
    obtain ⟨j,hj⟩:=exists_nat_gt (1/E 0)
    have too := (div_lt_iff₀ h).mp hj
    have hi : E j < 1 := abs_lt.mpr ⟨by linarith [(bounds j).1,(bounds (j+1)).2],by linarith [(bounds j).2,(bounds (j+1)).1]⟩
    linarith [low j]
  exact (sub_eq_zero.mp (abs_eq_zero.mp nz)).symm


theorem backwards {k i : ℕ} (hk : 1≤k) (hns : ¬IsSquare k)
    {A B C : ℤ} (H : (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) A B C (r k (i+1))) :
    let p := b k i
    (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) C (p*(B-2*C)) (p^2*(A-B+C)) (r k i) := by
  let p := b k i
  have ne : r k i≠(p:ℝ) := (orbit hk hns i).1.ne_int _
  have val : r k (i+1)=(p:ℝ)/(r k i-p) := rfl
  change (A:ℝ)*r k (i+1)^2+B*r k (i+1)+C=0 at H
  rw [val] at H
  field_simp [sub_ne_zero.mpr ne] at H
  change (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) C (p*(B-2*C)) (p^2*(A-B+C)) (r k i)
  dsimp only
  push_cast
  linear_combination H

theorem pure {k:ℕ} (hs:¬IsSquare k) {A B C : ℤ}
    (H : (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) A B C (r k 0)) : B=0 ∧ A*k+C=0 := by
  change (A:ℝ)*(Real.sqrt k)^2+B*Real.sqrt k+C=0 at H
  rw [Real.sq_sqrt (by positivity)] at H
  have b0 : B=0 := by
    by_contra h
    apply (irrational_sqrt_natCast_iff.mpr hs).ne_rat ((-(A:ℚ)*k-C)/B)
    push_cast
    apply (eq_div_iff (by exact_mod_cast h : (B:ℝ)≠0)).mpr
    linarith
  rw [b0] at H
  simp only [Int.cast_zero,zero_mul,add_zero] at H
  exact ⟨b0,by exact_mod_cast H⟩

theorem fixed_quad {k i : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (P : ∃ p > 0, ∀ j ≥ i, b k (j+p)=b k j) :
    (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) 1 (-(b k i)) (-(b k i)) (r k i) := by
  have F := periodic_fixed hk hs P
  change (b k i:ℝ)/(r k i-(b k i:ℝ))=r k i at F
  have h := (div_eq_iff (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))).mp F
  dsimp only
  push_cast
  linarith only [h]

theorem two_iff {m d : ℕ} (hd : 0 < d) (hu : d≤2*m) :
    (∃ p > 0, ∀ i≥2, b (m^2+d) (i+p)=b (m^2+d) i) ↔ d ∣ 2*m^2 := by
  let k:=m^2+d
  have hk:1≤k:=by dsimp [k];omega
  have hs:¬IsSquare k:=nonsquare hd hu
  constructor
  · intro H
    have Q := fixed_quad hk hs (i:=2) H
    have first := backwards hk hs (i:=1) Q
    have second := backwards hk hs (i:=0) first
    obtain ⟨v,w⟩ := pure hs second
    let a := b k 1
    let q := b k 2
    have hm : 0 < m := by omega
    have ha : 0 < a := by
      have hh : (1:ℤ) ≤ ⌊r k 1⌋ := Int.le_floor.mpr (by simpa using (orbit hk hs 1).2)
      change 0<⌊r k 1⌋; omega
    change b k 0 * (a*(-q-2*(-q))-2*(a^2*(1-(-q)+(-q))))=0 at v
    rw [show b k 0=(m:ℤ) from first_digit hd hu] at v
    have vm : a*(q-2*a)=0 := by
      have h := (mul_eq_zero.mp v).resolve_left (by exact_mod_cast (ne_of_gt hm))
      linear_combination h
    have qval : q=2*a := by have := (mul_eq_zero.mp vm).resolve_left (ne_of_gt ha); omega
    change a^2*(1-(-q)+(-q))*(k:ℤ)+(b k 0)^2*(-q-(a*(-q-2*(-q)))+a^2*(1-(-q)+(-q)))=0 at w
    rw [show b k 0=(m:ℤ) from first_digit hd hu,qval] at w
    dsimp [k] at w
    have val : a*((d:ℤ)*a-2*(m:ℤ)^2)=0 := by linear_combination w
    have aj := (mul_eq_zero.mp val).resolve_left (ne_of_gt ha)
    refine ⟨a.toNat,?_⟩
    have cast : (a.toNat:ℤ)=a := Int.toNat_of_nonneg ha.le
    exact_mod_cast (show (2:ℤ)*(m:ℤ)^2=d*(a.toNat:ℤ) by rw [cast]; linarith)
  · rintro ⟨j,hj⟩
    obtain ⟨_,_,H⟩:=explicit_two hd hu hj.symm
    exact ⟨1,by decide,fun i hi=>(H _ (by omega)).trans (H i hi).symm⟩

theorem unbounded_exact_two (N:ℕ) :
    ∃ k>N, ¬IsSquare k ∧ b k 1 < b k 2 ∧ ∀ i≥2, b k i=b k 2 := by
  let m:=N+1
  have h : 1≤2*m := by dsimp [m];omega
  obtain ⟨_,H,J⟩ := explicit_two (m:=m) (d:=1) (j:=2*m^2) (by decide) h (by simp)
  refine ⟨m^2+1,?_,nonsquare (by decide) h,?_,fun i hi=>(J _ hi).trans (J 2 (by simp)).symm⟩
  · dsimp [m]; nlinarith
  · rw [H,J 2 (by decide)]
    have hm:0 < m:=by dsimp [m];omega
    push_cast
    nlinarith [show 0<(m:ℤ)^2 by positivity]

theorem three_to_two {k : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i≥3, b k (i+p)=b k i) :
    ∀ i≥2, b k (i+1)=b k i := by
  let m:=b k 0
  let c:=b k 1
  let a:=b k 2
  let q:=b k 3
  have hp (i:ℕ) : (0:ℤ)<b k i := by
    have : (1:ℤ)≤b k i := Int.le_floor.mpr (by simpa using (orbit hk hs i).2)
    omega
  have rel (i:ℕ) : r k (i+1)*(r k i-(b k i:ℝ))=b k i := by
    change ((b k i:ℝ)/(r k i-(b k i:ℝ)))*(r k i-(b k i:ℝ))=b k i
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))
  have mono : a≤q := by
    apply Int.le_floor.mpr
    have O := orbit hk hs 2
    have D : 0 < r k 2 - (a:ℝ) := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (O.1.ne_int _).symm)
    have top : r k 2 < (a:ℝ)+1 := Int.lt_floor_add_one _
    have a0 : (0:ℝ)<a := by exact_mod_cast hp 2
    change (a:ℝ)≤(a:ℝ)/(r k 2-a)
    apply (le_div_iff₀ D).mpr
    nlinarith [mul_nonneg a0.le (show 0≤(a:ℝ)+1-r k 2 by linarith)]
  have quad3 := fixed_quad hk hs per
  have quad2 := backwards hk hs (i:=2) quad3
  have quad1 := backwards hk hs (i:=1) quad2
  have quad0 := backwards hk hs (i:=0) quad1
  have trace := (pure hs quad0).1
  change m*(c*(a*(-q-2*(-q))-2*(a^2*(1-(-q)+(-q))))-
    2*(c^2*(-q-(a*(-q-2*(-q)))+a^2*(1-(-q)+(-q)))))=0 at trace
  have m0 : 0 < m := hp 0
  have a0 : 0<a := hp 2
  have c0 : 0<c := hp 1
  have eql : q=a := by
    by_contra hn
    let v:=q-a
    have hv : 0<v := by dsimp [v];omega
    have e : a*(a-2*c-(2*c+1)*v)=2*c*v := by
      have X := (mul_eq_zero.mp trace).resolve_left (ne_of_gt m0)
      have H : c*(a*(a-2*c-(2*c+1)*v)-2*c*v)=0 := by
        dsimp [v];linear_combination -X
      have := (mul_eq_zero.mp H).resolve_left (ne_of_gt c0)
      linarith
    have u : 0<a-2*c-(2*c+1)*v := by
      by_contra! h
      have h1:=mul_nonpos_of_nonneg_of_nonpos a0.le h
      have h2:0<2*c*v:=by positivity
      linarith
    have s:=mul_nonneg a0.le (show 0≤a-2*c-(2*c+1)*v-1 by omega)
    nlinarith
  have fixed := periodic_fixed hk hs per
  have h2 := rel 2
  have h3 := rel 3
  change r k 3*(r k 2-(a:ℝ))=a at h2
  change r k 4*(r k 3-(q:ℝ))=q at h3
  rw [fixed,eql] at h3
  have r3 : r k 3=r k 2 := by
    have t : r k 3*(r k 3-r k 2)=0 := by linear_combination h3-h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (by linarith [(orbit hk hs 3).2]))
  intro i hi
  have stable : r k (i+1)=r k i := by
    induction i,hi using Nat.le_induction with
    | base => exact r3
    | succ i hi ih =>
      change (↑⌊r k (i+1)⌋:ℝ)/(r k (i+1)-⌊r k (i+1)⌋)=r k (i+1)
      rw [ih];exact ih
  exact congrArg Int.floor stable

end Sykora


namespace Sykora
open OMA.S_oeis_a233592

theorem continuant_zero (w : ℕ → ℤ) :
    (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w 0 = ((1,0,0,1) : ℤ × ℤ × ℤ × ℤ) := rfl
theorem continuant_succ (w : ℕ → ℤ) (n:ℕ) :
    let M:=(fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w n
    (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w (n+1) = (M.1*w n+M.2.1,M.1*w n,M.2.2.1*w n+M.2.2.2,M.2.2.1*w n) := rfl

theorem prefix_rel {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (n : ℕ) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) n
    r k 0 * ((M.2.2.1:ℝ)*r k n+M.2.2.2) = (M.1:ℝ)*r k n+M.2.1 := by
  induction n with
  | zero => simp
  | succ i ih =>
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) i
    let p : ℝ := b k i
    have h : r k (i+1)*(r k i-p)=p :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))
    change r k 0 * ((M.2.2.1:ℝ)*r k i+M.2.2.2) = (M.1:ℝ)*r k i+M.2.1 at ih
    simp only [Int.cast_add, Int.cast_mul]
    change r k 0 * (((M.2.2.1:ℝ)*p+M.2.2.2)*r k (i+1)+M.2.2.1*p) =
      ((M.1:ℝ)*p+M.2.1)*r k (i+1)+M.1*p
    linear_combination r k (i+1)*ih + ((M.1:ℝ)-r k 0*M.2.2.1)*h

/-- Terminal equations for the final two digits, with the integer matrix stopped
before either. No unknown real or quadratic irrational occurs in either equation. -/
theorem terminal_eqs {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (n : ℕ)
    (per : ∃ p > 0, ∀ i ≥ n+1, b k (i+p)=b k i) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) n
    let t := b k n
    let q := b k (n+1)
    (k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) ∧
    q*((M.1*M.2.2.2+M.2.1*M.2.2.1)*t+2*M.2.1*M.2.2.2)=2*M.1*M.2.2.1*t^2 := by
  let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) n
  let t := b k n
  let q := b k (n+1)
  let x := r k 0
  let y := r k (n+1)
  let A : ℝ := M.1
  let B : ℝ := M.2.1
  let C : ℝ := M.2.2.1
  let D : ℝ := M.2.2.2
  have hsq : x^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have fq := fixed_quad hk hs per
  change ((1:ℤ):ℝ)*y^2+ ((-q : ℤ):ℝ)*y + ((-q:ℤ):ℝ)=0 at fq
  push_cast at fq
  have h := prefix_rel hk hs (n+1)
  simp only [Int.cast_mul,Int.cast_add] at h
  change x*((C*t+D)*y+C*t)=(A*t+B)*y+A*t at h
  have h' : ((x*C-A)*t+x*D-B)*y = (A-x*C)*t := by linarith only [h]
  let h₀ := (x*C-A)*t+x*D-B
  let h₁ := (A-x*C)*t
  change h₀*y=h₁ at h'
  have back : h₁^2-q*h₁*h₀-q*h₀^2=0 := by
    rw [←h']; linear_combination h₀^2*fq
  let H : ℤ := (M.2.2.1*t)^2-q*M.2.2.2*(M.2.2.1*t+M.2.2.2)
  let J : ℤ := q*((M.1*M.2.2.2+M.2.1*M.2.2.1)*t+2*M.2.1*M.2.2.2)-2*M.1*M.2.2.1*t^2
  let K : ℤ := (M.1*t)^2-q*M.2.1*(M.1*t+M.2.1)
  have b0 : (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) H J K x := by
    dsimp only [H,J,K]
    push_cast
    dsimp [h₀,h₁,A,B,C,D] at back
    linear_combination back
  have jzero := (pure hs b0).1
  change q*((M.1*M.2.2.2+M.2.1*M.2.2.1)*t+2*M.2.1*M.2.2.2)-2*M.1*M.2.2.1*t^2 = 0 at jzero
  refine ⟨?_,by linarith only [jzero]⟩
  let U := M.1*t+M.2.1
  let V := M.1*t
  let W := M.2.2.1*t+M.2.2.2
  let Z := M.2.2.1*t
  have hvec : x*((W:ℝ)*y+Z)=(U:ℝ)*y+V := by simpa [U,V,W,Z,A,B,C,D] using h
  have square := congrArg (fun z : ℝ => z^2) hvec
  change (x*((W:ℝ)*y+Z))^2=((U:ℝ)*y+V)^2 at square
  rw [mul_pow, hsq] at square
  let I : ℤ := ((k:ℤ)*W^2-U^2)*q+2*((k:ℤ)*W*Z-U*V)
  let G : ℤ := ((k:ℤ)*W^2-U^2)*q+(k:ℤ)*Z^2-V^2
  have eq : (I:ℝ)*y+G=0 := by
    dsimp [I,G]; push_cast
    linear_combination square - ((k:ℝ)*(W:ℝ)^2-(U:ℝ)^2)*fq
  have iz : I=0 := by
    by_contra hn
    apply (orbit hk hs (n+1)).1.ne_rat ((-(G:ℚ))/I)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hn : (I:ℝ)≠0)).mpr
    linarith
  rw [iz] at eq
  have gz : G=0 := by simpa using eq
  have tj : t*((k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)-M.1*(M.1*t+2*M.2.1))=0 := by
    dsimp [I,G,U,V,W,Z] at iz gz
    linear_combination iz-gz
  have tpos : 1 ≤ t := Int.le_floor.mpr (by simpa using (orbit hk hs n).2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp tj).resolve_left (by omega))
end Sykora
namespace Sykora
open OMA.S_oeis_a233592

theorem digit_pos {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) : 0 < b k i := by
  have hh : (1:ℤ) ≤ b k i := Int.le_floor.mpr (by simpa using (orbit hk hs i).2)
  omega

theorem digit_mono {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) : Monotone (b k) := by
  apply monotone_nat_of_le_succ
  intro i
  have o := orbit hk hs i
  have de : 0<r k i-(b k i) :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (o.1.ne_int _).symm)
  have up : r k i < (b k i)+1 := Int.lt_floor_add_one _
  have hp : 0 ≤ (b k i:ℝ) := by exact_mod_cast (digit_pos hk hs i).le
  apply Int.le_floor.mpr
  change (b k i:ℝ) ≤ (b k i)/(r k i-b k i)
  apply (le_div_iff₀ de).mpr
  nlinarith [mul_nonneg hp (show 0 ≤ (b k i:ℝ)+1-r k i by linarith)]

theorem determinant {w : ℕ → ℤ} (hw : ∀ i, 0<w i) (n:ℕ) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w n
    M.1*M.2.2.2-M.2.1*M.2.2.1 ≠ 0 := by
  induction n with
  | zero => norm_num
  | succ i ih =>
    let M:=(fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w i
    change M.1*M.2.2.2-M.2.1*M.2.2.1≠0 at ih
    dsimp only
    convert mul_ne_zero (neg_ne_zero.mpr (ne_of_gt (hw i))) ih using 1; dsimp [M]; ring

theorem positive_entries {w : ℕ → ℤ} (hw : ∀ i, 0<w i) (n:ℕ) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w (n+2)
    0 < M.1 ∧ 0 < M.2.1 ∧ 0 < M.2.2.1 ∧ 0 < M.2.2.2 := by
  induction n with
  | zero =>
    have h₀:=hw 0
    have h₁:=hw 1
    simp [h₁]
    exact ⟨by positivity,by positivity⟩
  | succ i ih =>
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w (i+2)
    obtain ⟨ha,hb,hc,hd⟩ := ih
    change 0<M.1 at ha
    change 0<M.2.1 at hb
    change 0<M.2.2.1 at hc
    change 0<M.2.2.2 at hd
    change 0 < M.1*w (i+2)+M.2.1 ∧ 0 < M.1*w (i+2) ∧ 0 < M.2.2.1*w (i+2)+M.2.2.2 ∧ 0 < M.2.2.1*w (i+2)
    have := hw (i+2)
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem divisor_sieve {E G H t q : ℤ} (h : q*(E*t+G)=H*t^2) :
    E*t+G ∣ H*G^2 := by
  refine ⟨q*E^2 + H*(G-E*t),?_⟩
  linear_combination -E^2*h

theorem previous_period {k n : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i≥n+1, b k (i+p)=b k i)
    (he : b k n=b k (n+1)) : ∃ p>0, ∀ i≥n, b k (i+p)=b k i := by
  let a : ℝ := b k n
  have base := periodic_fixed hk hs per
  have rel (i:ℕ) : r k (i+1)*(r k i-(b k i:ℝ))=b k i :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))
  have x:=rel n
  have y:=rel (n+1)
  rw [base,←he] at y
  have e : r k (n+1)*(r k (n+1)-r k n)=0 := by linear_combination y-x
  have f := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith [(orbit hk hs (n+1)).2]))
  refine ⟨1,by decide,?_⟩
  intro i hi
  have same : r k (i+1)=r k i := by
    induction i,hi using Nat.le_induction with
    | base => exact f
    | succ i hi ih =>
      change (↑⌊r k (i+1)⌋:ℝ)/(r k (i+1)-⌊r k (i+1)⌋)=r k (i+1)
      rw [ih]; exact ih
  exact congrArg Int.floor same
end Sykora

namespace Sykora
/-- The trace-zero rational family at the fourth digit has no integer radicand
at any allowable first digit m. D is (c+1)(a+1)+1, and the radicand is
m²(c+1)²(D−2)/(c²D). -/
theorem four_regular_impossible (m c a k : ℕ) (hm : 0 < m) (mc : m ≤ c) (ca : c ≤ a) :
    let D := (c+1)*(a+1)+1
    k*c^2*D+2*m^2*(c+1)^2 ≠ m^2*(c+1)^2*D := by
  let D := (c+1)*(a+1)+1
  change k*c^2*D+2*m^2*(c+1)^2 ≠ m^2*(c+1)^2*D
  intro h
  change k*c^2*D+2*m^2*(c+1)^2=m^2*(c+1)^2*D at h
  have cd : D.Coprime (c+1) := by
    dsimp [D]; rw [Nat.add_comm, Nat.mul_comm, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have divides : D ∣ 2*m^2*(c+1)^2 := by
    have hh : D ∣ k*c^2*D+2*m^2*(c+1)^2 := by rw [h]; exact dvd_mul_left _ _
    exact (Nat.dvd_add_right (dvd_mul_left D (k*c^2))).mp hh
  obtain ⟨j,hj⟩ := (cd.pow_right 2).dvd_of_dvd_mul_right divides
  have large : m^2<D := by
    dsimp [D]
    have l : m*m ≤ c*a := Nat.mul_le_mul mc (mc.trans ca)
    nlinarith
  have jpos : j≠0 := by rintro rfl; simp at hj;omega
  have jeq : j=1 := by
    by_contra hj1
    have l : D*2 ≤ D*j := Nat.mul_le_mul_left D (by omega)
    omega
  have deq : D=2*m^2 := by simpa [jeq] using hj.symm
  have m1 : 1 ≤ m^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt hm))
  have he : k*c^2=(m^2-1)*(c+1)^2 := by
    rw [deq] at h
    have hp : 0 < 2*m^2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hp
    have s : m^2-1+1=m^2 := by omega
    nlinarith only [h,congrArg (fun z : ℕ=>2*m^2*(c+1)^2*z) s]
  have cc : c.Coprime (c+1) := by simp
  have dc : c^2 ∣ m^2-1 := ((cc.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
    (by rw [←he];exact dvd_mul_left _ _)
  have small : m^2-1=0 := by
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < m^2-1) dc
    have ss : m^2 ≤ c^2 := Nat.pow_le_pow_left mc 2
    omega
  have : D=2 := by omega
  dsimp [D] at this
  nlinarith
end Sykora

namespace Sykora
/-- At the first remaining length, the distinguished divisor family is already
impossible over the integers, even without the second terminal equation. -/
theorem first_regular {m c a k : ℕ} (hm : 0 < m) (mc : m ≤ c) (ca : c ≤ a)
    {w : ℕ → ℤ} (w0 : w 0 = m) (w1 : w 1 = c) (w2 : w 2 = a) (t : ℤ) :
    let M:=(fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w 3
    (|M.1*M.2.2.2-M.2.1*M.2.2.1|)*t=(2*M.2.1*M.2.2.2) → (k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) → False := by
  let M:=(fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w 3
  change (|M.1*M.2.2.2-M.2.1*M.2.2.1|)*t=(2*M.2.1*M.2.2.2) → (k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) → False
  intro h j
  have A : M.1=(m:ℤ)*(a*c+a+c) := by
    change (((1*(w 0)+0)*(w 1)+(1*(w 0)))*(w 2)+((1*(w 0)+0)*(w 1))) = _
    rw [w0,w1,w2]; ring
  have B : M.2.1=(m:ℤ)*a*(c+1) := by
    change (((1*(w 0)+0)*(w 1)+(1*(w 0)))*(w 2)) = _
    rw [w0,w1,w2]; ring
  have C : M.2.2.1=(c:ℤ)*(a+1) := by
    change (((0*(w 0)+1)*(w 1)+(0*(w 0)))*(w 2)+((0*(w 0)+1)*(w 1))) = _
    rw [w0,w1,w2]; ring
  have D : M.2.2.2=(a:ℤ)*c := by
    change (((0*(w 0)+1)*(w 1)+(0*(w 0)))*(w 2)) = _
    rw [w0,w1,w2]; ring
  have det : M.1*M.2.2.2-M.2.1*M.2.2.1= -((m:ℤ)*c*a) := by rw [A,B,C,D];ring
  have mpos : (0:ℤ) < m := by exact_mod_cast hm
  have cpos : (0:ℤ) < c := by exact_mod_cast (lt_of_lt_of_le hm mc)
  have apos : (0:ℤ) < a := by exact_mod_cast (lt_of_lt_of_le hm (mc.trans ca))
  change (|M.1*M.2.2.2-M.2.1*M.2.2.1|)*t=(2*M.2.1*M.2.2.2) at h
  rw [det,abs_neg,abs_of_nonneg (show 0≤(m:ℤ)*c*a by positivity),B,D] at h
  have te : t=2*(a:ℤ)*(c+1) := by
    apply mul_left_cancel₀ (ne_of_gt (show 0<(m:ℤ)*c*a by positivity))
    linear_combination h
  change (k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) at j
  rw [A,B,C,D,te] at j
  apply four_regular_impossible m c a k hm mc ca
  let X : ℤ := (c+1)*(a+1)+1
  have hj : (k:ℤ)*c^2*X+2*m^2*(c+1)^2 = (m:ℤ)^2*(c+1)^2*X := by
    apply mul_left_cancel₀ (ne_of_gt (show 0 < 2*(a:ℤ)*(a+1) by positivity))
    dsimp [X];linear_combination j
  dsimp [X] at hj
  exact_mod_cast hj
end Sykora

namespace SykoraFour
open Polynomial

private theorem integer_root (x:ℚ) (A B:ℤ) (eq:x^2-(A:ℚ)*x+B=0) : ∃ h:ℤ,(h:ℚ)=x := by
  apply (IsIntegrallyClosed.isIntegral_iff (R:=ℤ) (K:=ℚ)).mp
  refine ⟨X^2 + (C (-A)*X+C B), monic_X_pow_add (by compute_degree!),?_⟩
  simp only [eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C]
  change x^2+(((-A:ℤ):ℚ)*x+(B:ℚ))=0
  push_cast
  linear_combination eq

/-- Every integer terminal trace pair on a three-digit positive nondecreasing
prefix has the same two final digits. The initial prefix digit cancels. -/
theorem trace_three (c a t q:ℤ) (cp:0<c) (ca:c≤a) (tp:0<t) (tq:t<q) :
    let b:=2*c+1
    let g:=a*(b+1)
    let L:=g+b
    q*(a*L*t+a*g)=(a*L+b*(a+1)-1)*t^2 →
    t=g ∧ q-t=2*c := by
  intro b g L trace
  let v:=q-t
  have e : (b*(a+1)-1)*t^2-a*L*v*t-a*g*t-a*g*v=0:= by
    dsimp [v];linear_combination -trace
  have ap:0<a:=by omega
  have gp:0<g:=by dsimp [g,b];positivity
  have vp:0<v:=by dsimp [v];omega
  have lp: b<L:=by dsimp [L];omega
  have rn:(t:ℚ)≠0:=by exact_mod_cast tp.ne'
  let x:ℚ := b-(g:ℚ)*v/t
  have row : ((b:ℚ)-x)*t=(g:ℚ)*v:=by dsimp [x];field_simp;ring
  have rel : (t:ℚ)*(x*L-1)=g*((L:ℚ)-x):=by
    dsimp [x]
    field_simp
    have rat : ((b:ℚ)*(a+1)-1)*t^2-a*L*v*t-a*g*t-a*g*v=0 :=by exact_mod_cast e
    dsimp only [L,g] at rat ⊢
    push_cast at rat ⊢
    linear_combination (norm:=ring_nf) ((b:ℚ)+1)*rat
  have obs : (v:ℚ)*(x*L-1)=((b:ℚ)-x)*(L-x):=by
    apply mul_left_cancel₀ (show (g:ℚ)≠0 by exact_mod_cast gp.ne')
    linear_combination (x*L-1)*(-row)+((b:ℚ)-x)*rel
  have square : x^2-((b+L+v*L:ℤ):ℚ)*x+((b*L+v:ℤ):ℚ)=0:=by push_cast;linear_combination -obs
  obtain ⟨h,he⟩:=integer_root x (b+L+v*L) (b*L+v) square
  rw [←he] at row rel obs
  have rr : (b-h)*t=g*v:=by exact_mod_cast row
  have re : t*(h*L-1)=g*(L-h):=by exact_mod_cast rel
  have ob : v*(h*L-1)=(b-h)*(L-h):=by exact_mod_cast obs
  have bh : h<b:=by nlinarith only [rr,mul_pos gp vp,tp, mul_nonpos_of_nonpos_of_nonneg (a:=b-h) (b:=t)]
  have rhs : 0<(b-h)*(L-h):=mul_pos (by omega) (by omega)
  have den : 0<h*L-1:=by rw [←ob] at rhs;exact pos_of_mul_pos_right rhs vp.le
  have Lp:0<L:=by dsimp [L,b];omega
  have hpos:0<h:=by by_contra! no; nlinarith [mul_nonpos_of_nonpos_of_nonneg no Lp.le]
  have budget : h*(b-h)<L:=by
    dsimp [L,g,b] at *
    nlinarith only [cp,sq_nonneg (2*h-(2*c+1)),mul_nonneg (sub_nonneg.mpr ca) (show 0≤c+1 by omega)]
  have h1 : h=1:=by
    by_contra hh
    have hg:1<h:=by omega
    let s:=b-h-h*v
    have hs : s*(h*L-1)=(b-h)*(h^2-1):=by dsimp [s];linear_combination -h*ob
    have pos:(0:ℤ)<(b-h)*(h^2-1):=mul_pos (by omega) (by nlinarith)
    have sl:0<s:=by rw [←hs] at pos;exact pos_of_mul_pos_left pos den.le
    have upper:(b-h)*(h^2-1)<h*L-1:=by nlinarith [mul_pos hpos (sub_pos.mpr budget)]
    nlinarith only [hs,upper,mul_nonneg (show 0 ≤ s-1 by omega) den.le]
  rw [h1] at re ob
  have lg : L-1≠0:=by dsimp [L,b];omega
  have te:t=g:=by apply mul_right_cancel₀ lg;simpa using re
  have ve:v=b-1:=by apply mul_right_cancel₀ lg;simpa using ob
  exact ⟨te,by dsimp [v,b] at ve;omega⟩
end SykoraFour

namespace SykoraFour
open Sykora OMA.S_oeis_a233592

private theorem matrix_trace {m c a A B C D t q:ℤ} (hm:0 < m) (mc:m ≤ c) (ca:c≤a)
    (Aeq:A=m*(a*c+a+c)) (Beq:B=m*a*(c+1)) (Ceq:C=c*(a+1)) (Deq:D=a*c)
    (tp:0<t) (tq:t<q) (trace:q*((A*D+B*C)*t+2*B*D)=2*A*C*t^2) :
    (|A*D-B*C|)*t=2*B*D ∧ t=2*a*(c+1) ∧ q-t=2*c := by
  have cp:0<c:=lt_of_lt_of_le hm mc
  have ap:0<a:=lt_of_lt_of_le cp ca
  have e:=trace_three c a t q cp ca tp tq
  dsimp only at e
  have z:=e (by
    apply mul_left_cancel₀ (ne_of_gt (mul_pos hm cp) : m*c ≠ 0)
    rw [Aeq,Beq,Ceq,Deq] at trace
    linear_combination trace)
  have det:A*D-B*C= -(m*c*a):=by rw [Aeq,Beq,Ceq,Deq];ring
  refine ⟨?_,by linarith only [z.1],z.2⟩
  rw [det,abs_neg,abs_of_nonneg (mul_pos (mul_pos hm cp) ap).le,z.1,Beq,Deq]
  ring

/-- The literal length-three exceptional-divisor case of reduction #124488 is
impossible, without the finite divisor-list bound or the radicand equation. -/
theorem no_sporadic_three (w A B C D : ℕ→ℤ)
    (word:∀ i<3,0 < w i ∧ (i+1<3→w i≤w (i+1)))
    (init:A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1)
    (update:∀ i<3,A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
      C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i) :
    let E:=A 3*D 3+B 3*C 3
    let G:=2*B 3*D 3
    let H:=2*A 3*C 3
    let δ:=|A 3*D 3-B 3*C 3|
    ∀ W:ℤ, E∣W-G →
    let t:=(W-G)/E
    let q:=H*t^2/W
    W∣H*t^2 → w 2≤t → t<q → δ*t=G := by
  intro E G H δ W d t q div last tq
  obtain ⟨A0,B0,C0,D0⟩:=init
  obtain ⟨A1,B1,C1,D1⟩:=update 0 (by decide)
  obtain ⟨A2,B2,C2,D2⟩:=update 1 (by decide)
  obtain ⟨A3,B3,C3,D3⟩:=update 2 (by decide)
  have mat : A 3=w 0*(w 2*w 1+w 2+w 1) ∧ B 3=w 0*w 2*(w 1+1) ∧
      C 3=w 1*(w 2+1) ∧ D 3=w 2*w 1 :=by
    norm_num at A1 B1 C1 D1 A2 B2 C2 D2 A3 B3 C3 D3
    rw [A3,B3,C3,D3,A2,B2,C2,D2,A1,B1,C1,D1,A0,B0,C0,D0]
    exact ⟨by ring,by ring,by ring,by ring⟩
  have et: E*t=W-G:=by dsimp only [t];rw [mul_comm];exact Int.ediv_mul_cancel d
  have Wq:q*W=H*t^2:=Int.ediv_mul_cancel div
  have trace:q*(E*t+G)=H*t^2:=by rw [et];simpa using Wq
  exact (matrix_trace (word 0 (by decide)).1 ((word 0 (by decide)).2 (by decide)) ((word 1 (by decide)).2 (by decide))
    mat.1 mat.2.1 mat.2.2.1 mat.2.2.2 (lt_of_lt_of_le (word 2 (by decide)).1 last) tq trace).1

/-- A positive nonsquare integer whose original digits are periodic from
index four already has constant digits from index two, for every positive
input period. -/
theorem four_to_two {k:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (per:∃ p>0,∀ i≥4,b k (i+p)=b k i) : ∀ i≥2,b k (i+1)=b k i := by
  let w:=b k
  let t:=w 3
  let q:=w 4
  have pos:=digit_pos hk hs
  have mon:=digit_mono hk hs
  by_cases equal : t=q
  · exact three_to_two hk hs (previous_period hk hs (n:=3) per equal)
  have tq:t<q:=lt_of_le_of_ne (mon (by decide : 3≤4)) equal
  let M:=(fun (x : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i N => (N.1*x i+N.2.1, N.1*x i, N.2.2.1*x i+N.2.2.2, N.2.2.1*x i))) w 3
  have rad:= (terminal_eqs hk hs 3 per).1
  have trace:= (terminal_eqs hk hs 3 per).2
  change q*((M.1*M.2.2.2+M.2.1*M.2.2.1)*t+2*M.2.1*M.2.2.2)=2*M.1*M.2.2.1*t^2 at trace
  have mat : M.1=w 0*(w 2*w 1+w 2+w 1) ∧ M.2.1=w 0*w 2*(w 1+1) ∧
      M.2.2.1=w 1*(w 2+1) ∧ M.2.2.2=w 2*w 1 :=by
    change (((1*w 0+0)*w 1+(1*w 0))*w 2+((1*w 0+0)*w 1))=_ ∧
      ((1*w 0+0)*w 1+(1*w 0))*w 2=_ ∧
      (((0*w 0+1)*w 1+(0*w 0))*w 2+((0*w 0+1)*w 1))=_ ∧
      ((0*w 0+1)*w 1+(0*w 0))*w 2=_
    exact ⟨by ring,by ring,by ring,by ring⟩
  have reg:=(matrix_trace (pos 0) (mon (by decide : 0≤1)) (mon (by decide : 1≤2))
    mat.1 mat.2.1 mat.2.2.1 mat.2.2.2 (pos 3) tq trace).1
  let m:=(w 0).toNat
  let c:=(w 1).toNat
  let a:=(w 2).toNat
  have nz (i:ℕ): ((w i).toNat:ℤ)=w i:=Int.toNat_of_nonneg (pos i).le
  have hm:0 < m:=by have h:=nz 0; have p:=pos 0;change 0 < w 0 at p;dsimp [m];omega
  have mc:m ≤ c:=by exact Int.toNat_le_toNat (mon (by decide : 0≤1))
  have ca:c≤a:=by exact Int.toNat_le_toNat (mon (by decide : 1≤2))
  exact False.elim (first_regular (k:=k) hm mc ca (w:=w) (nz 0).symm (nz 1).symm (nz 2).symm t reg rad)
end SykoraFour

namespace SykoraFour

private theorem bottom_dvd {A B C D t g k:ℤ} (ha:A≠0)
    (det:A*D=B*C+g) (reg:g*t=2*B*D)
    (rad:k*C*(C*t+2*D)=A*(A*t+2*B)) : D∣g := by
  have common : k*C*D*(B*C+g)=A*B*(A*D+g) := by
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination g*rad+(A^2-k*C^2)*reg
  rw [←det] at common
  have e : k*C*D^2=B*(A*D+g):=by
    apply mul_left_cancel₀ ha;linear_combination common
  apply (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
  exact ⟨A^2-k*C^2,by linear_combination C*e-(A*D+g)*det⟩

/-- Direct specialization of the signed square norm in Distinguished.lean:
for four digits bottom-right divisibility forces w₂+1 to divide w₀. -/
theorem regular_four_impossible (w:ℕ→ℤ) (pos:∀ i,0<w i) (mono:Monotone w) (t k:ℤ) :
    let M:=(Nat.rec (motive:=fun _ => ℤ×ℤ×ℤ×ℤ) (1,0,0,1)
    (fun i N => (N.1*w i+N.2.1,N.1*w i,N.2.2.1*w i+N.2.2.2,N.2.2.1*w i))) 4
    (|M.1*M.2.2.2-M.2.1*M.2.2.1|)*t=2*M.2.1*M.2.2.2 →
    k*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) → False := by
  intro M reg rad
  let m:=w 0;let c:=w 1;let a:=w 2;let b:=w 3
  let g:=m*c*a*b
  have ap:0<a:=pos 2
  have mp:0 < m:=pos 0
  have cp:0<c:=pos 1
  have bp:0<b:=pos 3
  have al:m≤a:=mono (by decide : 0≤2)
  have A:M.1=m*((a*c+a+c)*b+a*(c+1)):=by
    change ((((1*m+0)*c+1*m)*a+(1*m+0)*c)*b+((1*m+0)*c+1*m)*a)=_
    ring
  have B:M.2.1=m*(a*c+a+c)*b:=by
    change (((1*m+0)*c+1*m)*a+(1*m+0)*c)*b=_
    ring
  have C:M.2.2.1=c*((a+1)*b+a):=by
    change ((((0*m+1)*c+0*m)*a+(0*m+1)*c)*b+((0*m+1)*c+0*m)*a)=_
    ring
  have D:M.2.2.2=c*(a+1)*b:=by
    change (((0*m+1)*c+0*m)*a+(0*m+1)*c)*b=_
    ring
  have e : M.1*M.2.2.2-M.2.1*M.2.2.1=g:=by rw [A,B,C,D];dsimp [g];ring
  have gp:0<g:=by dsimp [g];positivity
  rw [e,abs_of_pos gp] at reg
  have ha:0<M.1:=by rw [A];positivity
  obtain ⟨h,eq⟩:=bottom_dvd ha.ne' (sub_eq_iff_eq_add.mp e |>.trans (add_comm ..)) reg rad
  have h':m*a=(a+1)*h:=by
    apply mul_left_cancel₀ (mul_pos cp bp).ne'
    dsimp [g] at eq
    rw [D] at eq
    linear_combination eq
  have dv:a+1∣m:=⟨m-h,by linear_combination -h'⟩
  have bad:=Int.le_of_dvd mp dv
  omega
end SykoraFour

namespace SykoraTerminal
open OMA.S_oeis_a233592

private theorem discriminant {k:ℕ} (hk:1≤k) (hs:¬IsSquare k) (i:ℕ) :
    ∃ A B C J:ℤ, 0<A ∧ 0<C ∧
      (A:ℝ)*(r k i)^2=(B:ℝ)*r k i+C ∧ B^2+4*A*C=4*(k:ℤ)*J^2 :=by
  induction i with
  | zero=>
    exact ⟨1,0,k,1,by decide,by exact_mod_cast hk,by simp [r,Real.sq_sqrt (show 0≤(k:ℝ) by positivity)],by ring⟩
  | succ i ih=>
    obtain ⟨A,B,C,J,ap,cp,eqn,disc⟩:=ih
    let x:=r k i
    let w:=b k i
    change (A:ℝ)*x^2=(B:ℝ)*x+C at eqn
    have wr:0<w:=Sykora.digit_pos hk hs _
    have wp:0<(w:ℝ):=by exact_mod_cast wr
    have ar:0<(A:ℝ):=by exact_mod_cast ap
    have cr:0<(C:ℝ):=by exact_mod_cast cp
    have xp:0<x:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs i).2
    have lo:0<x-w:=sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) ((Sykora.orbit hk hs i).1.ne_int w).symm)
    have xb:0<(A:ℝ)*x-B:=by
      apply (mul_pos_iff_of_pos_left xp).mp
      nlinarith
    have aa:0<(B:ℝ)*w+C-A*w^2:=by
      nlinarith [mul_pos lo (show 0<(A:ℝ)*x-B+A*w by positivity)]
    refine ⟨B*w+C-A*w^2,w*(2*A*w-B),A*w^2,J*w,by exact_mod_cast aa,by positivity,?_,?_⟩
    · change ((B*w+C-A*w^2:ℤ):ℝ)*((w:ℝ)/(x-w))^2=
        ((w*(2*A*w-B):ℤ):ℝ)*((w:ℝ)/(x-w))+↑(A*w^2)
      push_cast
      field_simp [ne_of_gt lo]
      linear_combination -eqn
    · linear_combination w^2*disc

theorem terminal_field {k n q:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j) :
    k < (q+1)^2 ∧ IsSquare (k*q*(q+4)) :=by
  let x:=r k n
  have hmon:=Sykora.digit_mono hk hs (Nat.zero_le n)
  change b k 0 ≤ b k n at hmon
  rw [digit] at hmon
  have top:Real.sqrt (k:ℝ)<(q:ℝ)+1:=
    lt_of_lt_of_le (Int.lt_floor_add_one _) (by
      have h:(↑(b k 0):ℝ)≤(q:ℝ):=by exact_mod_cast hmon
      change (↑(b k 0):ℝ)+1≤(q:ℝ)+1;linarith)
  constructor
  · have r0:=Real.sqrt_nonneg (k:ℝ)
    have kk:=Real.sq_sqrt (show 0≤(k:ℝ) by positivity)
    have eq:(k:ℝ)<((q:ℝ)+1)^2:=by nlinarith [sq_lt_sq' (by linarith : -((q:ℝ)+1)<Real.sqrt (k:ℝ)) top]
    exact_mod_cast eq
  obtain ⟨A,B,C,J,ap,_,ep,disc⟩:=discriminant hk hs n
  change (A:ℝ)*x^2=(B:ℝ)*x+C at ep
  have eqn:=Sykora.fixed_quad hk hs per
  dsimp only at eqn
  rw [digit] at eqn
  push_cast at eqn
  change 1*x^2+ -(q:ℝ)*x+ -(q:ℝ)=0 at eqn
  have e:(↑(B-A*(q:ℤ)):ℝ)*x+↑(C-A*(q:ℤ))=0:=by
    push_cast
    linear_combination A*eqn-ep
  have b0:B-A*(q:ℤ)=0:=by
    by_contra ne
    apply (Sykora.orbit hk hs n).1.ne_rat (-((C-A*(q:ℤ):ℤ):ℚ)/(B-A*(q:ℤ):ℤ))
    push_cast
    apply (eq_div_iff (by exact_mod_cast ne : (B:ℝ)-A*q≠0)).mpr
    push_cast at e;linarith
  have c0:C-A*(q:ℤ)=0:=by rw [b0] at e;simp only [Int.cast_zero,zero_mul,zero_add] at e;exact_mod_cast e
  rw [sub_eq_zero.mp b0,sub_eq_zero.mp c0] at disc
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(2*(k:ℚ)*J)/A,?_⟩
  have ar:(A:ℚ)≠0:=by exact_mod_cast ap.ne'
  have dr: ((A:ℚ)*q)^2+4*A*(A*q)=4*(k:ℚ)*J^2:=by exact_mod_cast disc
  push_cast
  field_simp [ar]
  linear_combination dr
end SykoraTerminal


namespace SykoraTerminal
open OMA.S_oeis_a233592

/-- An integer square kq/(q+4) is incompatible with any irregular ending,
for either parity and without a bound on the preperiod. -/
theorem square_ratio {k n q M:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j)
    (ratio:k*q=M^2*(q+4)) :
    ∃ j:ℕ,q=2*j ∧ b k 0=M ∧ b k 1=j ∧ ∀ t≥2,b k t=q :=by
  have qp:0<q:=by have v:=Sykora.digit_pos hk hs n;rw [digit] at v;exact_mod_cast v
  have mp:0<M:=by
    by_contra! e
    have e':M=0:=by omega
    rw [e'] at ratio
    simp [Nat.ne_of_gt qp,show k≠0 by omega] at ratio
  have upper: k<(q+1)^2:=(SykoraTerminal.terminal_field hk hs digit per).1
  have Mq:M<q:=by
    by_contra! ge
    have z:q^2≤M^2:=Nat.pow_le_pow_left ge _
    nlinarith [Nat.mul_le_mul_right (q+4) z,Nat.mul_lt_mul_of_pos_right upper qp]
  have bound (i:ℕ):b k i≤q:=by
    obtain ⟨p,hp,H⟩:=per
    have stable (t:ℕ):b k (n+t*p)=q:=by
      induction t with
      | zero=>simpa using digit
      | succ t ih=>rw [Nat.succ_mul,←Nat.add_assoc,H _ (by omega),ih]
    exact (Sykora.digit_mono hk hs (by nlinarith : i≤n+i*p)).trans (le_of_eq (stable i))
  let z:=r k 0
  have zpos:0<z:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs 0).2
  have zs:z^2=(k:ℝ):=Real.sq_sqrt (by positivity)
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have mr:0<(M:ℝ):=by exact_mod_cast mp
  have rat:(k:ℝ)*q=(M:ℝ)^2*(q+4):=by exact_mod_cast ratio
  have sq:(z^2-(M:ℝ)^2)*q=4*M^2:=by rw [zs];linear_combination rat
  have low:(M:ℝ)<z:=by
    by_contra! he
    nlinarith [mul_nonpos_of_nonpos_of_nonneg
      (show z^2-(M:ℝ)^2≤0 by nlinarith [sq_le_sq' (by linarith : -(M:ℝ)≤z) he]) qr.le]
  have near:(q:ℝ)*(z-M)<2*M:=by
    apply (mul_lt_mul_iff_right₀ (show 0<z+(M:ℝ) by linarith)).mp
    nlinarith [mul_pos mr (sub_pos.mpr low)]
  have small:2*M≤q:=by
    by_contra! large
    have gap: q*(M+1)^2<k*q := by nlinarith [Nat.mul_le_mul_left (2*M) large]
    have above:M+1<z:=by
      have gg:(M+1)^2<k:=(Nat.mul_lt_mul_right qp).mp (by simpa [Nat.mul_comm] using gap)
      have gg':((M:ℝ)+1)^2<k:=by exact_mod_cast gg
      nlinarith [sq_nonneg (z-((M:ℝ)+1))]
    have less:z<(M:ℝ)+2:=by
      by_contra! h
      nlinarith [mul_nonneg qr.le (show 0≤z-M-2 by linarith),show (M:ℝ)<q by exact_mod_cast Mq]
    have floor:b k 0=M+1:=by
      apply Int.floor_eq_iff.mpr
      push_cast
      change (M:ℝ)+1≤z ∧ z<(M:ℝ)+1+1
      exact ⟨above.le,by linarith⟩
    have bx:=bound 1
    have bx':r k 1 < (q:ℝ)+1:=lt_of_lt_of_le (Int.lt_floor_add_one _) (by
      change (b k 1:ℝ)+1≤(q:ℝ)+1
      have e:(b k 1:ℝ)≤q:=by exact_mod_cast bx
      linarith)
    change (↑(b k 0):ℝ)/(z-b k 0)<(q:ℝ)+1 at bx'
    rw [floor] at bx'
    push_cast at bx'
    have bxx:=(div_lt_iff₀ (show 0<z-((M:ℝ)+1) by linarith)).mp bx'
    nlinarith [show (M:ℝ)<q by exact_mod_cast Mq]
  have z1:z<(M:ℝ)+1:=by
    by_contra! hn
    nlinarith [mul_nonneg qr.le (show 0≤z-M-1 by linarith),show 2*(M:ℝ)≤q by exact_mod_cast small]
  have f0:b k 0=M:=by
    apply Int.floor_eq_iff.mpr
    exact ⟨by exact_mod_cast low.le,by exact_mod_cast z1⟩
  let x:=r k 1
  have fx:x=(M:ℝ)/(z-M):=by
    change (↑(b k 0):ℝ)/(z-b k 0)=_
    rw [f0];norm_cast
  have xx:4*x^2=2*(q:ℝ)*x+q:=by
    rw [fx]
    field_simp [ne_of_gt (sub_pos.mpr low)]
    linear_combination -sq
  have px:0<x:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs 1).2
  have odd_false:¬Odd q:=by
    rintro ⟨w,hw⟩
    have qw:(q:ℝ)=2*w+1:=by exact_mod_cast hw
    have wp:0<w:=by omega
    have wr:0<(w:ℝ):=by exact_mod_cast wp
    have rel:(x-w)*(4*x+2)=4*x+1:=by rw [qw] at xx;linear_combination xx
    have del:0<x-(w:ℝ):=by
      apply (mul_pos_iff_of_pos_right (show 0<4*x+2 by linarith)).mp
      rw [rel];linarith
    have du:x<(w:ℝ)+1:=by
      by_contra! hn
      nlinarith [mul_nonneg (show 0≤x-w-1 by linarith) (show 0≤4*x+2 by linarith)]
    have digit1:b k 1=w:=Int.floor_eq_iff.mpr ⟨by exact_mod_cast (show (w:ℝ)≤x by linarith),by exact_mod_cast du⟩
    let y:=r k 2
    have yy:y=(w:ℝ)+w/(4*x+1):=by
      change (↑(b k 1):ℝ)/(x-b k 1)=_
      rw [digit1];push_cast;field_simp [ne_of_gt del,ne_of_gt (show 0<4*x+1 by linarith)]
      linear_combination -rel
    have part:0<(w:ℝ)/(4*x+1):=by positivity
    have su:(w:ℝ)/(4*x+1)<1:=(div_lt_one (by linarith)).mpr (by linarith)
    have digit2:b k 2=w:=by
      apply Int.floor_eq_iff.mpr
      change _≤y ∧ y<_
      rw [yy];push_cast;constructor <;> linarith
    have third:r k 3=4*x+1:=by
      change (↑(b k 2):ℝ)/(y-b k 2)=_
      rw [digit2,yy];push_cast;field_simp;ring
    have s3: q < b k 3 := by
      apply Int.add_one_le_iff.mp
      apply Int.le_floor.mpr
      rw [third];push_cast
      have one:(1:ℝ)≤w:=by exact_mod_cast wp
      linarith
    exact (not_lt_of_ge (bound 3)) s3
  obtain ⟨j,jj⟩:=Nat.not_odd_iff_even.mp odd_false
  have qj:q=2*j:=by omega
  let d:=k-M^2
  have g:M^2<k:=by
    have h: (M^2:ℝ)<k:=by nlinarith [mul_pos (sub_pos.mpr low) (show 0<z+(M:ℝ) by linarith)]
    exact_mod_cast h
  have kk:k=M^2+d:=by dsimp [d];omega
  have dpos:0<d:=by dsimp [d];omega
  have cap:d≤2*M:=by
    have e:(k:ℝ)<((M:ℝ)+1)^2:=by nlinarith [sq_lt_sq' (by linarith : -((M:ℝ)+1)<z) z1]
    have e':k<(M+1)^2:=by exact_mod_cast e
    nlinarith
  have dj:d*j=2*M^2:=by
    rw [qj,kk] at ratio
    nlinarith
  obtain ⟨h0,h1,tail⟩:=Sykora.explicit_two dpos cap dj
  rw [←kk] at h0 h1 tail
  exact ⟨j,qj,h0,h1,fun t ht=>qj ▸ tail t ht⟩
end SykoraTerminal
namespace SykoraTerminal
open OMA.S_oeis_a233592

/-- Squarefreeness is needed only after canceling the common divisor of
the terminal digit q and q+4. -/
theorem reduced_squarefree_terminal {k n q:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j)
    (hf:Squarefree ((q+4)/Nat.gcd q 4)) :
    ∃ M j:ℕ,q=2*j ∧ b k 0=M ∧ b k 1=j ∧ ∀ t≥2,b k t=q :=by
  let g:=Nat.gcd q 4
  let e:=q/g
  let d:=(q+4)/g
  have dg:g∣q:=Nat.gcd_dvd_left q 4
  have dg':g∣q+4:=dvd_add dg (Nat.gcd_dvd_right q 4)
  have hq:g*e=q:=Nat.mul_div_cancel' dg
  have hd:g*d=q+4:=Nat.mul_div_cancel' dg'
  have gp:0<g:=Nat.gcd_pos_of_pos_right q (by decide)
  have dp:0<d:=by
    apply Nat.pos_of_ne_zero
    intro hd0
    rw [hd0,mul_zero] at hd
    omega
  obtain ⟨W,eqn⟩:=(SykoraTerminal.terminal_field hk hs digit per).2
  have eq':g^2*(k*e*d)=W*W:=by rw [←eqn,←hd,←hq];ring
  have sq:IsSquare (k*e*d):=by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(W:ℚ)/g,?_⟩
    push_cast
    have nz:(g:ℚ)≠0:=by exact_mod_cast gp.ne'
    field_simp [nz]
    exact_mod_cast (by linear_combination eq' : k*e*d*g^2=W^2)
  obtain ⟨s,ss⟩:=sq
  have div:d∣s:=(hf.dvd_pow_iff_dvd (n:=2) (by decide)).mp ⟨k*e,by rw [pow_two,←ss];ring⟩
  obtain ⟨M,hm⟩:=div
  rw [hm] at ss
  have m:k*e=M^2*d:=Nat.eq_of_mul_eq_mul_right dp (by linear_combination ss)
  obtain ⟨j,jq,j0,j1,tail⟩:=square_ratio hk hs digit per (M:=M) (by
    rw [←hd,←hq]
    linear_combination g*m)
  exact ⟨M,j,jq,j0,j1,tail⟩
end SykoraTerminal

namespace OMA.R_oeis_a233592_R1
open Sykora OMA.S_oeis_a233592


/-- In the distinguished case there is at most one ending per word, given
by explicit rational functions of its continuant entries. -/
def H1 : Prop := ∀ (m d n : ℕ) (w A B C D : ℕ → ℤ), 0 < d → d ≤ 2*m → 5 ≤ n →
  w 0 = m → (∀ i < n, 0 < w i ∧ (i+1 < n → w i ≤ w (i+1))) →
  A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1 →
  (∀ i<n, A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
    C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i) →
  let E := A n*D n+B n*C n
  let G := 2*B n*D n
  let H := 2*A n*C n
  let δ := |A n*D n-B n*C n|
  let t := G / δ
  let q := (H*t)/(E+δ)
  δ ∣ G → E+δ ∣ H*t → w (n-1) ≤ t → t < q →
  ((m^2+d:ℕ):ℤ)*C n*(C n*t+2*D n) = A n*(A n*t+2*B n) →
  ¬ Squarefree ((q.toNat+4)/Nat.gcd q.toNat 4) → d ∣ 2*m^2

/-- For all other endings the possible positive W form a finite divisor list
depending only on the prescribed word, before any final digit is chosen. -/
def H2 : Prop := ∀ (m d n : ℕ) (w A B C D : ℕ → ℤ), 0 < d → d ≤ 2*m → 4 ≤ n →
  w 0 = m → (∀ i < n, 0 < w i ∧ (i+1 < n → w i ≤ w (i+1))) →
  A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1 →
  (∀ i<n, A (i+1)=A i*w i+B i ∧ B (i+1)=A i*w i ∧
    C (i+1)=C i*w i+D i ∧ D (i+1)=C i*w i) →
  let E := A n*D n+B n*C n
  let G := 2*B n*D n
  let H := 2*A n*C n
  let δ := |A n*D n-B n*C n|
  ∀ W : ℤ, 0 < W → W ∣ H*G^2 → E ∣ W-G →
  let t := (W-G)/E
  let q := (H*t^2)/W
  δ*t ≠ G → W ∣ H*t^2 → w (n-1) ≤ t → t < q →
  ((m^2+d:ℕ):ℤ)*C n*(C n*t+2*D n) = A n*(A n*t+2*B n) →
  ¬ Squarefree ((q.toNat+4)/Nat.gcd q.toNat 4) → d ∣ 2*m^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233592.main := by
  classical
  intro regular other k hk hs eventually
  let m := k.sqrt
  let d := k-m^2
  have mb : m^2 ≤ k := Nat.le_sqrt'.mp (le_refl m)
  have kv : m^2+d=k := Nat.add_sub_of_le mb
  have dh : 0<d := by
    by_contra! bad
    have : d=0 := by omega
    exact hs ⟨m,by simpa [this,pow_two] using kv.symm⟩
  have du : d≤2*m := by
    have lt : k<(m+1)^2 := Nat.lt_succ_sqrt' k
    nlinarith
  let P (i:ℕ) := ∃ p>0, ∀ j≥i, b k (j+p)=b k j
  change ∃ N, P N at eventually
  let N:=Nat.find eventually
  have hp : P N := Nat.find_spec eventually
  by_cases small : N≤4
  · obtain ⟨p,pp,has⟩:=hp
    exact ⟨1,by decide, SykoraFour.four_to_two hk hs ⟨p,pp,fun i hi=>has i (by omega)⟩⟩
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  have n4 : 4≤n := by omega
  have pn : P (n+1) := by rw [← Nat.succ_eq_add_one,← hn]; exact hp
  let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) n
  let t := b k n
  let q := b k (n+1)
  have qpos:0<q:=digit_pos hk hs _
  have qq:(q.toNat:ℤ)=q:=Int.toNat_of_nonneg qpos.le
  by_cases easy:Squarefree ((q.toNat+4)/Nat.gcd q.toNat 4)
  · obtain ⟨_,_,_,_,_,tail⟩:=SykoraTerminal.reduced_squarefree_terminal hk hs (n:=n+1) (q:=q.toNat) qq.symm pn easy
    exact ⟨1,by decide,fun j hj=>(tail _ (by omega)).trans (tail _ hj).symm⟩
  have mon := digit_mono hk hs
  have tq : t<q := by
    have le : t ≤ q := mon (Nat.le_succ n)
    apply lt_of_le_of_ne le
    intro eq
    have prev := previous_period hk hs pn eq
    have := Nat.find_min' eventually prev
    change N ≤ n at this
    omega
  have tpos : 0<t := digit_pos hk hs n
  have det : 0<(|M.1*M.2.2.2-M.2.1*M.2.2.1|) := abs_pos.mpr (determinant (digit_pos hk hs) n)
  have pos := positive_entries (digit_pos hk hs) (n-2)
  rw [show n-2+2=n by omega] at pos
  obtain ⟨a,b₀,c,e⟩ := pos
  have epos : 0<(M.1*M.2.2.2+M.2.1*M.2.2.1) := by dsimp only [M]; positivity
  have gpos : 0<(2*M.2.1*M.2.2.2) := by dsimp only [M]; positivity
  have word : b k 0=m ∧ ∀ i<n, 0<b k i ∧ (i+1<n → b k i≤b k (i+1)) := ⟨by simpa only [← kv] using first_digit dh du,
    fun i _=>⟨digit_pos hk hs i,fun _=>mon (Nat.le_succ i)⟩⟩
  let A' (i:ℕ):=((fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) i).1
  let B' (i:ℕ):=((fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) i).2.1
  let C' (i:ℕ):=((fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) i).2.2.1
  let D' (i:ℕ):=((fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) i).2.2.2
  have init : A' 0=1 ∧ B' 0=0 ∧ C' 0=0 ∧ D' 0=1 := ⟨rfl,rfl,rfl,rfl⟩
  have update (i:ℕ) (_ : i<n) :
      A' (i+1)=A' i*b k i+B' i ∧ B' (i+1)=A' i*b k i ∧
      C' (i+1)=C' i*b k i+D' i ∧ D' (i+1)=C' i*b k i := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨rad,tel⟩ := terminal_eqs hk hs n pn
  change q*((M.1*M.2.2.2+M.2.1*M.2.2.1)*t+(2*M.2.1*M.2.2.2))=(2*M.1*M.2.2.1)*t^2 at tel
  change (k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) at rad
  have g (h : d ∣ 2*m^2) := (two_iff dh du).2 h
  apply (show (d ∣ 2*m^2) → P 2 from fun h=>by simpa only [kv] using g h)
  have last : b k (n-1) ≤ t := mon (Nat.sub_le ..)
  by_cases spec : (|M.1*M.2.2.2-M.2.1*M.2.2.1|)*t=(2*M.2.1*M.2.2.2)
  · have n5 : 5≤n := by
      by_contra! no
      have nn:n=4:=by omega
      apply SykoraFour.regular_four_impossible (b k) (digit_pos hk hs) mon t k
      · simpa only [M,nn] using spec
      · simpa only [M,nn] using rad
    have tval : (2*M.2.1*M.2.2.2)/(|M.1*M.2.2.2-M.2.1*M.2.2.1|)=t := by rw [←spec,Int.mul_ediv_cancel_left _ (ne_of_gt det)]
    have eq : q*((M.1*M.2.2.2+M.2.1*M.2.2.1)+(|M.1*M.2.2.2-M.2.1*M.2.2.1|))=(2*M.1*M.2.2.1)*t := by
      apply mul_right_cancel₀ (ne_of_gt tpos)
      linear_combination tel + q*spec
    have qval := Int.ediv_eq_of_eq_mul_left (ne_of_gt (add_pos epos det)) eq.symm
    have R:=regular m d n (b k) A' B' C' D' dh du n5 word.1 word.2 init update
    change (|M.1*M.2.2.2-M.2.1*M.2.2.1|)∣(2*M.2.1*M.2.2.2) → (M.1*M.2.2.2+M.2.1*M.2.2.1)+(|M.1*M.2.2.2-M.2.1*M.2.2.1|)∣(2*M.1*M.2.2.1)*((2*M.2.1*M.2.2.2)/(|M.1*M.2.2.2-M.2.1*M.2.2.1|)) → b k (n-1) ≤ (2*M.2.1*M.2.2.2)/(|M.1*M.2.2.2-M.2.1*M.2.2.1|) →
      (2*M.2.1*M.2.2.2)/(|M.1*M.2.2.2-M.2.1*M.2.2.1|) < (2*M.1*M.2.2.1)*((2*M.2.1*M.2.2.2)/(|M.1*M.2.2.2-M.2.1*M.2.2.1|))/((M.1*M.2.2.2+M.2.1*M.2.2.1)+(|M.1*M.2.2.2-M.2.1*M.2.2.1|)) →
      ((m^2+d:ℕ):ℤ)*M.2.2.1*(M.2.2.1*((2*M.2.1*M.2.2.2)/(|M.1*M.2.2.2-M.2.1*M.2.2.1|))+2*M.2.2.2) = M.1*(M.1*((2*M.2.1*M.2.2.2)/(|M.1*M.2.2.2-M.2.1*M.2.2.1|))+2*M.2.1) → _ at R
    dsimp only [M,t,q] at tval qval
    dsimp only [A',B',C',D',M,t,q] at R
    simp only [tval,qval] at R
    exact R ⟨t,spec.symm⟩ ⟨q,by linarith only [eq,mul_comm q ((M.1*M.2.2.2+M.2.1*M.2.2.1)+(|M.1*M.2.2.2-M.2.1*M.2.2.1|))]⟩ last tq (by rw [kv];exact rad) easy
  · let W:=(M.1*M.2.2.2+M.2.1*M.2.2.1)*t+(2*M.2.1*M.2.2.2)
    have wp : 0<W := add_pos (mul_pos epos tpos) gpos
    have tval : (W-(2*M.2.1*M.2.2.2))/(M.1*M.2.2.2+M.2.1*M.2.2.1)=t := by simp [W,Int.mul_ediv_cancel_left _ (ne_of_gt epos)]
    have qval : (2*M.1*M.2.2.1)*t^2/W=q := Int.ediv_eq_of_eq_mul_left (ne_of_gt wp) tel.symm
    have R:=other m d n (b k) A' B' C' D' dh du n4 word.1 word.2 init update W wp (divisor_sieve tel) (show (M.1*M.2.2.2+M.2.1*M.2.2.1) ∣ W-(2*M.2.1*M.2.2.2) from ⟨t,by dsimp [W];ring⟩)
    change (|M.1*M.2.2.2-M.2.1*M.2.2.1|)*((W-(2*M.2.1*M.2.2.2))/(M.1*M.2.2.2+M.2.1*M.2.2.1)) ≠ (2*M.2.1*M.2.2.2) → W ∣ (2*M.1*M.2.2.1)*((W-(2*M.2.1*M.2.2.2))/(M.1*M.2.2.2+M.2.1*M.2.2.1))^2 →
      b k (n-1) ≤ (W-(2*M.2.1*M.2.2.2))/(M.1*M.2.2.2+M.2.1*M.2.2.1) → (W-(2*M.2.1*M.2.2.2))/(M.1*M.2.2.2+M.2.1*M.2.2.1) < (2*M.1*M.2.2.1)*((W-(2*M.2.1*M.2.2.2))/(M.1*M.2.2.2+M.2.1*M.2.2.1))^2/W →
      ((m^2+d:ℕ):ℤ)*M.2.2.1*(M.2.2.1*((W-(2*M.2.1*M.2.2.2))/(M.1*M.2.2.2+M.2.1*M.2.2.1))+2*M.2.2.2) = M.1*(M.1*((W-(2*M.2.1*M.2.2.2))/(M.1*M.2.2.2+M.2.1*M.2.2.1))+2*M.2.1) → _ at R
    dsimp only [W,M,t,q] at tval qval
    dsimp only [A',B',C',D',W,M,t,q] at R
    simp only [tval,qval] at R
    exact R spec ⟨q,by rw [←tel];ring⟩ last tq (by rw [kv];exact rad) easy
end OMA.R_oeis_a233592_R1
