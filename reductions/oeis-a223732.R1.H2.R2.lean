import OMAReductions.R_oeis_a223732_R1

/-!
Two integral reflections classify the residue 2 modulo 3 in A223732.
A primitive triple can be signed and ordered so that 3 divides x+y and z.
Reflection in the diagonal replaces each coordinate by twice the mean minus
that coordinate. Reflecting both (x,y,z) and (x,y,-z) gives two linear
constraints if the original positive unordered representation is unique.
-/
namespace A223732Three
open OMA.S_oeis_a223732

private theorem moment {n : ℕ} (ht : IsTerm n) {a b c : ℕ} (src : (a,b,c)∈reps n)
    (x y z : ℤ) (nz : x≠0 ∧ y≠0 ∧ z≠0) (pr : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (eq : x^2+y^2+z^2=(n:ℤ)) : x^4+y^4+z^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4 := by
  have un : (reps n).Subsingleton := Set.encard_le_one_iff_subsingleton.mp ht.2.le
  have ordered (i j k : ℕ) (pi : 0 < i) (ij : i≤j) (jk : j≤k) (N : i^2+j^2+k^2=n)
      (P : ∀ p : ℕ, p.Prime → p∣i → p∣j → p∣k → False) :
      i^4+j^4+k^4=a^4+b^4+c^4 := by
    have gcd : i.gcd (j.gcd k)=1 := by
      by_contra h
      obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd h
      rcases Nat.dvd_gcd_iff.mp pd with ⟨di,djk⟩
      exact P p pp di (Nat.dvd_gcd_iff.mp djk).1 (Nat.dvd_gcd_iff.mp djk).2
    have U := un (show (i,j,k)∈reps n from ⟨pi,ij,jk,N,gcd⟩) src
    have E := Prod.mk.inj U
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj E.2
    rw [E.1]
  have abs4 (v:ℤ) : (v.natAbs:ℤ)^4=v^4 := by
    rw [show 4=2*2 by decide,pow_mul,pow_mul]; simp
  have normNat : x.natAbs^2+y.natAbs^2+z.natAbs^2=n := by
    exact_mod_cast (show (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2=n by simpa using eq)
  have pos (v : ℤ) (h : v≠0) : 0<v.natAbs := Int.natAbs_pos.mpr h
  have P : ∀ p : ℕ, p.Prime → p∣x.natAbs → p∣y.natAbs → p∣z.natAbs → False :=
    fun p hp h i j => pr p hp (Int.natCast_dvd.mpr h) (Int.natCast_dvd.mpr i) (Int.natCast_dvd.mpr j)
  have sum : x.natAbs^4+y.natAbs^4+z.natAbs^4=a^4+b^4+c^4 := by
    have order : (x.natAbs≤y.natAbs ∧ y.natAbs≤z.natAbs) ∨ (x.natAbs≤z.natAbs ∧ z.natAbs≤y.natAbs) ∨ (y.natAbs≤x.natAbs ∧ x.natAbs≤z.natAbs) ∨ (y.natAbs≤z.natAbs ∧ z.natAbs≤x.natAbs) ∨ (z.natAbs≤x.natAbs ∧ x.natAbs≤y.natAbs) ∨ (z.natAbs≤y.natAbs ∧ y.natAbs≤x.natAbs) := by omega
    rcases order with h|h|h|h|h|h
    · have H := ordered x.natAbs y.natAbs z.natAbs (pos x nz.1) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp ha hb hc)
      omega
    · have H := ordered x.natAbs z.natAbs y.natAbs (pos x nz.1) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp ha hc hb)
      omega
    · have H := ordered y.natAbs x.natAbs z.natAbs (pos y nz.2.1) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp hb ha hc)
      omega
    · have H := ordered y.natAbs z.natAbs x.natAbs (pos y nz.2.1) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp hc ha hb)
      omega
    · have H := ordered z.natAbs x.natAbs y.natAbs (pos z nz.2.2) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp hb hc ha)
      omega
    · have H := ordered z.natAbs y.natAbs x.natAbs (pos z nz.2.2) h.1 h.2 (by omega)
        (fun p hp ha hb hc => P p hp hc hb ha)
      omega
  have I : (x.natAbs:ℤ)^4+(y.natAbs:ℤ)^4+(z.natAbs:ℤ)^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4 := by exact_mod_cast sum
  simpa only [abs4] using I

private theorem reflect {n : ℕ} {a b c : ℕ} (ht : IsTerm n) (src : (a,b,c)∈reps n)
    (cl : n%3=2) (x y z : ℤ) (sum3 : 3∣x+y+z) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (N : x^2+y^2+z^2=(n:ℤ)) (Q : x^4+y^4+z^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4) :
    x+y+z=0 ∨ 2*x=y+z ∨ 2*y=x+z ∨ 2*z=x+y ∨ x=2*y+2*z ∨ y=2*x+2*z ∨ z=2*x+2*y := by
  obtain ⟨m,M⟩ := sum3
  let X := 2*m-x
  let Y := 2*m-y
  let Z := 2*m-z
  have zval : z=3*m-x-y := by omega
  have E : X^2+Y^2+Z^2=(n:ℤ) := by dsimp [X,Y,Z]; rw [← N,zval]; ring
  have prime : ∀ p : ℕ, p.Prime → (p:ℤ)∣X → (p:ℤ)∣Y → (p:ℤ)∣Z → False := by
    intro p hp dx dy dz
    have three : ¬ (p:ℤ)∣3 := by
      intro d3
      have p3 : p∣3 := by exact_mod_cast d3
      have pe : p=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp p3 |>.resolve_left hp.ne_one
      subst p
      obtain ⟨i,I⟩ := dx
      obtain ⟨j,J⟩ := dy
      obtain ⟨k,K⟩ := dz
      have div : (3:ℤ) ∣ (n:ℤ) := ⟨3*(i^2+j^2+k^2),by rw [← E,I,J,K]; ring⟩
      have dn : 3∣n := by exact_mod_cast div
      omega
    have iz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have transfer (v : ℤ) (hh : (p:ℤ) ∣ 3*v) : (p:ℤ)∣v := (iz.dvd_mul.mp hh).resolve_left three
    obtain ⟨i,I⟩ := dx
    obtain ⟨j,J⟩ := dy
    obtain ⟨k,K⟩ := dz
    have invert (A B C t u v : ℤ) (F : 3*t= -A+2*B+2*C)
        (fa : A=(p:ℤ)*u) (fb : B=(p:ℤ)*v) {w : ℤ} (fc : C=(p:ℤ)*w) : (p:ℤ)∣t := by
      apply transfer
      exact ⟨-u+2*v+2*w,by rw [F,fa,fb,fc]; ring⟩
    apply P p hp
    · exact invert X Y Z x i j (by dsimp [X,Y,Z]; omega) I J K
    · exact invert Y X Z y j i (by dsimp [X,Y,Z]; omega) J I K
    · exact invert Z X Y z k i (by dsimp [X,Y,Z]; omega) K I J
  by_cases zero : X=0 ∨ Y=0 ∨ Z=0
  · dsimp [X,Y,Z] at zero; omega
  have W := moment ht src X Y Z (by tauto) prime E
  have EQ : X^4+Y^4+Z^4=x^4+y^4+z^4 := W.trans Q.symm
  have identity : X^4+Y^4+Z^4-(x^4+y^4+z^4) = -24*m*(x-m)*(y-m)*(z-m) := by
    dsimp [X,Y,Z]; rw [zval]; ring
  rw [EQ,sub_self] at identity
  have zeroProd := identity.symm
  simp only [mul_eq_zero] at zeroProd
  omega

private theorem line_norm (x y z t u v w : ℤ) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (X : x=t*u) (Y : y=t*v) (Z : z=t*w) :
    x^2+y^2+z^2 = u^2+v^2+w^2 := by
  have unit : t.natAbs=1 := by
    by_contra h
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd h
    have dt := Int.natCast_dvd.mpr pd
    rw [X,Y,Z] at P
    exact P p pp (dt.mul_right _) (dt.mul_right _) (dt.mul_right _)
  have tunit := Int.natAbs_eq t
  rw [unit] at tunit
  rcases tunit with h|h <;> norm_num at h <;> subst t <;> rw [X,Y,Z] <;> simp

private theorem bounded_line (x y z t u v w : ℤ) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (X : x=t*u) (Y : y=t*v) (Z : z=t*w) (bound : u^2+v^2+w^2≤65) :
    x^2+y^2+z^2 ≤ 65 :=
  (line_norm x y z t u v w P X Y Z).le.trans bound

private theorem planes_bound (x y z : ℤ) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (plus : x+y+z=0 ∨ 2*x=y+z ∨ 2*y=x+z ∨ 2*z=x+y ∨ x=2*y+2*z ∨ y=2*x+2*z ∨ z=2*x+2*y) (minus : x+y+(-z)=0 ∨ 2*x=y+(-z) ∨ 2*y=x+(-z) ∨ 2*(-z)=x+y ∨ x=2*y+2*(-z) ∨ y=2*x+2*(-z) ∨ (-z)=2*x+2*y) : x^2+y^2+z^2 ≤ 65 := by
  rcases plus with A|A|A|A|A|A|A <;> rcases minus with B|B|B|B|B|B|B
  · exact bounded_line x y z ((-1)*x) (-1) 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-2) (-1) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 2 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) (-4) 1 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 4 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-2) (-1) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) (-2) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 5 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+1*z) (-4) (-5) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) (-2) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 4 (-6) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 2 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) 2 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-5) (-1) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) 2 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y+(-1)*z) 5 4 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) (-4) 1 6 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 5 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-5) (-1) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+1*z) 2 4 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+1*z) (-4) (-2) (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) (-4) 1 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+(-1)*z) (-4) (-5) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) 2 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+(-1)*z) 2 4 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) (-2) (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y+(-1)*z) (-2) 2 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y+(-1)*z) (-2) 5 (-6) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 4 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) (-2) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y+1*z) 5 4 (-3) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x+(-1)*z) (-4) (-2) 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y+1*z) (-2) 2 3 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x) 1 2 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x+1*z) (-5) 2 6 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 1 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*x) (-1) 4 6 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*y) (-4) 1 (-6) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y+1*z) (-2) 5 6 P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z (1*x+(-1)*z) (-5) 2 (-6) P (by omega) (by omega) (by omega) (by decide)
  · exact bounded_line x y z ((-1)*y) 1 (-1) 0 P (by omega) (by omega) (by omega) (by decide)

private theorem original_prime {a b c n : ℕ} (src : (a,b,c)∈reps n) : ∀ p : ℕ, p.Prime → (p:ℤ)∣(a:ℤ) → (p:ℤ)∣(b:ℤ) → (p:ℤ)∣(c:ℤ) → False := by
  intro p hp ha hb hc
  have A : p∣a := by exact_mod_cast ha
  have B : p∣b := by exact_mod_cast hb
  have C : p∣c := by exact_mod_cast hc
  have G := Nat.dvd_gcd A (Nat.dvd_gcd B C)
  have eq := src.2.2.2.2
  change Nat.gcd a (Nat.gcd b c)=1 at eq
  rw [eq] at G; exact hp.not_dvd_one G

private theorem choose_signs {n a b c : ℕ} (src : (a,b,c)∈reps n) (cl : n%3=2) :
    ∃ x y z : ℤ, 3∣x+y ∧ 3∣z ∧ (∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False) ∧
      x^2+y^2+z^2=(n:ℤ) ∧ x^4+y^4+z^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4 := by
  have N := src.2.2.2.1
  change a^2+b^2+c^2=n at N
  have NZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=n := by exact_mod_cast N
  have P := original_prime src
  have table : ∀ i : ℕ, i<3 → ∀ j : ℕ, j<3 → ∀ k : ℕ, k<3 → (i^2+j^2+k^2)%3=2 → (k=0 ∧ (i+j)%3=0) ∨ (k=0 ∧ i=j) ∨ (j=0 ∧ (i+k)%3=0) ∨ (j=0 ∧ i=k) ∨ (i=0 ∧ (j+k)%3=0) ∨ (i=0 ∧ j=k) := by
    intro i hi j hj k hk h
    interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at *
  have red (x : ℕ) : x ≡ x%3 [MOD 3] := by simp [Nat.ModEq]
  have R := (((red a).pow 2).add ((red b).pow 2)).add ((red c).pow 2)
  change (a^2+b^2+c^2)%3 = _ at R
  have cl' := table (a%3) (by omega) (b%3) (by omega) (c%3) (by omega) (R.symm.trans (by rw [N]; exact cl))
  rcases cl' with h|h|h|h|h|h
  · refine ⟨(a:ℤ),(b:ℤ),(c:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp A B C
    · linarith only [NZ]
    · ring
  · refine ⟨(a:ℤ),-(b:ℤ),(c:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp A (dvd_neg.mp B) C
    · linarith only [NZ]
    · ring
  · refine ⟨(a:ℤ),(c:ℤ),(b:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp A C B
    · linarith only [NZ]
    · ring
  · refine ⟨(a:ℤ),-(c:ℤ),(b:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp A C (dvd_neg.mp B)
    · linarith only [NZ]
    · ring
  · refine ⟨(b:ℤ),(c:ℤ),(a:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp C A B
    · linarith only [NZ]
    · ring
  · refine ⟨(b:ℤ),-(c:ℤ),(a:ℤ),by omega,by omega,?_,?_,?_⟩
    · exact fun p hp A B C => P p hp C A (dvd_neg.mp B)
    · linarith only [NZ]
    · ring

/-- Above 65, a number congruent to 2 modulo 3 never has just one primitive
unordered representation by three positive squares. -/
theorem upper (n : ℕ) (cl : n%3=2) (ht : IsTerm n) : n≤65 := by
  obtain ⟨⟨a,b,c⟩,uniq⟩ := Set.encard_eq_one.mp ht.2
  have src : (a,b,c)∈reps n := by rw [uniq]; exact Set.mem_singleton _
  obtain ⟨x,y,z,s,d,P,N,Q⟩ := choose_signs src cl
  have F := reflect ht src cl x y z (by exact dvd_add s d) P N Q
  have G := reflect ht src cl x y (-z) (by exact dvd_add s (dvd_neg.mpr d))
    (fun p hp A B C => P p hp A B (dvd_neg.mp C))
    (by simpa using N) (by linear_combination Q)
  have bd := planes_bound x y z P F G
  omega

/-- Complete classification in the residue class 2 modulo 3. -/
theorem exact_list (n : ℕ) (cl : n%3=2) : IsTerm n ↔
    n∈({11,14,17,26,29,35,50,53,65} : Finset ℕ) := by
  let cube := (Finset.range 9) ×ˢ ((Finset.range 9) ×ˢ (Finset.range 9))
  let points (s : ℕ) := cube.filter fun (t : ℕ × ℕ × ℕ) =>
    0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧
    t.1^2+t.2.1^2+t.2.2^2=s ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1
  have translate (s : ℕ) (h : s≤65) : reps s = (↑(points s) : Set (ℕ×ℕ×ℕ)) := by
    ext ⟨a,b,c⟩
    simp only [reps,Set.mem_ofPred_eq,Finset.mem_coe,points,Finset.mem_filter,cube,
      Finset.mem_product,Finset.mem_range]
    constructor
    · intro H
      have lim (t : ℕ) (hh : t^2 ≤ s) : t<9 := by
        by_contra! high
        have E : 9^2≤t^2 := Nat.pow_le_pow_left high 2
        omega
      exact ⟨⟨lim a (by omega),lim b (by omega),lim c (by omega)⟩,H⟩
    · exact fun H => H.2
  have census (s : ℕ) (bound : s≤65) (sc : s%3=2) : (points s).card=1 ↔
      s∈({11,14,17,26,29,35,50,53,65} : Finset ℕ) := by
    have cases : s=2 ∨ s=5 ∨ s=8 ∨ s=11 ∨ s=14 ∨ s=17 ∨ s=20 ∨ s=23 ∨ s=26 ∨ s=29 ∨ s=32 ∨ s=35 ∨ s=38 ∨ s=41 ∨ s=44 ∨ s=47 ∨ s=50 ∨ s=53 ∨ s=56 ∨ s=59 ∨ s=62 ∨ s=65 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel
  by_cases high : n≤65
  · have pos : 0<n := by omega
    change (0<n ∧ (reps n).encard=1) ↔ _
    rw [translate n high,Set.encard_coe_eq_coe_finsetCard]
    simpa [pos] using (census n high cl)
  · constructor
    · intro t; exact False.elim (high (upper n cl t))
    · intro mem
      simp at mem; omega

/-- Rotating two coordinates using the 3-4-5 triangle. If a transformation
is integral, primitivity persists away from 5. A unique representation
forces the pair into one of six rational slopes. -/
private theorem five_obstruction {n a b c : ℕ} (src : (a,b,c)∈reps n) (ht : IsTerm n)
    (cl : n%5=1 ∨ n%5=4) (x y z : ℤ) (nz : z≠0) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (N : x^2+y^2+z^2=(n:ℤ)) (Q : x^4+y^4+z^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4)
    (I : 5∣3*x+4*y) (J : 5∣-4*x+3*y) : 3*x+4*y=0 ∨ -4*x+3*y=0 ∨ 2*y=x ∨ y= -2*x ∨ y=3*x ∨ 3*y= -x := by
  obtain ⟨X,F⟩ := I
  obtain ⟨Y,G⟩ := J
  have Xinv : 5*x=3*X-4*Y := by omega
  have Yinv : 5*y=4*X+3*Y := by omega
  have R : X^2+Y^2+z^2=(n:ℤ) := by
    have E : (5*X)^2+(5*Y)^2=25*(x^2+y^2) := by rw [← F,← G]; ring
    nlinarith only [E,N]
  have prim : ∀ p : ℕ, p.Prime → (p:ℤ)∣X → (p:ℤ)∣Y → (p:ℤ)∣z → False := by
    intro p hp hX hY hZ
    have non : ¬(p:ℤ)∣5 := by
      intro hd
      have d : p∣5 := by exact_mod_cast hd
      have pe := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp d).resolve_left hp.ne_one
      subst p
      obtain ⟨i,E⟩ := hX
      obtain ⟨j,L⟩ := hY
      obtain ⟨k,M⟩ := hZ
      have div : (5:ℤ)∣(n:ℤ) := ⟨5*(i^2+j^2+k^2),by rw [← R,E,L,M]; ring⟩
      have : 5∣n := by exact_mod_cast div
      omega
    have pp := Nat.prime_iff_prime_int.mp hp
    obtain ⟨i,A⟩ := hX
    obtain ⟨j,B⟩ := hY
    apply P p hp _ _ hZ
    · apply (pp.dvd_mul.mp (show (p:ℤ)∣5*x from ⟨3*i-4*j,by rw [Xinv,A,B]; ring⟩)).resolve_left non
    · apply (pp.dvd_mul.mp (show (p:ℤ)∣5*y from ⟨4*i+3*j,by rw [Yinv,A,B]; ring⟩)).resolve_left non
  by_cases bad : X=0 ∨ Y=0
  · omega
  have E := (moment ht src X Y z (by tauto) prim R).trans Q.symm
  have ident : (3*x+4*y)^4+(-4*x+3*y)^4-625*(x^4+y^4)=
      (-48)*(2*y-x)*(y+2*x)*(y-3*x)*(3*y+x) := by ring
  have zero : (3*x+4*y)^4+(-4*x+3*y)^4-625*(x^4+y^4)=0 := by rw [F,G]; nlinarith only [E]
  rw [zero] at ident
  have h := ident.symm
  simp only [mul_eq_zero] at h
  omega

private theorem pair_bounds {n a b c : ℕ} (src : (a,b,c)∈reps n) (ht : IsTerm n)
    (cl : n%5=1 ∨ n%5=4) (x y z : ℕ) (pos : 0<x ∧ 0<y ∧ 0<z)
    (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣(x:ℤ) → (p:ℤ)∣(y:ℤ) → (p:ℤ)∣(z:ℤ) → False)
    (N : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=(n:ℤ))
    (Q : (x:ℤ)^4+(y:ℤ)^4+(z:ℤ)^4=(a:ℤ)^4+(b:ℤ)^4+(c:ℤ)^4) :
    (¬(5∣x ∧ 5∣y)) ∧ ((x^2+y^2)%5=0 → 4*y=3*x ∨ 3*y=4*x ∨ 2*y=1*x ∨ 1*y=2*x ∨ 3*y=1*x ∨ 1*y=3*x) := by
  have plus (i : (5:ℤ)∣3*(x:ℤ)+4*y) (j : (5:ℤ)∣-4*(x:ℤ)+3*y) :=
    five_obstruction src ht cl x y z (by omega) P N Q i j
  have minus (i : (5:ℤ)∣3*(x:ℤ)+4*(-(y:ℤ))) (j : (5:ℤ)∣-4*(x:ℤ)+3*(-(y:ℤ))) :=
    five_obstruction src ht cl x (-(y:ℤ)) z (by omega)
      (fun p hp A B C => P p hp A (dvd_neg.mp B) C)
      (by linear_combination N) (by linear_combination Q) i j
  constructor
  · rintro ⟨hx,hy⟩
    have X : (5:ℤ)∣(x:ℤ) := by exact_mod_cast hx
    have Y : (5:ℤ)∣(y:ℤ) := by exact_mod_cast hy
    have h1 := plus (by omega) (by omega)
    have h2 := minus (by omega) (by omega)
    omega
  · intro cls
    have tab : ∀ i : Fin 5, ∀ j : Fin 5, (i.val^2+j.val^2)%5=0 →
        ((3*i.val+4*j.val)%5=0 ∧ (i.val+3*j.val)%5=0) ∨
        ((3*i.val+j.val)%5=0 ∧ (i.val+2*j.val)%5=0) := by decide
    have red (v : ℕ) : v ≡ v%5 [MOD 5] := by simp [Nat.ModEq]
    have h := ((red x).pow 2).add ((red y).pow 2)
    change (x^2+y^2)%5 = _ at h
    have pick := tab ⟨x%5,by omega⟩ ⟨y%5,by omega⟩ (h.symm.trans cls)
    dsimp at pick
    rcases pick with h|h
    · have o := plus (by omega) (by omega); omega
    · have o := minus (by omega) (by omega); omega

private theorem five_lines (x y z : ℤ) (P : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False)
    (A : 4*y=3*x ∨ 3*y=4*x ∨ 2*y=1*x ∨ 1*y=2*x ∨ 3*y=1*x ∨ 1*y=3*x) (B : 4*z=3*x ∨ 3*z=4*x ∨ 2*z=1*x ∨ 1*z=2*x ∨ 3*z=1*x ∨ 1*z=3*x) :
    x^2+y^2+z^2≤169 ∨ x^2+y^2+z^2=241 ∨ x^2+y^2+z^2=481 := by
  rcases A with A|A|A|A|A|A <;> rcases B with B|B|B|B|B|B
  · rw [line_norm x y z (1*x+(-1)*y) 4 3 3 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-2)*x+1*y+1*z) 12 9 16 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*y+(-1)*z) 4 3 2 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x+(-1)*y) 4 3 8 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-1)*x+1*y+1*z) 12 9 4 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x+(-1)*y) 4 3 12 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-2)*x+1*y+1*z) 12 16 9 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-1)*x+1*z) 3 4 4 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x+(-1)*y+1*z) 6 8 3 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-1)*x+1*y) 3 4 6 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*z) 3 4 1 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-1)*x+1*y) 3 4 9 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-1)*y+1*z) 4 2 3 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x+1*y+(-1)*z) 6 3 8 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*z) 2 1 1 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*y) 2 1 4 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*y+(-1)*z) 6 3 2 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*y) 2 1 6 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x+(-1)*z) 4 8 3 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-1)*x+1*z) 3 6 4 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*z) 2 4 1 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x) 1 2 2 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*z) 3 6 1 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x) 1 2 3 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-1)*x+1*y+1*z) 12 4 9 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*y) 3 1 4 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-1)*y+1*z) 6 2 3 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*y) 3 1 6 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*z) 3 1 1 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*y) 3 1 9 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x+(-1)*z) 4 12 3 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z ((-1)*x+1*z) 3 9 4 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*z) 2 6 1 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x) 1 3 2 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*z) 3 9 1 P (by omega) (by omega) (by omega)]; decide
  · rw [line_norm x y z (1*x) 1 3 3 P (by omega) (by omega) (by omega)]; decide

private theorem large_five_impossible (n : ℕ) (hn : n=241 ∨ n=481) : ¬IsTerm n := by
  intro ht
  have sub : (reps n).Subsingleton := Set.encard_le_one_iff_subsingleton.mp ht.2.le
  rcases hn with rfl|rfl
  · have h := sub (show (3, 6, 14)∈reps 241 from by unfold reps; decide) (show (4, 9, 12)∈reps 241 from by unfold reps; decide)
    norm_num at h
  · have h := sub (show (2, 6, 21)∈reps 481 from by unfold reps; decide) (show (6, 11, 18)∈reps 481 from by unfold reps; decide)
    norm_num at h

/-- In the two nonzero square classes modulo 5, every unique index is at most 169. -/
theorem upper_five (n : ℕ) (cl : n%5=1 ∨ n%5=4) (ht : IsTerm n) : n≤169 := by
  obtain ⟨⟨a,b,c⟩,uniq⟩ := Set.encard_eq_one.mp ht.2
  have src : (a,b,c)∈reps n := by rw [uniq]; exact Set.mem_singleton _
  have P := original_prime src
  have N : a^2+b^2+c^2=n := src.2.2.2.1
  have NZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=n := by exact_mod_cast N
  have pos : 0<a ∧ 0<b ∧ 0<c := by
    rcases src with ⟨pa,ab,bc,-,-⟩; change 0<a at pa; change a≤b at ab; change b≤c at bc; omega
  have ab := pair_bounds src ht cl a b c pos P NZ rfl
  have ac := pair_bounds src ht cl a c b (by omega) (fun p hp A C B => P p hp A B C)
    (by linarith only [NZ]) (by ring)
  have bc := pair_bounds src ht cl b c a (by omega) (fun p hp B C A => P p hp A B C)
    (by linarith only [NZ]) (by ring)
  have tab : ∀ x y z : Fin 5, ((x.val^2+y.val^2+z.val^2)%5=1 ∨ (x.val^2+y.val^2+z.val^2)%5=4) →
      ¬(x.val=0 ∧ y.val=0) → ¬(x.val=0 ∧ z.val=0) → ¬(y.val=0 ∧ z.val=0) →
      (((x.val^2+y.val^2)%5=0 ∧ (x.val^2+z.val^2)%5=0) ∨
       ((x.val^2+y.val^2)%5=0 ∧ (y.val^2+z.val^2)%5=0) ∨
       ((x.val^2+z.val^2)%5=0 ∧ (y.val^2+z.val^2)%5=0)) := by decide
  have r (v : ℕ) : v ≡ v%5 [MOD 5] := by simp [Nat.ModEq]
  have E := (((r a).pow 2).add ((r b).pow 2)).add ((r c).pow 2)
  change (a^2+b^2+c^2)%5=_ at E
  have tq := tab ⟨a%5,by omega⟩ ⟨b%5,by omega⟩ ⟨c%5,by omega⟩
  dsimp only at tq
  have q := tq (by rw [← E,N]; exact cl) (by have := ab.1; omega) (by have := ac.1; omega) (by have := bc.1; omega)
  have abm := ((r a).pow 2).add ((r b).pow 2)
  have acm := ((r a).pow 2).add ((r c).pow 2)
  have bcm := ((r b).pow 2).add ((r c).pow 2)
  change (a^2+b^2)%5=_ at abm
  change (a^2+c^2)%5=_ at acm
  change (b^2+c^2)%5=_ at bcm
  rw [← abm,← acm,← bcm] at q
  have avoid := large_five_impossible n
  rcases q with ⟨f,g⟩|⟨f,g⟩|⟨f,g⟩
  · have A := ab.2 f
    have B := ac.2 g
    have H := five_lines (a:ℤ) (b:ℤ) (c:ℤ) P (by omega) (by omega)
    have R : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=n := by linarith only [NZ]
    rw [R] at H
    by_contra! large
    exact avoid (by omega) ht
  · have A := ab.2 f
    have B := bc.2 g
    have H := five_lines (b:ℤ) (a:ℤ) (c:ℤ) (fun p hp B A C => P p hp A B C) (by omega) (by omega)
    have R : (b:ℤ)^2+(a:ℤ)^2+(c:ℤ)^2=n := by linarith only [NZ]
    rw [R] at H
    by_contra! large
    exact avoid (by omega) ht
  · have A := ac.2 f
    have B := bc.2 g
    have H := five_lines (c:ℤ) (a:ℤ) (b:ℤ) (fun p hp C A B => P p hp A B C) (by omega) (by omega)
    have R : (c:ℤ)^2+(a:ℤ)^2+(b:ℤ)^2=n := by linarith only [NZ]
    rw [R] at H
    by_contra! large
    exact avoid (by omega) ht

end A223732Three

namespace OMA.R_oeis_a223732_R1_H2_R2
open OMA.S_oeis_a223732

/-- The remaining multiples of three. -/
def H1 : Prop := ∀ n : ℕ, 3000<n → n%3=0 → (n%5=0 ∨ n%5=2 ∨ n%5=3) → ¬IsTerm n

/-- The remaining integers congruent to one modulo three. -/
def H2 : Prop := ∀ n : ℕ, 3000<n → n%3=1 → (n%5=0 ∨ n%5=2 ∨ n%5=3) → ¬IsTerm n

theorem main : H1 → H2 → OMA.R_oeis_a223732_R1.H2 := by
  intro zero one n bound single
  have rem : n%5=0 ∨ n%5=2 ∨ n%5=3 := by
    by_contra h
    have le := A223732Three.upper_five n (by omega) single
    omega
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h
  · exact zero n bound h rem single
  · exact one n bound h rem single
  · have := A223732Three.upper n h single; omega

end OMA.R_oeis_a223732_R1_H2_R2
