import OMAStatements.S_oeis_a282494

namespace OMA.R_oeis_a282494_R1

/-- Odd inputs for which every fourth-power remainder fails the two-squares test. -/
def H1 : Prop := ∀ n : ℕ, Odd n → (∀ x : ℕ, x^4 ≤ n →
    ∃ q ∈ (n-x^4).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-x^4))) →
  ∃ x w u v t : ℕ, 0<u ∧ u<v ∧ u.Coprime v ∧ 0<t ∧
    let g := Nat.gcd 240 (v^2-u^2)
    n=x^4+w^2+(((240/g)*u^2)^2+((v^2-u^2)/g)^2)*t^2

/-- Even primitive inputs with the same obstruction. -/
def H2 : Prop := ∀ n : ℕ, 0<n → Even n → ¬16∣n → (∀ x : ℕ, x^4 ≤ n →
    ∃ q ∈ (n-x^4).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-x^4))) →
  ∃ x w u v t : ℕ, 0<u ∧ u<v ∧ u.Coprime v ∧ 0<t ∧
    let g := Nat.gcd 240 (v^2-u^2)
    n=x^4+w^2+(((240/g)*u^2)^2+((v^2-u^2)/g)^2)*t^2

lemma slope (u v : ℕ) :
    let D := v^2-u^2
    let g := Nat.gcd 240 D
    0 < 240/g ∧ (240/g).Coprime (D/g) ∧ 240*(D/g) = (240/g)*D := by
  dsimp only
  let D := v^2-u^2
  let g := Nat.gcd 240 D
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
  have ha : (240/g)*g = 240 := Nat.div_mul_cancel (Nat.gcd_dvd_left 240 D)
  have hb : (D/g)*g = D := Nat.div_mul_cancel (Nat.gcd_dvd_right 240 D)
  refine ⟨Nat.div_pos (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 240 D)) hg,
    Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  change 240*(D/g) = (240/g)*D
  calc
    _ = ((240/g)*g)*(D/g) := by rw [ha]
    _ = (240/g)*((D/g)*g) := by ring
    _ = _ := by rw [hb]

/-- Completeness: every positive square pair lies on one of the integer rays. -/
lemma classify {y z : ℕ} (hy : 0 < y) (sq : IsSquare (y*(y+240*z))) :
    ∃ u v t : ℕ, 0 < u ∧ u ≤ v ∧ u.Coprime v ∧ 0 < t ∧
      y = (240 / Nat.gcd 240 (v^2-u^2)) * u^2 * t ∧ z = ((v^2-u^2) / Nat.gcd 240 (v^2-u^2)) * t := by
  obtain ⟨r,hr⟩ := sq
  obtain ⟨g,u,v,hg,hco,ey,er⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left r hy)
  have hu : 0 < u := by by_contra! h; simp [show u=0 by omega] at ey; omega
  have hbase : u*(u*g+240*z) = g*(v*v) := by
    apply Nat.mul_left_cancel hg
    rw [ey,er] at hr
    nlinarith only [hr]
  have ud : u ∣ g := (hco.mul_right hco).dvd_of_dvd_mul_right
    (show u ∣ g*(v*v) from ⟨_,hbase.symm⟩)
  obtain ⟨h,eh⟩ := ud
  have hh : 0 < h := by by_contra! e; simp [show h=0 by omega] at eh; omega
  have e : h*u^2 + 240*z = h*v^2 := by
    apply Nat.mul_left_cancel hu
    rw [eh] at hbase
    nlinarith only [hbase]
  have huv : u ≤ v := by
    by_contra! hlt
    have hlt' : h*v^2 < h*u^2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide)) hh
    omega
  have hd : v^2-u^2+u^2 = v^2 := Nat.sub_add_cancel (Nat.pow_le_pow_left huv 2)
  have diff : 240*z = h*(v^2-u^2) := by nlinarith only [e,congrArg (h * ·) hd]
  obtain ⟨hden,cop,ratio⟩ := slope u v
  have cross : (240 / Nat.gcd 240 (v^2-u^2))*z = h*((v^2-u^2) / Nat.gcd 240 (v^2-u^2)) := by
    apply Nat.mul_left_cancel (by decide : 0<240)
    calc
      _ = (240 / Nat.gcd 240 (v^2-u^2))*(240*z) := by ring
      _ = h*((240 / Nat.gcd 240 (v^2-u^2))*(v^2-u^2)) := by rw [diff]; ring
      _ = _ := by rw [← ratio]; ring
  obtain ⟨t,et⟩ : (240 / Nat.gcd 240 (v^2-u^2)) ∣ h := cop.dvd_of_dvd_mul_right ⟨_,cross.symm⟩
  refine ⟨u,v,t,hu,huv,hco,by by_contra! he; simp [show t=0 by omega] at et; omega,?_,?_⟩
  · rw [ey,eh,et]; ring
  · apply Nat.mul_left_cancel hden
    rw [cross,et]; ring

lemma pencil_rep {n : ℕ} (p : ∃ x w u v t : ℕ, 0<u ∧ u<v ∧ u.Coprime v ∧ 0<t ∧
    let g := Nat.gcd 240 (v^2-u^2)
    n=x^4+w^2+(((240/g)*u^2)^2+((v^2-u^2)/g)^2)*t^2) : (∃ x y z w : ℕ, n=x^4+y^2+z^2+w^2 ∧
    0<y*(y+240*z) ∧ IsSquare (y*(y+240*z))) := by
  obtain ⟨x,w,u,v,t,hu,huv,_,ht,rfl⟩ := p
  obtain ⟨ha,_,ratio⟩ := slope u v
  let A := (240 / Nat.gcd 240 (v^2-u^2))
  let B := ((v^2-u^2) / Nat.gcd 240 (v^2-u^2))
  have diff := Nat.sub_add_cancel (Nat.pow_le_pow_left huv.le 2)
  have lin : A*u^2 + 240*B = A*v^2 := by
    change A*u^2+240*((v^2-u^2) / Nat.gcd 240 (v^2-u^2)) = A*v^2
    rw [ratio]
    change A*u^2+A*(v^2-u^2)=A*v^2
    nlinarith only [congrArg (A * ·) diff]
  have pos : 0 < A*u^2*t := by dsimp [A]; positivity
  refine ⟨x,A*u^2*t,B*t,w,by dsimp [A,B]; ring,
    Nat.mul_pos pos (by omega),A*u*v*t,?_⟩
  calc
    _ = A*u^2*t*((A*u^2+240*B)*t) := by ring
    _ = _ := by rw [lin]; ring

lemma easy {n : ℕ} (hn : 0<n) (h : ¬(∀ x : ℕ, x^4 ≤ n →
    ∃ q ∈ (n-x^4).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-x^4)))) : (∃ x y z w : ℕ, n=x^4+y^2+z^2+w^2 ∧
    0<y*(y+240*z) ∧ IsSquare (y*(y+240*z))) := by
  push Not at h
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_iff.mpr h
  have eq : n = x^4+a^2+b^2 := by omega
  by_cases ha : 0<a
  · exact ⟨x,a,0,b,by simpa using eq,by simpa using Nat.mul_pos ha ha, a,by simp⟩
  have az : a=0 := by omega
  subst a
  by_cases hb : 0<b
  · exact ⟨x,b,0,0,by simpa using eq,by simpa using Nat.mul_pos hb hb,b,by simp⟩
  have bz : b=0 := by omega
  subst b
  simp at eq
  have hxp : 0<x := by by_contra! hc; simp [show x=0 by omega] at eq; omega
  exact ⟨0,x^2,0,0,by simpa [← pow_mul] using eq,by simp; positivity,x^2,by simp⟩

lemma lift16 {n : ℕ} (h : (∃ x y z w : ℕ, n=x^4+y^2+z^2+w^2 ∧
    0<y*(y+240*z) ∧ IsSquare (y*(y+240*z)))) : (∃ x y z w : ℕ, 16*n=x^4+y^2+z^2+w^2 ∧
    0<y*(y+240*z) ∧ IsSquare (y*(y+240*z))) := by
  obtain ⟨x,y,z,w,rfl,hp,r,hr⟩ := h
  refine ⟨2*x,4*y,4*z,4*w,by ring,?_,4*r,?_⟩
  · nlinarith only [hp]
  · nlinarith only [hr]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282494.main := by
  intro odd even n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases div : 16∣n
    · obtain ⟨m,rfl⟩ := div
      exact lift16 (ih m (by omega) (by omega))
    by_cases ob : (∀ x : ℕ, x^4 ≤ n →
    ∃ q ∈ (n-x^4).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-x^4)))
    · rcases Nat.even_or_odd n with he | ho
      · exact pencil_rep (even n hn he div ob)
      · exact pencil_rep (odd n ho ob)
    · exact easy hn ob

end OMA.R_oeis_a282494_R1
