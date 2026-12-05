import OMAStatements.S_mo_200605

namespace OMA.R_mo_200605_R1

/- Scaling each of the two sums independently absorbs fifth powers.
Taking the reciprocal interchanges the two sums, so the residual fraction
may be assumed to be in lowest terms and at least one. -/
private theorem extractFive (n : ℕ) (pos : 0<n) :
    ∃ t u : ℕ, 0<t ∧ 0<u ∧ n=t^5*u ∧ (∀ k : ℕ, 2≤k → ¬ k^5 ∣ u) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases done_ : (∀ k : ℕ, 2≤k → ¬ k^5 ∣ n)
    · exact ⟨1,n,by decide,pos,by simp,done_⟩
    · push Not at done_
      obtain ⟨k,large,m,eqn⟩ := done_
      have mp : 0 < m := by
        by_contra! hm
        have zm : m=0 := by omega
        simp [zm] at eqn
        omega
      have kp : 1<k^5 := one_lt_pow₀ (by omega) (by decide)
      have smaller : m<n := by rw [eqn]; nlinarith [Nat.mul_le_mul_right m (by omega : 2≤k^5)]
      obtain ⟨t,u,ht,hu,et,last⟩ := ih m smaller mp
      exact ⟨k*t,u,Nat.mul_pos (by omega) ht,hu,by rw [eqn,et,mul_pow]; ring,last⟩

/-- Positive integers after removing fifth powers. -/
def H1 : Prop := ∀ u : ℕ, 0<u → (∀ k : ℕ, 2≤k → ¬ k^5 ∣ u) → ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ u*(c^5+d^5)=1*(a^5+b^5)

/-- Nonintegral ratios at least one with coprime fifth-power-free entries. -/
def H2 : Prop := ∀ u v : ℕ, 1<v → v≤u → u.Coprime v → (∀ k : ℕ, 2≤k → ¬ k^5 ∣ u) → (∀ k : ℕ, 2≤k → ¬ k^5 ∣ v) →
  ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ u*(c^5+d^5)=v*(a^5+b^5)

lemma ordered (h1 : H1) (h2 : H2) (u v : ℕ) (up : 0<u) (vp : 0<v)
    (le : v≤u) (cop : u.Coprime v) (fu : (∀ k : ℕ, 2≤k → ¬ k^5 ∣ u)) (fv : (∀ k : ℕ, 2≤k → ¬ k^5 ∣ v)) :
    ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ u*(c^5+d^5)=v*(a^5+b^5) := by
  by_cases one : v=1
  · subst v; exact h1 u up fu
  · exact h2 u v (by omega) le cop fu fv

lemma naturalRatio (h1 : H1) (h2 : H2) (n m : ℕ) (np : 0<n) (mp : 0 < m)
    (cop : n.Coprime m) : ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ n*(c^5+d^5)=m*(a^5+b^5) := by
  obtain ⟨s,u,sp,up,hn,fu⟩ := extractFive n np
  obtain ⟨t,v,tp,vp,hm,fv⟩ := extractFive m mp
  have du : u ∣ n := ⟨s^5,by rw [hn,mul_comm]⟩
  have dv : v ∣ m := ⟨t^5,by rw [hm,mul_comm]⟩
  have uv : u.Coprime v := Nat.Coprime.of_dvd du dv cop
  have bare : ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ u*(c^5+d^5)=v*(a^5+b^5) := by
    rcases le_total v u with le|le
    · exact ordered h1 h2 u v up vp le uv fu fv
    · obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := ordered h1 h2 v u vp up le uv.symm fv fu
      exact ⟨c,d,a,b,hc,hd,ha,hb,e.symm⟩
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := bare
  refine ⟨s*a,s*b,t*c,t*d,Nat.mul_pos sp ha,Nat.mul_pos sp hb,Nat.mul_pos tp hc,Nat.mul_pos tp hd,?_⟩
  calc
    n*((t*c)^5+(t*d)^5) = (s^5*t^5)*(u*(c^5+d^5)) := by rw [hn]; ring
    _ = (s^5*t^5)*(v*(a^5+b^5)) := by rw [e]
    _ = m*((s*a)^5+(s*b)^5) := by rw [hm]; ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_200605.main := by
  intro h1 h2 r hr
  have pos : 0<r.num := Rat.num_pos.mpr hr
  have np : 0<r.num.natAbs := Int.natAbs_pos.mpr (by omega)
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := naturalRatio h1 h2 r.num.natAbs r.den np r.den_pos r.reduced
  refine ⟨a,b,c,d,ha,hb,hc,hd,?_⟩
  have en : (r.num.natAbs : ℤ)=r.num := by rw [Int.natCast_natAbs,abs_of_pos pos]
  have eqn : (r.num.natAbs : ℚ)=(r.num : ℚ) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) en
  rw [← Rat.num_div_den r,← eqn]
  apply (div_eq_div_iff (by exact_mod_cast r.den_nz) (by positivity)).mpr
  rw [mul_comm r.den] at e
  exact_mod_cast e

end OMA.R_mo_200605_R1
