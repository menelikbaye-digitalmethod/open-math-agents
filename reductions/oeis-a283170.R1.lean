import OMAStatements.S_oeis_a283170

namespace OMA.R_oeis_a283170_R1

/-- Slope two in both coordinate planes, with the two required sign conditions. -/
def H1 : Prop := ∀ n : ℕ, ¬ 16 ∣ n → ∃ a t b s : ℤ,
  5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧
  5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2

/-- For slope three the first complementary coordinate can have either sign. -/
def H2 : Prop := ∀ n : ℕ, ¬ 16 ∣ n → ∃ a t b s : ℤ,
  10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧
  10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

/-- For the mixed slopes one local divisibility condition suffices. -/
def H3 : Prop := ∀ n : ℕ, ¬ 16 ∣ n → ∃ a t b s : ℤ,
  10 * (n : ℤ) = 2*(a^4+t^2) + b^4+s^2 ∧ 5 ∣ a^4+t^2

lemma decode (c a t : ℤ) (h : 1+c^2 ∣ c*a^2-t) :
    ∃ x y : ℤ, IsSquare (x+c*y) ∧ (1+c^2)*x = a^2+c*t ∧
      (1+c^2)*y = c*a^2-t ∧ (1+c^2)*(x^2+y^2) = a^4+t^2 := by
  obtain ⟨y,hy⟩ := h
  have ht : t = c*a^2-(1+c^2)*y := by linarith
  subst t
  refine ⟨a^2-c*y,y,⟨a,by ring⟩,?_,?_,?_⟩ <;> ring

lemma choose_sign (m : ℕ) (c a t : ℤ)
    (table : ∀ u v : ZMod m, u^4+v^2=0 → c*u^2-v=0 ∨ c*u^2+v=0)
    (h : (m : ℤ) ∣ a^4+t^2) :
    ∃ r : ℤ, r^2=t^2 ∧ (m : ℤ) ∣ c*a^2-r := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 h
  push_cast at hz
  rcases table a t hz with left | right
  · exact ⟨t,rfl,(ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 (by push_cast; exact left)⟩
  · refine ⟨-t,by ring,(ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 ?_⟩
    push_cast
    simpa using right

lemma lift_sixteen (c d : ℤ) (X W : Prop)
    (h : ∀ n : ℕ, ¬ 16 ∣ n → ∃ x y z w : ℤ, (X → 0 ≤ x) ∧ (W → 0 ≤ w) ∧
      IsSquare (x+c*y) ∧ IsSquare (z+d*w) ∧ x^2+y^2+z^2+w^2=n) :
    ∀ n : ℕ, ∃ x y z w : ℤ, (X → 0 ≤ x) ∧ (W → 0 ≤ w) ∧
      IsSquare (x+c*y) ∧ IsSquare (z+d*w) ∧ x^2+y^2+z^2+w^2=n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨0,0,0,0,by simp,by simp,by simp,by simp,by simp⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      obtain ⟨x,y,z,w,hx,hw,⟨a,ha⟩,⟨b,hb⟩,hs⟩ := ih k (by omega)
      refine ⟨4*x,4*y,4*z,4*w,fun p => by linarith [hx p],fun p => by linarith [hw p],
        ⟨2*a,by linear_combination 4*ha⟩,⟨2*b,by linear_combination 4*hb⟩,?_⟩
      push_cast
      linear_combination 16*hs
    · exact h n hd

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a283170.main := by
  intro h₁ h₂ h₃
  have sign5 : ∀ u v : ZMod 5, u^4+v^2=0 → (2:ℤ)*u^2-v=0 ∨ (2:ℤ)*u^2+v=0 := by decide
  have sign10 : ∀ u v : ZMod 10, u^4+v^2=0 → (3:ℤ)*u^2-v=0 ∨ (3:ℤ)*u^2+v=0 := by decide
  refine ⟨?_,?_,?_⟩
  · have lift := lift_sixteen 2 2 True True
    simp only [true_implies, false_implies, true_and] at lift
    apply lift
    intro n hn
    obtain ⟨a,t,b,s,eq,ht,hs,hx,hw⟩ := h₁ n hn
    obtain ⟨x,y,hxy,lx,ly,N⟩ := decode 2 a t (by norm_num; exact ht)
    obtain ⟨z,w,hzw,lz,lw,M⟩ := decode 2 b s (by norm_num; exact hs)
    exact ⟨x,y,z,w,by linarith,by linarith,hxy,hzw,by linarith⟩
  · have lift := lift_sixteen 3 3 False True
    simp only [true_implies, false_implies, true_and] at lift
    apply lift
    intro n hn
    obtain ⟨a,t,b,s,eq,ht,hs,hw⟩ := h₂ n hn
    obtain ⟨r,hr,dr⟩ := choose_sign 10 3 a t sign10 ht
    obtain ⟨x,y,hxy,lx,ly,N⟩ := decode 3 a r (by norm_num; exact dr)
    obtain ⟨z,w,hzw,lz,lw,M⟩ := decode 3 b s (by norm_num; exact hs)
    exact ⟨x,y,z,w,by linarith,hxy,hzw,by linarith⟩
  · have lift := lift_sixteen 2 3 False False
    simp only [true_implies, false_implies, true_and] at lift
    apply lift
    intro n hn
    obtain ⟨a,t,b,s,eq,ht⟩ := h₃ n hn
    obtain ⟨r,hr,dr⟩ := choose_sign 5 2 a t sign5 ht
    have hs : 10 ∣ b^4+s^2 := by
      obtain ⟨k,hk⟩ := ht
      exact ⟨(n:ℤ)-k,by linarith⟩
    obtain ⟨v,hv,dv⟩ := choose_sign 10 3 b s sign10 hs
    obtain ⟨x,y,hxy,lx,ly,N⟩ := decode 2 a r (by norm_num; exact dr)
    obtain ⟨z,w,hzw,lz,lw,M⟩ := decode 3 b v (by norm_num; exact dv)
    exact ⟨x,y,z,w,hxy,hzw,by linarith⟩

end OMA.R_oeis_a283170_R1
