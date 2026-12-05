import OMAStatements.S_oeis_a214321

namespace OMA.R_oeis_a214321_R1
open OMA.S_oeis_a214321

def H1 : Prop :=
  {v : ℕ | v ≤ 933 ∧ ∃ i < 10003, a i = v} = known ∧
  (a 10000%2=0 ∧ a (10000+1)%2=1 ∧ a (10000+2)%2=0)
def H2 : Prop := ∀ j : ℕ, 10000 ≤ j → (a (j)%2=0 ∧ a (j+1)%2=1 ∧ a (j+2)%2=0) →
  ∀ i : ℕ, i < (if a (j+3)%2 = 1 then 2 else 7) →
  ∀ u v : ℕ, u.Coprime v → u+v ≤ 933 → u+v ∉ known →
  a (j+i)*v ≠ a (j+i+2)*u


theorem parity_rule (n : ℕ) (ho : a n%2=1 ∨ a (n+2)%2=1) :
    a (n+3)%2 = (a n%2 + a (n+2)%2)%2 := by
  let g := (a (n+2)).gcd (a n)
  have hg : g%2=1 := by
    by_contra h
    have he : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
    rcases ho with ho | ho
    · have h0 := Nat.mod_eq_zero_of_dvd (dvd_trans he (Nat.gcd_dvd_right _ _))
      omega
    · have h0 := Nat.mod_eq_zero_of_dvd (dvd_trans he (Nat.gcd_dvd_left _ _))
      omega
  have hw : a (n+3)*g = a n+a (n+2) := by
    change ((a (n+2)+a n)/g)*g = _
    rw [Nat.div_mul_cancel (dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)), Nat.add_comm]
  have he := congrArg (·%2) hw
  change (a (n+3)*g)%2 = (a n+a (n+2))%2 at he
  rwa [Nat.mul_mod,hg,Nat.mul_one,Nat.mod_mod,Nat.add_mod] at he

theorem push {n x y z : ℕ} (h : (a (n)%2=x ∧ a (n+1)%2=y ∧ a (n+2)%2=z)) (hw : x=1 ∨ z=1) :
    (a (n+1)%2=y ∧ a (n+1+1)%2=z ∧ a (n+1+2)%2=((x+z)%2)) := by
  obtain ⟨hx,hy,hz⟩ := h
  refine ⟨hy,hz,?_⟩
  exact hx ▸ hz ▸ parity_rule n (by rwa [hx,hz])

theorem returns {n : ℕ} (h : (a (n)%2=0 ∧ a (n+1)%2=1 ∧ a (n+2)%2=0)) :
    (a (n+3)%2 = 1 ∧ (a (n+2)%2=0 ∧ a (n+2+1)%2=1 ∧ a (n+2+2)%2=0)) ∨
    (a (n+3)%2 = 0 ∧ (a (n+7)%2=0 ∧ a (n+7+1)%2=1 ∧ a (n+7+2)%2=0)) := by
  by_cases h3 : a (n+3)%2=1
  · have h1 : (a (n+1)%2=1 ∧ a (n+1+1)%2=0 ∧ a (n+1+2)%2=1) := ⟨h.2.1,h.2.2,h3⟩
    exact Or.inl ⟨h3,push h1 (by decide)⟩
  · have he : a (n+3)%2=0 := by omega
    have h1 : (a (n+1)%2=1 ∧ a (n+1+1)%2=0 ∧ a (n+1+2)%2=0) := ⟨h.2.1,h.2.2,he⟩
    have h2 : (a (n+2)%2=0 ∧ a (n+2+1)%2=0 ∧ a (n+2+2)%2=1) := push h1 (by decide)
    have h3' : (a (n+3)%2=0 ∧ a (n+3+1)%2=1 ∧ a (n+3+2)%2=1) := push h2 (by decide)
    have h4 : (a (n+4)%2=1 ∧ a (n+4+1)%2=1 ∧ a (n+4+2)%2=1) := push h3' (by decide)
    have h5 : (a (n+5)%2=1 ∧ a (n+5+1)%2=1 ∧ a (n+5+2)%2=0) := push h4 (by decide)
    have h6 : (a (n+6)%2=1 ∧ a (n+6+1)%2=0 ∧ a (n+6+2)%2=1) := push h5 (by decide)
    exact Or.inr ⟨he,push h6 (by decide)⟩
theorem all_pos (n : ℕ) : 0 < a n ∧ 0 < a (n+1) ∧ 0 < a (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2.1,ih.2.2,?_⟩
    change 0 < (a (n+2)+a n)/((a (n+2)).gcd (a n))
    exact Nat.div_pos (by have h := Nat.gcd_le_left (a n) ih.2.2; omega)
      (Nat.gcd_pos_of_pos_left _ ih.2.2)

theorem no_small {j i : ℕ} (h2 : H2) (hj : 10000 ≤ j) (ha : (a (j)%2=0 ∧ a (j+1)%2=1 ∧ a (j+2)%2=0))
    (hi : i < (if a (j+3)%2=1 then 2 else 7)) (hs : a (j+i+3) ≤ 933) :
    a (j+i+3) ∈ known := by
  let k := j+i
  let x := a k
  let z := a (k+2)
  let g := x.gcd z
  let u := x/g
  let v := z/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (all_pos k).1
  have hxu : u*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hzv : v*g = z := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hsum : a (k+3) = u+v := by
    change (z+x)/z.gcd x = u+v
    rw [Nat.gcd_comm z x, Nat.add_comm z x]
    change (x+z)/g = u+v
    conv_lhs => rw [←hxu, ←hzv, ←Nat.add_mul]
    exact Nat.mul_div_cancel _ hg
  change a (k+3) ∈ known
  rw [hsum]
  by_contra hn
  have hbound : u+v ≤ 933 := hsum ▸ hs
  have bad := h2 j hj ha i hi u v (Nat.coprime_div_gcd_div_gcd hg) hbound hn
  apply bad
  change x*v = z*u
  rw [←hxu,←hzv]
  ring

theorem cover (h : H2) (m : ℕ) : ∀ j : ℕ, 10000 ≤ j → (a (j)%2=0 ∧ a (j+1)%2=1 ∧ a (j+2)%2=0) →
    a (j+m+3) ≤ 933 → a (j+m+3) ∈ known := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j hj ha hs
    let d : ℕ := if a (j+3)%2=1 then 2 else 7
    have hd : 0 < d := by dsimp [d]; split <;> decide
    have hr : (a (j+d)%2=0 ∧ a (j+d+1)%2=1 ∧ a (j+d+2)%2=0) := by
      rcases returns ha with ⟨hb,hn⟩ | ⟨hb,hn⟩ <;> simpa [d,hb] using hn
    by_cases hp : m < d
    · exact no_small h hj ha hp hs
    · have eqn : j+d+(m-d)+3 = j+m+3 := by omega
      rw [←eqn] at hs ⊢
      exact ih (m-d) (by omega) (j+d) (by omega) hr hs


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214321.main := by
  rintro ⟨hfin,ha⟩ h2
  ext v
  constructor
  · rintro ⟨hs,i,rfl⟩
    by_cases hi : i < 10003
    · rw [←hfin]
      exact ⟨hs,i,hi,rfl⟩
    · have e : 10000+(i-10003)+3=i := by omega
      rw [←e] at hs ⊢
      exact cover h2 (i-10003) 10000 (Nat.le_refl 10000) ha hs
  · rw [←hfin]
    rintro ⟨hs,i,_,hi⟩
    exact ⟨hs,i,hi⟩

end OMA.R_oeis_a214321_R1
