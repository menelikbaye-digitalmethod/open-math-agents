import OMAStatements.S_oeis_a343862
import Mathlib

namespace OMA.R_oeis_a343862_R1

open OMA.S_oeis_a343862

/-- Primitive perimeters in the two nonzero prime classes modulo three. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p%3=1 → 2<p →
    ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧
    let D := 5*(b^2+2*a^2)*v^2
    let V := D-u^2
    let Z := 2*a*b*u*v
    u^2 < D ∧ a*V+b*V+Z = p*Nat.gcd (Nat.gcd (a*V) (b*V)) Z

def H2 : Prop := ∀ p : ℕ, p.Prime → p%3=2 → 2<p →
    ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧
    let D := 5*(b^2+2*a^2)*v^2
    let V := D-u^2
    let Z := 2*a*b*u*v
    u^2 < D ∧ a*V+b*V+Z = p*Nat.gcd (Nat.gcd (a*V) (b*V)) Z

lemma divide_square {g X Y Z t : ℕ} (hg : 0<g)
    (eq : (g*X)^2*(g*Y)^2+5*(g*Y)^2*(g*Z)^2+10*(g*Z)^2*(g*X)^2=t^2) :
    IsSquare (X^2*Y^2+5*Y^2*Z^2+10*Z^2*X^2) := by
  let F := X^2*Y^2+5*Y^2*Z^2+10*Z^2*X^2
  have e : (g^2)^2*F=t^2 := by dsimp [F]; convert eq using 1 <;> ring
  obtain ⟨s,hs⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show (g^2)^2 ∣ t^2 from ⟨F,e.symm⟩)
  rw [hs, mul_pow] at e
  exact ⟨s, by simpa only [F, pow_two] using Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos hg _) _) e⟩

lemma from_parameters {p : ℕ} (par : ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧
    let D := 5*(b^2+2*a^2)*v^2
    let V := D-u^2
    let Z := 2*a*b*u*v
    u^2 < D ∧ a*V+b*V+Z = p*Nat.gcd (Nat.gcd (a*V) (b*V)) Z) : ∃ x y z, P p x y z := by
  obtain ⟨a,b,u,v,ha,hb,hu,hv,hd,per⟩ := par
  let D := 5*(b^2+2*a^2)*v^2
  let V := D-u^2
  let Z := 2*a*b*u*v
  let g := Nat.gcd (Nat.gcd (a*V) (b*V)) Z
  change u^2 < D at hd
  change a*V+b*V+Z=p*g at per
  have hV : 0<V := Nat.sub_pos_of_lt hd
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hZ
  have gx : g ∣ a*V := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  have gy : g ∣ b*V := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  obtain ⟨x,hx⟩ := gx
  obtain ⟨y,hy⟩ := gy
  obtain ⟨z,hz⟩ := (show g ∣ Z from Nat.gcd_dvd_right ..)
  have hvd : V+u^2=D := Nat.sub_add_cancel hd.le
  have sq : (a*V)^2*(b*V)^2 + 5*(b*V)^2*Z^2 + 10*Z^2*(a*V)^2 =
      (a*b*V*(D+u^2))^2 := by
    calc
      _ = (a*b*V)^2*(V^2+4*D*u^2) := by dsimp [D,Z]; ring
      _ = _ := by rw [← hvd]; ring
  rw [hx,hy,hz] at sq per
  refine ⟨x,y,z, Nat.pos_of_mul_pos_left (hx ▸ Nat.mul_pos ha hV),
    Nat.pos_of_mul_pos_left (hy ▸ Nat.mul_pos hb hV), Nat.pos_of_mul_pos_left (hz ▸ hZ),
    divide_square hg sq, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [Nat.mul_add, Nat.mul_add, per, Nat.mul_comm]

/-- Conversely every representation of a prime perimeter gives parameters.
The common divisor is retained in full when the coordinates are normalized. -/
lemma recover {p x y z : ℕ} (hp : p.Prime) (h : P p x y z) : ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧
    let D := 5*(b^2+2*a^2)*v^2
    let V := D-u^2
    let Z := 2*a*b*u*v
    u^2 < D ∧ a*V+b*V+Z = p*Nat.gcd (Nat.gcd (a*V) (b*V)) Z := by
  obtain ⟨hx,hy,hz,⟨s,hs⟩,per⟩ := h
  let D := 5*(y^2+2*x^2)*z^2
  have eq : (x*y)^2+D=s^2 := by dsimp [D]; rw [pow_two s, ← hs]; ring
  have hD : 0<D := by dsimp [D]; positivity
  have lt : x*y<s := by
    by_contra! le
    have := Nat.pow_le_pow_left le 2
    omega
  let u := s-x*y
  have hu : 0<u := Nat.sub_pos_of_lt lt
  have su : u+x*y=s := Nat.sub_add_cancel lt.le
  have de : D = 2*x*y*u+u^2 := by rw [← su] at eq; nlinarith only [eq]
  let g := 2*x*y*u
  have hg : 0<g := by dsimp [g]; positivity
  have vpos : u^2<D := by change D=g+u^2 at de; omega
  have vdef : D-u^2=g := by change D=g+u^2 at de; omega
  let d := Nat.gcd (Nat.gcd x y) z
  have dx : d ∣ x := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  have dy : d ∣ y := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  have dz : d ∣ z := Nat.gcd_dvd_right ..
  have dp : d ∣ p := by rw [← per]; exact Nat.dvd_add (Nat.dvd_add dx dy) dz
  have one : d=1 := ((Nat.dvd_prime hp).mp dp).resolve_right (fun h => by
    have := Nat.le_of_dvd hx dx
    omega)
  refine ⟨x,y,u,z,hx,hy,hu,hz,vpos,?_⟩
  change x*(D-u^2)+y*(D-u^2)+g*z = p*Nat.gcd (Nat.gcd (x*(D-u^2)) (y*(D-u^2))) (g*z)
  rw [vdef, Nat.mul_comm x g, Nat.mul_comm y g, Nat.gcd_mul_left, Nat.gcd_mul_left]
  change g*x+g*y+g*z = p*(g*d)
  rw [one, Nat.mul_one, ← per]
  ring

lemma lift_rep {m x y z : ℕ} (h : P m x y z) {k : ℕ} (hk : 0<k) :
    P (k*m) (k*x) (k*y) (k*z) := by
  obtain ⟨hx,hy,hz,⟨s,hs⟩,per⟩ := h
  refine ⟨Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ⟨k^2*s, ?_⟩, ?_⟩
  · calc
      _ = k^4*(x^2*y^2+5*y^2*z^2+10*z^2*x^2) := by ring
      _ = _ := by rw [hs]; ring
  · rw [← per]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343862.main := by
  intro one two
  have prime_rep {p : ℕ} (hp : p.Prime) (big : 2<p) : ∃ x y z, P p x y z := by
    by_cases h : p=3
    · subst p
      exact ⟨1,1,1,by exact ⟨by decide,by decide,by decide,⟨4,by decide⟩,by decide⟩⟩
    have h3 : p%3 ≠ 0 := fun e => h ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero e))
    rcases (show p%3=1 ∨ p%3=2 by omega) with hr|hr
    · exact from_parameters (one p hp hr big)
    · exact from_parameters (two p hp hr big)
  have rep (n : ℕ) (hn : 2<n) : ∃ x y z, P n x y z := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
      have kpos : 0<k := by
        by_contra! h
        obtain rfl : k=0 := by omega
        simp at hk
        omega
      by_cases eq : p=2
      · subst p
        by_cases small : k=2
        · rw [hk, small]
          exact ⟨2,1,1,by exact ⟨by decide,by decide,by decide,⟨7,by decide⟩,by decide⟩⟩
        obtain ⟨x,y,z,h⟩ := ih k (by omega) (by omega)
        rw [hk]; exact ⟨2*x,2*y,2*z,lift_rep h (by decide)⟩
      · have := hp.two_le
        obtain ⟨x,y,z,h⟩ := prime_rep hp (by omega)
        rw [hk, Nat.mul_comm p k]
        exact ⟨k*x,k*y,k*z,lift_rep h kpos⟩
  intro n hn
  obtain ⟨x,y,z,h⟩ := rep n hn
  apply (Set.ncard_pos _).mpr ⟨(x,y,z),h⟩
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  rintro ⟨i,j,k⟩ hk
  obtain ⟨_,_,_,_,e⟩ := hk
  change i+j+k=n at e
  exact ⟨by change i ≤ n; omega, by change j ≤ n; omega, by change k ≤ n; omega⟩

end OMA.R_oeis_a343862_R1
