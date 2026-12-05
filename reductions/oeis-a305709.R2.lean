import OMAStatements.S_oeis_a305709

/-!
# Square-product triples and the remaining Pell exceptions

Peter Kagey asks whether all but finitely many nonsquares n admit n < x < y
with nxy square before the next integer with the same squarefree part as n.
All squarefree parts d ≥ 3 are eliminated here. For d = 2, writing n = 2a²,
a possible exception requires 8a(a+1)+1 = b². Equivalently b²−2(2a+1)² = −1.
The two hypotheses concern the two odd residue classes of b modulo 4.

The main construction follows adjacent fractions u/v < √d < w/z with vw−uz=1.
At a=uz the multiplier intervals have lengths given by the opposite quadratic
norms. Strict concavity covers the integers between successive cross-products.
If both norms have magnitude one, the difference vector provides witnesses for
d ≥ 3. The remaining core-two case gives the displayed Pell equation.
Sources: https://oeis.org/A305709 and https://github.com/lefttosolve2/open-math-agents/pull/113156
Credit: @jh005479-sudo. The earlier R1 submission treats composite squarefree
parts and leaves prime squarefree parts open. This argument treats all odd primes.
-/

namespace OMA.R_oeis_a305709_R2
open OMA.S_oeis_a305709

/-- Eventually the Pell candidates with positive square root 1 modulo 4 have witnesses. -/
def H1 : Prop := ∃ B : ℕ, ∀ a b : ℕ, B < a → 8*a*(a+1)+1 = b^2 → b%4 = 1 →
  ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2

/-- Eventually the Pell candidates with positive square root 3 modulo 4 have witnesses. -/
def H2 : Prop := ∃ B : ℕ, ∀ a b : ℕ, B < a → 8*a*(a+1)+1 = b^2 → b%4 = 3 →
  ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2

section

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
private theorem natural_dichotomy (p a : Nat) (hp : 2≤p) (ha : 0 < a) (ns : ∀ k : Nat, p≠k^2) :
    (∃ x y z : Nat, p*a^2 < x ∧ x < y ∧ y < p*(a+1)^2 ∧ p*a^2*x*y=z^2) ∨
      (p=2 ∧ ∃ b : Nat, 8*a*(a+1)+1=b^2) := by
  let Good (p a : Int) : Prop :=
    ∃ x y z : Int, p*a^2 < x ∧ x < y ∧ y < p*(a+1)^2 ∧ p*a^2*x*y = z^2

  have scale {p a L H u v : Int} (pp : 0 < p) (lpos : 0 < L) (lt : L < H)
      (prod : L*H = p*(u*v)^2)
      (gap : (p*a^2+L)*H < p*(a+1)^2*L) : Good p a := by
    let n := p*a^2
    let q := n/L+1
    have npos : 0≤n := Int.mul_nonneg (by omega) (Int.sq_nonneg _)
    have rpos := Int.emod_nonneg n (show L≠0 by omega)
    have rlt := Int.emod_lt_of_pos n lpos
    have div := Int.emod_add_mul_ediv n L
    have bounds : n < q*L ∧ q*L ≤ n+L := by dsimp [q];grind
    have pq : 0 < q := by
      apply Classical.byContradiction
      intro h
      have := Int.mul_nonpos_of_nonpos_of_nonneg (show q≤0 by omega) (show 0≤L by omega)
      omega
    have upper := Int.mul_le_mul_of_nonneg_right bounds.2 (show 0≤H by omega)
    have high : q*H < p*(a+1)^2 := by
      apply Int.lt_of_mul_lt_mul_right (a:=L)
      · calc q*H*L = q*L*H := by ac_rfl
             _ < p*(a+1)^2*L := Int.lt_of_le_of_lt upper gap
      · omega
    exact ⟨q*L,q*H,p*a*q*u*v,bounds.1,Int.mul_lt_mul_of_pos_left lt pq,high,by
      calc p*a^2*(q*L)*(q*H) = p*a^2*q^2*(L*H) := by grind
           _ = (p*a*q*u*v)^2 := by rw [prod];grind⟩

  -- Writing D=H−L turns a lower bound on the interval length into a single
  -- squared-distance test. The lemma applies to any squarefree part p.
  have window_test {p a L H D u v : Int} (pp : 0 < p) (lp : 0 < L) (dp : 0 < D)
      (diff : H=L+D) (prod : L*H=p*(u*v)^2)
      (inside : (D*a-L)^2 < (p-D)*(u*v)^2) : Good p a := by
    have identity : D*(p*(a+1)^2*L-(p*a^2+L)*H) =
        p*((p-D)*(u*v)^2 - (D*a-L)^2) := by
      calc _ = (p-D)*(L*H)-p*(D*a-L)^2 := by rw [diff];grind
           _ = _ := by rw [prod];grind
    have pos := Int.mul_pos pp (show 0 < (p-D)*(u*v)^2-(D*a-L)^2 by omega)
    apply scale pp lp (by omega) prod
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤D by omega)
      (show p*(a+1)^2*L-(p*a^2+L)*H ≤ 0 by omega)
    omega

  have natural_witnesses {p a : Nat} (h : Good p a) :
      ∃ x y z : Nat, p*a^2 < x ∧ x < y ∧ y < p*(a+1)^2 ∧ p*a^2*x*y = z^2 := by
    obtain ⟨x,y,z,l,m,r,sq⟩ := h
    have base : 0 ≤ (p:Int)*(a:Int)^2 :=
      Int.mul_nonneg (by omega) (Int.sq_nonneg _)
    have hx := Int.natAbs_of_nonneg (show 0≤x by omega)
    have hy := Int.natAbs_of_nonneg (show 0≤y by omega)
    refine ⟨x.natAbs,y.natAbs,z.natAbs,Int.ofNat_lt.mp ?_,Int.ofNat_lt.mp ?_,Int.ofNat_lt.mp ?_,?_⟩
    · simpa only [Int.natCast_mul,Int.natCast_pow,hx] using l
    · simpa only [hx,hy] using m
    · simpa only [Int.natCast_mul,Int.natCast_pow,Int.natCast_succ,hy] using r
    · simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs sq

  let gap (p L H a : Int) := p*(a+1)^2*L-(p*a^2+L)*H

  have from_gap {p a L H u v : Int} (pp : 0 < p) (lp : 0 < L) (lt : L < H)
      (prod : L*H=p*(u*v)^2) (g : 0 < gap p L H a) : Good p a := by
    let D := H-L
    have dp : 0 < D := by dsimp [D];omega
    apply window_test (D:=D) pp lp dp (show H=L+D by dsimp [D];omega) prod
    have id : D*gap p L H a = p*((p-D)*(u*v)^2-(D*a-L)^2) := by
      calc _ = (p-D)*(L*H)-p*(D*a-L)^2 := by dsimp [D,gap];grind
           _ = _ := by rw [prod];grind
    have pos := Int.mul_pos dp g
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤p by omega)
      (show (p-D)*(u*v)^2-(D*a-L)^2≤0 by omega)
    omega

  have interior {p L H b c a : Int} (pp : 0 < p) (lt : L < H)
      (l : b < a) (r : a < c) (gb : 0≤gap p L H b) (gc : 0≤gap p L H c) :
      0 < gap p L H a := by
    have id : (c-b)*gap p L H a = (c-a)*gap p L H b + (a-b)*gap p L H c +
        p*(H-L)*(c-b)*(a-b)*(c-a) := by unfold gap;grind
    have left := Int.mul_nonneg (show 0≤c-a by omega) gb
    have right := Int.mul_nonneg (show 0≤a-b by omega) gc
    have extra := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos pp (show 0 < H-L by omega))
      (show 0 < c-b by omega)) (show 0 < a-b by omega)) (show 0 < c-a by omega)
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤c-b by omega) (show gap p L H a≤0 by omega)
    omega

  let Adj (p u v w z : Int) := 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z ∧
    u^2 < p*v^2 ∧ p*z^2 < w^2 ∧ u*z+1=v*w

  have left_gap {p u v w z : Int} (h : Adj p u v w z) :
      gap p (u^2) (p*v^2) (u*z) = (u^2*(p*v^2))*(w^2-p*z^2-1) := by
    obtain ⟨_,_,_,_,_,_,det⟩ := h
    unfold gap;rw [det];grind

  have right_gap {p u v w z : Int} (h : Adj p u v w z) :
      gap p (p*z^2) (w^2) (u*z) = (p*z^2*w^2)*(p*v^2-u^2-1) := by
    obtain ⟨_,_,_,_,_,_,det⟩ := h
    unfold gap;rw [det];grind

  have sqpos {x : Int} (h : 0 < x) : 0 < x^2 := by have := Int.mul_pos h h;grind

  have left_cap {p u v w z : Int} (pp : 0 < p) (h : Adj p u v w z) :
      0≤gap p (u^2) (p*v^2) (u*z) := by
    have r := h.2.2.2.2.2.1
    rw [left_gap h]
    exact Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (sqpos h.1) (Int.mul_pos pp (sqpos h.2.1))))
      (by omega)

  have right_cap {p u v w z : Int} (pp : 0 < p) (h : Adj p u v w z) :
      0≤gap p (p*z^2) (w^2) (u*z) := by
    have l := h.2.2.2.2.1
    rw [right_gap h]
    exact Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (Int.mul_pos pp (sqpos h.2.2.2.1)) (sqpos h.2.2.1)))
      (by omega)

  -- At a cross-product with two unit norms the difference vector takes over,
  -- provided p≥3. Its norm is ±2r where r²=p−1.
  have unit_corner {p u v w z : Int} (hp : 3≤p)
      (h : Adj p u v w z) (l : p*v^2=u^2+1) (r : w^2=p*z^2+1) : Good p (u*z) := by
    obtain ⟨pu,pv,pw,pz,_,_,det⟩ := h
    let B := u*w-p*v*z
    have unit : B^2=p-1 := by
      calc B^2 = (u^2-p*v^2)*(w^2-p*z^2)+p*(v*w-u*z)^2 := by dsimp [B];grind
           _ = p-1 := by rw [show u^2-p*v^2 = -1 by omega,show w^2-p*z^2=1 by omega,
                               show v*w-u*z=1 by omega];grind
    have wu : w = -B*u+p*v := by
      calc w = (p*v^2-u^2)*w := by rw [show p*v^2-u^2=1 by omega];simp
           _ = -B*u+p*v*(v*w-u*z) := by dsimp [B];grind
           _ = _ := by rw [show v*w-u*z=1 by omega];grind
    have zu : z = -B*v+u := by
      calc z = (p*v^2-u^2)*z := by rw [show p*v^2-u^2=1 by omega];simp
           _ = -B*v+u*(v*w-u*z) := by dsimp [B];grind
           _ = _ := by rw [show v*w-u*z=1 by omega];grind
    have uw : u = B*w+p*z := by
      calc u = (w^2-p*z^2)*u := by rw [show w^2-p*z^2=1 by omega];simp
           _ = B*w+p*z*(v*w-u*z) := by dsimp [B];grind
           _ = _ := by rw [show v*w-u*z=1 by omega];grind
    have vw : v = B*z+w := by
      calc v = (w^2-p*z^2)*v := by rw [show w^2-p*z^2=1 by omega];simp
           _ = B*z+w*(v*w-u*z) := by dsimp [B];grind
           _ = _ := by rw [show v*w-u*z=1 by omega];grind
    have separated : B ≤ -2 ∨ 2 ≤ B := by
      by_cases q : B ≤ -2
      · exact Or.inl q
      · apply Or.inr
        by_cases f : B= -1 ∨ B=0 ∨ B=1
        · rcases f with t|t|t <;> rw [t] at unit <;> grind
        · omega
    have vsmall : v≤u := by
      apply Classical.byContradiction
      intro bad
      have e := Int.mul_nonneg (show 0≤v-u by omega) (show 0≤v+u by omega)
      have big := Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt (sqpos pv))
      have pos := sqpos pv
      grind
    have zsmall : z≤w := by
      apply Classical.byContradiction
      intro bad
      have e := Int.mul_nonneg (show 0≤z-w by omega) (show 0≤z+w by omega)
      have big := Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt (sqpos pz))
      have pos := sqpos pz
      grind
    have margin (t x y : Int) (ht : 2≤t) (py : 0 < y) (xy : y≤x) :
        let U := (t-1)*x+p*y
        let V := x+(t-1)*y
        0 < U ∧ 0 < V ∧ t*x*y < (t-1)*U*V := by
      dsimp
      have px : 0 < x := by omega
      have py' := Int.mul_pos (show 0 < p by omega) py
      have tx := Int.mul_le_mul_of_nonneg_right (show 1≤t-1 by omega) (show 0≤x by omega)
      have ty := Int.mul_pos (show 0 < t by omega) py
      let U := (t-1)*x+p*y
      let V := x+(t-1)*y
      have ux : x < U := by dsimp [U];grind
      have vy : t*y≤V := by dsimp [V];grind
      have uv := Int.mul_lt_mul_of_pos_right ux ty
      have uv' := Int.mul_le_mul_of_nonneg_left vy (show 0≤U by omega)
      have uv'' := Int.mul_le_mul_of_nonneg_right (show 1≤t-1 by omega)
        (Int.mul_nonneg (show 0≤U by omega) (show 0≤V by omega))
      change 0 < U ∧ 0 < V ∧ t*x*y < (t-1)*U*V
      exact ⟨by omega,by omega,by grind⟩
    rcases separated with neg | pos
    · let t := -B
      let U := (t-1)*u+p*v
      let V := u+(t-1)*v
      have ht : 2≤t := by dsimp [t];omega
      have normp : p=t^2+1 := by dsimp [t];grind
      have bounds := margin t u v ht pv vsmall
      change 0 < U ∧ 0 < V ∧ t*u*v < (t-1)*U*V at bounds
      have Ueq : U=w-u := by dsimp [U,t];grind
      have Veq : V=z-v := by dsimp [V,t];grind
      have eq : U^2=p*V^2+2*t := by rw [Ueq,Veq];dsimp [t,B];grind
      have id : p*V-(t-1)*U=2*t*u := by dsimp [U,V];rw [normp];grind
      have aeq : 2*t*(u*z)-p*V^2+(t-1)*U*V=2*t*u*v := by
        calc _ = 2*t*(u*z)-(p*V-(t-1)*U)*V := by grind
             _ = 2*t*u*v := by rw [id,Veq];grind
      have po := Int.mul_pos (Int.mul_pos (show 0 < 2*t by omega) pu) pv
      have inside := Int.mul_pos (show 0 < (t-1)*U*V+(2*t*(u*z)-p*V^2) by grind)
        (show 0 < (t-1)*U*V-(2*t*(u*z)-p*V^2) by grind)
      apply window_test (u:=U) (v:=V) (D:=2*t) (H:=U^2) (by omega)
        (Int.mul_pos (show 0 < p by omega) (sqpos bounds.2.1)) (by omega) eq (by grind)
      have rad : p-2*t=(t-1)^2 := by rw [normp];grind
      rw [rad];grind
    · let t := B
      let U := (t-1)*w+p*z
      let V := w+(t-1)*z
      have normp : p=t^2+1 := by dsimp [t];omega
      have bounds := margin t w z pos pz zsmall
      change 0 < U ∧ 0 < V ∧ t*w*z < (t-1)*U*V at bounds
      have Ueq : U=u-w := by dsimp [U,t];grind
      have Veq : V=v-z := by dsimp [V,t];grind
      have eq : p*V^2=U^2+2*t := by rw [Ueq,Veq];dsimp [t,B];grind
      have id : U-(t-1)*V=2*t*z := by dsimp [U,V];rw [normp];grind
      have aeq : 2*t*(u*z)-U^2+(t-1)*U*V=2*t*w*z := by
        calc _ = 2*t*(u*z)-(U-(t-1)*V)*U := by grind
             _ = 2*t*w*z := by rw [id,Ueq];grind
      have po := Int.mul_pos (Int.mul_pos (show 0 < 2*t by omega) pw) pz
      have inside := Int.mul_pos (show 0 < (t-1)*U*V+(2*t*(u*z)-U^2) by grind)
        (show 0 < (t-1)*U*V-(2*t*(u*z)-U^2) by grind)
      apply window_test (u:=U) (v:=V) (D:=2*t) (H:=p*V^2) (by omega)
        (sqpos bounds.1) (by omega) eq (by grind)
      have rad : p-2*t=(t-1)^2 := by rw [normp];grind
      rw [rad];grind

  let SquareAlternative (p a : Int) :=
    Good p a ∨ (p=2 ∧ ∃ b : Int, 8*a*(a+1)+1=b^2)

  have corner {p u v w z : Int} (hp : 2≤p) (h : Adj p u v w z) : SquareAlternative p (u*z) := by
    have pp : 0 < p := by omega
    have lt := h.2.2.2.2.1
    have rt := h.2.2.2.2.2.1
    by_cases big : 1 < w^2-p*z^2
    · left
      apply from_gap (u:=u) (v:=v) pp (sqpos h.1) lt (by grind)
      rw [left_gap h]
      exact Int.mul_pos (Int.mul_pos (sqpos h.1) (Int.mul_pos pp (sqpos h.2.1))) (by omega)
    by_cases other : 1 < p*v^2-u^2
    · left
      apply from_gap (u:=w) (v:=z) pp (Int.mul_pos pp (sqpos h.2.2.2.1)) rt (by grind)
      rw [right_gap h]
      exact Int.mul_pos (Int.mul_pos (Int.mul_pos pp (sqpos h.2.2.2.1)) (sqpos h.2.2.1)) (by omega)
    by_cases large : 3≤p
    · exact Or.inl (unit_corner large h (by omega) (by omega))
    have p2 : p=2 := by omega
    subst p
    obtain ⟨_,_,_,_,_,_,det⟩ := h
    have l : u^2-2*v^2 = -1 := by omega
    have r : w^2-2*z^2 = 1 := by omega
    have norm : (u*w-2*v*z)^2 = 1 := by
      calc _ = (u^2-2*v^2)*(w^2-2*z^2)+2*(v*w-u*z)^2 := by grind
           _ = 1 := by rw [l,r,show v*w-u*z=1 by omega];decide
    right
    exact ⟨rfl,u*w+2*v*z,by
      calc 8*(u*z)*(u*z+1)+1 = 8*(u*z)*(v*w)+(u*w-2*v*z)^2 := by rw [norm,det]
           _ = _ := by grind⟩

  have cover {p a : Int} (hp : 2≤p)
      (irr : ∀ x y : Int, 0 < y → x^2 ≠ p*y^2) (fuel : Nat)
      (u v w z : Int) (adj : Adj p u v w z) (left : u*z≤a) (reach : a≤u*z+fuel) : SquareAlternative p a := by
    induction fuel generalizing u v w z with
    | zero =>
      have eq : a=u*z := by omega
      rw [eq];exact corner hp adj
    | succ k ih =>
      by_cases same : a=u*z
      · rw [same];exact corner hp adj
      have old := adj
      obtain ⟨pu,pv,pw,pz,l,r,det⟩ := adj
      have pp : 0 < p := by omega
      by_cases low : (u+w)^2 < p*(v+z)^2
      · have next : Adj p (u+w) (v+z) w z := ⟨by omega,by omega,pw,pz,low,r,by grind⟩
        have inc : u*z < (u+w)*z := by have := Int.mul_pos pw pz;grind
        by_cases early : a < (u+w)*z
        · left
          apply from_gap (u:=w) (v:=z) pp (Int.mul_pos pp (sqpos pz)) r (by grind)
          exact interior pp r (by omega) early (right_cap pp old) (right_cap pp next)
        · exact ih (u+w) (v+z) w z next (by omega) (by omega)
      · have ne := irr (u+w) (v+z) (by omega)
        have high : p*(v+z)^2 < (u+w)^2 := by omega
        have next : Adj p u v (u+w) (v+z) := ⟨pu,pv,by omega,by omega,l,high,by grind⟩
        have inc : u*z < u*(v+z) := by have := Int.mul_pos pu pv;grind
        by_cases early : a < u*(v+z)
        · left
          apply from_gap (u:=u) (v:=v) pp (sqpos pu) l (by grind)
          exact interior pp l (by omega) early (left_cap pp old) (left_cap pp next)
        · exact ih u v (u+w) (v+z) next (by omega) (by omega)

  have no_ratio {p : Nat} (ns : ∀ k : Nat, p≠k^2) (u v : Int) (pv : 0 < v) :
      u^2 ≠ (p:Int)*v^2 := by
    intro eq
    have eq' := congrArg Int.natAbs eq
    simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at eq'
    have pos : 0 < v.natAbs := by have := Int.natAbs_of_nonneg (show 0≤v by omega);omega
    have dvd : v.natAbs ∣ u.natAbs := (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
      ⟨p,by rw [eq',Nat.mul_comm]⟩
    obtain ⟨m,hm⟩ := dvd
    apply ns m
    apply Nat.mul_left_cancel (Nat.pow_pos (n:=2) pos)
    calc v.natAbs^2*p = u.natAbs^2 := by rw [eq',Nat.mul_comm]
         _ = v.natAbs^2*m^2 := by rw [hm,Nat.mul_pow]

  -- Every possible exception has core 2 and satisfies a square condition.
  have core_dichotomy {p : Nat} (hp : 2≤p) (ns : ∀ k : Nat, p≠k^2) (a : Nat) (pa : 0 < a)
      (r : Nat) (lower : r^2 < p) (upper : p < (r+1)^2) : SquareAlternative p a := by
    have ir := no_ratio ns
    have hp' : 2≤(p:Int) := by omega
    have pp : 0 < (p:Int) := by omega
    have lo : (r:Int)^2 < p := by simpa only [← Int.natCast_pow] using Int.ofNat_lt.mpr lower
    have hi : (p:Int) < ((r:Int)+1)^2 := by
      simpa only [Int.natCast_pow,Int.natCast_succ] using Int.ofNat_lt.mpr upper
    have pr : 0 < (r:Int) := by
      by_cases z : r=0
      · subst r; simp at hi;omega
      · omega
    have adj : Adj p r 1 (r+1) 1 := ⟨pr,by decide,by omega,by decide,by simpa using lo,
      by simpa using hi,by grind⟩
    by_cases start : (r:Int) ≤ a
    · exact cover hp' ir a r 1 (r+1) 1 adj (by simpa using start) (by grind)
    have bound : ((r:Int)+1)^2 < 2*(p:Int) := by
      by_cases small : r=1
      · subst r;omega
      · have x : 2≤(r:Int) := by omega
        have ineq := Int.mul_nonneg (show 0≤(r:Int)-2 by omega) (show 0≤(r:Int) by omega)
        grind
    have one : 0 < gap p ((p:Int)*1^2) (((r:Int)+1)^2) 1 := by
      have extra := Int.mul_pos (show 0 < 2*(p:Int) by omega) (show 0 < 2*(p:Int)-((r:Int)+1)^2 by omega)
      unfold gap;grind
    left
    apply from_gap (L:=(p:Int)*1^2) (H:=((r:Int)+1)^2) (u:=(r:Int)+1) (v:=1) pp (by simpa using pp) (by simpa using hi) (by grind)
    by_cases first : a=1
    · subst a;exact one
    · exact interior pp (by simpa using hi) (by omega) (show (a:Int) < (r:Int)*1 by omega)
        (Int.le_of_lt one) (right_cap pp adj)
  have choose := core_dichotomy hp ns a ha (Nat.sqrt p) (by
    have le := Nat.sqrt_le p
    have ne := ns (Nat.sqrt p)
    rw [Nat.pow_two] at ne ⊢
    omega) (by simpa only [Nat.pow_two] using Nat.lt_succ_sqrt p)
  rcases choose with good | ⟨p2,b,hb⟩
  · exact Or.inl (natural_witnesses good)
  · right
    refine ⟨by omega,b.natAbs,?_⟩
    have eq : ((8*a*(a+1)+1:Nat):Int) = b^2 := by
      rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_add]
      exact hb
    simpa only [Int.natAbs_natCast,Int.natAbs_pow] using congrArg Int.natAbs eq

private theorem least_endpoint {d a : Nat} (hd : 0 < d) (ha : 0 < a)
    (radical : ∀ r, d ∣ r^2 → d ∣ r) :
    (d*a^2 < d*(a+1)^2 ∧ ∃ s, (d*a^2)*(d*(a+1)^2) = s^2) ∧
    ∀ k, d*a^2 < k → (∃ r, d*a^2*k = r^2) → d*(a+1)^2 ≤ k := by
  constructor
  · refine ⟨Nat.mul_lt_mul_of_pos_left ?_ hd, d*a*(a+1), ?_⟩
    · simp only [Nat.pow_two,Nat.succ_mul,Nat.mul_succ]; omega
    · simp only [Nat.pow_two]; ac_rfl
  · rintro k above ⟨r,hr⟩
    have ar : a ∣ r := (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
      ⟨d*k,by rw [← hr]; ac_rfl⟩
    obtain ⟨v,rfl⟩ := ar
    have eq : d*k = v^2 := Nat.mul_left_cancel (Nat.pow_pos (n:=2) ha) (by
      calc a^2*(d*k) = d*a^2*k := by ac_rfl
           _ = (a*v)^2 := hr
           _ = a^2*v^2 := Nat.mul_pow _ _ _)
    obtain ⟨j,rfl⟩ := radical v ⟨k,eq.symm⟩
    have kj : k = d*j^2 := Nat.mul_left_cancel hd (by
      calc d*k = (d*j)^2 := eq
           _ = d*(d*j^2) := by simp only [Nat.pow_two]; ac_rfl)
    rw [kj] at above ⊢
    have more : a < j := by
      apply Classical.byContradiction
      intro h
      have q := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show j ≤ a by omega) 2)
      omega
    exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left more 2)

private theorem root_residue (a b : Nat) (eq : 8*a*(a+1)+1=b^2) :
    b%4=1 ∨ b%4=3 := by
  have left : (8*a*(a+1)+1)%4=1 := by
    rw [show 8*a*(a+1)+1=4*(2*a*(a+1))+1 by grind];omega
  rw [eq,Nat.pow_mod] at left
  rcases (show b%4=0 ∨ b%4=1 ∨ b%4=2 ∨ b%4=3 by omega) with h|h|h|h
  · rw [h] at left;contradiction
  · exact Or.inl h
  · rw [h] at left;contradiction
  · exact Or.inr h

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305709.main := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  apply (Set.finite_Iic (2*(max B C)^2)).subset
  rintro n ⟨hn,hnonsquare,hfail⟩
  change n ≤ 2*(max B C)^2
  obtain ⟨d,t,hd,ht,hdt,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have ne : n=d*t^2 := by rw [← hdt,Nat.mul_comm]
  rw [ne] at hnonsquare hfail ⊢
  have big : 2≤d := by
    by_cases one : d=1
    · subst d;exact False.elim (hnonsquare ⟨t,by rw [Nat.one_mul,Nat.pow_two]⟩)
    · omega
  have radical (r : Nat) (h : d ∣ r^2) : d ∣ r := (hs.dvd_pow_iff_dvd (n:=2) (by decide)).mp h
  have ns (k : Nat) : d ≠ k^2 := by
    intro bad
    have dvd := radical k (bad ▸ Nat.dvd_refl _)
    have kp : 0 < k := by
      by_cases z : k=0
      · subst k;simp at bad;omega
      · omega
    have le := Nat.le_of_dvd kp dvd
    by_cases one : k=1
    · subst k;simp at bad;omega
    · have twice := Nat.mul_le_mul_right k (show 2≤k by omega)
      rw [Nat.pow_two] at bad
      omega
  have endpoint := least_endpoint hd ht radical
  have nonempty : {k : ℕ | d*t^2 < k ∧ IsSquare (k * (d*t^2))}.Nonempty := by
    obtain ⟨lt,z,eq⟩ := endpoint.1
    exact ⟨d*(t+1)^2,lt,z,by rw [Nat.mul_comm,eq,Nat.pow_two]⟩
  have low : d*(t+1)^2 ≤ A072905 (d*t^2) := by
    have hmem := Nat.sInf_mem nonempty
    obtain ⟨lt,z,eq⟩ := hmem
    apply endpoint.2 _ lt
    exact ⟨z,by rw [Nat.mul_comm,eq,Nat.pow_two]⟩
  have noTriple : ¬ ∃ x y z : ℕ, d*t^2 < x ∧ x < y ∧ y < d*(t+1)^2 ∧ d*t^2*x*y=z^2 := by
    rintro ⟨x,y,z,hx,hy,hy',hz⟩
    have ay : a (d*t^2) ≤ y := Nat.sInf_le ⟨x,hx,hy,z,by rw [hz,Nat.pow_two]⟩
    omega
  rcases natural_dichotomy d t big ht ns with good | ⟨two,b,square⟩
  · exact False.elim (noTriple good)
  subst d
  by_cases small : t ≤ max B C
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left small 2)
  exfalso
  rcases root_residue t b square with mod1|mod3
  · exact noTriple (hB t b (by omega) square mod1)
  · exact noTriple (hC t b (by omega) square mod3)

end OMA.R_oeis_a305709_R2
