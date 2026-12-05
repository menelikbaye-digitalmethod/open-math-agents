import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3
import Mathlib

/-!
# Subset-sum gaps for primitive weird numbers

Let `M = 2^(k+1)`, `p = 2M-a` and `q = 2M+b`. Melfi's proof places the
abundance of `2^k p q` between two bands of divisor sums near multiples of
`2M`. Here the band index also includes the quotient of `(a-1)(b+1)` by
`2M`. This allows offsets whose product exceeds `2M`.

The first hypothesis is an arithmetic gap estimate. The second asks for prime
pairs in these windows at unbounded exponents. The latter is open.

Reference: G. Melfi, *On the conditional infiniteness of primitive weird
numbers*, J. Number Theory 147 (2015), 508–514, doi:10.1016/j.jnt.2014.07.024.
Lean formalization by Koa Okano (@KoaOkano) with OpenAI Codex.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1

/-- Every offset window gives positive abundance and avoids each block of
candidate sums `i*p+j*q+[0,M)`. -/
def H1 : Prop :=
  ∀ M a b u t r : ℕ, (0 < M ∧ a < M ∧ a = b + 4 + 2*u ∧
    (a-1)*(b+1) = 2*M*t+r ∧ (u+t)*b ≤ r ∧ r+(u+t+1)*a < M) →
    let p := 2*M-a
    let q := 2*M+b
    let S := (M-1)*(p+1)*(q+1)
    M < p ∧ M < q ∧ p ≠ q ∧ M*p*q < S ∧
      ∀ i j : ℕ, ¬ (i*p+j*q ≤ S-M*p*q ∧ S-M*p*q < i*p+j*q+M)

/-- The remaining prime-distribution question. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k a b u t r : ℕ, let M := 2^(k+1)
    K ≤ k ∧ (0 < M ∧ a < M ∧ a = b+4+2*u ∧
      (a-1)*(b+1) = 2*M*t+r ∧ (u+t)*b ≤ r ∧ r+(u+t+1)*a < M) ∧
    (2*M-a).Prime ∧ (2*M+b).Prime

/-- Two independent intervals of odd primes would suffice. Their centers have
offsets of order `v²` from `262144*v³`, and their lengths are `2*v`. All
integer choices inside the two intervals satisfy the arithmetic conditions. -/
theorem cubicWindows (v x y : ℕ) (large : 4 ≤ v) (hx : x ≤ v) (hy : y ≤ v) :
    let M := 131072*v^3
    let a := 2048*v^2+20*v+2*y+5
    let b := 2048*v^2+16*v+2*x+1
    ∃ u t r : ℕ, 0 < M ∧ a < M ∧ a = b+4+2*u ∧
      (a-1)*(b+1) = 2*M*t+r ∧ (u+t)*b ≤ r ∧ r+(u+t+1)*a < M := by
  let M := 131072*v^3
  let a := 2048*v^2+20*v+2*y+5
  let b := 2048*v^2+16*v+2*x+1
  let A := 20*v+2*y+4
  let B := 16*v+2*x+2
  let u := 2*v+y-x
  let r := 2048*v^2*(A+B)+A*B
  have uvalue : u+x = 2*v+y := by dsimp [u]; omega
  have amax : a ≤ 2048*v^2+24*v := by dsimp [a]; omega
  have bmax : b ≤ 2048*v^2+19*v := by dsimp [b]; omega
  have Amax : A ≤ 23*v := by dsimp [A]; omega
  have Bmax : B ≤ 19*v := by dsimp [B]; omega
  have ablow : 32*v ≤ A+B := by dsimp [A,B]; omega
  have abhigh : A+B ≤ 42*v := by omega
  have sq : v ≤ v^2 := by
    have h := Nat.mul_le_mul_left v (show 1 ≤ v by omega)
    simpa [pow_two] using h
  have cube : v^2 ≤ v^3 := by
    have h := Nat.mul_le_mul_left (v^2) (show 1 ≤ v by omega)
    simpa [pow_succ] using h
  have vpos : 0 < v := by omega
  have positive : 0 < v^3 := pow_pos vpos _
  have rlow : 2048*v^2*(32*v) ≤ r := by
    dsimp [r]
    exact (Nat.mul_le_mul_left _ ablow).trans (Nat.le_add_right _ _)
  have rmax : r ≤ 2048*v^2*(42*v)+(23*v)*(19*v) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ abhigh) (Nat.mul_le_mul Amax Bmax)
  refine ⟨u,16*v,r,by positivity,?_,?_,?_,?_,?_⟩
  · change a < 131072*v^3
    nlinarith only [amax, sq, cube, positive]
  · change a = b+4+2*u
    dsimp [a,b]
    omega
  · change (a-1)*(b+1) = 2*M*(16*v)+r
    have ha : a-1 = 2048*v^2+A := by dsimp [a,A]; omega
    have hb : b+1 = 2048*v^2+B := by dsimp [b,B]; omega
    rw [ha,hb]
    dsimp [M,r]
    ring
  · change (u+16*v)*b ≤ r
    have bound := Nat.mul_le_mul (show u+16*v ≤ 19*v by omega) bmax
    nlinarith only [bound, rlow, cube]
  · change r+(u+16*v+1)*a < 131072*v^3
    have bound := Nat.mul_le_mul (show u+16*v+1 ≤ 20*v by omega) amax
    nlinarith only [bound, rmax, cube, positive]

/-- A prime in each of the two explicit intervals for arbitrarily large
dyadic `v` gives the prime-pair hypothesis of this reduction. -/
theorem hitsOfCubicWindows
    (hits : ∀ J : ℕ, ∃ j x y : ℕ, let v := 2^j
      J ≤ j ∧ x ≤ v ∧ y ≤ v ∧
        (262144*v^3-(2048*v^2+20*v+2*y+5)).Prime ∧
        (262144*v^3+(2048*v^2+16*v+2*x+1)).Prime) : H2 := by
  intro K
  obtain ⟨j,x,y,hj,hx,hy,hp,hq⟩ := hits (max K 2)
  let v : ℕ := 2^j
  have large : 4 ≤ v := by
    change 2^2 ≤ 2^j
    exact Nat.pow_le_pow_right (by decide) ((le_max_right K 2).trans hj)
  have eqM : 2^(16+3*j+1) = 131072*v^3 := by
    rw [show 16+3*j+1 = 17+j*3 by omega, pow_add, pow_mul]
    norm_num [v]
  obtain ⟨u,t,r,hw⟩ := cubicWindows v x y large hx hy
  refine ⟨16+3*j,2048*v^2+20*v+2*y+5,2048*v^2+16*v+2*x+1,u,t,r,?_⟩
  dsimp only
  rw [eqM]
  refine ⟨by omega,hw,?_,?_⟩
  · rw [show 2*(131072*v^3) = 262144*v^3 by ring]
    exact hp
  · rw [show 2*(131072*v^3) = 262144*v^3 by ring]
    exact hq

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R3.H2 := by
  intro gap hits K
  obtain ⟨k,a,b,u,t,r,hK,hw,hp,hq⟩ := hits K
  obtain ⟨pl,ql,ne,pos,avoid⟩ := gap _ _ _ _ _ _ hw
  exact ⟨k, _, _, hK, hp, hq, pl, ql, ne, pos, fun i j _ _ => avoid i j⟩

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1
