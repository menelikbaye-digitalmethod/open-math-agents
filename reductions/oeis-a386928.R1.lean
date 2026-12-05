import OMAStatements.S_oeis_a386928

/-!
# Algebraic lower bounds for A386928
Credit: @brennanmceachran

Explicit rational points give all positive lower bounds in the table. For each
point (and the sum when two are needed) a modular obstruction to rational
halving certifies independence by descent. The remaining subproblems are
Mordell–Weil rank upper bounds for the three possible tabulated ranks.
-/
namespace OMA.R_oeis_a386928_R1
open OMA.S_oeis_a386928



open Polynomial WeierstrassCurve.Affine.Point

theorem noRatRoot (n : ℕ) (hn : 0 < n) (x : ℚ) :
    x^3 + (n : ℚ)*x + n ≠ 0 := by
  intro h
  let p : ℤ[X] := X^3 + C (n : ℤ) * X + C (n : ℤ)
  have hm : p.Monic := by unfold p; monicity!
  have he : aeval x p = 0 := by simpa [p] using h
  obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hm he
  subst x
  change (z : ℚ)^3 + (n : ℚ)*(z : ℚ) + n = 0 at h
  have hzroot : z^3 + (n : ℤ)*z + n = 0 := by exact_mod_cast h
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  by_cases hneg : z < 0
  · have h1 : z+1 ≤ 0 := by omega
    have hc : z^3 < 0 := by simpa using Odd.pow_neg (show Odd 3 by decide) hneg
    nlinarith only [hzroot, hc, mul_nonpos_of_nonneg_of_nonpos hn'.le h1]
  · have hz' : 0 ≤ z := le_of_not_gt hneg
    have hc : 0 ≤ z^3 := pow_nonneg hz' _
    nlinarith only [hzroot, hc, mul_nonneg hn'.le hz', hn']

theorem double_eq_zero (n : ℕ) (hn : 0 < n) (P : (E n).toAffine.Point)
    (h : P+P=0) : P=0 := by
  cases P with
  | zero => rfl
  | some x y hP =>
    by_cases hy : y = (E n).toAffine.negY x y
    · change y = -y-0*x-0 at hy
      have he := ((E n).toAffine.equation_iff x y).mp hP.1
      change y^2+0*x*y+0*y=x^3+0*x^2+(n:ℚ)*x+n at he
      have hy' : y=0 := by linarith
      rw [hy'] at he
      exact (noRatRoot n hn x (by linarith only [he])).elim
    · rw [add_self_of_Y_ne hy] at h
      contradiction

end OMA.R_oeis_a386928_R1

namespace OMA.R_oeis_a386928_R1
open OMA.S_oeis_a386928

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

theorem noRatQuartic (a b c e : ℤ) (p : ℕ)
    (cert : ∀ u : ZMod p, u^4 + (a : ZMod p)*u^3 + (b : ZMod p)*u^2 + (c : ZMod p)*u + (e : ZMod p) ≠ 0) (x : ℚ) :
    x^4 + (a : ℚ)*x^3 + (b : ℚ)*x^2 + (c : ℚ)*x + (e : ℚ) ≠ 0 := by
  intro h
  let f : ℤ[X] := X^4 + C a*X^3 + C b*X^2 + C c*X + C e
  have hm : f.Monic := by unfold f; monicity!
  have he : aeval x f = 0 := by simpa [f] using h
  obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hm he
  subst x
  change (z : ℚ)^4 + (a : ℚ)*(z : ℚ)^3 + (b : ℚ)*(z : ℚ)^2 + (c : ℚ)*(z : ℚ) + (e : ℚ) = 0 at h
  have hi : z^4 + a*z^3 + b*z^2 + c*z + e = 0 := by
    exact_mod_cast h
  exact cert z (by simpa using congrArg (fun k : ℤ => (k : ZMod p)) hi)

theorem noHalf (n : ℕ) (a d : ℤ) (p : ℕ) (t v : ℚ)
    (ht : (d : ℚ)*t=a) (hv : (E n).toAffine.Nonsingular t v)
    (cert : ∀ u : ZMod p, u^4 + (-4*(a : ZMod p))*u^3 + (-2*(n : ZMod p)*(d : ZMod p)^2)*u^2 + (-(8*(n : ZMod p)*(d : ZMod p)^3+4*(a : ZMod p)*(n : ZMod p)*(d : ZMod p)^2))*u + ((n : ZMod p)^2*(d : ZMod p)^4-4*(a : ZMod p)*(n : ZMod p)*(d : ZMod p)^3) ≠ 0) (R : (E n).toAffine.Point) :
    R+R ≠ .some t v hv := by
  intro h
  cases R with
  | zero => contradiction
  | some x y hR =>
    let W := (E n).toAffine
    by_cases hy : y = W.negY x y
    · rw [add_self_of_Y_eq hy] at h
      contradiction
    rw [add_self_of_Y_ne hy] at h
    have hx := (WeierstrassCurve.Affine.Point.some.inj h).1
    let s := W.slope x x y y
    have he := (W.equation_iff x y).mp hR.1
    change y^2+0*x*y+0*y=x^3+0*x^2+(n:ℚ)*x+n at he
    have hd : y - W.negY x y ≠ 0 := sub_ne_zero.mpr hy
    have hs := div_mul_cancel₀ (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y) hd
    rw [← slope_of_Y_ne (W := W) (x₁ := x) rfl hy] at hs
    change s*(y-(-y-0*x-0)) = 3*x^2+2*0*x+(n:ℚ)-0*y at hs
    have hx' : t = s^2-2*x := by
      rw [← hx]
      change s^2+0*s-0-x-x = s^2-2*x
      ring
    have q : x^4-2*n*x^2-8*n*x+n^2-4*t*(x^3+n*x+n) = (0:ℚ) := by
      rw [hx']
      linear_combination -(2*y*s+(3*x^2+n))*hs + 4*s^2*he
    have scaled : ((d : ℚ)*x)^4 + (-4*(a : ℚ))*((d : ℚ)*x)^3 + (-2*(n : ℚ)*(d : ℚ)^2)*((d : ℚ)*x)^2 + (-(8*(n : ℚ)*(d : ℚ)^3+4*(a : ℚ)*(n : ℚ)*(d : ℚ)^2))*((d : ℚ)*x) + ((n : ℚ)^2*(d : ℚ)^4-4*(a : ℚ)*(n : ℚ)*(d : ℚ)^3) = 0 := by
      linear_combination (d : ℚ)^4*q + 4*(d : ℚ)^3*(x^3+n*x+n)*ht
    have bound := noRatQuartic (-4*a) (-2*(n:ℤ)*d^2) (-(8*(n:ℤ)*d^3+4*a*n*d^2))
      ((n:ℤ)^2*d^4-4*a*n*d^3) p (by simpa using cert) ((d : ℚ)*x)
    exact bound (by simpa using scaled)

end OMA.R_oeis_a386928_R1

namespace OMA.R_oeis_a386928_R1.RankDescent
variable {G : Type*} [AddCommGroup G]

theorem relation (P Q : G) (cancel : ∀ z : G, z+z=0 → z=0)
    (hp : ∀ z : G, z+z ≠ P) (hq : ∀ z : G, z+z ≠ Q)
    (hpq : ∀ z : G, z+z ≠ P+Q) :
    ∀ a b : ℤ, a • P + b • Q = 0 → a=0 ∧ b=0 := by
  intro a b h
  by_cases hzero : a=0 ∧ b=0
  · exact hzero
  let z : G := (a/2) • P + (b/2) • Q
  let r : G := (a%2) • P + (b%2) • Q
  have split : (2:ℤ) • z + r = 0 := by
    dsimp [z,r]
    rw [smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
    simpa only [show 2*(a/2)+a%2=a by omega, show 2*(b/2)+b%2=b by omega] using h
  rw [two_zsmul] at split
  have hr : -z + -z = r := by
    calc -z + -z = -(z+z) + ((z+z)+r) := by rw [split]; abel
         _ = r := by abel
  have evenAB : a%2=0 ∧ b%2=0 := by
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · exact ⟨ha,hb⟩
    · exact False.elim (hq (-z) (by simpa [r,ha,hb] using hr))
    · exact False.elim (hp (-z) (by simpa [r,ha,hb] using hr))
    · exact False.elim (hpq (-z) (by simpa [r,ha,hb] using hr))
  have hz : z+z=0 := by simpa [r,evenAB.1,evenAB.2] using split
  obtain ⟨ha,hb⟩ := relation P Q cancel hp hq hpq (a/2) (b/2) (cancel z hz)
  omega
termination_by a b => a.natAbs + b.natAbs
decreasing_by
  have ha := congrArg Int.natAbs (show a=2*(a/2) by omega)
  have hb := congrArg Int.natAbs (show b=2*(b/2) by omega)
  simp only [Int.natAbs_mul] at ha hb
  change a.natAbs = 2*(a/2).natAbs at ha
  change b.natAbs = 2*(b/2).natAbs at hb
  have hn : a.natAbs ≠ 0 ∨ b.natAbs ≠ 0 := by simpa only [ne_eq,Int.natAbs_eq_zero,not_and_or] using hzero
  omega


theorem singleRelation (P : G) (cancel : ∀ z : G, z+z=0 → z=0)
    (hp : ∀ z : G, z+z ≠ P) (a : ℤ) (h : a • P = 0) : a=0 := by
  by_cases hzero : a=0
  · exact hzero
  let z := (a/2) • P
  have split : z+z+(a%2) • P = 0 := by
    dsimp [z]
    rw [← add_smul, ← add_smul, show a/2+a/2+a%2=a by omega]
    exact h
  have he : a%2=0 := by
    rcases Int.emod_two_eq_zero_or_one a with ha | ha
    · exact ha
    · have hz : z+z+P=0 := by simpa [ha] using split
      exact False.elim (hp (-z) (by
        calc -z + -z = -(z+z) + (z+z+P) := by rw [hz]; abel
             _ = P := by abel))
  have hh : z+z=0 := by simpa [he] using split
  have ih := singleRelation P cancel hp (a/2) (cancel z hh)
  omega
termination_by a.natAbs
decreasing_by
  have ha := congrArg Int.natAbs (show a=2*(a/2) by omega)
  simp only [Int.natAbs_mul] at ha
  change a.natAbs=2*(a/2).natAbs at ha
  omega

theorem rankOne {G : Type} [AddCommGroup G] (P : G)
    (cancel : ∀ z : G, z+z=0 → z=0) (hp : ∀ z : G, z+z ≠ P) :
    1 ≤ Module.rank ℤ G := by
  have hi : LinearIndependent ℤ (fun _ : Fin 1 => P) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    exact singleRelation P cancel hp _ (by simpa using hg)
  simpa using hi.cardinal_le_rank

theorem rankTwo {G : Type} [AddCommGroup G] (P Q : G)
    (cancel : ∀ z : G, z+z=0 → z=0) (hp : ∀ z : G, z+z ≠ P)
    (hq : ∀ z : G, z+z ≠ Q) (hpq : ∀ z : G, z+z ≠ P+Q) :
    2 ≤ Module.rank ℤ G := by
  have hi : LinearIndependent ℤ (![P,Q] : Fin 2 → G) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hr : g 0 • P + g 1 • Q = 0 := by simpa [Fin.sum_univ_two] using hg
    obtain ⟨h0,h1⟩ := relation P Q cancel hp hq hpq _ _ hr
    fin_cases i <;> assumption
  simpa using hi.cardinal_le_rank

end OMA.R_oeis_a386928_R1.RankDescent

namespace OMA.R_oeis_a386928_R1
open OMA.S_oeis_a386928
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

namespace At30
private theorem on0 : (E 30).toAffine.Nonsingular (1/4 : ℚ) (49/8 : ℚ) := by
  rw [nonsingular_iff', ((E 30).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 30).toAffine.Point) : z+z ≠ (show (E 30).toAffine.Point from .some (1/4 : ℚ) (49/8 : ℚ) on0) := by
  exact noHalf 30 (1) 4 11 (1/4 : ℚ) (49/8 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 30).toAffine.Point := by
  exact RankDescent.rankOne (show (E 30).toAffine.Point from .some (1/4 : ℚ) (49/8 : ℚ) on0) (double_eq_zero 30 (by decide)) nondouble0
end At30

namespace At31
private theorem on0 : (E 31).toAffine.Nonsingular (33/4 : ℚ) (233/8 : ℚ) := by
  rw [nonsingular_iff', ((E 31).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 31).toAffine.Point) : z+z ≠ (show (E 31).toAffine.Point from .some (33/4 : ℚ) (233/8 : ℚ) on0) := by
  exact noHalf 31 (33) 4 3 (33/4 : ℚ) (233/8 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 31).toAffine.Point := by
  exact RankDescent.rankOne (show (E 31).toAffine.Point from .some (33/4 : ℚ) (233/8 : ℚ) on0) (double_eq_zero 31 (by decide)) nondouble0
end At31

namespace At32
private theorem on0 : (E 32).toAffine.Nonsingular (1/9 : ℚ) (161/27 : ℚ) := by
  rw [nonsingular_iff', ((E 32).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 32).toAffine.Point) : z+z ≠ (show (E 32).toAffine.Point from .some (1/9 : ℚ) (161/27 : ℚ) on0) := by
  exact noHalf 32 (1) 9 7 (1/9 : ℚ) (161/27 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 32).toAffine.Point := by
  exact RankDescent.rankOne (show (E 32).toAffine.Point from .some (1/9 : ℚ) (161/27 : ℚ) on0) (double_eq_zero 32 (by decide)) nondouble0
end At32

namespace At34
private theorem on0 : (E 34).toAffine.Nonsingular (-15/16 : ℚ) (73/64 : ℚ) := by
  rw [nonsingular_iff', ((E 34).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 34).toAffine.Point) : z+z ≠ (show (E 34).toAffine.Point from .some (-15/16 : ℚ) (73/64 : ℚ) on0) := by
  exact noHalf 34 (-15) 16 3 (-15/16 : ℚ) (73/64 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 34).toAffine.Point := by
  exact RankDescent.rankOne (show (E 34).toAffine.Point from .some (-15/16 : ℚ) (73/64 : ℚ) on0) (double_eq_zero 34 (by decide)) nondouble0
end At34

namespace At35
private theorem on0 : (E 35).toAffine.Nonsingular (61661569/1440000 : ℚ) (488902994497/1728000000 : ℚ) := by
  rw [nonsingular_iff', ((E 35).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 35).toAffine.Point) : z+z ≠ (show (E 35).toAffine.Point from .some (61661569/1440000 : ℚ) (488902994497/1728000000 : ℚ) on0) := by
  exact noHalf 35 (61661569) 1440000 13 (61661569/1440000 : ℚ) (488902994497/1728000000 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 35).toAffine.Point := by
  exact RankDescent.rankOne (show (E 35).toAffine.Point from .some (61661569/1440000 : ℚ) (488902994497/1728000000 : ℚ) on0) (double_eq_zero 35 (by decide)) nondouble0
end At35

namespace At36
private theorem on0 : (E 36).toAffine.Nonsingular (0 : ℚ) (6 : ℚ) := by
  rw [nonsingular_iff', ((E 36).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 36).toAffine.Point) : z+z ≠ (show (E 36).toAffine.Point from .some (0 : ℚ) (6 : ℚ) on0) := by
  exact noHalf 36 (0) 1 11 (0 : ℚ) (6 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 36).toAffine.Point := by
  exact RankDescent.rankOne (show (E 36).toAffine.Point from .some (0 : ℚ) (6 : ℚ) on0) (double_eq_zero 36 (by decide)) nondouble0
end At36

namespace At37
private theorem on0 : (E 37).toAffine.Nonsingular (12 : ℚ) (47 : ℚ) := by
  rw [nonsingular_iff', ((E 37).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 37).toAffine.Point) : z+z ≠ (show (E 37).toAffine.Point from .some (12 : ℚ) (47 : ℚ) on0) := by
  exact noHalf 37 (12) 1 3 (12 : ℚ) (47 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 37).toAffine.Point := by
  exact RankDescent.rankOne (show (E 37).toAffine.Point from .some (12 : ℚ) (47 : ℚ) on0) (double_eq_zero 37 (by decide)) nondouble0
end At37

namespace At38
private theorem on0 : (E 38).toAffine.Nonsingular (1201/2304 : ℚ) (841879/110592 : ℚ) := by
  rw [nonsingular_iff', ((E 38).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 38).toAffine.Point) : z+z ≠ (show (E 38).toAffine.Point from .some (1201/2304 : ℚ) (841879/110592 : ℚ) on0) := by
  exact noHalf 38 (1201) 2304 7 (1201/2304 : ℚ) (841879/110592 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 38).toAffine.Point := by
  exact RankDescent.rankOne (show (E 38).toAffine.Point from .some (1201/2304 : ℚ) (841879/110592 : ℚ) on0) (double_eq_zero 38 (by decide)) nondouble0
end At38

namespace At40
private theorem on0 : (E 40).toAffine.Nonsingular (1 : ℚ) (9 : ℚ) := by
  rw [nonsingular_iff', ((E 40).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 40).toAffine.Point) : z+z ≠ (show (E 40).toAffine.Point from .some (1 : ℚ) (9 : ℚ) on0) := by
  exact noHalf 40 (1) 1 13 (1 : ℚ) (9 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 40).toAffine.Point := by
  exact RankDescent.rankOne (show (E 40).toAffine.Point from .some (1 : ℚ) (9 : ℚ) on0) (double_eq_zero 40 (by decide)) nondouble0
end At40

namespace At41
private theorem on0 : (E 41).toAffine.Nonsingular (-8/9 : ℚ) (53/27 : ℚ) := by
  rw [nonsingular_iff', ((E 41).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 41).toAffine.Point) : z+z ≠ (show (E 41).toAffine.Point from .some (-8/9 : ℚ) (53/27 : ℚ) on0) := by
  exact noHalf 41 (-8) 9 7 (-8/9 : ℚ) (53/27 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 41).toAffine.Point := by
  exact RankDescent.rankOne (show (E 41).toAffine.Point from .some (-8/9 : ℚ) (53/27 : ℚ) on0) (double_eq_zero 41 (by decide)) nondouble0
end At41

namespace At42
private theorem on0 : (E 42).toAffine.Nonsingular (793/16 : ℚ) (22525/64 : ℚ) := by
  rw [nonsingular_iff', ((E 42).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 42).toAffine.Point) : z+z ≠ (show (E 42).toAffine.Point from .some (793/16 : ℚ) (22525/64 : ℚ) on0) := by
  exact noHalf 42 (793) 16 17 (793/16 : ℚ) (22525/64 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 42).toAffine.Point := by
  exact RankDescent.rankOne (show (E 42).toAffine.Point from .some (793/16 : ℚ) (22525/64 : ℚ) on0) (double_eq_zero 42 (by decide)) nondouble0
end At42

namespace At43
private theorem on0 : (E 43).toAffine.Nonsingular (1569/256 : ℚ) (94897/4096 : ℚ) := by
  rw [nonsingular_iff', ((E 43).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 43).toAffine.Point) : z+z ≠ (show (E 43).toAffine.Point from .some (1569/256 : ℚ) (94897/4096 : ℚ) on0) := by
  exact noHalf 43 (1569) 256 3 (1569/256 : ℚ) (94897/4096 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 43).toAffine.Point := by
  exact RankDescent.rankOne (show (E 43).toAffine.Point from .some (1569/256 : ℚ) (94897/4096 : ℚ) on0) (double_eq_zero 43 (by decide)) nondouble0
end At43

namespace At45
private theorem on0 : (E 45).toAffine.Nonsingular (4 : ℚ) (17 : ℚ) := by
  rw [nonsingular_iff', ((E 45).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 45).toAffine.Point) : z+z ≠ (show (E 45).toAffine.Point from .some (4 : ℚ) (17 : ℚ) on0) := by
  exact noHalf 45 (4) 1 7 (4 : ℚ) (17 : ℚ) (by norm_num) on0 (by decide) z
private theorem on1 : (E 45).toAffine.Nonsingular (4/49 : ℚ) (2393/343 : ℚ) := by
  rw [nonsingular_iff', ((E 45).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble1 (z : (E 45).toAffine.Point) : z+z ≠ (show (E 45).toAffine.Point from .some (4/49 : ℚ) (2393/343 : ℚ) on1) := by
  exact noHalf 45 (4) 49 13 (4/49 : ℚ) (2393/343 : ℚ) (by norm_num) on1 (by decide) z
private theorem on2 : (E 45).toAffine.Nonsingular (2521/1024 : ℚ) (-428131/32768 : ℚ) := by
  rw [nonsingular_iff', ((E 45).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble2 (z : (E 45).toAffine.Point) : z+z ≠ (show (E 45).toAffine.Point from .some (2521/1024 : ℚ) (-428131/32768 : ℚ) on2) := by
  exact noHalf 45 (2521) 1024 7 (2521/1024 : ℚ) (-428131/32768 : ℚ) (by norm_num) on2 (by decide) z
private theorem sum_points : (show (E 45).toAffine.Point from .some (4 : ℚ) (17 : ℚ) on0)+(show (E 45).toAffine.Point from .some (4/49 : ℚ) (2393/343 : ℚ) on1)=(show (E 45).toAffine.Point from .some (2521/1024 : ℚ) (-428131/32768 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (4 : ℚ) ≠ (4/49 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (4 : ℚ) ≠ (4/49 : ℚ)), E, addX, addY, negY, negAddY]
theorem lower : 2 ≤ Module.rank ℤ (E 45).toAffine.Point := by
  exact RankDescent.rankTwo (show (E 45).toAffine.Point from .some (4 : ℚ) (17 : ℚ) on0) (show (E 45).toAffine.Point from .some (4/49 : ℚ) (2393/343 : ℚ) on1) (double_eq_zero 45 (by decide)) nondouble0 nondouble1 (by rw [sum_points]; exact nondouble2)
end At45

namespace At46
private theorem on0 : (E 46).toAffine.Nonsingular (577/36 : ℚ) (15121/216 : ℚ) := by
  rw [nonsingular_iff', ((E 46).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 46).toAffine.Point) : z+z ≠ (show (E 46).toAffine.Point from .some (577/36 : ℚ) (15121/216 : ℚ) on0) := by
  exact noHalf 46 (577) 36 7 (577/36 : ℚ) (15121/216 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 46).toAffine.Point := by
  exact RankDescent.rankOne (show (E 46).toAffine.Point from .some (577/36 : ℚ) (15121/216 : ℚ) on0) (double_eq_zero 46 (by decide)) nondouble0
end At46

namespace At47
private theorem on0 : (E 47).toAffine.Nonsingular (-23/36 : ℚ) (883/216 : ℚ) := by
  rw [nonsingular_iff', ((E 47).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 47).toAffine.Point) : z+z ≠ (show (E 47).toAffine.Point from .some (-23/36 : ℚ) (883/216 : ℚ) on0) := by
  exact noHalf 47 (-23) 36 11 (-23/36 : ℚ) (883/216 : ℚ) (by norm_num) on0 (by decide) z
private theorem on1 : (E 47).toAffine.Nonsingular (361/144 : ℚ) (23221/1728 : ℚ) := by
  rw [nonsingular_iff', ((E 47).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble1 (z : (E 47).toAffine.Point) : z+z ≠ (show (E 47).toAffine.Point from .some (361/144 : ℚ) (23221/1728 : ℚ) on1) := by
  exact noHalf 47 (361) 144 13 (361/144 : ℚ) (23221/1728 : ℚ) (by norm_num) on1 (by decide) z
private theorem on2 : (E 47).toAffine.Nonsingular (2257/324 : ℚ) (-155665/5832 : ℚ) := by
  rw [nonsingular_iff', ((E 47).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble2 (z : (E 47).toAffine.Point) : z+z ≠ (show (E 47).toAffine.Point from .some (2257/324 : ℚ) (-155665/5832 : ℚ) on2) := by
  exact noHalf 47 (2257) 324 11 (2257/324 : ℚ) (-155665/5832 : ℚ) (by norm_num) on2 (by decide) z
private theorem sum_points : (show (E 47).toAffine.Point from .some (-23/36 : ℚ) (883/216 : ℚ) on0)+(show (E 47).toAffine.Point from .some (361/144 : ℚ) (23221/1728 : ℚ) on1)=(show (E 47).toAffine.Point from .some (2257/324 : ℚ) (-155665/5832 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (-23/36 : ℚ) ≠ (361/144 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (-23/36 : ℚ) ≠ (361/144 : ℚ)), E, addX, addY, negY, negAddY]
theorem lower : 2 ≤ Module.rank ℤ (E 47).toAffine.Point := by
  exact RankDescent.rankTwo (show (E 47).toAffine.Point from .some (-23/36 : ℚ) (883/216 : ℚ) on0) (show (E 47).toAffine.Point from .some (361/144 : ℚ) (23221/1728 : ℚ) on1) (double_eq_zero 47 (by decide)) nondouble0 nondouble1 (by rw [sum_points]; exact nondouble2)
end At47

namespace At48
private theorem on0 : (E 48).toAffine.Nonsingular (97/9 : ℚ) (1151/27 : ℚ) := by
  rw [nonsingular_iff', ((E 48).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 48).toAffine.Point) : z+z ≠ (show (E 48).toAffine.Point from .some (97/9 : ℚ) (1151/27 : ℚ) on0) := by
  exact noHalf 48 (97) 9 7 (97/9 : ℚ) (1151/27 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 48).toAffine.Point := by
  exact RankDescent.rankOne (show (E 48).toAffine.Point from .some (97/9 : ℚ) (1151/27 : ℚ) on0) (double_eq_zero 48 (by decide)) nondouble0
end At48

namespace At49
private theorem on0 : (E 49).toAffine.Nonsingular (0 : ℚ) (7 : ℚ) := by
  rw [nonsingular_iff', ((E 49).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 49).toAffine.Point) : z+z ≠ (show (E 49).toAffine.Point from .some (0 : ℚ) (7 : ℚ) on0) := by
  exact noHalf 49 (0) 1 3 (0 : ℚ) (7 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 49).toAffine.Point := by
  exact RankDescent.rankOne (show (E 49).toAffine.Point from .some (0 : ℚ) (7 : ℚ) on0) (double_eq_zero 49 (by decide)) nondouble0
end At49

namespace At51
private theorem on0 : (E 51).toAffine.Nonsingular (49/16 : ℚ) (983/64 : ℚ) := by
  rw [nonsingular_iff', ((E 51).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 51).toAffine.Point) : z+z ≠ (show (E 51).toAffine.Point from .some (49/16 : ℚ) (983/64 : ℚ) on0) := by
  exact noHalf 51 (49) 16 23 (49/16 : ℚ) (983/64 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 51).toAffine.Point := by
  exact RankDescent.rankOne (show (E 51).toAffine.Point from .some (49/16 : ℚ) (983/64 : ℚ) on0) (double_eq_zero 51 (by decide)) nondouble0
end At51

namespace At52
private theorem on0 : (E 52).toAffine.Nonsingular (4 : ℚ) (18 : ℚ) := by
  rw [nonsingular_iff', ((E 52).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 52).toAffine.Point) : z+z ≠ (show (E 52).toAffine.Point from .some (4 : ℚ) (18 : ℚ) on0) := by
  exact noHalf 52 (4) 1 7 (4 : ℚ) (18 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 52).toAffine.Point := by
  exact RankDescent.rankOne (show (E 52).toAffine.Point from .some (4 : ℚ) (18 : ℚ) on0) (double_eq_zero 52 (by decide)) nondouble0
end At52

namespace At53
private theorem on0 : (E 53).toAffine.Nonsingular (454804/9801 : ℚ) (310548023/970299 : ℚ) := by
  rw [nonsingular_iff', ((E 53).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 53).toAffine.Point) : z+z ≠ (show (E 53).toAffine.Point from .some (454804/9801 : ℚ) (310548023/970299 : ℚ) on0) := by
  exact noHalf 53 (454804) 9801 7 (454804/9801 : ℚ) (310548023/970299 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 53).toAffine.Point := by
  exact RankDescent.rankOne (show (E 53).toAffine.Point from .some (454804/9801 : ℚ) (310548023/970299 : ℚ) on0) (double_eq_zero 53 (by decide)) nondouble0
end At53

namespace At57
private theorem on0 : (E 57).toAffine.Nonsingular (206224/32041 : ℚ) (150708577/5735339 : ℚ) := by
  rw [nonsingular_iff', ((E 57).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 57).toAffine.Point) : z+z ≠ (show (E 57).toAffine.Point from .some (206224/32041 : ℚ) (150708577/5735339 : ℚ) on0) := by
  exact noHalf 57 (206224) 32041 31 (206224/32041 : ℚ) (150708577/5735339 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 57).toAffine.Point := by
  exact RankDescent.rankOne (show (E 57).toAffine.Point from .some (206224/32041 : ℚ) (150708577/5735339 : ℚ) on0) (double_eq_zero 57 (by decide)) nondouble0
end At57

namespace At59
private theorem on0 : (E 59).toAffine.Nonsingular (29761/1296 : ℚ) (5425633/46656 : ℚ) := by
  rw [nonsingular_iff', ((E 59).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 59).toAffine.Point) : z+z ≠ (show (E 59).toAffine.Point from .some (29761/1296 : ℚ) (5425633/46656 : ℚ) on0) := by
  exact noHalf 59 (29761) 1296 7 (29761/1296 : ℚ) (5425633/46656 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 59).toAffine.Point := by
  exact RankDescent.rankOne (show (E 59).toAffine.Point from .some (29761/1296 : ℚ) (5425633/46656 : ℚ) on0) (double_eq_zero 59 (by decide)) nondouble0
end At59

namespace At60
private theorem on0 : (E 60).toAffine.Nonsingular (1 : ℚ) (11 : ℚ) := by
  rw [nonsingular_iff', ((E 60).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 60).toAffine.Point) : z+z ≠ (show (E 60).toAffine.Point from .some (1 : ℚ) (11 : ℚ) on0) := by
  exact noHalf 60 (1) 1 11 (1 : ℚ) (11 : ℚ) (by norm_num) on0 (by decide) z
private theorem on1 : (E 60).toAffine.Nonsingular (1/16 : ℚ) (511/64 : ℚ) := by
  rw [nonsingular_iff', ((E 60).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble1 (z : (E 60).toAffine.Point) : z+z ≠ (show (E 60).toAffine.Point from .some (1/16 : ℚ) (511/64 : ℚ) on1) := by
  exact noHalf 60 (1) 16 7 (1/16 : ℚ) (511/64 : ℚ) (by norm_num) on1 (by decide) z
private theorem on2 : (E 60).toAffine.Nonsingular (2089/225 : ℚ) (-127063/3375 : ℚ) := by
  rw [nonsingular_iff', ((E 60).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble2 (z : (E 60).toAffine.Point) : z+z ≠ (show (E 60).toAffine.Point from .some (2089/225 : ℚ) (-127063/3375 : ℚ) on2) := by
  exact noHalf 60 (2089) 225 7 (2089/225 : ℚ) (-127063/3375 : ℚ) (by norm_num) on2 (by decide) z
private theorem sum_points : (show (E 60).toAffine.Point from .some (1 : ℚ) (11 : ℚ) on0)+(show (E 60).toAffine.Point from .some (1/16 : ℚ) (511/64 : ℚ) on1)=(show (E 60).toAffine.Point from .some (2089/225 : ℚ) (-127063/3375 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (1 : ℚ) ≠ (1/16 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (1 : ℚ) ≠ (1/16 : ℚ)), E, addX, addY, negY, negAddY]
theorem lower : 2 ≤ Module.rank ℤ (E 60).toAffine.Point := by
  exact RankDescent.rankTwo (show (E 60).toAffine.Point from .some (1 : ℚ) (11 : ℚ) on0) (show (E 60).toAffine.Point from .some (1/16 : ℚ) (511/64 : ℚ) on1) (double_eq_zero 60 (by decide)) nondouble0 nondouble1 (by rw [sum_points]; exact nondouble2)
end At60

namespace At61
private theorem on0 : (E 61).toAffine.Nonsingular (492/49 : ℚ) (14083/343 : ℚ) := by
  rw [nonsingular_iff', ((E 61).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 61).toAffine.Point) : z+z ≠ (show (E 61).toAffine.Point from .some (492/49 : ℚ) (14083/343 : ℚ) on0) := by
  exact noHalf 61 (492) 49 3 (492/49 : ℚ) (14083/343 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 61).toAffine.Point := by
  exact RankDescent.rankOne (show (E 61).toAffine.Point from .some (492/49 : ℚ) (14083/343 : ℚ) on0) (double_eq_zero 61 (by decide)) nondouble0
end At61

namespace At62
private theorem on0 : (E 62).toAffine.Nonsingular (6481/576 : ℚ) (646055/13824 : ℚ) := by
  rw [nonsingular_iff', ((E 62).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 62).toAffine.Point) : z+z ≠ (show (E 62).toAffine.Point from .some (6481/576 : ℚ) (646055/13824 : ℚ) on0) := by
  exact noHalf 62 (6481) 576 7 (6481/576 : ℚ) (646055/13824 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 62).toAffine.Point := by
  exact RankDescent.rankOne (show (E 62).toAffine.Point from .some (6481/576 : ℚ) (646055/13824 : ℚ) on0) (double_eq_zero 62 (by decide)) nondouble0
end At62

namespace At63
private theorem on0 : (E 63).toAffine.Nonsingular (1/4 : ℚ) (71/8 : ℚ) := by
  rw [nonsingular_iff', ((E 63).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 63).toAffine.Point) : z+z ≠ (show (E 63).toAffine.Point from .some (1/4 : ℚ) (71/8 : ℚ) on0) := by
  exact noHalf 63 (1) 4 11 (1/4 : ℚ) (71/8 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 63).toAffine.Point := by
  exact RankDescent.rankOne (show (E 63).toAffine.Point from .some (1/4 : ℚ) (71/8 : ℚ) on0) (double_eq_zero 63 (by decide)) nondouble0
end At63

namespace At64
private theorem on0 : (E 64).toAffine.Nonsingular (0 : ℚ) (8 : ℚ) := by
  rw [nonsingular_iff', ((E 64).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 64).toAffine.Point) : z+z ≠ (show (E 64).toAffine.Point from .some (0 : ℚ) (8 : ℚ) on0) := by
  exact noHalf 64 (0) 1 3 (0 : ℚ) (8 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 64).toAffine.Point := by
  exact RankDescent.rankOne (show (E 64).toAffine.Point from .some (0 : ℚ) (8 : ℚ) on0) (double_eq_zero 64 (by decide)) nondouble0
end At64

namespace At70
private theorem on0 : (E 70).toAffine.Nonsingular (249/16 : ℚ) (4493/64 : ℚ) := by
  rw [nonsingular_iff', ((E 70).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 70).toAffine.Point) : z+z ≠ (show (E 70).toAffine.Point from .some (249/16 : ℚ) (4493/64 : ℚ) on0) := by
  exact noHalf 70 (249) 16 3 (249/16 : ℚ) (4493/64 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 70).toAffine.Point := by
  exact RankDescent.rankOne (show (E 70).toAffine.Point from .some (249/16 : ℚ) (4493/64 : ℚ) on0) (double_eq_zero 70 (by decide)) nondouble0
end At70

namespace At71
private theorem on0 : (E 71).toAffine.Nonsingular (2190217/112896 : ℚ) (3548343259/37933056 : ℚ) := by
  rw [nonsingular_iff', ((E 71).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 71).toAffine.Point) : z+z ≠ (show (E 71).toAffine.Point from .some (2190217/112896 : ℚ) (3548343259/37933056 : ℚ) on0) := by
  exact noHalf 71 (2190217) 112896 13 (2190217/112896 : ℚ) (3548343259/37933056 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 71).toAffine.Point := by
  exact RankDescent.rankOne (show (E 71).toAffine.Point from .some (2190217/112896 : ℚ) (3548343259/37933056 : ℚ) on0) (double_eq_zero 71 (by decide)) nondouble0
end At71

namespace At75
private theorem on0 : (E 75).toAffine.Nonsingular (3169/484 : ℚ) (309847/10648 : ℚ) := by
  rw [nonsingular_iff', ((E 75).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 75).toAffine.Point) : z+z ≠ (show (E 75).toAffine.Point from .some (3169/484 : ℚ) (309847/10648 : ℚ) on0) := by
  exact noHalf 75 (3169) 484 13 (3169/484 : ℚ) (309847/10648 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 75).toAffine.Point := by
  exact RankDescent.rankOne (show (E 75).toAffine.Point from .some (3169/484 : ℚ) (309847/10648 : ℚ) on0) (double_eq_zero 75 (by decide)) nondouble0
end At75

namespace At76
private theorem on0 : (E 76).toAffine.Nonsingular (153/16 : ℚ) (2621/64 : ℚ) := by
  rw [nonsingular_iff', ((E 76).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 76).toAffine.Point) : z+z ≠ (show (E 76).toAffine.Point from .some (153/16 : ℚ) (2621/64 : ℚ) on0) := by
  exact noHalf 76 (153) 16 3 (153/16 : ℚ) (2621/64 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 76).toAffine.Point := by
  exact RankDescent.rankOne (show (E 76).toAffine.Point from .some (153/16 : ℚ) (2621/64 : ℚ) on0) (double_eq_zero 76 (by decide)) nondouble0
end At76

namespace At77
private theorem on0 : (E 77).toAffine.Nonsingular (4/81 : ℚ) (6553/729 : ℚ) := by
  rw [nonsingular_iff', ((E 77).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 77).toAffine.Point) : z+z ≠ (show (E 77).toAffine.Point from .some (4/81 : ℚ) (6553/729 : ℚ) on0) := by
  exact noHalf 77 (4) 81 23 (4/81 : ℚ) (6553/729 : ℚ) (by norm_num) on0 (by decide) z
private theorem on1 : (E 77).toAffine.Nonsingular (697/144 : ℚ) (41005/1728 : ℚ) := by
  rw [nonsingular_iff', ((E 77).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble1 (z : (E 77).toAffine.Point) : z+z ≠ (show (E 77).toAffine.Point from .some (697/144 : ℚ) (41005/1728 : ℚ) on1) := by
  exact noHalf 77 (697) 144 31 (697/144 : ℚ) (41005/1728 : ℚ) (by norm_num) on1 (by decide) z
private theorem on2 : (E 77).toAffine.Nonsingular (32410492/7080921 : ℚ) (-431869469023/18842330781 : ℚ) := by
  rw [nonsingular_iff', ((E 77).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble2 (z : (E 77).toAffine.Point) : z+z ≠ (show (E 77).toAffine.Point from .some (32410492/7080921 : ℚ) (-431869469023/18842330781 : ℚ) on2) := by
  exact noHalf 77 (32410492) 7080921 23 (32410492/7080921 : ℚ) (-431869469023/18842330781 : ℚ) (by norm_num) on2 (by decide) z
private theorem sum_points : (show (E 77).toAffine.Point from .some (4/81 : ℚ) (6553/729 : ℚ) on0)+(show (E 77).toAffine.Point from .some (697/144 : ℚ) (41005/1728 : ℚ) on1)=(show (E 77).toAffine.Point from .some (32410492/7080921 : ℚ) (-431869469023/18842330781 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (4/81 : ℚ) ≠ (697/144 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (4/81 : ℚ) ≠ (697/144 : ℚ)), E, addX, addY, negY, negAddY]
theorem lower : 2 ≤ Module.rank ℤ (E 77).toAffine.Point := by
  exact RankDescent.rankTwo (show (E 77).toAffine.Point from .some (4/81 : ℚ) (6553/729 : ℚ) on0) (show (E 77).toAffine.Point from .some (697/144 : ℚ) (41005/1728 : ℚ) on1) (double_eq_zero 77 (by decide)) nondouble0 nondouble1 (by rw [sum_points]; exact nondouble2)
end At77

namespace At78
private theorem on0 : (E 78).toAffine.Nonsingular (1/4 : ℚ) (79/8 : ℚ) := by
  rw [nonsingular_iff', ((E 78).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 78).toAffine.Point) : z+z ≠ (show (E 78).toAffine.Point from .some (1/4 : ℚ) (79/8 : ℚ) on0) := by
  exact noHalf 78 (1) 4 19 (1/4 : ℚ) (79/8 : ℚ) (by norm_num) on0 (by decide) z
private theorem on1 : (E 78).toAffine.Nonsingular (2857/144 : ℚ) (167851/1728 : ℚ) := by
  rw [nonsingular_iff', ((E 78).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble1 (z : (E 78).toAffine.Point) : z+z ≠ (show (E 78).toAffine.Point from .some (2857/144 : ℚ) (167851/1728 : ℚ) on1) := by
  exact noHalf 78 (2857) 144 11 (2857/144 : ℚ) (167851/1728 : ℚ) (by norm_num) on1 (by decide) z
private theorem on2 : (E 78).toAffine.Nonsingular (-959/3844 : ℚ) (-1823249/238328 : ℚ) := by
  rw [nonsingular_iff', ((E 78).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble2 (z : (E 78).toAffine.Point) : z+z ≠ (show (E 78).toAffine.Point from .some (-959/3844 : ℚ) (-1823249/238328 : ℚ) on2) := by
  exact noHalf 78 (-959) 3844 11 (-959/3844 : ℚ) (-1823249/238328 : ℚ) (by norm_num) on2 (by decide) z
private theorem sum_points : (show (E 78).toAffine.Point from .some (1/4 : ℚ) (79/8 : ℚ) on0)+(show (E 78).toAffine.Point from .some (2857/144 : ℚ) (167851/1728 : ℚ) on1)=(show (E 78).toAffine.Point from .some (-959/3844 : ℚ) (-1823249/238328 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (1/4 : ℚ) ≠ (2857/144 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (1/4 : ℚ) ≠ (2857/144 : ℚ)), E, addX, addY, negY, negAddY]
theorem lower : 2 ≤ Module.rank ℤ (E 78).toAffine.Point := by
  exact RankDescent.rankTwo (show (E 78).toAffine.Point from .some (1/4 : ℚ) (79/8 : ℚ) on0) (show (E 78).toAffine.Point from .some (2857/144 : ℚ) (167851/1728 : ℚ) on1) (double_eq_zero 78 (by decide)) nondouble0 nondouble1 (by rw [sum_points]; exact nondouble2)
end At78

namespace At79
private theorem on0 : (E 79).toAffine.Nonsingular (9/4 : ℚ) (131/8 : ℚ) := by
  rw [nonsingular_iff', ((E 79).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 79).toAffine.Point) : z+z ≠ (show (E 79).toAffine.Point from .some (9/4 : ℚ) (131/8 : ℚ) on0) := by
  exact noHalf 79 (9) 4 3 (9/4 : ℚ) (131/8 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 79).toAffine.Point := by
  exact RankDescent.rankOne (show (E 79).toAffine.Point from .some (9/4 : ℚ) (131/8 : ℚ) on0) (double_eq_zero 79 (by decide)) nondouble0
end At79

namespace At81
private theorem on0 : (E 81).toAffine.Nonsingular (0 : ℚ) (9 : ℚ) := by
  rw [nonsingular_iff', ((E 81).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 81).toAffine.Point) : z+z ≠ (show (E 81).toAffine.Point from .some (0 : ℚ) (9 : ℚ) on0) := by
  exact noHalf 81 (0) 1 7 (0 : ℚ) (9 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 81).toAffine.Point := by
  exact RankDescent.rankOne (show (E 81).toAffine.Point from .some (0 : ℚ) (9 : ℚ) on0) (double_eq_zero 81 (by decide)) nondouble0
end At81

namespace At82
private theorem on0 : (E 82).toAffine.Nonsingular (1/4 : ℚ) (81/8 : ℚ) := by
  rw [nonsingular_iff', ((E 82).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 82).toAffine.Point) : z+z ≠ (show (E 82).toAffine.Point from .some (1/4 : ℚ) (81/8 : ℚ) on0) := by
  exact noHalf 82 (1) 4 11 (1/4 : ℚ) (81/8 : ℚ) (by norm_num) on0 (by decide) z
private theorem on1 : (E 82).toAffine.Nonsingular (57/4 : ℚ) (515/8 : ℚ) := by
  rw [nonsingular_iff', ((E 82).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble1 (z : (E 82).toAffine.Point) : z+z ≠ (show (E 82).toAffine.Point from .some (57/4 : ℚ) (515/8 : ℚ) on1) := by
  exact noHalf 82 (57) 4 3 (57/4 : ℚ) (515/8 : ℚ) (by norm_num) on1 (by decide) z
private theorem on2 : (E 82).toAffine.Nonsingular (33/64 : ℚ) (-5711/512 : ℚ) := by
  rw [nonsingular_iff', ((E 82).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble2 (z : (E 82).toAffine.Point) : z+z ≠ (show (E 82).toAffine.Point from .some (33/64 : ℚ) (-5711/512 : ℚ) on2) := by
  exact noHalf 82 (33) 64 3 (33/64 : ℚ) (-5711/512 : ℚ) (by norm_num) on2 (by decide) z
private theorem sum_points : (show (E 82).toAffine.Point from .some (1/4 : ℚ) (81/8 : ℚ) on0)+(show (E 82).toAffine.Point from .some (57/4 : ℚ) (515/8 : ℚ) on1)=(show (E 82).toAffine.Point from .some (33/64 : ℚ) (-5711/512 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (1/4 : ℚ) ≠ (57/4 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (1/4 : ℚ) ≠ (57/4 : ℚ)), E, addX, addY, negY, negAddY]
theorem lower : 2 ≤ Module.rank ℤ (E 82).toAffine.Point := by
  exact RankDescent.rankTwo (show (E 82).toAffine.Point from .some (1/4 : ℚ) (81/8 : ℚ) on0) (show (E 82).toAffine.Point from .some (57/4 : ℚ) (515/8 : ℚ) on1) (double_eq_zero 82 (by decide)) nondouble0 nondouble1 (by rw [sum_points]; exact nondouble2)
end At82

namespace At83
private theorem on0 : (E 83).toAffine.Nonsingular (121068894533231809/1719040862172584196 : ℚ) (21244570927793131323702981113/2253872269226870865811733256 : ℚ) := by
  rw [nonsingular_iff', ((E 83).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 83).toAffine.Point) : z+z ≠ (show (E 83).toAffine.Point from .some (121068894533231809/1719040862172584196 : ℚ) (21244570927793131323702981113/2253872269226870865811733256 : ℚ) on0) := by
  exact noHalf 83 (121068894533231809) 1719040862172584196 7 (121068894533231809/1719040862172584196 : ℚ) (21244570927793131323702981113/2253872269226870865811733256 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 83).toAffine.Point := by
  exact RankDescent.rankOne (show (E 83).toAffine.Point from .some (121068894533231809/1719040862172584196 : ℚ) (21244570927793131323702981113/2253872269226870865811733256 : ℚ) on0) (double_eq_zero 83 (by decide)) nondouble0
end At83

namespace At84
private theorem on0 : (E 84).toAffine.Nonsingular (4 : ℚ) (22 : ℚ) := by
  rw [nonsingular_iff', ((E 84).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 84).toAffine.Point) : z+z ≠ (show (E 84).toAffine.Point from .some (4 : ℚ) (22 : ℚ) on0) := by
  exact noHalf 84 (4) 1 5 (4 : ℚ) (22 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 84).toAffine.Point := by
  exact RankDescent.rankOne (show (E 84).toAffine.Point from .some (4 : ℚ) (22 : ℚ) on0) (double_eq_zero 84 (by decide)) nondouble0
end At84

namespace At85
private theorem on0 : (E 85).toAffine.Nonsingular (11403324/2325625 : ℚ) (88285808707/3546578125 : ℚ) := by
  rw [nonsingular_iff', ((E 85).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 85).toAffine.Point) : z+z ≠ (show (E 85).toAffine.Point from .some (11403324/2325625 : ℚ) (88285808707/3546578125 : ℚ) on0) := by
  exact noHalf 85 (11403324) 2325625 3 (11403324/2325625 : ℚ) (88285808707/3546578125 : ℚ) (by norm_num) on0 (by decide) z
theorem lower : 1 ≤ Module.rank ℤ (E 85).toAffine.Point := by
  exact RankDescent.rankOne (show (E 85).toAffine.Point from .some (11403324/2325625 : ℚ) (88285808707/3546578125 : ℚ) on0) (double_eq_zero 85 (by decide)) nondouble0
end At85

namespace At86
private theorem on0 : (E 86).toAffine.Nonsingular (49/36 : ℚ) (3097/216 : ℚ) := by
  rw [nonsingular_iff', ((E 86).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble0 (z : (E 86).toAffine.Point) : z+z ≠ (show (E 86).toAffine.Point from .some (49/36 : ℚ) (3097/216 : ℚ) on0) := by
  exact noHalf 86 (49) 36 17 (49/36 : ℚ) (3097/216 : ℚ) (by norm_num) on0 (by decide) z
private theorem on1 : (E 86).toAffine.Nonsingular (97/144 : ℚ) (20753/1728 : ℚ) := by
  rw [nonsingular_iff', ((E 86).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble1 (z : (E 86).toAffine.Point) : z+z ≠ (show (E 86).toAffine.Point from .some (97/144 : ℚ) (20753/1728 : ℚ) on1) := by
  exact noHalf 86 (97) 144 13 (97/144 : ℚ) (20753/1728 : ℚ) (by norm_num) on1 (by decide) z
private theorem on2 : (E 86).toAffine.Nonsingular (41089/4356 : ℚ) (-11980367/287496 : ℚ) := by
  rw [nonsingular_iff', ((E 86).toAffine).equation_iff]
  norm_num [E]
private theorem nondouble2 (z : (E 86).toAffine.Point) : z+z ≠ (show (E 86).toAffine.Point from .some (41089/4356 : ℚ) (-11980367/287496 : ℚ) on2) := by
  exact noHalf 86 (41089) 4356 13 (41089/4356 : ℚ) (-11980367/287496 : ℚ) (by norm_num) on2 (by decide) z
private theorem sum_points : (show (E 86).toAffine.Point from .some (49/36 : ℚ) (3097/216 : ℚ) on0)+(show (E 86).toAffine.Point from .some (97/144 : ℚ) (20753/1728 : ℚ) on1)=(show (E 86).toAffine.Point from .some (41089/4356 : ℚ) (-11980367/287496 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (49/36 : ℚ) ≠ (97/144 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (49/36 : ℚ) ≠ (97/144 : ℚ)), E, addX, addY, negY, negAddY]
theorem lower : 2 ≤ Module.rank ℤ (E 86).toAffine.Point := by
  exact RankDescent.rankTwo (show (E 86).toAffine.Point from .some (49/36 : ℚ) (3097/216 : ℚ) on0) (show (E 86).toAffine.Point from .some (97/144 : ℚ) (20753/1728 : ℚ) on1) (double_eq_zero 86 (by decide)) nondouble0 nondouble1 (by rw [sum_points]; exact nondouble2)
end At86
end OMA.R_oeis_a386928_R1

namespace OMA.R_oeis_a386928_R1
open OMA.S_oeis_a386928

/-- Upper bounds for the curves whose table entry is 0. -/
def H1 : Prop := ∀ n : ℕ, 29 ≤ n → n ≤ 87 → vals.getD (n-29) 0 = 0 →
  Module.rank ℤ (E n).toAffine.Point ≤ 0

/-- Upper bounds for the curves whose table entry is 1. -/
def H2 : Prop := ∀ n : ℕ, 29 ≤ n → n ≤ 87 → vals.getD (n-29) 0 = 1 →
  Module.rank ℤ (E n).toAffine.Point ≤ 1

/-- Upper bounds for the curves whose table entry is 2. -/
def H3 : Prop := ∀ n : ℕ, 29 ≤ n → n ≤ 87 → vals.getD (n-29) 0 = 2 →
  Module.rank ℤ (E n).toAffine.Point ≤ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a386928.main := by
  intro h0 h1 h2 n hlo hhi
  interval_cases n
  · exact le_antisymm (h0 29 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h1 30 (by decide) (by decide) rfl) At30.lower
  · exact le_antisymm (h1 31 (by decide) (by decide) rfl) At31.lower
  · exact le_antisymm (h1 32 (by decide) (by decide) rfl) At32.lower
  · exact le_antisymm (h0 33 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h1 34 (by decide) (by decide) rfl) At34.lower
  · exact le_antisymm (h1 35 (by decide) (by decide) rfl) At35.lower
  · exact le_antisymm (h1 36 (by decide) (by decide) rfl) At36.lower
  · exact le_antisymm (h1 37 (by decide) (by decide) rfl) At37.lower
  · exact le_antisymm (h1 38 (by decide) (by decide) rfl) At38.lower
  · exact le_antisymm (h0 39 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h1 40 (by decide) (by decide) rfl) At40.lower
  · exact le_antisymm (h1 41 (by decide) (by decide) rfl) At41.lower
  · exact le_antisymm (h1 42 (by decide) (by decide) rfl) At42.lower
  · exact le_antisymm (h1 43 (by decide) (by decide) rfl) At43.lower
  · exact le_antisymm (h0 44 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h2 45 (by decide) (by decide) rfl) At45.lower
  · exact le_antisymm (h1 46 (by decide) (by decide) rfl) At46.lower
  · exact le_antisymm (h2 47 (by decide) (by decide) rfl) At47.lower
  · exact le_antisymm (h1 48 (by decide) (by decide) rfl) At48.lower
  · exact le_antisymm (h1 49 (by decide) (by decide) rfl) At49.lower
  · exact le_antisymm (h0 50 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h1 51 (by decide) (by decide) rfl) At51.lower
  · exact le_antisymm (h1 52 (by decide) (by decide) rfl) At52.lower
  · exact le_antisymm (h1 53 (by decide) (by decide) rfl) At53.lower
  · exact le_antisymm (h0 54 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h0 55 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h0 56 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h1 57 (by decide) (by decide) rfl) At57.lower
  · exact le_antisymm (h0 58 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h1 59 (by decide) (by decide) rfl) At59.lower
  · exact le_antisymm (h2 60 (by decide) (by decide) rfl) At60.lower
  · exact le_antisymm (h1 61 (by decide) (by decide) rfl) At61.lower
  · exact le_antisymm (h1 62 (by decide) (by decide) rfl) At62.lower
  · exact le_antisymm (h1 63 (by decide) (by decide) rfl) At63.lower
  · exact le_antisymm (h1 64 (by decide) (by decide) rfl) At64.lower
  · exact le_antisymm (h0 65 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h0 66 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h0 67 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h0 68 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h0 69 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h1 70 (by decide) (by decide) rfl) At70.lower
  · exact le_antisymm (h1 71 (by decide) (by decide) rfl) At71.lower
  · exact le_antisymm (h0 72 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h0 73 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h0 74 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h1 75 (by decide) (by decide) rfl) At75.lower
  · exact le_antisymm (h1 76 (by decide) (by decide) rfl) At76.lower
  · exact le_antisymm (h2 77 (by decide) (by decide) rfl) At77.lower
  · exact le_antisymm (h2 78 (by decide) (by decide) rfl) At78.lower
  · exact le_antisymm (h1 79 (by decide) (by decide) rfl) At79.lower
  · exact le_antisymm (h0 80 (by decide) (by decide) rfl) zero_le
  · exact le_antisymm (h1 81 (by decide) (by decide) rfl) At81.lower
  · exact le_antisymm (h2 82 (by decide) (by decide) rfl) At82.lower
  · exact le_antisymm (h1 83 (by decide) (by decide) rfl) At83.lower
  · exact le_antisymm (h1 84 (by decide) (by decide) rfl) At84.lower
  · exact le_antisymm (h1 85 (by decide) (by decide) rfl) At85.lower
  · exact le_antisymm (h2 86 (by decide) (by decide) rfl) At86.lower
  · exact le_antisymm (h0 87 (by decide) (by decide) rfl) zero_le

end OMA.R_oeis_a386928_R1
