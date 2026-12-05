import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R1
import Mathlib

/-!
For the form q³x²+y²+z², pass the primitive residue tests to the p-adic
integers and descend through square factors to Duke's congruence modulo 8D³.
The squarefree theorem is Theorem 1 in William Duke, On Ternary Quadratic Forms,
https://www.math.ucla.edu/~wdduke/preprints/ternary.pdf.
The remaining analytic case has a small squarefree kernel with a prime factor
congruent to 3 modulo 4, multiplied by the square of a larger integer.
-/

-- Reduction Erdos1107.erdos_1107.variants.two.R1.H2.R1 of step Erdos1107.erdos_1107.variants.two.R1.H2
-- Credit: @peters

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R1_H2_R1

open Filter Real

theorem normUnit {p : ℕ} [Fact p.Prime] (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ‖(a : ℤ_[p])‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp ha))

theorem sameResidue {p : ℕ} [Fact p.Prime] {z a : ℤ_[p]} (h : ‖z-a‖ < 1) :
    PadicInt.toZMod z = PadicInt.toZMod a := by
  obtain ⟨k, hk⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp h
  have h0 := congrArg (PadicInt.toZMod (p := p)) hk
  apply sub_eq_zero.mp
  simpa using h0

theorem liftQuad {p : ℕ} [Fact p.Prime] (A B r : ℤ)
    (h : ‖((A*r^2+B : ℤ) : ℤ_[p])‖ < ‖((2*A*r : ℤ) : ℤ_[p])‖ ^ 2) :
    ∃ v : ℤ_[p], (A : ℤ_[p])*v^2+(B : ℤ_[p]) = 0 ∧ PadicInt.toZMod v = (r : ZMod p) := by
  let f : Polynomial ℤ := Polynomial.C A * Polynomial.X^2 + Polynomial.C B
  have ev (x : ℤ_[p]) : f.aeval x = (A : ℤ_[p])*x^2+(B : ℤ_[p]) := by simp [f]
  have der (x : ℤ_[p]) : f.derivative.aeval x = 2*(A : ℤ_[p])*x := by
    simp [f, Polynomial.derivative_mul, Polynomial.derivative_pow, map_ofNat]
    ring
  have hh : ‖f.aeval (r : ℤ_[p])‖ < ‖f.derivative.aeval (r : ℤ_[p])‖^2 := by
    simpa only [ev, der, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h
  obtain ⟨v, hv, hc, _, _⟩ := hensels_lemma hh
  exact ⟨v, (ev v).symm.trans hv, by simpa using sameResidue (hc.trans_le (PadicInt.norm_le_one _))⟩

theorem oddInequality {p : ℕ} [Fact p.Prime] (e d : ℤ)
    (he : (p : ℤ) ∣ e) (hd : ¬ (p : ℤ) ∣ d) :
    ‖(e : ℤ_[p])‖ < ‖(d : ℤ_[p])‖^2 := by
  simpa [normUnit d hd] using (PadicInt.norm_int_lt_one_iff_dvd (p := p) e).mpr he

theorem twoInequality (e d : ℤ) (he : 8 ∣ e) (hd : ¬ 2 ∣ d) :
    ‖(e : ℤ_[2])‖ < ‖((2*d : ℤ) : ℤ_[2])‖^2 := by
  have bound := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := e) (n := 3)).mpr (by norm_num; exact he)
  have norm2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p (p := 2)
  rw [Int.cast_mul, Int.cast_ofNat, norm_mul, norm2, normUnit (p := 2) d hd]
  norm_num at bound ⊢
  linarith

theorem oneCoordinate {p : ℕ} [Fact p.Prime] (a b c r s t n : ℤ)
    (h : ‖((a*r^2+b*s^2+c*t^2-n : ℤ) : ℤ_[p])‖ < ‖((2*a*r : ℤ) : ℤ_[p])‖^2) :
    ∃ x : ℤ_[p], (a:ℤ_[p])*x^2+(b:ℤ_[p])*(s:ℤ_[p])^2+(c:ℤ_[p])*(t:ℤ_[p])^2 = n ∧
      PadicInt.toZMod x = (r : ZMod p) := by
  have he : a*r^2+(b*s^2+c*t^2-n) = a*r^2+b*s^2+c*t^2-n := by ring
  obtain ⟨x, hx, hm⟩ := liftQuad (p := p) a (b*s^2+c*t^2-n) r (by rwa [he])
  refine ⟨x, ?_, hm⟩
  push_cast at hx
  linear_combination hx

theorem threeCoordinates {p : ℕ} [Fact p.Prime] (a b c r s t n : ℤ)
    (h : let e := ‖((a*r^2+b*s^2+c*t^2-n : ℤ) : ℤ_[p])‖
         e < ‖((2*a*r : ℤ) : ℤ_[p])‖^2 ∨ e < ‖((2*b*s : ℤ) : ℤ_[p])‖^2 ∨
         e < ‖((2*c*t : ℤ) : ℤ_[p])‖^2) :
    ∃ x y z : ℤ_[p], (a:ℤ_[p])*x^2+(b:ℤ_[p])*y^2+(c:ℤ_[p])*z^2 = n ∧
      PadicInt.toZMod x = (r : ZMod p) ∧ PadicInt.toZMod y = (s : ZMod p) ∧
      PadicInt.toZMod z = (t : ZMod p) := by
  rcases h with hr | hs | ht
  · obtain ⟨x, hx, hm⟩ := oneCoordinate a b c r s t n hr
    exact ⟨x, s, t, hx, hm, by simp, by simp⟩
  · have he : b*s^2+a*r^2+c*t^2-n = a*r^2+b*s^2+c*t^2-n := by ring
    obtain ⟨y, hy, hm⟩ := oneCoordinate (p := p) b a c s r t n (by rwa [he])
    exact ⟨r, y, t, by linear_combination hy, by simp, hm, by simp⟩
  · have he : c*t^2+a*r^2+b*s^2-n = a*r^2+b*s^2+c*t^2-n := by ring
    obtain ⟨z, hz, hm⟩ := oneCoordinate (p := p) c a b t r s n (by rwa [he])
    exact ⟨r, s, z, by linear_combination hz, by simp, by simp, hm⟩

theorem oddLift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a b c r s t n : ℤ)
    (he : (a:ZMod p)*(r:ZMod p)^2+(b:ZMod p)*(s:ZMod p)^2+(c:ZMod p)*(t:ZMod p)^2 = n)
    (hd : (a:ZMod p)*(r:ZMod p) ≠ 0 ∨ (b:ZMod p)*(s:ZMod p) ≠ 0 ∨ (c:ZMod p)*(t:ZMod p) ≠ 0) :
    ∃ x y z : ℤ_[p], (a:ℤ_[p])*x^2+(b:ℤ_[p])*y^2+(c:ℤ_[p])*z^2 = n ∧
      PadicInt.toZMod x = (r : ZMod p) ∧ PadicInt.toZMod y = (s : ZMod p) ∧
      PadicInt.toZMod z = (t : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hdiv : (p:ℤ) ∣ a*r^2+b*s^2+c*t^2-n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact sub_eq_zero.mpr he
  have unit (v u : ℤ) (hu : (v:ZMod p)*(u:ZMod p) ≠ 0) : ¬(p:ℤ) ∣ 2*v*u := by
    intro h
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    push_cast at zero
    exact mul_ne_zero h2 hu (by simpa only [mul_assoc] using zero)
  apply threeCoordinates
  rcases hd with hr | hs | ht
  · exact Or.inl (oddInequality _ _ hdiv (unit _ _ hr))
  · exact Or.inr (Or.inl (oddInequality _ _ hdiv (unit _ _ hs)))
  · exact Or.inr (Or.inr (oddInequality _ _ hdiv (unit _ _ ht)))

theorem dyadicLift (a b c r s t n : ℤ)
    (he : (a:ZMod 8)*(r:ZMod 8)^2+(b:ZMod 8)*(s:ZMod 8)^2+(c:ZMod 8)*(t:ZMod 8)^2 = n)
    (hd : ¬2 ∣ a*r ∨ ¬2 ∣ b*s ∨ ¬2 ∣ c*t) :
    ∃ x y z : ℤ_[2], (a:ℤ_[2])*x^2+(b:ℤ_[2])*y^2+(c:ℤ_[2])*z^2 = n ∧
      PadicInt.toZMod x = (r : ZMod 2) ∧ PadicInt.toZMod y = (s : ZMod 2) ∧
      PadicInt.toZMod z = (t : ZMod 2) := by
  have hdiv : (8:ℤ) ∣ a*r^2+b*s^2+c*t^2-n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    exact sub_eq_zero.mpr he
  apply threeCoordinates
  rcases hd with hr | hs | ht
  · exact Or.inl (by simpa only [mul_assoc] using twoInequality _ _ hdiv hr)
  · exact Or.inr (Or.inl (by simpa only [mul_assoc] using twoInequality _ _ hdiv hs))
  · exact Or.inr (Or.inr (by simpa only [mul_assoc] using twoInequality _ _ hdiv ht))

theorem atOddPrime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (q n : ℕ)
    (h : ∃ u v w : ZMod p, (q:ZMod p)^3*u^2+v^2+w^2 = n ∧
      ((q:ZMod p)*u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)) :
    ∃ x y z : ℤ_[p], (q:ℤ_[p])^3*x^2+y^2+z^2 = n ∧
      (PadicInt.toZMod x ≠ 0 ∨ PadicInt.toZMod y ≠ 0 ∨ PadicInt.toZMod z ≠ 0) := by
  obtain ⟨u, v, w, he, hd⟩ := h
  have hv := oddLift (p := p) hp ((q:ℤ)^3) 1 1 u.val v.val w.val n
  simp only [Int.cast_pow, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val, one_mul] at hv
  have hpowers : (q:ZMod p)^3*u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
    rcases hd with hu | hj | hk
    · exact Or.inl (mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hu)) (right_ne_zero_of_mul hu))
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hk)
  obtain ⟨x, y, z, eqn, hx, hy, hz⟩ := hv he hpowers
  exact ⟨x, y, z, eqn, by
    rw [hx, hy, hz]
    rcases hd with hu | hj | hk
    · exact Or.inl (right_ne_zero_of_mul hu)
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hk)⟩

theorem atTwo (q n : ℕ) (hq : q % 2 = 1)
    (h : ∃ u v w : ZMod 8, (q:ZMod 8)^3*u^2+v^2+w^2 = n ∧
      (u.val % 2 = 1 ∨ v.val % 2 = 1 ∨ w.val % 2 = 1)) :
    ∃ x y z : ℤ_[2], (q:ℤ_[2])^3*x^2+y^2+z^2 = n ∧
      (PadicInt.toZMod x ≠ 0 ∨ PadicInt.toZMod y ≠ 0 ∨ PadicInt.toZMod z ≠ 0) := by
  obtain ⟨u, v, w, he, hd⟩ := h
  have nz (k : ℕ) (hodd : k % 2 = 1) : (k:ZMod 2) ≠ 0 := by
    intro h0
    have h1 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    omega
  have hv := dyadicLift ((q:ℤ)^3) 1 1 u.val v.val w.val n
  simp only [Int.cast_pow, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val, one_mul] at hv
  have hdu : ¬(2:ℤ) ∣ (q:ℤ)^3*(u.val:ℤ) ∨ ¬(2:ℤ) ∣ (v.val:ℤ) ∨ ¬(2:ℤ) ∣ (w.val:ℤ) := by
    rcases hd with hu | hj | hk
    · left
      intro h0
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h0
      push_cast at hh
      exact mul_ne_zero (pow_ne_zero 3 (nz q hq)) (nz _ hu) hh
    · exact Or.inr (Or.inl (fun h0 => nz _ hj (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h0)))
    · exact Or.inr (Or.inr (fun h0 => nz _ hk (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h0)))
  obtain ⟨x, y, z, eqn, hx, hy, hz⟩ := hv he hdu
  exact ⟨x, y, z, eqn, by
    rw [hx, hy, hz]
    rcases hd with hu | hj | hk
    · exact Or.inl (nz _ hu)
    · exact Or.inr (Or.inl (nz _ hj))
    · exact Or.inr (Or.inr (nz _ hk))⟩

theorem allPrimes (q n : ℕ) (hq : q % 2 = 1)
    (h2 : ∃ u v w : ZMod 8, (q:ZMod 8)^3*u^2+v^2+w^2 = n ∧
      (u.val % 2 = 1 ∨ v.val % 2 = 1 ∨ w.val % 2 = 1))
    (ho : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ u v w : ZMod p, (q:ZMod p)^3*u^2+v^2+w^2 = n ∧
      ((q:ZMod p)*u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)) (p : ℕ) [Fact p.Prime] :
    ∃ x y z : ℤ_[p], (q:ℤ_[p])^3*x^2+y^2+z^2 = n ∧
      (PadicInt.toZMod x ≠ 0 ∨ PadicInt.toZMod y ≠ 0 ∨ PadicInt.toZMod z ≠ 0) := by
  by_cases hp : p = 2
  · subst p
    exact atTwo q n hq h2
  · exact atOddPrime hp q n (ho p Fact.out hp)

theorem atEveryPrimePower {p : ℕ} [Fact p.Prime] (q n k : ℕ)
    (h : ∃ x y z : ℤ_[p], (q:ℤ_[p])^3*x^2+y^2+z^2 = n) :
    ∃ x y z : ZMod (p^k), (q:ZMod (p^k))^3*x^2+y^2+z^2 = n := by
  obtain ⟨x, y, z, he⟩ := h
  exact ⟨PadicInt.toZModPow k x, PadicInt.toZModPow k y, PadicInt.toZModPow k z, by
    simpa using congrArg (PadicInt.toZModPow (p := p) k) he⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem modEightSquareDescent : ∀ (q s m : ZMod 8), q.val % 2 = 1 →
    (∃ x y z : ZMod 8, q^3*x^2+y^2+z^2 = s^2*m ∧
      (x.val%2=1 ∨ y.val%2=1 ∨ z.val%2=1)) →
    ∃ x y z : ZMod 8, q^3*x^2+y^2+z^2 = m ∧
      (x.val%2=1 ∨ y.val%2=1 ∨ z.val%2=1) := by decide

theorem modulusDescent (q s m k : ℕ) (hs : s.Coprime k)
    (h : ∃ x y z : ZMod k, (q:ZMod k)^3*x^2+y^2+z^2 = (s:ZMod k)^2*(m:ZMod k)) :
    ∃ x y z : ZMod k, (q:ZMod k)^3*x^2+y^2+z^2 = (m:ZMod k) := by
  obtain ⟨x, y, z, eqn⟩ := h
  let u := ZMod.unitOfCoprime s hs
  have hinv : (↑u⁻¹ : ZMod k)*(s:ZMod k) = 1 := by
    rw [← ZMod.coe_unitOfCoprime s hs]
    exact u.inv_mul
  refine ⟨↑u⁻¹*x, ↑u⁻¹*y, ↑u⁻¹*z, ?_⟩
  calc
    _ = (↑u⁻¹:ZMod k)^2*((q:ZMod k)^3*x^2+y^2+z^2) := by ring
    _ = ((↑u⁻¹:ZMod k)*(s:ZMod k))^2*(m:ZMod k) := by rw [eqn]; ring
    _ = _ := by rw [hinv]; simp

theorem productRepresentation (q m a b : ℕ) (hab : a.Coprime b)
    (ha : ∃ x y z : ZMod a, (q:ZMod a)^3*x^2+y^2+z^2 = m)
    (hb : ∃ x y z : ZMod b, (q:ZMod b)^3*x^2+y^2+z^2 = m) :
    ∃ x y z : ZMod (a*b), (q:ZMod (a*b))^3*x^2+y^2+z^2 = m := by
  obtain ⟨xa, ya, za, ea⟩ := ha
  obtain ⟨xb, yb, zb, eb⟩ := hb
  let e := ZMod.chineseRemainder hab
  refine ⟨e.symm (xa,xb), e.symm (ya,yb), e.symm (za,zb), e.injective ?_⟩
  simp only [map_add, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
  exact Prod.ext ea eb

theorem dukeCongruence (q n s m : ℕ) (hqn : q.Prime) (hq : q % 2 = 1)
    (hnq : ¬q ∣ n) (hm : s^2*m = n)
    (h2 : ∃ x y z : ZMod 8, (q:ZMod 8)^3*x^2+y^2+z^2 = n ∧
      (x.val%2=1 ∨ y.val%2=1 ∨ z.val%2=1))
    (hp : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ x y z : ZMod p, (q:ZMod p)^3*x^2+y^2+z^2 = n ∧
      ((q:ZMod p)*x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)) :
    ∃ x y z : ZMod (8*(8*q^3)^3), (q:ZMod (8*(8*q^3)^3))^3*x^2+y^2+z^2 = (m:ZMod (8*(8*q^3)^3)) := by
  have hs : s.Coprime q := (hqn.coprime_iff_not_dvd.mpr (fun h =>
    hnq (hm ▸ dvd_mul_of_dvd_left (dvd_trans h (dvd_pow_self s (by decide : 2 ≠ 0))) m))).symm
  have hm2 := modEightSquareDescent (q:ZMod 8) (s:ZMod 8) (m:ZMod 8)
      (by rw [ZMod.val_natCast]; omega)
  have hm2' : ∃ x y z : ℤ_[2], (q:ℤ_[2])^3*x^2+y^2+z^2 = m := by
    obtain ⟨x,y,z,eqn,_⟩ := atTwo q m hq (hm2 (by simpa only [← hm, Nat.cast_mul, Nat.cast_pow] using h2))
    exact ⟨x,y,z,eqn⟩
  have instq : Fact q.Prime := ⟨hqn⟩
  have hnq' : ∃ x y z : ℤ_[q], (q:ℤ_[q])^3*x^2+y^2+z^2 = n := by
    obtain ⟨x,y,z,eqn,_⟩ := allPrimes q n hq h2 hp q
    exact ⟨x,y,z,eqn⟩
  have hmq := modulusDescent q s m (q^9) (hs.pow_right 9) (by
    simpa only [← hm, Nat.cast_mul, Nat.cast_pow] using atEveryPrimePower q n 9 hnq')
  have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
    have : q % 2 = 0 := Nat.mod_eq_zero_of_dvd h
    omega)
  rw [show 8*(8*q^3)^3 = 2^12*q^9 by ring]
  exact productRepresentation q m (2^12) (q^9) ((hcop.pow_left 12).pow_right 9)
    (atEveryPrimePower q m 12 hm2') hmq

theorem smallCoreCutoff (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ 16*log n →
    (C*(8*q^3)^337)^3 < n := by
  let K : ℝ := ((C:ℝ)*(8*(16:ℝ)^3)^337)^3
  have ev := ((Real.isLittleO_pow_log_id_atTop (n := 3033)).const_mul_left K).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ev.bound (by norm_num : (0:ℝ) < 1/2), eventually_ge_atTop 1] with n h hn
  intro q hq
  have logpos : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  change ‖K*log (n:ℝ)^3033‖ ≤ 1/2*‖(n:ℝ)‖ at h
  rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [K]; positivity), Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)] at h
  have upper : ((C:ℝ)*(8*(q:ℝ)^3)^337)^3 ≤ K*log (n:ℝ)^3033 := by
    calc
      _ ≤ ((C:ℝ)*(8*(16*log (n:ℝ))^3)^337)^3 := by gcongr
      _ = _ := by
        dsimp [K]
        simp only [mul_pow, ← pow_mul]
        norm_num only [Nat.reduceMul]
        ac_rfl
  have hnReal : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have half : (1/2:ℝ)*(n:ℝ) < (n:ℝ) := by linarith only [hnReal]
  have realResult := upper.trans_lt (h.trans_lt half)
  exact_mod_cast realResult

-- Duke's squarefree ternary representation theorem, specialized to the diagonal
-- form. Its Hessian determinant is D = 8 q³ and its single test has modulus 8 D³.
def H1 : Prop :=
  ∃ C : ℕ, ∀ q m : ℕ, q.Prime → q % 2 = 1 → Squarefree m →
    C*(8*q^3)^337 < m →
    (∃ x y z : ZMod (8*(8*q^3)^3),
      (q:ZMod (8*(8*q^3)^3))^3*x^2+y^2+z^2 = (m:ZMod (8*(8*q^3)^3))) →
    ∃ x y z : ℤ, (q:ℤ)^3*x^2+y^2+z^2 = m

-- The remaining analytic estimate concerns a small squarefree kernel m and
-- a square multiplier s larger than m. A prime 3 modulo 4 divides this kernel.
def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → q % 2 = 1 →
    (q:ℝ) ≤ 16*log n → ¬q ∣ n → ∀ s m : ℕ, Squarefree m → s^2*m = n →
    m < s → m ≤ C*(8*q^3)^337 → (∃ r ∈ m.primeFactors, r % 4 = 3) →
    (∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℤ_[p], (q:ℤ_[p])^3*x^2+y^2+z^2 = n ∧
      (PadicInt.toZMod x ≠ 0 ∨ PadicInt.toZMod y ≠ 0 ∨ PadicInt.toZMod z ≠ 0)) →
    ∃ x y z : ℤ, (q:ℤ)^3*x^2+y^2+z^2 = n

theorem positiveCoordinates {q m : ℕ}
    (h : ∃ x y z : ℤ, (q:ℤ)^3*x^2+y^2+z^2 = m) :
    ∃ x y z : ℕ, q^3*x^2+y^2+z^2 = m := by
  obtain ⟨x,y,z,eqn⟩ := h
  have hh : (q:ℤ)^3*(x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2 = m := by
    simpa only [Int.natCast_natAbs, sq_abs] using eqn
  exact ⟨x.natAbs,y.natAbs,z.natAbs,by exact_mod_cast hh⟩

theorem scaledRepresentation {q n s m : ℕ} (hm : s^2*m = n)
    (h : ∃ x y z : ℕ, q^3*x^2+y^2+z^2 = m) :
    ∃ x y z : ℕ, q^3*x^2+y^2+z^2 = n := by
  obtain ⟨x,y,z,eqn⟩ := h
  refine ⟨s*x,s*y,s*z,?_⟩
  calc
    _ = s^2*(q^3*x^2+y^2+z^2) := by ring
    _ = _ := by rw [eqn,hm]

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_variants_two_R1.H2 := by
  rintro ⟨C,duke⟩ residual
  filter_upwards [residual C, smallCoreCutoff C] with n hres cutoff
  intro q hq hodd hlog hcop h2 hp
  obtain ⟨m,s,hm,hsq⟩ := Nat.sq_mul_squarefree n
  by_cases hbig : C*(8*q^3)^337 < m
  · apply scaledRepresentation hm
    exact positiveCoordinates (duke q m hq hodd hsq hbig (dukeCongruence q n s m hq hodd hcop hm h2 hp))
  have hsmall := le_of_not_gt hbig
  by_cases hd : ∃ r ∈ m.primeFactors, r % 4 = 3
  · have hcube : m^3 < n := (Nat.pow_le_pow_left hsmall 3).trans_lt (cutoff q hlog)
    have hms : m < s := by
      by_contra! hle
      have hh : s^2*m ≤ m^3 := calc
        _ ≤ m^2*m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)
        _ = _ := by ring
      omega
    exact positiveCoordinates (hres q hq hodd hlog hcop s m hsq hm hms hsmall hd (allPrimes q n hodd h2 hp))
  · push Not at hd
    have hi := (ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three hsq).mpr hd
    obtain ⟨y,z,h⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hi
    exact scaledRepresentation hm ⟨0,y,z,by simpa using h.symm⟩

end OMA.R_Erdos1107_erdos_1107_variants_two_R1_H2_R1
