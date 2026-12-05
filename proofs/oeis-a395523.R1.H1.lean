import OMAReductions.R_oeis_a395523_R1
import Mathlib

/-!
# Equal eventual Fibonacci iteration periods at a modulus and its Pisano period

For each positive modulus, its iterated Pisano periods eventually divide
`24 * 5^e` for some `e`. The matrix period of the Fibonacci companion gives
this descent. The orbit of 13 distinguishes the two phases at moduli with no
factor of five along the descent. For the five-primary case, recovering even
companion powers of odd order transports a period of the orbit of 24 back
through each Pisano step.

The five-adic base estimates in namespace `FibonacciResidue` are from
@RoaringRagnar's proof of H2 in PR #110854, commit
`87fc0cd7519d57b119e9b4ea47aedaf1e5034469`.
The Pisano iteration framework is classical. See Shtefan and Dobrovolska,
*The Sums of the Consecutive Fibonacci Numbers* (2018), Section 2.
-/

open Function

namespace FibonacciResidue

private def J (a b : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((b-a)*z.1+a*z.2, a*z.1+b*z.2)

private def step (m a b : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1+a+m*(J a b z).1, z.2+b+m*(J a b z).2)

private theorem step_five (m a b : ℤ) :
    let p := (a,b)
    let L := J a b
    let v := (step m a b)^[5] (0,0)
    v.1 = 5*a+10*m*(L p).1+10*m^2*((L^[2]) p).1+
      5*m^3*((L^[3]) p).1+m^4*((L^[4]) p).1 ∧
    v.2 = 5*b+10*m*(L p).2+10*m^2*((L^[2]) p).2+
      5*m^3*((L^[3]) p).2+m^4*((L^[4]) p).2 := by
  dsimp only
  constructor <;> simp [step,J,Function.iterate_succ_apply'] <;> ring

private theorem step_five_mod25 {m : ℤ} (hm : 5∣m) (a b : ℤ) :
    let v := (step m a b)^[5] (0,0)
    v.1 ≡ 5*a [ZMOD 25] ∧ v.2 ≡ 5*b [ZMOD 25] := by
  obtain ⟨c,rfl⟩ := hm
  let p : ℤ × ℤ := (a,b)
  let L := J a b
  have h := step_five (5*c) a b
  dsimp only at h ⊢
  constructor
  · rw [h.1]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(2*c*(L p).1+10*c^2*((L^[2]) p).1+
      25*c^3*((L^[3]) p).1+25*c^4*((L^[4]) p).1), ?_⟩
    dsimp only [L,p]
    ring
  · rw [h.2]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(2*c*(L p).2+10*c^2*((L^[2]) p).2+
      25*c^3*((L^[3]) p).2+25*c^4*((L^[4]) p).2), ?_⟩
    dsimp only [L,p]
    ring

private theorem normalized_pair {m a b : ℤ}
    (ha : Int.fib m = m*a) (hb : Int.fib (m+1) = 1+m*b) (k : ℕ) :
    let v := (step m a b)^[k] (0,0)
    Int.fib ((k:ℤ)*m) = m*v.1 ∧ Int.fib ((k:ℤ)*m+1) = 1+m*v.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      have hprev : Int.fib (m-1) = 1+m*b-m*a := by
        rw [Int.fib_eq_fib_add_two_sub_fib_add_one (m-1),
            show m-1+2=m+1 by omega,show m-1+1=m by omega,ha,hb]
      have h₁ : Int.fib ((m : ℤ)+(k:ℤ)*m) = m*((step m a b) ((step m a b)^[k] (0,0))).1 := by
        rw [Int.fib_add, hprev, ih.1, ih.2, ha]
        simp only [step,J]
        ring
      have h₂ : Int.fib (m+1+(k:ℤ)*m) = 1+m*((step m a b) ((step m a b)^[k] (0,0))).2 := by
        rw [Int.fib_add,show m+1-1=m by omega, ha, hb, ih.1, ih.2]
        simp only [step,J]
        ring
      push_cast
      rw [show ((k:ℤ)+1)*m = m+(k:ℤ)*m by ring,
          show m+(k:ℤ)*m+1 = m+1+(k:ℤ)*m by ring]
      exact ⟨h₁,h₂⟩

/-- A Fibonacci pair returning with normalized coefficients modulo 5
retains those coefficients when the shift is multiplied by 5. -/
theorem pair_lift_five {m a b : ℤ} (hm : 5∣m)
    (ha : Int.fib m ≡ m*a [ZMOD 5*m])
    (hb : Int.fib (m+1) ≡ 1+m*b [ZMOD 5*m]) :
    Int.fib (5*m) ≡ (5*m)*a [ZMOD 25*m] ∧
    Int.fib (5*m+1) ≡ 1+(5*m)*b [ZMOD 25*m] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp ha.symm
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hb.symm
  have hA : Int.fib m = m*(a+5*u) := by
    linear_combination hu
  have hB : Int.fib (m+1) = 1+m*(b+5*v) := by
    linear_combination hv
  have fib := normalized_pair hA hB 5
  have hm5 := step_five_mod25 hm (a+5*u) (b+5*v)
  dsimp only at fib hm5
  norm_num only [Nat.cast_ofNat] at fib
  constructor
  · rw [fib.1]
    have h := hm5.1.mul_left' (c:=m)
    have h' : m*(5*(a+5*u)) ≡ (5*m)*a [ZMOD m*25] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-u, by ring⟩
    simpa only [mul_comm m 25] using h.trans h'
  · rw [fib.2]
    have h := hm5.2.mul_left' (c:=m)
    have h' : m*(5*(b+5*v)) ≡ (5*m)*b [ZMOD m*25] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-v, by ring⟩
    simpa only [mul_comm m 25] using (Int.ModEq.refl 1).add (h.trans h')

end FibonacciResidue


namespace FibonacciResidue

/-- Starting at 120, every successive modulus is five times the preceding one. -/
def residueLevel (e : ℕ) : ℤ := 120 * 5^e

private theorem residueLevel_succ (e : ℕ) : residueLevel (e+1) = 5*residueLevel e := by
  simp only [residueLevel, pow_succ]
  ring

/-- The two coefficients of the returning Fibonacci pair are constant at each level. -/
theorem residue_pair_coefficients (e : ℕ) :
    Int.fib (residueLevel e) ≡ residueLevel e*2 [ZMOD residueLevel (e+1)] ∧
    Int.fib (residueLevel e+1) ≡ 1+residueLevel e [ZMOD residueLevel (e+1)] := by
  induction e with
  | zero => decide +kernel
  | succ e ih =>
      have d : (5:ℤ) ∣ residueLevel e := ⟨24*5^e, by unfold residueLevel; ring⟩
      have hA : Int.fib (residueLevel e) ≡ residueLevel e*2 [ZMOD 5*residueLevel e] := by
        simpa only [residueLevel_succ] using ih.1
      have hB : Int.fib (residueLevel e+1) ≡ 1+residueLevel e*1 [ZMOD 5*residueLevel e] := by
        simpa only [mul_one,residueLevel_succ] using ih.2
      have h := pair_lift_five d hA hB
      rw [residueLevel_succ (e+1),residueLevel_succ e]
      simpa only [mul_one, ← mul_assoc, show (5:ℤ)*5=25 by norm_num] using h

/-- The slope of the one-step Fibonacci map along a residue-level fiber. -/
theorem residue_fib_shift (e : ℕ) (x : ℤ) :
    Int.fib (x+residueLevel e) ≡
      Int.fib x+residueLevel e*(2*Int.fib (x-1)+Int.fib x) [ZMOD residueLevel (e+1)] := by
  obtain ⟨ha,hb⟩ := residue_pair_coefficients e
  have h := (ha.mul_left (Int.fib (x-1))).add (hb.mul_left (Int.fib x))
  rw [← Int.fib_add] at h
  convert h using 1 <;> ring

end FibonacciResidue


namespace FibonacciResidue

/-- The one-step coefficient in the linear congruence along a residue fiber. -/
def fibSlope (x : ℤ) : ℤ := 2*Int.fib (x-1)+Int.fib x

private theorem five_dvd_level (e : ℕ) : (5:ℤ) ∣ residueLevel e :=
  ⟨24*5^e, by unfold residueLevel; ring⟩

private theorem fib_mod5_period (e : ℕ) :
    Function.Periodic (fun x : ℤ => Int.fib x % 5) (residueLevel e) := by
  intro x
  change Int.fib (x+residueLevel e) ≡ Int.fib x [ZMOD 5]
  have h := (residue_fib_shift e x).of_dvd (five_dvd_level (e+1))
  have hmul : (5:ℤ) ∣ residueLevel e * fibSlope x :=
    dvd_mul_of_dvd_left (five_dvd_level e) _
  have hz : residueLevel e * fibSlope x ≡ 0 [ZMOD 5] := hmul.modEq_zero_int
  simpa only [fibSlope, add_zero] using h.trans (hz.add_left (Int.fib x))

theorem fibSlope_period (e : ℕ) :
    Function.Periodic (fun x : ℤ => fibSlope x % 5) (residueLevel e) := by
  intro x
  have h₁ : Int.fib (x+residueLevel e-1) ≡ Int.fib (x-1) [ZMOD 5] := by
    rw [show x+residueLevel e-1 = (x-1)+residueLevel e by ring]
    exact fib_mod5_period e (x-1)
  have h₂ : Int.fib (x+residueLevel e) ≡ Int.fib x [ZMOD 5] :=
    fib_mod5_period e x
  exact (h₁.mul_left 2).add h₂

/-- The linear congruence holds along every integer multiple of the fiber step. -/
theorem residue_fib_shift_multiple (e : ℕ) (x k : ℤ) :
    Int.fib (x+k*residueLevel e) ≡
      Int.fib x+k*residueLevel e*fibSlope x [ZMOD residueLevel (e+1)] := by
  let N := residueLevel e
  let m := residueLevel (e+1)
  have hm : m = N*5 := by
    change residueLevel (e+1) = residueLevel e*5
    rw [residueLevel_succ]
    exact mul_comm _ _
  let g (j : ℤ) := (Int.fib (x+j*N)-j*N*fibSlope x) % m
  have per : Function.Periodic g 1 := by
    intro j
    change Int.fib (x+(j+1)*N)-(j+1)*N*fibSlope x ≡
      Int.fib (x+j*N)-j*N*fibSlope x [ZMOD m]
    have h := residue_fib_shift e (x+j*N)
    change Int.fib (x+j*N+N) ≡
      Int.fib (x+j*N)+N*fibSlope (x+j*N) [ZMOD m] at h
    have hs : fibSlope (x+j*N) ≡ fibSlope x [ZMOD 5] := by
      change fibSlope (x+j*N) % 5 = fibSlope x % 5
      simpa [zsmul_eq_mul] using ((fibSlope_period e).zsmul j) x
    have hscaled : N*fibSlope (x+j*N) ≡ N*fibSlope x [ZMOD m] := by
      rw [hm]
      exact hs.mul_left'
    have result := (h.trans (hscaled.add_left (Int.fib (x+j*N)))).sub_right ((j+1)*N*fibSlope x)
    rw [show x+(j+1)*N = x+j*N+N by ring]
    convert result using 1 <;> ring
  have hk : g k = g 0 := by
    simpa [zsmul_eq_mul] using (per.zsmul k) 0
  change Int.fib (x+k*N)-k*N*fibSlope x ≡ Int.fib (x+0*N)-0*N*fibSlope x [ZMOD m] at hk
  simp only [zero_mul,add_zero,sub_zero] at hk
  have result := hk.add_right (k*N*fibSlope x)
  convert result using 1 <;> ring

end FibonacciResidue


namespace FibonacciResidue

open Function

private theorem level_dvd_succ (e : ℕ) : residueLevel e ∣ residueLevel (e+1) := by
  use 5
  rw [residueLevel_succ, mul_comm]

/-- The Fibonacci map is well defined on each of the residue levels. -/
theorem residue_fib_compatible {e : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD residueLevel e]) :
    Int.fib x ≡ Int.fib y [ZMOD residueLevel e] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp h
  have he : y = x+k*residueLevel e := by simpa only [mul_comm (residueLevel e) k] using hk
  rw [he]
  have h₁ := (residue_fib_shift_multiple e x k).of_dvd (level_dvd_succ e)
  have hz : k*residueLevel e*fibSlope x ≡ 0 [ZMOD residueLevel e] := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact ⟨k*fibSlope x, by ring⟩
  exact (h₁.trans (by simpa only [add_zero] using hz.add_left (Int.fib x))).symm

def orbitSlope (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 => orbitSlope x j * fibSlope ((Int.fib^[j]) x)

/-- Composition multiplies the one-step slope along the orbit. -/
theorem residue_iterate_shift (e j : ℕ) (x k : ℤ) :
    (Int.fib^[j]) (x+k*residueLevel e) ≡
      (Int.fib^[j]) x+k*residueLevel e*orbitSlope x j [ZMOD residueLevel (e+1)] := by
  induction j with
  | zero => simp [orbitSlope]
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hc := residue_fib_compatible ih
      have hs := residue_fib_shift_multiple e ((Int.fib^[j]) x) (k*orbitSlope x j)
      have he : (Int.fib^[j]) x+(k*orbitSlope x j)*residueLevel e =
          (Int.fib^[j]) x+k*residueLevel e*orbitSlope x j := by ring
      rw [he] at hs
      have hw := hc.trans hs
      simpa only [orbitSlope, mul_assoc, mul_left_comm] using hw

end FibonacciResidue


namespace FibonacciResidue

open Function

theorem residue_iterate_compatible {e : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD residueLevel e]) (j : ℕ) :
    (Int.fib^[j]) x ≡ (Int.fib^[j]) y [ZMOD residueLevel e] := by
  induction j with
  | zero => exact h
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact residue_fib_compatible ih

theorem orbitSlope_add (x : ℤ) (a b : ℕ) :
    orbitSlope x (a+b) = orbitSlope x a * orbitSlope ((Int.fib^[a]) x) b := by
  induction b with
  | zero => simp [orbitSlope]
  | succ b ih =>
      rw [show a+(b+1) = a+b+1 by omega, orbitSlope, orbitSlope, ih]
      have h : (Int.fib^[a+b]) x = (Int.fib^[b]) ((Int.fib^[a]) x) := by
        rw [Nat.add_comm a b, Function.iterate_add_apply]
      rw [h, mul_assoc]

private theorem fibSlope_compatible {x y : ℤ}
    (h : x ≡ y [ZMOD residueLevel 0]) : fibSlope x ≡ fibSlope y [ZMOD 5] := by
  obtain ⟨j,hj⟩ := Int.modEq_iff_add_fac.mp h
  have hshift := ((fibSlope_period 0).zsmul j) x
  have hrew : fibSlope (x+residueLevel 0*j) % 5 = fibSlope x % 5 := by
    simpa [zsmul_eq_mul,mul_comm j (residueLevel 0)] using hshift
  rw [hj]
  exact hrew.symm

theorem orbitSlope_compatible {x y : ℤ}
    (h : x ≡ y [ZMOD residueLevel 0]) (j : ℕ) :
    orbitSlope x j ≡ orbitSlope y j [ZMOD 5] := by
  induction j with
  | zero => rfl
  | succ j ih =>
      exact ih.mul (fibSlope_compatible (residue_iterate_compatible h j))

/-- Once the four-step slope is one, it is one over every whole block. -/
theorem orbitSlope_blocks {x : ℤ}
    (fixed : (Int.fib^[4]) x ≡ x [ZMOD residueLevel 0])
    (unit : orbitSlope x 4 ≡ 1 [ZMOD 5]) (k : ℕ) :
    orbitSlope x (4*k) ≡ 1 [ZMOD 5] := by
  induction k with
  | zero => simp [orbitSlope]
  | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm (4*k) 4, orbitSlope_add]
      have h := (orbitSlope_compatible fixed (4*k)).trans ih
      simpa only [one_mul] using unit.mul h

end FibonacciResidue


open Function

namespace FibonacciResidue

/-- A return map with slope one lifts its period by at most five. -/
theorem translation_lift_five (f : ℤ → ℤ) (N x : ℤ)
    (compat : ∀ {a b : ℤ}, a ≡ b [ZMOD 5*N] → f a ≡ f b [ZMOD 5*N])
    (linear : ∀ k : ℤ, f (x+k*N) ≡ f x+k*N [ZMOD 5*N])
    (fixed : x ≡ f x [ZMOD N]) : (f^[5]) x ≡ x [ZMOD 5*N] := by
  obtain ⟨b,hb⟩ := Int.modEq_iff_add_fac.mp fixed
  have all (r : ℕ) : (f^[r]) x ≡ x+(r:ℤ)*b*N [ZMOD 5*N] := by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Function.iterate_succ_apply']
        have hs := (compat ih).trans (linear ((r:ℤ)*b))
        rw [hb] at hs
        convert hs using 1 <;> push_cast <;> ring
  have hz : (5:ℤ)*b*N ≡ 0 [ZMOD 5*N] := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact ⟨b,by ring⟩
  have h : (f^[5]) x ≡ x+(5:ℤ)*b*N [ZMOD 5*N] := all 5
  exact h.trans (by simpa only [add_zero] using hz.add_left x)

end FibonacciResidue


namespace FibonacciResidue

open Function

/-- The period on a four-periodic base fiber grows by at most five at each level. -/
theorem orbit_upper_lift {x : ℤ}
    (fixed : (Int.fib^[4]) x ≡ x [ZMOD residueLevel 0])
    (unit : orbitSlope x 4 ≡ 1 [ZMOD 5]) :
    ∀ e : ℕ, (Int.fib^[4*5^e]) x ≡ x [ZMOD residueLevel e] := by
  intro e
  induction e with
  | zero => simpa using fixed
  | succ e ih =>
      let n := 4*5^e
      let N := residueLevel e
      let F := Int.fib^[n]
      have compat {a b : ℤ} (h : a ≡ b [ZMOD 5*N]) : F a ≡ F b [ZMOD 5*N] := by
        have he : 5*N = residueLevel (e+1) := (residueLevel_succ e).symm
        rw [he] at h ⊢
        exact residue_iterate_compatible h n
      have linear (k : ℤ) : F (x+k*N) ≡ F x+k*N [ZMOD 5*N] := by
        have us : orbitSlope x n ≡ 1 [ZMOD 5] := orbitSlope_blocks fixed unit (5^e)
        have hs : k*N*orbitSlope x n ≡ k*N [ZMOD 5*N] := by
          have h := us.mul_left' (c:=N)
          simpa only [mul_one,mul_comm N 5,mul_assoc] using h.mul_left k
        have h := residue_iterate_shift e n x k
        rw [residueLevel_succ] at h
        exact h.trans (hs.add_left (F x))
      have h := translation_lift_five F N x compat linear ih.symm
      rw [residueLevel_succ, pow_succ, ← Nat.mul_assoc, Function.iterate_mul]
      exact h

end FibonacciResidue


open Function

namespace FibonacciResidue

/-- A returning Fibonacci pair gives a period for all integer inputs. -/
theorem int_period_of_pair {m p : ℤ}
    (hzero : Int.fib p ≡ 0 [ZMOD m]) (hone : Int.fib (p+1) ≡ 1 [ZMOD m]) :
    Function.Periodic (fun n : ℤ => Int.fib n % m) p := by
  intro n
  change Int.fib (n+p) ≡ Int.fib n [ZMOD m]
  rw [Int.fib_add]
  simpa using (hzero.mul_left (Int.fib (n-1))).add (hone.mul_left (Int.fib n))

/-- The same finite projection computes the registered iterates on integer inputs. -/
theorem int_iterate_project {m : ℤ}
    (hzero : Int.fib m ≡ 0 [ZMOD m]) (hone : Int.fib (m+1) ≡ 1 [ZMOD m]) :
    ∀ k : ℕ, ∀ n : ℤ, (Int.fib^[k]) n % m = ((fun q => Int.fib q % m)^[k]) (n % m) := by
  have periodic := int_period_of_pair hzero hone
  have hmod (n : ℤ) : Int.fib n % m = Int.fib (n % m) % m := by
    have h := (periodic.zsmul (n/m)) (n % m)
    have hcalc : n % m + (n/m) • m = n := by
      calc
        _ = n % m + m*(n/m) := by simp [zsmul_eq_mul, mul_comm]
        _ = n := Int.emod_add_mul_ediv _ _
    change Int.fib (n % m + (n/m) • m) % m = _ at h
    rw [hcalc] at h
    exact h
  intro k n
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hmod]

end FibonacciResidue



namespace FibonacciResidue

open Function

def step120 (x : ℤ) := Int.fib x % 120

private theorem returns120 : Int.fib 120 ≡ 0 [ZMOD 120] ∧ Int.fib 121 ≡ 1 [ZMOD 120] := by
  decide +kernel

private theorem step120_small (k : ℕ) {x : ℤ} (hzero : 0 ≤ x) (hlt : x < 120) :
    0 ≤ (step120^[k]) x ∧ (step120^[k]) x < 120 := by
  cases k with
  | zero => exact ⟨hzero,hlt⟩
  | succ k =>
      rw [Function.iterate_succ_apply']
      exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

private theorem step120_table :
    ∀ x : Fin 120, (step120^[8]) (x.val : ℤ) = (step120^[4]) (x.val : ℤ) := by
  decide +kernel

private theorem step120_stable {x : ℤ} (hzero : 0 ≤ x) (hlt : x < 120) :
    ∀ k : ℕ, 4 ≤ k → (step120^[k+4]) x = (step120^[k]) x := by
  let i : Fin 120 := ⟨x.toNat, by omega⟩
  have hcast : (i.val : ℤ) = x := Int.toNat_of_nonneg hzero
  have htable := step120_table i
  rw [hcast] at htable
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 4+j+4 = j+8 by omega, show 4+j = j+4 by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, htable]

private theorem step120_project (k : ℕ) (x : ℤ) :
    (Int.fib^[k]) x ≡ (step120^[k]) (x % 120) [ZMOD 120] := by
  show (Int.fib^[k]) x % 120 = (step120^[k]) (x % 120) % 120
  rw [int_iterate_project returns120.1 returns120.2]
  obtain ⟨hl,hu⟩ := step120_small k (Int.emod_nonneg x (by decide)) (Int.emod_lt_of_pos x (by decide))
  rw [Int.emod_eq_of_lt hl hu]
  rfl

private def shift (k : ℕ) := (step120^[k]) 24 % 5

private theorem shift_period : Function.Periodic shift 4 := by
  intro k
  unfold shift
  rw [Function.iterate_add_apply]
  have h : (step120^[4]) 24 = 24 := by decide +kernel
  rw [h]

private theorem shift_residues : shift 0 = 4 ∧ shift 1 = 3 ∧ shift 2 = 1 ∧ shift 3 = 2 := by
  decide +kernel

end FibonacciResidue


namespace FibonacciResidue

def cycleSlope (x : ℤ) : ℤ := (2*Int.fib (x-1)+Int.fib x) % 5

/-- Every periodic residue modulo 120 has unit four-step slope modulo 5. -/
theorem cycle_slope_table :
    ∀ i : Fin 120, (step120^[4]) (i.val : ℤ) = (i.val : ℤ) →
      (∏ j ∈ Finset.range 4, cycleSlope ((step120^[j]) (i.val : ℤ))) % 5 = 1 := by
  decide +kernel

end FibonacciResidue


namespace FibonacciResidue

open Function

private theorem slope_prod (x : ℤ) (j : ℕ) :
    orbitSlope x j = ∏ k ∈ Finset.range j, fibSlope ((Int.fib^[k]) x) := by
  induction j with
  | zero => simp [orbitSlope]
  | succ j ih => rw [orbitSlope,Finset.prod_range_succ,ih]

theorem base_orbit_unit (x : ℤ)
    (fixed : (Int.fib^[4]) x ≡ x [ZMOD residueLevel 0]) :
    orbitSlope x 4 ≡ 1 [ZMOD 5] := by
  let y := x%120
  have hlo : 0 ≤ y := Int.emod_nonneg _ (by decide)
  have hhi : y < 120 := Int.emod_lt_of_pos _ (by decide)
  let i : Fin 120 := ⟨y.toNat, by omega⟩
  have hi : (i.val:ℤ) = y := Int.toNat_of_nonneg hlo
  have project (j : ℕ) :
      (Int.fib^[j]) x ≡ (step120^[j]) y [ZMOD residueLevel 0] := step120_project j x
  have proj4 := int_iterate_project returns120.1 returns120.2 4 x
  have fixed' : (step120^[4]) y = y := by
    change (Int.fib^[4]) x % 120 = x%120 at fixed
    change (Int.fib^[4]) x % 120 = (step120^[4]) y at proj4
    exact proj4.symm.trans fixed
  have table := cycle_slope_table i (by simpa only [hi] using fixed')
  rw [hi] at table
  rw [slope_prod]
  have hp (s : Finset ℕ) :
      (∏ j ∈ s, fibSlope ((Int.fib^[j]) x)) ≡
        (∏ j ∈ s, cycleSlope ((step120^[j]) y)) [ZMOD 5] := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
        rw [Finset.prod_insert hj,Finset.prod_insert hj]
        have hs := fibSlope_compatible (project j)
        have hmod : fibSlope ((step120^[j]) y) ≡ cycleSlope ((step120^[j]) y) [ZMOD 5] :=
          (Int.mod_modEq _ _).symm
        exact (hs.trans hmod).mul ih
  apply (hp _).trans
  change _ % 5 = 1 % 5
  rw [show (1:ℤ)%5=1 by decide]
  exact table

/-- The claimed upper period holds for all powers and every divisor of 24. -/
theorem eventual_period_all_levels (d e : ℕ) (hd : d∣24) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ x : ℤ,
      (Int.fib^[m+4*5^e]) x ≡ (Int.fib^[m]) x [ZMOD ((d*5^(e+1):ℕ):ℤ)] := by
  refine ⟨4,?_⟩
  intro m hm x
  let y := (Int.fib^[m]) x
  have fixed : (Int.fib^[4]) y ≡ y [ZMOD residueLevel 0] := by
    rw [← Function.iterate_add_apply, Nat.add_comm 4 m]
    have h₁ := step120_project (m+4) x
    have h₂ := step120_project m x
    rw [step120_stable (Int.emod_nonneg x (by decide)) (Int.emod_lt_of_pos x (by decide)) m hm] at h₁
    exact h₁.trans h₂.symm
  have hlift := orbit_upper_lift fixed (base_orbit_unit y fixed) e
  have hdvd : ((d*5^(e+1):ℕ):ℤ)∣residueLevel e := by
    obtain ⟨k,hk⟩ := hd
    have hcast : (24:ℤ)=d*k := by exact_mod_cast hk
    refine ⟨k,?_⟩
    push_cast
    rw [pow_succ]
    calc
      residueLevel e = 5^e*5*24 := by unfold residueLevel; ring
      _ = _ := by rw [hcast]; ring
  rw [Nat.add_comm m (4*5^e), Function.iterate_add_apply]
  exact hlift.of_dvd hdvd

end FibonacciResidue


namespace FibonacciResidue

open Function

theorem level_pair_returns (e : ℕ) :
    Int.fib (residueLevel e) ≡ 0 [ZMOD residueLevel e] ∧
    Int.fib (residueLevel e+1) ≡ 1 [ZMOD residueLevel e] := by
  have h := residue_pair_coefficients e
  have ha : residueLevel e*2 ≡ 0 [ZMOD residueLevel e] :=
    Int.modEq_zero_iff_dvd.mpr ⟨2,rfl⟩
  have hb : residueLevel e ≡ 0 [ZMOD residueLevel e] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  exact ⟨(h.1.of_dvd (level_dvd_succ e)).trans ha,
    (h.2.of_dvd (level_dvd_succ e)).trans (by simpa only [add_zero] using hb.add_left 1)⟩

private def fastResidue (m x : ℤ) : ℤ := (Nat.fastFib x.toNat : ℤ)%m

private theorem fastResidue_fib (m x : ℤ) (hx : 0 ≤ x) :
    fastResidue m x = Int.fib x % m := by
  unfold fastResidue
  rw [Nat.fastFib_eq, ← Int.fib_natCast, Int.toNat_of_nonneg hx]

private theorem fastResidue_iterate (m : ℤ) (hm : 0 < m) (x : ℤ) (hx : 0 ≤ x) :
    ∀ j : ℕ, ((fun z : ℤ => Int.fib z % m)^[j]) x = ((fastResidue m)^[j]) x := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have hz : 0 ≤ ((fastResidue m)^[j]) x := by
        cases j with
        | zero => exact hx
        | succ j =>
            rw [Function.iterate_succ_apply']
            exact Int.emod_nonneg _ hm.ne'
      rw [ih,fastResidue_fib m _ hz]

/-- Exact initial displacement for the persistent orbit of 24. -/
theorem first_witness_displacement :
    (Int.fib^[20]) 24 ≡ 624 [ZMOD 3000] := by
  have h := level_pair_returns 2
  change Int.fib 3000 ≡ 0 [ZMOD 3000] ∧ Int.fib 3001 ≡ 1 [ZMOD 3000] at h
  change (Int.fib^[20]) 24 % 3000 = 624 % 3000
  rw [int_iterate_project h.1 h.2]
  change ((fun z : ℤ => Int.fib z % 3000)^[20]) 24 = 624
  rw [fastResidue_iterate 3000 (by decide) 24 (by decide)]
  decide +kernel

end FibonacciResidue


open Function

namespace FibonacciResidue

def pairSlope (a b x : ℤ) : ℤ := a*Int.fib (x-1)+b*Int.fib x

/-- At every modulus qN with q dividing N, the exact returning pair
gives a linear congruence along a fiber. -/
theorem fib_generic_fiber (N q a b : ℤ) (hdiv : q∣N)
    (ha : Int.fib N = N*a) (hb : Int.fib (N+1) = 1+N*b) (x k : ℤ) :
    Int.fib (x+k*N) ≡ Int.fib x+k*N*pairSlope a b x [ZMOD q*N] := by
  have exactStep (z : ℤ) : Int.fib (z+N) = Int.fib z+N*pairSlope a b z := by
    rw [Int.fib_add,ha,hb]
    unfold pairSlope
    ring
  have fibPeriod : Function.Periodic (fun z : ℤ => Int.fib z % q) N := by
    intro z
    change Int.fib (z+N) ≡ Int.fib z [ZMOD q]
    rw [exactStep]
    have h : N*pairSlope a b z ≡ 0 [ZMOD q] := (dvd_mul_of_dvd_left hdiv _).modEq_zero_int
    simpa only [add_zero] using h.add_left (Int.fib z)
  have slopePeriod : Function.Periodic (fun z : ℤ => pairSlope a b z % q) N := by
    intro z
    have h₁ : Int.fib (z+N-1) ≡ Int.fib (z-1) [ZMOD q] := by
      rw [show z+N-1=z-1+N by ring]
      exact fibPeriod (z-1)
    have h₂ : Int.fib (z+N) ≡ Int.fib z [ZMOD q] := fibPeriod z
    exact (h₁.mul_left a).add (h₂.mul_left b)
  let g (j : ℤ) := (Int.fib (x+j*N)-j*N*pairSlope a b x) % (q*N)
  have per : Function.Periodic g 1 := by
    intro j
    change Int.fib (x+(j+1)*N)-(j+1)*N*pairSlope a b x ≡
      Int.fib (x+j*N)-j*N*pairSlope a b x [ZMOD q*N]
    rw [show x+(j+1)*N = x+j*N+N by ring,exactStep]
    have hs : pairSlope a b (x+j*N) ≡ pairSlope a b x [ZMOD q] := by
      change pairSlope a b (x+j*N) % q = pairSlope a b x % q
      simpa [zsmul_eq_mul] using ((slopePeriod.zsmul j) x)
    have hscaled : N*pairSlope a b (x+j*N) ≡ N*pairSlope a b x [ZMOD q*N] := by
      rw [mul_comm q N]; exact hs.mul_left'
    have result := (hscaled.add_left (Int.fib (x+j*N))).sub_right ((j+1)*N*pairSlope a b x)
    convert result using 1 <;> ring
  have hk : g k = g 0 := by simpa [zsmul_eq_mul] using (per.zsmul k) 0
  change Int.fib (x+k*N)-k*N*pairSlope a b x ≡
    Int.fib (x+0*N)-0*N*pairSlope a b x [ZMOD q*N] at hk
  simp only [zero_mul,add_zero,sub_zero] at hk
  have result := hk.add_right (k*N*pairSlope a b x)
  convert result using 1 <;> ring

end FibonacciResidue


namespace FibonacciResidue

open Function

def pairOrbitSlope (a b x : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 => pairOrbitSlope a b x j * pairSlope a b ((Int.fib^[j]) x)

theorem fib_generic_iterate_fiber (N q a b : ℤ) (hdiv : q∣N)
    (ha : Int.fib N = N*a) (hb : Int.fib (N+1) = 1+N*b)
    (compat : ∀ {u v : ℤ}, u ≡ v [ZMOD q*N] → Int.fib u ≡ Int.fib v [ZMOD q*N])
    (x k : ℤ) (j : ℕ) :
    (Int.fib^[j]) (x+k*N) ≡
      (Int.fib^[j]) x+k*N*pairOrbitSlope a b x j [ZMOD q*N] := by
  induction j with
  | zero => simp [pairOrbitSlope]
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hc := compat ih
      have hs := fib_generic_fiber N q a b hdiv ha hb ((Int.fib^[j]) x) (k*pairOrbitSlope a b x j)
      have he : (Int.fib^[j]) x+(k*pairOrbitSlope a b x j)*N =
          (Int.fib^[j]) x+k*N*pairOrbitSlope a b x j := by ring
      rw [he] at hs
      simpa only [pairOrbitSlope,mul_assoc,mul_left_comm] using hc.trans hs

theorem pairOrbitSlope_mod5 {a b : ℤ} (ha : a ≡ 2 [ZMOD 5]) (hb : b ≡ 1 [ZMOD 5])
    (x : ℤ) (j : ℕ) : pairOrbitSlope a b x j ≡ orbitSlope x j [ZMOD 5] := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hs (z : ℤ) : pairSlope a b z ≡ fibSlope z [ZMOD 5] := by
        unfold pairSlope fibSlope
        simpa only [one_mul] using (ha.mul_right (Int.fib (z-1))).add (hb.mul_right (Int.fib z))
      exact ih.mul (hs ((Int.fib^[j]) x))

theorem exact_level_pair (e : ℕ) :
    ∃ a b : ℤ, Int.fib (residueLevel e) = residueLevel e*a ∧
      Int.fib (residueLevel e+1) = 1+residueLevel e*b ∧
      a ≡ 2 [ZMOD 5] ∧ b ≡ 1 [ZMOD 5] := by
  have h := residue_pair_coefficients e
  rw [residueLevel_succ] at h
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp h.1.symm
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp h.2.symm
  refine ⟨2+5*a,1+5*b,?_ ,?_ ,?_ ,?_⟩
  · linear_combination ha
  · linear_combination hb
  · exact Int.modEq_iff_dvd.mpr ⟨-a,by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-b,by ring⟩

end FibonacciResidue


open Function

namespace FibonacciResidue

/-- An affine map with slope 1 modulo 5 adds five displacements in five
iterations, modulo 25. This is the algebraic part of the cycle lift. -/
theorem affine_five_mod25 (a b x : ℤ) (ha : a ≡ 1 [ZMOD 5]) :
    ((fun y : ℤ => a*y+b)^[5]) x ≡ x+5*b [ZMOD 25] := by
  have eval :
      ((fun y : ℤ => a*y+b)^[5]) x = a^5*x + b*(1+a+a^2+a^3+a^4) := by
    simp [Function.iterate_succ_apply']
    ring
  rw [eval]
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ha.symm
  have hs : a=1+5*k := by linarith
  rw [hs]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(k+10*k^2+50*k^3+125*k^4+125*k^5)*x
      -(2*k+10*k^2+25*k^3+25*k^4)*b, ?_⟩
  ring

end FibonacciResidue


namespace FibonacciResidue

open Function

/-- A unit-slope affine return preserves its normalized displacement when
the return time is multiplied by five. -/
theorem affine_return_lift (f : ℤ → ℤ) (N x a b : ℤ)
    (compat : ∀ {u v : ℤ}, u ≡ v [ZMOD 25*N] → f u ≡ f v [ZMOD 25*N])
    (linear : ∀ k : ℤ, f (x+k*N) ≡ f x+k*N*a [ZMOD 25*N])
    (fixed : f x ≡ x+b*N [ZMOD 25*N])
    (ha : a ≡ 1 [ZMOD 5]) :
    (f^[5]) x ≡ x+5*b*N [ZMOD 25*N] := by
  let g (u : ℤ) := a*u+b
  have track (r : ℕ) : (f^[r]) x ≡ x+((g^[r]) 0)*N [ZMOD 25*N] := by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        let k := (g^[r]) 0
        have ht := (linear k).trans (fixed.add_right (k*N*a))
        have he : x+b*N+k*N*a = x+g k*N := by dsimp [g]; ring
        rw [he] at ht
        exact (compat ih).trans ht
  have hf : (g^[5]) 0 ≡ 5*b [ZMOD 25] := by
    simpa only [zero_add] using affine_five_mod25 a b 0 ha
  have hs : (g^[5]) 0*N ≡ 5*b*N [ZMOD 25*N] := hf.mul_right'
  exact (track 5).trans (hs.add_left x)

end FibonacciResidue


namespace FibonacciResidue

open Function

private theorem witness_fixed120 : (Int.fib^[4]) 24 ≡ 24 [ZMOD residueLevel 0] := by
  have h := step120_project 4 24
  have hnum : (step120^[4]) (24%120) = 24 := by decide +kernel
  rw [hnum] at h
  exact h

private theorem witness_increment (e : ℕ) (he : 1 ≤ e)
    (ih : (Int.fib^[4*5^e]) 24 ≡ 24+residueLevel e [ZMOD residueLevel (e+1)]) :
    (Int.fib^[4*5^(e+1)]) 24 ≡ 24+residueLevel (e+1) [ZMOD residueLevel (e+2)] := by
  let N := residueLevel e
  let n := 4*5^e
  let F := Int.fib^[n]
  have hn : N ≠ 0 := by dsimp [N,residueLevel]; positivity
  have h₁ : residueLevel (e+1)=5*N := residueLevel_succ e
  have h₂ : residueLevel (e+2)=25*N := by
    rw [show e+2=(e+1)+1 by omega,residueLevel_succ,h₁]
    ring
  have h25 : (25:ℤ) ∣ N := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
    refine ⟨24*5^j,?_⟩
    dsimp [N,residueLevel]
    rw [hj,pow_add]
    norm_num <;> ring
  obtain ⟨a,b,ha,hb,ham,hbm⟩ := exact_level_pair e
  have oneCompat {x y : ℤ} (h : x ≡ y [ZMOD 25*N]) :
      Int.fib x ≡ Int.fib y [ZMOD 25*N] := by
    rw [← h₂] at h ⊢
    exact residue_fib_compatible h
  have manyCompat {x y : ℤ} (h : x ≡ y [ZMOD 25*N]) : F x ≡ F y [ZMOD 25*N] := by
    rw [← h₂] at h ⊢
    exact residue_iterate_compatible h n
  have huo : orbitSlope 24 4 ≡ 1 [ZMOD 5] := base_orbit_unit _ witness_fixed120
  have slope_unit : pairOrbitSlope a b 24 n ≡ 1 [ZMOD 5] :=
    (pairOrbitSlope_mod5 ham hbm 24 n).trans (orbitSlope_blocks witness_fixed120 huo (5^e))
  have hfixed : F 24 ≡ 24 [ZMOD N] := orbit_upper_lift witness_fixed120 huo e
  obtain ⟨c,hc⟩ := Int.modEq_iff_add_fac.mp hfixed.symm
  have hce : F 24 = 24+c*N := by simpa only [mul_comm N c] using hc
  have hfixed' : F 24 ≡ 24+c*N [ZMOD 25*N] := by rw [hce]
  have hc1 : c ≡ 1 [ZMOD 5] := by
    rw [h₁] at ih
    change F 24 ≡ 24+N [ZMOD 5*N] at ih
    rw [hce] at ih
    have h := Int.ModEq.add_left_cancel' 24 ih
    apply Int.ModEq.mul_right_cancel' hn
    simpa only [one_mul] using h
  have line (k : ℤ) : F (24+k*N) ≡ F 24+k*N*pairOrbitSlope a b 24 n [ZMOD 25*N] :=
    fib_generic_iterate_fiber N 25 a b h25 ha hb oneCompat 24 k n
  have hl := affine_return_lift F N 24 (pairOrbitSlope a b 24 n) c manyCompat line hfixed' slope_unit
  have hscale : 5*c*N ≡ 5*N [ZMOD 25*N] := by
    have h : c*(5*N) ≡ 1*(5*N) [ZMOD 5*(5*N)] := hc1.mul_right'
    convert h using 1 <;> ring
  rw [h₁,h₂,pow_succ,← Nat.mul_assoc,Function.iterate_mul]
  exact hl.trans (hscale.add_left 24)

/-- The orbit of 24 has a nonzero first displacement at every lift above 120. -/
theorem witness_displacement : ∀ e : ℕ,
    (Int.fib^[4*5^(e+1)]) 24 ≡ 24+residueLevel (e+1) [ZMOD residueLevel ((e+1)+1)] := by
  intro e
  induction e with
  | zero => exact first_witness_displacement
  | succ e ih => exact witness_increment (e+1) (by omega) ih

end FibonacciResidue


open Function

namespace FibonacciResidue

private def sequenceShift (s : ℕ → ℤ) (j : ℕ) : ℤ := s (j+1)

private theorem sequenceShift_iterate (s : ℕ → ℤ) (n j : ℕ) :
    ((sequenceShift^[n]) s) j = s (j+n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((sequenceShift^[n]) s) (j+1) = s (j+(n+1))
      rw [ih]
      congr 1
      omega

private theorem sequenceShift_periodic (s : ℕ → ℤ) (n : ℕ) :
    IsPeriodicPt sequenceShift n s ↔ Function.Periodic s n := by
  constructor
  · intro h j
    have hh := congrFun h j
    rwa [sequenceShift_iterate] at hh
  · intro h
    funext j
    rw [sequenceShift_iterate]
    exact h j

/-- To prove a known positive period is minimal, rule out its quotient by
each prime divisor. -/
theorem period_dvd_of_prime_obstructions (s : ℕ → ℤ) (L : ℕ)
    (hL : Function.Periodic s L)
    (obstruct : ∀ p : ℕ, p.Prime → p∣L → ¬Function.Periodic s (L/p))
    (u : ℕ) (hu : Function.Periodic s u) : L∣u := by
  let p := minimalPeriod sequenceShift s
  have hPL : p∣L := ((sequenceShift_periodic s L).mpr hL).minimalPeriod_dvd
  obtain ⟨q,hq⟩ := hPL
  by_cases hq1 : q=1
  · have he : L=p := by simpa only [hq1,mul_one] using hq
    rw [he]
    exact ((sequenceShift_periodic s u).mpr hu).minimalPeriod_dvd
  · obtain ⟨r,hr,hpr⟩ := Nat.exists_prime_and_dvd hq1
    have hRL : r∣L := by rw [hq]; exact dvd_mul_of_dvd_right hpr _
    have hperiod : p∣L/r := by
      obtain ⟨k,hk⟩ := hpr
      rw [hq,hk,show p*(r*k)=r*(p*k) by ring,Nat.mul_div_cancel_left _ hr.pos]
      exact ⟨k,rfl⟩
    have hh : IsPeriodicPt sequenceShift (L/r) s :=
      isPeriodicPt_iff_minimalPeriod_dvd.mpr hperiod
    exact (obstruct r hr hRL ((sequenceShift_periodic s (L/r)).mp hh)).elim

/-- A later period of an already periodic sequence is a period from time zero. -/
theorem periodic_of_eventual {s : ℕ → ℤ} {L u M : ℕ} (hL : Function.Periodic s L)
    (pos : 0 < L) (h : ∀ m : ℕ, M ≤ m → s (m+u) = s m) : Function.Periodic s u := by
  intro j
  have hle : M ≤ j+M*L := by
    have hp : M*1≤M*L := Nat.mul_le_mul_left _ (by omega : 1≤L)
    omega
  have ht := h (j+M*L) hle
  have h₁ := (hL.nat_mul M) (j+u)
  have h₂ := (hL.nat_mul M) j
  change s ((j+u)+M*L)=s (j+u) at h₁
  change s (j+M*L)=s j at h₂
  rw [show j+M*L+u=(j+u)+M*L by omega,h₁,h₂] at ht
  exact ht

end FibonacciResidue


namespace FibonacciResidue

open Function

private theorem witness_displacement_zero : (Int.fib^[4]) 24 ≡ 144 [ZMOD 600] := by
  have h := level_pair_returns 1
  change Int.fib 600 ≡ 0 [ZMOD 600] ∧ Int.fib 601 ≡ 1 [ZMOD 600] at h
  change (Int.fib^[4]) 24 % 600 = 144 % 600
  rw [int_iterate_project h.1 h.2]
  change ((fun z : ℤ => Int.fib z % 600)^[4]) 24 = 144
  rw [fastResidue_iterate 600 (by decide) 24 (by decide)]
  decide +kernel

private theorem power_dvd_level (e : ℕ) : ((5^(e+1):ℕ):ℤ)∣residueLevel e := by
  refine ⟨24,?_⟩
  push_cast
  rw [pow_succ]
  unfold residueLevel
  ring

/-- The orbit of 24 forces the claimed full period modulo the power of five. -/
theorem witness_forces_period (e u : ℕ)
    (hyp : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        (Int.fib^[j+u]) 24 ≡ (Int.fib^[j]) 24 [ZMOD ((5^(e+1):ℕ):ℤ)]) :
    4*5^e ∣ u := by
  let L := 4*5^e
  let m := ((5^(e+1):ℕ):ℤ)
  let s (j : ℕ) := (Int.fib^[j]) 24 % m
  have hL : Function.Periodic s L := by
    intro j
    change (Int.fib^[j+L]) 24 ≡ (Int.fib^[j]) 24 [ZMOD m]
    rw [Function.iterate_add_apply]
    have hx := orbit_upper_lift witness_fixed120 (base_orbit_unit 24 witness_fixed120) e
    exact (residue_iterate_compatible hx j).of_dvd (power_dvd_level e)
  obtain ⟨M,hM⟩ := hyp
  have hu : Function.Periodic s u := periodic_of_eventual hL (by dsimp [L]; positivity) hM
  refine period_dvd_of_prime_obstructions s L hL ?_ u hu
  intro r hr hrL
  have hcase : r=2 ∨ r=5 := by
    change r∣4*5^e at hrL
    rcases hr.dvd_mul.mp hrL with h | h
    · left
      rw [show (4:ℕ)=2^2 by decide] at h
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h)
  intro hp
  have h0 := hp 0
  change s (0+L/r)=s 0 at h0
  rw [zero_add] at h0
  change (Int.fib^[L/r]) 24 ≡ 24 [ZMOD m] at h0
  rcases hcase with rfl | rfl
  · have half : L/2=2*5^e := by
      change (4*5^e)/2=2*5^e
      rw [show 4*5^e=2*(2*5^e) by ring,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [half] at h0
    have divide5 : (5:ℤ)∣m := by
      refine ⟨5^e,?_⟩
      dsimp [m]; push_cast; rw [pow_succ,mul_comm]
    have p := (step120_project (2*5^e) 24).of_dvd (by decide : (5:ℤ)∣120)
    have eq : shift (2*5^e) = 4 := (p.symm.trans (h0.of_dvd divide5))
    let j := 2*5^e
    have rem : j%4=2 := by
      have base : (5:ℕ) ≡ 1 [MOD 4] := by decide
      have h := (base.pow e).mul_left 2
      change j%4=(2*1^e)%4 at h
      simpa using h
    have hp := (shift_period.nat_mul (j/4)) (j%4)
    change shift (j%4+(j/4)*4)=shift (j%4) at hp
    rw [show j%4+(j/4)*4=j by rw [Nat.mul_comm (j/4),Nat.mod_add_div],rem] at hp
    rw [shift_residues.2.2.1] at hp
    linarith only [eq,hp]
  · cases e with
    | zero =>
        have hn : ¬ (5:ℕ)∣4 := by decide
        exact hn hrL
    | succ e =>
        have fifth : L/5=4*5^e := by
          change (4*5^(e+1))/5=4*5^e
          rw [show 4*5^(e+1)=5*(4*5^e) by rw [pow_succ]; ring,
              Nat.mul_div_cancel_left _ (by decide : 0<5)]
        rw [fifth] at h0
        have h : (Int.fib^[4*5^e]) 24 ≡ 24+residueLevel e [ZMOD residueLevel (e+1)] := by
          cases e with
          | zero => exact witness_displacement_zero
          | succ e => exact witness_displacement e
        have hd : m∣residueLevel (e+1) := power_dvd_level (e+1)
        have hbad := (h.of_dvd hd).symm.trans h0
        have hsub := Int.ModEq.add_left_cancel' 24 (show 24+residueLevel e ≡ 24+0 [ZMOD m] by
          simpa only [add_zero] using hbad)
        have hD := Int.modEq_zero_iff_dvd.mp hsub
        have hm : m = 25*5^e := by
          dsimp [m]
          push_cast
          rw [show e+1+1=e+2 by omega,pow_add]
          norm_num <;> ring
        rw [hm] at hD
        change 25*5^e∣120*5^e at hD
        have impossible : (25:ℤ)∣120 := Int.dvd_of_mul_dvd_mul_right (by positivity : (5:ℤ)^e≠0) hD
        exact (by decide : ¬ (25:ℤ)∣120) impossible

end FibonacciResidue

namespace A395523

open Matrix

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def Q (R : Type*) [CommRing R] : Mat R :=
  !![1, 1; 1, 0]

def Qunit (R : Type*) [CommRing R] : (Mat R)ˣ where
  val := Q R
  inv := !![0, 1; 1, -1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem coe_Qunit (R : Type*) [CommRing R] : (Qunit R : Mat R) = Q R := rfl

theorem q_pow (R : Type*) [CommRing R] (n : ℕ) :
    Q R ^ n = !![((n+1).fib : R), (n.fib : R); (n.fib : R), ((n+1).fib : R) - (n.fib : R)] := by
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two, Nat.cast_add]
      all_goals ring

theorem det_Q_pow (R : Type*) [CommRing R] (n : ℕ) : (Q R ^ n).det = (-1 : R) ^ n := by
  rw [Matrix.det_pow]
  simp [Q, Matrix.det_fin_two]

def fibMat {R : Type*} [Ring R] (u b : R) : Mat R := !![u,b;b,u-b]

theorem q_pow_eq_fibMat (R : Type*) [CommRing R] (n : ℕ) :
    Q R ^ n = fibMat ((n+1).fib : R) (n.fib : R) :=
  q_pow R n

@[simp] theorem fibMat_neg {R : Type*} [Ring R] (u b : R) :
    fibMat (-u) (-b) = -fibMat u b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fibMat]
  all_goals abel

/-- Two companion-shaped matrices with the same determinant and off-diagonal entry
either coincide or have product equal to minus the determinant times the identity. -/
theorem fibMat_compare {R : Type*} [CommRing R] [IsDomain R] (u v b s : R)
    (hm : u * (u-b) - b ^ 2 = s) (hn : v * (v-b) - b ^ 2 = s) :
    fibMat u b = fibMat v b ∨ fibMat u b * fibMat v b = -(s • (1 : Mat R)) := by
  have hf : (u-v) * (u+v-b) = 0 := by linear_combination hm - hn
  rcases mul_eq_zero.mp hf with hEq | hNull
  · exact Or.inl (congrArg (fun z : R => fibMat z b) (sub_eq_zero.mp hEq))
  · right
    have huv : u = b - v := by linear_combination hNull
    rw [huv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals first | linear_combination -hn | ring

theorem fib_scalar_det {R : Type*} [CommRing R] (m : ℕ) :
    ((m+1).fib : R) * (((m+1).fib : R) - (m.fib : R)) - (m.fib : R)^2 = (-1 : R)^m := by
  have h := det_Q_pow R m
  rw [q_pow_eq_fibMat, Matrix.det_fin_two] at h
  simpa [fibMat, pow_two] using h

theorem pair_recovery {R : Type*} [CommRing R] [IsDomain R] (m n : ℕ) (s : R)
    (hm : (-1 : R) ^ m = s) (hn : (-1 : R) ^ n = s)
    (h : (m.fib : R) = n.fib) :
    Q R ^ m = Q R ^ n ∨ Q R ^ (m+n) = -(s • (1 : Mat R)) := by
  rw [q_pow_eq_fibMat R m, q_pow_eq_fibMat R n, pow_add,
    q_pow_eq_fibMat R m, q_pow_eq_fibMat R n, h]
  have hh := (fib_scalar_det (R := R) m).trans hm
  rw [h] at hh
  exact fibMat_compare _ _ _ _ hh ((fib_scalar_det (R := R) n).trans hn)

theorem opposite_pair_recovery {R : Type*} [CommRing R] [IsDomain R] (m n : ℕ) (s : R)
    (hm : (-1 : R) ^ m = s) (hn : (-1 : R) ^ n = s)
    (h : (m.fib : R) = -(n.fib : R)) :
    Q R ^ m = -(Q R ^ n) ∨ Q R ^ (m+n) = s • (1 : Mat R) := by
  have hh := (fib_scalar_det (R := R) m).trans hm
  rw [h] at hh
  have hn' : (-((n+1).fib : R)) * (-((n+1).fib : R) - -(n.fib : R)) -
      (-(n.fib : R))^2 = s := by
    linear_combination (fib_scalar_det (R := R) n).trans hn
  have h' := fibMat_compare _ _ _ _ hh hn'
  rw [fibMat_neg, ← q_pow_eq_fibMat] at h'
  rw [← h, ← q_pow_eq_fibMat, mul_neg, ← pow_add, neg_inj] at h'
  exact h'

/-- Matrix order of the Fibonacci companion modulo `d`. -/
noncomputable def matrixPeriod (d : ℕ) : ℕ := orderOf (Qunit (ZMod d))

theorem matrixPeriod_pos {d : ℕ} (hd : 0 < d) : 0 < matrixPeriod d := by
  let : NeZero d := ⟨hd.ne'⟩
  exact (isOfFinOrder_of_finite (Qunit (ZMod d))).orderOf_pos

theorem matrixPeriod_dvd_iff (d k : ℕ) :
    matrixPeriod d ∣ k ↔ Q (ZMod d) ^ k = 1 := by
  constructor
  · rintro ⟨l, rfl⟩
    have h := congrArg (fun A : (Mat (ZMod d))ˣ => (A : Mat (ZMod d))) (pow_orderOf_eq_one (Qunit (ZMod d)))
    have h' : Q (ZMod d) ^ matrixPeriod d = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, coe_Qunit, matrixPeriod] using h
    rw [pow_mul, h', one_pow]
  · intro h
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    simpa using h

theorem matrixPeriod_modEq_iff (d m n : ℕ) :
    m ≡ n [MOD matrixPeriod d] ↔ Q (ZMod d) ^ m = Q (ZMod d) ^ n := by
  constructor
  · intro h
    exact congrArg (fun A : (Mat (ZMod d))ˣ => (A : Mat (ZMod d)))
      (pow_eq_pow_iff_modEq.mpr h : Qunit (ZMod d) ^ m = Qunit (ZMod d) ^ n)
  · intro h
    exact pow_eq_pow_iff_modEq.mp (Units.ext
      (by simpa using h) : Qunit (ZMod d) ^ m = Qunit (ZMod d) ^ n)

theorem prime_matrixPeriod_dvd_sub {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    matrixPeriod p ∣ p ^ 2 - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := ZMod p
  let M := Q R
  let D : Mat R := (2:R) • M - 1
  have Dsq : D ^ 2 = (5:R) • (1 : Mat R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, M, Q, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (2:R) ≠ 0 := by
    exact_mod_cast (show (2 : ZMod p) ≠ 0 from by
      change ((2:ℕ) : ZMod p) ≠ 0
      exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have h5 : (5:R) ≠ 0 := by
    change ((5:ℕ) : ZMod p) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hp5) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  let k := (p-1)/2
  have hk : 2*k+1=p := by obtain ⟨j,hj⟩ := hpodd; dsimp [k]; omega
  let s : R := 5^k
  have hs : s = 1 ∨ s = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [one_pow, ← pow_mul, show k*2=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5
  have hDp : D ^ p = s • D := by
    calc
      D ^ p = D ^ (2*k+1) := congrArg (fun e : ℕ => D^e) hk.symm
      _ = s • D := by
        rw [pow_succ, pow_mul, Dsq, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have hmain : (2:R) • M ^ p = s • D + 1 := by
    calc
      _ = ((2:R) • M)^p := by rw [smul_pow, ZMod.pow_card]
      _ = (D + 1)^p := by rw [show D + 1 = (2:R) • M by simp [D]]
      _ = _ := by rw [add_pow_char_of_commute p (Commute.one_right D), hDp, one_pow]
  have hroot : M ^ (p ^ 2) = M := by
    rw [pow_two, pow_mul]
    rcases hs with hs | hs
    · have hM : M ^ p = M := by
        have hscalar : (2:R) • M ^ p = (2:R) • M := by simpa [hs, D] using hmain
        have h := congrArg (fun X : Mat R => (2:R)⁻¹ • X) hscalar
        simpa only [smul_smul, inv_mul_cancel₀ h2, one_smul] using h
      rw [hM, hM]
    · have hM : M ^ p = 1 - M := by
        have hscalar : (2:R) • M ^ p = (2:R) • (1 - M) := by
          rw [hmain, hs, neg_one_smul]
          change -((2:R) • M - 1) + 1 = _
          module
        have h := congrArg (fun X : Mat R => (2:R)⁻¹ • X) hscalar
        simpa only [smul_smul, inv_mul_cancel₀ h2, one_smul] using h
      rw [hM, sub_eq_add_neg, add_pow_char_of_commute p (Commute.one_left (-M)), one_pow,
        hpodd.neg_pow, hM]
      abel
  have hmod : p ^ 2 ≡ 1 [MOD matrixPeriod p] :=
    (matrixPeriod_modEq_iff p _ _).mpr (by simpa only [pow_one] using hroot)
  exact (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ p ^ 2)).mp hmod.symm

/-- High-divisibility Fibonacci indices give companion powers of odd order at any
fixed modulus. Over a ring with 2 invertible, their off-diagonal entry determines the whole power. -/
theorem even_pair_recovery_of_odd_power {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    {m n k : ℕ} (hm : Even m) (hn : Even n) (hk : Odd k)
    (hreturn : (Q R ^ (m+n)) ^ k = 1) (hfib : (m.fib : R) = (n.fib : R)) :
    Q R ^ m = Q R ^ n := by
  let U := Q R ^ m
  let V := Q R ^ n
  let D := U - V
  let u : R := (m+1).fib
  let v : R := (n+1).fib
  let b : R := n.fib
  have hu' : u * (u-b) - b^2 = 1 := by
    have h := fib_scalar_det (R := R) m
    rw [hfib, hm.neg_pow, one_pow] at h
    exact h
  have hv' : v * (v-b) - b^2 = 1 := by
    have h := fib_scalar_det (R := R) n
    rw [hn.neg_pow, one_pow] at h
    exact h
  have hdiff : (u-v)*(u+v-b) = 0 := by linear_combination hu' - hv'
  have hUV : (U * V + 1) * D = 0 := by
    have hU : U = fibMat u b := by dsimp only [U,u,b]; rw [q_pow_eq_fibMat, hfib]
    have hV : V = fibMat v b := q_pow_eq_fibMat R n
    change (U * V + 1) * (U-V) = 0
    rw [hU,hV]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination v * hdiff - (u-v) * hv'
    · linear_combination b * hdiff
    · linear_combination b * hdiff
    · linear_combination (v-b) * hdiff - (u-v) * hv'
  have hneg : (U * V) * D = -D := by
    rw [add_mul, one_mul, add_eq_zero_iff_eq_neg] at hUV
    exact hUV
  have hpow (r : ℕ) : (U * V)^r * D = (-1 : R)^r • D := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_assoc, hneg, mul_neg, ih, pow_succ, mul_comm,
        ← smul_smul, neg_one_smul]
  have hreturn' : (U*V)^k = 1 := by
    dsimp only [U,V]
    rw [← pow_add]
    exact hreturn
  have hD := hpow k
  rw [hreturn', one_mul, hk.neg_pow, one_pow, neg_one_smul] at hD
  have hz : (2:R) • D = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hD
  obtain ⟨r,hr⟩ := h2
  rw [← hr] at hz
  have h := congrArg (fun A : Mat R => (↑r⁻¹:R) • A) hz
  have hzero : D = 0 := by simpa only [smul_smul, Units.inv_mul, one_smul, smul_zero] using h
  exact sub_eq_zero.mp hzero

theorem q_pow_eq_iff_pair_mod (d m n : ℕ) :
    Q (ZMod d)^m = Q (ZMod d)^n ↔
      m.fib ≡ n.fib [MOD d] ∧ (m+1).fib ≡ (n+1).fib [MOD d] := by
  simp only [← ZMod.natCast_eq_natCast_iff, q_pow_eq_fibMat]
  constructor
  · intro h
    exact ⟨by simpa [fibMat] using congrArg (fun A : Mat (ZMod d) => A 0 1) h,
      by simpa [fibMat] using congrArg (fun A : Mat (ZMod d) => A 0 0) h⟩
  · rintro ⟨hb,ha⟩
    rw [hb,ha]

theorem matrixPeriod_pair (d k : ℕ) :
    matrixPeriod d ∣ k ↔ k.fib ≡ 0 [MOD d] ∧ (k+1).fib ≡ 1 [MOD d] := by
  rw [matrixPeriod_dvd_iff, ← pow_zero (Q (ZMod d)), q_pow_eq_iff_pair_mod]
  simp

theorem matrixPeriod_mono {d e : ℕ} (h : d ∣ e) : matrixPeriod d ∣ matrixPeriod e := by
  apply (matrixPeriod_pair _ _).mpr
  have h' := (matrixPeriod_pair e _).mp (dvd_refl (matrixPeriod e))
  exact ⟨h'.1.of_dvd h, h'.2.of_dvd h⟩

theorem matrixPeriod_lcm (d e : ℕ) :
    matrixPeriod (d.lcm e) = (matrixPeriod d).lcm (matrixPeriod e) := by
  apply Nat.dvd_antisymm
  · apply (matrixPeriod_pair _ _).mpr
    have hd := (matrixPeriod_pair d _).mp (Nat.dvd_lcm_left (matrixPeriod d) (matrixPeriod e))
    have he := (matrixPeriod_pair e _).mp (Nat.dvd_lcm_right (matrixPeriod d) (matrixPeriod e))
    exact ⟨Nat.mod_lcm hd.1 he.1, Nat.mod_lcm hd.2 he.2⟩
  · exact Nat.lcm_dvd (matrixPeriod_mono (Nat.dvd_lcm_left d e))
      (matrixPeriod_mono (Nat.dvd_lcm_right d e))

theorem fib_modEq_of_matrixPeriod {d m n : ℕ} (h : m ≡ n [MOD matrixPeriod d]) :
    m.fib ≡ n.fib [MOD d] :=
  ((q_pow_eq_iff_pair_mod d m n).mp ((matrixPeriod_modEq_iff d m n).mp h)).1

theorem q_zpow (R : Type*) [CommRing R] (z : ℤ) :
    ((Qunit R ^ z : (Mat R)ˣ) : Mat R) = fibMat ((Int.fib (z+1) : R)) (Int.fib z : R) := by
  induction z using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibMat]
  | succ z ih =>
    rw [_root_.zpow_add, zpow_one, Units.val_mul, ih, coe_Qunit]
    have h : Int.fib (z + 1 + 1) = Int.fib z + Int.fib (z + 1) := by
      rw [add_assoc]
      exact Int.fib_add_two z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibMat, Q, Matrix.mul_apply, Fin.sum_univ_two, h]
    all_goals ring
  | pred z ih =>
    let t : ℤ := -(z : ℤ)
    change ((Qunit R ^ (t-1) : (Mat R)ˣ) : Mat R) =
      fibMat (Int.fib (t-1+1) : R) (Int.fib (t-1) : R)
    change ((Qunit R ^ t : (Mat R)ˣ) : Mat R) =
      fibMat (Int.fib (t+1) : R) (Int.fib t : R) at ih
    have hn : Int.fib (t + 1) = Int.fib (t - 1) + Int.fib t := by
      have hh := Int.fib_add_two (t-1)
      rw [show t-1+2=t+1 by omega, sub_add_cancel] at hh
      exact hh
    rw [show t-1 = t+(-1) by omega, _root_.zpow_add,
      show Qunit R ^ (-1 : ℤ) = (Qunit R)⁻¹ by simp, Units.val_mul, ih]
    rw [show (((Qunit R)⁻¹ : (Mat R)ˣ) : Mat R) = !![0,1;1,-1] from rfl]
    rw [show t + -1 + 1 = t by omega, show t+(-1)=t-1 by omega, hn, Int.cast_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring

theorem int_fib_modEq_of_matrixPeriod {d : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD (matrixPeriod d : ℤ)]) :
    Int.fib x ≡ Int.fib y [ZMOD (d : ℤ)] := by
  have hQ : Qunit (ZMod d)^x = Qunit (ZMod d)^y := zpow_eq_zpow_iff_modEq.mpr h
  have h' : ((Qunit (ZMod d)^x : (Mat (ZMod d))ˣ) : Mat (ZMod d)) 0 1 =
    ((Qunit (ZMod d)^y : (Mat (ZMod d))ˣ) : Mat (ZMod d)) 0 1 :=
      congrArg (fun A : (Mat (ZMod d))ˣ => (A : Mat (ZMod d)) 0 1) hQ
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  rw [q_zpow, q_zpow] at h'
  simpa [fibMat] using h'

/-- A companion return modulo `p^e` lifts to a return after `p` times as many
steps modulo `p^(e+1)`. The first-order binomial expansion suffices. -/
theorem matrixPeriod_pow_succ_dvd (p e : ℕ) (he : 1 ≤ e) :
    matrixPeriod (p^(e+1)) ∣ p * matrixPeriod (p^e) := by
  let r := matrixPeriod (p^e)
  let R := ZMod (p^(e+1))
  have h := (matrixPeriod_pair (p^e) r).mp (dvd_refl r)
  obtain ⟨b,hb⟩ := Nat.modEq_zero_iff_dvd.mp h.1
  obtain ⟨a,ha⟩ := h.2.symm.dvd'
  have ha' : (r+1).fib = 1 + p^e*a := by
    have hpos : 0 < (r+1).fib := Nat.fib_pos.mpr (by omega)
    omega
  have hb' : (r.fib : R) = ((p:R)^e) * (b:R) := by
    have hh := congrArg (Nat.castRingHom R) hb
    rw [map_mul,map_pow] at hh
    exact hh
  have ha'' : ((r+1).fib : R) = 1 + ((p:R)^e) * (a:R) := by
    have hh := congrArg (Nat.castRingHom R) ha'
    rw [map_add,map_one,map_mul,map_pow] at hh
    exact hh
  let S : Mat R := ((p:R)^e) • fibMat (a:R) (b:R)
  have hQ : Q R ^ r = 1 + S := by
    rw [q_pow_eq_fibMat,ha'',hb']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S,fibMat]
    all_goals ring
  have hchar : (p:R)^(e+1) = 0 := by
    change (p : ZMod (p^(e+1)))^(e+1) = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hS : S*S = 0 := by
    dsimp [S]
    rw [smul_mul_smul_comm, ← pow_add]
    have hs : (p:R)^(e+e) = 0 := by
      have heq : e+e=(e+1)+(e-1) := by omega
      rw [heq,pow_add,hchar,zero_mul]
    rw [hs,zero_smul]
  have hsp : (p:R) • S = 0 := by
    change (p:R) • ((p:R)^e • fibMat (a:R) (b:R)) = 0
    rw [smul_smul, ← pow_succ', hchar, zero_smul]
  have hpow (k : ℕ) : (1 + S)^k = 1 + (k:R) • S := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [add_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, hS, smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul]
      abel
  apply (matrixPeriod_dvd_iff _ _).mpr
  change Q R ^ (p*r) = 1
  rw [mul_comm, pow_mul, hQ, hpow, hsp, add_zero]

theorem matrixPeriod_pow_dvd (p e : ℕ) :
    matrixPeriod (p^(e+1)) ∣ p^e * matrixPeriod p := by
  induction e with
  | zero => simp
  | succ e ih =>
    exact (matrixPeriod_pow_succ_dvd p (e+1) (by omega)).trans
      (by simpa only [pow_succ', mul_assoc] using Nat.mul_dvd_mul_left p ih)

theorem period_two_bound (e : ℕ) : matrixPeriod (2^(e+1)) ∣ 3 * 2^e := by
  have hd : matrixPeriod 2 ∣ 3 := (matrixPeriod_pair 2 3).mpr (by decide)
  exact (matrixPeriod_pow_dvd 2 e).trans
    (by simpa only [mul_comm] using Nat.mul_dvd_mul_left (2^e) hd)

theorem period_three_bound (e : ℕ) : matrixPeriod (3^(e+1)) ∣ 8 * 3^e := by
  have hd : matrixPeriod 3 ∣ 8 := (matrixPeriod_pair 3 8).mpr (by decide)
  exact (matrixPeriod_pow_dvd 3 e).trans
    (by simpa only [mul_comm] using Nat.mul_dvd_mul_left (3^e) hd)

theorem period_five_bound (e : ℕ) : matrixPeriod (5^(e+1)) ∣ 4 * 5^(e+1) := by
  have hd : matrixPeriod 5 ∣ 20 := (matrixPeriod_pair 5 20).mpr (by decide)
  have hd' := Nat.mul_dvd_mul_left (5^e) hd
  rw [show 5^e * 20 = 4*5^(e+1) by rw [pow_succ]; ring] at hd'
  exact (matrixPeriod_pow_dvd 5 e).trans hd'






end A395523

namespace A395523

open Function

/-- A modulus is five-free if no iterate of its matrix period is divisible by 5. -/
def FiveFree (d : ℕ) : Prop := ∀ j : ℕ, ¬ 5 ∣ matrixPeriod^[j] d

theorem matrixPeriod_iterate_mono {d e : ℕ} (h : d ∣ e) (j : ℕ) :
    matrixPeriod^[j] d ∣ matrixPeriod^[j] e := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact matrixPeriod_mono ih

theorem FiveFree.of_dvd {d e : ℕ} (h : FiveFree e) (hd : d ∣ e) : FiveFree d :=
  fun j hf => h j (hf.trans (matrixPeriod_iterate_mono hd j))

theorem FiveFree.period {d : ℕ} (h : FiveFree d) : FiveFree (matrixPeriod d) :=
  fun j => by rw [← iterate_succ_apply]; exact h (j+1)

private lemma five_dvd_period_11 : 5 ∣ matrixPeriod 11 := by
  let r := matrixPeriod 11
  have hp : r ∣ 10 := (matrixPeriod_pair 11 10).mpr (by decide)
  have hpos : 0 < r := matrixPeriod_pos (by decide)
  have hle : r ≤ 10 := Nat.le_of_dvd (by decide) hp
  have hp' := (matrixPeriod_pair 11 r).mp (dvd_refl r)
  change 5 ∣ r
  interval_cases r <;> first | decide | contradiction

private lemma five_dvd_period_41 : 5 ∣ matrixPeriod 41 := by
  let r := matrixPeriod 41
  have hp : r ∣ 40 := (matrixPeriod_pair 41 40).mpr (by decide)
  have hpos : 0 < r := matrixPeriod_pos (by decide)
  have hle : r ≤ 40 := Nat.le_of_dvd (by decide) hp
  have hp' := (matrixPeriod_pair 41 r).mp (dvd_refl r)
  change 5 ∣ r
  interval_cases r <;> first | decide | contradiction

/-- The Fibonacci orbit starting at 13. -/
def orbit13 (m : ℕ) : ℕ := Nat.fib^[m] 13

@[simp] theorem orbit13_zero : orbit13 0 = 13 := rfl
@[simp] theorem orbit13_succ (m : ℕ) : orbit13 (m+1) = (orbit13 m).fib :=
  iterate_succ_apply' Nat.fib m 13

theorem orbit13_lower (m : ℕ) : 13 ≤ orbit13 m := by
  induction m with
  | zero => decide
  | succ m ih => rw [orbit13_succ]; exact ih.trans (Nat.le_fib_self (by omega))

theorem orbit13_le_succ (m : ℕ) : orbit13 m ≤ orbit13 (m+1) := by
  rw [orbit13_succ]
  exact Nat.le_fib_self ((by decide : 5 ≤ 13).trans (orbit13_lower m))

theorem orbit13_mod (m : ℕ) :
    orbit13 m % 72 = if m % 2 = 0 then 13 else 17 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hp : matrixPeriod 72 ∣ 72 :=
      ((matrixPeriod_pair 72 24).mpr (by decide)).trans (by decide)
    have hm : orbit13 m ≡ (if m % 2 = 0 then 13 else 17) [MOD 72] := by
      change _ = _ % 72
      rw [ih]
      split <;> decide
    have hf := fib_modEq_of_matrixPeriod (hm.of_dvd hp)
    rw [orbit13_succ]
    change (orbit13 m).fib % 72 = (if (m+1)%2=0 then 13 else 17)
    by_cases hm0 : m % 2 = 0
    · have hn : (m+1) % 2 ≠ 0 := by omega
      rw [if_neg hn]
      simpa [hm0, Nat.ModEq, show Nat.fib 13 % 72 = 17 by decide] using hf
    · have hn : (m+1) % 2 = 0 := by omega
      rw [if_pos hn]
      simpa [hm0, Nat.ModEq, show Nat.fib 17 % 72 = 13 by decide] using hf

/-- If the Fibonacci numbers at two odd indices agree up to sign in a prime field,
the companion order divides twice the difference or twice the sum of the indices. -/
theorem period_dvd_double_diff_or_sum {p a b : ℕ} (hp : p.Prime)
    (ha : Odd a) (hb : Odd b)
    (h : (b.fib : ZMod p) = (a.fib : ZMod p) ∨ (b.fib : ZMod p) = -(a.fib : ZMod p)) :
    matrixPeriod p ∣ 2 * (b-a) ∨ matrixPeriod p ∣ 2*(a+b) := by
  let : Fact p.Prime := ⟨hp⟩
  let R := ZMod p
  have ha' : (-1:R)^a = -1 := by rw [ha.neg_pow,one_pow]
  have hb' : (-1:R)^b = -1 := by rw [hb.neg_pow,one_pow]
  have hd (hh : Q R^b = Q R^a ∨ Q R^b = -(Q R^a)) : matrixPeriod p ∣ 2*(b-a) := by
    have heq : Q R^(2*a) = Q R^(2*b) := by
      rw [mul_comm 2 a,mul_comm 2 b,pow_mul,pow_mul]
      rcases hh with h | h
      · rw [h]
      · rw [h,neg_sq]
    have hmod := (matrixPeriod_modEq_iff p (2*a) (2*b)).mpr heq
    simpa [Nat.mul_sub_left_distrib] using hmod.dvd'
  have hs (hh : Q R^(b+a) = 1 ∨ Q R^(b+a) = -1) : matrixPeriod p ∣ 2*(a+b) := by
    apply (matrixPeriod_dvd_iff _ _).mpr
    change Q R^(2*(a+b)) = 1
    rw [show 2*(a+b)=(b+a)*2 by omega,pow_mul]
    rcases hh with h | h
    · rw [h,one_pow]
    · rw [h,neg_sq,one_pow]
  rcases h with h | h
  · rcases pair_recovery (R := R) b a (-1) hb' ha' h with h | h
    · exact Or.inl (hd (Or.inl h))
    · rw [neg_one_smul] at h
      exact Or.inr (hs (Or.inl (h.trans (neg_neg (1 : Mat R)))))
  · rcases opposite_pair_recovery (R := R) b a (-1) hb' ha' h with h | h
    · exact Or.inl (hd (Or.inr h))
    · exact Or.inr (hs (Or.inr (by simpa only [neg_one_smul] using h)))

theorem orbit13_separates (m : ℕ) : ∀ p : ℕ, p.Prime → 3 < p → FiveFree p →
    ¬ p ∣ (orbit13 (m+1) - orbit13 m) ∧ ¬ p ∣ (orbit13 m + orbit13 (m+1)) := by
  induction m with
  | zero =>
    intro p hp hp3 hf
    have hn5 : ¬ 5 ∣ p := hf 0
    have hn11 : p ≠ 11 := fun h => hf 1 (h ▸ five_dvd_period_11)
    have hn41 : p ≠ 41 := fun h => hf 1 (h ▸ five_dvd_period_41)
    have hn2 : ¬ p ∣ 2 := by exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hn3 : ¬ p ∣ 3 := by exact Nat.not_dvd_of_pos_of_lt (by decide) hp3
    have hn4 : ¬ p ∣ 4 := by simpa only [show 4=2*2 by decide,hp.dvd_mul,or_self] using hn2
    have hd5 : ¬ p ∣ 5 := fun h => hn5 (by
      rcases (Nat.dvd_prime Nat.prime_five).mp h with h | h
      · omega
      · simp [h])
    have hd11 : ¬ p ∣ 11 := fun h => hn11 (by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp h with h | h
      · omega
      · exact h)
    have hd41 : ¬ p ∣ 41 := fun h => hn41 (by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 41)).mp h with h | h
      · omega
      · exact h)
    change ¬p∣220 ∧ ¬p∣246
    rw [show 220=4*(5*11) by decide, show 246=2*(3*41) by decide]
    simp only [hp.dvd_mul, not_or, hn4, hd5, hd11, hn2, hn3, hd41, not_false_eq_true, and_self]
  | succ m ih =>
    intro p hp hp3 hf
    let a := orbit13 m
    let b := orbit13 (m+1)
    have hab : a ≤ b := orbit13_le_succ m
    have ham := orbit13_mod m
    have hbm := orbit13_mod (m+1)
    change a % 72 = _ at ham
    change b % 72 = _ at hbm
    have hoddA : Odd a := by
      split at ham <;> exact ⟨a/2, by omega⟩
    have hoddB : Odd b := by
      split at hbm <;> exact ⟨b/2, by omega⟩
    have hdiff3 : ¬3 ∣ 2*(b-a) := by
      by_cases h : m%2=0
      · rw [if_pos h] at ham
        rw [if_neg (by omega)] at hbm
        omega
      · rw [if_neg h] at ham
        rw [if_pos (by omega)] at hbm
        omega
    have hdiff16 : ¬16 ∣ 2*(b-a) := by
      by_cases h : m%2=0
      · rw [if_pos h] at ham
        rw [if_neg (by omega)] at hbm
        omega
      · rw [if_neg h] at ham
        rw [if_pos (by omega)] at hbm
        omega
    have hsum8 : ¬8 ∣ 2*(a+b) := by
      by_cases h : m%2=0
      · rw [if_pos h] at ham
        rw [if_neg (by omega)] at hbm
        omega
      · rw [if_neg h] at ham
        rw [if_pos (by omega)] at hbm
        omega
    have hsum9 : ¬9 ∣ 2*(a+b) := by
      by_cases h : m%2=0
      · rw [if_pos h] at ham
        rw [if_neg (by omega)] at hbm
        omega
      · rw [if_neg h] at ham
        rw [if_pos (by omega)] at hbm
        omega
    have hqfree {q : ℕ} (hqr : q ∣ matrixPeriod p) : FiveFree q :=
      hf.period.of_dvd hqr
    have four_hyp (h : matrixPeriod p ∣ 2*(b-a)) : False := by
      have hd : matrixPeriod p ∣ 8 := (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr (by
        intro q k hq hpk
        cases k with
        | zero => simp
        | succ k =>
          have hqr : q ∣ matrixPeriod p := (dvd_pow_self q (Nat.succ_ne_zero k)).trans hpk
          have hqa := hqr.trans h
          have hq2 : q = 2 := by
            by_contra! hne
            have hq3 : q ≠ 3 := fun eq => hdiff3 (eq ▸ hqa)
            have hl : 3 < q := by have := hq.two_le; omega
            exact (ih q hq hl (hqfree hqr)).1 ((hq.dvd_mul.mp hqa).resolve_left
              (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
          subst q
          have hk : k+1 ≤ 3 := by
            by_contra! hkl
            exact hdiff16 ((pow_dvd_pow 2 (show 4 ≤ k+1 by omega)).trans (hpk.trans h))
          exact pow_dvd_pow 2 hk)
      have h := (matrixPeriod_pair p 8).mp hd
      have hd1 : p ∣ 21 := by exact Nat.modEq_zero_iff_dvd.mp h.1
      have hd2 : p ∣ 33 := by exact h.2.symm.dvd'
      have hh : p ∣ 3 := Nat.dvd_gcd hd1 hd2
      exact (Nat.not_dvd_of_pos_of_lt (by decide) hp3) hh
    have sum_hyp (h : matrixPeriod p ∣ 2*(a+b)) : False := by
      have hd : matrixPeriod p ∣ 12 := (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr (by
        intro q k hq hpk
        cases k with
        | zero => simp
        | succ k =>
          have hqr : q ∣ matrixPeriod p := (dvd_pow_self q (Nat.succ_ne_zero k)).trans hpk
          have hqa := hqr.trans h
          by_cases hq2 : q = 2
          · subst q
            have hk : k+1 ≤ 2 := by
              by_contra! hkl
              exact hsum8 ((pow_dvd_pow 2 (show 3 ≤ k+1 by omega)).trans (hpk.trans h))
            exact (pow_dvd_pow 2 hk).trans (by decide : 4 ∣ 12)
          by_cases hq3 : q = 3
          · subst q
            have hk : k+1 ≤ 1 := by
              by_contra! hkl
              exact hsum9 ((pow_dvd_pow 3 (show 2 ≤ k+1 by omega)).trans (hpk.trans h))
            exact (pow_dvd_pow 3 hk).trans (by decide : 3 ∣ 12)
          have hl : 3 < q := by have := hq.two_le; omega
          exact False.elim ((ih q hq hl (hqfree hqr)).2 ((hq.dvd_mul.mp hqa).resolve_left
            (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))))
      have h := (matrixPeriod_pair p 12).mp hd
      have hd1 : p ∣ 144 := by exact Nat.modEq_zero_iff_dvd.mp h.1
      have hd2 : p ∣ 232 := by exact h.2.symm.dvd'
      have hh : p ∣ 8 := Nat.dvd_gcd hd1 hd2
      exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))
        (hp.dvd_of_dvd_pow (show p ∣ 2^3 from hh))
    have recover (h : (b.fib : ZMod p) = (a.fib : ZMod p) ∨
        (b.fib : ZMod p) = -(a.fib : ZMod p)) : False :=
      (period_dvd_double_diff_or_sum hp hoddA hoddB h).elim four_hyp sum_hyp
    constructor
    · intro h
      have heq : orbit13 (m+1+1) = b.fib := orbit13_succ (m+1)
      rw [heq, show orbit13 (m+1) = a.fib from orbit13_succ m] at h
      have h : p ∣ b.fib - a.fib := h
      have hle : a.fib ≤ b.fib := Nat.fib_mono hab
      have hmod : a.fib ≡ b.fib [MOD p] := Nat.modEq_of_dvd' hle h
      exact recover (Or.inl ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm))
    · intro h
      have heq : orbit13 (m+1+1) = b.fib := orbit13_succ (m+1)
      rw [heq, show orbit13 (m+1) = a.fib from orbit13_succ m] at h
      have h : p ∣ a.fib + b.fib := h
      have hz : (a.fib : ZMod p) + (b.fib : ZMod p) = 0 := by
        rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        exact h
      rw [add_comm] at hz
      exact recover (Or.inr (add_eq_zero_iff_eq_neg.mp hz))


end A395523

namespace A395523

open Function OMA.S_oeis_a395523

theorem pisano_eq_matrixPeriod {d : ℕ} (hd : 0 < d) : pisano d = matrixPeriod d := by
  have hpos := matrixPeriod_pos hd
  have hpair := (matrixPeriod_pair d (matrixPeriod d)).mp dvd_rfl
  have hw : matrixPeriod d ∈ {t : ℕ | 0 < t ∧ Nat.fib t % d = 0 ∧
      Nat.fib (t+1) % d = 1 % d} := by
    exact ⟨hpos, by simpa [Nat.ModEq] using hpair.1, hpair.2⟩
  unfold pisano
  apply le_antisymm (Nat.sInf_le hw)
  apply le_csInf ⟨matrixPeriod d, hw⟩
  intro t ht
  exact Nat.le_of_dvd ht.1 ((matrixPeriod_pair d t).mpr
    ⟨by simpa [Nat.ModEq] using ht.2.1,ht.2.2⟩)

theorem eventualPeriod_mono {d e t : ℕ} (h : d ∣ e) (hP : eventualPeriod e t) :
    eventualPeriod d t := by
  obtain ⟨N,hN⟩ := hP
  exact ⟨N,fun m hm x => (hN m hm x).of_dvd (by exact_mod_cast h)⟩

theorem eventualPeriod_from_matrixPeriod {d t : ℕ} (h : eventualPeriod (matrixPeriod d) t) :
    eventualPeriod d t := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N+1,?_⟩
  intro m hm x
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k+1 := ⟨m-1, by omega⟩
  rw [show k+1+t=k+t+1 by omega, iterate_succ_apply', iterate_succ_apply']
  exact int_fib_modEq_of_matrixPeriod (hN k (by omega) x)

theorem eventualPeriod_from_iterate_matrixPeriod {d t : ℕ} (k : ℕ)
    (h : eventualPeriod (matrixPeriod^[k] d) t) : eventualPeriod d t := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply'] at h
    exact ih (eventualPeriod_from_matrixPeriod h)

/-- Fibonacci on residues of a modulus that is a multiple of its own Pisano period. -/
def fibMod (d : ℕ) (x : ZMod d) : ZMod d := x.val.fib

theorem fibMod_semiconj {d : ℕ} (hd : 0 < d) (hp : matrixPeriod d ∣ d) :
    Semiconj (fun x : ℤ => (x : ZMod d)) Int.fib (fibMod d) := by
  let : NeZero d := ⟨hd.ne'⟩
  intro x
  let z := (x : ZMod d).val
  have heq : (z : ZMod d) = (x : ZMod d) := ZMod.natCast_zmod_val _
  rw [← Int.cast_natCast] at heq
  have hmod : (z : ℤ) ≡ x [ZMOD (d : ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ _).mp heq
  have h := int_fib_modEq_of_matrixPeriod (hmod.of_dvd (by exact_mod_cast hp))
  symm
  change (Nat.fib z : ZMod d) = _
  rw [← Int.cast_natCast, ← Int.fib_natCast]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr h

theorem eventualPeriod_of_mod_check {d S t : ℕ} (hd : 0 < d) (hp : matrixPeriod d ∣ d)
    (h : ∀ x : ZMod d, (fibMod d)^[S+t] x = (fibMod d)^[S] x) : eventualPeriod d t := by
  refine ⟨S,fun m hm x => ?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hs := fibMod_semiconj hd hp
  have h₁ : (Int.fib^[S+j+t] x : ZMod d) = (fibMod d)^[S+j+t] (x : ZMod d) :=
    hs.iterate_right _ _
  have h₂ : (Int.fib^[S+j] x : ZMod d) = (fibMod d)^[S+j] (x : ZMod d) :=
    hs.iterate_right _ _
  rw [h₁, h₂, show S+j+t=S+t+j by omega,
    iterate_add_apply (fibMod d) (S+t) j, iterate_add_apply (fibMod d) S j]
  exact h _

theorem eventualPeriod_24 : eventualPeriod 24 2 := by
  apply eventualPeriod_of_mod_check (by decide) ((matrixPeriod_pair 24 24).mpr (by decide))
    (S := 4)
  decide

theorem eventually_nat_orbit_mod {d t x : ℕ} (h : eventualPeriod d t) : ∃ N : ℕ, ∀ m : ℕ,
    N ≤ m → Nat.fib^[m+t] x ≡ Nat.fib^[m] x [MOD d] := by
  obtain ⟨N,hN⟩ := h
  have hr (j : ℕ) : Int.fib^[j] (x : ℤ) = (Nat.fib^[j] x : ℤ) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',ih,Int.fib_natCast]
  refine ⟨N,fun m hm => ?_⟩
  have hh := hN m hm (x : ℤ)
  rw [hr,hr] at hh
  exact_mod_cast hh


end A395523

namespace A395523

open Function OMA.S_oeis_a395523

theorem matrixPeriod_one : matrixPeriod 1 = 1 := by
  exact Nat.dvd_one.mp ((matrixPeriod_pair 1 1).mpr (by decide))

private lemma pow_two_dvd_fib {a n : ℕ} (h3 : 3 ∣ n) (h2 : 2 ^ a ∣ n) :
    2^(a+1) ∣ n.fib := by
  induction a generalizing n with
  | zero =>
    exact Nat.fib_dvd _ _ h3
  | succ a ih =>
    have h2' : 2 ∣ n := ((pow_dvd_pow 2 (show 1 ≤ a+1 by omega))).trans h2
    obtain ⟨q,rfl⟩ := h2'
    have h3q : 3 ∣ q := (Nat.prime_three.dvd_mul.mp h3).resolve_left (by decide)
    have hq : 2^a ∣ q := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [← pow_succ']
      exact h2
    have hfq := ih h3q hq
    have hq2 : 2 ∣ q.fib := (pow_dvd_pow 2 (show 1 ≤ a+1 by omega)).trans hfq
    have hsub : 2 ∣ 2 * (q+1).fib - q.fib := Nat.dvd_sub (dvd_mul_right _ _) hq2
    rw [Nat.fib_two_mul, pow_succ]
    exact Nat.mul_dvd_mul hfq hsub

/-- The Fibonacci orbit starting at 24 grows in two-adic divisibility while remaining
divisible by 3. -/
def orbit24 (m : ℕ) : ℕ := Nat.fib^[m] 24

@[simp] theorem orbit24_zero : orbit24 0 = 24 := rfl
@[simp] theorem orbit24_succ (m : ℕ) : orbit24 (m+1) = (orbit24 m).fib :=
  iterate_succ_apply' Nat.fib m 24

theorem orbit24_dvd (m : ℕ) : 2^(m+3) ∣ orbit24 m ∧ 3 ∣ orbit24 m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [orbit24_succ]
    have h4 : 4 ∣ orbit24 m := (pow_dvd_pow 2 (show 2 ≤ m+3 by omega)).trans ih.1
    have h := pow_two_dvd_fib ih.2 ih.1
    exact ⟨by simpa only [show m+1+3=m+3+1 by omega] using h, Nat.fib_dvd _ _ h4⟩

theorem orbit24_div_two_power (m k : ℕ) (hk : k ≤ m+3) : 2^k ∣ orbit24 m :=
  (pow_dvd_pow 2 hk).trans (orbit24_dvd m).1

theorem orbit24_even (m : ℕ) : Even (orbit24 m) := by
  have h : 2 ∣ orbit24 m := orbit24_div_two_power m 1 (by omega)
  obtain ⟨t,ht⟩ := h
  exact ⟨t,by omega⟩

private theorem odd_back {d m n : ℕ} (hd : 0 < d) (hc : Nat.Coprime 2 d)
    (hm : Even m) (hn : Even n)
    (hm2 : 2^(matrixPeriod d).factorization 2 ∣ m)
    (hn2 : 2^(matrixPeriod d).factorization 2 ∣ n)
    (hf : m.fib ≡ n.fib [MOD d]) :
    m ≡ n [MOD matrixPeriod d] := by
  let r := matrixPeriod d
  let k := ordCompl[2] r
  have hr : r ≠ 0 := (matrixPeriod_pos hd).ne'
  have hk : Odd k := by
    have h := Nat.not_dvd_ordCompl Nat.prime_two hr
    exact ⟨k/2,by change ¬ 2 ∣ k at h; omega⟩
  have ret : (Q (ZMod d) ^ (m+n))^k = 1 := by
    rw [← pow_mul]
    apply (matrixPeriod_dvd_iff _ _).mp
    have hsz : ordProj[2] r ∣ m+n := Nat.dvd_add hm2 hn2
    have hprod := Nat.mul_dvd_mul_right hsz k
    rw [Nat.ordProj_mul_ordCompl_eq_self r 2] at hprod
    exact hprod
  apply (matrixPeriod_modEq_iff _ _ _).mpr
  exact even_pair_recovery_of_odd_power ((ZMod.isUnit_iff_coprime 2 d).mpr hc)
    hm hn hk ret ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hf)

private theorem two_power_back (e j : ℕ) (hj : e ≤ j+3) :
    matrixPeriod (2^e) ∣ orbit24 j := by
  cases e with
  | zero => simp [matrixPeriod_one]
  | succ e =>
    apply (period_two_bound e).trans
    have hc : Nat.Coprime 3 (2^e) :=
      (by decide : Nat.Coprime 3 2).pow_right e
    exact hc.mul_dvd_of_dvd_of_dvd (orbit24_dvd j).2
      (orbit24_div_two_power j e (by omega))

/-- An eventual congruence of the orbit of 24 can be pulled back through the Pisano
period. The two-primary part is already zero, and the odd part uses odd-order recovery. -/
theorem orbit24_back {d t : ℕ} (hd : 0 < d)
    (h : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → orbit24 (m+t) ≡ orbit24 m [MOD d]) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → orbit24 (m+t) ≡ orbit24 m [MOD matrixPeriod d] := by
  obtain ⟨N,hN⟩ := h
  let a := d.factorization 2
  let b := ordCompl[2] d
  have hc : Nat.Coprime 2 b := Nat.coprime_ordCompl Nat.prime_two hd.ne'
  have hco : Nat.Coprime (2^a) b := hc.pow_left a
  have hs : (2^a).lcm b = d := by
    rw [hco.lcm_eq_mul]
    exact Nat.ordProj_mul_ordCompl_eq_self d 2
  have hbpos : 0 < b := Nat.ordCompl_pos 2 hd.ne'
  let c := (matrixPeriod b).factorization 2
  refine ⟨max N (max a c),fun m hm => ?_⟩
  have ha : a ≤ m := by omega
  have hb : c ≤ m := by omega
  have hmod := hN (m+1) (by omega)
  rw [show m+1+t=m+t+1 by omega,orbit24_succ,orbit24_succ] at hmod
  have hbd : b ∣ d := hs ▸ Nat.dvd_lcm_right _ _
  have hh_b : orbit24 (m+t) ≡ orbit24 m [MOD matrixPeriod b] :=
    odd_back hbpos hc (orbit24_even _) (orbit24_even _)
      (orbit24_div_two_power _ c (by omega)) (orbit24_div_two_power _ c (by omega))
      (hmod.of_dvd hbd)
  have hh_a : orbit24 (m+t) ≡ orbit24 m [MOD matrixPeriod (2^a)] :=
    (Nat.modEq_zero_iff_dvd.mpr (two_power_back a (m+t) (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr (two_power_back a m (by omega))).symm
  have hh := Nat.mod_lcm hh_a hh_b
  rw [← matrixPeriod_lcm,hs] at hh
  exact hh

theorem iterate_period_pos (k : ℕ) {d : ℕ} (hd : 0 < d) : 0 < matrixPeriod^[k] d := by
  induction k with
  | zero => exact hd
  | succ k ih =>
    rw [iterate_succ_apply']
    exact matrixPeriod_pos ih

theorem orbit24_back_iterate {d t : ℕ} (hd : 0 < d) (k : ℕ)
    (h : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → orbit24 (m+t) ≡ orbit24 m [MOD d]) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → orbit24 (m+t) ≡ orbit24 m [MOD matrixPeriod^[k] d] := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply']
    exact orbit24_back (iterate_period_pos k hd) ih

/-- Matching the five-primary factor at a terminal Pisano iterate pins down the entire
eventual time period. -/
theorem leastPeriod_five_terminal {d e k : ℕ} (hd : 0 < d)
    (hupper : matrixPeriod^[k] d ∣ 24 *5^(e+1))
    (hlower : 5^(e+1) ∣ matrixPeriod^[k] d) :
    leastPeriod d (4*5^e) := by
  have hup : eventualPeriod (24*5^(e+1)) (4*5^e) :=
    FibonacciResidue.eventual_period_all_levels 24 e dvd_rfl
  refine ⟨by positivity, eventualPeriod_from_iterate_matrixPeriod k (eventualPeriod_mono hupper hup), ?_⟩
  intro t ht htime
  have h1 := eventually_nat_orbit_mod (x := 24) htime
  obtain ⟨N,hN⟩ := orbit24_back_iterate (t := t) hd k h1
  apply Nat.le_of_dvd ht
  apply FibonacciResidue.witness_forces_period e t
  refine ⟨N,fun m hm => ?_⟩
  have hh := (hN m hm).of_dvd hlower
  have hr (j : ℕ) : Int.fib^[j] (24 : ℤ) = (orbit24 j : ℤ) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',ih,orbit24_succ,Int.fib_natCast]
  rw [hr,hr]
  exact_mod_cast hh


end A395523

namespace A395523

open Function Finset

private theorem period24_dvd : matrixPeriod 24 ∣ 24 :=
  (matrixPeriod_pair 24 24).mpr (by decide)

theorem stable_bound (e : ℕ) : matrixPeriod (24 * 5^e) ∣ 24 * 5^e := by
  cases e with
  | zero => simpa using period24_dvd
  | succ e =>
    have hc : Nat.Coprime 24 (5^(e+1)) := (by decide : Nat.Coprime 24 5).pow_right _
    rw [← hc.lcm_eq_mul, matrixPeriod_lcm]
    apply Nat.lcm_dvd
    · exact period24_dvd.trans (Nat.dvd_lcm_left _ _)
    · exact (period_five_bound e).trans
        (by rw [hc.lcm_eq_mul]; exact Nat.mul_dvd_mul_right (by decide : 4∣24) (5^(e+1)))

/-- A modulus reaches a divisor of a modulus of the form 24 times a power of five. -/
def Enters (d : ℕ) : Prop := ∃ j e : ℕ, matrixPeriod^[j] d ∣ 24 * 5^e

theorem Enters.of_dvd {d e : ℕ} (h : Enters e) (hd : d ∣ e) : Enters d := by
  obtain ⟨j,k,hk⟩ := h
  exact ⟨j,k,(matrixPeriod_iterate_mono hd j).trans hk⟩

theorem Enters.of_period {d : ℕ} (h : Enters (matrixPeriod d)) : Enters d := by
  obtain ⟨j,k,hk⟩ := h
  exact ⟨j+1,k,by simpa only [iterate_succ_apply] using hk⟩

private theorem bound_iterate {d j e : ℕ} (h : d ∣ 24 * 5^e) :
    matrixPeriod^[j] d ∣ 24 * 5^e := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply']
    exact (matrixPeriod_mono ih).trans (stable_bound e)

theorem bound_after {d j k e : ℕ} (hjk : j ≤ k)
    (h : matrixPeriod^[j] d ∣ 24 * 5^e) : matrixPeriod^[k] d ∣ 24 * 5^e := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [add_comm j i,iterate_add_apply]
  exact bound_iterate h

private theorem period_iterate_lcm (d e k : ℕ) :
    matrixPeriod^[k] (d.lcm e) = (matrixPeriod^[k] d).lcm (matrixPeriod^[k] e) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterate_succ_apply', ih, matrixPeriod_lcm]

theorem Enters.lcm {d e : ℕ} (hd : Enters d) (he : Enters e) : Enters (d.lcm e) := by
  obtain ⟨j,s,hs⟩ := hd
  obtain ⟨k,t,ht⟩ := he
  refine ⟨max j k, max s t, ?_⟩
  rw [period_iterate_lcm]
  apply Nat.lcm_dvd
  · exact (bound_after (le_max_left _ _) hs).trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (le_max_left _ _)))
  · exact (bound_after (le_max_right _ _) ht).trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (le_max_right _ _)))

private theorem small_enters {d : ℕ} (h : d ∣ 24) : Enters d :=
  ⟨0,0,by simpa using h⟩

private theorem two_pow_enters (e : ℕ) : Enters (2^e) := by
  induction e with
  | zero => exact small_enters (by decide)
  | succ e ih =>
    apply Enters.of_period
    apply Enters.of_dvd ((small_enters (d := 3) (by decide)).lcm ih)
    have hc : Nat.Coprime 3 (2^e) := (by decide : Nat.Coprime 3 2).pow_right _
    rw [hc.lcm_eq_mul]
    exact period_two_bound e

private theorem three_pow_enters (e : ℕ) : Enters (3^e) := by
  induction e with
  | zero => exact small_enters (by decide)
  | succ e ih =>
    apply Enters.of_period
    apply Enters.of_dvd ((small_enters (d := 8) (by decide)).lcm ih)
    have hc : Nat.Coprime 8 (3^e) := (by decide : Nat.Coprime 8 3).pow_right _
    rw [hc.lcm_eq_mul]
    exact period_three_bound e

private theorem five_pow_enters (e : ℕ) : Enters (5^e) :=
  ⟨0,e,dvd_mul_left _ _⟩

private theorem enters_finset_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Enters (f i)) : Enters (s.lcm f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_enters (show 1 ∣ 24 by decide)
  | insert i s hi ih =>
    rw [Finset.lcm_insert]
    exact (h i (mem_insert_self _ _)).lcm (ih (fun j hj => h j (mem_insert_of_mem hj)))

private theorem enters_of_prime_powers {d : ℕ} (hd : d ≠ 0)
    (h : ∀ p ∈ d.primeFactors, Enters (p^d.factorization p)) : Enters d := by
  let f (p : ℕ) := p ^ d.factorization p
  have hc : Set.Pairwise (↑d.primeFactors : Set ℕ) (Nat.Coprime.onFun f) := by
    intro p hp q hq hpq
    have hprime1 := (Nat.mem_primeFactors.mp hp).1
    have hprime2 := (Nat.mem_primeFactors.mp hq).1
    exact ((Nat.coprime_primes hprime1 hprime2).mpr hpq).pow _ _
  have hp := enters_finset_lcm d.primeFactors f h
  rw [Finset.lcm_eq_prod hc] at hp
  have heq : ∏ p ∈ d.primeFactors, f p = d := by
    exact (Nat.prod_primeFactors_pow_factorization hd).symm
  rwa [heq] at hp

private theorem sub_sq_factor (p : ℕ) (hp : 1 ≤ p) :
    p^2 - 1 = (p-1)*(p+1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 1+a-1=a by omega]
  apply Nat.sub_eq_of_eq_add
  ring

private theorem pow_dvd_mul_of_not_dvd {p k a b : ℕ} (hp : p.Prime)
    (h : ¬p∣a) (hd : p^k ∣ a*b) : p^k ∣ b := by
  have hc : Nat.Coprime (p^k) a := ((Nat.coprime_or_dvd_of_prime hp a).resolve_right h).pow_left _
  exact hc.dvd_of_dvd_mul_left hd

private theorem prime_not_dvd_sub_one {p : ℕ} (hp : p.Prime) :
    ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega)

private theorem prime_not_dvd_add_one {p : ℕ} (hp : p.Prime) : ¬p ∣ p+1 := by
  intro h
  have h' := Nat.dvd_sub h (dvd_rfl : p ∣ p)
  exact hp.not_dvd_one (by simpa using h')

private theorem other_prime_power_lt {p q k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q^k ∣ p^2-1) : q^k < p := by
  have hp1 := hp.one_lt
  rw [sub_sq_factor p hp1.le] at hd
  have reduce : q^k ∣ p-1 ∨ q^k ∣ p+1 := by
    by_cases h : q ∣ p-1
    · left
      have hn : ¬q ∣ p+1 := by
        intro h'
        have hj := Nat.dvd_sub h' h
        rw [show p+1-(p-1)=2 by omega] at hj
        rcases (Nat.dvd_prime Nat.prime_two).mp hj with hq1 | hq2'
        · exact hq.ne_one hq1
        · exact hq2 hq2'
      exact pow_dvd_mul_of_not_dvd hq hn (by simpa only [mul_comm (p+1)] using hd)
    · exact Or.inr (pow_dvd_mul_of_not_dvd hq h hd)
  rcases reduce with h | h
  · exact (Nat.le_of_dvd (by omega : 0 < p-1) h).trans_lt (by omega)
  · have hle := Nat.le_of_dvd (by omega : 0 < p+1) h
    have hnp : q^k ≠ p := fun heq => prime_not_dvd_add_one hp (heq ▸ h)
    have hn1 : q^k ≠ p+1 := by
      intro heq
      have hqodd := (hq.odd_of_ne_two hq2).pow (n := k)
      have hpodd := hp.odd_of_ne_two (by omega)
      obtain ⟨a,ha⟩ := hqodd
      obtain ⟨b,hb⟩ := hpodd
      omega
    omega

private theorem prime_power_period_components {p q e k : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q^k ∣ matrixPeriod (p^(e+1))) : q^k < p^(e+1) := by
  have hd' := hd.trans ((matrixPeriod_pow_dvd p e).trans
    (Nat.mul_dvd_mul_left (p^e) (prime_matrixPeriod_dvd_sub hp hp5)))
  by_cases he : q = p
  · subst q
    have hn : ¬p ∣ p^2-1 := by
      rw [sub_sq_factor p hp.one_lt.le,hp.dvd_mul,not_or]
      exact ⟨prime_not_dvd_sub_one hp,prime_not_dvd_add_one hp⟩
    have h := pow_dvd_mul_of_not_dvd hp hn (by simpa only [mul_comm (p^2-1)] using hd')
    exact (Nat.le_of_dvd (pow_pos hp.pos _) h).trans_lt (Nat.pow_lt_pow_right hp.one_lt (by omega))
  · have hn : ¬q ∣ p^e := fun h => he (by
      rcases (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) with h' | h'
      · exact (hq.ne_one h').elim
      · exact h')
    have h := other_prime_power_lt hp (by omega) hq hq2 (pow_dvd_mul_of_not_dvd hq hn hd')
    exact h.trans_le (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e+1 by omega))

private theorem enters_large_prime_pow {p e : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (ih : ∀ d < p^(e+1), 0 < d → Enters d) :
    Enters (p^(e+1)) := by
  apply Enters.of_period
  let n := matrixPeriod (p^(e+1))
  have hn : 0 < n := matrixPeriod_pos (pow_pos hp.pos _)
  apply enters_of_prime_powers hn.ne'
  intro q hq
  have hprime := (Nat.mem_primeFactors.mp hq).1
  let k := n.factorization q
  have hqd : q^k ∣ n := Nat.ordProj_dvd n q
  change Enters (q^k)
  by_cases hq2 : q = 2
  · rw [hq2]
    exact two_pow_enters k
  exact ih _ (prime_power_period_components hp hp5 hprime hq2 hqd) (pow_pos hprime.pos _)

theorem enters_every (d : ℕ) (hd : 0 < d) : Enters d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    apply enters_of_prime_powers hd.ne'
    intro p hp
    have hprime := (Nat.mem_primeFactors.mp hp).1
    let a := d.factorization p
    change Enters (p^a)
    have hpa : p^a ∣ d := Nat.ordProj_dvd d p
    rcases (Nat.le_of_dvd hd hpa).lt_or_eq with hlt | heq
    · exact ih (p^a) hlt (pow_pos hprime.pos _)
    · by_cases h2 : p=2
      · rw [h2]
        exact two_pow_enters a
      by_cases h3 : p=3
      · rw [h3]
        exact three_pow_enters a
      by_cases h5 : p=5
      · rw [h5]
        exact five_pow_enters a
      have hp5 : 5 < p := by
        have := hprime.two_le
        have h4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hprime)
        omega
      by_cases ha : a=0
      · rw [ha,pow_zero]
        exact small_enters (by decide)
      obtain ⟨c,hc⟩ : ∃ c : ℕ, a=c+1 := ⟨a-1,by omega⟩
      rw [hc] at heq ⊢
      apply enters_large_prime_pow hprime hp5
      intro r hr hr0
      exact ih r (heq ▸ hr) hr0


end A395523

namespace A395523

open Function OMA.S_oeis_a395523

private theorem five_dvd_matrixPeriod_five : 5 ∣ matrixPeriod 5 := by
  let r := matrixPeriod 5
  have hp : r ∣ 20 := (matrixPeriod_pair 5 20).mpr (by decide)
  have hpos : 0 < r := matrixPeriod_pos (by decide)
  have hle : r ≤ 20 := Nat.le_of_dvd (by decide) hp
  have hp' := (matrixPeriod_pair 5 r).mp (dvd_refl r)
  change 5 ∣ r
  interval_cases r <;> first | decide | contradiction

private theorem five_dvd_iterate {d : ℕ} (h : 5∣d) (j : ℕ) :
    5 ∣ matrixPeriod^[j] d := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply']
    exact five_dvd_matrixPeriod_five.trans (matrixPeriod_mono ih)

theorem fiveFree_of_terminal {d k : ℕ} (h : matrixPeriod^[k] d ∣ 24) : FiveFree d := by
  intro j hj
  rcases le_total j k with hle | hle
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm j r,iterate_add_apply] at h
    exact (by decide : ¬ 5∣24) ((five_dvd_iterate hj r).trans h)
  · have hh := bound_after hle (e := 0) (by simpa using h)
    exact (by decide : ¬ 5∣24) (hj.trans (by simpa using hh))

private theorem sharpen_terminal {d s : ℕ} (hd : 0 < d) (h : d ∣ 24*5^s) :
    d ∣ 24*5^d.factorization 5 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases h5 : p = 5
  · subst p
    have hk := (Nat.prime_five.pow_dvd_iff_le_factorization hd.ne').mp hpk
    exact (pow_dvd_pow 5 hk).trans (dvd_mul_left _ _)
  · have hc : Nat.Coprime (p^k) (5^s) :=
      ((Nat.coprime_primes hp Nat.prime_five).mpr h5).pow _ _
    have h' : p^k ∣ 24 := hc.dvd_of_dvd_mul_right (hpk.trans h)
    exact h'.trans (dvd_mul_right _ _)

private theorem orbit13_diff_not_dvd {d : ℕ} (hd : ¬d∣4) (hf : FiveFree d) (m : ℕ) :
    ¬ d ∣ orbit13 (m+1) - orbit13 m := by
  intro hD
  apply hd
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  cases k with
  | zero => simp
  | succ k =>
    have hpd : p∣d := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
    have ha := orbit13_mod m
    have hb := orbit13_mod (m+1)
    have hle := orbit13_le_succ m
    have h3 : ¬ 3∣orbit13 (m+1) - orbit13 m := by
      by_cases hm : m%2=0
      · rw [if_pos hm] at ha
        rw [if_neg (by omega)] at hb
        omega
      · rw [if_neg hm] at ha
        rw [if_pos (by omega)] at hb
        omega
    have h8 : ¬ 8∣orbit13 (m+1) - orbit13 m := by
      by_cases hm : m%2=0
      · rw [if_pos hm] at ha
        rw [if_neg (by omega)] at hb
        omega
      · rw [if_neg hm] at ha
        rw [if_pos (by omega)] at hb
        omega
    have hp2 : p=2 := by
      by_contra! hn
      have hn3 : p ≠ 3 := fun he => h3 (he ▸ hpd.trans hD)
      have hp3 : 3 < p := by have := hp.two_le; omega
      exact (orbit13_separates m p hp hp3 (hf.of_dvd hpd)).1 (hpd.trans hD)
    subst p
    have hk : k+1 ≤ 2 := by
      by_contra! hn
      exact h8 ((pow_dvd_pow 2 (show 3 ≤ k+1 by omega)).trans (hpk.trans hD))
    exact pow_dvd_pow 2 hk

theorem not_eventualPeriod_one {d : ℕ} (hd : ¬d∣4) (hf : FiveFree d) :
    ¬ eventualPeriod d 1 := by
  intro h
  obtain ⟨N,hN⟩ := eventually_nat_orbit_mod (x := 13) h
  have hmod : orbit13 (N+1) ≡ orbit13 N [MOD d] := hN N le_rfl
  exact orbit13_diff_not_dvd hd hf N hmod.symm.dvd'

theorem leastPeriod_two_terminal {d k : ℕ} (hd : ¬d∣4)
    (h : matrixPeriod^[k] d ∣ 24) : leastPeriod d 2 := by
  refine ⟨by decide, eventualPeriod_from_iterate_matrixPeriod k (eventualPeriod_mono h eventualPeriod_24), ?_⟩
  intro s hs hE
  by_contra! hlt
  have hs' : s = 1 := by omega
  exact not_eventualPeriod_one hd (fiveFree_of_terminal h) (hs' ▸ hE)

private theorem matrixPeriod_not_dvd_four {d : ℕ} (hd : 1 < d) :
    ¬ matrixPeriod d ∣ 4 := by
  intro h
  obtain ⟨ha,hb⟩ := (matrixPeriod_pair d 4).mp h
  have h3 : d∣3 := Nat.modEq_zero_iff_dvd.mp ha
  have h4 : d∣4 := hb.symm.dvd'
  have h1 : d∣1 := Nat.dvd_gcd h3 h4
  exact hd.ne' (Nat.dvd_one.mp h1)

private theorem modulus_not_dvd_four {d : ℕ} (hd : 1 < d) (h2 : d ≠ 2) (h4 : d ≠ 4) :
    ¬ d∣4 := by
  intro h
  have hle : d ≤ 4 := Nat.le_of_dvd (by decide) h
  interval_cases d
  · exact h2 rfl
  · exact (by decide : ¬ 3∣4) h
  · exact h4 rfl

private theorem leastPeriod_one : leastPeriod 1 1 := by
  refine ⟨by decide,⟨0,fun _ _ _ => ?_⟩,fun u hu _ => hu⟩
  simp [Int.ModEq]

theorem conjectureOne_proved : conjectureOne := by
  intro d hd h2 h4
  rw [pisano_eq_matrixPeriod hd]
  by_cases h1 : d=1
  · rw [h1,matrixPeriod_one]
    exact ⟨1,leastPeriod_one,leastPeriod_one⟩
  have hd1 : 1 < d := by omega
  obtain ⟨k,s,hks⟩ := enters_every d hd
  let z := matrixPeriod^[k+1] d
  have hz : 0 < z := iterate_period_pos (k+1) hd
  have hZ : z = matrixPeriod^[k] (matrixPeriod d) := iterate_succ_apply _ _ _
  have hzB : z ∣ 24*5^s := bound_after (by omega : k ≤ k+1) hks
  have hzU := sharpen_terminal hz hzB
  have hzL : 5^z.factorization 5 ∣ z := Nat.ordProj_dvd z 5
  cases he : z.factorization 5 with
  | zero =>
    rw [he,pow_zero,mul_one] at hzU
    exact ⟨2, leastPeriod_two_terminal (modulus_not_dvd_four hd1 h2 h4) hzU,
      leastPeriod_two_terminal (matrixPeriod_not_dvd_four hd1) (hZ ▸ hzU)⟩
  | succ e =>
    rw [he] at hzU hzL
    exact ⟨4*5^e, leastPeriod_five_terminal hd hzU hzL,
      leastPeriod_five_terminal (matrixPeriod_pos hd) (hZ ▸ hzU) (hZ ▸ hzL)⟩


end A395523

theorem OMA.solution : OMA.R_oeis_a395523_R1.H1 :=
  A395523.conjectureOne_proved
