import OMAStatements.S_mo_415268
import Mathlib

/-!
The weighted scaling has degree 12. After removing twelfth powers, choose
a fiber v² = u³ + A with A = n − x⁴. A square or cube A gives a boundary
representation. On an infinite fiber we use a point in the band 0 < u³ < 8A:
its tangent gives a rational point with negative first coordinate.
-/

namespace OMA.R_mo_415268_R1

/-- Arithmetic specialization for the remaining twelfth-power-free integers. -/
def H1 : Prop := ∀ n : ℕ, 128 < n → (∀ d : ℕ, 1 < d → ¬ d^12 ∣ n) →
  ∃ x : ℚ, 0 ≤ x ∧
    let A := (n : ℚ) - x^4
    0 ≤ A ∧ (IsSquare A ∨ (∃ t : ℚ, 0 ≤ t ∧ A = t^3) ∨
      {P : ℚ × ℚ | P.2^2 = P.1^3 + A}.Infinite)

/-- Real localization on an infinite rational Mordell fiber. -/
def H2 : Prop := ∀ A : ℚ, 0 < A → {P : ℚ × ℚ | P.2^2 = P.1^3 + A}.Infinite →
  ∃ u v : ℚ, v^2 = u^3 + A ∧ 0 < u ∧ u^3 < 8*A

lemma tangent {A u v : ℚ} (hA : 0 < A) (curve : v^2 = u^3 + A)
    (hu : 0 < u) (band : u^3 < 8*A) :
    ∃ y z : ℚ, 0 ≤ y ∧ 0 ≤ z ∧ A = y^3 + z^2 := by
  have hv : v ≠ 0 := by
    intro h
    rw [h] at curve
    have : 0 < u^3 + A := by positivity
    linarith
  let m := 3*u^2 / (2*v)
  let X := m^2 - 2*u
  let Y := m*(u-X) - v
  have slope : 2*v*m = 3*u^2 := by dsimp [m]; field_simp
  have doubled : Y^2 = X^3 + A := by
    dsimp [Y,X]
    linear_combination curve - (u-(m^2-2*u))*slope
  have coord : 4*v^2*X = u*(u^3-8*A) := by
    calc
      _ = (2*v*m)^2 - 8*u*v^2 := by dsimp [X]; ring
      _ = _ := by rw [slope, curve]; ring
  have prodneg : 4*v^2*X < 0 := coord ▸ mul_neg_of_pos_of_neg hu (sub_neg.mpr band)
  have neg : X < 0 := by
    by_contra! nonneg
    exact (not_lt_of_ge (mul_nonneg (by positivity) nonneg)) prodneg
  refine ⟨-X, |Y|, by linarith, abs_nonneg _, ?_⟩
  rw [sq_abs]
  linear_combination -doubled

lemma weighted {r : ℚ} (t : ℚ) (ht : 0 ≤ t)
    (rep : ∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ r = x^4+y^3+z^2) :
    ∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ t^12*r = x^4+y^3+z^2 := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := rep
  exact ⟨t^3*x, t^4*y, t^6*z, by positivity, by positivity, by positivity, by rw [he]; ring⟩

/-- The rows contain a multiplier and three integer numerators. -/
lemma small (n : ℕ) (hn : n ≤ 128) :
    ∃ d x y z : ℕ, 0 < d ∧ d^12*n = x^4+y^3+z^2 := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,0,0,0), (1,0,0,1), (1,0,1,1), (1,1,1,1), (1,0,0,2), (1,0,1,2),
    (1,1,1,2), (2,2,15,159), (1,0,2,0), (1,0,0,3), (1,0,1,3), (1,1,1,3),
    (1,0,2,2), (1,1,2,2), (2,4,24,208), (3,0,99,2646), (1,0,0,4), (1,0,1,4),
    (1,1,1,4), (2,12,24,208), (1,2,0,2), (1,2,1,2), (3,58,61,385), (2,12,31,209),
    (1,0,2,4), (1,0,0,5), (1,0,1,5), (1,0,3,0), (1,0,3,1), (1,1,3,1),
    (3,4,205,2707), (1,0,3,2), (1,1,3,2), (1,0,2,5), (1,1,2,5), (2,0,31,337),
    (1,0,0,6), (1,0,1,6), (1,1,1,6), (2,12,44,232), (1,2,2,4), (1,2,0,5),
    (1,2,1,5), (1,0,3,4), (1,0,2,6), (1,1,2,6), (2,0,28,408), (1,2,3,2),
    (2,2,7,443), (1,0,0,7), (1,0,1,7), (1,1,1,7), (1,0,3,5), (1,1,3,5),
    (2,0,60,72), (2,8,60,72), (2,0,55,251), (1,0,2,7), (1,1,2,7), (1,2,3,4),
    (1,2,2,6), (2,0,60,184), (2,8,60,184), (1,0,3,6), (1,0,0,8), (1,0,1,8),
    (1,1,1,8), (2,20,47,103), (1,0,4,2), (1,1,4,2), (2,16,60,72), (3,13,229,5069),
    (1,0,2,8), (1,0,4,3), (1,1,4,3), (4,122,1007,3951), (1,0,3,7), (1,1,3,7),
    (2,6,47,463), (1,2,3,6), (1,0,4,4), (1,0,0,9), (1,0,1,9), (1,1,1,9),
    (1,2,4,2), (1,3,0,2), (1,3,1,2), (2,9,35,554), (1,2,2,8), (1,0,2,9),
    (1,1,2,9), (1,0,3,8), (1,1,3,8), (1,3,2,2), (2,12,24,592), (2,9,67,286),
    (1,2,4,4), (1,2,0,9), (1,2,1,9), (2,8,28,616), (1,0,0,10), (1,0,1,10),
    (1,1,1,10), (2,4,12,648), (2,17,63,304), (1,2,2,9), (1,3,0,5), (1,2,3,8),
    (1,0,2,10), (1,1,2,10), (3,44,29,7395), (2,4,56,528), (1,3,3,2), (1,0,4,7),
    (1,1,4,7), (2,7,47,604), (1,2,0,10), (1,2,1,10), (1,3,1,6), (2,4,24,688),
    (2,7,67,434), (1,0,0,11), (1,0,1,11), (1,1,1,11), (1,2,2,10), (1,0,5,0),
    (1,0,5,1), (1,0,3,10), (1,0,4,8)
    ]
  let good := fun k : ℕ =>
    let (d,x,y,z) := rows[k]!
    decide (0 < d ∧ d^12*k = x^4+y^3+z^2)
  have table : (List.range 129).all good = true := by decide +kernel
  have pass := List.all_eq_true.mp table n (List.mem_range.mpr (by omega))
  let row := rows[n]!
  exact ⟨row.1,row.2.1,row.2.2.1,row.2.2.2, by
    simpa only [good, row, decide_eq_true_eq] using pass⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_415268.main := by
  intro fibers localize
  let Rep := fun r : ℚ => ∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ r = x^4+y^3+z^2
  have integers (n : ℕ) : Rep n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases little : n ≤ 128
      · obtain ⟨d,x,y,z,hd,e⟩ := small n little
        have base : Rep ((d:ℚ)^12*n) :=
          ⟨x,y,z,by positivity,by positivity,by positivity,by exact_mod_cast e⟩
        have sol := weighted (r:=(d:ℚ)^12*n) (d:ℚ)⁻¹ (by positivity) base
        have hd' : (d:ℚ) ≠ 0 := by positivity
        simpa [Rep, inv_pow, ← mul_assoc, hd'] using sol
      by_cases prim : ∀ d : ℕ, 1 < d → ¬ d^12 ∣ n
      · obtain ⟨x,hx,hA,alternatives⟩ := fibers n (by omega) prim
        let A := (n:ℚ) - x^4
        change 0 ≤ A at hA
        have finish {y z : ℚ} (hy : 0 ≤ y) (hz : 0 ≤ z) (e : A = y^3+z^2) : Rep n := by
          exact ⟨x,y,z,hx,hy,hz,by dsimp [A] at e; linarith⟩
        rcases alternatives with ⟨w,hw⟩ | ⟨w,hw,eq⟩ | inf
        · apply finish (y:=0) (z:=|w|) (by norm_num) (abs_nonneg _)
          simpa [sq_abs, pow_two, A] using hw
        · apply finish (y:=w) (z:=0) hw (by norm_num)
          simpa [A] using eq
        · by_cases zero : A = 0
          · exact finish (y:=0) (z:=0) (by norm_num) (by norm_num) (by simpa using zero)
          obtain ⟨u,v,curve,hu,band⟩ := localize A (lt_of_le_of_ne hA (Ne.symm zero)) inf
          obtain ⟨y,z,hy,hz,he⟩ := tangent (lt_of_le_of_ne hA (Ne.symm zero)) curve hu band
          exact finish hy hz he
      · push Not at prim
        obtain ⟨d,hd,k,hk⟩ := prim
        have big : 1 < d^12 := Nat.one_lt_pow (by decide) hd
        have kp : 0 < k := by by_contra! h; simp_all
        have lt : k < n := by rw [hk]; nlinarith
        have sol := weighted (r:=(k:ℚ)) (d:ℚ) (by positivity) (ih k lt)
        simpa only [Rep, hk, Nat.cast_mul, Nat.cast_pow] using sol
  intro r hr
  have sign : (r.num.natAbs : ℚ) = r.num := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr))
    simpa only [Int.cast_natCast] using h
  let N := r.num.natAbs * r.den^11
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have e : (r.den : ℚ)⁻¹^12 * N = r := by
    calc
      _ = (r.num : ℚ) / r.den := by
        dsimp [N]
        push_cast
        rw [sign]
        field_simp
      _ = r := r.num_div_den
  simpa only [e] using weighted (r:=(N:ℚ)) (r.den:ℚ)⁻¹ (by positivity) (integers N)

end OMA.R_mo_415268_R1
