import OMAStatements.S_aist_plane_six_colourings_second_distance

/-!
# Proof of aist-plane-six-colourings-second-distance

We prove that `[354/1000, 657/1000] ⊆ D`, where `D` is the set of distances `d > 0` for which
the Euclidean plane admits a 6-coloring avoiding monochromatic unit-distance pairs in colors `0..4`
and monochromatic distance-`d` pairs in color `5` (`sixth`).

Following Mundinger, Pokutta, Spiegel, and Zimmer (2024), we cover `[354/1000, 657/1000]` using
two lattice-periodic convex-polygon 6-colorings over `ℚ(√3)`:
1. On `[418/1000, 657/1000]`, a fixed 8-polygon tiling over the lattice `ℤ (2, 0) + ℤ (1, √3)`
   with ray tie-breaking along `u = (21/10, √3/10)`. Every tile of colors `0..4` has diameter `≤ 1`
   and inter-tile separation `≥ 1` (with strict ray separation on tight boundary pairs), while
   every tile of color `5` has diameter `< 418/1000` and inter-tile separation `> 657/1000`.
2. On `[354/1000, 418/1000]`, a 9-polygon tiling whose vertices vary affine-linearly in
   `t = (d - 354/1000) / (64/1000) ∈ [0, 1]` over the hexagonal lattice `ℤ eA(t) + ℤ eB(t)`.
   A small rational perturbation gives strict diameter `< 1` (`< d` for color `5`) and strict
   inter-tile separation `> 1` (`> d` for color `5`) across all `t ∈ [0, 1]`.

All geometric inclusions (via triangle binary-space-partition trees with 2-constraint Farkas
certificates), diameter bounds, and separating hyperplanes are certified in exact arithmetic over
`ℚ(√3)` and `ℚ(√3)[t]` by kernel reduction (`decide`).
-/

namespace OMA.P_aist_plane_six_colourings_second_distance

open OMA.S_aist_plane_six_colourings_second_distance

/-! ### Part 1: Exact arithmetic over ℚ(√3) and ℚ(√3)[t] -/

private structure Q3 where
  a : Int
  b : Int
  dPred : Nat
  deriving DecidableEq, Inhabited

private def q0 : Q3 := Q3.mk 0 0 0
private def q1 : Q3 := Q3.mk 1 0 0

private def Q3.neg (x : Q3) : Q3 := Q3.mk (-x.a) (-x.b) x.dPred

private def Q3.add (x y : Q3) : Q3 :=
  if x.dPred == y.dPred then Q3.mk (x.a + y.a) (x.b + y.b) x.dPred
  else
    let dx : Int := (x.dPred + 1 : Nat)
    let dy : Int := (y.dPred + 1 : Nat)
    Q3.mk (x.a * dy + y.a * dx) (x.b * dy + y.b * dx) (x.dPred * y.dPred + x.dPred + y.dPred)

private def Q3.sub (x y : Q3) : Q3 := Q3.add x (Q3.neg y)

private def Q3.mul (x y : Q3) : Q3 :=
  Q3.mk (x.a * y.a + 3 * x.b * y.b) (x.a * y.b + x.b * y.a)
    (x.dPred * y.dPred + x.dPred + y.dPred)

private def Q3.isZero (x : Q3) : Bool := x.a == 0 && x.b == 0

private def Q3.eq (x y : Q3) : Bool :=
  let dx : Int := (x.dPred + 1 : Nat)
  let dy : Int := (y.dPred + 1 : Nat)
  x.a * dy == y.a * dx && x.b * dy == y.b * dx

private def Q3.isNonneg (x : Q3) : Bool :=
  if 0 ≤ x.a then (0 ≤ x.b || x.b * x.b * 3 ≤ x.a * x.a)
  else (0 ≤ x.b && x.a * x.a ≤ x.b * x.b * 3)

private def Q3.isPos (x : Q3) : Bool :=
  if 0 < x.a then (0 ≤ x.b || x.b * x.b * 3 < x.a * x.a)
  else if x.a == 0 then 0 < x.b
  else (0 < x.b && x.a * x.a < x.b * x.b * 3)

private noncomputable def Q3.toReal (x : Q3) : ℝ :=
  ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3) / ((x.dPred + 1 : Nat) : ℝ)

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma Q3.den_pos (x : Q3) : (0 : ℝ) < ((x.dPred + 1 : Nat) : ℝ) := by positivity

private lemma Q3.toReal_q0 : q0.toReal = 0 := by simp [q0, Q3.toReal]
private lemma Q3.toReal_q1 : q1.toReal = 1 := by simp [q1, Q3.toReal]

private lemma Q3.toReal_neg (x : Q3) : (Q3.neg x).toReal = -x.toReal := by
  simp only [Q3.neg, Q3.toReal, Int.cast_neg]
  ring

private lemma Q3.toReal_add (x y : Q3) : (Q3.add x y).toReal = x.toReal + y.toReal := by
  unfold Q3.add
  split_ifs with h
  · have hd : x.dPred = y.dPred := by simpa using h
    simp only [Q3.toReal, hd, Int.cast_add]
    ring
  · have hx : ((x.dPred + 1 : Nat) : ℝ) ≠ 0 := (Q3.den_pos x).ne'
    have hy : ((y.dPred + 1 : Nat) : ℝ) ≠ 0 := (Q3.den_pos y).ne'
    have hmul : ((x.dPred * y.dPred + x.dPred + y.dPred + 1 : Nat) : ℝ) =
        ((x.dPred + 1 : Nat) : ℝ) * ((y.dPred + 1 : Nat) : ℝ) := by
      push_cast; ring
    simp only [Q3.toReal, hmul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [hx, hy]
    ring

private lemma Q3.toReal_sub (x y : Q3) : (Q3.sub x y).toReal = x.toReal - y.toReal := by
  rw [Q3.sub, Q3.toReal_add, Q3.toReal_neg, sub_eq_add_neg]

private lemma Q3.toReal_mul (x y : Q3) : (Q3.mul x y).toReal = x.toReal * y.toReal := by
  have hx : ((x.dPred + 1 : Nat) : ℝ) ≠ 0 := (Q3.den_pos x).ne'
  have hy : ((y.dPred + 1 : Nat) : ℝ) ≠ 0 := (Q3.den_pos y).ne'
  have hmul : ((x.dPred * y.dPred + x.dPred + y.dPred + 1 : Nat) : ℝ) =
      ((x.dPred + 1 : Nat) : ℝ) * ((y.dPred + 1 : Nat) : ℝ) := by
    push_cast; ring
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [Q3.mul, Q3.toReal, hmul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  field_simp [hx, hy]
  linear_combination -((x.b : ℝ) * (y.b : ℝ)) * hs3

private lemma Q3.isZero_sound {x : Q3} (h : x.isZero = true) : x.toReal = 0 := by
  simp only [Q3.isZero, Bool.and_eq_true, beq_iff_eq] at h
  simp [Q3.toReal, h.1, h.2]

private lemma Q3.eq_sound {x y : Q3} (h : Q3.eq x y = true) : x.toReal = y.toReal := by
  simp only [Q3.eq, Bool.and_eq_true, beq_iff_eq] at h
  have h1 : (x.a : ℝ) * ((y.dPred + 1 : Nat) : ℝ) = (y.a : ℝ) * ((x.dPred + 1 : Nat) : ℝ) := by
    exact_mod_cast h.1
  have h2 : (x.b : ℝ) * ((y.dPred + 1 : Nat) : ℝ) = (y.b : ℝ) * ((x.dPred + 1 : Nat) : ℝ) := by
    exact_mod_cast h.2
  have hx : ((x.dPred + 1 : Nat) : ℝ) ≠ 0 := (Q3.den_pos x).ne'
  have hy : ((y.dPred + 1 : Nat) : ℝ) ≠ 0 := (Q3.den_pos y).ne'
  simp only [Q3.toReal]
  field_simp [hx, hy]
  linear_combination h1 + Real.sqrt 3 * h2

private lemma Q3.isNonneg_sound {x : Q3} (h : x.isNonneg = true) : 0 ≤ x.toReal := by
  have hd : (0 : ℝ) < ((x.dPred + 1 : Nat) : ℝ) := Q3.den_pos x
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  apply div_nonneg _ hd.le
  unfold Q3.isNonneg at h
  split_ifs at h with ha
  · have ha' : (0 : ℝ) ≤ (x.a : ℝ) := by exact_mod_cast ha
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hb | hsq
    · have hb' : (0 : ℝ) ≤ (x.b : ℝ) := by exact_mod_cast hb
      nlinarith
    · have hsq' : (x.b : ℝ) * (x.b : ℝ) * 3 ≤ (x.a : ℝ) * (x.a : ℝ) := by exact_mod_cast hsq
      nlinarith
  · have ha' : (x.a : ℝ) < 0 := by exact_mod_cast (Int.not_le.mp ha)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hb' : (0 : ℝ) ≤ (x.b : ℝ) := by exact_mod_cast h.1
    have hsq' : (x.a : ℝ) * (x.a : ℝ) ≤ (x.b : ℝ) * (x.b : ℝ) * 3 := by exact_mod_cast h.2
    have h1 : (0 : ℝ) ≤ (x.b : ℝ) * Real.sqrt 3 := mul_nonneg hb' hs3
    have h2 : ((x.b : ℝ) * Real.sqrt 3) ^ 2 = (x.b : ℝ) * (x.b : ℝ) * 3 := by
      rw [mul_pow, hs3sq]; ring
    nlinarith

private lemma Q3.isPos_sound {x : Q3} (h : x.isPos = true) : 0 < x.toReal := by
  have hd : (0 : ℝ) < ((x.dPred + 1 : Nat) : ℝ) := Q3.den_pos x
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  apply div_pos _ hd
  unfold Q3.isPos at h
  split_ifs at h with ha1 ha2
  · have ha' : (0 : ℝ) < (x.a : ℝ) := by exact_mod_cast ha1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hb | hsq
    · have hb' : (0 : ℝ) ≤ (x.b : ℝ) := by exact_mod_cast hb
      nlinarith
    · have hsq' : (x.b : ℝ) * (x.b : ℝ) * 3 < (x.a : ℝ) * (x.a : ℝ) := by exact_mod_cast hsq
      nlinarith
  · have ha' : x.a = 0 := by simpa using ha2
    have hb' : (0 : ℝ) < (x.b : ℝ) := by exact_mod_cast (of_decide_eq_true h)
    rw [ha']; simp only [Int.cast_zero, zero_add]; exact mul_pos hb' hs3
  · have ha' : (x.a : ℝ) < 0 := by
      have hne : x.a ≠ 0 := by simpa using ha2
      have hle : x.a ≤ 0 := Int.not_lt.mp ha1
      exact_mod_cast (lt_of_le_of_ne hle hne)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hb' : (0 : ℝ) < (x.b : ℝ) := by exact_mod_cast h.1
    have hsq' : (x.a : ℝ) * (x.a : ℝ) < (x.b : ℝ) * (x.b : ℝ) * 3 := by exact_mod_cast h.2
    have h1 : (0 : ℝ) < (x.b : ℝ) * Real.sqrt 3 := mul_pos hb' hs3
    have h2 : ((x.b : ℝ) * Real.sqrt 3) ^ 2 = (x.b : ℝ) * (x.b : ℝ) * 3 := by
      rw [mul_pow, hs3sq]; ring
    nlinarith

private lemma Q3.not_isZero_sound {x : Q3} (h : (!x.isZero) = true) : x.toReal ≠ 0 := by
  have h1 : x.isZero = false := by simpa using h
  intro hz
  have hd : ((x.dPred + 1 : Nat) : ℝ) ≠ 0 := (Q3.den_pos x).ne'
  have hnum : (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3 = 0 := by
    simp only [Q3.toReal, div_eq_zero_iff] at hz
    exact hz.resolve_right hd
  by_cases hb : x.b = 0
  · have ha : x.a = 0 := by
      have : (x.a : ℝ) = 0 := by simpa [hb] using hnum
      exact_mod_cast this
    simp [Q3.isZero, ha, hb] at h1
  · have hnsq : ¬IsSquare (3 : Nat) := by
      rintro ⟨k, hk⟩
      have : k ≤ 2 := by nlinarith
      interval_cases k <;> omega
    have hirr : Irrational (Real.sqrt 3) :=
      irrational_sqrt_ofNat_iff.mpr hnsq
    have hq : Real.sqrt 3 = ((-x.a : ℚ) / (x.b : ℚ) : ℚ) := by
      push_cast
      have hb' : (x.b : ℝ) ≠ 0 := by exact_mod_cast hb
      field_simp [hb']
      linarith
    exact hirr ⟨(-x.a : ℚ) / (x.b : ℚ), hq.symm⟩

private abbrev Q3Poly := List Q3

private noncomputable def Q3Poly.eval : Q3Poly → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => c.toReal + t * Q3Poly.eval cs t

private def Q3Poly.trim : Q3Poly → Q3Poly
  | [] => []
  | [x] => [x]
  | x :: xs => match Q3Poly.trim xs with
    | [] => [x]
    | [y] => if y.isZero then [x] else [x, y]
    | ys => x :: ys

private def Q3Poly.add : Q3Poly → Q3Poly → Q3Poly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Q3.add x y :: Q3Poly.add xs ys

private def Q3Poly.neg (a : Q3Poly) : Q3Poly := a.map Q3.neg

private def Q3Poly.sub (a b : Q3Poly) : Q3Poly := Q3Poly.add a (Q3Poly.neg b)

private def Q3Poly.scale (c : Q3) (a : Q3Poly) : Q3Poly := a.map (Q3.mul c)

private def Q3Poly.mul : Q3Poly → Q3Poly → Q3Poly
  | [], _ => []
  | x :: xs, ys => Q3Poly.add (Q3Poly.scale x ys) (q0 :: Q3Poly.mul xs ys)

private def Q3Poly.eqPoly (a b : Q3Poly) : Bool := (Q3Poly.sub a b).all Q3.isZero

private lemma Q3Poly.eval_add (a b : Q3Poly) (t : ℝ) :
    (Q3Poly.add a b).eval t = a.eval t + b.eval t := by
  induction a generalizing b with
  | nil => simp [Q3Poly.add, Q3Poly.eval]
  | cons x xs ih =>
    cases b with
    | nil => simp [Q3Poly.add, Q3Poly.eval]
    | cons y ys =>
      simp only [Q3Poly.add, Q3Poly.eval, Q3.toReal_add, ih]
      ring

private lemma Q3Poly.eval_neg (a : Q3Poly) (t : ℝ) :
    (Q3Poly.neg a).eval t = -a.eval t := by
  induction a with
  | nil => simp [Q3Poly.neg, Q3Poly.eval]
  | cons x xs ih =>
    simp only [Q3Poly.neg, List.map_cons, Q3Poly.eval, Q3.toReal_neg]
    have ih' : Q3Poly.eval (Q3Poly.neg xs) t = -Q3Poly.eval xs t := ih
    rw [Q3Poly.neg] at ih'
    rw [ih']; ring

private lemma Q3Poly.eval_sub (a b : Q3Poly) (t : ℝ) :
    (Q3Poly.sub a b).eval t = a.eval t - b.eval t := by
  rw [Q3Poly.sub, Q3Poly.eval_add, Q3Poly.eval_neg, sub_eq_add_neg]

private lemma Q3Poly.eval_scale (c : Q3) (a : Q3Poly) (t : ℝ) :
    (Q3Poly.scale c a).eval t = c.toReal * a.eval t := by
  induction a with
  | nil => simp [Q3Poly.scale, Q3Poly.eval]
  | cons x xs ih =>
    simp only [Q3Poly.scale, List.map_cons, Q3Poly.eval, Q3.toReal_mul]
    have ih' : Q3Poly.eval (Q3Poly.scale c xs) t = c.toReal * Q3Poly.eval xs t := ih
    rw [Q3Poly.scale] at ih'
    rw [ih']; ring

private lemma Q3Poly.eval_mul (a b : Q3Poly) (t : ℝ) :
    (Q3Poly.mul a b).eval t = a.eval t * b.eval t := by
  induction a with
  | nil => simp [Q3Poly.mul, Q3Poly.eval]
  | cons x xs ih =>
    simp only [Q3Poly.mul, Q3Poly.eval_add, Q3Poly.eval_scale, Q3Poly.eval, Q3.toReal_q0, ih]
    ring

private lemma Q3Poly.eval_trim (a : Q3Poly) (t : ℝ) :
    (Q3Poly.trim a).eval t = a.eval t := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [Q3Poly.trim]
      generalize htr : Q3Poly.trim (y :: ys) = r at ih ⊢
      cases r with
      | nil =>
        simp only [Q3Poly.eval] at ih ⊢
        rw [← ih]
      | cons z zs =>
        cases zs with
        | nil =>
          dsimp only
          split_ifs with hz
          · have hz0 : z.toReal = 0 := Q3.isZero_sound hz
            simp only [Q3Poly.eval, hz0, mul_zero, add_zero] at ih ⊢
            rw [← ih]; ring
          · simp only [Q3Poly.eval] at ih ⊢
            rw [← ih]
        | cons w ws =>
          simp only [Q3Poly.eval] at ih ⊢
          rw [← ih]

private lemma Q3Poly.all_isZero_eval {a : Q3Poly} (h : a.all Q3.isZero = true) (t : ℝ) :
    a.eval t = 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [Q3Poly.eval, Q3.isZero_sound h.1, ih h.2]

private lemma Q3Poly.eqPoly_sound {a b : Q3Poly} (h : Q3Poly.eqPoly a b = true) (t : ℝ) :
    a.eval t = b.eval t := by
  have h0 : (Q3Poly.sub a b).eval t = 0 := Q3Poly.all_isZero_eval h t
  rw [Q3Poly.eval_sub] at h0
  linarith

private def quadPos (p : Q3Poly) : Bool :=
  let c0 := p.getD 0 q0
  let c1 := p.getD 1 q0
  let c2 := p.getD 2 q0
  let A := c0
  let B := Q3.add (Q3.add c0 c0) c1
  let C := Q3.add (Q3.add c0 c1) c2
  p.length ≤ 3 && A.isPos && C.isPos &&
    (B.isNonneg || (Q3.sub (Q3.mul (Q3.mul (Q3.mk 4 0 0) A) C) (Q3.mul B B)).isPos)

private lemma Q3Poly.eval_len_le_two {lp : Q3Poly} (hlen : lp.length ≤ 2) (t : ℝ) :
    lp.eval t = (lp.getD 0 q0).toReal + (lp.getD 1 q0).toReal * t := by
  match lp with
  | [] => simp [Q3Poly.eval, Q3.toReal_q0]
  | [_] => simp [Q3Poly.eval, Q3.toReal_q0]
  | [_, _] => simp [Q3Poly.eval]; ring
  | _ :: _ :: _ :: _ => simp at hlen

private lemma quadPos_sound {p : Q3Poly} (h : quadPos p = true) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < p.eval t := by
  simp only [quadPos, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨hlen, hA⟩, hC⟩, hB⟩
  have hA' : 0 < (p.getD 0 q0).toReal := Q3.isPos_sound hA
  have hC' : 0 < (p.getD 0 q0).toReal + (p.getD 1 q0).toReal + (p.getD 2 q0).toReal := by
    have := Q3.isPos_sound hC
    simpa [Q3.toReal_add] using this
  have hpeq : p.eval t = (p.getD 0 q0).toReal + (p.getD 1 q0).toReal * t +
      (p.getD 2 q0).toReal * t ^ 2 := by
    match p with
    | [] => simp [Q3Poly.eval, Q3.toReal_q0]
    | [c0] => simp [Q3Poly.eval, Q3.toReal_q0]
    | [c0, c1] => simp [Q3Poly.eval, Q3.toReal_q0]; ring
    | [c0, c1, c2] => simp [Q3Poly.eval]; ring
    | _ :: _ :: _ :: _ :: _ => simp at hlen; omega
  set c0 := (p.getD 0 q0).toReal
  set c1 := (p.getD 1 q0).toReal
  set c2 := (p.getD 2 q0).toReal
  set A := c0
  set B := c0 + c0 + c1
  set C := c0 + c1 + c2
  set u := t
  set v := 1 - t
  have huv : p.eval t = A * v ^ 2 + B * u * v + C * u ^ 2 := by
    rw [hpeq]; dsimp [A, B, C, u, v]; ring
  rw [huv]
  rcases hB with hBnn | hdisc
  · have hB' : 0 ≤ B := by
      have := Q3.isNonneg_sound hBnn
      simpa [B, c0, c1, Q3.toReal_add] using this
    by_cases hu : u = 0
    · have hv : v = 1 := by dsimp [u, v] at hu ⊢; linarith
      rw [hu, hv]; nlinarith
    · have hu_pos : 0 < u := lt_of_le_of_ne ht0 (Ne.symm hu)
      have hv_nn : 0 ≤ v := by dsimp [v]; linarith
      nlinarith [mul_nonneg hA'.le (sq_nonneg v), mul_nonneg (mul_nonneg hB' hu_pos.le) hv_nn,
        mul_pos hC' (mul_pos hu_pos hu_pos)]
  · have hd' : 0 < 4 * A * C - B * B := by
      have := Q3.isPos_sound hdisc
      simp only [Q3.toReal_sub, Q3.toReal_mul, Q3.toReal_add] at this
      have h4 : (Q3.mk 4 0 0).toReal = 4 := by simp [Q3.toReal]
      rw [h4] at this
      simpa [A, B, C, c0, c1, c2] using this
    have h4id : 4 * A * (A * v ^ 2 + B * u * v + C * u ^ 2) =
        (2 * A * v + B * u) ^ 2 + (4 * A * C - B * B) * u ^ 2 := by ring
    by_cases hu : u = 0
    · have hv : v = 1 := by dsimp [u, v] at hu ⊢; linarith
      rw [hu, hv]; nlinarith
    · have hu_pos : 0 < u := lt_of_le_of_ne ht0 (Ne.symm hu)
      nlinarith [sq_nonneg (2 * A * v + B * u), mul_pos hd' (mul_pos hu_pos hu_pos)]

private def homAdd : List Q3 → List Q3 → List Q3
  | x :: xs, y :: ys => Q3.add x y :: homAdd xs ys
  | xs, ys => xs ++ ys

private def homElev (h : List Q3) : List Q3 := homAdd (q0 :: h) (h ++ [q0])

private def homElevN : Nat → List Q3 → List Q3
  | 0, h => h
  | k + 1, h => homElevN k (homElev h)

private def homMulLin (a0 a1 : Q3) (h : List Q3) : List Q3 :=
  homAdd (h.map (Q3.mul a0) ++ [q0]) (q0 :: h.map (Q3.mul a1))

private def evalHomSub (p : Q3Poly) (k N : Nat) : List Q3 :=
  match p.reverse with
  | [] => [q0]
  | c :: cs =>
    let a0 : Q3 := Q3.mk (k : Int) 0 (N - 1)
    let a1 : Q3 := Q3.mk ((k + 1 : Nat) : Int) 0 (N - 1)
    cs.foldl (fun acc ci =>
      let m := homMulLin a0 a1 acc
      homAdd (homElevN (m.length - 1) [ci]) m) [c]

private def Q3Poly.homPos (N : Nat) (p : Q3Poly) : Bool :=
  0 < N &&
  let pt := Q3Poly.trim p
  match pt with
  | [] => false
  | [c] => c.isPos
  | _ => (List.range N).all fun k => (evalHomSub pt k N).all Q3.isPos

private def Q3Poly.homNonneg (N : Nat) (p : Q3Poly) : Bool :=
  0 < N &&
  let pt := Q3Poly.trim p
  match pt with
  | [] => true
  | [c] => c.isNonneg
  | _ => (List.range N).all fun k => (evalHomSub pt k N).all Q3.isPos

private noncomputable def evalHom : List Q3 → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, u, v => c.toReal * v ^ cs.length + u * evalHom cs u v

private lemma homAdd_length (h1 h2 : List Q3) (heq : h1.length = h2.length) :
    (homAdd h1 h2).length = h1.length := by
  induction h1 generalizing h2 with
  | nil => cases h2 with | nil => rfl | cons _ _ => simp at heq
  | cons x xs ih =>
    cases h2 with
    | nil => simp at heq
    | cons y ys => simp [homAdd, ih ys (by simpa using heq)]

private lemma evalHom_homAdd (h1 h2 : List Q3) (heq : h1.length = h2.length) (u v : ℝ) :
    evalHom (homAdd h1 h2) u v = evalHom h1 u v + evalHom h2 u v := by
  induction h1 generalizing h2 with
  | nil => cases h2 with | nil => simp [homAdd, evalHom] | cons _ _ => simp at heq
  | cons x xs ih =>
    cases h2 with
    | nil => simp at heq
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using heq
      simp only [homAdd, evalHom, homAdd_length xs ys hl, Q3.toReal_add, ih ys hl, hl]
      ring

private lemma evalHom_append_q0 (h : List Q3) (u v : ℝ) :
    evalHom (h ++ [q0]) u v = v * evalHom h u v := by
  induction h with
  | nil => simp [evalHom, Q3.toReal_q0]
  | cons x xs ih =>
    simp only [List.cons_append, evalHom, List.length_append, List.length_singleton, ih, pow_succ]
    ring

private lemma evalHom_map_mul (c : Q3) (h : List Q3) (u v : ℝ) :
    evalHom (h.map (Q3.mul c)) u v = c.toReal * evalHom h u v := by
  induction h with
  | nil => simp [evalHom]
  | cons x xs ih =>
    simp only [List.map_cons, evalHom, List.length_map, Q3.toReal_mul, ih]
    ring

private lemma homElev_length (h : List Q3) : (homElev h).length = h.length + 1 := by
  unfold homElev
  rw [homAdd_length] <;> simp

private lemma evalHom_homElev (h : List Q3) {u v : ℝ} (huv : u + v = 1) :
    evalHom (homElev h) u v = evalHom h u v := by
  unfold homElev
  rw [evalHom_homAdd (q0 :: h) (h ++ [q0]) (by simp)]
  simp only [evalHom, Q3.toReal_q0, zero_mul, zero_add, evalHom_append_q0]
  calc u * evalHom h u v + v * evalHom h u v = (u + v) * evalHom h u v := by ring
    _ = evalHom h u v := by rw [huv, one_mul]

private lemma homElevN_length (k : Nat) (h : List Q3) :
    (homElevN k h).length = h.length + k := by
  induction k generalizing h with
  | zero => simp [homElevN]
  | succ k ih => simp [homElevN, ih, homElev_length]; omega

private lemma evalHom_homElevN (k : Nat) (h : List Q3) {u v : ℝ} (huv : u + v = 1) :
    evalHom (homElevN k h) u v = evalHom h u v := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih => rw [homElevN, ih, evalHom_homElev _ huv]

private lemma homMulLin_length (a0 a1 : Q3) (h : List Q3) :
    (homMulLin a0 a1 h).length = h.length + 1 := by
  unfold homMulLin
  rw [homAdd_length] <;> simp

private lemma evalHom_homMulLin (a0 a1 : Q3) (h : List Q3) (u v : ℝ) :
    evalHom (homMulLin a0 a1 h) u v = (a0.toReal * v + a1.toReal * u) * evalHom h u v := by
  unfold homMulLin
  rw [evalHom_homAdd (h.map (Q3.mul a0) ++ [q0]) (q0 :: h.map (Q3.mul a1)) (by simp)]
  rw [evalHom_append_q0, evalHom_map_mul]
  simp only [evalHom, Q3.toReal_q0, zero_mul, zero_add, evalHom_map_mul]
  ring

private lemma evalHom_all_pos {h : List Q3} (hne : h ≠ []) (hall : h.all Q3.isPos = true)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) : 0 < evalHom h u v := by
  induction h with
  | nil => contradiction
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hc : 0 < c.toReal := Q3.isPos_sound hall.1
    cases cs with
    | nil => simp [evalHom, hc]
    | cons d ds =>
      have hsub : 0 < evalHom (d :: ds) u v := ih (by simp) hall.2
      rw [evalHom]
      by_cases hv0 : v = 0
      · have hu1 : u = 1 := by linarith
        rw [hv0, hu1] at hsub ⊢
        simp [hsub]
      · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
        have h1 : 0 < c.toReal * v ^ (d :: ds).length := mul_pos hc (pow_pos hv_pos _)
        have h2 : 0 ≤ u * evalHom (d :: ds) u v := mul_nonneg hu hsub.le
        linarith

private lemma eval_append_singleton (p : Q3Poly) (c : Q3) (x : ℝ) :
    Q3Poly.eval (p ++ [c]) x = Q3Poly.eval p x + c.toReal * x ^ p.length := by
  induction p with
  | nil => simp [Q3Poly.eval]
  | cons a as ih =>
    simp only [List.cons_append, Q3Poly.eval, ih, List.length_cons, pow_succ]
    ring

private lemma eval_foldl_reverse (cs : List Q3) (acc0 : Q3Poly) (x : ℝ) :
    cs.foldl (fun acc ci => ci.toReal + x * acc) (Q3Poly.eval acc0 x) =
      Q3Poly.eval (cs.reverse ++ acc0) x := by
  induction cs generalizing acc0 with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hstep : c.toReal + x * Q3Poly.eval acc0 x = Q3Poly.eval (c :: acc0) x := rfl
    rw [hstep, ih (c :: acc0)]

private lemma evalHom_foldl_step (cs : List Q3) (a0 a1 : Q3) (acc : List Q3)
    (hne : 0 < acc.length) {u v : ℝ} (huv : u + v = 1) :
    let res := cs.foldl (fun acc ci =>
      let m := homMulLin a0 a1 acc
      homAdd (homElevN (m.length - 1) [ci]) m) acc
    0 < res.length ∧
    evalHom res u v =
      cs.foldl (fun a ci => ci.toReal + (a0.toReal * v + a1.toReal * u) * a) (evalHom acc u v) := by
  induction cs generalizing acc with
  | nil => exact ⟨hne, rfl⟩
  | cons c cs ih =>
    simp only [List.foldl_cons]
    let m := homMulLin a0 a1 acc
    have hm_len : m.length = acc.length + 1 := homMulLin_length a0 a1 acc
    have hel_len : (homElevN (m.length - 1) [c]).length = m.length := by
      rw [homElevN_length]; simp [hm_len]; omega
    let acc' := homAdd (homElevN (m.length - 1) [c]) m
    have hacc'_pos : 0 < acc'.length := by
      rw [homAdd_length _ _ hel_len, hel_len, hm_len]; omega
    have hacc'_eval : evalHom acc' u v = c.toReal + (a0.toReal * v + a1.toReal * u) * evalHom acc u v := by
      rw [evalHom_homAdd _ _ hel_len, evalHom_homElevN _ _ huv, evalHom_homMulLin]
      simp [evalHom]
    have hres := ih acc' hacc'_pos
    rw [hacc'_eval] at hres
    exact hres

private lemma Q3Poly.homPos_sound {N : Nat} {p : Q3Poly} (h : p.homPos N = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < p.eval t := by
  rw [← Q3Poly.eval_trim]
  simp only [Q3Poly.homPos, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hN, hbody⟩
  generalize hpt : Q3Poly.trim p = pt at hbody ⊢
  match pt with
  | [] => simp at hbody
  | [c] =>
    simp only [Q3Poly.eval, mul_zero, add_zero]
    exact Q3.isPos_sound hbody
  | c0 :: c1 :: rest =>
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let k : Nat := min (N - 1) ⌊t * (N : ℝ)⌋₊
    have hk_lt : k < N := by omega
    have hk_le : (k : ℝ) ≤ t * (N : ℝ) := by
      have h1 : k ≤ ⌊t * (N : ℝ)⌋₊ := Nat.min_le_right _ _
      have h2 : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (mul_nonneg ht0 hN_pos.le)
      exact le_trans (by exact_mod_cast h1) h2
    have hle_k1 : t * (N : ℝ) ≤ (k : ℝ) + 1 := by
      by_cases hfl : ⌊t * (N : ℝ)⌋₊ ≤ N - 1
      · have hk_eq : k = ⌊t * (N : ℝ)⌋₊ := Nat.min_eq_right hfl
        rw [hk_eq]
        exact (Nat.lt_floor_add_one _).le
      · have hk_eq : k = N - 1 := Nat.min_eq_left (by omega)
        have hk1 : ((k : ℝ) + 1) = (N : ℝ) := by
          rw [hk_eq]
          have : (N - 1 : Nat) + 1 = N := Nat.sub_add_cancel hN
          exact_mod_cast this
        rw [hk1]
        nlinarith
    let u : ℝ := t * (N : ℝ) - (k : ℝ)
    let v : ℝ := 1 - u
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hv0 : 0 ≤ v := by dsimp [u, v]; linarith
    have huv : u + v = 1 := by dsimp [v]; ring
    have hall_k : (evalHomSub (c0 :: c1 :: rest) k N).all Q3.isPos = true := by
      rw [List.all_eq_true] at hbody
      exact hbody k (List.mem_range.mpr hk_lt)
    have hrev_ne : (c0 :: c1 :: rest).reverse ≠ [] := by simp
    cases hrev : (c0 :: c1 :: rest).reverse with
    | nil => exact absurd hrev hrev_ne
    | cons top cs =>
      have hsub_def : evalHomSub (c0 :: c1 :: rest) k N =
          cs.foldl (fun acc ci =>
            let m := homMulLin (Q3.mk (k : Int) 0 (N - 1)) (Q3.mk ((k + 1 : Nat) : Int) 0 (N - 1)) acc
            homAdd (homElevN (m.length - 1) [ci]) m) [top] := by
        simp [evalHomSub, hrev]
      rw [hsub_def] at hall_k
      have hfold := evalHom_foldl_step cs (Q3.mk (k : Int) 0 (N - 1))
        (Q3.mk ((k + 1 : Nat) : Int) 0 (N - 1)) [top] (by simp) huv
      have hpos : 0 < evalHom (cs.foldl (fun acc ci =>
          let m := homMulLin (Q3.mk (k : Int) 0 (N - 1)) (Q3.mk ((k + 1 : Nat) : Int) 0 (N - 1)) acc
          homAdd (homElevN (m.length - 1) [ci]) m) [top]) u v :=
        evalHom_all_pos (List.ne_nil_of_length_pos hfold.1) hall_k hu0 hv0 huv
      rw [hfold.2] at hpos
      have hx_eq : (Q3.mk (k : Int) 0 (N - 1)).toReal * v +
          (Q3.mk ((k + 1 : Nat) : Int) 0 (N - 1)).toReal * u = t := by
        have hd_eq : ((N - 1 + 1 : Nat) : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hN
        simp only [Q3.toReal, hd_eq, Int.cast_natCast]
        have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
        dsimp [u, v]
        push_cast
        field_simp [hNne]
        ring
      rw [hx_eq] at hpos
      have htop_eval : evalHom [top] u v = Q3Poly.eval [top] t := by
        simp [evalHom, Q3Poly.eval]
      rw [htop_eval, eval_foldl_reverse] at hpos
      have hrec : cs.reverse ++ [top] = c0 :: c1 :: rest := by
        have := congrArg List.reverse hrev
        simpa using this.symm
      rw [hrec] at hpos
      exact hpos

private lemma Q3Poly.homNonneg_sound {N : Nat} {p : Q3Poly} (h : p.homNonneg N = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ p.eval t := by
  rw [← Q3Poly.eval_trim]
  simp only [Q3Poly.homNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hN, hbody⟩
  generalize hpt : Q3Poly.trim p = pt at hbody ⊢
  match pt with
  | [] => simp [Q3Poly.eval]
  | [c] =>
    simp only [Q3Poly.eval, mul_zero, add_zero]
    exact Q3.isNonneg_sound hbody
  | c0 :: c1 :: rest =>
    have hpos : Q3Poly.homPos N (c0 :: c1 :: rest) = true := by
      have htrim_id : Q3Poly.trim (c0 :: c1 :: rest) = c0 :: c1 :: rest := by
        rw [← hpt]
        have : ∀ l : Q3Poly, Q3Poly.trim (Q3Poly.trim l) = Q3Poly.trim l := by
          intro l
          induction l with
          | nil => rfl
          | cons a as ih =>
            cases as with
            | nil => rfl
            | cons b bs =>
              simp only [Q3Poly.trim]
              generalize hr : Q3Poly.trim (b :: bs) = r at ih ⊢
              cases r with
              | nil => rfl
              | cons z zs =>
                cases zs with
                | nil =>
                  dsimp only
                  split_ifs with hz
                  · rfl
                  · simp [Q3Poly.trim, hz]
                | cons w ws =>
                  dsimp only
                  rw [Q3Poly.trim.eq_def]
                  simp only [ih]
        exact this p
      simp only [Q3Poly.homPos, Bool.and_eq_true, decide_eq_true_eq, htrim_id]
      exact ⟨hN, hbody⟩
    have := Q3Poly.homPos_sound hpos ht0 ht1
    exact this.le

/-! ### Part 2: Generic 2D convex-polygon and separating-hyperplane geometry -/

private abbrev Pt := ℝ × ℝ

private def toPt (x : EuclideanSpace ℝ (Fin 2)) : Pt := (x 0, x 1)
private def dist2 (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
private def norm2 (p : Pt) : ℝ := p.1 ^ 2 + p.2 ^ 2
private def dot2 (p q : Pt) : ℝ := p.1 * q.1 + p.2 * q.2
private def cross2 (a b c : Pt) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma dist2_toPt (x y : EuclideanSpace ℝ (Fin 2)) :
    dist2 (toPt x) (toPt y) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [dist2, toPt, Real.dist_eq, sq_abs]

private def InPoly (V : List Pt) (p : Pt) : Prop :=
  ∃ w : Fin V.length → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∑ i, w i * (V[i]).1 = p.1) ∧ (∑ i, w i * (V[i]).2 = p.2)

private lemma inTri_to_inPoly {V : List Pt} {v0 v1 v2 : Nat}
    (hv0 : v0 < V.length) (hv1 : v1 < V.length) (hv2 : v2 < V.length) {p : Pt}
    (hdet : 0 < cross2 V[v0] V[v1] V[v2])
    (he0 : 0 ≤ cross2 V[v0] V[v1] p)
    (he1 : 0 ≤ cross2 V[v1] V[v2] p)
    (he2 : 0 ≤ cross2 V[v2] V[v0] p) : InPoly V p := by
  let Δ := cross2 V[v0] V[v1] V[v2]
  let w0 := cross2 V[v1] V[v2] p / Δ
  let w1 := cross2 V[v2] V[v0] p / Δ
  let w2 := cross2 V[v0] V[v1] p / Δ
  have hw0 : 0 ≤ w0 := div_nonneg he1 hdet.le
  have hw1 : 0 ≤ w1 := div_nonneg he2 hdet.le
  have hw2 : 0 ≤ w2 := div_nonneg he0 hdet.le
  have hΔne : Δ ≠ 0 := hdet.ne'
  have hsum : w0 + w1 + w2 = 1 := by
    dsimp [w0, w1, w2]; field_simp [hΔne]; dsimp [Δ, cross2]; ring
  have hx : w0 * (V[v0]).1 + w1 * (V[v1]).1 + w2 * (V[v2]).1 = p.1 := by
    dsimp [w0, w1, w2]; field_simp [hΔne]; dsimp [Δ, cross2]; ring
  have hy : w0 * (V[v0]).2 + w1 * (V[v1]).2 + w2 * (V[v2]).2 = p.2 := by
    dsimp [w0, w1, w2]; field_simp [hΔne]; dsimp [Δ, cross2]; ring
  let i0 : Fin V.length := ⟨v0, hv0⟩
  let i1 : Fin V.length := ⟨v1, hv1⟩
  let i2 : Fin V.length := ⟨v2, hv2⟩
  refine ⟨fun i => (if i = i0 then w0 else 0) + (if i = i1 then w1 else 0) +
      (if i = i2 then w2 else 0), ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> linarith
  · simp [Finset.sum_add_distrib, hsum]
  · simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact hx
  · simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact hy

private lemma inPoly_map_linear {V : List Pt} {p : Pt} (a11 a12 a21 a22 : ℝ)
    (h : InPoly V p) :
    InPoly (V.map fun v => (a11 * v.1 + a12 * v.2, a21 * v.1 + a22 * v.2))
      (a11 * p.1 + a12 * p.2, a21 * p.1 + a22 * p.2) := by
  rcases h with ⟨w, hw0, hw1, hwx, hwy⟩
  let f : Pt → Pt := fun v => (a11 * v.1 + a12 * v.2, a21 * v.1 + a22 * v.2)
  let e : Fin (V.map f).length ≃ Fin V.length := finCongr (List.length_map f)
  refine ⟨fun i => w (e i), fun i => hw0 (e i), ?_, ?_, ?_⟩
  · rw [Fintype.sum_equiv e (fun i => w (e i)) w (fun _ => rfl)]; exact hw1
  · have h1 : ∑ i : Fin (V.map f).length, w (e i) * ((V.map f)[i]).1 =
        ∑ j : Fin V.length, w j * (a11 * (V[j]).1 + a12 * (V[j]).2) :=
      Fintype.sum_equiv e _ _ fun i => by simp [e, f]
    rw [h1]
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ a11, mul_comm _ a12,
      mul_assoc, ← Finset.mul_sum, hwx, hwy]
  · have h2 : ∑ i : Fin (V.map f).length, w (e i) * ((V.map f)[i]).2 =
        ∑ j : Fin V.length, w j * (a21 * (V[j]).1 + a22 * (V[j]).2) :=
      Fintype.sum_equiv e _ _ fun i => by simp [e, f]
    rw [h2]
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ a21, mul_comm _ a22,
      mul_assoc, ← Finset.mul_sum, hwx, hwy]

private lemma inPoly_translate {V : List Pt} {p s : Pt} (h : InPoly V p) :
    InPoly (V.map fun v => (v.1 + s.1, v.2 + s.2)) (p.1 + s.1, p.2 + s.2) := by
  rcases h with ⟨w, hw0, hw1, hwx, hwy⟩
  let f : Pt → Pt := fun v => (v.1 + s.1, v.2 + s.2)
  let e : Fin (V.map f).length ≃ Fin V.length := finCongr (List.length_map f)
  refine ⟨fun i => w (e i), fun i => hw0 (e i), ?_, ?_, ?_⟩
  · rw [Fintype.sum_equiv e (fun i => w (e i)) w (fun _ => rfl)]; exact hw1
  · have h1 : ∑ i : Fin (V.map f).length, w (e i) * ((V.map f)[i]).1 =
        ∑ j : Fin V.length, w j * ((V[j]).1 + s.1) :=
      Fintype.sum_equiv e _ _ fun i => by simp [e, f]
    rw [h1]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, hwx]
  · have h2 : ∑ i : Fin (V.map f).length, w (e i) * ((V.map f)[i]).2 =
        ∑ j : Fin V.length, w j * ((V[j]).2 + s.2) :=
      Fintype.sum_equiv e _ _ fun i => by simp [e, f]
    rw [h2]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, hwy]

private lemma inPoly_shift {V : List Pt} {p s : Pt}
    (h : InPoly (V.map fun v => (v.1 + s.1, v.2 + s.2)) p) :
    InPoly V (p.1 - s.1, p.2 - s.2) := by
  rcases h with ⟨w, hw0, hw1, hwx, hwy⟩
  let f : Pt → Pt := fun v => (v.1 + s.1, v.2 + s.2)
  let e : Fin (V.map f).length ≃ Fin V.length := finCongr (List.length_map f)
  let w' : Fin V.length → ℝ := fun j => w (e.symm j)
  have hw'1 : ∑ j : Fin V.length, w' j = 1 := by
    rw [Fintype.sum_equiv e.symm w' w (fun _ => rfl)]; exact hw1
  refine ⟨w', fun j => hw0 _, hw'1, ?_, ?_⟩
  · have hx : ∑ j : Fin V.length, w' j * ((V[j]).1 + s.1) = p.1 := by
      rw [Fintype.sum_equiv e.symm (fun j => w' j * ((V[j]).1 + s.1))
        (fun i => w i * ((V.map f)[i]).1) (fun j => by simp [w', e, f])]
      exact hwx
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw'1, one_mul] at hx
    linarith
  · have hy : ∑ j : Fin V.length, w' j * ((V[j]).2 + s.2) = p.2 := by
      rw [Fintype.sum_equiv e.symm (fun j => w' j * ((V[j]).2 + s.2))
        (fun i => w i * ((V.map f)[i]).2) (fun j => by simp [w', e, f])]
      exact hwy
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw'1, one_mul] at hy
    linarith

private lemma convex_sq_le {α : Type*} [Fintype α] {c : α → ℝ} {f g : α → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) :
    (∑ i, c i * f i) ^ 2 + (∑ i, c i * g i) ^ 2 ≤ ∑ i, c i * (f i ^ 2 + g i ^ 2) := by
  have hdiff : ∑ i, ∑ j, c i * c j * ((f i - f j) ^ 2 + (g i - g j) ^ 2) ≥ 0 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hc i) (hc j)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h1 : ∀ i j, c i * c j * ((f i - f j) ^ 2 + (g i - g j) ^ 2) =
      c j * (c i * (f i ^ 2 + g i ^ 2)) + c i * (c j * (f j ^ 2 + g j ^ 2)) -
      (2 * ((c i * f i) * (c j * f j)) + 2 * ((c i * g i) * (c j * g j))) := by
    intro i j; ring
  have hA : ∑ i, ∑ j, c j * (c i * (f i ^ 2 + g i ^ 2)) = ∑ i, c i * (f i ^ 2 + g i ^ 2) := by
    simp_rw [← Finset.sum_mul, hsum, one_mul]
  have hB : ∑ i, ∑ j, c i * (c j * (f j ^ 2 + g j ^ 2)) = ∑ j, c j * (f j ^ 2 + g j ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  have hC : ∑ i, ∑ j, 2 * ((c i * f i) * (c j * f j)) = 2 * (∑ i, c i * f i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hD : ∑ i, ∑ j, 2 * ((c i * g i) * (c j * g j)) = 2 * (∑ i, c i * g i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hexp : ∑ i, ∑ j, c i * c j * ((f i - f j) ^ 2 + (g i - g j) ^ 2) =
      2 * (∑ i, c i * (f i ^ 2 + g i ^ 2)) - 2 * ((∑ i, c i * f i) ^ 2 + (∑ i, c i * g i) ^ 2) := by
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB, hC, hD]
    ring
  linarith

private lemma norm2_le_of_inPoly {V : List Pt} {p : Pt} {B2 : ℝ}
    (hp : InPoly V p) (hB : ∀ v ∈ V, norm2 v ≤ B2) : norm2 p ≤ B2 := by
  rcases hp with ⟨w, hw0, hw1, hwx, hwy⟩
  calc norm2 p = (∑ i, w i * (V[i]).1) ^ 2 + (∑ i, w i * (V[i]).2) ^ 2 := by
        dsimp [norm2]; rw [← hwx, ← hwy]; rfl
    _ ≤ ∑ i, w i * ((V[i]).1 ^ 2 + (V[i]).2 ^ 2) := convex_sq_le hw0 hw1
    _ ≤ ∑ i, w i * B2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hB V[i] (List.getElem_mem _)) (hw0 i)
    _ = B2 := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma dist2_le_of_inPoly {V : List Pt} {p q : Pt} {R2 : ℝ}
    (hp : InPoly V p) (hq : InPoly V q)
    (hR : ∀ u ∈ V, ∀ v ∈ V, dist2 u v ≤ R2) : dist2 p q ≤ R2 := by
  rcases hp with ⟨w, hw0, hw1, hwx, hwy⟩
  rcases hq with ⟨w', hw'0, hw'1, hw'x, hw'y⟩
  let c : Fin V.length × Fin V.length → ℝ := fun ij => w ij.1 * w' ij.2
  have hc0 : ∀ ij, 0 ≤ c ij := fun ij => mul_nonneg (hw0 ij.1) (hw'0 ij.2)
  have hc1 : ∑ ij, c ij = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [c, ← Finset.mul_sum, hw'1, mul_one, hw1]
  have hdx : ∑ ij, c ij * ((V[ij.1]).1 - (V[ij.2]).1) = p.1 - q.1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [c, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i, ∑ j, w i * w' j * (V[i]).1 = p.1 := by
      have : ∀ i, ∑ j, w i * w' j * (V[i]).1 = (w i * (V[i]).1) * ∑ j, w' j := fun i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, hw'1, mul_one]; exact hwx
    have h2 : ∑ i, ∑ j, w i * w' j * (V[j]).1 = q.1 := by
      have : ∀ i, ∑ j, w i * w' j * (V[j]).1 = w i * ∑ j, w' j * (V[j]).1 := fun i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, hw'x, ← Finset.sum_mul, hw1, one_mul]
    rw [h1, h2]
  have hdy : ∑ ij, c ij * ((V[ij.1]).2 - (V[ij.2]).2) = p.2 - q.2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [c, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i, ∑ j, w i * w' j * (V[i]).2 = p.2 := by
      have : ∀ i, ∑ j, w i * w' j * (V[i]).2 = (w i * (V[i]).2) * ∑ j, w' j := fun i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, hw'1, mul_one]; exact hwy
    have h2 : ∑ i, ∑ j, w i * w' j * (V[j]).2 = q.2 := by
      have : ∀ i, ∑ j, w i * w' j * (V[j]).2 = w i * ∑ j, w' j * (V[j]).2 := fun i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, hw'y, ← Finset.sum_mul, hw1, one_mul]
    rw [h1, h2]
  calc dist2 p q = (∑ ij, c ij * ((V[ij.1]).1 - (V[ij.2]).1)) ^ 2 +
        (∑ ij, c ij * ((V[ij.1]).2 - (V[ij.2]).2)) ^ 2 := by dsimp [dist2]; rw [← hdx, ← hdy]; rfl
    _ ≤ ∑ ij, c ij * (((V[ij.1]).1 - (V[ij.2]).1) ^ 2 + ((V[ij.1]).2 - (V[ij.2]).2) ^ 2) :=
        convex_sq_le hc0 hc1
    _ ≤ ∑ ij, c ij * R2 := Finset.sum_le_sum fun ij _ =>
        mul_le_mul_of_nonneg_left (hR _ (List.getElem_mem _) _ (List.getElem_mem _)) (hc0 ij)
    _ = R2 := by rw [← Finset.sum_mul, hc1, one_mul]

private lemma dist2_lt_of_inPoly {V : List Pt} {p q : Pt} {R2 : ℝ}
    (hp : InPoly V p) (hq : InPoly V q)
    (hR : ∀ u ∈ V, ∀ v ∈ V, dist2 u v < R2) : dist2 p q < R2 := by
  rcases hp with ⟨w, hw0, hw1, hwx, hwy⟩
  rcases hq with ⟨w', hw'0, hw'1, hw'x, hw'y⟩
  have hne : (Finset.univ : Finset (Fin V.length × Fin V.length)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : (Finset.univ : Finset (Fin V.length)) = ∅ := by
      ext i; simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
      intro _
      have : (i, i) ∈ (Finset.univ : Finset (Fin V.length × Fin V.length)) := Finset.mem_univ _
      rw [hempty] at this; exact Finset.notMem_empty _ this
    rw [h0] at hw1; simp at hw1
  obtain ⟨ij0, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ij : Fin V.length × Fin V.length => dist2 V[ij.1] V[ij.2]) hne
  have hle : dist2 p q ≤ dist2 V[ij0.1] V[ij0.2] :=
    dist2_le_of_inPoly ⟨w, hw0, hw1, hwx, hwy⟩ ⟨w', hw'0, hw'1, hw'x, hw'y⟩ fun u hu v hv => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hmax (⟨i, hi⟩, ⟨j, hj⟩) (Finset.mem_univ _)
  exact lt_of_le_of_lt hle (hR _ (List.getElem_mem _) _ (List.getElem_mem _))

private lemma dist2_ne_of_inPoly_ray {V : List Pt} {u p q : Pt} {R2 t1 t2 : ℝ}
    (hu : 0 < norm2 u)
    (hR : ∀ a b, InPoly V a → InPoly V b → dist2 a b ≤ R2)
    (hp : InPoly V p) (hq : InPoly V q)
    (ht1 : 0 < t1) (hp' : InPoly V (p.1 + t1 * u.1, p.2 + t1 * u.2))
    (ht2 : 0 < t2) (hq' : InPoly V (q.1 + t2 * u.1, q.2 + t2 * u.2)) :
    dist2 p q ≠ R2 := by
  intro heq
  have h1 : dist2 (p.1 + t1 * u.1, p.2 + t1 * u.2) q ≤ R2 := hR _ _ hp' hq
  have h2 : dist2 p (q.1 + t2 * u.1, q.2 + t2 * u.2) ≤ R2 := hR _ _ hp hq'
  have he1 : dist2 (p.1 + t1 * u.1, p.2 + t1 * u.2) q =
      dist2 p q + 2 * t1 * dot2 (p.1 - q.1, p.2 - q.2) u + t1 ^ 2 * norm2 u := by
    simp [dist2, dot2, norm2]; ring
  have he2 : dist2 p (q.1 + t2 * u.1, q.2 + t2 * u.2) =
      dist2 p q - 2 * t2 * dot2 (p.1 - q.1, p.2 - q.2) u + t2 ^ 2 * norm2 u := by
    simp [dist2, dot2, norm2]; ring
  rw [he1, heq] at h1
  rw [he2, heq] at h2
  have hd1 : dot2 (p.1 - q.1, p.2 - q.2) u < 0 := by nlinarith [mul_pos (sq_pos_of_pos ht1) hu]
  have hd2 : 0 < dot2 (p.1 - q.1, p.2 - q.2) u := by nlinarith [mul_pos (sq_pos_of_pos ht2) hu]
  linarith

private lemma dot2_le_of_inPoly {V : List Pt} {p w : Pt} {C : ℝ}
    (hp : InPoly V p) (hC : ∀ v ∈ V, dot2 w v ≤ C) : dot2 w p ≤ C := by
  rcases hp with ⟨wt, hw0, hw1, hwx, hwy⟩
  have heq : dot2 w p = ∑ i, wt i * dot2 w V[i] := by
    simp only [dot2, ← hwx, ← hwy, mul_add, Finset.sum_add_distrib]
    congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring)
  rw [heq]
  calc ∑ i, wt i * dot2 w V[i] ≤ ∑ i, wt i * C :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC _ (List.getElem_mem _)) (hw0 i)
    _ = C := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma le_dot2_of_inPoly {V : List Pt} {q w : Pt} {D : ℝ}
    (hq : InPoly V q) (hD : ∀ v ∈ V, D ≤ dot2 w v) : D ≤ dot2 w q := by
  rcases hq with ⟨wt, hw0, hw1, hwx, hwy⟩
  have heq : dot2 w q = ∑ i, wt i * dot2 w V[i] := by
    simp only [dot2, ← hwx, ← hwy, mul_add, Finset.sum_add_distrib]
    congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring)
  rw [heq]
  calc D = ∑ i, wt i * D := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i, wt i * dot2 w V[i] :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hD _ (List.getElem_mem _)) (hw0 i)

private lemma sep_dist2_gt {V1 V2 : List Pt} {p q w : Pt} {C D R2 : ℝ}
    (hp : InPoly V1 p) (hq : InPoly V2 q)
    (hC : ∀ v ∈ V1, dot2 w v ≤ C) (hD : ∀ v ∈ V2, D ≤ dot2 w v)
    (hgap : 0 < D - C) (hsq : R2 * norm2 w < (D - C) ^ 2) : R2 < dist2 p q := by
  have h1 : dot2 w p ≤ C := dot2_le_of_inPoly hp hC
  have h2 : D ≤ dot2 w q := le_dot2_of_inPoly hq hD
  have hdiff : D - C ≤ dot2 w (q.1 - p.1, q.2 - p.2) := by
    simp only [dot2] at h1 h2 ⊢; linarith
  have hcs : dot2 w (q.1 - p.1, q.2 - p.2) ^ 2 ≤ norm2 w * dist2 p q := by
    have : 0 ≤ (w.1 * (q.2 - p.2) - w.2 * (q.1 - p.1)) ^ 2 := sq_nonneg _
    simp only [dot2, norm2, dist2] at this ⊢; nlinarith
  have hw_pos : 0 < norm2 w := by
    by_contra h0
    have h0' : norm2 w = 0 := le_antisymm (not_lt.mp h0) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hw1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2, show w.1^2 + w.2^2 = 0 from h0']
    have hw2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2, show w.1^2 + w.2^2 = 0 from h0']
    simp [dot2, hw1, hw2] at hdiff; linarith
  nlinarith

private lemma sep_dist2_ne_ray {V1 V2 : List Pt} {u p q w : Pt} {C D R2 t1 t2 : ℝ}
    (hp : InPoly V1 p) (hq : InPoly V2 q)
    (ht1 : 0 < t1) (hp' : InPoly V1 (p.1 + t1 * u.1, p.2 + t1 * u.2))
    (ht2 : 0 < t2) (hq' : InPoly V2 (q.1 + t2 * u.1, q.2 + t2 * u.2))
    (hC : ∀ v ∈ V1, dot2 w v ≤ C) (hD : ∀ v ∈ V2, D ≤ dot2 w v)
    (hgap : 0 < D - C) (hsq : R2 * norm2 w ≤ (D - C) ^ 2)
    (hstrict : R2 * norm2 w < (D - C) ^ 2 ∨ dot2 w u ≠ 0) : dist2 p q ≠ R2 := by
  rcases hstrict with hlt | hwu
  · exact (sep_dist2_gt hp hq hC hD hgap hlt).ne'
  · intro heq
    have h1 : dot2 w p ≤ C := dot2_le_of_inPoly hp hC
    have h2 : D ≤ dot2 w q := le_dot2_of_inPoly hq hD
    have h1' : dot2 w (p.1 + t1 * u.1, p.2 + t1 * u.2) ≤ C := dot2_le_of_inPoly hp' hC
    have h2' : D ≤ dot2 w (q.1 + t2 * u.1, q.2 + t2 * u.2) := le_dot2_of_inPoly hq' hD
    have hdiff : D - C ≤ dot2 w (q.1 - p.1, q.2 - p.2) := by
      simp only [dot2] at h1 h2 ⊢; linarith
    have hcs : dot2 w (q.1 - p.1, q.2 - p.2) ^ 2 ≤ norm2 w * dist2 p q := by
      have : 0 ≤ (w.1 * (q.2 - p.2) - w.2 * (q.1 - p.1)) ^ 2 := sq_nonneg _
      simp only [dot2, norm2, dist2] at this ⊢; nlinarith
    rw [heq] at hcs
    have heq_dot : dot2 w (q.1 - p.1, q.2 - p.2) = D - C := by nlinarith
    have hdot1 : dot2 w (p.1 + t1 * u.1, p.2 + t1 * u.2) = dot2 w p + t1 * dot2 w u := by
      simp [dot2]; ring
    have hdot2 : dot2 w (q.1 + t2 * u.1, q.2 + t2 * u.2) = dot2 w q + t2 * dot2 w u := by
      simp [dot2]; ring
    have hdot_sub : dot2 w (q.1 - p.1, q.2 - p.2) = dot2 w q - dot2 w p := by
      simp [dot2]; ring
    rw [hdot1] at h1'; rw [hdot2] at h2'; rw [hdot_sub] at heq_dot
    have hp_eq : dot2 w p = C := by linarith
    have hq_eq : dot2 w q = D := by linarith
    rcases lt_or_gt_of_ne hwu with hlt | hgt
    · nlinarith
    · nlinarith

private lemma lat_norm_bound {p0 q0 v : Pt} {B2 : ℝ}
    (hp : norm2 p0 ≤ B2) (hq : norm2 q0 ≤ B2)
    (hd : dist2 p0 (q0.1 + v.1, q0.2 + v.2) ≤ 1) :
    norm2 v ≤ 3 * (2 * B2 + 1) := by
  have hx : v.1 ^ 2 ≤ 3 * ((p0.1 - (q0.1 + v.1)) ^ 2 + p0.1 ^ 2 + q0.1 ^ 2) := by
    nlinarith [sq_nonneg (p0.1 - (q0.1 + v.1) + p0.1), sq_nonneg (p0.1 - (q0.1 + v.1) - q0.1),
      sq_nonneg (p0.1 + q0.1)]
  have hy : v.2 ^ 2 ≤ 3 * ((p0.2 - (q0.2 + v.2)) ^ 2 + p0.2 ^ 2 + q0.2 ^ 2) := by
    nlinarith [sq_nonneg (p0.2 - (q0.2 + v.2) + p0.2), sq_nonneg (p0.2 - (q0.2 + v.2) - q0.2),
      sq_nonneg (p0.2 + q0.2)]
  simp only [norm2, dist2] at hp hq hd ⊢
  linarith

/-! ### Part 3: Second coloring for 418/1000 ≤ d ≤ 657/1000 -/

private def polys2 : List (Fin 6 × List (Q3 × Q3)) := [
  (0, [(Q3.mk 1 0 1, Q3.mk 8213 (-6250) 12499), (Q3.mk 14463 (-6250) 12499, q0), (q0, q0), (Q3.mk (-3) 0 6, Q3.mk 0 (-2) 6), (Q3.mk (-7953) 0 24999, Q3.mk 51501 (-75000) 99999), (Q3.mk 7953 0 24999, Q3.mk (-51501) (-25000) 99999), (Q3.mk 1 0 1, Q3.mk 0 (-1) 1)]),
  (1, [(Q3.mk 1 0 1, Q3.mk 0 (-1) 1), (Q3.mk 17047 0 24999, Q3.mk (-51501) (-25000) 99999), (Q3.mk 32953 0 24999, Q3.mk 51501 (-75000) 99999), (Q3.mk 10 0 6, Q3.mk 0 (-2) 6), (q1, q0), (Q3.mk (-1963) 6250 12499, q0), (Q3.mk 1 0 1, Q3.mk 8213 (-6250) 12499)]),
  (4, [(Q3.mk 10 0 6, Q3.mk 0 (-2) 6), (Q3.mk 11 0 6, Q3.mk 0 (-2) 6), (Q3.mk 2 0 0, q0), (Q3.mk 11 0 6, Q3.mk 0 2 6), (Q3.mk 10 0 6, Q3.mk 0 2 6), (q1, q0)]),
  (2, [(Q3.mk 1 0 1, Q3.mk 0 1 1), (Q3.mk 7953 0 24999, Q3.mk 51501 25000 99999), (Q3.mk (-7953) 0 24999, Q3.mk (-51501) 75000 99999), (Q3.mk (-3) 0 6, Q3.mk 0 2 6), (q0, q0), (Q3.mk 14463 (-6250) 12499, q0), (Q3.mk 1 0 1, Q3.mk (-8213) 6250 12499)]),
  (3, [(Q3.mk 1 0 1, Q3.mk (-8213) 6250 12499), (Q3.mk (-1963) 6250 12499, q0), (q1, q0), (Q3.mk 10 0 6, Q3.mk 0 2 6), (Q3.mk 32953 0 24999, Q3.mk (-51501) 75000 99999), (Q3.mk 17047 0 24999, Q3.mk 51501 25000 99999), (Q3.mk 1 0 1, Q3.mk 0 1 1)]),
  (5, [(Q3.mk 42047 0 24999, Q3.mk 51501 (-75000) 99999), (Q3.mk 11 0 6, Q3.mk 0 (-2) 6), (Q3.mk 10 0 6, Q3.mk 0 (-2) 6), (Q3.mk 32953 0 24999, Q3.mk 51501 (-75000) 99999), (Q3.mk 3 0 1, Q3.mk 0 (-1) 1)]),
  (5, [(Q3.mk 3 0 1, Q3.mk 0 1 1), (Q3.mk 32953 0 24999, Q3.mk (-51501) 75000 99999), (Q3.mk 10 0 6, Q3.mk 0 2 6), (Q3.mk 11 0 6, Q3.mk 0 2 6), (Q3.mk 42047 0 24999, Q3.mk (-51501) 75000 99999)]),
  (5, [(Q3.mk 1 0 1, Q3.mk (-8213) 6250 12499), (Q3.mk 14463 (-6250) 12499, q0), (Q3.mk 1 0 1, Q3.mk 8213 (-6250) 12499), (Q3.mk (-1963) 6250 12499, q0)]),
]

private def lines2 : List (Q3 × Q3 × Q3) := [
  (Q3.mk 18750 (-8213) 37499, Q3.mk (-5889) 10537 74999, Q3.mk (-351562500) 104259619 937499999),
  (Q3.mk 18750 (-8213) 37499, Q3.mk 37500 (-8213) 74999, Q3.mk (-37500) 8213 74999),
  (Q3.mk (-56250) 57491 262499, Q3.mk (-300000) 57491 524999, Q3.mk 103125 (-16426) 262499),
  (Q3.mk 2 0 6, Q3.mk (-1) 0 13, Q3.mk (-3) 0 13),
  (Q3.mk (-56250) 57491 262499, Q3.mk (-300000) 57491 524999, Q3.mk 53125 (-24639) 87499),
  (Q3.mk 325000 (-120169) 699999, Q3.mk 402316 (-120169) 1399999, Q3.mk (-60235) 17167 349999),
  (Q3.mk 75000 14203 299999, Q3.mk (-170436) 14203 599999, Q3.mk 63862500 202807853 3749999999),
  (Q3.mk 325000 (-120169) 699999, Q3.mk 402316 (-120169) 1399999, Q3.mk (-445470) 154503 699999),
  (Q3.mk 75000 14203 299999, Q3.mk (-170436) 14203 599999, Q3.mk (-291212500) 8423451 1249999999),
  (Q3.mk (-25000) 17167 49999, Q3.mk 6812 17167 99999, Q3.mk 9094 (-17167) 99999),
  (Q3.mk (-15000) 23441 59999, Q3.mk (-129564) 117205 599999, Q3.mk 873637500 (-1024107853) 3749999999),
  (Q3.mk (-25000) 17167 99999, Q3.mk (-43188) 17167 199999, Q3.mk 93188 (-51501) 399999),
  (Q3.mk 0 8213 37499, Q3.mk 0 8213 74999, Q3.mk 0 (-8213) 49999),
  (Q3.mk (-25000) 17167 99999, Q3.mk (-6812) 17167 199999, Q3.mk 56812 (-51501) 399999),
  (Q3.mk (-25000) 17167 49999, Q3.mk (-56812) 17167 99999, Q3.mk 32953 (-17167) 49999),
  (Q3.mk (-25000) 17167 99999, Q3.mk (-106812) 17167 199999, Q3.mk 156812 (-51501) 399999),
  (Q3.mk 325000 (-120169) 699999, Q3.mk 247684 (-120169) 1399999, Q3.mk (-734060) 291839 1399999),
  (Q3.mk 3 0 13, Q3.mk (-5) 0 13, Q3.mk 1 0 13),
  (Q3.mk 2 0 6, Q3.mk 5 0 13, Q3.mk (-1) 0 1),
  (Q3.mk 1 0 1, q0, Q3.mk (-1) 0 3),
  (Q3.mk 1 0 1, Q3.mk 14463 (-6250) 24999, Q3.mk (-26963) 6250 49999),
  (Q3.mk 18750 (-8213) 37499, Q3.mk 43389 (-26963) 74999, Q3.mk (-351562500) 203727881 937499999),
  (q0, Q3.mk 1 0 13, Q3.mk (-5) 0 97),
  (Q3.mk 2 0 6, Q3.mk (-1) 0 6, Q3.mk (-1) 0 6),
  (Q3.mk 2 0 6, Q3.mk 5 0 13, Q3.mk (-2) 0 6),
  (Q3.mk 4 0 6, Q3.mk 3 0 13, Q3.mk (-3) 0 6),
  (Q3.mk 4 0 6, Q3.mk 3 0 13, Q3.mk (-9) 0 13),
  (q0, Q3.mk 1 0 13, Q3.mk (-1) 0 48),
  (Q3.mk 4 0 6, Q3.mk 2 0 6, Q3.mk (-20) 0 48),
  (Q3.mk 4 0 6, Q3.mk 2 0 6, Q3.mk (-34) 0 48),
  (Q3.mk 2 0 6, Q3.mk (-1) 0 13, Q3.mk (-1) 0 6),
  (Q3.mk 2 0 6, Q3.mk 5 0 13, Q3.mk (-1) 0 6),
  (Q3.mk 2 0 6, Q3.mk (-1) 0 13, Q3.mk (-1) 0 13),
  (Q3.mk (-25000) 17167 99999, Q3.mk (-6812) 17167 199999, Q3.mk 106812 (-85835) 399999),
  (Q3.mk (-25000) 17167 99999, Q3.mk (-106812) 17167 199999, Q3.mk 206812 (-85835) 399999),
  (Q3.mk 325000 (-120169) 699999, Q3.mk 247684 (-120169) 1399999, Q3.mk (-488624) 188837 1399999),
  (Q3.mk 3 0 13, Q3.mk (-5) 0 13, Q3.mk (-1) 0 27),
  (Q3.mk 1 0 1, Q3.mk 14463 (-6250) 24999, Q3.mk (-14463) 6250 49999),
  (Q3.mk 18750 (-8213) 37499, Q3.mk 43389 (-26963) 74999, Q3.mk (-141725000) 78657373 312499999),
  (Q3.mk 0 8213 37499, Q3.mk 0 8213 74999, Q3.mk 0 (-8213) 149999),
  (Q3.mk 18750 (-8213) 37499, Q3.mk (-5889) 10537 74999, Q3.mk 190800000 (-133309619) 937499999),
  (Q3.mk 18750 (-8213) 37499, Q3.mk 37500 (-8213) 74999, Q3.mk (-18750) 8213 74999),
  (Q3.mk (-56250) 57491 262499, Q3.mk (-300000) 57491 524999, Q3.mk 15000 (-8213) 52499),
  (Q3.mk 325000 (-120169) 699999, Q3.mk 402316 (-120169) 1399999, Q3.mk (-243188) 85835 699999),
  (Q3.mk 75000 14203 299999, Q3.mk (-170436) 14203 599999, Q3.mk 532612500 (-380345353) 3749999999),
  (Q3.mk (-15000) 23441 59999, Q3.mk (-129564) 117205 599999, Q3.mk 404887500 (-440954647) 3749999999),
  (Q3.mk (-25000) 17167 99999, Q3.mk (-43188) 17167 199999, Q3.mk 43188 (-17167) 399999),
  (Q3.mk 325000 (-120169) 699999, Q3.mk 502316 (-120169) 1399999, Q3.mk (-265940) 51501 1399999),
  (Q3.mk 325000 (-120169) 699999, Q3.mk 502316 (-120169) 1399999, Q3.mk (-915940) 291839 1399999),
  (q0, Q3.mk 4547 0 24999, Q3.mk (-113675000) (-78058349) 2499999999),
  (Q3.mk (-25000) 17167 99999, Q3.mk (-6812) 17167 199999, Q3.mk 6812 (-17167) 399999),
  (Q3.mk (-25000) 17167 99999, Q3.mk (-43188) 17167 199999, Q3.mk 143188 (-85835) 399999),
  (Q3.mk 3 0 13, Q3.mk 1 0 13, Q3.mk (-1) 0 6),
  (Q3.mk 3 0 13, Q3.mk 1 0 6, Q3.mk (-5) 0 27),
  (Q3.mk 18750 (-8213) 37499, Q3.mk (-5889) 10537 74999, Q3.mk (-141725000) 78657373 312499999),
  (Q3.mk 18750 (-8213) 37499, Q3.mk 43389 (-26963) 74999, Q3.mk (-967537500) 573009619 937499999),
  (Q3.mk 18750 (-8213) 37499, Q3.mk 43389 (-26963) 74999, Q3.mk 190800000 (-133309619) 937499999),
  (Q3.mk 18750 (-8213) 37499, Q3.mk (-5889) 10537 74999, Q3.mk 264412500 (-265022119) 937499999),
]

private structure Cert2 where
  i1 : Nat
  w1 : Q3
  i2 : Nat
  w2 : Q3
  rem : Q3
  deriving Inhabited

private inductive Bsp2 where
  | leaf (k : Nat) (si sj : Int) (tri : Nat × Nat × Nat) (certs : List Cert2)
  | node (idx : Nat) (l r : Bsp2)

private def bsp2 : Bsp2 :=
  .node 12
    (.node 2
      (.node 0
        (.node 1
          (.leaf 0 (0) (1) (0, 2, 3) [Cert2.mk 7 (q1) 0 (q0) (q0), Cert2.mk 0 (Q3.mk 2 0 6) 3 (Q3.mk 1 0 13) (q0), Cert2.mk 5 (q1) 0 (q0) (q0)])
          (.leaf 0 (0) (1) (0, 1, 2) [Cert2.mk 6 (q1) 0 (q0) (q0), Cert2.mk 3 (Q3.mk 14463 (-6250) 24999) 0 (q0) (q0), Cert2.mk 7 (q1) 0 (q0) (q0)]))
        (.leaf 7 (0) (1) (0, 1, 2) [Cert2.mk 3 (Q3.mk (-8213) 6250 12499) 6 (q1) (q0), Cert2.mk 6 (q1) 0 (q0) (q0), Cert2.mk 4 (Q3.mk (-16426) 12500 8212) 0 (q0) (q0)]))
      (.node 39
        (.node 37
          (.leaf 3 (0) (0) (0, 4, 5) [Cert2.mk 0 (Q3.mk 1 0 1) 0 (q0) (q0), Cert2.mk 2 (Q3.mk 14463 (-6250) 24999) 0 (q0) (q0), Cert2.mk 7 (q1) 0 (q0) (q0)])
          (.node 38
            (.leaf 3 (0) (0) (0, 5, 6) [Cert2.mk 7 (q1) 0 (q0) (q0), Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 6 (q1) 0 (q0) (q0)])
            (.leaf 7 (0) (0) (0, 1, 2) [Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 2 (Q3.mk (-461981250) 301828369 468749999) 7 (Q3.mk 18750 (-8213) 18749) (q0), Cert2.mk 6 (Q3.mk (-16426) 12500 8212) 0 (q0) (q0)])))
        (.node 44
          (.node 10
            (.node 9
              (.node 46
                (.node 49
                  (.leaf 5 (-1) (1) (0, 3, 4) [Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 0 (Q3.mk (-889312868151) 1419725251612 12263570962499) 10 (Q3.mk 589921011 624466792 981085676) (q0), Cert2.mk 10 (q1) 0 (q0) (q0)])
                  (.leaf 5 (-1) (1) (0, 2, 3) [Cert2.mk 9 (Q3.mk 1623217667 936700188 3627647337) 10 (Q3.mk 312958664 1638349812 1813823668) (q0), Cert2.mk 0 (Q3.mk 325000 (-120169) 699999) 2 (Q3.mk 247684 (-120169) 1399999) (Q3.mk (-84060) 51501 1399999), Cert2.mk 11 (q1) 0 (q0) (q0)]))
                (.node 45
                  (.leaf 4 (0) (0) (0, 5, 6) [Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 10 (q1) 0 (q0) (q0), Cert2.mk 6 (q1) 0 (q0) (q0)])
                  (.leaf 4 (0) (0) (0, 4, 5) [Cert2.mk 7 (q1) 0 (q0) (q0), Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 11 (q1) 0 (q0) (q0)])))
              (.node 5
                (.node 47
                  (.leaf 5 (-1) (1) (0, 2, 3) [Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 0 (Q3.mk 325000 (-120169) 699999) 2 (Q3.mk 247684 (-120169) 1399999) (Q3.mk (-84060) 51501 1399999), Cert2.mk 9 (Q3.mk 32309282927057 3017579655642 59188737674999) 10 (Q3.mk (-4409345627057) 8691172694358 29594368837499) (q0)])
                  (.leaf 5 (-1) (1) (0, 1, 2) [Cert2.mk 10 (q1) 0 (q0) (q0), Cert2.mk 0 (Q3.mk 87430934317 (-9290986404) 829754787210) 10 (Q3.mk 40231600000 12016900000 118536398172) (Q3.mk 87430934317 (-9290986404) 11616567020953), Cert2.mk 11 (q1) 0 (q0) (q0)]))
                (.node 6
                  (.leaf 0 (0) (1) (0, 3, 4) [Cert2.mk 5 (q1) 0 (q0) (q0), Cert2.mk 10 (q1) 0 (q0) (q0), Cert2.mk 11 (q1) 0 (q0) (q0)])
                  (.leaf 0 (0) (1) (0, 4, 5) [Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 8 (q1) 0 (q0) (q0)]))))
            (.leaf 0 (0) (1) (0, 5, 6) [Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 7 (Q3.mk 57009348995163 15275078125000 349248002837798) 8 (Q3.mk (-92812503607962) 68709296875000 349248002837798) (q0), Cert2.mk 4 (q1) 0 (q0) (q0)]))
          (.node 41
            (.node 40
              (.leaf 7 (0) (0) (0, 2, 3) [Cert2.mk 6 (Q3.mk (-16426) 12500 8212) 0 (q0) (q0), Cert2.mk 2 (Q3.mk (-8213) 6250 12499) 9 (q1) (q0), Cert2.mk 9 (q1) 0 (q0) (q0)])
              (.leaf 4 (0) (0) (0, 1, 2) [Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 2 (Q3.mk 14463 (-6250) 24999) 0 (q0) (q0), Cert2.mk 8 (q1) 0 (q0) (q0)]))
            (.node 11
              (.leaf 0 (0) (1) (0, 5, 6) [Cert2.mk 7 (Q3.mk 12082817902697 7637539062500 7943841568321) 9 (Q3.mk 46406251803981 34354648437500 7943841568321) (q0), Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 4 (q1) 0 (q0) (q0)])
              (.node 27
                (.node 30
                  (.node 42
                    (.leaf 4 (0) (0) (0, 3, 4) [Cert2.mk 12 (q1) 0 (q0) (q0), Cert2.mk 10 (Q3.mk 1129632 (-360507) 199999) 11 (Q3.mk 325000 (-120169) 199999) (q0), Cert2.mk 7 (q1) 0 (q0) (q0)])
                    (.leaf 4 (0) (0) (0, 2, 3) [Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 12 (q1) 0 (q0) (q0)]))
                  (.node 28
                    (.leaf 2 (0) (0) (0, 4, 5) [Cert2.mk 12 (q1) 0 (q0) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 2 (Q3.mk 3 0 6) 11 (q1) (q0)])
                    (.leaf 2 (0) (0) (0, 3, 4) [Cert2.mk 2 (Q3.mk 1 0 13) 4 (Q3.mk 0 50000 57490) (q0), Cert2.mk 10 (q1) 0 (q0) (q0), Cert2.mk 12 (q1) 0 (q0) (q0)])))
                (.node 43
                  (.leaf 4 (0) (0) (0, 3, 4) [Cert2.mk 10 (Q3.mk 2562570756304307 153666435912500 389395214481249) 11 (Q3.mk 19557263496 95400550000 186909702950) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 7 (q1) 0 (q0) (q0)])
                  (.node 52
                    (.leaf 6 (0) (0) (0, 1, 2) [Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 12 (q1) 0 (q0) (q0)])
                    (.leaf 6 (0) (0) (0, 2, 3) [Cert2.mk 12 (q1) 0 (q0) (q0), Cert2.mk 10 (q1) 0 (q0) (q0), Cert2.mk 4 (Q3.mk 160940625 92387500 522823153) 9 (Q3.mk 12500 0 31828) (q0)])))))))))
    (.node 15
      (.node 19
        (.node 20
          (.node 21
            (.leaf 7 (0) (1) (0, 2, 3) [Cert2.mk 4 (Q3.mk (-16426) 12500 8212) 0 (q0) (q0), Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 3 (Q3.mk (-461981250) 301828369 468749999) 7 (Q3.mk 18750 (-8213) 18749) (q0)])
            (.leaf 1 (0) (1) (0, 5, 6) [Cert2.mk 7 (q1) 0 (q0) (q0), Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 4 (q1) 0 (q0) (q0)]))
          (.leaf 1 (0) (1) (0, 4, 5) [Cert2.mk 6 (q1) 0 (q0) (q0), Cert2.mk 3 (Q3.mk 14463 (-6250) 24999) 0 (q0) (q0), Cert2.mk 7 (q1) 0 (q0) (q0)]))
        (.node 16
          (.node 18
            (.node 17
              (.leaf 1 (0) (1) (0, 3, 4) [Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 6 (q1) 0 (q0) (q0)])
              (.leaf 1 (0) (1) (0, 2, 3) [Cert2.mk 5 (q1) 0 (q0) (q0), Cert2.mk 7 (q1) 0 (q0) (q0), Cert2.mk 9 (q1) 0 (q0) (q0)]))
            (.node 26
              (.node 29
                (.leaf 2 (0) (1) (0, 4, 5) [Cert2.mk 10 (q1) 0 (q0) (q0), Cert2.mk 3 (Q3.mk 1 0 13) 6 (Q3.mk 4 0 6) (q0), Cert2.mk 8 (q1) 0 (q0) (q0)])
                (.leaf 2 (0) (1) (0, 3, 4) [Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 3 (Q3.mk 1 0 13) 0 (q0) (Q3.mk 1 0 48), Cert2.mk 10 (q1) 0 (q0) (q0)]))
              (.leaf 2 (0) (1) (0, 2, 3) [Cert2.mk 7 (Q3.mk 10758400000 3433400000 6028384790) 8 (Q3.mk 5265191540 (-884855848) 6028384790) (q0), Cert2.mk 1 (Q3.mk 2 0 6) 3 (Q3.mk 5 0 13) (q0), Cert2.mk 9 (q1) 0 (q0) (q0)])))
          (.node 23
            (.leaf 2 (0) (1) (0, 2, 3) [Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 1 (Q3.mk 2 0 6) 3 (Q3.mk 5 0 13) (q0), Cert2.mk 7 (Q3.mk 2045300000 858350000 789183168) 8 (Q3.mk 792160979 663641886 3156732675) (q0)])
            (.node 48
              (.leaf 5 (0) (1) (0, 2, 3) [Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 7 (q1) 0 (q0) (q0), Cert2.mk 5 (Q3.mk 477148504001741 18105477933852 1099883402331249) 7 (Q3.mk (-88082630201741) 134108302616148 1099883402331249) (q0)])
              (.node 3
                (.node 22
                  (.leaf 5 (0) (1) (0, 1, 2) [Cert2.mk 10 (Q3.mk 325000 (-120169) 199999) 11 (Q3.mk 1129632 (-360507) 199999) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 9 (q1) 0 (q0) (q0)])
                  (.leaf 2 (0) (1) (0, 1, 2) [Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 10 (q1) 0 (q0) (q0), Cert2.mk 8 (q1) 0 (q0) (q0)]))
                (.node 7
                  (.leaf 5 (0) (1) (0, 1, 2) [Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 10 (Q3.mk 11293576331 (-884855848) 42198693536) 11 (Q3.mk 10758400000 3433400000 42198693536) (q0), Cert2.mk 9 (q1) 0 (q0) (q0)])
                  (.node 4
                    (.leaf 0 (1) (1) (0, 2, 3) [Cert2.mk 1 (Q3.mk 18750 (-8213) 37499) 3 (Q3.mk 37500 (-8213) 74999) (q0), Cert2.mk 10 (q1) 0 (q0) (q0), Cert2.mk 12 (q1) 0 (q0) (q0)])
                    (.leaf 0 (1) (1) (0, 3, 4) [Cert2.mk 12 (q1) 0 (q0) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 1 (Q3.mk 48067671475501 (-4802446130188) 131558570962499) 5 (Q3.mk 5824380443 469607992 10524685676) (Q3.mk 442790350143725000 (-157831731713154101) 6577928548124999999)]))))))))
      (.node 33
        (.node 24
          (.node 25
            (.node 27
              (.leaf 2 (0) (0) (0, 3, 4) [Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 4 (Q3.mk 0 50000 57490) 0 (q0) (Q3.mk 1 0 48)])
              (.leaf 6 (0) (0) (0, 2, 3) [Cert2.mk 4 (Q3.mk (-160940625) 845112500 2351726845) 5 (Q3.mk 12500 0 143170) (q0), Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 7 (Q3.mk 1 0 3) 8 (Q3.mk 1 0 3) (q0)]))
            (.leaf 2 (0) (0) (0, 2, 3) [Cert2.mk 1 (Q3.mk 2 0 6) 2 (Q3.mk 1 0 6) (q0), Cert2.mk 7 (q1) 0 (q0) (q0), Cert2.mk 8 (q1) 0 (q0) (q0)]))
          (.node 36
            (.node 53
              (.leaf 6 (0) (0) (0, 2, 3) [Cert2.mk 4 (Q3.mk (-160940625) 845112500 2351726845) 5 (Q3.mk 12500 0 143170) (q0), Cert2.mk 7 (Q3.mk 3 0 34) 8 (Q3.mk 4 0 34) (q0), Cert2.mk 9 (q1) 0 (q0) (q0)])
              (.node 13
                (.node 35
                  (.leaf 6 (0) (0) (0, 3, 4) [Cert2.mk 9 (q1) 0 (q0) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 10 (q1) 0 (q0) (q0)])
                  (.leaf 3 (1) (0) (0, 2, 3) [Cert2.mk 10 (Q3.mk 33892640233 (-7963702632) 5446312428) 11 (Q3.mk (-15469752662) 13113802632 5446312428) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 8 (q1) 0 (q0) (q0)]))
                (.node 14
                  (.leaf 1 (0) (1) (0, 1, 2) [Cert2.mk 10 (q1) 0 (q0) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 5 (q1) 0 (q0) (q0)])
                  (.node 34
                    (.leaf 3 (1) (0) (0, 1, 2) [Cert2.mk 6 (q1) 0 (q0) (q0), Cert2.mk 11 (q1) 0 (q0) (q0), Cert2.mk 12 (q1) 0 (q0) (q0)])
                    (.leaf 3 (1) (0) (0, 2, 3) [Cert2.mk 12 (q1) 0 (q0) (q0), Cert2.mk 10 (Q3.mk 831193998 1638349812 1813823668) 11 (Q3.mk 1104982333 936700188 3627647337) (q0), Cert2.mk 8 (q1) 0 (q0) (q0)])))))
            (.leaf 3 (1) (0) (0, 3, 4) [Cert2.mk 8 (q1) 0 (q0) (q0), Cert2.mk 7 (q1) 0 (q0) (q0), Cert2.mk 1 (Q3.mk 1 0 1) 0 (q0) (q0)])))
        (.node 49
          (.leaf 5 (0) (1) (0, 3, 4) [Cert2.mk 7 (q1) 0 (q0) (q0), Cert2.mk 6 (q1) 0 (q0) (q0), Cert2.mk 1 (Q3.mk 3245728931849 (-1419725251612) 10471429037499) 6 (Q3.mk (-589921011) 624466792 837714322) (q0)])
          (.leaf 5 (0) (1) (0, 2, 3) [Cert2.mk 1 (Q3.mk 252121854779193 (-43076395211284) 920909996737499) 5 (Q3.mk 47464552923 (-4212232456) 73672799738) (Q3.mk 3118247820937740 (-1659582303841223) 29469119895599999), Cert2.mk 5 (Q3.mk 1104982333 936700188 3627647337) 6 (Q3.mk 2767370329 4213399812 3627647337) (q0), Cert2.mk 7 (q1) 0 (q0) (q0)]))))

private def toLatQ3 (p : Q3 × Q3) : Q3 × Q3 :=
  let t := Q3.mul p.2 (Q3.mk 0 1 2)
  (Q3.mul (Q3.sub p.1 t) (Q3.mk 1 0 1), t)

private def checkBsp2 (node : Bsp2) (path : List (Q3 × Q3 × Q3)) : Bool :=
  match node with
  | .leaf k si sj (v0, v1, v2) certs =>
    let raw := (polys2.getD k (0, [])).2
    let lpts := raw.map fun p =>
      let q := toLatQ3 p
      (Q3.add q.1 (Q3.mk si 0 0), Q3.add q.2 (Q3.mk sj 0 0))
    let a := lpts.getD v0 (q0, q0); let b := lpts.getD v1 (q0, q0); let c := lpts.getD v2 (q0, q0)
    let tri := [a, b, c]
    let orient := Q3.sub (Q3.mul (Q3.sub b.1 a.1) (Q3.sub c.2 a.2))
                         (Q3.mul (Q3.sub b.2 a.2) (Q3.sub c.1 a.1))
    k < 8 && v0 < raw.length && v1 < raw.length && v2 < raw.length &&
    orient.isPos && certs.length == 3 &&
    ([0, 1, 2] : List Nat).all fun e =>
      let p := tri.getD e (q0, q0); let q := tri.getD ((e + 1) % 3) (q0, q0)
      let ea := Q3.neg (Q3.sub q.2 p.2); let eb := Q3.sub q.1 p.1
      let ec := Q3.neg (Q3.add (Q3.mul ea p.1) (Q3.mul eb p.2))
      let ct := certs.getD e default
      let c1 := path.getD ct.i1 (q0, q0, q0)
      let c2 := path.getD ct.i2 (q0, q0, q0)
      ct.w1.isNonneg && ct.w2.isNonneg && ct.rem.isNonneg &&
      Q3.eq ea (Q3.add (Q3.mul ct.w1 c1.1) (Q3.mul ct.w2 c2.1)) &&
      Q3.eq eb (Q3.add (Q3.mul ct.w1 c1.2.1) (Q3.mul ct.w2 c2.2.1)) &&
      Q3.eq ec (Q3.add (Q3.add (Q3.mul ct.w1 c1.2.2) (Q3.mul ct.w2 c2.2.2)) ct.rem)
  | .node idx l r =>
    match lines2[idx]? with
    | some ln =>
      (Q3.add ln.1 (Q3.mul ln.2.1 (Q3.mk 1 0 9))).isPos &&
      checkBsp2 l (path ++ [(Q3.neg ln.1, Q3.neg ln.2.1, Q3.neg ln.2.2)]) &&
      checkBsp2 r (path ++ [ln])
    | none => false

private def base2Path : List (Q3 × Q3 × Q3) :=
  [(q1, q0, q0), (Q3.neg q1, q0, q1), (q0, q1, q0), (q0, Q3.neg q1, q1)]

private theorem ok_bsp2 : checkBsp2 bsp2 base2Path = true := by decide

private def checkDiam2 : Bool :=
  polys2.all fun entry =>
    let col := entry.1; let pts := entry.2
    let b2 := if col == 5 then Q3.mk (418 * 418) 0 999999 else q1
    pts.all (fun p => (Q3.sub (Q3.mk 4 0 0) (Q3.add (Q3.mul p.1 p.1) (Q3.mul p.2 p.2))).isNonneg) &&
    pts.all (fun u => pts.all fun v =>
      let dx := Q3.sub u.1 v.1; let dy := Q3.sub u.2 v.2
      let diff := Q3.sub b2 (Q3.add (Q3.mul dx dx) (Q3.mul dy dy))
      if col == 5 then diff.isPos else diff.isNonneg)

private theorem ok_diam2 : checkDiam2 = true := by decide

private structure Sep2 where
  k1 : Nat
  k2 : Nat
  si : Int
  sj : Int
  wx : Q3
  wy : Q3
  maxP : Q3
  minQ : Q3

private def sep2List : List Sep2 := [
  Sep2.mk 0 0 (0) (1) (Q3.mk 51501 (-25000) 49999) (Q3.mk 7953 0 12499) (Q3.mk 1213608963 (-683456250) 624999999) (Q3.mk 51501 (-9094) 49999),
  Sep2.mk 0 0 (0) (2) (Q3.mk (-8213) 6250 12499) (Q3.mk (-8213) 6250 12499) (Q3.mk (-235972119) 141725000 156249999) (Q3.mk 539444243 346431250 1249999999),
  Sep2.mk 0 0 (1) (-2) (Q3.mk 8213 (-6250) 12499) (Q3.mk 8213 (-6250) 12499) (Q3.mk 1567955757 (-739031250) 1249999999) (Q3.mk 704722119 (-347050000) 156249999),
  Sep2.mk 0 0 (1) (-1) (q1) (Q3.mk 0 (-1) 0) (Q3.mk 2 0 0) (Q3.mk 4 0 0),
  Sep2.mk 0 0 (1) (0) (Q3.mk 8213 0 12499) (q0) (Q3.mk 8213 0 24999) (Q3.mk 90343 0 87499),
  Sep2.mk 0 0 (1) (1) (Q3.mk (-8213) 6250 12499) (Q3.mk (-8213) 6250 12499) (Q3.mk (-235972119) 141725000 156249999) (Q3.mk (-2156855757) 1792731250 1249999999),
  Sep2.mk 0 0 (2) (-2) (q0) (Q3.mk (-14463) 6250 12499) (Q3.mk 276108963 39693750 1249999999) (Q3.mk (-18750) 14463 6249),
  Sep2.mk 0 0 (2) (-1) (Q3.mk 0 2 6) (Q3.mk (-3) 0 6) (Q3.mk 0 5 13) (Q3.mk 0 9 6),
  Sep2.mk 0 0 (2) (0) (Q3.mk (-8213) 6250 12499) (Q3.mk (-8213) 6250 12499) (Q3.mk (-235972119) 141725000 156249999) (Q3.mk (-4853155757) 3239031250 1249999999),
  Sep2.mk 1 1 (0) (1) (q1) (Q3.mk 0 1 0) (q1) (Q3.mk 3 0 0),
  Sep2.mk 1 1 (0) (2) (Q3.mk 51501 (-25000) 99999) (Q3.mk 4547 0 24999) (Q3.mk 51501 (-25000) 99999) (Q3.mk 257505 (-70436) 199999),
  Sep2.mk 1 1 (1) (-2) (Q3.mk (-51501) 25000 99999) (Q3.mk (-4547) 0 24999) (Q3.mk (-51501) 43188 199999) (Q3.mk (-51501) 61376 99999),
  Sep2.mk 1 1 (1) (-1) (Q3.mk 51501 (-25000) 49999) (Q3.mk (-7953) 0 12499) (Q3.mk 51501 (-9094) 49999) (Q3.mk 73916037 456106250 624999999),
  Sep2.mk 1 1 (1) (0) (Q3.mk 8213 0 12499) (q0) (Q3.mk 8213 0 8749) (Q3.mk 8213 0 4999),
  Sep2.mk 1 1 (1) (1) (Q3.mk 51501 (-25000) 99999) (Q3.mk 4547 0 24999) (Q3.mk 51501 (-25000) 99999) (Q3.mk 360507 (-156812) 199999),
  Sep2.mk 1 1 (2) (-2) (Q3.mk (-51501) 25000 99999) (Q3.mk (-4547) 0 24999) (Q3.mk (-51501) 43188 199999) (Q3.mk (-154503) 111376 99999),
  Sep2.mk 1 1 (2) (-1) (Q3.mk 51501 (-25000) 49999) (Q3.mk (-7953) 0 12499) (Q3.mk 51501 (-9094) 49999) (Q3.mk 1361441037 (-168893750) 624999999),
  Sep2.mk 1 1 (2) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk (-19329) 0 174999) (Q3.mk (-257505) 243188 349999) (Q3.mk (-10456757529) 9382237500 4374999999),
  Sep2.mk 2 2 (0) (1) (Q3.mk 0 2 6) (Q3.mk 3 0 6) (Q3.mk 0 4 6) (Q3.mk 0 1 0),
  Sep2.mk 2 2 (0) (2) (q0) (Q3.mk 1 0 6) (Q3.mk 0 2 48) (Q3.mk 0 12 48),
  Sep2.mk 2 2 (1) (-2) (q0) (Q3.mk (-1) 0 6) (Q3.mk 0 2 48) (Q3.mk 0 12 48),
  Sep2.mk 2 2 (1) (-1) (Q3.mk 0 2 6) (Q3.mk (-3) 0 6) (Q3.mk 0 4 6) (Q3.mk 0 1 0),
  Sep2.mk 2 2 (1) (0) (Q3.mk 2 0 0) (q0) (Q3.mk 4 0 0) (Q3.mk 6 0 0),
  Sep2.mk 2 2 (1) (1) (Q3.mk 0 2 6) (Q3.mk 3 0 6) (Q3.mk 0 4 6) (Q3.mk 0 11 6),
  Sep2.mk 2 2 (2) (-2) (q0) (Q3.mk (-1) 0 6) (Q3.mk 0 2 48) (Q3.mk 0 12 48),
  Sep2.mk 2 2 (2) (-1) (Q3.mk 0 2 6) (Q3.mk (-3) 0 6) (Q3.mk 0 4 6) (Q3.mk 0 11 6),
  Sep2.mk 2 2 (2) (0) (Q3.mk 0 2 6) (Q3.mk (-3) 0 6) (Q3.mk 0 4 6) (Q3.mk 0 10 6),
  Sep2.mk 3 3 (0) (1) (q1) (Q3.mk 0 1 0) (Q3.mk 2 0 0) (Q3.mk 4 0 0),
  Sep2.mk 3 3 (0) (2) (Q3.mk 51501 (-25000) 99999) (Q3.mk 4547 0 24999) (Q3.mk 51501 (-6812) 199999) (Q3.mk 51501 (-6812) 49999),
  Sep2.mk 3 3 (1) (-2) (Q3.mk (-51501) 25000 99999) (Q3.mk (-4547) 0 24999) (q0) (Q3.mk (-51501) 79564 199999),
  Sep2.mk 3 3 (1) (-1) (Q3.mk 51501 (-25000) 49999) (Q3.mk (-7953) 0 12499) (Q3.mk 1213608963 (-683456250) 624999999) (Q3.mk 51501 (-9094) 49999),
  Sep2.mk 3 3 (1) (0) (Q3.mk 8213 0 12499) (q0) (Q3.mk 8213 0 24999) (Q3.mk 90343 0 87499),
  Sep2.mk 3 3 (1) (1) (Q3.mk 51501 (-25000) 99999) (Q3.mk 4547 0 24999) (Q3.mk 51501 (-6812) 199999) (Q3.mk 154503 (-56812) 99999),
  Sep2.mk 3 3 (2) (-2) (Q3.mk (-51501) 25000 99999) (Q3.mk (-4547) 0 24999) (q0) (Q3.mk (-257505) 179564 199999),
  Sep2.mk 3 3 (2) (-1) (Q3.mk 51501 (-25000) 49999) (Q3.mk (-7953) 0 12499) (Q3.mk 1213608963 (-683456250) 624999999) (Q3.mk 154503 (-59094) 49999),
  Sep2.mk 3 3 (2) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk (-19329) 0 174999) (Q3.mk (-809086221) 774012500 4374999999) (Q3.mk (-1287525) 1138624 699999),
  Sep2.mk 4 4 (0) (1) (Q3.mk 51501 (-25000) 49999) (Q3.mk 7953 0 12499) (Q3.mk 51501 (-9094) 49999) (Q3.mk 73916037 456106250 624999999),
  Sep2.mk 4 4 (0) (2) (Q3.mk (-8213) 6250 12499) (Q3.mk (-8213) 6250 12499) (Q3.mk 746655757 (-114031250) 1249999999) (Q3.mk 396734619 (-112675000) 156249999),
  Sep2.mk 4 4 (1) (-2) (Q3.mk 8213 (-6250) 12499) (Q3.mk 8213 (-6250) 12499) (Q3.mk (-133309619) 63600000 156249999) (Q3.mk 3003344243 (-1528568750) 1249999999),
  Sep2.mk 4 4 (1) (-1) (q1) (Q3.mk 0 (-1) 0) (q1) (Q3.mk 3 0 0),
  Sep2.mk 4 4 (1) (0) (Q3.mk 8213 0 12499) (q0) (Q3.mk 8213 0 8749) (Q3.mk 8213 0 4999),
  Sep2.mk 4 4 (1) (1) (Q3.mk (-8213) 6250 12499) (Q3.mk (-8213) 6250 12499) (Q3.mk 746655757 (-114031250) 1249999999) (Q3.mk 59697119 68112500 156249999),
  Sep2.mk 4 4 (2) (-2) (q0) (Q3.mk (-14463) 6250 12499) (q0) (Q3.mk (-4026108963) 2852906250 1249999999),
  Sep2.mk 4 4 (2) (-1) (Q3.mk 0 2 6) (Q3.mk (-3) 0 6) (Q3.mk 0 2 6) (Q3.mk 0 17 13),
  Sep2.mk 4 4 (2) (0) (Q3.mk (-8213) 6250 12499) (Q3.mk (-8213) 6250 12499) (Q3.mk 746655757 (-114031250) 1249999999) (Q3.mk (-277340381) 248900000 156249999),
  Sep2.mk 5 5 (0) (1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-9948499671) 9658975000 8749999999),
  Sep2.mk 5 5 (0) (2) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-14454837171) 14687925000 8749999999),
  Sep2.mk 5 5 (1) (-2) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk 566511 (-333992) 699999),
  Sep2.mk 5 5 (1) (-1) (q0) (Q3.mk (-1) 0 6) (Q3.mk 0 1 13) (Q3.mk 0 9 48),
  Sep2.mk 5 5 (1) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-14454837171) 12755025000 8749999999),
  Sep2.mk 5 5 (1) (1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-18961174671) 17783975000 8749999999),
  Sep2.mk 5 5 (2) (-2) (q0) (Q3.mk (-1) 0 6) (Q3.mk 0 1 13) (Q3.mk 0 16 48),
  Sep2.mk 5 5 (2) (-1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-18961174671) 15851075000 8749999999),
  Sep2.mk 5 5 (2) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-23467512171) 20880025000 8749999999),
  Sep2.mk 5 6 (-2) (0) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-9948499671) 8692525000 8749999999),
  Sep2.mk 5 6 (-2) (1) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-5442162171) 3663575000 8749999999),
  Sep2.mk 5 6 (-2) (2) (q0) (Q3.mk 1 0 6) (Q3.mk 0 (-2) 48) (Q3.mk 0 16 48),
  Sep2.mk 5 6 (-1) (-1) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-5442162171) 5596475000 8749999999),
  Sep2.mk 5 6 (-1) (0) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-935824671) 567525000 8749999999),
  Sep2.mk 5 6 (-1) (1) (q0) (Q3.mk 1 0 6) (Q3.mk 0 (-2) 48) (Q3.mk 0 9 48),
  Sep2.mk 5 6 (-1) (2) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-257505) 320504 349999),
  Sep2.mk 5 6 (0) (-2) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-935824671) 2500425000 8749999999),
  Sep2.mk 5 6 (0) (-1) (Q3.mk (-7953) 0 12499) (Q3.mk (-51501) 25000 49999) (Q3.mk (-2494111269) 1030020000 999999999) (Q3.mk (-278368731) 0 999999999),
  Sep2.mk 5 6 (0) (0) (q0) (Q3.mk 1 0 6) (Q3.mk 0 (-2) 48) (Q3.mk 0 2 48),
  Sep2.mk 5 6 (0) (1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-875517) 888692 699999),
  Sep2.mk 5 6 (0) (2) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-154503) 161376 87499),
  Sep2.mk 5 6 (1) (-2) (q0) (Q3.mk (-1) 0 6) (Q3.mk 0 1 13) (Q3.mk 0 3 13),
  Sep2.mk 5 6 (1) (-1) (Q3.mk 7953 0 12499) (Q3.mk (-51501) 25000 49999) (Q3.mk (-585391269) 1030020000 999999999) (Q3.mk 1630351269 0 999999999),
  Sep2.mk 5 6 (1) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-154503) 142047 87499),
  Sep2.mk 5 6 (1) (1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-1596531) 1538692 699999),
  Sep2.mk 5 6 (2) (-2) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-154503) 122718 87499),
  Sep2.mk 5 6 (2) (-1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-1596531) 1384060 699999),
  Sep2.mk 5 6 (2) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-978519) 893188 349999),
  Sep2.mk 5 7 (-2) (0) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-24826775241) 19141143750 8749999999),
  Sep2.mk 5 7 (-2) (1) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-20320437741) 14112193750 8749999999),
  Sep2.mk 5 7 (-2) (2) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-15814100241) 9083243750 8749999999),
  Sep2.mk 5 7 (-1) (-1) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-20320437741) 16045093750 8749999999),
  Sep2.mk 5 7 (-1) (0) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-15814100241) 11016143750 8749999999),
  Sep2.mk 5 7 (-1) (1) (q0) (Q3.mk 1 0 6) (Q3.mk 0 (-2) 48) (Q3.mk 8213 6250 87499),
  Sep2.mk 5 7 (-1) (2) (q0) (Q3.mk 1 0 6) (Q3.mk 0 (-2) 48) (Q3.mk 8213 18750 87499),
  Sep2.mk 5 7 (0) (-2) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-15814100241) 12949043750 8749999999),
  Sep2.mk 5 7 (0) (-1) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-11307762741) 7920093750 8749999999),
  Sep2.mk 5 7 (0) (0) (Q3.mk 360507 (-325000) 699999) (Q3.mk 19329 0 174999) (Q3.mk 257505 (-243188) 349999) (Q3.mk (-6801425241) 2891143750 8749999999),
  Sep2.mk 5 7 (0) (1) (q0) (Q3.mk 1 0 6) (Q3.mk 0 (-2) 48) (Q3.mk 8213 6250 87499),
  Sep2.mk 5 7 (0) (2) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-20320437741) 17011543750 8749999999),
  Sep2.mk 5 7 (1) (-2) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 5442162171 (-4630025000) 8749999999) (Q3.mk (-6801425241) 4824043750 8749999999),
  Sep2.mk 5 7 (1) (-1) (q0) (Q3.mk (-1) 0 6) (Q3.mk 0 1 13) (Q3.mk 8213 6250 87499),
  Sep2.mk 5 7 (1) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-20320437741) 15078643750 8749999999),
  Sep2.mk 5 7 (1) (1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-24826775241) 20107593750 8749999999),
  Sep2.mk 5 7 (2) (-2) (q0) (Q3.mk (-1) 0 6) (Q3.mk 0 1 13) (Q3.mk 8213 18750 87499),
  Sep2.mk 5 7 (2) (-1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-24826775241) 18174693750 8749999999),
  Sep2.mk 5 7 (2) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-29333112741) 23203643750 8749999999),
  Sep2.mk 6 6 (0) (1) (Q3.mk (-51501) 25000 99999) (Q3.mk 4547 0 24999) (Q3.mk (-154503) 93188 199999) (Q3.mk (-463509) 306846 349999),
  Sep2.mk 6 6 (0) (2) (Q3.mk (-51501) 25000 99999) (Q3.mk 4547 0 24999) (Q3.mk (-154503) 93188 199999) (Q3.mk (-1287525) 916008 699999),
  Sep2.mk 6 6 (1) (-2) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 154503 (-20436) 199999),
  Sep2.mk 6 6 (1) (-1) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 257505 (-106812) 199999),
  Sep2.mk 6 6 (1) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-8076850329) 7557475000 8749999999) (Q3.mk (-154503) 142047 87499),
  Sep2.mk 6 6 (1) (1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-8076850329) 7557475000 8749999999) (Q3.mk (-1596531) 1538692 699999),
  Sep2.mk 6 6 (2) (-2) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 360507 (-120436) 199999),
  Sep2.mk 6 6 (2) (-1) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 463509 (-206812) 199999),
  Sep2.mk 6 6 (2) (0) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 566511 (-293188) 199999),
  Sep2.mk 6 7 (-2) (0) (Q3.mk (-51501) 25000 99999) (Q3.mk 4547 0 24999) (Q3.mk (-154503) 93188 199999) (Q3.mk 1201273397 (-603712500) 624999999),
  Sep2.mk 6 7 (-2) (1) (Q3.mk (-51501) 25000 99999) (Q3.mk 4547 0 24999) (Q3.mk (-154503) 93188 199999) (Q3.mk 879392147 (-333787500) 624999999),
  Sep2.mk 6 7 (-2) (2) (Q3.mk (-51501) 25000 99999) (Q3.mk 4547 0 24999) (Q3.mk (-154503) 93188 199999) (Q3.mk 557510897 (-63862500) 624999999),
  Sep2.mk 6 7 (-1) (-1) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 257505 (-243188) 349999) (Q3.mk (-20320437741) 16045093750 8749999999),
  Sep2.mk 6 7 (-1) (0) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 257505 (-243188) 349999) (Q3.mk (-15814100241) 11016143750 8749999999),
  Sep2.mk 6 7 (-1) (1) (Q3.mk (-51501) 25000 99999) (Q3.mk 4547 0 24999) (Q3.mk (-154503) 93188 199999) (Q3.mk 235629647 (-21287500) 624999999),
  Sep2.mk 6 7 (-1) (2) (Q3.mk (-51501) 25000 99999) (Q3.mk 4547 0 24999) (Q3.mk (-154503) 93188 199999) (Q3.mk (-86251603) 248637500 624999999),
  Sep2.mk 6 7 (0) (-2) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk (-408132853) 404887500 624999999),
  Sep2.mk 6 7 (0) (-1) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk (-86251603) 134962500 624999999),
  Sep2.mk 6 7 (0) (0) (Q3.mk 360507 (-325000) 699999) (Q3.mk (-19329) 0 174999) (Q3.mk 257505 (-243188) 349999) (Q3.mk (-6801425241) 2891143750 8749999999),
  Sep2.mk 6 7 (0) (1) (q0) (Q3.mk 1 0 6) (Q3.mk 0 1 13) (Q3.mk 8213 6250 87499),
  Sep2.mk 6 7 (0) (2) (Q3.mk (-51501) 25000 99999) (Q3.mk 4547 0 24999) (Q3.mk (-154503) 93188 199999) (Q3.mk (-730014103) 561137500 624999999),
  Sep2.mk 6 7 (1) (-2) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 235629647 92387500 624999999),
  Sep2.mk 6 7 (1) (-1) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 557510897 (-177537500) 624999999),
  Sep2.mk 6 7 (1) (0) (Q3.mk (-360507) 325000 699999) (Q3.mk (-19329) 0 174999) (Q3.mk (-566511) 488624 699999) (Q3.mk (-20320437741) 15078643750 8749999999),
  Sep2.mk 6 7 (1) (1) (Q3.mk (-360507) 325000 699999) (Q3.mk 19329 0 174999) (Q3.mk (-8076850329) 7557475000 8749999999) (Q3.mk (-24826775241) 20107593750 8749999999),
  Sep2.mk 6 7 (2) (-2) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 879392147 (-220112500) 624999999),
  Sep2.mk 6 7 (2) (-1) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 1201273397 (-490037500) 624999999),
  Sep2.mk 6 7 (2) (0) (Q3.mk 51501 (-25000) 99999) (Q3.mk (-4547) 0 24999) (Q3.mk 566511 (-311376) 699999) (Q3.mk 1523154647 (-759962500) 624999999),
  Sep2.mk 7 7 (0) (1) (Q3.mk (-8213) 6250 12499) (Q3.mk (-8213) 6250 12499) (Q3.mk 133309619 (-63600000) 156249999) (Q3.mk (-104259619) 117187500 156249999),
  Sep2.mk 7 7 (0) (2) (Q3.mk 8213 (-6250) 12499) (Q3.mk (-8213) 6250 12499) (Q3.mk 235972119 (-141725000) 156249999) (Q3.mk 540765381 (-297975000) 156249999),
  Sep2.mk 7 7 (1) (-2) (Q3.mk (-8213) 6250 12499) (Q3.mk 8213 (-6250) 12499) (Q3.mk 133309619 (-63600000) 156249999) (Q3.mk 232777881 (-63600000) 156249999),
  Sep2.mk 7 7 (1) (-1) (Q3.mk (-8213) 6250 12499) (Q3.mk 8213 (-6250) 12499) (Q3.mk 133309619 (-63600000) 156249999) (Q3.mk (-104259619) 117187500 156249999),
  Sep2.mk 7 7 (1) (0) (Q3.mk (-8213) 6250 12499) (Q3.mk 8213 (-6250) 12499) (Q3.mk 133309619 (-63600000) 156249999) (Q3.mk (-441297119) 297975000 156249999),
  Sep2.mk 7 7 (1) (1) (Q3.mk (-8213) 6250 12499) (Q3.mk (-8213) 6250 12499) (Q3.mk 133309619 (-63600000) 156249999) (Q3.mk (-309584619) 273437500 156249999),
  Sep2.mk 7 7 (2) (-2) (Q3.mk (-8213) 6250 12499) (Q3.mk 8213 (-6250) 12499) (Q3.mk 133309619 (-63600000) 156249999) (Q3.mk 27452881 92650000 156249999),
  Sep2.mk 7 7 (2) (-1) (Q3.mk (-8213) 6250 12499) (Q3.mk 8213 (-6250) 12499) (Q3.mk 133309619 (-63600000) 156249999) (Q3.mk (-309584619) 273437500 156249999),
  Sep2.mk 7 7 (2) (0) (Q3.mk (-8213) 6250 12499) (Q3.mk 8213 (-6250) 12499) (Q3.mk 133309619 (-63600000) 156249999) (Q3.mk (-646622119) 454225000 156249999),
]

private def validSep2 (s : Sep2) : Bool :=
  let e1 := polys2.getD s.k1 (0, []); let e2 := polys2.getD s.k2 (0, [])
  let sh : Q3 × Q3 := (Q3.mk (2 * s.si + s.sj) 0 0, Q3.mk 0 s.sj 0)
  let R2 := if e1.1 == 5 then Q3.mk (657 * 657) 0 999999 else q1
  let w2 := Q3.add (Q3.mul s.wx s.wx) (Q3.mul s.wy s.wy)
  let gap := Q3.sub s.minQ s.maxP
  let rem := Q3.sub (Q3.mul gap gap) (Q3.mul R2 w2)
  let wu := Q3.add (Q3.mul s.wx (Q3.mk 21 0 9)) (Q3.mul s.wy (Q3.mk 0 1 9))
  s.k1 < 8 && s.k2 < 8 && e1.1 == e2.1 &&
  e1.2.all (fun p => (Q3.sub s.maxP (Q3.add (Q3.mul s.wx p.1) (Q3.mul s.wy p.2))).isNonneg) &&
  e2.2.all (fun q => (Q3.sub (Q3.add (Q3.mul s.wx (Q3.add q.1 sh.1))
    (Q3.mul s.wy (Q3.add q.2 sh.2))) s.minQ).isNonneg) &&
  gap.isPos && rem.isNonneg &&
  (if e1.1 == 5 then rem.isPos else (rem.isPos || !wu.isZero))

private theorem ok_sep2_0 : (sep2List.take 45).all validSep2 = true := by decide
private theorem ok_sep2_1 : ((sep2List.drop 45).take 45).all validSep2 = true := by decide
private theorem ok_sep2_2 : (sep2List.drop 90).all validSep2 = true := by decide

private lemma ok_sep2 : sep2List.all validSep2 = true := by
  have hgen : ∀ l : List Sep2, l = l.take 45 ++ ((l.drop 45).take 45 ++ l.drop 90) := fun l => by
    conv_lhs => rw [← List.take_append_drop 45 l]
    congr 1
    conv_lhs => rw [← List.take_append_drop 45 (l.drop 45)]
    rw [List.drop_drop]
  rw [hgen sep2List, List.all_append, List.all_append, ok_sep2_0, ok_sep2_1, ok_sep2_2]
  rfl

private def shifts2 : List (Int × Int) :=
  ([-2, -1, 0, 1, 2] : List Int).flatMap fun i =>
    (([-2, -1, 0, 1, 2] : List Int).filter fun j => i * i + i * j + j * j ≤ 6).map fun j => (i, j)

private def coverSep2 : Bool :=
  (List.range 8).all fun k1 =>
    (List.range 8).all fun k2 =>
      let c1 := (polys2.getD k1 (0, [])).1; let c2 := (polys2.getD k2 (0, [])).1
      if c1 != c2 || k2 < k1 then true
      else shifts2.all fun sh =>
        if k1 == k2 && (sh.1 < 0 || (sh.1 == 0 && sh.2 ≤ 0)) then true
        else sep2List.any fun s => s.k1 == k1 && s.k2 == k2 && s.si == sh.1 && s.sj == sh.2

private theorem ok_coverSep2 : coverSep2 = true := by decide

private lemma mem_shifts2 {i j : Int} (h : i * i + i * j + j * j ≤ 6) : (i, j) ∈ shifts2 := by
  have hi2 : 3 * i * i ≤ 24 := by nlinarith [sq_nonneg (2 * j + i)]
  have hj2 : 3 * j * j ≤ 24 := by nlinarith [sq_nonneg (2 * i + j)]
  have hi : -2 ≤ i ∧ i ≤ 2 := ⟨by by_contra h'; have : i ≤ -3 := (by omega); nlinarith,
    by by_contra h'; have : 3 ≤ i := (by omega); nlinarith⟩
  have hj : -2 ≤ j ∧ j ≤ 2 := ⟨by by_contra h'; have : j ≤ -3 := (by omega); nlinarith,
    by by_contra h'; have : 3 ≤ j := (by omega); nlinarith⟩
  have hi_mem : i ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; omega
  have hj_mem : j ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; omega
  simp only [shifts2, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨i, hi_mem, j, ⟨hj_mem, h⟩, rfl⟩

private noncomputable def poly2Euc (k : Nat) : List Pt :=
  ((polys2.getD k (0, [])).2).map fun p => (p.1.toReal, p.2.toReal)

private noncomputable def evalBsp2 (node : Bsp2) (s t : ℝ) : Nat × Int × Int :=
  match node with
  | .leaf k si sj _ _ => (k, si, sj)
  | .node idx l r =>
    match lines2[idx]? with
    | some ln =>
      if ln.1.toReal * s + ln.2.1.toReal * t + ln.2.2.toReal < 0 then evalBsp2 l s t
      else evalBsp2 r s t
    | none => (0, 0, 0)

private lemma evalBsp2_sound (node : Bsp2) (path : List (Q3 × Q3 × Q3))
    (hchk : checkBsp2 node path = true) (s t δ : ℝ) (hδ : 0 < δ)
    (hpath : ∀ c ∈ path, 0 ≤ c.1.toReal * s + c.2.1.toReal * t + c.2.2.toReal)
    (hpath_ray : ∀ ε, 0 < ε → ε ≤ δ →
      ∀ c ∈ path, 0 ≤ c.1.toReal * (s + ε) + c.2.1.toReal * (t + ε / 10) + c.2.2.toReal) :
    let res := evalBsp2 node s t
    let p : Pt := (2 * s + t, t * Real.sqrt 3)
    let sh : Pt := (2 * (res.2.1 : ℝ) + (res.2.2 : ℝ), (res.2.2 : ℝ) * Real.sqrt 3)
    let ploc : Pt := (p.1 - sh.1, p.2 - sh.2)
    res.1 < 8 ∧ InPoly (poly2Euc res.1) ploc ∧
    ∃ ε > 0, InPoly (poly2Euc res.1) (ploc.1 + ε * (21 / 10), ploc.2 + ε * (Real.sqrt 3 / 10)) := by
  induction node generalizing path δ with
  | node idx l r ihl ihr =>
    simp only [checkBsp2] at hchk
    cases hln : lines2[idx]? with
    | none => rw [hln] at hchk; simp at hchk
    | some ln =>
      rw [hln] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hdot, hl_chk⟩, hr_chk⟩
      have hdot_pos : 0 < ln.1.toReal + ln.2.1.toReal * (1 / 10) := by
        have := Q3.isPos_sound hdot
        simp only [Q3.toReal_add, Q3.toReal_mul] at this
        have h10 : (Q3.mk 1 0 9).toReal = 1 / 10 := by norm_num [Q3.toReal]
        rw [h10] at this; exact this
      simp only [evalBsp2, hln]
      split_ifs with hlt
      · let val := -(ln.1.toReal * s + ln.2.1.toReal * t + ln.2.2.toReal)
        have hval_pos : 0 < val := by dsimp [val]; linarith
        let δ' := min δ (val / (2 * (ln.1.toReal + ln.2.1.toReal * (1 / 10))))
        have hδ' : 0 < δ' := lt_min hδ (div_pos hval_pos (by linarith))
        apply ihl (path ++ [(Q3.neg ln.1, Q3.neg ln.2.1, Q3.neg ln.2.2)]) hl_chk δ' hδ'
        · intro c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hpath c hc
          · simp only [Q3.toReal_neg]; linarith
        · intro ε hε0 hεδ' c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hpath_ray ε hε0 (le_trans hεδ' (min_le_left _ _)) c hc
          · have hε_bound : ε * (ln.1.toReal + ln.2.1.toReal * (1 / 10)) ≤ val / 2 := by
              have hle : ε ≤ val / (2 * (ln.1.toReal + ln.2.1.toReal * (1 / 10))) :=
                le_trans hεδ' (min_le_right _ _)
              have hpos2 : 0 < 2 * (ln.1.toReal + ln.2.1.toReal * (1 / 10)) := by linarith
              have := (le_div_iff₀ hpos2).mp hle
              linarith
            simp only [Q3.toReal_neg]
            dsimp [val] at hε_bound; linarith
      · apply ihr (path ++ [ln]) hr_chk δ hδ
        · intro c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hpath c hc
          · linarith
        · intro ε hε0 hεδ c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | hceq
          · exact hpath_ray ε hε0 hεδ c hc
          · rw [hceq]
            have : ln.1.toReal * (s + ε) + ln.2.1.toReal * (t + ε / 10) + ln.2.2.toReal =
                (ln.1.toReal * s + ln.2.1.toReal * t + ln.2.2.toReal) +
                ε * (ln.1.toReal + ln.2.1.toReal * (1 / 10)) := by ring
            rw [this]; nlinarith
  | leaf k si sj tri certs =>
    rcases tri with ⟨v0, v1, v2⟩
    simp only [checkBsp2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hk8, hv0⟩, hv1⟩, hv2⟩, horient⟩, hclen⟩, hedges⟩
    let raw := (polys2.getD k (0, [])).2
    let lpts := raw.map fun p =>
      let q := toLatQ3 p
      (Q3.add q.1 (Q3.mk si 0 0), Q3.add q.2 (Q3.mk sj 0 0))
    let lptsR : List Pt := lpts.map fun q => (q.1.toReal, q.2.toReal)
    have hlen_lpts : lpts.length = raw.length := by simp [lpts]
    have hlen_lptsR : lptsR.length = raw.length := by simp [lptsR, lpts]
    have hv0' : v0 < lptsR.length := by rw [hlen_lptsR]; exact hv0
    have hv1' : v1 < lptsR.length := by rw [hlen_lptsR]; exact hv1
    have hv2' : v2 < lptsR.length := by rw [hlen_lptsR]; exact hv2
    have hget_lptsR : ∀ idx (hi : idx < raw.length),
        lptsR[idx]'(by rw [hlen_lptsR]; exact hi) =
        ((lpts.getD idx (q0, q0)).1.toReal, (lpts.getD idx (q0, q0)).2.toReal) := by
      intro idx hi
      have hi' : idx < lpts.length := by rw [hlen_lpts]; exact hi
      simp [lptsR, List.getD_eq_getElem?_getD, hi']
    have hdet_pos : 0 < cross2 lptsR[v0] lptsR[v1] lptsR[v2] := by
      rw [hget_lptsR v0 hv0, hget_lptsR v1 hv1, hget_lptsR v2 hv2]
      have hpos := Q3.isPos_sound horient
      simp only [Q3.toReal_sub, Q3.toReal_mul] at hpos
      dsimp [cross2]; linarith
    have hedge_ok : ∀ (s' t' : ℝ),
        (∀ c ∈ path, 0 ≤ c.1.toReal * s' + c.2.1.toReal * t' + c.2.2.toReal) →
        InPoly lptsR (s', t') := by
      intro s' t' hpt
      have he : ∀ e ∈ ([0, 1, 2] : List Nat),
          let triL : List (Q3 × Q3) := [lpts.getD v0 (q0, q0), lpts.getD v1 (q0, q0), lpts.getD v2 (q0, q0)]
          let p := triL.getD e (q0, q0); let q := triL.getD ((e + 1) % 3) (q0, q0)
          0 ≤ cross2 (p.1.toReal, p.2.toReal) (q.1.toReal, q.2.toReal) (s', t') := by
        intro e he_mem
        rw [List.all_eq_true] at hedges
        have hce := hedges e he_mem
        simp only [Bool.and_eq_true] at hce
        rcases hce with ⟨⟨⟨⟨⟨hw1, hw2⟩, hrem⟩, hea⟩, heb⟩, hec⟩
        set triL : List (Q3 × Q3) := [lpts.getD v0 (q0, q0), lpts.getD v1 (q0, q0), lpts.getD v2 (q0, q0)]
        set p := triL.getD e (q0, q0)
        set q := triL.getD ((e + 1) % 3) (q0, q0)
        set ct := certs.getD e default
        set c1 := path.getD ct.i1 (q0, q0, q0)
        set c2 := path.getD ct.i2 (q0, q0, q0)
        have hc1_nn : 0 ≤ c1.1.toReal * s' + c1.2.1.toReal * t' + c1.2.2.toReal := by
          by_cases h1 : ct.i1 < path.length
          · have : c1 = path[ct.i1] := by simp [c1, List.getD_eq_getElem?_getD, h1]
            rw [this]; exact hpt _ (List.getElem_mem _)
          · have : c1 = (q0, q0, q0) := by simp [c1, List.getD_eq_getElem?_getD, Nat.not_lt.mp h1]
            rw [this]; simp [Q3.toReal_q0]
        have hc2_nn : 0 ≤ c2.1.toReal * s' + c2.2.1.toReal * t' + c2.2.2.toReal := by
          by_cases h2 : ct.i2 < path.length
          · have : c2 = path[ct.i2] := by simp [c2, List.getD_eq_getElem?_getD, h2]
            rw [this]; exact hpt _ (List.getElem_mem _)
          · have : c2 = (q0, q0, q0) := by simp [c2, List.getD_eq_getElem?_getD, Nat.not_lt.mp h2]
            rw [this]; simp [Q3.toReal_q0]
        have ha_eq := Q3.eq_sound hea
        have hb_eq := Q3.eq_sound heb
        have hc_eq := Q3.eq_sound hec
        simp only [Q3.toReal_add, Q3.toReal_mul, Q3.toReal_sub, Q3.toReal_neg] at ha_eq hb_eq hc_eq
        have hcomb : cross2 (p.1.toReal, p.2.toReal) (q.1.toReal, q.2.toReal) (s', t') =
            ct.w1.toReal * (c1.1.toReal * s' + c1.2.1.toReal * t' + c1.2.2.toReal) +
            ct.w2.toReal * (c2.1.toReal * s' + c2.2.1.toReal * t' + c2.2.2.toReal) +
            ct.rem.toReal := by
          dsimp [cross2]
          linear_combination ha_eq * s' + hb_eq * t' + hc_eq
        dsimp only
        rw [hcomb]
        exact add_nonneg (add_nonneg (mul_nonneg (Q3.isNonneg_sound hw1) hc1_nn)
          (mul_nonneg (Q3.isNonneg_sound hw2) hc2_nn)) (Q3.isNonneg_sound hrem)
      refine inTri_to_inPoly hv0' hv1' hv2' hdet_pos ?_ ?_ ?_
      · rw [hget_lptsR v0 hv0, hget_lptsR v1 hv1]; exact he 0 (by simp)
      · rw [hget_lptsR v1 hv1, hget_lptsR v2 hv2]; exact he 1 (by simp)
      · rw [hget_lptsR v2 hv2, hget_lptsR v0 hv0]; exact he 2 (by simp)
    have h_to_euc : ∀ (s' t' : ℝ), InPoly lptsR (s', t') →
        InPoly (poly2Euc k) ((2 * s' + t') - (2 * (si : ℝ) + (sj : ℝ)),
          t' * Real.sqrt 3 - (sj : ℝ) * Real.sqrt 3) := by
      intro s' t' hin
      have hlin := inPoly_map_linear 2 1 0 (Real.sqrt 3) hin
      let shPt : Pt := (2 * (si : ℝ) + (sj : ℝ), (sj : ℝ) * Real.sqrt 3)
      have hmap_eq : lptsR.map (fun v => (2 * v.1 + 1 * v.2, 0 * v.1 + Real.sqrt 3 * v.2)) =
          (poly2Euc k).map (fun v => (v.1 + shPt.1, v.2 + shPt.2)) := by
        simp only [lptsR, lpts, poly2Euc, raw, List.map_map]
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, toLatQ3, Q3.toReal_add, Q3.toReal_mul, Q3.toReal_sub]
        have h13 : (Q3.mk 0 1 2).toReal = Real.sqrt 3 / 3 := by simp [Q3.toReal]
        have h12 : (Q3.mk 1 0 1).toReal = 1 / 2 := by norm_num [Q3.toReal]
        have hsi : (Q3.mk si 0 0).toReal = (si : ℝ) := by simp [Q3.toReal]
        have hsj : (Q3.mk sj 0 0).toReal = (sj : ℝ) := by simp [Q3.toReal]
        rw [h13, h12, hsi, hsj]
        ext
        · dsimp [shPt]; ring
        · dsimp [shPt]; linear_combination p.2.toReal * sqrt3_sq / 3
      rw [hmap_eq] at hlin
      have hsh := inPoly_shift hlin
      convert hsh using 1; ext <;> dsimp [shPt] <;> ring
    refine ⟨hk8, h_to_euc s t (hedge_ok s t hpath), δ, hδ, ?_⟩
    have hray := h_to_euc (s + δ) (t + δ / 10) (hedge_ok (s + δ) (t + δ / 10) (hpath_ray δ hδ le_rfl))
    have hpt_eq : ((2 * (s + δ) + (t + δ / 10)) - (2 * (si : ℝ) + (sj : ℝ)),
        (t + δ / 10) * Real.sqrt 3 - (sj : ℝ) * Real.sqrt 3) =
        ((2 * s + t - (2 * (si : ℝ) + (sj : ℝ))) + δ * (21 / 10),
         (t * Real.sqrt 3 - (sj : ℝ) * Real.sqrt 3) + δ * (Real.sqrt 3 / 10)) := by
      ext <;> ring
    rw [hpt_eq] at hray
    exact hray

private lemma second_admissible {d : ℝ} (hd_lo : (418 : ℝ) / 1000 ≤ d)
    (hd_hi : d ≤ 657 / 1000) :
    ∃ c : EuclideanSpace ℝ (Fin 2) → Fin 6, Admissible d c := by
  let cell2 (x : EuclideanSpace ℝ (Fin 2)) : Nat × Int × Int :=
    let p := toPt x
    let t := p.2 / Real.sqrt 3
    let s := (p.1 - t) / 2
    let r := evalBsp2 bsp2 (Int.fract s) (Int.fract t)
    (r.1, ⌊s⌋ + r.2.1, ⌊t⌋ + r.2.2)
  let c : EuclideanSpace ℝ (Fin 2) → Fin 6 := fun x => (polys2.getD (cell2 x).1 (0, [])).1
  have hcell : ∀ x : EuclideanSpace ℝ (Fin 2),
      let r := cell2 x
      let p := toPt x
      let sh : Pt := (2 * (r.2.1 : ℝ) + (r.2.2 : ℝ), (r.2.2 : ℝ) * Real.sqrt 3)
      let ploc : Pt := (p.1 - sh.1, p.2 - sh.2)
      r.1 < 8 ∧ InPoly (poly2Euc r.1) ploc ∧
      ∃ ε > 0, InPoly (poly2Euc r.1) (ploc.1 + ε * (21 / 10), ploc.2 + ε * (Real.sqrt 3 / 10)) := by
    intro x
    let p := toPt x
    let t := p.2 / Real.sqrt 3
    let s := (p.1 - t) / 2
    let sf := Int.fract s; let tf := Int.fract t
    have hsf0 : 0 ≤ sf := Int.fract_nonneg s
    have hsf1 : sf < 1 := Int.fract_lt_one s
    have htf0 : 0 ≤ tf := Int.fract_nonneg t
    have htf1 : tf < 1 := Int.fract_lt_one t
    let δ := min (1 - sf) (10 * (1 - tf)) / 2
    have hδ : 0 < δ := by
      apply div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
    have hbase : ∀ bc ∈ base2Path, 0 ≤ bc.1.toReal * sf + bc.2.1.toReal * tf + bc.2.2.toReal := by
      intro bc hbc
      simp only [base2Path, List.mem_cons, List.not_mem_nil, or_false] at hbc
      rcases hbc with rfl | rfl | rfl | rfl <;>
        simp [Q3.toReal_q0, Q3.toReal_q1, Q3.toReal_neg] <;> linarith
    have hbase_ray : ∀ ε, 0 < ε → ε ≤ δ → ∀ bc ∈ base2Path,
        0 ≤ bc.1.toReal * (sf + ε) + bc.2.1.toReal * (tf + ε / 10) + bc.2.2.toReal := by
      intro ε hε0 hεδ bc hbc
      have h1 : ε ≤ (1 - sf) / 2 := le_trans hεδ (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have h2 : ε ≤ 10 * (1 - tf) / 2 := le_trans hεδ (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      simp only [base2Path, List.mem_cons, List.not_mem_nil, or_false] at hbc
      rcases hbc with rfl | rfl | rfl | rfl <;>
        simp [Q3.toReal_q0, Q3.toReal_q1, Q3.toReal_neg] <;> linarith
    have hsnd := evalBsp2_sound bsp2 base2Path ok_bsp2 sf tf δ hδ hbase hbase_ray
    have hp_eq : (2 * sf + tf - (2 * ((evalBsp2 bsp2 sf tf).2.1 : ℝ) + ((evalBsp2 bsp2 sf tf).2.2 : ℝ)),
        tf * Real.sqrt 3 - ((evalBsp2 bsp2 sf tf).2.2 : ℝ) * Real.sqrt 3) =
        (p.1 - (2 * ((⌊s⌋ + (evalBsp2 bsp2 sf tf).2.1 : Int) : ℝ) + ((⌊t⌋ + (evalBsp2 bsp2 sf tf).2.2 : Int) : ℝ)),
         p.2 - ((⌊t⌋ + (evalBsp2 bsp2 sf tf).2.2 : Int) : ℝ) * Real.sqrt 3) := by
      have hs_eq : sf + (⌊s⌋ : ℝ) = s := Int.fract_add_floor s
      have ht_eq : tf + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
      have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hp2 : t * Real.sqrt 3 = p.2 := div_mul_cancel₀ p.2 hs3ne
      have hp1 : 2 * s + t = p.1 := by dsimp [s]; ring
      push_cast
      ext
      · dsimp; linarith
      · dsimp; linear_combination Real.sqrt 3 * ht_eq + hp2
    dsimp [cell2]
    refine ⟨hsnd.1, ?_, ?_⟩
    · rw [← hp_eq]; exact hsnd.2.1
    · rcases hsnd.2.2 with ⟨ε, hε, hin⟩
      refine ⟨ε, hε, ?_⟩
      have heq_ray : (2 * sf + tf - (2 * ((evalBsp2 bsp2 sf tf).2.1 : ℝ) + ((evalBsp2 bsp2 sf tf).2.2 : ℝ)) + ε * (21 / 10),
          tf * Real.sqrt 3 - ((evalBsp2 bsp2 sf tf).2.2 : ℝ) * Real.sqrt 3 + ε * (Real.sqrt 3 / 10)) =
          (p.1 - (2 * ((⌊s⌋ + (evalBsp2 bsp2 sf tf).2.1 : Int) : ℝ) + ((⌊t⌋ + (evalBsp2 bsp2 sf tf).2.2 : Int) : ℝ)) + ε * (21 / 10),
           p.2 - ((⌊t⌋ + (evalBsp2 bsp2 sf tf).2.2 : Int) : ℝ) * Real.sqrt 3 + ε * (Real.sqrt 3 / 10)) := by
        have h1 := congrArg Prod.fst hp_eq
        have h2 := congrArg Prod.snd hp_eq
        dsimp only at h1 h2
        ext <;> dsimp <;> linarith
      rw [← heq_ray]; exact hin
  have hnorm2 : ∀ k < 8, ∀ v ∈ poly2Euc k, norm2 v ≤ 4 := by
    intro k hk v hv
    have hdiam := ok_diam2
    rw [checkDiam2, List.all_eq_true] at hdiam
    have hmem : polys2.getD k (0, []) ∈ polys2 := by
      have hk' : k < polys2.length := by simpa [polys2] using hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      exact List.getElem_mem _
    have hk_ok := hdiam _ hmem
    simp only [Bool.and_eq_true, List.all_eq_true] at hk_ok
    simp only [poly2Euc, List.mem_map] at hv
    rcases hv with ⟨q, hq, rfl⟩
    have hnn := Q3.isNonneg_sound (hk_ok.1 q hq)
    simp only [Q3.toReal_sub, Q3.toReal_add, Q3.toReal_mul] at hnn
    have h4 : (Q3.mk 4 0 0).toReal = 4 := by simp [Q3.toReal]
    rw [h4] at hnn
    simp only [norm2]; nlinarith
  have hdiam_poly : ∀ k < 8, ∀ u ∈ poly2Euc k, ∀ v ∈ poly2Euc k,
      if (polys2.getD k (0, [])).1 = 5 then dist2 u v < (418 / 1000 : ℝ) ^ 2 else dist2 u v ≤ 1 := by
    intro k hk u hu v hv
    have hdiam := ok_diam2
    rw [checkDiam2, List.all_eq_true] at hdiam
    have hmem : polys2.getD k (0, []) ∈ polys2 := by
      have hk' : k < polys2.length := by simpa [polys2] using hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      exact List.getElem_mem _
    have hk_ok := hdiam _ hmem
    simp only [Bool.and_eq_true, List.all_eq_true] at hk_ok
    simp only [poly2Euc, List.mem_map] at hu hv
    rcases hu with ⟨qu, hqu, rfl⟩; rcases hv with ⟨qv, hqv, rfl⟩
    have huv := hk_ok.2 qu hqu qv hqv
    split_ifs with hc5
    · simp only [hc5, beq_self_eq_true, if_true] at huv
      have hp := Q3.isPos_sound huv
      simp only [Q3.toReal_sub, Q3.toReal_add, Q3.toReal_mul] at hp
      have hb : (Q3.mk (418 * 418) 0 999999).toReal = (418 / 1000 : ℝ) ^ 2 := by
        norm_num [Q3.toReal]
      rw [hb] at hp; simp only [dist2]; nlinarith
    · have hne : ((polys2.getD k (0, [])).1 == 5) = false := beq_false_of_ne hc5
      simp only [hne, Bool.false_eq_true, if_false] at huv
      have hnn := Q3.isNonneg_sound huv
      simp only [Q3.toReal_sub, Q3.toReal_add, Q3.toReal_mul, Q3.toReal_q1] at hnn
      simp only [dist2]; nlinarith
  have hmain_pair : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      c x = c y → (if c x = 5 then R = d else R = 1) → dist x y ≠ R := by
    suffices hord : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        c x = c y → (if c x = 5 then R = d else R = 1) →
        (cell2 x).1 ≤ (cell2 y).1 →
        ((cell2 x).1 = (cell2 y).1 →
          0 ≤ (cell2 y).2.1 - (cell2 x).2.1 ∧
          ((cell2 y).2.1 = (cell2 x).2.1 → 0 ≤ (cell2 y).2.2 - (cell2 x).2.2)) →
        dist x y ≠ R by
      intro x y R hcol hR
      by_cases hlt : (cell2 x).1 < (cell2 y).1
      · exact hord x y R hcol hR hlt.le (fun h => absurd h hlt.ne)
      · by_cases hgt : (cell2 y).1 < (cell2 x).1
        · rw [dist_comm]
          exact hord y x R hcol.symm (by rw [← hcol]; exact hR) hgt.le (fun h => absurd h hgt.ne)
        · have heq : (cell2 x).1 = (cell2 y).1 := by omega
          by_cases h1 : (cell2 x).2.1 < (cell2 y).2.1
          · exact hord x y R hcol hR heq.le (fun _ => ⟨by omega, fun h => by omega⟩)
          · by_cases h2 : (cell2 y).2.1 < (cell2 x).2.1
            · rw [dist_comm]
              exact hord y x R hcol.symm (by rw [← hcol]; exact hR) heq.symm.le
                (fun _ => ⟨by omega, fun h => by omega⟩)
            · have hi_eq : (cell2 x).2.1 = (cell2 y).2.1 := by omega
              by_cases h3 : (cell2 x).2.2 ≤ (cell2 y).2.2
              · exact hord x y R hcol hR heq.le (fun _ => ⟨by omega, fun _ => by omega⟩)
              · rw [dist_comm]
                exact hord y x R hcol.symm (by rw [← hcol]; exact hR) heq.symm.le
                  (fun _ => ⟨by omega, fun _ => by omega⟩)
    intro x y R hcol hR hk_le hshift heq_dist
    have hR2 : dist2 (toPt x) (toPt y) = R ^ 2 := by rw [dist2_toPt, heq_dist]
    have hx := hcell x; have hy := hcell y
    rcases hx with ⟨hxk, hxp, ε1, hε1, hxp'⟩
    rcases hy with ⟨hyk, hyq, ε2, hε2, hyq'⟩
    let k1 := (cell2 x).1; let i1 := (cell2 x).2.1; let j1 := (cell2 x).2.2
    let k2 := (cell2 y).1; let i2 := (cell2 y).2.1; let j2 := (cell2 y).2.2
    let si := i2 - i1; let sj := j2 - j1
    let p0 : Pt := ((toPt x).1 - (2 * (i1 : ℝ) + (j1 : ℝ)), (toPt x).2 - (j1 : ℝ) * Real.sqrt 3)
    let q0 : Pt := ((toPt y).1 - (2 * (i2 : ℝ) + (j2 : ℝ)), (toPt y).2 - (j2 : ℝ) * Real.sqrt 3)
    let sh : Pt := (2 * (si : ℝ) + (sj : ℝ), (sj : ℝ) * Real.sqrt 3)
    have hdist_sh : dist2 p0 (q0.1 + sh.1, q0.2 + sh.2) = R ^ 2 := by
      have : dist2 p0 (q0.1 + sh.1, q0.2 + sh.2) = dist2 (toPt x) (toPt y) := by
        dsimp [p0, q0, sh, si, sj, dist2]; push_cast; ring_nf
      rw [this, hR2]
    have hR_le1 : R ^ 2 ≤ 1 := by
      split_ifs at hR with hc5
      · rw [hR]; nlinarith
      · rw [hR]; norm_num
    have hsh_bound : norm2 sh ≤ 27 := by
      have := lat_norm_bound (norm2_le_of_inPoly hxp (hnorm2 k1 hxk))
        (norm2_le_of_inPoly hyq (hnorm2 k2 hyk)) (by linarith)
      linarith
    have hquad_le : si * si + si * sj + sj * sj ≤ 6 := by
      have hn : norm2 sh = 4 * ((si : ℝ) * (si : ℝ) + (si : ℝ) * (sj : ℝ) + (sj : ℝ) * (sj : ℝ)) := by
        dsimp [norm2, sh]; nlinarith [sqrt3_sq]
      rw [hn] at hsh_bound
      have hreal : ((si * si + si * sj + sj * sj : Int) : ℝ) < 7 := by push_cast; linarith
      have hint : si * si + si * sj + sj * sj < 7 := by exact_mod_cast hreal
      omega
    by_cases hsame : k1 = k2 ∧ si = 0 ∧ sj = 0
    · rcases hsame with ⟨hk12, hsi0, hsj0⟩
      have hyq1 : InPoly (poly2Euc k1) q0 := by simpa [k1, k2, hk12] using hyq
      have hyq1' : InPoly (poly2Euc k1) (q0.1 + ε2 * (21 / 10), q0.2 + ε2 * (Real.sqrt 3 / 10)) := by
        simpa [k1, k2, hk12] using hyq'
      have hsh0 : sh = (0, 0) := by simp [sh, hsi0, hsj0]
      rw [hsh0] at hdist_sh
      have hdist_pq : dist2 p0 q0 = R ^ 2 := by simpa [dist2] using hdist_sh
      split_ifs at hR with hc5
      · have hlt : dist2 p0 q0 < (418 / 1000 : ℝ) ^ 2 :=
          dist2_lt_of_inPoly hxp hyq1 fun u hu v hv => by
            have hdp := hdiam_poly k1 hxk u hu v hv
            have hc5' : (polys2.getD k1 (0, [])).1 = 5 := hc5
            rw [if_pos hc5'] at hdp
            exact hdp
        rw [hdist_pq, hR] at hlt; nlinarith
      · have hne_d : dist2 p0 q0 ≠ 1 :=
          dist2_ne_of_inPoly_ray (u := (21 / 10, Real.sqrt 3 / 10))
            (by dsimp [norm2]; positivity)
            (fun a b ha hb => dist2_le_of_inPoly ha hb fun u hu v hv => by
              have hdp := hdiam_poly k1 hxk u hu v hv
              have hc5' : (polys2.getD k1 (0, [])).1 ≠ 5 := hc5
              rw [if_neg hc5'] at hdp
              exact hdp)
            hxp hyq1 hε1 hxp' hε2 hyq1'
        rw [hdist_pq, hR] at hne_d; exact hne_d (by norm_num)
    · have hmem_sh : (si, sj) ∈ shifts2 := mem_shifts2 hquad_le
      have hcov := ok_coverSep2
      rw [coverSep2, List.all_eq_true] at hcov
      have h1 := hcov k1 (List.mem_range.mpr hxk)
      rw [List.all_eq_true] at h1
      have h2 := h1 k2 (List.mem_range.mpr hyk)
      have hcond1 : ((polys2.getD k1 (0, [])).1 != (polys2.getD k2 (0, [])).1 || k2 < k1) = false := by
        have hc_eq : (polys2.getD k1 (0, [])).1 = (polys2.getD k2 (0, [])).1 := hcol
        have hnotlt : ¬ k2 < k1 := Nat.not_lt.mpr hk_le
        rw [hc_eq]; simp [hnotlt]
      simp only [hcond1, Bool.false_eq_true, if_false, List.all_eq_true] at h2
      have h3 := h2 (si, sj) hmem_sh
      have hcond2 : (k1 == k2 && (si < 0 || (si == 0 && sj ≤ 0))) = false := by
        by_cases hk : k1 = k2
        · have hs := hshift hk
          have hnz : ¬ (si = 0 ∧ sj = 0) := fun h => hsame ⟨hk, h.1, h.2⟩
          have hb1 : decide (si < 0) = false := decide_eq_false (by omega)
          have hb2 : (si == 0 && decide (sj ≤ 0)) = false := by
            by_cases h0 : si = 0
            · simp [h0]; omega
            · simp [h0]
          simp [hk, hb1, hb2]
        · simp [hk]
      simp only [hcond2, Bool.false_eq_true, if_false, List.any_eq_true] at h3
      rcases h3 with ⟨s, hs_mem, hs_eq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hs_eq
      rcases hs_eq with ⟨⟨⟨hsk1, hsk2⟩, hssi⟩, hssj⟩
      have hval := ok_sep2
      rw [List.all_eq_true] at hval
      have hvs := hval s hs_mem
      simp only [validSep2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hvs
      rcases hvs with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hP1⟩, hP2⟩, hgap⟩, hrem⟩, hstr⟩
      let w : Pt := (s.wx.toReal, s.wy.toReal)
      let V2sh : List Pt := (poly2Euc k2).map fun v => (v.1 + sh.1, v.2 + sh.2)
      have hq_sh : InPoly V2sh (q0.1 + sh.1, q0.2 + sh.2) := inPoly_translate hyq
      have hq'_sh : InPoly V2sh ((q0.1 + sh.1) + ε2 * (21 / 10), (q0.2 + sh.2) + ε2 * (Real.sqrt 3 / 10)) := by
        convert inPoly_translate (s := sh) hyq' using 1; ext <;> dsimp <;> ring
      have hC_v : ∀ v ∈ poly2Euc k1, dot2 w v ≤ s.maxP.toReal := by
        intro v hv
        simp only [poly2Euc, List.mem_map] at hv
        rcases hv with ⟨qv, hqv, rfl⟩
        rw [← hsk1] at hqv
        have hnn := Q3.isNonneg_sound (hP1 qv hqv)
        simp only [Q3.toReal_sub, Q3.toReal_add, Q3.toReal_mul] at hnn
        simp only [dot2, w]; linarith
      have hD_v : ∀ v ∈ V2sh, s.minQ.toReal ≤ dot2 w v := by
        intro v hv
        simp only [V2sh, poly2Euc, List.mem_map] at hv
        rcases hv with ⟨_, ⟨qv, hqv, rfl⟩, rfl⟩
        rw [← hsk2] at hqv
        have hnn := Q3.isNonneg_sound (hP2 qv hqv)
        simp only [Q3.toReal_sub, Q3.toReal_add, Q3.toReal_mul] at hnn
        have hsh1 : (Q3.mk (2 * s.si + s.sj) 0 0).toReal = sh.1 := by
          simp [Q3.toReal, sh, hssi, hssj]
        have hsh2 : (Q3.mk 0 s.sj 0).toReal = sh.2 := by
          simp [Q3.toReal, sh, hssj]
        rw [hsh1, hsh2] at hnn
        simp only [dot2, w]; linarith
      have hgap' : 0 < s.minQ.toReal - s.maxP.toReal := by
        have := Q3.isPos_sound hgap; simpa [Q3.toReal_sub] using this
      split_ifs at hR with hc5
      · have hkc5 : (polys2.getD s.k1 (0, [])).1 = 5 := by rw [hsk1]; exact hc5
        simp only [hkc5, if_true] at hrem hstr
        have hlt := Q3.isPos_sound hstr
        simp only [Q3.toReal_sub, Q3.toReal_mul, Q3.toReal_add] at hlt
        have hb : (Q3.mk (657 * 657) 0 999999).toReal = (657 / 1000 : ℝ) ^ 2 := by
          norm_num [Q3.toReal]
        rw [hb] at hlt
        have hgt := sep_dist2_gt hxp hq_sh hC_v hD_v hgap' (R2 := d ^ 2) (by
          simp only [norm2, w]
          have : d ^ 2 ≤ (657 / 1000 : ℝ) ^ 2 := by nlinarith
          nlinarith [add_nonneg (sq_nonneg s.wx.toReal) (sq_nonneg s.wy.toReal)])
        rw [hR] at hdist_sh; linarith
      · have hkc5 : (polys2.getD s.k1 (0, [])).1 ≠ 5 := by rw [hsk1]; exact hc5
        simp only [hkc5, if_false] at hrem
        simp only [hkc5, if_false, Bool.or_eq_true] at hstr
        have hnn := Q3.isNonneg_sound hrem
        simp only [Q3.toReal_sub, Q3.toReal_mul, Q3.toReal_add, Q3.toReal_q1] at hnn
        have hstr' : (1 : ℝ) * norm2 w < (s.minQ.toReal - s.maxP.toReal) ^ 2 ∨
            dot2 w (21 / 10, Real.sqrt 3 / 10) ≠ 0 := by
          rcases hstr with hpos | hwu
          · left
            have hp := Q3.isPos_sound hpos
            simp only [Q3.toReal_sub, Q3.toReal_mul, Q3.toReal_add, Q3.toReal_q1] at hp
            simp only [norm2, w]; nlinarith
          · right
            have hne := Q3.not_isZero_sound hwu
            simp only [Q3.toReal_add, Q3.toReal_mul] at hne
            have h21 : (Q3.mk 21 0 9).toReal = 21 / 10 := by norm_num [Q3.toReal]
            have h01 : (Q3.mk 0 1 9).toReal = Real.sqrt 3 / 10 := by
              simp [Q3.toReal]
            rw [h21, h01] at hne
            simpa [dot2, w] using hne
        have hne := sep_dist2_ne_ray hxp hq_sh hε1 hxp' hε2 hq'_sh hC_v hD_v hgap' (R2 := 1)
          (by simp only [norm2, w]; nlinarith) hstr'
        rw [hR] at hdist_sh; exact hne (by simpa using hdist_sh)
  refine ⟨c, ?_, ?_⟩
  · intro x y hdist hcol
    by_contra hne
    exact hmain_pair x y 1 hcol (by simp [sixth] at hne; simp [hne]) hdist
  · intro x y hdist ⟨hx, hy⟩
    exact hmain_pair x y d (by rw [hx, hy]) (by simp [hx, sixth]) hdist

/-! ### Part 4: First coloring for 354/1000 ≤ d ≤ 418/1000 -/

private def H1 : Q3Poly := [Q3.mk 196223 0 99999, Q3.mk 289 0 6249]
private def polys1 : List (Fin 6 × List (Q3Poly × Q3Poly)) := [
  (2, [([Q3.mk (-17699) 67322 199999, Q3.mk (-800) 239 49999], [Q3.mk 67322 17699 199999, Q3.mk 239 800 49999]), ([Q3.mk (-9624) 89829 199999, Q3.mk (-449) 6519 199999], [Q3.mk 89829 9624 199999, Q3.mk 6519 449 199999]), ([Q3.mk (-17699) 128901 199999, Q3.mk (-800) 917 49999], [Q3.mk 263545 (-17699) 199999, Q3.mk 279 (-160) 9999]), ([Q3.mk (-4812) 53197 99999, Q3.mk (-449) (-1895) 199999], [Q3.mk 71513 (-2406) 49999, Q3.mk 11143 (-449) 199999]), ([Q3.mk 17699 0 99999, Q3.mk 4 0 124], [Q3.mk 128901 0 99999, Q3.mk 917 0 24999]), ([Q3.mk 1203 0 12499, Q3.mk 449 0 99999], [Q3.mk 53197 0 49999, Q3.mk (-379) 0 19999])]),
  (3, [([Q3.mk (-1203) 0 12499, Q3.mk (-449) 0 99999], [Q3.mk 53197 0 49999, Q3.mk (-379) 0 19999]), ([Q3.mk (-17699) 0 99999, Q3.mk (-4) 0 124], [Q3.mk 128901 0 99999, Q3.mk 917 0 24999]), ([Q3.mk 4812 (-53197) 99999, Q3.mk 449 1895 199999], [Q3.mk 71513 (-2406) 49999, Q3.mk 11143 (-449) 199999]), ([Q3.mk 17699 (-128901) 199999, Q3.mk 800 (-917) 49999], [Q3.mk 263545 (-17699) 199999, Q3.mk 279 (-160) 9999]), ([Q3.mk 9624 (-89829) 199999, Q3.mk 449 (-6519) 199999], [Q3.mk 89829 9624 199999, Q3.mk 6519 449 199999]), ([Q3.mk 17699 (-67322) 199999, Q3.mk 800 (-239) 49999], [Q3.mk 67322 17699 199999, Q3.mk 239 800 49999])]),
  (1, [([Q3.mk (-1203) 0 12499, Q3.mk (-449) 0 99999], [Q3.mk 53197 0 49999, Q3.mk (-379) 0 19999]), ([Q3.mk 17699 (-67322) 199999, Q3.mk 800 (-239) 49999], [Q3.mk 67322 17699 199999, Q3.mk 239 800 49999]), ([Q3.mk 0 (-13941) 49999, Q3.mk 0 (-9) 99999], [Q3.mk 13941 0 49999, Q3.mk 9 0 99999]), ([Q3.mk 0 (-20363) 199999, Q3.mk 0 3191 99999], [Q3.mk 20363 0 199999, Q3.mk (-3191) 0 99999]), ([Q3.mk 0 20363 199999, Q3.mk 0 (-3191) 99999], [Q3.mk 20363 0 199999, Q3.mk (-3191) 0 99999]), ([Q3.mk 0 13941 49999, Q3.mk 0 9 99999], [Q3.mk 13941 0 49999, Q3.mk 9 0 99999]), ([Q3.mk (-17699) 67322 199999, Q3.mk (-800) 239 49999], [Q3.mk 67322 17699 199999, Q3.mk 239 800 49999]), ([Q3.mk 1203 0 12499, Q3.mk 449 0 99999], [Q3.mk 53197 0 49999, Q3.mk (-379) 0 19999])]),
  (4, [([Q3.mk 4812 (-53197) 99999, Q3.mk 449 1895 199999], [Q3.mk (-53197) (-4812) 99999, Q3.mk 1895 (-449) 199999]), ([Q3.mk (-17699) 0 99999, Q3.mk (-4) 0 124], [Q3.mk (-33661) 0 49999, Q3.mk (-239) 0 24999]), ([], [Q3.mk (-13941) 0 24999, Q3.mk (-9) 0 49999]), ([], [Q3.mk (-20363) 0 99999, Q3.mk 3191 0 49999]), ([Q3.mk 0 (-20363) 199999, Q3.mk 0 3191 99999], [Q3.mk 20363 0 199999, Q3.mk (-3191) 0 99999]), ([Q3.mk 0 (-13941) 49999, Q3.mk 0 (-9) 99999], [Q3.mk 13941 0 49999, Q3.mk 9 0 99999]), ([Q3.mk (-17699) (-67322) 199999, Q3.mk (-800) (-239) 49999], [Q3.mk 67322 (-17699) 199999, Q3.mk 239 (-800) 49999]), ([Q3.mk (-4812) (-53197) 99999, Q3.mk (-449) 1895 199999], [Q3.mk (-53197) 4812 99999, Q3.mk 1895 449 199999])]),
  (0, [([Q3.mk 4812 53197 99999, Q3.mk 449 (-1895) 199999], [Q3.mk (-53197) 4812 99999, Q3.mk 1895 449 199999]), ([Q3.mk 17699 67322 199999, Q3.mk 800 239 49999], [Q3.mk 67322 (-17699) 199999, Q3.mk 239 (-800) 49999]), ([Q3.mk 0 13941 49999, Q3.mk 0 9 99999], [Q3.mk 13941 0 49999, Q3.mk 9 0 99999]), ([Q3.mk 0 20363 199999, Q3.mk 0 (-3191) 99999], [Q3.mk 20363 0 199999, Q3.mk (-3191) 0 99999]), ([], [Q3.mk (-20363) 0 99999, Q3.mk 3191 0 49999]), ([], [Q3.mk (-13941) 0 24999, Q3.mk (-9) 0 49999]), ([Q3.mk 17699 0 99999, Q3.mk 4 0 124], [Q3.mk (-33661) 0 49999, Q3.mk (-239) 0 24999]), ([Q3.mk (-4812) 53197 99999, Q3.mk (-449) (-1895) 199999], [Q3.mk (-53197) (-4812) 99999, Q3.mk 1895 (-449) 199999])]),
  (5, [([], [Q3.mk 140459 0 99999, Q3.mk 2303 0 49999]), ([Q3.mk (-17699) 0 99999, Q3.mk (-4) 0 124], [Q3.mk 128901 0 99999, Q3.mk 917 0 24999]), ([Q3.mk (-1203) 0 12499, Q3.mk (-449) 0 99999], [Q3.mk 53197 0 49999, Q3.mk (-379) 0 19999]), ([Q3.mk 1203 0 12499, Q3.mk 449 0 99999], [Q3.mk 53197 0 49999, Q3.mk (-379) 0 19999]), ([Q3.mk 17699 0 99999, Q3.mk 4 0 124], [Q3.mk 128901 0 99999, Q3.mk 917 0 24999])]),
  (5, [([Q3.mk 0 13941 49999, Q3.mk 0 9 99999], [Q3.mk 13941 0 49999, Q3.mk 9 0 99999]), ([Q3.mk 17699 67322 199999, Q3.mk 800 239 49999], [Q3.mk 67322 (-17699) 199999, Q3.mk 239 (-800) 49999]), ([Q3.mk 9624 89829 199999, Q3.mk 449 6519 199999], [Q3.mk 89829 (-9624) 199999, Q3.mk 6519 (-449) 199999]), ([Q3.mk (-9624) 89829 199999, Q3.mk (-449) 6519 199999], [Q3.mk 89829 9624 199999, Q3.mk 6519 449 199999]), ([Q3.mk (-17699) 67322 199999, Q3.mk (-800) 239 49999], [Q3.mk 67322 17699 199999, Q3.mk 239 800 49999])]),
  (5, [([Q3.mk 0 (-13941) 49999, Q3.mk 0 (-9) 99999], [Q3.mk 13941 0 49999, Q3.mk 9 0 99999]), ([Q3.mk 17699 (-67322) 199999, Q3.mk 800 (-239) 49999], [Q3.mk 67322 17699 199999, Q3.mk 239 800 49999]), ([Q3.mk 9624 (-89829) 199999, Q3.mk 449 (-6519) 199999], [Q3.mk 89829 9624 199999, Q3.mk 6519 449 199999]), ([Q3.mk (-9624) (-89829) 199999, Q3.mk (-449) (-6519) 199999], [Q3.mk 89829 (-9624) 199999, Q3.mk 6519 (-449) 199999]), ([Q3.mk (-17699) (-67322) 199999, Q3.mk (-800) (-239) 49999], [Q3.mk 67322 (-17699) 199999, Q3.mk 239 (-800) 49999])]),
  (5, [([Q3.mk 0 20363 199999, Q3.mk 0 (-3191) 99999], [Q3.mk 20363 0 199999, Q3.mk (-3191) 0 99999]), ([Q3.mk 0 (-20363) 199999, Q3.mk 0 3191 99999], [Q3.mk 20363 0 199999, Q3.mk (-3191) 0 99999]), ([], [Q3.mk (-20363) 0 99999, Q3.mk 3191 0 49999])]),
]

private def lines1 : List (Q3Poly × Q3Poly × Q3Poly) := [
  ([Q3.mk 0 323 5999, Q3.mk 0 917 49999], [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999], [Q3.mk 0 (-313992181) 4999999999, Q3.mk 0 (-363404459) 14999999999, Q3.mk 0 (-5107889) 3749999999]),
  ([Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999], [Q3.mk (-117216) 8075 299999, Q3.mk 2851 917 99999], [Q3.mk (-6217803114) 1572958949 9999999999, Q3.mk (-1690476879) 628615465 29999999999, Q3.mk (-1917241) 2048659 2499999999]),
  ([Q3.mk 67322 (-17699) 99999, Q3.mk 239 (-800) 24999], [Q3.mk (-61579) 0 99999, Q3.mk (-339) 0 12499], [Q3.mk (-14536518855) 6945901754 29999999999, Q3.mk (-15124579) 29573074 624999999, Q3.mk (-2091363) 1849600 1874999999]),
  ([Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999], [Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999], [Q3.mk (-13249173183) 299452361 29999999999, Q3.mk (-3586982751) 149660645 29999999999, Q3.mk (-9646242) 3517811 3749999999]),
  ([Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999], [Q3.mk (-117216) (-8075) 299999, Q3.mk 2851 (-917) 99999], [Q3.mk (-18653409342) 6003925211 29999999999, Q3.mk (-1690476879) 1056103093 29999999999, Q3.mk (-5751723) 2290511 7499999999]),
  ([Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999], [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999], [Q3.mk (-20826942255) 3151688786 14999999999, Q3.mk (-92364724) 200960623 4999999999, Q3.mk 1378515 3108711 2499999999]),
  ([Q3.mk 128901 (-17699) 99999, Q3.mk 917 (-800) 24999], [Q3.mk 67322 (-17699) 99999, Q3.mk 239 (-800) 24999], [Q3.mk (-25093855563) 3472950877 29999999999, Q3.mk (-64223213) 59146148 2499999999, Q3.mk 1262511 924800 1874999999]),
  ([Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999], [Q3.mk 0 (-323) 5999, Q3.mk 0 (-917) 49999], [Q3.mk 0 321262091 7499999999, Q3.mk 0 35623969 2499999999, Q3.mk 0 (-1927733) 3749999999]),
  ([Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999], [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999], [Q3.mk (-10488482538) 1265487167 14999999999, Q3.mk 193818531 346349317 29999999999, Q3.mk 812105 (-469563) 2499999999]),
  ([Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999], [Q3.mk 0 323 5999, Q3.mk 0 917 49999], [Q3.mk (-4416391061) (-956516363) 9999999999, Q3.mk (-3586982751) (-1004635901) 29999999999, Q3.mk (-9646242) 337655 3749999999]),
  ([Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999], [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999], [Q3.mk (-81284258928) 13553228753 29999999999, Q3.mk (-512711673) 545182130 7499999999, Q3.mk 273379 4687807 2499999999]),
  ([Q3.mk 89829 (-9624) 99999, Q3.mk 6519 (-449) 99999], [Q3.mk 53197 (-4812) 49999, Q3.mk (-1895) (-449) 99999], [Q3.mk (-29038820479) 3147416920 9999999999, Q3.mk (-779973675) 132605503 5999999999, Q3.mk (-50904723) 5190440 14999999999]),
  ([Q3.mk 0 323 5999, Q3.mk 0 917 49999], [Q3.mk (-67521) 8075 299999, Q3.mk (-5563) 917 99999], [Q3.mk 13249173183 (-3468453811) 29999999999, Q3.mk 1195660917 (-434652397) 9999999999, Q3.mk 9646242 (-6697967) 3749999999]),
  ([Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999], [Q3.mk 386703 (-36947) 299999, Q3.mk 1834 (-683) 49999], [Q3.mk (-31511144037) 4417925464 9999999999, Q3.mk (-1879276481) 677022625 9999999999, Q3.mk (-18472347) 7027799 7499999999]),
  ([Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999], [Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999], [Q3.mk (-43977440244) 4115475059 29999999999, Q3.mk 221684511 153916265 4999999999, Q3.mk 4107861 590489 2499999999]),
  ([Q3.mk 3313 0 19999, Q3.mk (-4207) 0 49999], [Q3.mk (-89829) 9624 99999, Q3.mk (-6519) 449 99999], [Q3.mk 6214211255 (-629483384) 9999999999, Q3.mk 6267413823 (-132605503) 29999999999, Q3.mk 39526845 (-1038088) 14999999999]),
  ([Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999], [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999], [Q3.mk (-13249173183) (-299452361) 29999999999, Q3.mk (-3586982751) (-149660645) 29999999999, Q3.mk (-9646242) (-3517811) 3749999999]),
  ([Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999], [Q3.mk (-201966) 36947 299999, Q3.mk (-478) 683 49999], [Q3.mk (-674503364) (-315491203) 9999999999, Q3.mk 235617501 57699739 7499999999, Q3.mk 2483651 1529615 2499999999]),
  ([Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999], [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999], [Q3.mk (-6803836302) (-1499016805) 29999999999, Q3.mk (-118750683) (-58704502) 4999999999, Q3.mk (-406623) (-458800) 937499999]),
  ([Q3.mk 25315 1604 49999, Q3.mk (-5739) 449 299999], [Q3.mk (-13941) 1604 24999, Q3.mk (-27) 449 149999], [Q3.mk (-2000907737) (-404187148) 4999999999, Q3.mk 112511373 (-157816771) 29999999999, Q3.mk 13217403 (-1042129) 14999999999]),
  ([Q3.mk 35401 0 99999, Q3.mk 8 0 124], [Q3.mk 35401 0 99999, Q3.mk 8 0 124], [Q3.mk (-6946490423) 0 9999999999, Q3.mk (-88720089) 0 624999999, Q3.mk (-1156) 0 390624]),
  ([Q3.mk 86031 3208 99999, Q3.mk 13461 449 299999], [Q3.mk (-20363) 6416 99999, Q3.mk 9573 449 149999], [Q3.mk (-14714759891) (-694807888) 9999999999, Q3.mk (-2993781507) (-40164061) 14999999999, Q3.mk (-4326999) 131557 4999999999]),
  ([Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999], [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999], [Q3.mk (-414651769) 0 9999999999, Q3.mk 64978333 0 2499999999, Q3.mk (-10182481) 0 2499999999]),
  ([Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999], [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999], [Q3.mk (-1083250511) (-32662252) 4999999999, Q3.mk 2152783179 52277381 29999999999, Q3.mk (-18140835) 1432759 14999999999]),
  ([Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999], [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999], [Q3.mk (-2205170359) 0 4999999999, Q3.mk 709025003 0 4999999999, Q3.mk (-2804889) 0 2499999999]),
  ([Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999], [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999], [Q3.mk (-5760862721) (-173701972) 2499999999, Q3.mk 896206683 (-40164061) 14999999999, Q3.mk (-1665705) 131557 4999999999]),
  ([Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999], [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999], [Q3.mk (-741619377) (-22361364) 1249999999, Q3.mk 25939422 (-2100939) 2499999999, Q3.mk 17055 (-1347) 4999999999]),
  ([Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999], [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999], [Q3.mk (-13404952439) (-404187148) 4999999999, Q3.mk (-49096749) (-157816771) 29999999999, Q3.mk 13194885 (-1042129) 14999999999]),
  ([Q3.mk 0 17699 149999, Q3.mk 0 8 374], [Q3.mk (-34674) 17699 299999, Q3.mk (-1407) 1600 149999], [Q3.mk 0 (-82247253) 1249999999, Q3.mk 0 (-29793897) 2499999999, Q3.mk 0 (-3) 781249]),
  ([Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999], [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999], [Q3.mk (-10999488066) 617580239 14999999999, Q3.mk (-38643375) 267493073 29999999999, Q3.mk 281115 (-1623311) 7499999999]),
  ([Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999], [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999], [Q3.mk (-14104970953) 1048768680 4999999999, Q3.mk (-199506594) 777197561 14999999999, Q3.mk 456865 350403 499999999]),
  ([Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk 0 401 3124, Q3.mk 0 449 74999], [Q3.mk 0 (-21331997) 156249999, Q3.mk 0 (-14766713) 3749999999, Q3.mk 0 170171 1499999999]),
  ([Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999], [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999], [Q3.mk (-13934635777) 1894221040 4999999999, Q3.mk (-83275641) 949231186 14999999999, Q3.mk 600545 433917 499999999]),
  ([Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk 0 401 3124, Q3.mk 0 449 74999], [Q3.mk 0 (-164013411) 624999999, Q3.mk 0 (-12778157) 999999999, Q3.mk 0 (-62411) 2499999999]),
  ([Q3.mk (-34674) 17699 299999, Q3.mk (-1407) 1600 149999], [Q3.mk 0 17699 149999, Q3.mk 0 8 374], [Q3.mk 2267945434 (-2814972853) 9999999999, Q3.mk 118750683 (-295289094) 4999999999, Q3.mk 135541 (-461200) 312499999]),
  ([Q3.mk 13941 (-1604) 24999, Q3.mk 27 (-449) 149999], [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999], [Q3.mk (-12943087109) 854779620 4999999999, Q3.mk (-485265709) 124201747 9999999999, Q3.mk 4322569 1036741 4999999999]),
  ([Q3.mk 20363 (-6416) 99999, Q3.mk (-9573) (-449) 149999], [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999], [Q3.mk (-22706137789) 1823125648 9999999999, Q3.mk 96125703 45009389 2999999999, Q3.mk 75550107 4547023 14999999999]),
  ([Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999], [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999], [Q3.mk (-7576726129) 0 9999999999, Q3.mk 128522501 0 624999999, Q3.mk 4987533 0 499999999]),
  ([Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999], [Q3.mk (-86031) 3208 99999, Q3.mk (-13461) 449 299999], [Q3.mk (-1829187927) (-1193642264) 9999999999, Q3.mk 1321626843 (-317488387) 29999999999, Q3.mk 20802129 (-1169645) 4999999999]),
  ([Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999], [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999], [Q3.mk (-5786207539) 0 4999999999, Q3.mk 321449669 0 999999999, Q3.mk 32315257 0 2499999999]),
  ([Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999], [Q3.mk (-86031) 3208 99999, Q3.mk (-13461) 449 299999], [Q3.mk 7526036493 (-911562824) 4999999999, Q3.mk 2578203339 (-225046945) 14999999999, Q3.mk 93528219 (-4547023) 14999999999]),
  ([Q3.mk 13941 1604 24999, Q3.mk 27 449 149999], [Q3.mk (-25315) 1604 49999, Q3.mk 5739 449 299999], [Q3.mk (-1252306089) (-270018964) 2499999999, Q3.mk (-547713657) (-119999869) 14999999999, Q3.mk (-176013) (-2072135) 14999999999]),
  ([Q3.mk 13941 1604 24999, Q3.mk 27 449 149999], [Q3.mk (-25315) 1604 49999, Q3.mk 5739 449 299999], [Q3.mk 2462773067 (-854779620) 4999999999, Q3.mk (-506403917) (-124201747) 9999999999, Q3.mk (-4481527) (-1036741) 4999999999]),
  ([Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999], [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999], [Q3.mk (-6803836302) 1499016805 29999999999, Q3.mk (-118750683) 58704502 4999999999, Q3.mk (-406623) 458800 937499999]),
  ([Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999], [Q3.mk (-117216) 27323 299999, Q3.mk 8553 3649 299999], [Q3.mk (-5877132762) (-513036635) 9999999999, Q3.mk (-1458014973) 177049697 29999999999, Q3.mk (-1198841) 1428141 2499999999]),
  ([Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999], [Q3.mk (-117216) 27323 299999, Q3.mk 8553 3649 299999], [Q3.mk 2684538441 (-3450255467) 14999999999, Q3.mk (-1297151754) (-332654791) 14999999999, Q3.mk (-13483791) 66179 7499999999]),
  ([Q3.mk 0 401 3124, Q3.mk 0 449 74999], [Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk 0 (-36021429) 312499999, Q3.mk 0 (-34357359) 2499999999, Q3.mk 0 (-975677) 2499999999]),
  ([Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999], [Q3.mk (-117216) 8075 299999, Q3.mk 2851 917 99999], [Q3.mk 2173532913 1567188061 14999999999, Q3.mk (-1413382707) 25733596 14999999999, Q3.mk (-5212997) 988607 2499999999]),
  ([Q3.mk 0 401 3124, Q3.mk 0 449 74999], [Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk 0 (-150728281) 624999999, Q3.mk 0 (-338749657) 14999999999, Q3.mk 0 (-3965119) 7499999999]),
  ([Q3.mk 0 17699 149999, Q3.mk 0 8 374], [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999], [Q3.mk (-6803836302) (-5446884949) 29999999999, Q3.mk (-118750683) (-177880090) 4999999999, Q3.mk (-406623) (-466000) 937499999]),
  ([Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999], [Q3.mk 25315 1604 49999, Q3.mk (-5739) 449 299999], [Q3.mk (-7933862753) (-225296236) 4999999999, Q3.mk 735057501 (-107394235) 29999999999, Q3.mk 13319733 (-1034047) 14999999999]),
  ([Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999], [Q3.mk 86031 3208 99999, Q3.mk 13461 449 299999], [Q3.mk (-3809552387) (-112831776) 1999999999, Q3.mk (-140166388) (-15406907) 2499999999, Q3.mk (-49262667) (-2470847) 14999999999]),
  ([Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999], [Q3.mk (-20363) 0 99999, Q3.mk 3191 0 49999], [Q3.mk 179051859 0 499999999, Q3.mk (-449111671) 0 4999999999, Q3.mk (-17560073) 0 2499999999]),
  ([Q3.mk 86031 (-3208) 99999, Q3.mk 13461 (-449) 299999], [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999], [Q3.mk (-467761221) (-14103972) 249999999, Q3.mk (-209429416) (-15406907) 2499999999, Q3.mk 31284555 (-2470847) 14999999999]),
  ([Q3.mk 25315 (-1604) 49999, Q3.mk (-5739) (-449) 299999], [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999], [Q3.mk (-7471997423) (-225296236) 4999999999, Q3.mk (-671642877) (-107394235) 29999999999, Q3.mk 13092555 (-1034047) 14999999999]),
  ([Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999], [Q3.mk 0 17699 149999, Q3.mk 0 8 374], [Q3.mk 0 (-2485983841) 14999999999, Q3.mk 0 (-88498399) 2499999999, Q3.mk 0 (-2303) 2343749]),
  ([Q3.mk 117216 (-27323) 299999, Q3.mk (-8553) (-3649) 299999], [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999], [Q3.mk (-20315936727) 1911145562 14999999999, Q3.mk (-53621073) 169901496 4999999999, Q3.mk 6290745 8502667 7499999999]),
  ([Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk 0 (-401) 6249, Q3.mk 0 (-449) 149999], [Q3.mk 0 (-1328513) 124999999, Q3.mk 0 73538651 14999999999, Q3.mk 0 1888943 7499999999]),
  ([Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999], [Q3.mk 0 (-401) 6249, Q3.mk 0 (-449) 149999], [Q3.mk (-6684336495) 1530668328 9999999999, Q3.mk (-1433162283) 115797991 9999999999, Q3.mk (-7515156) 517697 2499999999]),
  ([Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999], [Q3.mk 0 (-401) 6249, Q3.mk 0 (-449) 149999], [Q3.mk 0 56324059 624999999, Q3.mk 0 21478847 2999999999, Q3.mk 0 1034047 7499999999]),
  ([Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999], [Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk 0 (-56324059) 624999999, Q3.mk 0 (-21478847) 2999999999, Q3.mk 0 (-1034047) 7499999999]),
  ([Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999], [Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk (-6684336495) (-1530668328) 9999999999, Q3.mk (-1433162283) (-115797991) 9999999999, Q3.mk (-7515156) (-517697) 2499999999]),
  ([Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999], [Q3.mk (-6684336495) (-987265208) 9999999999, Q3.mk (-4299486849) (-183028039) 29999999999, Q3.mk (-22545468) (-523085) 7499999999]),
  ([Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999], [Q3.mk 0 (-5590341) 156249999, Q3.mk 0 (-2100939) 1249999999, Q3.mk 0 (-1347) 2499999999]),
  ([Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk (-34065) 3208 99999, Q3.mk (-19503) 449 299999], [Q3.mk 0 (-5590341) 156249999, Q3.mk 0 (-2100939) 1249999999, Q3.mk 0 (-1347) 2499999999]),
  ([Q3.mk 0 401 6249, Q3.mk 0 449 149999], [Q3.mk (-34065) 3208 99999, Q3.mk (-19503) 449 299999], [Q3.mk 6684336495 (-987265208) 9999999999, Q3.mk 4299486849 (-183028039) 29999999999, Q3.mk 22545468 (-523085) 7499999999]),
  ([Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999], [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999], [Q3.mk (-1336867299) (-54340312) 1999999999, Q3.mk (-4299486849) (-82182967) 29999999999, Q3.mk (-22545468) (-515003) 7499999999]),
  ([Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999], [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999], [Q3.mk (-1336867299) 54340312 1999999999, Q3.mk (-4299486849) 82182967 29999999999, Q3.mk (-22545468) 515003 7499999999]),
  ([Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999], [Q3.mk (-20363) 0 99999, Q3.mk 3191 0 49999], [Q3.mk (-414651769) 0 9999999999, Q3.mk 64978333 0 2499999999, Q3.mk (-10182481) 0 2499999999]),
  ([Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999], [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999], [Q3.mk (-8406029667) 0 9999999999, Q3.mk 64404667 0 249999999, Q3.mk 4572703 0 2499999999]),
  ([Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999], [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999], [Q3.mk (-179051859) 0 499999999, Q3.mk 449111671 0 4999999999, Q3.mk 17560073 0 2499999999]),
]

private structure Cert1 where
  i1 : Nat
  w1 : Q3Poly
  i2 : Nat
  w2 : Q3Poly
  det : Q3Poly
  rem : Q3Poly
  N : Nat
  deriving Inhabited

private inductive Bsp1 where
  | leaf (k : Nat) (si sj : Int) (tri : Nat × Nat × Nat) (certs : List Cert1)
  | node (idx : Nat) (l r : Bsp1)

private def bsp1 : Bsp1 :=
  .node 66
    (.node 54
      (.node 26
        (.node 22
          (.leaf 8 (0) (0) (0, 1, 2) [Cert1.mk 7 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] 0 [] [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [] 1, Cert1.mk 0 [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] 2 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [q1] [Q3.mk 414651769 0 9999999999, Q3.mk (-64978333) 0 2499999999, Q3.mk 10182481 0 2499999999] 1, Cert1.mk 2 [Q3.mk 1243955307 0 9999999999, Q3.mk (-194934999) 0 2499999999, Q3.mk 30547443 0 2499999999] 7 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [] 1])
          (.node 23
            (.leaf 2 (0) (0) (0, 3, 4) [Cert1.mk 0 [Q3.mk 86031 3208 99999, Q3.mk 13461 449 299999] 3 [Q3.mk 20363 (-6416) 99999, Q3.mk (-9573) (-449) 149999] [q1] [Q3.mk (-1829187927) 1193642264 9999999999, Q3.mk 1321626843 317488387 29999999999, Q3.mk 20802129 1169645 4999999999] 1, Cert1.mk 7 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] 0 [] [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [] 1, Cert1.mk 8 [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] 0 [] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1])
            (.leaf 2 (0) (0) (0, 4, 5) [Cert1.mk 8 [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] 0 [] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1, Cert1.mk 2 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] 0 [] [q1] [] 1, Cert1.mk 6 [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] 0 [] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1])))
        (.node 41
          (.node 29
            (.node 28
              (.leaf 2 (0) (0) (0, 5, 6) [Cert1.mk 6 [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] 0 [] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1, Cert1.mk 9 [Q3.mk 0 17699 149999, Q3.mk 0 8 374] 0 [] [Q3.mk 0 17699 149999, Q3.mk 0 8 374] [] 1, Cert1.mk 8 [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] 0 [] [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] [] 1])
              (.node 64
                (.leaf 6 (0) (0) (0, 3, 4) [Cert1.mk 10 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1, Cert1.mk 8 [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] 9 [Q3.mk 3475343937 (-404107084) 14999999999, Q3.mk 259558879 (-64296199) 4999999999, Q3.mk (-17665626) (-21789235) 14999999999] [Q3.mk 2100055542 101050429 14999999999, Q3.mk 349916439 64822423 29999999999, Q3.mk (-511065) 3300181 14999999999] [] 1, Cert1.mk 9 [Q3.mk 0 17699 149999, Q3.mk 0 8 374] 0 [] [Q3.mk 0 17699 149999, Q3.mk 0 8 374] [] 1])
                (.leaf 6 (0) (0) (0, 2, 3) [Cert1.mk 2 [Q3.mk 1765845117 46405324 4999999999, Q3.mk 1855415601 56971699 29999999999, Q3.mk (-18781494) 1025965 14999999999] 6 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1, Cert1.mk 2 [Q3.mk 5788836 5664125 312499999, Q3.mk 12963528 24661409 7499999999, Q3.mk 201601 569781 4999999999] 8 [Q3.mk 0 401 3124, Q3.mk 0 449 74999] [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] [Q3.mk (-216558479684) 445967053691 15624999999999, Q3.mk (-2336181949460) 2955757297331 374999999999999, Q3.mk (-315604908850) 56960296427 374999999999999, Q3.mk (-20334228037) (-5378429565) 749999999999999] 1, Cert1.mk 10 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1])))
            (.node 60
              (.node 31
                (.leaf 2 (0) (0) (0, 6, 7) [Cert1.mk 8 [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] 0 [] [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] [] 1, Cert1.mk 9 [Q3.mk (-21291897) 58331866 624999999, Q3.mk (-116230953) 19638730 14999999999, Q3.mk (-718400) (-355159) 2499999999] 10 [Q3.mk 2463659106 (-886188113) 9999999999, Q3.mk 1526910339 (-399429547) 29999999999, Q3.mk 1912939 (-2042512) 2499999999] [Q3.mk 0 2732013 62499999, Q3.mk 0 25953603 2499999999, Q3.mk 0 972983 2499999999] [] 1, Cert1.mk 10 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1])
                (.leaf 5 (0) (0) (0, 2, 3) [Cert1.mk 0 [Q3.mk 1765845117 46405324 4999999999, Q3.mk 1855415601 56971699 29999999999, Q3.mk (-18781494) 1025965 14999999999] 5 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1, Cert1.mk 10 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1, Cert1.mk 9 [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] 0 [] [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] [] 1]))
              (.node 56
                (.node 4
                  (.node 6
                    (.node 8
                      (.leaf 2 (0) (0) (0, 6, 7) [Cert1.mk 8 [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] 0 [] [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] [] 1, Cert1.mk 13 [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999] 0 [] [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999] [] 1, Cert1.mk 9 [Q3.mk (-21291897) 58331866 624999999, Q3.mk (-116230953) 19638730 14999999999, Q3.mk (-718400) (-355159) 2499999999] 13 [Q3.mk 0 2732013 62499999, Q3.mk 0 25953603 2499999999, Q3.mk 0 972983 2499999999] [Q3.mk 2463659106 (-886188113) 9999999999, Q3.mk 1526910339 (-399429547) 29999999999, Q3.mk 1912939 (-2042512) 2499999999] [] 1])
                      (.node 7
                        (.leaf 5 (0) (0) (0, 3, 4) [Cert1.mk 9 [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] 0 [] [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] [] 1, Cert1.mk 14 [Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999] 0 [] [Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999] [] 1, Cert1.mk 10 [Q3.mk (-3274086831) 3985000646 29999999999, Q3.mk (-93735542) 147202901 4999999999, Q3.mk (-4176273) 3677600 3749999999] 12 [Q3.mk 2100055542 101050429 14999999999, Q3.mk 349916439 64822423 29999999999, Q3.mk (-511065) 3300181 14999999999] [Q3.mk 33169416177 (-5057451602) 29999999999, Q3.mk 1009062855 (-1286902049) 29999999999, Q3.mk 1177911 (-3439678) 3749999999] [] 1])
                        (.leaf 0 (0) (0) (0, 4, 5) [Cert1.mk 12 [Q3.mk 128901 (-17699) 99999, Q3.mk 917 (-800) 24999] 0 [] [Q3.mk 128901 (-17699) 99999, Q3.mk 917 (-800) 24999] [] 1, Cert1.mk 14 [Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999] 0 [] [Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999] [] 1, Cert1.mk 13 [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999] 0 [] [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999] [] 1])))
                    (.node 5
                      (.leaf 0 (0) (0) (0, 3, 4) [Cert1.mk 11 [Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999] 0 [] [Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999] [] 1, Cert1.mk 13 [Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999] 0 [] [Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999] [] 1, Cert1.mk 12 [Q3.mk 128901 (-17699) 99999, Q3.mk 917 (-800) 24999] 0 [] [Q3.mk 128901 (-17699) 99999, Q3.mk 917 (-800) 24999] [] 1])
                      (.leaf 4 (0) (1) (0, 6, 7) [Cert1.mk 10 [Q3.mk 117216 (-27323) 299999, Q3.mk (-8553) (-3649) 299999] 0 [] [Q3.mk 117216 (-27323) 299999, Q3.mk (-8553) (-3649) 299999] [] 1, Cert1.mk 13 [Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999] 0 [] [Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999] [] 1, Cert1.mk 11 [Q3.mk (-21291897) 58331866 624999999, Q3.mk (-116230953) 19638730 14999999999, Q3.mk (-718400) (-355159) 2499999999] 13 [Q3.mk (-21291897) 20353557 624999999, Q3.mk (-38743651) 37655591 4999999999, Q3.mk (-431040) 420713 1499999999] [Q3.mk 35213438289 (-8834351906) 29999999999, Q3.mk 1473986667 (-1552113055) 29999999999, Q3.mk 1111037 (-1319574) 1249999999] [] 1])))
                  (.node 57
                    (.leaf 4 (0) (1) (0, 6, 7) [Cert1.mk 10 [Q3.mk 117216 (-27323) 299999, Q3.mk (-8553) (-3649) 299999] 0 [] [Q3.mk 117216 (-27323) 299999, Q3.mk (-8553) (-3649) 299999] [] 1, Cert1.mk 11 [Q3.mk (-21291897) 58331866 624999999, Q3.mk (-116230953) 19638730 14999999999, Q3.mk (-718400) (-355159) 2499999999] 12 [Q3.mk 35213438289 (-8834351906) 29999999999, Q3.mk 1473986667 (-1552113055) 29999999999, Q3.mk 1111037 (-1319574) 1249999999] [Q3.mk (-21291897) 20353557 624999999, Q3.mk (-38743651) 37655591 4999999999, Q3.mk (-431040) 420713 1499999999] [] 1, Cert1.mk 12 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1])
                    (.node 67
                      (.node 2
                        (.node 3
                          (.leaf 0 (0) (0) (0, 2, 3) [Cert1.mk 14 [Q3.mk 67322 (-17699) 99999, Q3.mk 239 (-800) 24999] 0 [] [Q3.mk 67322 (-17699) 99999, Q3.mk 239 (-800) 24999] [] 1, Cert1.mk 15 [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999] 0 [] [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999] [] 1, Cert1.mk 11 [Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999] 0 [] [Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999] [] 1])
                          (.leaf 7 (1) (0) (0, 3, 4) [Cert1.mk 13 [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] 0 [] [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] [] 1, Cert1.mk 15 [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999] 0 [] [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999] [] 1, Cert1.mk 14 [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] 15 [Q3.mk 3529749471 (-512049769) 29999999999, Q3.mk 25015141 (-28910605) 4999999999, Q3.mk (-2549781) (-1828000) 3749999999] [Q3.mk 1141535337 (-155178613) 3749999999, Q3.mk 163905354 (-32066569) 1874999999, Q3.mk 7302071 (-4047837) 2499999999] [] 1]))
                        (.node 43
                          (.node 44
                            (.node 0
                              (.node 46
                                (.node 64
                                  (.leaf 6 (0) (0) (0, 3, 4) [Cert1.mk 19 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1, Cert1.mk 17 [Q3.mk 0 323 5999, Q3.mk 0 917 49999] 0 [] [Q3.mk 0 323 5999, Q3.mk 0 917 49999] [] 1, Cert1.mk 8 [Q3.mk (-3625736274) 3493318403 29999999999, Q3.mk (-595049565) 673365061 29999999999, Q3.mk (-11327433) 4519381 14999999999] 11 [Q3.mk 2100055542 101050429 14999999999, Q3.mk 349916439 64822423 29999999999, Q3.mk (-511065) 3300181 14999999999] [Q3.mk 30335618790 (-3039736141) 29999999999, Q3.mk 208103334 (-291232933) 14999999999, Q3.mk 17149812 (-4900613) 14999999999] [] 1])
                                  (.leaf 6 (0) (0) (0, 2, 3) [Cert1.mk 2 [Q3.mk 1765845117 46405324 4999999999, Q3.mk 1855415601 56971699 29999999999, Q3.mk (-18781494) 1025965 14999999999] 6 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1, Cert1.mk 18 [Q3.mk 0 401 3124, Q3.mk 0 449 74999] 0 [] [Q3.mk 0 401 3124, Q3.mk 0 449 74999] [] 1, Cert1.mk 19 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1]))
                                (.leaf 3 (1) (0) (0, 6, 7) [Cert1.mk 16 [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] 0 [] [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] [] 1, Cert1.mk 17 [Q3.mk (-21291897) 58331866 624999999, Q3.mk (-116230953) 19638730 14999999999, Q3.mk (-718400) (-355159) 2499999999] 18 [Q3.mk 4116890487 343071821 29999999999, Q3.mk 964497087 64083169 29999999999, Q3.mk (-871243) (-2987785) 2499999999] [Q3.mk 0 9025307 312499999, Q3.mk 0 12728791 1499999999, Q3.mk 0 2497787 7499999999] [] 1, Cert1.mk 18 [Q3.mk 0 401 3124, Q3.mk 0 449 74999] 0 [] [Q3.mk 0 401 3124, Q3.mk 0 449 74999] [] 1]))
                              (.node 1
                                (.leaf 0 (0) (0) (0, 1, 2) [Cert1.mk 17 [Q3.mk 0 323 5999, Q3.mk 0 917 49999] 0 [] [Q3.mk 0 323 5999, Q3.mk 0 917 49999] [] 1, Cert1.mk 18 [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] 0 [] [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] [] 1, Cert1.mk 14 [Q3.mk 67322 (-17699) 99999, Q3.mk 239 (-800) 24999] 0 [] [Q3.mk 67322 (-17699) 99999, Q3.mk 239 (-800) 24999] [] 1])
                                (.leaf 3 (1) (0) (0, 6, 7) [Cert1.mk 16 [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] 0 [] [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] [] 1, Cert1.mk 18 [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] 0 [] [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] [] 1, Cert1.mk 17 [Q3.mk (-21291897) 58331866 624999999, Q3.mk (-116230953) 19638730 14999999999, Q3.mk (-718400) (-355159) 2499999999] 18 [Q3.mk 0 9025307 312499999, Q3.mk 0 12728791 1499999999, Q3.mk 0 2497787 7499999999] [Q3.mk 4116890487 343071821 29999999999, Q3.mk 964497087 64083169 29999999999, Q3.mk (-871243) (-2987785) 2499999999] [] 1])))
                            (.leaf 3 (1) (0) (0, 5, 6) [Cert1.mk 7 [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999] 0 [] [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999] [] 1, Cert1.mk 15 [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] 0 [] [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] [] 1, Cert1.mk 16 [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] 0 [] [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] [] 1]))
                          (.leaf 7 (1) (0) (0, 3, 4) [Cert1.mk 13 [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] 0 [] [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] [] 1, Cert1.mk 14 [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] 15 [Q3.mk 1141535337 (-155178613) 3749999999, Q3.mk 163905354 (-32066569) 1874999999, Q3.mk 7302071 (-4047837) 2499999999] [Q3.mk 3529749471 (-512049769) 29999999999, Q3.mk 25015141 (-28910605) 4999999999, Q3.mk (-2549781) (-1828000) 3749999999] [] 1, Cert1.mk 15 [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] 0 [] [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] [] 1])))
                      (.leaf 7 (1) (0) (0, 2, 3) [Cert1.mk 4 [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] 0 [] [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] [] 1, Cert1.mk 12 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1, Cert1.mk 13 [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] 0 [] [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] [] 1]))))
                (.node 55
                  (.leaf 5 (0) (0) (0, 3, 4) [Cert1.mk 9 [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] 0 [] [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] [] 1, Cert1.mk 10 [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] 11 [Q3.mk 3475343937 (-404107084) 14999999999, Q3.mk 259558879 (-64296199) 4999999999, Q3.mk (-17665626) (-21789235) 14999999999] [Q3.mk 2100055542 101050429 14999999999, Q3.mk 349916439 64822423 29999999999, Q3.mk (-511065) 3300181 14999999999] [] 1, Cert1.mk 11 [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999] 0 [] [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999] [] 1])
                  (.leaf 4 (0) (1) (0, 5, 6) [Cert1.mk 5 [Q3.mk 25315 (-1604) 49999, Q3.mk (-5739) (-449) 299999] 0 [] [Q3.mk 25315 (-1604) 49999, Q3.mk (-5739) (-449) 299999] [] 1, Cert1.mk 11 [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999] 0 [] [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999] [] 1, Cert1.mk 10 [Q3.mk 117216 (-27323) 299999, Q3.mk (-8553) (-3649) 299999] 0 [] [Q3.mk 117216 (-27323) 299999, Q3.mk (-8553) (-3649) 299999] [] 1])))))
          (.node 38
            (.leaf 3 (1) (0) (0, 4, 5) [Cert1.mk 8 [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] 0 [] [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] [] 1, Cert1.mk 4 [Q3.mk 1883226997 56783204 4999999999, Q3.mk 1841510115 77488649 29999999999, Q3.mk (-5685) 449 4687499] 7 [Q3.mk 0 14195801 624999999, Q3.mk 0 77488649 14999999999, Q3.mk 0 449 2343749] [Q3.mk 1765845117 46405324 4999999999, Q3.mk 1855415601 56971699 29999999999, Q3.mk (-18781494) 1025965 14999999999] [] 1, Cert1.mk 7 [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999] 0 [] [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999] [] 1])
            (.leaf 3 (1) (0) (0, 3, 4) [Cert1.mk 0 [Q3.mk 20363 (-6416) 99999, Q3.mk (-9573) (-449) 149999] 2 [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [q1] [Q3.mk (-1829187927) 1193642264 9999999999, Q3.mk 1321626843 317488387 29999999999, Q3.mk 20802129 1169645 4999999999] 1, Cert1.mk 1 [Q3.mk 693665595 (-195973512) 9999999999, Q3.mk (-85022967) 52277381 9999999999, Q3.mk (-20744691) 1432759 4999999999] 4 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] [Q3.mk (-14125112510985) 8615714157064 999999999999999, Q3.mk 18474889512933 (-8138563964623) 2999999999999999, Q3.mk 113336891352 (-5772971839) 374999999999999, Q3.mk (-198588926943) 4546144307 749999999999999] 1, Cert1.mk 8 [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] 0 [] [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] [] 1]))))
      (.node 51
        (.node 52
          (.leaf 8 (0) (1) (0, 1, 2) [Cert1.mk 3 [Q3.mk 2581152791 (-195973512) 9999999999, Q3.mk (-977507725) 52277381 9999999999, Q3.mk 26411907 1432759 4999999999] 6 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [] 1, Cert1.mk 0 [Q3.mk 1243955307 0 9999999999, Q3.mk (-194934999) 0 2499999999, Q3.mk 30547443 0 2499999999] 7 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [] 1, Cert1.mk 7 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] 0 [] [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [] 1])
          (.node 53
            (.leaf 4 (0) (1) (0, 4, 5) [Cert1.mk 8 [Q3.mk 86031 (-3208) 99999, Q3.mk 13461 (-449) 299999] 0 [] [Q3.mk 86031 (-3208) 99999, Q3.mk 13461 (-449) 299999] [] 1, Cert1.mk 0 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] 0 [] [q1] [] 1, Cert1.mk 5 [Q3.mk 25315 (-1604) 49999, Q3.mk (-5739) (-449) 299999] 0 [] [Q3.mk 25315 (-1604) 49999, Q3.mk (-5739) (-449) 299999] [] 1])
            (.leaf 4 (0) (1) (0, 3, 4) [Cert1.mk 6 [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] 0 [] [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [] 1, Cert1.mk 7 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] 0 [] [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [] 1, Cert1.mk 8 [Q3.mk 86031 (-3208) 99999, Q3.mk 13461 (-449) 299999] 0 [] [Q3.mk 86031 (-3208) 99999, Q3.mk 13461 (-449) 299999] [] 1])))
        (.leaf 4 (0) (1) (0, 2, 3) [Cert1.mk 4 [Q3.mk 68408487 0 78124999, Q3.mk (-654759) 0 31249999, Q3.mk (-1071) 0 156249999] 5 [Q3.mk 474900165 (-180573508) 2499999999, Q3.mk 544702401 (-94788601) 14999999999, Q3.mk 175527 (-2064053) 14999999999] [Q3.mk 474900165 180573508 2499999999, Q3.mk 544702401 94788601 14999999999, Q3.mk 175527 2064053 14999999999] [] 1, Cert1.mk 3 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] 0 [] [q1] [] 1, Cert1.mk 6 [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] 0 [] [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [] 1])))
    (.node 15
      (.node 35
        (.node 50
          (.leaf 4 (0) (1) (0, 2, 3) [Cert1.mk 7 [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] 0 [] [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [] 1, Cert1.mk 3 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] 0 [] [q1] [] 1, Cert1.mk 4 [Q3.mk 11074991517 (-1258966768) 9999999999, Q3.mk (-176308194) (-132605503) 14999999999, Q3.mk (-74858283) (-2076176) 14999999999] 5 [Q3.mk (-138733119) 167172088 1999999999, Q3.mk 255068901 267065851 29999999999, Q3.mk 20744691 1166951 4999999999] [Q3.mk 1765845117 (-46405324) 4999999999, Q3.mk 1855415601 (-56971699) 29999999999, Q3.mk (-18781494) (-1025965) 14999999999] [] 1])
          (.node 58
            (.node 62
              (.node 11
                (.node 12
                  (.node 49
                    (.leaf 4 (0) (1) (0, 1, 2) [Cert1.mk 11 [Q3.mk 1589050014 (-10183763) 14999999999, Q3.mk 117454533 36388715 29999999999, Q3.mk (-1607155) 959673 4999999999] 12 [Q3.mk 3708485337 (-620714452) 14999999999, Q3.mk 434490267 (-128266276) 7499999999, Q3.mk (-4653343) (-8095674) 4999999999] [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] [] 1, Cert1.mk 12 [Q3.mk 0 17699 149999, Q3.mk 0 8 374] 0 [] [Q3.mk 0 17699 149999, Q3.mk 0 8 374] [] 1, Cert1.mk 7 [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] 0 [] [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [] 1])
                    (.leaf 6 (0) (1) (0, 1, 2) [Cert1.mk 12 [Q3.mk 0 17699 149999, Q3.mk 0 8 374] 0 [] [Q3.mk 0 17699 149999, Q3.mk 0 8 374] [] 1, Cert1.mk 11 [Q3.mk 0 323 5999, Q3.mk 0 917 49999] 0 [] [Q3.mk 0 323 5999, Q3.mk 0 917 49999] [] 1, Cert1.mk 9 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1]))
                  (.node 14
                    (.leaf 4 (0) (1) (0, 1, 2) [Cert1.mk 12 [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999] 0 [] [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999] [] 1, Cert1.mk 11 [Q3.mk 1589050014 (-10183763) 14999999999, Q3.mk 117454533 36388715 29999999999, Q3.mk (-1607155) 959673 4999999999] 12 [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] [Q3.mk 3708485337 (-620714452) 14999999999, Q3.mk 434490267 (-128266276) 7499999999, Q3.mk (-4653343) (-8095674) 4999999999] [] 1, Cert1.mk 7 [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] 0 [] [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [] 1])
                    (.node 13
                      (.leaf 1 (1) (0) (0, 3, 4) [Cert1.mk 13 [Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999] 0 [] [Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999] [] 1, Cert1.mk 12 [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999] 0 [] [Q3.mk 159591 (-22511) 149999, Q3.mk (-1895) (-2283) 99999] [] 1, Cert1.mk 5 [Q3.mk 3313 0 19999, Q3.mk (-4207) 0 49999] 0 [] [Q3.mk 3313 0 19999, Q3.mk (-4207) 0 49999] [] 1])
                      (.leaf 1 (1) (0) (0, 2, 3) [Cert1.mk 10 [Q3.mk 89829 (-9624) 99999, Q3.mk 6519 (-449) 99999] 0 [] [Q3.mk 89829 (-9624) 99999, Q3.mk 6519 (-449) 99999] [] 1, Cert1.mk 11 [Q3.mk 0 323 5999, Q3.mk 0 917 49999] 0 [] [Q3.mk 0 323 5999, Q3.mk 0 917 49999] [] 1, Cert1.mk 13 [Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999] 0 [] [Q3.mk 269487 (-45022) 299999, Q3.mk 6519 (-2283) 99999] [] 1]))))
                (.node 9
                  (.node 10
                    (.leaf 1 (1) (0) (0, 1, 2) [Cert1.mk 11 [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999] 0 [] [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999] [] 1, Cert1.mk 12 [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] 0 [] [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] [] 1, Cert1.mk 10 [Q3.mk 89829 (-9624) 99999, Q3.mk 6519 (-449) 99999] 0 [] [Q3.mk 89829 (-9624) 99999, Q3.mk 6519 (-449) 99999] [] 1])
                    (.leaf 3 (1) (1) (0, 1, 2) [Cert1.mk 12 [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] 0 [] [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] [] 1, Cert1.mk 11 [Q3.mk 1589050014 (-10183763) 14999999999, Q3.mk 117454533 36388715 29999999999, Q3.mk (-1607155) 959673 4999999999] 12 [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] [Q3.mk 3708485337 (-620714452) 14999999999, Q3.mk 434490267 (-128266276) 7499999999, Q3.mk (-4653343) (-8095674) 4999999999] [] 1, Cert1.mk 6 [Q3.mk 13941 (-1604) 24999, Q3.mk 27 (-449) 149999] 0 [] [Q3.mk 13941 (-1604) 24999, Q3.mk 27 (-449) 149999] [] 1]))
                  (.node 34
                    (.leaf 5 (1) (0) (0, 1, 2) [Cert1.mk 12 [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] 0 [] [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] [] 1, Cert1.mk 11 [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999] 0 [] [Q3.mk 67521 8075 299999, Q3.mk 5563 917 99999] [] 1, Cert1.mk 8 [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] 0 [] [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] [] 1])
                    (.leaf 3 (1) (1) (0, 1, 2) [Cert1.mk 11 [Q3.mk 1589050014 (-10183763) 14999999999, Q3.mk 117454533 36388715 29999999999, Q3.mk (-1607155) 959673 4999999999] 12 [Q3.mk 3708485337 (-620714452) 14999999999, Q3.mk 434490267 (-128266276) 7499999999, Q3.mk (-4653343) (-8095674) 4999999999] [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] [] 1, Cert1.mk 12 [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] 0 [] [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] [] 1, Cert1.mk 6 [Q3.mk 13941 (-1604) 24999, Q3.mk 27 (-449) 149999] 0 [] [Q3.mk 13941 (-1604) 24999, Q3.mk 27 (-449) 149999] [] 1]))))
              (.leaf 6 (0) (1) (0, 2, 3) [Cert1.mk 9 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1, Cert1.mk 6 [Q3.mk 0 2732013 62499999, Q3.mk 0 25953603 2499999999, Q3.mk 0 972983 2499999999] 9 [Q3.mk 0 1967707 19531249, Q3.mk 0 1057987 468749999, Q3.mk 0 (-53431) 468749999] [Q3.mk 474900165 (-180573508) 2499999999, Q3.mk 544702401 (-94788601) 14999999999, Q3.mk 175527 (-2064053) 14999999999] [] 1, Cert1.mk 3 [Q3.mk 1858466493 (-62875196) 4999999999, Q3.mk 1907269713 (-98749919) 29999999999, Q3.mk (-18176691) (-1892984) 14999999999] 7 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [] 1]))
            (.leaf 5 (1) (0) (0, 2, 3) [Cert1.mk 8 [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] 0 [] [Q3.mk 34065 (-3208) 99999, Q3.mk 19503 (-449) 299999] [] 1, Cert1.mk 5 [Q3.mk 0 2732013 62499999, Q3.mk 0 25953603 2499999999, Q3.mk 0 972983 2499999999] 8 [Q3.mk (-11577672) 49306559 624999999, Q3.mk (-25927056) (-44005225) 14999999999, Q3.mk (-604803) (-4628741) 14999999999] [Q3.mk 3152646261 (-722294032) 9999999999, Q3.mk 1222035624 (-94788601) 14999999999, Q3.mk 63872430 (-2064053) 14999999999] [] 1, Cert1.mk 1 [Q3.mk 1858466493 (-62875196) 4999999999, Q3.mk 1907269713 (-98749919) 29999999999, Q3.mk (-18176691) (-1892984) 14999999999] 6 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [] 1])))
        (.node 40
          (.node 45
            (.node 48
              (.leaf 6 (0) (1) (0, 2, 3) [Cert1.mk 6 [Q3.mk 138733119 167172088 1999999999, Q3.mk (-255068901) 267065851 29999999999, Q3.mk (-20744691) 1166951 4999999999] 7 [Q3.mk 474900165 (-180573508) 2499999999, Q3.mk 544702401 (-94788601) 14999999999, Q3.mk 175527 (-2064053) 14999999999] [Q3.mk 3481966853 (-56783204) 4999999999, Q3.mk (-1397498301) (-77488649) 29999999999, Q3.mk 570687 (-44900) 468749999] [] 1, Cert1.mk 9 [Q3.mk 0 401 3124, Q3.mk 0 449 74999] 0 [] [Q3.mk 0 401 3124, Q3.mk 0 449 74999] [] 1, Cert1.mk 3 [Q3.mk 474900165 71292988 2499999999, Q3.mk 544702401 (-60933017) 14999999999, Q3.mk 175527 (-3773845) 14999999999] 6 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [Q3.mk 13941 (-1604) 24999, Q3.mk 27 (-449) 149999] [Q3.mk (-217229930124) 190434966165 15624999999999, Q3.mk (-233118421096) 362310941763 124999999999999, Q3.mk (-62424527921) 82086883299 749999999999999, Q3.mk (-926759797) 26270541 749999999999999] 1])
              (.leaf 3 (1) (1) (0, 6, 7) [Cert1.mk 8 [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] 0 [] [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] [] 1, Cert1.mk 3 [Q3.mk (-21291897) 58331866 624999999, Q3.mk (-116230953) 19638730 14999999999, Q3.mk (-718400) (-355159) 2499999999] 9 [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] [Q3.mk 0 401 3124, Q3.mk 0 449 74999] [Q3.mk 70173234798 (-8538050697) 3906249999999, Q3.mk 17033069282 (-9361445651) 15624999999999, Q3.mk (-11690511526) (-31223662499) 749999999999999, Q3.mk (-478399173) (-322561600) 374999999999999] 1, Cert1.mk 9 [Q3.mk 0 401 3124, Q3.mk 0 449 74999] 0 [] [Q3.mk 0 401 3124, Q3.mk 0 449 74999] [] 1]))
            (.node 42
              (.leaf 3 (1) (1) (0, 5, 6) [Cert1.mk 9 [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999] 0 [] [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999] [] 1, Cert1.mk 1 [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] 3 [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999] [q1] [Q3.mk 0 82247253 1249999999, Q3.mk 0 29793897 2499999999, Q3.mk 0 3 781249] 1, Cert1.mk 8 [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] 0 [] [Q3.mk 201966 1549 299999, Q3.mk 1434 (-1151) 149999] [] 1])
              (.leaf 3 (1) (1) (0, 4, 5) [Cert1.mk 7 [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] 0 [] [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] [] 1, Cert1.mk 1 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] 3 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] [q1] [] 1, Cert1.mk 9 [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999] 0 [] [Q3.mk 13941 1604 24999, Q3.mk 27 449 149999] [] 1])))
          (.node 36
            (.leaf 3 (1) (1) (0, 2, 3) [Cert1.mk 6 [Q3.mk 13941 (-1604) 24999, Q3.mk 27 (-449) 149999] 0 [] [Q3.mk 13941 (-1604) 24999, Q3.mk 27 (-449) 149999] [] 1, Cert1.mk 1 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] 0 [] [q1] [] 1, Cert1.mk 8 [Q3.mk 20363 (-6416) 99999, Q3.mk (-9573) (-449) 149999] 0 [] [Q3.mk 20363 (-6416) 99999, Q3.mk (-9573) (-449) 149999] [] 1])
            (.node 39
              (.leaf 3 (1) (1) (0, 3, 4) [Cert1.mk 8 [Q3.mk 20363 (-6416) 99999, Q3.mk (-9573) (-449) 149999] 0 [] [Q3.mk 20363 (-6416) 99999, Q3.mk (-9573) (-449) 149999] [] 1, Cert1.mk 9 [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] 0 [] [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] [] 1, Cert1.mk 7 [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] 0 [] [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] [] 1])
              (.leaf 8 (1) (1) (0, 1, 2) [Cert1.mk 1 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] 3 [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] [q1] [Q3.mk 414651769 0 9999999999, Q3.mk (-64978333) 0 2499999999, Q3.mk 10182481 0 2499999999] 1, Cert1.mk 9 [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] 0 [] [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] [] 1, Cert1.mk 1 [Q3.mk 2581152791 (-195973512) 9999999999, Q3.mk (-977507725) 52277381 9999999999, Q3.mk 26411907 1432759 4999999999] 8 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [] 1])))))
      (.node 25
        (.node 19
          (.node 16
            (.node 18
              (.leaf 7 (1) (0) (0, 1, 2) [Cert1.mk 9 [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999] 0 [] [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999] [] 1, Cert1.mk 8 [Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999] 0 [] [Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999] [] 1, Cert1.mk 4 [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] 0 [] [Q3.mk 34065 3208 99999, Q3.mk 19503 449 299999] [] 1])
              (.leaf 2 (1) (0) (0, 1, 2) [Cert1.mk 8 [Q3.mk 1589050014 (-10183763) 14999999999, Q3.mk 117454533 36388715 29999999999, Q3.mk (-1607155) 959673 4999999999] 9 [Q3.mk 3708485337 (-620714452) 14999999999, Q3.mk 434490267 (-128266276) 7499999999, Q3.mk (-4653343) (-8095674) 4999999999] [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] [] 1, Cert1.mk 9 [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999] 0 [] [Q3.mk 34674 17699 299999, Q3.mk 1407 1600 149999] [] 1, Cert1.mk 7 [Q3.mk 25315 1604 49999, Q3.mk (-5739) 449 299999] 0 [] [Q3.mk 25315 1604 49999, Q3.mk (-5739) 449 299999] [] 1]))
            (.node 17
              (.leaf 1 (1) (0) (0, 4, 5) [Cert1.mk 5 [Q3.mk 3313 0 19999, Q3.mk (-4207) 0 49999] 0 [] [Q3.mk 3313 0 19999, Q3.mk (-4207) 0 49999] [] 1, Cert1.mk 8 [Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999] 0 [] [Q3.mk 67521 (-8075) 299999, Q3.mk 5563 (-917) 99999] [] 1, Cert1.mk 9 [Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999] 0 [] [Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999] [] 1])
              (.leaf 2 (1) (0) (0, 1, 2) [Cert1.mk 9 [Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999] 0 [] [Q3.mk 117216 (-8075) 299999, Q3.mk (-2851) (-917) 99999] [] 1, Cert1.mk 8 [Q3.mk 1589050014 (-10183763) 14999999999, Q3.mk 117454533 36388715 29999999999, Q3.mk (-1607155) 959673 4999999999] 9 [Q3.mk 0 163894081 4999999999, Q3.mk 0 41970469 2999999999, Q3.mk 0 10191019 7499999999] [Q3.mk 3708485337 (-620714452) 14999999999, Q3.mk 434490267 (-128266276) 7499999999, Q3.mk (-4653343) (-8095674) 4999999999] [] 1, Cert1.mk 7 [Q3.mk 25315 1604 49999, Q3.mk (-5739) 449 299999] 0 [] [Q3.mk 25315 1604 49999, Q3.mk (-5739) 449 299999] [] 1])))
          (.node 20
            (.node 37
              (.node 38
                (.leaf 3 (1) (0) (0, 4, 5) [Cert1.mk 10 [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] 0 [] [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] [] 1, Cert1.mk 8 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] 0 [] [Q3.mk 35401 0 99999, Q3.mk 8 0 124] [] 1, Cert1.mk 4 [Q3.mk 22680271 0 499999999, Q3.mk 46768883 0 2499999999, Q3.mk (-1930423) 0 4999999999] 7 [Q3.mk 1765845117 46405324 4999999999, Q3.mk 1855415601 56971699 29999999999, Q3.mk (-18781494) 1025965 14999999999] [Q3.mk 1765845117 (-46405324) 4999999999, Q3.mk 1855415601 (-56971699) 29999999999, Q3.mk (-18781494) (-1025965) 14999999999] [] 1])
                (.leaf 3 (1) (0) (0, 3, 4) [Cert1.mk 0 [Q3.mk 20363 (-6416) 99999, Q3.mk (-9573) (-449) 149999] 2 [Q3.mk 53197 (-1604) 49999, Q3.mk (-5685) (-449) 299999] [q1] [Q3.mk (-1829187927) 1193642264 9999999999, Q3.mk 1321626843 317488387 29999999999, Q3.mk 20802129 1169645 4999999999] 1, Cert1.mk 9 [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] 0 [] [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] [] 1, Cert1.mk 10 [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] 0 [] [Q3.mk 20363 6416 99999, Q3.mk (-9573) 449 149999] [] 1]))
              (.leaf 8 (1) (0) (0, 1, 2) [Cert1.mk 8 [Q3.mk 1243955307 0 9999999999, Q3.mk (-194934999) 0 2499999999, Q3.mk 30547443 0 2499999999] 9 [Q3.mk 720870563 0 9999999999, Q3.mk (-47802991) 0 4999999999, Q3.mk (-3191) 0 781249] [Q3.mk 720870563 0 9999999999, Q3.mk (-47802991) 0 4999999999, Q3.mk (-3191) 0 781249] [] 1, Cert1.mk 9 [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] 0 [] [Q3.mk 20363 0 49999, Q3.mk (-3191) 0 24999] [] 1, Cert1.mk 1 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] 2 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [q1] [Q3.mk 414651769 0 9999999999, Q3.mk (-64978333) 0 2499999999, Q3.mk 10182481 0 2499999999] 1]))
            (.node 21
              (.leaf 2 (1) (0) (0, 2, 3) [Cert1.mk 7 [Q3.mk 25315 1604 49999, Q3.mk (-5739) 449 299999] 0 [] [Q3.mk 25315 1604 49999, Q3.mk (-5739) 449 299999] [] 1, Cert1.mk 8 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] 0 [] [Q3.mk 35401 0 99999, Q3.mk 8 0 124] [] 1, Cert1.mk 9 [Q3.mk 86031 3208 99999, Q3.mk 13461 449 299999] 0 [] [Q3.mk 86031 3208 99999, Q3.mk 13461 449 299999] [] 1])
              (.node 24
                (.leaf 8 (1) (0) (0, 1, 2) [Cert1.mk 10 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] 0 [] [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [] 1, Cert1.mk 8 [Q3.mk 2581152791 (-195973512) 9999999999, Q3.mk (-977507725) 52277381 9999999999, Q3.mk 26411907 1432759 4999999999] 9 [Q3.mk 720870563 0 9999999999, Q3.mk (-47802991) 0 4999999999, Q3.mk (-3191) 0 781249] [Q3.mk 1883226997 (-56783204) 4999999999, Q3.mk 1841510115 (-77488649) 29999999999, Q3.mk (-5685) (-449) 4687499] [] 1, Cert1.mk 1 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] 2 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [q1] [Q3.mk 414651769 0 9999999999, Q3.mk (-64978333) 0 2499999999, Q3.mk 10182481 0 2499999999] 1])
                (.leaf 2 (1) (0) (0, 3, 4) [Cert1.mk 9 [Q3.mk 86031 3208 99999, Q3.mk 13461 449 299999] 0 [] [Q3.mk 86031 3208 99999, Q3.mk 13461 449 299999] [] 1, Cert1.mk 10 [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] 0 [] [Q3.mk 20363 0 99999, Q3.mk (-3191) 0 49999] [] 1, Cert1.mk 6 [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] 0 [] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1])))))
        (.node 30
          (.node 27
            (.leaf 2 (1) (0) (0, 4, 5) [Cert1.mk 6 [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] 0 [] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1, Cert1.mk 2 [Q3.mk 35401 0 99999, Q3.mk 8 0 124] 0 [] [q1] [] 1, Cert1.mk 8 [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] 0 [] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1])
            (.leaf 2 (1) (0) (0, 5, 6) [Cert1.mk 8 [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] 0 [] [Q3.mk 53197 1604 49999, Q3.mk (-5685) 449 299999] [] 1, Cert1.mk 1 [Q3.mk 0 17699 149999, Q3.mk 0 8 374] 2 [Q3.mk 34674 (-17699) 299999, Q3.mk 1407 (-1600) 149999] [q1] [Q3.mk 0 82247253 1249999999, Q3.mk 0 29793897 2499999999, Q3.mk 0 3 781249] 1, Cert1.mk 7 [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] 0 [] [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] [] 1]))
          (.node 33
            (.leaf 2 (1) (0) (0, 6, 7) [Cert1.mk 7 [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] 0 [] [Q3.mk 159591 (-12887) 149999, Q3.mk (-5685) (-5951) 299999] [] 1, Cert1.mk 1 [Q3.mk 33317241852 (-7728115861) 29999999999, Q3.mk 176625051 (-754348829) 29999999999, Q3.mk (-8661044) (-1269249) 4999999999] 5 [Q3.mk 201966 (-36947) 299999, Q3.mk 478 (-683) 49999] [Q3.mk 89829 (-9624) 99999, Q3.mk 6519 (-449) 99999] [Q3.mk (-248906495252) 495700873379 31249999999999, Q3.mk (-2747570069396) 3342726191843 749999999999999, Q3.mk (-174460707788) 42636823445 374999999999999, Q3.mk (-10904872878) (-2089351007) 749999999999999] 1, Cert1.mk 8 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1])
            (.leaf 5 (1) (0) (0, 2, 3) [Cert1.mk 5 [Q3.mk 138733119 167172088 1999999999, Q3.mk (-255068901) 267065851 29999999999, Q3.mk (-20744691) 1166951 4999999999] 6 [Q3.mk 3152646261 (-722294032) 9999999999, Q3.mk 1222035624 (-94788601) 14999999999, Q3.mk 63872430 (-2064053) 14999999999] [Q3.mk 9801958345 (-629483384) 9999999999, Q3.mk 712986201 (-132605503) 29999999999, Q3.mk 61714563 (-1038088) 14999999999] [] 1, Cert1.mk 8 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] 0 [] [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [] 1, Cert1.mk 1 [Q3.mk 2967403509 66610912 9999999999, Q3.mk 598054284 (-69396913) 7499999999, Q3.mk 63267627 (-6692794) 14999999999] 5 [Q3.mk 0 401 6249, Q3.mk 0 449 149999] [Q3.mk 89829 (-9624) 99999, Q3.mk 6519 (-449) 99999] [Q3.mk (-868919720496) 1264211150661 62499999999999, Q3.mk (-932473684384) 3085372911591 499999999999999, Q3.mk (-62424527921) 387800753832 749999999999999, Q3.mk (-926759797) 9559573690 749999999999999] 1])))))

private def toUv1 (p : Q3Poly × Q3Poly) : Q3Poly × Q3Poly :=
  (Q3Poly.scale (Q3.mk 0 2 2) p.1, Q3Poly.sub p.2 (Q3Poly.scale (Q3.mk 0 1 2) p.1))

private def checkBsp1 (node : Bsp1) (path : List (Q3Poly × Q3Poly × Q3Poly)) : Bool :=
  match node with
  | .leaf k si sj (v0, v1, v2) certs =>
    let raw := (polys1.getD k (0, [])).2
    let shU := Q3Poly.scale (Q3.mk si 0 0) H1
    let shV := Q3Poly.scale (Q3.mk sj 0 0) H1
    let uvpts := raw.map fun p =>
      let q := toUv1 p
      (Q3Poly.add q.1 shU, Q3Poly.add q.2 shV)
    let a := uvpts.getD v0 ([], []); let b := uvpts.getD v1 ([], []); let c := uvpts.getD v2 ([], [])
    let tri := [a, b, c]
    let orient := Q3Poly.sub (Q3Poly.mul (Q3Poly.sub b.1 a.1) (Q3Poly.sub c.2 a.2))
                             (Q3Poly.mul (Q3Poly.sub b.2 a.2) (Q3Poly.sub c.1 a.1))
    k < 9 && v0 < raw.length && v1 < raw.length && v2 < raw.length &&
    quadPos orient && certs.length == 3 &&
    ([0, 1, 2] : List Nat).all fun e =>
      let p := tri.getD e ([], []); let q := tri.getD ((e + 1) % 3) ([], [])
      let ea := Q3Poly.neg (Q3Poly.sub q.2 p.2)
      let eb := Q3Poly.sub q.1 p.1
      let ec := Q3Poly.neg (Q3Poly.add (Q3Poly.mul ea p.1) (Q3Poly.mul eb p.2))
      let ct := certs.getD e default
      let c1 := path.getD ct.i1 ([], [], [])
      let c2 := path.getD ct.i2 ([], [], [])
      ct.det.homPos ct.N && ct.w1.homNonneg ct.N && ct.w2.homNonneg ct.N && ct.rem.homNonneg ct.N &&
      Q3Poly.eqPoly (Q3Poly.mul ct.det ea) (Q3Poly.add (Q3Poly.mul ct.w1 c1.1) (Q3Poly.mul ct.w2 c2.1)) &&
      Q3Poly.eqPoly (Q3Poly.mul ct.det eb) (Q3Poly.add (Q3Poly.mul ct.w1 c1.2.1) (Q3Poly.mul ct.w2 c2.2.1)) &&
      Q3Poly.eqPoly (Q3Poly.mul ct.det ec) (Q3Poly.add (Q3Poly.add (Q3Poly.mul ct.w1 c1.2.2) (Q3Poly.mul ct.w2 c2.2.2)) ct.rem)
  | .node idx l r =>
    match lines1[idx]? with
    | some ln =>
      checkBsp1 l (path ++ [(Q3Poly.neg ln.1, Q3Poly.neg ln.2.1, Q3Poly.neg ln.2.2)]) &&
      checkBsp1 r (path ++ [ln])
    | none => false

private def base1Path : List (Q3Poly × Q3Poly × Q3Poly) :=
  [([q1], [], []), ([Q3.neg q1], [], H1), ([], [q1], []), ([], [Q3.neg q1], H1)]

private theorem ok_bsp1_l : (match bsp1 with
    | .node idx l _ => match lines1[idx]? with
      | some ln => checkBsp1 l (base1Path ++ [(Q3Poly.neg ln.1, Q3Poly.neg ln.2.1, Q3Poly.neg ln.2.2)])
      | none => false
    | .leaf _ _ _ _ _ => false) = true := by decide

private theorem ok_bsp1_r : (match bsp1 with
    | .node idx _ r => match lines1[idx]? with
      | some ln => checkBsp1 r (base1Path ++ [ln])
      | none => false
    | .leaf _ _ _ _ _ => false) = true := by decide

private lemma ok_bsp1 : checkBsp1 bsp1 base1Path = true := by
  have hl := ok_bsp1_l; have hr := ok_bsp1_r
  cases hb : bsp1 with
  | leaf _ _ _ _ _ => rw [hb] at hl; simp at hl
  | node idx l r =>
    rw [hb] at hl hr
    dsimp only at hl hr
    simp only [checkBsp1]
    cases hln : lines1[idx]? with
    | none => rw [hln] at hl; simp at hl
    | some ln =>
      rw [hln] at hl hr
      dsimp only at hl hr
      simp [hl, hr]

private def d1Poly : Q3Poly := [Q3.mk 354 0 999, Q3.mk 64 0 999]
private def d1Sq : Q3Poly := Q3Poly.mul d1Poly d1Poly

private def checkH1 : Bool :=
  quadPos H1 && quadPos (Q3Poly.sub (Q3Poly.mul H1 H1) [Q3.mk 96 0 24])

private theorem ok_H1 : checkH1 = true := by decide

private def checkDiam1 : Bool :=
  polys1.all fun entry =>
    let col := entry.1; let pts := entry.2
    let b2 := if col == 5 then d1Sq else [q1]
    pts.all (fun p => quadPos (Q3Poly.sub [Q3.mk 14 0 4]
      (Q3Poly.add (Q3Poly.mul p.1 p.1) (Q3Poly.mul p.2 p.2)))) &&
    pts.all (fun u => pts.all fun v =>
      let dx := Q3Poly.sub u.1 v.1; let dy := Q3Poly.sub u.2 v.2
      quadPos (Q3Poly.sub b2 (Q3Poly.add (Q3Poly.mul dx dx) (Q3Poly.mul dy dy))))

private theorem ok_diam1 : checkDiam1 = true := by decide

private structure Sep1 where
  k1 : Nat
  k2 : Nat
  si : Int
  sj : Int
  wx : Q3
  wy : Q3
  c0 : Q3
  c1 : Q3
  d0 : Q3
  d1 : Q3

private def sep1List : List Sep1 := [
  Sep1.mk 0 0 (0) (1) (q0) (q1) (Q3.mk 27 0 19) (Q3.mk 7 0 4) (Q3.mk 49 0 19) (Q3.mk 253 0 99),
  Sep1.mk 0 0 (0) (2) (q0) (q1) (Q3.mk 27 0 19) (Q3.mk 7 0 4) (Q3.mk 441 0 99) (Q3.mk 453 0 99),
  Sep1.mk 0 0 (1) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-12) 0 24) (Q3.mk (-13) 0 24) (Q3.mk 159 0 99) (Q3.mk 161 0 99),
  Sep1.mk 0 0 (1) (-1) (Q3.mk 0 1 0) (Q3.mk (-1) 0 0) (Q3.mk 37 0 49) (Q3.mk 79 0 99) (Q3.mk 147 0 49) (Q3.mk 61 0 19),
  Sep1.mk 0 0 (1) (0) (Q3.mk 0 1 0) (q1) (Q3.mk 59 0 19) (Q3.mk 149 0 49) (Q3.mk 103 0 19) (Q3.mk 523 0 99),
  Sep1.mk 0 0 (1) (1) (q0) (q1) (Q3.mk 27 0 19) (Q3.mk 7 0 4) (Q3.mk 343 0 99) (Q3.mk 353 0 99),
  Sep1.mk 0 0 (2) (-2) (q1) (q0) (Q3.mk 103 0 99) (Q3.mk 21 0 19) (Q3.mk 349 0 99) (Q3.mk 357 0 99),
  Sep1.mk 0 0 (2) (-1) (q1) (q0) (Q3.mk 103 0 99) (Q3.mk 21 0 19) (Q3.mk 349 0 99) (Q3.mk 357 0 99),
  Sep1.mk 0 0 (2) (0) (q1) (q0) (Q3.mk 103 0 99) (Q3.mk 21 0 19) (Q3.mk 349 0 99) (Q3.mk 357 0 99),
  Sep1.mk 1 1 (0) (1) (q0) (q1) (Q3.mk 27 0 19) (Q3.mk 7 0 4) (Q3.mk 49 0 19) (Q3.mk 253 0 99),
  Sep1.mk 1 1 (0) (2) (q0) (q1) (Q3.mk 27 0 19) (Q3.mk 7 0 4) (Q3.mk 441 0 99) (Q3.mk 453 0 99),
  Sep1.mk 1 1 (1) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-12) 0 24) (Q3.mk (-13) 0 24) (Q3.mk 159 0 99) (Q3.mk 161 0 99),
  Sep1.mk 1 1 (1) (-1) (Q3.mk 0 1 0) (Q3.mk (-1) 0 0) (Q3.mk (-123) 0 99) (Q3.mk (-121) 0 99) (Q3.mk 97 0 99) (Q3.mk 26 0 24),
  Sep1.mk 1 1 (1) (0) (Q3.mk 0 1 0) (q1) (Q3.mk 99 0 99) (Q3.mk 97 0 99) (Q3.mk 319 0 99) (Q3.mk 161 0 49),
  Sep1.mk 1 1 (1) (1) (q0) (q1) (Q3.mk 27 0 19) (Q3.mk 7 0 4) (Q3.mk 343 0 99) (Q3.mk 353 0 99),
  Sep1.mk 1 1 (2) (-2) (q1) (q0) (Q3.mk (-9) 0 99) (Q3.mk (-1) 0 9) (Q3.mk 237 0 99) (Q3.mk 243 0 99),
  Sep1.mk 1 1 (2) (-1) (q1) (q0) (Q3.mk (-9) 0 99) (Q3.mk (-1) 0 9) (Q3.mk 237 0 99) (Q3.mk 243 0 99),
  Sep1.mk 1 1 (2) (0) (q1) (q0) (Q3.mk (-9) 0 99) (Q3.mk (-1) 0 9) (Q3.mk 237 0 99) (Q3.mk 243 0 99),
  Sep1.mk 2 2 (0) (1) (q0) (q1) (Q3.mk 1063941 0 999999) (Q3.mk 1044991 0 999999) (Q3.mk 516011 0 249999) (Q3.mk 1039187 0 499999),
  Sep1.mk 2 2 (0) (2) (q0) (q1) (Q3.mk 107 0 99) (Q3.mk 21 0 19) (Q3.mk 201 0 49) (Q3.mk 102 0 24),
  Sep1.mk 2 2 (1) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-1) 0 9) (Q3.mk (-3) 0 49) (Q3.mk 187 0 99) (Q3.mk 49 0 24),
  Sep1.mk 2 2 (1) (-1) (Q3.mk 0 1 0) (Q3.mk (-1) 0 0) (Q3.mk 14 0 24) (Q3.mk 14 0 24) (Q3.mk 257 0 99) (Q3.mk 53 0 19),
  Sep1.mk 2 2 (1) (0) (Q3.mk 0 1 0) (q1) (Q3.mk 27 0 19) (Q3.mk 137 0 99) (Q3.mk 84 0 24) (Q3.mk 69 0 19),
  Sep1.mk 2 2 (1) (1) (q0) (q1) (Q3.mk 107 0 99) (Q3.mk 21 0 19) (Q3.mk 76 0 24) (Q3.mk 77 0 24),
  Sep1.mk 2 2 (2) (-2) (q1) (q0) (Q3.mk 1 0 1) (Q3.mk 49 0 99) (Q3.mk 29 0 9) (Q3.mk 299 0 99),
  Sep1.mk 2 2 (2) (-1) (q1) (q0) (Q3.mk 1 0 1) (Q3.mk 49 0 99) (Q3.mk 29 0 9) (Q3.mk 299 0 99),
  Sep1.mk 2 2 (2) (0) (q1) (q0) (Q3.mk 1 0 1) (Q3.mk 49 0 99) (Q3.mk 29 0 9) (Q3.mk 299 0 99),
  Sep1.mk 3 3 (0) (1) (q0) (q1) (Q3.mk 279 0 999) (Q3.mk 279 0 999) (Q3.mk 1289 0 999) (Q3.mk 53 0 39),
  Sep1.mk 3 3 (0) (2) (q0) (q1) (Q3.mk 7 0 24) (Q3.mk 7 0 24) (Q3.mk 13 0 3) (Q3.mk 333 0 99),
  Sep1.mk 3 3 (1) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk 17 0 24) (Q3.mk 69 0 99) (Q3.mk 133 0 49) (Q3.mk 273 0 99),
  Sep1.mk 3 3 (1) (-1) (Q3.mk 0 1 0) (Q3.mk (-1) 0 0) (Q3.mk 14 0 24) (Q3.mk 14 0 24) (Q3.mk 257 0 99) (Q3.mk 53 0 19),
  Sep1.mk 3 3 (1) (0) (Q3.mk 0 1 0) (q1) (Q3.mk (-509) 0 2499) (Q3.mk (-699) 0 4999) (Q3.mk 3593 0 1999) (Q3.mk 19269 0 9999),
  Sep1.mk 3 3 (1) (1) (q0) (q1) (Q3.mk 7 0 24) (Q3.mk 7 0 24) (Q3.mk 227 0 99) (Q3.mk 58 0 24),
  Sep1.mk 3 3 (2) (-2) (q1) (q0) (Q3.mk 1 0 99) (Q3.mk 1 0 99) (Q3.mk 121 0 49) (Q3.mk 63 0 24),
  Sep1.mk 3 3 (2) (-1) (q1) (q0) (Q3.mk 1 0 99) (Q3.mk 1 0 99) (Q3.mk 121 0 49) (Q3.mk 63 0 24),
  Sep1.mk 3 3 (2) (0) (q1) (q0) (Q3.mk 1 0 99) (Q3.mk 1 0 99) (Q3.mk 121 0 49) (Q3.mk 63 0 24),
  Sep1.mk 4 4 (0) (1) (q0) (q1) (Q3.mk 279 0 999) (Q3.mk 279 0 999) (Q3.mk 1289 0 999) (Q3.mk 53 0 39),
  Sep1.mk 4 4 (0) (2) (q0) (q1) (Q3.mk 7 0 24) (Q3.mk 7 0 24) (Q3.mk 13 0 3) (Q3.mk 333 0 99),
  Sep1.mk 4 4 (1) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk 17 0 24) (Q3.mk 69 0 99) (Q3.mk 133 0 49) (Q3.mk 273 0 99),
  Sep1.mk 4 4 (1) (-1) (Q3.mk 0 1 0) (Q3.mk (-1) 0 0) (Q3.mk 21279 0 9999) (Q3.mk 209 0 99) (Q3.mk 516 0 124) (Q3.mk 41567 0 9999),
  Sep1.mk 4 4 (1) (0) (Q3.mk 0 1 0) (q1) (Q3.mk 27 0 19) (Q3.mk 137 0 99) (Q3.mk 84 0 24) (Q3.mk 69 0 19),
  Sep1.mk 4 4 (1) (1) (q0) (q1) (Q3.mk 7 0 24) (Q3.mk 7 0 24) (Q3.mk 227 0 99) (Q3.mk 58 0 24),
  Sep1.mk 4 4 (2) (-2) (q1) (q0) (Q3.mk 97 0 99) (Q3.mk 24 0 24) (Q3.mk 339 0 99) (Q3.mk 347 0 99),
  Sep1.mk 4 4 (2) (-1) (q1) (q0) (Q3.mk 97 0 99) (Q3.mk 24 0 24) (Q3.mk 339 0 99) (Q3.mk 347 0 99),
  Sep1.mk 4 4 (2) (0) (q1) (q0) (Q3.mk 97 0 99) (Q3.mk 24 0 24) (Q3.mk 339 0 99) (Q3.mk 347 0 99),
  Sep1.mk 5 5 (0) (1) (q0) (q1) (Q3.mk 141 0 99) (Q3.mk 73 0 49) (Q3.mk 151 0 49) (Q3.mk 61 0 19),
  Sep1.mk 5 5 (0) (2) (q0) (q1) (Q3.mk 141 0 99) (Q3.mk 73 0 49) (Q3.mk 249 0 49) (Q3.mk 253 0 49),
  Sep1.mk 5 5 (1) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 153 0 99),
  Sep1.mk 5 5 (1) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 153 0 99),
  Sep1.mk 5 5 (1) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 153 0 99),
  Sep1.mk 5 5 (1) (1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 153 0 99),
  Sep1.mk 5 5 (2) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 161 0 49) (Q3.mk 163 0 49),
  Sep1.mk 5 5 (2) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 161 0 49) (Q3.mk 163 0 49),
  Sep1.mk 5 5 (2) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 161 0 49) (Q3.mk 163 0 49),
  Sep1.mk 5 6 (-2) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 5 6 (-2) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 5 6 (-2) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 5 6 (-1) (-1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 5 6 (-1) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 5 6 (-1) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 5 6 (-1) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 5 6 (0) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-53) 0 49) (Q3.mk (-26) 0 24) (Q3.mk 339 0 99) (Q3.mk 86 0 24),
  Sep1.mk 5 6 (0) (-1) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-53) 0 49) (Q3.mk (-26) 0 24) (Q3.mk 71 0 49) (Q3.mk 143 0 99),
  Sep1.mk 5 6 (0) (0) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-53) 0 49) (Q3.mk (-26) 0 24) (Q3.mk (-27) 0 49) (Q3.mk (-57) 0 99),
  Sep1.mk 5 6 (0) (1) (q0) (q1) (Q3.mk 141 0 99) (Q3.mk 73 0 49) (Q3.mk 107 0 49) (Q3.mk 54 0 24),
  Sep1.mk 5 6 (0) (2) (q0) (q1) (Q3.mk 141 0 99) (Q3.mk 73 0 49) (Q3.mk 41 0 9) (Q3.mk 417 0 99),
  Sep1.mk 5 6 (1) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 5 6 (1) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 5 6 (1) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 5 6 (1) (1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 5 6 (2) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 5 6 (2) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 5 6 (2) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 5 7 (-2) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 5 7 (-2) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 5 7 (-2) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 5 7 (-1) (-1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 5 7 (-1) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 5 7 (-1) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 5 7 (-1) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 5 7 (0) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-53) 0 49) (Q3.mk (-26) 0 24) (Q3.mk 339 0 99) (Q3.mk 86 0 24),
  Sep1.mk 5 7 (0) (-1) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-53) 0 49) (Q3.mk (-26) 0 24) (Q3.mk 71 0 49) (Q3.mk 143 0 99),
  Sep1.mk 5 7 (0) (0) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-53) 0 49) (Q3.mk (-26) 0 24) (Q3.mk (-27) 0 49) (Q3.mk (-57) 0 99),
  Sep1.mk 5 7 (0) (1) (q0) (q1) (Q3.mk 141 0 99) (Q3.mk 73 0 49) (Q3.mk 107 0 49) (Q3.mk 54 0 24),
  Sep1.mk 5 7 (0) (2) (q0) (q1) (Q3.mk 141 0 99) (Q3.mk 73 0 49) (Q3.mk 41 0 9) (Q3.mk 417 0 99),
  Sep1.mk 5 7 (1) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 5 7 (1) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 5 7 (1) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 5 7 (1) (1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 5 7 (2) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 5 7 (2) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 5 7 (2) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 5 8 (-2) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 5 8 (-2) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 5 8 (-2) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 5 8 (-1) (-1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 5 8 (-1) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 5 8 (-1) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 5 8 (-1) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 5 8 (0) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-53) 0 49) (Q3.mk (-26) 0 24) (Q3.mk 191 0 49) (Q3.mk 197 0 49),
  Sep1.mk 5 8 (0) (-1) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-53) 0 49) (Q3.mk (-26) 0 24) (Q3.mk 93 0 49) (Q3.mk 193 0 99),
  Sep1.mk 5 8 (0) (0) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-53) 0 49) (Q3.mk (-26) 0 24) (Q3.mk (-11) 0 99) (Q3.mk (-7) 0 99),
  Sep1.mk 5 8 (0) (1) (q0) (q1) (Q3.mk 1404591 0 999999) (Q3.mk 1450651 0 999999) (Q3.mk 1758599 0 999999) (Q3.mk 1868659 0 999999),
  Sep1.mk 5 8 (0) (2) (q0) (q1) (Q3.mk 141 0 99) (Q3.mk 73 0 49) (Q3.mk 93 0 24) (Q3.mk 387 0 99),
  Sep1.mk 5 8 (1) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 5 8 (1) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 5 8 (1) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 5 8 (1) (1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 5 8 (2) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 5 8 (2) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 5 8 (2) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 21 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 6 6 (0) (1) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 107 0 49) (Q3.mk 54 0 24),
  Sep1.mk 6 6 (0) (2) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 41 0 9) (Q3.mk 417 0 99),
  Sep1.mk 6 6 (1) (-2) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 6 6 (1) (-1) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 6 6 (1) (0) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 6 6 (1) (1) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 6 6 (2) (-2) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 6 6 (2) (-1) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 6 6 (2) (0) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 6 7 (-2) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 6 7 (-2) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 6 7 (-2) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 97 0 24) (Q3.mk 99 0 24),
  Sep1.mk 6 7 (-1) (-1) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 6 7 (-1) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 6 7 (-1) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 6 7 (-1) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 109 0 49) (Q3.mk 111 0 49),
  Sep1.mk 6 7 (0) (-2) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 12 0 24) (Q3.mk 12 0 24),
  Sep1.mk 6 7 (0) (-1) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 12 0 24) (Q3.mk 12 0 24),
  Sep1.mk 6 7 (0) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 12 0 24) (Q3.mk 12 0 24),
  Sep1.mk 6 7 (0) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 12 0 24) (Q3.mk 12 0 24),
  Sep1.mk 6 7 (0) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 12 0 24) (Q3.mk 12 0 24),
  Sep1.mk 6 7 (1) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-9) 0 49) (Q3.mk (-4) 0 24) (Q3.mk 241 0 99) (Q3.mk 61 0 24),
  Sep1.mk 6 7 (1) (-1) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-9) 0 49) (Q3.mk (-4) 0 24) (Q3.mk 11 0 24) (Q3.mk 43 0 99),
  Sep1.mk 6 7 (1) (0) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 29 0 24) (Q3.mk 29 0 24),
  Sep1.mk 6 7 (1) (1) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 78 0 24) (Q3.mk 317 0 99),
  Sep1.mk 6 7 (2) (-2) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 6 7 (2) (-1) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 6 7 (2) (0) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 6 8 (-2) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 6 8 (-2) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 6 8 (-2) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 6 8 (-1) (-1) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 6 8 (-1) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 6 8 (-1) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 6 8 (-1) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 6 8 (0) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-9) 0 49) (Q3.mk (-4) 0 24) (Q3.mk 191 0 49) (Q3.mk 197 0 49),
  Sep1.mk 6 8 (0) (-1) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-9) 0 49) (Q3.mk (-4) 0 24) (Q3.mk 93 0 49) (Q3.mk 193 0 99),
  Sep1.mk 6 8 (0) (0) (Q3.mk 0 (-1) 0) (Q3.mk (-1) 0 0) (Q3.mk (-1115279) 0 999999) (Q3.mk (-1115639) 0 999999) (Q3.mk (-407261) 0 999999) (Q3.mk (-279621) 0 999999),
  Sep1.mk 6 8 (0) (1) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 7 0 3) (Q3.mk 93 0 49),
  Sep1.mk 6 8 (0) (2) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 93 0 24) (Q3.mk 387 0 99),
  Sep1.mk 6 8 (1) (-2) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 6 8 (1) (-1) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 6 8 (1) (0) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 6 8 (1) (1) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 6 8 (2) (-2) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 6 8 (2) (-1) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 6 8 (2) (0) (q1) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 7 7 (0) (1) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 107 0 49) (Q3.mk 54 0 24),
  Sep1.mk 7 7 (0) (2) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 41 0 9) (Q3.mk 417 0 99),
  Sep1.mk 7 7 (1) (-2) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 7 7 (1) (-1) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 7 7 (1) (0) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 7 7 (1) (1) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 87 0 99) (Q3.mk 17 0 19),
  Sep1.mk 7 7 (2) (-2) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 7 7 (2) (-1) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 7 7 (2) (0) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 257 0 99) (Q3.mk 259 0 99),
  Sep1.mk 7 8 (-2) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 7 8 (-2) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 7 8 (-2) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 7 8 (-1) (-1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 7 8 (-1) (0) (Q3.mk (-1) 0 0) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 7 8 (-1) (1) (Q3.mk (-1) 0 0) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 7 8 (-1) (2) (Q3.mk (-1) 0 0) (q0) (Q3.mk 83 0 99) (Q3.mk 89 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 7 8 (0) (-2) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-9) 0 49) (Q3.mk (-4) 0 24) (Q3.mk 191 0 49) (Q3.mk 197 0 49),
  Sep1.mk 7 8 (0) (-1) (q0) (Q3.mk (-1) 0 0) (Q3.mk (-9) 0 49) (Q3.mk (-4) 0 24) (Q3.mk 93 0 49) (Q3.mk 193 0 99),
  Sep1.mk 7 8 (0) (0) (Q3.mk 0 1 0) (Q3.mk (-1) 0 0) (Q3.mk (-1115279) 0 999999) (Q3.mk (-1115639) 0 999999) (Q3.mk (-407261) 0 999999) (Q3.mk (-279621) 0 999999),
  Sep1.mk 7 8 (0) (1) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 7 0 3) (Q3.mk 93 0 49),
  Sep1.mk 7 8 (0) (2) (q0) (q1) (Q3.mk 27 0 49) (Q3.mk 57 0 99) (Q3.mk 93 0 24) (Q3.mk 387 0 99),
  Sep1.mk 7 8 (1) (-2) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 7 8 (1) (-1) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 7 8 (1) (0) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 7 8 (1) (1) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 7 8 (2) (-2) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 7 8 (2) (-1) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 7 8 (2) (0) (q1) (q0) (Q3.mk (-12) 0 24) (Q3.mk (-12) 0 24) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 8 8 (0) (1) (q0) (q1) (Q3.mk 11 0 99) (Q3.mk 7 0 99) (Q3.mk 7 0 3) (Q3.mk 93 0 49),
  Sep1.mk 8 8 (0) (2) (q0) (q1) (Q3.mk 11 0 99) (Q3.mk 7 0 99) (Q3.mk 93 0 24) (Q3.mk 387 0 99),
  Sep1.mk 8 8 (1) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 13 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 8 8 (1) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 13 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 8 8 (1) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 13 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 8 8 (1) (1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 13 0 99) (Q3.mk 38 0 24) (Q3.mk 161 0 99),
  Sep1.mk 8 8 (2) (-2) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 13 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 8 8 (2) (-1) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 13 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
  Sep1.mk 8 8 (2) (0) (q1) (q0) (Q3.mk 9 0 49) (Q3.mk 13 0 99) (Q3.mk 161 0 49) (Q3.mk 67 0 19),
]

private def eA1 : Q3Poly × Q3Poly := (Q3Poly.scale (Q3.mk 0 1 1) H1, Q3Poly.scale (Q3.mk 1 0 1) H1)

private def validSep1 (s : Sep1) : Bool :=
  let e1 := polys1.getD s.k1 (0, []); let e2 := polys1.getD s.k2 (0, [])
  let sh : Q3Poly × Q3Poly :=
    (Q3Poly.scale (Q3.mk s.si 0 0) eA1.1,
     Q3Poly.add (Q3Poly.scale (Q3.mk s.si 0 0) eA1.2) (Q3Poly.scale (Q3.mk s.sj 0 0) H1))
  let R2 := if e1.1 == 5 then d1Sq else [q1]
  let w2 := Q3.add (Q3.mul s.wx s.wx) (Q3.mul s.wy s.wy)
  let CP : Q3Poly := [s.c0, Q3.sub s.c1 s.c0]
  let DQ : Q3Poly := [s.d0, Q3.sub s.d1 s.d0]
  let gap := Q3Poly.sub DQ CP
  let rem := Q3Poly.sub (Q3Poly.mul gap gap) (Q3Poly.scale w2 R2)
  s.k1 < 9 && s.k2 < 9 && e1.1 == e2.1 &&
  e1.2.all (fun p =>
    let dp := Q3Poly.add (Q3Poly.scale s.wx p.1) (Q3Poly.scale s.wy p.2)
    let v0 := dp.getD 0 q0; let v1 := Q3.add v0 (dp.getD 1 q0)
    dp.length ≤ 2 && (Q3.sub s.c0 v0).isNonneg && (Q3.sub s.c1 v1).isNonneg) &&
  e2.2.all (fun q =>
    let qx := Q3Poly.add q.1 sh.1; let qy := Q3Poly.add q.2 sh.2
    let dq := Q3Poly.add (Q3Poly.scale s.wx qx) (Q3Poly.scale s.wy qy)
    let v0 := dq.getD 0 q0; let v1 := Q3.add v0 (dq.getD 1 q0)
    dq.length ≤ 2 && (Q3.sub v0 s.d0).isNonneg && (Q3.sub v1 s.d1).isNonneg) &&
  (Q3.sub s.d0 s.c0).isPos && (Q3.sub s.d1 s.c1).isPos && quadPos rem

private theorem ok_sep1_0 : (sep1List.take 50).all validSep1 = true := by decide
private theorem ok_sep1_1 : ((sep1List.drop 50).take 50).all validSep1 = true := by decide
private theorem ok_sep1_2 : ((sep1List.drop 100).take 50).all validSep1 = true := by decide
private theorem ok_sep1_3 : (sep1List.drop 150).all validSep1 = true := by decide

private lemma ok_sep1 : sep1List.all validSep1 = true := by
  have hgen : ∀ l : List Sep1, l = l.take 50 ++ ((l.drop 50).take 50 ++
      ((l.drop 100).take 50 ++ l.drop 150)) := fun l => by
    conv_lhs => rw [← List.take_append_drop 50 l]
    congr 1
    conv_lhs => rw [← List.take_append_drop 50 (l.drop 50)]
    congr 1
    rw [List.drop_drop]
    conv_lhs => rw [← List.take_append_drop 50 (l.drop 100)]
    rw [List.drop_drop]
  rw [hgen sep1List, List.all_append, List.all_append, List.all_append,
    ok_sep1_0, ok_sep1_1, ok_sep1_2, ok_sep1_3]
  rfl

private def shifts1 : List (Int × Int) :=
  ([-2, -1, 0, 1, 2] : List Int).flatMap fun i =>
    (([-2, -1, 0, 1, 2] : List Int).filter fun j => i * i + i * j + j * j ≤ 5).map fun j => (i, j)

private def coverSep1 : Bool :=
  (List.range 9).all fun k1 =>
    (List.range 9).all fun k2 =>
      let c1 := (polys1.getD k1 (0, [])).1; let c2 := (polys1.getD k2 (0, [])).1
      if c1 != c2 || k2 < k1 then true
      else shifts1.all fun sh =>
        if k1 == k2 && (sh.1 < 0 || (sh.1 == 0 && sh.2 ≤ 0)) then true
        else sep1List.any fun s => s.k1 == k1 && s.k2 == k2 && s.si == sh.1 && s.sj == sh.2

private theorem ok_coverSep1 : coverSep1 = true := by decide

private lemma mem_shifts1 {i j : Int} (h : i * i + i * j + j * j ≤ 5) : (i, j) ∈ shifts1 := by
  have hi2 : 3 * i * i ≤ 20 := by nlinarith [sq_nonneg (2 * j + i)]
  have hj2 : 3 * j * j ≤ 20 := by nlinarith [sq_nonneg (2 * i + j)]
  have hi : -2 ≤ i ∧ i ≤ 2 := ⟨by by_contra h'; have : i ≤ -3 := (by omega); nlinarith,
    by by_contra h'; have : 3 ≤ i := (by omega); nlinarith⟩
  have hj : -2 ≤ j ∧ j ≤ 2 := ⟨by by_contra h'; have : j ≤ -3 := (by omega); nlinarith,
    by by_contra h'; have : 3 ≤ j := (by omega); nlinarith⟩
  have hi_mem : i ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; omega
  have hj_mem : j ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; omega
  simp only [shifts1, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨i, hi_mem, j, ⟨hj_mem, h⟩, rfl⟩

private noncomputable def poly1Euc (t : ℝ) (k : Nat) : List Pt :=
  ((polys1.getD k (0, [])).2).map fun p => (p.1.eval t, p.2.eval t)

private noncomputable def evalBsp1 (t : ℝ) (node : Bsp1) (u v : ℝ) : Nat × Int × Int :=
  match node with
  | .leaf k si sj _ _ => (k, si, sj)
  | .node idx l r =>
    match lines1[idx]? with
    | some ln =>
      if ln.1.eval t * u + ln.2.1.eval t * v + ln.2.2.eval t < 0 then evalBsp1 t l u v
      else evalBsp1 t r u v
    | none => (0, 0, 0)

private lemma evalBsp1_sound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (node : Bsp1) (path : List (Q3Poly × Q3Poly × Q3Poly))
    (hchk : checkBsp1 node path = true) (u v : ℝ)
    (hpath : ∀ c ∈ path, 0 ≤ c.1.eval t * u + c.2.1.eval t * v + c.2.2.eval t) :
    let res := evalBsp1 t node u v
    let Hv := H1.eval t
    let p : Pt := (u * (Real.sqrt 3 / 2), v + u / 2)
    let sh : Pt := ((res.2.1 : ℝ) * (Hv * (Real.sqrt 3 / 2)),
                    (res.2.1 : ℝ) * (Hv / 2) + (res.2.2 : ℝ) * Hv)
    res.1 < 9 ∧ InPoly (poly1Euc t res.1) (p.1 - sh.1, p.2 - sh.2) := by
  induction node generalizing path with
  | node idx l r ihl ihr =>
    simp only [checkBsp1] at hchk
    cases hln : lines1[idx]? with
    | none => rw [hln] at hchk; simp at hchk
    | some ln =>
      rw [hln] at hchk
      simp only [Bool.and_eq_true] at hchk
      simp only [evalBsp1, hln]
      split_ifs with hlt
      · apply ihl (path ++ [(Q3Poly.neg ln.1, Q3Poly.neg ln.2.1, Q3Poly.neg ln.2.2)]) hchk.1
        intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hpath c hc
        · simp only [Q3Poly.eval_neg]; linarith
      · apply ihr (path ++ [ln]) hchk.2
        intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hpath c hc
        · linarith
  | leaf k si sj tri certs =>
    rcases tri with ⟨v0, v1, v2⟩
    simp only [checkBsp1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hk9, hv0⟩, hv1⟩, hv2⟩, horient⟩, hclen⟩, hedges⟩
    let raw := (polys1.getD k (0, [])).2
    let shU := Q3Poly.scale (Q3.mk si 0 0) H1
    let shV := Q3Poly.scale (Q3.mk sj 0 0) H1
    let uvpts := raw.map fun p =>
      let q := toUv1 p
      (Q3Poly.add q.1 shU, Q3Poly.add q.2 shV)
    let uvptsR : List Pt := uvpts.map fun q => (q.1.eval t, q.2.eval t)
    have hlen_uv : uvpts.length = raw.length := by simp [uvpts]
    have hlen_uvR : uvptsR.length = raw.length := by simp [uvptsR, uvpts]
    have hv0' : v0 < uvptsR.length := by rw [hlen_uvR]; exact hv0
    have hv1' : v1 < uvptsR.length := by rw [hlen_uvR]; exact hv1
    have hv2' : v2 < uvptsR.length := by rw [hlen_uvR]; exact hv2
    have hget_uvR : ∀ idx (hi : idx < raw.length),
        uvptsR[idx]'(by rw [hlen_uvR]; exact hi) =
        ((uvpts.getD idx ([], [])).1.eval t, (uvpts.getD idx ([], [])).2.eval t) := by
      intro idx hi
      have hi' : idx < uvpts.length := by rw [hlen_uv]; exact hi
      simp [uvptsR, List.getD_eq_getElem?_getD, hi']
    have hdet_pos : 0 < cross2 uvptsR[v0] uvptsR[v1] uvptsR[v2] := by
      rw [hget_uvR v0 hv0, hget_uvR v1 hv1, hget_uvR v2 hv2]
      have hpos := quadPos_sound horient ht0 ht1
      simp only [Q3Poly.eval_sub, Q3Poly.eval_mul] at hpos
      dsimp [cross2]; linarith
    have he : ∀ e ∈ ([0, 1, 2] : List Nat),
        let triL : List (Q3Poly × Q3Poly) :=
          [uvpts.getD v0 ([], []), uvpts.getD v1 ([], []), uvpts.getD v2 ([], [])]
        let p := triL.getD e ([], []); let q := triL.getD ((e + 1) % 3) ([], [])
        0 ≤ cross2 (p.1.eval t, p.2.eval t) (q.1.eval t, q.2.eval t) (u, v) := by
      intro e he_mem
      rw [List.all_eq_true] at hedges
      have hce := hedges e he_mem
      simp only [Bool.and_eq_true] at hce
      rcases hce with ⟨⟨⟨⟨⟨⟨hdet, hw1⟩, hw2⟩, hrem⟩, hea⟩, heb⟩, hec⟩
      set triL : List (Q3Poly × Q3Poly) :=
        [uvpts.getD v0 ([], []), uvpts.getD v1 ([], []), uvpts.getD v2 ([], [])]
      set p := triL.getD e ([], [])
      set q := triL.getD ((e + 1) % 3) ([], [])
      set ct := certs.getD e default
      set c1 := path.getD ct.i1 ([], [], [])
      set c2 := path.getD ct.i2 ([], [], [])
      have hc1_nn : 0 ≤ c1.1.eval t * u + c1.2.1.eval t * v + c1.2.2.eval t := by
        by_cases h1 : ct.i1 < path.length
        · have : c1 = path[ct.i1] := by simp [c1, List.getD_eq_getElem?_getD, h1]
          rw [this]; exact hpath _ (List.getElem_mem _)
        · have : c1 = ([], [], []) := by simp [c1, List.getD_eq_getElem?_getD, Nat.not_lt.mp h1]
          rw [this]; simp [Q3Poly.eval]
      have hc2_nn : 0 ≤ c2.1.eval t * u + c2.2.1.eval t * v + c2.2.2.eval t := by
        by_cases h2 : ct.i2 < path.length
        · have : c2 = path[ct.i2] := by simp [c2, List.getD_eq_getElem?_getD, h2]
          rw [this]; exact hpath _ (List.getElem_mem _)
        · have : c2 = ([], [], []) := by simp [c2, List.getD_eq_getElem?_getD, Nat.not_lt.mp h2]
          rw [this]; simp [Q3Poly.eval]
      have ha_eq := Q3Poly.eqPoly_sound hea t
      have hb_eq := Q3Poly.eqPoly_sound heb t
      have hc_eq := Q3Poly.eqPoly_sound hec t
      simp only [Q3Poly.eval_add, Q3Poly.eval_mul, Q3Poly.eval_sub, Q3Poly.eval_neg] at ha_eq hb_eq hc_eq
      have hdet_p : 0 < ct.det.eval t := Q3Poly.homPos_sound hdet ht0 ht1
      have hprod : ct.det.eval t * cross2 (p.1.eval t, p.2.eval t) (q.1.eval t, q.2.eval t) (u, v) =
          ct.w1.eval t * (c1.1.eval t * u + c1.2.1.eval t * v + c1.2.2.eval t) +
          ct.w2.eval t * (c2.1.eval t * u + c2.2.1.eval t * v + c2.2.2.eval t) +
          ct.rem.eval t := by
        dsimp [cross2]
        linear_combination ha_eq * u + hb_eq * v + hc_eq
      have hnn : 0 ≤ ct.det.eval t * cross2 (p.1.eval t, p.2.eval t) (q.1.eval t, q.2.eval t) (u, v) := by
        rw [hprod]
        exact add_nonneg (add_nonneg (mul_nonneg (Q3Poly.homNonneg_sound hw1 ht0 ht1) hc1_nn)
          (mul_nonneg (Q3Poly.homNonneg_sound hw2 ht0 ht1) hc2_nn))
          (Q3Poly.homNonneg_sound hrem ht0 ht1)
      nlinarith
    have hin_uv : InPoly uvptsR (u, v) := by
      refine inTri_to_inPoly hv0' hv1' hv2' hdet_pos ?_ ?_ ?_
      · rw [hget_uvR v0 hv0, hget_uvR v1 hv1]; exact he 0 (by simp)
      · rw [hget_uvR v1 hv1, hget_uvR v2 hv2]; exact he 1 (by simp)
      · rw [hget_uvR v2 hv2, hget_uvR v0 hv0]; exact he 2 (by simp)
    have hlin := inPoly_map_linear (Real.sqrt 3 / 2) 0 (1 / 2) 1 hin_uv
    let shPt : Pt := ((si : ℝ) * (H1.eval t * (Real.sqrt 3 / 2)),
                      (si : ℝ) * (H1.eval t / 2) + (sj : ℝ) * H1.eval t)
    have hmap_eq : uvptsR.map (fun w => (Real.sqrt 3 / 2 * w.1 + 0 * w.2, 1 / 2 * w.1 + 1 * w.2)) =
        (poly1Euc t k).map (fun w => (w.1 + shPt.1, w.2 + shPt.2)) := by
      simp only [uvptsR, uvpts, poly1Euc, raw, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, toUv1, shU, shV, Q3Poly.eval_add, Q3Poly.eval_sub,
        Q3Poly.eval_scale]
      have h23 : (Q3.mk 0 2 2).toReal = 2 * Real.sqrt 3 / 3 := by simp [Q3.toReal]
      have h13 : (Q3.mk 0 1 2).toReal = Real.sqrt 3 / 3 := by simp [Q3.toReal]
      have hsi : (Q3.mk si 0 0).toReal = (si : ℝ) := by simp [Q3.toReal]
      have hsj : (Q3.mk sj 0 0).toReal = (sj : ℝ) := by simp [Q3.toReal]
      rw [h23, h13, hsi, hsj]
      ext
      · dsimp [shPt]; linear_combination (p.1.eval t / 3) * sqrt3_sq
      · dsimp [shPt]; ring
    rw [hmap_eq] at hlin
    have hsh := inPoly_shift hlin
    have hpt_eq : ((Real.sqrt 3 / 2 * u + 0 * v) - shPt.1, (1 / 2 * u + 1 * v) - shPt.2) =
        (u * (Real.sqrt 3 / 2) - (si : ℝ) * (H1.eval t * (Real.sqrt 3 / 2)),
         (v + u / 2) - ((si : ℝ) * (H1.eval t / 2) + (sj : ℝ) * H1.eval t)) := by
      dsimp [shPt]; ext <;> ring
    rw [hpt_eq] at hsh
    exact ⟨hk9, hsh⟩

private lemma first_admissible {d : ℝ} (hd_lo : (354 : ℝ) / 1000 ≤ d)
    (hd_hi : d ≤ 418 / 1000) :
    ∃ c : EuclideanSpace ℝ (Fin 2) → Fin 6, Admissible d c := by
  let t : ℝ := (d - 354 / 1000) / (64 / 1000)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hd_eq : d1Poly.eval t = d := by
    simp only [d1Poly, Q3Poly.eval, mul_zero, add_zero]
    have h1 : (Q3.mk 354 0 999).toReal = 354 / 1000 := by norm_num [Q3.toReal]
    have h2 : (Q3.mk 64 0 999).toReal = 64 / 1000 := by norm_num [Q3.toReal]
    rw [h1, h2]; dsimp [t]; ring
  have hH_ok := ok_H1
  simp only [checkH1, Bool.and_eq_true] at hH_ok
  have hH_pos : 0 < H1.eval t := quadPos_sound hH_ok.1 ht0 ht1
  have hH_sq : (96 : ℝ) / 25 < (H1.eval t) ^ 2 := by
    have := quadPos_sound hH_ok.2 ht0 ht1
    simp only [Q3Poly.eval_sub, Q3Poly.eval_mul, Q3Poly.eval, mul_zero, add_zero] at this
    have h96 : (Q3.mk 96 0 24).toReal = 96 / 25 := by norm_num [Q3.toReal]
    rw [h96] at this; nlinarith
  let Hv := H1.eval t
  let cell1 (x : EuclideanSpace ℝ (Fin 2)) : Nat × Int × Int :=
    let p := toPt x
    let u := (2 / Real.sqrt 3) * p.1
    let v := p.2 - p.1 / Real.sqrt 3
    let r := evalBsp1 t bsp1 (Int.fract (u / Hv) * Hv) (Int.fract (v / Hv) * Hv)
    (r.1, ⌊u / Hv⌋ + r.2.1, ⌊v / Hv⌋ + r.2.2)
  let c : EuclideanSpace ℝ (Fin 2) → Fin 6 := fun x => (polys1.getD (cell1 x).1 (0, [])).1
  have hcell : ∀ x : EuclideanSpace ℝ (Fin 2),
      let r := cell1 x
      let p := toPt x
      let sh : Pt := ((r.2.1 : ℝ) * (Hv * (Real.sqrt 3 / 2)),
                      (r.2.1 : ℝ) * (Hv / 2) + (r.2.2 : ℝ) * Hv)
      r.1 < 9 ∧ InPoly (poly1Euc t r.1) (p.1 - sh.1, p.2 - sh.2) := by
    intro x
    let p := toPt x
    let u := (2 / Real.sqrt 3) * p.1
    let v := p.2 - p.1 / Real.sqrt 3
    let uf := Int.fract (u / Hv) * Hv
    let vf := Int.fract (v / Hv) * Hv
    have huf0 : 0 ≤ uf := mul_nonneg (Int.fract_nonneg _) hH_pos.le
    have huf1 : uf ≤ Hv := by
      have := (Int.fract_lt_one (u / Hv)).le
      dsimp [uf, Hv]; nlinarith
    have hvf0 : 0 ≤ vf := mul_nonneg (Int.fract_nonneg _) hH_pos.le
    have hvf1 : vf ≤ Hv := by
      have := (Int.fract_lt_one (v / Hv)).le
      dsimp [vf, Hv]; nlinarith
    have hbase : ∀ bc ∈ base1Path, 0 ≤ bc.1.eval t * uf + bc.2.1.eval t * vf + bc.2.2.eval t := by
      intro bc hbc
      simp only [base1Path, List.mem_cons, List.not_mem_nil, or_false] at hbc
      rcases hbc with rfl | rfl | rfl | rfl <;>
        simp [Q3Poly.eval, Q3.toReal_q1, Q3.toReal_neg] <;> dsimp [Hv] at huf1 hvf1 <;> linarith
    have hsnd := evalBsp1_sound t ht0 ht1 bsp1 base1Path ok_bsp1 uf vf hbase
    have hp_eq : (uf * (Real.sqrt 3 / 2) - ((evalBsp1 t bsp1 uf vf).2.1 : ℝ) * (Hv * (Real.sqrt 3 / 2)),
        (vf + uf / 2) - (((evalBsp1 t bsp1 uf vf).2.1 : ℝ) * (Hv / 2) + ((evalBsp1 t bsp1 uf vf).2.2 : ℝ) * Hv)) =
        (p.1 - ((⌊u / Hv⌋ + (evalBsp1 t bsp1 uf vf).2.1 : Int) : ℝ) * (Hv * (Real.sqrt 3 / 2)),
         p.2 - (((⌊u / Hv⌋ + (evalBsp1 t bsp1 uf vf).2.1 : Int) : ℝ) * (Hv / 2) +
                ((⌊v / Hv⌋ + (evalBsp1 t bsp1 uf vf).2.2 : Int) : ℝ) * Hv)) := by
      have hHne : Hv ≠ 0 := hH_pos.ne'
      have hu_eq : uf + (⌊u / Hv⌋ : ℝ) * Hv = u := by
        dsimp [uf]; rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hHne]
      have hv_eq : vf + (⌊v / Hv⌋ : ℝ) * Hv = v := by
        dsimp [vf]; rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hHne]
      have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hp1 : u * (Real.sqrt 3 / 2) = p.1 := by dsimp [u]; field_simp [hs3ne]
      have hp2 : v + u / 2 = p.2 := by dsimp [u, v]; field_simp [hs3ne]; ring
      push_cast
      ext
      · dsimp; linear_combination (Real.sqrt 3 / 2) * hu_eq + hp1
      · dsimp; linear_combination hv_eq + (1 / 2) * hu_eq + hp2
    dsimp [cell1]
    refine ⟨hsnd.1, ?_⟩
    rw [← hp_eq]; exact hsnd.2
  have hnorm1 : ∀ k < 9, ∀ v ∈ poly1Euc t k, norm2 v ≤ 14 / 5 := by
    intro k hk v hv
    have hdiam := ok_diam1
    rw [checkDiam1, List.all_eq_true] at hdiam
    have hmem : polys1.getD k (0, []) ∈ polys1 := by
      have hk' : k < polys1.length := by simpa [polys1] using hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      exact List.getElem_mem _
    have hk_ok := hdiam _ hmem
    simp only [Bool.and_eq_true, List.all_eq_true] at hk_ok
    simp only [poly1Euc, List.mem_map] at hv
    rcases hv with ⟨q, hq, rfl⟩
    have hp := quadPos_sound (hk_ok.1 q hq) ht0 ht1
    simp only [Q3Poly.eval_sub, Q3Poly.eval_add, Q3Poly.eval_mul, Q3Poly.eval, mul_zero, add_zero] at hp
    have h14 : (Q3.mk 14 0 4).toReal = 14 / 5 := by norm_num [Q3.toReal]
    rw [h14] at hp; simp only [norm2]; nlinarith
  have hdiam_poly1 : ∀ k < 9, ∀ u ∈ poly1Euc t k, ∀ v ∈ poly1Euc t k,
      dist2 u v < if (polys1.getD k (0, [])).1 = 5 then d ^ 2 else 1 := by
    intro k hk u hu v hv
    have hdiam := ok_diam1
    rw [checkDiam1, List.all_eq_true] at hdiam
    have hmem : polys1.getD k (0, []) ∈ polys1 := by
      have hk' : k < polys1.length := by simpa [polys1] using hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      exact List.getElem_mem _
    have hk_ok := hdiam _ hmem
    simp only [Bool.and_eq_true, List.all_eq_true] at hk_ok
    simp only [poly1Euc, List.mem_map] at hu hv
    rcases hu with ⟨qu, hqu, rfl⟩; rcases hv with ⟨qv, hqv, rfl⟩
    have huv := quadPos_sound (hk_ok.2 qu hqu qv hqv) ht0 ht1
    simp only [Q3Poly.eval_sub, Q3Poly.eval_add, Q3Poly.eval_mul] at huv
    split_ifs with hc5
    · simp only [hc5, beq_self_eq_true, if_true, d1Sq, Q3Poly.eval_mul, hd_eq] at huv
      simp only [dist2]; nlinarith
    · have hne : ((polys1.getD k (0, [])).1 == 5) = false := beq_false_of_ne hc5
      simp only [hne, Bool.false_eq_true, if_false, Q3Poly.eval, Q3.toReal_q1, mul_zero, add_zero] at huv
      simp only [dist2]; nlinarith
  have hmain_pair : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      c x = c y → (if c x = 5 then R = d else R = 1) → dist x y ≠ R := by
    suffices hord : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        c x = c y → (if c x = 5 then R = d else R = 1) →
        (cell1 x).1 ≤ (cell1 y).1 →
        ((cell1 x).1 = (cell1 y).1 →
          0 ≤ (cell1 y).2.1 - (cell1 x).2.1 ∧
          ((cell1 y).2.1 = (cell1 x).2.1 → 0 ≤ (cell1 y).2.2 - (cell1 x).2.2)) →
        dist x y ≠ R by
      intro x y R hcol hR
      by_cases hlt : (cell1 x).1 < (cell1 y).1
      · exact hord x y R hcol hR hlt.le (fun h => absurd h hlt.ne)
      · by_cases hgt : (cell1 y).1 < (cell1 x).1
        · rw [dist_comm]
          exact hord y x R hcol.symm (by rw [← hcol]; exact hR) hgt.le (fun h => absurd h hgt.ne)
        · have heq : (cell1 x).1 = (cell1 y).1 := by omega
          by_cases h1 : (cell1 x).2.1 < (cell1 y).2.1
          · exact hord x y R hcol hR heq.le (fun _ => ⟨by omega, fun h => by omega⟩)
          · by_cases h2 : (cell1 y).2.1 < (cell1 x).2.1
            · rw [dist_comm]
              exact hord y x R hcol.symm (by rw [← hcol]; exact hR) heq.symm.le
                (fun _ => ⟨by omega, fun h => by omega⟩)
            · have hi_eq : (cell1 x).2.1 = (cell1 y).2.1 := by omega
              by_cases h3 : (cell1 x).2.2 ≤ (cell1 y).2.2
              · exact hord x y R hcol hR heq.le (fun _ => ⟨by omega, fun _ => by omega⟩)
              · rw [dist_comm]
                exact hord y x R hcol.symm (by rw [← hcol]; exact hR) heq.symm.le
                  (fun _ => ⟨by omega, fun _ => by omega⟩)
    intro x y R hcol hR hk_le hshift heq_dist
    have hR2 : dist2 (toPt x) (toPt y) = R ^ 2 := by rw [dist2_toPt, heq_dist]
    have hx := hcell x; have hy := hcell y
    let k1 := (cell1 x).1; let i1 := (cell1 x).2.1; let j1 := (cell1 x).2.2
    let k2 := (cell1 y).1; let i2 := (cell1 y).2.1; let j2 := (cell1 y).2.2
    let si := i2 - i1; let sj := j2 - j1
    let p0 : Pt := ((toPt x).1 - (i1 : ℝ) * (Hv * (Real.sqrt 3 / 2)),
                    (toPt x).2 - ((i1 : ℝ) * (Hv / 2) + (j1 : ℝ) * Hv))
    let q0 : Pt := ((toPt y).1 - (i2 : ℝ) * (Hv * (Real.sqrt 3 / 2)),
                    (toPt y).2 - ((i2 : ℝ) * (Hv / 2) + (j2 : ℝ) * Hv))
    let sh : Pt := ((si : ℝ) * (Hv * (Real.sqrt 3 / 2)),
                    (si : ℝ) * (Hv / 2) + (sj : ℝ) * Hv)
    have hdist_sh : dist2 p0 (q0.1 + sh.1, q0.2 + sh.2) = R ^ 2 := by
      have : dist2 p0 (q0.1 + sh.1, q0.2 + sh.2) = dist2 (toPt x) (toPt y) := by
        dsimp [p0, q0, sh, si, sj, dist2]; push_cast; ring_nf
      rw [this, hR2]
    have hR_le1 : R ^ 2 ≤ 1 := by
      split_ifs at hR with hc5
      · rw [hR]; nlinarith
      · rw [hR]; norm_num
    have hsh_bound : norm2 sh ≤ 99 / 5 := by
      have := lat_norm_bound (norm2_le_of_inPoly hx.2 (hnorm1 k1 hx.1))
        (norm2_le_of_inPoly hy.2 (hnorm1 k2 hy.1)) (by linarith)
      linarith
    have hquad_le : si * si + si * sj + sj * sj ≤ 5 := by
      have hn : norm2 sh = Hv ^ 2 * ((si : ℝ) * (si : ℝ) + (si : ℝ) * (sj : ℝ) + (sj : ℝ) * (sj : ℝ)) := by
        dsimp [norm2, sh]; nlinarith [sqrt3_sq]
      rw [hn] at hsh_bound
      have hnn_q : (0 : ℝ) ≤ (si : ℝ) * (si : ℝ) + (si : ℝ) * (sj : ℝ) + (sj : ℝ) * (sj : ℝ) := by
        nlinarith [sq_nonneg ((si : ℝ) + (sj : ℝ) / 2), sq_nonneg (sj : ℝ)]
      have hreal : ((si * si + si * sj + sj * sj : Int) : ℝ) < 6 := by
        push_cast; nlinarith [hH_sq, hsh_bound]
      have hint : si * si + si * sj + sj * sj < 6 := by exact_mod_cast hreal
      omega
    by_cases hsame : k1 = k2 ∧ si = 0 ∧ sj = 0
    · rcases hsame with ⟨hk12, hsi0, hsj0⟩
      have hy2 : InPoly (poly1Euc t k1) q0 := by simpa [k1, k2, hk12] using hy.2
      have hsh0 : sh = (0, 0) := by simp [sh, hsi0, hsj0]
      rw [hsh0] at hdist_sh
      have hdist_pq : dist2 p0 q0 = R ^ 2 := by simpa [dist2] using hdist_sh
      have hlt := dist2_lt_of_inPoly hx.2 hy2 (hdiam_poly1 k1 hx.1)
      split_ifs at hR hlt with hc5
      · rw [hdist_pq, hR] at hlt; linarith
      · rw [hdist_pq, hR] at hlt; norm_num at hlt
    · have hmem_sh : (si, sj) ∈ shifts1 := mem_shifts1 hquad_le
      have hcov := ok_coverSep1
      rw [coverSep1, List.all_eq_true] at hcov
      have h1 := hcov k1 (List.mem_range.mpr hx.1)
      rw [List.all_eq_true] at h1
      have h2 := h1 k2 (List.mem_range.mpr hy.1)
      have hcond1 : ((polys1.getD k1 (0, [])).1 != (polys1.getD k2 (0, [])).1 || k2 < k1) = false := by
        have hc_eq : (polys1.getD k1 (0, [])).1 = (polys1.getD k2 (0, [])).1 := hcol
        have hnotlt : ¬ k2 < k1 := Nat.not_lt.mpr hk_le
        rw [hc_eq]; simp [hnotlt]
      simp only [hcond1, Bool.false_eq_true, if_false, List.all_eq_true] at h2
      have h3 := h2 (si, sj) hmem_sh
      have hcond2 : (k1 == k2 && (si < 0 || (si == 0 && sj ≤ 0))) = false := by
        by_cases hk : k1 = k2
        · have hs := hshift hk
          have hnz : ¬ (si = 0 ∧ sj = 0) := fun h => hsame ⟨hk, h.1, h.2⟩
          have hb1 : decide (si < 0) = false := decide_eq_false (by omega)
          have hb2 : (si == 0 && decide (sj ≤ 0)) = false := by
            by_cases h0 : si = 0
            · simp [h0]; omega
            · simp [h0]
          simp [hk, hb1, hb2]
        · simp [hk]
      simp only [hcond2, Bool.false_eq_true, if_false, List.any_eq_true] at h3
      rcases h3 with ⟨s, hs_mem, hs_eq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hs_eq
      rcases hs_eq with ⟨⟨⟨hsk1, hsk2⟩, hssi⟩, hssj⟩
      have hval := ok_sep1
      rw [List.all_eq_true] at hval
      have hvs := hval s hs_mem
      simp only [validSep1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hvs
      rcases hvs with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hP1⟩, hP2⟩, hg0⟩, hg1⟩, hrem⟩
      let w : Pt := (s.wx.toReal, s.wy.toReal)
      let C_val : ℝ := s.c0.toReal + (s.c1.toReal - s.c0.toReal) * t
      let D_val : ℝ := s.d0.toReal + (s.d1.toReal - s.d0.toReal) * t
      let V2sh : List Pt := (poly1Euc t k2).map fun v => (v.1 + sh.1, v.2 + sh.2)
      have hq_sh : InPoly V2sh (q0.1 + sh.1, q0.2 + sh.2) := inPoly_translate hy.2
      have hC_v : ∀ v ∈ poly1Euc t k1, dot2 w v ≤ C_val := by
        intro v hv
        simp only [poly1Euc, List.mem_map] at hv
        rcases hv with ⟨qv, hqv, rfl⟩
        rw [← hsk1] at hqv
        have hok := hP1 qv hqv
        rcases hok with ⟨⟨hlen, h0⟩, h1⟩
        set dp := Q3Poly.add (Q3Poly.scale s.wx qv.1) (Q3Poly.scale s.wy qv.2)
        have hd0 := Q3.isNonneg_sound h0
        have hd1 := Q3.isNonneg_sound h1
        simp only [Q3.toReal_sub, Q3.toReal_add] at hd0 hd1
        have hdot : dot2 w (qv.1.eval t, qv.2.eval t) = dp.eval t := by
          simp [dot2, w, dp, Q3Poly.eval_add, Q3Poly.eval_scale]
        rw [hdot, Q3Poly.eval_len_le_two hlen t]
        dsimp [C_val]
        have hid : s.c0.toReal + (s.c1.toReal - s.c0.toReal) * t -
            ((dp.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal +
             (dp.getD 1 P_aist_plane_six_colourings_second_distance.q0).toReal * t) =
            (1 - t) * (s.c0.toReal - (dp.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal) +
            t * (s.c1.toReal - ((dp.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal +
              (dp.getD 1 P_aist_plane_six_colourings_second_distance.q0).toReal)) := by ring
        have hnn : 0 ≤ (1 - t) * (s.c0.toReal - (dp.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal) +
            t * (s.c1.toReal - ((dp.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal +
              (dp.getD 1 P_aist_plane_six_colourings_second_distance.q0).toReal)) :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hd0) (mul_nonneg ht0 hd1)
        linarith
      have hD_v : ∀ v ∈ V2sh, D_val ≤ dot2 w v := by
        intro v hv
        simp only [V2sh, poly1Euc, List.mem_map] at hv
        rcases hv with ⟨_, ⟨qv, hqv, rfl⟩, rfl⟩
        rw [← hsk2] at hqv
        have hok := hP2 qv hqv
        rcases hok with ⟨⟨hlen, h0⟩, h1⟩
        let shQ : Q3Poly × Q3Poly :=
          (Q3Poly.scale (Q3.mk s.si 0 0) eA1.1,
           Q3Poly.add (Q3Poly.scale (Q3.mk s.si 0 0) eA1.2) (Q3Poly.scale (Q3.mk s.sj 0 0) H1))
        set dq := Q3Poly.add (Q3Poly.scale s.wx (Q3Poly.add qv.1 shQ.1))
          (Q3Poly.scale s.wy (Q3Poly.add qv.2 shQ.2))
        have hd0 := Q3.isNonneg_sound h0
        have hd1 := Q3.isNonneg_sound h1
        simp only [Q3.toReal_sub, Q3.toReal_add] at hd0 hd1
        have hsh1_eq : shQ.1.eval t = sh.1 := by
          simp only [shQ, eA1, Q3Poly.eval_scale]
          have hsi : (Q3.mk s.si 0 0).toReal = (si : ℝ) := by simp [Q3.toReal, hssi]
          have hs32 : (Q3.mk 0 1 1).toReal = Real.sqrt 3 / 2 := by simp [Q3.toReal]
          rw [hsi, hs32]; dsimp [sh, Hv]; ring
        have hsh2_eq : shQ.2.eval t = sh.2 := by
          simp only [shQ, eA1, Q3Poly.eval_add, Q3Poly.eval_scale]
          have hsi : (Q3.mk s.si 0 0).toReal = (si : ℝ) := by simp [Q3.toReal, hssi]
          have hsj : (Q3.mk s.sj 0 0).toReal = (sj : ℝ) := by simp [Q3.toReal, hssj]
          have h12 : (Q3.mk 1 0 1).toReal = 1 / 2 := by norm_num [Q3.toReal]
          rw [hsi, hsj, h12]; dsimp [sh, Hv]; ring
        have hdot : dot2 w (qv.1.eval t + sh.1, qv.2.eval t + sh.2) = dq.eval t := by
          simp [dot2, w, dq, Q3Poly.eval_add, Q3Poly.eval_scale, hsh1_eq, hsh2_eq]
        rw [hdot, Q3Poly.eval_len_le_two hlen t]
        dsimp [D_val]
        have hid : ((dq.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal +
            (dq.getD 1 P_aist_plane_six_colourings_second_distance.q0).toReal * t) -
            (s.d0.toReal + (s.d1.toReal - s.d0.toReal) * t) =
            (1 - t) * ((dq.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal - s.d0.toReal) +
            t * (((dq.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal +
              (dq.getD 1 P_aist_plane_six_colourings_second_distance.q0).toReal) - s.d1.toReal) := by ring
        have hnn : 0 ≤ (1 - t) * ((dq.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal - s.d0.toReal) +
            t * (((dq.getD 0 P_aist_plane_six_colourings_second_distance.q0).toReal +
              (dq.getD 1 P_aist_plane_six_colourings_second_distance.q0).toReal) - s.d1.toReal) :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hd0) (mul_nonneg ht0 hd1)
        linarith
      clear hcov h1 h2 hval hP1 hP2
      have hgap' : 0 < D_val - C_val := by
        have h0 := Q3.isPos_sound hg0; have h1 := Q3.isPos_sound hg1
        simp only [Q3.toReal_sub] at h0 h1
        have hid : D_val - C_val =
            (1 - t) * (s.d0.toReal - s.c0.toReal) + t * (s.d1.toReal - s.c1.toReal) := by
          dsimp [D_val, C_val]; ring
        rw [hid]
        by_cases ht : t = 0
        · rw [ht]; linarith
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          have ha : 0 ≤ (1 - t) * (s.d0.toReal - s.c0.toReal) :=
            mul_nonneg (sub_nonneg.mpr ht1) h0.le
          have hb : 0 < t * (s.d1.toReal - s.c1.toReal) := mul_pos ht_pos h1
          linarith
      have hrem_pos := quadPos_sound hrem ht0 ht1
      simp only [Q3Poly.eval_sub, Q3Poly.eval_mul, Q3Poly.eval_scale, Q3Poly.eval,
        Q3.toReal_sub, Q3.toReal_add, Q3.toReal_mul, mul_zero, add_zero] at hrem_pos
      have hsq_gt : R ^ 2 * norm2 w < (D_val - C_val) ^ 2 := by
        have hgap_eq : s.d0.toReal + t * (s.d1.toReal - s.d0.toReal) -
            (s.c0.toReal + t * (s.c1.toReal - s.c0.toReal)) = D_val - C_val := by
          dsimp [D_val, C_val]; ring
        split_ifs at hR with hc5
        · have hkc5 : (polys1.getD s.k1 (0, [])).1 = 5 := by rw [hsk1]; exact hc5
          simp only [hkc5, if_true, d1Sq, Q3Poly.eval_mul, hd_eq] at hrem_pos
          rw [hgap_eq] at hrem_pos
          rw [hR]
          have hid : (D_val - C_val) ^ 2 - d ^ 2 * norm2 w =
              (D_val - C_val) * (D_val - C_val) -
              (s.wx.toReal * s.wx.toReal + s.wy.toReal * s.wy.toReal) * (d * d) := by
            dsimp [norm2, w]; ring
          linarith
        · have hkc5 : (polys1.getD s.k1 (0, [])).1 ≠ 5 := by rw [hsk1]; exact hc5
          simp only [hkc5, if_false, Q3Poly.eval, Q3.toReal_q1,
            mul_zero, add_zero] at hrem_pos
          rw [hgap_eq] at hrem_pos
          rw [hR]
          have hid : (D_val - C_val) ^ 2 - 1 ^ 2 * norm2 w =
              (D_val - C_val) * (D_val - C_val) -
              (s.wx.toReal * s.wx.toReal + s.wy.toReal * s.wy.toReal) * 1 := by
            dsimp [norm2, w]; ring
          linarith
      have hgt := sep_dist2_gt hx.2 hq_sh hC_v hD_v hgap' hsq_gt
      linarith
  refine ⟨c, ?_, ?_⟩
  · intro x y hdist hcol
    by_contra hne
    exact hmain_pair x y 1 hcol (by simp [sixth] at hne; simp [hne]) hdist
  · intro x y hdist ⟨hx, hy⟩
    exact hmain_pair x y d (by rw [hx, hy]) (by simp [hx, sixth]) hdist

end OMA.P_aist_plane_six_colourings_second_distance

/-- Every distance in `[0.354, 0.657]` admits a six-coloring of the plane avoiding unit distance
in colors `0..4` and distance `d` in color `5` (`sixth`). -/
theorem OMA.solution : type_of% @OMA.S_aist_plane_six_colourings_second_distance.main := by
  intro d ⟨hd_lo, hd_hi⟩
  refine ⟨by linarith, ?_⟩
  by_cases h : d ≤ 418 / 1000
  · exact OMA.P_aist_plane_six_colourings_second_distance.first_admissible hd_lo h
  · exact OMA.P_aist_plane_six_colourings_second_distance.second_admissible (le_of_not_ge h) hd_hi

