import OMAReductions.R_oeis_a350520_R1

-- uses note #532781

namespace OMA.R_oeis_a350520_R1_H2_R3

open Polynomial Finset

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ a b c d : (ZMod 2)[X],
  a.natDegree = 2^k → c.natDegree = 2^k →
  0 < b.natDegree → b.natDegree = d.natDegree → b.natDegree < 2^k →
  let f := a^2 + X*b^2
  let g := c^2 + X*d^2
  b * b.comp f = d * d.comp g →
  a.comp f + a * b.comp f = c.comp g + c * d.comp g →
  b = d ∧ (a-c).natDegree = 0

def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ a c u v : (ZMod 2)[X],
  a.natDegree = 2^k → c.natDegree = 2^k → 0 < (a-c).natDegree →
  ((a-c).natDegree = 1 ∨ Even (a-c).natDegree) →
  a.derivative = u^2 → c.derivative = v^2 →
  let f := X + a^2
  let g := X + c^2
  let size := 2 * 2^k
  let gap := 2 * (a-c).natDegree
  u.comp f + u = v.comp g + v → u.natDegree = v.natDegree →
  4 * u.natDegree < size →
  (0 < u.natDegree → size / size.gcd gap ≤ u.natDegree) → a.comp f + a ≠ c.comp g + c

section HalfDegrees

private theorem split_coefficients (p : (ZMod 2)[X]) :
    ∃ a b : (ZMod 2)[X], p = a^2 + X*b^2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a+c, b+d, by rw [add_pow_char a c, add_pow_char b d]; ring⟩
  | monomial j coeff =>
    rcases OMA.R_oeis_a350520_R1.binary coeff with rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨X^t, 0, ?_⟩
        rw [show j = t*2 by omega, pow_mul]
        simp
      · refine ⟨0, X^t, ?_⟩
        rw [show j = t*2+1 by omega, pow_succ, pow_mul]
        simp [mul_comm]

private theorem derivative_square (p : (ZMod 2)[X]) : (p^2).derivative = 0 := by
  rw [derivative_sq, show (2 : ZMod 2) = 0 by decide, C_0, zero_mul, zero_mul]

private theorem derivative_split (a b : (ZMod 2)[X]) : (a^2 + X*b^2).derivative = b^2 := by
  simp [derivative_add, derivative_mul, derivative_square]

private theorem separate {a b c d : (ZMod 2)[X]} (he : a^2 + X*b^2 = c^2 + X*d^2) :
    a = c ∧ b = d := by
  have der := congrArg Polynomial.derivative he
  simp only [derivative_split] at der
  have bd := OMA.R_oeis_a350520_R1.square_inj der
  rw [bd] at he
  exact ⟨OMA.R_oeis_a350520_R1.square_inj (add_right_cancel he), bd⟩

private theorem split_degree {a b : (ZMod 2)[X]} {half : ℕ} (hb : b ≠ 0)
    (degree : (a^2 + X*b^2).natDegree = 2*half) : a.natDegree = half ∧ b.natDegree < half := by
  have da : (a^2).natDegree = 2*a.natDegree := natDegree_pow a 2
  have db : (X*b^2).natDegree = 2*b.natDegree+1 := by rw [natDegree_X_mul (pow_ne_zero _ hb), natDegree_pow]
  rcases lt_trichotomy (a^2).natDegree (X*b^2).natDegree with lt | eq | gt
  · rw [natDegree_add_eq_right_of_natDegree_lt lt, db] at degree
    omega
  · omega
  · rw [natDegree_add_eq_left_of_natDegree_lt gt, da] at degree
    omega

private theorem compose_split (a b : (ZMod 2)[X]) :
    let f := a^2 + X*b^2
    f.comp f = (a.comp f + a*b.comp f)^2 + X*(b*b.comp f)^2 := by
  dsimp only
  rw [add_comp, mul_comp, pow_comp, X_comp, pow_comp, add_pow_char]
  ring

private theorem trace_degree (outer inner : (ZMod 2)[X]) (large : 1 < inner.natDegree) :
    (outer.comp inner + outer).natDegree = outer.natDegree * inner.natDegree := by
  by_cases zero : outer.natDegree = 0
  · have le := natDegree_add_le (outer.comp inner) outer
    simpa [natDegree_comp, zero] using le
  · have lt : outer.natDegree < (outer.comp inner).natDegree := by
      rw [natDegree_comp]
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero zero) large
    rw [natDegree_add_eq_left_of_natDegree_lt lt, natDegree_comp]

private theorem trace_gap {p q f h : (ZMod 2)[X]} {n m b : ℕ}
    (hf : f.natDegree = n) (hn : 0 < n) (hh : h.natDegree = b) (hb : 1 < b)
    (hp : p.natDegree = m) (hq : q.natDegree = m) (hm : 0 < m)
    (trace : p.comp f + p = q.comp (f+h) + q) : n / n.gcd b ≤ m := by
  by_contra! small
  let subst : (ZMod 2)[X] →+* (ZMod 2)[X] := eval₂RingHom C f
  let translated : Polynomial ((ZMod 2)[X]) := taylor (X : (ZMod 2)[X]) (q.map C)
  let relation : Polynomial ((ZMod 2)[X]) := translated - C p
  let term := fun j : ℕ => (relation.coeff j).comp f * h^j
  have mapped : (q.map (C : ZMod 2 →+* (ZMod 2)[X])).natDegree = m :=
    (natDegree_map_eq_of_injective C_injective q).trans hq
  have td : translated.natDegree = m := (natDegree_taylor _ _).trans mapped
  have rd : relation.natDegree < m+1 := by
    have le := natDegree_sub_le translated (C p)
    change (translated - C p).natDegree < m+1
    apply Nat.lt_succ_of_le
    exact le.trans (by simp [td])
  have qn : q ≠ 0 := by intro zero; simp [zero] at hq; omega
  have top : relation.coeff m = 1 := by
    change translated.coeff m - (C p).coeff m = 1
    rw [coeff_C, if_neg (by omega), sub_zero, ← mapped]
    exact (coeff_taylor_natDegree _ _).trans ((OMA.R_oeis_a350520_R1.P_monic q qn).map C)
  have ev : relation.eval₂ subst h = q.comp (f+h) - p.comp f := by
    change (taylor (X : (ZMod 2)[X]) (q.map C) - C p).eval₂ (eval₂RingHom C f) h = _
    rw [eval₂_sub, taylor_apply, eval₂_comp, eval₂_map, eval₂RingHom_comp_C]
    simp [Polynomial.comp, add_comm]
  have sumEq : ∑ j ∈ range (m+1), term j = p-q := by
    calc
      _ = relation.eval₂ subst h := (eval₂_eq_sum_range' subst rd h).symm
      _ = q.comp (f+h) - p.comp f := ev
      _ = p-q := by linear_combination -trace
  have weight {i : ℕ} (nz : term i ≠ 0) :
      (term i).natDegree = (relation.coeff i).natDegree*n + i*b := by
    have nz' : (relation.coeff i).comp f * h^i ≠ 0 := nz
    change ((relation.coeff i).comp f * h^i).natDegree = _
    rw [natDegree_mul (left_ne_zero_of_mul nz') (right_ne_zero_of_mul nz'), natDegree_comp,
      natDegree_pow, hf, hh]
  have disjoint : Set.Pairwise {i | i ∈ range (m+1) ∧ term i ≠ 0}
      (fun i j => (term i).natDegree ≠ (term j).natDegree) := by
    intro i hi j hj ne eq
    have wi := weight hi.2
    have wj := weight hj.2
    have same : (relation.coeff i).natDegree*n+i*b = (relation.coeff j).natDegree*n+j*b :=
      wi.symm.trans (eq.trans wj)
    have modEq : i*b ≡ j*b [MOD n] := by
      change (i*b)%n = (j*b)%n
      simpa only [Nat.mul_add_mod_self_right] using congrArg (· % n) same
    have il := mem_range.mp hi.1
    have jl := mem_range.mp hj.1
    exact ne ((modEq.cancel_right_div_gcd hn).eq_of_lt_of_lt (by omega) (by omega))
  have high : m*b ≤ (∑ j ∈ range (m+1), term j).natDegree := by
    rw [natDegree_sum_eq_of_disjoint term _ disjoint]
    have member := Finset.le_sup (f := fun j => (term j).natDegree)
      (show m ∈ range (m+1) from mem_range.mpr (Nat.lt_succ_self m))
    simpa [term, top, natDegree_pow, hh] using member
  rw [sumEq] at high
  have le := natDegree_sub_le p q
  rw [hp, hq, max_self] at le
  exact (not_le_of_gt (lt_mul_of_one_lt_right hm hb)) (high.trans le)

private theorem odd_derivative {p : (ZMod 2)[X]} (large : 1 < p.natDegree) (odd : Odd p.natDegree) :
    0 < p.derivative.natDegree := by
  obtain ⟨j, hj⟩ := odd
  have pn : p ≠ 0 := by intro zero; simp [zero] at large
  have lead : p.coeff (2*j+1) = 1 := by
    rw [← hj, coeff_natDegree]
    exact OMA.R_oeis_a350520_R1.P_monic p pn
  have nz : p.derivative.coeff (2*j) ≠ 0 := by
    rw [coeff_derivative, lead]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide]
  have le := le_natDegree_of_ne_zero nz
  omega

end HalfDegrees

theorem main : H1 → H2 → OMA.R_oeis_a350520_R1.H2 := by
  intro nonlinear linear exponent hex f g _ hf _ hg hder equal
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show exponent ≠ 0 by omega)
  have hk : 1 ≤ k := by omega
  let half := 2^k
  have hn : 1 < 2*half := by
    have : 0 < half := by dsimp [half]; positivity
    omega
  have fd : f.natDegree = 2*half := by simpa [half, pow_succ, Nat.mul_comm] using hf
  have gd : g.natDegree = 2*half := by simpa [half, pow_succ, Nat.mul_comm] using hg
  obtain ⟨a, b, splitF⟩ := split_coefficients f
  obtain ⟨c, d, splitG⟩ := split_coefficients g
  have bn : b ≠ 0 := by intro zero; rw [splitF, derivative_split, zero] at hder; simp at hder
  have dn : d ≠ 0 := by
    intro zero
    have gz : g.derivative = 0 := by rw [splitG, derivative_split, zero]; simp
    exact hder (OMA.R_oeis_a350520_R1.collision_derivative_zero (by omega : 0 < f.natDegree) equal.symm gz)
  have sizesA := split_degree bn (splitF ▸ fd)
  have sizesC := split_degree dn (splitG ▸ gd)
  have left : f.comp f = (a.comp f + a*b.comp f)^2 + X*(b*b.comp f)^2 := by
    rw [splitF]; exact compose_split _ _
  have right : g.comp g = (c.comp g + c*d.comp g)^2 + X*(d*d.comp g)^2 := by
    rw [splitG]; exact compose_split _ _
  obtain ⟨evenEq, oddEq⟩ := separate (left.symm.trans (equal.trans right))
  have cb : b.comp f ≠ 0 := fun zero => bn <| OMA.R_oeis_a350520_R1.comp_inj (by omega) (zero.trans zero_comp.symm)
  have cd : d.comp g ≠ 0 := fun zero => dn <| OMA.R_oeis_a350520_R1.comp_inj (by omega) (zero.trans zero_comp.symm)
  have degrees := congrArg natDegree oddEq
  rw [natDegree_mul bn cb, natDegree_mul dn cd, natDegree_comp, natDegree_comp, fd, gd] at degrees
  have bd : b.natDegree = d.natDegree := by nlinarith only [degrees, hn]
  by_cases nonconstant : 0 < b.natDegree
  · have pair := nonlinear k hk a b c d sizesA.1 sizesC.1 nonconstant bd sizesA.2
    dsimp only at pair
    rw [← splitF, ← splitG] at pair
    obtain ⟨same, low⟩ := pair oddEq evenEq
    have diff : f-g = (a-c)^2 := by rw [splitF, splitG, same, sub_pow_char]; ring
    rw [diff, natDegree_pow, low, mul_zero]
  have unit {p : (ZMod 2)[X]} (nz : p ≠ 0) (deg : p.natDegree = 0) : p = 1 := by
    have mon := OMA.R_oeis_a350520_R1.P_monic p nz
    have co : p.coeff 0 = 1 := by simpa [Polynomial.Monic, leadingCoeff, deg] using mon
    rw [eq_C_of_natDegree_eq_zero deg, co, C_1]
  have bo := unit bn (by omega)
  have do' := unit dn (by omega)
  have fa : f = X + a^2 := by simpa [bo, add_comm] using splitF
  have gc : g = X + c^2 := by simpa [do', add_comm] using splitG
  have reduced : a.comp f + a = c.comp g + c := by simpa [bo, do'] using evenEq
  have diff : f-g = (a-c)^2 := by rw [fa, gc, sub_pow_char]; ring
  have gap : (f-g).natDegree = 2*(a-c).natDegree := by rw [diff, natDegree_pow]
  by_cases ac : (a-c).natDegree = 0
  · simp [gap, ac]
  have positive : 0 < (a-c).natDegree := Nat.pos_of_ne_zero ac
  obtain ⟨_, u, ua⟩ := split_coefficients a
  obtain ⟨_, v, vc⟩ := split_coefficients c
  have au : a.derivative = u^2 := by rw [ua, derivative_split]
  have cv : c.derivative = v^2 := by rw [vc, derivative_split]
  have fu : f.derivative = 1 := by simp [fa, derivative_add, derivative_square]
  have gu : g.derivative = 1 := by simp [gc, derivative_add, derivative_square]
  have deriv := congrArg Polynomial.derivative reduced
  simp only [derivative_add, derivative_comp, fu, gu, one_mul, au, cv, pow_comp,
    ← add_pow_char] at deriv
  have traces := OMA.R_oeis_a350520_R1.square_inj deriv
  have degs := congrArg natDegree traces
  rw [trace_degree u f (by omega), trace_degree v g (by omega), fd, gd] at degs
  have uv : u.natDegree = v.natDegree := Nat.eq_of_mul_eq_mul_right (by omega) degs
  have ra := natDegree_derivative_lt (p := a) (show a.natDegree ≠ 0 by have := sizesA.1; omega)
  rw [au, natDegree_pow, sizesA.1] at ra
  have quantitative : 0 < u.natDegree → (2*half) / (2*half).gcd (2*(a-c).natDegree) ≤ u.natDegree := by
    intro mpos
    apply trace_gap (p := v) (q := u) (f := g) (h := f-g) gd (by omega) gap (by omega) uv.symm rfl mpos
    simpa only [add_sub_cancel] using traces.symm
  have parity : (a-c).natDegree = 1 ∨ Even (a-c).natDegree := by
    rcases Nat.even_or_odd (a-c).natDegree with even | odd
    · exact Or.inr even
    left
    by_contra other
    have dh := odd_derivative (p := a-c) (by omega) odd
    rw [derivative_sub, au, cv] at dh
    have cap := natDegree_sub_le (u^2) (v^2)
    rw [natDegree_pow, natDegree_pow, ← uv, max_self] at cap
    have up : 0 < u.natDegree := by omega
    have divisor : (2*half).gcd (2*(a-c).natDegree) = 2 := by
      have cp : half.Coprime (a-c).natDegree := odd.coprime_two_left.pow_left k
      rw [Nat.gcd_mul_left, cp.gcd_eq_one, Nat.mul_one]
    have impossible := quantitative up
    rw [divisor, Nat.mul_div_cancel_left _ (by decide)] at impossible
    omega
  have obstruction := linear k hk a c u v sizesA.1 sizesC.1 positive parity au cv
  dsimp only at obstruction
  rw [← fa, ← gc] at obstruction
  exact (obstruction traces uv (by change 4*u.natDegree < 2*half; omega) quantitative reduced).elim

end OMA.R_oeis_a350520_R1_H2_R3
