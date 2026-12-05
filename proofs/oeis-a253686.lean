import OMAStatements.S_oeis_a253686

namespace OMA.A253686Proof

open OMA.S_oeis_a253686

private noncomputable def embedding (q : ℕ) : Zsqrtd (q : ℤ) →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt (q : ℝ), by
    rw [← sq, Real.sq_sqrt (by positivity)]
    norm_cast⟩

private theorem nonsquare {q : ℕ} (hq : Squarefree q) (h : 1 < q) :
    ∀ n : ℤ, (q : ℤ) ≠ n * n := by
  intro n hn
  have he : q = n.natAbs * n.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hn
  have hu := hq n.natAbs (he ▸ dvd_rfl)
  rw [Nat.isUnit_iff] at hu
  simp [hu] at he
  omega

private theorem integerFactors (a b c A : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hA : 1 ≤ A) (hA' : A ≤ 5)
    (hab₂ : a % 2 = b % 2) (hbc₂ : b % 2 = c % 2)
    (hp : a * b * c * (a+b+c) = 16 * A^2) : False := by
  by_cases he : a % 2 = 0
  · let u := a / 2
    let v := b / 2
    let w := c / 2
    have h₁ : a = 2*u := by dsimp [u]; omega
    have h₂ : b = 2*v := by dsimp [v]; omega
    have h₃ : c = 2*w := by dsimp [w]; omega
    have hu : 1 ≤ u := by omega
    have huv : u ≤ v := by omega
    have hvw : v ≤ w := by omega
    have hv : 1 ≤ v := hu.trans huv
    have hw : 1 ≤ w := hv.trans hvw
    rw [h₁, h₂, h₃] at hp
    have hh : u*v*w*(u+v+w) = A^2 := by nlinarith only [hp]
    have hm : A^2 ≤ 25 := by nlinarith [mul_nonneg (sub_nonneg.mpr hA') (show 0 ≤ 5+A by omega)]
    have hu' : u ≤ 1 := by
      by_contra! h
      have : 2*2*2*(2+2+2) ≤ u*v*w*(u+v+w) := by
        have : 2 ≤ u := by omega
        gcongr <;> first | positivity | omega
      omega
    have hv' : v ≤ 2 := by
      by_contra! h
      have : 1*3*3*(1+3+3) ≤ u*v*w*(u+v+w) := by
        have : 3 ≤ v := by omega
        gcongr <;> first | positivity | omega
      omega
    have hw' : w ≤ 4 := by
      by_contra! h
      have : 1*1*5*(1+1+5) ≤ u*v*w*(u+v+w) := by
        have : 5 ≤ w := by omega
        gcongr
      omega
    interval_cases u; interval_cases v <;> interval_cases w <;> interval_cases A <;>
      norm_num at hh
  · have ha' : a % 2 = 1 := by omega
    have hb' : b % 2 = 1 := by omega
    have hc' : c % 2 = 1 := by omega
    have hs' : (a+b+c) % 2 = 1 := by omega
    have hh := congrArg (fun z : ℤ => z % 2) hp
    change (a*b*c*(a+b+c)) % 2 = (16*A^2) % 2 at hh
    rw [Int.mul_emod (a*b*c) (a+b+c) 2, hs',
      Int.mul_emod (a*b) c 2, hc', Int.mul_emod a b 2, ha', hb',
      Int.mul_emod 16 (A^2) 2] at hh
    norm_num at hh


private theorem factorsBound {q A : ℕ} (hq : Squarefree q) (hlarge : 10^40 < q)
    (hA : 1 ≤ A) (hA' : A < 6)
    (a b c : Zsqrtd (q : ℤ))
    (ha : 0 < embedding q a) (hab : embedding q a ≤ embedding q b)
    (hbc : embedding q b ≤ embedding q c)
    (hp : a*b*c*(a+b+c) = (16 : Zsqrtd (q : ℤ)) * (A : Zsqrtd (q : ℤ))^2) :
    a.im = 0 ∧ b.im = 0 ∧ c.im = 0 := by
  let E := embedding q
  let P := a+b+c
  let N : ℝ := 160000
  have hN : 0 < N := by norm_num [N]
  have hn (u : Zsqrtd (q : ℤ)) : (u.norm : ℝ) = E u * E (star u) := by
    rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, map_intCast]
  have hlow (u : Zsqrtd (q : ℤ)) (hu : 0 < E u) : 1 ≤ E u * |E (star u)| := by
    rw [← abs_of_pos hu, ← abs_mul, ← hn, ← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |u.norm| from by
      have hne : u.norm ≠ 0 := by
        rw [ne_eq, Zsqrtd.norm_eq_zero (nonsquare hq (by omega))]
        intro h
        simp [h] at hu
      have := abs_pos.mpr hne
      omega)
  change 0 < E a at ha
  change E a ≤ E b at hab
  change E b ≤ E c at hbc
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have hsum : E P = E a + E b + E c := by simp [P]
  have hcp : E c ≤ E P := by linarith
  have hbp := hbc.trans hcp
  have hP := hc.trans_le hcp
  have hreal : E a * E b * E c * E P = 16 * (A : ℝ)^2 := by
    simpa only [map_mul, map_pow, map_natCast, map_ofNat] using congrArg E hp
  have hAi : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hAs : (A : ℝ) ≤ 5 := by exact_mod_cast (show A ≤ 5 by omega)
  have hC : 1 ≤ 16 * (A : ℝ)^2 := by nlinarith [sq_nonneg ((A : ℝ)-1)]
  have hD : 16 * (A : ℝ)^2 ≤ 400 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAs) (show 0 ≤ 5+(A : ℝ) by linarith)]
  -- The product of the four absolute norms is the square of the Heron product.
  have hnorm : (E a * |E (star a)|) * (E b * |E (star b)|) *
      (E c * |E (star c)|) * (E P * |E (star P)|) ≤ N := by
    have hprod := congrArg (fun u : Zsqrtd (q : ℤ) => |(u.norm : ℝ)|) hp
    change |((a*b*c*P).norm : ℝ)| = _ at hprod
    simp only [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, show (16 : Zsqrtd (q : ℤ)) = (16 : ℕ) by rfl,
      pow_two, Int.cast_mul, Int.cast_natCast, abs_mul, hn, abs_of_pos ha, abs_of_pos hb,
      abs_of_pos hc, abs_of_pos hP] at hprod
    calc
      _ = (16 * (A : ℝ)^2)^2 := by
        rw [hprod]
        simp only [abs_of_nonneg (Nat.cast_nonneg A : (0 : ℝ) ≤ A),
          abs_of_nonneg (Nat.cast_nonneg 16 : (0 : ℝ) ≤ (16 : ℕ))]
        push_cast
        ring
      _ ≤ N := by
        calc
          _ ≤ (400 : ℝ)^2 := by gcongr
          _ = N := by norm_num [N]
  have la := hlow a ha
  have lb := hlow b hb
  have lc := hlow c hc
  have lp := hlow P hP
  have upper (u : ℝ) (hu : 1 ≤ u)
      (h : u = E a * |E (star a)| ∨ u = E b * |E (star b)| ∨
        u = E c * |E (star c)| ∨ u = E P * |E (star P)|) : u ≤ N := by
    apply le_trans _ hnorm
    rcases h with h|h|h|h
    · conv_lhs => rw [show u = u*1*1*1 by ring]
      gcongr; linarith
    · conv_lhs => rw [show u = 1*u*1*1 by ring]
      gcongr; linarith
    · conv_lhs => rw [show u = 1*1*u*1 by ring]
      gcongr; linarith
    · conv_lhs => rw [show u = 1*1*1*u by ring]
      gcongr; linarith
  have ua := upper _ la (Or.inl rfl)
  have ub := upper _ lb (Or.inr (Or.inl rfl))
  have uc := upper _ lc (Or.inr (Or.inr (Or.inl rfl)))
  have up := upper _ lp (Or.inr (Or.inr (Or.inr rfl)))
  have hstar : E (star P) = E (star a) + E (star b) + E (star c) := by
    simp [P, star_add]
  have htri (x y z : ℝ) : |x-y-z| ≤ |x|+|y|+|z| := by
    simpa [sub_eq_add_neg] using
      (abs_add_le (x + -y) (-z)).trans (add_le_add_left (abs_add_le x (-y)) _)
  -- The conjugate of the smallest factor is a signed sum of the other three.
  have hratio₁ : E b ≤ 3*N*E a := by
    have t : |E (star a)| ≤ |E (star P)| + |E (star b)| + |E (star c)| := by
      rw [show E (star a) = E (star P) - E (star b) - E (star c) by linarith]
      exact htri _ _ _
    have t₁ : E b * |E (star a)| ≤ 3*N := calc
      _ ≤ E b * (|E (star P)| + |E (star b)| + |E (star c)|) := by gcongr
      _ ≤ _ := by
        have v₁ : E b * |E (star P)| ≤ N := (by gcongr : _ ≤ E P * |E (star P)|).trans up
        have v₂ : E b * |E (star c)| ≤ N := (by gcongr : _ ≤ E c * |E (star c)|).trans uc
        linarith [ub, v₁, v₂]
    calc
      _ ≤ E b * (E a * |E (star a)|) := by simpa using mul_le_mul_of_nonneg_left la hb.le
      _ = E a * (E b * |E (star a)|) := by ring
      _ ≤ _ := by rw [mul_comm (3*N)]; gcongr
  -- The sum of the two smallest factors is also the difference of the two largest.
  have hratio₂ : E c ≤ 4*N*E b := by
    have hpos : 0 < E (a+b) := by simp; linarith
    have t : |E (star (a+b))| ≤ |E (star P)| + |E (star c)| := by
      rw [show E (star (a+b)) = E (star P) - E (star c) by simp [star_add]; linarith]
      simpa [sub_eq_add_neg] using abs_add_le (E (star P)) (-E (star c))
    have t₁ : E c * |E (star (a+b))| ≤ 2*N := calc
      _ ≤ E c * (|E (star P)| + |E (star c)|) := by gcongr
      _ ≤ _ := by
        have v : E c * |E (star P)| ≤ N := (by gcongr : _ ≤ E P * |E (star P)|).trans up
        linarith [v, uc]
    calc
      _ ≤ E c * (E (a+b) * |E (star (a+b))|) := by
        simpa using mul_le_mul_of_nonneg_left (hlow (a+b) hpos) hc.le
      _ = E (a+b) * (E c * |E (star (a+b))|) := by ring
      _ ≤ (2 * E b) * (2*N) := by
        have : E (a+b) ≤ 2 * E b := by simp; linarith
        gcongr
      _ = _ := by ring
  have hmax : E P ≤ 36*N^2*E a := calc
    _ ≤ 3 * E c := by linarith
    _ ≤ 3 * (4*N*(3*N*E a)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hratio₂.trans (by gcongr)
    _ = _ := by ring
  have hsmall : E a ≤ 5 := by
    by_contra! hh
    have : (5:ℝ)*5*5*5 ≤ E a * E b * E c * E P := by
      have := hh.le.trans hab
      have := hh.le.trans (hab.trans hbc)
      have := hh.le.trans (hab.trans (hbc.trans hcp))
      gcongr
    linarith
  have hbig : 1 ≤ E P := by
    by_contra! hh
    have : E a * E b * E c * E P < 1*1*1*1 := by
      have := (hab.trans (hbc.trans hcp)).trans_lt hh
      have := (hbc.trans hcp).trans_lt hh
      have := hcp.trans_lt hh
      gcongr
    linarith
  have integral (u : Zsqrtd (q : ℤ)) (hu : E a ≤ E u) (hu' : E u ≤ E P)
      (huN : E u * |E (star u)| ≤ N) : u.im = 0 := by
    have eu : E u ≤ 180*N^2 := by
      refine hu'.trans (hmax.trans ?_)
      nlinarith [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hsmall)]
    have ec : |E (star u)| ≤ 36*N^3 := calc
      _ ≤ (36*N^2*E u) * |E (star u)| := by
        have : 1 ≤ 36*N^2*E u := hbig.trans (hmax.trans (by gcongr))
        simpa using mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = (36*N^2) * (E u * |E (star u)|) := by ring
      _ ≤ (36*N^2) * N := by gcongr
      _ = _ := by ring
    have hdiff : E u - E (star u) = 2 * (u.im : ℝ) * Real.sqrt (q : ℝ) := by
      change (u.re : ℝ) + u.im * Real.sqrt (q : ℝ) -
        ((star u).re + (star u).im * Real.sqrt (q : ℝ)) = _
      simp only [Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg]
      ring
    have hs : (10^20 : ℝ) < Real.sqrt (q : ℝ) := by
      have hq' : (10^40 : ℝ) < q := by exact_mod_cast hlarge
      have := Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity)
      by_contra! hh
      have : Real.sqrt (q : ℝ)^2 ≤ (10^20 : ℝ)^2 := by gcongr
      norm_num at *
      linarith
    by_contra hi
    have hi' : (1 : ℝ) ≤ |(u.im : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show 1 ≤ |u.im| from by
        have := abs_pos.mpr hi
        omega)
    have hh : |E u - E (star u)| ≤ 180*N^2 + 36*N^3 := by
      have t := abs_add_le (E u) (-E (star u))
      rw [← sub_eq_add_neg, abs_neg, abs_of_pos (ha.trans_le hu)] at t
      linarith
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
    have : 2 * 1 * Real.sqrt (q : ℝ) ≤ 2 * |(u.im : ℝ)| * Real.sqrt (q : ℝ) := by gcongr
    norm_num [N] at hh
    linarith
  exact ⟨integral a le_rfl (hab.trans (hbc.trans hcp)) ua,
    integral b hab (hbc.trans hcp) ub, integral c (hab.trans hbc) hcp uc⟩

private theorem symmetric (x y z : ℝ) :
    heron16 x y z = heron16 y x z ∧ heron16 x y z = heron16 x z y ∧
    heron16 x y z = heron16 z x y := by
  unfold heron16
  constructor
  · ring
  constructor <;> ring

private theorem noLarge {q A : ℕ} (hq : Squarefree q) (hlarge : 10^40 < q)
    (hA : 1 ≤ A) (hA' : A < 6) (x y z : Zsqrtd (q : ℤ))
    (hx : 0 < embedding q x) (hy : 0 < embedding q y) (hz : 0 < embedding q z)
    (he : heron16 (embedding q x) (embedding q y) (embedding q z) = 16 * (A : ℝ)^2) :
    False := by
  let E := embedding q
  change 0 < E x at hx
  change 0 < E y at hy
  change 0 < E z at hz
  change heron16 (E x) (E y) (E z) = _ at he
  wlog hxy : E y ≤ E x generalizing x y z
  · exact this y x z hy hx hz ((symmetric _ _ _).1.symm.trans he) (le_of_not_ge hxy)
  wlog hyz : E z ≤ E y generalizing x y z
  · by_cases hxz : E z ≤ E x
    · exact this x z y hx hz hy ((symmetric _ _ _).2.1.symm.trans he) hxz
        (le_of_not_ge hyz)
    · exact this z x y hz hx hy ((symmetric _ _ _).2.2.symm.trans he)
        (le_of_not_ge hxz) hxy
  let a := -x+y+z
  let b := x-y+z
  let c := x+y-z
  have ha₀ : E a = -E x + E y + E z := by simp [a]
  have hb₀ : E b = E x - E y + E z := by simp [b]
  have hc₀ : E c = E x + E y - E z := by simp [c]
  have hab : E a ≤ E b := by linarith
  have hbc : E b ≤ E c := by linarith
  have hb : 0 < E b := by linarith
  have hc : 0 < E c := hb.trans_le hbc
  have hs : 0 < E a + E b + E c := by linarith
  have hprod : E a * E b * E c * (E a + E b + E c) = 16 * (A : ℝ)^2 := by
    unfold heron16 at he
    rw [ha₀, hb₀, hc₀]
    linear_combination he
  have ha : 0 < E a := by
    by_contra! h
    have hh : E a * E b * E c * (E a + E b + E c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h hb.le) hc.le) hs.le
    have hA₀ : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    rw [hprod] at hh
    exact (not_lt_of_ge hh) (by positivity)
  have hring : a*b*c*(a+b+c) = (16 : Zsqrtd (q : ℤ))*(A : Zsqrtd (q : ℤ))^2 := by
    have hinj : Function.Injective E :=
      Zsqrtd.lift_injective _ (nonsquare hq (by omega))
    apply hinj
    simpa only [map_mul, map_add, map_pow, map_ofNat, map_natCast] using hprod
  obtain ⟨hai, hbi, hci⟩ := factorsBound hq hlarge hA hA' a b c ha hab hbc hring
  have hint (u : Zsqrtd (q : ℤ)) (hu : u.im = 0) : E u = (u.re : ℝ) := by
    change (u.re : ℝ) + u.im * Real.sqrt (q : ℝ) = _
    simp [hu]
  rw [hint a hai] at ha hab hprod
  rw [hint b hbi] at hab hbc hprod
  rw [hint c hci] at hbc hprod
  have hpar₁ : a.re % 2 = b.re % 2 := by
    simp [a, b, Zsqrtd.re_add, Zsqrtd.re_sub, Zsqrtd.re_neg]
    omega
  have hpar₂ : b.re % 2 = c.re % 2 := by
    simp [b, c, Zsqrtd.re_add, Zsqrtd.re_sub]
    omega
  exact integerFactors a.re b.re c.re A (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hA)
    (by omega) hpar₁ hpar₂ (by exact_mod_cast hprod)

theorem finiteTriangles (A : ℕ) (hA : 1 ≤ A) (hA' : A < 6) :
    {q : ℕ | Squarefree q ∧ HasTriangle q A}.Finite := by
  refine (Set.finite_Iic (10^40 : ℕ)).subset ?_
  intro q h
  change q ≤ 10^40
  change Squarefree q ∧ HasTriangle q A at h
  by_contra! hlarge
  obtain ⟨hq, a, b, c, d, e, f, hx, hy, hz, he⟩ := h
  exact noLarge hq hlarge hA hA' ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩ hx hy hz he

end OMA.A253686Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a253686.main :=
  OMA.A253686Proof.finiteTriangles
