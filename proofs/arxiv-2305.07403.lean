import OMAStatements.S_arxiv_2305_07403

open scoped ComplexConjugate

namespace CubicAmalgam

section
open Polynomial

private def disc (a b c d : ℝ) : ℝ :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

private theorem disc_nonneg (a b c d : ℝ) (ha : a ≠ 0)
    (hr : ∀ t : ℂ, (a : ℂ)*t^3 + (b : ℂ)*t^2 + (c : ℂ)*t + (d : ℂ) = 0 → t.im = 0) :
    0 ≤ disc a b c d := by
  let p : ℂ[X] := C (a : ℂ)*X^3 + C (b : ℂ)*X^2 + C (c : ℂ)*X + C (d : ℂ)
  have hp3 : p.natDegree = 3 := by
    have hl : p.coeff 3 ≠ 0 := by
      simpa [p, coeff_C_mul, coeff_X_pow, coeff_C, ← pow_succ, mul_assoc] using ha
    apply le_antisymm _ (le_natDegree_of_ne_zero hl)
    dsimp [p]
    compute_degree!
  have hp : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hp3; omega
  have hs : p.Splits := IsAlgClosed.splits p
  obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.mp (hs.natDegree_eq_card_roots.symm.trans hp3)
  have realRoot (t : ℂ) (ht : t ∈ p.roots) : (t.re : ℂ) = t := by
    have hz := (mem_roots hp).mp ht
    have hi := hr t (by simpa [IsRoot, p] using hz)
    apply Complex.ext <;> simp [hi]
  have hx : (x.re : ℂ) = x := realRoot x (by rw [hxyz]; simp)
  have hy : (y.re : ℂ) = y := realRoot y (by rw [hxyz]; simp)
  have hz : (z.re : ℂ) = z := realRoot z (by rw [hxyz]; simp)
  have hl : p.leadingCoeff = (a : ℂ) := by
    simp [leadingCoeff, hp3, p, coeff_C_mul, coeff_X_pow, coeff_C, mul_assoc, ← pow_succ]
  have hf : p = C (a : ℂ) * ((X - C x) * ((X - C y) * (X - C z))) := by
    conv_lhs => rw [hs.eq_prod_roots, hl, hxyz]
    simp
  have hh : p = C (a : ℂ) * X^3 + C ((-a*(x.re+y.re+z.re) : ℝ) : ℂ) * X^2 +
      C ((a*(x.re*y.re+x.re*z.re+y.re*z.re) : ℝ) : ℂ) * X +
      C ((-a*x.re*y.re*z.re : ℝ) : ℂ) := by
    rw [hf, ← hx, ← hy, ← hz]
    push_cast
    simp only [map_add, map_mul, map_neg, Complex.ofReal_re]
    ring
  have hb : b = -a*(x.re+y.re+z.re) := by
    simpa [p, coeff_mul_X_pow', coeff_C_mul, coeff_X_pow, coeff_C, mul_assoc, ← pow_succ, mul_sub, mul_add, Complex.mul_re] using
      congrArg (fun q : ℂ[X] => (q.coeff 2).re) hh
  have hc : c = a*(x.re*y.re+x.re*z.re+y.re*z.re) := by
    simpa [p, coeff_mul_X_pow', coeff_C_mul, coeff_X_pow, coeff_C, mul_assoc, ← pow_succ, mul_sub, mul_add, Complex.mul_re] using
      congrArg (fun q : ℂ[X] => (q.coeff 1).re) hh
  have hd : d = -a*x.re*y.re*z.re := by
    simpa [p, coeff_mul_X_pow', coeff_C_mul, coeff_X_pow, coeff_C, mul_assoc, ← pow_succ, mul_sub, mul_add, Complex.mul_re] using
      congrArg (fun q : ℂ[X] => (q.coeff 0).re) hh
  rw [hb, hc, hd, disc]
  convert (show 0 ≤ a^4 * (x.re-y.re)^2 * (x.re-z.re)^2 * (y.re-z.re)^2 by positivity) using 1 <;> ring

end

private theorem node (a b₀ b₁ c₁ d₁ d₂ : ℝ) (hb : b₀ ≠ 0)
    (h : ∀ s : ℝ, 0 ≤ disc a (b₀+b₁*s) (c₁*s) (d₁*s+d₂*s^2)) : d₁ = 0 := by
  let f := fun s : ℝ => disc a (b₀+b₁*s) (c₁*s) (d₁*s+d₂*s^2)
  have hv : f 0 = 0 := by simp [f, disc]
  have hm : IsLocalMin f 0 := Filter.Eventually.of_forall (fun s => by rw [hv]; exact h s)
  have hD (c : ℝ) : HasDerivAt (fun s : ℝ => c*s) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hB := (hD b₁).const_add b₀
  have hC := hD c₁
  have hE := (hD d₁).add (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul d₂)
  have hder : HasDerivAt f (-4*b₀^3*d₁) 0 := by
    have D1 := (hB.pow 2).mul (hC.pow 2)
    have D2 := (hC.pow 3).const_mul (4*a)
    have D3 := ((hB.pow 3).const_mul 4).mul hE
    have D4 := (hE.pow 2).const_mul (27*a^2)
    have D5 := (((hB.const_mul (18*a)).mul hC).mul hE)
    have hv := (((D1.sub D2).sub D3).sub D4).add D5
    refine (hv.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id]
    · exact Filter.Eventually.of_forall (fun s => by simp [f, disc, Pi.pow_apply])
  exact (mul_eq_zero.mp (show (-4*b₀^3)*d₁ = 0 by linarith [hder.deriv, hm.deriv_eq_zero])).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hb))

private theorem quadratic_interlace
    (a b c d D : ℝ) (ha : 0 < a) (hc : c ≤ 0) (hD : 0 ≤ D)
    (hd : d^2 ≤ c^2*D) (w : ℂ)
    (hz : ((a : ℂ)*w+(b : ℂ))*(w^2-(D : ℂ)) + (c : ℂ)*w+(d : ℂ) = 0) : w.im = 0 := by
  by_contra hi
  let g := w^2-(D : ℂ)
  have hg : g ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have hh := congrArg Complex.im h
    simp [g, pow_two, Complex.mul_re] at hr
    simp [g, pow_two, Complex.mul_im] at hh
    have hwr : w.re = 0 := by
      rw [show w.re*w.im + w.im*w.re = (2*w.re)*w.im by ring] at hh
      rcases mul_eq_zero.mp hh with h | h
      · linarith
      · exact (hi h).elim
    rw [hwr] at hr
    nlinarith [sq_pos_of_ne_zero hi]
  have hpos : 0 < g.re^2 + g.im^2 := by
    have he := Complex.normSq_pos.mpr hg
    simpa [Complex.normSq, pow_two] using he
  have hb : 0 ≤ -c*(w.re^2+w.im^2+D)-2*d*w.re := by
    by_cases hcz : c = 0
    · have hdz : d = 0 := by rw [hcz, zero_pow (by decide : 2 ≠ 0), zero_mul] at hd; nlinarith
      simp [hcz, hdz]
    · apply nonneg_of_mul_nonneg_left _ (show 0 < -c by linarith [lt_of_le_of_ne hc hcz])
      nlinarith [sq_nonneg ((-c)*w.re-d), mul_nonneg (sq_nonneg c) (sq_nonneg w.im)]
  have heq : (((a : ℂ)*w+(b : ℂ))*g + (c : ℂ)*w+(d : ℂ))*conj g = 0 := by
    change (((a : ℂ)*w+(b : ℂ))*(w^2-(D : ℂ)) + (c : ℂ)*w+(d : ℂ))*conj g = 0
    rw [hz, zero_mul]
  have hid : ((((a : ℂ)*w+(b : ℂ))*g + (c : ℂ)*w+(d : ℂ))*conj g).im =
      w.im * (a*(g.re^2+g.im^2) + (-c*(w.re^2+w.im^2+D)-2*d*w.re)) := by
    simp [g, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [heq, Complex.zero_im] at hid
  exact hi ((mul_eq_zero.mp hid.symm).resolve_right ((add_pos_of_pos_of_nonneg (mul_pos ha hpos) hb).ne'))


private def P {R : Type*} [CommRing R] (x y z : R) : R :=
  2*(x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y)+8*x*y*z

private def G {R : Type*} [CommRing R] (j : Bool) (x y z : R) : R :=
  4*(x*y+y*z+z*x)+(if j then y^2 else 0)

private def H {R : Type*} [CommRing R] (j : Bool) (x y z u : R) : R :=
  P x y z + u*G j x y z

private theorem hroot (j : Bool) (y z u : ℝ) (t : ℂ)
    (ht : H j t (t+(y : ℂ)) (t+(z : ℂ)) (u : ℂ) = 0) : t.im = 0 := by
  have hw (s : ℝ) : (t+(s : ℂ)).im = t.im := by simp
  have q1 : 0 ≤ y^2-y*z+z^2 := by nlinarith [sq_nonneg (y-z), sq_nonneg y, sq_nonneg z]
  cases j
  · let h : ℝ := (y+z)/3
    let D : ℝ := (y^2-y*z+z^2)/9
    let c : ℝ := -4*(y^2-y*z+z^2)/9
    let d : ℝ := 2*(y-2*z)*(y+z)*(2*y-z)/27
    have bound : d^2 ≤ c^2*D := by
      have he : c^2*D-d^2 = (4/27 : ℝ)*y^2*z^2*(y-z)^2 := by dsimp [c,d,D]; ring
      have hh : 0 ≤ (4/27 : ℝ)*y^2*z^2*(y-z)^2 := by positivity
      linarith
    rw [← hw h]
    apply quadratic_interlace 20 (12*u) c d D (by norm_num) (by dsimp [c]; linarith) (by dsimp [D]; linarith) bound
    convert ht using 1
    dsimp [h,D,c,d,H,P,G]
    push_cast
    ring
  · let h : ℝ := (5*y+4*z)/13
    let D : ℝ := 4*(3*y^2-3*y*z+4*z^2)/169
    let c : ℝ := (-184*y^2+184*y*z-124*z^2)/169
    let d : ℝ := 2*(2*y-z)*(35*y^2-35*y*z-248*z^2)/2197
    have bound : d^2 ≤ c^2*D := by
      have he : c^2*D-d^2 = (4/2197 : ℝ)*y^2*(y-z)^2*(44*y^2-44*y*z+155*z^2) := by dsimp [c,d,D]; ring
      have hh₁ : 0 ≤ 44*y^2-44*y*z+155*z^2 := by nlinarith [sq_nonneg z]
      have hh : 0 ≤ (4/2197 : ℝ)*y^2*(y-z)^2*(44*y^2-44*y*z+155*z^2) := by positivity
      linarith
    rw [← hw h]
    apply quadratic_interlace 20 (13*u-20*(2*y-z)/13) c d D (by norm_num) (by dsimp [c]; nlinarith [sq_nonneg (y-z/2), sq_nonneg z]) (by dsimp [D]; nlinarith [sq_nonneg z]) bound
    convert ht using 1
    dsimp [h,D,c,d,H,P,G]
    push_cast
    ring

private def W (a b c l m : ℝ) (x y z u v : ℂ) : ℂ :=
  P x y z + u*G false x y z + v*G true x y z + u*v*((a : ℂ)*x+(b : ℂ)*y+(c : ℂ)*z+(l : ℂ)*u+(m : ℂ)*v)

private theorem bad_merge (a b c l m : ℝ)
    (h : ∀ (y z u v : ℝ) (t : ℂ),
      W a b c l m t (t+(y : ℂ)) (t+(z : ℂ)) (u : ℂ) (v : ℂ) = 0 → t.im = 0) : False := by
  have hl : l = 0 := by
    apply node 20 12 13 (a+b+c) l m (by norm_num)
    intro s
    apply disc_nonneg _ _ _ _ (by norm_num)
    intro t ht
    apply h 0 0 1 s t
    convert ht using 1
    simp [W,P,G]
    push_cast
    ring
  have hm : m = 0 := by
    apply node 20 13 12 (a+b+c) m l (by norm_num)
    intro s
    apply disc_nonneg _ _ _ _ (by norm_num)
    intro t ht
    apply h 0 0 s 1 t
    convert ht using 1
    simp [W,P,G]
    push_cast
    ring
  subst l
  subst m
  have ha : a = 0 := by
    suffices -a/2 = 0 by linarith
    apply node 20 14 13 (8-(a+b+c)/2) (-a/2) 0 (by norm_num)
    intro s
    apply disc_nonneg _ _ _ _ (by norm_num)
    intro t ht
    have hi := h (-1) (-1) (-1/2) s (t+1) (by
      convert ht using 1
      simp [W,P,G]
      push_cast
      ring)
    simpa using hi
  have hb : b = 2 := by
    suffices 1-b/2 = 0 by linarith
    apply node 20 14 13 (10-(a+b+c)/2) (1-b/2) 0 (by norm_num)
    intro s
    apply disc_nonneg _ _ _ _ (by norm_num)
    intro t ht
    apply h 1 0 (-1/2) s t
    convert ht using 1
    simp [W,P,G]
    push_cast
    ring
  have hc : c = 0 := by
    suffices -c/2 = 0 by linarith
    apply node 20 14 13 (8-(a+b+c)/2) (-c/2) 0 (by norm_num)
    intro s
    apply disc_nonneg _ _ _ _ (by norm_num)
    intro t ht
    apply h 0 1 (-1/2) s t
    convert ht using 1
    simp [W,P,G]
    push_cast
    ring
  subst a
  subst b
  subst c
  have hd : 0 ≤ disc 20 19 0 (-3) := by
    apply disc_nonneg _ _ _ _ (by norm_num)
    intro t ht
    apply h 1 0 1 (-1) t
    convert ht using 1
    simp [W,P,G]
    ring
  norm_num [disc] at hd

open MvPolynomial

private noncomputable def specialize (w : Fin 4) : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] MvPolynomial (Fin 4) ℝ :=
  aeval (fun i => if i = w then 0 else X i)

private theorem spec_eval (w : Fin 4) (q : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    eval x (specialize w q) = eval (fun i => if i = w then 0 else x i) q := by
  let E (f : Fin 4 → ℝ) : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] ℝ := aeval f
  have h : (E x).comp (specialize w) = E (fun i => if i = w then 0 else x i) := by
    apply algHom_ext
    intro i
    by_cases h : i = w <;> simp [E, specialize, h]
  exact DFunLike.congr_fun h q

private theorem spec_coeff (w : Fin 4) (q : MvPolynomial (Fin 4) ℝ) (m : Fin 4 →₀ ℕ) :
    (specialize w q).coeff m = if m w = 0 then q.coeff m else 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial n c =>
    have he : specialize w (monomial n c) = if n w = 0 then monomial n c else 0 := by
      by_cases hw : n w = 0
      · have heq : ∀ i : Fin 4, (if i = w then (0 : MvPolynomial (Fin 4) ℝ) else X i)^n i = (X i)^n i := by
          intro i
          by_cases h : i = w
          · subst i; simp [hw]
          · simp [h]
        rw [if_pos hw]
        conv_lhs => rw [specialize, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
        conv_rhs => rw [← aeval_X_left_apply (monomial n c), aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
        simp_rw [heq]
      · rw [if_neg hw, specialize, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
        have hz : (∏ i : Fin 4, (if i = w then (0 : MvPolynomial (Fin 4) ℝ) else X i)^n i) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ w)
          simp [zero_pow hw]
        rw [hz, mul_zero]
    rw [he]
    by_cases h : n = m
    · subst n; split_ifs <;> simp
    · by_cases hw : n w = 0 <;> simp [hw, coeff_monomial, h]
  | add q r hq hr =>
    rw [map_add, coeff_add, hq, hr, coeff_add]
    split_ifs <;> simp

private noncomputable def idx (a b c d : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b,c,d]

@[simp] private theorem idx_apply (a b c d : ℕ) : ∀ i, idx a b c d i = (![a,b,c,d] : Fin 4 → ℕ) i := by
  simp [idx]

private noncomputable def mixed (i : Fin 5) : Fin 4 →₀ ℕ :=
  (![idx 0 0 1 1, idx 1 0 1 1, idx 0 1 1 1, idx 0 0 2 1, idx 0 0 1 2] : Fin 5 → (Fin 4 →₀ ℕ)) i

private theorem mixed_inj : Function.Injective mixed := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (
    have h₀ := DFunLike.congr_fun h 0
    have h₁ := DFunLike.congr_fun h 1
    have h₂ := DFunLike.congr_fun h 2
    have h₃ := DFunLike.congr_fun h 3
    simp [mixed] at h₀ h₁ h₂ h₃)

private theorem mixed_coverage (n : Fin 4 →₀ ℕ) (h₂ : n 2 ≠ 0) (h₃ : n 3 ≠ 0)
    (hdeg : (∑ i : Fin 4, n i) ≤ 3) : n ∈ Finset.univ.image mixed := by
  rw [Fin.sum_univ_four] at hdeg
  have cases : (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 1 ∧ n 3 = 1) ∨
      (n 0 = 1 ∧ n 1 = 0 ∧ n 2 = 1 ∧ n 3 = 1) ∨
      (n 0 = 0 ∧ n 1 = 1 ∧ n 2 = 1 ∧ n 3 = 1) ∨
      (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 2 ∧ n 3 = 1) ∨
      (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 1 ∧ n 3 = 2) := by omega
  rw [Finset.mem_image]
  rcases cases with hc | hc | hc | hc | hc
  all_goals
    rcases hc with ⟨h0,h1,h2,h3⟩
  · refine ⟨0, Finset.mem_univ _, ?_⟩; ext i; fin_cases i <;> simp [mixed,h0,h1,h2,h3]
  · refine ⟨1, Finset.mem_univ _, ?_⟩; ext i; fin_cases i <;> simp [mixed,h0,h1,h2,h3]
  · refine ⟨2, Finset.mem_univ _, ?_⟩; ext i; fin_cases i <;> simp [mixed,h0,h1,h2,h3]
  · refine ⟨3, Finset.mem_univ _, ?_⟩; ext i; fin_cases i <;> simp [mixed,h0,h1,h2,h3]
  · refine ⟨4, Finset.mem_univ _, ?_⟩; ext i; fin_cases i <;> simp [mixed,h0,h1,h2,h3]

private theorem mixed_shape (q : MvPolynomial (Fin 4) ℝ) (hdeg : q.totalDegree ≤ 3)
    (h₂ : specialize 2 q = 0) (h₃ : specialize 3 q = 0) :
    q = ∑ i : Fin 5, monomial (mixed i) (q.coeff (mixed i)) := by
  classical
  have hs : q.support ⊆ Finset.univ.image mixed := by
    intro n hn
    have h20 : n 2 ≠ 0 := by
      intro h
      have hh := congrArg (fun p : MvPolynomial (Fin 4) ℝ => p.coeff n) h₂
      simp [spec_coeff, h, MvPolynomial.mem_support_iff.mp hn] at hh
    have h30 : n 3 ≠ 0 := by
      intro h
      have hh := congrArg (fun p : MvPolynomial (Fin 4) ℝ => p.coeff n) h₃
      simp [spec_coeff, h, MvPolynomial.mem_support_iff.mp hn] at hh
    apply mixed_coverage n h20 h30
    have hd := (le_totalDegree hn).trans hdeg
    rwa [Finsupp.sum_fintype _ _ (by simp)] at hd
  calc
    q = ∑ n ∈ q.support, monomial n (q.coeff n) := q.as_sum
    _ = ∑ n ∈ Finset.univ.image mixed, monomial n (q.coeff n) := by
      apply Finset.sum_subset hs
      intro n hn hnot
      simp [notMem_support_iff.mp hnot]
    _ = _ := Finset.sum_image (fun _ _ _ _ h => mixed_inj h)

private theorem eval_mixed (q : MvPolynomial (Fin 4) ℝ) (hdeg : q.totalDegree ≤ 3)
    (h₂ : specialize 2 q = 0) (h₃ : specialize 3 q = 0) (x y u v : ℂ) :
    let c := fun i : Fin 5 => ((q.coeff (mixed i) : ℝ) : ℂ)
    eval₂ (algebraMap ℝ ℂ) ![x,y,u,v] q =
      u*v*(c 0+c 1*x+c 2*y+c 3*u+c 4*v) := by
  dsimp only
  conv_lhs => rw [mixed_shape q hdeg h₂ h₃]
  rw [eval₂_sum]
  simp only [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.sum_univ_succ, Fin.prod_univ_four, mixed]
  ring


open MvPolynomial
open OMA.S_arxiv_2305_07403

private abbrev MP := OMA.S_arxiv_2305_07403.Poly

private noncomputable def witness (j : Bool) : MP (With 1) :=
  H j 1 (1+X (Sum.inl 0)) (1+X (Sum.inl 1)) (X (Sum.inr 0))

private noncomputable def base : MP (Fin 4) :=
  P 1 (1+X 0) (1+X 1) + X 2 * G false 1 (1+X 0) (1+X 1) + X 3 * G true 1 (1+X 0) (1+X 1)

private theorem ev_witness {K : Type*} [CommRing K] (f : ℝ →+* K) (j : Bool) (x : With 1 → K) :
    eval₂ f x (witness j) = H j 1 (1+x (Sum.inl 0)) (1+x (Sum.inl 1)) (x (Sum.inr 0)) := by
  cases j <;> simp [witness,H,P,G,eval₂_add,eval₂_mul,eval₂_pow,eval₂_one,eval₂_X]

private theorem ev_base {K : Type*} [CommRing K] (f : ℝ →+* K) (x : Fin 4 → K) :
    eval₂ f x base = P 1 (1+x 0) (1+x 1) + x 2*G false 1 (1+x 0) (1+x 1) + x 3*G true 1 (1+x 0) (1+x 1) := by
  simp [base,P,G,eval₂_add,eval₂_mul,eval₂_pow,eval₂_one,eval₂_X]

private theorem td_add_le {σ : Type} {p q : MP σ} {n : ℕ} (h : p.totalDegree ≤ n) (h' : q.totalDegree ≤ n) :
    (p+q).totalDegree ≤ n := (totalDegree_add p q).trans (max_le h h')
private theorem td_mul_le {σ : Type} {p q : MP σ} {n m : ℕ} (h : p.totalDegree ≤ n) (h' : q.totalDegree ≤ m) :
    (p*q).totalDegree ≤ n+m := (totalDegree_mul p q).trans (Nat.add_le_add h h')
private theorem td_scale_le {σ : Type} (k : ℕ) (p : MP σ) {n : ℕ} (h : p.totalDegree ≤ n) :
    ((k : MP σ)*p).totalDegree ≤ n := by
  have hh := td_mul_le (n := 0) (m := n) (p := MvPolynomial.C (k : ℝ)) (by rw [totalDegree_C]) h
  rw [map_natCast, zero_add] at hh
  exact hh

private theorem td_P {σ : Type} (x y z : MP σ)
    (hx : x.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) (hz : z.totalDegree ≤ 1) :
    (P x y z).totalDegree ≤ 3 := by
  have ht (p q : MP σ) (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
      (p^2*q).totalDegree ≤ 3 := by
    have hs : (p^2).totalDegree ≤ 2 := by rw [pow_two]; exact td_mul_le hp hp
    exact td_mul_le hs hq
  have hsum : (x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y).totalDegree ≤ 3 :=
    td_add_le (td_add_le (td_add_le (td_add_le (td_add_le
      (ht x y hx hy) (ht x z hx hz)) (ht y x hy hx)) (ht y z hy hz)) (ht z x hz hx)) (ht z y hz hy)
  have h₂ : (2*(x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y)).totalDegree ≤ 3 :=
    td_scale_le 2 _ hsum
  have h₈ : (8*x).totalDegree ≤ 1 := td_scale_le 8 x hx
  unfold P
  exact td_add_le h₂ (td_mul_le (td_mul_le h₈ hy) hz)

private theorem td_G {σ : Type} (j : Bool) (x y z : MP σ)
    (hx : x.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) (hz : z.totalDegree ≤ 1) :
    (G j x y z).totalDegree ≤ 2 := by
  unfold G
  apply td_add_le
  · change (((4 : ℕ) : MP σ)*_).totalDegree ≤ 2
    exact td_scale_le 4 _ (td_add_le (td_add_le (td_mul_le hx hy) (td_mul_le hy hz)) (td_mul_le hz hx))
  · cases j
    · change (0 : MP σ).totalDegree ≤ 2
      simp
    · change (y^2).totalDegree ≤ 2
      rw [pow_two]; exact td_mul_le hy hy

private theorem td_1X {σ : Type} (i : σ) : (1+X i : MP σ).totalDegree ≤ 1 :=
  td_add_le (by simp) (by simp)
private theorem td_witness (j : Bool) : (witness j).totalDegree ≤ 3 := by
  unfold witness H
  exact td_add_le (td_P _ _ _ (by simp) (td_1X _) (td_1X _))
    (td_mul_le (by simp) (td_G j _ _ _ (by simp) (td_1X _) (td_1X _)))
private theorem td_base : base.totalDegree ≤ 3 := by
  unfold base
  exact td_add_le (td_add_le (td_P _ _ _ (by simp) (td_1X _) (td_1X _))
    (td_mul_le (by simp) (td_G false _ _ _ (by simp) (td_1X _) (td_1X _))))
    (td_mul_le (by simp) (td_G true _ _ _ (by simp) (td_1X _) (td_1X _)))

private theorem hscale {R : Type*} [CommRing R] (j : Bool) (t x y z u : R) :
    H j (t*x) (t*y) (t*z) (t*u) = t^3 * H j x y z u := by
  cases j <;> simp [H,P,G] <;> ring

private theorem witness_real (j : Bool) : RealZero (witness j) := by
  constructor
  · change eval₂ (RingHom.id ℝ) (fun _ => 0) (witness j) ≠ 0
    rw [ev_witness]
    cases j <;> norm_num [H,P,G]
  · intro x s hs
    by_contra him
    have hs0 : s ≠ 0 := by intro h; exact him (by simp [h])
    have hs' := hs
    rw [ev_witness] at hs'
    have ht : H j s⁻¹ (s⁻¹+(x (Sum.inl 0) : ℂ)) (s⁻¹+(x (Sum.inl 1) : ℂ)) (x (Sum.inr 0) : ℂ) = 0 := by
      have he := hscale j s s⁻¹ (s⁻¹+(x (Sum.inl 0) : ℂ)) (s⁻¹+(x (Sum.inl 1) : ℂ)) (x (Sum.inr 0) : ℂ)
      rw [mul_inv_cancel₀ hs0, mul_add, mul_inv_cancel₀ hs0, mul_add, mul_inv_cancel₀ hs0] at he
      exact (mul_eq_zero.mp (he.symm.trans hs')).resolve_left (pow_ne_zero _ hs0)
    have h := hroot j _ _ _ s⁻¹ ht
    simp [Complex.inv_im, Complex.normSq_eq_zero, hs0] at h
    exact him h

private def pos : Combined 1 1 → Fin 4
  | .inl i => i.castAdd 2
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

private theorem rename_assign {K : Type*} (x y u v : K) :
    (![x,y,u,v] : Fin 4 → K) ∘ pos = Sum.elim ![x,y] (Sum.elim (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)) := by
  ext (i | (i | i))
  · fin_cases i <;> rfl
  · rfl
  · rfl

private theorem witness_agree : Agree (witness false) (witness true) := by
  intro x
  change eval₂ (RingHom.id ℝ) _ _ = eval₂ (RingHom.id ℝ) _ _
  rw [ev_witness, ev_witness]
  simp [H]

private theorem lift_merge (r : MP (Combined 1 1)) (hd : r.totalDegree ≤ 3)
    (hr : RealZero r) (ham : Amalgam (witness false) (witness true) r) : False := by
  let r' := rename pos r
  let q := r' - base
  have hx : q.totalDegree ≤ 3 := (totalDegree_sub _ _).trans (max_le ((totalDegree_rename_le _ _).trans hd) td_base)
  have hh₂ : specialize 2 q = 0 := by
    apply MvPolynomial.funext
    intro x
    dsimp only [q, r']
    rw [spec_eval, map_zero, map_sub, sub_eq_zero, eval_rename]
    have ha : (fun i : Fin 4 => if i = 2 then 0 else x i) = ![x 0,x 1,0,x 3] := by ext i; fin_cases i <;> rfl
    rw [ha, rename_assign]
    have hm := ham.2 ![x 0,x 1] (fun _ => x 3)
    change eval₂ (RingHom.id ℝ) _ _ = eval₂ (RingHom.id ℝ) _ _ at hm
    rw [ev_witness] at hm
    change eval₂ (RingHom.id ℝ) _ _ = eval₂ (RingHom.id ℝ) _ _
    rw [ev_base]
    simpa [H] using hm
  have hh₃ : specialize 3 q = 0 := by
    apply MvPolynomial.funext
    intro x
    dsimp only [q, r']
    rw [spec_eval, map_zero, map_sub, sub_eq_zero, eval_rename]
    have ha : (fun i : Fin 4 => if i = 3 then 0 else x i) = ![x 0,x 1,x 2,0] := by ext i; fin_cases i <;> rfl
    rw [ha, rename_assign]
    have hm := ham.1 ![x 0,x 1] (fun _ => x 2)
    change eval₂ (RingHom.id ℝ) _ _ = eval₂ (RingHom.id ℝ) _ _ at hm
    rw [ev_witness] at hm
    change eval₂ (RingHom.id ℝ) _ _ = eval₂ (RingHom.id ℝ) _ _
    rw [ev_base]
    simpa [H] using hm
  let c := fun i : Fin 5 => q.coeff (mixed i)
  have hp (x y u v : ℂ) :
      eval₂ (algebraMap ℝ ℂ) ![x,y,u,v] r' = W (c 0-c 1-c 2) (c 1) (c 2) (c 3) (c 4) 1 (1+x) (1+y) u v := by
    have hq := eval_mixed q hx hh₂ hh₃ x y u v
    dsimp only at hq
    change _ = u*v*((c 0 : ℂ)+(c 1 : ℂ)*x+(c 2 : ℂ)*y+(c 3 : ℂ)*u+(c 4 : ℂ)*v) at hq
    rw [show r' = q + base by dsimp [q]; exact (sub_add_cancel _ _).symm, eval₂_add, hq, ev_base]
    simp [W,P,G]
    push_cast
    ring
  apply bad_merge (c 0-c 1-c 2) (c 1) (c 2) (c 3) (c 4)
  intro x y u v t ht
  by_contra hn
  have ht0 : t ≠ 0 := by intro h; exact hn (by simp [h])
  have hs := hp (t⁻¹*(x : ℂ)) (t⁻¹*(y : ℂ)) (t⁻¹*(u : ℂ)) (t⁻¹*(v : ℂ))
  dsimp only [r'] at hs
  rw [eval₂_rename, rename_assign] at hs
  have hscaleW (a b c l m : ℝ) (s x y z u v : ℂ) :
      W a b c l m (s*x) (s*y) (s*z) (s*u) (s*v) = s^3 * W a b c l m x y z u v := by
    simp [W,P,G]; ring
  have hm := hscaleW (c 0-c 1-c 2) (c 1) (c 2) (c 3) (c 4) t 1
    (1+t⁻¹*(x : ℂ)) (1+t⁻¹*(y : ℂ)) (t⁻¹*(u : ℂ)) (t⁻¹*(v : ℂ))
  simp only [mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ ht0,one_mul] at hm
  have hh : (t⁻¹).im = 0 := by
    let b : Combined 1 1 → ℝ := Sum.elim ![x,y] (Sum.elim (fun _ => u) (fun _ => v))
    apply hr.2 b t⁻¹
    have he : (fun i => t⁻¹*(b i : ℂ)) = Sum.elim ![t⁻¹*(x : ℂ),t⁻¹*(y : ℂ)] (Sum.elim (fun _ : Fin 1 => t⁻¹*(u : ℂ)) (fun _ : Fin 1 => t⁻¹*(v : ℂ))) := by
      ext (i | (i | i))
      · fin_cases i <;> rfl
      · rfl
      · rfl
    rw [he, hs]
    exact (mul_eq_zero.mp (hm.symm.trans ht)).resolve_left (pow_ne_zero _ ht0)
  simp [Complex.inv_im, Complex.normSq_eq_zero, ht0] at hh
  exact hn hh

end CubicAmalgam

open CubicAmalgam

/-- Kummer and Sawall, *Three results on the half-plane property*, §3.1, DOI 10.5802/alco.399.
The degree-three case needs only cubic discriminants: double roots in five slices eliminate all
but one choice of mixed coefficients, and that choice has a slice with negative discriminant. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2305_07403.main) := by
  intro h
  obtain ⟨r, hr, ham, hd⟩ :=
    (h 1 1 (witness false) (witness true) (witness_real _) (witness_real _) witness_agree).2 3
      (td_witness _) (td_witness _)
  exact CubicAmalgam.lift_merge r hd hr ham
