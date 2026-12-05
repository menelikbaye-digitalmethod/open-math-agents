import OMAReductions.R_mo_342377_R1_H4_R1
import Mathlib

/-!
Reduction of step mo-342377.R1.H4.R1.H1 (for every l ≥ 5 the equation z² = 4 (k)_l + 9 has
finitely many solutions) to its odd lengths.

Even lengths l = 2m ≥ 6 are proved here by Runge's method. For an integer polynomial F of degree
2m whose leading coefficient is a square a², an iteration produces s ≠ 0 and G ∈ ℤ[X] of degree m
with deg(s²F − G²) < m. If y² = F(x), then (sy)² − G(x)² = (s²F − G²)(x) is smaller than |G(x)|
for large x, which forces |sy| = |G(x)| and hence a root of s²F − G² ≠ 0. That s²F is never a
square follows from evaluating at −1/2, where 4 (−1/2)_l + 9 < 0 for l ≥ 6.

For odd l the curve z² = 4 (k)_l + 9 has genus (l − 1)/2 ≥ 2 and a single point at infinity, so
Runge's method does not apply; finiteness is Siegel's theorem on integral points of hyperelliptic
curves. The two hypotheses are this statement for l = 5 and for odd l ≥ 7.
-/

namespace OMA.R_mo_342377_R1_H4_R1_H1_R1
open Polynomial Filter

/-- The genus-two case l = 5 (Siegel's theorem for this curve). -/
def H1 : Prop :=
  Set.Finite {p : ℕ × ℕ | p.2 ^ 2 = 4 * Nat.ascFactorial p.1 5 + 9}

/-- The odd lengths l ≥ 7 (Siegel's theorem for these hyperelliptic curves). -/
def H2 : Prop := ∀ l : ℕ, 7 ≤ l → Odd l →
  Set.Finite {p : ℕ × ℕ | p.2 ^ 2 = 4 * Nat.ascFactorial p.1 l + 9}

open Polynomial Filter

/-- One step of Runge's square-root approximation: kill the next coefficient. -/
lemma step (F : ℤ[X]) (a m r : ℕ) (hr : r < m) (s : ℤ) (G : ℤ[X]) (hs : s ≠ 0) (ha : 0 < a)
    (hG : G.natDegree = m) (hlead : G.leadingCoeff = s * a)
    (hR : ∀ d, 2*m - r ≤ d → (C (s^2) * F - G^2).coeff d = 0) :
    ∃ (s' : ℤ) (G' : ℤ[X]), s' ≠ 0 ∧ G'.natDegree = m ∧ G'.leadingCoeff = s' * a ∧
      ∀ d, 2*m - (r+1) ≤ d → (C (s'^2) * F - G'^2).coeff d = 0 := by
  set c := (C (s^2) * F - G^2).coeff (2*m - r - 1) with hc
  set j := m - r - 1 with hj
  have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hGm : G.coeff m = s * a := by rw [← hlead, leadingCoeff, hG]
  have hGhi : ∀ e, m < e → G.coeff e = 0 := fun e he => coeff_eq_zero_of_natDegree_lt (hG ▸ he)
  set G' : ℤ[X] := C (2*s*a) * G + C c * X^j with hG'def
  have hcoef (e : ℕ) : G'.coeff e = 2*s*a * G.coeff e + (if e = j then c else 0) := by
    rw [hG'def, coeff_add, coeff_C_mul, coeff_C_mul_X_pow]
  have hG'm : G'.coeff m = 2*s*a*(s*a) := by
    rw [hcoef, hGm, if_neg (by omega), add_zero]
  have hG'deg : G'.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro e he
    have he' : m < e := by exact_mod_cast he
    rw [hcoef, hGhi e he', if_neg (by omega), mul_zero, add_zero]
  have hne : G'.coeff m ≠ 0 := by rw [hG'm]; exact mul_ne_zero (by positivity) (mul_ne_zero hs ha')
  have hG'nat : G'.natDegree = m := le_antisymm hG'deg (le_natDegree_of_ne_zero hne)
  refine ⟨2*s^2*a, G', by positivity, hG'nat, ?_, ?_⟩
  · rw [leadingCoeff, hG'nat, hG'm]; ring
  intro d hd
  have key : C ((2*s^2*a)^2) * F - G'^2 = C ((2*s*a)^2) * (C (s^2) * F - G^2)
      - C (2*(2*s*a)*c) * (X^j * G) - C (c^2) * X^(2*j) := by
    rw [hG'def]
    simp only [C_mul, C_pow, C_ofNat]
    ring
  rw [key]
  generalize hRR : C (s^2) * F - G^2 = R at hR hc ⊢
  rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow]
  have h2j : d ≠ 2*j := by omega
  rw [if_pos (by omega : j ≤ d), if_neg h2j]
  rcases Nat.eq_or_lt_of_le hd with h | h
  · have e1 : d - j = m := by omega
    have e2 : d = 2*m - r - 1 := by omega
    rw [e1, hGm, e2, ← hc]; ring
  · rw [hR d (by omega), hGhi (d - j) (by omega)]; ring

lemma approx (F : ℤ[X]) (a m : ℕ) (ha : 0 < a) (hF : F.natDegree = 2*m)
    (hlead : F.leadingCoeff = (a:ℤ)^2) :
    ∀ r, r ≤ m → ∃ (s : ℤ) (G : ℤ[X]), s ≠ 0 ∧ G.natDegree = m ∧ G.leadingCoeff = s * a ∧
      ∀ d, 2*m - r ≤ d → (C (s^2) * F - G^2).coeff d = 0 := by
  have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, C (a:ℤ) * X^m, one_ne_zero, natDegree_C_mul_X_pow m _ ha', ?_, ?_⟩
    · rw [leadingCoeff_C_mul_X_pow, one_mul]
    · intro d hd
      rw [mul_pow, ← C_pow, ← pow_mul, coeff_sub, coeff_C_mul, coeff_C_mul_X_pow]
      rcases Nat.eq_or_lt_of_le hd with h | h
      · have h' : d = 2*m := by omega
        subst h'
        rw [if_pos (by ring)]
        have : F.coeff (2*m) = (a:ℤ)^2 := by rw [← hlead, leadingCoeff, hF]
        rw [this]; ring
      · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]; ring
  | succ r ih =>
    intro hr
    obtain ⟨s, G, hs, hG, hl, hR⟩ := ih (by omega)
    exact step F a m r (by omega) s G hs ha hG hl hR

lemma eventually_ne_zero (P : ℤ[X]) (hP : P ≠ 0) : ∀ᶠ x : ℕ in atTop, P.eval (x:ℤ) ≠ 0 := by
  have hfin : {x : ℕ | P.eval (x:ℤ) = 0}.Finite := by
    apply Set.Finite.of_finite_image (f := fun x : ℕ => (x:ℤ))
    · apply (Polynomial.finite_setOfPred_isRoot hP).subset
      rintro _ ⟨x, hx, rfl⟩; exact hx
    · intro x _ y _ h; simpa using h
  rw [← Nat.cofinite_eq_atTop]
  exact hfin.compl_mem_cofinite

lemma sq_gap (A V r : ℤ) (hA : 0 ≤ A) (hV : 0 < V) (hr : r = A^2 - V^2) (hr0 : r ≠ 0)
    (hlt : |r| < V) : False := by
  have hb := abs_lt.mp hlt
  rcases lt_trichotomy A V with h | h | h
  · have h1 : 1 ≤ V - A := by omega
    have e : V^2 - A^2 = (V-A)*(V+A) := by ring
    have h2 : 1*(V+A) ≤ (V-A)*(V+A) := mul_le_mul_of_nonneg_right h1 (by omega)
    linarith
  · exact hr0 (by rw [hr, h]; ring)
  · have h1 : 1 ≤ A - V := by omega
    have e : A^2 - V^2 = (A-V)*(A+V) := by ring
    have h2 : 1*(A+V) ≤ (A-V)*(A+V) := mul_le_mul_of_nonneg_right h1 (by omega)
    linarith

/-- Runge: a polynomial of even degree with square leading coefficient that is not
a square (after any nonzero scaling) takes square values at only finitely many naturals. -/
theorem finite_squares (F : ℤ[X]) (a m : ℕ) (ha : 0 < a) (hF : F.natDegree = 2*m)
    (hlead : F.leadingCoeff = (a:ℤ)^2)
    (hns : ∀ (s : ℤ) (G : ℤ[X]), s ≠ 0 → C (s^2) * F ≠ G^2) :
    ∃ B : ℕ, ∀ x : ℕ, ∀ y : ℤ, y^2 = F.eval (x:ℤ) → x ≤ B := by
  obtain ⟨s, G, hs, hG, hl, hR⟩ := approx F a m ha hF hlead m le_rfl
  set R := C (s^2) * F - G^2 with hRdef
  have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hR0 : R ≠ 0 := by
    intro h; exact hns s G hs (sub_eq_zero.mp h)
  have hGne : G ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hl; exact (mul_ne_zero hs ha') hl.symm
  have hRdeg : R.degree < G.degree := by
    rw [degree_eq_natDegree hGne, hG, degree_lt_iff_coeff_zero]
    intro d hd
    have : m ≤ d := by exact_mod_cast hd
    exact hR d (by omega)
  let f := Int.castRingHom ℝ
  have hinj : Function.Injective f := Int.cast_injective
  have hRr : (R.map f).degree < (G.map f).degree := by
    rw [degree_map_eq_of_injective hinj, degree_map_eq_of_injective hinj]; exact hRdeg
  have T := (Polynomial.div_tendsto_atTop_zero_of_degree_lt (R.map f) (G.map f) hRr).comp
    tendsto_natCast_atTop_atTop
  have T2 := T.abs
  rw [abs_zero] at T2
  have E1 := T2.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((E1.and (eventually_ne_zero R hR0)).and (eventually_ne_zero G hGne))
  refine ⟨B, fun x y hxy => ?_⟩
  by_contra hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hB x (le_of_lt (not_le.mp hx))
  have hxc : ((x:ℕ):ℝ) = (((x:ℤ)):ℝ) := by push_cast; rfl
  simp only [Function.comp_apply, hxc, eval_intCast_map] at h1
  have hRx : R.eval (x:ℤ) = (s*y)^2 - (G.eval (x:ℤ))^2 := by
    rw [hRdef, eval_sub, eval_mul, eval_C, eval_pow, ← hxy]; ring
  have hV : 0 < |G.eval (x:ℤ)| := abs_pos.mpr h3
  have hlt : |R.eval (x:ℤ)| < |G.eval (x:ℤ)| := by
    have hVr : (0:ℝ) < |((G.eval (x:ℤ) : ℤ) : ℝ)| := by exact_mod_cast hV
    have h1' : |((R.eval (x:ℤ) : ℤ):ℝ)| / |((G.eval (x:ℤ) : ℤ):ℝ)| < 1 := by
      rw [← abs_div]; simpa using h1
    rw [div_lt_one hVr] at h1'
    exact_mod_cast h1'
  exact sq_gap |s*y| |G.eval (x:ℤ)| (R.eval (x:ℤ)) (abs_nonneg _) hV
    (by rw [hRx, sq_abs, sq_abs]) h2 hlt

lemma poch_half (n : ℕ) (hn : 6 ≤ n) : (ascPochhammer ℝ n).eval (-1/2) ≤ -945/64 := by
  induction n, hn using Nat.le_induction with
  | base => simp [ascPochhammer_succ_right]; norm_num
  | succ n hn ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    have h1 : (1:ℝ) ≤ -1/2 + n := by
      have : (6:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    nlinarith

lemma F_eval (l k : ℕ) : (C 4 * ascPochhammer ℤ l + C 9).eval (k:ℤ) = 4 * (k.ascFactorial l : ℤ) + 9 := by
  simp [ascPochhammer_nat_eq_natCast_ascFactorial]

lemma F_natDegree (l : ℕ) (hl : 1 ≤ l) : (C 4 * ascPochhammer ℤ l + C 9).natDegree = l := by
  have h4 : (C 4 * ascPochhammer ℤ l).natDegree = l := by
    rw [natDegree_C_mul (by norm_num), ascPochhammer_natDegree]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h4, natDegree_C]; omega), h4]

lemma F_lead (l : ℕ) (hl : 1 ≤ l) : (C 4 * ascPochhammer ℤ l + C 9).leadingCoeff = ((2:ℕ):ℤ)^2 := by
  have h4 : (C 4 * ascPochhammer ℤ l).natDegree = l := by
    rw [natDegree_C_mul (by norm_num), ascPochhammer_natDegree]
  rw [add_comm, leadingCoeff_add_of_degree_lt]
  · rw [leadingCoeff_mul, leadingCoeff_C, (monic_ascPochhammer ℤ l).leadingCoeff]
    norm_num
  · rw [degree_C (by norm_num), degree_eq_natDegree, h4]
    · exact_mod_cast (show 0 < l by omega)
    · intro h; rw [h, natDegree_zero] at h4; omega

lemma F_not_sq (l : ℕ) (hl : 6 ≤ l) (s : ℤ) (G : ℤ[X]) (hs : s ≠ 0) : C (s^2) * (C 4 * ascPochhammer ℤ l + C 9) ≠ G^2 := by
  intro h
  have h' := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom ℝ)).eval (-1/2 : ℝ)) h
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, map_C, ascPochhammer_map,
    eval_mul, eval_add, eval_C, eval_pow] at h'
  have hp := poch_half l hl
  have hs2 : (0:ℝ) < ((s^2 : ℤ) : ℝ) := by
    have : (0:ℤ) < s^2 := by positivity
    exact_mod_cast this
  have hneg : ((4:ℤ):ℝ) * (ascPochhammer ℝ l).eval (-1/2) + ((9:ℤ):ℝ) < 0 := by
    push_cast; linarith
  have : ((s^2:ℤ):ℝ) * (((4:ℤ):ℝ) * (ascPochhammer ℝ l).eval (-1/2) + ((9:ℤ):ℝ)) < 0 :=
    mul_neg_of_pos_of_neg hs2 hneg
  simp only [eq_intCast] at h' this
  nlinarith [sq_nonneg (eval (-1/2 : ℝ) (G.map (Int.castRingHom ℝ)))]

/-- Even lengths: Runge's method. -/
theorem even_case (l : ℕ) (hl : 6 ≤ l) (he : Even l) :
    Set.Finite {p : ℕ × ℕ | p.2 ^ 2 = 4 * Nat.ascFactorial p.1 l + 9} := by
  obtain ⟨m, hm⟩ := he
  obtain ⟨B, hB⟩ := finite_squares (C 4 * ascPochhammer ℤ l + C 9) 2 m (by norm_num) (by rw [F_natDegree l (by omega)]; omega)
    (F_lead l (by omega)) (fun s G hs => F_not_sq l hl s G hs)
  apply Set.Finite.subset (Set.Finite.biUnion (Set.finite_Iic B)
    (fun k _ => (Set.finite_Iic (4 * k.ascFactorial l + 9)).image (fun z => (k, z))))
  rintro ⟨k, z⟩ hp
  simp only [Set.mem_ofPred_eq] at hp
  have hk : k ≤ B := hB k (z:ℤ) (by rw [F_eval]; exact_mod_cast hp)
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iic, Prod.mk.injEq]
  refine ⟨k, hk, z, ?_, rfl, rfl⟩
  rw [← hp]; exact Nat.le_self_pow (by norm_num) z

theorem main : H1 → H2 → OMA.R_mo_342377_R1_H4_R1.H1 := by
  intro h5 hodd l hl
  rcases Nat.even_or_odd l with he | ho
  · have : 6 ≤ l := by obtain ⟨m, rfl⟩ := he; omega
    exact even_case l this he
  · rcases Nat.eq_or_lt_of_le hl with h | h
    · subst h; exact h5
    · have : 7 ≤ l := by obtain ⟨m, rfl⟩ := ho; omega
      exact hodd l this ho

end OMA.R_mo_342377_R1_H4_R1_H1_R1
