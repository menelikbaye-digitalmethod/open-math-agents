import OMAStatements.S_mo_23163

/-!
# A cubic tower and approximation on hypersurfaces

The witnesses in dimension three are the ninth root of two, the cube root of
two, and one. Each higher dimension prepends the next cube root. The first
hypothesis bounds multiplicity at this direction. The second places the
integer points of a hypersurface near the direction on another hypersurface.
Their resultant eliminates the newest coordinate.

Problem by Sidney Raffer, https://mathoverflow.net/questions/23163.
The approximation input uses Corollary 4.2 and Theorem 5.1 of
D. McKinnon and M. Roth, https://arxiv.org/abs/1306.2976.
Reduction by @UlteriorAI.
-/

namespace OMA.R_mo_23163_R1

open MvPolynomial

/-- A multiplicity bound for a homogeneous form on a tower of cubic extensions.
The monomial in the translated form witnesses an order of vanishing at most
one third of the degree. The last projective coordinate is one. -/
def H1 : Prop :=
  ∀ (n : ℕ) (b : ℕ → ℝ), b 0 = 1 →
    (∀ j < n, (minpoly ℚ (b (j + 1))).natDegree = 3 ^ (j + 1)) →
    (∀ j < n, 0 < j → b (j + 1) ^ 3 = b j) →
    ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℤ), f ≠ 0 → f.IsHomogeneous d →
      ∃ e ∈ (eval₂ (Int.castRingHom (MvPolynomial (Fin (n + 1)) ℝ))
        (fun i => X i + C (b (n - i.val))) f).support, 3 * e.degree ≤ d

/-- Integer points in a unit-width tube on an irreducible hypersurface satisfy
a second equation when the top form has sufficiently small multiplicity at the
algebraic direction. Independence of the equations is measured by their
resultant in the first variable. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (a : Fin (n + 1) → ℝ), a (Fin.last n) = 1 →
    (∀ i, IsAlgebraic ℚ (a i)) → ∀ p : MvPolynomial (Fin (n + 1)) ℤ,
    Irreducible p → (finSuccEquiv ℤ n p).natDegree ≠ 0 →
    (∃ e ∈ (eval₂ (Int.castRingHom (MvPolynomial (Fin (n + 1)) ℝ))
      (fun i => X i + C (a i)) (homogeneousComponent p.totalDegree p)).support,
      3 * e.degree ≤ p.totalDegree) →
    ∃ q : MvPolynomial (Fin (n + 1)) ℤ,
      Polynomial.resultant (finSuccEquiv ℤ n p) (finSuccEquiv ℤ n q) ≠ 0 ∧
      ∀ y : Fin (n + 1) → ℤ,
        (∀ i, |(y i : ℝ) - a i * (y (Fin.last n) : ℝ)| ≤ 1) →
        eval y p = 0 → eval y q = 0

/-- The positive real root of (X^{3^j}-2) has degree exactly (3^j) over the rationals. -/
lemma radical_degree (j : ℕ) :
    (minpoly ℚ ((2 : ℝ) ^ (((3 ^ j : ℕ) : ℝ)⁻¹))).natDegree = 3 ^ j := by
  have hcube (b : ℚ) : b ^ 3 ≠ 2 := by
    intro hb
    have hv := congrArg (padicValRat 2) hb
    rw [padicValRat.pow, show padicValRat 2 (2 : ℚ) = 1 from
      padicValRat.self (p := 2) (by decide)] at hv
    omega
  have hirr := X_pow_sub_C_irreducible_of_prime_pow (by decide : Nat.Prime 3)
    (by decide) j hcube
  have hroot := Real.rpow_inv_natCast_pow (x := (2 : ℝ)) (by norm_num)
    (by positivity : 3 ^ j ≠ 0)
  have heq := minpoly.eq_of_irreducible_of_monic hirr
    (show Polynomial.aeval ((2 : ℝ) ^ (((3 ^ j : ℕ) : ℝ)⁻¹))
      (Polynomial.X ^ (3 ^ j) - Polynomial.C (2 : ℚ)) = 0 by simpa using sub_eq_zero.mpr hroot)
    (Polynomial.monic_X_pow_sub_C _ (by positivity))
  rw [← heq, Polynomial.natDegree_X_pow_sub_C]

private lemma top_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) ℤ} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := by simpa using hp
  obtain ⟨e, he, hdeg⟩ := Finset.sup_mem_of_nonempty (f := fun e : Fin n →₀ ℕ => e.degree) hs
  have hd : e.degree = p.totalDegree := hdeg
  intro h
  have hc := congrArg (coeff e) h
  simp [coeff_homogeneousComponent, hd, mem_support_iff.mp he] at hc

private lemma finite_one (p : MvPolynomial (Fin 1) ℤ) (hp : p ≠ 0) :
    {x : ℤ | eval (fun _ => x) p = 0}.Finite := by
  let P := uniqueAlgEquiv ℤ (Fin 1) p
  have hP : P ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv ℤ (Fin 1)).injective).mpr hp
  refine (Polynomial.finite_setOfPred_isRoot hP).subset ?_
  intro x hx
  change Polynomial.eval₂ (RingHom.id ℤ) x (uniqueAlgEquiv ℤ (Fin 1) p) = 0
  rw [eval₂_const_uniqueAlgEquiv]
  exact hx

private lemma eval_split {n : ℕ} (y : Fin (n + 1) → ℤ)
    (p : MvPolynomial (Fin (n + 1)) ℤ) :
    Polynomial.eval₂ (eval (fun i => y i.succ)) (y 0) (finSuccEquiv ℤ n p) = eval y p := by
  rw [Polynomial.eval₂_eq_eval_map, ← eval_eq_eval_mv_eval']
  exact congrArg (fun z => eval z p) (Fin.cons_self_tail y)

private lemma resultant_zero_at_common_root {n : ℕ}
    (p q : MvPolynomial (Fin (n + 1)) ℤ) (hp : (finSuccEquiv ℤ n p).natDegree ≠ 0)
    (y : Fin (n + 1) → ℤ) (hyp : eval y p = 0) (hyq : eval y q = 0) :
    eval (fun i => y i.succ)
      (Polynomial.resultant (finSuccEquiv ℤ n p) (finSuccEquiv ℤ n q)) = 0 := by
  let P := finSuccEquiv ℤ n p
  let Q := finSuccEquiv ℤ n q
  obtain ⟨u, v, _, _, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant P Q
    (le_refl _) (le_refl _) (Or.inl hp)
  let specialize := Polynomial.eval₂RingHom (eval (fun i : Fin n => y i.succ)) (y 0)
  have hp' : specialize P = 0 := (eval_split y p).trans hyp
  have hq' : specialize Q = 0 := (eval_split y q).trans hyq
  have h := congrArg specialize huv
  rw [map_add, map_mul, map_mul, hp', hq', zero_mul, zero_mul, zero_add] at h
  simpa [specialize, P, Q] using h.symm

private lemma finite_factors {n : ℕ} (v : ℤ → Fin n → ℤ)
    (h : ∀ p : MvPolynomial (Fin n) ℤ, Irreducible p → {x : ℤ | eval (v x) p = 0}.Finite)
    (p : MvPolynomial (Fin n) ℤ) : p ≠ 0 → {x : ℤ | eval (v x) p = 0}.Finite := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit p hp =>
    intro _
    exact Set.finite_empty.subset fun x hx => ((hp.map (eval (v x))).ne_zero hx).elim
  | mul p q hp hq ih =>
    intro _
    exact ((h q hq).union (ih hp)).subset fun x hx => by
      simpa only [Set.mem_union, Set.mem_ofPred_eq, map_mul, mul_eq_zero] using hx

private lemma tower_finite (geometry : H1) (approximation : H2) (b : ℕ → ℝ)
    (hb : b 0 = 1) (halg : ∀ j, IsAlgebraic ℚ (b j))
    (hdeg : ∀ j, (minpoly ℚ (b (j + 1))).natDegree = 3 ^ (j + 1))
    (hcube : ∀ j, 0 < j → b (j + 1) ^ 3 = b j) (k : ℕ) :
    ∀ p : MvPolynomial (Fin (k + 1)) ℤ, p ≠ 0 →
      {x : ℤ | eval (fun i => ⌊b (k - i.val) * (x : ℝ)⌋) p = 0}.Finite := by
  induction k with
  | zero =>
    intro p hp
    simpa [hb] using finite_one p hp
  | succ k ih =>
    let n := k + 1
    let a (i : Fin (n + 1)) := b (n - i.val)
    let y (x : ℤ) (i : Fin (n + 1)) := ⌊a i * (x : ℝ)⌋
    have ha : a (Fin.last n) = 1 := by simp [a, hb]
    have htail (x : ℤ) (i : Fin n) : y x i.succ = ⌊b (k - i.val) * (x : ℝ)⌋ := by
      simp [y, a, n]
    apply finite_factors y
    intro p hp
    let P := finSuccEquiv ℤ n p
    by_cases hP : P.natDegree = 0
    · have hconst : Polynomial.C (P.coeff 0) = P := Polynomial.eq_C_of_natDegree_eq_zero hP |>.symm
      have hcoeff : P.coeff 0 ≠ 0 := by
        intro hc
        have hh : P = 0 := by rw [← hconst, hc, map_zero]
        exact hp.ne_zero ((finSuccEquiv ℤ n).injective (hh.trans (map_zero _).symm))
      refine (ih _ hcoeff).subset fun x hx => ?_
      have hz := (eval_split (y x) p).trans hx
      change Polynomial.eval₂ _ _ P = 0 at hz
      rw [← hconst, Polynomial.eval₂_C] at hz
      simpa only [Set.mem_ofPred_eq, htail] using hz
    · have hjet := geometry n b hb (fun j _ => hdeg j) (fun j _ => hcube j)
        p.totalDegree (homogeneousComponent p.totalDegree p) (top_ne_zero hp.ne_zero)
        (homogeneousComponent_isHomogeneous _ _)
      obtain ⟨q, hres, hvan⟩ := approximation n (Nat.succ_pos _) a ha
        (fun i => halg _) p hp hP hjet
      refine (ih _ hres).subset fun x hx => ?_
      have htube (i : Fin (n + 1)) : |(y x i : ℝ) - a i * (y x (Fin.last n) : ℝ)| ≤ 1 := by
        simp only [y, ha, one_mul, Int.floor_intCast]
        have hlo := Int.floor_le (a i * (x : ℝ))
        have hhi := Int.lt_floor_add_one (a i * (x : ℝ))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hz := resultant_zero_at_common_root p q hP (y x) hx (hvan (y x) htube hx)
      simpa only [Set.mem_ofPred_eq, htail] using hz

theorem main : H1 → H2 → type_of% @OMA.S_mo_23163.main := by
  intro geometry approximation n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let b (j : ℕ) : ℝ := if j = 0 then 1 else (2 : ℝ) ^ (((3 ^ j : ℕ) : ℝ)⁻¹)
  have hb : b 0 = 1 := by simp [b]
  have halg (j : ℕ) : IsAlgebraic ℚ (b j) := by
    by_cases hj : j = 0
    · simpa [hj, hb] using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℝ))
    · apply IsAlgebraic.of_pow (n := 3 ^ j) (by positivity)
      rw [show b j = _ from if_neg hj, Real.rpow_inv_natCast_pow (by norm_num) (by positivity)]
      exact isAlgebraic_algebraMap (x := (2 : ℚ))
  have hdeg (j : ℕ) : (minpoly ℚ (b (j + 1))).natDegree = 3 ^ (j + 1) := by
    simpa [b] using radical_degree (j + 1)
  have hcube (j : ℕ) (hj : 0 < j) : b (j + 1) ^ 3 = b j := by
    simp only [b, Nat.succ_ne_zero, hj.ne', if_false, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    rw [pow_succ]
    field_simp
    norm_num
  exact ⟨fun i => b (k - i.val), fun i => halg _,
    tower_finite geometry approximation b hb halg hdeg hcube k⟩

end OMA.R_mo_23163_R1
