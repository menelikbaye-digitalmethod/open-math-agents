import OMAStatements.S_mo_303493

open ArithmeticFunction hiding pow
open scoped ArithmeticFunction.Moebius
open OMA.S_mo_303493

namespace OMA.P_mo_303493

lemma pow_apply {a : ℂ} {n : ℕ} (hn : n ≠ 0) : pow a n = (n : ℂ) ^ a := by
  simp [pow, hn]

lemma pow_mul' (a : ℂ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    pow a (m * n) = pow a m * pow a n := by
  rw [pow_apply (mul_ne_zero hm hn), pow_apply hm, pow_apply hn, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]

lemma pow_one' (a : ℂ) : pow a 1 = 1 := by
  rw [pow_apply one_ne_zero]; simp

lemma isMult_pow (a : ℂ) : (pow a).IsMultiplicative :=
  IsMultiplicative.iff_ne_zero.mpr ⟨pow_one' a, fun hm hn _ => pow_mul' a hm hn⟩

lemma isMult_powInv (a : ℂ) : (powInv a).IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul (isMult_pow a)

lemma isMult_prod (M : Multiset (ArithmeticFunction ℂ)) (h : ∀ g ∈ M, g.IsMultiplicative) :
    M.prod.IsMultiplicative := by
  induction M using Multiset.induction_on with
  | empty => simp [isMultiplicative_one]
  | cons g M ih =>
    rw [Multiset.prod_cons]
    exact (h g (Multiset.mem_cons_self _ _)).mul
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

lemma isMult_f (A B : Multiset ℂ) : (f A B).IsMultiplicative := by
  refine IsMultiplicative.mul (isMult_prod _ ?_) (isMult_prod _ ?_)
  · intro g hg
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hg
    exact isMult_pow a
  · intro g hg
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hg
    exact isMult_powInv a

lemma term_shift {h : ArithmeticFunction ℂ} {g : ℕ → ℂ} {a : ℂ}
    (hh : ∀ n ≠ 0, h n = g n * (n : ℂ) ^ a) (s : ℂ) :
    LSeries.term (fun n => h n) s = LSeries.term g (s - a) := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hh n hn,
      Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), div_div_eq_mul_div]

lemma pow_L (a s : ℂ) (hs : a.re + 1 < s.re) :
    LSeriesSummable (fun n => pow a n) s ∧ LSeries (fun n => pow a n) s = riemannZeta (s - a) := by
  have ht := term_shift (h := pow a) (g := 1) (a := a) (fun n hn => by simp [pow_apply hn]) s
  have hs' : 1 < (s - a).re := by simp; linarith
  refine ⟨?_, ?_⟩
  · unfold LSeriesSummable; rw [ht]; exact LSeriesSummable_one_iff.mpr hs'
  · unfold LSeries; rw [ht]; exact LSeries_one_eq_riemannZeta hs'

lemma powInv_L (a s : ℂ) (hs : a.re + 1 < s.re) :
    LSeriesSummable (fun n => powInv a n) s ∧
      LSeries (fun n => powInv a n) s = (riemannZeta (s - a))⁻¹ := by
  have ht := term_shift (h := powInv a) (g := fun n => ((μ n : ℤ) : ℂ)) (a := a)
    (fun n hn => by simp [powInv, pow_apply hn]) s
  have hs' : 1 < (s - a).re := by simp; linarith
  refine ⟨?_, ?_⟩
  · unfold LSeriesSummable; rw [ht]; exact LSeriesSummable_moebius_iff.mpr hs'
  · unfold LSeries; rw [ht]
    have := LSeries_one_mul_Lseries_moebius hs'
    rw [LSeries_one_eq_riemannZeta hs'] at this
    exact (eq_inv_of_mul_eq_one_right this)

lemma prod_L (M : Multiset ℂ) (F : ℂ → ArithmeticFunction ℂ) (Z : ℂ → ℂ) (s : ℂ)
    (hF : ∀ c ∈ M, LSeriesSummable (fun n => F c n) s ∧ LSeries (fun n => F c n) s = Z c) :
    LSeriesSummable (fun n => (M.map F).prod n) s ∧
      LSeries (fun n => (M.map F).prod n) s = (M.map Z).prod := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    have h1 : (fun n => (1 : ArithmeticFunction ℂ) n) = LSeries.delta := by
      funext n; simp [one_apply, LSeries.delta]
    rw [h1, LSeries_delta]
    refine ⟨?_, rfl⟩
    unfold LSeriesSummable
    rw [show LSeries.term LSeries.delta s = fun n => if n = 1 then 1 else 0 from funext (LSeries.term_delta s)]
    exact (hasSum_ite_eq 1 (1 : ℂ)).summable
  | cons c M ih =>
    have h1 := hF c (Multiset.mem_cons_self _ _)
    have h2 := ih (fun x hx => hF x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨LSeriesSummable_mul h1.1 h2.1, by rw [LSeries_mul' h1.1 h2.1, h1.2, h2.2]⟩

lemma f_L (A B : Multiset ℂ) (s : ℂ) (hs : ∀ c ∈ A + B, c.re + 1 < s.re) :
    LSeriesSummable (fun n => f A B n) s ∧ LSeries (fun n => f A B n) s = zetaRatio A B s := by
  have hA := prod_L A pow (fun a => riemannZeta (s - a)) s
    (fun c hc => pow_L c s (hs c (Multiset.mem_add.mpr (Or.inl hc))))
  have hB := prod_L B powInv (fun a => (riemannZeta (s - a))⁻¹) s
    (fun c hc => powInv_L c s (hs c (Multiset.mem_add.mpr (Or.inr hc))))
  refine ⟨LSeriesSummable_mul hA.1 hB.1, ?_⟩
  rw [f, LSeries_mul' hA.1 hB.1, hA.2, hB.2, zetaRatio, Multiset.prod_map_inv, div_eq_mul_inv]

end OMA.P_mo_303493

open ArithmeticFunction hiding pow
open scoped ArithmeticFunction.Moebius
open OMA.S_mo_303493

namespace OMA.P_mo_303493

lemma bell_coeff (g : ArithmeticFunction ℂ) (p k : ℕ) :
    PowerSeries.coeff k (bell g p) = g (p ^ k) := by
  simp [bell]

lemma bell_mul (g h : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) :
    bell (g * h) p = bell g p * bell h p := by
  ext k
  rw [bell_coeff, PowerSeries.coeff_mul, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => g x * h y), Nat.sum_divisors_prime_pow hp,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (bell g p) *
      PowerSeries.coeff j (bell h p))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [bell_coeff, bell_coeff, Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]

lemma bell_one {p : ℕ} (hp : p.Prime) : bell 1 p = 1 := by
  ext k
  rw [bell_coeff, one_apply, PowerSeries.coeff_one]
  simp [hp.ne_one]

lemma bell_prod (M : Multiset ℂ) (F : ℂ → ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) :
    bell (M.map F).prod p = (M.map fun c => bell (F c) p).prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using bell_one hp
  | cons c M ih => simp [Multiset.map_cons, Multiset.prod_cons, bell_mul _ _ hp, ih]

lemma pow_prime_pow (a : ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pow a (p ^ k) = ((p : ℂ) ^ a) ^ k := by
  induction k with
  | zero => simp [pow_one']
  | succ k ih =>
    rw [_root_.pow_succ, pow_mul' a (pow_ne_zero _ hp.ne_zero) hp.ne_zero, ih,
      pow_apply hp.ne_zero, _root_.pow_succ]

lemma geom_mul (r : ℂ) :
    PowerSeries.mk (fun k => r ^ k) * (1 - PowerSeries.C r * PowerSeries.X) = 1 := by
  ext n
  have e : PowerSeries.mk (fun k => r ^ k) * (PowerSeries.C r * PowerSeries.X) =
      PowerSeries.C r * PowerSeries.mk (fun k => r ^ k) * PowerSeries.X := by ring
  rw [mul_sub, mul_one, e, map_sub]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
    simp [_root_.pow_succ, mul_comm]

lemma bell_pow (a : ℂ) {p : ℕ} (hp : p.Prime) :
    bell (pow a) p * (1 - PowerSeries.C ((p : ℂ) ^ a) * PowerSeries.X) = 1 := by
  have : bell (pow a) p = PowerSeries.mk (fun k => ((p : ℂ) ^ a) ^ k) := by
    ext k; simp [bell, pow_prime_pow a hp]
  rw [this, geom_mul]

lemma bell_powInv (a : ℂ) {p : ℕ} (hp : p.Prime) :
    bell (powInv a) p = 1 - PowerSeries.C ((p : ℂ) ^ a) * PowerSeries.X := by
  ext k
  rw [bell_coeff, powInv, pmul_apply, intCoe_apply, pow_prime_pow a hp, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one]
  rcases k with _ | _ | k
  · simp
  · simp [moebius_apply_prime hp]
  · rw [moebius_apply_prime_pow hp (by omega)]; simp

lemma bell_f (A B : Multiset ℂ) {p : ℕ} (hp : p.Prime) :
    bell (f A B) p * eulerFactor A p = eulerFactor B p := by
  rw [f, bell_mul _ _ hp, bell_prod _ _ hp, bell_prod _ _ hp, eulerFactor, eulerFactor,
    mul_right_comm, ← Multiset.prod_map_mul]
  simp only [bell_pow _ hp, bell_powInv _ hp, Multiset.map_const', Multiset.prod_replicate,
    one_pow, one_mul]

lemma eulerFactor_ne_zero (C : Multiset ℂ) (p : ℕ) : eulerFactor C p ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp [eulerFactor, map_multiset_prod, Multiset.map_map] at this

end OMA.P_mo_303493

namespace OMA.P_mo_303493

noncomputable def polyF (C : Multiset ℂ) (p : ℕ) : Polynomial ℂ :=
  (C.map fun c => 1 - Polynomial.C ((p : ℂ) ^ c) * Polynomial.X).prod

lemma eulerFactor_eq_coe (C : Multiset ℂ) (p : ℕ) :
    eulerFactor C p = (polyF C p : PowerSeries ℂ) := by
  rw [eulerFactor, polyF, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod,
    Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun c _ => ?_
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

lemma eulerFactor_add (M N : Multiset ℂ) (p : ℕ) :
    eulerFactor (M + N) p = eulerFactor M p * eulerFactor N p := by
  simp [eulerFactor, Multiset.map_add, Multiset.prod_add]

lemma cpow_ne_zero' {p : ℕ} (hp : p.Prime) (c : ℂ) : (p : ℂ) ^ c ≠ 0 := by
  simp [Complex.cpow_eq_zero_iff, hp.ne_zero]

lemma polyF_ne_zero (C : Multiset ℂ) (p : ℕ) : polyF C p ≠ 0 := by
  intro h
  apply eulerFactor_ne_zero C p
  rw [eulerFactor_eq_coe, h, Polynomial.coe_zero]

lemma polyF_roots (C : Multiset ℂ) {p : ℕ} (hp : p.Prime) :
    (polyF C p).roots = C.map fun c => ((p : ℂ) ^ c)⁻¹ := by
  induction C using Multiset.induction_on with
  | empty => simp [polyF]
  | cons c C ih =>
    have hne := polyF_ne_zero (c ::ₘ C) p
    have e : polyF (c ::ₘ C) p = (1 - Polynomial.C ((p : ℂ) ^ c) * Polynomial.X) * polyF C p := by
      simp [polyF, Multiset.map_cons, Multiset.prod_cons]
    rw [e] at hne ⊢
    rw [Polynomial.roots_mul hne, ih, Multiset.map_cons, ← Multiset.singleton_add]
    congr 1
    have : (1 - Polynomial.C ((p : ℂ) ^ c) * Polynomial.X) =
        -(Polynomial.C ((p : ℂ) ^ c) * Polynomial.X - Polynomial.C 1) := by simp
    rw [this, Polynomial.roots_neg, Polynomial.roots_C_mul_X_sub_C _ (cpow_ne_zero' hp c), mul_one]

lemma map_eq_of_eulerFactor_eq {M N : Multiset ℂ} {p : ℕ} (hp : p.Prime)
    (h : eulerFactor M p = eulerFactor N p) :
    M.map (fun c => (p : ℂ) ^ c) = N.map (fun c => (p : ℂ) ^ c) := by
  rw [eulerFactor_eq_coe, eulerFactor_eq_coe, Polynomial.coe_inj] at h
  have h2 := congrArg (fun P => (Polynomial.roots P).map Inv.inv) h
  simpa [polyF_roots _ hp, Multiset.map_map, Function.comp_def] using h2

lemma prime_unique {d : ℂ} (hd : d ≠ 0) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h1 : (p : ℂ) ^ d = 1) (h2 : (q : ℂ) ^ d = 1) : p = q := by
  have hlog : ∀ {r : ℕ}, r.Prime → (r : ℂ) ^ d = 1 →
      0 < Real.log r ∧ ∃ k : ℤ, k ≠ 0 ∧ (Real.log r : ℂ) * d = k * (2 * Real.pi * Complex.I) := by
    intro r hr h
    have hpos : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr.one_lt)
    refine ⟨hpos, ?_⟩
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne_zero), Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hl : Complex.log r = (Real.log r : ℂ) := by
      rw [Complex.ofReal_log (by positivity)]; simp
    rw [hl] at hk
    refine ⟨k, ?_, hk⟩
    rintro rfl
    simp only [Int.cast_zero, zero_mul, mul_eq_zero, Complex.ofReal_eq_zero] at hk
    rcases hk with hk | hk
    · exact hpos.ne' hk
    · exact hd hk
  obtain ⟨hLp, k1, hk1, e1⟩ := hlog hp h1
  obtain ⟨hLq, k2, hk2, e2⟩ := hlog hq h2
  have hI : (2 * Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e4c : ((Real.log q * k1 : ℝ) : ℂ) = ((Real.log p * k2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_intCast]
    refine mul_right_cancel₀ hI ?_
    linear_combination (-(Real.log q : ℂ)) * e1 + (Real.log p : ℂ) * e2
  have e4 : Real.log q * k1 = Real.log p * k2 := Complex.ofReal_injective e4c
  have e5 : (k1.natAbs : ℝ) * Real.log q = (k2.natAbs : ℝ) * Real.log p := by
    have := congrArg abs e4
    rw [abs_mul, abs_mul, abs_of_pos hLq, abs_of_pos hLp] at this
    simp only [Nat.cast_natAbs, Int.cast_abs]
    linarith
  have e6 : ((q ^ k1.natAbs : ℕ) : ℝ) = ((p ^ k2.natAbs : ℕ) : ℝ) := by
    apply Real.log_injOn_pos
    · simp only [Set.mem_Ioi]; exact_mod_cast pow_pos hq.pos _
    · simp only [Set.mem_Ioi]; exact_mod_cast pow_pos hp.pos _
    · push_cast; rw [Real.log_pow, Real.log_pow, e5]
  have e7 : q ^ k1.natAbs = p ^ k2.natAbs := by exact_mod_cast e6
  have hdvd : p ∣ q ^ k1.natAbs := e7 ▸ dvd_pow_self p (Int.natAbs_ne_zero.mpr hk2)
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd)

lemma exists_prime_injOn (S : Finset ℂ) :
    ∃ p : ℕ, p.Prime ∧ Set.InjOn (fun c : ℂ => (p : ℂ) ^ c) S := by
  let bad : Set ℕ := ⋃ x ∈ (S ×ˢ S : Finset (ℂ × ℂ)),
    {p | p.Prime ∧ x.1 ≠ x.2 ∧ (p : ℂ) ^ (x.1 - x.2) = 1}
  have hfin : bad.Finite := by
    refine Set.Finite.biUnion (S ×ˢ S).finite_toSet fun x _ => Set.Subsingleton.finite ?_
    rintro p ⟨hp, hne, h1⟩ q ⟨hq, -, h2⟩
    exact prime_unique (sub_ne_zero.mpr hne) hp hq h1 h2
  obtain ⟨p, hp, hpb⟩ := (Nat.infinite_setOfPred_prime.sdiff hfin).nonempty
  refine ⟨p, hp, fun c1 h1 c2 h2 he => ?_⟩
  by_contra hne
  apply hpb
  simp only [bad, Set.mem_iUnion]
  refine ⟨(c1, c2), Finset.mem_product.mpr ⟨h1, h2⟩, hp, hne, ?_⟩
  simp only at he ⊢
  rw [Complex.cpow_sub _ _ (by exact_mod_cast hp.ne_zero), he, div_self (cpow_ne_zero' hp c2)]

lemma map_inj_of_injOn {M N : Multiset ℂ} {φ : ℂ → ℂ} (hφ : Set.InjOn φ {x | x ∈ M + N})
    (h : M.map φ = N.map φ) : M = N := by
  classical
  ext x
  by_cases hx : x ∈ M + N
  · have key : ∀ T : Multiset ℂ, (∀ y ∈ T, y ∈ M + N) → T.count x = (T.map φ).count (φ x) := by
      intro T hT
      rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
      congr 1
      apply Multiset.filter_congr
      intro y hy
      exact ⟨fun e => e ▸ rfl, fun e => hφ hx (hT y hy) e⟩
    rw [key M (fun y hy => Multiset.mem_add.mpr (Or.inl hy)),
      key N (fun y hy => Multiset.mem_add.mpr (Or.inr hy)), h]
  · rw [Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_add.mpr (Or.inl h))),
      Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_add.mpr (Or.inr h)))]

lemma disj_cancel {A B A' B' : Multiset ℂ} (h : B + A' = B' + A) (hd : Disjoint A B)
    (hd' : Disjoint A' B') : A = A' ∧ B = B' := by
  classical
  have key : ∀ x, A.count x = A'.count x ∧ B.count x = B'.count x := by
    intro x
    have e := congrArg (Multiset.count x) h
    simp only [Multiset.count_add] at e
    have d1 : A.count x = 0 ∨ B.count x = 0 := by
      rcases Nat.eq_zero_or_pos (A.count x) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Multiset.count_eq_zero.mpr
          (Multiset.disjoint_left.mp hd (Multiset.count_pos.mp h0)))
    have d2 : A'.count x = 0 ∨ B'.count x = 0 := by
      rcases Nat.eq_zero_or_pos (A'.count x) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Multiset.count_eq_zero.mpr
          (Multiset.disjoint_left.mp hd' (Multiset.count_pos.mp h0)))
    omega
  exact ⟨Multiset.ext.mpr fun x => (key x).1, Multiset.ext.mpr fun x => (key x).2⟩

lemma exists_bound (M : Multiset ℂ) : ∃ σ : ℝ, ∀ c ∈ M, c.re + 1 ≤ σ := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a M ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨max σ (a.re + 1), fun c hc => ?_⟩
    rcases Multiset.mem_cons.mp hc with rfl | hc
    · exact le_max_right _ _
    · exact (hσ c hc).trans (le_max_left _ _)

end OMA.P_mo_303493

open OMA.P_mo_303493 in
theorem OMA.solution : type_of% @OMA.S_mo_303493.main := by
  refine ⟨fun A B => ⟨isMult_f A B, fun s hs => f_L A B s hs⟩, ?_, ?_⟩
  · intro g hg A B
    tfae_have 1 → 2 := by
      rintro rfl p hp
      exact bell_f A B hp
    tfae_have 2 → 1 := by
      intro h
      refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers g hg (f A B)
        (isMult_f A B)).mpr ?_
      intro p k hp
      have e : bell g p = bell (f A B) p :=
        mul_right_cancel₀ (eulerFactor_ne_zero A p) ((h p hp).trans (bell_f A B hp).symm)
      simpa [bell_coeff] using congrArg (PowerSeries.coeff k) e
    tfae_have 1 → 3 := by
      rintro rfl
      obtain ⟨σ, hσ⟩ := exists_bound (A + B)
      exact ⟨σ, fun s hs => f_L A B s fun c hc => (hσ c hc).trans_lt hs⟩
    tfae_have 3 → 1 := by
      rintro ⟨σ0, hσ0⟩
      obtain ⟨σ, hσ⟩ := exists_bound (A + B)
      have hF : ∀ s : ℂ, σ < s.re → LSeriesSummable (fun n => f A B n) s ∧
          LSeries (fun n => f A B n) s = zetaRatio A B s :=
        fun s hs => f_L A B s fun c hc => (hσ c hc).trans_lt hs
      have hx0 : σ0 < ((max σ0 σ + 1 : ℝ) : ℂ).re := by
        simp only [Complex.ofReal_re]; linarith [le_max_left σ0 σ]
      have hx1 : σ < ((max σ0 σ + 1 : ℝ) : ℂ).re := by
        simp only [Complex.ofReal_re]; linarith [le_max_right σ0 σ]
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · refine LSeries.eq_of_LSeries_eventually_eq (f := fun n => g n) (g := fun n => f A B n)
          ?_ ?_ ?_ hn
        · exact ((hσ0 _ hx0).1.abscissaOfAbsConv_le).trans_lt (EReal.coe_lt_top _)
        · exact ((hF _ hx1).1.abscissaOfAbsConv_le).trans_lt (EReal.coe_lt_top _)
        · filter_upwards [Filter.eventually_gt_atTop (max σ0 σ)] with x hx
          rw [(hσ0 x (by simpa using (le_max_left _ _).trans_lt hx)).2,
            (hF x (by simpa using (le_max_right _ _).trans_lt hx)).2]
    tfae_finish
  · intro A B A' B' hd hd'
    constructor
    · intro h
      obtain ⟨p, hp, hinj⟩ := exists_prime_injOn ((A + B + A' + B').toFinset)
      have e1 := bell_f A B hp
      have e2 := bell_f A' B' hp
      rw [h] at e1
      have e3 : eulerFactor (B + A') p = eulerFactor (B' + A) p := by
        rw [eulerFactor_add, eulerFactor_add, ← e1, ← e2]
        ring
      refine disj_cancel (map_inj_of_injOn (hinj.mono ?_) (map_eq_of_eulerFactor_eq hp e3)) hd hd'
      intro x hx
      simp only [Set.mem_ofPred_eq, Multiset.mem_add, Finset.mem_coe, Multiset.mem_toFinset] at hx ⊢
      tauto
    · rintro ⟨rfl, rfl⟩
      rfl
