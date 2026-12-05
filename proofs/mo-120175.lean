import OMAStatements.S_mo_120175

/-!
# Counterexample: a polynomial over an infinite field missing only one value

Following Peter Müller's characteristic-3 construction, let `k = F_3(t)`, let `E`
be its separable closure, and take a maximal intermediate field `K ⊆ E` omitting
a chosen square root `z` of `t`. Then every nonlinear separable irreducible over
`K` has even degree (hence every odd-degree separable polynomial over `K` has a
root), while `t` is neither a square nor a cube in `K`. Consequently
`f(X) = (X^2 - t)(X^3 - t)` omits `0`, yet attains every `c ≠ 0` (at `0` when
`c = t^2`, and via a root of the separable quintic `f(X) - c` otherwise).
-/

open Polynomial IntermediateField

namespace OMA.P_mo_120175

private lemma maximal_omitting {k E : Type*} [Field k] [Field E] [Algebra k E]
    (z : E) (hz : z ∉ (⊥ : IntermediateField k E)) :
    ∃ K : IntermediateField k E, z ∉ K ∧
      ∀ L : IntermediateField k E, K ≤ L → z ∉ L → L ≤ K := by
  obtain ⟨K, _, hK⟩ := zorn_le_nonempty₀ {K : IntermediateField k E | z ∉ K}
    (fun c hc hchain Y hY => by
      have : Nonempty c := ⟨⟨Y, hY⟩⟩
      have hdir : Directed (· ≤ ·) (fun L : c => L.1) := hchain.directedOn.directed_val
      refine ⟨⨆ L : c, L.1, fun hzsup => ?_, fun L hL => le_iSup (fun L : c => L.1) ⟨L, hL⟩⟩
      rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hzsup
      obtain ⟨L, hL⟩ := hzsup
      exact hc L.2 hL) ⊥ hz
  exact ⟨K, hK.1, fun L hle hav => hK.2 hav hle⟩

private lemma odd_separable_has_root {k E : Type*} [Field k] [Field E] [Algebra k E]
    [IsSepClosed E] {K : IntermediateField k E} {z : E} {a : k}
    (hz : z ∉ K) (hzsq : z ^ 2 = algebraMap k E a)
    (hmax : ∀ L : IntermediateField k E, K ≤ L → z ∉ L → L ≤ K)
    {p : K[X]} (hsep : p.Separable) (hodd : Odd p.natDegree) :
    ∃ x : K, p.eval x = 0 := by
  have hsq : ∀ y : K, y ^ 2 ≠ algebraMap k K a := fun y hy => by
    have heq : (y : E) ^ 2 = z ^ 2 := by
      rw [hzsq, IsScalarTower.algebraMap_apply k K E]
      exact (map_pow (algebraMap K E) y 2).symm.trans (congrArg (algebraMap K E) hy)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · exact hz (h ▸ y.2)
    · exact hz (neg_mem_iff.mp (h ▸ y.2))
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hodd.pos
  obtain ⟨facs, hprime, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp0
  have hsum : (facs.map Polynomial.natDegree).sum = p.natDegree := by
    have h0 : (0 : K[X]) ∉ facs := fun h0 => (hprime 0 h0).ne_zero rfl
    rw [← natDegree_multiset_prod facs h0]
    obtain ⟨u, hu⟩ := hprod
    rw [← hu, natDegree_mul (Multiset.prod_ne_zero h0) u.ne_zero,
      natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
  have hex : ∃ q ∈ facs, Odd q.natDegree := by
    by_contra hall
    push Not at hall
    have heven : ∀ s : Multiset K[X], (∀ q ∈ s, Even q.natDegree) →
        Even (s.map Polynomial.natDegree).sum := fun s =>
      Multiset.induction_on s (fun _ => ⟨0, rfl⟩) fun q s ih h => by
        simpa using (h q (Multiset.mem_cons_self q s)).add
          (ih fun r hr => h r (Multiset.mem_cons_of_mem hr))
    exact Nat.not_even_iff_odd.mpr hodd
      (hsum ▸ heven facs fun q hq => Nat.not_odd_iff_even.mp (hall q hq))
  obtain ⟨q, hq_mem, hq_odd⟩ := hex
  have hq_irr : Irreducible q := (hprime q hq_mem).irreducible
  have hq_dvd : q ∣ p := (Multiset.dvd_prod hq_mem).trans hprod.dvd
  have hq_sep : q.Separable := hsep.of_dvd hq_dvd
  have hq_deg1 : q.natDegree = 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := IsSepClosed.exists_aeval_eq_zero E q (degree_pos_of_irreducible hq_irr).ne' hq_sep
    have hxk : x ∉ K := fun hxK =>
      hq_irr.not_isRoot_of_natDegree_ne_one hne ((algebraMap K E).injective (by
        rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (⟨x, hxK⟩ : K)]; exact hx))
    have hzl : z ∈ K⟮x⟯ := by_contra fun hav =>
      hxk (hmax (K⟮x⟯.restrictScalars k) (fun y hy => K⟮x⟯.algebraMap_mem ⟨y, hy⟩) hav
        (mem_adjoin_simple_self K x))
    let r : K[X] := X ^ 2 - C (algebraMap k K a)
    have hr_mon : r.Monic := monic_X_pow_sub_C _ (by decide)
    have hr_irr : Irreducible r := irreducible_of_degree_le_three_of_not_isRoot
      (by simp [r]) fun y hy => hsq y (sub_eq_zero.mp (by simpa [r, IsRoot.def] using hy))
    have hr_ev : aeval z r = 0 := by
      simp [r, hzsq, ← IsScalarTower.algebraMap_apply k K E]
    let q' : K[X] := q * C q.leadingCoeff⁻¹
    have hq'_mon : q'.Monic := monic_mul_leadingCoeff_inv hq_irr.ne_zero
    have hq'_ev : aeval x q' = 0 := by simp [q', hx]
    have hdvd := IntermediateField.finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr hzl)
    rw [adjoin.finrank ⟨r, hr_mon, hr_ev⟩,
      (minpoly.eq_of_irreducible_of_monic hr_irr hr_ev hr_mon).symm,
      adjoin.finrank ⟨q', hq'_mon, hq'_ev⟩,
      (minpoly.eq_of_irreducible_of_monic (irreducible_mul_leadingCoeff_inv.mpr hq_irr) hq'_ev hq'_mon).symm,
      natDegree_X_pow_sub_C, natDegree_mul_leadingCoeff_inv _ hq_irr.ne_zero] at hdvd
    exact Nat.not_even_iff_odd.mpr hq_odd (even_iff_two_dvd.mpr hdvd)
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hq_irr.ne_zero, hq_deg1]; rfl)
  obtain ⟨u, rfl⟩ := hq_dvd
  exact ⟨x, by rw [eval_mul, hx, zero_mul]⟩

private lemma example_separable {K : Type*} [Field K] [CharP K 3]
    {t c : K} (hc : c ≠ 0) (htc : t ^ 2 ≠ c) :
    (((X ^ 2 - C t) * (X ^ 3 - C t) - C c : K[X])).Separable := by
  let b : K[X] := X ^ 3 - C t
  let p : K[X] := (X ^ 2 - C t) * b - C c
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hn2 : (2 : K) ≠ 0 := by
    have h := CharP.cast_eq_zero_iff K 3 2; norm_num at h; exact h
  have hd : p.derivative = C 2 * X * b := by
    simp only [p, b, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
      Nat.cast_ofNat, h3, map_zero, zero_mul, sub_zero, mul_zero, add_zero]
    ring
  have hC : IsCoprime p (C (2 : K)) :=
    ⟨0, C (2 : K)⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hn2, map_one]⟩
  have hX : IsCoprime p X := by
    let q : K[X] := X ^ 4 - C t * X ^ 2 - C t * X
    have he : p = X * q + C (t ^ 2 - c) := by simp only [p, b, q, map_sub, map_pow]; ring
    have hz : C (t ^ 2 - c)⁻¹ * C (t ^ 2 - c) = (1 : K[X]) := by
      rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr htc), map_one]
    exact ⟨C (t ^ 2 - c)⁻¹, -(C (t ^ 2 - c)⁻¹ * q), by rw [he]; linear_combination hz⟩
  have hb : IsCoprime p b := by
    have hz : C c⁻¹ * C c = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    exact ⟨-C c⁻¹, C c⁻¹ * (X ^ 2 - C t), by dsimp only [p]; linear_combination hz⟩
  rw [separable_def, hd]
  exact (hC.mul_right hX).mul_right hb

end OMA.P_mo_120175

open Polynomial IntermediateField OMA.P_mo_120175 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120175.main) := by
  intro hmain
  let k := RatFunc (ZMod 3)
  let E := SeparableClosure k
  let t : k := RatFunc.X
  have : CharP k 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) k).injective 3
  have : CharP E 3 := charP_of_injective_algebraMap (algebraMap k E).injective 3
  have hnotpow : ∀ (m : ℕ), m = 2 ∨ m = 3 → ∀ x : k, x ^ m ≠ t := by
    intro m hm x hx
    have hx0 : x ≠ 0 := fun h0 => RatFunc.X_ne_zero (show t = 0 by
      rw [← hx, h0, zero_pow]; rcases hm with rfl | rfl <;> decide)
    rcases hm with rfl | rfl
    · have h := congrArg RatFunc.intDegree hx
      rw [sq, RatFunc.intDegree_mul hx0 hx0, RatFunc.intDegree_X] at h; omega
    · have h := congrArg RatFunc.intDegree hx
      rw [pow_succ, sq, RatFunc.intDegree_mul (mul_ne_zero hx0 hx0) hx0,
        RatFunc.intDegree_mul hx0 hx0, RatFunc.intDegree_X] at h; omega
  have : NeZero (2 : E) := ⟨by simpa using (CharP.cast_eq_zero_iff E 3 2).not.mpr (by decide : ¬ 3 ∣ 2)⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap k E t) 2
  have hzbot : z ∉ (⊥ : IntermediateField k E) := fun h => by
    obtain ⟨y, hy⟩ := mem_bot.mp h
    exact hnotpow 2 (Or.inl rfl) y ((algebraMap k E).injective (by rw [map_pow, hy, hz]))
  obtain ⟨K, hzK, hmax⟩ := maximal_omitting z hzbot
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  have : Infinite k := Infinite.of_injective (algebraMap (Polynomial (ZMod 3)) k) (RatFunc.algebraMap_injective _)
  have : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  let a : K := algebraMap k K t
  let f : K[X] := (X ^ 2 - C a) * (X ^ 3 - C a)
  have hnsurj : ¬ Function.Surjective (fun x : K => f.eval x) := fun h => by
    obtain ⟨x, hx⟩ := h 0
    simp only [f, eval_mul, eval_sub, eval_pow, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hx
    rcases hx with h2 | h3
    · have heq : (x : E) ^ 2 = z ^ 2 := by
        rw [hz, IsScalarTower.algebraMap_apply k K E]
        exact (map_pow (algebraMap K E) x 2).symm.trans (congrArg (algebraMap K E) h2)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
      · exact hzK (h ▸ x.2)
      · exact hzK (neg_mem_iff.mp (h ▸ x.2))
    · have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hx3 : (x : E) ^ 3 = algebraMap k E t := by
        rw [IsScalarTower.algebraMap_apply k K E]
        exact (map_pow (algebraMap K E) x 3).symm.trans (congrArg (algebraMap K E) h3)
      have heq := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable' k E (x : E) 3
      have hlo : k⟮(x : E) ^ 3⟯ ≤ (⊥ : IntermediateField k E) :=
        adjoin_simple_le_iff.mpr (mem_bot.mpr ⟨t, hx3.symm⟩)
      obtain ⟨y, hy⟩ := mem_bot.mp (hlo (heq ▸ mem_adjoin_simple_self k (x : E)))
      exact hnotpow 3 (Or.inr rfl) y ((algebraMap k E).injective (by rw [map_pow, hy, hx3]))
  have hfin : (Set.range (fun x : K => f.eval x))ᶜ.Finite :=
    (Set.finite_singleton (0 : K)).subset fun c hc => Set.mem_singleton_iff.mpr (by_contra fun hc0 => hc (by
      by_cases hct : a ^ 2 = c
      · exact ⟨0, by simpa [f, sq] using hct⟩
      · have hdeg : (f - C c).natDegree = 5 := by
          rw [natDegree_sub_C, natDegree_mul (X_pow_sub_C_ne_zero (by decide) a)
            (X_pow_sub_C_ne_zero (by decide) a), natDegree_X_pow_sub_C, natDegree_X_pow_sub_C]
        obtain ⟨y, hy⟩ := odd_separable_has_root hzK hz hmax (example_separable hc0 hct)
          (by rw [hdeg]; decide)
        exact ⟨y, by simpa only [eval_sub, eval_C, sub_eq_zero] using hy⟩))
  exact hfin.not_infinite (hmain K f hnsurj)
