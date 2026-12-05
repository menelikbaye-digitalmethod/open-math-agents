import OMAStatements.S_wpc_exponential_closedness

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Reduction wpc-exponential-closedness.R1 of Zilber's Exponential-Algebraic Closedness Conjecture

/-!
Zero-Dimensional and Zero-Ideal Solutions, Coordinate Non-Constancy, and Dimension Split

Proves unconditionally:
1. Zero-Ideal Solution (`exists_exp_zero_of_bot`): for any `n : ℕ`, if `I = ⊥`, then `z = 0`
   satisfies `(z, exp(z)) ∈ V(I)` since every element of `⊥` vanishes identically.
2. Zero-Dimensional Prime-Ideal Classification (`C_not_mem_of_ne_top`, `ideal_eq_bot_of_zero_dim`,
   `exists_exp_zero_of_zero_dim`): in dimension `n = 0`, `Fin 0 ⊕ Fin 0` is empty, so every
   polynomial in `PolyRing 0` is a scalar constant `MvPolynomial.C c`; since `I` is prime
   (`I ≠ ⊤`) and every nonzero scalar is invertible, `I = ⊥`, solving `n = 0` unconditionally.
3. Additive and Multiplicative Coordinate Non-Constancy (`add_coord_sub_C_not_mem`,
   `mul_coord_sub_C_not_mem`): for every `i : Fin n` and every `c : ℂ`, `IsAdditivelyFree I`
   forces `X (Sum.inl i) - C c ∉ I`, while `(∏ j, X (Sum.inr j)) ∉ I` combined with
   `IsMultiplicativelyFree I` forces `X (Sum.inr i) - C c ∉ I` (both for `c = 0` via monomial
   divisibility and for `c ≠ 0` via the unit indicator tuple).

Splits the remaining nontrivial ideals (`1 ≤ n`, `I ≠ ⊥`, with coordinate non-constancy supplied)
by ambient dimension `n`:
* `H1`: One-dimensional exponential-algebraic closedness in `ℂ × ℂˣ` (`n = 1` — proved theorem
  by D. Marker 2006 and P. D'Aquino, A. Macintyre, and G. Terzo 2010).
* `H2`: Higher-dimensional Zilber exponential-algebraic closedness (`2 ≤ n` — open).
-/

namespace OMA.R_wpc_exponential_closedness_R1

open OMA.S_wpc_exponential_closedness
open scoped BigOperators

/-- For the zero ideal `I = ⊥` in any dimension `n`, `z = 0` witnesses `(z, exp(z)) ∈ V(⊥)`. -/
private lemma exists_exp_zero_of_bot {n : ℕ} {I : Ideal (PolyRing n)} (hI : I = ⊥) :
    ∃ z : Fin n → ℂ,
      ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0 := by
  subst hI
  refine ⟨0, fun p hp => ?_⟩
  rw [Ideal.mem_bot.mp hp, map_zero]

/-- No nonzero scalar constant `MvPolynomial.C c` belongs to a proper ideal `I ≠ ⊤`. -/
private lemma C_not_mem_of_ne_top {n : ℕ} {I : Ideal (PolyRing n)}
    (hne : I ≠ ⊤) {c : ℂ} (hc : c ≠ 0) (hmem : MvPolynomial.C c ∈ I) : False := by
  have h1 : (1 : PolyRing n) ∈ I := by
    have hmul : MvPolynomial.C c⁻¹ * MvPolynomial.C c ∈ I := I.mul_mem_left _ hmem
    rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at hmul
  exact hne (I.eq_top_iff_one.mpr h1)

/-- In dimension `n = 0`, every prime ideal `I` of `PolyRing 0` is `⊥`. -/
private lemma ideal_eq_bot_of_zero_dim {I : Ideal (PolyRing 0)} (hprime : I.IsPrime) :
    I = ⊥ := by
  refine le_bot_iff.mp fun p hp => Ideal.mem_bot.mpr ?_
  have hpC : p = MvPolynomial.C (p.coeff 0) := p.eq_C_of_isEmpty
  by_cases hc : p.coeff 0 = 0
  · rw [hpC, hc, map_zero]
  · have hCmem : MvPolynomial.C (p.coeff 0) ∈ I := by
      rw [← hpC]
      exact hp
    exact (C_not_mem_of_ne_top hprime.ne_top hc hCmem).elim

/-- Unconditional solution in dimension `n = 0` for any prime ideal `I` of `PolyRing 0`. -/
private lemma exists_exp_zero_of_zero_dim {I : Ideal (PolyRing 0)} (hprime : I.IsPrime) :
    ∃ z : Fin 0 → ℂ,
      ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0 :=
  exists_exp_zero_of_bot (ideal_eq_bot_of_zero_dim hprime)

/-- Additive freeness rules out every coordinate specialization `X (Sum.inl i) = c` modulo `I`. -/
private lemma add_coord_sub_C_not_mem {n : ℕ} {I : Ideal (PolyRing n)}
    (hadd : IsAdditivelyFree I) (i : Fin n) (c : ℂ) :
    MvPolynomial.X (Sum.inl i) - MvPolynomial.C c ∉ I := by
  intro hmem
  let m : Fin n → ℤ := fun j => if j = i then 1 else 0
  have hsum :
      (∑ j : Fin n, MvPolynomial.C (m j : ℂ) * MvPolynomial.X (Sum.inl j)) =
        (MvPolynomial.X (Sum.inl i) : PolyRing n) := by
    rw [Finset.sum_eq_single i]
    · dsimp only [m]
      rw [if_pos rfl, Int.cast_one, map_one, one_mul]
    · intro j _ hji
      dsimp only [m]
      rw [if_neg hji, Int.cast_zero, map_zero, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hm_mem :
      (∑ j : Fin n, MvPolynomial.C (m j : ℂ) * MvPolynomial.X (Sum.inl j)) -
        MvPolynomial.C c ∈ I := by
    rwa [hsum]
  have hm0 : m = 0 := hadd m c hm_mem
  have h1 : m i = 0 := congrFun hm0 i
  dsimp only [m] at h1
  rw [if_pos rfl] at h1
  exact one_ne_zero h1

/-- Non-containment in coordinate hyperplanes together with multiplicative freeness rules out
every multiplicative coordinate specialization `X (Sum.inr i) = c` modulo `I`. -/
private lemma mul_coord_sub_C_not_mem {n : ℕ} {I : Ideal (PolyRing n)}
    (hprod : (∏ j : Fin n, MvPolynomial.X (Sum.inr j)) ∉ I)
    (hmul : IsMultiplicativelyFree I) (i : Fin n) (c : ℂ) :
    MvPolynomial.X (Sum.inr i) - MvPolynomial.C c ∉ I := by
  intro hmem
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, sub_zero] at hmem
    obtain ⟨q, hq⟩ :=
      Finset.dvd_prod_of_mem
        (fun j : Fin n => (MvPolynomial.X (Sum.inr j) : PolyRing n)) (Finset.mem_univ i)
    rw [hq] at hprod
    exact hprod (I.mul_mem_right q hmem)
  · let m : Fin n → ℤ := fun j => if j = i then 1 else 0
    have hprod1 :
        (∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ (m j).toNat) =
          (MvPolynomial.X (Sum.inr i) : PolyRing n) := by
      rw [Finset.prod_eq_single i]
      · dsimp only [m]
        rw [if_pos rfl]
        exact pow_one _
      · intro j _ hji
        dsimp only [m]
        rw [if_neg hji]
        exact pow_zero _
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hprod2 :
        (∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ (-m j).toNat) = (1 : PolyRing n) := by
      refine Finset.prod_eq_one fun j _ => ?_
      dsimp only [m]
      by_cases hji : j = i
      · rw [if_pos hji]
        exact pow_zero _
      · rw [if_neg hji]
        exact pow_zero _
    have hm_mem :
        (∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ (m j).toNat) -
          MvPolynomial.C c * (∏ j : Fin n, MvPolynomial.X (Sum.inr j) ^ (-m j).toNat) ∈ I := by
      rwa [hprod1, hprod2, mul_one]
    have hm0 : m = 0 := hmul m c hc hm_mem
    have h1 : m i = 0 := congrFun hm0 i
    dsimp only [m] at h1
    rw [if_pos rfl] at h1
    exact one_ne_zero h1

/-- One-dimensional Exponential-Algebraic Closedness in `ℂ × ℂˣ` (`n = 1` — Marker 2006;
D'Aquino, Macintyre, and Terzo 2010). -/
def H1 : Prop :=
  ∀ I : Ideal (PolyRing 1),
    I ≠ ⊥ →
    I.IsPrime →
    (∏ i : Fin 1, MvPolynomial.X (Sum.inr i)) ∉ I →
    (∀ (i : Fin 1) (c : ℂ), MvPolynomial.X (Sum.inl i) - MvPolynomial.C c ∉ I) →
    (∀ (i : Fin 1) (c : ℂ), MvPolynomial.X (Sum.inr i) - MvPolynomial.C c ∉ I) →
    IsAdditivelyFree I →
    IsMultiplicativelyFree I →
    IsRotund I →
    ∃ z : Fin 1 → ℂ,
      ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

/-- Higher-dimensional Zilber Exponential-Algebraic Closedness (`2 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ I : Ideal (PolyRing n),
    I ≠ ⊥ →
    I.IsPrime →
    (∏ i : Fin n, MvPolynomial.X (Sum.inr i)) ∉ I →
    (∀ (i : Fin n) (c : ℂ), MvPolynomial.X (Sum.inl i) - MvPolynomial.C c ∉ I) →
    (∀ (i : Fin n) (c : ℂ), MvPolynomial.X (Sum.inr i) - MvPolynomial.C c ∉ I) →
    IsAdditivelyFree I →
    IsMultiplicativelyFree I →
    IsRotund I →
    ∃ z : Fin n → ℂ,
      ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

theorem main : H1 → H2 → type_of% @OMA.S_wpc_exponential_closedness.main := by
  intro h1 h2 n I hprime hprod hadd hmul hrot
  by_cases hbot : I = ⊥
  · exact exists_exp_zero_of_bot hbot
  · rcases n with _ | _ | m
    · exact exists_exp_zero_of_zero_dim hprime
    · exact h1 I hbot hprime hprod (add_coord_sub_C_not_mem hadd)
        (mul_coord_sub_C_not_mem hprod hmul) hadd hmul hrot
    · exact h2 (m + 2) (Nat.le_add_left 2 m) I hbot hprime hprod
        (add_coord_sub_C_not_mem hadd) (mul_coord_sub_C_not_mem hprod hmul)
        hadd hmul hrot

end OMA.R_wpc_exponential_closedness_R1
