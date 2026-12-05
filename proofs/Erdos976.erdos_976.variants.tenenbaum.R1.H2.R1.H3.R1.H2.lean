import OMAReductions.R_Erdos976_erdos_976_variants_tenenbaum_R1_H2_R1_H3_R1
import Mathlib

/-!
Proof of
`Erdos976.erdos_976.variants.tenenbaum.R1.H2.R1.H3.R1.H2`.

For an irreducible `f ∈ ℤ[X]` of degree `d ≥ 2`, write `U f + V f' = N` with `N ≠ 0`
(separability over `ℚ`, then clear denominators) and put `M = d! * |N|`.
For a residue `a`, let `g = f(M X + a) = c * R` with `R` primitive.
For a prime `p ≤ d` and `e = v_p(M)`, `p^(2e)` cannot divide `c`: otherwise it divides
`M f(a)` and `M f'(a)`, hence `M N`, but `v_p(M N) = e + v_p(N) < 2 e`.
Every coefficient of `g` of degree `k ≥ 2` is a multiple of `M^k`, hence of `p^(2e)`,
so the corresponding coefficient of `R` is divisible by `p`. Thus `R mod p` is a nonzero
polynomial of degree `< p` (for `p > d` this is automatic), so it does not vanish on all of
`ZMod p`.
-/

open Polynomial

namespace G976

/-- Bezout for `f` and its derivative over `ℤ`, up to a nonzero constant. -/
theorem bezout (f : ℤ[X]) (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ U V : ℤ[X], ∃ N : ℤ, N ≠ 0 ∧ U * f + V * derivative f = C N := by
  have sep : (f.map (Int.castRingHom ℚ)).Separable := hf.separable
  obtain ⟨A, B, hAB⟩ := sep
  obtain ⟨b₁, hb₁, h₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) A
  obtain ⟨b₂, hb₂, h₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) B
  set A' := IsLocalization.integerNormalization (nonZeroDivisors ℤ) A
  set B' := IsLocalization.integerNormalization (nonZeroDivisors ℤ) B
  have b₁0 : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁
  have b₂0 : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂
  refine ⟨A' * C b₂, B' * C b₁, b₁ * b₂, mul_ne_zero b₁0 b₂0, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  have alg : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := rfl
  rw [alg] at h₁ h₂
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h₁, h₂,
    ← Polynomial.derivative_map]
  simp only [zsmul_eq_mul, eq_intCast, Int.cast_mul, C_mul, ← C_eq_intCast]
  linear_combination (C (b₁ : ℚ) * C (b₂ : ℚ)) * hAB

/-- Coefficients of `f (M X + a)`. -/
theorem coeff_comp (f : ℤ[X]) (M a : ℤ) (k : ℕ) :
    (f.comp (C M * X + C a)).coeff k = (hasseDeriv k f).eval a * M ^ k := by
  have : f.comp (C M * X + C a) = (taylor a f).comp (C M * X) := by
    rw [taylor_apply, comp_assoc]
    simp [add_comm]
  rw [this, comp_C_mul_X_coeff, taylor_coeff]

/-- A counting helper: the count is below `p` once one residue fails. -/
theorem count_lt {P : ℕ → Prop} [DecidablePred P] {p u : ℕ} (hu : u < p) (hP : ¬ P u) :
    Nat.count P p < p := by
  rw [Nat.count_eq_card_filter_range]
  calc ((Finset.range p).filter P).card < (Finset.range p).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, fun h => hP ?_⟩
        exact (Finset.mem_filter.mp (h (Finset.mem_range.mpr hu))).2
    _ = p := Finset.card_range p

/-- The valuation step: with `M = d! * |N|` and a prime `p ≤ d`, the content `c` of
`f (M X + a)` is not divisible by `p ^ (2 v_p(M))`. -/
theorem content_not_dvd (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (hpd : p ≤ d) (N : ℤ) (hN : N ≠ 0)
    (c t0 t1 u v : ℤ) (hc0 : c ∣ t0) (hc1 : c ∣ t1 * ((d.factorial * N.natAbs : ℕ) : ℤ))
    (hb : u * t0 + v * t1 = N) :
    ¬ ((p : ℤ) ^ (2 * padicValNat p (d.factorial * N.natAbs)) ∣ c) := by
  intro h
  set M := d.factorial * N.natAbs with hM
  have hNa : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hf0 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hM0 : M ≠ 0 := Nat.mul_ne_zero hf0 hNa
  have hMN : (p : ℤ) ^ (2 * padicValNat p M) ∣ (M : ℤ) * N := by
    have e : (M : ℤ) * N = u * (t0 * M) + v * (t1 * M) := by rw [← hb]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right (h.trans (dvd_mul_of_dvd_left hc0 _)) _)
      (dvd_mul_of_dvd_right (h.trans hc1) _)
  have hnat : p ^ (2 * padicValNat p M) ∣ M * N.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hMN
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hle := (padicValNat_dvd_iff_le (Nat.mul_ne_zero hM0 hNa)).mp hnat
  rw [padicValNat.mul hM0 hNa] at hle
  have hval : padicValNat p M = padicValNat p d.factorial + padicValNat p N.natAbs :=
    padicValNat.mul hf0 hNa
  have hone : 1 ≤ padicValNat p d.factorial :=
    one_le_padicValNat_of_dvd hf0 (Nat.dvd_factorial hp.out.pos hpd)
  omega

/-- The exact target statement (with the `roots` abbreviation unfolded). -/
theorem solution : ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∃ M : ℕ, 0 < M ∧ ∃ R : Fin M → ℤ[X], ∃ c : Fin M → ℤ, ∀ a : Fin M,
      Irreducible (R a) ∧ 2 ≤ (R a).natDegree ∧
      (∀ p : ℕ, p.Prime → Nat.count (fun u : ℕ => (p : ℤ) ∣ (R a).eval (u : ℤ)) p < p) ∧
      ∀ u : ℕ, f.eval ((a.val + M * u : ℕ) : ℤ) = c a * (R a).eval (u : ℤ) := by
  intro f hf hd
  have hd0 : f.natDegree ≠ 0 := by omega
  have hprim : f.IsPrimitive := hf.isPrimitive hd0
  have hQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hf
  obtain ⟨U, V, N, hN, hUV⟩ := bezout f hQ
  set d := f.natDegree with hdd
  set M := d.factorial * N.natAbs with hM
  have hNa : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hM0 : M ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero d) hNa
  let g : Fin M → ℤ[X] := fun a => f.comp (C (M : ℤ) * X + C ((a : ℕ) : ℤ))
  refine ⟨M, Nat.pos_of_ne_zero hM0, fun a => (g a).primPart, fun a => (g a).content,
    fun a => ?_⟩
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM0
  have hgdeg : (g a).natDegree = d := by
    simp only [g]
    rw [natDegree_comp, natDegree_linear hMz, mul_one]
  have hg0 : g a ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hgdeg
    omega
  have hsplit := eq_C_content_mul_primPart (g a)
  have hc0 : (g a).content ≠ 0 := by
    intro h0
    exact hg0 (content_eq_zero_iff.mp h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- irreducibility, via Gauss's lemma
    apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (isPrimitive_primPart _)).mpr
    have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
    let : Invertible (M : ℚ) := invertibleOfNonzero hMq
    let e := algEquivCMulXAddC (M : ℚ) ((a : ℕ) : ℚ)
    have hge : (g a).map (Int.castRingHom ℚ) = e (f.map (Int.castRingHom ℚ)) := by
      simp only [g, e, algEquivCMulXAddC_apply, Polynomial.map_comp, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      simp [comp_eq_aeval]
    have hirr : Irreducible ((g a).map (Int.castRingHom ℚ)) := by
      rw [hge]
      exact (MulEquiv.irreducible_iff e).mpr hQ
    have hcq : ((g a).content : ℚ) ≠ 0 := by exact_mod_cast hc0
    have hpp : (g a).primPart.map (Int.castRingHom ℚ) =
        C (((g a).content : ℚ)⁻¹) * (g a).map (Int.castRingHom ℚ) := by
      have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hsplit
      rw [hmap, Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← C_mul]
      simp [hcq]
    rw [hpp]
    have unit : IsUnit (C (((g a).content : ℚ)⁻¹) : ℚ[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hcq))
    exact (irreducible_isUnit_mul unit).2 hirr
  · rw [natDegree_primPart, hgdeg]
    exact hd
  · -- no prime is a fixed divisor
    intro p hp
    have hfact : Fact p.Prime := ⟨hp⟩
    set R := (g a).primPart with hR
    suffices h : ∃ u < p, ¬ (p : ℤ) ∣ R.eval (u : ℤ) by
      obtain ⟨u, hu, hn⟩ := h
      exact count_lt hu hn
    let Rb := R.map (Int.castRingHom (ZMod p))
    have hRb0 : Rb ≠ 0 := by
      intro h0
      have hdvd : C (p : ℤ) ∣ R := by
        rw [C_dvd_iff_dvd_coeff]
        intro i
        have := congrArg (fun q => q.coeff i) h0
        simp only [Rb, coeff_map, coeff_zero, eq_intCast] at this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
      have hu := isPrimitive_primPart (g a) (p : ℤ) hdvd
      have := Int.isUnit_iff_natAbs_eq.mp hu
      simp at this
      exact hp.ne_one this
    have hdeg : Rb.natDegree < p := by
      by_cases hpd : d < p
      · calc Rb.natDegree ≤ R.natDegree := natDegree_map_le
          _ = d := by rw [hR, natDegree_primPart, hgdeg]
          _ < p := hpd
      · push Not at hpd
        have hp2 := hp.two_le
        have hle : Rb.natDegree ≤ p - 1 := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro k hk
          have hk2 : 2 ≤ k := by omega
          simp only [Rb, coeff_map, eq_intCast]
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          -- the coefficient identity c * R_k = t_k * M^k
          have hck : (g a).content * R.coeff k =
              (hasseDeriv k f).eval ((a : ℕ) : ℤ) * (M : ℤ) ^ k := by
            rw [← coeff_comp, ← coeff_C_mul]
            exact congrArg (fun q => q.coeff k) hsplit.symm
          set e := padicValNat p M
          have hpe : (p : ℤ) ^ (2 * e) ∣ (M : ℤ) ^ k := by
            have h1 : (p : ℤ) ^ e ∣ (M : ℤ) := by exact_mod_cast pow_padicValNat_dvd
            have h2 : (p : ℤ) ^ (2 * e) ∣ (M : ℤ) ^ 2 := by
              rw [mul_comm, pow_mul]
              exact pow_dvd_pow_of_dvd h1 2
            exact h2.trans (pow_dvd_pow _ hk2)
          have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          by_contra hn
          have hdiv : (p : ℤ) ^ (2 * e) ∣ (g a).content * R.coeff k := by
            rw [hck]
            exact dvd_mul_of_dvd_right hpe _
          have hcdiv := hprime.pow_dvd_of_dvd_mul_right (2 * e) hn hdiv
          -- contradiction with the valuation step
          have hb : U.eval ((a : ℕ) : ℤ) * f.eval ((a : ℕ) : ℤ) +
              V.eval ((a : ℕ) : ℤ) * (derivative f).eval ((a : ℕ) : ℤ) = N := by
            have := congrArg (eval ((a : ℕ) : ℤ)) hUV
            simpa [eval_add, eval_mul, eval_C] using this
          have h0 : (g a).content ∣ f.eval ((a : ℕ) : ℤ) := by
            have := content_dvd_coeff (p := g a) 0
            rw [coeff_comp, hasseDeriv_zero'] at this
            simpa using this
          have h1 : (g a).content ∣ (derivative f).eval ((a : ℕ) : ℤ) * (M : ℤ) := by
            have := content_dvd_coeff (p := g a) 1
            rw [coeff_comp, hasseDeriv_one'] at this
            simpa using this
          exact content_not_dvd p d hpd N hN _ _ _ _ _ h0 (by simpa [hM] using h1) hb hcdiv
        omega
    by_contra hall
    push Not at hall
    apply hRb0
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero Rb (f := (id : ZMod p → ZMod p))
      Function.injective_id
    · intro x
      have hx := hall x.val (ZMod.val_lt x)
      have : Rb.eval (((x.val : ℕ) : ℤ) : ZMod p) = ((R.eval ((x.val : ℕ) : ℤ) : ℤ) : ZMod p) := by
        simpa using eval_intCast_map (Int.castRingHom (ZMod p)) R ((x.val : ℕ) : ℤ)
      simp only [id]
      rw [show x = (((x.val : ℕ) : ℤ) : ZMod p) by simp, this]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx
    · simpa [ZMod.card] using hdeg
  · intro u
    have : f.eval (((a : ℕ) + M * u : ℕ) : ℤ) = (g a).eval (u : ℤ) := by
      simp only [g, eval_comp, eval_add, eval_mul, eval_C, eval_X]
      push_cast
      ring_nf
    rw [this, congrArg (eval (u : ℤ)) hsplit, eval_mul, eval_C]

end G976

theorem OMA.solution : OMA.R_Erdos976_erdos_976_variants_tenenbaum_R1_H2_R1_H3_R1.H2 := by
  intro f hf hd
  exact G976.solution f hf hd
