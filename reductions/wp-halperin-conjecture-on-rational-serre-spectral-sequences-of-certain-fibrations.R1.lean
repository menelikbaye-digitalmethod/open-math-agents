import OMAStatements.S_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations

/-!
# Structural Reduction of Halperin's Conjecture (Meier's Algebraic Formulation)

Halperin's Conjecture (`OMA.S_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations.main`)
asserts that a positively elliptic rational algebra `A = ℚ[x₁, ..., xₙ] / (f₁, ..., fₙ)` with even
positive generator weights and a regular sequence of positive-degree weighted homogeneous relations
admits no nonzero `ℚ`-derivation of negative degree (`-drop < 0`).

This reduction proves the following unconditional theorems in Lean 4 before splitting the remaining
open problem into two disjoint rank ranges:

1. **Generator-Vanishing Criterion**: Every `ℚ`-derivation on `MvPolynomial (Fin n) ℚ ⧸ I` that
   vanishes on all algebra generators `project (X i)` is identically zero.
2. **Degree-Parity Obstruction (All `n`, All `Odd drop`)**: Because every generator has even weight,
   every nonzero weighted homogeneous polynomial has even degree. Consequently, for any odd `drop`,
   every generator `X i` is mapped to `0` by `D`, proving Halperin's conjecture unconditionally for
   all odd degree drops across all ranks `n`.
3. **Excess-Drop Vanishing**: Whenever `∀ i, weights i < drop`, every generator vanishes under `D`.
4. **Complete Resolution of Ranks `n = 0` and `n = 1`**: For `n = 1`, regularity of `[f]` forces
   `f = C c * (X 0) ^ k` with `c ≠ 0` and `k ≥ 1`; applying the Leibniz rule to `(X 0) ^ k = 0` in
   characteristic `0` forces `D (project (X 0)) = 0`, hence `D = 0`.

Consequently, Halperin's conjecture reduces without loss of generality to `2 ≤ n`, `Even drop`,
`0 < drop`, and `∃ i, drop ≤ weights i`, split cleanly into:

* `H1`: Low-rank cases `n = 2 ∨ n = 3` (classically settled by Lupton 1990).
* `H2`: Higher-rank cases `4 ≤ n` (genuinely open).
-/

namespace OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1

/-- `H1`: Halperin's conjecture for `n = 2` and `n = 3` with even positive `drop ≤ max weights`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (weights : Fin n → ℕ)
    (relations : Fin n → MvPolynomial (Fin n) ℚ),
    (n = 2 ∨ n = 3) →
    (∀ i, 0 < weights i ∧ Even (weights i)) →
    (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
    let relationList := List.ofFn relations
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) relationList →
    let I := Ideal.ofList relationList
    let A := MvPolynomial (Fin n) ℚ ⧸ I
    let project := Ideal.Quotient.mk I
    ∀ (drop : ℕ), 0 < drop → Even drop → (∃ i, drop ≤ weights i) →
    ∀ D : Derivation ℚ A A,
      (∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
        p.IsWeightedHomogeneous weights degree →
        (degree < drop → D (project p) = 0) ∧
        (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
          q.IsWeightedHomogeneous weights (degree - drop) ∧
          D (project p) = project q)) →
      D = 0

/-- `H2`: Halperin's conjecture for `4 ≤ n` with even positive `drop ≤ max weights`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (weights : Fin n → ℕ)
    (relations : Fin n → MvPolynomial (Fin n) ℚ),
    4 ≤ n →
    (∀ i, 0 < weights i ∧ Even (weights i)) →
    (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
    let relationList := List.ofFn relations
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) relationList →
    let I := Ideal.ofList relationList
    let A := MvPolynomial (Fin n) ℚ ⧸ I
    let project := Ideal.Quotient.mk I
    ∀ (drop : ℕ), 0 < drop → Even drop → (∃ i, drop ≤ weights i) →
    ∀ D : Derivation ℚ A A,
      (∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
        p.IsWeightedHomogeneous weights degree →
        (degree < drop → D (project p) = 0) ∧
        (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
          q.IsWeightedHomogeneous weights (degree - drop) ∧
          D (project p) = project q)) →
      D = 0

section

/-! ### Part 1: Generator-Vanishing Criterion for Quotients of Polynomial Rings -/

private lemma derivation_eq_zero_of_X_eq_zero {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (hX : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = 0) :
    D = 0 := by
  ext a
  simp only [Derivation.zero_apply]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C q =>
    change D (algebraMap ℚ (MvPolynomial (Fin n) ℚ ⧸ I) q) = 0
    exact D.map_algebraMap q
  | add p q ihp ihq =>
    rw [map_add, D.map_add, ihp, ihq, add_zero]
  | mul_X p i ihp =>
    rw [map_mul, D.leibniz, ihp, hX i, smul_zero, smul_zero, add_zero]

/-! ### Part 2: Degree-Parity Obstruction for Even Weights -/

private lemma even_weightedDegree' {n : ℕ} (weights : Fin n → ℕ)
    (heven : ∀ i, Even (weights i)) (d : Fin n →₀ ℕ) :
    Even (Finsupp.weight weights d) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.even_sum _ ?_
  intro i _
  obtain ⟨k, hk⟩ := heven i
  exact ⟨d i * k, by simp [hk]; ring⟩

private lemma isWeightedHomogeneous_eq_zero_of_odd {n : ℕ} (weights : Fin n → ℕ)
    (heven : ∀ i, Even (weights i)) {m : ℕ} (hodd : Odd m)
    {q : MvPolynomial (Fin n) ℚ} (hq : q.IsWeightedHomogeneous weights m) :
    q = 0 := by
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have hdeg : Finsupp.weight weights d = m := hq hne
  have hev : Even m := hdeg ▸ even_weightedDegree' weights heven d
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-! ### Part 3: Leibniz Rule for Powers and Rank `n = 1` Resolution -/

private lemma derivation_pow {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (x : A) :
    ∀ k : ℕ, 0 < k → D (x ^ k) = algebraMap ℚ A (k : ℚ) * (x ^ (k - 1) * D x) := by
  intro k hk
  induction k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ m =>
      rw [pow_succ, D.leibniz, ih (Nat.succ_pos m)]
      simp only [Nat.add_sub_cancel, smul_eq_mul, pow_succ]
      push_cast
      ring

private lemma halperin_rank_one
    (weights : Fin 1 → ℕ)
    (relations : Fin 1 → MvPolynomial (Fin 1) ℚ)
    (hw : ∀ i, 0 < weights i ∧ Even (weights i))
    (hrel : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 1) ℚ) (List.ofFn relations))
    (drop : ℕ) (hdrop : 0 < drop)
    (D : Derivation ℚ (MvPolynomial (Fin 1) ℚ ⧸ Ideal.ofList (List.ofFn relations))
      (MvPolynomial (Fin 1) ℚ ⧸ Ideal.ofList (List.ofFn relations)))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin 1) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk _ p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin 1) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ q)) :
    D = 0 := by
  let I := Ideal.ofList (List.ofFn relations)
  let project := Ideal.Quotient.mk I
  refine derivation_eq_zero_of_X_eq_zero I D ?_
  intro i
  fin_cases i
  change D (project (MvPolynomial.X 0)) = 0
  by_cases hlt : weights 0 < drop
  · exact (hD (weights 0) (MvPolynomial.X 0) (MvPolynomial.isWeightedHomogeneous_X ℚ weights 0)).1 hlt
  · have hle : drop ≤ weights 0 := Nat.le_of_not_lt hlt
    obtain ⟨q, hq_hom, hq_eq⟩ :=
      (hD (weights 0) (MvPolynomial.X 0) (MvPolynomial.isWeightedHomogeneous_X ℚ weights 0)).2 hle
    have hw0 : 0 < weights 0 := (hw 0).1
    by_cases hsub : 0 < weights 0 - drop
    · have hq0 : q = 0 := by
        ext m
        rw [MvPolynomial.coeff_zero]
        by_contra hne
        have hm : Finsupp.weight weights m = weights 0 - drop := hq_hom hne
        have hwt : Finsupp.weight weights m = m 0 * weights 0 := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
          simp
        rw [hwt] at hm
        have hm0 : m 0 = 0 := by
          by_contra hpos
          have h1 : 1 ≤ m 0 := Nat.pos_of_ne_zero hpos
          have : weights 0 ≤ m 0 * weights 0 := by nlinarith
          omega
        rw [hm0, zero_mul] at hm
        omega
      change D (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = 0
      rw [hq_eq, hq0, map_zero]
    · have hsub0 : weights 0 - drop = 0 := by omega
      rw [hsub0] at hq_hom
      have hq_const : q = MvPolynomial.C (q.coeff 0) := by
        ext m
        by_cases hm0 : m = 0
        · subst hm0
          simp
        · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm0)]
          by_contra hne
          have hm : Finsupp.weight weights m = 0 := hq_hom hne
          have hwt : Finsupp.weight weights m = m 0 * weights 0 := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
            simp
          rw [hwt] at hm
          have hmz : m 0 = 0 := by nlinarith
          apply hm0
          apply Finsupp.ext
          intro j
          fin_cases j
          exact hmz
      let a : ℚ := q.coeff 0
      let f : MvPolynomial (Fin 1) ℚ := relations 0
      have hlist : List.ofFn relations = [f] := by
        simp [f, List.ofFn_succ]
      have hI_span : I = Ideal.span ({f} : Set (MvPolynomial (Fin 1) ℚ)) := by
        simp [I, f, Ideal.ofList]
      have hf_ne : f ≠ 0 := by
        intro hf0
        rw [hlist] at hreg
        have hsmul : IsSMulRegular (MvPolynomial (Fin 1) ℚ) f :=
          ((RingTheory.Sequence.isRegular_cons_iff (MvPolynomial (Fin 1) ℚ) f []).mp hreg).1
        have h10 : (1 : MvPolynomial (Fin 1) ℚ) = 0 :=
          hsmul (by simp [hf0])
        exact one_ne_zero h10
      obtain ⟨d, hd_pos, hf_hom⟩ := hrel 0
      have hex_coeff : ∃ m : Fin 1 →₀ ℕ, f.coeff m ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hf_ne
        ext m
        simpa using hall m
      obtain ⟨e, he_ne⟩ := hex_coeff
      let k : ℕ := e 0
      let c : ℚ := f.coeff e
      have he_deg : k * weights 0 = d := by
        have hm : Finsupp.weight weights e = d := hf_hom he_ne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hm
        simpa [k] using hm
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, zero_mul] at he_deg
        omega
      have hf_eq : f = MvPolynomial.C c * (MvPolynomial.X 0) ^ k := by
        ext m
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
        by_cases hmk : m = Finsupp.single 0 k
        · subst hmk
          have he_eq : e = Finsupp.single 0 k := by
            apply Finsupp.ext
            intro j
            fin_cases j
            simp [k]
          rw [if_pos rfl, mul_one, ← he_eq]
        · rw [if_neg (Ne.symm hmk), mul_zero]
          by_contra hne
          have hm : Finsupp.weight weights m = d := hf_hom hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hm
          simp only [Fin.sum_univ_one] at hm
          have hmk' : m 0 = k := Nat.eq_of_mul_eq_mul_right hw0 (hm.trans he_deg.symm)
          apply hmk
          apply Finsupp.ext
          intro j
          fin_cases j
          simp [hmk']
      have hXk_mem : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ k ∈ I := by
        rw [hI_span, Ideal.mem_span_singleton]
        refine ⟨MvPolynomial.C c⁻¹, ?_⟩
        rw [hf_eq, mul_comm, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ he_ne,
          MvPolynomial.C_1, one_mul]
      have hproj_Xk : (project (MvPolynomial.X 0)) ^ k = 0 := by
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hXk_mem
      have hDXk : D ((project (MvPolynomial.X 0)) ^ k) = 0 := by
        rw [hproj_Xk, map_zero]
      rw [derivation_pow D (project (MvPolynomial.X 0)) k hk_pos, hq_eq, hq_const] at hDXk
      have hmem_ka :
          MvPolynomial.C ((k : ℚ) * a) * (MvPolynomial.X (0 : Fin 1)) ^ (k - 1) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change project (MvPolynomial.C ((k : ℚ) * a) * (MvPolynomial.X 0) ^ (k - 1)) = 0
        have heq : project (MvPolynomial.C ((k : ℚ) * a) * (MvPolynomial.X 0) ^ (k - 1)) =
            algebraMap ℚ (MvPolynomial (Fin 1) ℚ ⧸ I) (k : ℚ) *
              ((project (MvPolynomial.X 0)) ^ (k - 1) * project (MvPolynomial.C a)) := by
          rw [MvPolynomial.C_mul, map_mul, map_mul, map_pow]
          change algebraMap ℚ _ (k : ℚ) * project (MvPolynomial.C a) * project (MvPolynomial.X 0) ^ (k - 1) =
            algebraMap ℚ _ (k : ℚ) * (project (MvPolynomial.X 0) ^ (k - 1) * project (MvPolynomial.C a))
          ring
        rw [heq]
        exact hDXk
      rw [hI_span, Ideal.mem_span_singleton] at hmem_ka
      obtain ⟨g, hg⟩ := hmem_ka
      have hcoeff_lhs :
          (MvPolynomial.C ((k : ℚ) * a) * (MvPolynomial.X (0 : Fin 1)) ^ (k - 1)).coeff
            (Finsupp.single 0 (k - 1)) = (k : ℚ) * a := by
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, if_pos rfl, mul_one]
      have hcoeff_rhs :
          (f * g).coeff (Finsupp.single 0 (k - 1)) = 0 := by
        rw [hf_eq, mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul]
        have hsum0 :
            ∑ x ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 1) (k - 1)),
              ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ k).coeff x.1 * g.coeff x.2 = 0 := by
          refine Finset.sum_eq_zero ?_
          intro x hx
          have hadd : x.1 + x.2 = Finsupp.single 0 (k - 1) := Finset.mem_antidiagonal.mp hx
          rw [MvPolynomial.coeff_X_pow]
          split_ifs with h1
          · exfalso
            have h0 := congrArg (fun u : Fin 1 →₀ ℕ => u 0) hadd
            rw [Finsupp.add_apply, ← h1, Finsupp.single_eq_same, Finsupp.single_eq_same] at h0
            omega
          · simp
        rw [hsum0, mul_zero]
      have hka0 : (k : ℚ) * a = 0 := by
        rw [← hcoeff_lhs, hg, hcoeff_rhs]
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk_pos)
      have ha0 : a = 0 := (mul_eq_zero.mp hka0).resolve_left hk_ne
      change D (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = 0
      rw [hq_eq, hq_const]
      change project (MvPolynomial.C a) = 0
      rw [ha0, map_zero, map_zero]

/-! ### Part 4: Main Reduction -/

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations.main := by
  intro h1 h2 n weights relations hw hrel
  dsimp only
  intro hreg drop hdrop D hD
  by_cases hodd : Odd drop
  · refine derivation_eq_zero_of_X_eq_zero _ D ?_
    intro i
    by_cases hlt : weights i < drop
    · exact (hD (weights i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).1 hlt
    · have hle : drop ≤ weights i := Nat.le_of_not_lt hlt
      obtain ⟨q, hq_hom, hq_eq⟩ :=
        (hD (weights i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).2 hle
      have hsub_odd : Odd (weights i - drop) := by
        obtain ⟨a, ha⟩ := (hw i).2
        obtain ⟨b, hb⟩ := hodd
        exact ⟨a - b - 1, by omega⟩
      have hq0 : q = 0 := isWeightedHomogeneous_eq_zero_of_odd weights (fun j => (hw j).2) hsub_odd hq_hom
      rw [hq_eq, hq0, map_zero]
  · have heven_drop : Even drop := Nat.even_or_odd drop |>.resolve_right hodd
    by_cases hex : ∃ i, drop ≤ weights i
    · by_cases hn0 : n = 0
      · subst hn0
        exact derivation_eq_zero_of_X_eq_zero _ D (fun i => Fin.elim0 i)
      · by_cases hn1 : n = 1
        · subst hn1
          exact halperin_rank_one weights relations hw hrel hreg drop hdrop D hD
        · by_cases hn23 : n = 2 ∨ n = 3
          · exact h1 n weights relations hn23 hw hrel hreg drop hdrop heven_drop hex D hD
          · have hn4 : 4 ≤ n := by omega
            exact h2 n weights relations hn4 hw hrel hreg drop hdrop heven_drop hex D hD
    · push Not at hex
      refine derivation_eq_zero_of_X_eq_zero _ D ?_
      intro i
      exact (hD (weights i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).1 (hex i)

end

end OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1
