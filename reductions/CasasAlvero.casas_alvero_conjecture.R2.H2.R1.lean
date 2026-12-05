import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2

-- Reduction CasasAlvero.casas_alvero_conjecture.R2.H2.R1 of step CasasAlvero.casas_alvero_conjecture.R2.H2
-- Credit: @galkatz373

/-!
# Root-mean centering, degree-4 resolution, and prime-power degree split for CasasAlvero.R2.H2

For any monic polynomial `P : K[X]` over a characteristic-zero field `K` with `4 ≤ P.natDegree`
and `HasCasasAlveroProp P`:
1. **Translation centering (`Q.coeff (d - 1) = 0` and `Q.coeff 0 = 0`):** translating `P` by
   `α = -P.coeff (d - 1) / d` produces a monic polynomial `Q = P.comp (X + C α)` of the same degree
   `d` satisfying `HasCasasAlveroProp Q` and `Q.coeff (d - 1) = 0`. The `(d - 1)`-th Hasse
   derivative is then `C (d : K) * X`, whose unique root `0` must be a root of `Q`, forcing
   `Q.coeff 0 = 0`. Proving `Q = X ^ d` yields `P = (X - C α) ^ d`.
2. **Complete algebraic resolution of degree 4 (`d = 4`):** for centered `Q = X^4 + b X^2 + c X`
   over `AlgebraicClosure K`, a common root `r` of `Q` and `Q''` gives `b = -6 r^2` and
   `r (c - 5 r^3) = 0`. If `r = 0`, a common root `s` of `Q` and `Q'` forces `-3 s^4 = 0`, hence
   `c = 0`. If `r ≠ 0`, `c = 5 r^3` and `Q = X (X - r) (X^2 + r X - 5 r^2)`; checking each factor
   against `Q' = 4 X^3 - 12 r^2 X + 5 r^3` yields `-35 r^2 = 0`, contradicting `r ≠ 0`.
3. **Separation of known vs open degrees (`5 ≤ d`):** every centered degree `d ≥ 5` falls into
   - `H1`: prime-power degrees (`5 ≤ d`, `IsPrimePow d`, proved by Graf von Bothmer et al. 2007),
   - `H2`: twice prime-power degrees (`6 ≤ d`, `2 ∣ d`, `IsPrimePow (d / 2)`, same paper),
   - `H3`: genuinely open degrees (`12 ≤ d`, neither prime power nor twice a prime power, since
     all `d ∈ {5, 6, 7, 8, 9, 10, 11}` are covered by `H1` and `H2`).
-/

namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1

open Polynomial CasasAlvero

private theorem iter_deriv_comp_X_add_C {F : Type*} [CommRing F] (P : F[X]) (α : F) (k : ℕ) :
    derivative^[k] (P.comp (X + C α)) = (derivative^[k] P).comp (X + C α) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_comp]
    simp

private theorem hasseDeriv_comp_X_add_C {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (α : K) (k : ℕ) :
    (P.comp (X + C α)).hasseDeriv k = (P.hasseDeriv k).comp (X + C α) := by
  have hfac : ((k.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : (k.factorial : ℕ) • ((P.comp (X + C α)).hasseDeriv k) =
      (k.factorial : ℕ) • ((P.hasseDeriv k).comp (X + C α)) := by
    have hL : (k.factorial : ℕ) • ((P.comp (X + C α)).hasseDeriv k) =
        derivative^[k] (P.comp (X + C α)) := by
      rw [← LinearMap.smul_apply, factorial_smul_hasseDeriv]
    have hR : (k.factorial : ℕ) • (P.hasseDeriv k) = derivative^[k] P := by
      rw [← LinearMap.smul_apply, factorial_smul_hasseDeriv]
    rw [hL, iter_deriv_comp_X_add_C, ← hR]
    simp only [nsmul_eq_mul, mul_comp, natCast_comp]
  apply Polynomial.ext
  intro j
  have h2 := congrArg (fun q : K[X] => q.coeff j) h1
  rw [coeff_smul, coeff_smul, nsmul_eq_mul, nsmul_eq_mul] at h2
  exact mul_left_cancel₀ hfac h2

private theorem comp_X_add_C_comp_X_sub_C {R : Type*} [CommRing R] (P : R[X]) (α : R) :
    (P.comp (X + C α)).comp (X - C α) = P := by
  rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]

private theorem hasCasasAlveroProp_comp_X_add_C {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (α : K) (hca : HasCasasAlveroProp P) :
    HasCasasAlveroProp (P.comp (X + C α)) := by
  intro i hi hcop
  have hdeg : (P.comp (X + C α)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  rw [hdeg] at hi
  rw [hasseDeriv_comp_X_add_C] at hcop
  obtain ⟨u, v, huv⟩ := hcop
  apply hca i hi
  refine ⟨u.comp (X - C α), v.comp (X - C α), ?_⟩
  have hcomp := congrArg (fun q : K[X] => q.comp (X - C α)) huv
  simp only [add_comp, mul_comp, one_comp, comp_X_add_C_comp_X_sub_C] at hcomp
  exact hcomp

private theorem coeff_X_add_C_pow_sub_one {R : Type*} [Field R] (α : R) (n : ℕ) :
    ((X + C α) ^ (n + 1)).coeff n = ((n + 1 : ℕ) : R) * α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C, ih]
    have hlead : ((X + C α) ^ (n + 1)).coeff (n + 1) = 1 := by
      have hm : ((X + C α) ^ (n + 1)).Monic := (monic_X_add_C α).pow (n + 1)
      have hd : ((X + C α) ^ (n + 1)).natDegree = n + 1 := by
        rw [natDegree_pow, natDegree_X_add_C, mul_one]
      have hlc := hm.leadingCoeff
      rwa [leadingCoeff, hd] at hlc
    rw [hlead, one_mul]
    push_cast
    ring

private theorem coeff_comp_X_add_C_pred {K : Type*} [Field K] {P : K[X]} (hP : P.Monic)
    (hd : 2 ≤ P.natDegree) (α : K) :
    (P.comp (X + C α)).coeff (P.natDegree - 1) =
      P.coeff (P.natDegree - 1) + (P.natDegree : K) * α := by
  set d := P.natDegree
  have hsum : P = X ^ d + ∑ i ∈ Finset.range d, C (P.coeff i) * X ^ i := by
    simpa [add_comm] using hP.as_sum
  have hrange : Finset.range d = insert (d - 1) (Finset.range (d - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
  have hdecomp : P = X ^ d + C (P.coeff (d - 1)) * X ^ (d - 1) +
      ∑ i ∈ Finset.range (d - 1), C (P.coeff i) * X ^ i := by
    conv_lhs => rw [hsum, hrange, Finset.sum_insert (by simp)]
    ring
  set R : K[X] := ∑ i ∈ Finset.range (d - 1), C (P.coeff i) * X ^ i
  have hR_comp : (R.comp (X + C α)).coeff (d - 1) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    have hR_le : R.natDegree ≤ d - 2 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have hi' : i < d - 1 := Finset.mem_range.mp hi
      calc (C (P.coeff i) * X ^ i).natDegree
          ≤ (C (P.coeff i)).natDegree + (X ^ i).natDegree := natDegree_mul_le
        _ ≤ 0 + i := by simp
        _ ≤ d - 2 := by omega
    omega
  have hpow_d : ((X + C α) ^ d).coeff (d - 1) = (d : K) * α := by
    have h1 := coeff_X_add_C_pow_sub_one α (d - 1)
    rwa [show (d - 1) + 1 = d by omega] at h1
  have hpow_d1 : ((X + C α) ^ (d - 1)).coeff (d - 1) = 1 := by
    have hm : ((X + C α) ^ (d - 1)).Monic := (monic_X_add_C α).pow (d - 1)
    have hdeg : ((X + C α) ^ (d - 1)).natDegree = d - 1 := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    have hlc : ((X + C α) ^ (d - 1)).leadingCoeff = 1 := hm.leadingCoeff
    rwa [leadingCoeff, hdeg] at hlc
  conv_lhs => rw [hdecomp]
  simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, coeff_add, coeff_C_mul]
  rw [hpow_d, hpow_d1, hR_comp]
  ring

private theorem hasseDeriv_pred_of_centered {K : Type*} [Field K] {Q : K[X]} (hQ : Q.Monic)
    (hd : 2 ≤ Q.natDegree) (hpred : Q.coeff (Q.natDegree - 1) = 0) :
    Q.hasseDeriv (Q.natDegree - 1) = C (Q.natDegree : K) * X := by
  set d := Q.natDegree
  apply Polynomial.ext
  intro j
  rw [hasseDeriv_coeff, coeff_C_mul, coeff_X]
  match j with
  | 0 =>
    simp [hpred]
  | 1 =>
    have h1 : 1 + (d - 1) = d := by omega
    rw [h1, hQ.coeff_natDegree, mul_one]
    have hchoose : d.choose (d - 1) = d := by
      have : d - (d - 1) = 1 := by omega
      rw [← Nat.choose_symm (by omega : d - 1 ≤ d), this, Nat.choose_one_right]
    simp [hchoose]
  | j + 2 =>
    have hgt : d < j + 2 + (d - 1) := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt]
    simp

private theorem coeff_zero_of_centered {K : Type*} [Field K] [CharZero K] {Q : K[X]}
    (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree) (hpred : Q.coeff (Q.natDegree - 1) = 0)
    (hca : HasCasasAlveroProp Q) : Q.coeff 0 = 0 := by
  let L := AlgebraicClosure K
  let f := algebraMap K L
  set QL := Q.map f
  have hQLm : QL.Monic := hQ.map f
  have hQLd : QL.natDegree = Q.natDegree := natDegree_map f
  have hQLpred : QL.coeff (QL.natDegree - 1) = 0 := by
    rw [hQLd, coeff_map, hpred, map_zero]
  have hcaL : HasCasasAlveroPropᵣ QL :=
    hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hca)
  have hmem : QL.natDegree - 1 ∈ Finset.range QL.natDegree :=
    Finset.mem_range.mpr (by omega)
  obtain ⟨r, hrQ, hrH⟩ := hcaL (QL.natDegree - 1) hmem
  have hHD := hasseDeriv_pred_of_centered hQLm (by omega) hQLpred
  rw [hHD, IsRoot.def, eval_mul, eval_C, eval_X] at hrH
  have hd_ne : (QL.natDegree : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : r = 0 := (mul_eq_zero.mp hrH).resolve_left hd_ne
  rw [hr0, IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map] at hrQ
  exact f.injective (by simpa using hrQ)

private theorem root_iter_deriv {F : Type*} [Field F] (Q : F[X]) (k : ℕ) (a : F)
    (h : IsRoot (Q.hasseDeriv k) a) : (derivative^[k] Q).eval a = 0 := by
  rw [← factorial_smul_hasseDeriv]
  simp only [LinearMap.smul_apply, eval_smul, IsRoot.def] at h ⊢
  rw [h, smul_zero]

private theorem deg_four_centered {K : Type*} [Field K] [CharZero K] (Q : K[X])
    (hQ : Q.Monic) (hd : Q.natDegree = 4) (h3 : Q.coeff 3 = 0) (h0 : Q.coeff 0 = 0)
    (hca : HasCasasAlveroProp Q) : Q = X ^ 4 := by
  let L := AlgebraicClosure K
  let f := algebraMap K L
  set QL := Q.map f
  have hQLm : QL.Monic := hQ.map f
  have hQLd : QL.natDegree = 4 := by rw [natDegree_map, hd]
  have hQL3 : QL.coeff 3 = 0 := by rw [coeff_map, h3, map_zero]
  have hQL0 : QL.coeff 0 = 0 := by rw [coeff_map, h0, map_zero]
  have hcaL : HasCasasAlveroPropᵣ QL :=
    hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hca)
  set b : L := QL.coeff 2
  set c : L := QL.coeff 1
  have hQL_eq : QL = X ^ 4 + C b * X ^ 2 + C c * X := by
    have hs := hQLm.as_sum
    rw [hQLd] at hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, hQL0, hQL3, map_zero, zero_mul] at hs
    have hhs : QL = X ^ 4 + (C (QL.coeff 1) * X + C (QL.coeff 2) * X ^ 2) := by
      simpa [add_zero, zero_add] using hs
    simpa only [b, c] using by
      calc QL = X ^ 4 + (C (QL.coeff 1) * X + C (QL.coeff 2) * X ^ 2) := hhs
        _ = X ^ 4 + C (QL.coeff 2) * X ^ 2 + C (QL.coeff 1) * X := by ring
  obtain ⟨r, hrQ, hrH2⟩ := hcaL 2 (Finset.mem_range.mpr (by omega))
  obtain ⟨s, hsQ, hsH1⟩ := hcaL 1 (Finset.mem_range.mpr (by omega))
  have hr2 := root_iter_deriv QL 2 r hrH2
  rw [hasseDeriv_one'] at hsH1
  rw [hQL_eq] at hrQ hr2 hsQ hsH1
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
    IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C, derivative_add,
    derivative_X_pow, derivative_mul, derivative_C, derivative_X, zero_mul,
    add_zero, zero_add, mul_one] at hrQ hr2 hsQ hsH1
  norm_num at hrQ hr2 hsQ hsH1
  have hb_eq : b = -6 * r ^ 2 := by linear_combination hr2 / 2
  have hrc : r * (c - 5 * r ^ 3) = 0 := by
    linear_combination hrQ - r ^ 2 * hb_eq
  have hbc0 : b = 0 ∧ c = 0 := by
    by_cases hr0 : r = 0
    · have hb0 : b = 0 := by rw [hb_eq, hr0]; ring
      rw [hb0] at hsQ hsH1
      have hs4 : (-3 : L) * s ^ 4 = 0 := by linear_combination hsQ - s * hsH1
      have hs0 : s = 0 :=
        (pow_eq_zero_iff (n := 4) (by norm_num)).mp ((mul_eq_zero.mp hs4).resolve_left (by norm_num))
      have hc0 : c = 0 := by rw [hs0] at hsH1; linear_combination hsH1
      exact ⟨hb0, hc0⟩
    · exfalso
      have hc_eq : c - 5 * r ^ 3 = 0 := (mul_eq_zero.mp hrc).resolve_left hr0
      have hc5 : c = 5 * r ^ 3 := by linear_combination hc_eq
      rw [hb_eq, hc5] at hsQ hsH1
      have hfac : (s * (s - r)) * (s ^ 2 + r * s - 5 * r ^ 2) = 0 := by
        linear_combination hsQ
      rcases mul_eq_zero.mp hfac with hs_lin | hs_quad
      · rcases mul_eq_zero.mp hs_lin with hs0 | hsr
        · rw [hs0] at hsH1
          have hr3 : (5 : L) * r ^ 3 = 0 := by linear_combination hsH1
          exact hr0 ((pow_eq_zero_iff (n := 3) (by norm_num)).mp
            ((mul_eq_zero.mp hr3).resolve_left (by norm_num)))
        · have hs_eq : s = r := by linear_combination hsr
          rw [hs_eq] at hsH1
          have hr3 : (-3 : L) * r ^ 3 = 0 := by linear_combination hsH1
          exact hr0 ((pow_eq_zero_iff (n := 3) (by norm_num)).mp
            ((mul_eq_zero.mp hr3).resolve_left (by norm_num)))
      · have hlin : (3 : L) * r ^ 2 * (4 * s - 5 * r) = 0 := by
          linear_combination hsH1 - (4 * s - 4 * r) * hs_quad
        have h3r2 : (3 : L) * r ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0)
        have h4s : 4 * s - 5 * r = 0 := (mul_eq_zero.mp hlin).resolve_left h3r2
        have hr2 : (-35 : L) * r ^ 2 = 0 := by
          linear_combination 16 * hs_quad - (4 * s + 9 * r) * h4s
        exact hr0 ((pow_eq_zero_iff (n := 2) (by norm_num)).mp
          ((mul_eq_zero.mp hr2).resolve_left (by norm_num)))
  have hQL4 : QL = X ^ 4 := by
    rw [hQL_eq, hbc0.1, hbc0.2]
    simp
  apply map_injective f f.injective
  simpa [QL] using hQL4

private theorem twelve_le_of_not_pp_or_double_pp {d : ℕ} (hd5 : 5 ≤ d)
    (h1 : ¬ IsPrimePow d) (h2 : ¬ (2 ∣ d ∧ IsPrimePow (d / 2))) : 12 ≤ d := by
  by_contra hlt
  have hd11 : d ≤ 11 := by omega
  interval_cases d
  · exact h1 (by decide : Nat.Prime 5).isPrimePow
  · exact h2 ⟨by decide, (by decide : Nat.Prime 3).isPrimePow⟩
  · exact h1 (by decide : Nat.Prime 7).isPrimePow
  · exact h1 ⟨2, 3, (by decide : Nat.Prime 2).prime, by decide, by decide⟩
  · exact h1 ⟨3, 2, (by decide : Nat.Prime 3).prime, by decide, by decide⟩
  · exact h2 ⟨by decide, (by decide : Nat.Prime 5).isPrimePow⟩
  · exact h1 (by decide : Nat.Prime 11).isPrimePow

/-- Centered Casas-Alvero conjecture for prime-power degrees `d ≥ 5` (known by Graf von Bothmer,
Labs, Schicho, and van de Woestijne, 2007). -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Q : K[X]),
    Q.Monic → 5 ≤ Q.natDegree → IsPrimePow Q.natDegree →
    Q.coeff (Q.natDegree - 1) = 0 → Q.coeff 0 = 0 →
    HasCasasAlveroProp Q → Q = X ^ Q.natDegree

/-- Centered Casas-Alvero conjecture for twice-prime-power degrees `d ≥ 6` (same 2007 paper). -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Q : K[X]),
    Q.Monic → 6 ≤ Q.natDegree → 2 ∣ Q.natDegree → IsPrimePow (Q.natDegree / 2) →
    Q.coeff (Q.natDegree - 1) = 0 → Q.coeff 0 = 0 →
    HasCasasAlveroProp Q → Q = X ^ Q.natDegree

/-- Centered Casas-Alvero conjecture for genuinely open degrees `d ≥ 12` (neither prime power nor
twice a prime power). -/
def H3 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Q : K[X]),
    Q.Monic → 12 ≤ Q.natDegree →
    ¬ IsPrimePow Q.natDegree → ¬ (2 ∣ Q.natDegree ∧ IsPrimePow (Q.natDegree / 2)) →
    Q.coeff (Q.natDegree - 1) = 0 → Q.coeff 0 = 0 →
    HasCasasAlveroProp Q → Q = X ^ Q.natDegree

theorem main : H1 → H2 → H3 → OMA.R_CasasAlvero_casas_alvero_conjecture_R2.H2 := by
  intro hPP h2PP hOpen K _ _ P hP hd4 hca
  set d := P.natDegree
  set α : K := -P.coeff (d - 1) / (d : K)
  set Q : K[X] := P.comp (X + C α)
  have hQm : Q.Monic := hP.comp (monic_X_add_C α) (by simp [natDegree_X_add_C])
  have hQd : Q.natDegree = d := by rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hQca : HasCasasAlveroProp Q := hasCasasAlveroProp_comp_X_add_C α hca
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQpred : Q.coeff (Q.natDegree - 1) = 0 := by
    rw [hQd, coeff_comp_X_add_C_pred hP (by omega) α]
    dsimp only [α]
    rw [mul_div_cancel₀ _ hd_ne]
    ring
  have hQ0 : Q.coeff 0 = 0 := coeff_zero_of_centered hQm (by omega) hQpred hQca
  have hQ_eq : Q = X ^ Q.natDegree := by
    by_cases hd_eq4 : Q.natDegree = 4
    · rw [hd_eq4]
      exact deg_four_centered Q hQm hd_eq4 (by simpa [hd_eq4] using hQpred) hQ0 hQca
    · have hQd5 : 5 ≤ Q.natDegree := by omega
      by_cases hpp : IsPrimePow Q.natDegree
      · exact hPP Q hQm hQd5 hpp hQpred hQ0 hQca
      · by_cases h2pp : 2 ∣ Q.natDegree ∧ IsPrimePow (Q.natDegree / 2)
        · have hQd6 : 6 ≤ Q.natDegree := by
            obtain ⟨m, hm⟩ := h2pp.1
            omega
          exact h2PP Q hQm hQd6 h2pp.1 h2pp.2 hQpred hQ0 hQca
        · have hQd12 : 12 ≤ Q.natDegree := twelve_le_of_not_pp_or_double_pp hQd5 hpp h2pp
          exact hOpen Q hQm hQd12 hpp h2pp hQpred hQ0 hQca
  refine ⟨α, ?_⟩
  have hcomp := congrArg (fun q : K[X] => q.comp (X - C α)) hQ_eq
  rw [comp_X_add_C_comp_X_sub_C, pow_comp, X_comp, hQd] at hcomp
  exact hcomp

end OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1
