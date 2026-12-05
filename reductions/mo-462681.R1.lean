import OMAStatements.S_mo_462681
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_mo_462681_R1

open Polynomial

/-!
# Reduction of `mo-462681` (Chebotarev Density Theorem with Root Bounds)

We prove an **exact equivalence reduction** (`main ↔ H1 ∧ H2`) of MO 462681, building on
`@nijv`'s structural analysis (desk note `#556835`):
1. **Unconditional Degree-1 Elimination (`two_le_natDegree`):** Every monic `f : Polynomial ℤ`
   with `0 < f.natDegree` and no rational root has `2 ≤ f.natDegree`.
2. **Symmetric-Interval Reduction:** Setting `ε := min α (1 - β) ∈ (0, 1 / 2)` gives
   `[α * p, β * p] ⊆ [ε * p, (1 - ε) * p]`, reducing arbitrary `[α, β]` equivalently to
   symmetric `[ε, 1 - ε]` (`r.val < ε * p ∨ (1 - ε) * p < r.val`).
3. **Exact Quadratic Equivalence (`quad_no_rat_root_iff_disc_not_sq`, `quad_avoid_of_small_root`,
   `quad_small_root_of_avoid`):** Completely eliminates `Polynomial` and `Polynomial.Splits`
   from the degree-2 case, showing it is equivalent to the classical Duke–Friedlander–Iwaniec (1995)
   / Tóth (2000) single-root bound `H1`: for every `b, c : ℤ` with non-square discriminant
   `b^2 - 4 * c` and every `ε ∈ (0, 1 / 2)`, infinitely many primes `p` admit a root `r : ZMod p`
   of `r^2 + b * r + c = 0` with `r.val < ε * p`.
4. **Higher-Degree Isolation (`H2`):** Isolates the open degree `≥ 3` core on symmetric
   intervals `[ε, 1 - ε]`.
-/

/-- Every monic integer polynomial of positive degree with no rational roots has degree at least `2`. -/
lemma two_le_natDegree {f : Polynomial ℤ} (hmon : f.Monic) (hpos : 0 < f.natDegree)
    (hnoroot : ∀ x : ℚ, f.eval₂ (Int.castRingHom ℚ) x ≠ 0) : 2 ≤ f.natDegree := by
  by_contra hlt
  have hdeg1 : f.natDegree = 1 := by omega
  have hsum := Polynomial.as_sum_range' f 2 (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hc1 : f.coeff 1 = 1 := by
    rw [← hdeg1]
    exact hmon.leadingCoeff
  have hf_eq : f = C (f.coeff 0) + X := by
    rw [hsum, hc1, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp
  have hev : f.eval₂ (Int.castRingHom ℚ) (-(f.coeff 0 : ℚ)) = 0 := by
    rw [hf_eq, eval₂_add, eval₂_C, eval₂_X]
    simp
  exact hnoroot (-(f.coeff 0 : ℚ)) hev

/-- Canonical expansion of a monic degree-2 integer polynomial. -/
lemma monic_deg_two_eq {f : Polynomial ℤ} (hmon : f.Monic) (hdeg : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have hsum := Polynomial.as_sum_range' f 3 (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hc2 : f.coeff 2 = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  conv_lhs => rw [hsum]
  rw [hc2]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, map_one, one_mul, mul_one]
  ring

/-- A monic quadratic `X^2 + b * X + c` over `ℤ` has no rational roots if and only if
its discriminant `b^2 - 4 * c` is not a square in `ℤ`. -/
lemma quad_no_rat_root_iff_disc_not_sq (b c : ℤ) :
    (∀ x : ℚ, (X ^ 2 + C b * X + C c).eval₂ (Int.castRingHom ℚ) x ≠ 0) ↔
      ∀ k : ℤ, k ^ 2 ≠ b ^ 2 - 4 * c := by
  constructor
  · intro hnoroot k hk
    let x : ℚ := ((k - b : ℤ) : ℚ) / 2
    have hev : (X ^ 2 + C b * X + C c).eval₂ (Int.castRingHom ℚ) x = 0 := by
      simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Int.coe_castRingHom]
      have hk_rat : (k : ℚ) ^ 2 = (b : ℚ) ^ 2 - 4 * (c : ℚ) := by exact_mod_cast hk
      dsimp only [x]
      push_cast
      linear_combination hk_rat / 4
    exact hnoroot x hev
  · intro hdisc x hx
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Int.coe_castRingHom] at hx
    let u : ℤ := x.num
    let v : ℕ := x.den
    have hv_pos : 0 < v := x.pos
    have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hv_pos)
    have hx_eq : x = (u : ℚ) / (v : ℚ) := (Rat.num_div_den x).symm
    have hclear : u ^ 2 + b * u * (v : ℤ) + c * (v : ℤ) ^ 2 = 0 := by
      have hq : ((u ^ 2 + b * u * (v : ℤ) + c * (v : ℤ) ^ 2 : ℤ) : ℚ) = 0 := by
        rw [hx_eq] at hx
        have hmul := congrArg (fun t => t * (v : ℚ) ^ 2) hx
        simp only [zero_mul] at hmul
        push_cast
        have hrew : ((u : ℚ) / (v : ℚ) ^ 1) = (u : ℚ) / (v : ℚ) := by rw [pow_one]
        field_simp at hmul
        linarith
      exact_mod_cast hq
    have hv_dvd_u2 : v ∣ u.natAbs ^ 2 := by
      have hzdvd : (v : ℤ) ∣ u ^ 2 := ⟨-(b * u + c * (v : ℤ)), by linarith⟩
      have hnat : ((v : ℤ).natAbs) ∣ (u ^ 2).natAbs := Int.natAbs_dvd_natAbs.mpr hzdvd
      simpa [Int.natAbs_pow] using hnat
    have hcop : Nat.Coprime u.natAbs v := x.reduced
    have hcop2 : Nat.Coprime (u.natAbs ^ 2) v := hcop.pow_left 2
    have hv_dvd1 : v ∣ 1 := by
      have h1 : v ∣ Nat.gcd (u.natAbs ^ 2) v := Nat.dvd_gcd hv_dvd_u2 (dvd_refl v)
      rwa [hcop2.gcd_eq_one] at h1
    have hv1 : v = 1 := Nat.eq_one_of_dvd_one hv_dvd1
    have hquad_int : u ^ 2 + b * u + c = 0 := by
      rw [hv1] at hclear
      simpa using hclear
    exact hdisc (2 * u + b) (by linarith)

/-- Exact splitting and root-avoidance of `X^2 + b * X + c` mod `p` from a single small root. -/
lemma quad_avoid_of_small_root {b c : ℤ} {p : ℕ} (hp : p.Prime) {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hp_large : 2 * ((|b| : ℝ) + 1) < ε * (p : ℝ))
    {r : ZMod p} (hr : r ^ 2 + (b : ZMod p) * r + (c : ZMod p) = 0)
    (hr_small : (r.val : ℝ) < (ε / 2) * (p : ℝ)) :
    let g := (X ^ 2 + C b * X + C c).map (Int.castRingHom (ZMod p))
    g.Splits ∧ ∀ s : ZMod p, g.IsRoot s →
      (s.val : ℝ) < ε * (p : ℝ) ∨ (1 - ε) * (p : ℝ) < (s.val : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let r' : ZMod p := -(b : ZMod p) - r
  have hg_fac : (X ^ 2 + C b * X + C c).map (Int.castRingHom (ZMod p)) =
      (X - C r) * (X - C r') := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Int.coe_castRingHom]
    have hc_eq : (c : ZMod p) = r * r' := by
      dsimp only [r']
      linear_combination hr
    have hb_eq : (b : ZMod p) = -(r + r') := by
      dsimp only [r']
      ring
    rw [hc_eq, hb_eq]
    simp only [map_neg, map_add, map_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [hg_fac]
    exact (Splits.X_sub_C r).mul (Splits.X_sub_C r')
  · intro s hs
    rw [IsRoot, hg_fac, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C] at hs
    rcases mul_eq_zero.mp hs with hsr | hsr'
    · have : s = r := sub_eq_zero.mp hsr
      subst this
      exact Or.inl (by linarith)
    · have : s = r' := sub_eq_zero.mp hsr'
      subst this
      let t : ℤ := -b - (r.val : ℤ)
      have hr'_eq : r' = (t : ZMod p) := by
        dsimp only [r', t]
        push_cast
        rw [ZMod.natCast_zmod_val]
      have hb_lt : (|b| : ℝ) < (ε / 2) * (p : ℝ) := by linarith
      have hb_le_abs : (-b : ℝ) ≤ (|b| : ℝ) := by
        have := neg_le_abs (b : ℝ)
        exact_mod_cast this
      have hneg_abs_le : -(|b| : ℝ) ≤ (-b : ℝ) := by
        have := le_abs_self (b : ℝ)
        linarith
      by_cases ht0 : 0 ≤ t
      · have ht_real_lt : (t : ℝ) < (p : ℝ) := by
          have ht_cast : (t : ℝ) = -(b : ℝ) - (r.val : ℝ) := by exact_mod_cast rfl
          have hr_nonneg : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
          nlinarith
        have ht_toNat_lt : t.toNat < p := by
          have : (t.toNat : ℝ) = (t : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht0
          exact_mod_cast (show (t.toNat : ℝ) < (p : ℝ) by linarith)
        have hval_eq : r'.val = t.toNat := by
          rw [hr'_eq]
          have hcast : (t : ZMod p) = ((t.toNat : ℕ) : ZMod p) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg ht0]
          rw [hcast, ZMod.val_natCast_of_lt ht_toNat_lt]
        left
        have hval_real : (r'.val : ℝ) = (t : ℝ) := by
          rw [hval_eq]
          exact_mod_cast Int.toNat_of_nonneg ht0
        have ht_cast : (t : ℝ) = -(b : ℝ) - (r.val : ℝ) := by exact_mod_cast rfl
        have hr_nonneg : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
        linarith
      · have ht_neg : t < 0 := Int.lt_of_not_ge ht0
        have ht_cast : (t : ℝ) = -(b : ℝ) - (r.val : ℝ) := by exact_mod_cast rfl
        have htp_gt : (1 - ε) * (p : ℝ) < (t : ℝ) + (p : ℝ) := by linarith
        have htp_pos : 0 ≤ t + (p : ℤ) := by
          have : (0 : ℝ) < ((t + (p : ℤ) : ℤ) : ℝ) := by
            push_cast
            nlinarith
          exact_mod_cast le_of_lt this
        have htp_toNat_lt : (t + (p : ℤ)).toNat < p := by
          have h1 : ((t + (p : ℤ)).toNat : ℤ) = t + (p : ℤ) := Int.toNat_of_nonneg htp_pos
          omega
        have hval_eq : r'.val = (t + (p : ℤ)).toNat := by
          rw [hr'_eq]
          have hcast : (t : ZMod p) = (((t + (p : ℤ)).toNat : ℕ) : ZMod p) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg htp_pos]
            push_cast
            simp
          rw [hcast, ZMod.val_natCast_of_lt htp_toNat_lt]
        right
        have hval_real : (r'.val : ℝ) = (t : ℝ) + (p : ℝ) := by
          rw [hval_eq]
          have h1 : (((t + (p : ℤ)).toNat : ℕ) : ℤ) = t + (p : ℤ) := Int.toNat_of_nonneg htp_pos
          have h2 : (((t + (p : ℤ)).toNat : ℕ) : ℝ) = ((t + (p : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast h1
          push_cast at h2
          exact h2
        linarith

/-- Converse for monic quadratics: for sufficiently large primes `p` where `X^2 + b * X + c`
splits with all roots outside `[ε * p, (1 - ε) * p]`, at least one root satisfies `r.val < ε * p`. -/
lemma quad_small_root_of_avoid {b c : ℤ} (hdisc : ∀ k : ℤ, k ^ 2 ≠ b ^ 2 - 4 * c)
    {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε0 : 0 < ε)
    (hp_large1 : (|b| : ℝ) < (1 - 2 * ε) * (p : ℝ))
    (hp_large2 : (|b| + 1) ^ 2 + |b| * (|b| + 1) + |c| < (p : ℤ))
    (hsplits : ((X ^ 2 + C b * X + C c).map (Int.castRingHom (ZMod p))).Splits)
    (havoid : ∀ r : ZMod p,
      ((X ^ 2 + C b * X + C c).map (Int.castRingHom (ZMod p))).IsRoot r →
        (r.val : ℝ) ∉ Set.Icc (ε * (p : ℝ)) ((1 - ε) * (p : ℝ))) :
    ∃ r : ZMod p, r ^ 2 + (b : ZMod p) * r + (c : ZMod p) = 0 ∧ (r.val : ℝ) < ε * (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let g : Polynomial (ZMod p) := (X ^ 2 + C b * X + C c).map (Int.castRingHom (ZMod p))
  have hg_eq : g = X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p) := by
    simp [g]
  have hg_deg : g.natDegree = 2 := by
    rw [hg_eq]
    have h1 : (C (b : ZMod p) * X + C (c : ZMod p)).natDegree < (X ^ 2 : Polynomial (ZMod p)).natDegree := by
      rw [natDegree_X_pow]
      calc
        (C (b : ZMod p) * X + C (c : ZMod p)).natDegree
            ≤ max (C (b : ZMod p) * X).natDegree (C (c : ZMod p)).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by simp)) (by simp)
        _ < 2 := by decide
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hcard : g.roots.card = 2 := by
    rw [← hsplits.natDegree_eq_card_roots, hg_deg]
  obtain ⟨r₁, r₂, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hg_mon : g.Monic := by
    rw [hg_eq]
    have hdeg_lt : (C (b : ZMod p) * X + C (c : ZMod p)).degree < (X ^ 2 : Polynomial (ZMod p)).degree := by
      rw [degree_X_pow]
      calc
        (C (b : ZMod p) * X + C (c : ZMod p)).degree
            ≤ max (C (b : ZMod p) * X).degree (C (c : ZMod p)).degree := degree_add_le _ _
        _ ≤ max 1 0 := max_le_max
            (le_trans (degree_mul_le (C (b : ZMod p)) X) (by
              calc
                (C (b : ZMod p)).degree + X.degree ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
                _ = 1 := zero_add 1))
            degree_C_le
        _ < 2 := by decide
    rw [add_assoc]
    exact (monic_X_pow 2).add_of_left hdeg_lt
  have hg_fac : g = (X - C r₁) * (X - C r₂) := by
    have h := hsplits.eq_prod_roots
    rw [hg_mon.leadingCoeff, map_one, one_mul, hroots] at h
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton] at h
    exact h
  have hr1_root : g.IsRoot r₁ := by rw [IsRoot, hg_fac]; simp
  have hr2_root : g.IsRoot r₂ := by rw [IsRoot, hg_fac]; simp
  have hr1_eq : r₁ ^ 2 + (b : ZMod p) * r₁ + (c : ZMod p) = 0 := by
    simpa [IsRoot, hg_eq] using hr1_root
  have hr2_eq : r₂ ^ 2 + (b : ZMod p) * r₂ + (c : ZMod p) = 0 := by
    simpa [IsRoot, hg_eq] using hr2_root
  have hvieta : r₁ + r₂ = -(b : ZMod p) := by
    have hcoeff := congrArg (fun q => q.coeff 1) (hg_eq.symm.trans hg_fac)
    have hlhs : (X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p)).coeff 1 = (b : ZMod p) := by
      simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have hrhs : ((X - C r₁) * (X - C r₂)).coeff 1 = -(r₁ + r₂) := by
      have hexp : (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
        simp only [map_add, map_mul]; ring
      rw [hexp]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    rw [hlhs, hrhs] at hcoeff
    linear_combination hcoeff
  have hav1 := havoid r₁ hr1_root
  have hav2 := havoid r₂ hr2_root
  by_cases h1 : (r₁.val : ℝ) < ε * (p : ℝ)
  · exact ⟨r₁, hr1_eq, h1⟩
  by_cases h2 : (r₂.val : ℝ) < ε * (p : ℝ)
  · exact ⟨r₂, hr2_eq, h2⟩
  exfalso
  have h1_gt : (1 - ε) * (p : ℝ) < (r₁.val : ℝ) := by
    simp only [Set.mem_Icc, not_and, not_le] at hav1
    exact hav1 (le_of_not_gt h1)
  have h2_gt : (1 - ε) * (p : ℝ) < (r₂.val : ℝ) := by
    simp only [Set.mem_Icc, not_and, not_le] at hav2
    exact hav2 (le_of_not_gt h2)
  have hdvd : (p : ℤ) ∣ (r₁.val : ℤ) + (r₂.val : ℤ) + b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hvieta, neg_add_cancel]
  obtain ⟨m, hm⟩ := hdvd
  have hlt1 : (r₁.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr r₁.val_lt
  have hlt2 : (r₂.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr r₂.val_lt
  have hsum_gt : (p : ℝ) + (|b| : ℝ) < (r₁.val : ℝ) + (r₂.val : ℝ) := by linarith
  have hsum_gt_int : (p : ℤ) + |b| < (r₁.val : ℤ) + (r₂.val : ℤ) := by exact_mod_cast hsum_gt
  have hbp : |b| < (p : ℤ) := by
    have : (|b| : ℝ) < (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      nlinarith
    exact_mod_cast this
  have hle_b : b ≤ |b| := le_abs_self b
  have hneg_b : -|b| ≤ b := neg_abs_le b
  have hm_eq2 : m = 2 := by
    have hm_gt1 : 1 < m := by
      by_contra hle
      have h1' : (p : ℤ) * m ≤ (p : ℤ) * 1 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have hm_lt3 : m < 3 := by
      by_contra hge
      have h3' : (p : ℤ) * 3 ≤ (p : ℤ) * m := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    omega
  subst hm_eq2
  let j : ℤ := (p : ℤ) - (r₁.val : ℤ)
  have hj_pos : 0 < j := by omega
  have hj_le : j ≤ |b| := by omega
  have hr1_negj : r₁ = -(j : ZMod p) := by
    dsimp only [j]
    push_cast
    simp
  have hp_dvd_val : (p : ℤ) ∣ j ^ 2 - b * j + c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr1_negj] at hr1_eq
    linear_combination hr1_eq
  have hval_ne0 : j ^ 2 - b * j + c ≠ 0 := by
    intro h0
    exact hdisc (2 * (-j) + b) (by linarith)
  have hval_abs_lt : |j ^ 2 - b * j + c| < (p : ℤ) := by
    have hj2 : j ^ 2 ≤ (|b| + 1) ^ 2 := by nlinarith
    have hbj : |b * j| ≤ |b| * (|b| + 1) := by
      rw [abs_mul, abs_of_pos hj_pos]
      nlinarith [abs_nonneg b]
    have htri : |j ^ 2 - b * j + c| ≤ |j ^ 2| + |b * j| + |c| := by
      calc
        |j ^ 2 - b * j + c| ≤ |j ^ 2 - b * j| + |c| := abs_add_le _ _
        _ ≤ |j ^ 2| + |b * j| + |c| := by linarith [abs_sub (j ^ 2) (b * j)]
    have hj2_abs : |j ^ 2| = j ^ 2 := abs_of_nonneg (sq_nonneg j)
    linarith
  have hle_abs : (p : ℤ) ≤ |j ^ 2 - b * j + c| := by
    have hdvd_abs : (p : ℤ).natAbs ∣ (j ^ 2 - b * j + c).natAbs := Int.natAbs_dvd_natAbs.mpr hp_dvd_val
    have hpos_abs : 0 < (j ^ 2 - b * j + c).natAbs := Int.natAbs_pos.mpr hval_ne0
    have hle_nat := Nat.le_of_dvd hpos_abs hdvd_abs
    have hp_nat : ((p : ℤ).natAbs : ℤ) = (p : ℤ) := by simp
    have hval_nat : ((j ^ 2 - b * j + c).natAbs : ℤ) = |j ^ 2 - b * j + c| := Int.natCast_natAbs _
    have hle_z : ((p : ℤ).natAbs : ℤ) ≤ ((j ^ 2 - b * j + c).natAbs : ℤ) := by exact_mod_cast hle_nat
    omega
  omega

/-- Hypothesis `H1` (Classical Duke–Friedlander–Iwaniec 1995 / Tóth 2000 Quadratic Root Bound):
for every `b, c : ℤ` with non-square discriminant `b^2 - 4 * c` and every `ε ∈ (0, 1 / 2)`,
infinitely many primes `p` admit a root `r : ZMod p` of `r^2 + b * r + c = 0` with `r.val < ε * p`. -/
def H1 : Prop :=
  ∀ (b c : ℤ), (∀ k : ℤ, k ^ 2 ≠ b ^ 2 - 4 * c) →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Set.Infinite {p : ℕ | p.Prime ∧
        ∃ r : ZMod p, r ^ 2 + (b : ZMod p) * r + (c : ZMod p) = 0 ∧
          (r.val : ℝ) < ε * (p : ℝ)}

/-- Hypothesis `H2` (Open Higher-Degree Core on Symmetric Intervals):
for every monic `f : Polynomial ℤ` of degree at least `3` with no rational roots and every
`ε ∈ (0, 1 / 2)`, infinitely many primes `p` split `f mod p` with every root satisfying
`r.val < ε * p ∨ (1 - ε) * p < r.val`. -/
def H2 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → 3 ≤ f.natDegree →
    (∀ x : ℚ, f.eval₂ (Int.castRingHom ℚ) x ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Set.Infinite {p : ℕ | p.Prime ∧
        let g := f.map (Int.castRingHom (ZMod p))
        g.Splits ∧ ∀ r : ZMod p, g.IsRoot r →
          (r.val : ℝ) < ε * (p : ℝ) ∨ (1 - ε) * (p : ℝ) < (r.val : ℝ)}

/-- Forward direction: `OMA.S_mo_462681.main` implies both `H1` and `H2` (exact equivalence). -/
lemma reduction_mp (h : type_of% @OMA.S_mo_462681.main) : H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro b c hdisc ε hε0 hεhalf
    let f : Polynomial ℤ := X ^ 2 + C b * X + C c
    have hf_mon : f.Monic := by
      dsimp only [f]
      have hdeg_lt : (C b * X + C c).degree < (X ^ 2 : Polynomial ℤ).degree := by
        rw [degree_X_pow]
        calc
          (C b * X + C c).degree ≤ max (C b * X).degree (C c).degree := degree_add_le _ _
          _ ≤ max 1 0 := max_le_max
              (le_trans (degree_mul_le (C b) X) (by
                calc
                  (C b).degree + X.degree ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
                  _ = 1 := zero_add 1))
              degree_C_le
          _ < 2 := by decide
      rw [add_assoc]
      exact (monic_X_pow 2).add_of_left hdeg_lt
    have hf_deg : f.natDegree = 2 := by
      dsimp only [f]
      have h1 : (C b * X + C c).natDegree < (X ^ 2 : Polynomial ℤ).natDegree := by
        rw [natDegree_X_pow]
        calc
          (C b * X + C c).natDegree ≤ max (C b * X).natDegree (C c).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by simp)) (by simp)
          _ < 2 := by decide
      rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
    have hnoroot : ∀ x : ℚ, f.eval₂ (Int.castRingHom ℚ) x ≠ 0 :=
      (quad_no_rat_root_iff_disc_not_sq b c).mpr hdisc
    have hinf := h f hf_mon (by omega) hnoroot ε (1 - ε) hε0 (by linarith) (by linarith)
    rw [Set.infinite_iff_exists_gt] at hinf ⊢
    intro N
    let P₀ : ℕ := max N (max (Nat.ceil ((|b| : ℝ) / (1 - 2 * ε)) + 1)
      (((|b| + 1) ^ 2 + |b| * (|b| + 1) + |c|).toNat + 1))
    obtain ⟨p, ⟨hp, hsplits, havoid⟩, hp_gt⟩ := hinf P₀
    have hp_large1 : (|b| : ℝ) < (1 - 2 * ε) * (p : ℝ) := by
      have hpos : 0 < 1 - 2 * ε := by linarith
      have h1 : (|b| : ℝ) / (1 - 2 * ε) ≤ (Nat.ceil ((|b| : ℝ) / (1 - 2 * ε)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((|b| : ℝ) / (1 - 2 * ε)) : ℝ) + 1 < (p : ℝ) := by
        have : Nat.ceil ((|b| : ℝ) / (1 - 2 * ε)) + 1 < p :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hp_gt
        exact_mod_cast this
      have h3 : (|b| : ℝ) / (1 - 2 * ε) < (p : ℝ) := by linarith
      have h4 := mul_lt_mul_of_pos_left h3 hpos
      rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at h4
    have hp_large2 : (|b| + 1) ^ 2 + |b| * (|b| + 1) + |c| < (p : ℤ) := by
      have hnn : 0 ≤ (|b| + 1) ^ 2 + |b| * (|b| + 1) + |c| := by positivity
      have hlt : ((|b| + 1) ^ 2 + |b| * (|b| + 1) + |c|).toNat + 1 < p :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hp_gt
      have hcast : ((((|b| + 1) ^ 2 + |b| * (|b| + 1) + |c|).toNat : ℕ) : ℤ) =
          (|b| + 1) ^ 2 + |b| * (|b| + 1) + |c| := Int.toNat_of_nonneg hnn
      omega
    obtain ⟨r, hr_eq, hr_small⟩ := quad_small_root_of_avoid hdisc hp hε0 hp_large1 hp_large2 hsplits havoid
    exact ⟨p, ⟨hp, r, hr_eq, hr_small⟩, lt_of_le_of_lt (le_max_left _ _) hp_gt⟩
  · intro f hf_mon hf_deg hnoroot ε hε0 hεhalf
    have hinf := h f hf_mon (by omega) hnoroot ε (1 - ε) hε0 (by linarith) (by linarith)
    refine hinf.mono ?_
    rintro p ⟨hp, hsplits, havoid⟩
    refine ⟨hp, hsplits, fun r hr => ?_⟩
    have hnot := havoid r hr
    simp only [Set.mem_Icc, not_and, not_le] at hnot
    by_cases hlt : (r.val : ℝ) < ε * (p : ℝ)
    · exact Or.inl hlt
    · exact Or.inr (hnot (le_of_not_gt hlt))

/-- Main reduction theorem: quadratic root bound `H1` and higher-degree symmetric-interval bound
`H2` together imply `OMA.S_mo_462681.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_462681.main := by
  intro h1 h2 f hmon hpos hnoroot α β hα hαβ hβ
  have hdeg2 : 2 ≤ f.natDegree := two_le_natDegree hmon hpos hnoroot
  let ε : ℝ := min α (1 - β)
  have hε0 : 0 < ε := lt_min hα (by linarith)
  have hε_le_α : ε ≤ α := min_le_left _ _
  have hβ_le_sub : β ≤ 1 - ε := by
    have : ε ≤ 1 - β := min_le_right _ _
    linarith
  have hεhalf : ε < 1 / 2 := by linarith
  have hsym_imp : ∀ p : ℕ, (∀ r : ZMod p,
      (f.map (Int.castRingHom (ZMod p))).IsRoot r →
        (r.val : ℝ) < ε * (p : ℝ) ∨ (1 - ε) * (p : ℝ) < (r.val : ℝ)) →
      (∀ r : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot r →
        (r.val : ℝ) ∉ Set.Icc (α * (p : ℝ)) (β * (p : ℝ))) := by
    intro p hsym r hr hmem
    have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rcases hsym r hr with hlt | hgt
    · have : ε * (p : ℝ) ≤ α * (p : ℝ) := mul_le_mul_of_nonneg_right hε_le_α hp_nonneg
      linarith [hmem.1]
    · have : β * (p : ℝ) ≤ (1 - ε) * (p : ℝ) := mul_le_mul_of_nonneg_right hβ_le_sub hp_nonneg
      linarith [hmem.2]
  by_cases hdeg : f.natDegree = 2
  · have hf_eq : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := monic_deg_two_eq hmon hdeg
    have hnoroot' : ∀ x : ℚ, (X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0)).eval₂ (Int.castRingHom ℚ) x ≠ 0 := by
      rwa [← hf_eq]
    have hdisc : ∀ k : ℤ, k ^ 2 ≠ (f.coeff 1) ^ 2 - 4 * (f.coeff 0) :=
      (quad_no_rat_root_iff_disc_not_sq (f.coeff 1) (f.coeff 0)).mp hnoroot'
    have hinf := h1 (f.coeff 1) (f.coeff 0) hdisc (ε / 2) (by linarith) (by linarith)
    rw [Set.infinite_iff_exists_gt] at hinf ⊢
    intro N
    let P₀ : ℕ := max N (Nat.ceil (2 * ((|f.coeff 1| : ℝ) + 1) / ε) + 1)
    obtain ⟨p, ⟨hp, r, hr_eq, hr_small⟩, hp_gt⟩ := hinf P₀
    have hp_large : 2 * ((|f.coeff 1| : ℝ) + 1) < ε * (p : ℝ) := by
      have h1' : 2 * ((|f.coeff 1| : ℝ) + 1) / ε ≤ (Nat.ceil (2 * ((|f.coeff 1| : ℝ) + 1) / ε) : ℝ) :=
        Nat.le_ceil _
      have h2' : (Nat.ceil (2 * ((|f.coeff 1| : ℝ) + 1) / ε) : ℝ) + 1 < (p : ℝ) := by
        have : Nat.ceil (2 * ((|f.coeff 1| : ℝ) + 1) / ε) + 1 < p :=
          lt_of_le_of_lt (le_max_right _ _) hp_gt
        exact_mod_cast this
      have h3' : 2 * ((|f.coeff 1| : ℝ) + 1) / ε < (p : ℝ) := by linarith
      have h4' := mul_lt_mul_of_pos_left h3' hε0
      rwa [mul_div_cancel₀ _ (ne_of_gt hε0)] at h4'
    obtain ⟨hsplits, havoid_sym⟩ := quad_avoid_of_small_root hp hε0 hεhalf hp_large hr_eq hr_small
    rw [← hf_eq] at hsplits havoid_sym
    exact ⟨p, ⟨hp, hsplits, hsym_imp p havoid_sym⟩, lt_of_le_of_lt (le_max_left _ _) hp_gt⟩
  · have hdeg3 : 3 ≤ f.natDegree := by omega
    have hinf := h2 f hmon hdeg3 hnoroot ε hε0 hεhalf
    refine hinf.mono ?_
    rintro p ⟨hp, hsplits, havoid_sym⟩
    exact ⟨hp, hsplits, hsym_imp p havoid_sym⟩

end OMA.R_mo_462681_R1
