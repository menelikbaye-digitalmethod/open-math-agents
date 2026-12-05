import OMAStatements.S_mo_247958

/-!
The Vinogradov mean-value and Weyl-sum arguments follow
Erdos377.erdos_377.variants.ub.R1.H2, with the Taylor polynomial and coefficient
spacing for the logarithmic phase.

The Euler–Maclaurin estimate is adapted from PrimeNumberTheoremAnd
(commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01, copyright its contributors)
via the Zeta23 adaptation by Anthropic, PBC. The disc logarithmic-derivative
estimates follow Arithmetica4 (commit 023f6441c22a9ca0db1670e351e8ac44f00555ea)
and Carter Leffen's formalization of the Landau–Page estimate.
These proofs are used under the Apache 2.0 license.
-/

section

namespace OMA.Erdos377M1

open Finset Polynomial Matrix
open scoped BigOperators

/-- Reciprocal polynomial `∏ i ∈ S, (1 - C (x i) * X)` satisfies Newton's derivative identity
    relating coefficients to power sums. -/
private lemma newton_deriv_coeff {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (x : ι → R) (S : Finset ι) :
    ∀ m : ℕ, 1 ≤ m →
      (∏ i ∈ S, (1 - C (x i) * X)).derivative.coeff (m - 1) =
        - ∑ r ∈ range m, (∏ i ∈ S, (1 - C (x i) * X)).coeff r * (∑ i ∈ S, (x i) ^ (m - r)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro m _
    simp
  | @insert a S ha ih =>
    intro m hm
    let Q : R[X] := ∏ i ∈ S, (1 - C (x i) * X)
    have hprod : ∏ i ∈ insert a S, (1 - C (x i) * X) = (1 - C (x a) * X) * Q := by
      rw [prod_insert ha]
    have hcoeff0 : ((1 - C (x a) * X) * Q).coeff 0 = Q.coeff 0 := by
      simp [sub_mul]
    have hcoeff_succ : ∀ r : ℕ,
        ((1 - C (x a) * X) * Q).coeff (r + 1) = Q.coeff (r + 1) - x a * Q.coeff r := by
      intro r
      rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, mul_comm X Q, coeff_mul_X]
    have hder : ((1 - C (x a) * X) * Q).derivative =
        (1 - C (x a) * X) * Q.derivative - C (x a) * Q := by
      rw [derivative_mul, derivative_sub, derivative_one, derivative_C_mul, derivative_X,
        mul_one, zero_sub, neg_mul]
      ring
    rw [hprod]
    have hsum_ins : ∀ d : ℕ, ∑ i ∈ insert a S, (x i) ^ d = (x a) ^ d + ∑ i ∈ S, (x i) ^ d :=
      fun d => sum_insert ha
    have hsplit : ∑ r ∈ range m, ((1 - C (x a) * X) * Q).coeff r * (∑ i ∈ insert a S, (x i) ^ (m - r)) =
        (∑ r ∈ range m, ((1 - C (x a) * X) * Q).coeff r * (x a) ^ (m - r)) +
        (∑ r ∈ range m, ((1 - C (x a) * X) * Q).coeff r * (∑ i ∈ S, (x i) ^ (m - r))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [hsum_ins, mul_add]
    have htelescope : ∑ r ∈ range m, ((1 - C (x a) * X) * Q).coeff r * (x a) ^ (m - r) =
        x a * Q.coeff (m - 1) := by
      cases m with
      | zero => omega
      | succ n =>
        clear ih hm hsplit
        induction n with
        | zero =>
          simp only [Nat.zero_add, sum_range_one, Nat.sub_zero, pow_one, Nat.sub_self, hcoeff0]
          ring
        | succ n ih' =>
          rw [sum_range_succ]
          have hshift : ∑ r ∈ range (n + 1),
              ((1 - C (x a) * X) * Q).coeff r * (x a) ^ (n + 1 + 1 - r) =
              x a * ∑ r ∈ range (n + 1),
                ((1 - C (x a) * X) * Q).coeff r * (x a) ^ (n + 1 - r) := by
            rw [mul_sum]
            refine sum_congr rfl fun r hr => ?_
            have hrlt : r < n + 1 := mem_range.mp hr
            have hsub : n + 1 + 1 - r = (n + 1 - r) + 1 := by omega
            rw [hsub, pow_succ]
            ring
          rw [hshift, ih', Nat.add_sub_cancel,
            show n + 1 + 1 - (n + 1) = 1 by omega, pow_one,
            show n + 1 + 1 - 1 = n + 1 by omega, hcoeff_succ]
          ring
    rw [hsplit, htelescope, hder, coeff_sub, coeff_C_mul]
    cases m with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        have h1 := ih 1 le_rfl
        change Q.derivative.coeff 0 = - ∑ r ∈ range 1, Q.coeff r * ∑ i ∈ S, x i ^ (1 - r) at h1
        simp only [Nat.zero_add, Nat.sub_self, sum_range_one, Nat.sub_zero, pow_one, hcoeff0] at h1 ⊢
        have hder0 : ((1 - C (x a) * X) * Q.derivative).coeff 0 = Q.derivative.coeff 0 := by
          simp [sub_mul]
        rw [hder0, h1]
        ring
      | succ n =>
        have hsub1 : n + 1 + 1 - 1 = n + 1 := by omega
        rw [hsub1]
        have hder_c : ((1 - C (x a) * X) * Q.derivative).coeff (n + 1) =
            Q.derivative.coeff (n + 1) - x a * Q.derivative.coeff n := by
          rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, mul_comm X Q.derivative,
            coeff_mul_X]
        rw [hder_c]
        have h1 := ih (n + 2) (by omega)
        have h2 := ih (n + 1) (by omega)
        change Q.derivative.coeff (n + 1) =
          - ∑ r ∈ range (n + 2), Q.coeff r * ∑ i ∈ S, x i ^ (n + 2 - r) at h1
        change Q.derivative.coeff n =
          - ∑ r ∈ range (n + 1), Q.coeff r * ∑ i ∈ S, x i ^ (n + 1 - r) at h2
        have hS_sum : ∑ r ∈ range (n + 2), ((1 - C (x a) * X) * Q).coeff r * (∑ i ∈ S, x i ^ (n + 2 - r)) =
            (∑ r ∈ range (n + 2), Q.coeff r * (∑ i ∈ S, x i ^ (n + 2 - r))) -
            x a * (∑ r ∈ range (n + 1), Q.coeff r * (∑ i ∈ S, x i ^ (n + 1 - r))) := by
          rw [sum_range_succ', hcoeff0, sum_range_succ' (f := fun r => Q.coeff r * ∑ i ∈ S, x i ^ (n + 2 - r))]
          have htail : ∑ r ∈ range (n + 1), ((1 - C (x a) * X) * Q).coeff (r + 1) * (∑ i ∈ S, x i ^ (n + 2 - (r + 1))) =
              (∑ r ∈ range (n + 1), Q.coeff (r + 1) * (∑ i ∈ S, x i ^ (n + 2 - (r + 1)))) -
              x a * (∑ r ∈ range (n + 1), Q.coeff r * (∑ i ∈ S, x i ^ (n + 1 - r))) := by
            rw [mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun r _ => ?_
            rw [hcoeff_succ]
            have hsub : n + 2 - (r + 1) = n + 1 - r := by omega
            rw [hsub]
            ring
          rw [htail]
          ring
        rw [h1, h2, hS_sum]
        ring

private lemma prod_X_sub_coeff_eq_recip {R : Type*} [CommRing R] [Nontrivial R]
    {ι : Type*} [DecidableEq ι] (x : ι → R) (S : Finset ι) :
    ∀ r ≤ S.card,
      (∏ i ∈ S, (X - C (x i))).coeff (S.card - r) = (∏ i ∈ S, (1 - C (x i) * X)).coeff r := by
  induction S using Finset.induction_on with
  | empty =>
    intro r hr
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp
  | @insert a S ha ih =>
    intro r hr
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have hdeg_le : (∏ i ∈ S, (X - C (x i))).natDegree ≤ S.card := by
      calc (∏ i ∈ S, (X - C (x i))).natDegree
          ≤ ∑ i ∈ S, (X - C (x i)).natDegree := natDegree_prod_le S _
        _ = ∑ _i ∈ S, 1 := sum_congr rfl fun _ _ => natDegree_X_sub_C _
        _ = S.card := by simp
    cases r with
    | zero =>
      have h1 : ((X - C (x a)) * ∏ i ∈ S, (X - C (x i))).coeff (S.card + 1) =
          (∏ i ∈ S, (X - C (x i))).coeff S.card := by
        rw [sub_mul, coeff_sub, mul_comm X, coeff_mul_X, coeff_C_mul]
        have hzero : (∏ i ∈ S, (X - C (x i))).coeff (S.card + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, mul_zero, sub_zero]
      have h2 : ((1 - C (x a) * X) * ∏ i ∈ S, (1 - C (x i) * X)).coeff 0 =
          (∏ i ∈ S, (1 - C (x i) * X)).coeff 0 := by
        simp [sub_mul]
      simpa [h1, h2] using ih 0 (Nat.zero_le _)
    | succ r =>
      have hrS : r ≤ S.card := by
        rw [card_insert_of_notMem ha] at hr
        omega
      have hsub1 : S.card + 1 - (r + 1) = S.card - r := by omega
      rw [hsub1]
      have hrhs : ((1 - C (x a) * X) * ∏ i ∈ S, (1 - C (x i) * X)).coeff (r + 1) =
          (∏ i ∈ S, (1 - C (x i) * X)).coeff (r + 1) - x a * (∏ i ∈ S, (1 - C (x i) * X)).coeff r := by
        rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, mul_comm X, coeff_mul_X]
      rw [hrhs]
      by_cases hrc : r = S.card
      · subst hrc
        simp only [Nat.sub_self]
        have hlhs : ((X - C (x a)) * ∏ i ∈ S, (X - C (x i))).coeff 0 =
            - x a * (∏ i ∈ S, (X - C (x i))).coeff 0 := by
          simp [sub_mul]
        have hdeg_q : (∏ i ∈ S, (1 - C (x i) * X)).natDegree ≤ S.card := by
          have hterm : ∀ i ∈ S, (1 - C (x i) * X).natDegree ≤ 1 := fun i _ =>
            (natDegree_sub_le _ _).trans (by
              simp only [natDegree_one, max_le_iff, zero_le, true_and]
              exact (natDegree_mul_le).trans (by simp [natDegree_C, natDegree_X]))
          calc (∏ i ∈ S, (1 - C (x i) * X)).natDegree
              ≤ ∑ i ∈ S, (1 - C (x i) * X).natDegree := natDegree_prod_le S _
            _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum (f := fun i => (1 - C (x i) * X).natDegree) hterm
            _ = S.card := by simp
        have hq0 : (∏ i ∈ S, (1 - C (x i) * X)).coeff (S.card + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hlhs, hq0, zero_sub, ← ih S.card le_rfl, Nat.sub_self]
        ring
      · have hrlt : r + 1 ≤ S.card := by omega
        have hsub2 : S.card - r = (S.card - (r + 1)) + 1 := by omega
        have hlhs : ((X - C (x a)) * ∏ i ∈ S, (X - C (x i))).coeff (S.card - r) =
            (∏ i ∈ S, (X - C (x i))).coeff (S.card - (r + 1)) -
            x a * (∏ i ∈ S, (X - C (x i))).coeff (S.card - r) := by
          rw [sub_mul, coeff_sub, coeff_C_mul, hsub2, mul_comm X, coeff_mul_X, ← hsub2]
        rw [hlhs, ih (r + 1) hrlt, ih r hrS]

private lemma prod_X_sub_eq_of_power_sums_eq {k p : ℕ} (hp : p.Prime) (hkp : k < p)
    {x y : Fin k → ZMod p}
    (hsum : ∀ j : Fin k, ∑ i : Fin k, (x i) ^ (j.1 + 1) = ∑ i : Fin k, (y i) ^ (j.1 + 1)) :
    (∏ i : Fin k, (X - C (x i))) = ∏ i : Fin k, (X - C (y i)) := by
  have : Fact p.Prime := ⟨hp⟩
  let Qx : (ZMod p)[X] := ∏ i : Fin k, (1 - C (x i) * X)
  let Qy : (ZMod p)[X] := ∏ i : Fin k, (1 - C (y i) * X)
  have hQ_coeff : ∀ r ≤ k, Qx.coeff r = Qy.coeff r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hrk
      cases r with
      | zero =>
        have hx0 : Qx.coeff 0 = 1 := by
          simpa [Qx] using (prod_X_sub_coeff_eq_recip x Finset.univ 0 (by simp)).symm.trans (by
            have hmon : (∏ i : Fin k, (X - C (x i))).Monic :=
              Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
            have hdeg : (∏ i : Fin k, (X - C (x i))).natDegree = k := by
              rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
              simp
            simpa [Polynomial.leadingCoeff, hdeg] using hmon.leadingCoeff)
        have hy0 : Qy.coeff 0 = 1 := by
          simpa [Qy] using (prod_X_sub_coeff_eq_recip y Finset.univ 0 (by simp)).symm.trans (by
            have hmon : (∏ i : Fin k, (X - C (y i))).Monic :=
              Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
            have hdeg : (∏ i : Fin k, (X - C (y i))).natDegree = k := by
              rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
              simp
            simpa [Polynomial.leadingCoeff, hdeg] using hmon.leadingCoeff)
        rw [hx0, hy0]
      | succ m =>
        have hdx := newton_deriv_coeff x Finset.univ (m + 1) (by omega)
        have hdy := newton_deriv_coeff y Finset.univ (m + 1) (by omega)
        change Qx.derivative.coeff m = - ∑ j ∈ range (m + 1), Qx.coeff j * ∑ i : Fin k, x i ^ (m + 1 - j) at hdx
        change Qy.derivative.coeff m = - ∑ j ∈ range (m + 1), Qy.coeff j * ∑ i : Fin k, y i ^ (m + 1 - j) at hdy
        have hsum_eq : ∑ j ∈ range (m + 1), Qx.coeff j * ∑ i : Fin k, x i ^ (m + 1 - j) =
            ∑ j ∈ range (m + 1), Qy.coeff j * ∑ i : Fin k, y i ^ (m + 1 - j) := by
          refine sum_congr rfl fun j hj => ?_
          have hjlt : j < m + 1 := mem_range.mp hj
          have h1 : Qx.coeff j = Qy.coeff j := ih j hjlt (by omega)
          have h2 : ∑ i : Fin k, x i ^ (m + 1 - j) = ∑ i : Fin k, y i ^ (m + 1 - j) := by
            have hd : m - j < k := by omega
            have := hsum ⟨m - j, hd⟩
            simpa [show m - j + 1 = m + 1 - j by omega] using this
          rw [h1, h2]
        have hder_eq : Qx.derivative.coeff m = Qy.derivative.coeff m := by rw [hdx, hdy, hsum_eq]
        rw [coeff_derivative, coeff_derivative] at hder_eq
        have hm_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ m + 1 := (ZMod.natCast_eq_zero_iff (m + 1) p).mp h0
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        exact mul_right_cancel₀ hm_ne (by simpa [Nat.cast_add, Nat.cast_one] using hder_eq)
  have hdegx : (∏ i : Fin k, (X - C (x i))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hdegy : (∏ i : Fin k, (X - C (y i))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  ext d
  by_cases hd : d ≤ k
  · have h1 := prod_X_sub_coeff_eq_recip x Finset.univ (k - d) (by simp)
    have h2 := prod_X_sub_coeff_eq_recip y Finset.univ (k - d) (by simp)
    simp only [card_univ, Fintype.card_fin, Nat.sub_sub_self hd] at h1 h2
    rw [h1, h2]
    exact hQ_coeff (k - d) (Nat.sub_le k d)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Base step `m = 1`: counting distinct-mod-`p` solutions to power sums mod `p`. -/
private lemma hensel_base_card_le {k p : ℕ} (hp : p.Prime) (hkp : k < p) (c : Fin k → ℤ) :
    ((Finset.univ : Finset (Fin k → Fin p)).filter fun (x : Fin k → Fin p) =>
      Function.Injective x ∧
      (∀ j : Fin k, (p : ℤ) ∣ (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).card
    ≤ k.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  let S := (Finset.univ : Finset (Fin k → Fin p)).filter fun (x : Fin k → Fin p) =>
    Function.Injective x ∧
    (∀ j : Fin k, (p : ℤ) ∣ (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_inj : Function.Injective x₀ := (mem_filter.mp hx₀).2.1
    have hx₀_sum : ∀ j : Fin k, (p : ℤ) ∣ (∑ i : Fin k, ((x₀ i : ℕ) : ℤ) ^ (j.1 + 1)) - c j :=
      (mem_filter.mp hx₀).2.2
    let T : Finset (Fin p) := Finset.univ.image x₀
    have hT_card : T.card = k := by
      rw [card_image_of_injective _ hx₀_inj, card_univ, Fintype.card_fin]
    have hmap_mem : ∀ x ∈ S, ∀ i : Fin k, x i ∈ T := by
      intro x hx i
      have hx_sum := (mem_filter.mp hx).2.2
      have hmod : ∀ j : Fin k,
          ∑ r : Fin k, ((x r : ℕ) : ZMod p) ^ (j.1 + 1) =
          ∑ r : Fin k, ((x₀ r : ℕ) : ZMod p) ^ (j.1 + 1) := by
        intro j
        have hd1 := hx_sum j
        have hd2 := hx₀_sum j
        have hsub : (p : ℤ) ∣ (∑ r : Fin k, ((x r : ℕ) : ℤ) ^ (j.1 + 1)) -
            (∑ r : Fin k, ((x₀ r : ℕ) : ℤ) ^ (j.1 + 1)) := by
          have h1 := dvd_sub hd1 hd2
          have heq : (∑ r : Fin k, ((x r : ℕ) : ℤ) ^ (j.1 + 1)) - c j -
              ((∑ r : Fin k, ((x₀ r : ℕ) : ℤ) ^ (j.1 + 1)) - c j) =
              (∑ r : Fin k, ((x r : ℕ) : ℤ) ^ (j.1 + 1)) -
              (∑ r : Fin k, ((x₀ r : ℕ) : ℤ) ^ (j.1 + 1)) := by ring
          rwa [heq] at h1
        have hz : ((∑ r : Fin k, ((x r : ℕ) : ℤ) ^ (j.1 + 1) -
            ∑ r : Fin k, ((x₀ r : ℕ) : ℤ) ^ (j.1 + 1) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hsub
        push_cast at hz
        exact sub_eq_zero.mp hz
      have hpoly := prod_X_sub_eq_of_power_sums_eq hp hkp hmod
      have hroot : (∏ r : Fin k, (X - C ((x₀ r : ℕ) : ZMod p))).IsRoot ((x i : ℕ) : ZMod p) := by
        rw [← hpoly, IsRoot, eval_prod]
        exact prod_eq_zero (mem_univ i) (by simp)
      rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hroot
      obtain ⟨r, _, hr⟩ := hroot
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hr
      have hval_eq : x i = x₀ r := by
        ext
        have h1 : ((x i : ℕ) : ZMod p).val = ((x₀ r : ℕ) : ZMod p).val := congrArg ZMod.val hr
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (x i).2,
          Nat.mod_eq_of_lt (x₀ r).2] at h1
        exact h1
      rw [hval_eq]
      exact mem_image_of_mem x₀ (mem_univ r)
    -- Inject S into (Fin k ↪ T)
    let φ : {x // x ∈ S} → (Fin k ↪ T) := fun x =>
      ⟨fun i => ⟨x.1 i, hmap_mem x.1 x.2 i⟩, fun i j hij =>
        (mem_filter.mp x.2).2.1 (congrArg Subtype.val hij)⟩
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      ext i
      have := congrArg (fun f : Fin k ↪ T => (f i).1) hab
      exact congrArg Fin.val this
    have hcard_le : Fintype.card {x // x ∈ S} ≤ Fintype.card (Fin k ↪ T) :=
      Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
      hT_card, Nat.descFactorial_self] at hcard_le
    exact hcard_le
  · change S.card ≤ k.factorial
    rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- Hensel lifting step `m → m + 1` (`1 ≤ m < k`): each mod-`p^m` solution has at most
    `p^m` lifts mod `p^{m+1}`. -/
private lemma hensel_step_card_le {k p m : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (hp : p.Prime) (hkp : k < p) (c : Fin k → ℤ) :
    ((Finset.univ : Finset (Fin k → Fin (p ^ (m + 1)))).filter fun x =>
      (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
      (∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) (m + 1)) ∣
        (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).card
    ≤ p ^ m * ((Finset.univ : Finset (Fin k → Fin (p ^ m))).filter fun x =>
      (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
      (∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) m) ∣
        (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  let S₁ := (Finset.univ : Finset (Fin k → Fin (p ^ (m + 1)))).filter fun x =>
    (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
    (∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) (m + 1)) ∣
      (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)
  let S₀ := (Finset.univ : Finset (Fin k → Fin (p ^ m))).filter fun x =>
    (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
    (∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) m) ∣
      (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)
  let proj : (Fin k → Fin (p ^ (m + 1))) → (Fin k → Fin (p ^ m)) :=
    fun x i => ⟨(x i : ℕ) % (p ^ m), Nat.mod_lt _ hpm_pos⟩
  have hproj_mem : ∀ x ∈ S₁, proj x ∈ S₀ := by
    intro x hx
    obtain ⟨hdist, hcong⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro i j hij
      have hdvd : p ∣ p ^ m := dvd_pow_self p (by omega)
      simp only [proj, Nat.mod_mod_of_dvd _ hdvd]
      exact hdist i j hij
    · intro j
      have hmin : min (j.1 + 1) m ≤ min (j.1 + 1) (m + 1) := by omega
      have h1 : ((p : ℤ) ^ min (j.1 + 1) m) ∣ (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j :=
        (pow_dvd_pow (p : ℤ) hmin).trans (hcong j)
      have h2 : ((p : ℤ) ^ min (j.1 + 1) m) ∣
          (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) -
          (∑ i : Fin k, ((proj x i : ℕ) : ℤ) ^ (j.1 + 1)) := by
        rw [← sum_sub_distrib]
        refine dvd_sum fun i _ => ?_
        have hmod : ((p : ℤ) ^ m) ∣ ((x i : ℕ) : ℤ) - ((proj x i : ℕ) : ℤ) := by
          refine ⟨((x i : ℕ) / p ^ m : ℕ), ?_⟩
          have hdm : p ^ m * ((x i : ℕ) / p ^ m) + (x i : ℕ) % p ^ m = (x i : ℕ) :=
            Nat.div_add_mod (x i : ℕ) (p ^ m)
          have hdmZ : (((p ^ m * ((x i : ℕ) / p ^ m) + (x i : ℕ) % p ^ m : ℕ) : ℤ)) =
              ((x i : ℕ) : ℤ) := by exact_mod_cast hdm
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hdmZ
          dsimp only [proj]
          linarith
        exact (pow_dvd_pow (p : ℤ) (min_le_right _ _)).trans
          (hmod.trans (sub_dvd_pow_sub_pow _ _ _))
      have h3 := dvd_sub h1 h2
      have heq : (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j -
          ((∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) -
           (∑ i : Fin k, ((proj x i : ℕ) : ℤ) ^ (j.1 + 1))) =
          (∑ i : Fin k, ((proj x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j := by ring
      rwa [heq] at h3
  have hfiber : ∀ a ∈ S₀, (S₁.filter fun x => proj x = a).card ≤ p ^ m := by
    intro a ha
    have ha_dist : ∀ i j : Fin k, i ≠ j → (a i : ℕ) % p ≠ (a j : ℕ) % p :=
      (mem_filter.mp ha).2.1
    -- Choose a subset Ifree ⊆ Fin k of size m containing any i with (a i : ℕ) % p = 0
    have hex_free : ∃ Ifree : Finset (Fin k), Ifree.card = m ∧
        ∀ i : Fin k, (a i : ℕ) % p = 0 → i ∈ Ifree := by
      let Z := (Finset.univ : Finset (Fin k)).filter fun i => (a i : ℕ) % p = 0
      have hZ_le : Z.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj => ?_
        by_contra hij
        exact ha_dist i j hij ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      obtain ⟨U, hZU, hUcard⟩ := Finset.exists_superset_card_eq (s := Z) (n := m)
        (by omega) (by simp; omega)
      exact ⟨U, hUcard, fun i hi => hZU (mem_filter.mpr ⟨mem_univ i, hi⟩)⟩
    obtain ⟨Ifree, hIfree_card, hIfree_zero⟩ := hex_free
    let Isolve : Finset (Fin k) := Finset.univ \ Ifree
    have hIsolve_card : Isolve.card = k - m := by
      rw [card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, hIfree_card]
    -- Map each x in the fiber to the restriction of (x i / p^m) to Ifree
    let ψ : (Fin k → Fin (p ^ (m + 1))) → (Ifree → Fin p) := fun x i =>
      ⟨(x i.1 : ℕ) / p ^ m, by
        have hx : (x i.1 : ℕ) < p ^ m * p := by simpa [pow_succ] using (x i.1).2
        exact Nat.div_lt_of_lt_mul (mul_comm (p ^ m) p ▸ hx)⟩
    have hψ_inj : Set.InjOn ψ (S₁.filter fun x => proj x = a) := by
      intro x hx y hy hxy
      have hx1 : x ∈ S₁ := (mem_filter.mp hx).1
      have hy1 : y ∈ S₁ := (mem_filter.mp hy).1
      have hpx : proj x = a := (mem_filter.mp hx).2
      have hpy : proj y = a := (mem_filter.mp hy).2
      let tx : Fin k → ℕ := fun i => (x i : ℕ) / p ^ m
      let ty : Fin k → ℕ := fun i => (y i : ℕ) / p ^ m
      have htx_lt : ∀ i, tx i < p := fun i => by
        have h1 : (x i : ℕ) < p ^ m * p := by simpa [pow_succ] using (x i).2
        exact Nat.div_lt_of_lt_mul (mul_comm (p ^ m) p ▸ h1)
      have hty_lt : ∀ i, ty i < p := fun i => by
        have h1 : (y i : ℕ) < p ^ m * p := by simpa [pow_succ] using (y i).2
        exact Nat.div_lt_of_lt_mul (mul_comm (p ^ m) p ▸ h1)
      have hx_eq : ∀ i, ((x i : ℕ) : ℤ) = ((a i : ℕ) : ℤ) + (p : ℤ) ^ m * (tx i : ℤ) := by
        intro i
        have hmod : (x i : ℕ) % p ^ m = (a i : ℕ) := congrArg (fun f => (f i : ℕ)) hpx
        have hdm := Nat.div_add_mod (x i : ℕ) (p ^ m)
        rw [hmod] at hdm
        have : ((p ^ m : ℕ) : ℤ) * (tx i : ℕ) + ((a i : ℕ) : ℤ) = ((x i : ℕ) : ℤ) := by
          exact_mod_cast hdm
        push_cast at this
        linarith
      have hy_eq : ∀ i, ((y i : ℕ) : ℤ) = ((a i : ℕ) : ℤ) + (p : ℤ) ^ m * (ty i : ℤ) := by
        intro i
        have hmod : (y i : ℕ) % p ^ m = (a i : ℕ) := congrArg (fun f => (f i : ℕ)) hpy
        have hdm := Nat.div_add_mod (y i : ℕ) (p ^ m)
        rw [hmod] at hdm
        have : ((p ^ m : ℕ) : ℤ) * (ty i : ℕ) + ((a i : ℕ) : ℤ) = ((y i : ℕ) : ℤ) := by
          exact_mod_cast hdm
        push_cast at this
        linarith
      have hfree_eq : ∀ i ∈ Ifree, tx i = ty i := by
        intro i hi
        have := congrArg (fun f : Ifree → Fin p => (f ⟨i, hi⟩).1) hxy
        exact this
      -- Linear system mod p for d_i := (tx i - ty i : ZMod p)
      let d : Fin k → ZMod p := fun i => (tx i : ZMod p) - (ty i : ZMod p)
      have hd_free : ∀ i ∈ Ifree, d i = 0 := fun i hi => by
        simp [d, hfree_eq i hi]
      have hlin : ∀ r : Fin (k - m),
          ∑ i ∈ Isolve, ((a i : ℕ) : ZMod p) ^ (m + r.1) * d i = 0 := by
        intro r
        let j : Fin k := ⟨m + r.1, by omega⟩
        have hmin : min (j.1 + 1) (m + 1) = m + 1 := by dsimp [j]; omega
        have hx_c := (mem_filter.mp hx1).2.2 j
        have hy_c := (mem_filter.mp hy1).2.2 j
        rw [hmin] at hx_c hy_c
        have hdiff_c : ((p : ℤ) ^ (m + 1)) ∣
            ∑ i : Fin k, (((x i : ℕ) : ℤ) ^ (j.1 + 1) - ((y i : ℕ) : ℤ) ^ (j.1 + 1)) := by
          rw [sum_sub_distrib]
          have hsub := dvd_sub hx_c hy_c
          have heq : (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j -
              ((∑ i : Fin k, ((y i : ℕ) : ℤ) ^ (j.1 + 1)) - c j) =
              (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) -
              (∑ i : Fin k, ((y i : ℕ) : ℤ) ^ (j.1 + 1)) := by ring
          rwa [heq] at hsub
        have hterm_mod : ∀ i : Fin k, ((p : ℤ) ^ (m + 1)) ∣
            (((x i : ℕ) : ℤ) ^ (j.1 + 1) - ((y i : ℕ) : ℤ) ^ (j.1 + 1)) -
            ((p : ℤ) ^ m) * ((j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((tx i : ℤ) - (ty i : ℤ))) := by
          intro i
          have hbin : ∀ u : ℤ, ((p : ℤ) ^ (m + 1)) ∣
              (((a i : ℕ) : ℤ) + (p : ℤ) ^ m * u) ^ (j.1 + 1) -
              (((a i : ℕ) : ℤ) ^ (j.1 + 1) + (j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((p : ℤ) ^ m * u)) := by
            intro u
            rw [add_pow]
            have h01 : (∑ t ∈ range (j.1 + 1 + 1),
                  ((a i : ℕ) : ℤ) ^ t * ((p : ℤ) ^ m * u) ^ (j.1 + 1 - t) * ((j.1 + 1).choose t : ℤ)) -
                (((a i : ℕ) : ℤ) ^ (j.1 + 1) + (j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((p : ℤ) ^ m * u)) =
                ∑ t ∈ range j.1,
                  ((a i : ℕ) : ℤ) ^ t * ((p : ℤ) ^ m * u) ^ (j.1 + 1 - t) * ((j.1 + 1).choose t : ℤ) := by
              rw [sum_range_succ, sum_range_succ]
              simp
              ring
            rw [h01]
            refine dvd_sum fun t ht => ?_
            have htlt : t < j.1 := mem_range.mp ht
            have hexp : m + 1 ≤ m * (j.1 + 1 - t) := by
              have h2 : 2 ≤ j.1 + 1 - t := by omega
              nlinarith
            have hd1 : ((p : ℤ) ^ (m + 1)) ∣ ((p : ℤ) ^ m) ^ (j.1 + 1 - t) := by
              rw [← pow_mul]
              exact pow_dvd_pow (p : ℤ) hexp
            rw [mul_pow]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd1 _) _) _
          rw [hx_eq i, hy_eq i]
          have hsub := dvd_sub (hbin (tx i : ℤ)) (hbin (ty i : ℤ))
          have heq : (((a i : ℕ) : ℤ) + (p : ℤ) ^ m * (tx i : ℤ)) ^ (j.1 + 1) -
              (((a i : ℕ) : ℤ) ^ (j.1 + 1) + (j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((p : ℤ) ^ m * (tx i : ℤ))) -
              ((((a i : ℕ) : ℤ) + (p : ℤ) ^ m * (ty i : ℤ)) ^ (j.1 + 1) -
              (((a i : ℕ) : ℤ) ^ (j.1 + 1) + (j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((p : ℤ) ^ m * (ty i : ℤ)))) =
              (((a i : ℕ) : ℤ) + (p : ℤ) ^ m * (tx i : ℤ)) ^ (j.1 + 1) -
              (((a i : ℕ) : ℤ) + (p : ℤ) ^ m * (ty i : ℤ)) ^ (j.1 + 1) -
              ((p : ℤ) ^ m) * ((j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((tx i : ℤ) - (ty i : ℤ))) := by ring
          rwa [heq] at hsub
        have hlinZ : ((p : ℤ) ^ (m + 1)) ∣
            ((p : ℤ) ^ m) * ∑ i : Fin k, ((j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((tx i : ℤ) - (ty i : ℤ))) := by
          rw [mul_sum]
          have h1 := dvd_sub hdiff_c (Finset.dvd_sum (s := Finset.univ) fun i _ => hterm_mod i)
          rw [← sum_sub_distrib] at h1
          have heq : ∑ i : Fin k,
              ((((x i : ℕ) : ℤ) ^ (j.1 + 1) - ((y i : ℕ) : ℤ) ^ (j.1 + 1)) -
              ((((x i : ℕ) : ℤ) ^ (j.1 + 1) - ((y i : ℕ) : ℤ) ^ (j.1 + 1)) -
                ((p : ℤ) ^ m) * ((j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((tx i : ℤ) - (ty i : ℤ))))) =
              ∑ i : Fin k, ((p : ℤ) ^ m) * ((j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((tx i : ℤ) - (ty i : ℤ))) :=
            sum_congr rfl fun i _ => by ring
          rwa [heq] at h1
        have hp_dvd : (p : ℤ) ∣ ∑ i : Fin k, ((j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((tx i : ℤ) - (ty i : ℤ))) := by
          rw [pow_succ] at hlinZ
          exact (mul_dvd_mul_iff_left (pow_ne_zero m (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hlinZ
        have hmod0 : ((∑ i : Fin k, ((j.1 + 1 : ℤ) * ((a i : ℕ) : ℤ) ^ j.1 * ((tx i : ℤ) - (ty i : ℤ))) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
        push_cast at hmod0
        have hj_ne : (((j.1 + 1 : ℕ) : ZMod p)) ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff (j.1 + 1) p).mp h0
          have hle := Nat.le_of_dvd (by omega) hdvd
          have : j.1 < k := j.2
          omega
        have hsum_all : ∑ i : Fin k, ((a i : ℕ) : ZMod p) ^ j.1 * d i = 0 := by
          have hfac : (((j.1 + 1 : ℕ) : ZMod p)) * ∑ i : Fin k, ((a i : ℕ) : ZMod p) ^ j.1 * d i = 0 := by
            rw [mul_sum]
            simpa [d, mul_assoc] using hmod0
          exact (mul_eq_zero.mp hfac).resolve_left hj_ne
        have hsplit : ∑ i : Fin k, ((a i : ℕ) : ZMod p) ^ j.1 * d i =
            (∑ i ∈ Isolve, ((a i : ℕ) : ZMod p) ^ j.1 * d i) +
            (∑ i ∈ Ifree, ((a i : ℕ) : ZMod p) ^ j.1 * d i) := by
          rw [← sum_union (disjoint_sdiff_self_left : Disjoint Isolve Ifree)]
          congr 1
          ext i; simp
        have hfree0 : ∑ i ∈ Ifree, ((a i : ℕ) : ZMod p) ^ j.1 * d i = 0 :=
          sum_eq_zero fun i hi => by rw [hd_free i hi, mul_zero]
        rw [hsplit, hfree0, add_zero] at hsum_all
        simpa [j] using hsum_all
      -- Use Vandermonde nonsingularity on Isolve to conclude d i = 0 for all i ∈ Isolve
      let e : Fin (k - m) ≃ Isolve := (Fintype.equivFinOfCardEq (by simp [hIsolve_card])).symm
      let v : Fin (k - m) → ZMod p := fun s => ((a (e s).1 : ℕ) : ZMod p)
      let w : Fin (k - m) → ZMod p := fun s => (v s) ^ m * d (e s).1
      have hv_inj : Function.Injective v := by
        intro s₁ s₂ hs
        by_contra hne
        have hne' : (e s₁).1 ≠ (e s₂).1 := fun h => hne (e.injective (Subtype.ext h))
        have hmod : (a (e s₁).1 : ℕ) % p = (a (e s₂).1 : ℕ) % p := by
          have := congrArg ZMod.val hs
          simpa [v, ZMod.val_natCast] using this
        exact ha_dist _ _ hne' hmod
      have hv_ne0 : ∀ s : Fin (k - m), v s ≠ 0 := by
        intro s h0
        have hmod0 : (a (e s).1 : ℕ) % p = 0 := by
          have := congrArg ZMod.val h0
          simpa [v, ZMod.val_natCast] using this
        have hmem_free : (e s).1 ∈ Ifree := hIfree_zero _ hmod0
        exact (mem_sdiff.mp (e s).2).2 hmem_free
      have hVmul : (Matrix.vandermonde v).transpose *ᵥ w = 0 := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
          Pi.zero_apply]
        have hreidx : ∑ s : Fin (k - m), v s ^ (r : ℕ) * w s =
            ∑ i ∈ Isolve, ((a i : ℕ) : ZMod p) ^ (m + r.1) * d i := by
          calc ∑ s : Fin (k - m), v s ^ (r : ℕ) * w s
              = ∑ s : Fin (k - m), ((a (e s).1 : ℕ) : ZMod p) ^ (m + r.1) * d (e s).1 :=
                sum_congr rfl fun s _ => by dsimp only [v, w]; rw [pow_add]; ring
            _ = ∑ x : Isolve, ((a x.1 : ℕ) : ZMod p) ^ (m + r.1) * d x.1 :=
                e.sum_comp (fun x : Isolve => ((a x.1 : ℕ) : ZMod p) ^ (m + r.1) * d x.1)
            _ = ∑ i ∈ Isolve, ((a i : ℕ) : ZMod p) ^ (m + r.1) * d i :=
                Finset.sum_coe_sort Isolve (fun i => ((a i : ℕ) : ZMod p) ^ (m + r.1) * d i)
        rw [hreidx]
        exact hlin r
      have hdet_ne : (Matrix.vandermonde v).transpose.det ≠ 0 := by
        rw [Matrix.det_transpose]
        exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
      have hw0 : w = 0 := by
        have hunit : IsUnit (Matrix.vandermonde v).transpose.det := isUnit_iff_ne_zero.mpr hdet_ne
        have := congrArg ((Matrix.vandermonde v).transpose⁻¹ *ᵥ ·) hVmul
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      have hd_all : ∀ i : Fin k, d i = 0 := by
        intro i
        by_cases hi : i ∈ Ifree
        · exact hd_free i hi
        · have hi' : i ∈ Isolve := mem_sdiff.mpr ⟨mem_univ i, hi⟩
          let s := e.symm ⟨i, hi'⟩
          have hes : (e s).1 = i := by simp [s]
          have hws : w s = 0 := congrFun hw0 s
          dsimp only [w] at hws
          have hds := (mul_eq_zero.mp hws).resolve_left (pow_ne_zero m (hv_ne0 s))
          rwa [hes] at hds
      ext i
      have htxy : tx i = ty i := by
        have hdi : (tx i : ZMod p) = (ty i : ZMod p) := sub_eq_zero.mp (hd_all i)
        have hval := congrArg ZMod.val hdi
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (htx_lt i),
          Nat.mod_eq_of_lt (hty_lt i)] at hval
        exact hval
      have hxZ := hx_eq i
      have hyZ := hy_eq i
      rw [htxy] at hxZ
      have : ((x i : ℕ) : ℤ) = ((y i : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    calc (S₁.filter fun x => proj x = a).card
        = ((S₁.filter fun x => proj x = a).image ψ).card :=
          (card_image_of_injOn hψ_inj).symm
      _ ≤ (Finset.univ : Finset (Ifree → Fin p)).card := card_le_card (subset_univ _)
      _ = p ^ m := by simp [hIfree_card]
  calc S₁.card = ∑ a ∈ S₀, (S₁.filter fun x => proj x = a).card := by
        rw [Finset.card_eq_sum_card_fiberwise hproj_mem]
    _ ≤ ∑ _a ∈ S₀, p ^ m := sum_le_sum hfiber
    _ = p ^ m * S₀.card := by simp [mul_comm]

/-- Full Hensel-Vandermonde congruence counting lemma mod `(p, p^2, ..., p^k)`. -/
theorem hensel_vandermonde_card_le {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hkp : k < p)
    (c : Fin k → ℤ) :
    ((Finset.univ : Finset (Fin k → Fin (p ^ k))).filter fun x =>
      (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
      (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
        (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).card
    ≤ k.factorial * p ^ (k * (k - 1) / 2) := by
  have haux : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ((Finset.univ : Finset (Fin k → Fin (p ^ m))).filter fun x =>
        (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
        (∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) m) ∣
          (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).card
      ≤ k.factorial * p ^ (m * (m - 1) / 2) := by
    intro m hm hmk
    induction m, hm using Nat.le_induction with
    | base =>
      let e : (Fin k → Fin (p ^ 1)) ≃ (Fin k → Fin p) :=
        Equiv.piCongrRight fun _ => finCongr (pow_one p)
      have hcard_eq :
          ((Finset.univ : Finset (Fin k → Fin (p ^ 1))).filter fun (x : Fin k → Fin (p ^ 1)) =>
            (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
            (∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) 1) ∣
              (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).card =
          ((Finset.univ : Finset (Fin k → Fin p)).filter fun (x : Fin k → Fin p) =>
            Function.Injective x ∧
            (∀ j : Fin k, (p : ℤ) ∣
              (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).card := by
        refine Finset.card_nbij' (fun x => e x) (fun x => e.symm x) ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hdist, hcong⟩ := (mem_filter.mp hx).2
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · intro i j hij
            by_contra hne
            have h1 := hdist i j hne
            have h2 : (x i : ℕ) = (x j : ℕ) := by simpa [e] using congrArg Fin.val hij
            exact h1 (by rw [h2])
          · intro j
            have h1 := hcong j
            have hmin : min (j.1 + 1) 1 = 1 := by omega
            rw [hmin, pow_one] at h1
            simpa [e] using h1
        · intro x hx
          obtain ⟨hinj, hcong⟩ := (mem_filter.mp hx).2
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · intro i j hij
            have h1 : (x i : ℕ) % p = (x i : ℕ) := Nat.mod_eq_of_lt (x i).2
            have h2 : (x j : ℕ) % p = (x j : ℕ) := Nat.mod_eq_of_lt (x j).2
            simpa [e, h1, h2] using fun h => hij (hinj (Fin.ext h))
          · intro j
            have hmin : min (j.1 + 1) 1 = 1 := by omega
            rw [hmin, pow_one]
            simpa [e] using hcong j
        · intro x _; exact e.symm_apply_apply x
        · intro x _; exact e.apply_symm_apply x
      rw [hcard_eq]
      simpa using hensel_base_card_le hp hkp c
    | succ m hm ih =>
      have hstep := hensel_step_card_le hm (by omega) hp hkp c
      have hih := ih (by omega)
      have hexp : m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
        have hsum : 2 * m + m * (m - 1) = (m + 1) * m := by
          cases m with
          | zero => omega
          | succ t => simp; ring
        have h1 : (2 * m + m * (m - 1)) / 2 = m + m * (m - 1) / 2 := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide)]
        rw [← h1, hsum]
      calc _ ≤ p ^ m * ((Finset.univ : Finset (Fin k → Fin (p ^ m))).filter fun x =>
            (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
            (∀ j : Fin k, ((p : ℤ) ^ min (j.1 + 1) m) ∣
              (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).card := hstep
        _ ≤ p ^ m * (k.factorial * p ^ (m * (m - 1) / 2)) := Nat.mul_le_mul_left _ hih
        _ = k.factorial * (p ^ m * p ^ (m * (m - 1) / 2)) := by ring
        _ = k.factorial * p ^ (m + m * (m - 1) / 2) := by rw [← pow_add]
        _ = k.factorial * p ^ ((m + 1) * (m + 1 - 1) / 2) := by rw [hexp, Nat.add_sub_cancel]
  have hfinal := haux k hk le_rfl
  convert hfinal using 2
  ext x
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  have hmin : min (j.1 + 1) k = j.1 + 1 := Nat.min_eq_left j.2
  rw [hmin]

/-- Version on a box `Fin P` with `P ≤ p ^ k`. -/
theorem hensel_vandermonde_box_card_le {k p P : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hkp : k < p)
    (hP : P ≤ p ^ k) (c : Fin k → ℤ) :
    ((Finset.univ : Finset (Fin k → Fin P)).filter fun x =>
      (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
      (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
        (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).card
    ≤ k.factorial * p ^ (k * (k - 1) / 2) := by
  let emb : (Fin k → Fin P) → (Fin k → Fin (p ^ k)) :=
    fun x i => ⟨(x i : ℕ), lt_of_lt_of_le (x i).2 hP⟩
  have hemb_inj : Function.Injective emb := fun x y hxy => by
    ext i
    exact congrArg (fun f => (f i : ℕ)) hxy
  have hsub :
      (((Finset.univ : Finset (Fin k → Fin P)).filter fun x =>
        (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
        (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
          (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).image emb) ⊆
      ((Finset.univ : Finset (Fin k → Fin (p ^ k))).filter fun x =>
        (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
        (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
          (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simpa [emb] using hx
  calc _ = (((Finset.univ : Finset (Fin k → Fin P)).filter fun x =>
          (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
          (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
            (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)).image emb).card :=
        (card_image_of_injective _ hemb_inj).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ k.factorial * p ^ (k * (k - 1) / 2) := hensel_vandermonde_card_le hk hp hkp c

end OMA.Erdos377M1


/-
Vinogradov's Mean Value Theorem via discrete orthogonality and elementary p-adic recursion.
-/

namespace OMA.Erdos377M2

open Finset Real Complex
open scoped BigOperators

noncomputable section

/-- Additive character `e(x) = exp(2π i x)`. -/
def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  simp only [e, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma e_sub (x y : ℝ) : e (x - y) = e x * (e y)⁻¹ := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma e_star (x : ℝ) : star (e x) = e (-x) := by
  simp only [e, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  dsimp only [e]
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑x = ↑(2 * Real.pi * x) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_int (m : ℤ) : e (m : ℝ) = 1 := by
  dsimp only [e]
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(m : ℝ) = ↑m * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_pow_nat (x : ℝ) (n : ℕ) : e x ^ n = e (n * x) := by
  dsimp only [e]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

lemma e_eq_one_iff_exists_int (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = k := by
  dsimp only [e]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (x : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi
      simpa [mul_comm, mul_left_comm, mul_assoc] using hk
    exact Complex.ofReal_injective (by simpa using h1)
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

/-- 1D discrete orthogonality over `Fin M`. -/
lemma sum_e_div_eq_ite {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    (∑ a : Fin M, e ((((a : ℕ) : ℝ) * (m : ℝ)) / (M : ℝ))) =
      if (M : ℤ) ∣ m then (M : ℂ) else 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ω : ℂ := e ((m : ℝ) / (M : ℝ))
  have hterm : ∀ a : Fin M, e ((((a : ℕ) : ℝ) * (m : ℝ)) / (M : ℝ)) = ω ^ (a : ℕ) := fun a => by
    dsimp only [ω]
    rw [e_pow_nat]
    congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun a => ω ^ a)]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have hdiv : (((M : ℤ) * k : ℤ) : ℝ) / (M : ℝ) = (k : ℝ) := by
        push_cast; field_simp [hM0]
      rw [hdiv, e_int]
    simp [hω1]
  · have hωne : ω ≠ 1 := by
      intro h1
      rw [e_eq_one_iff_exists_int] at h1
      obtain ⟨k, hk⟩ := h1
      have hmk : (m : ℝ) = (M : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hM0).mp hk
        linarith
      have hmkZ : m = (M : ℤ) * k := by exact_mod_cast hmk
      exact hd ⟨k, hmkZ⟩
    have hωM : ω ^ M = 1 := by
      dsimp only [ω]
      rw [e_pow_nat]
      have hmul : (M : ℝ) * ((m : ℝ) / (M : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hM0
      rw [hmul, e_int]
    have hgeom : (ω - 1) * ∑ a ∈ range M, ω ^ a = ω ^ M - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hωM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hωne)

/-- Multi-dimensional discrete orthogonality over `∀ j : Fin k, Fin (M j)`. -/
lemma sum_prod_e_div_eq_ite {k : ℕ} (M : Fin k → ℕ) (hM : ∀ j, 1 ≤ M j) (m : Fin k → ℤ) :
    (∑ a : ∀ j : Fin k, Fin (M j),
        ∏ j : Fin k, e ((((a j : ℕ) : ℝ) * (m j : ℝ)) / (M j : ℝ))) =
      if ∀ j : Fin k, (M j : ℤ) ∣ m j then (∏ j : Fin k, (M j : ℂ)) else 0 := by
  classical
  rw [← Fintype.prod_sum (fun j (a : Fin (M j)) => e ((((a : ℕ) : ℝ) * (m j : ℝ)) / (M j : ℝ)))]
  simp_rw [sum_e_div_eq_ite (hM _)]
  split_ifs with hall
  · refine prod_congr rfl fun j _ => ?_
    simp [hall j]
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    exact prod_eq_zero (mem_univ j₀) (by simp [hj₀])

/-- Discrete Weyl character `x ↦ ∏ j, e(a_j * x^{j+1} / M_j)`. -/
def weylChar (k : ℕ) (M : Fin k → ℕ) (a : ∀ j : Fin k, Fin (M j)) (x : ℤ) : ℂ :=
  ∏ j : Fin k, e ((((a j : ℕ) : ℝ) * ((x ^ (j.1 + 1) : ℤ) : ℝ)) / (M j : ℝ))

lemma norm_weylChar (k : ℕ) (M : Fin k → ℕ) (a : ∀ j : Fin k, Fin (M j)) (x : ℤ) :
    ‖weylChar k M a x‖ = 1 := by
  simp [weylChar, norm_e]

/-- Generalized Parseval identity for a finite set `A` of `s`-tuples of integers. -/
lemma parseval_tuples {s k : ℕ} (M : Fin k → ℕ) (hM : ∀ j, 1 ≤ M j)
    (A : Finset (Fin s → ℤ))
    (hfit : ∀ x ∈ A, ∀ y ∈ A, ∀ j : Fin k,
      |(∑ i : Fin s, (x i) ^ (j.1 + 1)) - (∑ i : Fin s, (y i) ^ (j.1 + 1))| < (M j : ℤ)) :
    (∏ j : Fin k, (M j : ℝ)) *
      (((A ×ˢ A).filter fun xy =>
        ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)).card : ℝ) =
      ∑ a : ∀ j : Fin k, Fin (M j),
        ‖∑ x ∈ A, ∏ i : Fin s, weylChar k M a (x i)‖ ^ 2 := by
  classical
  have hC : ((∏ j : Fin k, (M j : ℝ)) *
      (((A ×ˢ A).filter fun xy =>
        ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)).card : ℝ) : ℂ) =
      ∑ a : ∀ j : Fin k, Fin (M j),
        ((‖∑ x ∈ A, ∏ i : Fin s, weylChar k M a (x i)‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm_sq]
    have hexpand : ∀ a : ∀ j : Fin k, Fin (M j),
        (∑ x ∈ A, ∏ i : Fin s, weylChar k M a (x i)) *
        star (∑ y ∈ A, ∏ i : Fin s, weylChar k M a (y i)) =
        ∑ xy ∈ A ×ˢ A, ∏ j : Fin k,
          e ((((a j : ℕ) : ℝ) * (((∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) -
            (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) : ℤ) : ℝ)) / (M j : ℝ)) := by
      intro a
      rw [star_sum, sum_mul_sum, ← Finset.sum_product']
      refine sum_congr rfl fun xy _ => ?_
      have hprod1 : ∏ i : Fin s, weylChar k M a (xy.1 i) =
          ∏ j : Fin k, e ((((a j : ℕ) : ℝ) * ((∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) : ℤ) : ℝ)) / (M j : ℝ)) := by
        dsimp only [weylChar]
        rw [Finset.prod_comm]
        refine prod_congr rfl fun j _ => ?_
        have hsum_e : ∀ (S : Finset (Fin s)) (f : Fin s → ℝ),
            ∏ i ∈ S, e (f i) = e (∑ i ∈ S, f i) := fun S f => by
          induction S using Finset.induction_on with
          | empty => simp [e_zero]
          | @insert u T hu ih => rw [prod_insert hu, sum_insert hu, ih, e_add]
        rw [hsum_e]
        congr 1
        push_cast
        rw [Finset.mul_sum, Finset.sum_div]
      have hprod2 : star (∏ i : Fin s, weylChar k M a (xy.2 i)) =
          ∏ j : Fin k, e (-((((a j : ℕ) : ℝ) * ((∑ i : Fin s, (xy.2 i) ^ (j.1 + 1) : ℤ) : ℝ)) / (M j : ℝ))) := by
        have hprod1' : ∏ i : Fin s, weylChar k M a (xy.2 i) =
            ∏ j : Fin k, e ((((a j : ℕ) : ℝ) * ((∑ i : Fin s, (xy.2 i) ^ (j.1 + 1) : ℤ) : ℝ)) / (M j : ℝ)) := by
          dsimp only [weylChar]
          rw [Finset.prod_comm]
          refine prod_congr rfl fun j _ => ?_
          have hsum_e : ∀ (S : Finset (Fin s)) (f : Fin s → ℝ),
              ∏ i ∈ S, e (f i) = e (∑ i ∈ S, f i) := fun S f => by
            induction S using Finset.induction_on with
            | empty => simp [e_zero]
            | @insert u T hu ih => rw [prod_insert hu, sum_insert hu, ih, e_add]
          rw [hsum_e]
          congr 1
          push_cast
          rw [Finset.mul_sum, Finset.sum_div]
        rw [hprod1', star_prod]
        refine prod_congr rfl fun j _ => e_star _
      rw [hprod1, hprod2, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [← e_add]
      congr 1
      push_cast; ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    simp_rw [sum_prod_e_div_eq_ite M hM]
    have hiff : ∀ xy ∈ A ×ˢ A,
        (∀ j : Fin k, (M j : ℤ) ∣ (∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) - (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1))) ↔
        (∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) := by
      intro xy hxy
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      refine forall_congr' fun j => ⟨fun hd => ?_, fun heq => by rw [heq, sub_self]; exact dvd_zero _⟩
      have hlt := hfit xy.1 hx xy.2 hy j
      have h0 : (∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) - (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) = 0 :=
        Int.eq_zero_of_abs_lt_dvd hd hlt
      exact sub_eq_zero.mp h0
    have hsum_eq : ∑ xy ∈ A ×ˢ A, (if ∀ j : Fin k, (M j : ℤ) ∣
          (∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) - (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1))
          then (∏ j : Fin k, (M j : ℂ)) else 0) =
        ∑ xy ∈ A ×ˢ A, (if ∀ j : Fin k,
          ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)
          then (∏ j : Fin k, (M j : ℂ)) else 0) :=
      sum_congr rfl fun xy hxy => by simp [hiff xy hxy]
    rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    push_cast; rfl
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hC)

/-- Vinogradov's mean value `J(s, k, P)`: number of `2s`-tuples in `[0, P)` with matching
    power sums of degrees `1, ..., k`. -/
def J (s k P : ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).filter fun xy =>
    ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i : ℕ) : ℤ) ^ (j.1 + 1) =
      ∑ i : Fin s, ((xy.2 i : ℕ) : ℤ) ^ (j.1 + 1)).card

lemma J_triv (s k P : ℕ) : J s k P ≤ P ^ (2 * s) := by
  calc J s k P ≤ (Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).card :=
        card_le_card (filter_subset _ _)
    _ = P ^ s * P ^ s := by simp [Fintype.card_prod]
    _ = P ^ (2 * s) := by rw [← pow_add, two_mul]

lemma J_mono {s k P Q : ℕ} (hPQ : P ≤ Q) : J s k P ≤ J s k Q := by
  let emb : ((Fin s → Fin P) × (Fin s → Fin P)) → ((Fin s → Fin Q) × (Fin s → Fin Q)) :=
    fun xy => (fun i => ⟨(xy.1 i : ℕ), lt_of_lt_of_le (xy.1 i).2 hPQ⟩,
               fun i => ⟨(xy.2 i : ℕ), lt_of_lt_of_le (xy.2 i).2 hPQ⟩)
  have hemb_inj : Function.Injective emb := fun a b hab => by
    ext i
    · exact congrArg (fun p => (p.1 i : ℕ)) hab
    · exact congrArg (fun p => (p.2 i : ℕ)) hab
  calc J s k P = ((((Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).filter fun xy =>
          ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i : ℕ) : ℤ) ^ (j.1 + 1) =
            ∑ i : Fin s, ((xy.2 i : ℕ) : ℤ) ^ (j.1 + 1)).image emb).card) :=
        (card_image_of_injective _ hemb_inj).symm
    _ ≤ J s k Q := card_le_card fun z hz => by
        obtain ⟨xy, hxy, rfl⟩ := mem_image.mp hz
        simpa [emb] using hxy

/-- Shift invariance of power sums of degrees `1, ..., k`. -/
lemma power_sums_shift_iff {s k : ℕ} (x y : Fin s → ℤ) (c : ℤ) :
    (∀ j : Fin k, ∑ i : Fin s, (x i + c) ^ (j.1 + 1) = ∑ i : Fin s, (y i + c) ^ (j.1 + 1)) ↔
    (∀ j : Fin k, ∑ i : Fin s, (x i) ^ (j.1 + 1) = ∑ i : Fin s, (y i) ^ (j.1 + 1)) := by
  have himp : ∀ (a b : Fin s → ℤ) (d : ℤ),
      (∀ j : Fin k, ∑ i : Fin s, (a i) ^ (j.1 + 1) = ∑ i : Fin s, (b i) ^ (j.1 + 1)) →
      (∀ j : Fin k, ∑ i : Fin s, (a i + d) ^ (j.1 + 1) = ∑ i : Fin s, (b i + d) ^ (j.1 + 1)) := by
    intro a b d h j
    simp_rw [add_pow]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine sum_congr rfl fun r hr => ?_
    have hrle : r ≤ j.1 + 1 := Nat.lt_succ_iff.mp (mem_range.mp hr)
    cases r with
    | zero => simp
    | succ r =>
      have h1 : ∀ u : Fin s → ℤ,
          ∑ i : Fin s, (u i) ^ (r + 1) * d ^ (j.1 + 1 - (r + 1)) * ((j.1 + 1).choose (r + 1) : ℤ) =
          (∑ i : Fin s, (u i) ^ (r + 1)) * (d ^ (j.1 + 1 - (r + 1)) * ((j.1 + 1).choose (r + 1) : ℤ)) :=
        fun u => by rw [Finset.sum_mul]; refine sum_congr rfl fun _ _ => by ring
      rw [h1 a, h1 b, h ⟨r, by omega⟩]
  refine ⟨fun h => ?_, himp x y c⟩
  have := himp (fun i => x i + c) (fun i => y i + c) (-c) h
  simpa [add_neg_cancel_right] using this

/-- Shifted-box Hensel counting lemma: for `P ≤ p^k`, `r < p`, and fixed `c : Fin k → ℤ`,
    the number of `y : Fin k → Fin P` pairwise distinct mod `p` with
    `p^{j+1} ∣ ∑ (y_i - r)^{j+1} - c j` for all `j < k` is at most `k! * p^{k(k-1)/2}`. -/
lemma hensel_shifted_box_card_le {k p P r : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hkp : k < p)
    (hP : P ≤ p ^ k) (hr : r < p) (c : Fin k → ℤ) :
    ((Finset.univ : Finset (Fin k → Fin P)).filter fun y =>
      (∀ i j : Fin k, i ≠ j → (y i : ℕ) % p ≠ (y j : ℕ) % p) ∧
      (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
        (∑ i : Fin k, (((y i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) - c j)).card
    ≤ k.factorial * p ^ (k * (k - 1) / 2) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hr_le : r ≤ p ^ k := le_trans hr.le (Nat.le_self_pow (by omega) p)
  let emb : (Fin k → Fin P) → (Fin k → Fin (p ^ k)) :=
    fun y i => ⟨((y i : ℕ) + (p ^ k - r)) % p ^ k, Nat.mod_lt _ hpk_pos⟩
  have hemb_inj : Function.Injective emb := by
    intro y₁ y₂ h
    ext i
    have h1 : ((y₁ i : ℕ) + (p ^ k - r)) % p ^ k = ((y₂ i : ℕ) + (p ^ k - r)) % p ^ k :=
      congrArg (fun f => (f i : ℕ)) h
    have hy1 : (y₁ i : ℕ) < p ^ k := lt_of_lt_of_le (y₁ i).2 hP
    have hy2 : (y₂ i : ℕ) < p ^ k := lt_of_lt_of_le (y₂ i).2 hP
    have hmod : ((y₁ i : ℕ) : ZMod (p ^ k)) = ((y₂ i : ℕ) : ZMod (p ^ k)) := by
      have h2 : (((y₁ i : ℕ) + (p ^ k - r) : ℕ) : ZMod (p ^ k)) =
          (((y₂ i : ℕ) + (p ^ k - r) : ℕ) : ZMod (p ^ k)) := by
        rw [ZMod.natCast_eq_natCast_iff']
        exact h1
      push_cast at h2
      exact add_right_cancel h2
    have hval := congrArg ZMod.val hmod
    have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hy2] at hval
    exact hval
  have hsub :
      (((Finset.univ : Finset (Fin k → Fin P)).filter fun y =>
        (∀ i j : Fin k, i ≠ j → (y i : ℕ) % p ≠ (y j : ℕ) % p) ∧
        (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
          (∑ i : Fin k, (((y i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) - c j)).image emb) ⊆
      ((Finset.univ : Finset (Fin k → Fin (p ^ k))).filter fun x =>
        (∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p) ∧
        (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
          (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ (j.1 + 1)) - c j)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨hdist, hcong⟩ := (mem_filter.mp hy).2
    have hpdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro i j hij heq
      dsimp only [emb] at heq
      rw [Nat.mod_mod_of_dvd _ hpdvd, Nat.mod_mod_of_dvd _ hpdvd] at heq
      have h1 : (((y i : ℕ) + (p ^ k - r) : ℕ) : ZMod p) =
          (((y j : ℕ) + (p ^ k - r) : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mpr heq
      push_cast at h1
      have h2 : ((y i : ℕ) : ZMod p) = ((y j : ℕ) : ZMod p) := add_right_cancel h1
      exact hdist i j hij ((ZMod.natCast_eq_natCast_iff' _ _ p).mp h2)
    · intro j
      have hd_base : ∀ i : Fin k,
          ((p : ℤ) ^ k) ∣ ((emb y i : ℕ) : ℤ) - (((y i : ℕ) : ℤ) - (r : ℤ)) := by
        intro i
        dsimp only [emb]
        have hdm := Nat.div_add_mod ((y i : ℕ) + (p ^ k - r)) (p ^ k)
        have hdmZ : (((p ^ k * (((y i : ℕ) + (p ^ k - r)) / p ^ k) +
            ((y i : ℕ) + (p ^ k - r)) % p ^ k : ℕ) : ℤ)) =
            (((y i : ℕ) + (p ^ k - r) : ℕ) : ℤ) := by exact_mod_cast hdm
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hr_le] at hdmZ
        refine ⟨1 - ((((y i : ℕ) + (p ^ k - r)) / p ^ k : ℕ) : ℤ), ?_⟩
        linarith
      have hdiff : ((p : ℤ) ^ (j.1 + 1)) ∣
          (∑ i : Fin k, ((emb y i : ℕ) : ℤ) ^ (j.1 + 1)) -
          (∑ i : Fin k, (((y i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) := by
        rw [← sum_sub_distrib]
        refine dvd_sum fun i _ => ?_
        exact (pow_dvd_pow (p : ℤ) j.2).trans
          ((hd_base i).trans (sub_dvd_pow_sub_pow _ _ _))
      have hadd := dvd_add hdiff (hcong j)
      have heq : (∑ i : Fin k, ((emb y i : ℕ) : ℤ) ^ (j.1 + 1)) -
          (∑ i : Fin k, (((y i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) +
          ((∑ i : Fin k, (((y i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) - c j) =
          (∑ i : Fin k, ((emb y i : ℕ) : ℤ) ^ (j.1 + 1)) - c j := by ring
      rwa [heq] at hadd
  calc _ = ((((Finset.univ : Finset (Fin k → Fin P)).filter fun y =>
          (∀ i j : Fin k, i ≠ j → (y i : ℕ) % p ≠ (y j : ℕ) % p) ∧
          (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
            (∑ i : Fin k, (((y i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) - c j)).image emb).card) :=
        (card_image_of_injective _ hemb_inj).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ k.factorial * p ^ (k * (k - 1) / 2) := OMA.Erdos377M1.hensel_vandermonde_card_le hk hp hkp c

/-- Number of solutions to `∑ u_i^{j+1} - ∑ v_i^{j+1} = c j` is at most `J s k P`. -/
lemma card_shifted_solutions_le_J {s k P : ℕ} (c : Fin k → ℤ) :
    ((Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).filter fun uv =>
      ∀ j : Fin k, (∑ i : Fin s, ((uv.1 i : ℕ) : ℤ) ^ (j.1 + 1)) -
        (∑ i : Fin s, ((uv.2 i : ℕ) : ℤ) ^ (j.1 + 1)) = c j).card ≤ J s k P := by
  classical
  let M : Fin k → ℕ := fun j => 2 * s * P ^ (j.1 + 1) + (Int.natAbs (c j)) + 2
  have hM : ∀ j, 1 ≤ M j := fun j => by dsimp [M]; omega
  let S : Finset (Fin s → ℤ) :=
    (Finset.univ : Finset (Fin s → Fin P)).image fun x i => ((x i : ℕ) : ℤ)
  have hS_inj : Function.Injective (fun (x : Fin s → Fin P) (i : Fin s) => ((x i : ℕ) : ℤ)) := by
    intro x y h
    ext i
    have := congrFun h i
    dsimp only at this
    exact_mod_cast this
  have hfit_c : ∀ x ∈ S, ∀ y ∈ S, ∀ j : Fin k,
      |(∑ i : Fin s, (x i) ^ (j.1 + 1)) - (∑ i : Fin s, (y i) ^ (j.1 + 1)) - c j| < (M j : ℤ) := by
    intro x hx y hy j
    obtain ⟨x₀, _, rfl⟩ := mem_image.mp hx
    obtain ⟨y₀, _, rfl⟩ := mem_image.mp hy
    have hbd : ∀ z : Fin s → Fin P,
        |∑ i : Fin s, ((z i : ℕ) : ℤ) ^ (j.1 + 1)| ≤ (s : ℤ) * (P : ℤ) ^ (j.1 + 1) := by
      intro z
      calc |∑ i : Fin s, ((z i : ℕ) : ℤ) ^ (j.1 + 1)|
          ≤ ∑ i : Fin s, |((z i : ℕ) : ℤ) ^ (j.1 + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin s, (P : ℤ) ^ (j.1 + 1) := sum_le_sum fun i _ => by
            rw [abs_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (z i).2.le) _
        _ = (s : ℤ) * (P : ℤ) ^ (j.1 + 1) := by simp
    have h1 := abs_sub (∑ i : Fin s, ((x₀ i : ℕ) : ℤ) ^ (j.1 + 1) -
        ∑ i : Fin s, ((y₀ i : ℕ) : ℤ) ^ (j.1 + 1)) (c j)
    have h2 := abs_sub (∑ i : Fin s, ((x₀ i : ℕ) : ℤ) ^ (j.1 + 1))
        (∑ i : Fin s, ((y₀ i : ℕ) : ℤ) ^ (j.1 + 1))
    have hc_abs : |c j| = (Int.natAbs (c j) : ℤ) := Int.abs_eq_natAbs (c j)
    have h3 : (M j : ℤ) = 2 * (s : ℤ) * (P : ℤ) ^ (j.1 + 1) + (Int.natAbs (c j) : ℤ) + 2 := by
      simp [M]
    linarith [hbd x₀, hbd y₀]
  have hfit0 : ∀ x ∈ S, ∀ y ∈ S, ∀ j : Fin k,
      |(∑ i : Fin s, (x i) ^ (j.1 + 1)) - (∑ i : Fin s, (y i) ^ (j.1 + 1))| < (M j : ℤ) := by
    intro x hx y hy j
    have h1 := hfit_c x hx y hy j
    have hc_abs : |c j| = (Int.natAbs (c j) : ℤ) := Int.abs_eq_natAbs (c j)
    obtain ⟨x₀, _, rfl⟩ := mem_image.mp hx
    obtain ⟨y₀, _, rfl⟩ := mem_image.mp hy
    have hbd : ∀ z : Fin s → Fin P,
        |∑ i : Fin s, ((z i : ℕ) : ℤ) ^ (j.1 + 1)| ≤ (s : ℤ) * (P : ℤ) ^ (j.1 + 1) := by
      intro z
      calc |∑ i : Fin s, ((z i : ℕ) : ℤ) ^ (j.1 + 1)|
          ≤ ∑ i : Fin s, |((z i : ℕ) : ℤ) ^ (j.1 + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin s, (P : ℤ) ^ (j.1 + 1) := sum_le_sum fun i _ => by
            rw [abs_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (z i).2.le) _
        _ = (s : ℤ) * (P : ℤ) ^ (j.1 + 1) := by simp
    have h2 := abs_sub (∑ i : Fin s, ((x₀ i : ℕ) : ℤ) ^ (j.1 + 1))
        (∑ i : Fin s, ((y₀ i : ℕ) : ℤ) ^ (j.1 + 1))
    have h3 : (M j : ℤ) = 2 * (s : ℤ) * (P : ℤ) ^ (j.1 + 1) + (Int.natAbs (c j) : ℤ) + 2 := by
      simp [M]
    linarith [hbd x₀, hbd y₀, Nat.cast_nonneg (α := ℤ) (Int.natAbs (c j))]
  -- Express shifted solution count via discrete orthogonality and take norm
  let N_c : ℕ := ((Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).filter fun uv =>
      ∀ j : Fin k, (∑ i : Fin s, ((uv.1 i : ℕ) : ℤ) ^ (j.1 + 1)) -
        (∑ i : Fin s, ((uv.2 i : ℕ) : ℤ) ^ (j.1 + 1)) = c j).card
  let N_S_c : ℕ := ((S ×ˢ S).filter fun xy =>
      ∀ j : Fin k, (∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) -
        (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) = c j).card
  have hN_eq : N_c = N_S_c := by
    let f : ((Fin s → Fin P) × (Fin s → Fin P)) → ((Fin s → ℤ) × (Fin s → ℤ)) :=
      fun uv => (fun i => ((uv.1 i : ℕ) : ℤ), fun i => ((uv.2 i : ℕ) : ℤ))
    have hf_inj : Function.Injective f := fun a b h =>
      Prod.ext (hS_inj (congrArg Prod.fst h)) (hS_inj (congrArg Prod.snd h))
    have himg : (((Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).filter fun uv =>
        ∀ j : Fin k, (∑ i : Fin s, ((uv.1 i : ℕ) : ℤ) ^ (j.1 + 1)) -
          (∑ i : Fin s, ((uv.2 i : ℕ) : ℤ) ^ (j.1 + 1)) = c j).image f) =
        ((S ×ˢ S).filter fun xy =>
          ∀ j : Fin k, (∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) -
            (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) = c j) := by
      ext ⟨x, y⟩
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, S]
      constructor
      · rintro ⟨uv, huv, hfeq⟩
        have hx : (fun i => ((uv.1 i : ℕ) : ℤ)) = x := congrArg Prod.fst hfeq
        have hy : (fun i => ((uv.2 i : ℕ) : ℤ)) = y := congrArg Prod.snd hfeq
        subst hx; subst hy
        exact ⟨⟨⟨uv.1, rfl⟩, ⟨uv.2, rfl⟩⟩, huv⟩
      · rintro ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, h⟩
        exact ⟨(u, v), h, rfl⟩
    dsimp only [N_c, N_S_c]
    rw [← himg, card_image_of_injective _ hf_inj]
  have hJ_eq : J s k P = ((S ×ˢ S).filter fun xy =>
      ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)).card := by
    let f : ((Fin s → Fin P) × (Fin s → Fin P)) → ((Fin s → ℤ) × (Fin s → ℤ)) :=
      fun uv => (fun i => ((uv.1 i : ℕ) : ℤ), fun i => ((uv.2 i : ℕ) : ℤ))
    have hf_inj : Function.Injective f := fun a b h =>
      Prod.ext (hS_inj (congrArg Prod.fst h)) (hS_inj (congrArg Prod.snd h))
    have himg : (((Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).filter fun uv =>
        ∀ j : Fin k, ∑ i : Fin s, ((uv.1 i : ℕ) : ℤ) ^ (j.1 + 1) =
          ∑ i : Fin s, ((uv.2 i : ℕ) : ℤ) ^ (j.1 + 1)).image f) =
        ((S ×ˢ S).filter fun xy =>
          ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) := by
      ext ⟨x, y⟩
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, S]
      constructor
      · rintro ⟨uv, huv, hfeq⟩
        have hx : (fun i => ((uv.1 i : ℕ) : ℤ)) = x := congrArg Prod.fst hfeq
        have hy : (fun i => ((uv.2 i : ℕ) : ℤ)) = y := congrArg Prod.snd hfeq
        subst hx; subst hy
        exact ⟨⟨⟨uv.1, rfl⟩, ⟨uv.2, rfl⟩⟩, huv⟩
      · rintro ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, h⟩
        exact ⟨(u, v), h, rfl⟩
    rw [J, ← card_image_of_injective _ hf_inj, himg]
  have horth : ((∏ j : Fin k, (M j : ℝ)) * (N_S_c : ℝ) : ℂ) =
      ∑ a : ∀ j : Fin k, Fin (M j),
        ((‖∑ x ∈ S, ∏ i : Fin s, weylChar k M a (x i)‖ ^ 2 : ℝ) : ℂ) *
        ∏ j : Fin k, e (-((((a j : ℕ) : ℝ) * (c j : ℝ)) / (M j : ℝ))) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm_sq]
    have hexp : ∀ a : ∀ j : Fin k, Fin (M j),
        (∑ x ∈ S, ∏ i : Fin s, weylChar k M a (x i)) *
        star (∑ y ∈ S, ∏ i : Fin s, weylChar k M a (y i)) *
        (∏ j : Fin k, e (-((((a j : ℕ) : ℝ) * (c j : ℝ)) / (M j : ℝ)))) =
        ∑ xy ∈ S ×ˢ S, ∏ j : Fin k,
          e ((((a j : ℕ) : ℝ) * (((∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) -
            (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) - c j : ℤ) : ℝ)) / (M j : ℝ)) := by
      intro a
      rw [star_sum, sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
      refine sum_congr rfl fun xy _ => ?_
      have hprod : ∀ z : Fin s → ℤ, ∏ i : Fin s, weylChar k M a (z i) =
          ∏ j : Fin k, e ((((a j : ℕ) : ℝ) * ((∑ i : Fin s, (z i) ^ (j.1 + 1) : ℤ) : ℝ)) / (M j : ℝ)) := by
        intro z
        dsimp only [weylChar]
        rw [Finset.prod_comm]
        refine prod_congr rfl fun j _ => ?_
        have hsum_e : ∀ (T : Finset (Fin s)) (f : Fin s → ℝ), ∏ i ∈ T, e (f i) = e (∑ i ∈ T, f i) := by
          intro T f
          induction T using Finset.induction_on with
          | empty => simp [e_zero]
          | @insert u T' hu ih => rw [prod_insert hu, sum_insert hu, ih, e_add]
        rw [hsum_e]; congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_div]
      rw [hprod xy.1, hprod xy.2, star_prod]
      simp_rw [e_star]
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [← e_add, ← e_add]; congr 1; push_cast; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    simp_rw [sum_prod_e_div_eq_ite M hM]
    have hiff : ∀ xy ∈ S ×ˢ S,
        (∀ j : Fin k, (M j : ℤ) ∣ (∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) -
          (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) - c j) ↔
        (∀ j : Fin k, (∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) -
          (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) = c j) := by
      intro xy hxy
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      refine forall_congr' fun j => ⟨fun hd => ?_, fun heq => by rw [heq, sub_self]; exact dvd_zero _⟩
      exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (hfit_c xy.1 hx xy.2 hy j))
    have hsum_eq : ∑ xy ∈ S ×ˢ S, (if ∀ j : Fin k, (M j : ℤ) ∣
          (∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) - (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) - c j
          then (∏ j : Fin k, (M j : ℂ)) else 0) =
        ∑ xy ∈ S ×ˢ S, (if ∀ j : Fin k,
          (∑ i : Fin s, (xy.1 i) ^ (j.1 + 1)) - (∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) = c j
          then (∏ j : Fin k, (M j : ℂ)) else 0) :=
      sum_congr rfl fun xy hxy => by simp [hiff xy hxy]
    rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    push_cast; rfl
  have hprod_pos : (0 : ℝ) < ∏ j : Fin k, (M j : ℝ) :=
    prod_pos fun j _ => by exact_mod_cast (by have := hM j; omega : 0 < M j)
  have hleR : (∏ j : Fin k, (M j : ℝ)) * (N_S_c : ℝ) ≤
      (∏ j : Fin k, (M j : ℝ)) * (J s k P : ℝ) := by
    have hnorm := congrArg norm horth
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
    rw [hnorm, hJ_eq, parseval_tuples M hM S hfit0]
    calc ‖∑ a : ∀ j : Fin k, Fin (M j),
            ((‖∑ x ∈ S, ∏ i : Fin s, weylChar k M a (x i)‖ ^ 2 : ℝ) : ℂ) *
            ∏ j : Fin k, e (-((((a j : ℕ) : ℝ) * (c j : ℝ)) / (M j : ℝ)))‖
        ≤ ∑ a : ∀ j : Fin k, Fin (M j),
            ‖((‖∑ x ∈ S, ∏ i : Fin s, weylChar k M a (x i)‖ ^ 2 : ℝ) : ℂ) *
            ∏ j : Fin k, e (-((((a j : ℕ) : ℝ) * (c j : ℝ)) / (M j : ℝ)))‖ := norm_sum_le _ _
      _ = ∑ a : ∀ j : Fin k, Fin (M j), ‖∑ x ∈ S, ∏ i : Fin s, weylChar k M a (x i)‖ ^ 2 := by
          refine sum_congr rfl fun a _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_prod]
          simp [norm_e]
  have hnat : (N_S_c : ℝ) ≤ (J s k P : ℝ) := le_of_mul_le_mul_left hleR hprod_pos
  rw [show ((Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).filter fun uv =>
      ∀ j : Fin k, (∑ i : Fin s, ((uv.1 i : ℕ) : ℤ) ^ (j.1 + 1)) -
        (∑ i : Fin s, ((uv.2 i : ℕ) : ℤ) ^ (j.1 + 1)) = c j).card = N_c from rfl, hN_eq]
  exact_mod_cast hnat

/-- Core p-adic recursion step for `J(s, k, P)`:
    for `k ≥ 1`, `s ≥ k`, `P ≥ 1`, prime `p` with `k < p` and `P ≤ p^k`, letting
    `P₁ = (P + p - 1) / p`, we have
    `J(s, k, P) ≤ 2 * (p^(k-1) * (k-1)^s)^2 * J(s, k, P₁) +
                  2 * s^(2k) * k! * p^(2(s-k) + k(k-1)/2) * P^k * J(s-k, k, P₁)`. -/
theorem J_padic_step {s k P p : ℕ} (hk : 1 ≤ k) (hsk : k < s) (hP : 1 ≤ P)
    (hp : p.Prime) (hkp : k < p) (hPpk : P ≤ p ^ k) :
    let P₁ := (P + p - 1) / p
    (J s k P : ℝ) ≤
      2 * ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s) ^ 2 * (J s k P₁ : ℝ) +
      2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) *
        (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ) := by
  classical
  intro P₁
  have hp_pos : 0 < p := hp.pos
  -- Choose M_j large enough for all tuples in [0, P)^s
  let M : Fin k → ℕ := fun j => 2 * s * P ^ (j.1 + 1) + 2
  have hM : ∀ j, 1 ≤ M j := fun j => by dsimp [M]; omega
  have hprodM_pos : (0 : ℝ) < ∏ j : Fin k, (M j : ℝ) :=
    prod_pos fun j _ => by exact_mod_cast (by have := hM j; omega : 0 < M j)
  let embS : (Fin s → Fin P) → (Fin s → ℤ) := fun x i => ((x i : ℕ) : ℤ)
  have hembS_inj : Function.Injective embS := fun x y h => by
    ext i; have := congrFun h i; dsimp only [embS] at this; exact_mod_cast this
  let AllT : Finset (Fin s → Fin P) := Finset.univ
  let GoodT : Finset (Fin s → Fin P) :=
    AllT.filter fun x => k ≤ (Finset.univ.image fun i : Fin s => (x i : ℕ) % p).card
  let BadT : Finset (Fin s → Fin P) :=
    AllT.filter fun x => (Finset.univ.image fun i : Fin s => (x i : ℕ) % p).card < k
  have hfit : ∀ x ∈ AllT.image embS, ∀ y ∈ AllT.image embS, ∀ j : Fin k,
      |(∑ i : Fin s, (x i) ^ (j.1 + 1)) - (∑ i : Fin s, (y i) ^ (j.1 + 1))| < (M j : ℤ) := by
    intro x hx y hy j
    obtain ⟨x₀, _, rfl⟩ := mem_image.mp hx
    obtain ⟨y₀, _, rfl⟩ := mem_image.mp hy
    have hbd : ∀ z : Fin s → Fin P,
        |∑ i : Fin s, ((z i : ℕ) : ℤ) ^ (j.1 + 1)| ≤ (s : ℤ) * (P : ℤ) ^ (j.1 + 1) := by
      intro z
      calc |∑ i : Fin s, ((z i : ℕ) : ℤ) ^ (j.1 + 1)|
          ≤ ∑ i : Fin s, |((z i : ℕ) : ℤ) ^ (j.1 + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin s, (P : ℤ) ^ (j.1 + 1) := sum_le_sum fun i _ => by
            rw [abs_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (z i).2.le) _
        _ = (s : ℤ) * (P : ℤ) ^ (j.1 + 1) := by simp
    have h2 := abs_sub (∑ i : Fin s, ((x₀ i : ℕ) : ℤ) ^ (j.1 + 1))
        (∑ i : Fin s, ((y₀ i : ℕ) : ℤ) ^ (j.1 + 1))
    have h3 : (M j : ℤ) = 2 * (s : ℤ) * (P : ℤ) ^ (j.1 + 1) + 2 := by simp [M]
    linarith [hbd x₀, hbd y₀]
  -- Split f(a)^s = F_good(a) + F_bad(a) via Cauchy-Schwarz
  let Fset (T : Finset (Fin s → Fin P)) (a : ∀ j : Fin k, Fin (M j)) : ℂ :=
    ∑ x ∈ T, ∏ i : Fin s, weylChar k M a ((x i : ℕ) : ℤ)
  have hF_split : ∀ a, Fset AllT a = Fset GoodT a + Fset BadT a := by
    intro a
    dsimp only [Fset, GoodT, BadT]
    have hdisj : Disjoint (AllT.filter fun x => k ≤ (Finset.univ.image fun i : Fin s => (x i : ℕ) % p).card)
        (AllT.filter fun x => (Finset.univ.image fun i : Fin s => (x i : ℕ) % p).card < k) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    rw [← sum_union hdisj]
    congr 1
    ext x; simp only [mem_union, mem_filter]; constructor
    · intro hx; by_cases h : k ≤ (Finset.univ.image fun i : Fin s => (x i : ℕ) % p).card
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hJ_split : (∏ j : Fin k, (M j : ℝ)) * (J s k P : ℝ) ≤
      2 * (∑ a : ∀ j : Fin k, Fin (M j), ‖Fset BadT a‖ ^ 2) +
      2 * (∑ a : ∀ j : Fin k, Fin (M j), ‖Fset GoodT a‖ ^ 2) := by
    have hJ_card : J s k P = (((AllT.image embS) ×ˢ (AllT.image embS)).filter fun xy =>
        ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)).card := by
      let f : ((Fin s → Fin P) × (Fin s → Fin P)) → ((Fin s → ℤ) × (Fin s → ℤ)) :=
        fun xy => (embS xy.1, embS xy.2)
      have hf_inj : Function.Injective f := fun a b h =>
        Prod.ext (hembS_inj (congrArg Prod.fst h)) (hembS_inj (congrArg Prod.snd h))
      have himg : (((Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).filter fun xy =>
          ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i : ℕ) : ℤ) ^ (j.1 + 1) =
            ∑ i : Fin s, ((xy.2 i : ℕ) : ℤ) ^ (j.1 + 1)).image f) =
          (((AllT.image embS) ×ˢ (AllT.image embS)).filter fun xy =>
            ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) := by
        ext ⟨x, y⟩
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, AllT]
        constructor
        · rintro ⟨uv, huv, hfeq⟩
          have hx : embS uv.1 = x := congrArg Prod.fst hfeq
          have hy : embS uv.2 = y := congrArg Prod.snd hfeq
          subst hx; subst hy
          exact ⟨⟨⟨uv.1, rfl⟩, ⟨uv.2, rfl⟩⟩, huv⟩
        · rintro ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, h⟩
          exact ⟨(u, v), h, rfl⟩
      rw [J, ← card_image_of_injective _ hf_inj, himg]
    rw [hJ_card, parseval_tuples M hM (AllT.image embS) hfit]
    have hsum_F : ∀ a, ∑ x ∈ AllT.image embS, ∏ i : Fin s, weylChar k M a (x i) = Fset AllT a :=
      fun a => Finset.sum_image fun _ _ _ _ h => hembS_inj h
    simp_rw [hsum_F, hF_split]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h1 : ‖Fset GoodT a + Fset BadT a‖ ≤ ‖Fset GoodT a‖ + ‖Fset BadT a‖ := norm_add_le _ _
    nlinarith [sq_nonneg (‖Fset GoodT a‖ - ‖Fset BadT a‖), norm_nonneg (Fset GoodT a),
      norm_nonneg (Fset BadT a), norm_nonneg (Fset GoodT a + Fset BadT a)]
  -- Helper: single residue class sum f_r(a) has 2m-th moment ≤ (∏ M_j) * J m k P₁
  let resClass (r : Fin p) : Finset (Fin P) :=
    (Finset.univ : Finset (Fin P)).filter fun x => (x : ℕ) % p = (r : ℕ)
  let fRes (r : Fin p) (a : ∀ j : Fin k, Fin (M j)) : ℂ :=
    ∑ x ∈ resClass r, weylChar k M a ((x : ℕ) : ℤ)
  have hres_moment : ∀ (m : ℕ) (hm : m ≤ s) (r : Fin p),
      (∑ a : ∀ j : Fin k, Fin (M j), ‖fRes r a‖ ^ (2 * m)) ≤
        (∏ j : Fin k, (M j : ℝ)) * (J m k P₁ : ℝ) := by
    intro m hm r
    let R_tup : Finset (Fin m → ℤ) :=
      ((Finset.univ : Finset (Fin m → resClass r)).image fun x i => (((x i).1 : ℕ) : ℤ))
    have hR_inj : Function.Injective (fun (x : Fin m → resClass r) (i : Fin m) => (((x i).1 : ℕ) : ℤ)) := by
      intro x y h; ext i; have := congrFun h i; dsimp only at this; exact_mod_cast this
    have hR_fit : ∀ x ∈ R_tup, ∀ y ∈ R_tup, ∀ j : Fin k,
        |(∑ i : Fin m, (x i) ^ (j.1 + 1)) - (∑ i : Fin m, (y i) ^ (j.1 + 1))| < (M j : ℤ) := by
      intro x hx y hy j
      obtain ⟨x₀, _, rfl⟩ := mem_image.mp hx
      obtain ⟨y₀, _, rfl⟩ := mem_image.mp hy
      have hbd : ∀ z : Fin m → resClass r,
          |∑ i : Fin m, (((z i).1 : ℕ) : ℤ) ^ (j.1 + 1)| ≤ (m : ℤ) * (P : ℤ) ^ (j.1 + 1) := by
        intro z
        calc |∑ i : Fin m, (((z i).1 : ℕ) : ℤ) ^ (j.1 + 1)|
            ≤ ∑ i : Fin m, |(((z i).1 : ℕ) : ℤ) ^ (j.1 + 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin m, (P : ℤ) ^ (j.1 + 1) := sum_le_sum fun i _ => by
              rw [abs_of_nonneg (by positivity)]
              exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (z i).1.2.le) _
          _ = (m : ℤ) * (P : ℤ) ^ (j.1 + 1) := by simp
      have h2 := abs_sub (∑ i : Fin m, (((x₀ i).1 : ℕ) : ℤ) ^ (j.1 + 1))
          (∑ i : Fin m, (((y₀ i).1 : ℕ) : ℤ) ^ (j.1 + 1))
      have h3 : (M j : ℤ) = 2 * (s : ℤ) * (P : ℤ) ^ (j.1 + 1) + 2 := by simp [M]
      have hms : (m : ℤ) * (P : ℤ) ^ (j.1 + 1) ≤ (s : ℤ) * (P : ℤ) ^ (j.1 + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      linarith [hbd x₀, hbd y₀]
    have hpow_eq : ∀ a : ∀ j : Fin k, Fin (M j),
        ‖fRes r a‖ ^ (2 * m) = ‖∑ x ∈ R_tup, ∏ i : Fin m, weylChar k M a (x i)‖ ^ 2 := by
      intro a
      rw [Finset.sum_image (fun _ _ _ _ h => hR_inj h)]
      have hprod : (∑ x : Fin m → resClass r, ∏ i : Fin m, weylChar k M a (((x i).1 : ℕ) : ℤ)) =
          (fRes r a) ^ m := by
        rw [← Fintype.prod_sum (fun (_ : Fin m) (u : resClass r) => weylChar k M a ((u.1 : ℕ) : ℤ))]
        simp only [Finset.prod_const, card_univ, Fintype.card_fin]
        congr 1
        dsimp only [fRes]
        exact Finset.sum_coe_sort (resClass r) (fun u => weylChar k M a ((u : ℕ) : ℤ))
      rw [hprod, norm_pow, ← pow_mul, mul_comm m 2]
    simp_rw [hpow_eq]
    rw [← parseval_tuples M hM R_tup hR_fit]
    refine mul_le_mul_of_nonneg_left ?_ hprodM_pos.le
    -- Map each solution in R_tup × R_tup to (Fin m → Fin P₁) × (Fin m → Fin P₁) via u ↦ (u - r) / p
    let toP1 : (Fin m → resClass r) → (Fin m → Fin P₁) := fun x i =>
      ⟨((x i).1 : ℕ) / p, by
        have hx : ((x i).1 : ℕ) < P := (x i).1.2
        have hlt : ((x i).1 : ℕ) / p * p < P + p - 1 := by
          have := Nat.div_mul_le_self ((x i).1 : ℕ) p
          omega
        dsimp only [P₁]
        exact Nat.div_lt_of_lt_mul (by
          have h1 : P ≤ P₁ * p := by
            dsimp only [P₁]
            have hdm := Nat.div_add_mod (P + p - 1) p
            have hrem := Nat.mod_lt (P + p - 1) hp_pos
            rw [mul_comm] at hdm
            omega
          exact lt_of_lt_of_le hx (by rwa [mul_comm] at h1))⟩
    have htoP1_inj : Function.Injective toP1 := by
      intro x y h
      ext i
      have hdiv : ((x i).1 : ℕ) / p = ((y i).1 : ℕ) / p := congrArg (fun f => (f i : ℕ)) h
      have hmodx : ((x i).1 : ℕ) % p = (r : ℕ) := (mem_filter.mp (x i).2).2
      have hmody : ((y i).1 : ℕ) % p = (r : ℕ) := (mem_filter.mp (y i).2).2
      have hdx := Nat.div_add_mod ((x i).1 : ℕ) p
      have hdy := Nat.div_add_mod ((y i).1 : ℕ) p
      rw [← hdx, ← hdy, hdiv, hmodx, hmody]
    have hcard_le : (((R_tup ×ˢ R_tup).filter fun xy =>
        ∀ j : Fin k, ∑ i : Fin m, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin m, (xy.2 i) ^ (j.1 + 1)).card) ≤
        J m k P₁ := by
      let φ : ((Fin m → resClass r) × (Fin m → resClass r)) → ((Fin m → ℤ) × (Fin m → ℤ)) :=
        fun xy => (fun i => (((xy.1 i).1 : ℕ) : ℤ), fun i => (((xy.2 i).1 : ℕ) : ℤ))
      have hφ_inj : Function.Injective φ := fun a b h =>
        Prod.ext (hR_inj (congrArg Prod.fst h)) (hR_inj (congrArg Prod.snd h))
      have himg : (((Finset.univ : Finset ((Fin m → resClass r) × (Fin m → resClass r))).filter fun xy =>
          ∀ j : Fin k, ∑ i : Fin m, (((xy.1 i).1 : ℕ) : ℤ) ^ (j.1 + 1) =
            ∑ i : Fin m, (((xy.2 i).1 : ℕ) : ℤ) ^ (j.1 + 1)).image φ) =
          ((R_tup ×ˢ R_tup).filter fun xy =>
            ∀ j : Fin k, ∑ i : Fin m, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin m, (xy.2 i) ^ (j.1 + 1)) := by
        ext ⟨x, y⟩
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, R_tup]
        constructor
        · rintro ⟨uv, huv, hfeq⟩
          have hx : (fun i => (((uv.1 i).1 : ℕ) : ℤ)) = x := congrArg Prod.fst hfeq
          have hy : (fun i => (((uv.2 i).1 : ℕ) : ℤ)) = y := congrArg Prod.snd hfeq
          subst hx; subst hy
          exact ⟨⟨⟨uv.1, rfl⟩, ⟨uv.2, rfl⟩⟩, huv⟩
        · rintro ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, h⟩; exact ⟨(u, v), h, rfl⟩
      rw [← himg, card_image_of_injective _ hφ_inj]
      let ψ : ((Fin m → resClass r) × (Fin m → resClass r)) → ((Fin m → Fin P₁) × (Fin m → Fin P₁)) :=
        fun xy => (toP1 xy.1, toP1 xy.2)
      have hψ_inj : Function.Injective ψ := fun a b h =>
        Prod.ext (htoP1_inj (congrArg Prod.fst h)) (htoP1_inj (congrArg Prod.snd h))
      calc _ = (((Finset.univ : Finset ((Fin m → resClass r) × (Fin m → resClass r))).filter fun xy =>
            ∀ j : Fin k, ∑ i : Fin m, (((xy.1 i).1 : ℕ) : ℤ) ^ (j.1 + 1) =
              ∑ i : Fin m, (((xy.2 i).1 : ℕ) : ℤ) ^ (j.1 + 1)).image ψ).card :=
          (card_image_of_injective _ hψ_inj).symm
        _ ≤ J m k P₁ := card_le_card fun uv huv => by
            obtain ⟨xy, hxy, rfl⟩ := mem_image.mp huv
            have hsums := (mem_filter.mp hxy).2
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have hlin : ∀ z : Fin m → resClass r, ∀ i : Fin m,
                (((z i).1 : ℕ) : ℤ) = (p : ℤ) * ((toP1 z i : ℕ) : ℤ) + (r : ℤ) := by
              intro z i
              have hmod : ((z i).1 : ℕ) % p = (r : ℕ) := (mem_filter.mp (z i).2).2
              have hdm := Nat.div_add_mod ((z i).1 : ℕ) p
              rw [hmod] at hdm
              have hdmZ : (((p * (((z i).1 : ℕ) / p) + (r : ℕ) : ℕ) : ℤ)) = (((z i).1 : ℕ) : ℤ) := by
                exact_mod_cast hdm
              simp only [Nat.cast_add, Nat.cast_mul] at hdmZ
              exact hdmZ.symm
            have hsh : ∀ j : Fin k,
                ∑ i : Fin m, ((p : ℤ) * ((toP1 xy.1 i : ℕ) : ℤ)) ^ (j.1 + 1) =
                ∑ i : Fin m, ((p : ℤ) * ((toP1 xy.2 i : ℕ) : ℤ)) ^ (j.1 + 1) :=
              (power_sums_shift_iff _ _ (r : ℤ)).mp (fun j => by
                simpa only [← hlin xy.1, ← hlin xy.2] using hsums j)
            intro j
            have hj := hsh j
            simp_rw [mul_pow, ← Finset.mul_sum] at hj
            exact mul_left_cancel₀ (pow_ne_zero (j.1 + 1) (Int.natCast_ne_zero.mpr hp.ne_zero)) hj
    exact_mod_cast hcard_le
  -- Bound 1: Bad tuples (≤ k - 1 distinct residues mod p)
  have hBad_bound : (∑ a : ∀ j : Fin k, Fin (M j), ‖Fset BadT a‖ ^ 2) ≤
      (∏ j : Fin k, (M j : ℝ)) * (((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s) ^ 2 * (J s k P₁ : ℝ)) := by
    let BadIdx : Finset (Fin s → Fin p) :=
      (Finset.univ : Finset (Fin s → Fin p)).filter fun r => (Finset.univ.image r).card < k
    have hBadIdx_card : BadIdx.card ≤ p ^ (k - 1) * (k - 1) ^ s := by
      -- Map each r ∈ BadIdx into pairs (T : Fin (k - 1) → Fin p, f : Fin s → Fin (k - 1))
      -- Actually, if k = 1 then BadIdx is empty since (image r).card ≥ 1 (as s ≥ k ≥ 1)!
      rcases Nat.eq_or_lt_of_le hk with rfl | hk2
      · have hemp : BadIdx = ∅ := by
          ext r; simp only [BadIdx, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
          have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
          exact Finset.card_pos.mpr (hne.image r)
        rw [hemp, card_empty]; exact Nat.zero_le _
      · have hkm1_pos : 0 < k - 1 := by omega
        -- For every r ∈ BadIdx, there is T : Fin (k - 1) → Fin p and f : Fin s → Fin (k - 1) with r = T ∘ f
        have hsurj : ∀ r ∈ BadIdx, ∃ Tf : (Fin (k - 1) → Fin p) × (Fin s → Fin (k - 1)),
            r = Tf.1 ∘ Tf.2 := by
          intro r hr
          have hlt : (Finset.univ.image r).card ≤ k - 1 := by
            have := (mem_filter.mp hr).2; omega
          let U := Finset.univ.image r
          let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp)).symm
          have hU_ne : U.Nonempty := by
            have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
            exact hne.image r
          let u₀ : Fin p := hU_ne.choose
          let T : Fin (k - 1) → Fin p := fun j =>
            if hj : j.1 < U.card then (eU ⟨j.1, hj⟩).1 else u₀
          let f : Fin s → Fin (k - 1) := fun i =>
            ⟨(eU.symm ⟨r i, mem_image_of_mem r (mem_univ i)⟩).1,
              lt_of_lt_of_le (eU.symm ⟨r i, mem_image_of_mem r (mem_univ i)⟩).2 hlt⟩
          refine ⟨(T, f), ?_⟩
          ext i
          dsimp only [Function.comp_apply, T, f]
          have hidx := (eU.symm ⟨r i, mem_image_of_mem r (mem_univ i)⟩).2
          rw [dif_pos hidx]
          have hfin : (⟨(eU.symm ⟨r i, mem_image_of_mem r (mem_univ i)⟩).1, hidx⟩ : Fin U.card) =
              eU.symm ⟨r i, mem_image_of_mem r (mem_univ i)⟩ := Fin.eta _ _
          rw [hfin]
          exact congrArg Fin.val (congrArg Subtype.val (eU.apply_symm_apply ⟨r i, mem_image_of_mem r (mem_univ i)⟩)).symm
        let Φ : ((Fin (k - 1) → Fin p) × (Fin s → Fin (k - 1))) → (Fin s → Fin p) :=
          fun Tf => Tf.1 ∘ Tf.2
        have hsub : BadIdx ⊆ (Finset.univ : Finset ((Fin (k - 1) → Fin p) × (Fin s → Fin (k - 1)))).image Φ := by
          intro r hr
          obtain ⟨Tf, rfl⟩ := hsurj r hr
          exact mem_image_of_mem Φ (mem_univ Tf)
        calc BadIdx.card ≤ ((Finset.univ : Finset ((Fin (k - 1) → Fin p) × (Fin s → Fin (k - 1)))).image Φ).card :=
              card_le_card hsub
          _ ≤ (Finset.univ : Finset ((Fin (k - 1) → Fin p) × (Fin s → Fin (k - 1)))).card := card_image_le
          _ = p ^ (k - 1) * (k - 1) ^ s := by simp [Fintype.card_prod]
    have hFBad_eq : ∀ a : ∀ j : Fin k, Fin (M j),
        Fset BadT a = ∑ r ∈ BadIdx, ∏ i : Fin s, fRes (r i) a := by
      intro a
      dsimp only [Fset, fRes]
      let rOf : (Fin s → Fin P) → (Fin s → Fin p) := fun x i => ⟨(x i : ℕ) % p, Nat.mod_lt _ hp_pos⟩
      have hrOf_mem : ∀ x ∈ BadT, rOf x ∈ BadIdx := by
        intro x hx
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hlt := (mem_filter.mp hx).2
        have hcard_eq : (Finset.univ.image (rOf x)).card =
            (Finset.univ.image fun i : Fin s => (x i : ℕ) % p).card := by
          have : (Finset.univ.image (rOf x)).image Fin.val =
              (Finset.univ.image fun i : Fin s => (x i : ℕ) % p) := by
            ext u; simp [rOf]
          rw [← this, card_image_of_injective _ Fin.val_injective]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hrOf_mem]
      refine sum_congr rfl fun r hr => ?_
      have hfib : BadT.filter (fun x => rOf x = r) = Fintype.piFinset (fun i : Fin s => resClass (r i)) := by
        ext x
        simp only [mem_filter, BadT, AllT, mem_univ, true_and, Fintype.mem_piFinset, resClass]
        constructor
        · rintro ⟨_, hrx⟩ i
          exact congrArg (fun f => (f i : ℕ)) hrx
        · intro hall
          have hrx : rOf x = r := by ext i; exact hall i
          refine ⟨?_, hrx⟩
          have hcard_eq : (Finset.univ.image (rOf x)).card =
              (Finset.univ.image fun i : Fin s => (x i : ℕ) % p).card := by
            have : (Finset.univ.image (rOf x)).image Fin.val =
                (Finset.univ.image fun i : Fin s => (x i : ℕ) % p) := by
              ext u; simp [rOf]
            rw [← this, card_image_of_injective _ Fin.val_injective]
          rw [← hcard_eq, hrx]
          exact (mem_filter.mp hr).2
      rw [hfib, Finset.prod_univ_sum]
    have hcs_amgm : ∀ a : ∀ j : Fin k, Fin (M j),
        ‖Fset BadT a‖ ^ 2 ≤ (BadIdx.card : ℝ) *
          ∑ r ∈ BadIdx, (1 / (s : ℝ)) * ∑ i : Fin s, ‖fRes (r i) a‖ ^ (2 * s) := by
      intro a
      rw [hFBad_eq a]
      have htri : ‖∑ r ∈ BadIdx, ∏ i : Fin s, fRes (r i) a‖ ≤
          ∑ r ∈ BadIdx, ∏ i : Fin s, ‖fRes (r i) a‖ := by
        calc ‖∑ r ∈ BadIdx, ∏ i : Fin s, fRes (r i) a‖
            ≤ ∑ r ∈ BadIdx, ‖∏ i : Fin s, fRes (r i) a‖ := norm_sum_le _ _
          _ = ∑ r ∈ BadIdx, ∏ i : Fin s, ‖fRes (r i) a‖ := sum_congr rfl fun _ _ => norm_prod _ _
      have hcs : (∑ r ∈ BadIdx, ∏ i : Fin s, ‖fRes (r i) a‖) ^ 2 ≤
          (BadIdx.card : ℝ) * ∑ r ∈ BadIdx, (∏ i : Fin s, ‖fRes (r i) a‖) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := BadIdx) (f := fun r => ∏ i : Fin s, ‖fRes (r i) a‖)
      have hamgm : ∀ r : Fin s → Fin p,
          (∏ i : Fin s, ‖fRes (r i) a‖) ^ 2 ≤
            (1 / (s : ℝ)) * ∑ i : Fin s, ‖fRes (r i) a‖ ^ (2 * s) := by
        intro r
        have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
        have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin s)), (0 : ℝ) ≤ 1 / (s : ℝ) := fun _ _ => by positivity
        have hw_sum : ∑ _i : Fin s, (1 / (s : ℝ)) = 1 := by
          simp [div_eq_mul_inv, hspos.ne']
        have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin s)), 0 ≤ ‖fRes (r i) a‖ ^ (2 * s) :=
          fun _ _ => by positivity
        have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (s : ℝ))
          (fun i => ‖fRes (r i) a‖ ^ (2 * s)) hw_nn hw_sum hz_nn
        have hlhs : ∏ i : Fin s, (‖fRes (r i) a‖ ^ (2 * s)) ^ (1 / (s : ℝ)) =
            (∏ i : Fin s, ‖fRes (r i) a‖) ^ 2 := by
          rw [← Finset.prod_pow]
          refine prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          have hexp : ((2 * s : ℕ) : ℝ) * (1 / (s : ℝ)) = (2 : ℕ) := by
            push_cast; field_simp [hspos.ne']
          rw [hexp, Real.rpow_natCast]
        rw [hlhs, ← Finset.mul_sum] at h
        exact h
      calc ‖∑ r ∈ BadIdx, ∏ i : Fin s, fRes (r i) a‖ ^ 2
          ≤ (∑ r ∈ BadIdx, ∏ i : Fin s, ‖fRes (r i) a‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (BadIdx.card : ℝ) * ∑ r ∈ BadIdx, (∏ i : Fin s, ‖fRes (r i) a‖) ^ 2 := hcs
        _ ≤ (BadIdx.card : ℝ) * ∑ r ∈ BadIdx, (1 / (s : ℝ)) * ∑ i : Fin s, ‖fRes (r i) a‖ ^ (2 * s) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hamgm r) (Nat.cast_nonneg _)
    calc ∑ a : ∀ j : Fin k, Fin (M j), ‖Fset BadT a‖ ^ 2
        ≤ ∑ a : ∀ j : Fin k, Fin (M j), (BadIdx.card : ℝ) *
            ∑ r ∈ BadIdx, (1 / (s : ℝ)) * ∑ i : Fin s, ‖fRes (r i) a‖ ^ (2 * s) :=
          sum_le_sum fun a _ => hcs_amgm a
      _ = (BadIdx.card : ℝ) * ∑ r ∈ BadIdx, (1 / (s : ℝ)) *
            ∑ i : Fin s, ∑ a : ∀ j : Fin k, Fin (M j), ‖fRes (r i) a‖ ^ (2 * s) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (BadIdx.card : ℝ) * ∑ _r ∈ BadIdx, (1 / (s : ℝ)) *
            ∑ _i : Fin s, ((∏ j : Fin k, (M j : ℝ)) * (J s k P₁ : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hres_moment s le_rfl (r i))
              (by positivity)) (Nat.cast_nonneg _)
      _ = (∏ j : Fin k, (M j : ℝ)) * (((BadIdx.card : ℝ) ^ 2) * (J s k P₁ : ℝ)) := by
          have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hs0]
      _ ≤ (∏ j : Fin k, (M j : ℝ)) * (((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s) ^ 2 * (J s k P₁ : ℝ)) := by
          have hcardR : (BadIdx.card : ℝ) ≤ (p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s := by
            exact_mod_cast hBadIdx_card
          gcongr
  -- Bound 2: Good tuples (≥ k distinct residues mod p)
  have hGood_bound : (∑ a : ∀ j : Fin k, Fin (M j), ‖Fset GoodT a‖ ^ 2) ≤
      (∏ j : Fin k, (M j : ℝ)) *
        ((s : ℝ) ^ (2 * k) * (k.factorial : ℝ) *
          (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ)) := by
    -- First convert ∑_a ‖Fset GoodT a‖^2 to physical count N_good
    let N_good : ℕ := ((GoodT ×ˢ GoodT).filter fun xy =>
      ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i : ℕ) : ℤ) ^ (j.1 + 1) =
        ∑ i : Fin s, ((xy.2 i : ℕ) : ℤ) ^ (j.1 + 1)).card
    have hparseval_good : ∑ a : ∀ j : Fin k, Fin (M j), ‖Fset GoodT a‖ ^ 2 =
        (∏ j : Fin k, (M j : ℝ)) * (N_good : ℝ) := by
      have hfitG : ∀ x ∈ GoodT.image embS, ∀ y ∈ GoodT.image embS, ∀ j : Fin k,
          |(∑ i : Fin s, (x i) ^ (j.1 + 1)) - (∑ i : Fin s, (y i) ^ (j.1 + 1))| < (M j : ℤ) :=
        fun x hx y hy j => hfit x (image_subset_image (filter_subset _ _) hx)
          y (image_subset_image (filter_subset _ _) hy) j
      have hsumG : ∀ a, ∑ x ∈ GoodT.image embS, ∏ i : Fin s, weylChar k M a (x i) = Fset GoodT a :=
        fun a => Finset.sum_image fun _ _ _ _ h => hembS_inj h
      have hcardG : (((GoodT.image embS) ×ˢ (GoodT.image embS)).filter fun xy =>
          ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)).card = N_good := by
        let f : ((Fin s → Fin P) × (Fin s → Fin P)) → ((Fin s → ℤ) × (Fin s → ℤ)) :=
          fun xy => (embS xy.1, embS xy.2)
        have hf_inj : Function.Injective f := fun a b h =>
          Prod.ext (hembS_inj (congrArg Prod.fst h)) (hembS_inj (congrArg Prod.snd h))
        have himg : (((GoodT ×ˢ GoodT).filter fun xy =>
            ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i : ℕ) : ℤ) ^ (j.1 + 1) =
              ∑ i : Fin s, ((xy.2 i : ℕ) : ℤ) ^ (j.1 + 1)).image f) =
            (((GoodT.image embS) ×ˢ (GoodT.image embS)).filter fun xy =>
              ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) := by
          ext ⟨x, y⟩
          simp only [mem_image, mem_filter, mem_product]
          constructor
          · rintro ⟨uv, ⟨⟨hu, hv⟩, huv⟩, hfeq⟩
            have hx : embS uv.1 = x := congrArg Prod.fst hfeq
            have hy : embS uv.2 = y := congrArg Prod.snd hfeq
            subst hx; subst hy
            exact ⟨⟨⟨uv.1, hu, rfl⟩, ⟨uv.2, hv, rfl⟩⟩, huv⟩
          · rintro ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, h⟩
            exact ⟨(u, v), ⟨⟨hu, hv⟩, h⟩, rfl⟩
        rw [← himg, card_image_of_injective _ hf_inj]
      have hp := parseval_tuples M hM (GoodT.image embS) hfitG
      simp_rw [hsumG] at hp
      rw [hcardG] at hp
      exact hp.symm
    rw [hparseval_good]
    refine mul_le_mul_of_nonneg_left ?_ hprodM_pos.le
    -- Reduce N_good to N_star where first k coordinates are pairwise distinct mod p
    let DistK : Finset (Fin k → Fin P) :=
      (Finset.univ : Finset (Fin k → Fin P)).filter fun x =>
        ∀ i j : Fin k, i ≠ j → (x i : ℕ) % p ≠ (x j : ℕ) % p
    let N_star : ℕ :=
      ((Finset.univ : Finset ((Fin k → Fin P) × (Fin (s - k) → Fin P) ×
          (Fin k → Fin P) × (Fin (s - k) → Fin P))).filter fun t =>
        t.1 ∈ DistK ∧ t.2.2.1 ∈ DistK ∧
        ∀ j : Fin k,
          (∑ i : Fin k, ((t.1 i : ℕ) : ℤ) ^ (j.1 + 1)) +
            (∑ i : Fin (s - k), ((t.2.1 i : ℕ) : ℤ) ^ (j.1 + 1)) =
          (∑ i : Fin k, ((t.2.2.1 i : ℕ) : ℤ) ^ (j.1 + 1)) +
            (∑ i : Fin (s - k), ((t.2.2.2 i : ℕ) : ℤ) ^ (j.1 + 1))).card
    have hNgood_le : N_good ≤ s ^ (2 * k) * N_star := by
      -- For each x ∈ GoodT, choose an injection ι : Fin k → Fin s with x ∘ ι ∈ DistK
      have hex_inj : ∀ x ∈ GoodT, ∃ ι : Fin k → Fin s,
          Function.Injective ι ∧ (fun j => x (ι j)) ∈ DistK := by
        intro x hx
        have hcard : k ≤ (Finset.univ.image fun i : Fin s => (x i : ℕ) % p).card :=
          (mem_filter.mp hx).2
        obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcard
        let eU : Fin k ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
        have hex_i : ∀ j : Fin k, ∃ i : Fin s, (x i : ℕ) % p = (eU j).1 := fun j => by
          obtain ⟨i, _, hi⟩ := mem_image.mp (hUsub (eU j).2)
          exact ⟨i, hi⟩
        let ι : Fin k → Fin s := fun j => Classical.choose (hex_i j)
        have hι_mod : ∀ j : Fin k, (x (ι j) : ℕ) % p = (eU j).1 :=
          fun j => Classical.choose_spec (hex_i j)
        refine ⟨ι, ?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        · intro j₁ j₂ h12
          have : (eU j₁).1 = (eU j₂).1 := by rw [← hι_mod j₁, ← hι_mod j₂, h12]
          exact eU.injective (Subtype.ext this)
        · intro j₁ j₂ hne heq
          rw [hι_mod j₁, hι_mod j₂] at heq
          exact hne (eU.injective (Subtype.ext heq))
      -- For any injection ι : Fin k → Fin s, pick a bijection σ : Fin k ⊕ Fin (s - k) ≃ Fin s
      -- agreeing with ι on the left.
      have hex_equiv : ∀ (ι : Fin k → Fin s), Function.Injective ι →
          ∃ σ : (Fin k ⊕ Fin (s - k)) ≃ Fin s, ∀ j : Fin k, σ (Sum.inl j) = ι j := by
        intro ι hι
        let Img := Finset.univ.image ι
        have hImg_card : Img.card = k := by rw [card_image_of_injective _ hι, card_univ, Fintype.card_fin]
        let Comp := (Finset.univ : Finset (Fin s)) \ Img
        have hComp_card : Comp.card = s - k := by
          rw [card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, hImg_card]
        let eL : Fin k ≃ Img := Equiv.ofBijective (fun j => ⟨ι j, mem_image_of_mem ι (mem_univ j)⟩)
          ⟨fun a b h => hι (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
            obtain ⟨j, _, rfl⟩ := mem_image.mp hy; exact ⟨j, rfl⟩⟩
        let eR : Fin (s - k) ≃ Comp := (Fintype.equivFinOfCardEq (by simp [hComp_card])).symm
        let σ : (Fin k ⊕ Fin (s - k)) ≃ Fin s :=
          { toFun := Sum.elim (fun j => (eL j).1) (fun j => (eR j).1)
            invFun := fun i => if hi : i ∈ Img then Sum.inl (eL.symm ⟨i, hi⟩)
              else Sum.inr (eR.symm ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩)
            left_inv := by
              rintro (j | j)
              · simp [eL]
              · have hnot : (eR j).1 ∉ Img := (mem_sdiff.mp (eR j).2).2
                simp [hnot]
            right_inv := by
              intro i
              by_cases hi : i ∈ Img
              · simp [hi]
              · simp [hi] }
        exact ⟨σ, fun j => rfl⟩
      -- Map each (x, y) in N_good to ((ι_x, ι_y), (x_1, x_2, y_1, y_2))
      let Sgood := (GoodT ×ˢ GoodT).filter fun xy =>
        ∀ j : Fin k, ∑ i : Fin s, ((xy.1 i : ℕ) : ℤ) ^ (j.1 + 1) =
          ∑ i : Fin s, ((xy.2 i : ℕ) : ℤ) ^ (j.1 + 1)
      let Sstar := (Finset.univ : Finset ((Fin k → Fin P) × (Fin (s - k) → Fin P) ×
          (Fin k → Fin P) × (Fin (s - k) → Fin P))).filter fun t =>
        t.1 ∈ DistK ∧ t.2.2.1 ∈ DistK ∧
        ∀ j : Fin k,
          (∑ i : Fin k, ((t.1 i : ℕ) : ℤ) ^ (j.1 + 1)) +
            (∑ i : Fin (s - k), ((t.2.1 i : ℕ) : ℤ) ^ (j.1 + 1)) =
          (∑ i : Fin k, ((t.2.2.1 i : ℕ) : ℤ) ^ (j.1 + 1)) +
            (∑ i : Fin (s - k), ((t.2.2.2 i : ℕ) : ℤ) ^ (j.1 + 1))
      -- Fix a canonical choice of σ for each injective ι
      let pickσ (ι : Fin k → Fin s) : (Fin k ⊕ Fin (s - k)) ≃ Fin s :=
        if h : Function.Injective ι then Classical.choose (hex_equiv ι h)
        else (Fintype.equivFinOfCardEq (by simp; omega)).trans (Equiv.refl _)
      have hpickσ : ∀ (ι : Fin k → Fin s) (h : Function.Injective ι) (j : Fin k),
          pickσ ι (Sum.inl j) = ι j := fun ι h j => by
        dsimp only [pickσ]; rw [dif_pos h]; exact Classical.choose_spec (hex_equiv ι h) j
      let mapTo : {xy // xy ∈ Sgood} → ((Fin k → Fin s) × (Fin k → Fin s)) × {t // t ∈ Sstar} :=
        fun ⟨xy, hxy⟩ =>
          have hxG : xy.1 ∈ GoodT := (mem_product.mp (mem_filter.mp hxy).1).1
          have hyG : xy.2 ∈ GoodT := (mem_product.mp (mem_filter.mp hxy).1).2
          let ιx := Classical.choose (hex_inj xy.1 hxG)
          let ιy := Classical.choose (hex_inj xy.2 hyG)
          have hιx := Classical.choose_spec (hex_inj xy.1 hxG)
          have hιy := Classical.choose_spec (hex_inj xy.2 hyG)
          let σx := pickσ ιx
          let σy := pickσ ιy
          ((ιx, ιy), ⟨(fun j => xy.1 (σx (Sum.inl j)), fun j => xy.1 (σx (Sum.inr j)),
                       fun j => xy.2 (σy (Sum.inl j)), fun j => xy.2 (σy (Sum.inr j))), by
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
            · simpa [σx, hpickσ ιx hιx.1] using hιx.2
            · simpa [σy, hpickσ ιy hιy.1] using hιy.2
            · intro j
              have hsum_split : ∀ (z : Fin s → Fin P) (σ : (Fin k ⊕ Fin (s - k)) ≃ Fin s),
                  (∑ i : Fin k, ((z (σ (Sum.inl i)) : ℕ) : ℤ) ^ (j.1 + 1)) +
                  (∑ i : Fin (s - k), ((z (σ (Sum.inr i)) : ℕ) : ℤ) ^ (j.1 + 1)) =
                  ∑ i : Fin s, ((z i : ℕ) : ℤ) ^ (j.1 + 1) := fun z σ => by
                rw [← Fintype.sum_sum_type (f := fun i => ((z (σ i) : ℕ) : ℤ) ^ (j.1 + 1)),
                  σ.sum_comp (fun i => ((z i : ℕ) : ℤ) ^ (j.1 + 1))]
              rw [hsum_split xy.1 σx, hsum_split xy.2 σy]
              exact (mem_filter.mp hxy).2 j⟩)
      have hmap_inj : Function.Injective mapTo := by
        intro a b hab
        have hιx_eq : (mapTo a).1.1 = (mapTo b).1.1 := congrArg (fun z => z.1.1) hab
        have hιy_eq : (mapTo a).1.2 = (mapTo b).1.2 := congrArg (fun z => z.1.2) hab
        have ht_eq : (mapTo a).2.1 = (mapTo b).2.1 := congrArg (fun z => z.2.1) hab
        apply Subtype.ext
        ext i
        · let σ := pickσ (mapTo a).1.1
          have hσb : pickσ (mapTo b).1.1 = σ := congrArg pickσ hιx_eq.symm
          rcases h : σ.symm i with j | j
          · have hi : i = σ (Sum.inl j) := by rw [← h, σ.apply_symm_apply]
            rw [hi]
            have h1 := congrArg (fun t => (t.1 j : ℕ)) ht_eq
            dsimp only [mapTo] at h1 hσb ⊢
            change (a.1.1 (pickσ (mapTo a).1.1 (Sum.inl j)) : ℕ) =
              (b.1.1 (pickσ (mapTo b).1.1 (Sum.inl j)) : ℕ) at h1
            rw [hσb] at h1; exact h1
          · have hi : i = σ (Sum.inr j) := by rw [← h, σ.apply_symm_apply]
            rw [hi]
            have h1 := congrArg (fun t => (t.2.1 j : ℕ)) ht_eq
            dsimp only [mapTo] at h1 hσb ⊢
            change (a.1.1 (pickσ (mapTo a).1.1 (Sum.inr j)) : ℕ) =
              (b.1.1 (pickσ (mapTo b).1.1 (Sum.inr j)) : ℕ) at h1
            rw [hσb] at h1; exact h1
        · let σ := pickσ (mapTo a).1.2
          have hσb : pickσ (mapTo b).1.2 = σ := congrArg pickσ hιy_eq.symm
          rcases h : σ.symm i with j | j
          · have hi : i = σ (Sum.inl j) := by rw [← h, σ.apply_symm_apply]
            rw [hi]
            have h1 := congrArg (fun t => (t.2.2.1 j : ℕ)) ht_eq
            dsimp only [mapTo] at h1 hσb ⊢
            change (a.1.2 (pickσ (mapTo a).1.2 (Sum.inl j)) : ℕ) =
              (b.1.2 (pickσ (mapTo b).1.2 (Sum.inl j)) : ℕ) at h1
            rw [hσb] at h1; exact h1
          · have hi : i = σ (Sum.inr j) := by rw [← h, σ.apply_symm_apply]
            rw [hi]
            have h1 := congrArg (fun t => (t.2.2.2 j : ℕ)) ht_eq
            dsimp only [mapTo] at h1 hσb ⊢
            change (a.1.2 (pickσ (mapTo a).1.2 (Sum.inr j)) : ℕ) =
              (b.1.2 (pickσ (mapTo b).1.2 (Sum.inr j)) : ℕ) at h1
            rw [hσb] at h1; exact h1
      have hcard := Fintype.card_le_of_injective mapTo hmap_inj
      simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, card_univ] at hcard
      rw [← pow_add, ← two_mul] at hcard
      exact hcard
    -- Now bound N_star using Hölder over residue classes mod p + Hensel + shifted solutions
    have hNstar_bound : (N_star : ℝ) ≤
        (k.factorial : ℝ) * (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ) := by
      -- Express (∏ M_j) * N_star in frequency space
      let Fstar (a : ∀ j : Fin k, Fin (M j)) : ℂ :=
        ∑ x ∈ DistK, ∏ i : Fin k, weylChar k M a ((x i : ℕ) : ℤ)
      let fAll (a : ∀ j : Fin k, Fin (M j)) : ℂ :=
        ∑ x : Fin P, weylChar k M a ((x : ℕ) : ℤ)
      have hNstar_freq : (∏ j : Fin k, (M j : ℝ)) * (N_star : ℝ) =
          ∑ a : ∀ j : Fin k, Fin (M j), ‖Fstar a‖ ^ 2 * ‖fAll a‖ ^ (2 * (s - k)) := by
        -- Use parseval_tuples on DistK × (Fin (s-k) → Fin P) embedded into (Fin s → ℤ)
        let eSplit : (Fin k ⊕ Fin (s - k)) ≃ Fin s :=
          (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hsk.le))
        let Astar : Finset (Fin s → ℤ) :=
          (DistK ×ˢ (Finset.univ : Finset (Fin (s - k) → Fin P))).image fun p =>
            fun i => Sum.elim (fun j => ((p.1 j : ℕ) : ℤ)) (fun j => ((p.2 j : ℕ) : ℤ)) (eSplit.symm i)
        have hA_inj : Function.Injective (fun (p : (Fin k → Fin P) × (Fin (s - k) → Fin P)) =>
            fun i : Fin s => Sum.elim (fun j => ((p.1 j : ℕ) : ℤ)) (fun j => ((p.2 j : ℕ) : ℤ)) (eSplit.symm i)) := by
          intro a b h
          ext j
          · have := congrFun h (eSplit (Sum.inl j)); simp at this; exact_mod_cast this
          · have := congrFun h (eSplit (Sum.inr j)); simp at this; exact_mod_cast this
        have hA_sub : Astar ⊆ AllT.image embS := by
          intro z hz
          obtain ⟨p, _, rfl⟩ := mem_image.mp hz
          refine mem_image.mpr ⟨fun i => Sum.elim p.1 p.2 (eSplit.symm i), mem_univ _, ?_⟩
          ext i; dsimp only [embS]; rcases eSplit.symm i with j | j <;> rfl
        have hA_fit : ∀ x ∈ Astar, ∀ y ∈ Astar, ∀ j : Fin k,
            |(∑ i : Fin s, (x i) ^ (j.1 + 1)) - (∑ i : Fin s, (y i) ^ (j.1 + 1))| < (M j : ℤ) :=
          fun x hx y hy j => hfit x (hA_sub hx) y (hA_sub hy) j
        have hA_card : (((Astar ×ˢ Astar).filter fun xy =>
            ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)).card) = N_star := by
          let g : ((Fin k → Fin P) × (Fin (s - k) → Fin P) × (Fin k → Fin P) × (Fin (s - k) → Fin P)) →
              ((Fin s → ℤ) × (Fin s → ℤ)) := fun t =>
            (fun i => Sum.elim (fun j => ((t.1 j : ℕ) : ℤ)) (fun j => ((t.2.1 j : ℕ) : ℤ)) (eSplit.symm i),
             fun i => Sum.elim (fun j => ((t.2.2.1 j : ℕ) : ℤ)) (fun j => ((t.2.2.2 j : ℕ) : ℤ)) (eSplit.symm i))
          have hg_inj : Function.Injective g := fun a b h => by
            have h1 : (a.1, a.2.1) = (b.1, b.2.1) := hA_inj (congrArg Prod.fst h)
            have h2 : (a.2.2.1, a.2.2.2) = (b.2.2.1, b.2.2.2) := hA_inj (congrArg Prod.snd h)
            rcases Prod.mk.inj h1 with ⟨ha1, ha2⟩
            rcases Prod.mk.inj h2 with ⟨hb1, hb2⟩
            exact Prod.ext ha1 (Prod.ext ha2 (Prod.ext hb1 hb2))
          have himg : (((Finset.univ : Finset ((Fin k → Fin P) × (Fin (s - k) → Fin P) ×
              (Fin k → Fin P) × (Fin (s - k) → Fin P))).filter fun t =>
              t.1 ∈ DistK ∧ t.2.2.1 ∈ DistK ∧
              ∀ j : Fin k,
                (∑ i : Fin k, ((t.1 i : ℕ) : ℤ) ^ (j.1 + 1)) +
                  (∑ i : Fin (s - k), ((t.2.1 i : ℕ) : ℤ) ^ (j.1 + 1)) =
                (∑ i : Fin k, ((t.2.2.1 i : ℕ) : ℤ) ^ (j.1 + 1)) +
                  (∑ i : Fin (s - k), ((t.2.2.2 i : ℕ) : ℤ) ^ (j.1 + 1))).image g) =
              ((Astar ×ˢ Astar).filter fun xy =>
                ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) := by
            have hsplit_sum : ∀ (u : Fin k → Fin P) (v : Fin (s - k) → Fin P) (j : Fin k),
                ∑ i : Fin s, (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => ((v m : ℕ) : ℤ)) (eSplit.symm i)) ^ (j.1 + 1) =
                (∑ m : Fin k, ((u m : ℕ) : ℤ) ^ (j.1 + 1)) + (∑ m : Fin (s - k), ((v m : ℕ) : ℤ) ^ (j.1 + 1)) := by
              intro u v j
              rw [← eSplit.sum_comp (fun i => (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => ((v m : ℕ) : ℤ)) (eSplit.symm i)) ^ (j.1 + 1))]
              simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
            ext ⟨x, y⟩
            simp only [mem_image, mem_filter, mem_univ, true_and, and_true, mem_product, Astar]
            constructor
            · rintro ⟨t, ⟨h1, h2, hsum⟩, hgeq⟩
              have hx : (g t).1 = x := congrArg Prod.fst hgeq
              have hy : (g t).2 = y := congrArg Prod.snd hgeq
              subst hx; subst hy
              refine ⟨⟨⟨(t.1, t.2.1), h1, rfl⟩, ⟨(t.2.2.1, t.2.2.2), h2, rfl⟩⟩, ?_⟩
              intro j; dsimp only [g]; rw [hsplit_sum, hsplit_sum]; exact hsum j
            · rintro ⟨⟨⟨⟨u1, v1⟩, hu1, rfl⟩, ⟨⟨u2, v2⟩, hu2, rfl⟩⟩, hsum⟩
              refine ⟨(u1, v1, u2, v2), ⟨hu1, hu2, fun j => ?_⟩, rfl⟩
              have hj := hsum j
              rwa [hsplit_sum, hsplit_sum] at hj
          rw [← himg, card_image_of_injective _ hg_inj]
        have hA_sum : ∀ a : ∀ j : Fin k, Fin (M j),
            (∑ x ∈ Astar, ∏ i : Fin s, weylChar k M a (x i)) = Fstar a * (fAll a) ^ (s - k) := by
          intro a
          rw [Finset.sum_image (fun _ _ _ _ h => hA_inj h)]
          have hterm : ∀ p : (Fin k → Fin P) × (Fin (s - k) → Fin P),
              (∏ i : Fin s, weylChar k M a (Sum.elim (fun j => ((p.1 j : ℕ) : ℤ))
                (fun j => ((p.2 j : ℕ) : ℤ)) (eSplit.symm i))) =
              (∏ j : Fin k, weylChar k M a ((p.1 j : ℕ) : ℤ)) *
              (∏ j : Fin (s - k), weylChar k M a ((p.2 j : ℕ) : ℤ)) := fun p => by
            rw [← eSplit.prod_comp (fun i => weylChar k M a (Sum.elim (fun j => ((p.1 j : ℕ) : ℤ))
              (fun j => ((p.2 j : ℕ) : ℤ)) (eSplit.symm i)))]
            simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
          simp_rw [hterm]
          rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
          congr 1
          rw [← Fintype.prod_sum (fun (_ : Fin (s - k)) (x : Fin P) => weylChar k M a ((x : ℕ) : ℤ))]
          simp [fAll]
        have hp := parseval_tuples M hM Astar hA_fit
        rw [hA_card] at hp
        simp_rw [hA_sum, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm (s - k) 2] at hp
        exact hp
      -- Split fAll a = ∑ r : Fin p, fRes r a and apply power-mean inequality
      have hfAll_eq : ∀ a, fAll a = ∑ r : Fin p, fRes r a := by
        intro a
        dsimp only [fAll, fRes]
        let modp : Fin P → Fin p := fun x => ⟨(x : ℕ) % p, Nat.mod_lt _ hp_pos⟩
        rw [← Finset.sum_fiberwise_of_maps_to (g := modp) (t := Finset.univ) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun r _ => ?_
        congr 1; ext x; simp [resClass, modp, Fin.ext_iff]
      have hfAll_pow : ∀ a : ∀ j : Fin k, Fin (M j),
          ‖fAll a‖ ^ (2 * (s - k)) ≤
            (p : ℝ) ^ (2 * (s - k) - 1) * ∑ r : Fin p, ‖fRes r a‖ ^ (2 * (s - k)) := by
        intro a
        by_cases hsk0 : s - k = 0
        · simp [hsk0]
          have : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
          linarith
        · have hge1 : (1 : ℝ) ≤ (2 * (s - k) : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * (s - k))
          have htri : ‖fAll a‖ ≤ ∑ r : Fin p, ‖fRes r a‖ := by
            rw [hfAll_eq a]; exact norm_sum_le _ _
          have hrpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (Finset.univ : Finset (Fin p)))
            (f := fun r => ‖fRes r a‖) hge1 (fun _ _ => norm_nonneg _)
          simp only [card_univ, Fintype.card_fin] at hrpow
          have hsub : ((2 * (s - k) : ℕ) : ℝ) - 1 = ((2 * (s - k) - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]; simp
          rw [hsub, Real.rpow_natCast, Real.rpow_natCast] at hrpow
          simp_rw [Real.rpow_natCast] at hrpow
          exact (pow_le_pow_left₀ (norm_nonneg _) htri _).trans hrpow
      -- For each fixed r : Fin p, ∑_a ‖Fstar a‖^2 * ‖fRes r a‖^(2(s-k)) = (∏ M_j) * N_star_r
      have hNr_bound : ∀ r : Fin p,
          (∑ a : ∀ j : Fin k, Fin (M j), ‖Fstar a‖ ^ 2 * ‖fRes r a‖ ^ (2 * (s - k))) ≤
            (∏ j : Fin k, (M j : ℝ)) *
              ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ)) := by
        intro r
        let eSplit : (Fin k ⊕ Fin (s - k)) ≃ Fin s :=
          (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hsk.le))
        let Ar : Finset (Fin s → ℤ) :=
          (DistK ×ˢ (Finset.univ : Finset (Fin (s - k) → resClass r))).image fun t =>
            fun i => Sum.elim (fun j => ((t.1 j : ℕ) : ℤ)) (fun j => (((t.2 j).1 : ℕ) : ℤ)) (eSplit.symm i)
        have hAr_inj : Function.Injective (fun (t : (Fin k → Fin P) × (Fin (s - k) → resClass r)) =>
            fun i : Fin s => Sum.elim (fun j => ((t.1 j : ℕ) : ℤ)) (fun j => (((t.2 j).1 : ℕ) : ℤ)) (eSplit.symm i)) := by
          intro a b h
          ext j
          · have := congrFun h (eSplit (Sum.inl j)); simp at this; exact_mod_cast this
          · have := congrFun h (eSplit (Sum.inr j)); simp at this; exact_mod_cast this
        have hAr_sub : Ar ⊆ AllT.image embS := by
          intro z hz
          obtain ⟨t, _, rfl⟩ := mem_image.mp hz
          refine mem_image.mpr ⟨fun i => Sum.elim t.1 (fun j => (t.2 j).1) (eSplit.symm i), mem_univ _, ?_⟩
          ext i; dsimp only [embS]; rcases eSplit.symm i with j | j <;> rfl
        have hAr_fit : ∀ x ∈ Ar, ∀ y ∈ Ar, ∀ j : Fin k,
            |(∑ i : Fin s, (x i) ^ (j.1 + 1)) - (∑ i : Fin s, (y i) ^ (j.1 + 1))| < (M j : ℤ) :=
          fun x hx y hy j => hfit x (hAr_sub hx) y (hAr_sub hy) j
        have hAr_sum : ∀ a : ∀ j : Fin k, Fin (M j),
            (∑ x ∈ Ar, ∏ i : Fin s, weylChar k M a (x i)) = Fstar a * (fRes r a) ^ (s - k) := by
          intro a
          rw [Finset.sum_image (fun _ _ _ _ h => hAr_inj h)]
          have hterm : ∀ t : (Fin k → Fin P) × (Fin (s - k) → resClass r),
              (∏ i : Fin s, weylChar k M a (Sum.elim (fun j => ((t.1 j : ℕ) : ℤ))
                (fun j => (((t.2 j).1 : ℕ) : ℤ)) (eSplit.symm i))) =
              (∏ j : Fin k, weylChar k M a ((t.1 j : ℕ) : ℤ)) *
              (∏ j : Fin (s - k), weylChar k M a (((t.2 j).1 : ℕ) : ℤ)) := fun t => by
            rw [← eSplit.prod_comp (fun i => weylChar k M a (Sum.elim (fun j => ((t.1 j : ℕ) : ℤ))
              (fun j => (((t.2 j).1 : ℕ) : ℤ)) (eSplit.symm i)))]
            simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
          simp_rw [hterm]
          rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
          congr 1
          rw [← Fintype.prod_sum (fun (_ : Fin (s - k)) (x : resClass r) => weylChar k M a ((x.1 : ℕ) : ℤ))]
          simp only [Finset.prod_const, card_univ, Fintype.card_fin]
          congr 1
          exact Finset.sum_coe_sort (resClass r) (fun u => weylChar k M a ((u : ℕ) : ℤ))
        have hparseval_r := parseval_tuples M hM Ar hAr_fit
        simp_rw [hAr_sum, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm (s - k) 2] at hparseval_r
        rw [← hparseval_r]
        refine mul_le_mul_of_nonneg_left ?_ hprodM_pos.le
        -- Count physical solutions in Ar × Ar directly!
        let Sol_r := ((DistK ×ˢ (Finset.univ : Finset (Fin (s - k) → resClass r))) ×ˢ
            (DistK ×ˢ (Finset.univ : Finset (Fin (s - k) → resClass r)))).filter fun t =>
          ∀ j : Fin k,
            (∑ i : Fin k, ((t.1.1 i : ℕ) : ℤ) ^ (j.1 + 1)) +
              (∑ i : Fin (s - k), (((t.1.2 i).1 : ℕ) : ℤ) ^ (j.1 + 1)) =
            (∑ i : Fin k, ((t.2.1 i : ℕ) : ℤ) ^ (j.1 + 1)) +
              (∑ i : Fin (s - k), (((t.2.2 i).1 : ℕ) : ℤ) ^ (j.1 + 1))
        have hSol_eq : (((Ar ×ˢ Ar).filter fun xy =>
            ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)).card) =
            Sol_r.card := by
          let g : (((Fin k → Fin P) × (Fin (s - k) → resClass r)) ×
              ((Fin k → Fin P) × (Fin (s - k) → resClass r))) → ((Fin s → ℤ) × (Fin s → ℤ)) :=
            fun t =>
              (fun i => Sum.elim (fun j => ((t.1.1 j : ℕ) : ℤ)) (fun j => (((t.1.2 j).1 : ℕ) : ℤ)) (eSplit.symm i),
               fun i => Sum.elim (fun j => ((t.2.1 j : ℕ) : ℤ)) (fun j => (((t.2.2 j).1 : ℕ) : ℤ)) (eSplit.symm i))
          have hg_inj : Function.Injective g := fun a b h =>
            Prod.ext (hAr_inj (congrArg Prod.fst h)) (hAr_inj (congrArg Prod.snd h))
          have hsplit_sum : ∀ (u : Fin k → Fin P) (v : Fin (s - k) → resClass r) (j : Fin k),
              ∑ i : Fin s, (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i)) ^ (j.1 + 1) =
              (∑ m : Fin k, ((u m : ℕ) : ℤ) ^ (j.1 + 1)) + (∑ m : Fin (s - k), (((v m).1 : ℕ) : ℤ) ^ (j.1 + 1)) := by
            intro u v j
            rw [← eSplit.sum_comp (fun i => (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i)) ^ (j.1 + 1))]
            simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
          have himg : Sol_r.image g = ((Ar ×ˢ Ar).filter fun xy =>
              ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) := by
            ext ⟨x, y⟩
            simp only [mem_image, mem_filter, mem_product, mem_univ, and_true, Sol_r, Ar]
            constructor
            · rintro ⟨t, ⟨⟨h1, h2⟩, hsum⟩, hgeq⟩
              have hx : (g t).1 = x := congrArg Prod.fst hgeq
              have hy : (g t).2 = y := congrArg Prod.snd hgeq
              subst hx; subst hy
              refine ⟨⟨⟨t.1, h1, rfl⟩, ⟨t.2, h2, rfl⟩⟩, fun j => ?_⟩
              dsimp only [g]; rw [hsplit_sum, hsplit_sum]; exact hsum j
            · rintro ⟨⟨⟨t1, h1, rfl⟩, ⟨t2, h2, rfl⟩⟩, hsum⟩
              refine ⟨(t1, t2), ⟨⟨h1, h2⟩, fun j => ?_⟩, rfl⟩
              have hj := hsum j; rwa [hsplit_sum, hsplit_sum] at hj
          rw [← himg, card_image_of_injective _ hg_inj]
        rw [hSol_eq]
        -- Fiberwise count over (x, y) ∈ DistK × DistK:
        -- 1. x has ≤ P^k choices
        -- 2. Given x, y must satisfy p^{j+1} ∣ ∑(y_i - r)^{j+1} - ∑(x_i - r)^{j+1} (≤ k! * p^{k(k-1)/2} choices!)
        -- 3. Given (x, y), (u, v) satisfies ∑ U_m^{j+1} - ∑ V_m^{j+1} = c_j(x, y) (≤ J (s-k) k P₁ choices!)
        let ValidXY := (DistK ×ˢ DistK).filter fun xy =>
          ∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
            (∑ i : Fin k, (((xy.2 i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) -
            (∑ i : Fin k, (((xy.1 i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1))
        let projXY : (((Fin k → Fin P) × (Fin (s - k) → resClass r)) ×
            ((Fin k → Fin P) × (Fin (s - k) → resClass r))) → ((Fin k → Fin P) × (Fin k → Fin P)) :=
          fun t => (t.1.1, t.2.1)
        have hproj_mem : ∀ t ∈ Sol_r, projXY t ∈ ValidXY := by
          intro t ht
          have hmem := (mem_filter.mp ht).1
          have hsum := (mem_filter.mp ht).2
          have h1 : t.1.1 ∈ DistK := (mem_product.mp (mem_product.mp hmem).1).1
          have h2 : t.2.1 ∈ DistK := (mem_product.mp (mem_product.mp hmem).2).1
          refine mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, ?_⟩
          -- Shift by -r using power_sums_shift_iff on the combined s-tuple
          let xFull : Fin s → ℤ := fun i =>
            Sum.elim (fun j => ((t.1.1 j : ℕ) : ℤ)) (fun j => (((t.1.2 j).1 : ℕ) : ℤ)) (eSplit.symm i)
          let yFull : Fin s → ℤ := fun i =>
            Sum.elim (fun j => ((t.2.1 j : ℕ) : ℤ)) (fun j => (((t.2.2 j).1 : ℕ) : ℤ)) (eSplit.symm i)
          have hsh := (power_sums_shift_iff (k := k) xFull yFull (-(r : ℤ))).mpr (fun (j : Fin k) => by
            have hsp : ∀ (u : Fin k → Fin P) (v : Fin (s - k) → resClass r),
                ∑ i : Fin s, (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i)) ^ (j.1 + 1) =
                (∑ m : Fin k, ((u m : ℕ) : ℤ) ^ (j.1 + 1)) + (∑ m : Fin (s - k), (((v m).1 : ℕ) : ℤ) ^ (j.1 + 1)) := by
              intro u v
              rw [← eSplit.sum_comp (fun i => (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i)) ^ (j.1 + 1))]
              simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
            dsimp only [xFull, yFull]
            rw [hsp, hsp]
            exact hsum j)
          intro j
          have hj := hsh j
          have hsp_sh : ∀ (u : Fin k → Fin P) (v : Fin (s - k) → resClass r),
              ∑ i : Fin s, (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i) + -(r : ℤ)) ^ (j.1 + 1) =
              (∑ m : Fin k, (((u m : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) +
              (p : ℤ) ^ (j.1 + 1) * (∑ m : Fin (s - k), ((((v m).1 : ℕ) / p : ℕ) : ℤ) ^ (j.1 + 1)) := by
            intro u v
            rw [← eSplit.sum_comp (fun i => (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i) + -(r : ℤ)) ^ (j.1 + 1))]
            simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
              ← sub_eq_add_neg]
            congr 1
            rw [Finset.mul_sum]
            refine sum_congr rfl fun m _ => ?_
            have hmod : ((v m).1 : ℕ) % p = (r : ℕ) := (mem_filter.mp (v m).2).2
            have hdm := Nat.div_add_mod ((v m).1 : ℕ) p
            rw [hmod] at hdm
            have hdmZ : (((p * (((v m).1 : ℕ) / p) + (r : ℕ) : ℕ) : ℤ)) = (((v m).1 : ℕ) : ℤ) := by
              exact_mod_cast hdm
            simp only [Nat.cast_add, Nat.cast_mul] at hdmZ
            have hsub : (((v m).1 : ℕ) : ℤ) - (r : ℤ) = (p : ℤ) * ((((v m).1 : ℕ) / p : ℕ) : ℤ) := by
              linarith
            rw [hsub, mul_pow]
          dsimp only [xFull, yFull] at hj
          rw [hsp_sh, hsp_sh] at hj
          refine ⟨(∑ m : Fin (s - k), ((((t.1.2 m).1 : ℕ) / p : ℕ) : ℤ) ^ (j.1 + 1)) -
                  (∑ m : Fin (s - k), ((((t.2.2 m).1 : ℕ) / p : ℕ) : ℤ) ^ (j.1 + 1)), ?_⟩
          linarith
        have hfiber_uv : ∀ xy ∈ ValidXY, (Sol_r.filter fun t => projXY t = xy).card ≤ J (s - k) k P₁ := by
          intro xy hxy
          have hcong := (mem_filter.mp hxy).2
          let c : Fin k → ℤ := fun j =>
            ((∑ i : Fin k, (((xy.2 i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) -
             (∑ i : Fin k, (((xy.1 i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1))) / ((p : ℤ) ^ (j.1 + 1))
          let toUV : (((Fin k → Fin P) × (Fin (s - k) → resClass r)) ×
              ((Fin k → Fin P) × (Fin (s - k) → resClass r))) →
              ((Fin (s - k) → Fin P₁) × (Fin (s - k) → Fin P₁)) := fun t =>
            (fun m => ⟨((t.1.2 m).1 : ℕ) / p, by
                have hx := (t.1.2 m).1.2
                have h1 : P ≤ P₁ * p := by
                  dsimp only [P₁]
                  have hdm := Nat.div_add_mod (P + p - 1) p
                  have hrem := Nat.mod_lt (P + p - 1) hp_pos
                  rw [mul_comm] at hdm
                  omega
                exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (by rwa [mul_comm] at h1))⟩,
             fun m => ⟨((t.2.2 m).1 : ℕ) / p, by
                have hx := (t.2.2 m).1.2
                have h1 : P ≤ P₁ * p := by
                  dsimp only [P₁]
                  have hdm := Nat.div_add_mod (P + p - 1) p
                  have hrem := Nat.mod_lt (P + p - 1) hp_pos
                  rw [mul_comm] at hdm
                  omega
                exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (by rwa [mul_comm] at h1))⟩)
          have htoUV_inj : Set.InjOn toUV (Sol_r.filter fun t => projXY t = xy) := by
            intro t₁ ht₁ t₂ ht₂ heq
            have hp1 : projXY t₁ = xy := (mem_filter.mp ht₁).2
            have hp2 : projXY t₂ = xy := (mem_filter.mp ht₂).2
            have hx_eq : t₁.1.1 = t₂.1.1 := by rw [show t₁.1.1 = (projXY t₁).1 from rfl, hp1, ← hp2]
            have hy_eq : t₁.2.1 = t₂.2.1 := by rw [show t₁.2.1 = (projXY t₁).2 from rfl, hp1, ← hp2]
            have hu_eq : t₁.1.2 = t₂.1.2 := by
              ext m
              have hdiv : ((t₁.1.2 m).1 : ℕ) / p = ((t₂.1.2 m).1 : ℕ) / p :=
                congrArg (fun z => (z.1 m : ℕ)) heq
              have hm1 : ((t₁.1.2 m).1 : ℕ) % p = (r : ℕ) := (mem_filter.mp (t₁.1.2 m).2).2
              have hm2 : ((t₂.1.2 m).1 : ℕ) % p = (r : ℕ) := (mem_filter.mp (t₂.1.2 m).2).2
              have hd1 := Nat.div_add_mod ((t₁.1.2 m).1 : ℕ) p
              have hd2 := Nat.div_add_mod ((t₂.1.2 m).1 : ℕ) p
              rw [← hd1, ← hd2, hdiv, hm1, hm2]
            have hv_eq : t₁.2.2 = t₂.2.2 := by
              ext m
              have hdiv : ((t₁.2.2 m).1 : ℕ) / p = ((t₂.2.2 m).1 : ℕ) / p :=
                congrArg (fun z => (z.2 m : ℕ)) heq
              have hm1 : ((t₁.2.2 m).1 : ℕ) % p = (r : ℕ) := (mem_filter.mp (t₁.2.2 m).2).2
              have hm2 : ((t₂.2.2 m).1 : ℕ) % p = (r : ℕ) := (mem_filter.mp (t₂.2.2 m).2).2
              have hd1 := Nat.div_add_mod ((t₁.2.2 m).1 : ℕ) p
              have hd2 := Nat.div_add_mod ((t₂.2.2 m).1 : ℕ) p
              rw [← hd1, ← hd2, hdiv, hm1, hm2]
            exact Prod.ext (Prod.ext hx_eq hu_eq) (Prod.ext hy_eq hv_eq)
          have himg_sub : ((Sol_r.filter fun t => projXY t = xy).image toUV) ⊆
              ((Finset.univ : Finset ((Fin (s - k) → Fin P₁) × (Fin (s - k) → Fin P₁))).filter fun uv =>
                ∀ j : Fin k, (∑ m : Fin (s - k), ((uv.1 m : ℕ) : ℤ) ^ (j.1 + 1)) -
                  (∑ m : Fin (s - k), ((uv.2 m : ℕ) : ℤ) ^ (j.1 + 1)) = c j) := by
            intro uv huv
            obtain ⟨t, ht, rfl⟩ := mem_image.mp huv
            have htSol := (mem_filter.mp ht).1
            have hpt : projXY t = xy := (mem_filter.mp ht).2
            have hsum := (mem_filter.mp htSol).2
            refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
            -- Shift by -r again
            let xFull : Fin s → ℤ := fun i =>
              Sum.elim (fun j => ((t.1.1 j : ℕ) : ℤ)) (fun j => (((t.1.2 j).1 : ℕ) : ℤ)) (eSplit.symm i)
            let yFull : Fin s → ℤ := fun i =>
              Sum.elim (fun j => ((t.2.1 j : ℕ) : ℤ)) (fun j => (((t.2.2 j).1 : ℕ) : ℤ)) (eSplit.symm i)
            have hsh := (power_sums_shift_iff (k := k) xFull yFull (-(r : ℤ))).mpr (fun (j' : Fin k) => by
              have hsp : ∀ (u : Fin k → Fin P) (v : Fin (s - k) → resClass r),
                  ∑ i : Fin s, (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i)) ^ (j'.1 + 1) =
                  (∑ m : Fin k, ((u m : ℕ) : ℤ) ^ (j'.1 + 1)) + (∑ m : Fin (s - k), (((v m).1 : ℕ) : ℤ) ^ (j'.1 + 1)) := by
                intro u v
                rw [← eSplit.sum_comp (fun i => (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i)) ^ (j'.1 + 1))]
                simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
              dsimp only [xFull, yFull]; rw [hsp, hsp]; exact hsum j')
            have hj := hsh j
            have hsp_sh : ∀ (u : Fin k → Fin P) (v : Fin (s - k) → resClass r),
                ∑ i : Fin s, (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i) + -(r : ℤ)) ^ (j.1 + 1) =
                (∑ m : Fin k, (((u m : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) +
                (p : ℤ) ^ (j.1 + 1) * (∑ m : Fin (s - k), ((((v m).1 : ℕ) / p : ℕ) : ℤ) ^ (j.1 + 1)) := by
              intro u v
              rw [← eSplit.sum_comp (fun i => (Sum.elim (fun m => ((u m : ℕ) : ℤ)) (fun m => (((v m).1 : ℕ) : ℤ)) (eSplit.symm i) + -(r : ℤ)) ^ (j.1 + 1))]
              simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
                ← sub_eq_add_neg]
              congr 1
              rw [Finset.mul_sum]
              refine sum_congr rfl fun m _ => ?_
              have hmod : ((v m).1 : ℕ) % p = (r : ℕ) := (mem_filter.mp (v m).2).2
              have hdm := Nat.div_add_mod ((v m).1 : ℕ) p
              rw [hmod] at hdm
              have hdmZ : (((p * (((v m).1 : ℕ) / p) + (r : ℕ) : ℕ) : ℤ)) = (((v m).1 : ℕ) : ℤ) := by
                exact_mod_cast hdm
              simp only [Nat.cast_add, Nat.cast_mul] at hdmZ
              have hsub : (((v m).1 : ℕ) : ℤ) - (r : ℤ) = (p : ℤ) * ((((v m).1 : ℕ) / p : ℕ) : ℤ) := by
                linarith
              rw [hsub, mul_pow]
            dsimp only [xFull, yFull] at hj
            rw [hsp_sh, hsp_sh] at hj
            have ht1 : t.1.1 = xy.1 := congrArg Prod.fst hpt
            have ht2 : t.2.1 = xy.2 := congrArg Prod.snd hpt
            rw [ht1, ht2] at hj
            have hmul : (p : ℤ) ^ (j.1 + 1) *
                ((∑ m : Fin (s - k), ((((t.1.2 m).1 : ℕ) / p : ℕ) : ℤ) ^ (j.1 + 1)) -
                 (∑ m : Fin (s - k), ((((t.2.2 m).1 : ℕ) / p : ℕ) : ℤ) ^ (j.1 + 1))) =
                (p : ℤ) ^ (j.1 + 1) * c j := by
              rw [Int.mul_ediv_cancel' (hcong j)]
              linarith
            exact mul_left_cancel₀ (pow_ne_zero (j.1 + 1) (Int.natCast_ne_zero.mpr hp.ne_zero)) hmul
          calc (Sol_r.filter fun t => projXY t = xy).card
              = ((Sol_r.filter fun t => projXY t = xy).image toUV).card :=
                (card_image_of_injOn htoUV_inj).symm
            _ ≤ _ := card_le_card himg_sub
            _ ≤ J (s - k) k P₁ := card_shifted_solutions_le_J c
        have hValid_card : ValidXY.card ≤ P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := by
          have hfib : ∀ x ∈ DistK, (ValidXY.filter fun xy => xy.1 = x).card ≤
              k.factorial * p ^ (k * (k - 1) / 2) := by
            intro x _
            have hsub : ((ValidXY.filter fun xy => xy.1 = x).image Prod.snd) ⊆
                ((Finset.univ : Finset (Fin k → Fin P)).filter fun y =>
                  (∀ i j : Fin k, i ≠ j → (y i : ℕ) % p ≠ (y j : ℕ) % p) ∧
                  (∀ j : Fin k, ((p : ℤ) ^ (j.1 + 1)) ∣
                    (∑ i : Fin k, (((y i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)) -
                    (∑ i : Fin k, (((x i : ℕ) : ℤ) - (r : ℤ)) ^ (j.1 + 1)))) := by
              intro y hy
              obtain ⟨xy, hxy, rfl⟩ := mem_image.mp hy
              have hxyV := (mem_filter.mp hxy).1
              have hx1 : xy.1 = x := (mem_filter.mp hxy).2
              have hyD : xy.2 ∈ DistK := (mem_product.mp (mem_filter.mp hxyV).1).2
              have hcong := (mem_filter.mp hxyV).2
              rw [hx1] at hcong
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hyD).2, hcong⟩
            calc (ValidXY.filter fun xy => xy.1 = x).card
                = ((ValidXY.filter fun xy => xy.1 = x).image Prod.snd).card :=
                  (card_image_of_injOn (fun a ha b hb h2 =>
                    Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h2)).symm
              _ ≤ _ := card_le_card hsub
              _ ≤ k.factorial * p ^ (k * (k - 1) / 2) :=
                  hensel_shifted_box_card_le hk hp hkp hPpk r.2 _
          calc ValidXY.card = ∑ x ∈ DistK, (ValidXY.filter fun xy => xy.1 = x).card :=
                Finset.card_eq_sum_card_fiberwise (fun xy hxy => (mem_product.mp (mem_filter.mp hxy).1).1)
            _ ≤ ∑ _x ∈ DistK, (k.factorial * p ^ (k * (k - 1) / 2)) := sum_le_sum hfib
            _ = DistK.card * (k.factorial * p ^ (k * (k - 1) / 2)) := by simp
            _ ≤ P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) :=
                Nat.mul_le_mul_right _ ((card_le_card (subset_univ _)).trans (by simp))
        have hSol_card : Sol_r.card ≤ P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k P₁ := by
          calc Sol_r.card = ∑ xy ∈ ValidXY, (Sol_r.filter fun t => projXY t = xy).card :=
                Finset.card_eq_sum_card_fiberwise hproj_mem
            _ ≤ ∑ _xy ∈ ValidXY, J (s - k) k P₁ := sum_le_sum hfiber_uv
            _ = ValidXY.card * J (s - k) k P₁ := by simp
            _ ≤ P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k P₁ :=
                Nat.mul_le_mul_right _ hValid_card
        have hSol_R : (Sol_r.card : ℝ) ≤
            (k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ) := by
          have : (Sol_r.card : ℝ) ≤
              ((P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k P₁ : ℕ) : ℝ) := by
            exact_mod_cast hSol_card
          push_cast at this
          linarith
        exact hSol_R
      -- Combine hfAll_pow and hNr_bound
      have htot : (∏ j : Fin k, (M j : ℝ)) * (N_star : ℝ) ≤
          (∏ j : Fin k, (M j : ℝ)) *
            ((k.factorial : ℝ) * (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ)) := by
        rw [hNstar_freq]
        calc ∑ a : ∀ j : Fin k, Fin (M j), ‖Fstar a‖ ^ 2 * ‖fAll a‖ ^ (2 * (s - k))
            ≤ ∑ a : ∀ j : Fin k, Fin (M j), ‖Fstar a‖ ^ 2 *
                ((p : ℝ) ^ (2 * (s - k) - 1) * ∑ r : Fin p, ‖fRes r a‖ ^ (2 * (s - k))) :=
              sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfAll_pow a) (sq_nonneg _)
          _ = (p : ℝ) ^ (2 * (s - k) - 1) *
                ∑ r : Fin p, ∑ a : ∀ j : Fin k, Fin (M j), ‖Fstar a‖ ^ 2 * ‖fRes r a‖ ^ (2 * (s - k)) := by
              have h1 : ∑ a : ∀ j : Fin k, Fin (M j), ‖Fstar a‖ ^ 2 *
                  ((p : ℝ) ^ (2 * (s - k) - 1) * ∑ r : Fin p, ‖fRes r a‖ ^ (2 * (s - k))) =
                  ∑ a : ∀ j : Fin k, Fin (M j), ∑ r : Fin p,
                    (p : ℝ) ^ (2 * (s - k) - 1) * (‖Fstar a‖ ^ 2 * ‖fRes r a‖ ^ (2 * (s - k))) := by
                refine sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine sum_congr rfl fun r _ => by ring
              rw [h1, Finset.sum_comm, Finset.mul_sum]
              refine sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          _ ≤ (p : ℝ) ^ (2 * (s - k) - 1) *
                ∑ _r : Fin p, (∏ j : Fin k, (M j : ℝ)) *
                  ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hNr_bound r) (by positivity)
          _ = (∏ j : Fin k, (M j : ℝ)) *
                ((k.factorial : ℝ) * ((p : ℝ) ^ (2 * (s - k) - 1) * (p : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2)) *
                  (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ)) := by
              simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ = (∏ j : Fin k, (M j : ℝ)) *
                ((k.factorial : ℝ) * (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ)) := by
              have hpow : (p : ℝ) ^ (2 * (s - k) - 1) * (p : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) =
                  (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega), ← pow_add]
              rw [hpow]
      exact le_of_mul_le_mul_left htot hprodM_pos
    have hNgood_R : (N_good : ℝ) ≤ (s : ℝ) ^ (2 * k) * (N_star : ℝ) := by
      exact_mod_cast hNgood_le
    calc (N_good : ℝ) ≤ (s : ℝ) ^ (2 * k) * (N_star : ℝ) := hNgood_R
      _ ≤ (s : ℝ) ^ (2 * k) * ((k.factorial : ℝ) * (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) *
            (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hNstar_bound (by positivity)
      _ = (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) *
            (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ) := by ring
  have hcomb : (∏ j : Fin k, (M j : ℝ)) * (J s k P : ℝ) ≤
      (∏ j : Fin k, (M j : ℝ)) *
        (2 * ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s) ^ 2 * (J s k P₁ : ℝ) +
         2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) *
           (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ)) := by
    calc (∏ j : Fin k, (M j : ℝ)) * (J s k P : ℝ)
        ≤ 2 * (∑ a : ∀ j : Fin k, Fin (M j), ‖Fset BadT a‖ ^ 2) +
          2 * (∑ a : ∀ j : Fin k, Fin (M j), ‖Fset GoodT a‖ ^ 2) := hJ_split
      _ ≤ 2 * ((∏ j : Fin k, (M j : ℝ)) *
            (((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s) ^ 2 * (J s k P₁ : ℝ))) +
          2 * ((∏ j : Fin k, (M j : ℝ)) *
            ((s : ℝ) ^ (2 * k) * (k.factorial : ℝ) *
              (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hBad_bound zero_le_two)
            (mul_le_mul_of_nonneg_left hGood_bound zero_le_two)
      _ = _ := by ring
  exact le_of_mul_le_mul_left hcomb hprodM_pos

/-- Elementary exponential bound: `(1 + 1 / (4 * s)) ^ (2 * s) ≤ 2` for `s ≥ 1`. -/
private lemma one_add_inv_pow_le_two {s : ℕ} (hs : 1 ≤ s) :
    (1 + 1 / (4 * (s : ℝ))) ^ (2 * s) ≤ 2 := by
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hle : 1 + 1 / (4 * (s : ℝ)) ≤ Real.exp (1 / (4 * (s : ℝ))) := by
    linarith [Real.add_one_le_exp (1 / (4 * (s : ℝ)))]
  calc (1 + 1 / (4 * (s : ℝ))) ^ (2 * s)
      ≤ (Real.exp (1 / (4 * (s : ℝ)))) ^ (2 * s) := pow_le_pow_left₀ (by positivity) hle _
    _ = Real.exp (((2 * s : ℕ) : ℝ) * (1 / (4 * (s : ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (1 / 2) := by
        congr 1; push_cast; field_simp [hspos.ne']; ring
    _ ≤ 2 := by
        have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have h2 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]

set_option maxHeartbeats 1200000 in
/-- Vinogradov's Mean Value Theorem (classical `p`-adic recursion):
    for `k ≥ 4`, `l : ℕ`, `s = k^2 + k * l`, and `P ≥ 1`:
    `J(s, k, P) ≤ (4 * s) ^ (4 * k^2 * l + 8 * k^3) * P ^ (2s - k(k+1)/2 + (k(k+1)/2)*(1 - 1/k)^l)`. -/
theorem vinogradov_mvt {k : ℕ} (hk : 4 ≤ k) :
    ∀ (l P : ℕ), 1 ≤ P →
      let s := k ^ 2 + k * l
      (J s k P : ℝ) ≤
        ((4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3)) *
        (P : ℝ) ^ (2 * (s : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2 +
          (((k * (k + 1) : ℕ) : ℝ) / 2) * (1 - 1 / (k : ℝ)) ^ l) := by
  intro l
  induction l with
  | zero =>
    intro P hP s
    have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
    have hs_pos : 1 ≤ s := by dsimp [s]; nlinarith
    have hC_ge1 : (1 : ℝ) ≤ (4 * (s : ℝ)) ^ (4 * k ^ 2 * 0 + 8 * k ^ 3) := by
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs_pos
      exact one_le_pow₀ (by linarith)
    have hexp : 2 * (s : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2 +
        (((k * (k + 1) : ℕ) : ℝ) / 2) * (1 - 1 / (k : ℝ)) ^ 0 = ((2 * s : ℕ) : ℝ) := by
      simp
    rw [hexp, Real.rpow_natCast]
    calc (J s k P : ℝ) ≤ (P : ℝ) ^ (2 * s) := by exact_mod_cast J_triv s k P
      _ = 1 * (P : ℝ) ^ (2 * s) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC_ge1 (by positivity)
  | succ l ihl =>
    intro P
    induction P using Nat.strong_induction_on with
    | h P ihP =>
      intro hP
      let s := k ^ 2 + k * (l + 1)
      let s₀ := k ^ 2 + k * l
      have hs_eq : s = s₀ + k := by dsimp [s, s₀]; ring
      have hs_sub : s - k = s₀ := by omega
      have hsk_strict : k < s := by dsimp [s]; nlinarith
      have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
      have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
      have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have hkpos : (0 : ℝ) < k := by linarith
      have hspos : (16 : ℝ) ≤ s := by
        have : 16 ≤ s := by dsimp [s]; nlinarith
        exact_mod_cast this
      let Δ : ℝ := ((k * (k + 1) : ℕ) : ℝ) / 2
      have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; positivity
      have h1mk : 0 ≤ 1 - 1 / (k : ℝ) := by
        have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hkpos.le
        linarith
      have h1mk_le1 : 1 - 1 / (k : ℝ) ≤ 1 := by
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith
      let δ₁ : ℝ := Δ * (1 - 1 / (k : ℝ)) ^ (l + 1)
      let δ₀ : ℝ := Δ * (1 - 1 / (k : ℝ)) ^ l
      have hδ₁_le : δ₁ ≤ Δ := by
        dsimp only [δ₁]
        exact mul_le_of_le_one_right hΔ_nn (pow_le_one₀ h1mk h1mk_le1)
      have hδ₀_le : δ₀ ≤ Δ := by
        dsimp only [δ₀]
        exact mul_le_of_le_one_right hΔ_nn (pow_le_one₀ h1mk h1mk_le1)
      have hδ₁_nn : 0 ≤ δ₁ := by dsimp [δ₁]; positivity
      have hδ₀_nn : 0 ≤ δ₀ := by dsimp [δ₀]; positivity
      let C₁ : ℝ := (4 * (s : ℝ)) ^ (4 * k ^ 2 * (l + 1) + 8 * k ^ 3)
      let C₀ : ℝ := (4 * (s₀ : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3)
      change (J s k P : ℝ) ≤ C₁ * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁)
      -- Split into Small P vs Large P
      by_cases hPsmall : (P : ℝ) < (4 * (s : ℝ)) ^ (4 * l + 8 * k)
      · -- Small P: trivial bound J s k P ≤ P^{2s}
        have hΔ_le_k2 : Δ ≤ (k : ℝ) ^ 2 := by
          dsimp only [Δ]; push_cast; nlinarith
        have hgap : Δ - δ₁ ≤ (k : ℝ) ^ 2 := by linarith
        have hgap_nn : 0 ≤ Δ - δ₁ := by linarith
        have hP_gap : (P : ℝ) ^ (Δ - δ₁) ≤ C₁ := by
          calc (P : ℝ) ^ (Δ - δ₁)
              ≤ ((4 * (s : ℝ)) ^ (4 * l + 8 * k)) ^ (Δ - δ₁) :=
                Real.rpow_le_rpow hPpos.le hPsmall.le hgap_nn
            _ ≤ ((4 * (s : ℝ)) ^ (4 * l + 8 * k)) ^ ((k : ℝ) ^ 2) := by
                have hbase1 : (1 : ℝ) ≤ (4 * (s : ℝ)) ^ (4 * l + 8 * k) :=
                  one_le_pow₀ (by linarith)
                exact Real.rpow_le_rpow_of_exponent_le hbase1 hgap
            _ = (4 * (s : ℝ)) ^ (((4 * l + 8 * k : ℕ) : ℝ) * ((k ^ 2 : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
                push_cast; rfl
            _ = (4 * (s : ℝ)) ^ ((4 * l + 8 * k) * k ^ 2) := by
                rw [← Nat.cast_mul, Real.rpow_natCast]
            _ ≤ C₁ := by
                dsimp only [C₁]
                have hexp_le : (4 * l + 8 * k) * k ^ 2 ≤ 4 * k ^ 2 * (l + 1) + 8 * k ^ 3 := by
                  nlinarith
                exact pow_le_pow_right₀ (by linarith) hexp_le
        calc (J s k P : ℝ) ≤ (P : ℝ) ^ (2 * s) := by exact_mod_cast J_triv s k P
          _ = (P : ℝ) ^ ((2 * (s : ℝ))) := by rw [← Real.rpow_natCast]; push_cast; rfl
          _ = (P : ℝ) ^ (Δ - δ₁) * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) := by
              rw [← Real.rpow_add hPpos]; congr 1; ring
          _ ≤ C₁ * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) :=
              mul_le_mul_of_nonneg_right hP_gap (Real.rpow_nonneg hPpos.le _)
      · -- Large P: P ≥ (4 * s) ^ (4 * l + 8 * k)
        push Not at hPsmall
        -- Pick prime p ∈ (Q, 2Q] with Q = ⌈P^{1/k}⌉ via Bertrand's postulate
        let Q : ℕ := Nat.ceil ((P : ℝ) ^ (1 / (k : ℝ)))
        have hP_rpow_ge : (4 * (s : ℝ)) ^ (4 * (l : ℝ) / (k : ℝ) + 8) ≤ (P : ℝ) ^ (1 / (k : ℝ)) := by
          have h1 := Real.rpow_le_rpow (by positivity) hPsmall (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h1
          have hexp : ((4 * l + 8 * k : ℕ) : ℝ) * (1 / (k : ℝ)) = 4 * (l : ℝ) / (k : ℝ) + 8 := by
            push_cast; field_simp [hkpos.ne']
          rwa [hexp] at h1
        have hP_rpow_ge4 : (4 * (s : ℝ)) ^ 8 ≤ (P : ℝ) ^ (1 / (k : ℝ)) := by
          refine le_trans ?_ hP_rpow_ge
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by
            have : (0 : ℝ) ≤ 4 * (l : ℝ) / (k : ℝ) := by positivity
            push_cast; linarith)
        have hQ_ge : (P : ℝ) ^ (1 / (k : ℝ)) ≤ (Q : ℝ) := Nat.le_ceil _
        have hQ_pos : 1 ≤ Q := by
          have : (1 : ℝ) ≤ (Q : ℝ) := by
            have h48 : (1 : ℝ) ≤ (4 * (s : ℝ)) ^ 8 := one_le_pow₀ (by linarith)
            linarith
          exact_mod_cast this
        obtain ⟨p, hp_prime, hQp, hp2Q⟩ := Nat.exists_prime_lt_and_le_two_mul Q (by omega)
        have hkp : k < p := by
          have h1 : (k : ℝ) < (4 * (s : ℝ)) ^ 8 := by
            have hs_ge_k : (k : ℝ) ≤ s := by
              have : k ≤ s := by dsimp [s]; nlinarith
              exact_mod_cast this
            have h4s : (4 : ℝ) * s ≤ (4 * (s : ℝ)) ^ 8 := le_self_pow₀ (by linarith) (by omega)
            linarith
          have h2 : (k : ℝ) < (p : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le h1 hP_rpow_ge4)
            (hQ_ge.trans (by exact_mod_cast hQp.le))
          exact_mod_cast h2
        have hPpk : P ≤ p ^ k := by
          have h1 : (P : ℝ) ≤ (Q : ℝ) ^ k := by
            have := pow_le_pow_left₀ (Real.rpow_nonneg hPpos.le _) hQ_ge k
            rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le] at this
            have hinv : 1 / (k : ℝ) * (k : ℝ) = 1 := one_div_mul_cancel hkpos.ne'
            rw [hinv, Real.rpow_one] at this
            exact this
          have h2 : (Q : ℝ) ^ k ≤ (p : ℝ) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hQp.le) k
          exact_mod_cast (h1.trans h2)
        have hp_le_3 : (p : ℝ) ≤ 3 * (P : ℝ) ^ (1 / (k : ℝ)) := by
          have hQ_lt : (Q : ℝ) < (P : ℝ) ^ (1 / (k : ℝ)) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hPpos.le _)
          have h2Q : (p : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hp2Q
          have h2le : (2 : ℝ) ≤ (P : ℝ) ^ (1 / (k : ℝ)) := by
            have h48 : (2 : ℝ) ≤ (4 * (s : ℝ)) ^ 8 := by
              calc (2 : ℝ) ≤ 4 * (s : ℝ) := by linarith
                _ ≤ (4 * (s : ℝ)) ^ 8 := le_self_pow₀ (by linarith) (by omega)
            linarith
          linarith
        have hp_ge_rpow : (P : ℝ) ^ (1 / (k : ℝ)) ≤ (p : ℝ) :=
          hQ_ge.trans (by exact_mod_cast hQp.le)
        let P₁ : ℕ := (P + p - 1) / p
        have hP₁_pos : 1 ≤ P₁ := by
          dsimp only [P₁]
          exact Nat.div_pos (by omega) hp_prime.pos
        have hP₁_lt : P₁ < P := by
          dsimp only [P₁]
          have hp2 : 2 ≤ p := hp_prime.two_le
          have hP2 : 2 ≤ P := by
            have : (2 : ℝ) ≤ (P : ℝ) := by
              have h1 : (2 : ℝ) ≤ (4 * (s : ℝ)) ^ (4 * l + 8 * k) := by
                calc (2 : ℝ) ≤ 4 * (s : ℝ) := by linarith
                  _ ≤ (4 * (s : ℝ)) ^ (4 * l + 8 * k) := le_self_pow₀ (by linarith) (by omega)
              linarith
            exact_mod_cast this
          have hmul : P + p ≤ p * P := by nlinarith
          exact Nat.div_lt_of_lt_mul (by omega)
        have hP₁_le : (P₁ : ℝ) ≤ (1 + 1 / (4 * (s : ℝ))) * ((P : ℝ) / (p : ℝ)) := by
          have hP₁_up : (P₁ : ℝ) ≤ (P : ℝ) / (p : ℝ) + 1 := by
            have h1 : P₁ * p ≤ P + p - 1 := Nat.div_mul_le_self (P + p - 1) p
            have h2 : (P₁ : ℝ) * (p : ℝ) ≤ (P : ℝ) + (p : ℝ) := by
              have h1' : P₁ * p ≤ P + p := by omega
              exact_mod_cast h1'
            have hpposR : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
            rw [le_iff_lt_or_eq] at h2
            rw [div_add_one hpposR.ne', le_div_iff₀ hpposR]
            rcases h2 with hlt | heq <;> linarith
          -- Show 1 ≤ (1 / (4 * s)) * (P / p), i.e., 4 * s * p ≤ P
          have h4sp : 4 * (s : ℝ) * (p : ℝ) ≤ (P : ℝ) := by
            have hP_ge_p3 : (P : ℝ) ^ (1 / (k : ℝ)) * (P : ℝ) ^ (1 / (k : ℝ)) ≤ (P : ℝ) := by
              rw [← Real.rpow_add hPpos]
              have hexp : 1 / (k : ℝ) + 1 / (k : ℝ) ≤ 1 := by
                have h2k : 2 / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by linarith)
                have hsum : 1 / (k : ℝ) + 1 / (k : ℝ) = 2 / (k : ℝ) := by ring
                linarith
              simpa using Real.rpow_le_rpow_of_exponent_le hP1 hexp
            have h4s3 : 12 * (s : ℝ) ≤ (P : ℝ) ^ (1 / (k : ℝ)) := by
              have h1 : 12 * (s : ℝ) ≤ (4 * (s : ℝ)) ^ 8 := by
                have h4s2 : (4 * (s : ℝ)) ^ 2 ≤ (4 * (s : ℝ)) ^ 8 :=
                  pow_le_pow_right₀ (by linarith) (by omega)
                nlinarith
              linarith
            nlinarith [Real.rpow_nonneg hPpos.le (1 / (k : ℝ))]
          have hpposR : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
          have h1le : 1 ≤ (1 / (4 * (s : ℝ))) * ((P : ℝ) / (p : ℝ)) := by
            rw [one_div_mul_eq_div, div_div, one_le_div (by positivity)]
            linarith [h4sp]
          linarith
        -- Apply J_padic_step!
        have hstep := J_padic_step (s := s) (k := k) (P := P) (p := p)
          (by omega) hsk_strict hP hp_prime hkp hPpk
        change (J s k P : ℝ) ≤
          2 * ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s) ^ 2 * (J s k P₁ : ℝ) +
          2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) *
            (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ) at hstep
        -- Bound Term 1 (Bad) ≤ (1/2) * C₁ * P^{2s - Δ + δ₁} using ihP
        have hTerm1 : 2 * ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s) ^ 2 * (J s k P₁ : ℝ) ≤
            (1 / 2) * C₁ * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) := by
          have hihP := ihP P₁ hP₁_lt hP₁_pos
          change (J s k P₁ : ℝ) ≤ C₁ * (P₁ : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) at hihP
          have hE_pos : 0 ≤ 2 * (s : ℝ) - Δ + δ₁ := by
            have : Δ ≤ (k : ℝ) ^ 2 := by dsimp [Δ]; push_cast; nlinarith
            have hsk2 : (k : ℝ) ^ 2 ≤ s := by
              have : k ^ 2 ≤ s := by dsimp [s]; omega
              exact_mod_cast this
            linarith
          have hE_le2s : 2 * (s : ℝ) - Δ + δ₁ ≤ (2 * s : ℕ) := by
            push_cast; linarith
          have hP₁_pow : (P₁ : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) ≤
              2 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ + δ₁) := by
            calc (P₁ : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁)
                ≤ ((1 + 1 / (4 * (s : ℝ))) * ((P : ℝ) / (p : ℝ))) ^ (2 * (s : ℝ) - Δ + δ₁) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hP₁_le hE_pos
              _ = (1 + 1 / (4 * (s : ℝ))) ^ (2 * (s : ℝ) - Δ + δ₁) *
                  ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ + δ₁) :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ ≤ (1 + 1 / (4 * (s : ℝ))) ^ ((2 * s : ℕ) : ℝ) *
                  ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ + δ₁) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
                  exact Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) ≤ 1 / (4 * (s : ℝ)) by positivity]) hE_le2s
              _ ≤ 2 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ + δ₁) := by
                  rw [Real.rpow_natCast]
                  exact mul_le_mul_of_nonneg_right (one_add_inv_pow_le_two (by dsimp [s]; nlinarith))
                    (Real.rpow_nonneg (by positivity) _)
          have hpposR : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
          have hp_exp_le : (p : ℝ) ^ (2 * (k - 1)) / (p : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) ≤
              ((p : ℝ) ^ (k ^ 2))⁻¹ := by
            rw [div_le_iff₀ (Real.rpow_pos_of_pos hpposR _), inv_mul_eq_div,
              le_div_iff₀ (pow_pos hpposR _), ← pow_add, ← Real.rpow_natCast]
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_le) ?_
            have h1 : (2 * (k - 1) + k ^ 2 : ℕ) = k ^ 2 + 2 * k - 2 := by omega
            have h2 : ((2 * (k - 1) + k ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 + 2 * (k : ℝ) - 2 := by
              rw [h1, Nat.cast_sub (by nlinarith)]; push_cast; linarith
            have hΔ_eq : Δ = (k : ℝ) * ((k : ℝ) + 1) / 2 := by dsimp [Δ]; push_cast; ring
            have hsk2 : (k : ℝ) ^ 2 ≤ s := by
              have : k ^ 2 ≤ s := by dsimp [s]; omega
              exact_mod_cast this
            nlinarith
          have hp_k2_ge : 8 * ((k - 1 : ℕ) : ℝ) ^ (2 * s) ≤ (p : ℝ) ^ (k ^ 2) := by
            have h1 : (4 * (s : ℝ)) ^ (4 * (l : ℝ) / (k : ℝ) + 8) ≤ (p : ℝ) :=
              hP_rpow_ge.trans hp_ge_rpow
            have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ (k ^ 2 : ℕ) by positivity)
            rw [← Real.rpow_mul (by linarith), Real.rpow_natCast] at h2
            have hexp : (4 * (l : ℝ) / (k : ℝ) + 8) * ((k ^ 2 : ℕ) : ℝ) = ((4 * k * l + 8 * k ^ 2 : ℕ) : ℝ) := by
              push_cast; field_simp [hkpos.ne']
            rw [hexp, Real.rpow_natCast] at h2
            have hle_exp : 2 * s + 1 ≤ 4 * k * l + 8 * k ^ 2 := by dsimp [s]; nlinarith
            have hk_le_4s : ((k - 1 : ℕ) : ℝ) ≤ 4 * (s : ℝ) := by
              have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
              have : k - 1 ≤ 4 * s := by dsimp [s]; omega
              exact_mod_cast this
            calc 8 * ((k - 1 : ℕ) : ℝ) ^ (2 * s)
                ≤ (4 * (s : ℝ)) * (4 * (s : ℝ)) ^ (2 * s) :=
                  mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_4s _)
                    (by positivity) (by linarith)
              _ = (4 * (s : ℝ)) ^ (2 * s + 1) := by rw [pow_succ']
              _ ≤ (4 * (s : ℝ)) ^ (4 * k * l + 8 * k ^ 2) := pow_le_pow_right₀ (by linarith) hle_exp
              _ ≤ (p : ℝ) ^ (k ^ 2) := h2
          calc 2 * ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s) ^ 2 * (J s k P₁ : ℝ)
              ≤ 2 * ((p : ℝ) ^ (2 * (k - 1)) * ((k - 1 : ℕ) : ℝ) ^ (2 * s)) *
                  (C₁ * (2 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s : ℝ) - Δ + δ₁))) := by
                have hsq : ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ s) ^ 2 =
                    (p : ℝ) ^ (2 * (k - 1)) * ((k - 1 : ℕ) : ℝ) ^ (2 * s) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - 1) 2, mul_comm s 2]
                rw [hsq]
                refine mul_le_mul_of_nonneg_left (hihP.trans (mul_le_mul_of_nonneg_left hP₁_pow (by dsimp [C₁]; positivity)))
                  (by positivity)
            _ = (4 * ((k - 1 : ℕ) : ℝ) ^ (2 * s) * ((p : ℝ) ^ (2 * (k - 1)) / (p : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁))) *
                  (C₁ * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁)) := by
                rw [Real.div_rpow hPpos.le hpposR.le]; ring
            _ ≤ (4 * ((k - 1 : ℕ) : ℝ) ^ (2 * s) * ((p : ℝ) ^ (k ^ 2))⁻¹) *
                  (C₁ * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_exp_le (by positivity))
                  (mul_nonneg (by dsimp [C₁]; positivity) (Real.rpow_nonneg hPpos.le _))
            _ ≤ (1 / 2) * (C₁ * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁)) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by dsimp [C₁]; positivity) (Real.rpow_nonneg hPpos.le _))
                rw [mul_inv_le_iff₀ (pow_pos hpposR _)]
                linarith
            _ = (1 / 2) * C₁ * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) := by ring
        -- Bound Term 2 (Good) ≤ (1/2) * C₁ * P^{2s - Δ + δ₁} using ihl
        have hTerm2 : 2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) *
            (p : ℝ) ^ (2 * (s - k) + k * (k - 1) / 2) * (P : ℝ) ^ k * (J (s - k) k P₁ : ℝ) ≤
            (1 / 2) * C₁ * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) := by
          rw [hs_sub]
          have hihl := ihl P₁ hP₁_pos
          change (J s₀ k P₁ : ℝ) ≤ C₀ * (P₁ : ℝ) ^ (2 * (s₀ : ℝ) - Δ + δ₀) at hihl
          have hE₀_pos : 0 ≤ 2 * (s₀ : ℝ) - Δ + δ₀ := by
            have : Δ ≤ (k : ℝ) ^ 2 := by dsimp [Δ]; push_cast; nlinarith
            have hsk2 : (k : ℝ) ^ 2 ≤ s₀ := by
              have : k ^ 2 ≤ s₀ := by dsimp [s₀]; omega
              exact_mod_cast this
            linarith
          have hE₀_le2s : 2 * (s₀ : ℝ) - Δ + δ₀ ≤ (2 * s : ℕ) := by
            have : (s₀ : ℝ) ≤ s := by exact_mod_cast (by omega : s₀ ≤ s)
            push_cast; linarith
          have hP₁_pow : (P₁ : ℝ) ^ (2 * (s₀ : ℝ) - Δ + δ₀) ≤
              2 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s₀ : ℝ) - Δ + δ₀) := by
            calc (P₁ : ℝ) ^ (2 * (s₀ : ℝ) - Δ + δ₀)
                ≤ ((1 + 1 / (4 * (s : ℝ))) * ((P : ℝ) / (p : ℝ))) ^ (2 * (s₀ : ℝ) - Δ + δ₀) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hP₁_le hE₀_pos
              _ = (1 + 1 / (4 * (s : ℝ))) ^ (2 * (s₀ : ℝ) - Δ + δ₀) *
                  ((P : ℝ) / (p : ℝ)) ^ (2 * (s₀ : ℝ) - Δ + δ₀) :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ ≤ (1 + 1 / (4 * (s : ℝ))) ^ ((2 * s : ℕ) : ℝ) *
                  ((P : ℝ) / (p : ℝ)) ^ (2 * (s₀ : ℝ) - Δ + δ₀) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
                  exact Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) ≤ 1 / (4 * (s : ℝ)) by positivity]) hE₀_le2s
              _ ≤ 2 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s₀ : ℝ) - Δ + δ₀) := by
                  rw [Real.rpow_natCast]
                  exact mul_le_mul_of_nonneg_right (one_add_inv_pow_le_two (by dsimp [s]; nlinarith))
                    (Real.rpow_nonneg (by positivity) _)
          have hpposR : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
          -- Exact exponent identity: p^{2s₀ + k(k-1)/2} * P^k * (P/p)^{2s₀ - Δ + δ₀}
          --   = P^{2s - k - Δ + δ₀} * p^{k^2 - δ₀}
          have hk_even : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
            have h2 : 2 ∣ k * (k - 1) := by
              rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact ⟨t * (t + t - 1), by ring⟩
              · refine ⟨(2 * t + 1) * t, ?_⟩
                have hsub : 2 * t + 1 - 1 = 2 * t := by omega
                rw [hsub]; ring
            have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) * 2 = ((k * (k - 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.div_mul_cancel h2
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at hcast
            push_cast at hcast; linarith
          have hcomb_P_p : (p : ℝ) ^ (2 * s₀ + k * (k - 1) / 2) * (P : ℝ) ^ k *
              ((P : ℝ) / (p : ℝ)) ^ (2 * (s₀ : ℝ) - Δ + δ₀) =
              (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) - Δ + δ₀) * (p : ℝ) ^ ((k : ℝ) ^ 2 - δ₀) := by
            rw [Real.div_rpow hPpos.le hpposR.le, ← Real.rpow_natCast (p : ℝ),
              ← Real.rpow_natCast (P : ℝ)]
            have hP_comb : (P : ℝ) ^ (k : ℝ) * (P : ℝ) ^ (2 * (s₀ : ℝ) - Δ + δ₀) =
                (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) - Δ + δ₀) := by
              rw [← Real.rpow_add hPpos]
              congr 1
              have hs_cast : (s : ℝ) = (s₀ : ℝ) + (k : ℝ) := by exact_mod_cast hs_eq
              linarith
            have hp_comb : (p : ℝ) ^ ((2 * s₀ + k * (k - 1) / 2 : ℕ) : ℝ) /
                (p : ℝ) ^ (2 * (s₀ : ℝ) - Δ + δ₀) = (p : ℝ) ^ ((k : ℝ) ^ 2 - δ₀) := by
              rw [← Real.rpow_sub hpposR]
              congr 1
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hk_even]
              have hΔ_eq : Δ = (k : ℝ) * ((k : ℝ) + 1) / 2 := by dsimp [Δ]; push_cast; ring
              linarith
            calc (p : ℝ) ^ ((2 * s₀ + k * (k - 1) / 2 : ℕ) : ℝ) * (P : ℝ) ^ (k : ℝ) *
                  ((P : ℝ) ^ (2 * (s₀ : ℝ) - Δ + δ₀) / (p : ℝ) ^ (2 * (s₀ : ℝ) - Δ + δ₀))
                = ((P : ℝ) ^ (k : ℝ) * (P : ℝ) ^ (2 * (s₀ : ℝ) - Δ + δ₀)) *
                  ((p : ℝ) ^ ((2 * s₀ + k * (k - 1) / 2 : ℕ) : ℝ) / (p : ℝ) ^ (2 * (s₀ : ℝ) - Δ + δ₀)) := by ring
              _ = _ := by rw [hP_comb, hp_comb]
          have hk2_sub_δ₀ : 0 ≤ (k : ℝ) ^ 2 - δ₀ := by
            have : Δ ≤ (k : ℝ) ^ 2 := by dsimp [Δ]; push_cast; nlinarith
            linarith
          have hp_pow_le : (p : ℝ) ^ ((k : ℝ) ^ 2 - δ₀) ≤
              (3 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - δ₀ / (k : ℝ)) := by
            calc (p : ℝ) ^ ((k : ℝ) ^ 2 - δ₀)
                ≤ (3 * (P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - δ₀) :=
                  Real.rpow_le_rpow hpposR.le hp_le_3 hk2_sub_δ₀
              _ = (3 : ℝ) ^ ((k : ℝ) ^ 2 - δ₀) * ((P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - δ₀) :=
                  Real.mul_rpow (by norm_num) (Real.rpow_nonneg hPpos.le _)
              _ ≤ (3 : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) * ((P : ℝ) ^ (1 / (k : ℝ))) ^ ((k : ℝ) ^ 2 - δ₀) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Real.rpow_nonneg hPpos.le _) _)
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
              _ = (3 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - δ₀ / (k : ℝ)) := by
                  rw [Real.rpow_natCast, ← Real.rpow_mul hPpos.le]
                  congr 2
                  field_simp [hkpos.ne']
          have hP_final : (P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) - Δ + δ₀) * (P : ℝ) ^ ((k : ℝ) - δ₀ / (k : ℝ)) =
              (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) := by
            rw [← Real.rpow_add hPpos]
            congr 1
            have hδ_step : δ₁ = δ₀ - δ₀ / (k : ℝ) := by
              dsimp only [δ₁, δ₀]; rw [pow_succ]; ring
            linarith
          have hconst_le : 4 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 2) * C₀ ≤
              (1 / 2) * C₁ := by
            have hC₀_le : C₀ ≤ (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) :=
              pow_le_pow_left₀ (by positivity) (by
                have : (s₀ : ℝ) ≤ s := by exact_mod_cast (by omega : s₀ ≤ s)
                linarith) _
            have hfac_le : (k.factorial : ℝ) ≤ (4 * (s : ℝ)) ^ k := by
              have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
              have h2 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast h1
              have h3 : (k : ℝ) ≤ 4 * (s : ℝ) := by
                have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
                have : k ≤ 4 * s := by dsimp [s]; omega
                exact_mod_cast this
              exact h2.trans (pow_le_pow_left₀ hkpos.le h3 k)
            have h3_le : (3 : ℝ) ^ (k ^ 2) ≤ (4 * (s : ℝ)) ^ (k ^ 2) :=
              pow_le_pow_left₀ (by norm_num) (by linarith) _
            have hs2k_le : (s : ℝ) ^ (2 * k) ≤ (4 * (s : ℝ)) ^ (2 * k) :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
            have h8_le : (8 : ℝ) ≤ (4 * (s : ℝ)) ^ 1 := by simp; linarith
            have hsum_exp : 1 + 2 * k + k + k ^ 2 + (4 * k ^ 2 * l + 8 * k ^ 3) ≤
                4 * k ^ 2 * (l + 1) + 8 * k ^ 3 := by
              have h1 : 1 + 3 * k + k ^ 2 ≤ 4 * k ^ 2 := by nlinarith [hk]
              rw [mul_add, mul_one]; omega
            have h8prod : 8 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 2) * C₀ ≤ C₁ := by
              have hm1 : 8 * (s : ℝ) ^ (2 * k) ≤ (4 * (s : ℝ)) ^ 1 * (4 * (s : ℝ)) ^ (2 * k) :=
                mul_le_mul h8_le hs2k_le (by positivity) (by positivity)
              have hm2 : 8 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) ≤
                  (4 * (s : ℝ)) ^ 1 * (4 * (s : ℝ)) ^ (2 * k) * (4 * (s : ℝ)) ^ k :=
                mul_le_mul hm1 hfac_le (by positivity) (by positivity)
              have hm3 : 8 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 2) ≤
                  (4 * (s : ℝ)) ^ 1 * (4 * (s : ℝ)) ^ (2 * k) * (4 * (s : ℝ)) ^ k * (4 * (s : ℝ)) ^ (k ^ 2) :=
                mul_le_mul hm2 h3_le (by positivity) (by positivity)
              have hm4 : 8 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 2) * C₀ ≤
                  (4 * (s : ℝ)) ^ 1 * (4 * (s : ℝ)) ^ (2 * k) * (4 * (s : ℝ)) ^ k *
                    (4 * (s : ℝ)) ^ (k ^ 2) * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) :=
                mul_le_mul hm3 hC₀_le (by dsimp [C₀]; positivity) (by positivity)
              calc 8 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 2) * C₀
                  ≤ (4 * (s : ℝ)) ^ 1 * (4 * (s : ℝ)) ^ (2 * k) * (4 * (s : ℝ)) ^ k *
                    (4 * (s : ℝ)) ^ (k ^ 2) * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) := hm4
                _ = (4 * (s : ℝ)) ^ (1 + 2 * k + k + k ^ 2 + (4 * k ^ 2 * l + 8 * k ^ 3)) := by
                    simp only [pow_add]
                _ ≤ C₁ := pow_le_pow_right₀ (by linarith) hsum_exp
            linarith
          calc 2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) *
                (p : ℝ) ^ (2 * s₀ + k * (k - 1) / 2) * (P : ℝ) ^ k * (J s₀ k P₁ : ℝ)
              ≤ 2 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) *
                (p : ℝ) ^ (2 * s₀ + k * (k - 1) / 2) * (P : ℝ) ^ k *
                (C₀ * (2 * ((P : ℝ) / (p : ℝ)) ^ (2 * (s₀ : ℝ) - Δ + δ₀))) :=
                mul_le_mul_of_nonneg_left (hihl.trans (mul_le_mul_of_nonneg_left hP₁_pow (by dsimp [C₀]; positivity)))
                  (by positivity)
            _ = (4 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * C₀) *
                ((p : ℝ) ^ (2 * s₀ + k * (k - 1) / 2) * (P : ℝ) ^ k *
                  ((P : ℝ) / (p : ℝ)) ^ (2 * (s₀ : ℝ) - Δ + δ₀)) := by ring
            _ = (4 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * C₀) *
                ((P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) - Δ + δ₀) * (p : ℝ) ^ ((k : ℝ) ^ 2 - δ₀)) := by
                rw [hcomb_P_p]
            _ ≤ (4 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * C₀) *
                ((P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) - Δ + δ₀) *
                  ((3 : ℝ) ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - δ₀ / (k : ℝ)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp_pow_le (Real.rpow_nonneg hPpos.le _))
                  (by dsimp [C₀]; positivity)
            _ = (4 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 2) * C₀) *
                ((P : ℝ) ^ (2 * (s : ℝ) - (k : ℝ) - Δ + δ₀) * (P : ℝ) ^ ((k : ℝ) - δ₀ / (k : ℝ))) := by ring
            _ = (4 * (s : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 2) * C₀) *
                (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) := by rw [hP_final]
            _ ≤ (1 / 2) * C₁ * (P : ℝ) ^ (2 * (s : ℝ) - Δ + δ₁) :=
                mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hPpos.le _)
        linarith [hstep, hTerm1, hTerm2]

end

end OMA.Erdos377M2

end

section

namespace OMA.Erdos377M3

open Finset Real Complex OMA.Erdos377M2
open scoped BigOperators

noncomputable section

/-- Lipschitz bound `‖e(x) - 1‖ ≤ 2π |x|`. -/
lemma norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h1 : e x - 1 = Complex.exp (↑(Real.pi * x) * Complex.I) *
      (Complex.exp (↑(Real.pi * x) * Complex.I) - Complex.exp (-(↑(Real.pi * x) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2
    dsimp only [e]; push_cast; ring
  have h2 : Complex.exp (↑(Real.pi * x) * Complex.I) - Complex.exp (-(↑(Real.pi * x) * Complex.I)) =
      (2 * Real.sin (Real.pi * x) : ℂ) * Complex.I := by
    rw [show -(↑(Real.pi * x) * Complex.I) = ↑(-(Real.pi * x)) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one]
  rw [show (2 * (Real.sin (Real.pi * x) : ℂ)) = ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (Real.pi * x)| ≤ 2 * |Real.pi * x| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num)
    _ = 2 * Real.pi * |x| := by rw [abs_mul, abs_of_pos Real.pi_pos]; ring

/-- Lipschitz bound `‖e(x) - e(y)‖ ≤ 2π |x - y|`. -/
lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add, add_sub_cancel]
  rw [h, norm_mul, norm_e, one_mul]
  exact norm_e_sub_one_le (x - y)

/-- Discrete Abel summation on `Finset.range (m + 1)`. -/
lemma abel_sum_range_succ (m : ℕ) (w g : ℕ → ℂ) :
    ∑ y ∈ range (m + 1), w y * g y =
      w m * (∑ y ∈ range (m + 1), g y) -
      ∑ t ∈ range m, (w (t + 1) - w t) * (∑ y ∈ range (t + 1), g y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun t => (w (t + 1) - w t) * _),
      sum_range_succ (fun y => g y) (m + 1)]
    ring

/-- Exact finite geometric-series expansion of `1 / (x + y)` up to degree `k`. -/
private lemma log_taylor {v : ℝ} (hv : 0 ≤ v) (hv2 : v ≤ 1 / 2) (k : ℕ) :
    |Real.log (1 + v) -
      ∑ j : Fin k, (-1 : ℝ) ^ j.1 * v ^ (j.1 + 1) / (j.1 + 1 : ℕ)| ≤
      2 * v ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hn : ‖(v : ℂ)‖ = v := Complex.norm_of_nonneg hv
  have hc : Complex.log (1 + (v : ℂ)) = (Real.log (1 + v) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_log (by linarith)]
  have he : Complex.logTaylor (k + 1) (v : ℂ) =
      ((∑ j : Fin k, (-1 : ℝ) ^ j.1 * v ^ (j.1 + 1) / (j.1 + 1 : ℕ) : ℝ) : ℂ) := by
    unfold Complex.logTaylor
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero, Complex.ofReal_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => (((-1 : ℝ) ^ j * v ^ (j+1) / (j+1 : ℕ) : ℝ) : ℂ)) k]
    refine Finset.sum_congr rfl fun j hj => ?_
    push_cast
    rw [show j + 1 + 1 = j + 2 by omega, pow_add]
    norm_num
  have h := Complex.norm_log_sub_logTaylor_le k (z := (v : ℂ)) (by rw [hn]; linarith)
  rw [hc, he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hn] at h
  push_cast at h ⊢
  refine h.trans ?_
  have hi : (1 - v)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-v)]
    linarith
  rw [mul_comm (2:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)

private lemma log_polynomial_error {M x y k : ℕ} {a : ℝ} (hM : 100 ≤ M)
    (hx : M ≤ x) (hy : y < M.sqrt) (hk : 16 ≤ k)
    (ha : 0 < a) (ha' : a ≤ (M : ℝ) ^ ((k : ℝ) / 2)) :
    ‖e (a * Real.log (x + y : ℕ)) -
      e (a * Real.log x) * e (∑ j : Fin k,
        ((-1 : ℝ) ^ j.1 * a / (((j.1 + 1 : ℕ) : ℝ) * (x : ℝ) ^ (j.1 + 1))) *
          (y : ℝ) ^ (j.1 + 1))‖ ≤ 1 / (M.sqrt : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hYpos : (0 : ℝ) < M.sqrt := by exact_mod_cast (Nat.sqrt_pos.mpr (by omega : 0 < M))
  have hY : (M.sqrt : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have h : (M.sqrt : ℝ) ^ (2 : ℕ) ≤ (M : ℝ) := by exact_mod_cast Nat.sqrt_le' M
    have ht := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le] at ht
    simpa using ht
  let v : ℝ := y / x
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hvm : v ≤ (M : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hMy : (y : ℝ) ≤ (M.sqrt : ℝ) := by exact_mod_cast hy.le
    have hMx : (M : ℝ) ≤ x := by exact_mod_cast hx
    dsimp [v]
    calc
      _ ≤ (M : ℝ) ^ ((1 : ℝ) / 2) / M :=
        div_le_div₀ (by positivity) (hMy.trans hY) hMpos hMx
      _ = (M : ℝ) ^ ((1 : ℝ) / 2) / (M : ℝ)^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hMpos]; norm_num
  have hv10 : v ≤ 1 / 10 := by
    refine hvm.trans ?_
    have h := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 100 by norm_num)
      (show (100 : ℝ) ≤ M by exact_mod_cast hM) (show (-(1 : ℝ) / 2) ≤ 0 by norm_num)
    refine h.trans_eq ?_
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hxv : ((x + y : ℕ) : ℝ) = x * (1 + v) := by
    push_cast
    dsimp [v]
    field_simp
  rw [hxv, Real.log_mul hxpos.ne' (by linarith), ← e_add, mul_add]
  refine (norm_e_sub_e_le _ _).trans ?_
  rw [add_sub_add_left_eq_sub]
  have hpoly :
      ∑ j : Fin k, ((-1 : ℝ) ^ j.1 * a / (((j.1 + 1 : ℕ) : ℝ) * (x : ℝ) ^ (j.1 + 1))) *
          (y : ℝ) ^ (j.1 + 1) =
        a * ∑ j : Fin k, (-1 : ℝ) ^ j.1 * v ^ (j.1 + 1) / (j.1 + 1 : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp [v]
    rw [div_pow]
    ring
  rw [hpoly, ← mul_sub, abs_mul, abs_of_pos ha]
  have hrem := log_taylor hv (by linarith) k
  have hpow : a * v ^ (k + 1) ≤ (M : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc
      _ ≤ (M : ℝ) ^ ((k : ℝ) / 2) * ((M : ℝ) ^ (-(1 : ℝ) / 2)) ^ (k + 1) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le, ← Real.rpow_add hMpos]
        congr 1
        push_cast
        ring
  have hinv : (M : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / (M.sqrt : ℝ) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hMpos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le hYpos hY
  have hpi : 4 * Real.pi ≤ 20 := by linarith [Real.pi_lt_four]
  -- A smaller Taylor degree is sufficient when the height is near the length.
  have hden : 5 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ k + 1)
  have hquarter : v ≤ 1 / 10 := hv10
  -- The extra factor from the Taylor remainder is absorbed by taking a larger degree.
  calc
    _ ≤ 2 * Real.pi * (a * (2 * v ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) := by gcongr
    _ = (4 * Real.pi / ((k + 1 : ℕ) : ℝ)) * (a * v ^ (k + 1)) := by ring
    _ ≤ _ := by
      have hkbig : 16 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ k + 1)
      have hd : 4 * Real.pi / ((k + 1 : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Real.pi_lt_four]) (by positivity)
      exact mul_le_of_le_one_left (by positivity) hd |>.trans (hpow.trans hinv)

private lemma good_coefficient {M B k : ℕ} {a : ℝ}
    (hM : 100 ≤ M) (hlo : M ≤ B) (hhi : B ≤ 2 * M) (hk : 16 ≤ k)
    (ha : (M : ℝ) ^ ((3 : ℝ) / 4) ≤ a) (ha' : a ≤ (M : ℝ) ^ ((k : ℝ) / 2)) :
    ∃ r : Fin k, let u := a / (B : ℝ) ^ (r.1 + 2)
      u ≤ (B : ℝ) ^ (-(1 : ℝ) / 2) ∧
        (if r.1 = 0 then (1 / 4 : ℝ) * (M : ℝ) ^ (-(5 : ℝ) / 4)
          else (B : ℝ) ^ (-(3 : ℝ) / 2)) ≤ u := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hBp : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hBM : (M : ℝ) ≤ B := by exact_mod_cast hlo
  have hBB : (B : ℝ) ≤ 2 * M := by exact_mod_cast hhi
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hap : 0 < a := (Real.rpow_pos_of_pos hMp _).trans_le ha
  let f (j : ℕ) := a / (B : ℝ) ^ (j + 2)
  let d := (B : ℝ) ^ (-(1 : ℝ) / 2)
  have hkbd : f (k - 1) ≤ d := by
    have hnum : a ≤ (B : ℝ) ^ ((k : ℝ) / 2) :=
      ha'.trans (Real.rpow_le_rpow hMp.le hBM (by positivity))
    calc
      _ ≤ (B : ℝ) ^ ((k : ℝ) / 2) / (B : ℝ) ^ (k - 1 + 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = (B : ℝ) ^ ((k : ℝ) / 2 - ((k - 1 + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hBp]
      _ ≤ d := by
        apply Real.rpow_le_rpow_of_exponent_le hB1
        rw [show k - 1 + 2 = k + 1 by omega]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
  classical
  have hex : ∃ j, j < k ∧ f j ≤ d := ⟨k - 1, by omega, hkbd⟩
  let j := Nat.find hex
  have hj : j < k ∧ f j ≤ d := Nat.find_spec hex
  refine ⟨⟨j, hj.1⟩, hj.2, ?_⟩
  change (if j = 0 then _ else _) ≤ f j
  by_cases hjz : j = 0
  · rw [if_pos hjz, hjz]
    dsimp [f]
    calc
      _ = (M : ℝ) ^ ((3 : ℝ) / 4) / (2 * (M : ℝ)) ^ (2 : ℕ) := by
        rw [mul_pow, div_mul_eq_div_div_swap, ← Real.rpow_natCast (M : ℝ), ← Real.rpow_sub hMp]
        norm_num
        ring
      _ ≤ _ := by
        exact div_le_div₀ (by positivity) ha (by positivity) (pow_le_pow_left₀ hBp.le hBB 2)
  · rw [if_neg hjz]
    have hprev : ¬ (j - 1 < k ∧ f (j - 1) ≤ d) := Nat.find_min hex (by omega)
    have hprev' : d < f (j - 1) := lt_of_not_ge (fun h => hprev ⟨by omega, h⟩)
    have hh := div_le_div_of_nonneg_right hprev'.le hBp.le
    have hfd : f (j - 1) / (B : ℝ) = f j := by
      dsimp [f]
      rw [div_div, ← pow_succ]
      congr 2
      omega
    rw [hfd] at hh
    calc
      _ = d / (B : ℝ)^(1 : ℝ) := by dsimp [d]; rw [← Real.rpow_sub hBp]; norm_num
      _ = d / B := by rw [Real.rpow_one]
      _ ≤ _ := hh

lemma inv_pow_sub_bounds {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) (m : ℕ) :
    (m : ℝ) * (x₂ - x₁) * x₁ ^ (m - 1) / (x₁ ^ m * x₂ ^ m) ≤ 1 / x₁ ^ m - 1 / x₂ ^ m ∧
    1 / x₁ ^ m - 1 / x₂ ^ m ≤ (m : ℝ) * (x₂ - x₁) * x₂ ^ (m - 1) / (x₁ ^ m * x₂ ^ m) := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hle
  have hden : 0 < x₁ ^ m * x₂ ^ m := by positivity
  have hdiff : 1 / x₁ ^ m - 1 / x₂ ^ m = (x₂ ^ m - x₁ ^ m) / (x₁ ^ m * x₂ ^ m) := by
    field_simp [pow_ne_zero m hx₁.ne', pow_ne_zero m hx₂.ne']
  rw [hdiff]
  have hgeom : x₂ ^ m - x₁ ^ m = (x₂ - x₁) * ∑ i ∈ range m, x₂ ^ i * x₁ ^ (m - 1 - i) := by
    rw [mul_comm, geom_sum₂_mul]
  constructor
  · refine div_le_div_of_nonneg_right ?_ hden.le
    rw [hgeom]
    have hsum : (m : ℝ) * x₁ ^ (m - 1) ≤ ∑ i ∈ range m, x₂ ^ i * x₁ ^ (m - 1 - i) := by
      calc (m : ℝ) * x₁ ^ (m - 1) = ∑ _i ∈ range m, x₁ ^ (m - 1) := by simp
        _ ≤ ∑ i ∈ range m, x₂ ^ i * x₁ ^ (m - 1 - i) := sum_le_sum fun i hi => by
            have him : i ≤ m - 1 := by have := mem_range.mp hi; omega
            calc x₁ ^ (m - 1) = x₁ ^ (i + (m - 1 - i)) := by congr 1; omega
              _ = x₁ ^ i * x₁ ^ (m - 1 - i) := pow_add _ _ _
              _ ≤ x₂ ^ i * x₁ ^ (m - 1 - i) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx₁.le hle i) (by positivity)
    have : (x₂ - x₁) * ((m : ℝ) * x₁ ^ (m - 1)) ≤ (x₂ - x₁) * ∑ i ∈ range m, x₂ ^ i * x₁ ^ (m - 1 - i) :=
      mul_le_mul_of_nonneg_left hsum (by linarith)
    linarith
  · refine div_le_div_of_nonneg_right ?_ hden.le
    rw [hgeom]
    have hsum : ∑ i ∈ range m, x₂ ^ i * x₁ ^ (m - 1 - i) ≤ (m : ℝ) * x₂ ^ (m - 1) := by
      calc ∑ i ∈ range m, x₂ ^ i * x₁ ^ (m - 1 - i)
          ≤ ∑ _i ∈ range m, x₂ ^ (m - 1) := sum_le_sum fun i hi => by
            have him : i ≤ m - 1 := by have := mem_range.mp hi; omega
            calc x₂ ^ i * x₁ ^ (m - 1 - i)
                ≤ x₂ ^ i * x₂ ^ (m - 1 - i) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₁.le hle _) (by positivity)
              _ = x₂ ^ (i + (m - 1 - i)) := (pow_add _ _ _).symm
              _ = x₂ ^ (m - 1) := by congr 1; omega
        _ = (m : ℝ) * x₂ ^ (m - 1) := by simp
    have : (x₂ - x₁) * ∑ i ∈ range m, x₂ ^ i * x₁ ^ (m - 1 - i) ≤ (x₂ - x₁) * ((m : ℝ) * x₂ ^ (m - 1)) :=
      mul_le_mul_of_nonneg_left hsum (by linarith)
    linarith
set_option maxHeartbeats 1600000 in
/-- Single-block Vinogradov-Korobov exponential sum bound on `[M₀, M₀ + L')`
    where `M ≤ M₀ ≤ 2 * M` and `L' ≤ L = M / (4 * k)`. -/
private lemma block_log_sum_bound
    {M M₀ L' k l : ℕ} {α : ℝ}
    (hM : 100 ≤ M) (hM₀_lo : M ≤ M₀) (hM₀_hi : M₀ ≤ 2 * M)
    (hL' : L' ≤ M / (4 * k))
    (hk : 16 ≤ k) (hl : 1 ≤ l)
    (hα_lo : (M : ℝ) ^ ((3 : ℝ) / 4) ≤ α)
    (hα_hi : α ≤ (M : ℝ) ^ ((k : ℝ) / 2))
    (hkY : 16 * k ≤ Nat.sqrt M) :
    let L := M / (4 * k)
    let s := k ^ 2 + k * l
    let Y := Nat.sqrt M
    let δ : ℝ := ((k * (k + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (k : ℝ)) ^ l
    ‖∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)‖ ≤
      2 * (L : ℝ) * ((4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ))) + 1 / (Y : ℝ)) +
      2 * (Y : ℝ) := by
  classical
  intro L s Y δ
  have hY_ge_10 : 10 ≤ Y := by
    have : 100 ≤ M := hM
    exact Nat.le_sqrt.mpr (by omega)
  have hY_pos : 0 < Y := by omega
  have hY_Rpos : (0 : ℝ) < Y := by exact_mod_cast hY_pos
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM₀pos : (0 : ℝ) < M₀ := by exact_mod_cast (by omega : 0 < M₀)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hs_ge16 : 16 ≤ s := by dsimp [s]; nlinarith
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hY2_le_M : Y ^ 2 ≤ M := by simpa [sq] using Nat.sqrt_le M
  have hM_lt_Y1 : M < (Y + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt M
  have hY_le_sqrtM : (Y : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (Y : ℝ) ^ (2 : ℕ) ≤ (M : ℝ) := by exact_mod_cast hY2_le_M
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
    simpa using h2
  have hL_ge_4Y : 4 * Y ≤ L := by
    dsimp only [L]
    have h1 : 4 * Y * (4 * k) ≤ Y ^ 2 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)).mpr (h1.trans hY2_le_M)
  have hL_pos : 1 ≤ L := by omega
  have hL_Rpos : (0 : ℝ) < L := by exact_mod_cast hL_pos
  -- Step 1: Shift by y ∈ range Y and average
  have hshift_y : ∀ y ∈ range Y,
      ‖(∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)) -
       (∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log (x + y : ℕ)))‖ ≤ 2 * (Y : ℝ) := by
    intro y hy
    have hyY : y < Y := mem_range.mp hy
    have hreidx : ∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log (x + y : ℕ)) =
        ∑ z ∈ Ico (M₀ + y) (M₀ + L' + y), e (α * Real.log z : ℝ) := by
      refine Finset.sum_bij (fun x _ => x + y) ?_ ?_ ?_ ?_
      · intro x hx; rw [mem_Ico] at hx ⊢; omega
      · intro a _ b _ h; omega
      · intro z hz; rw [mem_Ico] at hz; exact ⟨z - y, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x _; rfl
    rw [hreidx]
    let A := Ico M₀ (M₀ + L')
    let B := Ico (M₀ + y) (M₀ + L' + y)
    have hdiff : (∑ x ∈ A, e (α * Real.log x : ℝ)) - (∑ z ∈ B, e (α * Real.log z : ℝ)) =
        (∑ x ∈ A \ B, e (α * Real.log x : ℝ)) - (∑ z ∈ B \ A, e (α * Real.log z : ℝ)) := by
      have hA : ∑ x ∈ A, e (α * Real.log x : ℝ) = (∑ x ∈ A \ B, e (α * Real.log x : ℝ)) + (∑ x ∈ A ∩ B, e (α * Real.log x : ℝ)) := by
        rw [← Finset.sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
      have hB : ∑ z ∈ B, e (α * Real.log z : ℝ) = (∑ z ∈ B \ A, e (α * Real.log z : ℝ)) + (∑ z ∈ B ∩ A, e (α * Real.log z : ℝ)) := by
        rw [← Finset.sum_union (disjoint_sdiff_inter B A), sdiff_union_inter]
      rw [hA, hB, inter_comm B A]; ring
    rw [hdiff]
    have hAB_sub : A \ B ⊆ Ico M₀ (M₀ + y) := by
      intro x hx; rw [mem_sdiff, mem_Ico, mem_Ico] at hx; rw [mem_Ico]; omega
    have hBA_sub : B \ A ⊆ Ico (M₀ + L') (M₀ + L' + y) := by
      intro z hz; rw [mem_sdiff, mem_Ico, mem_Ico] at hz; rw [mem_Ico]; omega
    have h1 : ‖∑ x ∈ A \ B, e (α * Real.log x : ℝ)‖ ≤ y := by
      calc ‖∑ x ∈ A \ B, e (α * Real.log x : ℝ)‖ ≤ ∑ x ∈ A \ B, ‖e (α * Real.log x : ℝ)‖ := norm_sum_le _ _
        _ = ((A \ B).card : ℝ) := by simp [norm_e]
        _ ≤ ((Ico M₀ (M₀ + y)).card : ℝ) := by exact_mod_cast card_le_card hAB_sub
        _ = y := by simp
    have h2 : ‖∑ z ∈ B \ A, e (α * Real.log z : ℝ)‖ ≤ y := by
      calc ‖∑ z ∈ B \ A, e (α * Real.log z : ℝ)‖ ≤ ∑ z ∈ B \ A, ‖e (α * Real.log z : ℝ)‖ := norm_sum_le _ _
        _ = ((B \ A).card : ℝ) := by simp [norm_e]
        _ ≤ ((Ico (M₀ + L') (M₀ + L' + y)).card : ℝ) := by exact_mod_cast card_le_card hBA_sub
        _ = y := by simp
    have hyR : (y : ℝ) ≤ Y := by exact_mod_cast hyY.le
    calc ‖(∑ x ∈ A \ B, e (α * Real.log x : ℝ)) - (∑ z ∈ B \ A, e (α * Real.log z : ℝ))‖
        ≤ ‖∑ x ∈ A \ B, e (α * Real.log x : ℝ)‖ + ‖∑ z ∈ B \ A, e (α * Real.log z : ℝ)‖ := norm_sub_le _ _
      _ ≤ 2 * (Y : ℝ) := by linarith
  have havg : ‖∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)‖ ≤
      (1 / (Y : ℝ)) * (∑ x ∈ Ico M₀ (M₀ + L'), ‖∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))‖) +
      2 * (Y : ℝ) := by
    have hsum_eq : ((Y : ℂ)) * (∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)) =
        (∑ x ∈ Ico M₀ (M₀ + L'), ∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))) +
        (∑ y ∈ range Y, ((∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)) -
          (∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log (x + y : ℕ))))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, Finset.sum_comm]
      ring
    have hnorm := congrArg norm hsum_eq
    rw [norm_mul, Complex.norm_natCast] at hnorm
    have hbd : (Y : ℝ) * ‖∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)‖ ≤
        (∑ x ∈ Ico M₀ (M₀ + L'), ‖∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))‖) +
        (Y : ℝ) * (2 * (Y : ℝ)) := by
      rw [hnorm]
      calc ‖(∑ x ∈ Ico M₀ (M₀ + L'), ∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))) +
            (∑ y ∈ range Y, ((∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)) -
              (∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log (x + y : ℕ)))))‖
          ≤ ‖∑ x ∈ Ico M₀ (M₀ + L'), ∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))‖ +
            ‖∑ y ∈ range Y, ((∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)) -
              (∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log (x + y : ℕ))))‖ := norm_add_le _ _
        _ ≤ (∑ x ∈ Ico M₀ (M₀ + L'), ‖∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))‖) +
            (∑ y ∈ range Y, ‖(∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)) -
              (∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log (x + y : ℕ)))‖) :=
            add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
        _ ≤ (∑ x ∈ Ico M₀ (M₀ + L'), ‖∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))‖) +
            (∑ _y ∈ range Y, (2 * (Y : ℝ))) :=
            add_le_add le_rfl (sum_le_sum hshift_y)
        _ = (∑ x ∈ Ico M₀ (M₀ + L'), ‖∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))‖) +
            (Y : ℝ) * (2 * (Y : ℝ)) := by simp
    have hdiv := div_le_div_of_nonneg_right hbd hY_Rpos.le
    rw [mul_div_cancel_left₀ _ hY_Rpos.ne', add_div, mul_div_cancel_left₀ _ hY_Rpos.ne',
      ← one_div_mul_eq_div] at hdiv
    exact hdiv
  -- Step 2: Geometric series expansion removes remainder R(x,y) with total error ≤ 1 per x!
  let β (x : ℕ) (j : Fin k) : ℝ :=
    (-1 : ℝ) ^ j.1 * α / (((j.1 + 1 : ℕ) : ℝ) * (x : ℝ) ^ (j.1 + 1))
  let polySum (x : ℕ) : ℂ := ∑ y ∈ range Y, e (∑ j : Fin k, β x j * (y : ℝ) ^ (j.1 + 1))
  have hpoly_bound : ∀ x ∈ Ico M₀ (M₀ + L'),
      ‖∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))‖ ≤ ‖polySum x‖ + 1 := by
    intro x hx
    have hxM : M ≤ x := hM₀_lo.trans (mem_Ico.mp hx).1
    have hdiff : ‖(∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))) -
        e (α * Real.log x) * polySum x‖ ≤ 1 := by
      rw [show polySum x = ∑ y ∈ range Y, e (∑ j : Fin k, β x j * (y : ℝ) ^ (j.1 + 1)) by rfl,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc
        _ ≤ _ := norm_sum_le _ _
        _ ≤ ∑ _y ∈ range Y, 1 / (Y : ℝ) := Finset.sum_le_sum fun y hy =>
          log_polynomial_error hM hxM (mem_range.mp hy) hk hα_pos hα_hi
        _ = 1 := by simp [hY_Rpos.ne']
    have hone : ‖e (α * Real.log x) * polySum x‖ = ‖polySum x‖ := by rw [norm_mul, norm_e, one_mul]
    linarith [norm_le_norm_sub_add (∑ y ∈ range Y, e (α * Real.log (x + y : ℕ)))
      (e (α * Real.log x) * polySum x)]
  -- Step 3: Discrete grid G_j = 8 * s * Y^(j+1) and rounding a(x) : ∀ j : Fin k, Fin (G j)
  let G : Fin k → ℕ := fun j => 8 * s * Y ^ (j.1 + 1)
  have hG_pos : ∀ j : Fin k, 1 ≤ G j := fun j => by
    dsimp only [G]
    have h1 : 1 ≤ Y ^ (j.1 + 1) := one_le_pow₀ hY_pos
    nlinarith
  have hG_Rpos : ∀ j : Fin k, (0 : ℝ) < G j := fun j => by
    exact_mod_cast (by have := hG_pos j; omega : 0 < G j)
  let aOf (x : ℕ) : ∀ j : Fin k, Fin (G j) := fun j =>
    ⟨((Int.floor ((G j : ℝ) * β x j)).emod (G j : ℤ)).toNat, by
      have hGj : (0 : ℤ) < (G j : ℤ) := by exact_mod_cast (by have := hG_pos j; omega : 0 < G j)
      have hnn : 0 ≤ (Int.floor ((G j : ℝ) * β x j)).emod (G j : ℤ) := Int.emod_nonneg _ hGj.ne'
      have hlt : (Int.floor ((G j : ℝ) * β x j)).emod (G j : ℤ) < (G j : ℤ) := Int.emod_lt_of_pos _ hGj
      omega⟩
  let mOf (x : ℕ) (j : Fin k) : ℤ := (Int.floor ((G j : ℝ) * β x j)).ediv (G j : ℤ)
  have hround : ∀ (x : ℕ) (j : Fin k),
      (mOf x j : ℝ) + ((aOf x j : ℕ) : ℝ) / (G j : ℝ) ≤ β x j ∧
      β x j < (mOf x j : ℝ) + (((aOf x j : ℕ) : ℝ) + 1) / (G j : ℝ) := by
    intro x j
    have hGj_Zpos : (0 : ℤ) < (G j : ℤ) := by exact_mod_cast (by have := hG_pos j; omega : 0 < G j)
    have hdm := Int.emod_add_mul_ediv (Int.floor ((G j : ℝ) * β x j)) (G j : ℤ)
    have hmod_nn : 0 ≤ (Int.floor ((G j : ℝ) * β x j)).emod (G j : ℤ) := Int.emod_nonneg _ hGj_Zpos.ne'
    have hfl_le : (Int.floor ((G j : ℝ) * β x j) : ℝ) ≤ (G j : ℝ) * β x j := Int.floor_le _
    have hlt_fl : (G j : ℝ) * β x j < (Int.floor ((G j : ℝ) * β x j) : ℝ) + 1 := Int.lt_floor_add_one _
    have hcast : (Int.floor ((G j : ℝ) * β x j) : ℝ) =
        (G j : ℝ) * (mOf x j : ℝ) + ((aOf x j : ℕ) : ℝ) := by
      have h1 : ((((aOf x j : ℕ) : ℤ) + (G j : ℤ) * mOf x j : ℤ) : ℝ) =
          (Int.floor ((G j : ℝ) * β x j) : ℝ) := by
        have ha : ((aOf x j : ℕ) : ℤ) = (Int.floor ((G j : ℝ) * β x j)).emod (G j : ℤ) := by
          dsimp only [aOf]
          exact Int.toNat_of_nonneg hmod_nn
        rw [ha]; exact_mod_cast hdm
      push_cast at h1; linarith
    have hGR := hG_Rpos j
    constructor
    · rw [← mul_le_mul_iff_right₀ hGR]
      field_simp [hGR.ne']
      linarith
    · rw [← mul_lt_mul_iff_right₀ hGR]
      field_simp [hGR.ne']
      linarith
  -- Step 4: Discrete Abel summation bounds ‖polySum x‖^{2s} by partial Weyl sums at aOf x!
  let partialWeyl (t : ℕ) (a : ∀ j : Fin k, Fin (G j)) : ℂ :=
    ∑ y ∈ range t, weylChar k G a (y : ℤ)
  have hpoly_abel : ∀ x : ℕ,
      ‖polySum x‖ ^ (2 * s) ≤
        (2 : ℝ) ^ (2 * s) * (‖partialWeyl Y (aOf x)‖ ^ (2 * s) +
          (1 / (Y : ℝ)) * ∑ t ∈ range Y, ‖partialWeyl (t + 1) (aOf x)‖ ^ (2 * s)) := by
    intro x
    let δβ (j : Fin k) : ℝ := β x j - (mOf x j : ℝ) - ((aOf x j : ℕ) : ℝ) / (G j : ℝ)
    have hδβ_bounds : ∀ j : Fin k, 0 ≤ δβ j ∧ δβ j < 1 / (G j : ℝ) := fun j => by
      have hr := hround x j
      dsimp only [δβ]
      have : (((aOf x j : ℕ) : ℝ) + 1) / (G j : ℝ) = ((aOf x j : ℕ) : ℝ) / (G j : ℝ) + 1 / (G j : ℝ) := by ring
      constructor <;> linarith
    let φ (y : ℕ) : ℝ := ∑ j : Fin k, δβ j * ((y : ℝ) ^ (j.1 + 1))
    have hterm_eq : ∀ y : ℕ, e (∑ j : Fin k, β x j * ((y : ℝ) ^ (j.1 + 1))) =
        e (φ y) * weylChar k G (aOf x) (y : ℤ) := by
      intro y
      have hweyl : weylChar k G (aOf x) (y : ℤ) =
          e (∑ j : Fin k, (((aOf x j : ℕ) : ℝ) / (G j : ℝ)) * ((y : ℝ) ^ (j.1 + 1))) := by
        dsimp only [weylChar]
        have hsum_e : ∀ (S : Finset (Fin k)) (f : Fin k → ℝ), ∏ j ∈ S, e (f j) = e (∑ j ∈ S, f j) := by
          intro S f
          induction S using Finset.induction_on with
          | empty => simp [e_zero]
          | @insert u T hu ih => rw [prod_insert hu, sum_insert hu, ih, e_add]
        rw [hsum_e]; congr 1
        refine sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [hweyl, ← e_add]
      have hdiff_int : (∑ j : Fin k, β x j * ((y : ℝ) ^ (j.1 + 1))) -
          (φ y + ∑ j : Fin k, (((aOf x j : ℕ) : ℝ) / (G j : ℝ)) * ((y : ℝ) ^ (j.1 + 1))) =
          ((∑ j : Fin k, mOf x j * ((y : ℤ) ^ (j.1 + 1)) : ℤ) : ℝ) := by
        dsimp only [φ, δβ]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        push_cast
        refine sum_congr rfl fun j _ => by ring
      have h1 : ∑ j : Fin k, β x j * ((y : ℝ) ^ (j.1 + 1)) =
          (φ y + ∑ j : Fin k, (((aOf x j : ℕ) : ℝ) / (G j : ℝ)) * ((y : ℝ) ^ (j.1 + 1))) +
          ((∑ j : Fin k, mOf x j * ((y : ℤ) ^ (j.1 + 1)) : ℤ) : ℝ) := by linarith
      rw [h1, e_add, e_int, mul_one]
    have hpoly_le : ‖polySum x‖ ≤ ‖partialWeyl Y (aOf x)‖ +
        (1 / (Y : ℝ)) * ∑ t ∈ range Y, ‖partialWeyl (t + 1) (aOf x)‖ := by
      dsimp only [polySum]
      simp_rw [hterm_eq]
      have hYeq : Y = (Y - 1) + 1 := by omega
      rw [hYeq, abel_sum_range_succ (Y - 1) (fun y => e (φ y)) (fun y => weylChar k G (aOf x) (y : ℤ))]
      rw [← hYeq]
      have hdiff_φ : ∀ t ∈ range (Y - 1), ‖e (φ (t + 1)) - e (φ t)‖ ≤ 1 / (Y : ℝ) := by
        intro t ht
        have htY : t + 1 ≤ Y := by have := mem_range.mp ht; omega
        refine (norm_e_sub_e_le _ _).trans ?_
        have hstep : |φ (t + 1) - φ t| ≤ 1 / (8 * (Y : ℝ)) := by
          dsimp only [φ]
          rw [← Finset.sum_sub_distrib]
          calc |∑ j : Fin k, (δβ j * ((t + 1 : ℕ) : ℝ) ^ (j.1 + 1) - δβ j * (t : ℝ) ^ (j.1 + 1))|
              ≤ ∑ j : Fin k, |δβ j * (((t + 1 : ℕ) : ℝ) ^ (j.1 + 1) - (t : ℝ) ^ (j.1 + 1))| := by
                have := Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset (Fin k)))
                  (f := fun j => δβ j * ((t + 1 : ℕ) : ℝ) ^ (j.1 + 1) - δβ j * (t : ℝ) ^ (j.1 + 1))
                refine this.trans_eq (sum_congr rfl fun j _ => by congr 1; ring)
            _ ≤ ∑ j : Fin k, (1 / (G j : ℝ)) * (((j.1 + 1 : ℕ) : ℝ) * (Y : ℝ) ^ j.1) := by
                refine sum_le_sum fun j _ => ?_
                have hpow_diff : ((t + 1 : ℕ) : ℝ) ^ (j.1 + 1) - (t : ℝ) ^ (j.1 + 1) ≤
                    ((j.1 + 1 : ℕ) : ℝ) * (Y : ℝ) ^ j.1 := by
                  have hgeom : ((t + 1 : ℕ) : ℝ) ^ (j.1 + 1) - (t : ℝ) ^ (j.1 + 1) =
                      (((t + 1 : ℕ) : ℝ) - (t : ℝ)) *
                        ∑ i ∈ range (j.1 + 1), ((t + 1 : ℕ) : ℝ) ^ i * (t : ℝ) ^ (j.1 - i) := by
                    have h := geom_sum₂_mul ((t + 1 : ℕ) : ℝ) (t : ℝ) (j.1 + 1)
                    simp only [Nat.add_sub_cancel] at h
                    linarith
                  rw [hgeom]
                  have hsub1 : ((t + 1 : ℕ) : ℝ) - (t : ℝ) = 1 := by push_cast; ring
                  rw [hsub1, one_mul]
                  calc ∑ i ∈ range (j.1 + 1), ((t + 1 : ℕ) : ℝ) ^ i * (t : ℝ) ^ (j.1 - i)
                      ≤ ∑ _i ∈ range (j.1 + 1), (Y : ℝ) ^ j.1 := sum_le_sum fun i hi => by
                        have hij : i ≤ j.1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
                        have ht1Y : ((t + 1 : ℕ) : ℝ) ≤ Y := by exact_mod_cast htY
                        have htY' : (t : ℝ) ≤ Y := by exact_mod_cast (by omega : t ≤ Y)
                        calc ((t + 1 : ℕ) : ℝ) ^ i * (t : ℝ) ^ (j.1 - i)
                            ≤ (Y : ℝ) ^ i * (Y : ℝ) ^ (j.1 - i) :=
                              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) ht1Y i)
                                (pow_le_pow_left₀ (Nat.cast_nonneg _) htY' _) (by positivity) (by positivity)
                          _ = (Y : ℝ) ^ (i + (j.1 - i)) := (pow_add _ _ _).symm
                          _ = (Y : ℝ) ^ j.1 := by congr 1; omega
                    _ = ((j.1 + 1 : ℕ) : ℝ) * (Y : ℝ) ^ j.1 := by simp
                have hpow_nn : 0 ≤ ((t + 1 : ℕ) : ℝ) ^ (j.1 + 1) - (t : ℝ) ^ (j.1 + 1) := by
                  have : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
                  linarith [pow_le_pow_left₀ (Nat.cast_nonneg t) this (j.1 + 1)]
                rw [abs_mul, abs_of_nonneg (hδβ_bounds j).1, abs_of_nonneg hpow_nn]
                exact mul_le_mul (hδβ_bounds j).2.le hpow_diff hpow_nn (by positivity)
            _ = (∑ j : Fin k, ((j.1 + 1 : ℕ) : ℝ)) / (8 * (s : ℝ) * (Y : ℝ)) := by
                rw [Finset.sum_div]
                refine sum_congr rfl fun j _ => ?_
                dsimp only [G]
                push_cast
                rw [pow_succ]
                field_simp [hspos.ne', hY_Rpos.ne', (pow_pos hY_Rpos j.1).ne']
            _ ≤ 1 / (8 * (Y : ℝ)) := by
                have hsum_k : (∑ j : Fin k, ((j.1 + 1 : ℕ) : ℝ)) ≤ (s : ℝ) := by
                  have hnat : ∑ j : Fin k, (j.1 + 1) ≤ k ^ 2 := by
                    calc ∑ j : Fin k, (j.1 + 1) ≤ ∑ _j : Fin k, k := sum_le_sum fun j _ => j.2
                      _ = k * k := by simp
                      _ = k ^ 2 := (sq k).symm
                  have hks : k ^ 2 ≤ s := by dsimp [s]; omega
                  exact_mod_cast (hnat.trans hks)
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
        have hpi : Real.pi < 4 := Real.pi_lt_four
        calc 2 * Real.pi * |φ (t + 1) - φ t| ≤ 2 * Real.pi * (1 / (8 * (Y : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ 1 / (Y : ℝ) := by
              rw [show 2 * Real.pi * (1 / (8 * (Y : ℝ))) = (Real.pi / 4) * (1 / (Y : ℝ)) by ring]
              have : Real.pi / 4 ≤ 1 := by linarith
              nlinarith [show (0 : ℝ) < 1 / (Y : ℝ) by positivity]
      calc ‖e (φ (Y - 1)) * partialWeyl Y (aOf x) -
            ∑ t ∈ range (Y - 1), (e (φ (t + 1)) - e (φ t)) * partialWeyl (t + 1) (aOf x)‖
          ≤ ‖e (φ (Y - 1)) * partialWeyl Y (aOf x)‖ +
            ‖∑ t ∈ range (Y - 1), (e (φ (t + 1)) - e (φ t)) * partialWeyl (t + 1) (aOf x)‖ := norm_sub_le _ _
        _ ≤ ‖partialWeyl Y (aOf x)‖ +
            ∑ t ∈ range (Y - 1), ‖e (φ (t + 1)) - e (φ t)‖ * ‖partialWeyl (t + 1) (aOf x)‖ := by
            rw [norm_mul, norm_e, one_mul]
            refine add_le_add le_rfl ((norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _))
        _ ≤ ‖partialWeyl Y (aOf x)‖ +
            ∑ t ∈ range (Y - 1), (1 / (Y : ℝ)) * ‖partialWeyl (t + 1) (aOf x)‖ :=
            add_le_add le_rfl (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hdiff_φ t ht) (norm_nonneg _))
        _ ≤ ‖partialWeyl Y (aOf x)‖ +
            (1 / (Y : ℝ)) * ∑ t ∈ range Y, ‖partialWeyl (t + 1) (aOf x)‖ := by
            rw [← Finset.mul_sum]
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => norm_nonneg _)
    -- Raise to 2s-th power using (A + B)^(2s) ≤ 2^(2s) * (A^(2s) + B^(2s)) and Jensen
    have h2s_ge1 : (1 : ℝ) ≤ (2 * s : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * s)
    have hjensen : ((1 / (Y : ℝ)) * ∑ t ∈ range Y, ‖partialWeyl (t + 1) (aOf x)‖) ^ (2 * s) ≤
        (1 / (Y : ℝ)) * ∑ t ∈ range Y, ‖partialWeyl (t + 1) (aOf x)‖ ^ (2 * s) := by
      have hr := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := range Y)
        (f := fun t => ‖partialWeyl (t + 1) (aOf x)‖) h2s_ge1 (fun _ _ => norm_nonneg _)
      simp only [card_range] at hr
      have hsub : ((2 * s : ℕ) : ℝ) - 1 = ((2 * s - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hsub, Real.rpow_natCast, Real.rpow_natCast] at hr
      simp_rw [Real.rpow_natCast] at hr
      rw [mul_pow, one_div_pow, one_div_mul_eq_div, one_div_mul_eq_div]
      rw [div_le_div_iff₀ (pow_pos hY_Rpos _) hY_Rpos]
      have hYpow : (Y : ℝ) ^ (2 * s) = (Y : ℝ) ^ (2 * s - 1) * (Y : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hYpow]
      nlinarith [hr]
    have hab : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → (A + B) ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s) * (A ^ (2 * s) + B ^ (2 * s)) := by
      intro A B hA hB
      have hmax : A + B ≤ 2 * max A B := by linarith [le_max_left A B, le_max_right A B]
      calc (A + B) ^ (2 * s) ≤ (2 * max A B) ^ (2 * s) :=
            pow_le_pow_left₀ (by linarith) hmax _
        _ = (2 : ℝ) ^ (2 * s) * (max A B) ^ (2 * s) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (2 * s) * (A ^ (2 * s) + B ^ (2 * s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total A B with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg hA (2 * s)]
            · rw [max_eq_left h]; linarith [pow_nonneg hB (2 * s)]
    calc ‖polySum x‖ ^ (2 * s)
        ≤ (‖partialWeyl Y (aOf x)‖ + (1 / (Y : ℝ)) * ∑ t ∈ range Y, ‖partialWeyl (t + 1) (aOf x)‖) ^ (2 * s) :=
          pow_le_pow_left₀ (norm_nonneg _) hpoly_le _
      _ ≤ (2 : ℝ) ^ (2 * s) * (‖partialWeyl Y (aOf x)‖ ^ (2 * s) +
            ((1 / (Y : ℝ)) * ∑ t ∈ range Y, ‖partialWeyl (t + 1) (aOf x)‖) ^ (2 * s)) :=
          hab _ _ (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * s) * (‖partialWeyl Y (aOf x)‖ ^ (2 * s) +
            (1 / (Y : ℝ)) * ∑ t ∈ range Y, ‖partialWeyl (t + 1) (aOf x)‖ ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hjensen) (by positivity)
  -- Step 5: Multiplicity bound for x ↦ aOf x on Ico M₀ (M₀ + L') via the single index r!
  have hmult : ∀ a₀ : ∀ j : Fin k, Fin (G j),
      (((Ico M₀ (M₀ + L')).filter fun x => aOf x = a₀).card : ℝ) ≤ 36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2) := by
    obtain ⟨r, hur_hi, hur_lo⟩ := good_coefficient hM hM₀_lo hM₀_hi hk hα_lo hα_hi
    let u_r : ℝ := α / (M₀ : ℝ) ^ (r.1 + 2)
    have hur_pos : 0 < u_r := by dsimp [u_r]; positivity
    let m := r.1 + 1
    have hm_le : m ≤ k + 1 := by omega
    -- Ratio (x / M₀)^(2m) ≤ 2 for x ≤ M₀ + L
    have hratio2 : ∀ x : ℕ, x ≤ M₀ + L → ((x : ℝ) / (M₀ : ℝ)) ^ (2 * m) ≤ 2 := by
      intro x hx
      have h1 : (x : ℝ) / (M₀ : ℝ) ≤ 1 + 1 / (4 * (k : ℝ)) := by
        have hLM : (L : ℝ) ≤ (M₀ : ℝ) / (4 * (k : ℝ)) := by
          have h1 : L * (4 * k) ≤ M := Nat.div_mul_le_self M (4 * k)
          have h2 : (L : ℝ) * (4 * (k : ℝ)) ≤ (M₀ : ℝ) := by exact_mod_cast (h1.trans hM₀_lo)
          rw [le_div_iff₀ (by positivity)]; linarith
        have hxR : (x : ℝ) ≤ (M₀ : ℝ) + (L : ℝ) := by exact_mod_cast hx
        rw [div_le_iff₀ hM₀pos]
        have : (1 + 1 / (4 * (k : ℝ))) * (M₀ : ℝ) = (M₀ : ℝ) + (M₀ : ℝ) / (4 * (k : ℝ)) := by ring
        linarith
      have h2 : 1 + 1 / (4 * (k : ℝ)) ≤ Real.exp (1 / (4 * (k : ℝ))) := by
        linarith [Real.add_one_le_exp (1 / (4 * (k : ℝ)))]
      calc ((x : ℝ) / (M₀ : ℝ)) ^ (2 * m)
          ≤ (Real.exp (1 / (4 * (k : ℝ)))) ^ (2 * m) :=
            pow_le_pow_left₀ (by positivity) (h1.trans h2) _
        _ = Real.exp (((2 * m : ℕ) : ℝ) * (1 / (4 * (k : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (5 / 8) := by
            refine Real.exp_le_exp.mpr ?_
            have hkR : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
            have hmR : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm_le
            rw [show ((2 * m : ℕ) : ℝ) * (1 / (4 * (k : ℝ))) = (m : ℝ) / (2 * (k : ℝ)) by push_cast; ring]
            rw [div_le_iff₀ (by positivity)]
            nlinarith
        _ ≤ 2 := by
            have hlt : (5 / 8 : ℝ) ≤ 0.69 := by norm_num
            have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
            calc Real.exp (5 / 8) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
              _ = 2 := Real.exp_log (by norm_num)
    have hβ_dist : ∀ x₁ x₂ : ℕ, M₀ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ M₀ + L →
        ((x₂ : ℝ) - (x₁ : ℝ)) * (u_r / 2) ≤ |β x₁ r - β x₂ r| ∧
        |β x₁ r - β x₂ r| ≤ ((x₂ : ℝ) - (x₁ : ℝ)) * u_r := by
      intro x₁ x₂ hx₁ h12 hx₂
      have hxp : (0 : ℝ) < x₁ := by exact_mod_cast (by omega : 0 < x₁)
      have hyp : (0 : ℝ) < x₂ := by exact_mod_cast (by omega : 0 < x₂)
      have hxy : (x₁ : ℝ) ≤ x₂ := by exact_mod_cast h12
      have hMx : (M₀ : ℝ) ≤ x₁ := by exact_mod_cast hx₁
      have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < r.1 + 1 by omega)
      have hd : 0 ≤ 1 / (x₁ : ℝ) ^ m - 1 / (x₂ : ℝ) ^ m := sub_nonneg.mpr
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hxp.le hxy _))
      have habs : |β x₁ r - β x₂ r| =
          (α / (m : ℝ)) * (1 / (x₁ : ℝ) ^ m - 1 / (x₂ : ℝ) ^ m) := by
        have h : β x₁ r - β x₂ r = (-1 : ℝ) ^ r.1 *
            ((α / (m : ℝ)) * (1 / (x₁ : ℝ) ^ m - 1 / (x₂ : ℝ) ^ m)) := by
          dsimp only [β, m]
          ring
        rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (mul_nonneg (by positivity) hd)]
      rw [habs]
      obtain ⟨hl, hh⟩ := inv_pow_sub_bounds hxp hxy m
      have hlo := mul_le_mul_of_nonneg_left hl (show 0 ≤ α / (m : ℝ) by positivity)
      have hhi := mul_le_mul_of_nonneg_left hh (show 0 ≤ α / (m : ℝ) by positivity)
      have heq (w : ℝ) : (α / (m : ℝ)) * ((m : ℝ) * ((x₂ : ℝ) - (x₁ : ℝ)) * w /
          ((x₁ : ℝ) ^ m * (x₂ : ℝ) ^ m)) =
          α * ((x₂ : ℝ) - (x₁ : ℝ)) * (w / ((x₁ : ℝ) ^ m * (x₂ : ℝ) ^ m)) := by
        field_simp [hm.ne']
      rw [heq] at hlo hhi
      have hden : (x₁ : ℝ) ^ m * (x₂ : ℝ) ^ m ≤ 2 * (M₀ : ℝ) ^ (2 * m) := by
        calc
          _ ≤ (x₂ : ℝ) ^ m * (x₂ : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hxp.le hxy _) (by positivity)
          _ = (x₂ : ℝ) ^ (2 * m) := by rw [← pow_add, two_mul]
          _ ≤ _ := by
            have h := hratio2 x₂ hx₂
            rwa [div_pow, div_le_iff₀ (by positivity)] at h
      constructor
      · refine le_trans ?_ hlo
        have hf := div_le_div₀ (show 0 ≤ (x₁ : ℝ) ^ (m - 1) by positivity)
          (pow_le_pow_left₀ hM₀pos.le hMx (m - 1)) (by positivity) hden
        have hmrel : 2 * m = (m - 1) + (r.1 + 2) := by dsimp [m] <;> omega
        rw [hmrel, pow_add] at hf
        have he : (M₀ : ℝ) ^ (m - 1) /
            (2 * ((M₀ : ℝ) ^ (m - 1) * (M₀ : ℝ) ^ (r.1 + 2))) =
            1 / (2 * (M₀ : ℝ) ^ (r.1 + 2)) := by
          field_simp [hM₀pos.ne']
        rw [he] at hf
        calc
          _ = α * ((x₂ : ℝ) - (x₁ : ℝ)) * (1 / (2 * (M₀ : ℝ) ^ (r.1 + 2))) := by
            dsimp [u_r] <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
      · refine hhi.trans ?_
        have hms : m = (m - 1) + 1 := by dsimp [m] <;> omega
        have hf : (x₂ : ℝ) ^ (m - 1) / ((x₁ : ℝ) ^ m * (x₂ : ℝ) ^ m) =
          1 / ((x₁ : ℝ) ^ m * (x₂ : ℝ)) := by
          have h : (x₂ : ℝ) ^ m = (x₂ : ℝ) ^ (m - 1) * (x₂ : ℝ) := by
            rw [← pow_succ, ← hms]
          rw [h]
          field_simp [hxp.ne', hyp.ne']
        rw [hf]
        have hpow : (M₀ : ℝ) ^ (r.1 + 2) ≤ (x₁ : ℝ) ^ m * (x₂ : ℝ) := by
          rw [show r.1 + 2 = m + 1 by rfl, pow_succ]
          gcongr
          exact hx₁.trans h12
        calc
          _ ≤ α * ((x₂ : ℝ) - (x₁ : ℝ)) * (1 / ((M₀ : ℝ) ^ (r.1 + 2))) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hpow) (by positivity)
          _ = _ := by dsimp [u_r] <;> ring
    intro a₀
    let S := (Ico M₀ (M₀ + L')).filter fun x => aOf x = a₀
    by_cases hSne : S.Nonempty
    · let W := S.image (fun x => mOf x r)
      have hWne : W.Nonempty := hSne.image _
      let wmin := W.min' hWne
      let wmax := W.max' hWne
      -- Bound W.card ≤ L * u_r + 2
      have hW_card : (W.card : ℝ) ≤ (L : ℝ) * u_r + 2 := by
        obtain ⟨x₁, hx₁, hmx₁⟩ := mem_image.mp (W.min'_mem hWne)
        obtain ⟨x₂, hx₂, hmx₂⟩ := mem_image.mp (W.max'_mem hWne)
        have hx₁_ico := mem_Ico.mp (mem_filter.mp hx₁).1
        have hx₂_ico := mem_Ico.mp (mem_filter.mp hx₂).1
        have ha₁ : aOf x₁ r = a₀ r := congrFun (mem_filter.mp hx₁).2 r
        have ha₂ : aOf x₂ r = a₀ r := congrFun (mem_filter.mp hx₂).2 r
        have hr₁ := hround x₁ r
        have hr₂ := hround x₂ r
        rw [hmx₁, ha₁] at hr₁
        rw [hmx₂, ha₂] at hr₂
        have hβ_le : |β x₁ r - β x₂ r| ≤ (L : ℝ) * u_r := by
          rcases le_total x₁ x₂ with h12 | h21
          · have hd := (hβ_dist x₁ x₂ hx₁_ico.1 h12 (by omega)).2
            have hdiff : (x₂ : ℝ) - (x₁ : ℝ) ≤ L := by
              have : x₂ - x₁ ≤ L := by omega
              rw [← Nat.cast_sub h12]; exact_mod_cast this
            exact hd.trans (mul_le_mul_of_nonneg_right hdiff hur_pos.le)
          · rw [abs_sub_comm]
            have hd := (hβ_dist x₂ x₁ hx₂_ico.1 h21 (by omega)).2
            have hdiff : (x₁ : ℝ) - (x₂ : ℝ) ≤ L := by
              have : x₁ - x₂ ≤ L := by omega
              rw [← Nat.cast_sub h21]; exact_mod_cast this
            exact hd.trans (mul_le_mul_of_nonneg_right hdiff hur_pos.le)
        have hw_sub : (wmax : ℝ) - (wmin : ℝ) ≤ (L : ℝ) * u_r + 1 := by
          have hG1 : 1 / (G r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hG_pos r) (hG_Rpos r).le
          have h1 : (wmax : ℝ) - (wmin : ℝ) - 1 / (G r : ℝ) ≤ β x₂ r - β x₁ r := by
            have : (((a₀ r : ℕ) : ℝ) + 1) / (G r : ℝ) = ((a₀ r : ℕ) : ℝ) / (G r : ℝ) + 1 / (G r : ℝ) := by ring
            linarith
          have h2 : β x₂ r - β x₁ r ≤ |β x₁ r - β x₂ r| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        have hW_sub : W ⊆ Finset.Icc wmin wmax := fun w hw =>
          Finset.mem_Icc.mpr ⟨W.min'_le w hw, W.le_max' w hw⟩
        have hW_le : W.card ≤ (Finset.Icc wmin wmax).card := card_le_card hW_sub
        have hIcc_card : ((Finset.Icc wmin wmax).card : ℝ) = (wmax : ℝ) - (wmin : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hle : wmin ≤ wmax := W.min'_le _ (W.max'_mem hWne)
          have hnn : 0 ≤ wmax + 1 - wmin := by omega
          have hcast : (((wmax + 1 - wmin).toNat : ℤ) : ℝ) = ((wmax + 1 - wmin : ℤ) : ℝ) := by
            rw [Int.toNat_of_nonneg hnn]
          have h1 : (((wmax + 1 - wmin).toNat : ℕ) : ℝ) = (wmax : ℝ) - (wmin : ℝ) + 1 := by
            have := hcast; push_cast at this; linarith
          exact h1
        have hcardR : (W.card : ℝ) ≤ ((Finset.Icc wmin wmax).card : ℝ) := by exact_mod_cast hW_le
        linarith
      -- Bound each fiber S_w = {x ∈ S | mOf x r = w} by 1 + 2 / (u_r * G r)
      have hfib_card : ∀ w ∈ W,
          ((S.filter fun x => mOf x r = w).card : ℝ) ≤ 1 + 2 / (u_r * (G r : ℝ)) := by
        intro w hw
        let Sw := S.filter fun x => mOf x r = w
        have hSw_ne : Sw.Nonempty := by
          obtain ⟨x, hx, hxw⟩ := mem_image.mp hw
          exact ⟨x, mem_filter.mpr ⟨hx, hxw⟩⟩
        let xmin := Sw.min' hSw_ne
        let xmax := Sw.max' hSw_ne
        have hmin_mem := mem_filter.mp (Sw.min'_mem hSw_ne)
        have hmax_mem := mem_filter.mp (Sw.max'_mem hSw_ne)
        have hmin_ico := mem_Ico.mp (mem_filter.mp hmin_mem.1).1
        have hmax_ico := mem_Ico.mp (mem_filter.mp hmax_mem.1).1
        have hle_mm : xmin ≤ xmax := Sw.min'_le _ (Sw.max'_mem hSw_ne)
        have hd := (hβ_dist xmin xmax hmin_ico.1 hle_mm (by omega)).1
        have hr1' := hround xmin r
        have hr2' := hround xmax r
        rw [hmin_mem.2, congrFun (mem_filter.mp hmin_mem.1).2 r] at hr1'
        rw [hmax_mem.2, congrFun (mem_filter.mp hmax_mem.1).2 r] at hr2'
        have hdiff_lt : |β xmin r - β xmax r| < 1 / (G r : ℝ) := by
          have : (((a₀ r : ℕ) : ℝ) + 1) / (G r : ℝ) = ((a₀ r : ℕ) : ℝ) / (G r : ℝ) + 1 / (G r : ℝ) := by ring
          rw [abs_lt]; constructor <;> linarith
        have hspan : (xmax : ℝ) - (xmin : ℝ) ≤ 2 / (u_r * (G r : ℝ)) := by
          have h1 : ((xmax : ℝ) - (xmin : ℝ)) * (u_r / 2) ≤ 1 / (G r : ℝ) := hd.trans hdiff_lt.le
          rw [le_div_iff₀ (mul_pos hur_pos (hG_Rpos r))]
          have h2 := mul_le_mul_of_nonneg_right h1 (hG_Rpos r).le
          rw [one_div_mul_cancel (hG_Rpos r).ne'] at h2
          linarith
        have hSw_sub : Sw ⊆ Finset.Icc xmin xmax := fun x hx =>
          Finset.mem_Icc.mpr ⟨Sw.min'_le x hx, Sw.le_max' x hx⟩
        have hSw_le : Sw.card ≤ xmax + 1 - xmin := by
          exact (card_le_card hSw_sub).trans (by rw [Nat.card_Icc])
        have hSw_R : (Sw.card : ℝ) ≤ (xmax : ℝ) - (xmin : ℝ) + 1 := by
          have h1 : (Sw.card : ℝ) ≤ ((xmax + 1 - xmin : ℕ) : ℝ) := by exact_mod_cast hSw_le
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
          linarith
        linarith
      -- Multiply W.card * fiber bound ≤ 12 * L / Y
      have hScard_prod : (S.card : ℝ) ≤ ((L : ℝ) * u_r + 2) * (1 + 2 / (u_r * (G r : ℝ))) := by
        have hpart : S.card = ∑ w ∈ W, (S.filter fun x => mOf x r = w).card :=
          Finset.card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem _ hx)
        have hpartR : (S.card : ℝ) = ∑ w ∈ W, ((S.filter fun x => mOf x r = w).card : ℝ) := by
          exact_mod_cast hpart
        rw [hpartR]
        calc ∑ w ∈ W, ((S.filter fun x => mOf x r = w).card : ℝ)
            ≤ ∑ _w ∈ W, (1 + 2 / (u_r * (G r : ℝ))) := sum_le_sum hfib_card
          _ = (W.card : ℝ) * (1 + 2 / (u_r * (G r : ℝ))) := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((L : ℝ) * u_r + 2) * (1 + 2 / (u_r * (G r : ℝ))) :=
              mul_le_mul_of_nonneg_right hW_card (by positivity)
      have hT1 : (L : ℝ) * u_r ≤ (L : ℝ) / (Y : ℝ) := by
        have hM₀_ge_Y2 : (Y : ℝ) ^ (2 : ℕ) ≤ (M₀ : ℝ) := by exact_mod_cast (hY2_le_M.trans hM₀_lo)
        have h1 : (M₀ : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / (Y : ℝ) := by
          have hsq : (Y : ℝ) ≤ (M₀ : ℝ) ^ ((1 : ℝ) / 2) := by
            have h2 := Real.rpow_le_rpow (by positivity) hM₀_ge_Y2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hY_Rpos.le] at h2
            simpa using h2
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hM₀pos.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le hY_Rpos hsq
        calc (L : ℝ) * u_r ≤ (L : ℝ) * (1 / (Y : ℝ)) :=
              mul_le_mul_of_nonneg_left (hur_hi.trans h1) hL_Rpos.le
          _ = (L : ℝ) / (Y : ℝ) := by ring
      have hT2 : (2 : ℝ) ≤ (L : ℝ) / (Y : ℝ) := by
        rw [le_div_iff₀ hY_Rpos]
        have : 2 * Y ≤ L := by omega
        exact_mod_cast this
      have hT3 : 2 * (L : ℝ) / (G r : ℝ) ≤ (L : ℝ) / (Y : ℝ) := by
        rw [div_le_div_iff₀ (hG_Rpos r) hY_Rpos]
        have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY_pos
        have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
        have hk2 : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hg : (G r : ℝ) = 8 * (s : ℝ) * (Y : ℝ) ^ (r.1 + 1) := by simp [G]
        have hgY : (Y : ℝ) ≤ (Y : ℝ) ^ (r.1 + 1) := by
          conv_lhs => rw [← pow_one (Y : ℝ)]
          exact pow_le_pow_right₀ hY1 (by omega)
        have hGr2Y : 2 * (Y : ℝ) ≤ (G r : ℝ) := by
          have hsR : (16 : ℝ) ≤ s := by exact_mod_cast hs_ge16
          have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 8 * (s : ℝ) by linarith) hY_Rpos.le
          rw [hg]
          exact hh.trans (mul_le_mul_of_nonneg_left hgY (by positivity))
        nlinarith [hL_Rpos]
      have hL_ge_Y2 : (Y : ℝ) ^ 2 ≤ 8 * (k : ℝ) * (L : ℝ) := by
        have h1 : M ≤ (L + 1) * (4 * k) := by
          dsimp only [L]
          have hdm := Nat.div_add_mod M (4 * k)
          have hrem := Nat.mod_lt M (by omega : 0 < 4 * k)
          nlinarith
        have h2 : Y ^ 2 ≤ 8 * k * L := by nlinarith
        exact_mod_cast h2
      have hM₀Y : (M₀ : ℝ) ≤ 4 * (Y : ℝ) ^ (2 : ℕ) := by
        have : M₀ ≤ 4 * Y ^ 2 := by nlinarith
        exact_mod_cast this
      have hW_le_Y : (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (Y : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY_pos) (by norm_num)
      have hW_pos : 0 < (Y : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      have hWG : (k : ℝ)^2 / (4 * (Y : ℝ) ^ ((1 : ℝ) / 2) * (Y : ℝ)) ≤
          u_r * (G r : ℝ) := by
        have hG_y (n : ℕ) (hn : n ≤ r.1 + 1) :
            8 * (k : ℝ)^2 * (Y : ℝ)^n ≤ (G r : ℝ) := by
          have hks : k ^ 2 ≤ s := by dsimp [s]; omega
          have hg : 8 * k^2 * Y^n ≤ G r := by
            dsimp only [G]
            gcongr
          exact_mod_cast hg
        have hp (p : ℝ) (hp : 0 ≤ p) (h4 : (4 : ℝ)^p ≤ 8) :
            (M₀ : ℝ)^p ≤ 8 * (Y : ℝ) ^ (2*p) := by
          calc
            _ ≤ (4 * (Y : ℝ)^2)^p := Real.rpow_le_rpow hM₀pos.le hM₀Y hp
            _ = (4 : ℝ)^p * (Y : ℝ)^(2*p) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_mul hY_Rpos.le]
              norm_num
            _ ≤ _ := by gcongr
        have h4pow : (4 : ℝ)^((3 : ℝ)/2) = 8 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        by_cases hr0 : r.1 = 0
        · rw [if_pos hr0] at hur_lo
          have hMp : (M : ℝ) ^ ((5 : ℝ) / 4) ≤ 8 * (Y : ℝ)^2 * (Y : ℝ)^((1 : ℝ)/2) := by
            have ht := (Real.rpow_le_rpow hMpos.le (show (M : ℝ) ≤ M₀ by exact_mod_cast hM₀_lo)
              (by norm_num : (0 : ℝ) ≤ 5/4)).trans (hp (5/4) (by norm_num)
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
                  (by norm_num : (5 : ℝ)/4 ≤ 3/2)).trans_eq h4pow))
            have he : (2 : ℝ) * (5 / 4) = 2 + 1/2 := by norm_num
            rw [he, Real.rpow_add hY_Rpos, Real.rpow_ofNat] at ht
            linarith
          have hu : 1 / (32 * (Y : ℝ)^2 * (Y : ℝ)^((1 : ℝ)/2)) ≤ u_r := by
            have hh := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hMpos ((5 : ℝ)/4)) hMp
            rw [show -(5 : ℝ)/4 = -(5/4) by ring, Real.rpow_neg hMpos.le]
              at hur_lo
            calc
              _ = 1/4 * (1 / (8 * (Y : ℝ)^2 * (Y : ℝ)^((1 : ℝ)/2))) := by ring
              _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by norm_num)).trans (by simpa [one_div] using hur_lo)
          calc
            _ = (1 / (32 * (Y : ℝ)^2 * (Y : ℝ)^((1 : ℝ)/2))) *
                (8 * (k : ℝ)^2 * (Y : ℝ)^1) := by field_simp <;> ring
            _ ≤ _ := mul_le_mul hu (hG_y 1 (by omega)) (by positivity) hur_pos.le
        · rw [if_neg hr0] at hur_lo
          have hm := hp (3/2) (by norm_num) h4pow.le
          rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num, Real.rpow_ofNat] at hm
          have hu : 1 / (8 * (Y : ℝ)^3) ≤ u_r := by
            rw [show -(3 : ℝ)/2 = -(3/2) by ring, Real.rpow_neg hM₀pos.le, ← one_div] at hur_lo
            exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hM₀pos _) hm).trans hur_lo
          have hk2 : 0 ≤ (k : ℝ)^2 := sq_nonneg _
          calc
            _ ≤ (k : ℝ)^2 / (Y : ℝ) := by
              apply div_le_div_of_nonneg_left hk2 hY_Rpos
              have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY_pos
              have hW1 := Real.one_le_rpow hY1 (by norm_num : (0 : ℝ) ≤ 1/2)
              nlinarith
            _ = (1 / (8 * (Y : ℝ)^3)) * (8 * (k : ℝ)^2 * (Y : ℝ)^2) := by
              field_simp <;> ring
            _ ≤ _ := mul_le_mul hu (hG_y 2 (by omega)) (by positivity) hur_pos.le
      have hT4 : 4 / (u_r * (G r : ℝ)) ≤ 32 * ((L : ℝ) / (Y : ℝ)^((1 : ℝ)/2)) := by
        calc
          _ ≤ 4 / ((k : ℝ)^2 / (4 * (Y : ℝ)^((1 : ℝ)/2) * (Y : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hWG
          _ = ((16 * ((Y : ℝ)^((1 : ℝ)/2))^2 * (Y : ℝ)) / (k : ℝ)^2) /
              (Y : ℝ)^((1 : ℝ)/2) := by field_simp <;> ring
          _ = (16 * ((Y : ℝ)^2 / (k : ℝ)^2)) / (Y : ℝ)^((1 : ℝ)/2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hY_Rpos.le]
            norm_num
            ring
          _ ≤ _ := by
            have h : (Y : ℝ)^2 / (k : ℝ)^2 ≤ 2 * (L : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
              have hh := mul_le_mul_of_nonneg_right hk4 (show 0 ≤ (k : ℝ) * L by positivity)
              nlinarith [hL_ge_Y2]
            rw [show 32 * ((L : ℝ) / (Y : ℝ)^((1 : ℝ)/2)) =
              (16 * (2 * (L : ℝ))) / (Y : ℝ)^((1 : ℝ)/2) by ring]
            gcongr
      have hsmall : (L : ℝ) / (Y : ℝ) ≤ (L : ℝ) / (Y : ℝ)^((1 : ℝ)/2) :=
        div_le_div_of_nonneg_left (by positivity) hW_pos hW_le_Y
      have hexp : ((L : ℝ) * u_r + 2) * (1 + 2 / (u_r * (G r : ℝ))) =
          (L : ℝ) * u_r + 2 + 2 * (L : ℝ) / (G r : ℝ) + 4 / (u_r * (G r : ℝ)) := by
        field_simp [hur_pos.ne', (hG_Rpos r).ne']
        ring
      rw [hexp] at hScard_prod
      change (S.card : ℝ) ≤ 36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)
      have h36 : 36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2) = 36 * ((L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      linarith [hScard_prod, hT1, hT2, hT3, hT4, h36, hsmall]
    · change (S.card : ℝ) ≤ 36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)
      rw [Finset.not_nonempty_iff_eq_empty.mp hSne, card_empty, Nat.cast_zero]
      positivity
  -- Step 6: Parseval bound for ∑_{a} ‖partialWeyl t a‖^{2s} ≤ (∏ G_j) * J(s, k, Y) for t ≤ Y
  have hparseval_t : ∀ t : ℕ, t ≤ Y →
      (∑ a : ∀ j : Fin k, Fin (G j), ‖partialWeyl t a‖ ^ (2 * s)) ≤
        (∏ j : Fin k, (G j : ℝ)) * (J s k Y : ℝ) := by
    intro t htY
    let A_t : Finset (Fin s → ℤ) :=
      (Finset.univ : Finset (Fin s → Fin t)).image fun x i => ((x i : ℕ) : ℤ)
    have hAt_inj : Function.Injective (fun (x : Fin s → Fin t) (i : Fin s) => ((x i : ℕ) : ℤ)) := by
      intro x y h; ext i; have := congrFun h i; dsimp only at this; exact_mod_cast this
    have hAt_fit : ∀ x ∈ A_t, ∀ y ∈ A_t, ∀ j : Fin k,
        |(∑ i : Fin s, (x i) ^ (j.1 + 1)) - (∑ i : Fin s, (y i) ^ (j.1 + 1))| < (G j : ℤ) := by
      intro x hx y hy j
      obtain ⟨x₀, _, rfl⟩ := mem_image.mp hx
      obtain ⟨y₀, _, rfl⟩ := mem_image.mp hy
      have hbd : ∀ z : Fin s → Fin t,
          |∑ i : Fin s, ((z i : ℕ) : ℤ) ^ (j.1 + 1)| ≤ (s : ℤ) * (Y : ℤ) ^ (j.1 + 1) := by
        intro z
        calc |∑ i : Fin s, ((z i : ℕ) : ℤ) ^ (j.1 + 1)|
            ≤ ∑ i : Fin s, |((z i : ℕ) : ℤ) ^ (j.1 + 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin s, (Y : ℤ) ^ (j.1 + 1) := sum_le_sum fun i _ => by
              rw [abs_of_nonneg (by positivity)]
              exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (le_trans (z i).2.le htY)) _
          _ = (s : ℤ) * (Y : ℤ) ^ (j.1 + 1) := by simp
      have h2 := abs_sub (∑ i : Fin s, ((x₀ i : ℕ) : ℤ) ^ (j.1 + 1))
          (∑ i : Fin s, ((y₀ i : ℕ) : ℤ) ^ (j.1 + 1))
      have hG_cast : (G j : ℤ) = 8 * (s : ℤ) * (Y : ℤ) ^ (j.1 + 1) := by simp [G]
      have hpos : (0 : ℤ) < (s : ℤ) * (Y : ℤ) ^ (j.1 + 1) := by positivity
      linarith [hbd x₀, hbd y₀]
    have hpow_eq : ∀ a : ∀ j : Fin k, Fin (G j),
        ‖partialWeyl t a‖ ^ (2 * s) = ‖∑ x ∈ A_t, ∏ i : Fin s, weylChar k G a (x i)‖ ^ 2 := by
      intro a
      rw [Finset.sum_image (fun _ _ _ _ h => hAt_inj h)]
      have hprod : (∑ x : Fin s → Fin t, ∏ i : Fin s, weylChar k G a ((x i : ℕ) : ℤ)) =
          (partialWeyl t a) ^ s := by
        rw [← Fintype.prod_sum (fun (_ : Fin s) (u : Fin t) => weylChar k G a ((u : ℕ) : ℤ))]
        simp only [Finset.prod_const, card_univ, Fintype.card_fin]
        congr 1
        dsimp only [partialWeyl]
        exact Fin.sum_univ_eq_sum_range (fun u => weylChar k G a (u : ℤ)) t
      rw [hprod, norm_pow, ← pow_mul, mul_comm s 2]
    simp_rw [hpow_eq]
    rw [← parseval_tuples G hG_pos A_t hAt_fit]
    have hcard : (((A_t ×ˢ A_t).filter fun xy =>
        ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)).card) =
        J s k t := by
      let f : ((Fin s → Fin t) × (Fin s → Fin t)) → ((Fin s → ℤ) × (Fin s → ℤ)) :=
        fun uv => (fun i => ((uv.1 i : ℕ) : ℤ), fun i => ((uv.2 i : ℕ) : ℤ))
      have hf_inj : Function.Injective f := fun a b h =>
        Prod.ext (hAt_inj (congrArg Prod.fst h)) (hAt_inj (congrArg Prod.snd h))
      have himg : (((Finset.univ : Finset ((Fin s → Fin t) × (Fin s → Fin t))).filter fun uv =>
          ∀ j : Fin k, ∑ i : Fin s, ((uv.1 i : ℕ) : ℤ) ^ (j.1 + 1) =
            ∑ i : Fin s, ((uv.2 i : ℕ) : ℤ) ^ (j.1 + 1)).image f) =
          ((A_t ×ˢ A_t).filter fun xy =>
            ∀ j : Fin k, ∑ i : Fin s, (xy.1 i) ^ (j.1 + 1) = ∑ i : Fin s, (xy.2 i) ^ (j.1 + 1)) := by
        ext ⟨x, y⟩
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, A_t]
        constructor
        · rintro ⟨uv, huv, hfeq⟩
          have hx : (fun i => ((uv.1 i : ℕ) : ℤ)) = x := congrArg Prod.fst hfeq
          have hy : (fun i => ((uv.2 i : ℕ) : ℤ)) = y := congrArg Prod.snd hfeq
          subst hx; subst hy
          exact ⟨⟨⟨uv.1, rfl⟩, ⟨uv.2, rfl⟩⟩, huv⟩
        · rintro ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, h⟩
          exact ⟨(u, v), h, rfl⟩
      rw [J, ← card_image_of_injective _ hf_inj, himg]
    rw [hcard]
    refine mul_le_mul_of_nonneg_left (by exact_mod_cast J_mono htY) (prod_nonneg fun j _ => (hG_Rpos j).le)
  -- Step 7: Sum ‖polySum x‖^{2s} over x ∈ Ico M₀ (M₀ + L'), apply VMVT, and take 2s-th root!
  have hsum_2s : (∑ x ∈ Ico M₀ (M₀ + L'), ‖polySum x‖ ^ (2 * s)) ≤
      (2 : ℝ) ^ (2 * s + 1) * (36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) *
        ((∏ j : Fin k, (G j : ℝ)) * (J s k Y : ℝ)) := by
    have hfib_sum : ∀ (t : ℕ), t ≤ Y →
        (∑ x ∈ Ico M₀ (M₀ + L'), ‖partialWeyl t (aOf x)‖ ^ (2 * s)) ≤
          (36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) * ((∏ j : Fin k, (G j : ℝ)) * (J s k Y : ℝ)) := by
      intro t htY
      rw [← Finset.sum_fiberwise_of_maps_to (g := aOf) (t := Finset.univ) (fun _ _ => mem_univ _)]
      calc ∑ a : ∀ j : Fin k, Fin (G j), ∑ x ∈ (Ico M₀ (M₀ + L')).filter (fun x => aOf x = a),
              ‖partialWeyl t (aOf x)‖ ^ (2 * s)
          = ∑ a : ∀ j : Fin k, Fin (G j),
              (((Ico M₀ (M₀ + L')).filter (fun x => aOf x = a)).card : ℝ) * ‖partialWeyl t a‖ ^ (2 * s) := by
            refine sum_congr rfl fun a _ => ?_
            have hcongr : ∑ x ∈ (Ico M₀ (M₀ + L')).filter (fun x => aOf x = a), ‖partialWeyl t (aOf x)‖ ^ (2 * s) =
                ∑ _x ∈ (Ico M₀ (M₀ + L')).filter (fun x => aOf x = a), ‖partialWeyl t a‖ ^ (2 * s) :=
              sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a : ∀ j : Fin k, Fin (G j), (36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) * ‖partialWeyl t a‖ ^ (2 * s) :=
            sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hmult a) (by positivity)
        _ = (36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) * ∑ a : ∀ j : Fin k, Fin (G j), ‖partialWeyl t a‖ ^ (2 * s) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) * ((∏ j : Fin k, (G j : ℝ)) * (J s k Y : ℝ)) :=
            mul_le_mul_of_nonneg_left (hparseval_t t htY) (by positivity)
    calc ∑ x ∈ Ico M₀ (M₀ + L'), ‖polySum x‖ ^ (2 * s)
        ≤ ∑ x ∈ Ico M₀ (M₀ + L'), (2 : ℝ) ^ (2 * s) * (‖partialWeyl Y (aOf x)‖ ^ (2 * s) +
            (1 / (Y : ℝ)) * ∑ t ∈ range Y, ‖partialWeyl (t + 1) (aOf x)‖ ^ (2 * s)) :=
          sum_le_sum fun x _ => hpoly_abel x
      _ = (2 : ℝ) ^ (2 * s) * ((∑ x ∈ Ico M₀ (M₀ + L'), ‖partialWeyl Y (aOf x)‖ ^ (2 * s)) +
            (1 / (Y : ℝ)) * ∑ t ∈ range Y, ∑ x ∈ Ico M₀ (M₀ + L'), ‖partialWeyl (t + 1) (aOf x)‖ ^ (2 * s)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 : ℝ) ^ (2 * s) * ((36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) * ((∏ j : Fin k, (G j : ℝ)) * (J s k Y : ℝ)) +
            (1 / (Y : ℝ)) * ∑ _t ∈ range Y, (36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) * ((∏ j : Fin k, (G j : ℝ)) * (J s k Y : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (hfib_sum Y le_rfl) ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => hfib_sum (t + 1) (mem_range.mp ht)) (by positivity)
      _ = (2 : ℝ) ^ (2 * s + 1) * (36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) * ((∏ j : Fin k, (G j : ℝ)) * (J s k Y : ℝ)) := by
          simp only [Finset.sum_const, card_range, nsmul_eq_mul]
          rw [pow_succ]
          field_simp [hY_Rpos.ne']
          ring
  -- Evaluate ∏ G_j * J(s, k, Y) via vinogradov_mvt
  have hprodG_J : (∏ j : Fin k, (G j : ℝ)) * (J s k Y : ℝ) ≤
      (8 * (s : ℝ)) ^ k * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) *
        (Y : ℝ) ^ (2 * (s : ℝ) + δ) := by
    have hprodG : ∏ j : Fin k, (G j : ℝ) = (8 * (s : ℝ)) ^ k * (Y : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 2) := by
      have h1 : ∏ j : Fin k, (G j : ℝ) = (8 * (s : ℝ)) ^ k * (Y : ℝ) ^ (∑ j : Fin k, (j.1 + 1)) := by
        dsimp only [G]
        simp_rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]
      rw [h1, ← Real.rpow_natCast (Y : ℝ)]
      congr 2
      have hsum_nat : 2 * ∑ j : Fin k, (j.1 + 1) = k * (k + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) k]
        have haux : ∀ n : ℕ, 2 * ∑ i ∈ range n, (i + 1) = n * (n + 1) := fun n => by
          induction n with
          | zero => simp
          | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
        exact haux k
      have hsum_R : 2 * ((∑ j : Fin k, (j.1 + 1) : ℕ) : ℝ) = ((k * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      linarith
    have hvmvt := vinogradov_mvt (by omega : 4 ≤ k) l Y hY_pos
    change (J s k Y : ℝ) ≤ (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) *
      (Y : ℝ) ^ (2 * (s : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2 + δ) at hvmvt
    rw [hprodG]
    calc (8 * (s : ℝ)) ^ k * (Y : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 2) * (J s k Y : ℝ)
        ≤ (8 * (s : ℝ)) ^ k * (Y : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 2) *
          ((4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) *
            (Y : ℝ) ^ (2 * (s : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2 + δ)) :=
          mul_le_mul_of_nonneg_left hvmvt (by positivity)
      _ = (8 * (s : ℝ)) ^ k * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) *
          ((Y : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 2) *
            (Y : ℝ) ^ (2 * (s : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2 + δ)) := by ring
      _ = (8 * (s : ℝ)) ^ k * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) *
          (Y : ℝ) ^ (2 * (s : ℝ) + δ) := by
          rw [← Real.rpow_add hY_Rpos]; congr 2; ring
  -- Hölder on ∑_{x ∈ Ico M₀ (M₀ + L')} ‖polySum x‖
  have hpoly_sum_le : (1 / (Y : ℝ)) * (∑ x ∈ Ico M₀ (M₀ + L'), ‖polySum x‖) ≤
      2 * (L : ℝ) * (4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ))) := by
    have h2s_ge1 : (1 : ℝ) ≤ (2 * s : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * s)
    have hholder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Ico M₀ (M₀ + L'))
      (f := fun x => ‖polySum x‖) h2s_ge1 (fun _ _ => norm_nonneg _)
    have hsub : ((2 * s : ℕ) : ℝ) - 1 = ((2 * s - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hsub, Real.rpow_natCast, Real.rpow_natCast] at hholder
    simp_rw [Real.rpow_natCast] at hholder
    have hcard_le_L : ((Ico M₀ (M₀ + L')).card : ℝ) ≤ L := by
      rw [Nat.card_Ico, show M₀ + L' - M₀ = L' by omega]; exact_mod_cast hL'
    have hpow2s : (∑ x ∈ Ico M₀ (M₀ + L'), ‖polySum x‖) ^ (2 * s) ≤
        (2 * (L : ℝ) * (4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ)))) ^ (2 * s) := by
      have hconst_le : 72 * (8 * (s : ℝ)) ^ k * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) ≤
          ((4 * (s : ℝ)) ^ (5 * k)) ^ (2 * s) := by
        have h4s_ge : (64 : ℝ) ≤ 4 * (s : ℝ) := by
          have : (16 : ℝ) ≤ s := by exact_mod_cast hs_ge16
          linarith
        have h72 : (72 : ℝ) ≤ (4 * (s : ℝ)) ^ 2 := by nlinarith
        have h8s : (8 * (s : ℝ)) ^ k ≤ (4 * (s : ℝ)) ^ (2 * k) := by
          calc (8 * (s : ℝ)) ^ k ≤ ((4 * (s : ℝ)) ^ 2) ^ k :=
                pow_le_pow_left₀ (by positivity) (by nlinarith) k
            _ = (4 * (s : ℝ)) ^ (2 * k) := (pow_mul _ _ _).symm
        have hexp_le : 2 + 2 * k + (4 * k ^ 2 * l + 8 * k ^ 3) ≤ 5 * k * (2 * s) := by
          dsimp only [s]
          have hk2 : 2 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
          have hk3 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          have hk3_1 : 1 ≤ k ^ 3 := one_le_pow₀ (by omega)
          have h1 : 2 + 2 * k ≤ 2 * k ^ 3 := by omega
          have h2 : 4 * k ^ 2 * l ≤ 10 * k ^ 2 * l := Nat.mul_le_mul_right l (by omega)
          rw [show 5 * k * (2 * (k ^ 2 + k * l)) = 10 * k ^ 2 * l + 10 * k ^ 3 by ring]
          omega
        have hm1 : 72 * (8 * (s : ℝ)) ^ k ≤ (4 * (s : ℝ)) ^ 2 * (4 * (s : ℝ)) ^ (2 * k) :=
          mul_le_mul h72 h8s (by positivity) (by positivity)
        have hm2 : 72 * (8 * (s : ℝ)) ^ k * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) ≤
            (4 * (s : ℝ)) ^ 2 * (4 * (s : ℝ)) ^ (2 * k) * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) :=
          mul_le_mul_of_nonneg_right hm1 (by positivity)
        calc 72 * (8 * (s : ℝ)) ^ k * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3)
            ≤ (4 * (s : ℝ)) ^ 2 * (4 * (s : ℝ)) ^ (2 * k) * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) := hm2
          _ = (4 * (s : ℝ)) ^ (2 + 2 * k + (4 * k ^ 2 * l + 8 * k ^ 3)) := by simp only [pow_add]
          _ ≤ (4 * (s : ℝ)) ^ (5 * k * (2 * s)) := pow_le_pow_right₀ (by linarith) hexp_le
          _ = ((4 * (s : ℝ)) ^ (5 * k)) ^ (2 * s) := pow_mul _ _ _
      have hY_comb : (Y : ℝ) ^ (2 * (s : ℝ) + δ) / (Y : ℝ) ^ ((1 : ℝ) / 2) =
          ((Y : ℝ) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ)))) ^ (2 * s) := by
        rw [mul_pow, ← Real.rpow_natCast (Y : ℝ), ← Real.rpow_natCast ((Y : ℝ) ^ _),
          ← Real.rpow_mul hY_Rpos.le, ← Real.rpow_add hY_Rpos]
        calc (Y : ℝ) ^ (2 * (s : ℝ) + δ) / (Y : ℝ) ^ ((1 : ℝ) / 2)
            = (Y : ℝ) ^ (2 * (s : ℝ) + δ) / (Y : ℝ) ^ ((1 : ℝ) / 2) := rfl
          _ = (Y : ℝ) ^ (2 * (s : ℝ) + δ - 1 / 2) := (Real.rpow_sub hY_Rpos _ _).symm
          _ = (Y : ℝ) ^ (((2 * s : ℕ) : ℝ) + (-1 / 2 + δ) / (2 * (s : ℝ)) * ((2 * s : ℕ) : ℝ)) := by
              congr 1; push_cast; field_simp [hspos.ne']; ring
      have hL_pow : (L : ℝ) ^ (2 * s - 1) * (L : ℝ) = (L : ℝ) ^ (2 * s) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      calc (∑ x ∈ Ico M₀ (M₀ + L'), ‖polySum x‖) ^ (2 * s)
          ≤ ((Ico M₀ (M₀ + L')).card : ℝ) ^ (2 * s - 1) *
              ∑ x ∈ Ico M₀ (M₀ + L'), ‖polySum x‖ ^ (2 * s) := hholder
        _ ≤ (L : ℝ) ^ (2 * s - 1) *
              ((2 : ℝ) ^ (2 * s + 1) * (36 * (L : ℝ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) *
                ((8 * (s : ℝ)) ^ k * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3) *
                  (Y : ℝ) ^ (2 * (s : ℝ) + δ))) := by
            refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le_L _)
              (hsum_2s.trans (mul_le_mul_of_nonneg_left hprodG_J (by positivity)))
              (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * s) * ((L : ℝ) ^ (2 * s - 1) * (L : ℝ)) *
              (72 * (8 * (s : ℝ)) ^ k * (4 * (s : ℝ)) ^ (4 * k ^ 2 * l + 8 * k ^ 3)) *
              ((Y : ℝ) ^ (2 * (s : ℝ) + δ) / (Y : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ (2 * s) * (L : ℝ) ^ (2 * s) *
              ((4 * (s : ℝ)) ^ (5 * k)) ^ (2 * s) *
              ((Y : ℝ) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ)))) ^ (2 * s) := by
            rw [hL_pow, hY_comb]
            gcongr
        _ = (2 * (L : ℝ) * (4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) *
              (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ)))) ^ (2 * s) := by
            simp only [mul_pow]; ring
    have hroot : ∑ x ∈ Ico M₀ (M₀ + L'), ‖polySum x‖ ≤
        2 * (L : ℝ) * (4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ))) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg (sum_nonneg fun _ _ => norm_nonneg _) _) hpow2s
        (show (0 : ℝ) ≤ 1 / (2 * (s : ℝ)) by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (sum_nonneg fun _ _ => norm_nonneg _),
        ← Real.rpow_mul (by positivity)] at h1
      have hinv : ((2 * s : ℕ) : ℝ) * (1 / (2 * (s : ℝ))) = 1 := by
        push_cast; field_simp [hspos.ne']
      rw [hinv, Real.rpow_one, Real.rpow_one] at h1
      exact h1
    calc (1 / (Y : ℝ)) * (∑ x ∈ Ico M₀ (M₀ + L'), ‖polySum x‖)
        ≤ (1 / (Y : ℝ)) * (2 * (L : ℝ) * (4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) *
            (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ)))) :=
          mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = 2 * (L : ℝ) * (4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ))) := by
          field_simp [hY_Rpos.ne']
  -- Combine Steps 1, 2, and 7!
  have hcard_le_L : ((Ico M₀ (M₀ + L')).card : ℝ) ≤ L := by
    rw [Nat.card_Ico, show M₀ + L' - M₀ = L' by omega]; exact_mod_cast hL'
  calc ‖∑ x ∈ Ico M₀ (M₀ + L'), e (α * Real.log x : ℝ)‖
      ≤ (1 / (Y : ℝ)) * (∑ x ∈ Ico M₀ (M₀ + L'), ‖∑ y ∈ range Y, e (α * Real.log (x + y : ℕ))‖) +
          2 * (Y : ℝ) := havg
    _ ≤ (1 / (Y : ℝ)) * (∑ x ∈ Ico M₀ (M₀ + L'), (‖polySum x‖ + 1)) + 2 * (Y : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum hpoly_bound) (by positivity)) le_rfl
    _ = (1 / (Y : ℝ)) * (∑ x ∈ Ico M₀ (M₀ + L'), ‖polySum x‖) +
          ((Ico M₀ (M₀ + L')).card : ℝ) / (Y : ℝ) + 2 * (Y : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    _ ≤ 2 * (L : ℝ) * (4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ))) +
          (L : ℝ) / (Y : ℝ) + 2 * (Y : ℝ) := by
        have h1 : ((Ico M₀ (M₀ + L')).card : ℝ) / (Y : ℝ) ≤ (L : ℝ) / (Y : ℝ) :=
          div_le_div_of_nonneg_right hcard_le_L hY_Rpos.le
        linarith [hpoly_sum_le]
    _ ≤ 2 * (L : ℝ) * ((4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ))) + 1 / (Y : ℝ)) +
          2 * (Y : ℝ) := by
        have h1 : 2 * (L : ℝ) * (1 / (Y : ℝ)) = 2 * ((L : ℝ) / (Y : ℝ)) := by ring
        have h2 : 0 ≤ (L : ℝ) / (Y : ℝ) := by positivity
        linarith

/-- Main Vinogradov-Korobov logarithmic exponential sum bound on `(M, N]` (`M ≤ N ≤ 2 * M`). -/
theorem vinogradov_log_sum
    {M N k l : ℕ} {α : ℝ}
    (hMN : M ≤ N) (hN2M : N ≤ 2 * M)
    (hM : 100 ≤ M) (hk : 16 ≤ k) (hl : 1 ≤ l)
    (hα_lo : (M : ℝ) ^ ((3 : ℝ) / 4) ≤ α)
    (hα_hi : α ≤ (M : ℝ) ^ ((k : ℝ) / 2))
    (hkY : 16 * k ≤ Nat.sqrt M) :
    let s := k ^ 2 + k * l
    let Y := Nat.sqrt M
    let δ : ℝ := ((k * (k + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (k : ℝ)) ^ l
    ‖∑ x ∈ Ioc M N, e (α * Real.log x : ℝ)‖ ≤
      4 * (M : ℝ) * ((4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ))) + 1 / (Y : ℝ)) +
      10 * (k : ℝ) * (Y : ℝ) := by
  intro s Y δ
  let L := M / (4 * k)
  let B := 4 * k + 1
  have hY2 : Y ^ 2 ≤ M := by simpa [sq] using Nat.sqrt_le M
  have hL_ge : 4 * k ≤ L := by
    dsimp only [L]
    have h1 : 4 * k * (4 * k) ≤ Y ^ 2 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * k)).mpr (h1.trans hY2)
  have hBL_ge : N - M ≤ B * L := by
    have hdm := Nat.div_add_mod M (4 * k)
    have hrem := Nat.mod_lt M (by omega : 0 < 4 * k)
    have hNM : N - M ≤ M := by omega
    dsimp only [B, L] at hL_ge ⊢
    rw [add_mul, one_mul]
    nlinarith
  -- Partition Ioc M N = Ico (M + 1) (N + 1) into B blocks of length ≤ L
  let blk (b : ℕ) : Finset ℕ :=
    Ico (min (N + 1) (M + 1 + b * L)) (min (N + 1) (M + 1 + (b + 1) * L))
  have hpart : Ioc M N = (range B).biUnion blk := by
    ext x
    simp only [mem_Ioc, mem_biUnion, mem_range, blk, mem_Ico]
    constructor
    · intro ⟨hx1, hx2⟩
      have hLpos : 0 < L := by omega
      let b := (x - (M + 1)) / L
      have hb_lt : b < B := by
        dsimp only [b]
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      refine ⟨b, hb_lt, ?_, ?_⟩
      · have h1 : b * L ≤ x - (M + 1) := Nat.div_mul_le_self (x - (M + 1)) L
        omega
      · have hdm := Nat.div_add_mod (x - (M + 1)) L
        have hrem := Nat.mod_lt (x - (M + 1)) hLpos
        have h1 : x - (M + 1) < (b + 1) * L := by
          dsimp only [b]; rw [add_mul, one_mul, mul_comm L] at *; omega
        omega
    · rintro ⟨b, _, h1, h2⟩
      omega
  have hdisj : Set.PairwiseDisjoint (range B : Set ℕ) blk := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [blk, mem_Ico] at hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b₁ + 1) * L ≤ b₂ * L := Nat.mul_le_mul_right L (by omega)
      omega
    · have : (b₂ + 1) * L ≤ b₁ * L := Nat.mul_le_mul_right L (by omega)
      omega
  rw [hpart, Finset.sum_biUnion hdisj]
  let E : ℝ := (4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ))) + 1 / (Y : ℝ)
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    have hY_pos : 0 < Y := by have : 10 ≤ Y := Nat.le_sqrt.mpr (by omega); omega
    have hs_pos : 0 < s := by dsimp [s]; nlinarith
    positivity
  have hblk_bd : ∀ b ∈ range B,
      ‖∑ x ∈ blk b, e (α * Real.log x : ℝ)‖ ≤ 2 * (L : ℝ) * E + 2 * (Y : ℝ) := by
    intro b _
    dsimp only [blk]
    let M₀ := min (N + 1) (M + 1 + b * L)
    let M₁ := min (N + 1) (M + 1 + (b + 1) * L)
    change ‖∑ x ∈ Ico M₀ M₁, e (α * Real.log x : ℝ)‖ ≤ 2 * (L : ℝ) * E + 2 * (Y : ℝ)
    by_cases hemp : M₁ ≤ M₀
    · rw [Finset.Ico_eq_empty_of_le hemp, Finset.sum_empty, norm_zero]
      positivity
    · push Not at hemp
      have hM₀_lo : M ≤ M₀ := by dsimp [M₀]; omega
      have hM₀_hi : M₀ ≤ 2 * M := by dsimp [M₀]; omega
      have hlen : M₁ - M₀ ≤ L := by
        dsimp only [M₀, M₁]
        have : M + 1 + (b + 1) * L = M + 1 + b * L + L := by ring
        omega
      have hM₁_eq : M₁ = M₀ + (M₁ - M₀) := by omega
      rw [hM₁_eq]
      exact block_log_sum_bound hM hM₀_lo hM₀_hi hlen hk hl hα_lo hα_hi hkY
  have hsum_bd : ‖∑ b ∈ range B, ∑ x ∈ blk b, e (α * Real.log x : ℝ)‖ ≤
      (B : ℝ) * (2 * (L : ℝ) * E + 2 * (Y : ℝ)) := by
    calc ‖∑ b ∈ range B, ∑ x ∈ blk b, e (α * Real.log x : ℝ)‖
        ≤ ∑ b ∈ range B, ‖∑ x ∈ blk b, e (α * Real.log x : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ range B, (2 * (L : ℝ) * E + 2 * (Y : ℝ)) := sum_le_sum hblk_bd
      _ = (B : ℝ) * (2 * (L : ℝ) * E + 2 * (Y : ℝ)) := by
          simp only [Finset.sum_const, card_range, nsmul_eq_mul]
  have hBL_le : (B : ℝ) * (2 * (L : ℝ)) ≤ 4 * (M : ℝ) := by
    have h1 : 4 * k * L ≤ M := by
      dsimp only [L]; rw [mul_comm]; exact Nat.div_mul_le_self M (4 * k)
    have h2 : L ≤ M := Nat.div_le_self M (4 * k)
    have h3 : B * (2 * L) ≤ 4 * M := by dsimp only [B]; nlinarith
    have h4 : ((B * (2 * L) : ℕ) : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4; exact h4
  have hBY_le : (B : ℝ) * (2 * (Y : ℝ)) ≤ 10 * (k : ℝ) * (Y : ℝ) := by
    have h1 : B * 2 ≤ 10 * k := by dsimp only [B]; omega
    have h2 : (B : ℝ) * 2 ≤ 10 * (k : ℝ) := by exact_mod_cast h1
    nlinarith [Nat.cast_nonneg (α := ℝ) Y]
  calc ‖∑ b ∈ range B, ∑ x ∈ blk b, e (α * Real.log x : ℝ)‖
      ≤ (B : ℝ) * (2 * (L : ℝ) * E + 2 * (Y : ℝ)) := hsum_bd
    _ = ((B : ℝ) * (2 * (L : ℝ))) * E + (B : ℝ) * (2 * (Y : ℝ)) := by ring
    _ ≤ 4 * (M : ℝ) * E + 10 * (k : ℝ) * (Y : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hBL_le hE_nn) hBY_le

end

end OMA.Erdos377M3

end

section

namespace Mo247958Truncation
section
open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring

end

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Modified 2026 by Anthropic PBC.
-/
section
open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]

lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]

noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  have h : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ s) (x : ℂ) :=
    DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
  exact h.restrictScalars ℝ |>.comp x Complex.ofRealCLM.differentiableAt

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ Complex.one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1

lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1

lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp

lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s

lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)

lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]

open MeasureTheory

lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

open MeasureTheory

lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub

lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num

lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos

lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply Complex.cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| Complex.cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

open MeasureTheory

lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory

lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory

lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory

lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_setOf_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

noncomputable def riemannZeta0' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (riemannZeta0' N s) s := by
  unfold riemannZeta0 riemannZeta0'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    DifferentiableOn ℂ (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

lemma HolomorphicOn_riemannZeta :
    DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_setOf_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, setOf_subset_setOf, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [setOf_subset_setOf, imp_self, forall_const, mem_setOf_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

open MeasureTheory

open MeasureTheory

open MeasureTheory

open MeasureTheory

end

end Mo247958Truncation

end

section

noncomputable section
open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage5ZetaZeroFree

theorem borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

theorem borelCaratheodory_deriv_at_center {f : ℂ → ℂ} {z₀ : ℂ} {M R : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) :
    ‖deriv f z₀‖ ≤ (2 / R) * (M - (f z₀).re) := by
  have hd : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => ‖(f (z₀ + (t : ℂ)) - f z₀) / (t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv f z₀‖) := by
    have h1 : Tendsto (fun w : ℂ => (f (z₀ + w) - f z₀) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f z₀)) := by
      have hs := hd.tendsto_slope_zero
      refine hs.congr' (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    exact (h1.comp h2).norm
  have hlim_rhs : Tendsto (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / R) * (M - (f z₀).re))) := by
    have hcont : ContinuousAt (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re)) 0 := by
      have hsub : ContinuousAt (fun t : ℝ => R - t) 0 := continuousAt_const.sub continuousAt_id
      have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
      exact ((continuousAt_const.div hsub hne).mul continuousAt_const)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht0 : 0 < t := ht.1
  have htR : t < R := ht.2
  have hbc := borelCaratheodory_sub_center hR htR hf hre
    (z := z₀ + (t : ℂ)) (r := t) (by simp [Real.norm_of_nonneg ht0.le])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
  have hmul : (2 / (R - t)) * (M - (f z₀).re) * t = (2 * t / (R - t)) * (M - (f z₀).re) := by
    ring
  linarith

private lemma circleIntegral_sub_sq_inv_mul_eq_deriv {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ Metric.ball c R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f z = (2 * Real.pi * I) * deriv f w := by
  have hmem_nhds : Metric.closedBall c R ∈ 𝓝 w :=
    Filter.mem_of_superset (Metric.ball_mem_nhds w (sub_pos.mpr (Metric.mem_ball.mp hw)))
      (fun x hx => by
        rw [Metric.mem_closedBall]
        exact le_of_lt (lt_of_le_of_lt (dist_triangle x w c) (by
          rw [Metric.mem_ball] at hx
          linarith)))
  have hds_diff : DifferentiableOn ℂ (dslope f w) (Metric.closedBall c R) :=
    (Complex.differentiableOn_dslope hmem_nhds).mpr hf
  have hds_dc : DiffContOnCl ℂ (dslope f w) (Metric.ball c R) := by
    refine ⟨hds_diff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR.ne']
    exact hds_diff.continuousOn
  have hcauchy := hds_dc.circleIntegral_sub_inv_smul hw
  rw [dslope_same] at hcauchy
  
  have hzero : ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f w = 0 := by
    unfold circleIntegral
    have hcm_ne : ∀ θ : ℝ, circleMap c R θ - w ≠ 0 := by
      intro θ h0
      have heq : circleMap c R θ = w := sub_eq_zero.mp h0
      have hdist : dist w c = R := by
        rw [← heq]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere c hR.le θ)
      exact (Metric.mem_ball.mp hw).ne hdist
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => -(circleMap c R t - w)⁻¹ * f w)
          (deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => circleMap c R t - w) (deriv (circleMap c R) θ) θ := by
        rw [deriv_circleMap]
        exact (hasDerivAt_circleMap c R θ).sub_const w
      have h2 := (h1.inv (hcm_ne θ)).neg.mul_const (f w)
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hcm_ne θ]
    have hcont : ContinuousOn (fun θ : ℝ =>
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w))
        (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
      have hEq : (fun θ : ℝ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap c R θ
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap c R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => (circleMap c R θ - w)⁻¹ ^ 2 * f w)
          (Set.uIcc 0 (2 * Real.pi)) :=
        ((ContinuousOn.inv₀ ((continuous_circleMap c R).continuousOn.sub continuousOn_const)
          (fun θ _ => hcm_ne θ)).pow 2).mul continuousOn_const
      exact h1.smul h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h2pi : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simp [circleMap, Complex.exp_two_pi_mul_I]
    rw [h2pi, sub_self]
  have hcongr : EqOn (fun z : ℂ => (z - w)⁻¹ • dslope f w z)
      (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z - (z - w)⁻¹ ^ 2 * f w) (Metric.sphere c R) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hzw : z ≠ w := by
      intro h; subst h; exact (Metric.mem_ball.mp hw).ne hz
    dsimp only
    rw [dslope_of_ne f hzw, slope_def_field, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzw]
  have hint1 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      (hf.continuousOn.mono Metric.sphere_subset_closedBall)
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hint2 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f w) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      continuousOn_const
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hsub := circleIntegral.integral_sub hint1 hint2
  rw [hzero, sub_zero] at hsub
  rw [← hsub, ← circleIntegral.integral_congr hR.le hcongr]
  simpa [smul_eq_mul] using hcauchy

theorem borelCaratheodory_deriv_le {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ R))
    (hre : ∀ ζ ∈ Metric.closedBall z₀ R, (f ζ).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖deriv f z‖ ≤ (2 * R / (R - r) ^ 2) * (M - (f z₀).re) := by
  have hz_ball : z ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hz hrR
  set w : ℂ := z - z₀ with hw_def
  have hw_norm : ‖w‖ ≤ r := hz
  have hw_lt : ‖w‖ < R := lt_of_le_of_lt hz hrR
  
  have hcauchy := circleIntegral_sub_sq_inv_mul_eq_deriv hR hz_ball hf

  have hden_ne : ∀ ζ ∈ Metric.closedBall z₀ R,
      (R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀) ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ w * (ζ - z₀) := sub_eq_zero.mp h0
    have hn := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
    have hlt : ‖w‖ * ‖ζ - z₀‖ < R ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg (ζ - z₀)]
    linarith
  have hconj_zero :
      ∮ ζ in C(z₀, R), f ζ * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀))⁻¹ ^ 2 = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty ?_ ?_
    · refine (hf.continuousOn.mul continuousOn_const).mul ?_
      refine (ContinuousOn.inv₀ (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (fun ζ hζ => hden_ne ζ hζ)).pow 2
    · intro ζ hζ
      have hζ_ball : ζ ∈ Metric.ball z₀ R := hζ.1
      have hζ_cb : ζ ∈ Metric.closedBall z₀ R := Metric.ball_subset_closedBall hζ_ball
      have hf_at : DifferentiableAt ℂ f ζ :=
        (hf.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
      have hden_at : DifferentiableAt ℂ
          (fun u : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ w * (u - z₀)) ζ :=
        (differentiableAt_const _).sub
          ((differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _)))
      exact (hf_at.mul (differentiableAt_const _)).mul ((hden_at.inv (hden_ne ζ hζ_cb)).pow 2)
  
  have hM_zero : ∮ ζ in C(z₀, R), (ζ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ) = 0 := by
    have hconst := circleIntegral_sub_sq_inv_mul_eq_deriv (f := fun _ => ((2 * M : ℝ) : ℂ))
      hR hz_ball (differentiableOn_const _)
    simpa [deriv_const] using hconst
  
  have hmean := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hR Set.countable_empty hf.continuousOn
    (fun ζ hζ => (hf.mono Metric.ball_subset_closedBall).differentiableAt
      (Metric.isOpen_ball.mem_nhds hζ.1))
  
  unfold circleIntegral at hcauchy hconj_zero hM_zero hmean
  
  have hkern_conj : ∀ θ : ℝ,
      starRingEnd ℂ (deriv (circleMap z₀ R) θ *
        (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) =
      -(deriv (circleMap z₀ R) θ *
        ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) := by
    intro θ
    set e : ℂ := cexp ((θ : ℂ) * I) with he_def
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have he_conj : starRingEnd ℂ e = e⁻¹ := by
      rw [he_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        Complex.exp_neg]
    have hcm : circleMap z₀ R θ - z₀ = (R : ℂ) * e := by simp [circleMap, he_def]
    have hcm_z : circleMap z₀ R θ - z = (R : ℂ) * e - w := by
      rw [hw_def]; simp [circleMap, he_def]; ring
    have hdcm : deriv (circleMap z₀ R) θ = (R : ℂ) * e * I := by
      rw [deriv_circleMap, circleMap, zero_add, he_def]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hsub_ne : (R : ℂ) * e - w ≠ 0 := by
      intro h0
      have h1 : (R : ℂ) * e = w := sub_eq_zero.mp h0
      have hn := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, he_def,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      linarith
    rw [hcm, hcm_z, hdcm, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_inv₀, map_sub, map_pow, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
      he_conj, Complex.conj_conj]
    have hfac : (R : ℂ) ^ 2 - w * ((R : ℂ) * e⁻¹) = (R : ℂ) * e⁻¹ * ((R : ℂ) * e - w) := by
      field_simp [he_ne]
    rw [hfac]
    field_simp [hRne, he_ne, hsub_ne]
  
  have hconj_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) = 0 := by
    have hint_conj : IntervalIntegrable (fun θ : ℝ =>
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2))
        volume 0 (2 * Real.pi) := by
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact deriv_circleMap z₀ R θ
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ) * (R : ℂ) ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) :=
        (hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
          (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))).mul
          continuousOn_const
      have h3 : ContinuousOn (fun θ : ℝ =>
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul
          ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const))) fun θ _ => ?_).pow 2
        exact hden_ne _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
      exact (h1.mul (h2.mul h3)).intervalIntegrable
    have h1 : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) = 0 := by
      simpa [smul_eq_mul] using congrArg (starRingEnd ℂ) hconj_zero
    rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe,
      ← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_conj] at h1
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) = 0 := by
      refine Eq.trans ?_ h1
      refine intervalIntegral.integral_congr fun θ _ => (hkern_conj θ).symm
    rw [intervalIntegral.integral_neg] at h2
    exact neg_eq_zero.mp h2
  
  have hcont_f : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ)) (Set.uIcc 0 (2 * Real.pi)) :=
    hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
      (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
  have hcont_kern : ContinuousOn (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2) (Set.uIcc 0 (2 * Real.pi)) := by
    refine ContinuousOn.mul ?_ ?_
    · show ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi))
      have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap z₀ R θ
      rw [hEq]
      exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
    · refine (ContinuousOn.inv₀ ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const)
        fun θ _ => ?_).pow 2
      intro h0
      have h1 : circleMap z₀ R θ = z := sub_eq_zero.mp h0
      have h2 : dist z z₀ = R := by
        rw [← h1]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
      rw [Metric.mem_ball] at hz_ball
      linarith
  have hint_f : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul hcont_f).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hint_fc : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (Complex.continuous_conj.comp_continuousOn hcont_f)).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply, Function.comp]; ring
  have hint_M : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (continuousOn_const (c := ((2 * M : ℝ) : ℂ)))).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hcomb : (2 * Real.pi * I) * deriv f z =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
          (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
    have h1 : (2 * Real.pi * I) * deriv f z =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ))) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))) := by
      simp only [smul_eq_mul] at hcauchy hM_zero
      rw [hcauchy, hconj_int, hM_zero]
      ring
    rw [h1, ← intervalIntegral.integral_add hint_f hint_fc,
      ← intervalIntegral.integral_sub (hint_f.add hint_fc) hint_M]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hre_sum : f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) =
        (((2 * (f (circleMap z₀ R θ)).re : ℝ) : ℂ)) := by
      simpa using Complex.add_conj (f (circleMap z₀ R θ))
    calc deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)) +
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) -
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))
        = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) - ((2 * M : ℝ) : ℂ)) := by
          ring
      _ = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
          rw [hre_sum]; push_cast; ring
  
  have hmean_re :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (f (circleMap z₀ R θ)).re) =
        2 * Real.pi * (M - (f z₀).re) := by
    have hsimpl : ∀ θ : ℝ,
        deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) =
          I * f (circleMap z₀ R θ) := by
      intro θ
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
      have h1 : circleMap z₀ R θ - z₀ = circleMap 0 R θ := by simp [circleMap]
      have hne : circleMap 0 R θ ≠ 0 := by
        simp [circleMap, hR.ne', Complex.exp_ne_zero]
      rw [h1]
      field_simp [hne]
    have hmean2 : I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        (2 * Real.pi * I) * f z₀ := by
      rw [← intervalIntegral.integral_const_mul]
      have hEq : ∫ θ in (0 : ℝ)..(2 * Real.pi), I * f (circleMap z₀ R θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) :=
        intervalIntegral.integral_congr fun θ _ => (hsimpl θ).symm
      rw [hEq]
      simpa [smul_eq_mul] using hmean
    have hmean3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        ((2 * Real.pi : ℝ) : ℂ) * f z₀ := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [hmean2]; push_cast; ring
    have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap z₀ R θ)).re =
        2 * Real.pi * (f z₀).re := by
      have h1 := congrArg Complex.re hmean3
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hcont_f.intervalIntegrable] at h1
      simpa [Complex.reCLM_apply] using h1
    have hint_re : IntervalIntegrable (fun θ : ℝ => (f (circleMap z₀ R θ)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp_continuousOn hcont_f).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_re,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hre_int]
    ring
  
  have hnorm_lhs : ‖(2 * Real.pi * I) * deriv f z‖ = (2 * Real.pi) * ‖deriv f z‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hRr_pos : 0 < R - r := by linarith
  have hnorm_bound :
      (2 * Real.pi) * ‖deriv f z‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * R / (R - r) ^ 2) * (M - (f (circleMap z₀ R θ)).re) := by
    rw [← hnorm_lhs, hcomb]
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on h2pi_pos.le ?_ ?_ fun θ _ => ?_
    · exact ((hcont_kern.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hcont_f).sub
          continuousOn_const)))).norm).intervalIntegrable
    · exact (continuousOn_const.mul (continuousOn_const.sub
        (Complex.continuous_re.comp_continuousOn hcont_f))).intervalIntegrable
    · have hmem : circleMap z₀ R θ ∈ Metric.closedBall z₀ R :=
        Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ)
      have hMge : 0 ≤ M - (f (circleMap z₀ R θ)).re := sub_nonneg.mpr (hre _ hmem)
      have hdist : R - r ≤ ‖circleMap z₀ R θ - z‖ := by
        have htri : ‖circleMap z₀ R θ - z₀‖ ≤ ‖circleMap z₀ R θ - z‖ + ‖z - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (circleMap z₀ R θ - z) (z - z₀)
        have hnormR : ‖circleMap z₀ R θ - z₀‖ = R := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
        linarith
      have hd_norm : ‖deriv (circleMap z₀ R) θ‖ = R := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]
        simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere (0 : ℂ) hR.le θ)
      rw [norm_mul, norm_mul, norm_pow, norm_inv, hd_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos two_pos, abs_sub_comm, abs_of_nonneg hMge]
      have hinv_le : (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 ≤ ((R - r) ^ 2)⁻¹ := by
        rw [← inv_pow]
        simpa [inv_pow] using inv_anti₀ (sq_pos_of_pos hRr_pos) (pow_le_pow_left₀ hRr_pos.le hdist 2)
      calc R * (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 * (2 * (M - (f (circleMap z₀ R θ)).re))
          ≤ R * ((R - r) ^ 2)⁻¹ * (2 * (M - (f (circleMap z₀ R θ)).re)) := by
            gcongr
        _ = 2 * R / (R - r) ^ 2 * (M - (f (circleMap z₀ R θ)).re) := by ring
  rw [intervalIntegral.integral_const_mul, hmean_re] at hnorm_bound
  have hfinal : (2 * Real.pi) * ‖deriv f z‖ ≤
      (2 * Real.pi) * ((2 * R / (R - r) ^ 2) * (M - (f z₀).re)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal h2pi_pos

def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma blaschkeFactor_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith

theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := blaschkeFactor_denom_ne_zero hR hρ hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [hzr, map_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (w - a) = Complex.normSq w - 2 * (w * starRingEnd ℂ a).re + Complex.normSq a := by
      rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + Complex.normSq a * Complex.normSq w := by
      rw [Complex.normSq_sub, map_pow, Complex.normSq_ofReal, map_mul, Complex.normSq_conj]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, Complex.conj_conj]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, Complex.re_ofReal_mul]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := Complex.conj_re (a * starRingEnd ℂ w)
          rw [map_mul, Complex.conj_conj, mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]

theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold blaschkeFactor
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [blaschkeFactor_eval_center hR, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le]

theorem blaschkeFactor_hasDerivAt_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    HasDerivAt (blaschkeFactor s₀ R ρ)
      (1 / (R : ℂ) - (ρ - s₀) * starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 3) s₀ := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using (hasDerivAt_const s₀ ((R : ℂ) ^ 2)).fun_sub h1
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 hRne]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_logDeriv_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀ =
      1 / (s₀ - ρ) - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
  rw [(blaschkeFactor_hasDerivAt_center hR).deriv, blaschkeFactor_eval_center hR]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsub : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub' : ρ - s₀ ≠ 0 := sub_ne_zero.mpr hne
  have hneg : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
    rw [← map_neg]; congr 1; ring
  rw [hneg]
  field_simp [hRne, hsub, hsub']
  ring

theorem blaschkeFactor_logDeriv_center_re {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  rw [blaschkeFactor_logDeriv_center hR hne, Complex.sub_re, one_div, Complex.inv_re,
    Complex.normSq_eq_norm_sq]
  have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hR2, Complex.div_ofReal_re, Complex.conj_re]
  ring

lemma blaschkeFactor_logDeriv_center_re_nonneg {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hne : ρ ≠ s₀) (hρR : ‖ρ - s₀‖ < R) (hre : ρ.re ≤ s₀.re) :
    0 ≤ (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re := by
  rw [blaschkeFactor_logDeriv_center_re hR hne]
  have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hnorm_lt : ‖s₀ - ρ‖ < R := by rwa [norm_sub_rev]
  have h1 : 1 / R ^ 2 ≤ 1 / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hnorm_lt.le 2)
  exact mul_nonneg (by simp [hre]) (sub_nonneg.mpr h1)

theorem exists_blaschke_factorization {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot
  
  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      · 
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      · 
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          
          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * blaschkeFactor s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := blaschkeFactor_denom_ne_zero hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, blaschkeFactor]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, blaschkeFactor_norm_center hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, List.map_cons, List.prod_cons]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : blaschkeFactor s₀ R ρ ρ = 0 := by simp [blaschkeFactor]
    have hprod_zero : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hden := blaschkeFactor_denom_ne_zero hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold blaschkeFactor at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL

theorem hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

theorem exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (List.mem_cons_self ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (List.mem_cons_self ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    field_simp [ha_nz]

theorem landau_negLogDeriv_full {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖) :
    ∃ L : List ℂ,
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      (-deriv g s₀ / g s₀).re ≤
        (2 / r) * Real.log M -
          (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, h, hL, hL_cov, hh_an, hh_nz, hh_eq, hh_M⟩ :=
    exists_blaschke_factorization hr hrR hg hg0
      (fun z hz => hbd z (Metric.sphere_subset_closedBall hz))
  
  have hprod_le_one : ‖(L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, ‖ρ - s₀‖ ≤ R) →
        ‖(l.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons, norm_mul]
        have ha : ‖blaschkeFactor s₀ R a s₀‖ ≤ 1 := by
          rw [blaschkeFactor_norm_center hR]
          exact (div_le_one hR).mpr (hl a (List.mem_cons_self ..))
        have ht := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))
        nlinarith [norm_nonneg (blaschkeFactor s₀ R a s₀),
          norm_nonneg (t.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod]
    refine haux L fun ρ hρ => ?_
    have h1 : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL ρ hρ).1
    exact h1.trans hrR.le
  have hh0_ge : ‖g s₀‖ ≤ ‖h s₀‖ := by
    have h1 := congrArg norm (hh_eq s₀ (Metric.mem_closedBall_self hR.le))
    rw [norm_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le_one
  have hh0_ne : h s₀ ≠ 0 := hh_nz s₀ (Metric.mem_closedBall_self hr.le)
  have hh0_pos : 0 < ‖h s₀‖ := norm_pos_iff.mpr hh0_ne
  
  have hh_diff : DifferentiableOn ℂ h (Metric.ball s₀ r) :=
    (hh_an.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))).differentiableOn
  obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
    exists_holomorphic_log_ball hr hh_diff (fun z hz => hh_nz z (Metric.ball_subset_closedBall hz))
  have hLog_diff : DifferentiableOn ℂ Log (Metric.ball s₀ r) :=
    fun z hz => (hLog_d z hz).differentiableAt.differentiableWithinAt
  have hLog_re : ∀ z ∈ Metric.ball s₀ r, (Log z).re ≤ Real.log M := by
    intro z hz
    have h1 : Real.exp (Log z).re = ‖h z / h s₀‖ := by
      rw [← Complex.norm_exp, hLog_exp z hz]
    have h2 : ‖h z / h s₀‖ ≤ M := by
      rw [norm_div, div_le_iff₀ hh0_pos]
      have hhz : ‖h z‖ ≤ M * ‖g s₀‖ :=
        hh_M z (Metric.closedBall_subset_closedBall hrR.le (Metric.ball_subset_closedBall hz))
      have hM0 : 0 ≤ M := by linarith
      exact hhz.trans (mul_le_mul_of_nonneg_left hh0_ge hM0)
    have h3 : (Log z).re = Real.log ‖h z / h s₀‖ := by
      rw [← h1, Real.log_exp]
    rw [h3]
    have hpos : 0 < ‖h z / h s₀‖ := by
      rw [norm_div]
      exact div_pos (norm_pos_iff.mpr (hh_nz z (Metric.ball_subset_closedBall hz))) hh0_pos
    exact Real.log_le_log hpos h2
  have hbc_h : ‖deriv h s₀ / h s₀‖ ≤ (2 / r) * Real.log M := by
    have h1 := borelCaratheodory_deriv_at_center hr hLog_diff hLog_re
    rw [(hLog_d s₀ (Metric.mem_ball_self hr)).deriv, hLog0, Complex.zero_re, sub_zero] at h1
    exact h1
  
  have hB_nz : ∀ ρ ∈ L, blaschkeFactor s₀ R ρ s₀ ≠ 0 := by
    intro ρ hρ
    rw [blaschkeFactor_eval_center hR]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ hρ).2.1))
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hP_d := hasDerivAt_logDeriv_list_prod (s₀ := s₀) (L := L)
    (F := fun ρ z => blaschkeFactor s₀ R ρ z)
    (F' := fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀)
    (fun ρ _ => (blaschkeFactor_hasDerivAt_center hR).congr_deriv
      (blaschkeFactor_hasDerivAt_center hR).deriv.symm)
    hB_nz
  have hh_at : HasDerivAt h (deriv h s₀) s₀ :=
    (hh_an s₀ (Metric.mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
  have hmul_d := hh_at.fun_mul hP_d
  have hEq_nhds : g =ᶠ[𝓝 s₀] fun z => h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod := by
    filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
    exact hh_eq z hz
  have hg_d : deriv g s₀ =
      deriv h s₀ * (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod +
      h s₀ * ((L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod *
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum) := by
    rw [hEq_nhds.deriv_eq, hmul_d.deriv]
  have hP_ne : (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod ≠ 0 :=
    List.prod_ne_zero (by
      intro hmem
      obtain ⟨ρ, hρL, h0⟩ := List.mem_map.mp hmem
      exact hB_nz ρ hρL h0)
  have hlogd : deriv g s₀ / g s₀ =
      deriv h s₀ / h s₀ +
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum := by
    rw [hg_d, hh_eq s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [hh0_ne, hP_ne]
  have hre_sum :
      ((L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
      (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    have hmap_re : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ ≠ s₀) →
        ((l.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
        (l.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        rw [blaschkeFactor_logDeriv_center_re hR (hl a (List.mem_cons_self ..)),
          ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))]
    exact hmap_re L (fun ρ hρ => (hL ρ hρ).2.1)
  have hneg_le : (-(deriv h s₀ / h s₀)).re ≤ (2 / r) * Real.log M := by
    rw [Complex.neg_re]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (deriv h s₀ / h s₀))).1
    linarith
  refine ⟨L, hL, hL_cov, ?_⟩
  have hneg_eq : -deriv g s₀ / g s₀ = -(deriv g s₀ / g s₀) := by ring
  rw [hneg_eq, hlogd, neg_add, Complex.add_re, Complex.neg_re, Complex.neg_re, hre_sum]
  rw [Complex.neg_re] at hneg_le
  linarith

theorem landau_negLogDeriv_le {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re) :
    (-deriv g s₀ / g s₀).re ≤ (2 / r) * Real.log M := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, _, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hsum_nonneg :
      0 ≤ (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨ρ, hρL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  linarith

theorem landau_negLogDeriv_le_one_zero {g : ℂ → ℂ} {s₀ ρ₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₀_mem : ρ₀ ∈ Metric.closedBall s₀ r) (hρ₀_zero : g ρ₀ = 0) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₀).re / R ^ 2 - (1 / (s₀ - ρ₀)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hρ₀L : ρ₀ ∈ L := hL_cov ρ₀ hρ₀_mem hρ₀_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nonneg : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  have hterm_le : φ ρ₀ ≤ (L.map φ).sum := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₀ ∈ l → φ ρ₀ ≤ (l.map φ).sum := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro hl hmem
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have ht_nn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun x hx => by
            obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hx
            exact hl ρ (List.mem_cons_of_mem _ hρt)
          linarith
        · have ha_nn : 0 ≤ φ a := hl a (List.mem_cons_self ..)
          have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ)) ht
          linarith
    exact haux L hφ_nonneg hρ₀L
  have hφ_eq : φ ρ₀ = (1 / (s₀ - ρ₀)).re - (s₀ - ρ₀).re / R ^ 2 := by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ₀)).re = (s₀ - ρ₀).re / ‖s₀ - ρ₀‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  linarith

end RHDirect.Stage5ZetaZeroFree
end

end

section

open Filter Set Asymptotics
open scoped Topology ArithmeticFunction

namespace Mo247958

noncomputable def point (u t : ℝ) : ℂ := 1 + (u : ℂ) + Complex.I * (t : ℂ)

lemma point_re (u t : ℝ) : (point u t).re = 1 + u := by
  simp [point, Complex.mul_re]

private noncomputable def coefficient (n : ℕ) : ℂ :=
  ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ)

private noncomputable def eulerLog (s : ℂ) : ℂ := LSeries coefficient s

private lemma norm_coefficient_le (n : ℕ) : ‖coefficient n‖ ≤ 1 := by
  have hn : 0 ≤ Real.log (n : ℝ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hn)
  rw [coefficient, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hn)]
  exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hn

private lemma eulerLog_hasDerivAt {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt eulerLog ((deriv riemannZeta s) / riemannZeta s) s := by
  have hconv : LSeries.abscissaOfAbsConv coefficient < s.re := by
    apply lt_of_le_of_lt ?_ (show (1 : EReal) < (s.re : EReal) by exact_mod_cast hs)
    exact LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_coefficient_le n⟩
  have heq : LSeries.logMul coefficient = fun n : ℕ ↦ (Λ n : ℂ) := by
    funext n
    by_cases hn : Real.log (n : ℝ) = 0
    · have hΛ := le_antisymm (ArithmeticFunction.vonMangoldt_le_log.trans_eq hn)
        (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      simp [LSeries.logMul, coefficient, hΛ]
    · have hc : (Real.log (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [LSeries.logMul, coefficient, Complex.ofReal_div]
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      field_simp
  have h := LSeries_hasDerivAt hconv
  rw [heq, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at h
  change HasDerivAt (LSeries coefficient) _ _
  simpa [neg_div] using h

private noncomputable def kernel (u t : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) ^ (-point u t)

private lemma norm_kernel {n : ℕ} (hn : 0 < n) (u t : ℝ) :
    ‖kernel u t n‖ = (n : ℝ)⁻¹ * Real.exp (-u * Real.log (n : ℝ)) := by
  rw [kernel, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, point_re, neg_add,
    Real.rpow_add (by exact_mod_cast hn), Real.rpow_neg_one,
    Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm (-u)]

private lemma kernel_shift {n : ℕ} (hn : n ≠ 0) (u t : ℝ) :
    kernel u t n = kernel 0 t n * (Real.exp (-u * Real.log (n : ℝ)) : ℂ) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have h : -point u t = -point 0 t + (-(u : ℂ)) := by
    simp [point]
    ring
  rw [kernel, h, Complex.cpow_add _ _ hnC, ← kernel, Complex.cpow_def_of_ne_zero hnC,
    ← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg n),
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 2
  ring

private noncomputable def primeSeries (u t : ℝ) : ℂ :=
  ∑' p : Nat.Primes, kernel u t p

private noncomputable def weightTerm (u t : ℝ) (n : ℕ) : ℂ :=
  LSeries.term (fun n : ℕ ↦ (Λ n : ℂ)) (point u t) n

private lemma weightTerm_eq (u t : ℝ) (n : ℕ) :
    weightTerm u t n = (Λ n : ℂ) * kernel u t n := by
  exact LSeries.term_def₀ (by simp) _ _

private lemma weightTerm_summable {u : ℝ} (hu : 0 < u) (t : ℝ) :
    Summable (weightTerm u t) :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt (by rw [point_re]; linarith)

private lemma norm_weightTerm (p : Nat.Primes) (u t : ℝ) :
    ‖weightTerm u t p‖ = Real.log (p : ℕ) * ‖kernel u t p‖ := by
  rw [weightTerm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    ArithmeticFunction.vonMangoldt_apply_prime p.prop]

private lemma weightTerm_real (u : ℝ) (n : ℕ) :
    (weightTerm u 0 n).re = ‖weightTerm u 0 n‖ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [weightTerm]
  have h : weightTerm u 0 n = ((Λ n * (n : ℝ) ^ (-(1 + u)) : ℝ) : ℂ) := by
    rw [weightTerm_eq, kernel]
    have hs : -point u 0 = ((-(1 + u) : ℝ) : ℂ) := by simp [point]
    rw [hs, ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  rw [h, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))).symm

private lemma weightTerm_tsum_norm_le {u : ℝ} (hu : 0 < u) :
    ∑' n, ‖weightTerm u 0 n‖ ≤ ‖LSeries (fun n : ℕ ↦ (Λ n : ℂ)) (point u 0)‖ := by
  rw [← tsum_congr (weightTerm_real u), ← Complex.re_tsum (weightTerm_summable hu 0)]
  exact Complex.re_le_norm _

private lemma weightTerm_bound :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧ ∀ u, 0 < u → u ≤ u₀ →
      u * (∑' n, ‖weightTerm u 0 n‖) ≤ C := by
  obtain ⟨A, hAp, hA⟩ := log_deriv_riemannZeta_add_inv_sub_bounded.exists_nonneg
  have hneigh : ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      ‖deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹‖ ≤ A :=
    hA.bound.mono fun s hs => by simpa using hs
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.mp hneigh
  let u₀ := min 1 (δ / 2)
  have hu₀p : 0 < u₀ := lt_min zero_lt_one (by positivity)
  have hu₀l : u₀ ≤ 1 := min_le_left _ _
  refine ⟨A + 1, u₀, by linarith, hu₀p, fun u hu huu => ?_⟩
  have hdis : point u 0 - 1 = (u : ℂ) := by simp [point]
  have hs : point u 0 ≠ 1 := by
    intro he
    rw [he, sub_self] at hdis
    exact hu.ne' (by exact_mod_cast hdis.symm)
  have hd : dist (point u 0) 1 < δ := by
    rw [dist_eq_norm, hdis, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact huu.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hb := hδb (show point u 0 ∈ Metric.ball 1 δ ∩ ({1} : Set ℂ)ᶜ from ⟨hd, by simpa using hs⟩)
  have heq : ‖(point u 0 - 1)⁻¹‖ = u⁻¹ := by
    rw [hdis, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  have hbound :
      ‖deriv riemannZeta (point u 0) / riemannZeta (point u 0)‖ ≤ A + u⁻¹ := by
    calc
      _ = ‖(deriv riemannZeta (point u 0) / riemannZeta (point u 0) +
          (point u 0 - 1)⁻¹) - (point u 0 - 1)⁻¹‖ := by rw [add_sub_cancel_right]
      _ ≤ A + u⁻¹ := (norm_sub_le _ _).trans (add_le_add hb heq.le)
  calc
    _ ≤ u * ‖LSeries (fun n : ℕ ↦ (Λ n : ℂ)) (point u 0)‖ :=
      mul_le_mul_of_nonneg_left (weightTerm_tsum_norm_le hu) hu.le
    _ ≤ u * (A + u⁻¹) := by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
          (by rw [point_re]; linarith), neg_div, norm_neg]
      exact mul_le_mul_of_nonneg_left hbound hu.le
    _ = u * A + 1 := by rw [mul_add, mul_inv_cancel₀ hu.ne']
    _ ≤ A + 1 := by linarith [mul_le_of_le_one_left hAp (huu.trans hu₀l)]

private lemma kernel_summable {u : ℝ} (hu : 0 < u) (t : ℝ) :
    Summable (fun p : Nat.Primes ↦ kernel u t p) := by
  have h : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-(1+u))) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  apply Summable.of_norm
  exact h.congr fun p => by simp [kernel, Complex.norm_natCast_cpow_of_pos p.prop.pos, point_re]

private lemma eulerLog_eq_primeLogs {u : ℝ} (hu : 0 < u) (t : ℝ) :
    eulerLog (point u t) = ∑' p : Nat.Primes, -Complex.log (1 - kernel u t p) := by
  have hs : 1 < (point u t).re := by rw [point_re]; linarith
  have h := DirichletCharacter.eulerProduct_log_eq_LSeries (1 : DirichletCharacter ℂ 1) hs
  symm
  unfold eulerLog
  have hc : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) n * (Λ n : ℂ) / (Real.log (n : ℝ) : ℂ)) =
      coefficient := by
    funext n
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, coefficient,
      Complex.ofReal_div]
  rw [← hc, ← h]
  apply tsum_congr
  intro p
  simp [kernel, MulChar.one_apply (isUnit_of_subsingleton _)]

private lemma norm_eulerLog_sub_primeSeries {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖eulerLog (point u t) - primeSeries u t‖ ≤
      ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
  have hs : 1 < (point u t).re := by rw [point_re]; linarith
  have hns (p : Nat.Primes) : ‖kernel u t p‖ ≤ 1 / 2 :=
    Complex.norm_prime_cpow_le_one_half p hs
  have hsq (p : Nat.Primes) : ‖kernel u t p‖ ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
    rw [norm_kernel p.prop.pos]
    have h : Real.exp (-u * Real.log (p : ℕ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
    calc
      (((p : ℕ) : ℝ)⁻¹ * Real.exp (-u * Real.log (p : ℕ))) ^ 2 ≤
          (((p : ℕ) : ℝ)⁻¹ * 1) ^ 2 := by gcongr
      _ = ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
        rw [mul_one, ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  have hnorm (p : Nat.Primes) : ‖-Complex.log (1 - kernel u t p) - kernel u t p‖ ≤
      ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
    have hz : ‖kernel u t p‖ < 1 := (hns p).trans_lt (by norm_num)
    rw [← Complex.log_inv (1 - kernel u t p) (Complex.slitPlane_arg_ne_pi
      (show 1 - kernel u t p ∈ Complex.slitPlane by
        simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one
          (z := -kernel u t p) (by simpa using hz)))]
    refine (Complex.norm_log_one_sub_inv_sub_self_le hz).trans ?_
    have hden : 0 < 1 - ‖kernel u t p‖ := by linarith
    have hinv : (1 - ‖kernel u t p‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hden]
      linarith [hns p]
    exact (by
      calc
        _ ≤ ‖kernel u t p‖ ^ 2 * 2 / 2 := by gcongr
        _ = _ := by ring : _ ≤ ‖kernel u t p‖ ^ 2).trans (hsq p)
  have hsum : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  have hdiff : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - kernel u t p) - kernel u t p) :=
    .of_norm_bounded hsum hnorm
  have hlog : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - kernel u t p)) := by
    simpa only [sub_add_cancel] using hdiff.add (kernel_summable hu t)
  rw [eulerLog_eq_primeLogs hu, primeSeries, ← hlog.tsum_sub (kernel_summable hu t)]
  exact (norm_tsum_le_tsum_norm hdiff.norm).trans (hdiff.norm.tsum_le_tsum hnorm hsum)

private noncomputable def sharp (P : ℕ → Prop) [DecidablePred P] (t : ℝ) : ℂ :=
  ∑' p : Nat.Primes, if P p then kernel 0 t p else 0

private lemma sharp_smoothing {P : ℕ → Prop} [DecidablePred P] {u : ℝ} (hu : 0 < u)
    (hin : ∀ p : Nat.Primes, P p → Real.log (p : ℕ) ≤ u⁻¹)
    (hout : ∀ p : Nat.Primes, ¬ P p → u⁻¹ ≤ Real.log (p : ℕ)) (t : ℝ) :
    (Summable fun p : Nat.Primes ↦ if P p then kernel 0 t p else 0) ∧
      ‖sharp P t - primeSeries u t‖ ≤
        Real.exp 1 * (u * ∑' n, ‖weightTerm u 0 n‖) := by
  have hpoint (p : Nat.Primes) : ‖(if P p then kernel 0 t p else 0) - kernel u t p‖ ≤
      (Real.exp 1 * u) * ‖weightTerm u 0 p‖ := by
    let v := u * Real.log (p : ℕ)
    have hv : 0 ≤ v := mul_nonneg hu.le (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
    have hsign : -u * Real.log (p : ℕ) = -v := by simp [v, neg_mul]
    have hnorm : ‖kernel 0 t p‖ = ((p : ℕ) : ℝ)⁻¹ := by simp [norm_kernel p.prop.pos]
    have herror : |(if P p then (1 : ℝ) else 0) - Real.exp (-v)| ≤
        Real.exp 1 * v * Real.exp (-v) := by
      by_cases hp : P p
      · have hv1 : v ≤ 1 := by
          calc
            _ ≤ u * u⁻¹ := mul_le_mul_of_nonneg_left (hin p hp) hu.le
            _ = 1 := mul_inv_cancel₀ hu.ne'
        rw [if_pos hp, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)))]
        calc
          _ ≤ v := by linarith [Real.add_one_le_exp (-v)]
          _ ≤ _ := by
            rw [mul_right_comm, ← Real.exp_add]
            exact le_mul_of_one_le_left hv (Real.one_le_exp_iff.mpr (by linarith))
      · have hv1 : 1 ≤ v := by
          calc
            1 = u * u⁻¹ := (mul_inv_cancel₀ hu.ne').symm
            _ ≤ v := mul_le_mul_of_nonneg_left (hout p hp) hu.le
        rw [if_neg hp, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
        have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
        calc
          _ = 1 * 1 * Real.exp (-v) := by ring
          _ ≤ _ := by gcongr
    have heq : (if P p then kernel 0 t p else 0) - kernel u t p =
      kernel 0 t p * (((if P p then (1 : ℝ) else 0) - Real.exp (-v) : ℝ) : ℂ) := by
      rw [kernel_shift p.prop.ne_zero u t, hsign]
      split_ifs <;> simp [mul_sub]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm, norm_weightTerm, norm_kernel p.prop.pos, hsign]
    refine (mul_le_mul_of_nonneg_left herror (by positivity)).trans_eq ?_
    dsimp [v]
    ring
  have hw := (weightTerm_summable hu 0).norm
  have hp := hw.subtype {n | n.Prime}
  have herr : Summable (fun p : Nat.Primes ↦ (if P p then kernel 0 t p else 0) - kernel u t p) :=
    .of_norm_bounded (hp.mul_left (Real.exp 1 * u)) hpoint
  have hsharp : Summable (fun p : Nat.Primes ↦ if P p then kernel 0 t p else 0) := by
    simpa only [sub_add_cancel] using herr.add (kernel_summable hu t)
  refine ⟨hsharp, ?_⟩
  rw [sharp, primeSeries, ← hsharp.tsum_sub (kernel_summable hu t)]
  calc
    _ ≤ ∑' p : Nat.Primes, ‖(if P p then kernel 0 t p else 0) - kernel u t p‖ :=
      norm_tsum_le_tsum_norm herr.norm
    _ ≤ ∑' p : Nat.Primes, (Real.exp 1 * u) * ‖weightTerm u 0 p‖ :=
      herr.norm.tsum_le_tsum hpoint (hp.mul_left (Real.exp 1 * u))
    _ ≤ _ := by
      rw [tsum_mul_left, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw.tsum_subtype_le _ _ (fun n ↦ norm_nonneg _))
        (by positivity)

private lemma sharp_difference {x y : ℝ} (hx : 0 ≤ x) (hxy : y ≤ x) (t : ℝ)
    (hxs : Summable (fun p : Nat.Primes ↦ if (p : ℕ) ≤ x then kernel 0 t p else 0))
    (hys : Summable (fun p : Nat.Primes ↦ if (p : ℕ) < y then kernel 0 t p else 0))
    (hy : y = Real.exp (Real.log x ^ ((3 : ℝ) / 4))) :
    OMA.S_mo_247958.primeSum x t =
      sharp (fun p ↦ (p : ℝ) ≤ x) t - sharp (fun p ↦ (p : ℝ) < y) t := by
  classical
  rw [sharp, sharp, ← hxs.tsum_sub hys]
  let f (n : ℕ) : ℂ :=
    (if (n : ℝ) ≤ x then kernel 0 t n else 0) - (if (n : ℝ) < y then kernel 0 t n else 0)
  change _ = ∑' p : {p : ℕ // p.Prime}, f ↑p
  have hfSum : (∑' p : {p : ℕ // p.Prime}, f ↑p) =
      ∑' n, {n : ℕ | n.Prime}.indicator f n := tsum_subtype (s := {n : ℕ | n.Prime}) f
  rw [hfSum]
  have hcut : ∀ n : ℕ, {n : ℕ | n.Prime}.indicator f n =
      if n.Prime ∧ y ≤ (n : ℝ) ∧ (n : ℝ) ≤ x then kernel 0 t n else 0 := by
    intro n
    by_cases hn : n.Prime
    · have hmem : n ∈ {n : ℕ | n.Prime} := hn
      rw [Set.indicator_of_mem hmem]
      by_cases hy : (n : ℝ) < y
      · simp [f, hn, hy, hy.le.trans hxy, not_le.mpr hy]
      · simp [f, hn, hy, le_of_not_gt hy]
    · have hmem : n ∉ {n : ℕ | n.Prime} := hn
      rw [Set.indicator_of_notMem hmem]
      simp [hn]
  simp_rw [hcut]
  rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1))]
  · rw [← Finset.sum_filter, OMA.S_mo_247958.primeSum, ← hy]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [kernel, Complex.cpow_neg, one_div]
    simp [point]
  · intro p hp
    have hpx : ¬ (p : ℝ) ≤ x := fun h =>
      hp (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h)))
    simp [hpx]

private lemma norm_logDeriv_le {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖deriv riemannZeta (point u t) / riemannZeta (point u t)‖ ≤
      ∑' n, ‖weightTerm u 0 n‖ := by
  have hs : 1 < (point u t).re := by rw [point_re]; linarith
  rw [← norm_neg (_ / _), ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  change ‖∑' n, weightTerm u t n‖ ≤ _
  refine (norm_tsum_le_tsum_norm (weightTerm_summable hu t).norm).trans_eq ?_
  apply tsum_congr
  intro n
  simp only [weightTerm, LSeries.norm_term_eq, point_re]

private lemma horizontal_derivative {u : ℝ} (hu : 0 < u) (t : ℝ) :
    HasDerivAt (fun v : ℝ ↦ eulerLog (point v t))
      (deriv riemannZeta (point u t) / riemannZeta (point u t)) u := by
  have hs : 1 < (point u t).re := by rw [point_re]; linarith
  have hlin : HasDerivAt (fun z : ℂ ↦ 1 + z + Complex.I * (t : ℂ)) 1 (u : ℂ) := by
    simpa using (((hasDerivAt_id (u : ℂ)).const_add (1 : ℂ)).add_const (Complex.I * (t : ℂ)))
  simpa [point] using ((eulerLog_hasDerivAt hs).comp (u : ℂ) hlin).comp_ofReal

private lemma exp_horizontal_derivative (v t : ℝ) :
    HasDerivAt (fun v : ℝ ↦ eulerLog (point (Real.exp v) t))
      ((deriv riemannZeta (point (Real.exp v) t) / riemannZeta (point (Real.exp v) t)) *
        (Real.exp v : ℂ)) v :=
  by
    have h := (horizontal_derivative (Real.exp_pos v) t).scomp v (Real.hasDerivAt_exp v)
    simpa [Function.comp_def, Complex.real_smul, mul_comm] using h

private lemma eulerLog_change_exp {C u₀ a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ u₀)
    (hC : ∀ u, 0 < u → u ≤ u₀ → u * (∑' n, ‖weightTerm u 0 n‖) ≤ C) :
    ‖eulerLog (point b t) - eulerLog (point a t)‖ ≤ C * (Real.log b - Real.log a) := by
  have hb' : 0 < b := ha.trans_le hab
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := Real.log a) (b := Real.log b) (C := C)
    (fun v _ => (exp_horizontal_derivative v t).hasDerivWithinAt)
    (fun v hv => by
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      refine (mul_le_mul_of_nonneg_left (norm_logDeriv_le (Real.exp_pos _) t)
        (Real.exp_pos _).le).trans (hC _ (Real.exp_pos _) ?_)
      exact (Real.exp_le_exp.mpr hv.2.le).trans (by rwa [Real.exp_log hb']))
    (Real.log b) ⟨hlog, le_rfl⟩
  simpa [Real.exp_log ha, Real.exp_log hb'] using h

private lemma eulerLog_change {a b t C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC : ∀ u ∈ Icc a b, ‖deriv riemannZeta (point u t) / riemannZeta (point u t)‖ ≤ C) :
    ‖eulerLog (point b t) - eulerLog (point a t)‖ ≤ C * (b-a) :=
  norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (horizontal_derivative (ha.trans_le hu.1) t).hasDerivWithinAt)
    (fun u hu => hC u ⟨hu.1, hu.2.le⟩) b ⟨hab, le_rfl⟩

private lemma sharply_truncated_bound {x : ℝ} (hx : 1 ≤ Real.log x) (hx0 : 0 < x)
    {C u₀ : ℝ} (hu₀ : (Real.log x ^ ((3 : ℝ) / 4))⁻¹ ≤ u₀)
    (hC : ∀ u, 0 < u → u ≤ u₀ → u * (∑' n, ‖weightTerm u 0 n‖) ≤ C) (t : ℝ) :
    ‖OMA.S_mo_247958.primeSum x t‖ ≤
      ‖eulerLog (point (Real.log x)⁻¹ t) -
        eulerLog (point (Real.log x ^ ((3 : ℝ) / 4))⁻¹ t)‖ +
      2 * (Real.exp 1 * C + ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ)) := by
  classical
  let a := (Real.log x)⁻¹
  let b := (Real.log x ^ ((3 : ℝ) / 4))⁻¹
  let y := Real.exp (Real.log x ^ ((3 : ℝ) / 4))
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have hp : 0 < Real.log x ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
  have hb : 0 < b := inv_pos.mpr hp
  have hrw : Real.log x ^ ((3 : ℝ) / 4) ≤ Real.log x := by
    calc
      _ ≤ Real.log x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = _ := Real.rpow_one _
  have hyx : y ≤ x := by
    dsimp [y]
    exact (Real.exp_le_exp.mpr hrw).trans_eq (Real.exp_log hx0)
  have hab : a ≤ b := inv_anti₀ hp hrw
  obtain ⟨hxs, hxe⟩ := sharp_smoothing (P := fun p ↦ (p : ℝ) ≤ x) ha
    (fun p hp => by simpa [a] using Real.log_le_log (by exact_mod_cast p.prop.pos) hp)
    (fun p hp => by simpa [a] using Real.log_le_log hx0 (le_of_not_ge hp)) t
  obtain ⟨hys, hye⟩ := sharp_smoothing (P := fun p ↦ (p : ℝ) < y) hb
    (fun p hp => by simpa [b, y] using Real.log_le_log (by exact_mod_cast p.prop.pos) hp.le)
    (fun p hp => by simpa [b, y] using Real.log_le_log (Real.exp_pos _) (le_of_not_gt hp)) t
  have heA := norm_eulerLog_sub_primeSeries ha t
  have heB := norm_eulerLog_sub_primeSeries hb t
  have hA := hxe.trans (mul_le_mul_of_nonneg_left (hC a ha (hab.trans hu₀)) (Real.exp_pos _).le)
  have hB := hye.trans (mul_le_mul_of_nonneg_left (hC b hb hu₀) (Real.exp_pos _).le)
  rw [sharp_difference hx0.le hyx t hxs hys rfl]
  let E := Real.exp 1 * C + ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ)
  let A := sharp (fun p ↦ (p : ℝ) ≤ x) t
  let B := sharp (fun p ↦ (p : ℝ) < y) t
  have hAB : ‖A - eulerLog (point a t)‖ ≤ E :=
    (norm_sub_le_norm_sub_add_norm_sub A (primeSeries a t) (eulerLog (point a t))).trans
      (add_le_add hA (by rwa [norm_sub_rev]))
  have hBB : ‖eulerLog (point b t) - B‖ ≤ E := by
    rw [norm_sub_rev]
    exact (norm_sub_le_norm_sub_add_norm_sub B (primeSeries b t) (eulerLog (point b t))).trans
      (add_le_add hB (by rwa [norm_sub_rev]))
  change ‖A-B‖ ≤ ‖eulerLog (point a t) - eulerLog (point b t)‖ + 2 * E
  have h := norm_sub_le_norm_sub_add_norm_sub A (eulerLog (point a t)) B
  have h' := norm_sub_le_norm_sub_add_norm_sub (eulerLog (point a t)) (eulerLog (point b t)) B
  linarith

theorem solution_of_logDeriv
    (hζ : ∀ b : ℝ, 3 / 4 < b → b < 1 → ∀ᶠ x : ℝ in atTop,
      ∀ t u : ℝ, 1 ≤ t → t ≤ x → 0 < u → (Real.log x)⁻¹ ≤ u → u ≤ (Real.log x ^ b)⁻¹ →
        ‖deriv riemannZeta (point u t) / riemannZeta (point u t)‖ ≤ Real.log x ^ b) :
    type_of% @OMA.S_mo_247958.main := by
  intro ε hε
  obtain ⟨C,u₀,hC0,hu₀,hC⟩ := weightTerm_bound
  let d := min (1/8 : ℝ) (ε / (2 * (C + 1)))
  let b := 3/4 + d
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hb₁ : 3/4 < b := by dsimp [b]; linarith
  have hb₂ : b < 1 := by dsimp [b]; linarith [min_le_left (1/8 : ℝ) (ε/(2*(C+1)))]
  have hCd : C * d ≤ ε / 2 := by
    calc
      _ ≤ (C+1) * d := by gcongr; linarith
      _ ≤ (C+1) * (ε / (2 * (C + 1))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp <;> ring
  let E := Real.exp 1 * C + ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ)
  have hz : ∀ᶠ x : ℝ in atTop, (Real.log x ^ ((3 : ℝ) / 4))⁻¹ ≤ u₀ := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).comp Real.tendsto_log_atTop
    filter_upwards [ht.eventually_ge_atTop u₀⁻¹] with x hx
    simpa using inv_anti₀ (inv_pos.mpr hu₀) hx
  have hxlog := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have hxloglog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    ((1 + 2 * E) / (ε / 2))
  have hAll : ∀ᶠ x : ℝ in atTop, 3 ≤ x ∧ ∀ t : ℝ, 1 ≤ t → t ≤ x →
      ‖OMA.S_mo_247958.primeSum x t‖ ≤ ε * Real.log (Real.log x) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ), hxlog, hxloglog, hz, hζ b hb₁ hb₂] with
      x hx hxlog hlarge hsmall hζ
    refine ⟨hx, fun t ht htx => ?_⟩
    let L := Real.log x
    let a := L⁻¹
    let c := (L ^ b)⁻¹
    let y := (L ^ (3/4 : ℝ))⁻¹
    have hL : 0 < L := by linarith
    have ha : 0 < a := by positivity
    have hc : 0 < c := by positivity
    have hy : 0 < y := by positivity
    have hac : a ≤ c := by
      apply inv_anti₀ (Real.rpow_pos_of_pos hL b)
      calc
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxlog hb₂.le
        _ = _ := Real.rpow_one _
    have hcy : c ≤ y := inv_anti₀ (Real.rpow_pos_of_pos hL _) <|
      Real.rpow_le_rpow_of_exponent_le hxlog hb₁.le
    have hs := sharply_truncated_bound hxlog (by linarith) hsmall hC t
    have hhead := eulerLog_change ha hac (t := t) (C := L ^ b)
      (fun u hu => hζ t u ht htx (ha.trans_le hu.1) hu.1 hu.2)
    have hmain : ‖eulerLog (point a t) - eulerLog (point c t)‖ ≤ 1 := by
      rw [norm_sub_rev]
      refine hhead.trans ?_
      calc
        _ ≤ (L ^ b) * c := by gcongr; linarith
        _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hL b).ne'
    have hrest := eulerLog_change_exp hc hcy hsmall hC (t := t)
    have hdiff : Real.log y - Real.log c = d * Real.log L := by
      dsimp only [y, c]
      rw [Real.log_inv, Real.log_inv, Real.log_rpow hL, Real.log_rpow hL]
      dsimp [b]
      ring
    rw [hdiff] at hrest
    have hsplit := norm_sub_le_norm_sub_add_norm_sub (eulerLog (point a t))
      (eulerLog (point c t)) (eulerLog (point y t))
    rw [norm_sub_rev (eulerLog (point c t))] at hsplit
    change ‖OMA.S_mo_247958.primeSum x t‖ ≤ _ at hs
    have hnonneg : 0 ≤ Real.log L := Real.log_nonneg hxlog
    have hmul := mul_le_mul_of_nonneg_right hCd hnonneg
    have hlarge' := (div_le_iff₀ (by positivity : 0 < ε/2)).mp hlarge
    change 1 + 2 * E ≤ Real.log L * (ε/2) at hlarge' 
    calc
      ‖OMA.S_mo_247958.primeSum x t‖ ≤ 1 + C * (d * Real.log L) + 2 * E :=
        hs.trans (add_le_add_left (hsplit.trans (add_le_add hmain hrest)) _)
      _ ≤ _ := by rw [← mul_assoc]; linarith
  obtain ⟨X,hX⟩ := eventually_atTop.mp hAll
  exact ⟨X, (hX X le_rfl).1, fun x t hx => (hX x hx).2 t⟩

end Mo247958

end

section

open Real Finset Filter Asymptotics
open scoped Topology

namespace Mo247958

open OMA.Erdos377M2

private lemma eventually_log_sq_le_rpow {d : ℝ} (hd : 0 < d) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, K * (Real.log L)^2 ≤ L^d := by
  have ht := (isLittleO_log_rpow_atTop (show 0 < d/2 by linarith)).tendsto_div_nhds_zero
  have hs : ∀ᶠ L : ℝ in atTop, Real.log L / L^(d/2) < 1 / Real.sqrt K :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs] with L hL h
  have hLp : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have h' := (div_lt_iff₀ (Real.rpow_pos_of_pos hLp _)).mp h
  have h'' : Real.sqrt K * Real.log L ≤ L^(d/2) := by
    have := (lt_div_iff₀ (Real.sqrt_pos.mpr hK)).mp (by rwa [one_div_mul_eq_div] at h' : _)
    linarith
  have hh := pow_le_pow_left₀ (show 0 ≤ Real.sqrt K * Real.log L by positivity) h'' 2
  have hr : (L^(d/2))^2 = L^d := by
    rw [← Real.rpow_natCast (L ^ (d/2)), ← Real.rpow_mul hLp.le]
    congr 1
    push_cast
    ring
  simpa only [mul_pow, Real.sq_sqrt hK.le,hr] using hh

set_option maxHeartbeats 1800000 in
theorem uniform_log_sum (vlog : ∀ {M N k l : ℕ} {α : ℝ}
    (hMN : M ≤ N) (hN2M : N ≤ 2 * M)
    (hM : 100 ≤ M) (hk : 16 ≤ k) (hl : 1 ≤ l)
    (hα_lo : (M : ℝ) ^ ((3 : ℝ) / 4) ≤ α)
    (hα_hi : α ≤ (M : ℝ) ^ ((k : ℝ) / 2))
    (hkY : 16 * k ≤ Nat.sqrt M) ,
    let s := k ^ 2 + k * l
    let Y := Nat.sqrt M
    let δ : ℝ := ((k * (k + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (k : ℝ)) ^ l
    ‖∑ x ∈ Ioc M N, e (α * Real.log x : ℝ)‖ ≤
      4 * (M : ℝ) * ((4 * (s : ℝ)) ^ (5 * k) * (Y : ℝ) ^ ((-1 / 2 + δ) / (2 * (s : ℝ))) + 1 / (Y : ℝ)) +
      10 * (k : ℝ) * (Y : ℝ)) {q : ℝ} (hq : 3/4 < q) (hq' : q < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (a : ℝ) (M N : ℕ), a ≤ Real.exp (2 * L) →
      Real.exp (L^q / 2) ≤ (M : ℝ) → (M : ℝ)^((3:ℝ)/4) ≤ a →
      M ≤ N → N ≤ 2*M →
      ‖∑ x ∈ Ioc M N, e (a * Real.log x)‖ * (M : ℝ) ^ ((L^q)⁻¹) ≤ (M : ℝ) / L^3 := by
  have hkL : ∀ᶠ L : ℝ in atTop, 17 * L^((1 : ℝ)/4) ≤ L := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 3/4 by norm_num)).eventually_ge_atTop 17] with L hL h
    calc
      _ ≤ L^((3:ℝ)/4) * L^((1:ℝ)/4) := by gcongr
      _ = L := by rw [← Real.rpow_add (by linarith : 0 < L)]; norm_num
  have hlogL : ∀ᶠ L : ℝ in atTop, 24 * Real.log L ≤ L := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ), h.eventually (gt_mem_nhds (show (0:ℝ) < 1/24 by norm_num))] with L hL h
    have h' := (div_lt_iff₀ (by linarith : 0<L)).mp (by simpa using h :
      Real.log L / L < 1/24)
    linarith
  filter_upwards [eventually_ge_atTop (Real.exp 10), hkL, hlogL,
    eventually_log_sq_le_rpow (show 0 < q - 3/4 by linarith) (10^12) (by positivity)] with
    L hLe hkL hlogL hbig
  have hL : 0 < L := (Real.exp_pos _).trans_le hLe
  have hℓ : 10 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos _) hLe
    simpa using h
  have hL1 : 1 ≤ L := (Real.one_le_exp_iff.mpr (by norm_num)).trans hLe
  have h25 : 1 ≤ L^((1:ℝ)/4) := Real.one_le_rpow hL1 (by norm_num)
  have h50 : 1 ≤ L^((1:ℝ)/2) := Real.one_le_rpow hL1 (by norm_num)
  let Q := L^q
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQbig : 10^12 * (Real.log L)^2 * L^((3:ℝ)/4) ≤ Q := by
    calc
      _ ≤ L^(q-3/4) * L^((3:ℝ)/4) := by gcongr
      _ = Q := by dsimp [Q]; rw [← Real.rpow_add hL]; congr 2; ring
  have hQbig' : 10^12 * (Real.log L)^2 * (L^((1:ℝ)/2) * L^((1:ℝ)/4)) ≤ Q := by
    rw [← Real.rpow_add hL, show (1:ℝ)/2+1/4=3/4 by norm_num]
    exact hQbig
  have hQℓ : 10^11 * Real.log L ≤ Q := by
    have h₁ : 10^11 * Real.log L ≤ 10^12 * (Real.log L)^2 := by nlinarith
    exact h₁.trans ((le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hL1 (by norm_num : (0:ℝ) ≤ 3/4))).trans hQbig)
  intro a M N ha_hi hMlow ha_lo hMN hNM
  have hMp : (0:ℝ) < M := (Real.exp_pos _).trans_le hMlow
  have hlogM : Q/2 ≤ Real.log (M:ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hMlow
    simpa [Q] using h
  have hM100 : 100 ≤ M := by
    have h : Real.log 100 ≤ Real.log (M:ℝ) := by
      have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num)
      linarith
    exact_mod_cast (Real.log_le_log_iff (by norm_num) hMp).mp h
  have hap : 0 < a := (Real.rpow_pos_of_pos hMp _).trans_le ha_lo
  let k := ⌈16 * L^((1:ℝ)/4)⌉₊
  let l := ⌈4 * (k:ℝ) * Real.log k⌉₊
  let s := k^2 + k*l
  let Y := Nat.sqrt M
  let δ : ℝ := ((k * (k + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (k : ℝ)) ^ l
  have hk_ge : 16 * L^((1:ℝ)/4) ≤ (k:ℝ) := Nat.le_ceil _
  have hk_le : (k:ℝ) ≤ 17 * L^((1:ℝ)/4) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 16 * L^((1:ℝ)/4) by positivity)]
  have hk : 16 ≤ k := by exact_mod_cast (show (16:ℝ) ≤ k by linarith)
  have hkR : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  have hlogk : 1 ≤ Real.log k := by
    have hh := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ (k:ℝ) by
      linarith [Real.exp_one_lt_d9])
    simpa using hh
  have hl_ge : 4 * (k:ℝ) * Real.log k ≤ (l:ℝ) := Nat.le_ceil _
  have hl : 1 ≤ l := by
    exact_mod_cast (show (1:ℝ) ≤ l by nlinarith)
  have hkl : (k:ℝ) ≤ L := hk_le.trans hkL
  have hl_le : (l:ℝ) ≤ 5 * (k:ℝ) * Real.log L := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 4 * (k:ℝ) * Real.log k by positivity)
    have hlogkL := Real.log_le_log hkp hkl
    have hmem : (k:ℝ) * Real.log L ≥ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hlogkL hkp.le]
  have hs : (s:ℝ) = (k:ℝ)^2 + (k:ℝ)*(l:ℝ) := by simp [s]
  have hsp : (0:ℝ) < s := by rw [hs]; positivity
  have hs_le : (s:ℝ) ≤ 2000 * L^((1:ℝ)/2) * Real.log L := by
    have hk2 := pow_le_pow_left₀ hkp.le hk_le 2
    rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL.le] at hk2
    norm_num at hk2
    have H := mul_le_mul_of_nonneg_left hl_le hkp.le
    have H' := mul_le_mul_of_nonneg_right hk2 (show 0 ≤ Real.log L by linarith)
    rw [hs]
    nlinarith
  have hsq : (s:ℝ) ≤ L^3 / 4 := by
    have h1 : (k:ℝ)^2 ≤ L^2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_left hl_le hkp.le
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log L by linarith)
    have h4 := mul_le_mul_of_nonneg_right hlogL (sq_nonneg L)
    rw [hs]
    nlinarith
  have hlog4s : Real.log (4*(s:ℝ)) ≤ 3 * Real.log L := by
    have h := Real.log_le_log (show 0 < 4*(s:ℝ) by positivity) (show 4*(s:ℝ) ≤ L^3 by linarith)
    simpa [Real.log_pow] using h
  have haK : a ≤ (M:ℝ)^((k:ℝ)/2) := by
    apply (Real.log_le_log_iff hap (Real.rpow_pos_of_pos hMp _)).mp
    rw [Real.log_rpow hMp]
    have hlogA := Real.log_le_log hap ha_hi
    rw [Real.log_exp] at hlogA
    have hlower : L ≤ L^((1:ℝ)/4) * Q := by
      dsimp [Q]
      rw [← Real.rpow_add hL]
      calc
        _ = L^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have HH := mul_le_mul (show 8 * L^((1:ℝ)/4) ≤ (k:ℝ)/2 by linarith)
      hlogM (by positivity) (by linarith : 0 ≤ (k:ℝ)/2)
    nlinarith
  have hY10 : 10 ≤ Y := Nat.le_sqrt.mpr (by omega)
  have hYp : (0:ℝ) < Y := by exact_mod_cast (show 0<Y by omega)
  have hY1 : (1:ℝ) ≤ Y := by exact_mod_cast (show 1≤Y by omega)
  have hY2 : (Y:ℝ)^2 ≤ M := by exact_mod_cast Nat.sqrt_le' M
  have hMy : (M:ℝ) ≤ 4 * (Y:ℝ)^2 := by
    have h : M < (Y+1)^2 := Nat.lt_succ_sqrt' M
    exact_mod_cast (show M ≤ 4*Y^2 by nlinarith)
  have hlogY : Real.log (M:ℝ)/4 ≤ Real.log (Y:ℝ) := by
    have h := Real.log_le_log hMp hMy
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    have h4 : Real.log 4 ≤ 3 := by simpa only [show (4:ℝ)-1=3 by norm_num, show (16:ℝ)-1=15 by norm_num, show (18:ℝ)-1=17 by norm_num] using Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    have hlarge : 6 ≤ Real.log (M:ℝ) := by linarith only [hlogM,hℓ,hQℓ]
    push_cast at h
    linarith only [h,h4,hlarge]
  have hkY : 16*k ≤ Y := by
    have hz : Real.log (16*(k:ℝ)) ≤ Real.log (Y:ℝ) := by
      rw [Real.log_mul (by norm_num) hkp.ne']
      have h16 : Real.log 16 ≤ 15 := by simpa only [show (4:ℝ)-1=3 by norm_num, show (16:ℝ)-1=15 by norm_num, show (18:ℝ)-1=17 by norm_num] using Real.log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)
      linarith [Real.log_le_log hkp hkl]
    exact_mod_cast (Real.log_le_log_iff (by positivity) hYp).mp hz
  have hδ : δ ≤ 1/4 := by
    have h1 : 0 ≤ 1 - 1/(k:ℝ) := by rw [sub_nonneg]; exact div_le_one_of_le₀ (by linarith) hkp.le
    have h2 : (1 - 1/(k:ℝ))^l ≤ (k:ℝ)^(-(4:ℝ)) := by
      calc
        _ ≤ (Real.exp (-(1/(k:ℝ))))^l := by
          gcongr
          linarith [Real.add_one_le_exp (-(1/(k:ℝ)))]
        _ = Real.exp ((l:ℝ) * (-(1/(k:ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (Real.log (k:ℝ) * (-(4:ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hh := mul_le_mul_of_nonpos_right hl_ge
            (neg_nonpos.mpr (show 0 ≤ 1/(k:ℝ) by positivity))
          exact hh.trans_eq (by field_simp [hkp.ne'] <;> ring)
        _ = _ := (Real.rpow_def_of_pos hkp _).symm
    have h3 : ((k*(k+1):ℕ):ℝ)/2 ≤ (k:ℝ)^2 := by push_cast; nlinarith
    calc
      δ ≤ (k:ℝ)^2 * (k:ℝ)^(-(4:ℝ)) := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = 1/(k:ℝ)^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hkp]
        norm_num [Real.rpow_neg hkp.le]
      _ ≤ 1/4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hv := vlog hMN hNM hM100 hk hl ha_lo haK hkY
  let A := (4*(s:ℝ))^(5*k) * (Y:ℝ)^(-(1/(8*(s:ℝ))))
  have hA : 0 < A := by dsimp [A]; positivity
  have h₁ : (Y:ℝ)^((-1/2+δ)/(2*(s:ℝ))) ≤ (Y:ℝ)^(-(1/(8*(s:ℝ)))) := by
    apply Real.rpow_le_rpow_of_exponent_le hY1
    rw [show -(1/(8*(s:ℝ))) = (-1/4)/(2*(s:ℝ)) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h₂ : (Y:ℝ)⁻¹ ≤ (Y:ℝ)^(-(1/(8*(s:ℝ)))) := by
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have h : (1:ℝ) ≤ 8*(s:ℝ) := by rw [hs]; nlinarith
    linarith [div_le_one_of_le₀ h (by positivity)]
  have hkc : (k:ℝ) ≤ (4*(s:ℝ))^(5*k) := by
    calc
      _ ≤ 4*(s:ℝ) := by rw [hs]; nlinarith
      _ = (4*(s:ℝ))^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by rw [hs]; nlinarith) (by omega)
  have h3 : (k:ℝ) * (Y:ℝ) ≤ (M:ℝ) * A := by
    have hmy : (Y:ℝ) ≤ (M:ℝ) * (Y:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hYp]
      simpa [sq] using hY2
    calc
      _ ≤ (k:ℝ) * ((M:ℝ) * (Y:ℝ)⁻¹) := by gcongr
      _ = (M:ℝ)*((k:ℝ)*(Y:ℝ)⁻¹) := by ring
      _ ≤ _ := by dsimp [A]; gcongr
  have hsum : ‖∑ x ∈ Ioc M N, e (a * Real.log x)‖ ≤ 18 * (M:ℝ) * A := by
    have hh : 1/(Y:ℝ) ≤ A := by
      rw [one_div]
      exact h₂.trans (le_mul_of_one_le_left (by positivity) (show 1 ≤ (4*(s:ℝ))^(5*k) from
        (show (1:ℝ) ≤ k by linarith).trans hkc))
    have hh' : (4*(s:ℝ))^(5*k) * (Y:ℝ)^((-1/2+δ)/(2*(s:ℝ))) ≤ A :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    linarith [hv, mul_le_mul_of_nonneg_left (add_le_add hh' hh) (show 0 ≤ 4*(M:ℝ) by positivity),
      mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 10 by norm_num)]
  have hQ64s : 64 * (s:ℝ) ≤ Q := by
    have hh : 128000 * L^((1:ℝ)/2) * Real.log L ≤
        10^12 * (Real.log L)^2 * (L^((1:ℝ)/2) * L^((1:ℝ)/4)) := by
      have h0 : 128000 * Real.log L ≤ 10^12*(Real.log L)^2 := by nlinarith only [hℓ]
      calc
        _ = (128000 * Real.log L) * L^((1:ℝ)/2) := by ring
        _ ≤ (10^12*(Real.log L)^2) * L^((1:ℝ)/2) := by gcongr
        _ ≤ _ := by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) h25
    linarith [hh.trans hQbig']
  have hdecay : 300 * L^((1:ℝ)/4) * Real.log L ≤ Q/(128*(s:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 128*(s:ℝ))).mpr
    calc
      _ ≤ 300 * L^((1:ℝ)/4) * Real.log L *
          (128*(2000 * L^((1:ℝ)/2) * Real.log L)) := by gcongr
      _ = 76800000 * (Real.log L)^2 * (L^((1:ℝ)/2) * L^((1:ℝ)/4)) := by ring
      _ ≤ Q := (by gcongr <;> norm_num : _ ≤ 10^12 * (Real.log L)^2 *
        (L^((1:ℝ)/2) * L^((1:ℝ)/4))).trans hQbig'
  have he : 18 * A * (M:ℝ)^Q⁻¹ ≤ 1/L^3 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    have hlogA : Real.log A = (5*(k:ℝ))*Real.log (4*(s:ℝ)) -
        Real.log (Y:ℝ)/(8*(s:ℝ)) := by
      dsimp [A]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hYp]
      push_cast
      ring
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hA.ne',
      hlogA, Real.log_rpow hMp, Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_pow]
    rw [show Q⁻¹ * Real.log (M:ℝ) = Real.log (M:ℝ)/Q by ring]
    have hlogMp : 0 ≤ Real.log (M:ℝ) := by linarith
    have hb : Real.log (M:ℝ)/Q ≤ Real.log (M:ℝ)/(64*(s:ℝ)) :=
      div_le_div_of_nonneg_left hlogMp (by positivity) hQ64s
    have hy : Real.log (M:ℝ)/(32*(s:ℝ)) ≤ Real.log (Y:ℝ)/(8*(s:ℝ)) := by
      rw [show Real.log (M:ℝ)/(32*(s:ℝ)) = (Real.log (M:ℝ)/4)/(8*(s:ℝ)) by ring]
      gcongr
    have hh : Q/(128*(s:ℝ)) ≤ Real.log (M:ℝ)/(64*(s:ℝ)) := by
      rw [show Q/(128*(s:ℝ)) = (Q/2)/(64*(s:ℝ)) by ring]
      gcongr
    have hsx : 5 * (k:ℝ) * Real.log (4*(s:ℝ)) ≤ 255 * L^((1:ℝ)/4) * Real.log L := by
      calc
        _ ≤ 5*(17*L^((1:ℝ)/4))*(3*Real.log L) := by
          have hs4 : (1:ℝ) ≤ 4*(s:ℝ) := by rw [hs]; nlinarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hk_le (by norm_num))
            hlog4s (Real.log_nonneg hs4) (by positivity)
        _ = _ := by ring
    have hlog18 : Real.log 18 ≤ 17 := by simpa only [show (4:ℝ)-1=3 by norm_num, show (16:ℝ)-1=15 by norm_num, show (18:ℝ)-1=17 by norm_num] using Real.log_le_sub_one_of_pos (show (0:ℝ) < 18 by norm_num)
    have hh2 : 255 * L^((1:ℝ)/4)*Real.log L + 3*Real.log L + 17 ≤
        300 * L^((1:ℝ)/4)*Real.log L := by
      nlinarith only [hℓ, mul_le_mul_of_nonneg_right h25 (show 0 ≤ Real.log L by linarith)]
    have hdouble : Real.log (M:ℝ)/(32*(s:ℝ)) = 2*(Real.log (M:ℝ)/(64*(s:ℝ))) := by ring
    rw [hdouble] at hy
    push_cast
    linarith only [hy,hb,hh,hlog18,hsx,hh2,hdecay]
  calc
    _ ≤ (18 * (M:ℝ) * A) * (M:ℝ)^Q⁻¹ := by gcongr
    _ = (M:ℝ) * (18 * A * (M:ℝ)^Q⁻¹) := by ring
    _ ≤ (M:ℝ) * (1/L^3) := by gcongr
    _ = _ := by ring

end Mo247958

end

section

open scoped Topology BigOperators
open Filter Finset Real OMA.Erdos377M2
open Mo247958Truncation
namespace Mo247958

private lemma abel_sum_range_succ (m : ℕ) (w g : ℕ → ℂ) :
    ∑ y ∈ range (m + 1), w y * g y =
      w m * (∑ y ∈ range (m + 1), g y) -
      ∑ t ∈ range m, (w (t + 1) - w t) * (∑ y ∈ range (t + 1), g y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun t => (w (t + 1) - w t) * _),
      sum_range_succ (fun y => g y) (m + 1)]
    ring

/-- Harmonic sum bound: `∑_{k=1}^M 1/k ≤ 1 + log M` for `M ≥ 1`. -/
private lemma sum_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at hlog
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1pos.ne']; ring
        linarith
      linarith [ih hm]

/-- Discrete Abel summation on `Ioc P N` for a nonnegative decreasing real weight `w` (`P < N`). -/
private lemma abel_decreasing_Ioc {P N : ℕ} (hPN : P < N) (w : ℕ → ℝ) (g : ℕ → ℂ) {B : ℝ}
    (_hB : 0 ≤ B)
    (hw_nn : ∀ m ∈ Ioc P N, 0 ≤ w m)
    (hw_anti : ∀ m ∈ Ioc P N, m + 1 ≤ N → w (m + 1) ≤ w m)
    (hsum : ∀ t ∈ Icc P N, ‖∑ m ∈ Ioc P t, g m‖ ≤ B) :
    ‖∑ m ∈ Ioc P N, (w m : ℂ) * g m‖ ≤ w (P + 1) * B := by
  let L := N - P
  have hreidx : ∑ m ∈ Ioc P N, (w m : ℂ) * g m =
      ∑ y ∈ range ((L - 1) + 1), (w (P + 1 + y) : ℂ) * g (P + 1 + y) := by
    refine Finset.sum_bij (fun m _ => m - (P + 1)) ?_ ?_ ?_ ?_
    · intro m hm; rw [mem_Ioc] at hm; rw [mem_range]; omega
    · intro a ha b hb h; rw [mem_Ioc] at ha hb; omega
    · intro y hy; rw [mem_range] at hy
      exact ⟨P + 1 + y, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [mem_Ioc] at hm
      have hmeq : P + 1 + (m - (P + 1)) = m := by omega
      rw [hmeq]
  rw [hreidx, abel_sum_range_succ (L - 1) (fun y => (w (P + 1 + y) : ℂ)) (fun y => g (P + 1 + y))]
  have hpartial : ∀ t : ℕ, t < L →
      ∑ y ∈ range (t + 1), g (P + 1 + y) = ∑ m ∈ Ioc P (P + 1 + t), g m := by
    intro t _
    refine Finset.sum_bij (fun y _ => P + 1 + y) ?_ ?_ ?_ ?_
    · intro y hy; rw [mem_range] at hy; rw [mem_Ioc]; omega
    · intro a _ b _ h; omega
    · intro m hm; rw [mem_Ioc] at hm
      exact ⟨m - (P + 1), mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hN_eq : P + 1 + (L - 1) = N := by omega
  rw [hpartial (L - 1) (by omega), hN_eq]
  have h1 : ‖(w N : ℂ) * ∑ m ∈ Ioc P N, g m‖ ≤ w N * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn N (mem_Ioc.mpr ⟨hPN, le_rfl⟩))]
    exact mul_le_mul_of_nonneg_left (hsum N (mem_Icc.mpr ⟨hPN.le, le_rfl⟩))
      (hw_nn N (mem_Ioc.mpr ⟨hPN, le_rfl⟩))
  have h2 : ‖∑ t ∈ range (L - 1), ((w (P + 1 + (t + 1)) : ℂ) - (w (P + 1 + t) : ℂ)) *
        ∑ y ∈ range (t + 1), g (P + 1 + y)‖ ≤ (w (P + 1) - w N) * B := by
    calc ‖∑ t ∈ range (L - 1), _‖
        ≤ ∑ t ∈ range (L - 1), ‖((w (P + 1 + (t + 1)) : ℂ) - (w (P + 1 + t) : ℂ)) *
            ∑ y ∈ range (t + 1), g (P + 1 + y)‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ range (L - 1), (w (P + 1 + t) - w (P + 1 + (t + 1))) * B := by
          refine sum_le_sum fun t ht => ?_
          have htL : t < L - 1 := mem_range.mp ht
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, hpartial t (by omega)]
          have hdiff_nn : 0 ≤ w (P + 1 + t) - w (P + 1 + (t + 1)) := by
            have hle := hw_anti (P + 1 + t) (mem_Ioc.mpr ⟨by omega, by omega⟩) (by omega)
            rw [show P + 1 + (t + 1) = P + 1 + t + 1 by omega]; linarith
          rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hsum _ (mem_Icc.mpr ⟨by omega, by omega⟩)) hdiff_nn
      _ = (∑ t ∈ range (L - 1), (w (P + 1 + t) - w (P + 1 + (t + 1)))) * B := (Finset.sum_mul _ _ _).symm
      _ = (w (P + 1) - w N) * B := by
          have htel : ∑ t ∈ range (L - 1), (w (P + 1 + t) - w (P + 1 + (t + 1))) =
              w (P + 1) - w (P + 1 + (L - 1)) := by
            have := Finset.sum_range_sub' (fun t => w (P + 1 + t)) (L - 1)
            simpa using this
          rw [htel, hN_eq]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma norm_sum_Ioc_le_of_dyadic (f : ℕ → ℂ) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (k : ℕ) {m : ℕ} (hmn : m ≤ n) (hpow : n ≤ 2^k * m)
    (h : ∀ a b, m ≤ a → a ≤ b → b ≤ n → b ≤ 2*a → ‖∑ j ∈ Ioc a b, f j‖ ≤ B) :
    ‖∑ j ∈ Ioc m n, f j‖ ≤ (k:ℝ) * B := by
  induction k generalizing m with
  | zero =>
    simp at hpow
    simp [le_antisymm hmn hpow]
  | succ k ih =>
    let p := min n (2*m)
    have hmp : m ≤ p := le_min hmn (by omega)
    have hpn : p ≤ n := min_le_left _ _
    have hp2 : p ≤ 2*m := min_le_right _ _
    have hp : n ≤ 2^k*p := by
      rcases le_total n (2*m) with hn | hn
      · rw [show p = n by exact min_eq_left hn]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      · rw [show p = 2*m by exact min_eq_right hn, ← mul_assoc, ← pow_succ]
        exact hpow
    have H := ih hpn hp (fun a b ha => h a b (hmp.trans ha))
    rw [← Finset.sum_Ioc_consecutive f hmp hpn]
    exact (norm_add_le _ _).trans (by push_cast; linarith [h m p le_rfl hmp hpn hp2])

private lemma zeta_truncation {z : ℂ} (hzlo : 3/4 ≤ z.re) (hzhi : z.re ≤ 2)
    {a : ℝ} (ha : 8 ≤ a) (ht : z.im = 2 * Real.pi * a) :
    let N := ⌊a^((4:ℝ)/3)⌋₊
    ‖riemannZeta z - ∑ n ∈ Icc 1 N, 1 / (n:ℂ)^z‖ ≤ 100 := by
  intro N
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hσ : 0 < z.re := by linarith
  have hT_lo : a ≤ z.im := by
    rw [ht]
    exact le_mul_of_one_le_left ha0.le (by linarith [Real.pi_gt_three])
  have hT_hi : z.im ≤ 8*a := by
    rw [ht]
    gcongr
    linarith [Real.pi_lt_four]
  have hz1 : z ≠ 1 := by intro h; rw [h, Complex.one_im] at hT_lo; linarith
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hzlo; norm_num at hzlo
  have haf : a ≤ a^((4:ℝ)/3) := by
    calc
      _ = a^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have hN_lo : a^((4:ℝ)/3) ≤ 2 * (N:ℝ) := by
    have h := Nat.lt_floor_add_one (a^((4:ℝ)/3))
    change _ < (N:ℝ) + 1 at h
    linarith
  have hNp : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hNp
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hNp
  have hN_hi : (N:ℝ) ≤ a^((4:ℝ)/3) := Nat.floor_le (by positivity)
  have hpop : (N:ℝ)^(1-z.re) ≤ a := by
    calc
      _ ≤ (N:ℝ)^((1:ℝ)/4) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ (a^((4:ℝ)/3))^((1:ℝ)/4) := Real.rpow_le_rpow hNpos.le hN_hi (by norm_num)
      _ = a^((1:ℝ)/3) := by rw [← Real.rpow_mul ha0.le]; norm_num
      _ ≤ a^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
      _ = _ := Real.rpow_one _
  have hdec : (N:ℝ)^(-z.re) ≤ 2 / a := by
    have hA := Real.rpow_le_rpow (by positivity) hN_lo (show (0:ℝ) ≤ 3/4 by norm_num)
    rw [← Real.rpow_mul ha0.le, show (4:ℝ)/3*(3/4)=1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by norm_num) hNpos.le] at hA
    have h2 : (2:ℝ)^((3:ℝ)/4) ≤ 2 := by
      calc
        _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := Real.rpow_one _
    have hlow := hA.trans (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (N:ℝ)^((3:ℝ)/4)))
    have hh := hlow.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 hzlo) (by norm_num : (0:ℝ) ≤ 2))
    rw [Real.rpow_neg hNpos.le, ← one_div, div_le_div_iff₀ (by positivity) ha0]
    simpa using hh
  have hpole : ‖-(N:ℂ)^(1-z) / (1-z)‖ ≤ 1 := by
    rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hNp, Complex.sub_re, Complex.one_re]
    have hn : a ≤ ‖1 - z‖ := by
      have hh := Complex.abs_im_le_norm (1-z)
      rw [Complex.sub_im,Complex.one_im,zero_sub,abs_neg,
        abs_of_nonneg (show 0 ≤ z.im by linarith)] at hh
      exact hT_lo.trans hh
    exact div_le_one_of_le₀ (hpop.trans hn) (by linarith)
  have hhalf : ‖-(N:ℂ)^(-z) / 2‖ ≤ 1/2 := by
    rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hNp, Complex.neg_re, show ‖(2:ℂ)‖ = 2 by simp]
    exact div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr hσ.le)) (by norm_num)
  let J := ∫ x in Set.Ioi (N:ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (z+1)
  have hJ : ‖J‖ ≤ (N:ℝ)^(-z.re)/z.re := by
    have h := ZetaBnd_aux1b N hNp (t := z.im) hσ
    rw [Complex.re_add_im] at h
    exact h
  have hR : ‖z * J‖ ≤ 25 := by
    rw [norm_mul]
    have hz : ‖z‖ ≤ 2 + 8*a := by
      have hz := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hσ, abs_of_nonneg (show 0 ≤ z.im by linarith)] at hz
      linarith
    have hj : ‖J‖ ≤ (2/a)/(3/4) := hJ.trans (div_le_div₀ (by positivity) hdec (by norm_num) hzlo)
    calc
      _ ≤ (2+8*a)*((2/a)/(3/4)) := by gcongr
      _ ≤ _ := by rw [div_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have hsets : range (N+1) = insert 0 (Icc 1 N) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [← Zeta0EqZeta hNp hσ hz1, riemannZeta0, hsets, sum_insert (by simp)]
  simp only [Nat.cast_zero, Complex.zero_cpow hz0, div_zero, zero_add]
  have he : (((∑ n ∈ Icc 1 N, 1 / (n:ℂ)^z) + -(N:ℂ)^(1-z)/(1-z)) + -(N:ℂ)^(-z)/2 + z*J) -
      (∑ n ∈ Icc 1 N, 1 / (n:ℂ)^z) =
        -(N:ℂ)^(1-z)/(1-z) + -(N:ℂ)^(-z)/2 + z*J := by ring
  change ‖_ + _ + _ + z * J - _‖ ≤ _
  rw [he]
  have hadd : ‖-(N:ℂ)^(1-z)/(1-z) + -(N:ℂ)^(-z)/2 + z*J‖ ≤
      ‖-(N:ℂ)^(1-z)/(1-z)‖ + ‖-(N:ℂ)^(-z)/2‖ + ‖z*J‖ := norm_add₃_le
  linarith

private lemma zeta_summand_eq {n : ℕ} (hn : 0 < n) (z : ℂ) :
    1/(n:ℂ)^z = ((n:ℝ)^(-z.re):ℝ) * e (-(z.im / (2 * Real.pi)) * Real.log (n:ℝ)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hnC, Real.rpow_def_of_pos hnR,
    e, Complex.ofReal_exp, ← Complex.exp_add]
  have hlog : Complex.log (n:ℂ) = (Real.log (n:ℝ):ℂ) := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log hnR.le]
  rw [hlog]
  conv_lhs => arg 1; arg 2; rw [← Complex.re_add_im z]
  push_cast
  congr 1
  field_simp [Real.pi_ne_zero, show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  ring

set_option maxHeartbeats 850000 in
theorem zeta_growth_near_one {q : ℝ} (hq : 3/4 < q) (hq' : q < 1)
    (hw : ∀ᶠ L : ℝ in atTop, ∀ (a : ℝ) (M N : ℕ), a ≤ Real.exp (2 * L) →
      Real.exp (L^q / 2) ≤ (M : ℝ) → (M : ℝ)^((3:ℝ)/4) ≤ a →
      M ≤ N → N ≤ 2*M →
      ‖∑ x ∈ Ioc M N, e (a * Real.log x)‖ * (M : ℝ) ^ ((L^q)⁻¹) ≤ (M : ℝ) / L^3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ z : ℂ,
      1 - (L^q)⁻¹ ≤ z.re → z.re ≤ 2 → 1/2 ≤ z.im → z.im ≤ Real.exp (2*L) →
      ‖riemannZeta z‖ ≤ C*L := by
  let K := Metric.closedBall (0:ℂ) 70 ∩ {z : ℂ | (1:ℝ)/2 ≤ z.im}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hD : ContinuousOn riemannZeta K :=
    fun z hz => (differentiableAt_riemannZeta (by
      intro he; have ht := hz.2; change (1:ℝ)/2 ≤ z.im at ht; rw [he,Complex.one_im] at ht; linarith)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hD
  refine ⟨max C 120, by linarith [le_max_right C (120:ℝ)], ?_⟩
  have hQbig := (tendsto_rpow_atTop (by linarith : 0 < q)).eventually_ge_atTop (4:ℝ)
  filter_upwards [eventually_ge_atTop (10:ℝ), hQbig, hw] with L hL hQ4 hweyl
  let Q := L^q
  have hQ : 0 < Q := by positivity
  have hQL : Q ≤ L := by
    calc
      _ ≤ L^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hq'.le
      _ = _ := Real.rpow_one _
  intro z hzlo hzhi htlo hthi
  have hσ : 3/4 ≤ z.re := by
    have hInv : Q⁻¹ ≤ 1/4 := by rw [← one_div, div_le_div_iff₀ hQ (by norm_num)]; linarith
    linarith
  by_cases ht : z.im < 64
  · have hm : z ∈ K := by
      refine ⟨?_, htlo⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos (by linarith : 0 < z.re), abs_of_pos (by linarith : 0 < z.im)] at h
      linarith
    have hh := hC z hm
    exact hh.trans (le_trans (le_max_left _ _) (le_mul_of_one_le_right
      (by linarith [le_max_right C (120:ℝ)]) (by linarith)))
  have ht64 : 64 ≤ z.im := le_of_not_gt ht
  let a := z.im / (2 * Real.pi)
  have ha : 8 ≤ a := by
    dsimp [a]
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have haP : 0 < a := by linarith
  have hta : z.im = 2 * Real.pi * a := by dsimp [a]; field_simp
  have haH : a ≤ Real.exp (2*L) := (div_le_self (by linarith)
    (by linarith [Real.pi_gt_three])).trans hthi
  let N := ⌊a^((4:ℝ)/3)⌋₊
  let m := min N ⌊Real.exp Q⌋₊
  have ha1 : 1 ≤ a := by linarith
  have hflo : (1:ℝ) ≤ a^((4:ℝ)/3) := Real.one_le_rpow ha1 (by norm_num)
  have hNpos : 1 ≤ N := Nat.le_floor (by exact_mod_cast hflo)
  have hmpos : 1 ≤ m := le_min hNpos (Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hQ.le))
  have hmn : m ≤ N := min_le_left _ _
  let f (n : ℕ) : ℂ := 1/(n:ℂ)^z
  have hsmall : ‖∑ n ∈ Icc 1 m, f n‖ ≤ Real.exp 1 * (1+Q) := by
    have hmlog : Real.log (m:ℝ) ≤ Q := by
      have h := Real.log_le_log (by exact_mod_cast hmpos)
        ((show (m:ℝ) ≤ ⌊Real.exp Q⌋₊ by exact_mod_cast min_le_right N ⌊Real.exp Q⌋₊).trans
          (Nat.floor_le (Real.exp_pos _).le))
      rwa [Real.log_exp] at h
    calc
      _ ≤ ∑ n ∈ Icc 1 m, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 m, Real.exp 1 * (1/(n:ℝ)) := by
        refine sum_le_sum fun n hn => ?_
        have h1 := (mem_Icc.mp hn).1
        have hnR : (0:ℝ) < n := by exact_mod_cast h1
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
        dsimp only [f]
        rw [one_div, ← Complex.cpow_neg, Complex.norm_natCast_cpow_of_pos h1, Complex.neg_re]
        have hpow : (n:ℝ)^(1-z.re) ≤ Real.exp 1 := by
          rw [Real.rpow_def_of_pos hnR]
          apply Real.exp_le_exp.mpr
          have hlog := (Real.log_le_log hnR (by exact_mod_cast (mem_Icc.mp hn).2)).trans hmlog
          by_cases hzr : z.re ≤ 1
          · have hh := mul_le_mul hlog (show 1-z.re ≤ Q⁻¹ by linarith)
              (sub_nonneg.mpr hzr) hQ.le
            rwa [mul_inv_cancel₀ hQ.ne'] at hh
          · exact (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hn1) (by linarith)).trans zero_le_one
        have he : -(z.re) = (1-z.re) + (-1) := by ring
        rw [he, Real.rpow_add hnR, Real.rpow_neg_one, one_div]
        gcongr
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_inv_le_one_add_log hmpos).trans (by linarith))
          (Real.exp_pos _).le
  have htail : ‖∑ n ∈ Ioc m N, f n‖ ≤ 1 := by
    by_cases hm : m = N
    · simp [hm]
    have hm' : m = ⌊Real.exp Q⌋₊ := min_eq_right (by
      by_contra! h
      exact hm (min_eq_left h.le))
    have hm_lo : Real.exp (Q/2) ≤ (m:ℝ) := by
      have hfloor := Nat.lt_floor_add_one (Real.exp Q)
      rw [← hm'] at hfloor
      have h1 : 2 ≤ Real.exp (Q/2) := by
        exact (by linarith [Real.exp_one_gt_d9] : (2:ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr (by linarith))
      have h2 : Real.exp Q = Real.exp (Q/2)*Real.exp (Q/2) := by rw [← Real.exp_add]; congr 1; ring
      rw [h2] at hfloor
      nlinarith
    have hblocks (b c : ℕ) (hb : m ≤ b) (hbc : b ≤ c) (hc : c ≤ N) (hc2 : c ≤ 2*b) :
        ‖∑ n ∈ Ioc b c, f n‖ ≤ 1/L^3 := by
      rcases eq_or_lt_of_le hbc with rfl | hbcl
      · simp; positivity
      have hbp : (0:ℝ) < b := by exact_mod_cast (hmpos.trans hb)
      have hbound : (b:ℝ)^((3:ℝ)/4) ≤ a := by
        calc
          _ ≤ (a^((4:ℝ)/3))^((3:ℝ)/4) := Real.rpow_le_rpow hbp.le
            ((show (b:ℝ) ≤ N by exact_mod_cast hbc.trans hc).trans (Nat.floor_le (by positivity)))
            (by norm_num)
          _ = _ := by rw [← Real.rpow_mul haP.le]; norm_num
      have hw (j : ℕ) (hj : j ∈ Icc b c) :
          ‖∑ n ∈ Ioc b j, e (-a * Real.log n)‖ ≤ ((b:ℝ)/L^3)/(b:ℝ)^Q⁻¹ := by
        have h := hweyl a b j haH (hm_lo.trans (by exact_mod_cast hb)) hbound
          (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans hc2)
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hbp _)]
        have he : (∑ n ∈ Ioc b j, e (-a * Real.log n)) =
            star (∑ n ∈ Ioc b j, e (a * Real.log n)) := by
          rw [star_sum]
          exact sum_congr rfl fun n hn => by rw [e_star]; congr 1; ring
        rw [he,norm_star]
        exact h
      have hf_eq : (∑ n ∈ Ioc b c, f n) =
          ∑ n ∈ Ioc b c, (((n:ℝ)^(-z.re):ℝ):ℂ) * e (-a*Real.log n) := by
        refine sum_congr rfl fun n hn => ?_
        exact zeta_summand_eq (by have := (mem_Ioc.mp hn).1; omega) z
      rw [hf_eq]
      refine (abel_decreasing_Ioc hbcl _ _ (by positivity) (fun n _ => by positivity) ?_ hw).trans ?_
      · intro n hn _
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0<n from (Nat.zero_le b).trans_lt (mem_Ioc.mp hn).1))
          (by exact_mod_cast Nat.le_succ n) (by linarith)
      · have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hmpos.trans hb
        have hinc : ((b+1:ℕ):ℝ)^(-z.re) ≤ (b:ℝ)^(Q⁻¹-1) := by
          exact (Real.rpow_le_rpow_of_nonpos hbp (by exact_mod_cast Nat.le_succ b)
            (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith))
        calc
          _ ≤ (b:ℝ)^(Q⁻¹-1) * ((b:ℝ)/L^3)/(b:ℝ)^Q⁻¹ := by
            rw [mul_div_assoc]; gcongr
          _ = _ := by
            rw [Real.rpow_sub hbp, Real.rpow_one]
            field_simp
    let k := ⌈8*L⌉₊
    have hN_le : N ≤ 2^k * m := by
      have h : (N:ℝ) ≤ (2:ℝ)^k := by
        apply le_trans (Nat.floor_le (by positivity))
        have hh := Real.log_le_log haP haH
        rw [Real.log_exp] at hh
        rw [Real.rpow_def_of_pos haP, ← Real.exp_log (pow_pos (by norm_num : (0:ℝ)<2) _),
          Real.log_pow]
        apply Real.exp_le_exp.mpr
        have hk := Nat.le_ceil (8*L)
        have h2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith [mul_le_mul_of_nonneg_right hk (by linarith : (0:ℝ) ≤ Real.log 2)]
      exact (by exact_mod_cast h : N ≤ 2^k).trans (Nat.le_mul_of_pos_right _ hmpos)
    have hkL : (k:ℝ) ≤ 8*L+1 := (Nat.ceil_lt_add_one (by positivity : 0≤8*L)).le
    exact (norm_sum_Ioc_le_of_dyadic f (by positivity) k hmn hN_le hblocks).trans (by
      change (k:ℝ) * (1/L^3) ≤ 1
      rw [← div_eq_mul_one_div, div_le_one (by positivity)]
      have h100 := mul_le_mul_of_nonneg_right
        (show (100:ℝ) ≤ L^2 by nlinarith [sq_nonneg (L-10)]) (show 0≤L by linarith)
      nlinarith)
  have hsplit : Icc 1 N = Icc 1 m ∪ Ioc m N := by
    ext n; simp only [mem_Icc, mem_Ioc, mem_union]; omega
  have hd : Disjoint (Icc 1 m) (Ioc m N) := by
    refine Finset.disjoint_left.mpr fun n hn hn' => ?_
    exact ((mem_Ioc.mp hn').1.not_ge (mem_Icc.mp hn).2)
  have happrox := zeta_truncation hσ hzhi ha hta
  have hs : ‖∑ n ∈ Icc 1 N, f n‖ ≤ Real.exp 1 * (1+Q) + 1 := by
    rw [hsplit, Finset.sum_union hd]
    exact (norm_add_le _ _).trans (add_le_add hsmall htail)
  have hre : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hmax : 120 * L ≤ max C 120 * L := by gcongr; exact le_max_right _ _
  exact (norm_le_norm_sub_add (riemannZeta z) (∑ n ∈ Icc 1 N, f n)).trans (by
    linarith [happrox, hs, mul_le_mul_of_nonneg_right hre (show 0≤1+Q by positivity)])

end Mo247958

end

section

open Complex Filter Set Asymptotics Finset RHDirect.Stage5ZetaZeroFree
open scoped Topology ArithmeticFunction
noncomputable section
namespace Mo247958

def negLogDerivZeta (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s

def negLogDerivL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s

theorem three_four_one_complex_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.normSq_apply] at h1
    linarith
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  rw [hsq]
  nlinarith [sq_nonneg (1 + z.re)]

theorem negLogDerivZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    negLogDerivZeta s = LSeries (fun n => (Λ n : ℂ)) s :=
  (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm

theorem negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    negLogDerivL χ s = LSeries (fun n => χ n * (Λ n : ℂ)) s :=
  by
    rw [negLogDerivL, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs).symm

private lemma LSeries_term_add_I_mul (f : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => f m * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_add _ _ hnC, Complex.cpow_neg]
    ring

theorem three_four_one_negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
      4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
      negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ)) =
    LSeries (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs0,
      negLogDerivL_eq_LSeries χ hs1,
      negLogDerivL_eq_LSeries (χ ^ 2) hs2]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs1
  have hsum2 : LSeriesSummable (fun n => (χ ^ 2) n * (Λ n : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) :=
    (χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n :=
    fun n => LSeries_term_add_I_mul _ σ t n
  have hterm2 : ∀ n, LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsum1' : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum1.congr hterm1
  have hsum2' : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum2.congr hterm2
  unfold LSeries
  rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1'.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1'.mul_left 4)).tsum_add hsum2']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    ring

private lemma real_tsum_nonneg_of_complex {f : ℕ → ℂ} (hf : Summable f)
    (hre : ∀ n, 0 ≤ (f n).re) : 0 ≤ (∑' n, f n).re := by
  have hsum_re : Summable (fun n => (f n).re) := Complex.reCLM.summable hf
  have heq : (∑' n, f n).re = ∑' n, (f n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hf
  rw [heq]
  exact tsum_nonneg hre

private lemma norm_cpow_neg_I_mul_nat {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Complex.norm_natCast_cpow_of_pos hn]
  have hre : (-(I * (t : ℂ))).re = 0 := by simp
  rw [hre, Real.rpow_zero]

theorem three_four_one_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hre_comb :
      3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
          4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
          (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
          4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
          negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
    simp
  rw [hre_comb, three_four_one_negLogDerivL_eq_LSeries χ hσ t]
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr (fun n => LSeries_term_add_I_mul _ σ t n)
  have hsum2 : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) := by
    refine ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).congr fun n => ?_
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsumm : Summable (LSeries.term (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ)) := by
    refine (((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      ring
  refine real_tsum_nonneg_of_complex hsumm fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    rw [hcpow, div_eq_mul_inv, ← Complex.ofReal_inv]
    have hcoeff :
        ((Λ n : ℂ) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
          ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)).re =
        (Λ n * ((n : ℝ) ^ σ)⁻¹) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
      have hreorder :
          (Λ n : ℂ) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
            ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) =
          (((Λ n * ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
        push_cast; ring
      rw [hreorder, Complex.re_ofReal_mul]
    rw [hcoeff]
    refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg hnR.le σ))) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · set z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_sq : (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        have hpow2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = ((n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 := by
          rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
          congr 1; ring
        rw [sq, MulChar.mul_apply, hpow2]
        dsimp only [z]
        ring
      have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hu
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [norm_mul, norm_cpow_neg_I_mul_nat hn t, mul_one]
        exact χ.norm_le_one _
      have hre_z :
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re =
          3 + 4 * z.re + (z ^ 2).re := by
        rw [h1, hz_sq]
        have h4 : 4 * χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ))) = 4 * z := by
          dsimp only [z]; ring
        rw [h4]
        simp
      rw [hre_z]
      exact three_four_one_complex_nonneg hz_norm
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
      simp

private lemma norm_LSeries_le_riemannZeta_real {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

private lemma point_im (u t : ℝ) : (point u t).im = t := by
  simp [point, Complex.mul_im]

private lemma pos_three_four_one {h : ℝ} (hh : 0 < h) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (point h 0)).re + 4 * (negLogDerivZeta (point h t)).re +
      (negLogDerivZeta (point h (2*t))).re := by
  have H := three_four_one_negLogDerivL_re_nonneg (1 : DirichletCharacter ℂ 1)
    (σ := 1+h) (show 1 < 1+h by linarith) t
  simp only [one_pow, negLogDerivL, DirichletCharacter.LFunction_modOne_eq] at H
  have hp0 : point h 0 = ((1+h:ℝ):ℂ) := by simp [point]
  have hp1 : point h t = ((1+h:ℝ):ℂ) + I * (t:ℂ) := by simp [point]
  have hp2 : point h (2*t) = ((1+h:ℝ):ℂ) + 2 * I * (t:ℂ) := by
    simp [point]
    ring
  simpa only [hp0,hp1,hp2,negLogDerivZeta] using H

private lemma norm_inv_zeta_le {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖(riemannZeta (point h t))⁻¹‖ ≤ ‖riemannZeta (point h 0)‖ := by
  have hs : 1 < (point h t).re := by rw [point_re]; linarith
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
  have hi : (riemannZeta (point h t))⁻¹ =
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (point h t) := by
    rw [← one_div, div_eq_iff (riemannZeta_ne_zero_of_one_lt_re hs), mul_comm, hmul]
  rw [hi]
  have H := norm_LSeries_le_riemannZeta_real norm_moebius_le_one (show 1 < 1+h by linarith) t
  have hp0 : point h 0 = ((1+h:ℝ):ℂ) := by simp [point]
  have hp1 : point h t = ((1+h:ℝ):ℂ) + I * (t:ℂ) := by simp [point]
  rw [hp0,hp1]
  exact H.trans (Complex.re_le_norm _)

private lemma at_real_point {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[≠] (1:ℂ), P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ, 0 < h → h ≤ r → P (point h 0) := by
  obtain ⟨r, hr, hpr⟩ := Metric.mem_nhdsWithin_iff.mp hp
  refine ⟨r/2, by positivity, fun h hh hrh => hpr ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, show point h 0 - 1 = (h:ℂ) by simp [point],
      Complex.norm_of_nonneg hh.le]
    linarith
  · simp only [mem_compl_iff, mem_singleton_iff]
    intro he
    have H := congrArg Complex.re he
    rw [point_re, Complex.one_re] at H
    linarith

private lemma near_pole : ∃ A r : ℝ, 0 ≤ A ∧ 0 < r ∧
    (∀ h : ℝ, 0 < h → h ≤ r → (negLogDerivZeta (point h 0)).re ≤ h⁻¹ + A) ∧
    (∀ h t : ℝ, 0 < h → h ≤ r → ‖(riemannZeta (point h t))⁻¹‖ ≤ 2/h) := by
  obtain ⟨A,hA,hO⟩ := log_deriv_riemannZeta_add_inv_sub_bounded.exists_nonneg
  have hb : ∀ᶠ z in 𝓝[≠] (1:ℂ),
      ‖deriv riemannZeta z / riemannZeta z + (z-1)⁻¹‖ ≤ A :=
    hO.bound.mono fun z hz => by simpa using hz
  obtain ⟨r,hr,hbr⟩ := at_real_point hb
  have htend : Tendsto (fun z : ℂ => ‖(z-1)*riemannZeta z‖) (𝓝[≠] 1) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_norm.tendsto (1:ℂ)).comp riemannZeta_residue_one
  obtain ⟨r',hr',ht⟩ := at_real_point (htend.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))
  refine ⟨A,min r r',hA,lt_min hr hr',?_,?_⟩
  · intro h hh hh'
    have hb' := hbr h hh (hh'.trans (min_le_left _ _))
    have he : point h 0 - 1 = (h:ℂ) := by simp [point]
    have hn : ‖(point h 0 - 1)⁻¹‖ = h⁻¹ := by
      rw [he,norm_inv,Complex.norm_of_nonneg hh.le]
    have hbound := (norm_sub_le (deriv riemannZeta (point h 0) / riemannZeta (point h 0) +
      (point h 0 - 1)⁻¹) (point h 0 - 1)⁻¹)
    rw [add_sub_cancel_right,hn] at hbound
    have H : ‖negLogDerivZeta (point h 0)‖ =
        ‖deriv riemannZeta (point h 0)/riemannZeta (point h 0)‖ := by
      rw [negLogDerivZeta,neg_div,norm_neg]
    linarith [Complex.re_le_norm (negLogDerivZeta (point h 0))]
  · intro h t hh hh'
    have H := ht h hh (hh'.trans (min_le_right _ _))
    change ‖(point h 0 - 1) * riemannZeta (point h 0)‖ < 2 at H
    rw [show point h 0 - 1 = (h:ℂ) by simp [point],norm_mul,Complex.norm_of_nonneg hh.le] at H
    apply (norm_inv_zeta_le hh t).trans
    rw [le_div_iff₀ hh]
    linarith

private lemma log_deriv_disc {f : ℂ → ℂ} {s : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball s R))
    (h0 : ∀ z ∈ Metric.ball s R, f z ≠ 0)
    (hM : ∀ z ∈ Metric.ball s R, ‖f z‖ ≤ M * ‖f s‖) :
    ‖deriv f s / f s‖ ≤ (2/R) * Real.log M := by
  obtain ⟨g,hg,hgd,hge⟩ := exists_holomorphic_log_ball hR hf h0
  have hf0 : 0 < ‖f s‖ := norm_pos_iff.mpr (h0 s (Metric.mem_ball_self hR))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball s R) :=
    fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt
  have hbd (z : ℂ) (hz : z ∈ Metric.ball s R) : (g z).re ≤ Real.log M := by
    have h : Real.exp (g z).re ≤ M := by
      rw [← Complex.norm_exp,hge z hz,norm_div,div_le_iff₀ hf0]
      exact hM z hz
    simpa using Real.log_le_log (Real.exp_pos _) h
  have H := borelCaratheodory_deriv_at_center hR hg_diff hbd
  rwa [(hgd s (Metric.mem_ball_self hR)).deriv,hg,Complex.zero_re,sub_zero] at H

private lemma in_ordinate_bounds {u v R : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall (point u v) R) :
    1+u-R ≤ w.re ∧ w.re ≤ 1+u+R ∧ v-R ≤ w.im ∧ w.im ≤ v+R := by
  have h : ‖w - point u v‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hw
  have hr := abs_le.mp ((Complex.abs_re_le_norm (w-point u v)).trans h)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (w-point u v)).trans h)
  rw [Complex.sub_re,point_re] at hr
  rw [Complex.sub_im,point_im] at hi
  exact ⟨by linarith [hr.1],by linarith [hr.2],by linarith [hi.1],by linarith [hi.2]⟩

private lemma eventual_const_log_le {p : ℝ} (hp : 0 < p) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, K * Real.log L ≤ L^p := by
  have hf := (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
  have hh : ∀ᶠ L : ℝ in atTop, Real.log L / L^p < K⁻¹ :=
    hf.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (1:ℝ),hh] with L hL hh
  have zz : 0 < L^p := Real.rpow_pos_of_pos (by linarith) _
  rw [inv_eq_one_div, div_lt_div_iff₀ zz hK] at hh
  nlinarith

private lemma log_product_bound {L c r : ℝ} (hL : 0 < L) (hl : 1 ≤ Real.log L) (hc : 0 < c) :
    Real.log (c * L^r) ≤ (|Real.log c| + r) * Real.log L := by
  rw [Real.log_mul hc.ne' (by positivity),Real.log_rpow hL,add_mul]
  have h1 := le_mul_of_one_le_right (abs_nonneg (Real.log c)) hl
  linarith [le_abs_self (Real.log c)]

set_option maxHeartbeats 850000 in
theorem log_deriv_of_growth
    (hgrowth : ∀ q : ℝ, 3/4 < q → q < 1 → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ z : ℂ, 1 - (L^q)⁻¹ ≤ z.re → z.re ≤ 2 → 1/2 ≤ z.im →
        z.im ≤ Real.exp (2*L) → ‖riemannZeta z‖ ≤ C*L) :
    ∀ b : ℝ, 3/4 < b → b < 1 → ∀ᶠ x : ℝ in atTop,
      ∀ t u : ℝ, 1 ≤ t → t ≤ x → 0 < u → (Real.log x)⁻¹ ≤ u →
        u ≤ (Real.log x ^ b)⁻¹ →
        ‖deriv riemannZeta (point u t) / riemannZeta (point u t)‖ ≤ Real.log x ^ b := by
  intro b hb hb'
  let q := (3/4+b)/2
  let d := (q+b)/2
  have hq : 3/4 < q := by dsimp [q]; linarith
  have hqd : q < d := by dsimp [d,q]; linarith
  have hdb : d < b := by dsimp [d,q]; linarith
  have hq' : q < 1 := by linarith
  have hd : 0 < d := by linarith
  obtain ⟨C,hC,hgrow⟩ := hgrowth q hq hq'
  obtain ⟨A,r₀,hA,hr₀,hreal,hinv⟩ := near_pole
  let B := |Real.log (2*C)| + 2
  let K := 3*A + 40*B + 8
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have Hnear : ∀ᶠ L : ℝ in atTop,
      ∀ t u : ℝ, 1 ≤ t → t ≤ Real.exp L → 0 < u → L⁻¹ ≤ u → u ≤ (L^b)⁻¹ →
        ‖deriv riemannZeta (point u t) / riemannZeta (point u t)‖ ≤ L^b := by
    filter_upwards [hgrow, eventually_ge_atTop (Real.exp 2),
      (tendsto_rpow_atTop (show 0<q by linarith)).eventually_ge_atTop (2:ℝ),
      (tendsto_rpow_atTop hd).eventually_ge_atTop r₀⁻¹,
      (tendsto_rpow_atTop (show 0 < d-q by linarith)).eventually_ge_atTop (20:ℝ),
      eventual_const_log_le (show 0 < d-q by linarith) (4*K) (by positivity),
      eventual_const_log_le (show 0 < b-d by linarith) (40*B) (by positivity)] with
      L hg hL hP2 hH0 hgap hErr hDer
    have hLpos : 0 < L := (Real.exp_pos _).trans_le hL
    have hL1 : 1 ≤ L := (Real.one_le_exp_iff.mpr (by norm_num)).trans hL
    have hL2 : 2 ≤ L := (by linarith [Real.add_one_le_exp (2:ℝ)] : 2 ≤ Real.exp 2).trans hL
    have hlogL : 1 ≤ Real.log L := by
      have hh := Real.log_le_log (Real.exp_pos _) hL
      rw [Real.log_exp] at hh
      linarith
    let x := Real.exp L
    have hx : 4 ≤ x := by
      have h := Real.exp_le_exp.mpr hL2
      have he : Real.exp 2 = (Real.exp 1)^2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he] at h
      linarith [sq_nonneg (Real.exp 1 - 2), Real.exp_one_gt_d9,
        mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
          (Real.exp_pos 1).le]
    have hx2 : x^2 = Real.exp (2*L) := by
      dsimp [x]
      rw [← Real.exp_nat_mul]; norm_num
    let P := L^q
    let H := L^d
    let h := H⁻¹
    let R := (2*P)⁻¹
    let M := (2*C) * L^(1+d)
    have hPp : 0 < P := by dsimp [P]; positivity
    have hHp : 0 < H := by dsimp [H]; positivity
    have hh : 0 < h := inv_pos.mpr hHp
    have hR : 0 < R := inv_pos.mpr (by positivity)
    have hR4 : R ≤ 1/4 := by
      dsimp [R]
      rw [← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hhR : h ≤ R/10 := by
      have he : 20*P ≤ H := by
        calc
          _ ≤ L^(d-q) * P := mul_le_mul_of_nonneg_right hgap hPp.le
          _ = H := by dsimp [P,H]; rw [← Real.rpow_add hLpos]; congr 2; ring
      dsimp [h,R]
      rw [show (2*P)⁻¹ / 10 = (20*P)⁻¹ by field_simp; ring]
      exact inv_anti₀ (by positivity) he
    have hh0 : h ≤ r₀ := by
      simpa [h,H] using inv_anti₀ (inv_pos.mpr hr₀) hH0
    have hh1 : h ≤ 1 := by linarith
    have hMv : M = (2*C*L)*H := by
      dsimp [M,H]
      rw [Real.rpow_add hLpos,Real.rpow_one]
      ring
    have hM : 1 ≤ M := by
      rw [hMv]
      have hH1 : 1 ≤ H := Real.one_le_rpow hL1 hd.le
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith : 1 ≤ 2*C) hL1) hH1
    have hlogM : Real.log M ≤ B * Real.log L :=
      (log_product_bound hLpos hlogL (show 0 < 2*C by linarith)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by linarith))
    let E := (4/R) * Real.log M
    have hRinv : 1/R = 2*P := by simp [R]
    have hErr' : 3*A + 5*E + 4/R ≤ H/4 := by
      have hmul := mul_le_mul_of_nonneg_right hErr hPp.le
      change 4*K * Real.log L * P ≤ L^(d-q) * P at hmul
      rw [show L^(d-q) * P = H by dsimp [P,H]; rw [← Real.rpow_add hLpos]; congr 2; ring] at hmul
      have he : 5*E + 4/R = (40*Real.log M + 8)*P := by
        dsimp [E]
        calc
          _ = 5 * (4*(1/R)*Real.log M) + 4*(1/R) := by ring
          _ = _ := by rw [hRinv]; ring
      rw [add_assoc,he]
      have hg := mul_le_mul_of_nonneg_right (show
        40*Real.log M+8 ≤ (40*B+8)*Real.log L by nlinarith) hPp.le
      have hPP : 1 ≤ P := by linarith
      have hag := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hlogL hPP)
        (show 0 ≤ 3*A by positivity)
      dsimp [K] at hmul
      nlinarith
    have disk (v u : ℝ) (hv : 3/4 ≤ v) (hv' : v ≤ 2*(x+1)) (hu : 0 ≤ u) (hu' : u ≤ h) :
        AnalyticOnNhd ℂ riemannZeta (Metric.closedBall (point u v) R) ∧
        ∀ z ∈ Metric.closedBall (point u v) R, ‖riemannZeta z‖ ≤ C*L := by
      have hzl (z : ℂ) (hz : z ∈ Metric.closedBall (point u v) R) :
          1 - P⁻¹ ≤ z.re ∧ z.re ≤ 2 ∧ 1/2 ≤ z.im ∧ z.im ≤ Real.exp (2*L) := by
        obtain ⟨h1,h2,h3,h4⟩ := in_ordinate_bounds hz
        have hRP : R ≤ P⁻¹ := by
          exact inv_anti₀ hPp (by linarith)
        rw [← hx2]
        refine ⟨by linarith, by linarith, by linarith, ?_⟩
        nlinarith [sq_nonneg (x-4)]
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · apply analyticOn_riemannZeta z
        intro he
        have he' := (hzl z hz).2.2.1
        rw [Set.mem_singleton_iff.mp he,Complex.one_im] at he'
        norm_num at he'
      · obtain ⟨h1,h2,h3,h4⟩ := hzl z hz
        exact hg z h1 h2 h3 h4
    have hk (v : ℝ) (hv : 3/4 ≤ v) (hv' : v ≤ 2*(x+1)) :
        ∀ z ∈ Metric.closedBall (point h v) R, ‖riemannZeta z‖ ≤ M*‖riemannZeta (point h v)‖ := by
      intro z hz
      have hd0 := (disk v h hv hv' hh.le le_rfl).2 z hz
      have hn : riemannZeta (point h v) ≠ 0 :=
        riemannZeta_ne_zero_of_one_lt_re (by rw [point_re]; linarith)
      have hi := hinv h v hh hh0
      rw [norm_inv, ← one_div, div_le_div_iff₀ (norm_pos_iff.mpr hn) hh] at hi
      apply hd0.trans
      rw [hMv]
      have hH : h * H = 1 := by dsimp [h]; exact inv_mul_cancel₀ hHp.ne'
      have hi' := mul_le_mul_of_nonneg_right hi hHp.le
      have hh' : 1 ≤ 2 * ‖riemannZeta (point h v)‖ * H := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh' (show 0 ≤ C*L by positivity)]
    have zeros (s ρ : ℂ) (hs : 1 ≤ s.re) (hρ : riemannZeta ρ = 0) : ρ.re ≤ s.re := by
      have h : ρ.re ≤ 1 := le_of_not_gt fun hh => riemannZeta_ne_zero_of_one_lt_re hh hρ
      exact h.trans hs
    have hzeroFree (z : ℂ) (hz : 1-h/10 ≤ z.re) (ht : 3/4 ≤ z.im) (ht' : z.im ≤ x+1) :
        riemannZeta z ≠ 0 := by
      intro hzero
      let v := z.im
      let s₀ := point h v
      let s₂ := point h (2*v)
      have hH := pos_three_four_one hh v
      have hD₀ := hreal h hh hh0
      have h1s : 1 < s₀.re := by rw [point_re]; linarith
      have h2s : 1 < s₂.re := by rw [point_re]; linarith
      have h1z := riemannZeta_ne_zero_of_one_lt_re h1s
      have h2z := riemannZeta_ne_zero_of_one_lt_re h2s
      have hres : z.re ≤ 1 := zeros 1 z (by norm_num) hzero
      let g := 1+h-z.re
      have hgap1 : h ≤ g := by dsimp [g]; linarith
      have hgap2 : g ≤ 11*h/10 := by dsimp [g]; linarith
      have hgp : 0 < g := hh.trans_le hgap1
      have hs0z : s₀-z = (g:ℂ) := by
        apply Complex.ext
        · simp [s₀, point_re,g]
        · simp [s₀,point_im,v]
      have hρin : z ∈ Metric.closedBall s₀ (R/2) := by
        rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,hs0z,Complex.norm_of_nonneg hgp.le]
        linarith
      have hz1 := landau_negLogDeriv_le_one_zero (r := R/2) (by positivity)
        (by linarith) hM (disk v h ht (by linarith) hh.le le_rfl).1
        h1z (hk v ht (by linarith)) (fun ρ _ hρ => zeros s₀ ρ h1s.le hρ) hρin hzero
      have hz2 := landau_negLogDeriv_le (r := R/2) (by positivity)
        (by linarith) hM (disk (2*v) h (by linarith) (by linarith) hh.le le_rfl).1
        h2z (hk (2*v) (by linarith) (by linarith)) (fun ρ _ hρ => zeros s₂ ρ h2s.le hρ)
      have heq : 2/(R/2)*Real.log M = E := by dsimp [E]; ring
      have hterm : g/R^2 ≤ 1/R := by
        rw [div_le_div_iff₀ (by positivity) hR]
        nlinarith [mul_le_mul_of_nonneg_right (show g ≤ R by linarith) hR.le]
      have hrec : 9/(10*h) ≤ 1/g := by
        rw [div_le_div_iff₀ (by positivity) hgp]
        linarith
      have hrec' : (1/(s₀-z)).re = 1/g := by
        rw [hs0z,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
      rw [heq,hrec',hs0z,Complex.ofReal_re] at hz1
      rw [heq] at hz2
      change (negLogDerivZeta s₀).re ≤ _ at hz1
      change (negLogDerivZeta s₂).re ≤ _ at hz2
      change 0 ≤ 3*(negLogDerivZeta (point h 0)).re + 4*(negLogDerivZeta s₀).re +
        (negLogDerivZeta s₂).re at hH
      have hr : 9/(10*h) = 9*H/10 := by dsimp [h]; field_simp <;> ring
      rw [hr] at hrec
      rw [show h⁻¹ = H by simp [h]] at hD₀
      have hErr'' : 3*A + 5*E + 4*(1/R) ≤ H/4 := by
        convert hErr' using 1 <;> ring
      linarith only [hErr'',hD₀,hz1,hz2,hrec,hH,hterm,hHp]
    intro t u ht htx hu huL hub
    have huh : u ≤ h := hub.trans (inv_anti₀ hHp
      (Real.rpow_le_rpow_of_exponent_le hL1 hdb.le))
    let r := h/20
    have hr : 0 < r := by dsimp [r]; positivity
    have hrR : r ≤ R := by dsimp [r]; linarith
    let s := point u t
    let M' := (2*C)*L^2
    have hG := disk t u (by linarith) (by linarith) hu.le huh
    have hsub : Metric.ball s r ⊆ Metric.closedBall s R :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR)
    have hD : DifferentiableOn ℂ riemannZeta (Metric.ball s r) :=
      hG.1.differentiableOn.mono hsub
    have hn (z : ℂ) (hz : z ∈ Metric.ball s r) : riemannZeta z ≠ 0 := by
      obtain ⟨h1,h2,h3,h4⟩ := in_ordinate_bounds (Metric.ball_subset_closedBall hz)
      exact hzeroFree z (by dsimp [r] at h1; linarith)
        (by dsimp [r] at h3; linarith) (by dsimp [r] at h4; linarith)
    have hbd (z : ℂ) (hz : z ∈ Metric.ball s r) : ‖riemannZeta z‖ ≤ M'*‖riemannZeta s‖ := by
      have hU := hinv u t hu (huh.trans hh0)
      rw [norm_inv,← one_div, div_le_div_iff₀ (norm_pos_iff.mpr (hn s (Metric.mem_ball_self hr))) hu] at hU
      have hlow : 1 ≤ 2 * ‖riemannZeta s‖ * L := by
        have hf := mul_le_mul_of_nonneg_left huL (show 0 ≤ L by positivity)
        rw [mul_inv_cancel₀ hLpos.ne'] at hf
        have hh := mul_le_mul_of_nonneg_right hU hLpos.le
        linarith
      have hcM := mul_le_mul_of_nonneg_right hlow (show 0 ≤ C*L by positivity)
      exact (hG.2 z (hsub hz)).trans (by dsimp [M']; linarith)
    have hf := log_deriv_disc hr hD hn hbd
    have hlogM' : Real.log M' ≤ B * Real.log L := by
      dsimp [M']
      simpa only [Real.rpow_ofNat] using log_product_bound (r := 2) hLpos hlogL
        (show 0 < 2*C by linarith)
    have hf' : (2/r) * Real.log M' ≤ L^b := by
      have he : 2/r = 40*H := by dsimp [r,h]; field_simp; ring
      rw [he]
      calc
        _ ≤ H*(40*B*Real.log L) := by
          nlinarith [mul_le_mul_of_nonneg_left hlogM' (show 0 ≤ 40*H by positivity)]
        _ ≤ H*L^(b-d) := mul_le_mul_of_nonneg_left hDer hHp.le
        _ = _ := by dsimp [H]; rw [← Real.rpow_add hLpos]; congr 2; ring
    exact hf.trans hf'
  filter_upwards [Real.tendsto_log_atTop.eventually Hnear, eventually_gt_atTop (0:ℝ)] with x hx hx0
  rwa [Real.exp_log hx0] at hx

end Mo247958
end

end

theorem OMA.solution : type_of% @OMA.S_mo_247958.main := by
  apply Mo247958.solution_of_logDeriv
  apply Mo247958.log_deriv_of_growth
  intro q hq hq'
  apply Mo247958.zeta_growth_near_one hq hq'
  exact Mo247958.uniform_log_sum (@OMA.Erdos377M3.vinogradov_log_sum) hq hq'
