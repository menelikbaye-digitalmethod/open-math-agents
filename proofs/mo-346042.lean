import OMAStatements.S_mo_346042
import Mathlib

namespace OMA.P_mo_346042

open MvPolynomial
open OMA.S_mo_346042

noncomputable section

section BasicOps

variable {K : Type*} [Field K]

/-- Convenience abbreviations for the three variables of `Ternary K`. -/
private abbrev varX (K : Type*) [Field K] : Ternary K := MvPolynomial.X 0
private abbrev varY (K : Type*) [Field K] : Ternary K := MvPolynomial.X 1
private abbrev varZ (K : Type*) [Field K] : Ternary K := MvPolynomial.X 2

/-- The homogeneous degree-`i` subspace of `Ternary K`. -/
private abbrev HSub (K : Type*) [Field K] (i : ℕ) : Submodule K (Ternary K) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) K i

private abbrev Triple (K : Type*) [Field K] (i : ℕ) :=
  HSub K i × HSub K i × HSub K i

private lemma mem_HSub {i : ℕ} {p : Ternary K} : p ∈ HSub K i ↔ p.IsHomogeneous i :=
  Iff.rfl

private lemma isHomogeneous_X_pow (i : Fin 3) (k : ℕ) :
    ((MvPolynomial.X i : Ternary K) ^ k).IsHomogeneous k := by
  simpa [one_mul] using (MvPolynomial.isHomogeneous_X K i).pow k

lemma pderiv_iterate_monomial (i : Fin 3) (k : ℕ) (e : Fin 3 →₀ ℕ) (c : K) :
    ((MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial e c)) =
      if k ≤ e i then
        MvPolynomial.monomial (e - Finsupp.single i k) ((Nat.descFactorial (e i) k : K) * c)
      else 0 := by
  induction k generalizing e c with
  | zero =>
    simp [Nat.descFactorial_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rw [MvPolynomial.pderiv_monomial]
    by_cases h0 : e i = 0
    · simp [h0]
    · have h1 : 1 ≤ e i := Nat.pos_of_ne_zero h0
      rw [ih (e - Finsupp.single i 1) (c * (e i : K))]
      have hsub_i : (e - Finsupp.single i (1 : ℕ)) i = e i - 1 := by simp
      have hsub_sub : e - Finsupp.single i (1 : ℕ) - Finsupp.single i k = e - Finsupp.single i (k + 1) := by
        ext j
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hsub_i, hsub_sub]
      by_cases hle : k + 1 ≤ e i
      · have hlek : k ≤ e i - 1 := by omega
        simp only [hle, hlek, ↓reduceIte]
        congr 1
        have hdesc : Nat.descFactorial (e i) (k + 1) = e i * Nat.descFactorial (e i - 1) k := by
          cases hm : e i with
          | zero => omega
          | succ m =>
            rw [Nat.succ_descFactorial_succ]
            simp
        rw [hdesc, Nat.cast_mul]
        ring
      · have hnot : ¬ (k ≤ e i - 1) := by omega
        simp [hle, hnot]

lemma pderiv_comm_local (i j : Fin 3) (f : Ternary K) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [MvPolynomial.pderiv_monomial]
      have hji : j ≠ i := Ne.symm hij
      have hsub1 : (e - Finsupp.single j (1 : ℕ)) i = e i := by
        simp [Finsupp.single_apply, hij, hji]
      have hsub2 : (e - Finsupp.single i (1 : ℕ)) j = e j := by
        simp [Finsupp.single_apply, hij, hji]
      have hsub_eq : e - Finsupp.single j (1 : ℕ) - Finsupp.single i 1 =
          e - Finsupp.single i 1 - Finsupp.single j 1 := by
        ext t
        simp only [Finsupp.tsub_apply]
        omega
      rw [hsub1, hsub2, hsub_eq]
      congr 1
      ring
  | add p q hp hq =>
    simp [map_add, hp, hq]

lemma pderiv_iterate_comm (i j : Fin 3) (a b : ℕ) (f : Ternary K) :
    (MvPolynomial.pderiv i)^[a] ((MvPolynomial.pderiv j)^[b] f) =
      (MvPolynomial.pderiv j)^[b] ((MvPolynomial.pderiv i)^[a] f) := by
  have h1 : ∀ g : Ternary K, (MvPolynomial.pderiv i)^[a] (MvPolynomial.pderiv j g) =
      MvPolynomial.pderiv j ((MvPolynomial.pderiv i)^[a] g) := by
    induction a with
    | zero => intro g; rfl
    | succ a iha =>
      intro g
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iha, pderiv_comm_local]
  induction b generalizing f with
  | zero => rfl
  | succ b ihb =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, ihb]

lemma pderiv_iterate_add (i : Fin 3) (k : ℕ) (f g : Ternary K) :
    (MvPolynomial.pderiv i)^[k] (f + g) =
      (MvPolynomial.pderiv i)^[k] f + (MvPolynomial.pderiv i)^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, ih]

lemma pderiv_iterate_smul (i : Fin 3) (k : ℕ) (c : K) (f : Ternary K) :
    (MvPolynomial.pderiv i)^[k] (c • f) = c • (MvPolynomial.pderiv i)^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, ← MvPolynomial.smul_eq_C_mul, ih]

lemma pderiv_iterate_zero (i : Fin 3) (k : ℕ) :
    ((MvPolynomial.pderiv i)^[k] (0 : Ternary K)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_zero, ih]

lemma pderiv_iterate_sum {ι : Type*} (i : Fin 3) (k : ℕ) (s : Finset ι) (g : ι → Ternary K) :
    (MvPolynomial.pderiv i)^[k] (∑ x ∈ s, g x) = ∑ x ∈ s, (MvPolynomial.pderiv i)^[k] (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv_iterate_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, pderiv_iterate_add, ih, Finset.sum_insert hx]

lemma applyOperator_eq_sum_of_subset (G f : Ternary K) (s : Finset (Fin 3 →₀ ℕ))
    (hs : G.support ⊆ s) :
    applyOperator G f =
      ∑ a ∈ s, G.coeff a •
        ((MvPolynomial.pderiv 0)^[a 0] ((MvPolynomial.pderiv 1)^[a 1] ((MvPolynomial.pderiv 2)^[a 2] f))) := by
  unfold applyOperator
  apply Finset.sum_subset hs
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, zero_smul]

lemma applyOperator_zero_left (f : Ternary K) : applyOperator 0 f = 0 := by
  unfold applyOperator
  simp

lemma applyOperator_add_left (G₁ G₂ f : Ternary K) :
    applyOperator (G₁ + G₂) f = applyOperator G₁ f + applyOperator G₂ f := by
  classical
  let s := G₁.support ∪ G₂.support
  have h12 : (G₁ + G₂).support ⊆ s := MvPolynomial.support_add
  rw [applyOperator_eq_sum_of_subset (G₁ + G₂) f s h12,
    applyOperator_eq_sum_of_subset G₁ f s Finset.subset_union_left,
    applyOperator_eq_sum_of_subset G₂ f s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPolynomial.coeff_add, add_smul]

lemma applyOperator_smul_left (c : K) (G f : Ternary K) :
    applyOperator (c • G) f = c • applyOperator G f := by
  classical
  have hsub : (c • G).support ⊆ G.support := MvPolynomial.support_smul
  rw [applyOperator_eq_sum_of_subset (c • G) f G.support hsub]
  unfold applyOperator
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

lemma applyOperator_monomial_left (a : Fin 3 →₀ ℕ) (c : K) (f : Ternary K) :
    applyOperator (MvPolynomial.monomial a c) f =
      c • (MvPolynomial.pderiv 0)^[a 0] ((MvPolynomial.pderiv 1)^[a 1] ((MvPolynomial.pderiv 2)^[a 2] f)) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [applyOperator_zero_left]
  · unfold applyOperator
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

lemma applyOperator_zero_right (G : Ternary K) : applyOperator G 0 = 0 := by
  unfold applyOperator
  apply Finset.sum_eq_zero
  intro a _
  simp [pderiv_iterate_zero]

lemma applyOperator_add_right (G f₁ f₂ : Ternary K) :
    applyOperator G (f₁ + f₂) = applyOperator G f₁ + applyOperator G f₂ := by
  unfold applyOperator
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp [pderiv_iterate_add, smul_add]

lemma applyOperator_smul_right (G : Ternary K) (c : K) (f : Ternary K) :
    applyOperator G (c • f) = c • applyOperator G f := by
  unfold applyOperator
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [pderiv_iterate_smul, pderiv_iterate_smul, pderiv_iterate_smul, smul_comm]

lemma applyOperator_mul_eq (H G f : Ternary K) :
    applyOperator (H * G) f = applyOperator H (applyOperator G f) := by
  induction H using MvPolynomial.induction_on' with
  | monomial a c =>
    induction G using MvPolynomial.induction_on' with
    | monomial b d =>
      rw [MvPolynomial.monomial_mul, applyOperator_monomial_left, applyOperator_monomial_left,
        applyOperator_monomial_left, pderiv_iterate_smul, pderiv_iterate_smul, pderiv_iterate_smul,
        smul_smul]
      congr 1
      simp only [Finsupp.add_apply]
      rw [Function.iterate_add_apply (MvPolynomial.pderiv 0) (a 0) (b 0),
        Function.iterate_add_apply (MvPolynomial.pderiv 1) (a 1) (b 1),
        Function.iterate_add_apply (MvPolynomial.pderiv 2) (a 2) (b 2)]
      congr 1
      rw [pderiv_iterate_comm 0 1 (b 0) (a 1)]
      congr 1
      rw [pderiv_iterate_comm 1 2 (b 1) (a 2), pderiv_iterate_comm 0 2 (b 0) (a 2)]
    | add G₁ G₂ h₁ h₂ =>
      rw [mul_add, applyOperator_add_left, applyOperator_add_left, applyOperator_add_right, h₁, h₂]
  | add H₁ H₂ h₁ h₂ =>
    rw [add_mul, applyOperator_add_left, applyOperator_add_left, h₁, h₂]

end BasicOps

section HomogAndIdeal

variable {K : Type*} [Field K]

lemma mem_apolarIdeal_iff (f G : Ternary K) :
    G ∈ apolarIdeal f ↔ applyOperator G f = 0 := by
  let J : Ideal (Ternary K) :=
    { carrier := {G | applyOperator G f = 0}
      zero_mem' := applyOperator_zero_left f
      add_mem' := fun {a b} ha hb => by
        show applyOperator (a + b) f = 0
        rw [applyOperator_add_left, ha, hb, add_zero]
      smul_mem' := fun H {G} hG => by
        show applyOperator (H * G) f = 0
        rw [applyOperator_mul_eq, hG, applyOperator_zero_right] }
  have hEq : apolarIdeal f = J := by
    apply le_antisymm
    · rw [apolarIdeal, Ideal.span_le]
      intro x hx
      exact hx
    · intro x hx
      exact Ideal.subset_span hx
  rw [hEq]
  rfl

lemma fin3_degree (e : Fin 3 →₀ ℕ) :
    e.degree = e 0 + e 1 + e 2 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ e.support)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
  simp [Fin.sum_univ_three, add_assoc]

lemma isHomogeneous_iff_fin3 (p : Ternary K) (n : ℕ) :
    p.IsHomogeneous n ↔ ∀ e ∈ p.support, e 0 + e 1 + e 2 = n := by
  have hdw : ∀ e : Fin 3 →₀ ℕ, Finsupp.weight (1 : Fin 3 → ℕ) e = e 0 + e 1 + e 2 := by
    intro e
    simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_three, add_assoc]
  constructor
  · intro hp e he
    have h1 : Finsupp.weight (1 : Fin 3 → ℕ) e = n := hp (MvPolynomial.mem_support_iff.mp he)
    rwa [hdw] at h1
  · intro h e he
    have h1 := h e (MvPolynomial.mem_support_iff.mpr he)
    change Finsupp.weight (1 : Fin 3 → ℕ) e = n
    rwa [hdw]

lemma pderiv_iterate_isHomogeneous (i : Fin 3) (k n : ℕ) {f : Ternary K}
    (hf : f.IsHomogeneous n) :
    (k ≤ n → ((MvPolynomial.pderiv i)^[k] f).IsHomogeneous (n - k)) ∧
    (n < k → (MvPolynomial.pderiv i)^[k] f = 0) := by
  have hsum : f = ∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e) :=
    (MvPolynomial.as_sum f)
  constructor
  · intro hkn
    rw [hsum, pderiv_iterate_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro e he
    rw [pderiv_iterate_monomial]
    split_ifs with hle
    · apply MvPolynomial.isHomogeneous_monomial
      have hdeg : e 0 + e 1 + e 2 = n := (isHomogeneous_iff_fin3 f n).mp hf e he
      rw [fin3_degree]
      fin_cases i <;> simp at hle ⊢ <;> omega
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · intro hnk
    rw [hsum, pderiv_iterate_sum]
    apply Finset.sum_eq_zero
    intro e he
    rw [pderiv_iterate_monomial]
    have hdeg : e 0 + e 1 + e 2 = n := (isHomogeneous_iff_fin3 f n).mp hf e he
    have hle_n : e i ≤ n := by fin_cases i <;> simp at * <;> omega
    have hnot : ¬ (k ≤ e i) := by omega
    simp [hnot]

lemma applyOperator_isHomogeneous {G f : Ternary K} {k n : ℕ}
    (hG : G.IsHomogeneous k) (hf : f.IsHomogeneous n) :
    (k ≤ n → (applyOperator G f).IsHomogeneous (n - k)) ∧
    (n < k → applyOperator G f = 0) := by
  constructor
  · intro hkn
    unfold applyOperator
    apply MvPolynomial.IsHomogeneous.sum
    intro a ha
    have ha_deg : a 0 + a 1 + a 2 = k := (isHomogeneous_iff_fin3 G k).mp hG a ha
    have h2 : ((MvPolynomial.pderiv 2)^[a 2] f).IsHomogeneous (n - a 2) :=
      (pderiv_iterate_isHomogeneous 2 (a 2) n hf).1 (by omega)
    have h1 : ((MvPolynomial.pderiv 1)^[a 1] ((MvPolynomial.pderiv 2)^[a 2] f)).IsHomogeneous (n - a 2 - a 1) :=
      (pderiv_iterate_isHomogeneous 1 (a 1) (n - a 2) h2).1 (by omega)
    have h0 : ((MvPolynomial.pderiv 0)^[a 0] ((MvPolynomial.pderiv 1)^[a 1] ((MvPolynomial.pderiv 2)^[a 2] f))).IsHomogeneous (n - a 2 - a 1 - a 0) :=
      (pderiv_iterate_isHomogeneous 0 (a 0) (n - a 2 - a 1) h1).1 (by omega)
    have hsub : n - a 2 - a 1 - a 0 = n - k := by omega
    rw [hsub] at h0
    exact (HSub K (n - k)).smul_mem _ h0
  · intro hnk
    unfold applyOperator
    apply Finset.sum_eq_zero
    intro a ha
    have ha_deg : a 0 + a 1 + a 2 = k := (isHomogeneous_iff_fin3 G k).mp hG a ha
    by_cases h2 : n < a 2
    · rw [(pderiv_iterate_isHomogeneous 2 (a 2) n hf).2 h2, pderiv_iterate_zero, pderiv_iterate_zero, smul_zero]
    · have hf2 : ((MvPolynomial.pderiv 2)^[a 2] f).IsHomogeneous (n - a 2) :=
        (pderiv_iterate_isHomogeneous 2 (a 2) n hf).1 (by omega)
      by_cases h1 : n - a 2 < a 1
      · rw [(pderiv_iterate_isHomogeneous 1 (a 1) (n - a 2) hf2).2 h1, pderiv_iterate_zero, smul_zero]
      · have hf1 : ((MvPolynomial.pderiv 1)^[a 1] ((MvPolynomial.pderiv 2)^[a 2] f)).IsHomogeneous (n - a 2 - a 1) :=
          (pderiv_iterate_isHomogeneous 1 (a 1) (n - a 2) hf2).1 (by omega)
        have h0 : n - a 2 - a 1 < a 0 := by omega
        rw [(pderiv_iterate_isHomogeneous 0 (a 0) (n - a 2 - a 1) hf1).2 h0, smul_zero]

lemma coeff_zero_applyOperator_monomial (e : Fin 3 →₀ ℕ) (h : Ternary K) :
    (applyOperator (MvPolynomial.monomial e (1 : K)) h).coeff 0 =
      ((e 0).factorial * (e 1).factorial * (e 2).factorial : K) * h.coeff e := by
  rw [applyOperator_monomial_left, one_smul]
  conv_lhs => rw [MvPolynomial.as_sum h]
  rw [pderiv_iterate_sum, pderiv_iterate_sum, pderiv_iterate_sum, MvPolynomial.coeff_sum]
  by_cases he : e ∈ h.support
  · rw [Finset.sum_eq_single e]
    · rw [pderiv_iterate_monomial, if_pos le_rfl]
      have h1 : (e - Finsupp.single (2 : Fin 3) (e 2)) 1 = e 1 := by simp
      rw [pderiv_iterate_monomial, h1, if_pos le_rfl]
      have h0 : (e - Finsupp.single (2 : Fin 3) (e 2) - Finsupp.single (1 : Fin 3) (e 1)) 0 = e 0 := by simp
      rw [pderiv_iterate_monomial, h0, if_pos le_rfl]
      have hzero : e - Finsupp.single (2 : Fin 3) (e 2) - Finsupp.single (1 : Fin 3) (e 1) - Finsupp.single (0 : Fin 3) (e 0) = 0 := by
        ext j; fin_cases j <;> simp
      rw [hzero, MvPolynomial.coeff_monomial, if_pos rfl]
      simp only [Nat.descFactorial_self, Nat.cast_mul]
      ring
    · intro b hb hbe
      rw [pderiv_iterate_monomial]
      split_ifs with h2
      · rw [pderiv_iterate_monomial]
        split_ifs with h1
        · rw [pderiv_iterate_monomial]
          split_ifs with h0
          · rw [MvPolynomial.coeff_monomial]
            split_ifs with hzero
            · exfalso
              apply hbe
              ext j
              have hj := congrArg (fun f => f j) hzero
              fin_cases j <;>
                (simp only [Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.zero_apply,
                  Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                  Fin.reduceEq, ↓reduceIte, tsub_zero] at h0 h1 h2 hj ⊢; omega)
            · rfl
          · simp
        · simp [pderiv_iterate_zero]
      · simp [pderiv_iterate_zero]
    · intro hne; exact absurd he hne
  · rw [MvPolynomial.notMem_support_iff.mp he, mul_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hbe : b ≠ e := fun h => he (h ▸ hb)
    rw [pderiv_iterate_monomial]
    split_ifs with h2
    · rw [pderiv_iterate_monomial]
      split_ifs with h1
      · rw [pderiv_iterate_monomial]
        split_ifs with h0
        · rw [MvPolynomial.coeff_monomial]
          split_ifs with hzero
          · exfalso
            apply hbe
            ext j
            have hj := congrArg (fun f => f j) hzero
            fin_cases j <;>
              (simp only [Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.zero_apply,
                Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Fin.reduceEq, ↓reduceIte, tsub_zero] at h0 h1 h2 hj ⊢; omega)
          · rfl
        · simp
      · simp [pderiv_iterate_zero]
    · simp [pderiv_iterate_zero]

end HomogAndIdeal

section FiniteDimAndDuality

variable {K : Type*} [Field K]

lemma finiteDimensional_HSub (K : Type*) [Field K] (i : ℕ) :
    FiniteDimensional K (HSub K i) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 3) K i)

lemma finrank_HSub_mono (K : Type*) [Field K] {i j : ℕ} (hij : i ≤ j) :
    Module.finrank K (HSub K i) ≤ Module.finrank K (HSub K j) := by
  haveI := finiteDimensional_HSub K i
  haveI := finiteDimensional_HSub K j
  let φ : HSub K i →ₗ[K] HSub K j :=
    { toFun := fun p => ⟨(varX K) ^ (j - i) * p.1, by
        rw [mem_HSub]
        have h1 : ((varX K) ^ (j - i)).IsHomogeneous (j - i) := isHomogeneous_X_pow 0 (j - i)
        have h2 : p.1.IsHomogeneous i := mem_HSub.mp p.2
        simpa [Nat.sub_add_cancel hij] using h1.mul h2⟩
      map_add' := fun a b => by apply Subtype.ext; simp [mul_add]
      map_smul' := fun c a => by apply Subtype.ext; simp [mul_smul_comm] }
  have hinj : Function.Injective φ := by
    intro a b hab
    have hval : (varX K) ^ (j - i) * a.1 = (varX K) ^ (j - i) * b.1 := congrArg Subtype.val hab
    have hne : (varX K) ^ (j - i) ≠ 0 := pow_ne_zero _ (MvPolynomial.X_ne_zero 0)
    exact Subtype.ext (mul_left_cancel₀ hne hval)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Any element not in a submodule `W` can be separated from `W` by a linear functional. -/
lemma exists_functional_separating {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) {v : V} (hv : v ∉ W) :
    ∃ ψ : V →ₗ[K] K, (∀ w ∈ W, ψ w = 0) ∧ ψ v ≠ 0 := by
  have hq : Submodule.Quotient.mk (p := W) v ≠ 0 := by
    intro h0
    exact hv ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let b := Module.Basis.ofVectorSpace K (V ⧸ W)
  have hrepr : b.repr (Submodule.Quotient.mk v) ≠ 0 := by
    intro h0
    exact hq (b.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (Submodule.Quotient.mk v) idx ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hrepr
    ext idx
    exact hall idx
  refine ⟨(b.coord idx).comp W.mkQ, ?_, ?_⟩
  · intro w hw
    simp [(Submodule.Quotient.mk_eq_zero W).mpr hw]
  · exact hidx

/-- The homogeneous intersection `I ∩ HSub K i` as a submodule of `HSub K i`. -/
private def idealPiece (I : Ideal (Ternary K)) (i : ℕ) : Submodule K (HSub K i) :=
  I.restrictScalars K |>.comap (HSub K i).subtype

private lemma finrank_quotientPiece_add_idealPiece (I : Ideal (Ternary K)) (i : ℕ) :
    Module.finrank K (quotientPiece I i) + Module.finrank K (idealPiece I i) =
      Module.finrank K (HSub K i) := by
  haveI := finiteDimensional_HSub K i
  let π : HSub K i →ₗ[K] (Ternary K ⧸ I) :=
    (Ideal.Quotient.mkₐ K I).toLinearMap.comp (HSub K i).subtype
  have hrange : LinearMap.range π = quotientPiece I i := by
    ext x
    simp [π, quotientPiece, Submodule.mem_map]
  have hker : LinearMap.ker π = idealPiece I i := by
    ext ⟨p, hp⟩
    simp [π, idealPiece, Ideal.Quotient.eq_zero_iff_mem]
  have hrk := LinearMap.finrank_range_add_finrank_ker π
  rw [hrange, hker] at hrk
  exact hrk

/-- Compressed Hilbert function implies `I ∩ S_i = ⊥` for `i ≤ d`. -/
lemma ideal_eq_zero_of_le_d {d : ℕ} {f : Ternary K}
    (hcomp : ∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
      min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i))))
    {i : ℕ} (hi : i ≤ d) {G : Ternary K} (hGh : G.IsHomogeneous i) (hGI : G ∈ apolarIdeal f) :
    G = 0 := by
  haveI := finiteDimensional_HSub K i
  have hmin : min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i))) =
      Module.finrank K (HSub K i) :=
    min_eq_left (finrank_HSub_mono K (by omega))
  have hq := hcomp i (by omega)
  rw [hmin] at hq
  have hadd := finrank_quotientPiece_add_idealPiece (apolarIdeal f) i
  rw [hq] at hadd
  have hker0 : Module.finrank K (idealPiece (apolarIdeal f) i) = 0 := by omega
  have hbot : idealPiece (apolarIdeal f) i = ⊥ := Submodule.finrank_eq_zero.mp hker0
  have hmem : (⟨G, mem_HSub.mpr hGh⟩ : HSub K i) ∈
      idealPiece (apolarIdeal f) i := hGI
  rw [hbot, Submodule.mem_bot] at hmem
  exact congrArg Subtype.val hmem

/-- Compressedness forces `(m! : K) ≠ 0` for all `m ≤ d` (in any characteristic). -/
lemma factorial_ne_zero_of_le_d {d : ℕ} {f : Ternary K}
    (hcomp : ∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
      min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i))))
    {m : ℕ} (hm : m ≤ d) : ((m.factorial : ℕ) : K) ≠ 0 := by
  by_cases hchar : ringChar K = 0
  · haveI : CharP K 0 := hchar ▸ ringChar.charP K
    haveI : CharZero K := CharP.charP_to_charZero K
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  · have hp_gt : d < ringChar K := by
      by_contra hle
      push Not at hle
      set p := ringChar K
      have hp_pos : 0 < p := Nat.pos_of_ne_zero hchar
      have hp_zero : (p : K) = 0 := ringChar.Nat.cast_ringChar
      have hp_fac_zero : ((p.factorial : ℕ) : K) = 0 := by
        have hdvd : p ∣ p.factorial := Nat.dvd_factorial hp_pos le_rfl
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.cast_mul, hp_zero, zero_mul]
      have hXp_mem : (varX K) ^ p ∈ apolarIdeal f := by
        rw [mem_apolarIdeal_iff]
        have hmon : (varX K) ^ p = MvPolynomial.monomial (Finsupp.single 0 p) (1 : K) := by
          rw [varX, MvPolynomial.X_pow_eq_monomial]
        rw [hmon, applyOperator_monomial_left, one_smul]
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), Function.iterate_zero_apply]
        rw [MvPolynomial.as_sum f, pderiv_iterate_sum]
        apply Finset.sum_eq_zero
        intro e _
        rw [pderiv_iterate_monomial]
        split_ifs with hple
        · have hdvd : p.factorial ∣ Nat.descFactorial (e 0) p := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact dvd_mul_right _ _
          rcases hdvd with ⟨q, hq⟩
          have hcz : ((Nat.descFactorial (e 0) p : ℕ) : K) = 0 := by
            rw [hq, Nat.cast_mul, hp_fac_zero, zero_mul]
          simp [hcz]
        · rfl
      have hXd_mem : (varX K) ^ d ∈ apolarIdeal f := by
        have hmul : (varX K) ^ d = (varX K) ^ (d - p) * (varX K) ^ p := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hmul]
        exact (apolarIdeal f).mul_mem_left _ hXp_mem
      have hXd_hom : ((varX K) ^ d).IsHomogeneous d := isHomogeneous_X_pow 0 d
      have hXd_zero := ideal_eq_zero_of_le_d hcomp le_rfl hXd_hom hXd_mem
      exact pow_ne_zero d (MvPolynomial.X_ne_zero 0) hXd_zero
    intro hfac0
    have hdvd : ringChar K ∣ m.factorial := (ringChar.spec K m.factorial).mp hfac0
    have hprime : Nat.Prime (ringChar K) :=
      (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hchar
    have hle_m : ringChar K ≤ m := hprime.dvd_factorial.mp hdvd
    omega

/-- The Gorenstein linear functional `λ_f(G) = (applyOperator G f).coeff 0`. -/
private noncomputable def lam (f : Ternary K) : Ternary K →ₗ[K] K :=
  { toFun := fun G => (applyOperator G f).coeff 0
    map_add' := fun a b => by simp [applyOperator_add_left]
    map_smul' := fun c a => by simp [applyOperator_smul_left] }

lemma lam_eq_zero_of_mem_ideal {f G : Ternary K} (hG : G ∈ apolarIdeal f) :
    lam f G = 0 := by
  show (applyOperator G f).coeff 0 = 0
  rw [(mem_apolarIdeal_iff f G).mp hG, MvPolynomial.coeff_zero]

lemma mem_apolarIdeal_iff_lam_pairing {d : ℕ} {f : Ternary K}
    (hf : f.IsHomogeneous (2 * d))
    (hcomp : ∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
      min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i))))
    {i : ℕ} (hi : i ≤ 2 * d) {G : Ternary K} (hGh : G.IsHomogeneous i) :
    G ∈ apolarIdeal f ↔ ∀ u : Ternary K, u.IsHomogeneous (2 * d - i) → lam f (u * G) = 0 := by
  constructor
  · intro hGI u _
    exact lam_eq_zero_of_mem_ideal ((apolarIdeal f).mul_mem_left u hGI)
  · intro hpair
    by_cases hid : d ≤ i
    · rw [mem_apolarIdeal_iff]
      set h := applyOperator G f
      have hh : h.IsHomogeneous (2 * d - i) := (applyOperator_isHomogeneous hGh hf).1 hi
      ext e
      rw [MvPolynomial.coeff_zero]
      by_cases he : e ∈ h.support
      · have hdeg : e 0 + e 1 + e 2 = 2 * d - i := (isHomogeneous_iff_fin3 h (2 * d - i)).mp hh e he
        have hmon_hom : (MvPolynomial.monomial e (1 : K)).IsHomogeneous (2 * d - i) := by
          apply MvPolynomial.isHomogeneous_monomial
          rwa [fin3_degree]
        have h0 := hpair (MvPolynomial.monomial e (1 : K)) hmon_hom
        change (applyOperator (MvPolynomial.monomial e (1 : K) * G) f).coeff 0 = 0 at h0
        rw [applyOperator_mul_eq, coeff_zero_applyOperator_monomial] at h0
        have hf0 : ((e 0).factorial : K) ≠ 0 := factorial_ne_zero_of_le_d hcomp (by omega)
        have hf1 : ((e 1).factorial : K) ≠ 0 := factorial_ne_zero_of_le_d hcomp (by omega)
        have hf2 : ((e 2).factorial : K) ≠ 0 := factorial_ne_zero_of_le_d hcomp (by omega)
        have hprod_ne : (((e 0).factorial : K) * ((e 1).factorial : K) * ((e 2).factorial : K)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hf0 hf1) hf2
        exact (mul_eq_zero.mp h0).resolve_left hprod_ne
      · exact MvPolynomial.notMem_support_iff.mp he
    · -- `i < d`: multiply `G` by `X 0 ^ (d - i)` to reach degree `d`
      have hG'_hom : ((varX K) ^ (d - i) * G).IsHomogeneous d := by
        have h1 : ((varX K) ^ (d - i)).IsHomogeneous (d - i) := isHomogeneous_X_pow 0 (d - i)
        simpa [Nat.sub_add_cancel (by omega : i ≤ d)] using h1.mul hGh
      have hG'_pair : ∀ v : Ternary K, v.IsHomogeneous (2 * d - d) →
          lam f (v * ((varX K) ^ (d - i) * G)) = 0 := by
        intro v hv
        have hvu : (v * (varX K) ^ (d - i)).IsHomogeneous (2 * d - i) := by
          have h1 : ((varX K) ^ (d - i)).IsHomogeneous (d - i) := isHomogeneous_X_pow 0 (d - i)
          have heq : (2 * d - d) + (d - i) = 2 * d - i := by omega
          simpa [heq] using hv.mul h1
        rw [← mul_assoc]
        exact hpair _ hvu
      -- Apply the `d ≤ d` case to `X 0 ^ (d - i) * G`
      have hG'_mem : (varX K) ^ (d - i) * G ∈ apolarIdeal f := by
        rw [mem_apolarIdeal_iff]
        set h := applyOperator ((varX K) ^ (d - i) * G) f
        have hh : h.IsHomogeneous (2 * d - d) := (applyOperator_isHomogeneous hG'_hom hf).1 (by omega)
        ext e
        rw [MvPolynomial.coeff_zero]
        by_cases he : e ∈ h.support
        · have hdeg : e 0 + e 1 + e 2 = 2 * d - d := (isHomogeneous_iff_fin3 h (2 * d - d)).mp hh e he
          have hmon_hom : (MvPolynomial.monomial e (1 : K)).IsHomogeneous (2 * d - d) := by
            apply MvPolynomial.isHomogeneous_monomial
            rwa [fin3_degree]
          have h0 := hG'_pair (MvPolynomial.monomial e (1 : K)) hmon_hom
          change (applyOperator (MvPolynomial.monomial e (1 : K) * ((varX K) ^ (d - i) * G)) f).coeff 0 = 0 at h0
          rw [applyOperator_mul_eq, coeff_zero_applyOperator_monomial] at h0
          have hf0 : ((e 0).factorial : K) ≠ 0 := factorial_ne_zero_of_le_d hcomp (by omega)
          have hf1 : ((e 1).factorial : K) ≠ 0 := factorial_ne_zero_of_le_d hcomp (by omega)
          have hf2 : ((e 2).factorial : K) ≠ 0 := factorial_ne_zero_of_le_d hcomp (by omega)
          have hprod_ne : (((e 0).factorial : K) * ((e 1).factorial : K) * ((e 2).factorial : K)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero hf0 hf1) hf2
          exact (mul_eq_zero.mp h0).resolve_left hprod_ne
        · exact MvPolynomial.notMem_support_iff.mp he
      have hG'_zero : (varX K) ^ (d - i) * G = 0 :=
        ideal_eq_zero_of_le_d hcomp le_rfl hG'_hom hG'_mem
      have hG_zero : G = 0 := by
        have hne : (varX K) ^ (d - i) ≠ 0 := pow_ne_zero _ (MvPolynomial.X_ne_zero 0)
        exact (mul_eq_zero.mp hG'_zero).resolve_left hne
      rw [hG_zero]
      exact (apolarIdeal f).zero_mem

/-- Exact Gorenstein duality: any `K`-linear functional on `S_i` vanishing on `I ∩ S_i` is
represented by multiplication with some `u ∈ S_{2d - i}` composed with `lam f`. -/
lemma dual_rep_of_vanishes_on_ideal {d : ℕ} {f : Ternary K}
    (hf : f.IsHomogeneous (2 * d))
    (hcomp : ∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
      min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i))))
    {i : ℕ} (hi : i ≤ 2 * d)
    (ψ : HSub K i →ₗ[K] K)
    (hψ : ∀ G : HSub K i, G.1 ∈ apolarIdeal f → ψ G = 0) :
    ∃ u : Ternary K, u.IsHomogeneous (2 * d - i) ∧
      ∀ G : HSub K i, ψ G = lam f (u * G.1) := by
  haveI := finiteDimensional_HSub K i
  haveI := finiteDimensional_HSub K (2 * d - i)
  let pairMap : HSub K (2 * d - i) →ₗ[K] (HSub K i →ₗ[K] K) :=
    { toFun := fun u =>
        { toFun := fun G => lam f (u.1 * G.1)
          map_add' := fun a b => by simp [mul_add]
          map_smul' := fun c a => by simp [mul_smul_comm] }
      map_add' := fun u v => by ext G; simp [add_mul]
      map_smul' := fun c u => by ext G; simp [smul_mul_assoc] }
  let annSub : Submodule K (HSub K i →ₗ[K] K) :=
    { carrier := {φ | ∀ G ∈ idealPiece (apolarIdeal f) i, φ G = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb G hG => by simp [ha G hG, hb G hG]
      smul_mem' := fun c {a} ha G hG => by simp [ha G hG] }
  have hle : LinearMap.range pairMap ≤ annSub := by
    rintro _ ⟨u, rfl⟩ G hG
    exact lam_eq_zero_of_mem_ideal ((apolarIdeal f).mul_mem_left u.1 hG)
  have hker_eq : LinearMap.ker pairMap = idealPiece (apolarIdeal f) (2 * d - i) := by
    ext ⟨u, hu⟩
    simp only [LinearMap.mem_ker, idealPiece, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.restrictScalars_mem]
    have huh : u.IsHomogeneous (2 * d - i) := mem_HSub.mp hu
    rw [mem_apolarIdeal_iff_lam_pairing hf hcomp (by omega : 2 * d - i ≤ 2 * d) huh]
    have hsub_eq : 2 * d - (2 * d - i) = i := by omega
    rw [hsub_eq]
    constructor
    · intro h0 v hv
      have h1 := LinearMap.congr_fun h0 ⟨v, mem_HSub.mpr hv⟩
      simpa [pairMap, mul_comm] using h1
    · intro h0
      ext ⟨v, hv⟩
      have hvh : v.IsHomogeneous i := mem_HSub.mp hv
      simpa [pairMap, mul_comm] using h0 v hvh
  have hrk_range : Module.finrank K (LinearMap.range pairMap) =
      Module.finrank K (quotientPiece (apolarIdeal f) (2 * d - i)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker pairMap
    have h2 := finrank_quotientPiece_add_idealPiece (apolarIdeal f) (2 * d - i)
    rw [hker_eq] at h1
    omega
  -- Compute finrank of annSub via linear equivalence with Dual of `(HSub K i ⧸ idealPiece I i)`
  let qEquiv : (HSub K i ⧸ idealPiece (apolarIdeal f) i →ₗ[K] K) ≃ₗ[K] annSub :=
    { toFun := fun φ => ⟨φ.comp (idealPiece (apolarIdeal f) i).mkQ, fun G hG => by
        simp [(Submodule.Quotient.mk_eq_zero _).mpr hG]⟩
      invFun := fun φ => (idealPiece (apolarIdeal f) i).liftQ φ.1 (fun G hG => φ.2 G hG)
      left_inv := fun φ => LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl
      right_inv := fun φ => by apply Subtype.ext; ext G; rfl
      map_add' := fun a b => by apply Subtype.ext; ext G; rfl
      map_smul' := fun c a => by apply Subtype.ext; ext G; rfl }
  have hrk_ann : Module.finrank K annSub = Module.finrank K (quotientPiece (apolarIdeal f) i) := by
    rw [← qEquiv.finrank_eq, Subspace.dual_finrank_eq]
    have hq := Submodule.finrank_quotient_add_finrank (idealPiece (apolarIdeal f) i)
    have h2 := finrank_quotientPiece_add_idealPiece (apolarIdeal f) i
    omega
  have hrk_eq : Module.finrank K (LinearMap.range pairMap) = Module.finrank K annSub := by
    rw [hrk_range, hrk_ann, hcomp (2 * d - i) (by omega), hcomp i hi]
    have hsub_eq : 2 * d - (2 * d - i) = i := by omega
    rw [hsub_eq, min_comm]
  have heq : LinearMap.range pairMap = annSub :=
    Submodule.eq_of_le_of_finrank_eq hle hrk_eq
  have hmem : ψ ∈ LinearMap.range pairMap := by
    rw [heq]
    exact fun G hG => hψ G hG
  rcases hmem with ⟨⟨u, hu⟩, hpu⟩
  refine ⟨u, mem_HSub.mp hu, fun G => ?_⟩
  exact (LinearMap.congr_fun hpu G).symm

end FiniteDimAndDuality

section KoszulComplex

variable {K : Type*} [Field K]

/-- Quotient of `p` by `X idx` (shifting exponents with `e idx ≥ 1` down by 1). -/
private noncomputable def divVar (idx : Fin 3) (p : Ternary K) : Ternary K :=
  ∑ e ∈ p.support.filter (fun e => 1 ≤ e idx),
    MvPolynomial.monomial (e - Finsupp.single idx 1) (p.coeff e)

/-- Remainder of `p` modulo `X idx` (keeping monomials with `e idx = 0`). -/
private noncomputable def remVar (idx : Fin 3) (p : Ternary K) : Ternary K :=
  ∑ e ∈ p.support.filter (fun e => e idx = 0),
    MvPolynomial.monomial e (p.coeff e)

lemma eq_remVar_add_X_mul_divVar (idx : Fin 3) (p : Ternary K) :
    p = remVar idx p + MvPolynomial.X idx * divVar idx p := by
  classical
  unfold remVar divVar
  rw [Finset.mul_sum]
  have hmul : ∀ e ∈ p.support.filter (fun e => 1 ≤ e idx),
      MvPolynomial.X idx * MvPolynomial.monomial (e - Finsupp.single idx 1) (p.coeff e) =
        MvPolynomial.monomial e (p.coeff e) := by
    intro e he
    have h1 : 1 ≤ e idx := (Finset.mem_filter.mp he).2
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    apply congrArg (fun s => MvPolynomial.monomial s (p.coeff e))
    ext j
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with hj
    · subst hj; omega
    · omega
  rw [Finset.sum_congr rfl hmul]
  have hpart : p.support =
      p.support.filter (fun e => e idx = 0) ∪ p.support.filter (fun e => 1 ≤ e idx) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he; exact if h : e idx = 0 then Or.inl ⟨he, h⟩ else Or.inr ⟨he, by omega⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj : Disjoint (p.support.filter (fun e => e idx = 0))
      (p.support.filter (fun e => 1 ≤ e idx)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.sum_union hdisj, ← hpart]
  exact MvPolynomial.as_sum p

lemma coeff_remVar (idx : Fin 3) (p : Ternary K) (e : Fin 3 →₀ ℕ) :
    (remVar idx p).coeff e = if e idx = 0 then p.coeff e else 0 := by
  classical
  unfold remVar
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : e ∈ p.support.filter (fun e => e idx = 0)
  · have he0 : e idx = 0 := (Finset.mem_filter.mp hmem).2
    rw [Finset.sum_eq_single e]
    · simp [he0]
    · intro b _ hbe; simp [MvPolynomial.coeff_monomial, hbe]
    · intro hne; exact absurd hmem hne
  · rw [Finset.sum_eq_zero]
    · split_ifs with he0
      · have hns : e ∉ p.support := fun hs => hmem (Finset.mem_filter.mpr ⟨hs, he0⟩)
        exact (MvPolynomial.notMem_support_iff.mp hns).symm
      · rfl
    · intro b hb
      have hbe : b ≠ e := fun h => hmem (h ▸ hb)
      simp [MvPolynomial.coeff_monomial, hbe]

lemma coeff_X_mul_eq_zero_of_zero (idx : Fin 3) (p : Ternary K) (e : Fin 3 →₀ ℕ)
    (he : e idx = 0) : (MvPolynomial.X idx * p).coeff e = 0 := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have hidx := congrArg (fun f => f idx) h
    simp [he] at hidx
  · rfl

lemma coeff_X_pow_mul_eq_zero_of_lt (idx : Fin 3) (k : ℕ) (p : Ternary K) (e : Fin 3 →₀ ℕ)
    (he : e idx < k) : (MvPolynomial.X idx ^ k * p).coeff e = 0 := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have hidx := congrArg (fun f => f idx) h
    simp at hidx
    omega
  · rfl

lemma coeff_X_mul_add_single (idx : Fin 3) (p : Ternary K) (e : Fin 3 →₀ ℕ) :
    (MvPolynomial.X idx * p).coeff (e + Finsupp.single idx 1) = p.coeff e := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial,
        add_comm (Finsupp.single idx 1) e, if_pos rfl]
    · intro b _ hbe
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
      split_ifs with h
      · exfalso
        apply hbe
        have h' : b + Finsupp.single idx 1 = e + Finsupp.single idx 1 := by
          simpa [add_comm] using h
        exact add_right_cancel h'
      · rfl
    · intro hne; exact absurd he hne
  · rw [MvPolynomial.notMem_support_iff.mp he]
    apply Finset.sum_eq_zero
    intro b hb
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have h' : b + Finsupp.single idx 1 = e + Finsupp.single idx 1 := by
        simpa [add_comm] using h
      exact he (add_right_cancel h' ▸ hb)
    · rfl

lemma remVar_isHomogeneous (idx : Fin 3) {p : Ternary K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (remVar idx p).IsHomogeneous n := by
  unfold remVar
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  have hes : e ∈ p.support := (Finset.mem_filter.mp he).1
  apply MvPolynomial.isHomogeneous_monomial
  rw [fin3_degree]
  exact (isHomogeneous_iff_fin3 p n).mp hp e hes

lemma divVar_isHomogeneous (idx : Fin 3) {p : Ternary K} {n : ℕ} (hp : p.IsHomogeneous (n + 1)) :
    (divVar idx p).IsHomogeneous n := by
  unfold divVar
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  have hes : e ∈ p.support := (Finset.mem_filter.mp he).1
  have h1 : 1 ≤ e idx := (Finset.mem_filter.mp he).2
  have hdeg : e 0 + e 1 + e 2 = n + 1 := (isHomogeneous_iff_fin3 p (n + 1)).mp hp e hes
  apply MvPolynomial.isHomogeneous_monomial
  rw [fin3_degree]
  fin_cases idx <;> (simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply,
    Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
    tsub_zero] at h1 ⊢; omega)

lemma decomp_homog_succ {p : Ternary K} {n : ℕ} (hp : p.IsHomogeneous (n + 1)) :
    ∃ a b c : Ternary K, a.IsHomogeneous n ∧ b.IsHomogeneous n ∧ c.IsHomogeneous n ∧
      p = varX K * a + varY K * b + varZ K * c := by
  let p0 := remVar 0 p
  let p1 := remVar 1 p0
  let p2 := remVar 2 p1
  have hp0 : p0.IsHomogeneous (n + 1) := remVar_isHomogeneous 0 hp
  have hp1 : p1.IsHomogeneous (n + 1) := remVar_isHomogeneous 1 hp0
  have hp2 : p2.IsHomogeneous (n + 1) := remVar_isHomogeneous 2 hp1
  have hp2_zero : p2 = 0 := by
    ext e
    rw [MvPolynomial.coeff_zero]
    by_cases he : e ∈ p2.support
    · exfalso
      have hdeg : e 0 + e 1 + e 2 = n + 1 := (isHomogeneous_iff_fin3 p2 (n + 1)).mp hp2 e he
      have hc : p2.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      have h2 : e 2 = 0 := by
        by_contra hne
        apply hc
        simp [p2, coeff_remVar, hne]
      have h1 : e 1 = 0 := by
        by_contra hne
        apply hc
        simp [p2, p1, coeff_remVar, h2, hne]
      have h0 : e 0 = 0 := by
        by_contra hne
        apply hc
        simp [p2, p1, p0, coeff_remVar, h2, h1, hne]
      omega
    · exact MvPolynomial.notMem_support_iff.mp he
  refine ⟨divVar 0 p, divVar 1 p0, divVar 2 p1,
    divVar_isHomogeneous 0 hp, divVar_isHomogeneous 1 hp0, divVar_isHomogeneous 2 hp1, ?_⟩
  have h0 := eq_remVar_add_X_mul_divVar 0 p
  have h1 := eq_remVar_add_X_mul_divVar 1 p0
  have h2 := eq_remVar_add_X_mul_divVar 2 p1
  change p = p0 + varX K * divVar 0 p at h0
  change p0 = p1 + varY K * divVar 1 p0 at h1
  change p1 = p2 + varZ K * divVar 2 p1 at h2
  rw [hp2_zero, zero_add] at h2
  rw [h2] at h1
  rw [h1] at h0
  conv_lhs => rw [h0]
  ring

/-- Degree-0 exactness of Koszul `∂₁`: `x a + y b + z c = 0` with deg 0 implies `a = b = c = 0`. -/
lemma koszul_S_exact1_zero {a b c : Ternary K}
    (ha : a.IsHomogeneous 0) (hb : b.IsHomogeneous 0) (hc : c.IsHomogeneous 0)
    (h0 : varX K * a + varY K * b + varZ K * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha0 : a = MvPolynomial.C (a.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr ha)
  have hb0 : b = MvPolynomial.C (b.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hb)
  have hc0 : c = MvPolynomial.C (c.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hc)
  have hca : a.coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff (Finsupp.single 0 1)) h0
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at h
    have hx : (varX K * a).coeff (0 + Finsupp.single 0 1) = a.coeff 0 := coeff_X_mul_add_single 0 a 0
    rw [zero_add] at hx
    have hy : (varY K * b).coeff (Finsupp.single 0 1) = 0 :=
      coeff_X_mul_eq_zero_of_zero 1 b _ (by simp)
    have hz : (varZ K * c).coeff (Finsupp.single 0 1) = 0 :=
      coeff_X_mul_eq_zero_of_zero 2 c _ (by simp)
    rw [hx, hy, hz] at h
    simpa using h
  have hcb : b.coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff (Finsupp.single 1 1)) h0
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at h
    have hx : (varX K * a).coeff (Finsupp.single 1 1) = 0 :=
      coeff_X_mul_eq_zero_of_zero 0 a _ (by simp)
    have hy : (varY K * b).coeff (0 + Finsupp.single 1 1) = b.coeff 0 := coeff_X_mul_add_single 1 b 0
    rw [zero_add] at hy
    have hz : (varZ K * c).coeff (Finsupp.single 1 1) = 0 :=
      coeff_X_mul_eq_zero_of_zero 2 c _ (by simp)
    rw [hx, hy, hz] at h
    simpa using h
  have hcc : c.coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff (Finsupp.single 2 1)) h0
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at h
    have hx : (varX K * a).coeff (Finsupp.single 2 1) = 0 :=
      coeff_X_mul_eq_zero_of_zero 0 a _ (by simp)
    have hy : (varY K * b).coeff (Finsupp.single 2 1) = 0 :=
      coeff_X_mul_eq_zero_of_zero 1 b _ (by simp)
    have hz : (varZ K * c).coeff (0 + Finsupp.single 2 1) = c.coeff 0 := coeff_X_mul_add_single 2 c 0
    rw [zero_add] at hz
    rw [hx, hy, hz] at h
    simpa using h
  exact ⟨by rw [ha0, hca, map_zero], by rw [hb0, hcb, map_zero], by rw [hc0, hcc, map_zero]⟩

/-- Exactness of Koszul `∂₁` on `S` in degree `m + 1`. -/
lemma koszul_S_exact1_succ {m : ℕ} {a b c : Ternary K}
    (ha : a.IsHomogeneous (m + 1)) (hb : b.IsHomogeneous (m + 1)) (hc : c.IsHomogeneous (m + 1))
    (h0 : varX K * a + varY K * b + varZ K * c = 0) :
    ∃ u v w : Ternary K, u.IsHomogeneous m ∧ v.IsHomogeneous m ∧ w.IsHomogeneous m ∧
      a = varY K * w - varZ K * v ∧ b = varZ K * u - varX K * w ∧ c = varX K * v - varY K * u := by
  let b₀ := remVar 0 b
  let w := -divVar 0 b
  let c₀ := remVar 0 c
  let v := divVar 0 c
  have hb_eq : b = b₀ - varX K * w := by
    have hsplit := eq_remVar_add_X_mul_divVar 0 b
    change b = b₀ + varX K * divVar 0 b at hsplit
    conv_lhs => rw [hsplit]
    dsimp [w]
    ring
  have hc_eq : c = c₀ + varX K * v := eq_remVar_add_X_mul_divVar 0 c
  have hyz : varY K * b₀ + varZ K * c₀ = 0 := by
    ext e
    rw [MvPolynomial.coeff_zero]
    by_cases he0 : e 0 = 0
    · have h := congrArg (fun p => p.coeff e) h0
      rw [hb_eq, hc_eq] at h
      have hre : varX K * a + varY K * (b₀ - varX K * w) + varZ K * (c₀ + varX K * v) =
          varX K * (a - varY K * w + varZ K * v) + (varY K * b₀ + varZ K * c₀) := by ring
      rw [hre, MvPolynomial.coeff_add, coeff_X_mul_eq_zero_of_zero 0 _ e he0, zero_add,
        MvPolynomial.coeff_zero] at h
      exact h
    · have h1 : (varY K * b₀).coeff e = 0 := by
        conv_lhs => rw [MvPolynomial.as_sum b₀]
        rw [Finset.mul_sum, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro d hd
        rw [varY, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
        split_ifs with h
        · exfalso
          have hd0 : d 0 = 0 := by
            by_contra hdne
            have : b₀.coeff d = 0 := by simp [b₀, coeff_remVar, hdne]
            exact MvPolynomial.mem_support_iff.mp hd this
          have h0' := congrArg (fun f => f 0) h
          simp [hd0] at h0'
          exact he0 h0'.symm
        · rfl
      have h2 : (varZ K * c₀).coeff e = 0 := by
        conv_lhs => rw [MvPolynomial.as_sum c₀]
        rw [Finset.mul_sum, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro d hd
        rw [varZ, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
        split_ifs with h
        · exfalso
          have hd0 : d 0 = 0 := by
            by_contra hdne
            have : c₀.coeff d = 0 := by simp [c₀, coeff_remVar, hdne]
            exact MvPolynomial.mem_support_iff.mp hd this
          have h0' := congrArg (fun f => f 0) h
          simp [hd0] at h0'
          exact he0 h0'.symm
        · rfl
      rw [MvPolynomial.coeff_add, h1, h2, add_zero]
  have hb0_rem : remVar 2 b₀ = 0 := by
    ext e
    rw [coeff_remVar, MvPolynomial.coeff_zero]
    split_ifs with he2
    · have h := congrArg (fun p => p.coeff (e + Finsupp.single 1 1)) hyz
      rw [MvPolynomial.coeff_add, coeff_X_mul_add_single 1 b₀ e,
        coeff_X_mul_eq_zero_of_zero 2 c₀ _ (by simp [he2]), add_zero, MvPolynomial.coeff_zero] at h
      exact h
    · rfl
  let u := divVar 2 b₀
  have hb0_eq : b₀ = varZ K * u := by
    have := eq_remVar_add_X_mul_divVar 2 b₀
    rw [hb0_rem, zero_add] at this
    exact this
  have hc0_eq : c₀ = -(varY K * u) := by
    have h : varZ K * c₀ = varZ K * (-(varY K * u)) := by
      rw [hb0_eq] at hyz
      linear_combination hyz
    exact mul_left_cancel₀ (MvPolynomial.X_ne_zero 2) h
  have ha_eq : a = varY K * w - varZ K * v := by
    have h : varX K * a = varX K * (varY K * w - varZ K * v) := by
      rw [hb_eq, hc_eq, hb0_eq, hc0_eq] at h0
      linear_combination h0
    exact mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) h
  have hu_hom : u.IsHomogeneous m := divVar_isHomogeneous 2 (remVar_isHomogeneous 0 hb)
  have hv_hom : v.IsHomogeneous m := divVar_isHomogeneous 0 hc
  have hw_hom : w.IsHomogeneous m := (divVar_isHomogeneous 0 hb).neg
  refine ⟨u, v, w, hu_hom, hv_hom, hw_hom, ha_eq, ?_, ?_⟩
  · rw [hb_eq, hb0_eq]
  · rw [hc_eq, hc0_eq]; ring

/-- Degree-0 exactness of Koszul `∂₂`: `y w = z v`, `z u = x w`, `x v = y u` in deg 0 implies `0`. -/
lemma koszul_S_exact2_zero {u v w : Ternary K}
    (hu : u.IsHomogeneous 0) (hv : v.IsHomogeneous 0) (hw : w.IsHomogeneous 0)
    (h1 : varY K * w - varZ K * v = 0) (h2 : varZ K * u - varX K * w = 0)
    (h3 : varX K * v - varY K * u = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have hu0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hu)
  have hv0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hv)
  have hw0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hw)
  have hcu : u.coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff (Finsupp.single 1 1)) h3
    rw [MvPolynomial.coeff_sub, coeff_X_mul_eq_zero_of_zero 0 v _ (by simp),
      MvPolynomial.coeff_zero] at h
    have hy := coeff_X_mul_add_single 1 u 0
    rw [zero_add] at hy
    rw [hy] at h
    simpa using h
  have hcv : v.coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff (Finsupp.single 0 1)) h3
    rw [MvPolynomial.coeff_sub, coeff_X_mul_eq_zero_of_zero 1 u _ (by simp),
      MvPolynomial.coeff_zero] at h
    have hx := coeff_X_mul_add_single 0 v 0
    rw [zero_add] at hx
    rw [hx] at h
    simpa using h
  have hcw : w.coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff (Finsupp.single 1 1)) h1
    rw [MvPolynomial.coeff_sub, coeff_X_mul_eq_zero_of_zero 2 v _ (by simp),
      MvPolynomial.coeff_zero] at h
    have hy := coeff_X_mul_add_single 1 w 0
    rw [zero_add] at hy
    rw [hy] at h
    simpa using h
  exact ⟨by rw [hu0, hcu, map_zero], by rw [hv0, hcv, map_zero], by rw [hw0, hcw, map_zero]⟩

/-- Exactness of Koszul `∂₂` on `S` in degree `m + 1`. -/
lemma koszul_S_exact2_succ {m : ℕ} {u v w : Ternary K}
    (hu : u.IsHomogeneous (m + 1)) (hv : v.IsHomogeneous (m + 1)) (hw : w.IsHomogeneous (m + 1))
    (_h1 : varY K * w - varZ K * v = 0) (h2 : varZ K * u - varX K * w = 0)
    (h3 : varX K * v - varY K * u = 0) :
    ∃ q : Ternary K, q.IsHomogeneous m ∧ u = varX K * q ∧ v = varY K * q ∧ w = varZ K * q := by
  have hu_rem : remVar 0 u = 0 := by
    ext e
    rw [coeff_remVar, MvPolynomial.coeff_zero]
    split_ifs with he0
    · have h := congrArg (fun p => p.coeff (e + Finsupp.single 1 1)) h3
      rw [MvPolynomial.coeff_sub, coeff_X_mul_eq_zero_of_zero 0 v _ (by simp [he0]),
        coeff_X_mul_add_single 1 u e, MvPolynomial.coeff_zero] at h
      simpa using h
    · rfl
  let q := divVar 0 u
  have hu_eq : u = varX K * q := by
    have := eq_remVar_add_X_mul_divVar 0 u
    rw [hu_rem, zero_add] at this
    exact this
  have hv_eq : v = varY K * q := by
    have h : varX K * v = varX K * (varY K * q) := by
      rw [hu_eq] at h3
      linear_combination h3
    exact mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) h
  have hw_eq : w = varZ K * q := by
    have h : varX K * w = varX K * (varZ K * q) := by
      rw [hu_eq] at h2
      linear_combination -h2
    exact mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) h
  exact ⟨q, divVar_isHomogeneous 0 hu, hu_eq, hv_eq, hw_eq⟩

/-- Vanishing of `H₁(K(x,y,z); S/I)_j` for all `j ≥ d + 2`. -/
lemma koszul_modI_exact1 {d j : ℕ} {f : Ternary K}
    (hf : f.IsHomogeneous (2 * d))
    (hcomp : ∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
      min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i))))
    (hj : d + 2 ≤ j) {a b c : Ternary K}
    (ha : a.IsHomogeneous (j - 1)) (hb : b.IsHomogeneous (j - 1)) (hc : c.IsHomogeneous (j - 1))
    (hmem : varX K * a + varY K * b + varZ K * c ∈ apolarIdeal f) :
    ∃ u v w : Ternary K, u.IsHomogeneous (j - 2) ∧ v.IsHomogeneous (j - 2) ∧ w.IsHomogeneous (j - 2) ∧
      a - (varY K * w - varZ K * v) ∈ apolarIdeal f ∧
      b - (varZ K * u - varX K * w) ∈ apolarIdeal f ∧
      c - (varX K * v - varY K * u) ∈ apolarIdeal f := by
  by_cases hbig : 2 * d < j - 1
  · refine ⟨0, 0, 0, MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.isHomogeneous_zero _ _ _,
      MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
    · simp only [mul_zero, sub_zero]
      rw [mem_apolarIdeal_iff]; exact (applyOperator_isHomogeneous ha hf).2 hbig
    · simp only [mul_zero, sub_zero]
      rw [mem_apolarIdeal_iff]; exact (applyOperator_isHomogeneous hb hf).2 hbig
    · simp only [mul_zero, sub_zero]
      rw [mem_apolarIdeal_iff]; exact (applyOperator_isHomogeneous hc hf).2 hbig
  · have hjle : j - 1 ≤ 2 * d := by omega
    have hdeg_eq : (j - 2) + 1 = j - 1 := by omega
    let d2 : Triple K (j - 2) →ₗ[K] Triple K (j - 1) :=
      { toFun := fun ⟨u, v, w⟩ =>
          (⟨varY K * w.1 - varZ K * v.1, by
              rw [mem_HSub, ← hdeg_eq]
              have h1 := ((MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul
                (mem_HSub.mp w.2))
              have h2 := ((MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul
                (mem_HSub.mp v.2))
              rw [add_comm] at h1 h2
              exact h1.sub h2⟩,
           ⟨varZ K * u.1 - varX K * w.1, by
              rw [mem_HSub, ← hdeg_eq]
              have h1 := ((MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul
                (mem_HSub.mp u.2))
              have h2 := ((MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul
                (mem_HSub.mp w.2))
              rw [add_comm] at h1 h2
              exact h1.sub h2⟩,
           ⟨varX K * v.1 - varY K * u.1, by
              rw [mem_HSub, ← hdeg_eq]
              have h1 := ((MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul
                (mem_HSub.mp v.2))
              have h2 := ((MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul
                (mem_HSub.mp u.2))
              rw [add_comm] at h1 h2
              exact h1.sub h2⟩)
        map_add' := fun x y => by
          apply Prod.ext
          · apply Subtype.ext; simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; ring
          · apply Prod.ext <;> (apply Subtype.ext; simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; ring)
        map_smul' := fun r x => by
          apply Prod.ext
          · apply Subtype.ext; simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, smul_sub, mul_smul_comm, RingHom.id_apply]
          · apply Prod.ext <;> (apply Subtype.ext; simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, smul_sub, mul_smul_comm, RingHom.id_apply]) }
    let I3 : Submodule K (Triple K (j - 1)) :=
      { carrier := {x | x.1.1 ∈ apolarIdeal f ∧ x.2.1.1 ∈ apolarIdeal f ∧ x.2.2.1 ∈ apolarIdeal f}
        zero_mem' := ⟨(apolarIdeal f).zero_mem, (apolarIdeal f).zero_mem, (apolarIdeal f).zero_mem⟩
        add_mem' := fun hx hy =>
          ⟨(apolarIdeal f).add_mem hx.1 hy.1, (apolarIdeal f).add_mem hx.2.1 hy.2.1,
            (apolarIdeal f).add_mem hx.2.2 hy.2.2⟩
        smul_mem' := fun r _ hx =>
          ⟨by
              show (r • _ : Ternary K) ∈ apolarIdeal f
              rw [MvPolynomial.smul_eq_C_mul]
              exact (apolarIdeal f).mul_mem_left (MvPolynomial.C r) hx.1,
           by
              show (r • _ : Ternary K) ∈ apolarIdeal f
              rw [MvPolynomial.smul_eq_C_mul]
              exact (apolarIdeal f).mul_mem_left (MvPolynomial.C r) hx.2.1,
           by
              show (r • _ : Ternary K) ∈ apolarIdeal f
              rw [MvPolynomial.smul_eq_C_mul]
              exact (apolarIdeal f).mul_mem_left (MvPolynomial.C r) hx.2.2⟩ }
    let W : Submodule K (Triple K (j - 1)) := LinearMap.range d2 ⊔ I3
    let target : Triple K (j - 1) := (⟨a, mem_HSub.mpr ha⟩,
      ⟨b, mem_HSub.mpr hb⟩,
      ⟨c, mem_HSub.mpr hc⟩)
    have htarget : target ∈ W := by
      by_contra hnot
      obtain ⟨ψ, hψW, hψne⟩ := exists_functional_separating W hnot
      let ψ1 : HSub K (j - 1) →ₗ[K] K :=
        { toFun := fun x => ψ (x, 0, 0)
          map_add' := fun x y => by rw [← map_add]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
          map_smul' := fun r x => by rw [← map_smul]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)) }
      let ψ2 : HSub K (j - 1) →ₗ[K] K :=
        { toFun := fun x => ψ (0, x, 0)
          map_add' := fun x y => by rw [← map_add]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
          map_smul' := fun r x => by rw [← map_smul]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)) }
      let ψ3 : HSub K (j - 1) →ₗ[K] K :=
        { toFun := fun x => ψ (0, 0, x)
          map_add' := fun x y => by rw [← map_add]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
          map_smul' := fun r x => by rw [← map_smul]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)) }
      have hψ1 : ∀ G : HSub K (j - 1), G.1 ∈ apolarIdeal f → ψ1 G = 0 := fun G hG =>
        hψW (G, 0, 0) (Submodule.mem_sup_right ⟨hG, (apolarIdeal f).zero_mem, (apolarIdeal f).zero_mem⟩)
      have hψ2 : ∀ G : HSub K (j - 1), G.1 ∈ apolarIdeal f → ψ2 G = 0 := fun G hG =>
        hψW (0, G, 0) (Submodule.mem_sup_right ⟨(apolarIdeal f).zero_mem, hG, (apolarIdeal f).zero_mem⟩)
      have hψ3 : ∀ G : HSub K (j - 1), G.1 ∈ apolarIdeal f → ψ3 G = 0 := fun G hG =>
        hψW (0, 0, G) (Submodule.mem_sup_right ⟨(apolarIdeal f).zero_mem, (apolarIdeal f).zero_mem, hG⟩)
      obtain ⟨p, hp_hom, hp_eq⟩ := dual_rep_of_vanishes_on_ideal hf hcomp hjle ψ1 hψ1
      obtain ⟨q, hq_hom, hq_eq⟩ := dual_rep_of_vanishes_on_ideal hf hcomp hjle ψ2 hψ2
      obtain ⟨r, hr_hom, hr_eq⟩ := dual_rep_of_vanishes_on_ideal hf hcomp hjle ψ3 hψ3
      have hψ_split : ∀ x : Triple K (j - 1), ψ x = lam f (p * x.1.1 + q * x.2.1.1 + r * x.2.2.1) := by
        intro x
        have hx : x = (x.1, 0, 0) + (0, x.2.1, 0) + (0, 0, x.2.2) := by
          apply Prod.ext; · simp
          · apply Prod.ext <;> simp
        conv_lhs => rw [hx]
        rw [map_add, map_add]
        change ψ1 x.1 + ψ2 x.2.1 + ψ3 x.2.2 = _
        rw [hp_eq, hq_eq, hr_eq, map_add, map_add]
      have hvan_u : ∀ u : HSub K (j - 2), lam f ((varZ K * q - varY K * r) * u.1) = 0 := by
        intro u
        have h0 := hψW (d2 (u, 0, 0)) (Submodule.mem_sup_left ⟨(u, 0, 0), rfl⟩)
        rw [hψ_split] at h0
        have heq : p * (varY K * 0 - varZ K * 0) + q * (varZ K * u.1 - varX K * 0) +
            r * (varX K * 0 - varY K * u.1) = (varZ K * q - varY K * r) * u.1 := by ring
        simp only [d2, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero] at h0
        rwa [heq] at h0
      have hvan_v : ∀ v : HSub K (j - 2), lam f ((varX K * r - varZ K * p) * v.1) = 0 := by
        intro v
        have h0 := hψW (d2 (0, v, 0)) (Submodule.mem_sup_left ⟨(0, v, 0), rfl⟩)
        rw [hψ_split] at h0
        have heq : p * (varY K * 0 - varZ K * v.1) + q * (varZ K * 0 - varX K * 0) +
            r * (varX K * v.1 - varY K * 0) = (varX K * r - varZ K * p) * v.1 := by ring
        simp only [d2, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero] at h0
        rwa [heq] at h0
      have hvan_w : ∀ w : HSub K (j - 2), lam f ((varY K * p - varX K * q) * w.1) = 0 := by
        intro w
        have h0 := hψW (d2 (0, 0, w)) (Submodule.mem_sup_left ⟨(0, 0, w), rfl⟩)
        rw [hψ_split] at h0
        have heq : p * (varY K * w.1 - varZ K * 0) + q * (varZ K * 0 - varX K * w.1) +
            r * (varX K * 0 - varY K * 0) = (varY K * p - varX K * q) * w.1 := by ring
        simp only [d2, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero] at h0
        rwa [heq] at h0
      have hdeg1 : (2 * d - (j - 1)) + 1 = 2 * d + 2 - j := by omega
      have hdeg2 : 2 * d - (2 * d + 2 - j) = j - 2 := by omega
      have h1_hom : (varZ K * q - varY K * r).IsHomogeneous (2 * d + 2 - j) := by
        rw [← hdeg1]
        have ha1 := (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul hq_hom
        have ha2 := (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul hr_hom
        rw [add_comm] at ha1 ha2
        exact ha1.sub ha2
      have h2_hom : (varX K * r - varZ K * p).IsHomogeneous (2 * d + 2 - j) := by
        rw [← hdeg1]
        have ha1 := (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul hr_hom
        have ha2 := (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul hp_hom
        rw [add_comm] at ha1 ha2
        exact ha1.sub ha2
      have h3_hom : (varY K * p - varX K * q).IsHomogeneous (2 * d + 2 - j) := by
        rw [← hdeg1]
        have ha1 := (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul hp_hom
        have ha2 := (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul hq_hom
        rw [add_comm] at ha1 ha2
        exact ha1.sub ha2
      have h1_I : varZ K * q - varY K * r ∈ apolarIdeal f := by
        rw [mem_apolarIdeal_iff_lam_pairing hf hcomp (by omega) h1_hom, hdeg2]
        intro u hu
        rw [mul_comm]
        exact hvan_u ⟨u, mem_HSub.mpr hu⟩
      have h2_I : varX K * r - varZ K * p ∈ apolarIdeal f := by
        rw [mem_apolarIdeal_iff_lam_pairing hf hcomp (by omega) h2_hom, hdeg2]
        intro v hv
        rw [mul_comm]
        exact hvan_v ⟨v, mem_HSub.mpr hv⟩
      have h3_I : varY K * p - varX K * q ∈ apolarIdeal f := by
        rw [mem_apolarIdeal_iff_lam_pairing hf hcomp (by omega) h3_hom, hdeg2]
        intro w hw
        rw [mul_comm]
        exact hvan_w ⟨w, mem_HSub.mpr hw⟩
      have h1_0 : varZ K * q - varY K * r = 0 := ideal_eq_zero_of_le_d hcomp (by omega) h1_hom h1_I
      have h2_0 : varX K * r - varZ K * p = 0 := ideal_eq_zero_of_le_d hcomp (by omega) h2_hom h2_I
      have h3_0 : varY K * p - varX K * q = 0 := ideal_eq_zero_of_le_d hcomp (by omega) h3_hom h3_I
      have e1 : varY K * r - varZ K * q = 0 := by linear_combination -h1_0
      have e2 : varZ K * p - varX K * r = 0 := by linear_combination -h2_0
      have e3 : varX K * q - varY K * p = 0 := by linear_combination -h3_0
      cases hdeg_pqr : 2 * d - (j - 1) with
      | zero =>
        rw [hdeg_pqr] at hp_hom hq_hom hr_hom
        obtain ⟨hp0, hq0, hr0⟩ := koszul_S_exact2_zero hp_hom hq_hom hr_hom e1 e2 e3
        apply hψne
        rw [hψ_split, hp0, hq0, hr0]
        simp
      | succ m =>
        rw [hdeg_pqr] at hp_hom hq_hom hr_hom
        obtain ⟨s, _, hps, hqs, hrs⟩ := koszul_S_exact2_succ hp_hom hq_hom hr_hom e1 e2 e3
        apply hψne
        rw [hψ_split]
        dsimp [target]
        rw [hps, hqs, hrs]
        have heq : varX K * s * a + varY K * s * b + varZ K * s * c =
            s * (varX K * a + varY K * b + varZ K * c) := by ring
        rw [heq]
        exact lam_eq_zero_of_mem_ideal ((apolarIdeal f).mul_mem_left s hmem)
    rw [Submodule.mem_sup] at htarget
    rcases htarget with ⟨_, ⟨⟨u, v, w⟩, rfl⟩, z, hzI, hsum⟩
    have h1 : a - (varY K * w.1 - varZ K * v.1) = z.1.1 := by
      have := congrArg (fun x : Triple K (j - 1) => x.1.1) hsum
      simp only [d2, target, Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk] at this
      linear_combination -this
    have h2 : b - (varZ K * u.1 - varX K * w.1) = z.2.1.1 := by
      have := congrArg (fun x : Triple K (j - 1) => x.2.1.1) hsum
      simp only [d2, target, Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk] at this
      linear_combination -this
    have h3 : c - (varX K * v.1 - varY K * u.1) = z.2.2.1 := by
      have := congrArg (fun x : Triple K (j - 1) => x.2.2.1) hsum
      simp only [d2, target, Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk] at this
      linear_combination -this
    exact ⟨u.1, v.1, w.1, mem_HSub.mp u.2,
      mem_HSub.mp v.2, mem_HSub.mp w.2,
      h1 ▸ hzI.1, h2 ▸ hzI.2.1, h3 ▸ hzI.2.2⟩

/-- Vanishing of `H₂(K(x,y,z); S/I)_j` for all `j ≥ d + 3`. -/
lemma koszul_modI_exact2 {d j : ℕ} {f : Ternary K}
    (hf : f.IsHomogeneous (2 * d))
    (hcomp : ∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
      min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i))))
    (hj : d + 3 ≤ j) {u v w : Ternary K}
    (hu : u.IsHomogeneous (j - 2)) (hv : v.IsHomogeneous (j - 2)) (hw : w.IsHomogeneous (j - 2))
    (h1 : varY K * w - varZ K * v ∈ apolarIdeal f)
    (h2 : varZ K * u - varX K * w ∈ apolarIdeal f)
    (h3 : varX K * v - varY K * u ∈ apolarIdeal f) :
    ∃ q : Ternary K, q.IsHomogeneous (j - 3) ∧
      u - varX K * q ∈ apolarIdeal f ∧
      v - varY K * q ∈ apolarIdeal f ∧
      w - varZ K * q ∈ apolarIdeal f := by
  by_cases hbig : 2 * d < j - 2
  · refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
    · simp only [mul_zero, sub_zero]
      rw [mem_apolarIdeal_iff]; exact (applyOperator_isHomogeneous hu hf).2 hbig
    · simp only [mul_zero, sub_zero]
      rw [mem_apolarIdeal_iff]; exact (applyOperator_isHomogeneous hv hf).2 hbig
    · simp only [mul_zero, sub_zero]
      rw [mem_apolarIdeal_iff]; exact (applyOperator_isHomogeneous hw hf).2 hbig
  · have hjle : j - 2 ≤ 2 * d := by omega
    have hdeg_eq : (j - 3) + 1 = j - 2 := by omega
    let d3 : HSub K (j - 3) →ₗ[K] Triple K (j - 2) :=
      { toFun := fun q =>
          (⟨varX K * q.1, by
              rw [mem_HSub, ← hdeg_eq, add_comm]
              exact (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul
                (mem_HSub.mp q.2)⟩,
           ⟨varY K * q.1, by
              rw [mem_HSub, ← hdeg_eq, add_comm]
              exact (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul
                (mem_HSub.mp q.2)⟩,
           ⟨varZ K * q.1, by
              rw [mem_HSub, ← hdeg_eq, add_comm]
              exact (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul
                (mem_HSub.mp q.2)⟩)
        map_add' := fun x y => by
          apply Prod.ext
          · apply Subtype.ext; simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; ring
          · apply Prod.ext <;> (apply Subtype.ext; simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; ring)
        map_smul' := fun r x => by
          apply Prod.ext
          · apply Subtype.ext; simp only [Submodule.coe_smul, Prod.smul_fst, mul_smul_comm, RingHom.id_apply]
          · apply Prod.ext <;> (apply Subtype.ext; simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, mul_smul_comm, RingHom.id_apply]) }
    let I3 : Submodule K (Triple K (j - 2)) :=
      { carrier := {x | x.1.1 ∈ apolarIdeal f ∧ x.2.1.1 ∈ apolarIdeal f ∧ x.2.2.1 ∈ apolarIdeal f}
        zero_mem' := ⟨(apolarIdeal f).zero_mem, (apolarIdeal f).zero_mem, (apolarIdeal f).zero_mem⟩
        add_mem' := fun hx hy =>
          ⟨(apolarIdeal f).add_mem hx.1 hy.1, (apolarIdeal f).add_mem hx.2.1 hy.2.1,
            (apolarIdeal f).add_mem hx.2.2 hy.2.2⟩
        smul_mem' := fun r _ hx =>
          ⟨by
              show (r • _ : Ternary K) ∈ apolarIdeal f
              rw [MvPolynomial.smul_eq_C_mul]
              exact (apolarIdeal f).mul_mem_left (MvPolynomial.C r) hx.1,
           by
              show (r • _ : Ternary K) ∈ apolarIdeal f
              rw [MvPolynomial.smul_eq_C_mul]
              exact (apolarIdeal f).mul_mem_left (MvPolynomial.C r) hx.2.1,
           by
              show (r • _ : Ternary K) ∈ apolarIdeal f
              rw [MvPolynomial.smul_eq_C_mul]
              exact (apolarIdeal f).mul_mem_left (MvPolynomial.C r) hx.2.2⟩ }
    let W : Submodule K (Triple K (j - 2)) := LinearMap.range d3 ⊔ I3
    let target : Triple K (j - 2) := (⟨u, mem_HSub.mpr hu⟩,
      ⟨v, mem_HSub.mpr hv⟩,
      ⟨w, mem_HSub.mpr hw⟩)
    have htarget : target ∈ W := by
      by_contra hnot
      obtain ⟨ψ, hψW, hψne⟩ := exists_functional_separating W hnot
      let ψ1 : HSub K (j - 2) →ₗ[K] K :=
        { toFun := fun x => ψ (x, 0, 0)
          map_add' := fun x y => by rw [← map_add]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
          map_smul' := fun r x => by rw [← map_smul]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)) }
      let ψ2 : HSub K (j - 2) →ₗ[K] K :=
        { toFun := fun x => ψ (0, x, 0)
          map_add' := fun x y => by rw [← map_add]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
          map_smul' := fun r x => by rw [← map_smul]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)) }
      let ψ3 : HSub K (j - 2) →ₗ[K] K :=
        { toFun := fun x => ψ (0, 0, x)
          map_add' := fun x y => by rw [← map_add]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
          map_smul' := fun r x => by rw [← map_smul]; congr 1; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp)) }
      have hψ1 : ∀ G : HSub K (j - 2), G.1 ∈ apolarIdeal f → ψ1 G = 0 := fun G hG =>
        hψW (G, 0, 0) (Submodule.mem_sup_right ⟨hG, (apolarIdeal f).zero_mem, (apolarIdeal f).zero_mem⟩)
      have hψ2 : ∀ G : HSub K (j - 2), G.1 ∈ apolarIdeal f → ψ2 G = 0 := fun G hG =>
        hψW (0, G, 0) (Submodule.mem_sup_right ⟨(apolarIdeal f).zero_mem, hG, (apolarIdeal f).zero_mem⟩)
      have hψ3 : ∀ G : HSub K (j - 2), G.1 ∈ apolarIdeal f → ψ3 G = 0 := fun G hG =>
        hψW (0, 0, G) (Submodule.mem_sup_right ⟨(apolarIdeal f).zero_mem, (apolarIdeal f).zero_mem, hG⟩)
      obtain ⟨a, ha_hom, ha_eq⟩ := dual_rep_of_vanishes_on_ideal hf hcomp hjle ψ1 hψ1
      obtain ⟨b, hb_hom, hb_eq⟩ := dual_rep_of_vanishes_on_ideal hf hcomp hjle ψ2 hψ2
      obtain ⟨c, hc_hom, hc_eq⟩ := dual_rep_of_vanishes_on_ideal hf hcomp hjle ψ3 hψ3
      have hψ_split : ∀ x : Triple K (j - 2), ψ x = lam f (a * x.1.1 + b * x.2.1.1 + c * x.2.2.1) := by
        intro x
        have hx : x = (x.1, 0, 0) + (0, x.2.1, 0) + (0, 0, x.2.2) := by
          apply Prod.ext; · simp
          · apply Prod.ext <;> simp
        conv_lhs => rw [hx]
        rw [map_add, map_add]
        change ψ1 x.1 + ψ2 x.2.1 + ψ3 x.2.2 = _
        rw [ha_eq, hb_eq, hc_eq, map_add, map_add]
      have hvan_q : ∀ q : HSub K (j - 3), lam f ((varX K * a + varY K * b + varZ K * c) * q.1) = 0 := by
        intro q
        have h0 := hψW (d3 q) (Submodule.mem_sup_left ⟨q, rfl⟩)
        rw [hψ_split] at h0
        have heq : a * (varX K * q.1) + b * (varY K * q.1) + c * (varZ K * q.1) =
            (varX K * a + varY K * b + varZ K * c) * q.1 := by ring
        simpa [d3, heq] using h0
      have hdeg1 : (2 * d - (j - 2)) + 1 = 2 * d + 3 - j := by omega
      have hdeg2 : 2 * d - (2 * d + 3 - j) = j - 3 := by omega
      have hsum_hom : (varX K * a + varY K * b + varZ K * c).IsHomogeneous (2 * d + 3 - j) := by
        rw [← hdeg1]
        have hx := (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul ha_hom
        have hy := (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul hb_hom
        have hz := (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul hc_hom
        rw [add_comm] at hx hy hz
        exact (hx.add hy).add hz
      have hsum_I : varX K * a + varY K * b + varZ K * c ∈ apolarIdeal f := by
        rw [mem_apolarIdeal_iff_lam_pairing hf hcomp (by omega) hsum_hom, hdeg2]
        intro q hq
        rw [mul_comm]
        exact hvan_q ⟨q, mem_HSub.mpr hq⟩
      have hsum_0 : varX K * a + varY K * b + varZ K * c = 0 :=
        ideal_eq_zero_of_le_d hcomp (by omega) hsum_hom hsum_I
      cases hdeg_abc : 2 * d - (j - 2) with
      | zero =>
        rw [hdeg_abc] at ha_hom hb_hom hc_hom
        obtain ⟨ha0, hb0, hc0⟩ := koszul_S_exact1_zero ha_hom hb_hom hc_hom hsum_0
        apply hψne
        rw [hψ_split, ha0, hb0, hc0]
        simp
      | succ m =>
        rw [hdeg_abc] at ha_hom hb_hom hc_hom
        obtain ⟨p, q', r, _, _, _, hae, hbe, hce⟩ := koszul_S_exact1_succ ha_hom hb_hom hc_hom hsum_0
        apply hψne
        rw [hψ_split]
        dsimp [target]
        rw [hae, hbe, hce]
        have heq : (varY K * r - varZ K * q') * u + (varZ K * p - varX K * r) * v +
            (varX K * q' - varY K * p) * w =
            (-p) * (varY K * w - varZ K * v) + (-q') * (varZ K * u - varX K * w) +
            (-r) * (varX K * v - varY K * u) := by ring
        rw [heq]
        have hmem_I : (-p) * (varY K * w - varZ K * v) + (-q') * (varZ K * u - varX K * w) +
            (-r) * (varX K * v - varY K * u) ∈ apolarIdeal f :=
          (apolarIdeal f).add_mem
            ((apolarIdeal f).add_mem ((apolarIdeal f).mul_mem_left _ h1) ((apolarIdeal f).mul_mem_left _ h2))
            ((apolarIdeal f).mul_mem_left _ h3)
        exact lam_eq_zero_of_mem_ideal hmem_I
    rw [Submodule.mem_sup] at htarget
    rcases htarget with ⟨_, ⟨q, rfl⟩, z, hzI, hsum⟩
    have hu_eq : u - varX K * q.1 = z.1.1 := by
      have := congrArg (fun x : Triple K (j - 2) => x.1.1) hsum
      simp only [d3, target, Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk] at this
      linear_combination -this
    have hv_eq : v - varY K * q.1 = z.2.1.1 := by
      have := congrArg (fun x : Triple K (j - 2) => x.2.1.1) hsum
      simp only [d3, target, Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk] at this
      linear_combination -this
    have hw_eq : w - varZ K * q.1 = z.2.2.1 := by
      have := congrArg (fun x : Triple K (j - 2) => x.2.2.1) hsum
      simp only [d3, target, Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk] at this
      linear_combination -this
    exact ⟨q.1, mem_HSub.mp q.2,
      hu_eq ▸ hzI.1, hv_eq ▸ hzI.2.1, hw_eq ▸ hzI.2.2⟩

end KoszulComplex

section GenerationAndMain

variable {K : Type*} [Field K]

/-- Every homogeneous element of `apolarIdeal f` of degree `d + 1 + k` is a sum `∑ P_t * G_t`
with `P_t ∈ S_k` and `G_t ∈ I ∩ S_{d + 1}`. -/
lemma ideal_generated_in_deg_dp1 {d : ℕ} {f : Ternary K}
    (hf : f.IsHomogeneous (2 * d))
    (hcomp : ∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
      min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i)))) :
    ∀ (k : ℕ) (g : Ternary K), g.IsHomogeneous (d + 1 + k) → g ∈ apolarIdeal f →
      ∃ (n : ℕ) (P G : Fin n → Ternary K),
        (∀ t, (P t).IsHomogeneous k) ∧
        (∀ t, (G t).IsHomogeneous (d + 1) ∧ G t ∈ apolarIdeal f) ∧
        g = ∑ t : Fin n, P t * G t := by
  intro k
  induction k with
  | zero =>
    intro g hg hgm
    refine ⟨1, fun _ => 1, fun _ => g, fun _ => MvPolynomial.isHomogeneous_one (Fin 3) K,
      fun _ => ⟨by simpa using hg, hgm⟩, by simp⟩
  | succ k ih =>
    intro g hg hgm
    have hdeg_succ : d + 1 + (k + 1) = (d + 1 + k) + 1 := by omega
    rw [hdeg_succ] at hg
    obtain ⟨a, b, c, ha, hb, hc, hgab⟩ := decomp_homog_succ hg
    have hmem_abc : varX K * a + varY K * b + varZ K * c ∈ apolarIdeal f := hgab ▸ hgm
    have hj : d + 2 ≤ d + 1 + k + 1 := by omega
    have hsub1 : (d + 1 + k + 1) - 1 = d + 1 + k := by omega
    have hsub2 : (d + 1 + k + 1) - 2 = d + k := by omega
    obtain ⟨u, v, w, hu, hv, hw, haI, hbI, hcI⟩ :=
      koszul_modI_exact1 hf hcomp hj (hsub1.symm ▸ ha) (hsub1.symm ▸ hb) (hsub1.symm ▸ hc) hmem_abc
    rw [hsub2] at hu hv hw
    let a' := a - (varY K * w - varZ K * v)
    let b' := b - (varZ K * u - varX K * w)
    let c' := c - (varX K * v - varY K * u)
    have ha'_hom : a'.IsHomogeneous (d + 1 + k) := by
      have h1 := (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul hw
      have h2 := (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul hv
      have h1' : (varY K * w).IsHomogeneous (d + 1 + k) := by
        simpa [show 1 + (d + k) = d + 1 + k by omega] using h1
      have h2' : (varZ K * v).IsHomogeneous (d + 1 + k) := by
        simpa [show 1 + (d + k) = d + 1 + k by omega] using h2
      exact ha.sub (h1'.sub h2')
    have hb'_hom : b'.IsHomogeneous (d + 1 + k) := by
      have h1 := (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul hu
      have h2 := (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul hw
      have h1' : (varZ K * u).IsHomogeneous (d + 1 + k) := by
        simpa [show 1 + (d + k) = d + 1 + k by omega] using h1
      have h2' : (varX K * w).IsHomogeneous (d + 1 + k) := by
        simpa [show 1 + (d + k) = d + 1 + k by omega] using h2
      exact hb.sub (h1'.sub h2')
    have hc'_hom : c'.IsHomogeneous (d + 1 + k) := by
      have h1 := (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul hv
      have h2 := (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul hu
      have h1' : (varX K * v).IsHomogeneous (d + 1 + k) := by
        simpa [show 1 + (d + k) = d + 1 + k by omega] using h1
      have h2' : (varY K * u).IsHomogeneous (d + 1 + k) := by
        simpa [show 1 + (d + k) = d + 1 + k by omega] using h2
      exact hc.sub (h1'.sub h2')
    obtain ⟨n1, P1, G1, hP1, hG1, hsum1⟩ := ih a' ha'_hom haI
    obtain ⟨n2, P2, G2, hP2, hG2, hsum2⟩ := ih b' hb'_hom hbI
    obtain ⟨n3, P3, G3, hP3, hG3, hsum3⟩ := ih c' hc'_hom hcI
    -- Combine the three finite sums into `Fin (n1 + n2 + n3)` via `Fin.addCases`
    let P : Fin ((n1 + n2) + n3) → Ternary K :=
      Fin.addCases
        (Fin.addCases (fun t => varX K * P1 t) (fun t => varY K * P2 t))
        (fun t => varZ K * P3 t)
    let G : Fin ((n1 + n2) + n3) → Ternary K :=
      Fin.addCases (Fin.addCases G1 G2) G3
    refine ⟨(n1 + n2) + n3, P, G, ?_, ?_, ?_⟩
    · intro t
      refine Fin.addCases ?_ ?_ t
      · intro t12
        refine Fin.addCases ?_ ?_ t12
        · intro i
          simp only [P, Fin.addCases_left]
          simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul (hP1 i)
        · intro i
          simp only [P, Fin.addCases_left, Fin.addCases_right]
          simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul (hP2 i)
      · intro i
        simp only [P, Fin.addCases_right]
        simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul (hP3 i)
    · intro t
      refine Fin.addCases ?_ ?_ t
      · intro t12
        refine Fin.addCases ?_ ?_ t12
        · intro i; simpa [G] using hG1 i
        · intro i; simpa [G] using hG2 i
      · intro i; simpa [G] using hG3 i
    · have hg' : g = varX K * a' + varY K * b' + varZ K * c' := by
        rw [hgab]; dsimp [a', b', c']; ring
      rw [hg', hsum1, hsum2, hsum3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [P, G, Fin.addCases_left, Fin.addCases_right, mul_assoc]

/-- Any map `Φ` on `I ∩ S_{d + 1}` killing all linear syzygies kills every homogeneous syzygy
of degree `k ≥ 1`. -/
lemma syz_vanish_of_linear_syz {d : ℕ} {f : Ternary K}
    (hf : f.IsHomogeneous (2 * d))
    (hcomp : ∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
      min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i))))
    (Φ : Ternary K → Ternary K)
    (hlin : ∀ (n : ℕ) (L G : Fin n → Ternary K),
      (∀ t, (L t).IsHomogeneous 1) →
      (∀ t, (G t).IsHomogeneous (d + 1) ∧ G t ∈ apolarIdeal f) →
      (∑ t : Fin n, L t * G t) = 0 →
      (∑ t : Fin n, L t * Φ (G t)) = 0) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (n : ℕ) (P G : Fin n → Ternary K),
        (∀ t, (P t).IsHomogeneous k) →
        (∀ t, (G t).IsHomogeneous (d + 1) ∧ G t ∈ apolarIdeal f) →
        (∑ t : Fin n, P t * G t) = 0 →
        (∑ t : Fin n, P t * Φ (G t)) = 0 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      exact hlin
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have ih' := ih hk1
      intro n P G hP hG hsum0
      -- Decompose each `P t` (degree `k' + 2`) as `x a_t + y b_t + z c_t`
      have hdec : ∀ t : Fin n, ∃ a b c : Ternary K,
          a.IsHomogeneous (k' + 1) ∧ b.IsHomogeneous (k' + 1) ∧ c.IsHomogeneous (k' + 1) ∧
          P t = varX K * a + varY K * b + varZ K * c := fun t => decomp_homog_succ (hP t)
      choose a b c ha hb hc hPeq using hdec
      let A : Ternary K := ∑ t : Fin n, a t * G t
      let B : Ternary K := ∑ t : Fin n, b t * G t
      let C : Ternary K := ∑ t : Fin n, c t * G t
      have hA_hom : A.IsHomogeneous (d + 1 + (k' + 1)) := by
        apply MvPolynomial.IsHomogeneous.sum
        intro t _
        simpa [add_comm] using (ha t).mul (hG t).1
      have hB_hom : B.IsHomogeneous (d + 1 + (k' + 1)) := by
        apply MvPolynomial.IsHomogeneous.sum
        intro t _
        simpa [add_comm] using (hb t).mul (hG t).1
      have hC_hom : C.IsHomogeneous (d + 1 + (k' + 1)) := by
        apply MvPolynomial.IsHomogeneous.sum
        intro t _
        simpa [add_comm] using (hc t).mul (hG t).1
      have hA_I : A ∈ apolarIdeal f :=
        (apolarIdeal f).sum_mem fun t _ => (apolarIdeal f).mul_mem_left _ (hG t).2
      have hB_I : B ∈ apolarIdeal f :=
        (apolarIdeal f).sum_mem fun t _ => (apolarIdeal f).mul_mem_left _ (hG t).2
      have hC_I : C ∈ apolarIdeal f :=
        (apolarIdeal f).sum_mem fun t _ => (apolarIdeal f).mul_mem_left _ (hG t).2
      have hABC0 : varX K * A + varY K * B + varZ K * C = 0 := by
        dsimp [A, B, C]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        have hterm : ∀ t : Fin n,
            varX K * (a t * G t) + varY K * (b t * G t) + varZ K * (c t * G t) = P t * G t := by
          intro t; rw [hPeq t]; ring
        simp_rw [hterm]
        exact hsum0
      have hdeg_s : d + 1 + (k' + 1) = (d + 1 + k') + 1 := by omega
      obtain ⟨U, V, W, hU, hV, hW, hAU, hBU, hCU⟩ :=
        koszul_S_exact1_succ (hdeg_s ▸ hA_hom) (hdeg_s ▸ hB_hom) (hdeg_s ▸ hC_hom) hABC0
      have hj3 : d + 3 ≤ d + 3 + k' := by omega
      have hsub2 : (d + 3 + k') - 2 = d + 1 + k' := by omega
      have hsub3 : (d + 3 + k') - 3 = d + k' := by omega
      obtain ⟨Q, hQ, hUI, hVI, hWI⟩ :=
        koszul_modI_exact2 hf hcomp hj3 (hsub2.symm ▸ hU) (hsub2.symm ▸ hV) (hsub2.symm ▸ hW)
          (hAU ▸ hA_I) (hBU ▸ hB_I) (hCU ▸ hC_I)
      rw [hsub3] at hQ
      let U' := U - varX K * Q
      let V' := V - varY K * Q
      let W' := W - varZ K * Q
      have hU'_hom : U'.IsHomogeneous (d + 1 + k') := by
        have h1 := (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul hQ
        have h1' : (varX K * Q).IsHomogeneous (d + 1 + k') := by
          simpa [show 1 + (d + k') = d + 1 + k' by omega] using h1
        exact hU.sub h1'
      have hV'_hom : V'.IsHomogeneous (d + 1 + k') := by
        have h1 := (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul hQ
        have h1' : (varY K * Q).IsHomogeneous (d + 1 + k') := by
          simpa [show 1 + (d + k') = d + 1 + k' by omega] using h1
        exact hV.sub h1'
      have hW'_hom : W'.IsHomogeneous (d + 1 + k') := by
        have h1 := (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul hQ
        have h1' : (varZ K * Q).IsHomogeneous (d + 1 + k') := by
          simpa [show 1 + (d + k') = d + 1 + k' by omega] using h1
        exact hW.sub h1'
      obtain ⟨nu, Pu, Gu, hPu, hGu, hU'_eq⟩ := ideal_generated_in_deg_dp1 hf hcomp k' U' hU'_hom hUI
      obtain ⟨nv, Pv, Gv, hPv, hGv, hV'_eq⟩ := ideal_generated_in_deg_dp1 hf hcomp k' V' hV'_hom hVI
      obtain ⟨nw, Pw, Gw, hPw, hGw, hW'_eq⟩ := ideal_generated_in_deg_dp1 hf hcomp k' W' hW'_hom hWI
      -- Apply IH to the three degree-(k'+1) syzygies
      have hEqA : ∑ t : Fin n, a t * Φ (G t) =
          varY K * (∑ t : Fin nw, Pw t * Φ (Gw t)) - varZ K * (∑ t : Fin nv, Pv t * Φ (Gv t)) := by
        let Ptot : Fin ((n + nw) + nv) → Ternary K :=
          Fin.addCases (Fin.addCases a (fun t => -(varY K * Pw t))) (fun t => varZ K * Pv t)
        let Gtot : Fin ((n + nw) + nv) → Ternary K :=
          Fin.addCases (Fin.addCases G Gw) Gv
        have h0 := ih' ((n + nw) + nv) Ptot Gtot
          (fun t => Fin.addCases (fun t12 => Fin.addCases
            (fun i => by simpa [Ptot] using ha i)
            (fun i => by
              simp only [Ptot, Fin.addCases_left, Fin.addCases_right]
              exact MvPolynomial.IsHomogeneous.neg (by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul (hPw i))) t12)
            (fun i => by
              simp only [Ptot, Fin.addCases_right]
              simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul (hPv i)) t)
          (fun t => Fin.addCases (fun t12 => Fin.addCases
            (fun i => by simpa [Gtot] using hG i)
            (fun i => by simpa [Gtot] using hGw i) t12)
            (fun i => by simpa [Gtot] using hGv i) t)
          (by
            rw [Fin.sum_univ_add, Fin.sum_univ_add]
            simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
              mul_assoc, ← Finset.mul_sum]
            rw [← hW'_eq, ← hV'_eq]
            change A + -(varY K * W') + varZ K * V' = 0
            rw [hAU]; dsimp [W', V']; ring)
        rw [Fin.sum_univ_add, Fin.sum_univ_add] at h0
        simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
          mul_assoc, ← Finset.mul_sum] at h0
        linear_combination h0
      have hEqB : ∑ t : Fin n, b t * Φ (G t) =
          varZ K * (∑ t : Fin nu, Pu t * Φ (Gu t)) - varX K * (∑ t : Fin nw, Pw t * Φ (Gw t)) := by
        let Ptot : Fin ((n + nu) + nw) → Ternary K :=
          Fin.addCases (Fin.addCases b (fun t => -(varZ K * Pu t))) (fun t => varX K * Pw t)
        let Gtot : Fin ((n + nu) + nw) → Ternary K :=
          Fin.addCases (Fin.addCases G Gu) Gw
        have h0 := ih' ((n + nu) + nw) Ptot Gtot
          (fun t => Fin.addCases (fun t12 => Fin.addCases
            (fun i => by simpa [Ptot] using hb i)
            (fun i => by
              simp only [Ptot, Fin.addCases_left, Fin.addCases_right]
              exact MvPolynomial.IsHomogeneous.neg (by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mul (hPu i))) t12)
            (fun i => by
              simp only [Ptot, Fin.addCases_right]
              simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul (hPw i)) t)
          (fun t => Fin.addCases (fun t12 => Fin.addCases
            (fun i => by simpa [Gtot] using hG i)
            (fun i => by simpa [Gtot] using hGu i) t12)
            (fun i => by simpa [Gtot] using hGw i) t)
          (by
            rw [Fin.sum_univ_add, Fin.sum_univ_add]
            simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
              mul_assoc, ← Finset.mul_sum]
            rw [← hU'_eq, ← hW'_eq]
            change B + -(varZ K * U') + varX K * W' = 0
            rw [hBU]; dsimp [U', W']; ring)
        rw [Fin.sum_univ_add, Fin.sum_univ_add] at h0
        simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
          mul_assoc, ← Finset.mul_sum] at h0
        linear_combination h0
      have hEqC : ∑ t : Fin n, c t * Φ (G t) =
          varX K * (∑ t : Fin nv, Pv t * Φ (Gv t)) - varY K * (∑ t : Fin nu, Pu t * Φ (Gu t)) := by
        let Ptot : Fin ((n + nv) + nu) → Ternary K :=
          Fin.addCases (Fin.addCases c (fun t => -(varX K * Pv t))) (fun t => varY K * Pu t)
        let Gtot : Fin ((n + nv) + nu) → Ternary K :=
          Fin.addCases (Fin.addCases G Gv) Gu
        have h0 := ih' ((n + nv) + nu) Ptot Gtot
          (fun t => Fin.addCases (fun t12 => Fin.addCases
            (fun i => by simpa [Ptot] using hc i)
            (fun i => by
              simp only [Ptot, Fin.addCases_left, Fin.addCases_right]
              exact MvPolynomial.IsHomogeneous.neg (by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul (hPv i))) t12)
            (fun i => by
              simp only [Ptot, Fin.addCases_right]
              simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul (hPu i)) t)
          (fun t => Fin.addCases (fun t12 => Fin.addCases
            (fun i => by simpa [Gtot] using hG i)
            (fun i => by simpa [Gtot] using hGv i) t12)
            (fun i => by simpa [Gtot] using hGu i) t)
          (by
            rw [Fin.sum_univ_add, Fin.sum_univ_add]
            simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
              mul_assoc, ← Finset.mul_sum]
            rw [← hV'_eq, ← hU'_eq]
            change C + -(varX K * V') + varY K * U' = 0
            rw [hCU]; dsimp [V', U']; ring)
        rw [Fin.sum_univ_add, Fin.sum_univ_add] at h0
        simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
          mul_assoc, ← Finset.mul_sum] at h0
        linear_combination h0
      have hcomb : ∑ t : Fin n, P t * Φ (G t) =
          varX K * (∑ t : Fin n, a t * Φ (G t)) +
          varY K * (∑ t : Fin n, b t * Φ (G t)) +
          varZ K * (∑ t : Fin n, c t * Φ (G t)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        rw [hPeq t]; ring
      rw [hcomb, hEqA, hEqB, hEqC]
      ring

/-- Main theorem of MathOverflow 346042. -/
theorem main_proof (K : Type*) [Field K] (d : ℕ) (f : Ternary K)
    (hd : 0 < d) (hf : f.IsHomogeneous (2 * d))
    (hcomp : ∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
      min (Module.finrank K (HSub K i)) (Module.finrank K (HSub K (2 * d - i))))
    (g : Ternary K) (hg : g.IsHomogeneous (2 * d + 2)) :
    g ∈ apolarIdeal f ^ 2 := by
  let W : Submodule K (HSub K (2 * d + 2)) :=
    (apolarIdeal f ^ 2).restrictScalars K |>.comap (HSub K (2 * d + 2)).subtype
  suffices hmem : (⟨g, mem_HSub.mpr hg⟩ : HSub K (2 * d + 2)) ∈ W by
    exact hmem
  by_contra hnot
  obtain ⟨φ, hφW, hφne⟩ := exists_functional_separating W hnot
  -- Helper: evaluate `φ` on a product `u * v` with `u ∈ S_{d+1}, v ∈ S_{d+1}`
  have hprod_hom : ∀ {u v : Ternary K}, u.IsHomogeneous (d + 1) → v.IsHomogeneous (d + 1) →
      (u * v) ∈ HSub K (2 * d + 2) := fun hu hv => by
    rw [mem_HSub]
    simpa [show (d + 1) + (d + 1) = 2 * d + 2 by omega] using hu.mul hv
  -- For each `G ∈ I ∩ S_{d+1}`, represent `u ↦ φ(G * u)` by `Φ(G) ∈ S_{d-1}`
  have hexPhi : ∀ G : Ternary K, ∃ L : Ternary K,
      ∀ (hG : G.IsHomogeneous (d + 1) ∧ G ∈ apolarIdeal f),
        L.IsHomogeneous (d - 1) ∧
        ∀ u : Ternary K, (hu : u.IsHomogeneous (d + 1)) →
          φ ⟨G * u, hprod_hom hG.1 hu⟩ = lam f (L * u) := by
    intro G
    by_cases hG : G.IsHomogeneous (d + 1) ∧ G ∈ apolarIdeal f
    · let ψG : HSub K (d + 1) →ₗ[K] K :=
        { toFun := fun u => φ ⟨G * u.1, hprod_hom hG.1 (mem_HSub.mp u.2)⟩
          map_add' := fun u v => by
            rw [← map_add]; congr 1; apply Subtype.ext; dsimp; ring
          map_smul' := fun c u => by
            rw [← map_smul]; congr 1; apply Subtype.ext; dsimp; simp }
      have hψG : ∀ u : HSub K (d + 1), u.1 ∈ apolarIdeal f → ψG u = 0 := by
        intro u huI
        apply hφW
        change G * u.1 ∈ apolarIdeal f ^ 2
        rw [pow_two]
        exact Ideal.mul_mem_mul hG.2 huI
      obtain ⟨L, hL_hom, hL_eq⟩ :=
        dual_rep_of_vanishes_on_ideal hf hcomp (by omega : d + 1 ≤ 2 * d) ψG hψG
      have hsub : 2 * d - (d + 1) = d - 1 := by omega
      rw [hsub] at hL_hom
      exact ⟨L, fun _ => ⟨hL_hom, fun u hu => hL_eq ⟨u, mem_HSub.mpr hu⟩⟩⟩
    · exact ⟨0, fun h => absurd h hG⟩
  choose Φ hΦ using hexPhi
  -- Verify `Φ` kills all linear syzygies
  have hlin : ∀ (n : ℕ) (L G : Fin n → Ternary K),
      (∀ t, (L t).IsHomogeneous 1) →
      (∀ t, (G t).IsHomogeneous (d + 1) ∧ G t ∈ apolarIdeal f) →
      (∑ t : Fin n, L t * G t) = 0 →
      (∑ t : Fin n, L t * Φ (G t)) = 0 := by
    intro n L G hL hG hsum0
    have hsum_hom : (∑ t : Fin n, L t * Φ (G t)).IsHomogeneous d := by
      apply MvPolynomial.IsHomogeneous.sum
      intro t _
      have hΦt := (hΦ (G t) (hG t)).1
      simpa [show 1 + (d - 1) = d by omega] using (hL t).mul hΦt
    have hsum_I : ∑ t : Fin n, L t * Φ (G t) ∈ apolarIdeal f := by
      rw [mem_apolarIdeal_iff_lam_pairing hf hcomp (by omega : d ≤ 2 * d) hsum_hom]
      intro v hv
      have hv' : v.IsHomogeneous d := by simpa [show 2 * d - d = d by omega] using hv
      have hrew : v * ∑ t : Fin n, L t * Φ (G t) = ∑ t : Fin n, Φ (G t) * (L t * v) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _; ring
      rw [hrew, map_sum]
      have hterm : ∀ t : Fin n,
          lam f (Φ (G t) * (L t * v)) =
            φ ⟨G t * (L t * v), hprod_hom (hG t).1
              (by simpa [add_comm] using (hL t).mul hv')⟩ := fun t =>
        ((hΦ (G t) (hG t)).2 (L t * v) (by simpa [add_comm] using (hL t).mul hv')).symm
      simp_rw [hterm]
      rw [← map_sum]
      have hzero_arg : (∑ t : Fin n,
          (⟨G t * (L t * v), hprod_hom (hG t).1
            (by simpa [add_comm] using (hL t).mul hv')⟩ : HSub K (2 * d + 2))) = 0 := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        have h1 : ∀ t : Fin n, G t * (L t * v) = (L t * G t) * v := fun t => by ring
        simp_rw [h1, ← Finset.sum_mul, hsum0, zero_mul]
      rw [hzero_arg, map_zero]
    exact ideal_eq_zero_of_le_d hcomp le_rfl hsum_hom hsum_I
  have hsyz := syz_vanish_of_linear_syz hf hcomp Φ hlin
  -- Express `X 0 ^ (2d + 1)` and `X 1 ^ (2d + 1)` as combinations of `I ∩ S_{d + 1}`
  have hX0_hom : ((varX K) ^ (2 * d + 1)).IsHomogeneous (d + 1 + d) := by
    simpa [show d + 1 + d = 2 * d + 1 by omega] using isHomogeneous_X_pow 0 (2 * d + 1)
  have hX1_hom : ((varY K) ^ (2 * d + 1)).IsHomogeneous (d + 1 + d) := by
    simpa [show d + 1 + d = 2 * d + 1 by omega] using isHomogeneous_X_pow 1 (2 * d + 1)
  have hX0_I : (varX K) ^ (2 * d + 1) ∈ apolarIdeal f := by
    rw [mem_apolarIdeal_iff]
    exact (applyOperator_isHomogeneous hX0_hom hf).2 (by omega)
  have hX1_I : (varY K) ^ (2 * d + 1) ∈ apolarIdeal f := by
    rw [mem_apolarIdeal_iff]
    exact (applyOperator_isHomogeneous hX1_hom hf).2 (by omega)
  obtain ⟨nA, A, GA, hA, hGA, hX0_eq⟩ := ideal_generated_in_deg_dp1 hf hcomp d _ hX0_hom hX0_I
  obtain ⟨nB, B, GB, hB, hGB, hX1_eq⟩ := ideal_generated_in_deg_dp1 hf hcomp d _ hX1_hom hX1_I
  let U : Ternary K := ∑ t : Fin nA, A t * Φ (GA t)
  let V : Ternary K := ∑ t : Fin nB, B t * Φ (GB t)
  have hU_hom : U.IsHomogeneous (2 * d - 1) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro t _
    simpa [show d + (d - 1) = 2 * d - 1 by omega] using (hA t).mul (hΦ (GA t) (hGA t)).1
  -- Apply `hsyz` to `Y^(2d+1) * X^(2d+1) - X^(2d+1) * Y^(2d+1) = 0`
  have hUV : (varY K) ^ (2 * d + 1) * U = (varX K) ^ (2 * d + 1) * V := by
    let Ptot : Fin (nA + nB) → Ternary K :=
      Fin.addCases (fun t => (varY K) ^ (2 * d + 1) * A t) (fun t => -((varX K) ^ (2 * d + 1) * B t))
    let Gtot : Fin (nA + nB) → Ternary K := Fin.addCases GA GB
    have h0 := hsyz (3 * d + 1) (by omega) (nA + nB) Ptot Gtot
      (fun t => Fin.addCases
        (fun i => by
          simp only [Ptot, Fin.addCases_left]
          simpa [show 2 * d + 1 + d = 3 * d + 1 by omega] using
            (isHomogeneous_X_pow 1 (2 * d + 1)).mul (hA i))
        (fun i => by
          simp only [Ptot, Fin.addCases_right]
          exact MvPolynomial.IsHomogeneous.neg (by simpa [show 2 * d + 1 + d = 3 * d + 1 by omega] using
            (isHomogeneous_X_pow 0 (2 * d + 1)).mul (hB i))) t)
      (fun t => Fin.addCases (fun i => by simpa [Gtot] using hGA i) (fun i => by simpa [Gtot] using hGB i) t)
      (by
        rw [Fin.sum_univ_add]
        simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
          mul_assoc, ← Finset.mul_sum]
        rw [← hX0_eq, ← hX1_eq]
        ring)
    rw [Fin.sum_univ_add] at h0
    simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
      mul_assoc, ← Finset.mul_sum] at h0
    dsimp [U, V]
    linear_combination h0
  -- Degree comparison: `U` has degree `2d - 1 < 2d + 1`, so `Y^(2d+1) * U` has all `X_0`-exponents `< 2d+1`!
  have hU_zero : U = 0 := by
    have hYU_zero : (varY K) ^ (2 * d + 1) * U = 0 := by
      ext e
      rw [MvPolynomial.coeff_zero]
      by_cases hlt : e 0 < 2 * d + 1
      · rw [hUV]
        exact coeff_X_pow_mul_eq_zero_of_lt 0 (2 * d + 1) V e hlt
      · conv_lhs => rw [MvPolynomial.as_sum U]
        rw [Finset.mul_sum, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro b hb
        rw [varY, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul,
          MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          have hb_deg : b 0 + b 1 + b 2 = 2 * d - 1 := (isHomogeneous_iff_fin3 U (2 * d - 1)).mp hU_hom b hb
          have h0 := congrArg (fun f => f 0) heq
          simp at h0
          omega
        · rfl
    exact (mul_eq_zero.mp hYU_zero).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero 1))
  -- Therefore `Φ G = 0` for every `G ∈ I ∩ S_{d + 1}`!
  have hPhi_zero : ∀ G : Ternary K, G.IsHomogeneous (d + 1) → G ∈ apolarIdeal f → Φ G = 0 := by
    intro G hGh hGI
    let Ptot : Fin (1 + nA) → Ternary K :=
      Fin.addCases (fun _ => (varX K) ^ (2 * d + 1)) (fun t => -(G * A t))
    let Gtot : Fin (1 + nA) → Ternary K := Fin.addCases (fun _ => G) GA
    have h0 := hsyz (2 * d + 1) (by omega) (1 + nA) Ptot Gtot
      (fun t => Fin.addCases
        (fun _ => by
          simp only [Ptot, Fin.addCases_left]
          exact isHomogeneous_X_pow 0 (2 * d + 1))
        (fun i => by
          simp only [Ptot, Fin.addCases_right]
          exact MvPolynomial.IsHomogeneous.neg (by simpa [show d + 1 + d = 2 * d + 1 by omega] using hGh.mul (hA i))) t)
      (fun t => Fin.addCases
        (fun _ => by simpa [Gtot] using ⟨hGh, hGI⟩)
        (fun i => by simpa [Gtot] using hGA i) t)
      (by
        rw [Fin.sum_univ_add]
        simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one,
          neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← hX0_eq]
        ring)
    rw [Fin.sum_univ_add] at h0
    simp only [Ptot, Gtot, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one,
      neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum] at h0
    change (varX K) ^ (2 * d + 1) * Φ G + -(G * U) = 0 at h0
    rw [hU_zero, mul_zero, neg_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
  -- Finally, `g ∈ I ∩ S_{2d+2}` is a sum `∑ u_t * G_t` with `u_t ∈ S_{d+1}, G_t ∈ I ∩ S_{d+1}`, so `φ g = 0`!
  have hg_I : g ∈ apolarIdeal f := by
    rw [mem_apolarIdeal_iff]
    exact (applyOperator_isHomogeneous hg hf).2 (by omega)
  have hg_hom' : g.IsHomogeneous (d + 1 + (d + 1)) := by
    simpa [show d + 1 + (d + 1) = 2 * d + 2 by omega] using hg
  obtain ⟨ng, Pg, Gg, hPg, hGg, hg_eq⟩ := ideal_generated_in_deg_dp1 hf hcomp (d + 1) g hg_hom' hg_I
  apply hφne
  have hg_sub : (⟨g, mem_HSub.mpr hg⟩ : HSub K (2 * d + 2)) =
      ∑ t : Fin ng, ⟨Gg t * Pg t, hprod_hom (hGg t).1 (hPg t)⟩ := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum]
    rw [hg_eq]
    apply Finset.sum_congr rfl
    intro t _; ring
  rw [hg_sub, map_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [(hΦ (Gg t) (hGg t)).2 (Pg t) (hPg t), hPhi_zero (Gg t) (hGg t).1 (hGg t).2, zero_mul, map_zero]

end GenerationAndMain

end

end OMA.P_mo_346042

theorem OMA.solution : type_of% @OMA.S_mo_346042.main :=
  OMA.P_mo_346042.main_proof

