import OMAStatements.S_mo_185796

/-!
Proof of MathOverflow 185796 (`OMA.S_mo_185796.main`):
On `Omega = (Fin n -> Bool)`, define `A i = {x | x i = true}` and probability weights
`p(x) = 2^(-n) * (1 + sum_{S not in I} 2^(-(n+2)) * prod_{i in S} (-1)^(x i))`.
Walsh-Fourier orthogonality evaluates `mu (inter_{i in T} A i)` as
`2^(-|T|) * (1 + 2^(-(n+2)) * #{S subseteq T | S not in I})`, yielding `iIndepSet` iff `S in I`.
-/

namespace OMA.P_mo_185796

open MeasureTheory ProbabilityTheory
open Classical

private noncomputable def chi {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℝ :=
  if x i then 1 else -1

private lemma abs_chi_prod {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |∏ i ∈ S, chi i x| = 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  dsimp [chi]
  split_ifs <;> norm_num

private noncomputable def eps (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 2)

private lemma eps_pos (n : ℕ) : 0 < eps n := by
  dsimp [eps]
  positivity

private noncomputable def weight {n : ℕ} (I : Set (Finset (Fin n))) (x : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) ^ n *
    (1 + ∑ S : Finset (Fin n), if S ∈ I then 0 else eps n * ∏ i ∈ S, chi i x)

private lemma weight_nonneg {n : ℕ} (I : Set (Finset (Fin n))) (x : Fin n → Bool) :
    0 ≤ weight I x := by
  have hterm : ∀ S : Finset (Fin n),
      -(eps n) ≤ (if S ∈ I then 0 else eps n * ∏ i ∈ S, chi i x) := by
    intro S
    split_ifs
    · linarith [eps_pos n]
    · have h1 : -1 ≤ ∏ i ∈ S, chi i x := (abs_le.mp (abs_chi_prod S x).le).1
      nlinarith [eps_pos n]
  have hsum : -((2 : ℝ) ^ n * eps n) ≤
      ∑ S : Finset (Fin n), if S ∈ I then 0 else eps n * ∏ i ∈ S, chi i x := by
    calc -((2 : ℝ) ^ n * eps n)
        = ∑ _S : Finset (Fin n), -(eps n) := by
          simp [Finset.sum_const, Fintype.card_finset, Fintype.card_fin]
      _ ≤ _ := Finset.sum_le_sum fun S _ => hterm S
  have hquarter : (2 : ℝ) ^ n * eps n = 1 / 4 := by
    simp only [eps, pow_add, one_div]
    have hpow : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ 2) =
        ((2 : ℝ) * (2 : ℝ)⁻¹) ^ n * (2 : ℝ)⁻¹ ^ 2 := by
      rw [mul_pow, mul_assoc]
    rw [hpow]
    norm_num
  have hinner : 0 ≤ 1 + ∑ S : Finset (Fin n),
      if S ∈ I then 0 else eps n * ∏ i ∈ S, chi i x := by
    linarith
  exact mul_nonneg (by positivity) hinner

private noncomputable def mu {n : ℕ} (I : Set (Finset (Fin n))) : Measure (Fin n → Bool) :=
  ∑ x : Fin n → Bool, ENNReal.ofReal (weight I x) • Measure.dirac x

private lemma mu_apply_eq {n : ℕ} (I : Set (Finset (Fin n))) {E : Set (Fin n → Bool)}
    (hE : MeasurableSet E) :
    mu I E = ENNReal.ofReal (∑ x : Fin n → Bool, if x ∈ E then weight I x else 0) := by
  have hmeas : ∀ x : Fin n → Bool, ENNReal.ofReal (weight I x) • Measure.dirac x E =
      ENNReal.ofReal (if x ∈ E then weight I x else 0) := by
    intro x
    rw [smul_eq_mul, Measure.dirac_apply' _ hE]
    by_cases hx : x ∈ E <;> simp [hx]
  simp only [mu, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply]
  rw [Finset.sum_congr rfl fun x _ => hmeas x]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro x _
  split_ifs
  · exact weight_nonneg I x
  · exact le_rfl

private lemma orthog {n : ℕ} (T S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, if ∀ i ∈ T, x i = true then ∏ j ∈ S, chi j x else 0) =
      if S ⊆ T then (2 : ℝ) ^ (n - T.card) else 0 := by
  let g : Fin n → Bool → ℝ := fun i b =>
    (if i ∈ T then (if b then 1 else 0) else 1) *
      (if i ∈ S then (if b then 1 else -1) else 1)
  have hprod : ∀ x : Fin n → Bool,
      (if ∀ i ∈ T, x i = true then ∏ j ∈ S, chi j x else 0) = ∏ i : Fin n, g i (x i) := by
    intro x
    by_cases hx : ∀ i ∈ T, x i = true
    · rw [if_pos hx]
      have hfac : ∀ i : Fin n, g i (x i) = if i ∈ S then chi i x else 1 := by
        intro i
        dsimp [g, chi]
        by_cases hi : i ∈ T
        · simp [hi, hx i hi]
        · simp [hi]
      rw [Finset.prod_congr rfl fun i _ => hfac i]
      simp [Finset.prod_ite_mem, Finset.univ_inter]
    · rw [if_neg hx]
      push Not at hx
      rcases hx with ⟨i, hiT, hxi⟩
      have hfalse : x i = false := Bool.eq_false_iff.mpr hxi
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      simp [g, hiT, hfalse]
  rw [Finset.sum_congr rfl fun x _ => hprod x]
  rw [← Fintype.prod_sum (fun i b => g i b)]
  have hcoord : ∀ i : Fin n, (∑ b : Bool, g i b) =
      if i ∈ T then 1 else if i ∈ S then 0 else 2 := by
    intro i
    rw [Fintype.sum_bool]
    dsimp [g]
    by_cases hiT : i ∈ T <;> by_cases hiS : i ∈ S <;> (simp [hiT, hiS]; try norm_num)
  rw [Finset.prod_congr rfl fun i _ => hcoord i]
  by_cases hST : S ⊆ T
  · rw [if_pos hST]
    have hfac : ∀ i : Fin n, (if i ∈ T then (1 : ℝ) else if i ∈ S then 0 else 2) =
        if i ∈ T then 1 else 2 := by
      intro i
      by_cases hiT : i ∈ T
      · simp [hiT]
      · have hiS : i ∉ S := fun h => hiT (hST h)
        simp [hiT, hiS]
    rw [Finset.prod_congr rfl fun i _ => hfac i]
    simp only [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcard : (Finset.univ.filter (fun i : Fin n => ¬ i ∈ T)).card = n - T.card := by
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ T) = T := by ext; simp
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, hfilt]
    rw [hcard]
  · rw [if_neg hST]
    rw [Finset.not_subset] at hST
    rcases hST with ⟨i, hiS, hiT⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiT, hiS])

private lemma measurableSet_coord {n : ℕ} (i : Fin n) :
    MeasurableSet {x : Fin n → Bool | x i = true} :=
  (measurableSet_singleton true).preimage (measurable_pi_apply i)

private lemma mu_biInter {n : ℕ} (I : Set (Finset (Fin n))) (T : Finset (Fin n)) :
    mu I (⋂ i ∈ T, {x : Fin n → Bool | x i = true}) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ T.card *
        (1 + eps n * ((Finset.univ.filter fun S : Finset (Fin n) => S ∉ I ∧ S ⊆ T).card : ℝ))) := by
  have hmeas_inter : MeasurableSet (⋂ i ∈ T, {x : Fin n → Bool | x i = true}) :=
    Finset.measurableSet_biInter T fun i _ => measurableSet_coord i
  rw [mu_apply_eq I hmeas_inter]
  congr 1
  have hmem : ∀ x : Fin n → Bool,
      (x ∈ ⋂ i ∈ T, {x : Fin n → Bool | x i = true}) ↔ ∀ i ∈ T, x i = true := by
    intro x
    simp
  have hsum1 : (∑ x : Fin n → Bool,
      if x ∈ ⋂ i ∈ T, {x : Fin n → Bool | x i = true} then weight I x else 0) =
      (1 / 2 : ℝ) ^ n *
        ((∑ x : Fin n → Bool, if ∀ i ∈ T, x i = true then (1 : ℝ) else 0) +
          ∑ S : Finset (Fin n),
            (if S ∈ I then 0 else eps n *
              ∑ x : Fin n → Bool, if ∀ i ∈ T, x i = true then ∏ j ∈ S, chi j x else 0)) := by
    calc (∑ x : Fin n → Bool,
            if x ∈ ⋂ i ∈ T, {x : Fin n → Bool | x i = true} then weight I x else 0)
        = ∑ x : Fin n → Bool,
            (1 / 2 : ℝ) ^ n *
              ((if ∀ i ∈ T, x i = true then (1 : ℝ) else 0) +
                ∑ S : Finset (Fin n),
                  if S ∈ I then 0 else eps n *
                    (if ∀ i ∈ T, x i = true then ∏ j ∈ S, chi j x else 0)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hmem x]
          by_cases hx : ∀ i ∈ T, x i = true
          · rw [if_pos hx, if_pos hx]
            dsimp only [weight]
            congr 2
            refine Finset.sum_congr rfl fun S _ => ?_
            split_ifs <;> simp
          · simp [hx]
      _ = (1 / 2 : ℝ) ^ n *
            ((∑ x : Fin n → Bool, if ∀ i ∈ T, x i = true then (1 : ℝ) else 0) +
              ∑ x : Fin n → Bool, ∑ S : Finset (Fin n),
                if S ∈ I then 0 else eps n *
                  (if ∀ i ∈ T, x i = true then ∏ j ∈ S, chi j x else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = _ := by
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS : S ∈ I
          · simp [hS]
          · simp [hS, Finset.mul_sum]
  rw [hsum1]
  have h0 : (∑ x : Fin n → Bool, if ∀ i ∈ T, x i = true then (1 : ℝ) else 0) =
      (2 : ℝ) ^ (n - T.card) := by
    simpa using orthog T ∅
  rw [h0]
  have hSsum : (∑ S : Finset (Fin n),
      (if S ∈ I then 0 else eps n *
        ∑ x : Fin n → Bool, if ∀ i ∈ T, x i = true then ∏ j ∈ S, chi j x else 0)) =
      ((Finset.univ.filter fun S : Finset (Fin n) => S ∉ I ∧ S ⊆ T).card : ℝ) *
        (eps n * (2 : ℝ) ^ (n - T.card)) := by
    have hterm : ∀ S : Finset (Fin n),
        (if S ∈ I then 0 else eps n *
          ∑ x : Fin n → Bool, if ∀ i ∈ T, x i = true then ∏ j ∈ S, chi j x else 0) =
        if S ∉ I ∧ S ⊆ T then eps n * (2 : ℝ) ^ (n - T.card) else 0 := by
      intro S
      rw [orthog T S]
      by_cases hSI : S ∈ I <;> by_cases hST : S ⊆ T <;> simp [hSI, hST]
    rw [Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hSsum]
  have hle : T.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ T
  have hpow : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (n - T.card) = (1 / 2 : ℝ) ^ T.card := by
    have hadd : T.card + (n - T.card) = n := Nat.add_sub_of_le hle
    rw [show (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (T.card + (n - T.card)) by rw [hadd], pow_add]
    have hcancel : (1 / 2 : ℝ) ^ (n - T.card) * (2 : ℝ) ^ (n - T.card) = 1 := by
      rw [← mul_pow]
      norm_num
    calc (1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ (n - T.card) * (2 : ℝ) ^ (n - T.card)
        = (1 / 2 : ℝ) ^ T.card * ((1 / 2 : ℝ) ^ (n - T.card) * (2 : ℝ) ^ (n - T.card)) := by ring
      _ = (1 / 2 : ℝ) ^ T.card := by rw [hcancel, mul_one]
  calc (1 / 2 : ℝ) ^ n *
        ((2 : ℝ) ^ (n - T.card) +
          ↑(Finset.filter (fun S => S ∉ I ∧ S ⊆ T) Finset.univ).card *
            (eps n * (2 : ℝ) ^ (n - T.card)))
      = ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (n - T.card)) *
          (1 + eps n * ↑(Finset.filter (fun S => S ∉ I ∧ S ⊆ T) Finset.univ).card) := by ring
    _ = (1 / 2 : ℝ) ^ T.card *
          (1 + eps n * ↑(Finset.filter (fun S => S ∉ I ∧ S ⊆ T) Finset.univ).card) := by rw [hpow]

theorem proof_main : ∀ (n : ℕ) (I : Set (Finset (Fin n))),
    (∀ S ∈ I, ∀ T : Finset (Fin n), T ⊆ S → T ∈ I) →
    (∀ S : Finset (Fin n), S.card ≤ 1 → S ∈ I) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A : Fin n → Set Ω),
      IsProbabilityMeasure μ ∧ (∀ i, MeasurableSet (A i)) ∧ Function.Injective A ∧
      (∀ i, 0 < μ (A i) ∧ μ (A i) < 1) ∧
      ∀ S : Finset (Fin n), S ∈ I ↔ iIndepSet (fun i : S => A i.1) μ := by
  intro n I hdown hsingle
  let A : Fin n → Set (Fin n → Bool) := fun i => {x | x i = true}
  have hprob : IsProbabilityMeasure (mu I) := by
    refine ⟨?_⟩
    have huniv : Set.univ = ⋂ i ∈ (∅ : Finset (Fin n)), A i := by simp
    rw [huniv]
    have h0 := mu_biInter I ∅
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S ∉ I ∧ S ⊆ ∅) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hnot hsub
      rw [Finset.subset_empty.mp hsub] at hnot
      exact hnot (hsingle ∅ (by simp))
    rw [h0, hfilt]
    simp
  have hmeas : ∀ i, MeasurableSet (A i) := fun i => measurableSet_coord i
  have hinj : Function.Injective A := by
    intro i j hij
    by_contra hne
    have hmem : (fun k : Fin n => decide (k = i)) ∈ A i := by simp [A]
    rw [hij] at hmem
    simp only [A, Set.mem_ofPred_eq, decide_eq_true_eq] at hmem
    exact hne hmem.symm
  have hsingle_meas : ∀ i : Fin n, mu I (A i) = ENNReal.ofReal (1 / 2) := by
    intro i
    have hset : A i = ⋂ j ∈ ({i} : Finset (Fin n)), A j := by simp
    rw [hset]
    have h1 := mu_biInter I {i}
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S ∉ I ∧ S ⊆ {i}) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hnot hsub
      have hcard : S.card ≤ 1 := by
        calc S.card ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton i
      exact hnot (hsingle S hcard)
    rw [h1, hfilt]
    simp
  have hnontriv : ∀ i : Fin n, 0 < mu I (A i) ∧ mu I (A i) < 1 := by
    intro i
    rw [hsingle_meas i]
    constructor
    · simp
    · rw [ENNReal.ofReal_lt_one]
      norm_num
  refine ⟨Fin n → Bool, inferInstance, mu I, A, hprob, hmeas, hinj, hnontriv, ?_⟩
  intro S
  rw [iIndepSet_iff_meas_biInter (fun i : S => hmeas i.1)]
  constructor
  · intro hS t
    let T : Finset (Fin n) := t.image Subtype.val
    have hinter : (⋂ i ∈ t, A i.1) = ⋂ j ∈ T, A j := by
      ext x
      simp [T]
    have hfilt : (Finset.univ.filter fun U : Finset (Fin n) => U ∉ I ∧ U ⊆ T) = ∅ := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hnot hsub
      have hTS : T ⊆ S := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨⟨k, hk⟩, _, rfl⟩
        exact hk
      exact hnot (hdown S hS U (hsub.trans hTS))
    have hTcard : T.card = t.card := Finset.card_image_of_injective t Subtype.coe_injective
    rw [hinter]
    have hL := mu_biInter I T
    simp only [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, mul_one, hTcard] at hL
    rw [hL]
    have hR : (∏ i ∈ t, mu I (A i.1)) = ∏ _i ∈ t, ENNReal.ofReal (1 / 2) :=
      Finset.prod_congr rfl fun i _ => hsingle_meas i.1
    rw [hR, Finset.prod_const, ← ENNReal.ofReal_pow (by norm_num)]
  · intro hindep
    have hS := hindep (Finset.univ : Finset S)
    have hinter : (⋂ i ∈ (Finset.univ : Finset S), A i.1) = ⋂ j ∈ S, A j := by
      ext x
      simp
    have hR : (∏ i ∈ (Finset.univ : Finset S), mu I (A i.1)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ S.card) := by
      have h1 : (∏ i ∈ (Finset.univ : Finset S), mu I (A i.1)) =
          ∏ _i ∈ (Finset.univ : Finset S), ENNReal.ofReal (1 / 2) :=
        Finset.prod_congr rfl fun i _ => hsingle_meas i.1
      rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        ← ENNReal.ofReal_pow (by norm_num)]
    rw [hinter, hR, mu_biInter I S] at hS
    have hreal : (1 / 2 : ℝ) ^ S.card *
        (1 + eps n * ((Finset.univ.filter fun U : Finset (Fin n) => U ∉ I ∧ U ⊆ S).card : ℝ)) =
        (1 / 2 : ℝ) ^ S.card := by
      have heps := (eps_pos n).le
      exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hS
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ S.card := by positivity
    have hzero : eps n * ((Finset.univ.filter fun U : Finset (Fin n) => U ∉ I ∧ U ⊆ S).card : ℝ) = 0 := by
      have h1 := mul_left_cancel₀ hpow_pos.ne' (hreal.trans (mul_one _).symm)
      linarith
    have hcard0 : (Finset.univ.filter fun U : Finset (Fin n) => U ∉ I ∧ U ⊆ S).card = 0 := by
      rcases mul_eq_zero.mp hzero with heps | hcnt
      · exact absurd heps (eps_pos n).ne'
      · exact_mod_cast hcnt
    have hempty := Finset.card_eq_zero.mp hcard0
    by_contra hnot
    have hmem : S ∈ Finset.univ.filter fun U : Finset (Fin n) => U ∉ I ∧ U ⊆ S := by
      simp [hnot]
    rw [hempty] at hmem
    simp at hmem

end OMA.P_mo_185796

theorem OMA.solution : type_of% @OMA.S_mo_185796.main :=
  OMA.P_mo_185796.proof_main
