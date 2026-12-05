import OMAStatements.S_arxiv_2604_09939
import Mathlib

namespace OMA.P_arxiv_2604_09939

open OMA.S_arxiv_2604_09939
open scoped BigOperators ENNReal Classical BoundedContinuousFunction

/-! ### Part 1: Elementary Normed Lattice Inequalities -/

private lemma nl_add_le_add_right (X : NormedLattice) {a b : X.carrier}
    (h : letI := X.instLattice; a ≤ b) (c : X.carrier) :
    letI := X.instNormedAddCommGroup
    letI := X.instLattice
    a + c ≤ b + c := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  rw [add_comm a c, add_comm b c]
  exact X.add_le_add_left a b h c

private lemma nl_add_le_add (X : NormedLattice) {a b c d : X.carrier}
    (h1 : letI := X.instLattice; a ≤ b) (h2 : letI := X.instLattice; c ≤ d) :
    letI := X.instNormedAddCommGroup
    letI := X.instLattice
    a + c ≤ b + d := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  exact le_trans (nl_add_le_add_right X h1 c) (X.add_le_add_left c d h2 b)

private lemma nl_neg_le_neg (X : NormedLattice) {a b : X.carrier}
    (h : letI := X.instLattice; a ≤ b) :
    letI := X.instNormedAddCommGroup
    letI := X.instLattice;
    -b ≤ -a := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  have h1 := X.add_le_add_left a b h (-(a + b))
  have h2 : -(a + b) + a = -b := by abel
  have h3 : -(a + b) + b = -a := by abel
  rwa [h2, h3] at h1

private lemma nl_sub_le_sub (X : NormedLattice) {a b c d : X.carrier}
    (h1 : letI := X.instLattice; a ≤ b) (h2 : letI := X.instLattice; c ≤ d) :
    letI := X.instNormedAddCommGroup
    letI := X.instLattice
    a - d ≤ b - c := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact nl_add_le_add X h1 (nl_neg_le_neg X h2)

private lemma nl_le_of_sub_nonpos (X : NormedLattice) {a b : X.carrier}
    (h : letI := X.instNormedAddCommGroup; letI := X.instLattice; a - b ≤ 0) :
    letI := X.instLattice; a ≤ b := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  have h1 := nl_add_le_add_right X h b
  simpa using h1

private lemma nl_sub_nonpos_of_le (X : NormedLattice) {a b : X.carrier}
    (h : letI := X.instLattice; a ≤ b) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice; a - b ≤ 0 := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  have h1 := nl_add_le_add_right X h (-b)
  simpa [sub_eq_add_neg] using h1

private lemma nl_le_abs (X : NormedLattice) (x : X.carrier) :
    letI := X.instLattice; x ≤ nlAbs X x := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  exact le_sup_left

private lemma nl_neg_le_abs (X : NormedLattice) (x : X.carrier) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice; -x ≤ nlAbs X x := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  exact le_sup_right

private lemma nl_abs_nonneg (X : NormedLattice) (x : X.carrier) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice; 0 ≤ nlAbs X x := by
  let := X.instNormedAddCommGroup
  let := X.instNormedSpace
  let := X.instLattice
  have h1 : (0 : X.carrier) ≤ nlAbs X x + nlAbs X x := by
    have h0 : (0 : X.carrier) = x + (-x) := (add_neg_cancel x).symm
    rw [h0]
    exact nl_add_le_add X (nl_le_abs X x) (nl_neg_le_abs X x)
  have h2 : (2 : ℝ) • (0 : X.carrier) ≤ (2 : ℝ) • nlAbs X x := by
    simpa [two_smul] using h1
  have h3 := X.smul_le_smul_of_nonneg (1 / 2 : ℝ) (by norm_num) _ _ h2
  simpa [smul_smul] using h3

private lemma nl_abs_of_nonneg (X : NormedLattice) {x : X.carrier}
    (hx : letI := X.instNormedAddCommGroup; letI := X.instLattice; 0 ≤ x) :
    nlAbs X x = x := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  have hneg : -x ≤ 0 := by simpa using nl_neg_le_neg X hx
  exact sup_eq_left.mpr (le_trans hneg hx)

private lemma nl_abs_abs (X : NormedLattice) (x : X.carrier) :
    nlAbs X (nlAbs X x) = nlAbs X x :=
  nl_abs_of_nonneg X (nl_abs_nonneg X x)

private lemma nl_norm_abs (X : NormedLattice) (x : X.carrier) :
    letI := X.instNormedAddCommGroup; ‖nlAbs X x‖ = ‖x‖ := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  refine le_antisymm ?_ ?_
  · apply X.norm_le_of_abs_le
    change nlAbs X (nlAbs X x) ≤ nlAbs X x
    rw [nl_abs_abs]
  · apply X.norm_le_of_abs_le
    change nlAbs X x ≤ nlAbs X (nlAbs X x)
    rw [nl_abs_abs]

private lemma nl_norm_le_of_nonneg_le (X : NormedLattice) {a b : X.carrier}
    (ha : letI := X.instNormedAddCommGroup; letI := X.instLattice; 0 ≤ a)
    (hab : letI := X.instLattice; a ≤ b) :
    letI := X.instNormedAddCommGroup; ‖a‖ ≤ ‖b‖ := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  apply X.norm_le_of_abs_le
  change nlAbs X a ≤ nlAbs X b
  rw [nl_abs_of_nonneg X ha, nl_abs_of_nonneg X (le_trans ha hab)]
  exact hab

private lemma nl_abs_add_le (X : NormedLattice) (a b : X.carrier) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice
    nlAbs X (a + b) ≤ nlAbs X a + nlAbs X b := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  change (a + b) ⊔ -(a + b) ≤ nlAbs X a + nlAbs X b
  refine sup_le (nl_add_le_add X (nl_le_abs X a) (nl_le_abs X b)) ?_
  rw [neg_add]
  exact nl_add_le_add X (nl_neg_le_abs X a) (nl_neg_le_abs X b)

private lemma nl_abs_smul (X : NormedLattice) {r : ℝ} (hr : 0 ≤ r) (x : X.carrier) :
    letI := X.instNormedSpace
    nlAbs X (r • x) = r • nlAbs X x := by
  let := X.instNormedAddCommGroup
  let := X.instNormedSpace
  let := X.instLattice
  by_cases hr0 : r = 0
  · subst hr0; simp [nlAbs]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    refine le_antisymm ?_ ?_
    · refine sup_le (X.smul_le_smul_of_nonneg r hr _ _ (nl_le_abs X x)) ?_
      rw [← smul_neg]
      exact X.smul_le_smul_of_nonneg r hr _ _ (nl_neg_le_abs X x)
    · have h1 : x ≤ r⁻¹ • nlAbs X (r • x) := by
        have := X.smul_le_smul_of_nonneg r⁻¹ (inv_nonneg.mpr hr) _ _ (nl_le_abs X (r • x))
        simpa [smul_smul, inv_mul_cancel₀ hr0] using this
      have h2 : -x ≤ r⁻¹ • nlAbs X (r • x) := by
        have := X.smul_le_smul_of_nonneg r⁻¹ (inv_nonneg.mpr hr) _ _ (nl_neg_le_abs X (r • x))
        simpa [← smul_neg, smul_smul, inv_mul_cancel₀ hr0] using this
      have h3 : nlAbs X x ≤ r⁻¹ • nlAbs X (r • x) := sup_le h1 h2
      have h4 := X.smul_le_smul_of_nonneg r hr _ _ h3
      simpa [smul_smul, mul_inv_cancel₀ hr0] using h4

private lemma nl_pos_nonneg (X : NormedLattice) (x : X.carrier) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice; 0 ≤ nlPos X x := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  exact le_sup_right

private lemma nl_pos_le_abs (X : NormedLattice) (x : X.carrier) :
    letI := X.instLattice; nlPos X x ≤ nlAbs X x := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  exact sup_le (nl_le_abs X x) (nl_abs_nonneg X x)

private lemma nl_norm_pos_le (X : NormedLattice) (x : X.carrier) :
    letI := X.instNormedAddCommGroup; ‖nlPos X x‖ ≤ ‖x‖ := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  rw [← nl_norm_abs X x]
  exact nl_norm_le_of_nonneg_le X (nl_pos_nonneg X x) (nl_pos_le_abs X x)

private lemma nl_pos_mono (X : NormedLattice) {a b : X.carrier}
    (h : letI := X.instLattice; a ≤ b) :
    letI := X.instLattice; nlPos X a ≤ nlPos X b := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  exact sup_le_sup_right h 0

private lemma nl_pos_sub_le (X : NormedLattice) (a b c : X.carrier) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice
    nlPos X (a - c) ≤ nlPos X (a - b) + nlPos X (b - c) := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  refine sup_le ?_ (by
    have := nl_add_le_add X (nl_pos_nonneg X (a - b)) (nl_pos_nonneg X (b - c))
    simpa using this)
  have heq : a - c = (a - b) + (b - c) := by abel
  rw [heq]
  exact nl_add_le_add X le_sup_left le_sup_left

private lemma nl_sum_le_sum {ι : Type*} (X : NormedLattice) (s : Finset ι)
    (f g : ι → X.carrier) (h : letI := X.instLattice; ∀ i ∈ s, f i ≤ g i) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact nl_add_le_add X (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma nl_abs_sum_le {ι : Type*} (X : NormedLattice) (s : Finset ι) (f : ι → X.carrier) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice
    nlAbs X (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nlAbs X (f i) := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  induction s using Finset.induction_on with
  | empty => simp [nlAbs]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (nl_abs_add_le X _ _) (X.add_le_add_left _ _ ih _)

private lemma nl_sum_nonneg {ι : Type*} (X : NormedLattice) (s : Finset ι) (f : ι → X.carrier)
    (h : letI := X.instNormedAddCommGroup; letI := X.instLattice; ∀ i ∈ s, 0 ≤ f i) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice
    0 ≤ ∑ i ∈ s, f i := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  have := nl_sum_le_sum X s (fun _ => 0) f h
  simpa using this

private lemma nl_smul_le_smul_right (X : NormedLattice) {r s : ℝ} (hrs : r ≤ s)
    {x : X.carrier} (hx : letI := X.instNormedAddCommGroup; letI := X.instLattice; 0 ≤ x) :
    letI := X.instNormedSpace; letI := X.instLattice
    r • x ≤ s • x := by
  let := X.instNormedAddCommGroup
  let := X.instNormedSpace
  let := X.instLattice
  have h1 : 0 ≤ (s - r) • x := by
    have := X.smul_le_smul_of_nonneg (s - r) (sub_nonneg.mpr hrs) 0 x hx
    simpa using this
  have h2 := X.add_le_add_left 0 ((s - r) • x) h1 (r • x)
  have h3 : r • x + (s - r) • x = s • x := by rw [← add_smul, add_sub_cancel]
  simpa [h3] using h2

private lemma nl_isOrderBounded_iff_abs (X : NormedLattice) (x : ℕ → X.carrier) :
    letI := X.instNormedAddCommGroup; letI := X.instLattice
    IsOrderBounded X x ↔ ∃ w : X.carrier, 0 ≤ w ∧ ∀ n : ℕ, nlAbs X (x n) ≤ w := by
  let := X.instNormedAddCommGroup
  let := X.instLattice
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨nlAbs X u + nlAbs X v, ?_, fun n => ?_⟩
    · have := nl_add_le_add X (nl_abs_nonneg X u) (nl_abs_nonneg X v); simpa using this
    · refine sup_le ?_ ?_
      · have h1 : x n ≤ nlAbs X v := le_trans (huv n).2 (nl_le_abs X v)
        have h2 := nl_add_le_add X (nl_abs_nonneg X u) h1
        simpa using h2
      · have h1 : -x n ≤ nlAbs X u := le_trans (nl_neg_le_neg X (huv n).1) (nl_neg_le_abs X u)
        have h2 := nl_add_le_add X h1 (nl_abs_nonneg X v)
        simpa using h2
  · rintro ⟨w, _, hw⟩
    refine ⟨-w, w, fun n => ⟨?_, le_trans (nl_le_abs X (x n)) (hw n)⟩⟩
    have h1 := nl_neg_le_neg X (le_trans (nl_neg_le_abs X (x n)) (hw n))
    simpa using h1

/-- Extract a fast Cauchy subsequence with `‖x (φ (k + 1)) - x (φ k)‖ ≤ (1/4)^k`. -/
private lemma exists_fast_cauchy_subseq (X : NormedLattice) (x : ℕ → X.carrier)
    (hx : letI := X.instNormedAddCommGroup; CauchySeq x) :
    letI := X.instNormedAddCommGroup
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ‖x (φ (k + 1)) - x (φ k)‖ ≤ (1 / 4 : ℝ) ^ k := by
  let := X.instNormedAddCommGroup
  rw [Metric.cauchySeq_iff] at hx
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖x m - x n‖ < (1 / 4 : ℝ) ^ k := by
    intro k
    obtain ⟨N, hN⟩ := hx ((1 / 4 : ℝ) ^ k) (by positivity)
    exact ⟨N, fun m hm n hn => by simpa [dist_eq_norm] using hN m hm n hn⟩
  let N : ℕ → ℕ := fun k => Classical.choose (hN k)
  have hN_spec : ∀ k m n, N k ≤ m → N k ≤ n → ‖x m - x n‖ < (1 / 4 : ℝ) ^ k :=
    fun k m n hm hn => Classical.choose_spec (hN k) m hm n hn
  let φ : ℕ → ℕ := fun k => Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1))) k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_ge : ∀ k : ℕ, N k ≤ φ k := by
    intro k
    cases k with
    | zero => exact le_refl _
    | succ k => exact le_max_right _ _
  refine ⟨φ, hφ_mono, fun k => ?_⟩
  have h1 : N k ≤ φ (k + 1) := le_trans (hφ_ge k) (le_of_lt (hφ_mono (Nat.lt_succ_self k)))
  exact le_of_lt (hN_spec k (φ (k + 1)) (φ k) h1 (hφ_ge k))

private lemma nl_cauchySeq_sum_of_summable (X : NormedLattice) (f : ℕ → X.carrier)
    (hf : letI := X.instNormedAddCommGroup; Summable (fun k => ‖f k‖)) :
    letI := X.instNormedAddCommGroup
    CauchySeq (fun m : ℕ => ∑ k ∈ Finset.range m, f k) := by
  let _ := X.instNormedAddCommGroup
  have ht : CauchySeq (fun m : ℕ => ∑ k ∈ Finset.range m, ‖f k‖) :=
    hf.hasSum.tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hle : ∀ a b : ℕ, a ≤ b → ‖(∑ k ∈ Finset.range b, f k) - ∑ k ∈ Finset.range a, f k‖ ≤
      |((∑ k ∈ Finset.range b, ‖f k‖) - ∑ k ∈ Finset.range a, ‖f k‖)| := by
    intro a b hab
    have h1 : (∑ k ∈ Finset.range b, f k) - ∑ k ∈ Finset.range a, f k = ∑ k ∈ Finset.Ico a b, f k := by
      rw [Finset.sum_Ico_eq_sub _ hab]
    have h2 : (∑ k ∈ Finset.range b, ‖f k‖) - ∑ k ∈ Finset.range a, ‖f k‖ = ∑ k ∈ Finset.Ico a b, ‖f k‖ := by
      rw [Finset.sum_Ico_eq_sub _ hab]
    rw [h1, h2, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    exact norm_sum_le _ _
  rcases le_total m n with hmn | hnm
  · rw [norm_sub_rev]
    exact lt_of_le_of_lt (hle m n hmn) (by simpa [Real.dist_eq] using hN n hn m hm)
  · exact lt_of_le_of_lt (hle n m hnm) (by simpa [Real.dist_eq] using hN m hm n hn)

/-! ### Part 2: Proposition 2 (Characterizations of Majorizing in Norm Completion) -/

private lemma prop2_majorizing_equiv (X : NormedLattice) :
    letI := X.instNormedAddCommGroup
    letI := X.instLattice
    (IsMajorizingInCompletion X ↔
      ∀ x : ℕ → X.carrier, CauchySeq x → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsOrderBounded X (x ∘ φ)) ∧
    (IsMajorizingInCompletion X ↔
      ∀ x : ℕ → X.carrier, Monotone x → CauchySeq x → IsOrderBounded X x) ∧
    (IsMajorizingInCompletion X ↔
      ∀ x : ℕ → X.carrier, Summable (fun n => ‖x n‖) → IsOrderBounded X x) := by
  let := X.instNormedAddCommGroup
  let := X.instNormedSpace
  let := X.instLattice
  -- (1) → (3)
  have h13 : IsMajorizingInCompletion X →
      ∀ x : ℕ → X.carrier, Monotone x → CauchySeq x → IsOrderBounded X x := by
    intro hMaj x hmono hcauchy
    obtain ⟨u, hu⟩ := hMaj x hcauchy
    refine ⟨x 0, u, fun m => ⟨hmono (Nat.zero_le m), ?_⟩⟩
    have hnorm0 : ‖nlPos X (x m - u)‖ = 0 := by
      have hle : ∀ n ≥ m, ‖nlPos X (x m - u)‖ ≤ ‖nlPos X (x n - u)‖ := by
        intro n hmn
        exact nl_norm_le_of_nonneg_le X (nl_pos_nonneg X _)
          (nl_pos_mono X (nl_sub_le_sub X (hmono hmn) (le_refl u)))
      have hle0 : ‖nlPos X (x m - u)‖ ≤ 0 :=
        ge_of_tendsto hu (Filter.eventually_atTop.mpr ⟨m, hle⟩)
      exact le_antisymm hle0 (norm_nonneg _)
    have hpos0 : nlPos X (x m - u) = 0 := norm_eq_zero.mp hnorm0
    have hsub0 : x m - u ≤ 0 := by rw [← hpos0]; exact le_sup_left
    exact nl_le_of_sub_nonpos X hsub0
  -- (3) → (2)
  have h32 : (∀ x : ℕ → X.carrier, Monotone x → CauchySeq x → IsOrderBounded X x) →
      (∀ x : ℕ → X.carrier, CauchySeq x → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsOrderBounded X (x ∘ φ)) := by
    intro h3 x hcauchy
    obtain ⟨φ, hφ_mono, hφ_fast⟩ := exists_fast_cauchy_subseq X x hcauchy
    let s : ℕ → X.carrier := fun m => ∑ k ∈ Finset.range m, nlAbs X (x (φ (k + 1)) - x (φ k))
    have hs_mono : Monotone s := by
      refine monotone_nat_of_le_succ (fun m => ?_)
      dsimp only [s]
      rw [Finset.sum_range_succ]
      have := X.add_le_add_left 0 _ (nl_abs_nonneg X (x (φ (m + 1)) - x (φ m))) (∑ k ∈ Finset.range m, nlAbs X (x (φ (k + 1)) - x (φ k)))
      simpa using this
    have hs_cauchy : CauchySeq s := by
      refine nl_cauchySeq_sum_of_summable X (fun k => nlAbs X (x (φ (k + 1)) - x (φ k))) ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
      rw [nl_norm_abs]
      exact hφ_fast k
    obtain ⟨_, w, hw⟩ := h3 s hs_mono hs_cauchy
    refine ⟨φ, hφ_mono, x (φ 0) - w, x (φ 0) + w, fun m => ?_⟩
    have htel : x (φ m) - x (φ 0) = ∑ k ∈ Finset.range m, (x (φ (k + 1)) - x (φ k)) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; abel
    have habs : nlAbs X (x (φ m) - x (φ 0)) ≤ w :=
      le_trans (by rw [htel]; exact nl_abs_sum_le X _ _) (hw m).2
    constructor
    · have h1 : -(x (φ m) - x (φ 0)) ≤ w := le_trans (nl_neg_le_abs X _) habs
      have h2 := nl_add_le_add_right X (nl_neg_le_neg X h1) (x (φ 0))
      have h3' : -w + x (φ 0) = x (φ 0) - w := by abel
      have h4' : - -(x (φ m) - x (φ 0)) + x (φ 0) = x (φ m) := by abel
      rwa [h3', h4'] at h2
    · have h1 : x (φ m) - x (φ 0) ≤ w := le_trans (nl_le_abs X _) habs
      have h2 := nl_add_le_add_right X h1 (x (φ 0))
      have h3' : x (φ m) - x (φ 0) + x (φ 0) = x (φ m) := by abel
      have h4' : w + x (φ 0) = x (φ 0) + w := by abel
      rwa [h3', h4'] at h2
  -- (2) → (3)
  have h23 : (∀ x : ℕ → X.carrier, CauchySeq x → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsOrderBounded X (x ∘ φ)) →
      (∀ x : ℕ → X.carrier, Monotone x → CauchySeq x → IsOrderBounded X x) := by
    intro h2 x hmono hcauchy
    obtain ⟨φ, hφ, u, v, huv⟩ := h2 x hcauchy
    exact ⟨x 0, v, fun n => ⟨hmono (Nat.zero_le n), le_trans (hmono (hφ.id_le n)) (huv n).2⟩⟩
  -- (3) → (4)
  have h34 : (∀ x : ℕ → X.carrier, Monotone x → CauchySeq x → IsOrderBounded X x) →
      (∀ x : ℕ → X.carrier, Summable (fun n => ‖x n‖) → IsOrderBounded X x) := by
    intro h3 x hsum
    let s : ℕ → X.carrier := fun m => ∑ k ∈ Finset.range m, nlAbs X (x k)
    have hs_mono : Monotone s := by
      refine monotone_nat_of_le_succ (fun m => ?_)
      dsimp only [s]; rw [Finset.sum_range_succ]
      have := X.add_le_add_left 0 _ (nl_abs_nonneg X (x m)) (∑ k ∈ Finset.range m, nlAbs X (x k))
      simpa using this
    have hs_cauchy : CauchySeq s := by
      refine nl_cauchySeq_sum_of_summable X (fun k => nlAbs X (x k)) ?_
      convert hsum using 1
      funext k
      exact nl_norm_abs X (x k)
    obtain ⟨_, w, hw⟩ := h3 s hs_mono hs_cauchy
    have hw0 : 0 ≤ w := le_trans (by simp [s]) (hw 0).2
    rw [nl_isOrderBounded_iff_abs]
    refine ⟨w, hw0, fun n => ?_⟩
    have hle : nlAbs X (x n) ≤ s (n + 1) := by
      dsimp only [s]; rw [Finset.sum_range_succ]
      have := nl_add_le_add_right X (nl_sum_nonneg X (Finset.range n) _ (fun k _ => nl_abs_nonneg X (x k))) (nlAbs X (x n))
      simpa using this
    exact le_trans hle (hw (n + 1)).2
  -- (4) → (1)
  have h41 : (∀ x : ℕ → X.carrier, Summable (fun n => ‖x n‖) → IsOrderBounded X x) →
      IsMajorizingInCompletion X := by
    intro h4 x hcauchy
    obtain ⟨φ, hφ_mono, hφ_fast⟩ := exists_fast_cauchy_subseq X x hcauchy
    let y : ℕ → X.carrier := fun k => (2 : ℝ) ^ k • nlAbs X (x (φ (k + 1)) - x (φ k))
    have hy_sum : Summable (fun k => ‖y k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), nl_norm_abs]
      calc (2 : ℝ) ^ k * ‖x (φ (k + 1)) - x (φ k)‖
          ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_left (hφ_fast k) (by positivity)
        _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    obtain ⟨_, w, hw⟩ := h4 y hy_sum
    have hw0 : 0 ≤ w := by
      have hy0 : 0 ≤ y 0 := by simpa [y] using nl_abs_nonneg X (x (φ 1) - x (φ 0))
      exact le_trans hy0 (hw 0).2
    let u : X.carrier := x (φ 0) + (2 : ℝ) • w
    have hsub_le : ∀ m : ℕ, x (φ m) ≤ u := by
      intro m
      have htel : x (φ m) - x (φ 0) = ∑ k ∈ Finset.range m, (x (φ (k + 1)) - x (φ k)) := by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ← ih]; abel
      have hterm : ∀ k ∈ Finset.range m, x (φ (k + 1)) - x (φ k) ≤ ((1 / 2 : ℝ) ^ k) • w := by
        intro k _
        have h1 := X.smul_le_smul_of_nonneg ((1 / 2 : ℝ) ^ k) (by positivity) _ _ (hw k).2
        have h2 : ((1 / 2 : ℝ) ^ k) • y k = nlAbs X (x (φ (k + 1)) - x (φ k)) := by
          dsimp only [y]; rw [smul_smul, ← mul_pow]; norm_num
        rw [h2] at h1
        exact le_trans (nl_le_abs X _) h1
      have hsum_le : x (φ m) - x (φ 0) ≤ (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) • w := by
        rw [htel, Finset.sum_smul]
        exact nl_sum_le_sum X _ _ _ hterm
      have hgeom : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        have heq : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
        linarith
      have hle2w : x (φ m) - x (φ 0) ≤ (2 : ℝ) • w :=
        le_trans hsum_le (nl_smul_le_smul_right X hgeom hw0)
      have hadd := X.add_le_add_left _ _ hle2w (x (φ 0))
      simpa [u, sub_eq_add_neg] using hadd
    refine ⟨u, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hpos_le : nlPos X (x n - u) ≤ nlPos X (x n - x (φ N)) := by
      have h1 := nl_pos_sub_le X (x n) (x (φ N)) u
      have h2 : nlPos X (x (φ N) - u) = 0 :=
        sup_eq_right.mpr (nl_sub_nonpos_of_le X (hsub_le N))
      rw [h2, add_zero] at h1
      exact h1
    calc ‖nlPos X (x n - u)‖
        ≤ ‖nlPos X (x n - x (φ N))‖ := nl_norm_le_of_nonneg_le X (nl_pos_nonneg X _) hpos_le
      _ ≤ ‖x n - x (φ N)‖ := nl_norm_pos_le X _
      _ < ε := by simpa [dist_eq_norm] using hN n hn (φ N) (hφ_mono.id_le N)
  exact ⟨⟨fun h => h32 (h13 h), fun h => h41 (h34 (h23 h))⟩,
    ⟨h13, fun h => h41 (h34 h)⟩,
    ⟨fun h => h34 (h13 h), h41⟩⟩

/-! ### Part 3: Proposition 3 (Norm-Null Order-Bounded Subsequences ↔ RU-Closed = Norm-Closed) -/

private lemma prop3_ru_closed_equiv (X : NormedLattice) :
    letI := X.instNormedAddCommGroup
    HasNullOrderBoundedSubseq X ↔ ∀ C : Set X.carrier, IsRUClosed X C → IsClosed C := by
  let := X.instNormedAddCommGroup
  let := X.instNormedSpace
  let := X.instLattice
  constructor
  · intro hNull C hCRU
    rw [← isSeqClosed_iff_isClosed]
    intro x a hxC hxa
    have hnorm0 : Filter.Tendsto (fun n => ‖x n - a‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hxa
    have hpick : ∀ k : ℕ, ∃ n : ℕ, ‖x n - a‖ < 1 / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) := by
      intro k
      rw [Metric.tendsto_atTop] at hnorm0
      obtain ⟨N, hN⟩ := hnorm0 (1 / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k)) (by positivity)
      exact ⟨N, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N (le_refl N)⟩
    let φ : ℕ → ℕ := fun k => Classical.choose (hpick k)
    have hφ_spec : ∀ k : ℕ, ‖x (φ k) - a‖ < 1 / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) :=
      fun k => Classical.choose_spec (hpick k)
    let y : ℕ → X.carrier := fun k => ((k + 1 : ℕ) : ℝ) • nlAbs X (x (φ k) - a)
    have hy_null : Filter.Tendsto (fun k => ‖y k‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), nl_norm_abs]
      have h1 := le_of_lt (hφ_spec k)
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      calc ((k + 1 : ℕ) : ℝ) * ‖x (φ k) - a‖
          ≤ ((k + 1 : ℕ) : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        _ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]; field_simp [ne_of_gt hpos]
    obtain ⟨ψ, hψ_mono, hψ_ob⟩ := hNull y hy_null
    rw [nl_isOrderBounded_iff_abs] at hψ_ob
    obtain ⟨u, hu0, hu⟩ := hψ_ob
    apply hCRU (fun k => x (φ (ψ k))) a (fun k => hxC _)
    refine ⟨u, hu0, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk => ?_⟩
    have hle_u : y (ψ k) ≤ u := le_trans (nl_le_abs X _) (hu k)
    have hψk_ge : N ≤ ψ k := le_trans hk (hψ_mono.id_le k)
    have hpos : (0 : ℝ) < ((ψ k + 1 : ℕ) : ℝ) := by positivity
    have hinv_le : 1 / ((ψ k + 1 : ℕ) : ℝ) ≤ ε := by
      rw [div_le_iff₀ hpos]
      have h1 : 1 < ε * (N : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN; linarith
      have h2 : (N : ℝ) ≤ ((ψ k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ ψ k + 1)
      nlinarith
    have h1 := X.smul_le_smul_of_nonneg (1 / ((ψ k + 1 : ℕ) : ℝ)) (by positivity) _ _ hle_u
    have h2 : (1 / ((ψ k + 1 : ℕ) : ℝ)) • y (ψ k) = nlAbs X (x (φ (ψ k)) - a) := by
      dsimp only [y]; rw [smul_smul, one_div_mul_cancel (ne_of_gt hpos), one_smul]
    rw [h2] at h1
    exact le_trans h1 (nl_smul_le_smul_right X hinv_le hu0)
  · intro hRU x hnull
    by_contra hno
    -- Every `x n = 0` can occur only finitely many times
    have hfin0 : { n : ℕ | x n = 0 }.Finite := by
      by_contra hinf
      have hinf' : { n : ℕ | x n = 0 }.Infinite := hinf
      let φ := Nat.nth (fun n => x n = 0)
      have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf'
      have hφ_eq : ∀ k, x (φ k) = 0 := fun k => Nat.nth_mem_of_infinite hinf' k
      exact hno ⟨φ, hφ_mono, 0, 0, fun k => by simp [hφ_eq]⟩
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, x n ≠ 0 := by
      obtain ⟨N₀, hN₀⟩ := hfin0.bddAbove
      refine ⟨N₀ + 1, fun n hn h0 => ?_⟩
      have := hN₀ h0; omega
    let C : Set X.carrier := Set.range (fun k : ℕ => x (N₀ + k))
    have hC_ru : IsRUClosed X C := by
      intro y lim hyC ⟨u, hu0, hru⟩
      obtain ⟨M, hM⟩ := hru 1 zero_lt_one
      -- All `y m` (`m ≥ M`) lie in the order interval `[lim - u, lim + u]`
      -- Show the set of indices `k` with `x (N₀ + k) ∈ [lim - u, lim + u]` is finite!
      have hfin_idx : { k : ℕ | nlAbs X (x (N₀ + k) - lim) ≤ u }.Finite := by
        by_contra hinf
        have hinf' : { k : ℕ | nlAbs X (x (N₀ + k) - lim) ≤ u }.Infinite := hinf
        let ψ := Nat.nth (fun k => nlAbs X (x (N₀ + k) - lim) ≤ u)
        have hψ_mono : StrictMono ψ := Nat.nth_strictMono hinf'
        have hψ_mem : ∀ j, nlAbs X (x (N₀ + ψ j) - lim) ≤ u :=
          fun j => Nat.nth_mem_of_infinite hinf' j
        refine hno ⟨fun j => N₀ + ψ j, fun i j hij => Nat.add_lt_add_left (hψ_mono hij) N₀,
          lim - u, lim + u, fun j => ?_⟩
        have habs := hψ_mem j
        constructor
        · have h1 := nl_neg_le_neg X (le_trans (nl_neg_le_abs X _) habs)
          have h2 := nl_add_le_add_right X h1 lim
          have h3 : -u + lim = lim - u := by abel
          have h4 : - -(x (N₀ + ψ j) - lim) + lim = x (N₀ + ψ j) := by abel
          rwa [h3, h4] at h2
        · have h1 := nl_add_le_add_right X (le_trans (nl_le_abs X _) habs) lim
          have h2 : x (N₀ + ψ j) - lim + lim = x (N₀ + ψ j) := by abel
          have h3 : u + lim = lim + u := by abel
          rwa [h2, h3] at h1
      -- Hence `{ y m | m ≥ M }` is a subset of the finite set `(fun k => x (N₀ + k)) '' { k | ... }`!
      have hsub : Set.range (fun m : ℕ => y (M + m)) ⊆ (fun k => x (N₀ + k)) '' { k : ℕ | nlAbs X (x (N₀ + k) - lim) ≤ u } := by
        rintro _ ⟨m, rfl⟩
        rcases hyC (M + m) with ⟨k, hk⟩
        dsimp only at hk
        refine ⟨k, ?_, hk⟩
        change nlAbs X (x (N₀ + k) - lim) ≤ u
        rw [hk]
        simpa using hM (M + m) (Nat.le_add_right M m)
      have hfin_rng : (Set.range (fun m : ℕ => y (M + m))).Finite :=
        (hfin_idx.image _).subset hsub
      -- By pigeonhole, some `c ∈ Set.range (fun m => y (M + m))` occurs infinitely often!
      obtain ⟨c, hc_mem, hc_inf⟩ : ∃ c ∈ Set.range (fun m : ℕ => y (M + m)),
          { m : ℕ | y (M + m) = c }.Infinite := by
        by_contra hall
        push Not at hall
        have huniv : (Set.univ : Set ℕ) = ⋃ c ∈ Set.range (fun m : ℕ => y (M + m)), { m : ℕ | y (M + m) = c } := by
          ext m
          simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq, true_iff]
          exact ⟨y (M + m), ⟨m, rfl⟩, rfl⟩
        have hfin_univ : (Set.univ : Set ℕ).Finite := by
          rw [huniv]
          exact hfin_rng.biUnion (fun c hc => hall c hc)
        exact Set.infinite_univ hfin_univ
      -- Show `lim = c` because `y (M + m) → lim` in norm!
      have hlim_eq : lim = c := by
        have hdist0 : ‖c - lim‖ = 0 := by
          refine le_antisymm ?_ (norm_nonneg _)
          by_contra hpos
          push Not at hpos
          set ε := ‖c - lim‖ / (2 * (‖u‖ + 1))
          have hε : 0 < ε := by positivity
          obtain ⟨K, hK⟩ := hru ε hε
          obtain ⟨m, hm_eq, hm_gt⟩ := hc_inf.exists_gt (K + M)
          have hle := hK (M + m) (by omega)
          rw [hm_eq] at hle
          have hnorm := nl_norm_le_of_nonneg_le X (nl_abs_nonneg X _) hle
          rw [nl_norm_abs, norm_smul, Real.norm_of_nonneg (le_of_lt hε)] at hnorm
          have hlt : ε * ‖u‖ < ‖c - lim‖ := by
            dsimp only [ε]
            have hu1 : 0 < ‖u‖ + 1 := by positivity
            have h1 : ‖c - lim‖ / (2 * (‖u‖ + 1)) * ‖u‖ = ‖c - lim‖ * (‖u‖ / (2 * (‖u‖ + 1))) := by ring
            rw [h1]
            have h2 : ‖u‖ / (2 * (‖u‖ + 1)) < 1 := by
              rw [div_lt_one (by positivity)]; linarith [norm_nonneg u]
            nlinarith
          linarith
        exact (sub_eq_zero.mp (norm_eq_zero.mp hdist0)).symm
      rw [hlim_eq]
      rcases hc_mem with ⟨m, rfl⟩
      exact hyC (M + m)
    have hC_closed : IsClosed C := hRU C hC_ru
    have h0_mem : (0 : X.carrier) ∈ C := by
      have hadd : Filter.Tendsto (fun k : ℕ => N₀ + k) Filter.atTop Filter.atTop := by
        simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat N₀
      apply hC_closed.mem_of_tendsto (f := fun k => x (N₀ + k)) (b := Filter.atTop)
      · rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa [Function.comp_def, sub_zero] using hnull.comp hadd
      · exact Filter.Eventually.of_forall (fun k => ⟨k, rfl⟩)
    rcases h0_mem with ⟨k, hk⟩
    exact hN₀ (N₀ + k) (Nat.le_add_right N₀ k) hk

/-! ### Part 4: Main Theorem 6 — Necessity (Non-Meager P-Ideal → Normed Lattice) -/

/-- The solid sublattice `X(I) = G + H ⊆ ℕ →ᵇ ℝ` associated to a non-meager P-ideal `I`. -/
private def idealMem (I : Set (Set ℕ)) (f : ℕ →ᵇ ℝ) : Prop :=
  ∃ g h : ℕ →ᵇ ℝ, Function.support (fun k => g k) ∈ I ∧
    Filter.Tendsto (fun k => (2 : ℝ) ^ k * h k) Filter.atTop (nhds 0) ∧
    f = g + h

private lemma idealMem_solid {I : Set (Set ℕ)} (hI : IsNonMeagerPIdeal I)
    {f f' : ℕ →ᵇ ℝ} (hf : idealMem I f) (hle : ∀ k : ℕ, |f' k| ≤ |f k|) :
    idealMem I f' := by
  rcases hf with ⟨g, h, hg_supp, hh_tend, rfl⟩
  let g' : ℕ →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun k => if g k ≠ 0 then f' k else 0, continuous_of_discreteTopology⟩
      (2 * ‖f'‖) (fun k₁ k₂ => by
        rw [Real.dist_eq]
        have hb : ∀ k, |if g k ≠ 0 then f' k else 0| ≤ ‖f'‖ := fun k => by
          split_ifs
          · simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f' k
          · simp [norm_nonneg]
        calc |(if g k₁ ≠ 0 then f' k₁ else 0) - (if g k₂ ≠ 0 then f' k₂ else 0)|
            ≤ |if g k₁ ≠ 0 then f' k₁ else 0| + |if g k₂ ≠ 0 then f' k₂ else 0| := abs_sub _ _
          _ ≤ ‖f'‖ + ‖f'‖ := add_le_add (hb k₁) (hb k₂)
          _ = 2 * ‖f'‖ := by ring)
  let h' : ℕ →ᵇ ℝ := f' - g'
  refine ⟨g', h', ?_, ?_, (add_sub_cancel g' f').symm⟩
  · refine hI.1.2.1 _ _ ?_ hg_supp
    intro k hk
    simp only [Function.mem_support, ne_eq] at hk ⊢
    intro hgk
    apply hk
    change (if g k ≠ 0 then f' k else 0) = 0
    rw [if_neg (not_not.mpr hgk)]
  · have hbound : ∀ k : ℕ, ‖(2 : ℝ) ^ k * h' k‖ ≤ ‖(2 : ℝ) ^ k * h k‖ := by
      intro k
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hgk : g k ≠ 0
      · have hh'0 : h' k = 0 := by
          change f' k - (if g k ≠ 0 then f' k else 0) = 0
          rw [if_pos hgk, sub_self]
        rw [hh'0, abs_zero]; exact abs_nonneg _
      · have hgk0 : g k = 0 := not_not.mp hgk
        have hh'eq : h' k = f' k := by
          change f' k - (if g k ≠ 0 then f' k else 0) = f' k
          rw [if_neg hgk, sub_zero]
        rw [hh'eq]
        have hfk := hle k
        simpa [hgk0] using hfk
    exact squeeze_zero_norm hbound (by simpa using hh_tend.norm)

private def idealSubmodule {I : Set (Set ℕ)} (hI : IsNonMeagerPIdeal I) :
    Submodule ℝ (ℕ →ᵇ ℝ) where
  carrier := { f : ℕ →ᵇ ℝ | idealMem I f }
  zero_mem' := ⟨0, 0, by simp [hI.1.1], by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g₁, h₁, hg₁, hh₁, rfl⟩ ⟨g₂, h₂, hg₂, hh₂, rfl⟩
    refine ⟨g₁ + g₂, h₁ + h₂, ?_, ?_, by abel⟩
    · refine hI.1.2.1 _ _ ?_ (hI.1.2.2 _ _ hg₁ hg₂)
      intro k hk
      simp only [Function.mem_support, ne_eq, Set.mem_union] at hk ⊢
      by_contra hboth
      push Not at hboth
      apply hk
      change g₁ k + g₂ k = 0
      rw [hboth.1, hboth.2, add_zero]
    · have hsum := hh₁.add hh₂
      rw [add_zero] at hsum
      convert hsum using 1
      funext k; change (2 : ℝ) ^ k * (h₁ k + h₂ k) = _; ring
  smul_mem' := by
    rintro c _ ⟨g, h, hg, hh, rfl⟩
    refine ⟨c • g, c • h, ?_, ?_, by rw [smul_add]⟩
    · refine hI.1.2.1 _ _ ?_ hg
      intro k hk
      simp only [Function.mem_support, ne_eq] at hk ⊢
      intro hgk; apply hk; change c * g k = 0; rw [hgk, mul_zero]
    · have hmul := hh.const_mul c
      rw [mul_zero] at hmul
      convert hmul using 1
      funext k; change (2 : ℝ) ^ k * (c * h k) = _; ring

private noncomputable def bcfAbs (f : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  f ⊔ (-f)

private lemma bcfAbs_apply (f : ℕ →ᵇ ℝ) (k : ℕ) : bcfAbs f k = |f k| := by
  change max (f k) (-f k) = |f k|
  exact abs_eq_max_neg.symm

private lemma idealMem_abs {I : Set (Set ℕ)} (hI : IsNonMeagerPIdeal I)
    {f : ℕ →ᵇ ℝ} (hf : idealMem I f) : idealMem I (bcfAbs f) :=
  idealMem_solid hI hf (fun k => by rw [bcfAbs_apply, abs_abs])

private noncomputable def idealLattice {I : Set (Set ℕ)} (hI : IsNonMeagerPIdeal I) :
    NormedLattice where
  carrier := idealSubmodule hI
  instNormedAddCommGroup := inferInstance
  instNormedSpace := inferInstance
  instLattice :=
    { sup := fun x y => ⟨x.1 ⊔ y.1, idealMem_solid hI
        ((idealSubmodule hI).add_mem (idealMem_abs hI x.2) (idealMem_abs hI y.2)) (fun k => by
          change |max (x.1 k) (y.1 k)| ≤ |bcfAbs x.1 k + bcfAbs y.1 k|
          rw [bcfAbs_apply, bcfAbs_apply]
          have hnn : (0 : ℝ) ≤ |x.1 k| + |y.1 k| := add_nonneg (abs_nonneg _) (abs_nonneg _)
          rw [abs_of_nonneg hnn]
          rcases le_total (x.1 k) (y.1 k) with h | h
          · rw [max_eq_right h]; linarith [abs_nonneg (x.1 k)]
          · rw [max_eq_left h]; linarith [abs_nonneg (y.1 k)])⟩
      inf := fun x y => ⟨x.1 ⊓ y.1, idealMem_solid hI
        ((idealSubmodule hI).add_mem (idealMem_abs hI x.2) (idealMem_abs hI y.2)) (fun k => by
          change |min (x.1 k) (y.1 k)| ≤ |bcfAbs x.1 k + bcfAbs y.1 k|
          rw [bcfAbs_apply, bcfAbs_apply]
          have hnn : (0 : ℝ) ≤ |x.1 k| + |y.1 k| := add_nonneg (abs_nonneg _) (abs_nonneg _)
          rw [abs_of_nonneg hnn]
          rcases le_total (x.1 k) (y.1 k) with h | h
          · rw [min_eq_left h]; linarith [abs_nonneg (y.1 k)]
          · rw [min_eq_right h]; linarith [abs_nonneg (x.1 k)])⟩
      le := fun x y => x.1 ≤ y.1
      le_refl := fun _ => le_refl _
      le_trans := fun _ _ _ => le_trans
      le_antisymm := fun _ _ h1 h2 => Subtype.ext (le_antisymm h1 h2)
      le_sup_left := fun _ _ => le_sup_left
      le_sup_right := fun _ _ => le_sup_right
      sup_le := fun _ _ _ => sup_le
      inf_le_left := fun _ _ => inf_le_left
      inf_le_right := fun _ _ => inf_le_right
      le_inf := fun _ _ _ => le_inf }
  add_le_add_left := fun a b h c k => add_le_add_right (h k) (c.1 k)
  smul_le_smul_of_nonneg := fun r hr a b h k => mul_le_mul_of_nonneg_left (h k) hr
  norm_le_of_abs_le := fun a b h => by
    change ‖a.1‖ ≤ ‖b.1‖
    rw [BoundedContinuousFunction.norm_le (norm_nonneg b.1)]
    intro k
    have hk : |a.1 k| ≤ |b.1 k| := by
      have := h k
      change max (a.1 k) (-a.1 k) ≤ max (b.1 k) (-b.1 k) at this
      rwa [← abs_eq_max_neg, ← abs_eq_max_neg] at this
    simpa [Real.norm_eq_abs] using le_trans hk (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm b.1 k)

/-- Build a `ℕ →ᵇ ℝ` from a bounded function `f : ℕ → ℝ`. -/
private noncomputable def mkBcf (f : ℕ → ℝ) (C : ℝ) (hC : ∀ k : ℕ, |f k| ≤ C) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (2 * max C 0) (fun k₁ k₂ => by
    rw [Real.dist_eq]
    have hb : ∀ k, |f k| ≤ max C 0 := fun k => le_trans (hC k) (le_max_left _ _)
    calc |f k₁ - f k₂| ≤ |f k₁| + |f k₂| := abs_sub _ _
      _ ≤ max C 0 + max C 0 := add_le_add (hb k₁) (hb k₂)
      _ = 2 * max C 0 := by ring)

private lemma mkBcf_apply (f : ℕ → ℝ) (C : ℝ) (hC : ∀ k, |f k| ≤ C) (k : ℕ) :
    mkBcf f C hC k = f k := rfl

private lemma idealLattice_not_majorizing {I : Set (Set ℕ)} (hI : IsNonMeagerPIdeal I) :
    ¬ IsMajorizingInCompletion (idealLattice hI) := by
  let := (idealLattice hI).instNormedAddCommGroup
  let := (idealLattice hI).instLattice
  rw [(prop2_majorizing_equiv (idealLattice hI)).2.2]
  intro hSumm
  -- Sequence `e_n = (1 / 2^n) * 1_{n}` in `idealLattice hI`
  let e : ℕ → idealSubmodule hI := fun n =>
    ⟨mkBcf (fun k => if k = n then (1 / 2 : ℝ) ^ n else 0) 1 (fun k => by
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
          exact pow_le_one₀ (by norm_num) (by norm_num)
        · simp),
      ⟨mkBcf (fun k => if k = n then (1 / 2 : ℝ) ^ n else 0) 1 (fun k => by
          split_ifs
          · rw [abs_of_nonneg (by positivity)]
            exact pow_le_one₀ (by norm_num) (by norm_num)
          · simp),
        0,
        hI.1.2.1 _ {n} (fun k hk => by
          simp only [Function.mem_support, ne_eq, mkBcf_apply] at hk
          simp only [Set.mem_singleton_iff]
          by_contra hne; exact hk (if_neg hne)) (hI.2.2.1 {n} (Set.finite_singleton n)),
        by simp,
        by simp⟩⟩
  have he_norm : ∀ n : ℕ, ‖e n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    change ‖(e n).1‖ ≤ (1 / 2 : ℝ) ^ n
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro k
    rw [Real.norm_eq_abs, mkBcf_apply]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have he_sum : Summable (fun n => ‖e n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg (e _)) he_norm
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨_, u, hu⟩ := hSumm e he_sum
  change idealSubmodule hI at u
  rcases u.2 with ⟨g, h, hg_supp, hh_tend, hu_eq⟩
  rw [Metric.tendsto_atTop] at hh_tend
  obtain ⟨N, hN⟩ := hh_tend 1 zero_lt_one
  -- Since `support g ∈ I` and `Set.univ ∉ I` and `Finset.range N ∈ I`, `support g` cannot contain `[N, ∞)`
  have hnot_cofin : ∃ k ≥ N, k ∉ Function.support (fun j => g j) := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℕ) ⊆ (Finset.range N : Set ℕ) ∪ Function.support (fun j => g j) := by
      intro k _
      by_cases hk : k < N
      · exact Or.inl (Finset.mem_range.mpr hk)
      · exact Or.inr (hall k (by omega))
    have hmem : (Set.univ : Set ℕ) ∈ I :=
      hI.1.2.1 _ _ huniv (hI.1.2.2 _ _ (hI.2.2.1 _ (Finset.finite_toSet _)) hg_supp)
    exact hI.2.1 hmem
  rcases hnot_cofin with ⟨k, hkN, hkg⟩
  have hgk0 : g k = 0 := not_not.mp (by simpa [Function.mem_support] using hkg)
  have hhk_lt : (2 : ℝ) ^ k * h k < 1 := by
    have h1 := hN k hkN
    rw [Real.dist_eq, sub_zero] at h1
    exact (abs_lt.mp h1).2
  have hle_k : (e k).1 k ≤ u.1 k := (hu k).2 k
  rw [hu_eq] at hle_k
  change (if k = k then (1 / 2 : ℝ) ^ k else 0) ≤ g k + h k at hle_k
  rw [if_pos rfl, hgk0, zero_add] at hle_k
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * h k :=
    mul_le_mul_of_nonneg_left hle_k (le_of_lt hpos2)
  have h1eq : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  linarith

private lemma idealLattice_has_null_ob {I : Set (Set ℕ)} (hI : IsNonMeagerPIdeal I) :
    HasNullOrderBoundedSubseq (idealLattice hI) := by
  let := (idealLattice hI).instNormedAddCommGroup
  let := (idealLattice hI).instLattice
  intro x hx_null
  -- Extract strict mono `φ` with `‖x (φ n)‖ ≤ (1 / 4)^n`
  have hpick : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, ‖x m‖ < (1 / 4 : ℝ) ^ n := by
    intro n
    rw [Metric.tendsto_atTop] at hx_null
    obtain ⟨N, hN⟩ := hx_null ((1 / 4 : ℝ) ^ n) (by positivity)
    refine ⟨N, fun m hm => ?_⟩
    have h1 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1
  let Nseq : ℕ → ℕ := fun n => Classical.choose (hpick n)
  let φ : ℕ → ℕ := fun n => Nat.rec (Nseq 0) (fun n prev => max (prev + 1) (Nseq (n + 1))) n
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ (fun n => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  have hφ_bound : ∀ n : ℕ, ‖x (φ n)‖ ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    have hge : Nseq n ≤ φ n := by cases n with | zero => exact le_refl _ | succ n => exact le_max_right _ _
    exact le_of_lt (Classical.choose_spec (hpick n) (φ n) hge)
  -- Replace by `f_n := |x (φ n)| ≥ 0` in `idealLattice hI`
  let f : ℕ → idealSubmodule hI := fun n => nlAbs (idealLattice hI) (x (φ n))
  have hf_nonneg : ∀ n k : ℕ, 0 ≤ (f n).1 k := by
    intro n k
    change 0 ≤ max ((x (φ n) : idealSubmodule hI).1 k) (-(x (φ n) : idealSubmodule hI).1 k)
    rw [← abs_eq_max_neg]; exact abs_nonneg _
  have hf_bound : ∀ n k : ℕ, (f n).1 k ≤ (1 / 4 : ℝ) ^ n := by
    intro n k
    have h1 : |(f n).1 k| ≤ ‖(f n).1‖ := by
      simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (f n).1 k
    have h2 : ‖f n‖ ≤ (1 / 4 : ℝ) ^ n := by
      change ‖nlAbs (idealLattice hI) (x (φ n))‖ ≤ (1 / 4 : ℝ) ^ n
      rw [nl_norm_abs (idealLattice hI)]; exact hφ_bound n
    exact le_trans (le_abs_self _) (le_trans h1 h2)
  -- For each `n`, decompose `f n = g_n + h_n`, pick `K_n ≥ n` with `2^k |h_n k| < 2^{-n}` for `k ≥ K_n`
  have hdecomp : ∀ n : ℕ, ∃ (g h : ℕ →ᵇ ℝ) (K : ℕ),
      Function.support (fun k => g k) ∈ I ∧
      Filter.Tendsto (fun k => (2 : ℝ) ^ k * h k) Filter.atTop (nhds 0) ∧
      (f n).1 = g + h ∧ n ≤ K ∧ ∀ k ≥ K, (2 : ℝ) ^ k * |h k| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    rcases (f n).2 with ⟨g, h, hg, hh, heq⟩
    have hh_abs : Filter.Tendsto (fun k => (2 : ℝ) ^ k * |h k|) Filter.atTop (nhds 0) := by
      have h1 := hh.abs
      rw [abs_zero] at h1
      convert h1 using 1
      funext k; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
    rw [Metric.tendsto_atTop] at hh_abs
    obtain ⟨K₀, hK₀⟩ := hh_abs ((1 / 2 : ℝ) ^ n) (by positivity)
    refine ⟨g, h, max n K₀, hg, hh, heq, le_max_left _ _, fun k hk => ?_⟩
    have h1 := hK₀ k (le_trans (le_max_right n K₀) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg (h k)))] at h1
    exact le_of_lt h1
  let g_seq : ℕ → (ℕ →ᵇ ℝ) := fun n => Classical.choose (hdecomp n)
  let h_seq : ℕ → (ℕ →ᵇ ℝ) := fun n => Classical.choose (Classical.choose_spec (hdecomp n))
  let K_seq : ℕ → ℕ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hdecomp n)))
  have hspec : ∀ n : ℕ,
      Function.support (fun k => g_seq n k) ∈ I ∧
      Filter.Tendsto (fun k => (2 : ℝ) ^ k * h_seq n k) Filter.atTop (nhds 0) ∧
      (f n).1 = g_seq n + h_seq n ∧ n ≤ K_seq n ∧
      ∀ k ≥ K_seq n, (2 : ℝ) ^ k * |h_seq n k| ≤ (1 / 2 : ℝ) ^ n :=
    fun n => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdecomp n)))
  -- Define `B_n := (support (g_n) ∪ Set.Icc n (K_n)) ∩ Set.Ici n ∈ I`
  let B : ℕ → Set ℕ := fun n => (Function.support (fun k => g_seq n k) ∪ Set.Icc n (K_seq n)) ∩ Set.Ici n
  have hB_mem : ∀ n : ℕ, B n ∈ I := fun n =>
    hI.1.2.1 _ _ Set.inter_subset_left
      (hI.1.2.2 _ _ (hspec n).1 (hI.2.2.1 _ (Set.finite_Icc n (K_seq n))))
  have hB_ge : ∀ n : ℕ, ∀ k ∈ B n, n ≤ k := fun _ _ hk => hk.2
  -- Apply `IsNonMeagerPIdeal I` to get infinite `M ⊆ ℕ` with `B_all := ⋃ n ∈ M, B n ∈ I`
  obtain ⟨M, hM_inf, hBM⟩ := hI.2.2.2 B hB_mem hB_ge
  let ψ : ℕ → ℕ := Nat.nth (fun n => n ∈ M)
  have hψ_mono : StrictMono ψ := Nat.nth_strictMono hM_inf
  have hψ_mem : ∀ j : ℕ, ψ j ∈ M := fun j => Nat.nth_mem_of_infinite hM_inf j
  -- Define `u_n k = if k ∈ B n then (f n).1 k else 0` and `v_n k = if k ∈ B n then 0 else (f n).1 k`
  let u_fn : ℕ → ℕ → ℝ := fun n k => if k ∈ B n then (f n).1 k else 0
  let v_fn : ℕ → ℕ → ℝ := fun n k => if k ∈ B n then 0 else (f n).1 k
  have hu_nonneg : ∀ n k, 0 ≤ u_fn n k := fun n k => by dsimp [u_fn]; split_ifs; exact hf_nonneg n k; exact le_refl 0
  have hv_nonneg : ∀ n k, 0 ≤ v_fn n k := fun n k => by dsimp [v_fn]; split_ifs; exact le_refl 0; exact hf_nonneg n k
  have hu_le : ∀ n k, u_fn n k ≤ (1 / 4 : ℝ) ^ n := fun n k => by
    dsimp [u_fn]; split_ifs; exact hf_bound n k; positivity
  have hv_le : ∀ n k, v_fn n k ≤ (1 / 4 : ℝ) ^ n := fun n k => by
    dsimp [v_fn]; split_ifs; positivity; exact hf_bound n k
  have h2v_le : ∀ n k : ℕ, (2 : ℝ) ^ k * v_fn n k ≤ (1 / 2 : ℝ) ^ n := by
    intro n k
    dsimp only [v_fn]
    by_cases hkB : k ∈ B n
    · rw [if_pos hkB, mul_zero]; positivity
    · rw [if_neg hkB]
      by_cases hkn : k < n
      · have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (le_of_lt hkn)
        calc (2 : ℝ) ^ k * (f n).1 k
            ≤ (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := mul_le_mul h1 (hf_bound n k) (hf_nonneg n k) (by positivity)
          _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      · have hge_n : n ≤ k := by omega
        have hk_not_g : k ∉ Function.support (fun j => g_seq n j) := fun hg => hkB ⟨Or.inl hg, hge_n⟩
        have hk_not_Icc : k ∉ Set.Icc n (K_seq n) := fun hi => hkB ⟨Or.inr hi, hge_n⟩
        have hk_gt_K : K_seq n < k := by
          simp only [Set.mem_Icc, not_and, not_le] at hk_not_Icc
          exact hk_not_Icc hge_n
        have hgk0 : g_seq n k = 0 := not_not.mp (by simpa [Function.mem_support] using hk_not_g)
        have hfk_eq : (f n).1 k = h_seq n k := by
          have := congrArg (fun fn : ℕ →ᵇ ℝ => fn k) (hspec n).2.2.1
          change (f n).1 k = g_seq n k + h_seq n k at this
          rw [hgk0, zero_add] at this; exact this
        rw [hfk_eq]
        exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
          ((hspec n).2.2.2.2 k (le_of_lt hk_gt_K))
  have h2v_tend : ∀ n : ℕ, Filter.Tendsto (fun k => (2 : ℝ) ^ k * v_fn n k) Filter.atTop (nhds 0) := by
    intro n
    have hh_abs : Filter.Tendsto (fun k => (2 : ℝ) ^ k * |h_seq n k|) Filter.atTop (nhds 0) := by
      have h1 := (hspec n).2.1.abs
      rw [abs_zero] at h1
      convert h1 using 1
      funext k; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
    refine squeeze_zero' (Filter.Eventually.of_forall (fun k => mul_nonneg (by positivity) (hv_nonneg n k))) ?_ hh_abs
    rw [Filter.eventually_atTop]
    refine ⟨K_seq n + 1, fun k hk => ?_⟩
    dsimp only [v_fn]
    by_cases hkB : k ∈ B n
    · rw [if_pos hkB, mul_zero]; exact mul_nonneg (by positivity) (abs_nonneg _)
    · rw [if_neg hkB]
      have hge_n : n ≤ k := le_trans (hspec n).2.2.2.1 (by omega)
      have hk_not_g : k ∉ Function.support (fun j => g_seq n j) := fun hg => hkB ⟨Or.inl hg, hge_n⟩
      have hgk0 : g_seq n k = 0 := not_not.mp (by simpa [Function.mem_support] using hk_not_g)
      have hfk_eq : (f n).1 k = h_seq n k := by
        have := congrArg (fun fn : ℕ →ᵇ ℝ => fn k) (hspec n).2.2.1
        change (f n).1 k = g_seq n k + h_seq n k at this
        rw [hgk0, zero_add] at this; exact this
      rw [hfk_eq]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  -- Sum over `j : ℕ` (`n = ψ j ∈ M`)!
  have hu_summ : ∀ k : ℕ, Summable (fun j : ℕ => u_fn (ψ j) k) := fun k =>
    Summable.of_nonneg_of_le (fun j => hu_nonneg (ψ j) k)
      (fun j => le_trans (hu_le (ψ j) k) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hψ_mono.id_le j)))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
  have hv_summ : ∀ k : ℕ, Summable (fun j : ℕ => v_fn (ψ j) k) := fun k =>
    Summable.of_nonneg_of_le (fun j => hv_nonneg (ψ j) k)
      (fun j => le_trans (hv_le (ψ j) k) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hψ_mono.id_le j)))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
  have h2v_summ : ∀ k : ℕ, Summable (fun j : ℕ => (2 : ℝ) ^ k * v_fn (ψ j) k) := fun k =>
    (hv_summ k).mul_left ((2 : ℝ) ^ k)
  let U_fn : ℕ → ℝ := fun k => ∑' j : ℕ, u_fn (ψ j) k
  let V_fn : ℕ → ℝ := fun k => ∑' j : ℕ, v_fn (ψ j) k
  have hU_bdd : ∀ k : ℕ, |U_fn k| ≤ 2 := by
    intro k
    have hnn : 0 ≤ U_fn k := tsum_nonneg (fun j => hu_nonneg (ψ j) k)
    rw [abs_of_nonneg hnn]
    have hle := (hu_summ k).tsum_le_tsum
      (fun j => le_trans (hu_le (ψ j) k) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hψ_mono.id_le j)))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
    dsimp only [id] at hle
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    linarith
  have hV_bdd : ∀ k : ℕ, |V_fn k| ≤ 2 := by
    intro k
    have hnn : 0 ≤ V_fn k := tsum_nonneg (fun j => hv_nonneg (ψ j) k)
    rw [abs_of_nonneg hnn]
    have hle := (hv_summ k).tsum_le_tsum
      (fun j => le_trans (hv_le (ψ j) k) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hψ_mono.id_le j)))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
    dsimp only [id] at hle
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    linarith
  let U : ℕ →ᵇ ℝ := mkBcf U_fn 2 hU_bdd
  let V : ℕ →ᵇ ℝ := mkBcf V_fn 2 hV_bdd
  -- Check `support U ⊆ ⋃ n ∈ M, B n ∈ I`
  have hU_supp : Function.support (fun k => U k) ∈ I := by
    refine hI.1.2.1 _ _ ?_ hBM
    intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    by_contra hnot
    apply hk
    change U_fn k = 0
    dsimp only [U_fn]
    have hall0 : ∀ j : ℕ, u_fn (ψ j) k = 0 := by
      intro j
      dsimp only [u_fn]
      rw [if_neg (fun hkB => hnot (Set.mem_biUnion (hψ_mem j) hkB))]
    simp [hall0]
  -- Check `2^k * V k → 0`
  have hV_tend : Filter.Tendsto (fun k => (2 : ℝ) ^ k * V k) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, (2 : ℝ) * (1 / 2 : ℝ) ^ J < ε / 2 := by
      have ht : Filter.Tendsto (fun J : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ J) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 : ℝ)
      rw [Metric.tendsto_atTop] at ht
      obtain ⟨J, hJ⟩ := ht (ε / 2) (by linarith)
      exact ⟨J, by simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ J)] using hJ J (le_refl J)⟩
    have hfin_tend : Filter.Tendsto (fun k => ∑ j ∈ Finset.range J, (2 : ℝ) ^ k * v_fn (ψ j) k) Filter.atTop (nhds 0) := by
      have h1 := tendsto_finsetSum (Finset.range J) (fun j _ => h2v_tend (ψ j))
      simpa using h1
    rw [Metric.tendsto_atTop] at hfin_tend
    obtain ⟨K, hK⟩ := hfin_tend (ε / 2) (by linarith)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, mkBcf_apply]
    have hnn : 0 ≤ (2 : ℝ) ^ k * V_fn k := mul_nonneg (by positivity) (tsum_nonneg (fun j => hv_nonneg (ψ j) k))
    rw [abs_of_nonneg hnn]
    have hsplit : (2 : ℝ) ^ k * V_fn k =
        (∑ j ∈ Finset.range J, (2 : ℝ) ^ k * v_fn (ψ j) k) + ∑' j : ℕ, (2 : ℝ) ^ k * v_fn (ψ (j + J)) k := by
      dsimp only [V_fn]
      rw [← tsum_mul_left]
      exact ((h2v_summ k).sum_add_tsum_nat_add J).symm
    rw [hsplit]
    have hhead : ∑ j ∈ Finset.range J, (2 : ℝ) ^ k * v_fn (ψ j) k < ε / 2 := by
      have h1 := hK k hk
      rw [Real.dist_eq, sub_zero] at h1
      exact (abs_lt.mp h1).2
    have htail_summ : Summable (fun j : ℕ => (2 : ℝ) ^ k * v_fn (ψ (j + J)) k) :=
      (h2v_summ k).comp_injective (add_left_injective J)
    have htail_le : ∑' j : ℕ, (2 : ℝ) ^ k * v_fn (ψ (j + J)) k ≤ (2 : ℝ) * (1 / 2 : ℝ) ^ J := by
      have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
      have hle := htail_summ.tsum_le_tsum (fun j => by
        calc (2 : ℝ) ^ k * v_fn (ψ (j + J)) k
            ≤ (1 / 2 : ℝ) ^ (ψ (j + J)) := h2v_le (ψ (j + J)) k
          _ ≤ (1 / 2 : ℝ) ^ (j + J) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hψ_mono.id_le (j + J))
          _ = (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ j := by rw [pow_add, mul_comm]) hgeom
      have hsum_eq : ∑' j : ℕ, (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ j = (2 : ℝ) * (1 / 2 : ℝ) ^ J := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      linarith
    linarith
  -- Assemble `W := U + V ∈ idealLattice hI` bounding `x ∘ φ ∘ ψ`!
  let W : idealSubmodule hI := ⟨U + V, ⟨U, V, hU_supp, hV_tend, rfl⟩⟩
  refine ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, -W, W, fun j => ?_⟩
  have hle_W : f (ψ j) ≤ W := by
    change ∀ k : ℕ, (f (ψ j)).1 k ≤ (U + V) k
    intro k
    change (f (ψ j)).1 k ≤ U k + V k
    rw [mkBcf_apply, mkBcf_apply]
    have hsplit : (f (ψ j)).1 k = u_fn (ψ j) k + v_fn (ψ j) k := by
      dsimp only [u_fn, v_fn]; split_ifs <;> ring
    rw [hsplit]
    exact add_le_add ((hu_summ k).le_tsum j (fun i _ => hu_nonneg (ψ i) k))
      ((hv_summ k).le_tsum j (fun i _ => hv_nonneg (ψ i) k))
  constructor
  · have h1 := nl_neg_le_neg (idealLattice hI) (le_trans (nl_neg_le_abs (idealLattice hI) (x (φ (ψ j)))) hle_W)
    rw [neg_neg] at h1
    exact h1
  · exact le_trans (nl_le_abs (idealLattice hI) (x (φ (ψ j)))) hle_W

/-! ### Part 5: Main Theorem 6 — Sufficiency (Normed Lattice → Non-Meager P-Ideal) -/

private lemma exists_nonmeager_pideal_of_lattice (X : NormedLattice)
    (hNull : HasNullOrderBoundedSubseq X) (hNotMaj : ¬ IsMajorizingInCompletion X) :
    ∃ I : Set (Set ℕ), IsNonMeagerPIdeal I := by
  let := X.instNormedAddCommGroup
  let := X.instNormedSpace
  let := X.instLattice
  -- From `¬ IsMajorizingInCompletion X`, get a monotone Cauchy sequence not order-bounded,
  -- hence a positive sequence `e_n ≥ 0` with `‖e_n‖ ≤ (1/2)^n` that is not order-bounded!
  have he_ex : ∃ e : ℕ → X.carrier, (∀ n, 0 ≤ e n) ∧ (∀ n, ‖e n‖ ≤ (1 / 2 : ℝ) ^ n) ∧ ¬ IsOrderBounded X e := by
    have hnot3 : ¬ (∀ y : ℕ → X.carrier, Monotone y → CauchySeq y → IsOrderBounded X y) :=
      mt (prop2_majorizing_equiv X).2.1.mpr hNotMaj
    push Not at hnot3
    obtain ⟨y, hy_mono, hy_cauchy, hy_notob⟩ := hnot3
    obtain ⟨φ, hφ_mono, hφ_fast⟩ := exists_fast_cauchy_subseq X y hy_cauchy
    let e : ℕ → X.carrier := fun n => (2 : ℝ) ^ n • (y (φ (n + 1)) - y (φ n))
    refine ⟨e, fun n => ?_, fun n => ?_, fun hob => hy_notob ?_⟩
    · have hdiff : 0 ≤ y (φ (n + 1)) - y (φ n) := by
        have := nl_add_le_add_right X (hy_mono (le_of_lt (hφ_mono (Nat.lt_succ_self n)))) (-y (φ n))
        simpa [sub_eq_add_neg] using this
      have := X.smul_le_smul_of_nonneg ((2 : ℝ) ^ n) (by positivity) 0 _ hdiff
      simpa using this
    · dsimp only [e]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (2 : ℝ) ^ n * ‖y (φ (n + 1)) - y (φ n)‖
          ≤ (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_left (hφ_fast n) (by positivity)
        _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    · rcases hob with ⟨_, w, hw⟩
      have hw0 : 0 ≤ w := by
        have hdiff : 0 ≤ y (φ 1) - y (φ 0) := by
          have := nl_add_le_add_right X (hy_mono (le_of_lt (hφ_mono (Nat.lt_succ_self 0)))) (-y (φ 0))
          simpa [sub_eq_add_neg] using this
        exact le_trans (by simpa [e] using hdiff) (hw 0).2
      refine ⟨y 0, y (φ 0) + (2 : ℝ) • w, fun n => ⟨hy_mono (Nat.zero_le n), ?_⟩⟩
      have htel : y (φ n) - y (φ 0) = ∑ k ∈ Finset.range n, (y (φ (k + 1)) - y (φ k)) := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ← ih]; abel
      have hterm : ∀ k ∈ Finset.range n, y (φ (k + 1)) - y (φ k) ≤ ((1 / 2 : ℝ) ^ k) • w := by
        intro k _
        have h1 := X.smul_le_smul_of_nonneg ((1 / 2 : ℝ) ^ k) (by positivity) _ _ (hw k).2
        have h2 : ((1 / 2 : ℝ) ^ k) • e k = y (φ (k + 1)) - y (φ k) := by
          dsimp only [e]; rw [smul_smul, ← mul_pow]; norm_num
        rwa [h2] at h1
      have hsum_le : y (φ n) - y (φ 0) ≤ (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) • w := by
        rw [htel, Finset.sum_smul]
        exact nl_sum_le_sum X _ _ _ hterm
      have hgeom : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        have heq : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ n := by ring
        linarith
      have hle2w : y (φ n) - y (φ 0) ≤ (2 : ℝ) • w :=
        le_trans hsum_le (nl_smul_le_smul_right X hgeom hw0)
      have hadd := X.add_le_add_left _ _ hle2w (y (φ 0))
      have hyphi : y (φ n) ≤ y (φ 0) + (2 : ℝ) • w := by simpa [sub_eq_add_neg] using hadd
      exact le_trans (hy_mono (hφ_mono.id_le n)) hyphi
  rcases he_ex with ⟨e, he_nonneg, he_norm, he_notob⟩
  -- Define submeasure `μ : Set ℕ → ℝ≥0∞`
  let μ : Set ℕ → ℝ≥0∞ := fun A =>
    ⨅ (x : X.carrier) (_ : 0 ≤ x) (_ : ∀ i ∈ A, e i ≤ x), ENNReal.ofReal ‖x‖
  have hμ_empty : μ ∅ = 0 := by
    refine le_antisymm ?_ bot_le
    have h0 : μ ∅ ≤ ENNReal.ofReal ‖(0 : X.carrier)‖ :=
      iInf_le_of_le 0 (iInf_le_of_le (le_refl 0) (iInf_le_of_le (fun _ hi => False.elim hi) (le_refl _)))
    simpa using h0
  have hμ_mono : ∀ {A B : Set ℕ}, A ⊆ B → μ A ≤ μ B := by
    intro A B hAB
    refine le_iInf (fun x => le_iInf (fun hx0 => le_iInf (fun hxB => ?_)))
    exact iInf_le_of_le x (iInf_le_of_le hx0 (iInf_le_of_le (fun i hi => hxB i (hAB hi)) (le_refl _)))
  have hμ_subadd : ∀ A B : Set ℕ, μ (A ∪ B) ≤ μ A + μ B := by
    intro A B
    by_cases hA : μ A = ⊤
    · rw [hA, top_add]; exact le_top
    · by_cases hB : μ B = ⊤
      · rw [hB, add_top]; exact le_top
      · refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
        have hltA : μ A < μ A + (ε : ℝ≥0∞) / 2 := by
          exact ENNReal.lt_add_right hA (ne_of_gt (ENNReal.half_pos (ENNReal.coe_ne_zero.mpr (ne_of_gt hε))))
        have hltB : μ B < μ B + (ε : ℝ≥0∞) / 2 := by
          exact ENNReal.lt_add_right hB (ne_of_gt (ENNReal.half_pos (ENNReal.coe_ne_zero.mpr (ne_of_gt hε))))
        obtain ⟨x, hx⟩ := iInf_lt_iff.mp hltA
        obtain ⟨hx0, hx⟩ := iInf_lt_iff.mp hx
        obtain ⟨hxA, hnx⟩ := iInf_lt_iff.mp hx
        obtain ⟨y, hy⟩ := iInf_lt_iff.mp hltB
        obtain ⟨hy0, hy⟩ := iInf_lt_iff.mp hy
        obtain ⟨hyB, hny⟩ := iInf_lt_iff.mp hy
        have hxy0 : 0 ≤ x + y := by simpa using nl_add_le_add X hx0 hy0
        have hxyAB : ∀ i ∈ A ∪ B, e i ≤ x + y := by
          rintro i (hiA | hiB)
          · have := nl_add_le_add X (hxA i hiA) hy0; simpa using this
          · have := nl_add_le_add X hx0 (hyB i hiB); simpa using this
        calc μ (A ∪ B)
            ≤ ENNReal.ofReal ‖x + y‖ :=
              iInf_le_of_le (x + y) (iInf_le_of_le hxy0 (iInf_le_of_le hxyAB (le_refl _)))
          _ ≤ ENNReal.ofReal (‖x‖ + ‖y‖) := ENNReal.ofReal_le_ofReal (norm_add_le x y)
          _ = ENNReal.ofReal ‖x‖ + ENNReal.ofReal ‖y‖ := ENNReal.ofReal_add (norm_nonneg x) (norm_nonneg y)
          _ ≤ (μ A + (ε : ℝ≥0∞) / 2) + (μ B + (ε : ℝ≥0∞) / 2) := add_le_add (le_of_lt hnx) (le_of_lt hny)
          _ = μ A + μ B + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
          _ = μ A + μ B + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
  have hμ_fin_ge : ∀ (A : Set ℕ) (n : ℕ), A.Finite → (∀ i ∈ A, n ≤ i) →
      μ A ≤ ENNReal.ofReal ((2 : ℝ) * (1 / 2 : ℝ) ^ n) := by
    intro A n hAfin hAge
    let s : Finset ℕ := hAfin.toFinset
    let x : X.carrier := ∑ i ∈ s, e i
    have hx0 : 0 ≤ x := nl_sum_nonneg X s e (fun i _ => he_nonneg i)
    have hxA : ∀ i ∈ A, e i ≤ x := by
      intro i hi
      have his : i ∈ s := hAfin.mem_toFinset.mpr hi
      have hsplit : x = e i + ∑ j ∈ s.erase i, e j := (Finset.add_sum_erase s e his).symm
      rw [hsplit]
      have := X.add_le_add_left 0 _ (nl_sum_nonneg X (s.erase i) e (fun j _ => he_nonneg j)) (e i)
      simpa using this
    have hnx : ‖x‖ ≤ (2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      calc ‖x‖ ≤ ∑ i ∈ s, ‖e i‖ := norm_sum_le s e
        _ ≤ ∑ i ∈ s, (1 / 2 : ℝ) ^ i := Finset.sum_le_sum (fun i _ => he_norm i)
        _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + n) := by
          have hsub_sum : ∑ i ∈ s, (1 / 2 : ℝ) ^ i = ∑ i ∈ s.image (fun k => k - n), (1 / 2 : ℝ) ^ (i + n) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl (fun i hi => ?_)
              have hge : n ≤ i := hAge i (hAfin.mem_toFinset.mp hi)
              rw [Nat.sub_add_cancel hge]
            · intro a ha b hb hab
              dsimp only at hab
              have hga : n ≤ a := hAge a (hAfin.mem_toFinset.mp ha)
              have hgb : n ≤ b := hAge b (hAfin.mem_toFinset.mp hb)
              omega
          rw [hsub_sum]
          have hsumm : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + n)) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective (add_left_injective n)
          exact hsumm.sum_le_tsum _ (fun i _ => by positivity)
        _ = (2 : ℝ) * (1 / 2 : ℝ) ^ n := by
          have : (fun i : ℕ => (1 / 2 : ℝ) ^ (i + n)) = fun i => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ i := by
            funext i; rw [pow_add, mul_comm]
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
    exact le_trans (iInf_le_of_le x (iInf_le_of_le hx0 (iInf_le_of_le hxA (le_refl _))))
      (ENNReal.ofReal_le_ofReal hnx)
  have hμ_univ : μ Set.univ = ⊤ := by
    by_contra hne
    have hlt : μ Set.univ < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨x, hx⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hx0, hx⟩ := iInf_lt_iff.mp hx
    obtain ⟨hxU, _⟩ := iInf_lt_iff.mp hx
    exact he_notob ⟨0, x, fun n => ⟨he_nonneg n, hxU n (Set.mem_univ n)⟩⟩
  -- Define `I := { A : Set ℕ | Tendsto (fun n => μ (A ∩ Set.Ici n)) atTop (nhds 0) }`
  let I : Set (Set ℕ) := { A : Set ℕ | Filter.Tendsto (fun n : ℕ => μ (A ∩ Set.Ici n)) Filter.atTop (nhds 0) }
  refine ⟨I, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- `∅ ∈ I`
    show Filter.Tendsto (fun n : ℕ => μ (∅ ∩ Set.Ici n)) Filter.atTop (nhds 0)
    simp [hμ_empty]
  · -- Downward closed
    intro A B hAB hB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => bot_le) ?_
    intro n; exact hμ_mono (Set.inter_subset_inter_left _ hAB)
  · -- Union closed
    intro A B hA hB
    have hsum := hA.add hB
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) ?_
    intro n
    dsimp only
    rw [Set.union_inter_distrib_right]
    exact hμ_subadd _ _
  · -- `Set.univ ∉ I`
    intro huniv
    change Filter.Tendsto (fun n : ℕ => μ (Set.univ ∩ Set.Ici n)) Filter.atTop (nhds 0) at huniv
    have htop : ∀ n : ℕ, μ (Set.univ ∩ Set.Ici n) = ⊤ := by
      intro n
      by_contra hne
      have hfin : μ (Finset.range n : Set ℕ) ≤ ENNReal.ofReal ((2 : ℝ) * (1 / 2 : ℝ) ^ 0) :=
        hμ_fin_ge _ 0 (Finset.finite_toSet _) (fun _ _ => Nat.zero_le _)
      have hcov : (Set.univ : Set ℕ) ⊆ (Finset.range n : Set ℕ) ∪ (Set.univ ∩ Set.Ici n) := by
        intro k _
        by_cases hk : k < n
        · exact Or.inl (Finset.mem_range.mpr hk)
        · exact Or.inr ⟨Set.mem_univ k, by change n ≤ k; omega⟩
      have hle : μ Set.univ ≤ μ (Finset.range n : Set ℕ) + μ (Set.univ ∩ Set.Ici n) :=
        le_trans (hμ_mono hcov) (hμ_subadd _ _)
      have hlt : μ (Finset.range n : Set ℕ) + μ (Set.univ ∩ Set.Ici n) < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hfin ENNReal.ofReal_lt_top, lt_top_iff_ne_top.mpr hne⟩
      rw [hμ_univ] at hle
      exact not_lt_of_ge hle hlt
    have h0 : Filter.Tendsto (fun _ : ℕ => (⊤ : ℝ≥0∞)) Filter.atTop (nhds 0) := by
      convert huniv using 1
      funext n; exact (htop n).symm
    have heq : (⊤ : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    exact ENNReal.top_ne_zero heq
  · -- Finite sets are in `I`
    intro A hAfin
    obtain ⟨N, hN⟩ := hAfin.bddAbove
    refine tendsto_atTop_of_eventually_const (i₀ := N + 1) (fun n hn => ?_)
    have hemp : A ∩ Set.Ici n = ∅ := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hkA; have := hN hkA; omega
    rw [hemp, hμ_empty]
  · -- Non-meager P-ideal property!
    intro A hAI hAge
    -- First show `μ (A n) ≤ ENNReal.ofReal (2 * (1/2)^n)` for every `n`
    have hμA_le : ∀ n : ℕ, μ (A n) ≤ ENNReal.ofReal ((2 : ℝ) * (1 / 2 : ℝ) ^ n) := by
      intro n
      refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
      have hlim : Filter.Tendsto (fun k : ℕ => μ (A n ∩ Set.Ici k)) Filter.atTop (nhds 0) := hAI n
      rw [ENNReal.tendsto_nhds_zero] at hlim
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε))
      have hcov : A n ⊆ (A n ∩ (Finset.range N : Set ℕ)) ∪ (A n ∩ Set.Ici N) := by
        intro k hk
        by_cases hlt : k < N
        · exact Or.inl ⟨hk, Finset.mem_range.mpr hlt⟩
        · exact Or.inr ⟨hk, by change N ≤ k; omega⟩
      calc μ (A n)
          ≤ μ (A n ∩ (Finset.range N : Set ℕ)) + μ (A n ∩ Set.Ici N) :=
            le_trans (hμ_mono hcov) (hμ_subadd _ _)
        _ ≤ ENNReal.ofReal ((2 : ℝ) * (1 / 2 : ℝ) ^ n) + (ε : ℝ≥0∞) :=
            add_le_add (hμ_fin_ge _ n ((Finset.finite_toSet _).subset Set.inter_subset_right)
              (fun k hk => hAge n k hk.1)) (hN N (le_refl N))
    -- Pick `x_n ≥ 0` with `‖x_n‖ ≤ 4 * (1/2)^n` and `∀ i ∈ A n, e i ≤ x_n`
    have hx_ex : ∀ n : ℕ, ∃ x : X.carrier, 0 ≤ x ∧ ‖x‖ ≤ (4 : ℝ) * (1 / 2 : ℝ) ^ n ∧ ∀ i ∈ A n, e i ≤ x := by
      intro n
      have hlt : μ (A n) < ENNReal.ofReal ((4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
        refine lt_of_le_of_lt (hμA_le n) ?_
        exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by
          have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
          linarith)
      obtain ⟨x, hx⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hx0, hx⟩ := iInf_lt_iff.mp hx
      obtain ⟨hxA, hnx⟩ := iInf_lt_iff.mp hx
      have hnorm_le : ‖x‖ ≤ (4 : ℝ) * (1 / 2 : ℝ) ^ n :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_of_lt hnx)
      exact ⟨x, hx0, hnorm_le, hxA⟩
    let xseq : ℕ → X.carrier := fun n => Classical.choose (hx_ex n)
    have hxseq_spec : ∀ n, 0 ≤ xseq n ∧ ‖xseq n‖ ≤ (4 : ℝ) * (1 / 2 : ℝ) ^ n ∧ ∀ i ∈ A n, e i ≤ xseq n :=
      fun n => Classical.choose_spec (hx_ex n)
    -- `((n + 1 : ℝ)) • xseq n → 0` in norm!
    let yseq : ℕ → X.carrier := fun n => ((n + 1 : ℕ) : ℝ) • xseq n
    have hy_null : Filter.Tendsto (fun n => ‖yseq n‖) Filter.atTop (nhds 0) := by
      -- `4 * (n + 1) * (1/2)^n → 0` using `(n + 1) * (1/2)^n ≤ 2 * (3/4)^n`? Even easier: `tendsto_pow_const_div_const_pow_of_one_lt`!
      have ht : Filter.Tendsto (fun n : ℕ => (4 : ℝ) * (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 1) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
        have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
          simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
        have h3 := (h1.add h2).const_mul (4 : ℝ)
        rw [add_zero, mul_zero] at h3
        convert h3 using 1
        funext n; simp only [pow_one, Nat.cast_add, Nat.cast_one]; ring
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
      dsimp only [yseq]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((n + 1 : ℕ) : ℝ) * ‖xseq n‖
          ≤ ((n + 1 : ℕ) : ℝ) * ((4 : ℝ) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (hxseq_spec n).2.1 (by positivity)
        _ = (4 : ℝ) * (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by rw [one_div_pow]; ring
    obtain ⟨φ, hφ_mono, _, u, hu⟩ := hNull yseq hy_null
    have hu0 : 0 ≤ u := by
      have hy0 : 0 ≤ yseq (φ 0) := by
        have := X.smul_le_smul_of_nonneg ((φ 0 + 1 : ℕ) : ℝ) (by positivity) 0 _ (hxseq_spec (φ 0)).1
        simpa [yseq] using this
      exact le_trans hy0 (hu 0).2
    let M : Set ℕ := Set.range φ
    have hM_inf : M.Infinite := Set.infinite_range_of_injective hφ_mono.injective
    refine ⟨M, hM_inf, ?_⟩
    -- Show `⋃ m ∈ M, A m ∈ I`!
    show Filter.Tendsto (fun n : ℕ => μ ((⋃ m ∈ M, A m) ∩ Set.Ici n)) Filter.atTop (nhds 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    -- Pick `K` such that `ENNReal.ofReal (‖u‖ / (K + 1)) < ε / 2`
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ENNReal.ofReal (‖u‖ / ((K + 1 : ℕ) : ℝ)) ≤ ε / 2 := by
      have ht : Filter.Tendsto (fun K : ℕ => ENNReal.ofReal (‖u‖ / ((K + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        have h1 : Filter.Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
        exact tendsto_const_nhds.div_atTop h1
      rw [ENNReal.tendsto_nhds_zero] at ht
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht (ε / 2) (ENNReal.half_pos (ne_of_gt hε)))
      exact ⟨K, hK K (le_refl K)⟩
    -- Bound the tail `B_K := ⋃ m ∈ M ∩ Set.Ici K, A m` by `‖u‖ / (K + 1)`
    let BK : Set ℕ := ⋃ m ∈ M ∩ Set.Ici K, A m
    have hμBK : μ BK ≤ ENNReal.ofReal (‖u‖ / ((K + 1 : ℕ) : ℝ)) := by
      let w : X.carrier := (1 / ((K + 1 : ℕ) : ℝ)) • u
      have hw0 : 0 ≤ w := by
        have := X.smul_le_smul_of_nonneg (1 / ((K + 1 : ℕ) : ℝ)) (by positivity) 0 u hu0
        simpa [w] using this
      have hwBK : ∀ i ∈ BK, e i ≤ w := by
        intro i hi
        rcases Set.mem_iUnion₂.mp hi with ⟨m, ⟨⟨j, rfl⟩, hφjK⟩, hiA⟩
        have hK_le : K ≤ φ j := hφjK
        have hpos_m : (0 : ℝ) < ((φ j + 1 : ℕ) : ℝ) := by positivity
        have h1 := X.smul_le_smul_of_nonneg (1 / ((φ j + 1 : ℕ) : ℝ)) (by positivity) _ _ (hu j).2
        dsimp only [Function.comp_apply] at h1
        have h2 : (1 / ((φ j + 1 : ℕ) : ℝ)) • yseq (φ j) = xseq (φ j) := by
          dsimp only [yseq]; rw [smul_smul, one_div_mul_cancel (ne_of_gt hpos_m), one_smul]
        rw [h2] at h1
        have hinv_le : 1 / ((φ j + 1 : ℕ) : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) := by
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ φ j + 1))
        exact le_trans ((hxseq_spec (φ j)).2.2 i hiA) (le_trans h1 (nl_smul_le_smul_right X hinv_le hu0))
      have hnw : ‖w‖ = ‖u‖ / ((K + 1 : ℕ) : ℝ) := by
        dsimp only [w]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
      rw [← hnw]
      exact iInf_le_of_le w (iInf_le_of_le hw0 (iInf_le_of_le hwBK (le_refl _)))
    -- The head `F := ⋃ m ∈ (Finset.range K : Set ℕ), A m` is a finite union of elements of `I`, hence in `I`!
    have hF_in_I : Filter.Tendsto (fun n : ℕ => μ ((⋃ m ∈ (Finset.range K : Set ℕ), A m) ∩ Set.Ici n)) Filter.atTop (nhds 0) := by
      have hfin_I : ∀ s : Finset ℕ, Filter.Tendsto (fun n : ℕ => μ ((⋃ m ∈ (s : Set ℕ), A m) ∩ Set.Ici n)) Filter.atTop (nhds 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp [hμ_empty]
        | insert a s ha ih =>
          have heq : (⋃ m ∈ ((insert a s : Finset ℕ) : Set ℕ), A m) = A a ∪ (⋃ m ∈ (s : Set ℕ), A m) := by
            ext k; simp
          rw [heq]
          have hsum := (hAI a).add ih
          rw [add_zero] at hsum
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) (fun n => ?_)
          dsimp only
          rw [Set.union_inter_distrib_right]
          exact hμ_subadd _ _
      exact hfin_I (Finset.range K)
    rw [ENNReal.tendsto_nhds_zero] at hF_in_I
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hF_in_I (ε / 2) (ENNReal.half_pos (ne_of_gt hε)))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hcov : (⋃ m ∈ M, A m) ∩ Set.Ici n ⊆ ((⋃ m ∈ (Finset.range K : Set ℕ), A m) ∩ Set.Ici n) ∪ BK := by
      rintro k ⟨hkU, hkn⟩
      rcases Set.mem_iUnion₂.mp hkU with ⟨m, hmM, hkm⟩
      by_cases hmK : m < K
      · exact Or.inl ⟨Set.mem_biUnion (Finset.mem_range.mpr hmK) hkm, hkn⟩
      · exact Or.inr (Set.mem_biUnion ⟨hmM, by change K ≤ m; omega⟩ hkm)
    calc μ ((⋃ m ∈ M, A m) ∩ Set.Ici n)
        ≤ μ ((⋃ m ∈ (Finset.range K : Set ℕ), A m) ∩ Set.Ici n) + μ BK :=
          le_trans (hμ_mono hcov) (hμ_subadd _ _)
      _ ≤ ε / 2 + ε / 2 := add_le_add (hN n hn) (le_trans hμBK hK)
      _ = ε := ENNReal.add_halves ε

private lemma main_proof :
    (∀ X : NormedLattice,
      letI := X.instNormedAddCommGroup
      letI := X.instLattice
      (IsMajorizingInCompletion X ↔
        ∀ x : ℕ → X.carrier, CauchySeq x → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsOrderBounded X (x ∘ φ)) ∧
      (IsMajorizingInCompletion X ↔
        ∀ x : ℕ → X.carrier, Monotone x → CauchySeq x → IsOrderBounded X x) ∧
      (IsMajorizingInCompletion X ↔
        ∀ x : ℕ → X.carrier, Summable (fun n => ‖x n‖) → IsOrderBounded X x)) ∧
    (∀ X : NormedLattice,
      letI := X.instNormedAddCommGroup
      HasNullOrderBoundedSubseq X ↔ ∀ C : Set X.carrier, IsRUClosed X C → IsClosed C) ∧
    ((∃ I : Set (Set ℕ), IsNonMeagerPIdeal I) ↔
      (∃ X : NormedLattice, HasNullOrderBoundedSubseq X ∧ ¬ IsMajorizingInCompletion X)) := by
  refine ⟨prop2_majorizing_equiv, prop3_ru_closed_equiv, ?_⟩
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨idealLattice hI, idealLattice_has_null_ob hI, idealLattice_not_majorizing hI⟩
  · rintro ⟨X, hNull, hNotMaj⟩
    exact exists_nonmeager_pideal_of_lattice X hNull hNotMaj

end OMA.P_arxiv_2604_09939

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_09939.main :=
  OMA.P_arxiv_2604_09939.main_proof
