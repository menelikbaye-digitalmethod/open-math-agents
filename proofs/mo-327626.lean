import OMAStatements.S_mo_327626
import Mathlib

/-
The answer is yes: the two classes coincide. The argument is ours (the page has no answer).

Notation: `X` is the Banach lattice, `T : X → E` the operator, `a⁺ = a ⊔ 0`.

Tools.
* `mazur`: a weakly null sequence has convex combinations of arbitrarily small norm (Hahn-Banach).
* `core`: if `(x_k)` is weakly null and `η > 0`, there is a finite set `F` of indices such that for
  every functional `φ` and all `z_k` with `|z_k| ≤ x_k`, some `m ∈ F` has `φ(z_m) ≤ ‖φ‖ η`
  (apply `φ` to the corresponding convex combination of the `z_k`, whose norm is small because the
  norm is a lattice norm).
* `dominated`: a sequence dominated in modulus by a weakly null sequence is weakly null.
* `bounded`: weakly null sequences are bounded (uniform boundedness principle).

Almost Dunford-Pettis implies positive completely continuous. Let `x_n ≥ 0` be weakly null.
1. `stepB`. For every `ε > 0` there are `u ≥ 0` and `N` with `‖T (x_n - u)⁺‖ ≤ ε` for `n ≥ N`.
   Otherwise choose `n_0 < n_1 < ...` with `‖T (z_{k+1} - 4^k (z_0 + ... + z_k))⁺‖ > ε`, where
   `z_k = x_{n_k}`. With `y = ∑ 2^{-k} z_k`, the elements
   `v_k = (z_{k+1} - 4^k (z_0 + ... + z_k) - 2^{-k} y)⁺` are pairwise disjoint, lie below
   `z_{k+1}` (so they form a weakly null sequence), and differ from
   `(z_{k+1} - 4^k (z_0 + ... + z_k))⁺` by at most `2^{-k} y`. So `‖T v_k‖` does not tend to `0`,
   a contradiction.
2. `step3`. If `0 ≤ y_n ≤ u` is weakly null then `‖T y_n‖ → 0`. Otherwise pass to a subsequence
   with `‖T y_n‖ ≥ 3ε` and choose norm one functionals `f_n` with `f_n (T y_n) = ‖T y_n‖`; put
   `φ_n = f_n ∘ T`. Using `core` and the pigeonhole principle on nested infinite sets of indices,
   select `m_0 < m_1 < ...` such that `φ_{m_s}(z) ≤ δ 2^{-r-1}` whenever `r < s` and
   `|z| ≤ y_{m_r}`. For a large integer `c`, `w_r = y_{m_r}` and
   `d_r = ((c w_r - c² (w_0 + ... + w_{r-1}))⁺ - u)⁺`, the `d_r` are pairwise disjoint and
   dominated by `c w_r`, hence weakly null, while a Riesz decomposition gives
   `φ_{m_r}(d_r) ≥ 3cε - c² δ - ‖T‖ ‖u‖ ≥ ε`. This contradicts the hypothesis on `T`.
3. Since `x_n = x_n ⊓ u + (x_n - u)⁺` and `(x_n ⊓ u)` is weakly null in `[0,u]`, steps 1 and 2 give
   `limsup ‖T x_n‖ ≤ ε` for every `ε`.

Positive completely continuous implies almost Dunford-Pettis (`easy_direction`). If `(x_n)` is
disjoint and weakly null then `(|x_n|)` is weakly null (`abs_weaklyNull`): for pairwise disjoint
elements the modulus of a convex combination is the convex combination of the moduli, so the
convex combinations of small norm given by `mazur` have small norm after taking moduli. Hence the
positive and negative parts of `x_n` are weakly null, and `T x_n = T x_n⁺ - T x_n⁻`.
-/

namespace OMA.Aux327626

open Filter Topology OMA.S_mo_327626

universe u v

variable {X : Type u} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
  [NormedSpace ℝ X] [IsOrderedModule ℝ X] [CompleteSpace X]

/-! ### Lattice facts -/

lemma pp_disj (a b : X) : (a - b)⁺ ⊓ (b - a)⁺ = 0 := by
  have h := posPart_inf_negPart_eq_zero (a - b)
  rwa [negPart_def, neg_sub, ← posPart_def] at h

lemma inf_add_le' (a b c : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ⊓ (b + c) ≤ a ⊓ b + a ⊓ c := by
  rw [inf_add, add_inf, add_inf]
  refine le_inf (le_inf ?_ ?_) (le_inf ?_ ?_)
  · exact inf_le_left.trans (le_add_of_nonneg_right ha)
  · exact inf_le_left.trans (le_add_of_nonneg_right hc)
  · exact inf_le_left.trans (le_add_of_nonneg_left hb)
  · exact inf_le_right

lemma inf_nsmul_eq_zero (a b : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ⊓ b = 0) (K : ℕ) :
    a ⊓ K • b = 0 := by
  induction K with
  | zero => simpa using ha
  | succ K ih =>
    apply le_antisymm
    · rw [succ_nsmul]
      have := inf_add_le' a (K • b) b ha (nsmul_nonneg hb K) hb
      rwa [ih, h, add_zero] at this
    · exact le_inf ha (nsmul_nonneg hb (K + 1))

lemma pp_smul_le (c : ℝ) (N : ℕ) (hc : 0 ≤ c) (hN : c ≤ N) (w : X) : (c • w)⁺ ≤ N • w⁺ := by
  rw [posPart_def]
  refine sup_le ?_ (nsmul_nonneg (posPart_nonneg w) N)
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact (smul_le_smul_of_nonneg_left (le_posPart w) hc).trans
    (smul_le_smul_of_nonneg_right hN (posPart_nonneg w))

/-- Two pieces cut by multiples of each other are disjoint. -/
lemma pp_disj_scaled (p q : X) (hp : 0 ≤ p) (β a : ℝ) (hβ : 0 < β) (ha : 1 ≤ a * β) :
    (p - β • q)⁺ ⊓ (q - a • p)⁺ = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge β⁻¹
  have h1 : (q - a • p)⁺ ≤ N • (β • q - p)⁺ := by
    have h2 : q - a • p ≤ β⁻¹ • (β • q - p) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
      have : β⁻¹ • p ≤ a • p := by
        apply smul_le_smul_of_nonneg_right _ hp
        rw [inv_le_iff_one_le_mul₀ hβ]
        exact ha
      exact sub_le_sub_left this q
    exact (posPart_mono h2).trans (pp_smul_le β⁻¹ N (inv_nonneg.mpr hβ.le) hN _)
  have h3 := inf_nsmul_eq_zero _ _ (posPart_nonneg (p - β • q)) (posPart_nonneg (β • q - p))
    (pp_disj p (β • q)) N
  apply le_antisymm
  · rw [← h3]
    exact inf_le_inf_left _ h1
  · exact le_inf (posPart_nonneg _) (posPart_nonneg _)

lemma pp_sub_le (a c : X) (hc : 0 ≤ c) : a⁺ - (a - c)⁺ ≤ c := by
  rw [sub_le_iff_le_add', posPart_def, posPart_def, sup_add, sub_add_cancel, zero_add]
  exact sup_le le_sup_left (hc.trans le_sup_right)

lemma pp_sub_nonneg (a c : X) (hc : 0 ≤ c) : 0 ≤ a⁺ - (a - c)⁺ :=
  sub_nonneg.mpr (posPart_mono (sub_le_self a hc))

lemma inf_add_pp (a b : X) : a ⊓ b + (a - b)⁺ = a := by
  rw [posPart_def]
  have h : (a - b) ⊔ 0 = a ⊔ b - b := by rw [sup_sub, sub_self]
  rw [h, ← add_sub_assoc, inf_add_sup, add_sub_cancel_right]

/-- Riesz decomposition of a positive element below a finite sum of positive elements. -/
lemma riesz {ι : Type} [DecidableEq ι] (s : Finset ι) (q : ι → X) (hq : ∀ i ∈ s, 0 ≤ q i) :
    ∀ p : X, 0 ≤ p → p ≤ ∑ i ∈ s, q i →
      ∃ pp : ι → X, (∀ i ∈ s, 0 ≤ pp i ∧ pp i ≤ q i) ∧ ∑ i ∈ s, pp i = p := by
  induction s using Finset.induction_on with
  | empty =>
    intro p hp hle
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp only [Finset.sum_empty] at hle ⊢
    exact le_antisymm hle hp |>.symm
  | insert a s ha ih =>
    intro p hp hle
    rw [Finset.sum_insert ha] at hle
    have hqa : 0 ≤ q a := hq a (Finset.mem_insert_self a s)
    have hqs : ∀ i ∈ s, 0 ≤ q i := fun i hi => hq i (Finset.mem_insert_of_mem hi)
    have h1 : 0 ≤ p - p ⊓ q a := sub_nonneg.mpr inf_le_left
    have h2 : p - p ⊓ q a ≤ ∑ i ∈ s, q i := by
      rw [sub_inf, sub_self]
      exact sup_le (Finset.sum_nonneg hqs) (sub_le_iff_le_add'.mpr hle)
    obtain ⟨pp, hpp, hsum⟩ := ih hqs (p - p ⊓ q a) h1 h2
    refine ⟨Function.update pp a (p ⊓ q a), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp only [Function.update_self]
        exact ⟨le_inf hp hqa, inf_le_right⟩
      · have hne : i ≠ a := fun h => ha (h ▸ his)
        simp only [Function.update_of_ne hne]
        exact hpp i his
    · rw [Finset.sum_insert ha, Function.update_self]
      have : ∑ i ∈ s, Function.update pp a (p ⊓ q a) i = ∑ i ∈ s, pp i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp only [Function.update_of_ne hne]
      rw [this, hsum]
      abel

lemma abs_smul_le (c : ℝ) (hc : 0 ≤ c) {z x : X} (h : |z| ≤ x) : |c • z| ≤ c • x := by
  apply abs_le'.mpr
  constructor
  · exact smul_le_smul_of_nonneg_left ((le_abs_self z).trans h) hc
  · rw [← smul_neg]
    exact smul_le_smul_of_nonneg_left ((neg_le_abs z).trans h) hc

lemma abs_sum_smul_le {ι : Type*} (t : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i)
    (z x : ι → X) (h : ∀ i ∈ t, |z i| ≤ x i) :
    |∑ i ∈ t, w i • z i| ≤ ∑ i ∈ t, w i • x i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact abs_smul_le _ (hw a (Finset.mem_insert_self a s)) (h a (Finset.mem_insert_self a s))
    · exact ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Solidity in the form used below. -/
lemma norm_le_of_abs_le {z a : X} (h : |z| ≤ a) : ‖z‖ ≤ ‖a‖ := by
  have ha : 0 ≤ a := (abs_nonneg z).trans h
  exact norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg ha])

/-! ### Weakly null sequences -/

lemma wn_comp {x : ℕ → X} (hx : WeaklyNull x) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    WeaklyNull (x ∘ σ) :=
  fun φ => (hx φ).comp hσ.tendsto_atTop

/-- Mazur: a weakly null sequence has convex combinations of arbitrarily small norm. -/
lemma mazur {x : ℕ → X} (hx : WeaklyNull x) {η : ℝ} (hη : 0 < η) :
    ∃ a ∈ convexHull ℝ (Set.range x), ‖a‖ < η := by
  by_contra hcon
  push Not at hcon
  have h0 : (0 : X) ∉ closure (convexHull ℝ (Set.range x)) := by
    intro h0
    rw [Metric.mem_closure_iff] at h0
    obtain ⟨b, hb, hdist⟩ := h0 η hη
    rw [dist_zero_left] at hdist
    exact absurd (hcon b hb) (not_le.mpr hdist)
  obtain ⟨f, s, hfs, hb⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (Set.range x)).closure isClosed_closure h0
  rw [map_zero] at hfs
  have h1 : ∀ n, s < f (x n) := fun n =>
    hb _ (subset_closure (subset_convexHull ℝ _ (Set.mem_range_self n)))
  have h2 := (hx f).eventually (gt_mem_nhds hfs)
  obtain ⟨n, hn⟩ := h2.exists
  exact absurd (h1 n) (not_lt.mpr hn.le)

/-- The uniform consequence of Mazur's lemma and solidity. -/
lemma core {x : ℕ → X} (hx : WeaklyNull x) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset ℕ, ∀ (φ : X →L[ℝ] ℝ) (z : ℕ → X), (∀ k, |z k| ≤ x k) →
      ∃ m ∈ F, φ (z m) ≤ ‖φ‖ * η := by
  classical
  obtain ⟨a, ha, hnorm⟩ := mazur hx hη
  rw [convexHull_eq] at ha
  obtain ⟨ι, t, w, zz, hw0, hw1, hzz, hcm⟩ := ha
  rw [Finset.centerMass_eq_of_sum_1 t zz hw1] at hcm
  have hk : ∀ i, ∃ k : ℕ, i ∈ t → zz i = x k := by
    intro i
    by_cases hi : i ∈ t
    · obtain ⟨k, hk⟩ := hzz i hi
      exact ⟨k, fun _ => hk.symm⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose k hk using hk
  refine ⟨t.image k, ?_⟩
  intro φ z hz
  by_contra hcon
  push Not at hcon
  have hall : ∀ i ∈ t, ‖φ‖ * η < φ (z (k i)) := fun i hi =>
    hcon (k i) (Finset.mem_image_of_mem k hi)
  have habs : |∑ i ∈ t, w i • z (k i)| ≤ a := by
    rw [← hcm]
    have := abs_sum_smul_le t w hw0 (fun i => z (k i)) (fun i => x (k i)) (fun i _ => hz (k i))
    refine this.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i hi
    rw [hk i hi]
  have hn := norm_le_of_abs_le habs
  have h1 : φ (∑ i ∈ t, w i • z (k i)) ≤ ‖φ‖ * η := by
    refine (le_abs_self _).trans ((φ.le_opNorm _).trans ?_)
    exact mul_le_mul_of_nonneg_left (hn.trans hnorm.le) (norm_nonneg φ)
  rw [map_sum] at h1
  have h2 : ∑ i ∈ t, w i * (‖φ‖ * η) < ∑ i ∈ t, φ (w i • z (k i)) := by
    have hpos : ∃ i ∈ t, 0 < w i := by
      by_contra hno
      push Not at hno
      have : ∑ i ∈ t, w i = 0 :=
        Finset.sum_eq_zero fun i hi => le_antisymm (hno i hi) (hw0 i hi)
      rw [this] at hw1
      exact zero_ne_one hw1
    obtain ⟨i0, hi0, hw0'⟩ := hpos
    apply Finset.sum_lt_sum
    · intro i hi
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hall i hi).le (hw0 i hi)
    · refine ⟨i0, hi0, ?_⟩
      rw [map_smul, smul_eq_mul]
      exact mul_lt_mul_of_pos_left (hall i0 hi0) hw0'
  rw [← Finset.sum_mul, hw1, one_mul] at h2
  linarith

/-- A sequence dominated in modulus by a weakly null sequence is weakly null. -/
lemma dominated {x d : ℕ → X} (hx : WeaklyNull x) (hd : ∀ k, |d k| ≤ x k) : WeaklyNull d := by
  have key : ∀ (φ : X →L[ℝ] ℝ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop, φ (d n) < δ := by
    intro φ δ hδ
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨σ, hσ, hσd⟩ := extraction_of_frequently_atTop hcon
    have hη : 0 < δ / (2 * (‖φ‖ + 1)) := by positivity
    obtain ⟨F, hF⟩ := core (wn_comp hx hσ) hη
    obtain ⟨m, -, hm⟩ := hF φ (d ∘ σ) (fun k => hd (σ k))
    have h1 : ‖φ‖ * (δ / (2 * (‖φ‖ + 1))) < δ := by
      have hφ := norm_nonneg φ
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact hσd m (lt_of_le_of_lt hm h1)
  intro φ
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1 := key φ δ hδ
  have h2 := key (-φ) δ hδ
  obtain ⟨N, hN⟩ := (h1.and h2).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_lt]
  simp only [ContinuousLinearMap.neg_apply] at h4
  constructor <;> linarith

/-- A weakly null sequence is norm bounded (uniform boundedness principle). -/
lemma bounded {x : ℕ → X} (hx : WeaklyNull x) : ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B := by
  have h : ∀ φ : X →L[ℝ] ℝ, ∃ C, ∀ n, ‖(NormedSpace.inclusionInDoubleDual ℝ X (x n)) φ‖ ≤ C := by
    intro φ
    obtain ⟨C, hC⟩ := (hx φ).norm.bddAbove_range
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus h
  refine ⟨max C 0, fun n => ?_⟩
  apply NormedSpace.norm_le_dual_bound ℝ (x n) (le_max_right C 0)
  intro f
  have h1 : ‖(NormedSpace.inclusionInDoubleDual ℝ X (x n)) f‖ ≤
      ‖NormedSpace.inclusionInDoubleDual ℝ X (x n)‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖NormedSpace.inclusionInDoubleDual ℝ X (x n)‖ * ‖f‖ ≤ max C 0 * ‖f‖ :=
    mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (norm_nonneg f)
  simpa using h1.trans h2

end OMA.Aux327626

namespace OMA.Aux327626

open Filter Topology OMA.S_mo_327626

universe u v

variable {X : Type u} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
  [NormedSpace ℝ X] [IsOrderedModule ℝ X] [CompleteSpace X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Domination: up to `ε`, the operator only sees the part of `x n` below a fixed element `u`. -/
lemma stepB (T : X →L[ℝ] E) (hT : AlmostDunfordPettis T) {x : ℕ → X} (hx0 : ∀ n, 0 ≤ x n)
    (hx : WeaklyNull x) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : X, 0 ≤ u ∧ ∃ N, ∀ n, N ≤ n → ‖T ((x n - u)⁺)‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  choose! g hg using hcon
  obtain ⟨B, hB⟩ := bounded hx
  let st : ℕ → ℕ × X := fun k => Nat.rec (0, x 0)
    (fun k p => (g ((4 : ℝ) ^ k • p.2) (p.1 + 1), p.2 + x (g ((4 : ℝ) ^ k • p.2) (p.1 + 1)))) k
  let nk : ℕ → ℕ := fun k => (st k).1
  let s : ℕ → X := fun k => (st k).2
  let z : ℕ → X := fun k => x (nk k)
  have hs : ∀ k, s (k + 1) = s k + z (k + 1) := fun k => rfl
  have hs0 : s 0 = z 0 := rfl
  have hz0 : ∀ k, 0 ≤ z k := fun k => hx0 _
  have hsnn : ∀ k, 0 ≤ s k := by
    intro k
    induction k with
    | zero => exact hz0 0
    | succ k ih => rw [hs]; exact add_nonneg ih (hz0 (k + 1))
  have hzs : ∀ k i, i ≤ k → z i ≤ s k := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Nat.le_zero.mp hi, hs0]
    | succ k ih =>
      intro i hi
      rw [hs]
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact (ih i (Nat.lt_succ_iff.mp h)).trans (le_add_of_nonneg_right (hz0 (k + 1)))
      · have hik : i = k + 1 := le_antisymm hi h
        rw [hik]
        exact le_add_of_nonneg_left (hsnn k)
  have hu : ∀ k, 0 ≤ (4 : ℝ) ^ k • s k := fun k => smul_nonneg (by positivity) (hsnn k)
  have hstep : ∀ k, nk k + 1 ≤ nk (k + 1) ∧ ε < ‖T ((z (k + 1) - (4 : ℝ) ^ k • s k)⁺)‖ :=
    fun k => hg _ (hu k) _
  have hmono : StrictMono nk := strictMono_nat_of_lt_succ (fun k => (hstep k).1)
  have hsum : Summable (fun k => ((1 : ℝ) / 2) ^ k • z k) := by
    apply Summable.of_norm_bounded (g := fun k => ((1 : ℝ) / 2) ^ k * (max B 0))
      (summable_geometric_two.mul_right _)
    intro k
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left _ _)) (by positivity)
  let y : X := ∑' k, ((1 : ℝ) / 2) ^ k • z k
  have hterm : ∀ k, 0 ≤ ((1 : ℝ) / 2) ^ k • z k := fun k => smul_nonneg (by positivity) (hz0 k)
  have hy0 : 0 ≤ y := tsum_nonneg hterm
  have hyk : ∀ m, ((1 : ℝ) / 2) ^ m • z m ≤ y := fun m => hsum.le_tsum m (fun j _ => hterm j)
  let v : ℕ → X := fun k => (z (k + 1) - (4 : ℝ) ^ k • s k - ((1 : ℝ) / 2) ^ k • y)⁺
  have hv0 : ∀ k, 0 ≤ v k := fun k => posPart_nonneg _
  have hc0 : ∀ k, 0 ≤ ((1 : ℝ) / 2) ^ k • y := fun k => smul_nonneg (by positivity) hy0
  have hvz : ∀ k, v k ≤ z (k + 1) := by
    intro k
    have h1 : z (k + 1) - (4 : ℝ) ^ k • s k - ((1 : ℝ) / 2) ^ k • y ≤ z (k + 1) :=
      (sub_le_self _ (hc0 k)).trans (sub_le_self _ (hu k))
    calc v k ≤ (z (k + 1))⁺ := posPart_mono h1
      _ = z (k + 1) := posPart_eq_self.mpr (hz0 (k + 1))
  have hvdisj : ∀ k m, k < m → v k ⊓ v m = 0 := by
    intro k m hkm
    have h1 : v k ≤ (z (k + 1) - (((1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2) ^ (m + 1)) • z (m + 1))⁺ := by
      apply posPart_mono
      have ha : (((1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2) ^ (m + 1)) • z (m + 1) ≤ ((1 : ℝ) / 2) ^ k • y := by
        rw [mul_smul]
        exact smul_le_smul_of_nonneg_left (hyk (m + 1)) (by positivity)
      exact sub_le_sub (sub_le_self _ (hu k)) ha
    have h2 : v m ≤ (z (m + 1) - (4 : ℝ) ^ m • z (k + 1))⁺ := by
      apply posPart_mono
      have ha : (4 : ℝ) ^ m • z (k + 1) ≤ (4 : ℝ) ^ m • s m :=
        smul_le_smul_of_nonneg_left (hzs m (k + 1) hkm) (by positivity)
      exact (sub_le_self _ (hc0 m)).trans (sub_le_sub_left ha _)
    have hab : 1 ≤ (4 : ℝ) ^ m * (((1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2) ^ (m + 1)) := by
      have e1 : ((1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2) ^ (m + 1) = ((1 : ℝ) / 2) ^ (k + (m + 1)) :=
        (pow_add _ _ _).symm
      have e2 : ((1 : ℝ) / 2) ^ (2 * m) ≤ ((1 : ℝ) / 2) ^ (k + (m + 1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have e3 : (4 : ℝ) ^ m * ((1 : ℝ) / 2) ^ (2 * m) = 1 := by
        rw [pow_mul, ← mul_pow]
        norm_num
      calc (1 : ℝ) = (4 : ℝ) ^ m * ((1 : ℝ) / 2) ^ (2 * m) := e3.symm
        _ ≤ (4 : ℝ) ^ m * ((1 : ℝ) / 2) ^ (k + (m + 1)) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = (4 : ℝ) ^ m * (((1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2) ^ (m + 1)) := by rw [e1]
    have h3 := pp_disj_scaled (z (k + 1)) (z (m + 1)) (hz0 (k + 1))
      (((1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2) ^ (m + 1)) ((4 : ℝ) ^ m) (by positivity) hab
    apply le_antisymm
    · rw [← h3]
      exact inf_le_inf h1 h2
    · exact le_inf (hv0 k) (hv0 m)
  have hdis : ∀ a b, a ≠ b → |v a| ⊓ |v b| = 0 := by
    intro a b hab
    rw [abs_of_nonneg (hv0 a), abs_of_nonneg (hv0 b)]
    rcases lt_or_gt_of_ne hab with h | h
    · exact hvdisj a b h
    · rw [inf_comm]
      exact hvdisj b a h
  have hσ : StrictMono (fun k => nk (k + 1)) := fun a b hab => hmono (Nat.succ_lt_succ hab)
  have hvw : WeaklyNull v :=
    dominated (wn_comp hx hσ) (fun k => by rw [abs_of_nonneg (hv0 k)]; exact hvz k)
  have hTv := hT v hdis hvw
  have hdiff : ∀ k, ‖T ((z (k + 1) - (4 : ℝ) ^ k • s k)⁺)‖ ≤
      ‖T (v k)‖ + ‖T‖ * (((1 : ℝ) / 2) ^ k * ‖y‖) := by
    intro k
    set a := z (k + 1) - (4 : ℝ) ^ k • s k with ha
    have h1 : |a⁺ - v k| ≤ ((1 : ℝ) / 2) ^ k • y := by
      rw [abs_of_nonneg (pp_sub_nonneg a _ (hc0 k))]
      exact pp_sub_le a _ (hc0 k)
    have h2 : ‖a⁺ - v k‖ ≤ ((1 : ℝ) / 2) ^ k * ‖y‖ := by
      have := norm_le_of_abs_le h1
      rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at this
    have h3 : T (a⁺) = T (v k) + T (a⁺ - v k) := by rw [← map_add]; congr 1; abel
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg T))
  have hlim : Tendsto (fun k => ‖T (v k)‖ + ‖T‖ * (((1 : ℝ) / 2) ^ k * ‖y‖)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 := (h1.mul_const ‖y‖).const_mul ‖T‖
    simpa using hTv.add h2
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact absurd ((hstep k).2.trans_le (hdiff k)) (not_lt.mpr hk.le)

end OMA.Aux327626

namespace OMA.Aux327626

open Filter Topology OMA.S_mo_327626

universe u v

variable {X : Type u} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
  [NormedSpace ℝ X] [IsOrderedModule ℝ X] [CompleteSpace X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma geom_sum_le (r : ℕ) : ∑ i ∈ Finset.range r, ((1 : ℝ) / 2) ^ (i + 1) ≤ 1 := by
  have h : ∀ r : ℕ, ∑ i ∈ Finset.range r, ((1 : ℝ) / 2) ^ (i + 1) = 1 - ((1 : ℝ) / 2) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h]
  have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ r := by positivity
  linarith

/-- The order bounded case, by contradiction: a weakly null sequence in `[0,u]` on which `T` stays
large yields a disjoint weakly null sequence on which `T` stays large. -/
lemma step3_aux (T : X →L[ℝ] E) (hT : AlmostDunfordPettis T) {u : X} {y : ℕ → X}
    (hy0 : ∀ n, 0 ≤ y n) (hyu : ∀ n, y n ≤ u) (hy : WeaklyNull y) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hbig : ∀ n, ε₀ ≤ ‖T (y n)‖) : False := by
  classical
  set ε := ε₀ / 3 with hε
  have hεpos : 0 < ε := by positivity
  have hbig' : ∀ n, 3 * ε ≤ ‖T (y n)‖ := fun n => by rw [hε]; linarith [hbig n]
  have hu0 : 0 ≤ u := (hy0 0).trans (hyu 0)
  have hf : ∀ n, ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ f (T (y n)) = ‖T (y n)‖ := by
    intro n
    have hne : ‖T (y n)‖ ≠ 0 := by
      have := hbig' n
      intro h
      rw [h] at this
      linarith
    obtain ⟨f, h1, h2⟩ := exists_dual_vector ℝ (T (y n)) hne
    exact ⟨f, h1, by simpa using h2⟩
  choose f hf1 hf2 using hf
  let φ : ℕ → X →L[ℝ] ℝ := fun n => (f n).comp T
  have hφnorm : ∀ n, ‖φ n‖ ≤ ‖T‖ := fun n => by
    have := (f n).opNorm_comp_le T
    rwa [hf1 n, one_mul] at this
  have hφT : ∀ n (d : X), φ n d ≤ ‖T d‖ := fun n d => by
    have h1 : ‖(f n) (T d)‖ ≤ ‖f n‖ * ‖T d‖ := (f n).le_opNorm _
    rw [hf1 n, one_mul] at h1
    exact (le_abs_self _).trans h1
  have hφy : ∀ n, 3 * ε ≤ φ n (y n) := fun n => by
    show 3 * ε ≤ (f n) (T (y n))
    rw [hf2 n]
    exact hbig' n
  obtain ⟨K, hK⟩ := exists_nat_ge (‖T‖ * ‖u‖ / ε + 1)
  set c : ℝ := (K : ℝ) with hc
  have hc1 : 1 ≤ c := by
    have : 0 ≤ ‖T‖ * ‖u‖ / ε := by positivity
    linarith
  have hcpos : 0 < c := by linarith
  have hcu : ‖T‖ * ‖u‖ ≤ c * ε := by
    have : ‖T‖ * ‖u‖ / ε ≤ c := by linarith
    rwa [div_le_iff₀ hεpos] at this
  set δ : ℝ := ε / c with hδ
  have hδpos : 0 < δ := by positivity
  let δr : ℕ → ℝ := fun r => δ * ((1 : ℝ) / 2) ^ (r + 1)
  have hδr : ∀ r, 0 < δr r := fun r => by positivity
  have ext : ∀ (A : {A : Set ℕ // A.Infinite}) (r : ℕ), ∃ m ∈ A.1,
      ∃ A' : {A : Set ℕ // A.Infinite}, A'.1 ⊆ A.1 ∧
        ∀ n ∈ A'.1, m < n ∧ ∀ w, |w| ≤ y m → φ n w ≤ δr r := by
    rintro ⟨A, hA⟩ r
    haveI : Infinite A := hA.to_subtype
    let σ := Nat.orderEmbeddingOfSet A
    have hσmono : StrictMono σ := σ.strictMono
    have hσA : ∀ k, σ k ∈ A := fun k => by
      have h := Set.mem_range_self (f := σ) k
      rwa [Nat.orderEmbeddingOfSet_range A] at h
    have hη : 0 < δr r / (‖T‖ + 1) := div_pos (hδr r) (by positivity)
    obtain ⟨F, hF⟩ := core (wn_comp hy hσmono) hη
    have hgood : ∀ n, ∃ k ∈ F, ∀ w, |w| ≤ y (σ k) → φ n w ≤ δr r := by
      intro n
      by_contra hno
      push Not at hno
      let zc : ℕ → X := fun k =>
        if h : ∃ w, |w| ≤ y (σ k) ∧ δr r < φ n w then h.choose else 0
      have hzc : ∀ k, |zc k| ≤ (y ∘ σ) k := by
        intro k
        by_cases h : ∃ w, |w| ≤ y (σ k) ∧ δr r < φ n w
        · simp only [zc, dif_pos h]
          exact h.choose_spec.1
        · simp only [zc, dif_neg h, abs_zero]
          exact hy0 _
      obtain ⟨k, hkF, hk⟩ := hF (φ n) zc hzc
      have h := hno k hkF
      have h2 : δr r < φ n (zc k) := by
        simp only [zc, dif_pos h]
        exact h.choose_spec.2
      have hTn := norm_nonneg T
      have h4 : ‖φ n‖ * (δr r / (‖T‖ + 1)) ≤ ‖T‖ * (δr r / (‖T‖ + 1)) :=
        mul_le_mul_of_nonneg_right (hφnorm n) hη.le
      have h5 : ‖T‖ * (δr r / (‖T‖ + 1)) < δr r := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [hδr r]
      linarith
    obtain ⟨L, hL⟩ : ∃ L, ∀ k ∈ F, σ k ≤ L :=
      ⟨F.sup σ, fun k hk => Finset.le_sup (f := σ) hk⟩
    have hA1 : {n ∈ A | L < n}.Infinite := by
      have h : {n ∈ A | L < n} = A \ Set.Iic L := by
        ext n
        simp
      rw [h]
      exact hA.diff (Set.finite_Iic L)
    have hex : ∃ k ∈ F, {n ∈ {n ∈ A | L < n} | ∀ w, |w| ≤ y (σ k) → φ n w ≤ δr r}.Infinite := by
      by_contra hno
      have hfin : ∀ k ∈ (F : Set ℕ),
          {n ∈ {n ∈ A | L < n} | ∀ w, |w| ≤ y (σ k) → φ n w ≤ δr r}.Finite := by
        intro k hk
        by_contra h
        exact hno ⟨k, Finset.mem_coe.mp hk, h⟩
      apply hA1
      apply (Set.Finite.biUnion F.finite_toSet hfin).subset
      intro n hn
      obtain ⟨k, hkF, hk⟩ := hgood n
      exact Set.mem_biUnion (Finset.mem_coe.mpr hkF) ⟨hn, hk⟩
    obtain ⟨k, hkF, hkinf⟩ := hex
    refine ⟨σ k, hσA k, ⟨_, hkinf⟩, ?_, ?_⟩
    · intro n hn
      exact hn.1.1
    · intro n hn
      exact ⟨lt_of_le_of_lt (hL k hkF) hn.1.2, hn.2⟩
  choose fm hfm fA hfA hfA' using ext
  let Sq : ℕ → {A : Set ℕ // A.Infinite} :=
    fun r => Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun r A => fA A r) r
  let mr : ℕ → ℕ := fun r => fm (Sq r) r
  have hSq : ∀ r, (Sq (r + 1)).1 ⊆ (Sq r).1 := fun r => hfA (Sq r) r
  have hSqanti : ∀ r r', r ≤ r' → (Sq r').1 ⊆ (Sq r).1 := by
    intro r r' h
    induction r', h using Nat.le_induction with
    | base => exact subset_rfl
    | succ r' _ ih => exact (hSq r').trans ih
  have hmrmem : ∀ r, mr r ∈ (Sq r).1 := fun r => hfm (Sq r) r
  have hpair : ∀ r r', r < r' →
      mr r < mr r' ∧ ∀ w, |w| ≤ y (mr r) → φ (mr r') w ≤ δr r := by
    intro r r' h
    exact hfA' (Sq r) r (mr r') (hSqanti (r + 1) r' h (hmrmem r'))
  have hmrmono : StrictMono mr := fun a b hab => (hpair a b hab).1
  let w : ℕ → X := fun r => y (mr r)
  have hw0 : ∀ r, 0 ≤ w r := fun r => hy0 (mr r)
  have hwu : ∀ r, w r ≤ u := fun r => hyu (mr r)
  let S : ℕ → X := fun r => ∑ i ∈ Finset.range r, w i
  have hS0 : ∀ r, 0 ≤ S r := fun r => Finset.sum_nonneg (fun i _ => hw0 i)
  have hwS : ∀ i r, i < r → w i ≤ S r := fun i r h =>
    Finset.single_le_sum (f := w) (fun j _ => hw0 j) (Finset.mem_range.mpr h)
  let A : ℕ → X := fun r => (c • w r - (c * c) • S r)⁺
  let d : ℕ → X := fun r => (A r - u)⁺
  have hA0 : ∀ r, 0 ≤ A r := fun r => posPart_nonneg _
  have hd0 : ∀ r, 0 ≤ d r := fun r => posPart_nonneg _
  have hcw0 : ∀ r, 0 ≤ c • w r := fun r => smul_nonneg hcpos.le (hw0 r)
  have hAle : ∀ r, A r ≤ c • w r := by
    intro r
    have h1 : c • w r - (c * c) • S r ≤ c • w r :=
      sub_le_self _ (smul_nonneg (by positivity) (hS0 r))
    calc A r ≤ (c • w r)⁺ := posPart_mono h1
      _ = c • w r := posPart_eq_self.mpr (hcw0 r)
  have hdA : ∀ r, d r ≤ A r := by
    intro r
    calc d r ≤ (A r)⁺ := posPart_mono (sub_le_self _ hu0)
      _ = A r := posPart_eq_self.mpr (hA0 r)
  have hddisj : ∀ i r, i < r → d i ⊓ d r = 0 := by
    intro i r hir
    have h1 : d i ≤ (c • w i - u)⁺ := posPart_mono (sub_le_sub_right (hAle i) u)
    have h2 : d r ≤ K • (u - c • w i)⁺ := by
      refine (hdA r).trans ?_
      have h3 : c • w r - (c * c) • S r ≤ c • (u - c • w i) := by
        rw [smul_sub, mul_smul]
        exact sub_le_sub (smul_le_smul_of_nonneg_left (hwu r) hcpos.le)
          (smul_le_smul_of_nonneg_left
            (smul_le_smul_of_nonneg_left (hwS i r hir) hcpos.le) hcpos.le)
      exact (posPart_mono h3).trans (pp_smul_le c K hcpos.le (le_of_eq hc) _)
    have h4 := inf_nsmul_eq_zero _ _ (posPart_nonneg (c • w i - u))
      (posPart_nonneg (u - c • w i)) (pp_disj (c • w i) u) K
    apply le_antisymm
    · rw [← h4]
      exact inf_le_inf h1 h2
    · exact le_inf (hd0 i) (hd0 r)
  have hdis : ∀ a b, a ≠ b → |d a| ⊓ |d b| = 0 := by
    intro a b hab
    rw [abs_of_nonneg (hd0 a), abs_of_nonneg (hd0 b)]
    rcases lt_or_gt_of_ne hab with h | h
    · exact hddisj a b h
    · rw [inf_comm]
      exact hddisj b a h
  have hcw : WeaklyNull (fun r => c • w r) := by
    intro ψ
    have h := ((wn_comp hy hmrmono) ψ).const_mul c
    simpa using h
  have hdw : WeaklyNull d :=
    dominated hcw (fun r => by rw [abs_of_nonneg (hd0 r)]; exact (hdA r).trans (hAle r))
  have hTd := hT d hdis hdw
  have hlow : ∀ r, ε ≤ ‖T (d r)‖ := by
    intro r
    have hb0 : 0 ≤ (c * c) • S r := smul_nonneg (by positivity) (hS0 r)
    have e1 : c • w r ⊓ (c * c) • S r + A r = c • w r := inf_add_pp _ _
    have e2 : A r ⊓ u + d r = A r := inf_add_pp (A r) u
    have hp : φ (mr r) (c • w r ⊓ (c * c) • S r) ≤ c * ε := by
      have hbsum : (c * c) • S r = ∑ i ∈ Finset.range r, (c * c) • w i := Finset.smul_sum
      obtain ⟨pp, hpp, hppsum⟩ := riesz (Finset.range r) (fun i => (c * c) • w i)
        (fun i _ => smul_nonneg (by positivity) (hw0 i)) (c • w r ⊓ (c * c) • S r)
        (le_inf (hcw0 r) hb0) (inf_le_right.trans (le_of_eq hbsum))
      rw [← hppsum, map_sum]
      have hcc : 0 < c * c := by positivity
      have hterm : ∀ i ∈ Finset.range r, φ (mr r) (pp i) ≤ (c * c) * δr i := by
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        have hz : |(c * c)⁻¹ • pp i| ≤ y (mr i) := by
          rw [abs_of_nonneg (smul_nonneg (inv_nonneg.mpr hcc.le) (hpp i hi).1)]
          have := smul_le_smul_of_nonneg_left (hpp i hi).2 (inv_nonneg.mpr hcc.le)
          rwa [smul_smul, inv_mul_cancel₀ hcc.ne', one_smul] at this
        have h1 := (hpair i r hir).2 _ hz
        rw [map_smul, smul_eq_mul] at h1
        have h2 : φ (mr r) (pp i) = (c * c) * ((c * c)⁻¹ * φ (mr r) (pp i)) := by
          field_simp
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 hcc.le
      calc ∑ i ∈ Finset.range r, φ (mr r) (pp i)
          ≤ ∑ i ∈ Finset.range r, (c * c) * δr i := Finset.sum_le_sum hterm
        _ = (c * c) * δ * ∑ i ∈ Finset.range r, ((1 : ℝ) / 2) ^ (i + 1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            simp only [δr]
            ring
        _ ≤ (c * c) * δ * 1 := mul_le_mul_of_nonneg_left (geom_sum_le r) (by positivity)
        _ = c * ε := by
            rw [hδ]
            field_simp
    have he : φ (mr r) (A r ⊓ u) ≤ c * ε := by
      have h1 : |A r ⊓ u| ≤ u := by
        rw [abs_of_nonneg (le_inf (hA0 r) hu0)]
        exact inf_le_right
      have h2 := norm_le_of_abs_le h1
      calc φ (mr r) (A r ⊓ u) ≤ ‖φ (mr r)‖ * ‖A r ⊓ u‖ :=
            (le_abs_self _).trans ((φ (mr r)).le_opNorm _)
        _ ≤ ‖T‖ * ‖u‖ := mul_le_mul (hφnorm _) h2 (norm_nonneg _) (norm_nonneg _)
        _ ≤ c * ε := hcu
    have ha : 3 * (c * ε) ≤ φ (mr r) (c • w r) := by
      rw [map_smul, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (hφy (mr r)) hcpos.le
      linarith
    have hsplit : φ (mr r) (c • w r) =
        φ (mr r) (c • w r ⊓ (c * c) • S r) + φ (mr r) (A r ⊓ u) + φ (mr r) (d r) := by
      rw [← map_add, ← map_add]
      congr 1
      rw [add_assoc, e2, e1]
    have h5 : c * ε ≤ φ (mr r) (d r) := by linarith
    have h6 : ε ≤ c * ε := by nlinarith
    exact (h6.trans h5).trans (hφT _ _)
  obtain ⟨r, hr⟩ := (hTd.eventually (gt_mem_nhds hεpos)).exists
  exact absurd (hlow r) (not_le.mpr hr)

lemma step3 (T : X →L[ℝ] E) (hT : AlmostDunfordPettis T) {u : X} {y : ℕ → X}
    (hy0 : ∀ n, 0 ≤ y n) (hyu : ∀ n, y n ≤ u) (hy : WeaklyNull y) :
    Tendsto (fun n => ‖T (y n)‖) atTop (𝓝 0) := by
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨ε₀, hε₀, hfar⟩ := hcon
  have hfreq : ∃ᶠ n in atTop, ε₀ ≤ ‖T (y n)‖ := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, h1⟩ := hfar N
    refine ⟨n, hn, ?_⟩
    simpa [Real.dist_eq] using h1
  obtain ⟨τ, hτ, hτy⟩ := extraction_of_frequently_atTop hfreq
  exact step3_aux T hT (y := y ∘ τ) (fun n => hy0 _) (fun n => hyu _) (wn_comp hy hτ) hε₀ hτy

end OMA.Aux327626


namespace OMA.Aux327626

open Filter Topology OMA.S_mo_327626

universe u v

variable {X : Type u} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
  [NormedSpace ℝ X] [IsOrderedModule ℝ X] [CompleteSpace X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Disjoint sequences: the easy inclusion -/

lemma smul_abs_le (c : ℝ) (hc : 0 ≤ c) (x : X) : c • |x| ≤ |c • x| := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · have h1 : x ≤ c⁻¹ • |c • x| := by
      have := smul_le_smul_of_nonneg_left (le_abs_self (c • x)) (inv_nonneg.mpr hc)
      rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at this
    have h2 : -x ≤ c⁻¹ • |c • x| := by
      have := smul_le_smul_of_nonneg_left (neg_le_abs (c • x)) (inv_nonneg.mpr hc)
      rwa [← smul_neg, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at this
    have h3 : |x| ≤ c⁻¹ • |c • x| := abs_le'.mpr ⟨h1, h2⟩
    have := smul_le_smul_of_nonneg_left h3 hc
    rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

lemma abs_add_of_disj (a b : X) (h : |a| ⊓ |b| = 0) : |a| + |b| ≤ |a + b| := by
  have h1 : |a| ⊔ |b| = |a| + |b| := by
    have := inf_add_sup |a| |b|
    rwa [h, zero_add] at this
  have h2 : |a| ⊔ |b| - |a| ⊓ |b| = |(|b| - |a|)| := sup_sub_inf_eq_abs_sub |a| |b|
  rw [h, sub_zero, h1] at h2
  rw [h2]
  have h3 := abs_abs_sub_abs_le b (-a)
  rwa [abs_neg, sub_neg_eq_add, add_comm b a] at h3

lemma inf_smul_eq_zero (a b : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ⊓ b = 0) (c : ℝ)
    (hc : 0 ≤ c) : a ⊓ c • b = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge c
  have h1 : c • b ≤ N • b := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_le_smul_of_nonneg_right hN hb
  apply le_antisymm
  · rw [← inf_nsmul_eq_zero a b ha hb h N]
    exact inf_le_inf_left _ h1
  · exact le_inf ha (smul_nonneg hc hb)

lemma inf_sum_eq_zero {ι : Type u} (s : Finset ι) (a : X) (ha : 0 ≤ a) (b : ι → X)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ a ⊓ b i = 0) : a ⊓ ∑ i ∈ s, b i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hbs : ∀ i ∈ s, 0 ≤ b i ∧ a ⊓ b i = 0 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hbj := hb j (Finset.mem_insert_self j s)
    have hsum : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i hi => (hbs i hi).1
    apply le_antisymm
    · have := inf_add_le' a (b j) (∑ i ∈ s, b i) ha hbj.1 hsum
      rwa [hbj.2, ih hbs, add_zero] at this
    · exact le_inf ha (add_nonneg hbj.1 hsum)

/-- For pairwise disjoint elements, the modulus of a positive combination is the combination of
the moduli (the inequality needed here). -/
lemma sum_abs_le_abs_sum (s : Finset X) (w : X → ℝ) (hw : ∀ y ∈ s, 0 ≤ w y)
    (hd : ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → |y| ⊓ |y'| = 0) :
    ∑ y ∈ s, w y • |y| ≤ |∑ y ∈ s, w y • y| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hws : ∀ y ∈ s, 0 ≤ w y := fun y hy => hw y (Finset.mem_insert_of_mem hy)
    have hwj : 0 ≤ w j := hw j (Finset.mem_insert_self j s)
    have hds : ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → |y| ⊓ |y'| = 0 := fun y hy y' hy' h =>
      hd y (Finset.mem_insert_of_mem hy) y' (Finset.mem_insert_of_mem hy') h
    have h1 : w j • |j| + ∑ y ∈ s, w y • |y| ≤ |w j • j| + |∑ y ∈ s, w y • y| :=
      add_le_add (smul_abs_le _ hwj j) (ih hws hds)
    refine h1.trans (abs_add_of_disj _ _ ?_)
    have h2 : (w j • |j|) ⊓ ∑ y ∈ s, w y • |y| = 0 := by
      apply inf_sum_eq_zero s _ (smul_nonneg hwj (abs_nonneg j))
      intro y hy
      refine ⟨smul_nonneg (hws y hy) (abs_nonneg y), ?_⟩
      have hne : j ≠ y := fun h => hj (h ▸ hy)
      have h3 : |j| ⊓ |y| = 0 :=
        hd j (Finset.mem_insert_self j s) y (Finset.mem_insert_of_mem hy) hne
      have h4 := inf_smul_eq_zero |j| |y| (abs_nonneg j) (abs_nonneg y) h3 (w y) (hws y hy)
      rw [inf_comm] at h4
      have h5 := inf_smul_eq_zero _ _ (smul_nonneg (hws y hy) (abs_nonneg y)) (abs_nonneg j) h4
        (w j) hwj
      rwa [inf_comm] at h5
    apply le_antisymm
    · rw [← h2]
      exact inf_le_inf (abs_smul_le _ hwj le_rfl)
        (abs_sum_smul_le s w hws (fun y => y) (fun y => |y|) (fun y _ => le_rfl))
    · exact le_inf (abs_nonneg _) (abs_nonneg _)

/-- The moduli of a disjoint weakly null sequence form a weakly null sequence. -/
lemma abs_weaklyNull {x : ℕ → X} (hd : ∀ m n, m ≠ n → |x m| ⊓ |x n| = 0) (hx : WeaklyNull x) :
    WeaklyNull (fun n => |x n|) := by
  classical
  have key : ∀ (φ : X →L[ℝ] ℝ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop, φ |x n| < δ := by
    intro φ δ hδ
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨σ, hσ, hσd⟩ := extraction_of_frequently_atTop hcon
    have hη : 0 < δ / (2 * (‖φ‖ + 1)) := by positivity
    obtain ⟨a, ha, hnorm⟩ := mazur (wn_comp hx hσ) hη
    rw [convexHull_eq_union_convexHull_finite_subsets] at ha
    simp only [Set.mem_iUnion] at ha
    obtain ⟨t, ht, hat⟩ := ha
    rw [Finset.mem_convexHull] at hat
    obtain ⟨w, hw0, hw1, hcm⟩ := hat
    rw [Finset.centerMass_eq_of_sum_1 t id hw1] at hcm
    simp only [id] at hcm
    have hmem : ∀ y ∈ t, ∃ k, x (σ k) = y := fun y hy => ht (Finset.mem_coe.mpr hy)
    have hdis : ∀ y ∈ t, ∀ y' ∈ t, y ≠ y' → |y| ⊓ |y'| = 0 := by
      intro y hy y' hy' hne
      obtain ⟨k, rfl⟩ := hmem y hy
      obtain ⟨k', rfl⟩ := hmem y' hy'
      apply hd
      intro h
      exact hne (by rw [h])
    have h1 := sum_abs_le_abs_sum t w hw0 hdis
    rw [hcm] at h1
    have hb0 : 0 ≤ ∑ y ∈ t, w y • |y| :=
      Finset.sum_nonneg fun y hy => smul_nonneg (hw0 y hy) (abs_nonneg y)
    have h2 : ‖∑ y ∈ t, w y • |y|‖ ≤ ‖a‖ :=
      norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hb0])
    have h3 : φ (∑ y ∈ t, w y • |y|) ≤ ‖φ‖ * (δ / (2 * (‖φ‖ + 1))) := by
      refine (le_abs_self _).trans ((φ.le_opNorm _).trans ?_)
      exact mul_le_mul_of_nonneg_left (h2.trans hnorm.le) (norm_nonneg φ)
    have h4 : δ ≤ φ (∑ y ∈ t, w y • |y|) := by
      rw [map_sum]
      calc δ = ∑ y ∈ t, w y * δ := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ y ∈ t, φ (w y • |y|) := by
          apply Finset.sum_le_sum
          intro y hy
          obtain ⟨k, rfl⟩ := hmem y hy
          rw [map_smul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (not_lt.mp (hσd k)) (hw0 _ hy)
    have h5 : ‖φ‖ * (δ / (2 * (‖φ‖ + 1))) < δ := by
      have hφ := norm_nonneg φ
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  intro φ
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := ((key φ δ hδ).and (key (-φ) δ hδ)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_lt]
  simp only [ContinuousLinearMap.neg_apply] at h4
  constructor <;> linarith

lemma easy_direction (T : X →L[ℝ] E) (hT : PositiveCompletelyContinuous T) :
    AlmostDunfordPettis T := by
  intro x hd hx
  have habs := abs_weaklyNull hd hx
  have hp0 : ∀ n, 0 ≤ (x n)⁺ := fun n => posPart_nonneg _
  have hn0 : ∀ n, 0 ≤ (x n)⁻ := fun n => negPart_nonneg _
  have hp : WeaklyNull (fun n => (x n)⁺) := dominated habs (fun n => by
    rw [abs_of_nonneg (hp0 n), posPart_def]
    exact sup_le (le_abs_self _) (abs_nonneg _))
  have hn : WeaklyNull (fun n => (x n)⁻) := dominated habs (fun n => by
    rw [abs_of_nonneg (hn0 n), negPart_def]
    exact sup_le (neg_le_abs _) (abs_nonneg _))
  have h1 := hT _ hp0 hp
  have h2 := hT _ hn0 hn
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h3
  have e : T (x n) = T ((x n)⁺) - T ((x n)⁻) := by rw [← map_sub, posPart_sub_negPart]
  rw [e]
  exact norm_sub_le _ _

end OMA.Aux327626

theorem OMA.solution : type_of% @OMA.S_mo_327626.main := by
  intro X _ _ _ _ _ _ _ E _ _ _ T
  refine ⟨fun hT => ?_, OMA.Aux327626.easy_direction T⟩
  intro x hx0 hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu0, N, hN⟩ := OMA.Aux327626.stepB T hT hx0 hx (ε := ε / 3) (by positivity)
  have hy0 : ∀ n, 0 ≤ x n ⊓ u := fun n => le_inf (hx0 n) hu0
  have hyw : OMA.S_mo_327626.WeaklyNull (fun n => x n ⊓ u) :=
    OMA.Aux327626.dominated hx (fun n => by rw [abs_of_nonneg (hy0 n)]; exact inf_le_left)
  have h3 := OMA.Aux327626.step3 T hT hy0 (fun n => inf_le_right) hyw
  rw [Metric.tendsto_atTop] at h3
  obtain ⟨N', hN'⟩ := h3 (ε / 3) (by positivity)
  refine ⟨max N N', fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have h2 := hN' n (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2 ⊢
  have e : T (x n) = T (x n ⊓ u) + T ((x n - u)⁺) := by
    rw [← map_add, OMA.Aux327626.inf_add_pp]
  rw [e]
  have := norm_add_le (T (x n ⊓ u)) (T ((x n - u)⁺))
  linarith
