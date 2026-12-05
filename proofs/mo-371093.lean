import OMAStatements.S_mo_371093
import Mathlib

namespace OMA.P371093

open OMA.S_mo_371093 Filter Topology Set
open scoped Classical

variable {X : Type} [TopologicalSpace X] {U : ℕ → Set X}

lemma fn_nonneg (k : ℕ) (x : X) : 0 ≤ fn U k x := by
  unfold fn
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

lemma fn_le_one (k : ℕ) (x : X) : fn U k x ≤ 1 := by
  unfold fn
  exact Set.indicator_le_self' (fun _ _ => zero_le_one) x

lemma geom_summable (j : ℕ) : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + j)) := by
  have := (summable_geometric_two).mul_right ((1 / 2 : ℝ) ^ j)
  simpa [pow_add] using this

lemma geom_tsum (j : ℕ) : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + j) = 2 * (1 / 2 : ℝ) ^ j := by
  simp only [pow_add, tsum_mul_right, tsum_geometric_two]

lemma term_summable (x : X) :
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * fn U n x) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (fn_nonneg n x))
    (fun n => ?_) (geom_summable 1)
  exact mul_le_of_le_one_right (by positivity) (fn_le_one n x)

lemma f_nonneg (x : X) : 0 ≤ fSum U x :=
  tsum_nonneg (fun n => mul_nonneg (by positivity) (fn_nonneg n x))

lemma f_le_one (x : X) : fSum U x ≤ 1 := by
  unfold fSum
  calc ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * fn U n x ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
        refine (term_summable x).tsum_le_tsum (fun n => ?_) (geom_summable 1)
        exact mul_le_of_le_one_right (by positivity) (fn_le_one n x)
    _ = 1 := by rw [geom_tsum]; norm_num

lemma fn_zero (hU : Antitone U) {x : X} {k n : ℕ} (hx : x ∈ closure (U k)) (hn : n ≤ k) :
    fn U n x = 0 := by
  unfold fn
  have : x ∈ closure (U n) := closure_mono (hU hn) hx
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr this) _

lemma fn_one (hU : Antitone U) {x : X} {k n : ℕ} (hx : x ∉ closure (U k)) (hn : k ≤ n) :
    fn U n x = 1 := by
  unfold fn
  have : x ∉ closure (U n) := fun h => hx (closure_mono (hU hn) h)
  simp [Set.indicator, this]

lemma f_le (hU : Antitone U) {x : X} {k : ℕ} (hx : x ∈ closure (U k)) :
    fSum U x ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  unfold fSum
  rw [← (term_summable x).sum_add_tsum_nat_add (k + 1)]
  have h0 : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (i + 1) * fn U i x = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [fn_zero hU hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_zero]
  rw [h0, zero_add]
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + (k + 1) + 1) * fn U (n + (k + 1)) x) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * fn U n x) (k + 1)).mpr
      (term_summable x)
  calc ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + (k + 1) + 1) * fn U (n + (k + 1)) x
      ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + (k + 2)) := by
        refine hs.tsum_le_tsum (fun n => ?_) (geom_summable (k + 2))
        calc (1 / 2 : ℝ) ^ (n + (k + 1) + 1) * fn U (n + (k + 1)) x
            ≤ (1 / 2 : ℝ) ^ (n + (k + 1) + 1) * 1 :=
              mul_le_mul_of_nonneg_left (fn_le_one _ x) (by positivity)
          _ = (1 / 2 : ℝ) ^ (n + (k + 2)) := by
              rw [mul_one, show n + (k + 1) + 1 = n + (k + 2) by omega]
    _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [geom_tsum, pow_succ]; ring

lemma f_ge (hU : Antitone U) {x : X} {k : ℕ} (hx : x ∉ closure (U k)) :
    (1 / 2 : ℝ) ^ k ≤ fSum U x := by
  unfold fSum
  rw [← (term_summable x).sum_add_tsum_nat_add k]
  have h0 : 0 ≤ ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) * fn U i x :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (fn_nonneg i x))
  have h1 : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + k + 1) * fn U (n + k) x
      = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + (k + 1)) := by
    congr 1
    funext n
    rw [fn_one hU hx (Nat.le_add_left k n), mul_one, add_assoc]
  rw [h1, geom_tsum, pow_succ]
  linarith

/-- `f x ≤ 2^{-N}` with `N` the first index with `x` outside `closure (U N)`. -/
lemma f_le_find (hU : Antitone U) {x : X} (h : ∃ k, x ∉ closure (U k)) :
    fSum U x ≤ (1 / 2 : ℝ) ^ (Nat.find h) := by
  rcases hk : Nat.find h with _ | j
  · simpa using f_le_one x
  · have : x ∈ closure (U j) := by
      have := Nat.find_min h (show j < Nat.find h by omega)
      simpa using this
    exact f_le hU this

lemma f_zero (hU : Antitone U) {x : X} (h : ∀ k, x ∈ closure (U k)) : fSum U x ≤ 0 := by
  unfold fSum
  apply tsum_nonpos
  intro n
  simp [fn_zero hU (h n) le_rfl]

lemma le_upper (g : X → EReal) (y : X) : g y ≤ upperLim g y :=
  le_iInf₂ fun _ hs => le_iSup₂_of_le y (mem_of_mem_nhds hs) le_rfl

lemma upper_le_of_mem (hU : Antitone U) (hO : ∀ k, IsOpen (U k)) {y : X} {k : ℕ}
    (hy : y ∈ U k) :
    upperLim (fun z => (fSum U z : EReal)) y ≤ (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : EReal) :=
  iInf₂_le_of_le (U k) ((hO k).mem_nhds hy)
    (iSup₂_le fun z hz => EReal.coe_le_coe_iff.mpr (f_le hU (subset_closure hz)))

lemma upper_le_one (y : X) :
    upperLim (fun z => (fSum U z : EReal)) y ≤ ((1 : ℝ) : EReal) :=
  iInf₂_le_of_le univ univ_mem
    (iSup₂_le fun z _ => EReal.coe_le_coe_iff.mpr (f_le_one z))

lemma lsc (hU : Antitone U) : LowerSemicontinuous (fSum U) := by
  intro x y hy
  by_cases h : ∃ k, x ∉ closure (U k)
  · have hmem : (closure (U (Nat.find h)))ᶜ ∈ 𝓝 x :=
      isClosed_closure.isOpen_compl.mem_nhds (Nat.find_spec h)
    filter_upwards [hmem] with z hz
    have := f_ge hU hz
    have := f_le_find hU h
    linarith
  · push Not at h
    have := f_zero hU h
    exact Eventually.of_forall fun z => show y < fSum U z by linarith [f_nonneg (U := U) z]

lemma normal (hU : Antitone U) (hO : ∀ k, IsOpen (U k)) : IsNormal (fSum U) := by
  intro x
  apply le_antisymm
  · -- upper bound
    refine iSup₂_le fun s hs => ?_
    by_cases h : ∃ k, x ∉ closure (U k)
    · rcases hk : Nat.find h with _ | j
      · have hx := f_ge hU (Nat.find_spec h)
        rw [hk, pow_zero] at hx
        calc ⨅ y ∈ s, upperLim (fun z => (fSum U z : EReal)) y
            ≤ upperLim (fun z => (fSum U z : EReal)) x := iInf₂_le x (mem_of_mem_nhds hs)
          _ ≤ ((1 : ℝ) : EReal) := upper_le_one x
          _ ≤ _ := EReal.coe_le_coe_iff.mpr hx
      · have hxj : x ∈ closure (U j) := by
          have := Nat.find_min h (show j < Nat.find h by omega)
          simpa using this
        obtain ⟨y, hys, hyU⟩ := mem_closure_iff_nhds.mp hxj s hs
        have hx := f_ge hU (Nat.find_spec h)
        rw [hk] at hx
        calc ⨅ y ∈ s, upperLim (fun z => (fSum U z : EReal)) y
            ≤ upperLim (fun z => (fSum U z : EReal)) y := iInf₂_le y hys
          _ ≤ (((1 / 2 : ℝ) ^ (j + 1) : ℝ) : EReal) := upper_le_of_mem hU hO hyU
          _ ≤ _ := EReal.coe_le_coe_iff.mpr hx
    · push Not at h
      have hb : ∀ k : ℕ, ⨅ y ∈ s, upperLim (fun z => (fSum U z : EReal)) y
          ≤ (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : EReal) := by
        intro k
        obtain ⟨y, hys, hyU⟩ := mem_closure_iff_nhds.mp (h k) s hs
        exact (iInf₂_le y hys).trans (upper_le_of_mem hU hO hyU)
      have h0 : ⨅ y ∈ s, upperLim (fun z => (fSum U z : EReal)) y ≤ ((0 : ℝ) : EReal) := by
        by_contra hc
        push Not at hc
        obtain ⟨r, hr0, hr⟩ := EReal.lt_iff_exists_real_btwn.mp hc
        have hr0' : (0 : ℝ) < r := EReal.coe_lt_coe_iff.mp hr0
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr0' (by norm_num : (1 / 2 : ℝ) < 1)
        have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
        have h3 := hr.trans_le (hb n)
        have h4 := EReal.coe_lt_coe_iff.mp h3
        linarith
      exact h0.trans (EReal.coe_le_coe_iff.mpr (f_nonneg x))
  · -- lower bound
    by_cases h : ∃ k, x ∉ closure (U k)
    · have hmem : (closure (U (Nat.find h)))ᶜ ∈ 𝓝 x :=
        isClosed_closure.isOpen_compl.mem_nhds (Nat.find_spec h)
      refine le_iSup₂_of_le _ hmem (le_iInf₂ fun y hy => ?_)
      refine le_trans ?_ (le_upper _ y)
      exact EReal.coe_le_coe_iff.mpr ((f_le_find hU h).trans (f_ge hU hy))
    · push Not at h
      refine le_iSup₂_of_le univ univ_mem (le_iInf₂ fun y _ => ?_)
      refine le_trans ?_ (le_upper _ y)
      exact EReal.coe_le_coe_iff.mpr ((f_zero hU h).trans (f_nonneg y))

end OMA.P371093

theorem OMA.solution : type_of% @OMA.S_mo_371093.main :=
  fun _ _ _ hO hU => ⟨OMA.P371093.lsc hU, OMA.P371093.normal hU hO⟩
