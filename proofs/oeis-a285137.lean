import OMAStatements.S_oeis_a285137
import Mathlib

namespace MG

noncomputable def wt (p0 p1 : ℝ) (x : ℕ) : ℝ := if x = 0 then p0 else p1
noncomputable def G (p0 p1 : ℝ) (w : List ℕ) : ℝ := (w.map (wt p0 p1)).sum

theorem G_append (p0 p1 : ℝ) (u v : List ℕ) : G p0 p1 (u ++ v) = G p0 p1 u + G p0 p1 v := by
  simp [G, List.map_append, List.sum_append]

theorem G_cons (p0 p1 : ℝ) (y : ℕ) (u : List ℕ) : G p0 p1 (y :: u) = wt p0 p1 y + G p0 p1 u := by
  simp [G]

theorem G_flatMap (τ : ℕ → List ℕ) (p0 p1 μ : ℝ) (h : ∀ x, G p0 p1 (τ x) = μ * wt p0 p1 x)
    (w : List ℕ) : G p0 p1 (w.flatMap τ) = μ * G p0 p1 w := by
  induction w with
  | nil => simp [G]
  | cons y ys ih => rw [List.flatMap_cons, G_append, ih, h, G_cons]; ring

theorem decomp (τ : ℕ → List ℕ) (w : List ℕ) (j : ℕ) (hj : j < (w.flatMap τ).length) :
    ∃ j' q x, w[j']? = some x ∧ q < (τ x).length ∧
      (w.flatMap τ).take j = (w.take j').flatMap τ ++ (τ x).take q ∧
      (w.flatMap τ)[j]? = (τ x)[q]? := by
  induction w generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append] at hj
    by_cases h : j < (τ y).length
    · refine ⟨0, j, y, by simp, h, ?_, ?_⟩
      · rw [List.flatMap_cons, List.take_append_of_le_length h.le]; simp
      · rw [List.flatMap_cons, List.getElem?_append_left h]
    · rw [not_lt] at h
      obtain ⟨j', q, x, h1, h2, h3, h4⟩ := ih (j - (τ y).length) (by omega)
      refine ⟨j' + 1, q, x, by simpa using h1, h2, ?_, ?_⟩
      · rw [List.flatMap_cons, List.take_append, List.take_of_length_le h, h3]
        simp [List.flatMap_cons, List.take_succ_cons, List.append_assoc]
      · rw [List.flatMap_cons, List.getElem?_append_right h, h4]

theorem inv_thm (τ : ℕ → List ℕ) (p0 p1 μ : ℝ) (hτ : ∀ x, G p0 p1 (τ x) = μ * wt p0 p1 x) (s0 : List ℕ)
    (Inv : ℕ → ℝ → Prop) (hbase : ∀ j, j < s0.length → Inv (s0.getD j 0) (G p0 p1 (s0.take j)))
    (hstep : ∀ x q, q < (τ x).length → ∀ g, Inv x g →
      Inv ((τ x).getD q 0) (μ * g + G p0 p1 ((τ x).take q))) :
    ∀ k j, j < ((fun w : List ℕ => w.flatMap τ)^[k] s0).length →
      Inv (((fun w : List ℕ => w.flatMap τ)^[k] s0).getD j 0)
        (G p0 p1 (((fun w : List ℕ => w.flatMap τ)^[k] s0).take j)) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simpa using hbase j (by simpa using hj)
  | succ k ih =>
    intro j hj
    rw [Function.iterate_succ_apply'] at hj ⊢
    set W := (fun w : List ℕ => w.flatMap τ)^[k] s0 with hW
    obtain ⟨j', q, x, h1, h2, h3, h4⟩ := decomp τ W j hj
    have hj' : j' < W.length := by
      by_contra hc
      rw [not_lt] at hc
      rw [List.getElem?_eq_none hc] at h1
      simp at h1
    have hx : W.getD j' 0 = x := by
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    have := ih j' hj'
    rw [hx] at this
    have e1 : (W.flatMap τ).getD j 0 = (τ x).getD q 0 := by
      simp only [List.getD_eq_getElem?_getD]; rw [h4]
    show Inv ((W.flatMap τ).getD j 0) (G p0 p1 ((W.flatMap τ).take j))
    rw [e1, h3, G_append, G_flatMap τ p0 p1 μ hτ]
    exact hstep x q h2 _ this


-- structural facts about W k = F^[k] s0
theorem flatMap_len (τ : ℕ → List ℕ) (h2 : ∀ x, 2 ≤ (τ x).length) (w : List ℕ) :
    2 * w.length ≤ (w.flatMap τ).length := by
  induction w with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := h2 y
    omega

theorem W_len (τ : ℕ → List ℕ) (h2 : ∀ x, 2 ≤ (τ x).length) (s0 : List ℕ) (hs0 : 1 ≤ s0.length) (k : ℕ) :
    k + 1 ≤ ((fun w : List ℕ => w.flatMap τ)^[k] s0).length := by
  induction k with
  | zero => simpa using hs0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := flatMap_len τ h2 ((fun w : List ℕ => w.flatMap τ)^[k] s0)
    omega

theorem W_letters (τ : ℕ → List ℕ) (hl : ∀ x, ∀ y ∈ τ x, y ≤ 1) (s0 : List ℕ) (hx0 : ∀ y ∈ s0, y ≤ 1) (k : ℕ) :
    ∀ y ∈ ((fun w : List ℕ => w.flatMap τ)^[k] s0), y ≤ 1 := by
  induction k with
  | zero => intro y hy; exact hx0 y hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro y hy
    rw [List.mem_flatMap] at hy
    obtain ⟨z, _, hz⟩ := hy
    exact hl z y hz

theorem W_prefix (τ : ℕ → List ℕ) (s0 : List ℕ) (hpre : s0 <+: s0.flatMap τ) (k : ℕ) :
    ((fun w : List ℕ => w.flatMap τ)^[k] s0) <+: ((fun w : List ℕ => w.flatMap τ)^[k+1] s0) := by
  induction k with
  | zero => rw [Function.iterate_succ_apply']; simpa using hpre
  | succ k ih =>
    rw [Function.iterate_succ_apply' _ (k+1), Function.iterate_succ_apply' _ k]
    obtain ⟨u, hu⟩ := ih
    rw [Function.iterate_succ_apply'] at hu
    refine ⟨u.flatMap τ, ?_⟩
    rw [← List.flatMap_append, hu]

theorem W_prefix_le (τ : ℕ → List ℕ) (s0 : List ℕ) (hpre : s0 <+: s0.flatMap τ) {k k' : ℕ} (h : k ≤ k') :
    ((fun w : List ℕ => w.flatMap τ)^[k] s0) <+: ((fun w : List ℕ => w.flatMap τ)^[k'] s0) := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (W_prefix τ s0 hpre _)

theorem G_eq (p0 p1 r : ℝ) (b : ℕ) (hb : b ≤ 1) (hw0 : wt p0 p1 0 = (if b = 0 then r else 0) - 1)
    (hw1 : wt p0 p1 1 = (if b = 1 then r else 0) - 1) (L : List ℕ) (hL : ∀ y ∈ L, y ≤ 1) :
    G p0 p1 L = r * (L.count b : ℝ) - L.length := by
  induction L with
  | nil => simp [G]
  | cons y ys ih =>
    have hy : y ≤ 1 := hL y (by simp)
    have ih' := ih (fun z hz => hL z (by simp [hz]))
    rw [G_cons, ih', List.count_cons, List.length_cons]
    have hwy : wt p0 p1 y = (if b = y then r else 0) - 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with rfl | rfl
      · rw [hw0]
      · rw [hw1]
    rw [hwy]
    by_cases h : b = y
    · subst h; simp; ring
    · have h' : ¬ y = b := fun e => h e.symm
      simp [h, h']; ring


theorem cnt_take (L : List ℕ) (b : ℕ) (t : ℕ) (ht : t ≤ L.length) :
    Nat.count (fun i => 1 ≤ i ∧ L.getD (i - 1) 0 = b) (t + 1) = (L.take t).count b := by
  induction t with
  | zero => simp [Nat.count_succ]
  | succ t ih =>
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.count_append]
    have h1 : L[t]? = some (L.getD t 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [h1]
    simp only [Option.toList_some, List.count_singleton]
    simp [Nat.add_sub_cancel]

theorem getD_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) {j : ℕ} (hj : j < l1.length) :
    l1.getD j 0 = l2.getD j 0 := by
  rw [List.prefix_iff_eq_take] at h
  rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

theorem count_prefix (τ : ℕ → List ℕ) (s0 : List ℕ) (hpre : s0 <+: s0.flatMap τ) (hs0 : 1 ≤ s0.length)
    (h2 : ∀ x, 2 ≤ (τ x).length) (A : ℕ → ℕ) (b : ℕ)
    (hA : ∀ i, 1 ≤ i → A i = (((fun w : List ℕ => w.flatMap τ)^[i] s0).getD (i - 1) 0))
    (m : ℕ) (hm : 1 ≤ m) :
    Nat.count (fun i => 1 ≤ i ∧ A i = b) m =
      (((fun w : List ℕ => w.flatMap τ)^[m] s0).take (m - 1)).count b := by
  set W := fun k => (fun w : List ℕ => w.flatMap τ)^[k] s0 with hW
  have hlen : m + 1 ≤ (W m).length := W_len τ h2 s0 hs0 m
  have e : Nat.count (fun i => 1 ≤ i ∧ A i = b) m = Nat.count (fun i => 1 ≤ i ∧ (W m).getD (i - 1) 0 = b) m := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    constructor
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_⟩
      rw [hA i h1] at h3
      rw [← h3]
      exact (getD_prefix (W_prefix_le τ s0 hpre (show i ≤ m by omega)) (by have := W_len τ h2 s0 hs0 i; omega)).symm
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_⟩
      rw [hA i h1, getD_prefix (W_prefix_le τ s0 hpre (show i ≤ m by omega)) (by have := W_len τ h2 s0 hs0 i; omega)]
      exact h3
  rw [e]
  have := cnt_take (W m) b (m - 1) (by omega)
  rwa [show m - 1 + 1 = m by omega] at this


theorem absbound (τ : ℕ → List ℕ) (p0 p1 μ : ℝ) (hτ : ∀ x, G p0 p1 (τ x) = μ * wt p0 p1 x) (s0 : List ℕ) (c : ℝ)
    (hc : ∀ x q, q < (τ x).length → |G p0 p1 ((τ x).take q)| ≤ c)
    (hb : ∀ j, j < s0.length → |G p0 p1 (s0.take j)| ≤ c) :
    ∀ k j, j < ((fun w : List ℕ => w.flatMap τ)^[k] s0).length →
      |G p0 p1 (((fun w : List ℕ => w.flatMap τ)^[k] s0).take j)| ≤
        c * ∑ i ∈ Finset.range (k + 1), |μ| ^ i := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simpa using hb j (by simpa using hj)
  | succ k ih =>
    intro j hj
    rw [Function.iterate_succ_apply'] at hj ⊢
    set W := (fun w : List ℕ => w.flatMap τ)^[k] s0 with hW
    obtain ⟨j', q, x, h1, h2, h3, h4⟩ := decomp τ W j hj
    have hj' : j' < W.length := by
      by_contra hcon
      rw [not_lt] at hcon
      rw [List.getElem?_eq_none hcon] at h1
      simp at h1
    have := ih j' hj'
    rw [h3, G_append, G_flatMap τ p0 p1 μ hτ]
    have h5 := hc x q h2
    calc |μ * G p0 p1 (W.take j') + G p0 p1 ((τ x).take q)|
        ≤ |μ * G p0 p1 (W.take j')| + |G p0 p1 ((τ x).take q)| := abs_add_le _ _
      _ ≤ |μ| * (c * ∑ i ∈ Finset.range (k + 1), |μ| ^ i) + c := by
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left this (abs_nonneg μ)
          linarith
      _ = c * ∑ i ∈ Finset.range (k + 1 + 1), |μ| ^ i := by
          have e : |μ| * (∑ i ∈ Finset.range (k + 1), |μ| ^ i) + 1 = ∑ i ∈ Finset.range (k + 1 + 1), |μ| ^ i := by
            rw [Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
            simp [pow_succ, mul_comm]
          rw [← e]; ring


theorem W_len_pow (τ : ℕ → List ℕ) (h2 : ∀ x, 2 ≤ (τ x).length) (s0 : List ℕ) (hs0 : 1 ≤ s0.length) (k : ℕ) :
    2 ^ k ≤ ((fun w : List ℕ => w.flatMap τ)^[k] s0).length := by
  induction k with
  | zero => simpa using hs0
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := flatMap_len τ h2 ((fun w : List ℕ => w.flatMap τ)^[k] s0)
    omega

theorem sublin (τ : ℕ → List ℕ) (h2 : ∀ x, 2 ≤ (τ x).length) (s0 : List ℕ) (hs0 : 1 ≤ s0.length)
    (hpre : s0 <+: s0.flatMap τ) (p0 p1 μ : ℝ) (hτ : ∀ x, G p0 p1 (τ x) = μ * wt p0 p1 x) (c : ℝ)
    (hc : ∀ x q, q < (τ x).length → |G p0 p1 ((τ x).take q)| ≤ c)
    (hb : ∀ j, j < s0.length → |G p0 p1 (s0.take j)| ≤ c)
    (hμ1 : 1 < |μ|) (hμ2 : |μ| < 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      |G p0 p1 (((fun w : List ℕ => w.flatMap τ)^[m] s0).take (m - 1))| ≤ ε * m := by
  set W := fun k => (fun w : List ℕ => w.flatMap τ)^[k] s0 with hW
  have hbd := absbound τ p0 p1 μ hτ s0 c hc hb
  have hc0 : 0 ≤ c := by
    have h0 : 0 < s0.length := hs0
    have := hb 0 h0
    exact le_trans (abs_nonneg _) this
  set δ : ℝ := ε * (|μ| - 1) / (4 * (c + 1) * |μ|) with hδ
  have hμpos : 0 < |μ| := by linarith
  have hδpos : 0 < δ := by
    rw [hδ]; apply div_pos (mul_pos hε (by linarith)); positivity
  have hq0 : 0 ≤ |μ| / 2 := by positivity
  have hq1 : |μ| / 2 < 1 := by linarith
  have hev := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδpos)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨(W K0).length + 1, ?_⟩
  intro m hM hm
  have hlenm : m + 1 ≤ (W m).length := W_len τ h2 s0 hs0 m
  have hex : ∃ k, m - 1 < (W k).length := ⟨m, by omega⟩
  set k := Nat.find hex with hk
  have hk1 : m - 1 < (W k).length := Nat.find_spec hex
  have hkm : k ≤ m := Nat.find_min' hex (by omega)
  have hmono : ∀ a b, a ≤ b → (W a).length ≤ (W b).length := fun a b hab =>
    (W_prefix_le τ s0 hpre hab).length_le
  have hKk : K0 < k := by
    by_contra hcon
    rw [not_lt] at hcon
    have := hmono k K0 hcon
    omega
  have hk2 : (W (k - 1)).length ≤ m - 1 := by
    have := Nat.find_min hex (show k - 1 < k by omega)
    omega
  have hpow : 2 ^ (k - 1) ≤ m - 1 := le_trans (W_len_pow τ h2 s0 hs0 (k - 1)) hk2
  have htake : (W m).take (m - 1) = (W k).take (m - 1) := by
    have hp : W k = (W m).take (W k).length := List.prefix_iff_eq_take.mp (W_prefix_le τ s0 hpre hkm)
    conv_rhs => rw [hp]
    rw [List.take_take, min_eq_left (by omega)]
  show |G p0 p1 ((W m).take (m - 1))| ≤ ε * m
  rw [htake]
  have h3 := hbd k (m - 1) hk1
  have hgeom : ∑ i ∈ Finset.range (k + 1), |μ| ^ i ≤ |μ| ^ (k + 1) / (|μ| - 1) := by
    rw [geom_sum_eq (by linarith)]
    rw [div_le_div_iff_of_pos_right (by linarith)]
    linarith [pow_pos hμpos (k + 1)]
  have h4 := hK0 k (by omega)
  have h5 : |μ| ^ k ≤ δ * 2 ^ k := by
    have : (|μ| / 2) ^ k * 2 ^ k = |μ| ^ k := by rw [← mul_pow]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right h4.le (by positivity)
  have h6 : (2:ℝ) ^ (k - 1) * 2 = 2 ^ k := by
    rw [← pow_succ]; congr 1; omega
  have h7 : (2:ℝ) ^ (k - 1) ≤ (m : ℝ) := by
    have : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hpow
    push_cast at this
    have hm' : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    linarith
  have h8 : c * ∑ i ∈ Finset.range (k + 1), |μ| ^ i ≤ c * (|μ| ^ (k + 1) / (|μ| - 1)) :=
    mul_le_mul_of_nonneg_left hgeom hc0
  have h9 : c * (|μ| ^ (k + 1) / (|μ| - 1)) ≤ ε * 2 ^ (k - 1) := by
    have hsub : 0 < |μ| - 1 := by linarith
    rw [pow_succ, ← mul_div_assoc, div_le_iff₀ hsub]
    have hA : c * (|μ| ^ k * |μ|) ≤ c * (δ * 2 ^ k * |μ|) := by
      apply mul_le_mul_of_nonneg_left _ hc0
      exact mul_le_mul_of_nonneg_right h5 hμpos.le
    have hB : c * (δ * 2 ^ k * |μ|) = c * ε * (|μ| - 1) * 2 ^ k / (4 * (c + 1)) := by
      rw [hδ]; field_simp
    have hC : c * ε * (|μ| - 1) * 2 ^ k / (4 * (c + 1)) ≤ ε * 2 ^ (k - 1) * (|μ| - 1) := by
      rw [div_le_iff₀ (by positivity), ← h6]
      have : ε * (|μ| - 1) * 2 ^ (k - 1) > 0 := by positivity
      nlinarith [mul_pos this (by norm_num : (0:ℝ) < 1)]
    calc c * (|μ| ^ k * |μ|) ≤ c * (δ * 2 ^ k * |μ|) := hA
      _ = _ := hB
      _ ≤ _ := hC
  calc |G p0 p1 ((W k).take (m - 1))| ≤ c * ∑ i ∈ Finset.range (k + 1), |μ| ^ i := h3
    _ ≤ ε * 2 ^ (k - 1) := le_trans h8 h9
    _ ≤ ε * m := mul_le_mul_of_nonneg_left h7 hε.le


theorem flatMap_len_l (τ : ℕ → List ℕ) (ℓ : ℕ) (h2 : ∀ x, ℓ ≤ (τ x).length) (w : List ℕ) :
    ℓ * w.length ≤ (w.flatMap τ).length := by
  induction w with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := h2 y
    nlinarith

theorem W_len_pow_l (τ : ℕ → List ℕ) (ℓ : ℕ) (h2 : ∀ x, ℓ ≤ (τ x).length) (s0 : List ℕ) (hs0 : 1 ≤ s0.length) (k : ℕ) :
    ℓ ^ k ≤ ((fun w : List ℕ => w.flatMap τ)^[k] s0).length := by
  induction k with
  | zero => simpa using hs0
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    have := flatMap_len_l τ ℓ h2 ((fun w : List ℕ => w.flatMap τ)^[k] s0)
    exact le_trans (Nat.mul_le_mul_left ℓ ih) this

set_option maxHeartbeats 1000000 in
theorem sublin_l (τ : ℕ → List ℕ) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (h2 : ∀ x, ℓ ≤ (τ x).length) (s0 : List ℕ) (hs0 : 1 ≤ s0.length)
    (hpre : s0 <+: s0.flatMap τ) (p0 p1 μ : ℝ) (hτ : ∀ x, G p0 p1 (τ x) = μ * wt p0 p1 x) (c : ℝ)
    (hc : ∀ x q, q < (τ x).length → |G p0 p1 ((τ x).take q)| ≤ c)
    (hb : ∀ j, j < s0.length → |G p0 p1 (s0.take j)| ≤ c)
    (hμ1 : 1 < |μ|) (hμ2 : |μ| < (ℓ:ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      |G p0 p1 (((fun w : List ℕ => w.flatMap τ)^[m] s0).take (m - 1))| ≤ ε * m := by
  have h2' : ∀ x, 2 ≤ (τ x).length := fun x => le_trans hℓ (h2 x)
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  set W := fun k => (fun w : List ℕ => w.flatMap τ)^[k] s0 with hW
  have hbd := absbound τ p0 p1 μ hτ s0 c hc hb
  have hc0 : 0 ≤ c := by
    have h0 : 0 < s0.length := hs0
    have := hb 0 h0
    exact le_trans (abs_nonneg _) this
  set δ : ℝ := ε * (|μ| - 1) / (2 * ℓ * (c + 1) * |μ|) with hδ
  have hμpos : 0 < |μ| := by linarith
  have hδpos : 0 < δ := by
    rw [hδ]; apply div_pos (mul_pos hε (by linarith)); positivity
  have hq0 : 0 ≤ |μ| / ℓ := by positivity
  have hq1 : |μ| / ℓ < 1 := (div_lt_one hℓpos).2 hμ2
  have hev := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδpos)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨(W K0).length + 1, ?_⟩
  intro m hM hm
  have hlenm : m + 1 ≤ (W m).length := W_len τ h2' s0 hs0 m
  have hex : ∃ k, m - 1 < (W k).length := ⟨m, by omega⟩
  set k := Nat.find hex with hk
  have hk1 : m - 1 < (W k).length := Nat.find_spec hex
  have hkm : k ≤ m := Nat.find_min' hex (by omega)
  have hmono : ∀ a b, a ≤ b → (W a).length ≤ (W b).length := fun a b hab =>
    (W_prefix_le τ s0 hpre hab).length_le
  have hKk : K0 < k := by
    by_contra hcon
    rw [not_lt] at hcon
    have := hmono k K0 hcon
    omega
  have hk2 : (W (k - 1)).length ≤ m - 1 := by
    have := Nat.find_min hex (show k - 1 < k by omega)
    omega
  have hpow : ℓ ^ (k - 1) ≤ m - 1 := le_trans (W_len_pow_l τ ℓ h2 s0 hs0 (k - 1)) hk2
  have htake : (W m).take (m - 1) = (W k).take (m - 1) := by
    have hp : W k = (W m).take (W k).length := List.prefix_iff_eq_take.mp (W_prefix_le τ s0 hpre hkm)
    conv_rhs => rw [hp]
    rw [List.take_take, min_eq_left (by omega)]
  show |G p0 p1 ((W m).take (m - 1))| ≤ ε * m
  rw [htake]
  have h3 := hbd k (m - 1) hk1
  have hgeom : ∑ i ∈ Finset.range (k + 1), |μ| ^ i ≤ |μ| ^ (k + 1) / (|μ| - 1) := by
    rw [geom_sum_eq (by linarith)]
    rw [div_le_div_iff_of_pos_right (by linarith)]
    linarith [pow_pos hμpos (k + 1)]
  have h4 := hK0 k (by omega)
  have h5 : |μ| ^ k ≤ δ * (ℓ:ℝ) ^ k := by
    have : (|μ| / ℓ) ^ k * (ℓ:ℝ) ^ k = |μ| ^ k := by rw [← mul_pow]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right h4.le (by positivity)
  have h6 : (ℓ:ℝ) ^ (k - 1) * ℓ = (ℓ:ℝ) ^ k := by
    rw [← pow_succ]; congr 1; omega
  have h7 : (ℓ:ℝ) ^ (k - 1) ≤ (m : ℝ) := by
    have : ((ℓ ^ (k - 1) : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hpow
    push_cast at this
    have hm' : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    linarith
  have h8 : c * ∑ i ∈ Finset.range (k + 1), |μ| ^ i ≤ c * (|μ| ^ (k + 1) / (|μ| - 1)) :=
    mul_le_mul_of_nonneg_left hgeom hc0
  have h9 : c * (|μ| ^ (k + 1) / (|μ| - 1)) ≤ ε * (ℓ:ℝ) ^ (k - 1) := by
    have hsub : 0 < |μ| - 1 := by linarith
    rw [pow_succ, ← mul_div_assoc, div_le_iff₀ hsub]
    have hA : c * (|μ| ^ k * |μ|) ≤ c * (δ * (ℓ:ℝ) ^ k * |μ|) := by
      apply mul_le_mul_of_nonneg_left _ hc0
      exact mul_le_mul_of_nonneg_right h5 hμpos.le
    have hB : c * (δ * (ℓ:ℝ) ^ k * |μ|) = c * ε * (|μ| - 1) * (ℓ:ℝ) ^ k / (2 * ℓ * (c + 1)) := by
      rw [hδ]; field_simp
    have hC : c * ε * (|μ| - 1) * (ℓ:ℝ) ^ k / (2 * ℓ * (c + 1)) ≤ ε * (ℓ:ℝ) ^ (k - 1) * (|μ| - 1) := by
      rw [div_le_iff₀ (by positivity), ← h6]
      have hX : 0 < ε * (|μ| - 1) * (ℓ:ℝ) ^ (k - 1) * ℓ := mul_pos (mul_pos (mul_pos hε hsub) (pow_pos hℓpos _)) hℓpos
      have hX2 := mul_nonneg hX.le (show (0:ℝ) ≤ c + 2 by linarith)
      nlinarith [hX, hX2]
    calc c * (|μ| ^ k * |μ|) ≤ c * (δ * (ℓ:ℝ) ^ k * |μ|) := hA
      _ = _ := hB
      _ ≤ _ := hC
  calc |G p0 p1 ((W k).take (m - 1))| ≤ c * ∑ i ∈ Finset.range (k + 1), |μ| ^ i := h3
    _ ≤ ε * (ℓ:ℝ) ^ (k - 1) := le_trans h8 h9
    _ ≤ ε * m := mul_le_mul_of_nonneg_left h7 hε.le



set_option maxHeartbeats 1000000 in
theorem a_val (τ : ℕ → List ℕ) (s0 : List ℕ) (hpre : s0 <+: s0.flatMap τ) (hs0 : 1 ≤ s0.length)
    (h2 : ∀ x, 2 ≤ (τ x).length) (A : ℕ → ℕ) (b : ℕ)
    (hA : ∀ i, 1 ≤ i → A i = (((fun w : List ℕ => w.flatMap τ)^[i] s0).getD (i - 1) 0))
    (n0 m0 k : ℕ)
    (hk : m0 < (((fun w : List ℕ => w.flatMap τ)^[k] s0)).length)
    (hp : 1 ≤ m0 ∧ (((fun w : List ℕ => w.flatMap τ)^[k] s0)).getD (m0 - 1) 0 = b)
    (hc : Nat.count (fun i => 1 ≤ i ∧ (((fun w : List ℕ => w.flatMap τ)^[k] s0)).getD (i - 1) 0 = b) m0 = n0 - 1) :
    Nat.nth (fun i => 1 ≤ i ∧ A i = b) (n0 - 1) = m0 := by
  set W := fun k => (fun w : List ℕ => w.flatMap τ)^[k] s0 with hW
  have hk' : m0 < (W k).length := hk
  have hAe : ∀ i, 1 ≤ i → i ≤ m0 → A i = (W k).getD (i - 1) 0 := by
    intro i hi him
    rw [hA i hi]
    have hli : i - 1 < (W i).length := by
      have : i + 1 ≤ (W i).length := W_len τ h2 s0 hs0 i
      omega
    rcases le_total k i with hki | hik
    · exact (getD_prefix (W_prefix_le τ s0 hpre hki) (by omega)).symm
    · exact getD_prefix (W_prefix_le τ s0 hpre hik) hli
  have hpm : 1 ≤ m0 ∧ A m0 = b := ⟨hp.1, by rw [hAe m0 hp.1 le_rfl]; exact hp.2⟩
  have hcount : Nat.count (fun i => 1 ≤ i ∧ A i = b) m0 = n0 - 1 := by
    rw [← hc, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    constructor
    · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [← hAe i h1 hi.le]; exact h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [hAe i h1 hi.le]; exact h3⟩
  have := Nat.nth_count (p := fun i => 1 ≤ i ∧ A i = b) hpm
  rwa [hcount] at this

end MG

namespace OMA.S_oeis_a285137

def tau : ℕ → List ℕ
  | 0 => [0, 0, 0, 1, 1, 0]
  | _ => [1, 0, 1, 0, 1, 0, 0, 0, 0, 1]

def s0 : List ℕ := [1, 0]

theorem hs1 : ((173205:ℝ)/100000) < (Real.sqrt 3) := by
  apply Real.lt_sqrt_of_sq_lt; norm_num
theorem hs2 : (Real.sqrt 3) < ((173206:ℝ)/100000) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
theorem hpre : s0 <+: s0.flatMap tau := ⟨[1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], by simp [s0, tau]⟩

theorem f2 : (fun w : List ℕ => w.flatMap sigma)^[2] = fun w : List ℕ => w.flatMap tau := by
  funext w
  show (w.flatMap sigma).flatMap sigma = _
  rw [List.flatMap_assoc]
  congr 1
  funext x
  rcases x with _ | x <;> rfl
theorem iter_eq (i : ℕ) : iter (2 * i + 1) = (fun w : List ℕ => w.flatMap tau)^[i] s0 := by
  unfold iter
  rw [Function.iterate_succ_apply, Function.iterate_mul, f2]
  rfl
theorem hA' (i : ℕ) (_ : 1 ≤ i) : A285136 i = (((fun w : List ℕ => w.flatMap tau)^[i] s0).getD (i - 1) 0) := by
  show ((iter (2 * i + 1)).getD (i - 1) 0) = _
  rw [iter_eq]

theorem hr12 : Real.sqrt (1 / 3) = Real.sqrt 3 / 3 := by
  rw [show (1 / 3 : ℝ) = 3 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

theorem a_n0 : a 3 = 6 := by
  have h2 : ∀ x, 2 ≤ (tau x).length := by intro x; rcases x with _ | x <;> simp [tau]
  exact MG.a_val tau s0 hpre (by simp [s0]) h2 A285136 0 hA' 3 6 1 (by decide) (by decide) (by decide)
theorem disp : ¬ (∀ n : ℕ, 1 ≤ n → -1 < (n : ℝ) * (1 + Real.sqrt (1 / 3)) - a n ∧ (n : ℝ) * (1 + Real.sqrt (1 / 3)) - a n < 1) := by
  intro h
  have h0 := h 3 (by norm_num)
  rw [a_n0] at h0
  simp only [hr12] at h0
  have h1 := hs1; have h2 := hs2
  obtain ⟨h3, h4⟩ := h0
  push_cast at h3 h4
  nlinarith [hs1, hs2]
end OMA.S_oeis_a285137

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285137.main) := OMA.S_oeis_a285137.disp
