import OMAStatements.S_oeis_a287727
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

theorem G_flatMap_phi (φ : ℕ → List ℕ) (p0 p1 pp0 pp1 : ℝ) (h : ∀ x, G p0 p1 (φ x) = wt pp0 pp1 x)
    (w : List ℕ) : G p0 p1 (w.flatMap φ) = G pp0 pp1 w := by
  induction w with
  | nil => simp [G]
  | cons y ys ih => rw [List.flatMap_cons, G_append, ih, h, G_cons]

theorem flatMap_len_ge (τ : ℕ → List ℕ) (h1 : ∀ x, 1 ≤ (τ x).length) (w : List ℕ) :
    w.length ≤ (w.flatMap τ).length := by
  induction w with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := h1 y
    omega

theorem W_len_gen (τ : ℕ → List ℕ) (x0 : ℕ) (t : List ℕ) (ht : τ x0 = x0 :: t) (htn : t ≠ [])
    (h1 : ∀ x, 1 ≤ (τ x).length) (k : ℕ) :
    k + 1 ≤ ((fun w : List ℕ => w.flatMap τ)^[k] [x0]).length ∧
      ∃ rest, ((fun w : List ℕ => w.flatMap τ)^[k] [x0]) = x0 :: rest := by
  induction k with
  | zero => exact ⟨by simp, [], by simp⟩
  | succ k ih =>
    obtain ⟨ihl, rest, hrest⟩ := ih
    rw [Function.iterate_succ_apply', hrest]
    have hlt : 2 ≤ t.length + 1 := by
      have : t.length ≠ 0 := fun h => htn (List.length_eq_zero_iff.mp h)
      omega
    have := flatMap_len_ge τ h1 rest
    rw [hrest] at ihl
    refine ⟨?_, t ++ rest.flatMap τ, ?_⟩
    · rw [List.flatMap_cons, ht, List.length_append, List.length_cons]
      simp only [List.length_cons] at ihl
      omega
    · rw [List.flatMap_cons, ht]; rfl

theorem count_prefix_V (V : ℕ → List ℕ) (hpre : ∀ k k', k ≤ k' → V k <+: V k')
    (hlen : ∀ k, k + 1 ≤ (V k).length) (A : ℕ → ℕ) (b : ℕ)
    (hA : ∀ i, 1 ≤ i → A i = (V i).getD (i - 1) 0) (m : ℕ) (hm : 1 ≤ m) :
    Nat.count (fun i => 1 ≤ i ∧ A i = b) m = ((V m).take (m - 1)).count b := by
  have e : Nat.count (fun i => 1 ≤ i ∧ A i = b) m = Nat.count (fun i => 1 ≤ i ∧ (V m).getD (i - 1) 0 = b) m := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    have hli : i - 1 < (V i).length := by have := hlen i; omega
    constructor
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_⟩
      rw [hA i h1] at h3
      rw [← h3]
      exact (getD_prefix (hpre i m (by omega)) hli).symm
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_⟩
      rw [hA i h1, getD_prefix (hpre i m (by omega)) hli]
      exact h3
  rw [e]
  have hm' : m + 1 ≤ (V m).length := hlen m
  have := cnt_take (V m) b (m - 1) (by omega)
  rwa [show m - 1 + 1 = m by omega] at this

set_option maxHeartbeats 1000000 in
theorem final_fib (τ φ : ℕ → List ℕ) (x0 : ℕ) (t : List ℕ) (ht : τ x0 = x0 :: t) (htn : t ≠ [])
    (h1 : ∀ x, 1 ≤ (τ x).length) (hφ1 : ∀ x, 1 ≤ (φ x).length) (hφl : ∀ x, ∀ y ∈ φ x, y ≤ 1)
    (p0 p1 pp0 pp1 μ r : ℝ) (b : ℕ) (hb : b ≤ 1) (hr : 0 < r)
    (hw0 : wt p0 p1 0 = (if b = 0 then r else 0) - 1)
    (hw1 : wt p0 p1 1 = (if b = 1 then r else 0) - 1)
    (hphi : ∀ x, G p0 p1 (φ x) = wt pp0 pp1 x)
    (hτ : ∀ x, G pp0 pp1 (τ x) = μ * wt pp0 pp1 x)
    (InvF : ℕ → ℝ → Prop) (hbase : InvF x0 0)
    (hstep : ∀ x q, q < (τ x).length → ∀ g, InvF x g →
      InvF ((τ x).getD q 0) (μ * g + G pp0 pp1 ((τ x).take q)))
    (C : ℝ) (hC : ∀ x g, InvF x g → ∀ q, q < (φ x).length → |g + G p0 p1 ((φ x).take q)| ≤ C)
    (A : ℕ → ℕ)
    (hA : ∀ i, 1 ≤ i → A i = ((((fun w : List ℕ => w.flatMap τ)^[i] [x0]).flatMap φ).getD (i - 1) 0))
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ x q g', q < (φ x).length ∧ (φ x).getD q 0 = b ∧ InvF x g' ∧
      (n : ℝ) * r - (Nat.nth (fun i => 1 ≤ i ∧ A i = b) (n - 1) : ℝ) =
        g' + G p0 p1 ((φ x).take q) + (r - 1) := by
  set W := fun k => (fun w : List ℕ => w.flatMap τ)^[k] [x0] with hW
  set T := fun k => (W k).flatMap φ with hT
  have hpreS : [x0] <+: [x0].flatMap τ := ⟨t, by simp [ht]⟩
  have hWpre : ∀ k k', k ≤ k' → W k <+: W k' := fun k k' h => W_prefix_le τ [x0] hpreS h
  have hWlen : ∀ k, k + 1 ≤ (W k).length := fun k => (W_len_gen τ x0 t ht htn h1 k).1
  have hTpre : ∀ k k', k ≤ k' → T k <+: T k' := by
    intro k k' h
    obtain ⟨u, hu⟩ := hWpre k k' h
    refine ⟨u.flatMap φ, ?_⟩
    show (W k).flatMap φ ++ u.flatMap φ = (W k').flatMap φ
    rw [← List.flatMap_append, hu]
  have hTlen : ∀ k, k + 1 ≤ (T k).length := fun k =>
    le_trans (hWlen k) (flatMap_len_ge φ hφ1 (W k))
  have hTlet : ∀ k, ∀ y ∈ T k, y ≤ 1 := by
    intro k y hy
    rw [hT] at hy
    simp only [List.mem_flatMap] at hy
    obtain ⟨z, _, hz⟩ := hy
    exact hφl z y hz
  have hbase' : ∀ j, j < ([x0] : List ℕ).length → InvF ([x0].getD j 0) (G pp0 pp1 ([x0].take j)) := by
    intro j hj
    simp at hj
    subst hj
    simpa [G] using hbase
  have hinv := inv_thm τ pp0 pp1 μ hτ [x0] InvF hbase' hstep
  -- decomposition of prefixes of T m
  have dec : ∀ m, 1 ≤ m → ∃ x q g', q < (φ x).length ∧ InvF x g' ∧
      (T m).getD (m - 1) 0 = (φ x).getD q 0 ∧
      G p0 p1 ((T m).take (m - 1)) = g' + G p0 p1 ((φ x).take q) := by
    intro m hm
    have hlen : m + 1 ≤ (T m).length := hTlen m
    obtain ⟨j', q, x, e1, e2, e3, e4⟩ := decomp φ (W m) (m - 1) (show m - 1 < ((W m).flatMap φ).length by
      have : m + 1 ≤ ((W m).flatMap φ).length := hlen
      omega)
    have hj' : j' < (W m).length := by
      by_contra hcon
      rw [not_lt] at hcon
      rw [List.getElem?_eq_none hcon] at e1
      simp at e1
    have hx : (W m).getD j' 0 = x := by
      rw [List.getD_eq_getElem?_getD, e1]; rfl
    have hI := hinv m j' hj'
    rw [hx] at hI
    refine ⟨x, q, _, e2, hI, ?_, ?_⟩
    · show ((W m).flatMap φ).getD (m - 1) 0 = _
      simp only [List.getD_eq_getElem?_getD]; rw [e4]
    · show G p0 p1 (((W m).flatMap φ).take (m - 1)) = _
      rw [e3, G_append, G_flatMap_phi φ p0 p1 pp0 pp1 hphi]
  have pid : ∀ m, 1 ≤ m → G p0 p1 ((T m).take (m - 1)) =
      r * (Nat.count (fun i => 1 ≤ i ∧ A i = b) m : ℝ) - ((m : ℝ) - 1) := by
    intro m hm
    have hlen : m + 1 ≤ (T m).length := hTlen m
    rw [G_eq p0 p1 r b hb hw0 hw1 _ (fun y hy => hTlet m y (List.mem_of_mem_take hy)),
      count_prefix_V T hTpre hTlen A b hA m hm, List.length_take, min_eq_left (show m - 1 ≤ (T m).length by omega)]
    push_cast [Nat.cast_sub hm]
    ring
  have hinf : (Set.Infinite {i | 1 ≤ i ∧ A i = b}) := by
    intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    have hcnt : ∀ m, Nat.count (fun i => 1 ≤ i ∧ A i = b) m ≤ N + 1 := by
      intro m
      rw [Nat.count_eq_card_filter_range]
      calc ((Finset.range m).filter (fun i => 1 ≤ i ∧ A i = b)).card
          ≤ (Finset.range (N + 1)).card := by
            apply Finset.card_le_card
            intro i hi
            rw [Finset.mem_filter] at hi
            rw [Finset.mem_range]
            have := hN (show i ∈ {i | 1 ≤ i ∧ A i = b} from hi.2)
            omega
        _ = N + 1 := Finset.card_range _
    set m := Nat.ceil (r * ((N : ℝ) + 1) + C) + 2 with hm
    have hm1 : 1 ≤ m := by omega
    obtain ⟨x, q, g', hq, hI, _, hG⟩ := dec m hm1
    have h3 := hC x g' hI q hq
    have h4 := pid m hm1
    have h5 : (Nat.count (fun i => 1 ≤ i ∧ A i = b) m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hcnt m
    have h6 : r * ((N : ℝ) + 1) + C ≤ (m : ℝ) - 2 := by
      have := Nat.le_ceil (r * ((N : ℝ) + 1) + C)
      rw [hm]; push_cast; linarith
    have h7 := abs_le.mp h3
    have h8 : r * (Nat.count (fun i => 1 ≤ i ∧ A i = b) m : ℝ) ≤ r * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h5 hr.le
    rw [← hG, h4] at h7
    linarith [h7.1]
  set m := Nat.nth (fun i => 1 ≤ i ∧ A i = b) (n - 1) with hm
  have hp : 1 ≤ m ∧ A m = b := Nat.nth_mem_of_infinite hinf (n - 1)
  have hc : Nat.count (fun i => 1 ≤ i ∧ A i = b) m = n - 1 := Nat.count_nth_of_infinite hinf (n - 1)
  obtain ⟨x, q, g', hq, hI, hl, hG⟩ := dec m hp.1
  refine ⟨x, q, g', hq, ?_, hI, ?_⟩
  · rw [← hl, ← hA m hp.1, hp.2]
  · have h4 := pid m hp.1
    rw [hG, hc] at h4
    push_cast [Nat.cast_sub hn] at h4
    linarith

end MG

namespace OMA.S_oeis_a287727

def tau : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => [0]

def s0 : List ℕ := [0]

noncomputable def p0 : ℝ := ((1/2:ℝ) + (-1/10:ℝ) * (Real.sqrt 5))
noncomputable def p1 : ℝ := ((0:ℝ) + (-1/5:ℝ) * (Real.sqrt 5))
noncomputable def mu : ℝ := ((1/2:ℝ) + (-1/2:ℝ) * (Real.sqrt 5))
noncomputable def Inv (x : ℕ) (g : ℝ) : Prop :=
  if x = 0 then (((-1/2:ℝ) + (1/10:ℝ) * (Real.sqrt 5)) < g ∧ g < ((-1/2:ℝ) + (3/10:ℝ) * (Real.sqrt 5)))
  else (((-1/2:ℝ) + (3/10:ℝ) * (Real.sqrt 5)) < g ∧ g < ((0:ℝ) + (1/5:ℝ) * (Real.sqrt 5)))
theorem hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem hs1 : ((223606:ℝ)/100000) < (Real.sqrt 5) := by
  apply Real.lt_sqrt_of_sq_lt; norm_num
theorem hs2 : (Real.sqrt 5) < ((223607:ℝ)/100000) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem tau_G : ∀ x, MG.G p0 p1 (tau x) = mu * MG.wt p0 p1 x := by
  have h0 := hs
  have h1 := hs1
  have h2 := hs2
  intro x
  rcases x with _ | x
  · simp [tau, MG.G, MG.wt, p0, p1, mu]
    nlinarith [hs, hs1, hs2]
  · simp [tau, MG.G, MG.wt, p0, p1, mu]
    nlinarith [hs, hs1, hs2]

set_option maxHeartbeats 2000000 in
theorem step_ok : ∀ x q, q < (tau x).length → ∀ g, Inv x g →
    Inv ((tau x).getD q 0) (mu * g + MG.G p0 p1 ((tau x).take q)) := by
  intro x q hq g hg
  have h0 := hs
  have h1 := hs1
  have h2 := hs2
  by_cases hx : x = 0
  · subst hx
    simp only [Inv, if_true] at hg
    obtain ⟨hg1, hg2⟩ := hg
    have hlen : q < 2 := by simpa [tau] using hq
    have hmu : 0 < (-mu) := by simp only [mu]; nlinarith [hs, hs1, hs2]
    have P1 := mul_pos hmu (sub_pos.2 hg1)
    have P2 := mul_pos hmu (sub_pos.2 hg2)
    simp only [mu] at P1 P2 ⊢
    interval_cases q <;> simp [tau, Inv, MG.G, MG.wt, p0, p1] <;> (try constructor) <;> nlinarith [hs, hs1, hs2, P1, P2]
  · have hx' : ¬ x = 0 := hx
    simp only [Inv, hx', if_false] at hg
    obtain ⟨hg1, hg2⟩ := hg
    have tx : tau x = tau 1 := by cases x with | zero => exact absurd rfl hx' | succ k => rfl
    rw [tx] at hq ⊢
    have hlen : q < 1 := by simpa [tau] using hq
    have hmu : 0 < (-mu) := by simp only [mu]; nlinarith [hs, hs1, hs2]
    have P1 := mul_pos hmu (sub_pos.2 hg1)
    have P2 := mul_pos hmu (sub_pos.2 hg2)
    simp only [mu] at P1 P2 ⊢
    interval_cases q <;> simp [tau, Inv, MG.G, MG.wt, p0, p1] <;> (try constructor) <;> nlinarith [hs, hs1, hs2, P1, P2]

theorem hpre : s0 <+: s0.flatMap tau := ⟨[1], by simp [s0, tau]⟩
set_option maxHeartbeats 1000000 in
theorem hbase : ∀ j, j < s0.length → Inv (s0.getD j 0) (MG.G p0 p1 (s0.take j)) := by
  intro j hj
  have h1 := hs1; have h2 := hs2
  have hj' : j < 1 := by simpa [s0] using hj
  interval_cases j <;> simp [s0, Inv, MG.G, MG.wt, p0, p1] <;> (try constructor) <;> nlinarith [hs1, hs2]
theorem hC : ∀ x g, Inv x g → |g| ≤ 20 := by
  intro x g hg
  have h1 := hs1; have h2 := hs2
  unfold Inv at hg
  split_ifs at hg <;> rw [abs_le] <;> constructor <;> nlinarith [hs1, hs2, hg.1, hg.2]

noncomputable def q0 : ℝ := (-1:ℝ)
noncomputable def q1 : ℝ := (((15 - Real.sqrt 5) / 10) - 1)
theorem sig_eq : fibSigma = tau := by
  funext x; rcases x with _ | x <;> rfl
theorem hA' (i : ℕ) (_ : 1 ≤ i) : A287725 i = ((((fun w : List ℕ => w.flatMap tau)^[i] [0]).flatMap phi).getD (i - 1) 0) := by
  show (((fib i).flatMap phi).getD (i - 1) 0) = _
  unfold fib; rw [sig_eq]
theorem hphi : ∀ x, MG.G q0 q1 (phi x) = MG.wt p0 p1 x := by
  have h1 := hs1; have h2 := hs2
  intro x
  rcases x with _ | x
  · simp [phi, MG.G, MG.wt, p0, p1, q0, q1] <;> nlinarith [hs, hs1, hs2]
  · simp [phi, MG.G, MG.wt, p0, p1, q0, q1] <;> nlinarith [hs, hs1, hs2]
set_option maxHeartbeats 1000000 in
theorem hCF : ∀ x g, Inv x g → ∀ q, q < (phi x).length → |g + MG.G q0 q1 ((phi x).take q)| ≤ 20 := by
  intro x g hg q hq
  have h1 := hs1; have h2 := hs2
  rcases x with _ | x
  · simp only [Inv, if_true] at hg
    obtain ⟨hg1, hg2⟩ := hg
    have hq' : q < 1 := by simpa [phi] using hq
    interval_cases q <;> simp [phi, MG.G, MG.wt, q0, q1] <;> rw [abs_le] <;> constructor <;> nlinarith [hs1, hs2]
  · have hx' : ¬ (x + 1 = 0) := by omega
    simp only [Inv, hx', if_false] at hg
    obtain ⟨hg1, hg2⟩ := hg
    have hq' : q < 3 := by simpa [phi] using hq
    interval_cases q <;> simp [phi, MG.G, MG.wt, q0, q1] <;> rw [abs_le] <;> constructor <;> nlinarith [hs1, hs2]
theorem hfin (n : ℕ) (hn : 1 ≤ n) : ∃ x q g', q < (phi x).length ∧ (phi x).getD q 0 = 1 ∧ Inv x g' ∧
    (n : ℝ) * ((15 - Real.sqrt 5) / 10) - (a n : ℝ) = g' + MG.G q0 q1 ((phi x).take q) + (((15 - Real.sqrt 5) / 10) - 1) := by
  exact MG.final_fib tau phi 0 [1] (by simp [tau]) (by simp)
    (by intro x; rcases x with _ | x <;> simp [tau]) (by intro x; rcases x with _ | x <;> simp [phi])
    (by intro x y hy; rcases x with _ | x <;> simp [phi] at hy <;> omega)
    q0 q1 p0 p1 mu (((15 - Real.sqrt 5) / 10)) 1 (by norm_num) (by have := hs1; have := hs2; linarith)
    (by simp [MG.wt, q0, q1]) (by simp [MG.wt, q0, q1]) hphi tau_G Inv (by simpa [s0, MG.G] using hbase 0 (by simp [s0])) step_ok 20 hCF A287725 hA' n hn

set_option maxHeartbeats 1000000 in
theorem main_near : ∀ n : ℕ, 1 ≤ n → -1 < (n : ℝ) * ((15 - Real.sqrt 5) / 10) - a n ∧ (n : ℝ) * ((15 - Real.sqrt 5) / 10) - a n < 1 := by
  intro n hn
  obtain ⟨x, q, g', hq, hl, hI, he⟩ := hfin n hn
  have h1 := hs1; have h2 := hs2
  rcases x with _ | x
  · simp only [Inv, if_true] at hI
    obtain ⟨hg1, hg2⟩ := hI
    have hq' : q < 1 := by simpa [phi] using hq
    interval_cases q <;> simp [phi, MG.G, MG.wt, q0, q1] at hl he ⊢ <;> constructor <;> nlinarith [hs1, hs2]
  · have hx' : ¬ (x + 1 = 0) := by omega
    simp only [Inv, hx', if_false] at hI
    obtain ⟨hg1, hg2⟩ := hI
    have hq' : q < 3 := by simpa [phi] using hq
    interval_cases q <;> simp [phi, MG.G, MG.wt, q0, q1] at hl he ⊢ <;> constructor <;> nlinarith [hs1, hs2]
end OMA.S_oeis_a287727

theorem OMA.solution : type_of% @OMA.S_oeis_a287727.main := OMA.S_oeis_a287727.main_near
