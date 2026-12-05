import OMAStatements.S_oeis_a285593

namespace OMA.S_oeis_a285593

open Filter Topology

/-! ### The three-letter substitution -/

def tau : ℕ → List ℕ
  | 0 => [0, 1, 2, 0, 0, 1, 2, 0]
  | 1 => [1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2]
  | _ => [2, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2]

def hh : ℕ → List ℕ
  | 0 => [1]
  | 1 => [0, 1, 0]
  | _ => [1, 0]

def dl : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | _ => 1

def W (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap tau)^[k] [0]

lemma W_succ (k : ℕ) : W (k + 1) = (W k).flatMap tau := Function.iterate_succ_apply' _ _ _

lemma iter_succ (k : ℕ) : iter (k + 1) = ((iter k).flatMap sigma).flatMap sigma := by
  unfold iter
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Function.iterate_succ_apply',
    Function.iterate_succ_apply']

lemma iter_eq (k : ℕ) : iter k = (W k).flatMap sigma := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, ih, W_succ]
    simp only [List.flatMap_assoc]
    congr 1
    funext x
    rcases x with _ | _ | x <;> rfl

lemma tau_len (x : ℕ) : 8 ≤ (tau x).length := by
  rcases x with _ | _ | x <;> simp [tau]

lemma len_flatMap (w : List ℕ) : 8 * w.length ≤ (w.flatMap tau).length := by
  induction w with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := tau_len y
    omega

lemma W_len (k : ℕ) : 8 ^ k ≤ (W k).length := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    rw [W_succ, pow_succ]
    have := len_flatMap (W k)
    omega

lemma W_len' (k : ℕ) : k + 1 ≤ (W k).length := by
  have h1 := W_len k
  have h2 : k + 1 ≤ 8 ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; have := ih (W_len k); omega
  omega

lemma W_prefix (k : ℕ) : W k <+: W (k + 1) := by
  induction k with
  | zero => exact ⟨[1, 2, 0, 0, 1, 2, 0], rfl⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u.flatMap tau, ?_⟩
    rw [W_succ (k + 1), ← hu, List.flatMap_append, hu, W_succ]

lemma W_prefix_le {k k' : ℕ} (h : k ≤ k') : W k <+: W k' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (W_prefix _)

lemma W_len_mono {k k' : ℕ} (h : k ≤ k') : (W k).length ≤ (W k').length :=
  (W_prefix_le h).length_le

theorem getD_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) {j : ℕ} (hj : j < l1.length) :
    l1.getD j 0 = l2.getD j 0 := by
  rw [List.prefix_iff_eq_take] at h
  rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

/-- The fixed point of `tau` beginning with 0. -/
def t (j : ℕ) : ℕ := (W j).getD j 0

lemma W_getD (k j : ℕ) (hj : j < (W k).length) : (W k).getD j 0 = t j := by
  rcases le_total k j with h | h
  · exact getD_prefix (W_prefix_le h) hj
  · exact (getD_prefix (W_prefix_le h) (by have := W_len' j; omega)).symm

lemma W_getElem (k j : ℕ) (hj : j < (W k).length) : (W k)[j] = t j := by
  rw [← W_getD k j hj, List.getD_eq_getElem _ _ hj]

lemma t_zero : t 0 = 0 := rfl

/-! ### The word A285568 -/

lemma iter_prefix {k k' : ℕ} (h : k ≤ k') : iter k <+: iter k' := by
  obtain ⟨u, hu⟩ := W_prefix_le h
  refine ⟨u.flatMap sigma, ?_⟩
  rw [iter_eq, iter_eq, ← hu, List.flatMap_append]

lemma sigma_len (x : ℕ) : 2 ≤ (sigma x).length := by
  rcases x with _ | x <;> simp [sigma]

lemma iter_len (k : ℕ) : k + 1 ≤ (iter k).length := by
  rw [iter_eq]
  have h1 := W_len' k
  have h2 : 2 * (W k).length ≤ ((W k).flatMap sigma).length := by
    induction (W k) with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := sigma_len y
      omega
  omega

lemma A_eq (k p : ℕ) (hp : 1 ≤ p) (h : p - 1 < (iter k).length) :
    A285568 p = (iter k).getD (p - 1) 0 := by
  show (iter p).getD (p - 1) 0 = _
  rcases le_total k p with hk | hk
  · exact (getD_prefix (iter_prefix hk) h).symm
  · exact getD_prefix (iter_prefix hk) (by have := iter_len p; omega)

lemma flatMap_getD (f : ℕ → List ℕ) : ∀ (L : List ℕ) (j i : ℕ), j < L.length →
    i < (f (L.getD j 0)).length →
    (L.flatMap f).getD (((L.take j).flatMap f).length + i) 0 = (f (L.getD j 0)).getD i 0
  | [], j, i, hj, _ => by simp at hj
  | x :: L, 0, i, _, hi => by
      simp only [List.getD_cons_zero] at hi
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, zero_add, List.flatMap_cons,
        List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  | x :: L, j + 1, i, hj, hi => by
      simp only [List.getD_cons_succ] at hi ⊢
      simp only [List.flatMap_cons, List.take_succ_cons, List.length_append]
      rw [List.getD_eq_getElem?_getD, add_assoc, List.getElem?_append_right (by omega),
        show (f x).length + (((L.take j).flatMap f).length + i) - (f x).length =
          ((L.take j).flatMap f).length + i by omega, ← List.getD_eq_getElem?_getD]
      exact flatMap_getD f L j i (by simpa using hj) hi

/-- Start (from 1) in A285568 of the block of the letter t j. -/
def P : ℕ → ℕ
  | 0 => 1
  | j + 1 => P j + (sigma (t j)).length

lemma P_len (k : ℕ) : ∀ j, j ≤ (W k).length → (((W k).take j).flatMap sigma).length + 1 = P j
  | 0, _ => by simp [P]
  | j + 1, hj => by
      rw [List.take_add_one, List.flatMap_append, List.length_append,
        List.getElem?_eq_getElem (by omega), W_getElem k j (by omega)]
      have := P_len k j (by omega)
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, P]
      omega

lemma blk (j i : ℕ) (hi : i < (sigma (t j)).length) :
    A285568 (P j + i) = (sigma (t j)).getD i 0 := by
  have hj : j < (W (j + 1)).length := by have := W_len' (j + 1); omega
  have hP := P_len (j + 1) j hj.le
  have hg := flatMap_getD sigma (W (j + 1)) j i hj (by rw [W_getD _ _ hj]; exact hi)
  rw [W_getD _ _ hj, ← iter_eq] at hg
  have hlen : P j + i - 1 < (iter (j + 1)).length := by
    rw [iter_eq]
    have h1 : (((W (j + 1)).take (j + 1)).flatMap sigma).length ≤
        ((W (j + 1)).flatMap sigma).length := by
      conv_rhs => rw [← List.take_append_drop (j + 1) (W (j + 1))]
      rw [List.flatMap_append, List.length_append]
      omega
    have h2 := P_len (j + 1) (j + 1) hj
    simp only [P] at h2
    omega
  rw [A_eq (j + 1) (P j + i) (by omega) hlen, show P j + i - 1 =
    (((W (j + 1)).take j).flatMap sigma).length + i by omega, hg]

/-! ### Allowed pairs of consecutive letters -/

def R (x y : ℕ) : Prop := (x = 0 → y = 0 ∨ y = 1) ∧ (x ≠ 0 → y = 0 ∨ 2 ≤ y)

lemma tau_chain (x : ℕ) : List.IsChain R (tau x) := by
  rcases x with _ | _ | x <;> simp [tau, R, List.isChain_cons_cons]

lemma chain_flatMap : ∀ (L : List ℕ), List.IsChain R L → List.IsChain R (L.flatMap tau)
  | [], _ => by simp
  | [x], _ => by simpa using tau_chain x
  | x :: y :: L, h => by
      rw [List.isChain_cons_cons] at h
      rw [List.flatMap_cons]
      apply List.IsChain.append (tau_chain x) (chain_flatMap (y :: L) h.2)
      intro a ha b hb
      rw [List.flatMap_cons] at hb
      have hxy := h.1
      rcases x with _ | _ | x <;> rcases y with _ | _ | y <;>
        simp [tau, R] at ha hb hxy ⊢ <;> subst ha <;> subst hb <;> simp

lemma W_chain (k : ℕ) : List.IsChain R (W k) := by
  induction k with
  | zero => simp [W]
  | succ k ih => rw [W_succ]; exact chain_flatMap _ ih

lemma t_R (j : ℕ) : R (t j) (t (j + 1)) := by
  have hj : j + 1 < (W (j + 2)).length := by have := W_len' (j + 2); omega
  have := (W_chain (j + 2)).getElem j hj
  rwa [W_getElem _ _ (by omega), W_getElem _ _ hj] at this

/-! ### The scan, block by block -/

/-- Number of output letters produced before the block of t j. -/
def Q : ℕ → ℕ
  | 0 => 0
  | j + 1 => Q j + (hh (t j)).length

lemma pos_succ (k : ℕ) : pos (k + 1) =
    if A285568 (pos k) = A285568 (pos k + 1) then pos k + 2 else pos k + 1 := rfl

lemma next_letter (j : ℕ) :
    A285568 (P j + (sigma (t j)).length) = if t (j + 1) = 0 then 1 else 0 := by
  have := blk (j + 1) 0 (by have := sigma_len (t (j + 1)); omega)
  rw [add_zero] at this
  change A285568 (P (j + 1)) = _
  rw [this]
  rcases t (j + 1) with _ | y <;> simp [sigma]

lemma step (j : ℕ) (h : pos (Q j) = P j + dl (t j)) :
    pos (Q (j + 1)) = P (j + 1) + dl (t (j + 1)) ∧
    ∀ i, i < (hh (t j)).length → A285568 (pos (Q j + i)) = (hh (t j)).getD i 0 := by
  have hR := t_R j
  have hn := next_letter j
  have hb : ∀ i, i < (sigma (t j)).length → A285568 (P j + i) = (sigma (t j)).getD i 0 := blk j
  simp only [Q, P]
  generalize t j = x at h hR hb hn ⊢
  generalize t (j + 1) = y at hR hn ⊢
  generalize Q j = q at h ⊢
  generalize P j = p at h hb hn ⊢
  rcases x with _ | _ | x
  · have e0 := hb 0 (by simp [sigma])
    have e1 := hb 1 (by simp [sigma])
    simp [sigma] at e0 e1
    have hy : dl y = 0 := by
      rcases hR.1 rfl with rfl | rfl <;> rfl
    have p1 : pos (q + 1) = p + 2 := by rw [pos_succ, h]; simp [dl, e0, e1]
    refine ⟨by simp [hh, sigma, p1, hy], ?_⟩
    intro i hi
    simp [hh] at hi
    subst hi
    simp [hh, h, dl, e0]
  · have e0 := hb 0 (by simp [sigma])
    have e1 := hb 1 (by simp [sigma])
    have e2 := hb 2 (by simp [sigma])
    have e3 := hb 3 (by simp [sigma])
    simp [sigma] at e0 e1 e2 e3 hn
    have p1 : pos (q + 1) = p + 1 := by rw [pos_succ, h]; simp [dl, e0, e1]
    have p2 : pos (q + 2) = p + 3 := by rw [pos_succ, p1]; simp [e1, e2]
    have p3 : pos (q + 3) = p + 4 + dl y := by
      rw [pos_succ, p2]
      rcases hR.2 (by simp) with rfl | hy
      · simp [e3, hn, dl]
      · obtain ⟨y, rfl⟩ : ∃ z, y = z + 2 := ⟨y - 2, by omega⟩
        simp [e3, hn, dl]
    refine ⟨by simp [hh, sigma, p3], ?_⟩
    intro i hi
    simp [hh] at hi
    interval_cases i
    · simp [hh, h, dl, e0]
    · simp [hh, p1, e1]
    · simp [hh, p2, e3]
  · have e0 := hb 0 (by simp [sigma])
    have e1 := hb 1 (by simp [sigma])
    have e2 := hb 2 (by simp [sigma])
    have e3 := hb 3 (by simp [sigma])
    simp [sigma] at e0 e1 e2 e3 hn
    have p1 : pos (q + 1) = p + 3 := by rw [pos_succ, h]; simp [dl, e1, e2]
    have p2 : pos (q + 2) = p + 4 + dl y := by
      rw [pos_succ, p1]
      rcases hR.2 (by simp) with rfl | hy
      · simp [e3, hn, dl]
      · obtain ⟨y, rfl⟩ : ∃ z, y = z + 2 := ⟨y - 2, by omega⟩
        simp [e3, hn, dl]
    refine ⟨by simp [hh, sigma, p2], ?_⟩
    intro i hi
    simp [hh] at hi
    interval_cases i
    · simp [hh, h, dl, e1]
    · simp [hh, p1, e3]

lemma scan (j : ℕ) : pos (Q j) = P j + dl (t j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact (step j ih).1

lemma out_blk (j i : ℕ) (hi : i < (hh (t j)).length) :
    A285568 (pos (Q j + i)) = (hh (t j)).getD i 0 :=
  (step j (scan j)).2 i hi

/-! ### Counting the zeros -/

/-- The number of zeros among the first K output letters. -/
noncomputable def Z (K : ℕ) : ℕ := Nat.count (fun i => A285568 (pos i) = 0) K

lemma Z_Q (j : ℕ) : Z (Q (j + 1)) = Z (Q j) + (hh (t j)).count 0 := by
  unfold Z
  rw [show Q (j + 1) = Q j + (hh (t j)).length from rfl, Nat.count_add]
  congr 1
  have hb := out_blk j
  generalize t j = x at hb ⊢
  rcases x with _ | _ | x
  · have e0 := hb 0 (by simp [hh])
    simp [hh] at e0
    simp [hh, Nat.count_succ, e0]
  · have e0 := hb 0 (by simp [hh])
    have e1 := hb 1 (by simp [hh])
    have e2 := hb 2 (by simp [hh])
    simp [hh] at e0 e1 e2
    simp [hh, Nat.count_succ, e0, e1, e2]
  · have e0 := hb 0 (by simp [hh])
    have e1 := hb 1 (by simp [hh])
    simp [hh] at e0 e1
    simp [hh, Nat.count_succ, e0, e1]

noncomputable def gw (r : ℝ) (x : ℕ) : ℝ := r * ((hh x).count 0 : ℝ) - (hh x).length

lemma F_Q (r : ℝ) (j : ℕ) : r * (Z (Q j) : ℝ) - Q j = ∑ i ∈ Finset.range j, gw r (t i) := by
  induction j with
  | zero => simp [Z, Q]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, Z_Q]
    simp only [Q, gw]
    push_cast
    ring

lemma hh_len (x : ℕ) : 1 ≤ (hh x).length ∧ (hh x).length ≤ 3 := by
  rcases x with _ | _ | x <;> simp [hh]

lemma Q_ge (j : ℕ) : j ≤ Q j := by
  induction j with
  | zero => simp [Q]
  | succ j ih => have := hh_len (t j); simp only [Q]; omega

lemma K_block (K : ℕ) : ∃ j, Q j ≤ K ∧ K < Q (j + 1) := by
  have hex : ∃ j, K < Q j := ⟨K + 1, by have := Q_ge (K + 1); omega⟩
  have h1 : K < Q (Nat.find hex) := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at h1
    simp [Q] at h1
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    omega
  · rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega]

/-! ### Weights along the levels of the substitution -/

noncomputable def GW (wt : ℕ → ℝ) (w : List ℕ) : ℝ := (w.map wt).sum

theorem GW_append (wt : ℕ → ℝ) (u v : List ℕ) : GW wt (u ++ v) = GW wt u + GW wt v := by
  simp [GW, List.map_append, List.sum_append]

theorem GW_flatMap (wt : ℕ → ℝ) (μ : ℝ) (h : ∀ x, GW wt (tau x) = μ * wt x)
    (w : List ℕ) : GW wt (w.flatMap tau) = μ * GW wt w := by
  induction w with
  | nil => simp [GW]
  | cons y ys ih =>
    rw [List.flatMap_cons, GW_append, ih, h]
    simp [GW]
    ring

theorem decomp (τ : ℕ → List ℕ) (w : List ℕ) (j : ℕ) (hj : j < (w.flatMap τ).length) :
    ∃ j' q x, w[j']? = some x ∧ q < (τ x).length ∧
      (w.flatMap τ).take j = (w.take j').flatMap τ ++ (τ x).take q := by
  induction w generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append] at hj
    by_cases h : j < (τ y).length
    · refine ⟨0, j, y, by simp, h, ?_⟩
      rw [List.flatMap_cons, List.take_append_of_le_length h.le]; simp
    · rw [not_lt] at h
      obtain ⟨j', q, x, h1, h2, h3⟩ := ih (j - (τ y).length) (by omega)
      refine ⟨j' + 1, q, x, by simpa using h1, h2, ?_⟩
      rw [List.flatMap_cons, List.take_append, List.take_of_length_le h, h3]
      simp [List.flatMap_cons, List.take_succ_cons, List.append_assoc]

lemma level_bound (wt : ℕ → ℝ) (μ D : ℝ) (hμ : |μ| ≤ 2) (_hD : 0 ≤ D)
    (hτ : ∀ x, GW wt (tau x) = μ * wt x)
    (hp : ∀ x q, q < (tau x).length → |GW wt ((tau x).take q)| ≤ D) :
    ∀ k j, j < (W k).length → |GW wt ((W k).take j)| ≤ D * (2 ^ k - 1) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := by simpa [W] using hj
    subst this
    simp [GW]
  | succ k ih =>
    intro j hj
    rw [W_succ] at hj ⊢
    obtain ⟨j', q, x, h1, h2, h3⟩ := decomp tau (W k) j hj
    have hj' : j' < (W k).length := by
      by_contra hc
      rw [not_lt] at hc
      rw [List.getElem?_eq_none hc] at h1
      simp at h1
    rw [h3, GW_append, GW_flatMap wt μ hτ]
    have e1 := ih j' hj'
    have e2 := hp x q h2
    have e3 : |μ| * |GW wt ((W k).take j')| ≤ 2 * (D * (2 ^ k - 1)) :=
      mul_le_mul hμ e1 (abs_nonneg _) (by norm_num)
    calc |μ * GW wt ((W k).take j') + GW wt ((tau x).take q)|
        ≤ |μ * GW wt ((W k).take j')| + |GW wt ((tau x).take q)| := abs_add_le _ _
      _ ≤ 2 * (D * (2 ^ k - 1)) + D := by rw [abs_mul]; linarith
      _ = D * (2 ^ (k + 1) - 1) := by ring

lemma sum_eq_GW (wt : ℕ → ℝ) (k : ℕ) :
    ∀ j, j ≤ (W k).length → ∑ i ∈ Finset.range j, wt (t i) = GW wt ((W k).take j)
  | 0, _ => by simp [GW]
  | j + 1, hj => by
      rw [Finset.sum_range_succ, sum_eq_GW wt k j (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega), W_getElem k j (by omega)]
      simp [GW]

lemma sum_small (wt : ℕ → ℝ) (μ D : ℝ) (hμ : |μ| ≤ 2) (hD : 0 ≤ D)
    (hτ : ∀ x, GW wt (tau x) = μ * wt x)
    (hp : ∀ x q, q < (tau x).length → |GW wt ((tau x).take q)| ≤ D) :
    ∀ ε > 0, ∃ C, ∀ j, |∑ i ∈ Finset.range j, wt (t i)| ≤ ε * j + C := by
  intro ε hε
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt (2 * D / ε) (show (1:ℝ) < 4 by norm_num)
  refine ⟨D * 2 ^ (K0 + 1), fun j => ?_⟩
  have hex : ∃ k, j < (W k).length := ⟨j, by have := W_len' j; omega⟩
  have hjk : j < (W (Nat.find hex)).length := Nat.find_spec hex
  rw [sum_eq_GW wt _ j hjk.le]
  have hb := level_bound wt μ D hμ hD hτ hp _ j hjk
  set k := Nat.find hex with hk
  have hb' : |GW wt ((W k).take j)| ≤ D * 2 ^ k := by nlinarith
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hC : 0 ≤ D * 2 ^ (K0 + 1) := by positivity
  by_cases hkK : k ≤ K0 + 1
  · have : D * 2 ^ k ≤ D * 2 ^ (K0 + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hkK) hD
    nlinarith
  · rw [not_le] at hkK
    have hmin : ¬ j < (W (k - 1)).length := Nat.find_min hex (show k - 1 < k by omega)
    have h8 : (8:ℝ) ^ (k - 1) ≤ j := by
      have := W_len (k - 1)
      exact_mod_cast (show 8 ^ (k - 1) ≤ j by omega)
    have h4 : 2 * D / ε < 4 ^ (k - 1) :=
      hK0.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have h4' : 2 * D ≤ ε * 4 ^ (k - 1) := by
      rw [div_lt_iff₀ hε] at h4
      linarith
    have e : (2:ℝ) ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have e8 : (8:ℝ) ^ (k - 1) = 4 ^ (k - 1) * 2 ^ (k - 1) := by
      rw [← mul_pow]
      norm_num
    have : D * 2 ^ k ≤ ε * j := by
      rw [e]
      calc D * (2 * 2 ^ (k - 1)) = (2 * D) * 2 ^ (k - 1) := by ring
        _ ≤ (ε * 4 ^ (k - 1)) * 2 ^ (k - 1) := mul_le_mul_of_nonneg_right h4' (by positivity)
        _ = ε * 8 ^ (k - 1) := by rw [e8]; ring
        _ ≤ ε * j := mul_le_mul_of_nonneg_left h8 hε.le
    linarith

/-! ### The two eigen-weights -/

noncomputable def w1 : ℕ → ℝ
  | 0 => 2
  | 1 => -4
  | _ => 1

noncomputable def w2 : ℕ → ℝ
  | 0 => -(1 + Real.sqrt 5) / 2
  | 1 => 1
  | _ => 1

theorem hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem hs1 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
  apply Real.lt_sqrt_of_sq_lt; norm_num
theorem hs2 : Real.sqrt 5 < 2237 / 1000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma w1_tau (x : ℕ) : GW w1 (tau x) = 1 * w1 x := by
  rcases x with _ | _ | x <;> simp [GW, tau, w1] <;> norm_num

lemma w2_tau (x : ℕ) : GW w2 (tau x) = (6 - 2 * Real.sqrt 5) * w2 x := by
  rcases x with _ | _ | x <;> simp [GW, tau, w2]
  · linear_combination (-1 : ℝ) * hs
  · ring
  · ring

lemma w1_pre (x q : ℕ) (hq : q < (tau x).length) : |GW w1 ((tau x).take q)| ≤ 5 := by
  rcases x with _ | _ | x <;> simp [tau] at hq <;> interval_cases q <;>
    simp [GW, tau, w1] <;> norm_num [abs_le]

lemma w2_pre (x q : ℕ) (hq : q < (tau x).length) : |GW w2 ((tau x).take q)| ≤ 3 := by
  have h1 := hs1
  have h2 := hs2
  rcases x with _ | _ | x <;> simp [tau] at hq <;> interval_cases q <;>
    simp [GW, tau, w2] <;> rw [abs_le] <;> constructor <;> linarith

lemma gw_split (x : ℕ) : gw (1 + Real.sqrt 5 / 2) x =
    (-Real.sqrt 5 / 10) * w1 x + (3 * Real.sqrt 5 / 5 - 1) * w2 x := by
  rcases x with _ | _ | x <;> simp [gw, hh, w1, w2]
  · linear_combination (3 / 10 : ℝ) * hs
  · ring
  · ring

lemma Fbound : ∀ ε > 0, ∃ C, ∀ K, |(1 + Real.sqrt 5 / 2) * (Z K : ℝ) - K| ≤ ε * K + C := by
  intro ε hε
  have h1 := hs1
  have h2 := hs2
  obtain ⟨C1, hC1⟩ := sum_small w1 1 5 (by norm_num) (by norm_num) w1_tau w1_pre (ε / 2)
    (by linarith)
  obtain ⟨C2, hC2⟩ := sum_small w2 (6 - 2 * Real.sqrt 5) 3
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) w2_tau w2_pre (ε / 2) (by linarith)
  refine ⟨C1 + C2 + 2 * (1 + Real.sqrt 5 / 2) + 2, fun K => ?_⟩
  obtain ⟨j, hj1, hj2⟩ := K_block K
  obtain ⟨m, rfl⟩ : ∃ m, K = Q j + m := ⟨K - Q j, by omega⟩
  have hm3 : m ≤ 2 := by
    have := hh_len (t j)
    simp only [Q] at hj2
    omega
  have hZ : Z (Q j + m) = Z (Q j) + Nat.count (fun i => A285568 (pos (Q j + i)) = 0) m := by
    unfold Z
    rw [Nat.count_add]
  have hd : Nat.count (fun i => A285568 (pos (Q j + i)) = 0) m ≤ m := Nat.count_le _
  set d := Nat.count (fun i => A285568 (pos (Q j + i)) = 0) m
  set r := 1 + Real.sqrt 5 / 2 with hr
  have hF := F_Q r j
  have hsplit : ∑ i ∈ Finset.range j, gw r (t i) =
      (-Real.sqrt 5 / 10) * ∑ i ∈ Finset.range j, w1 (t i) +
      (3 * Real.sqrt 5 / 5 - 1) * ∑ i ∈ Finset.range j, w2 (t i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => gw_split (t i))
  have e1 := hC1 j
  have e2 := hC2 j
  have ha : |(-Real.sqrt 5 / 10)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb : |(3 * Real.sqrt 5 / 5 - 1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hFj : |r * (Z (Q j) : ℝ) - Q j| ≤ ε * j + C1 + C2 := by
    rw [hF, hsplit]
    calc |(-Real.sqrt 5 / 10) * ∑ i ∈ Finset.range j, w1 (t i) +
          (3 * Real.sqrt 5 / 5 - 1) * ∑ i ∈ Finset.range j, w2 (t i)|
        ≤ |(-Real.sqrt 5 / 10)| * |∑ i ∈ Finset.range j, w1 (t i)| +
          |(3 * Real.sqrt 5 / 5 - 1)| * |∑ i ∈ Finset.range j, w2 (t i)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * |∑ i ∈ Finset.range j, w1 (t i)| + 1 * |∑ i ∈ Finset.range j, w2 (t i)| := by
          gcongr
      _ ≤ ε * j + C1 + C2 := by linarith
  have hjQ : (j : ℝ) ≤ Q j := by exact_mod_cast Q_ge j
  have hdm : (d : ℝ) ≤ m := by exact_mod_cast hd
  have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast hm3
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hQ0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [hZ]
  push_cast
  rw [abs_le] at hFj ⊢
  constructor <;> nlinarith

theorem sqrt_eq : Real.sqrt (5 / 4) = Real.sqrt 5 / 2 := by
  rw [show (5 / 4 : ℝ) = 5 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)]

theorem main_lim : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (1 + Real.sqrt (5 / 4))) := by
  rw [sqrt_eq]
  have h1 := hs1
  have h2 := hs2
  set r := 1 + Real.sqrt 5 / 2 with hr
  have hr2 : 2 < r := by linarith
  have hcount : ∀ m, Nat.count (fun i => 1 ≤ i ∧ A285592 i = 0) (m + 1) = Z m := by
    intro m
    rw [Nat.count_succ']
    simp [Z, A285592]
  have hinf : (Set.ofPred (fun i => 1 ≤ i ∧ A285592 i = 0)).Infinite := by
    intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    obtain ⟨C, hC⟩ := Fbound (1 / 2) (by norm_num)
    have hZ : ∀ m, Z m ≤ N + 1 := by
      intro m
      rw [← hcount m, Nat.count_eq_card_filter_range]
      calc ((Finset.range (m + 1)).filter (fun i => 1 ≤ i ∧ A285592 i = 0)).card
          ≤ (Finset.range (N + 1)).card := by
            apply Finset.card_le_card
            intro i hi
            rw [Finset.mem_filter] at hi
            rw [Finset.mem_range]
            have := hN (show i ∈ Set.ofPred (fun i => 1 ≤ i ∧ A285592 i = 0) from hi.2)
            omega
        _ = N + 1 := Finset.card_range _
    have hc := Nat.le_ceil (2 * (r * ((N : ℝ) + 1) + C))
    set m := Nat.ceil (2 * (r * ((N : ℝ) + 1) + C)) + 1 with hm
    have e1 := hC m
    have e2 : (Z m : ℝ) ≤ N + 1 := by exact_mod_cast hZ m
    have e3 : 2 * (r * ((N : ℝ) + 1) + C) < m := by rw [hm]; push_cast; linarith
    rw [abs_le, ← hr] at e1
    have e4 : r * (Z m : ℝ) ≤ r * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left e2 (by linarith)
    linarith [e1.1]
  have key : ∀ ε > 0, ∃ C, ∀ n, 1 ≤ n → |r * n - a n| ≤ ε * n + C := by
    intro ε hε
    have hε1pos : 0 < min (1 / 2) (ε / (2 * r)) := lt_min (by norm_num) (by positivity)
    set ε1 := min (1 / 2) (ε / (2 * r)) with hε1
    have hε12 : ε1 ≤ 1 / 2 := min_le_left _ _
    have hε1r : ε1 * (2 * r) ≤ ε := by
      have := min_le_right (1 / 2 : ℝ) (ε / (2 * r))
      rw [← hε1, le_div_iff₀ (by positivity)] at this
      exact this
    obtain ⟨C, hC⟩ := Fbound ε1 hε1pos
    refine ⟨2 * |C| + r, fun n hn => ?_⟩
    have hm := Nat.nth_mem_of_infinite hinf (n - 1)
    have hc := Nat.count_nth_of_infinite hinf (n - 1)
    have hm1 : 1 ≤ Nat.nth (fun i => 1 ≤ i ∧ A285592 i = 0) (n - 1) := hm.1
    have hZ : Z (Nat.nth (fun i => 1 ≤ i ∧ A285592 i = 0) (n - 1) - 1) = n - 1 := by
      rw [← hcount, Nat.sub_add_cancel hm1]
      exact hc
    have hb := hC (Nat.nth (fun i => 1 ≤ i ∧ A285592 i = 0) (n - 1) - 1)
    rw [hZ, ← hr] at hb
    push_cast [Nat.cast_sub hn, Nat.cast_sub hm1] at hb
    show |r * n - (Nat.nth (fun i => 1 ≤ i ∧ A285592 i = 0) (n - 1) : ℝ)| ≤ ε * n + (2 * |C| + r)
    set M := (Nat.nth (fun i => 1 ≤ i ∧ A285592 i = 0) (n - 1) : ℝ) with hM
    have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast hm1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_le] at hb
    have hCa := le_abs_self C
    have hCb := neg_abs_le C
    have hMb : M - 1 ≤ 2 * (r * ((n : ℝ) - 1) + C) := by nlinarith
    have hMc : ε1 * (M - 1) ≤ ε1 * (2 * (r * ((n : ℝ) - 1) + |C|)) :=
      mul_le_mul_of_nonneg_left (by linarith) hε1pos.le
    have hMd : ε1 * (2 * (r * ((n : ℝ) - 1))) ≤ ε * n := by
      have : ε1 * (2 * (r * ((n : ℝ) - 1))) = (ε1 * (2 * r)) * ((n : ℝ) - 1) := by ring
      rw [this]
      have : (ε1 * (2 * r)) * ((n : ℝ) - 1) ≤ ε * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hε1r (by linarith)
      nlinarith
    have hMe : ε1 * (2 * |C|) ≤ |C| := by nlinarith [abs_nonneg C]
    rw [abs_le]
    constructor <;> nlinarith
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨C, hC⟩ := key (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |C| / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h := hC n hn1
  have hNn : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have h3 : 2 * |C| < δ * n := by
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hCa := le_abs_self C
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at h
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hnpos]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hnpos]
    nlinarith

end OMA.S_oeis_a285593

theorem OMA.solution : type_of% @OMA.S_oeis_a285593.main := OMA.S_oeis_a285593.main_lim
