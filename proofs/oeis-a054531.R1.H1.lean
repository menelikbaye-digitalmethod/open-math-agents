import OMAReductions.R_oeis_a054531_R1
import Mathlib

/-!
# Bulgarian solitaire periodic partition of period `n / gcd(n, k)` (OEIS A054531)

For `1 ≤ k ≤ n`, set `g = Nat.gcd n k`, `p = n / g`, and `r = k / g`, so `n = g * p`,
`k = g * r`, and `1 ≤ r ≤ p`.

For any binary indicator `b : ℕ → ℕ` (`b j ≤ 1`), consider the staircase-plus-indicator multiset
`cfg n b = ((Finset.range n).val.map (fun j => n - 1 - j + b j)).filter (0 < ·)`.
1. Its sum is `n * (n - 1) / 2 + ∑ j ∈ Finset.range n, b j`, and all its parts are positive.
2. Whenever `0 < n - 1 + b (n - 1)`, one Bulgarian solitaire move `step` cyclically shifts `b`
   right by one modulo `n`: `step (cfg n b) = cfg n (fun j => if j = 0 then b (n - 1) else b (j - 1))`.
3. For the `p`-periodic binary sequence `b_s j = if (j + s) % p < r then 1 else 0`, since `p ∣ n`,
   the right shift of `b_s` agrees with `b_{s + (p - 1)}` on `Finset.range n`, so
   `step^[t] (cfg n b_s) = cfg n b_{s + t * (p - 1)}`.
4. Taking `s = 0` and `t = p`, `b_{p * (p - 1)} = b_0` and `∑ j ∈ Finset.range n, b_0 j = g * r = k`,
   yielding a partition `μ` of `n * (n - 1) / 2 + k` with `step^[p] μ.parts = μ.parts`.
-/

open OMA.S_oeis_a054531

private def cfg (n : ℕ) (b : ℕ → ℕ) : Multiset ℕ :=
  ((Finset.range n).val.map fun j => n - 1 - j + b j).filter (0 < ·)

private lemma multiset_filter_pos_sum (s : Multiset ℕ) :
    (s.filter (0 < ·)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : 0 < a
    · simp [Multiset.filter_cons_of_pos, ha, ih]
    · have ha0 : a = 0 := by omega
      subst ha0
      simp [ih]

private lemma cfg_sum (n : ℕ) (b : ℕ → ℕ) :
    (cfg n b).sum = n * (n - 1) / 2 + ∑ j ∈ Finset.range n, b j := by
  unfold cfg
  rw [multiset_filter_pos_sum]
  change ∑ j ∈ Finset.range n, (n - 1 - j + b j) = _
  rw [Finset.sum_add_distrib]
  congr 1
  have hrefl : ∑ j ∈ Finset.range n, (n - 1 - j) = ∑ j ∈ Finset.range n, j := by
    simpa using Finset.sum_range_reflect (fun j => j) n
  rw [hrefl, Finset.sum_range_id]

private lemma cfg_congr {n : ℕ} {b₁ b₂ : ℕ → ℕ} (h : ∀ j < n, b₁ j = b₂ j) :
    cfg n b₁ = cfg n b₂ := by
  unfold cfg
  congr 1
  refine Multiset.map_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  rw [h j hjn]

private lemma range_val_succ_eq (m : ℕ) :
    (Finset.range (m + 1)).val = 0 ::ₘ (Finset.range m).val.map (· + 1) := by
  let e : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
  have h : Finset.range (m + 1) = insert 0 ((Finset.range m).map e) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map, e, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      cases x with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨k, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
  have h0 : (0 : ℕ) ∉ (Finset.range m).map e := by
    simp [e]
  have hval := congrArg Finset.val h
  rw [Finset.insert_val_of_notMem h0, Finset.map_val] at hval
  exact hval

private lemma step_cfg {n : ℕ} (hn : 1 ≤ n) {b : ℕ → ℕ}
    (hb : ∀ j < n, b j ≤ 1) (hpos : 0 < n - 1 + b (n - 1)) :
    step (cfg n b) = cfg n (fun j => if j = 0 then b (n - 1) else b (j - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hpos ⊢
  let rest : Multiset ℕ := (Finset.range m).val.map fun j => m - j + b j
  have hrest_pos : ∀ x ∈ rest, 0 < x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    have hjm : j < m := Finset.mem_range.mp hj
    omega
  have hrest_filter : rest.filter (0 < ·) = rest :=
    Multiset.filter_eq_self.mpr hrest_pos
  have hrange_top : (Finset.range (m + 1)).val = m ::ₘ (Finset.range m).val := by
    have h := Finset.range_add_one (n := m)
    have hval := congrArg Finset.val h
    rw [Finset.insert_val_of_notMem Finset.notMem_range_self] at hval
    exact hval
  have hcfg_lhs : cfg (m + 1) b = (if 0 < b m then b m ::ₘ rest else rest) := by
    unfold cfg
    simp only [Nat.add_sub_cancel]
    rw [hrange_top, Multiset.map_cons, Nat.sub_self, zero_add]
    split_ifs with hbm
    · rw [Multiset.filter_cons_of_pos _ hbm, hrest_filter]
    · rw [Multiset.filter_cons_of_neg _ hbm, hrest_filter]
  have hcard : Multiset.card (cfg (m + 1) b) = m + b m := by
    rw [hcfg_lhs]
    have hbm1 : b m ≤ 1 := hb m (by omega)
    split_ifs with hbm
    · have hbm_eq : b m = 1 := by omega
      simp [rest, hbm_eq, add_comm]
    · have hbm_eq : b m = 0 := by omega
      simp [rest, hbm_eq]
  have hmap_rest : rest.map (· - 1) = (Finset.range m).val.map (fun j => m - 1 - j + b j) := by
    dsimp [rest]
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    dsimp [Function.comp]
    omega
  have htail : ((cfg (m + 1) b).map (· - 1)).filter (0 < ·) =
      ((Finset.range m).val.map (fun j => m - 1 - j + b j)).filter (0 < ·) := by
    rw [hcfg_lhs]
    have hbm1 : b m ≤ 1 := hb m (by omega)
    split_ifs with hbm
    · have hbm_eq : b m = 1 := by omega
      rw [hbm_eq, Multiset.map_cons, show 1 - 1 = 0 by decide,
        Multiset.filter_cons_of_neg _ (by decide), hmap_rest]
    · rw [hmap_rest]
  have hcfg_rhs : cfg (m + 1) (fun j => if j = 0 then b m else b (j - 1)) =
      (m + b m) ::ₘ ((Finset.range m).val.map (fun j => m - 1 - j + b j)).filter (0 < ·) := by
    unfold cfg
    simp only [Nat.add_sub_cancel]
    rw [range_val_succ_eq, Multiset.map_cons, Multiset.map_map]
    simp only [Nat.sub_zero, ↓reduceIte]
    rw [Multiset.filter_cons_of_pos _ hpos]
    congr 2
    refine Multiset.map_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    dsimp only [Function.comp]
    rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    omega
  rw [step, hcard, htail, hcfg_rhs]

private lemma sum_periodic_indicator (g p r : ℕ) (hrp : r ≤ p) :
    (∑ j ∈ Finset.range (g * p), if j % p < r then 1 else 0) = g * r := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hblock : (∑ i ∈ Finset.range p, if (g * p + i) % p < r then 1 else 0) = r := by
      have hcongr : ∀ i ∈ Finset.range p,
          (if (g * p + i) % p < r then (1 : ℕ) else 0) = if i < r then 1 else 0 := by
        intro i hi
        have hip : i < p := Finset.mem_range.mp hi
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hip]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_boole]
      have hfilt : (Finset.range p).filter (· < r) = Finset.range r := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.card_range, Nat.cast_id]
    rw [hblock, Nat.succ_mul]

theorem OMA.solution : OMA.R_oeis_a054531_R1.H1 := by
  intro n k hk hkn
  let g := Nat.gcd n k
  let p := n / g
  let r := k / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n (by omega)
  have hgn : g ∣ n := Nat.gcd_dvd_left n k
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hgp : g * p = n := Nat.mul_div_cancel' hgn
  have hgr : g * r = k := Nat.mul_div_cancel' hgk
  have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg_pos
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hgk) hg_pos
  have hrp : r ≤ p := Nat.div_le_div_right hkn
  refine ⟨hp_pos, ?_⟩
  let b : ℕ → ℕ → ℕ := fun s j => if (j + s) % p < r then 1 else 0
  have hb_le : ∀ s j, b s j ≤ 1 := fun s j => by dsimp [b]; split_ifs <;> omega
  have hb_pos : ∀ s, 0 < n - 1 + b s (n - 1) := by
    intro s
    by_cases hn2 : 2 ≤ n
    · omega
    · have hn1 : n = 1 := by omega
      have hk1 : k = 1 := by omega
      have hp1 : p = 1 := by
        have : g = 1 := by dsimp [g]; rw [hn1, hk1]; decide
        dsimp [p]; rw [hn1, this]
      have hr1 : r = 1 := by omega
      have hb1 : b s (n - 1) = 1 := by dsimp [b]; rw [hp1, hr1]; simp [Nat.mod_one]
      omega
  have hstep_b : ∀ s, step (cfg n (b s)) = cfg n (b (s + (p - 1))) := by
    intro s
    rw [step_cfg (by omega) (fun j _ => hb_le s j) (hb_pos s)]
    refine cfg_congr fun j hjn => ?_
    dsimp [b]
    have hmod : (if j = 0 then (n - 1 + s) % p else (j - 1 + s) % p) =
        (j + (s + (p - 1))) % p := by
      split_ifs with hj0
      · subst hj0
        have h1 : n - 1 + s + 1 = g * p + s := by omega
        have h2 : (n - 1 + s) % p = (n - 1 + s + p) % p := (Nat.add_mod_right _ p).symm
        rw [h2, show n - 1 + s + p = g * p + (0 + (s + (p - 1))) by omega,
          Nat.mul_add_mod_self_right]
      · have h2 : (j - 1 + s) % p = (j - 1 + s + p) % p := (Nat.add_mod_right _ p).symm
        rw [h2, show j - 1 + s + p = j + (s + (p - 1)) by omega]
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte] at hmod ⊢
      rw [hmod]
    · simp only [hj0, ↓reduceIte] at hmod ⊢
      rw [hmod]
  have hiter : ∀ t s, step^[t] (cfg n (b s)) = cfg n (b (s + t * (p - 1))) := by
    intro t
    induction t with
    | zero => intro s; simp
    | succ t ih =>
      intro s
      rw [Function.iterate_succ_apply, hstep_b, ih, show s + (p - 1) + t * (p - 1) =
        s + (t + 1) * (p - 1) by ring]
  have hsum : (cfg n (b 0)).sum = n * (n - 1) / 2 + k := by
    rw [cfg_sum]
    congr 1
    rw [← hgp, ← hgr]
    simpa [b] using sum_periodic_indicator g p r hrp
  let μ : Nat.Partition (n * (n - 1) / 2 + k) :=
    { parts := cfg n (b 0)
      parts_pos := fun hx => (Multiset.mem_filter.mp hx).2
      parts_sum := hsum }
  refine ⟨μ, ?_⟩
  change step^[p] (cfg n (b 0)) = cfg n (b 0)
  rw [hiter p 0]
  refine cfg_congr fun j _ => ?_
  dsimp [b]
  simp only [zero_add]
  have hmod : (j + p * (p - 1)) % p = j % p := by
    rw [mul_comm p (p - 1), Nat.add_mul_mod_self_right]
  rw [hmod]
