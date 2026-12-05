import OMAReductions.R_oeis_a054531_R1
import Mathlib

/-!
# Lower bound on Bulgarian solitaire cycle lengths (OEIS A054531)

We prove Brandt's (1982) lower bound: for `1 ≤ k ≤ n`, every periodic partition `μ` of
`N = n * (n - 1) / 2 + k` under Bulgarian solitaire `step` with period `m ≥ 1` satisfies
`n / Nat.gcd n k ≤ m`.

The proof proceeds via the Ferrers diagram representation `row s j = (s.filter (j < ·)).card`:
1. Each move preserves positivity and sum, and shifts rows by
   `row (step s) j = row s (j + 1) + (if j < row s 0 then 1 else 0)`.
2. The diagonal-prefix weight `W s d = ∑ j ∈ Finset.range d, min (row s j) (d - j)` satisfies
   `W (step s) d = W s d + ∑ j ∈ Finset.range d, (if row s 0 ≤ j ∧ d - j ≤ row s (j + 1) then 1 else 0)`.
   On a periodic orbit `W (step^[t] s) d` is constant in `t`, forcing `row s (j + 1) = 0` for all
   `j ≥ row s 0`.
3. Consequently, on every diagonal `d`, `step` acts by the cyclic shift `x ↦ x + 1` on `ZMod (d + 1)`
   preserving the occupied subset `diagSet s d`, so `onDiag (step^[t] s) d (x + t) ↔ onDiag s d x`.
4. If `D` is the largest nonempty diagonal of `s`, then every diagonal `d < D` is completely full:
   a missing box on diagonal `d` periodically zeros out row `d` and all higher rows, blocking
   consecutive windows of length `D - d + 1` on diagonal `D` spaced by `d + 1 ≡ -(D - d)` modulo
   `D + 1`, which covers all of `ZMod (D + 1)`.
5. Counting boxes via `W s N = N` gives `N = D * (D + 1) / 2 + c` with `1 ≤ c ≤ D + 1`, forcing
   `D = n - 1` and `c = k`.
6. Periodicity `step^[m] s = s` makes `diagSet s (n - 1) ⊆ ZMod n` invariant under `+ m`, hence
   under `+ Nat.gcd n m` by Bézout's identity, so `n / Nat.gcd n m ∣ k`, giving
   `n / Nat.gcd n k ≤ Nat.gcd n m ≤ m`.
-/

open OMA.S_oeis_a054531

private def row (s : Multiset ℕ) (j : ℕ) : ℕ :=
  (s.filter (j < ·)).card

private def W (s : Multiset ℕ) (d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, min (row s j) (d - j)

private def onDiag (s : Multiset ℕ) (d : ℕ) (x : ZMod (d + 1)) : Prop :=
  x.val < row s (d - x.val)

private instance (s : Multiset ℕ) (d : ℕ) : DecidablePred (onDiag s d) :=
  fun x => inferInstanceAs (Decidable (x.val < row s (d - x.val)))

private def diagSet (s : Multiset ℕ) (d : ℕ) : Finset (ZMod (d + 1)) :=
  Finset.univ.filter (onDiag s d)

private lemma row_anti {s : Multiset ℕ} {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    row s j₂ ≤ row s j₁ := by
  unfold row
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x => ?_)
  simp only [Multiset.count_filter]
  split_ifs <;> omega

private lemma row_zero_eq_card {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    row s 0 = s.card := by
  unfold row
  rw [Multiset.filter_eq_self.mpr hs]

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

private lemma step_sum {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    (step s).sum = s.sum := by
  unfold step
  rw [Multiset.sum_cons, multiset_filter_pos_sum]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have hih := ih ht
    omega

private lemma step_pos {s : Multiset ℕ} (hne : s ≠ 0) :
    ∀ x ∈ step s, 0 < x := by
  intro x hx
  unfold step at hx
  rcases Multiset.mem_cons.mp hx with rfl | hx'
  · exact Multiset.card_pos.mpr hne
  · exact (Multiset.mem_filter.mp hx').2

private lemma step_iter_pos_sum {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum) :
    ∀ t, (∀ x ∈ step^[t] s, 0 < x) ∧ (step^[t] s).sum = s.sum := by
  intro t
  induction t with
  | zero => exact ⟨hs, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hne : step^[t] s ≠ 0 := by
      intro h0
      rw [h0, Multiset.sum_zero] at ih
      omega
    exact ⟨step_pos hne, by rw [step_sum ih.1, ih.2]⟩

private lemma row_step {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (j : ℕ) :
    row (step s) j = row s (j + 1) + if j < row s 0 then 1 else 0 := by
  rw [row_zero_eq_card hs]
  unfold row step
  have hff : (((s.map (· - 1)).filter (0 < ·)).filter (j < ·)) = (s.map (· - 1)).filter (j < ·) := by
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr fun x _ => ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  have hmap : ((s.map (· - 1)).filter (j < ·)).card = (s.filter (j + 1 < ·)).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    congr 1
    exact Multiset.filter_congr fun x _ => by dsimp [Function.comp]; omega
  by_cases hj : j < s.card
  · rw [Multiset.filter_cons_of_pos _ hj, Multiset.card_cons, hff, hmap, if_pos hj]
  · rw [Multiset.filter_cons_of_neg _ hj, hff, hmap, if_neg hj, add_zero]

private lemma W_step {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (d : ℕ) :
    W (step s) d = W s d +
      ∑ j ∈ Finset.range d, if row s 0 ≤ j ∧ d - j ≤ row s (j + 1) then 1 else 0 := by
  unfold W
  have hterm : ∀ j ∈ Finset.range d,
      min (row (step s) j) (d - j) =
        min (row s (j + 1)) (d - (j + 1)) +
          (if j < row s 0 then 1 else 0) +
          (if row s 0 ≤ j ∧ d - j ≤ row s (j + 1) then 1 else 0) := by
    intro j hj
    have hjd : j < d := Finset.mem_range.mp hj
    rw [row_step hs j]
    by_cases hjc : j < row s 0
    · simp only [hjc, ↓reduceIte, not_le.mpr hjc, false_and, add_zero]
      omega
    · have hcj : row s 0 ≤ j := le_of_not_gt hjc
      simp only [hjc, ↓reduceIte, add_zero, hcj, true_and]
      split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  have hboole : (∑ j ∈ Finset.range d, if j < row s 0 then (1 : ℕ) else 0) = min (row s 0) d := by
    rw [Finset.sum_boole]
    have hfilt : (Finset.range d).filter (· < row s 0) = Finset.range (min (row s 0) d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.card_range, Nat.cast_id]
  rw [hboole]
  cases d with
  | zero => simp
  | succ d' =>
    rw [Finset.sum_range_succ, Nat.sub_self, min_zero, add_zero]
    rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]

private lemma W_step_le {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (d : ℕ) :
    W s d ≤ W (step s) d := by
  rw [W_step hs d]
  exact Nat.le_add_right _ _

private lemma W_step_iter_le {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum)
    (d : ℕ) : ∀ t, W s d ≤ W (step^[t] s) d := by
  intro t
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (W_step_le (step_iter_pos_sum hs hsum t).1 d)

private lemma W_const_of_periodic {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum)
    {m : ℕ} (hm : 0 < m) (hper : step^[m] s = s) (d t : ℕ) :
    W (step^[t] s) d = W s d := by
  have hmod : step^[t] s = step^[t % m] s := by
    have hdiv : t = m * (t / m) + t % m := (Nat.div_add_mod t m).symm
    have hper_mul : ∀ q, step^[m * q] s = s := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper]
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply, hper_mul]
  rw [hmod]
  have h1 : W s d ≤ W (step^[t % m] s) d := W_step_iter_le hs hsum d (t % m)
  have hrem : t % m ≤ m := le_of_lt (Nat.mod_lt t hm)
  have h2 : W (step^[t % m] s) d ≤ W s d := by
    have hstep := W_step_iter_le (step_iter_pos_sum hs hsum (t % m)).1
      (by rw [(step_iter_pos_sum hs hsum (t % m)).2]; exact hsum) d (m - t % m)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrem, hper] at hstep
    exact hstep
  exact le_antisymm h2 h1

private lemma row_succ_eq_zero_of_W_const {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x)
    (hW : ∀ d, W (step s) d = W s d) {j : ℕ} (hj : row s 0 ≤ j) :
    row s (j + 1) = 0 := by
  have h := hW (j + 1)
  rw [W_step hs (j + 1)] at h
  have hsum0 : (∑ i ∈ Finset.range (j + 1),
      if row s 0 ≤ i ∧ j + 1 - i ≤ row s (i + 1) then 1 else 0) = 0 := by omega
  have hterm0 := (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_range.mpr (Nat.lt_succ_self j))
  by_contra hne
  have hpos : 1 ≤ row s (j + 1) := by omega
  have hcond : row s 0 ≤ j ∧ j + 1 - j ≤ row s (j + 1) := ⟨hj, by omega⟩
  rw [if_pos hcond] at hterm0
  exact one_ne_zero hterm0

private lemma W_succ_eq {s : Multiset ℕ} (d : ℕ) :
    W s (d + 1) = W s d + (diagSet s d).card := by
  unfold W
  have hWd : ∑ j ∈ Finset.range d, min (row s j) (d - j) =
      ∑ j ∈ Finset.range (d + 1), min (row s j) (d - j) := by
    rw [Finset.sum_range_succ, Nat.sub_self, min_zero, add_zero]
  rw [hWd]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      min (row s j) (d + 1 - j) =
        min (row s j) (d - j) + if d - j < row s j then 1 else 0 := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  have hrefl : (∑ j ∈ Finset.range (d + 1), if d - j < row s j then (1 : ℕ) else 0) =
      ∑ i ∈ Finset.range (d + 1), if i < row s (d - i) then (1 : ℕ) else 0 := by
    have h1 := Finset.sum_range_reflect (fun i => if i < row s (d - i) then (1 : ℕ) else 0) (d + 1)
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjd]
  rw [hrefl, Finset.sum_boole, Nat.cast_id]
  unfold diagSet
  refine Finset.card_bij (fun i _ => (i : ZMod (d + 1))) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    unfold onDiag
    rw [ZMod.val_natCast_of_lt hi.1]
    exact hi.2
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ < d + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have h2 : i₂ < d + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact hval
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    unfold onDiag at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, hx⟩

private lemma onDiag_step_of_W_const {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x)
    (hW : ∀ d, W (step s) d = W s d) (d : ℕ) (x : ZMod (d + 1)) :
    onDiag s d x → onDiag (step s) d (x + 1) := by
  intro hx
  unfold onDiag at hx ⊢
  have hxlt : x.val < d + 1 := x.val_lt
  by_cases hxd : x.val < d
  · have hval : (x + 1).val = x.val + 1 := by
      have h1 : (x + 1) = ((x.val + 1 : ℕ) : ZMod (d + 1)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    rw [hval]
    have hj : d - x.val = d - (x.val + 1) + 1 := by omega
    rw [hj] at hx
    have hlt0 : d - (x.val + 1) < row s 0 := by
      by_contra hge
      have hzero := row_succ_eq_zero_of_W_const hs hW (le_of_not_gt hge)
      omega
    rw [row_step hs (d - (x.val + 1)), if_pos hlt0]
    omega
  · have hxeq : x.val = d := by omega
    have hval : (x + 1).val = 0 := by
      have h1 : (x + 1) = ((d + 1 : ℕ) : ZMod (d + 1)) := by
        rw [← ZMod.natCast_zmod_val x, hxeq]
        push_cast
        rfl
      rw [h1, ZMod.natCast_self, ZMod.val_zero]
    rw [hval, Nat.sub_zero]
    rw [hxeq, Nat.sub_self] at hx
    rw [row_step hs d, if_pos hx]
    omega

private lemma onDiag_step_iff {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x)
    (hW : ∀ d, W (step s) d = W s d) (d : ℕ) (x : ZMod (d + 1)) :
    onDiag (step s) d (x + 1) ↔ onDiag s d x := by
  have hsub : (diagSet s d).image (· + 1) ⊆ diagSet (step s) d := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      onDiag_step_of_W_const hs hW d z (Finset.mem_filter.mp hz).2⟩
  have hcard : ((diagSet s d).image (· + 1)).card = (diagSet (step s) d).card := by
    rw [Finset.card_image_of_injective _ (add_left_injective 1)]
    have h1 := W_succ_eq (s := s) d
    have h2 := W_succ_eq (s := step s) d
    have hWd := hW d
    have hWd1 := hW (d + 1)
    omega
  have heq : (diagSet s d).image (· + 1) = diagSet (step s) d :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  constructor
  · intro h
    have hmem : x + 1 ∈ (diagSet s d).image (· + 1) := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
    have : z = x := add_right_cancel hzx
    subst this
    exact (Finset.mem_filter.mp hz).2
  · exact onDiag_step_of_W_const hs hW d x

private lemma onDiag_iter_iff {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum)
    {m : ℕ} (hm : 0 < m) (hper : step^[m] s = s) (d : ℕ) :
    ∀ (t : ℕ) (x : ZMod (d + 1)), onDiag (step^[t] s) d (x + t) ↔ onDiag s d x := by
  intro t
  induction t with
  | zero => intro x; simp
  | succ t ih =>
    intro x
    rw [Function.iterate_succ_apply']
    have hpos_t := (step_iter_pos_sum hs hsum t).1
    have hW_t : ∀ d', W (step (step^[t] s)) d' = W (step^[t] s) d' := by
      intro d'
      rw [← Function.iterate_succ_apply' step t s,
        W_const_of_periodic hs hsum hm hper d' (t + 1),
        W_const_of_periodic hs hsum hm hper d' t]
    have hcast : x + ((t + 1 : ℕ) : ZMod (d + 1)) = (x + (t : ZMod (d + 1))) + 1 := by
      push_cast
      ring
    rw [hcast, onDiag_step_iff hpos_t hW_t d (x + (t : ZMod (d + 1))), ih x]

private lemma lower_diag_full {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (hsum : 0 < s.sum)
    {m : ℕ} (hm : 0 < m) (hper : step^[m] s = s)
    {d D : ℕ} (hdD : d < D) (hD : (diagSet s D).Nonempty) :
    ∀ x : ZMod (d + 1), onDiag s d x := by
  intro x₀
  by_contra hnot
  obtain ⟨y₀, hy₀⟩ := hD
  have hy₀' : onDiag s D y₀ := (Finset.mem_filter.mp hy₀).2
  let δ : ℕ := D - d
  have hδ_pos : 0 < δ := by omega
  let t₀ : ℕ := d + 1 - x₀.val
  let t : ℕ → ℕ := fun q => q * (d + 1) + t₀
  have hnot_row : ∀ q, row (step^[t q] s) d = 0 := by
    intro q
    have hxt : x₀ + (t q : ZMod (d + 1)) = 0 := by
      have h1 : x₀ + (t q : ZMod (d + 1)) = (((q + 1) * (d + 1) : ℕ) : ZMod (d + 1)) := by
        rw [← ZMod.natCast_zmod_val x₀]
        have hxlt : x₀.val < d + 1 := x₀.val_lt
        have hnat : x₀.val + t q = (q + 1) * (d + 1) := by
          dsimp [t, t₀]
          rw [Nat.succ_mul]
          omega
        rw [← Nat.cast_add, hnat]
      rw [h1]
      simp
    have hnot0 : ¬ onDiag (step^[t q] s) d 0 := by
      rw [← hxt, onDiag_iter_iff hs hsum hm hper d (t q) x₀]
      exact hnot
    unfold onDiag at hnot0
    rw [ZMod.val_zero, Nat.sub_zero] at hnot0
    omega
  have hnot_D : ∀ q r : ℕ, r ≤ δ → ¬ onDiag s D ((r : ZMod (D + 1)) - (t q : ZMod (D + 1))) := by
    intro q r hr
    rw [← onDiag_iter_iff hs hsum hm hper D (t q)]
    rw [sub_add_cancel]
    unfold onDiag
    have hrlt : r < D + 1 := by omega
    rw [ZMod.val_natCast_of_lt hrlt]
    have hge : d ≤ D - r := by omega
    have hrow0 : row (step^[t q] s) (D - r) = 0 :=
      Nat.eq_zero_of_le_zero (le_trans (row_anti hge) (le_of_eq (hnot_row q)))
    omega
  let u : ℕ := (y₀ + (t₀ : ZMod (D + 1))).val
  let q : ℕ := u / δ
  let r : ℕ := u % δ
  have hr : r ≤ δ := le_of_lt (Nat.mod_lt u hδ_pos)
  have heq_y : ((r : ZMod (D + 1)) - (t q : ZMod (D + 1))) = y₀ := by
    have hd_mod : (d : ZMod (D + 1)) + 1 = - (δ : ZMod (D + 1)) := by
      have hadd : ((d + 1 : ℕ) : ZMod (D + 1)) + (δ : ZMod (D + 1)) = 0 := by
        rw [← Nat.cast_add, show d + 1 + δ = D + 1 by omega, ZMod.natCast_self]
      push_cast at hadd
      exact eq_neg_of_add_eq_zero_left hadd
    have htq : (t q : ZMod (D + 1)) = - ((q * δ : ℕ) : ZMod (D + 1)) + (t₀ : ZMod (D + 1)) := by
      dsimp [t]
      push_cast
      rw [hd_mod]
      ring
    rw [htq]
    have hsum_qr : (r : ZMod (D + 1)) - (- ((q * δ : ℕ) : ZMod (D + 1)) + (t₀ : ZMod (D + 1))) =
        ((q * δ + r : ℕ) : ZMod (D + 1)) - (t₀ : ZMod (D + 1)) := by
      push_cast
      ring
    rw [hsum_qr]
    have hdiv : q * δ + r = u := by
      dsimp [q, r]
      rw [mul_comm, Nat.div_add_mod]
    rw [hdiv]
    dsimp [u]
    rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
  have hcontra := hnot_D q r hr
  rw [heq_y] at hcontra
  exact hcontra hy₀'

private lemma sum_row_eq_sum (s : Multiset ℕ) (M : ℕ) (hM : ∀ x ∈ s, x ≤ M) :
    (∑ j ∈ Finset.range M, row s j) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [row]
  | cons a t ih =>
    have ha : a ≤ M := hM a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, x ≤ M := fun x hx => hM x (Multiset.mem_cons_of_mem hx)
    have hrow : ∀ j, row (a ::ₘ t) j = (if j < a then 1 else 0) + row t j := by
      intro j
      unfold row
      by_cases hja : j < a
      · rw [Multiset.filter_cons_of_pos _ hja, Multiset.card_cons, if_pos hja, add_comm]
      · rw [Multiset.filter_cons_of_neg _ hja, if_neg hja, zero_add]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ih ht, Multiset.sum_cons]
    congr 1
    rw [Finset.sum_boole]
    have hfilt : (Finset.range M).filter (· < a) = Finset.range a := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.card_range, Nat.cast_id]

private lemma row_add_le_sum (s : Multiset ℕ) (j : ℕ) (hpos : 0 < row s j) :
    row s j + j ≤ s.sum := by
  have hmul : ∀ t : Multiset ℕ, (∀ x ∈ t, j < x) → t.card * (j + 1) ≤ t.sum := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro ht
      have ha : j + 1 ≤ a := ht a (Multiset.mem_cons_self a t)
      have hih := ih (fun x hx => ht x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.card_cons, Multiset.sum_cons, Nat.succ_mul]
      omega
  have hfilt := hmul (s.filter (j < ·)) (fun x hx => (Multiset.mem_filter.mp hx).2)
  have hle : (s.filter (j < ·)).sum ≤ s.sum := by
    have hsplit := Multiset.filter_add_not (j < ·) s
    have hsum := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add] at hsum
    omega
  have hcard_mul : row s j + j ≤ row s j * (j + 1) := by
    have : (row s j - 1) * j ≥ 0 := Nat.zero_le _
    rw [Nat.mul_add, mul_one]
    have hge : j ≤ row s j * j := Nat.le_mul_of_pos_left j hpos
    omega
  exact le_trans hcard_mul (le_trans hfilt hle)

private lemma W_sum_eq_sum (s : Multiset ℕ) :
    W s s.sum = s.sum := by
  unfold W
  have hterm : ∀ j ∈ Finset.range s.sum, min (row s j) (s.sum - j) = row s j := by
    intro j hj
    have hjs : j < s.sum := Finset.mem_range.mp hj
    by_cases hr : row s j = 0
    · simp [hr]
    · have hle := row_add_le_sum s j (by omega)
      omega
  rw [Finset.sum_congr rfl hterm]
  exact sum_row_eq_sum s s.sum (fun x hx => Multiset.le_sum_of_mem hx)

private lemma W_eq_sum_diagCard (s : Multiset ℕ) (M : ℕ) :
    W s M = ∑ d ∈ Finset.range M, (diagSet s d).card := by
  induction M with
  | zero => simp [W]
  | succ M ih =>
    rw [W_succ_eq, ih, Finset.sum_range_succ]

private lemma card_dvd_of_add_invariant {q m : ℕ} (hq : 0 < q) (A : Finset (ZMod q))
    (hinv : ∀ x : ZMod q, x + (m : ZMod q) ∈ A ↔ x ∈ A) :
    q / Nat.gcd q m ∣ A.card := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let g := Nat.gcd q m
  let L := q / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hq
  have hgq : g ∣ q := Nat.gcd_dvd_left q m
  have hgL : g * L = q := Nat.mul_div_cancel' hgq
  have hiter_m : ∀ (t : ℕ) (x : ZMod q), x + ((t * m : ℕ) : ZMod q) ∈ A ↔ x ∈ A := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      have hcast : x + (((t + 1) * m : ℕ) : ZMod q) =
          (x + ((t * m : ℕ) : ZMod q)) + (m : ZMod q) := by
        push_cast
        ring
      rw [hcast, hinv, ih]
  have hinv_g : ∀ x : ZMod q, x + (g : ZMod q) ∈ A ↔ x ∈ A := by
    intro x
    have hbez : (g : ℤ) = (q : ℤ) * Nat.gcdA q m + (m : ℤ) * Nat.gcdB q m :=
      Nat.gcd_eq_gcd_ab q m
    have hbez_z : (g : ZMod q) = (Nat.gcdB q m : ZMod q) * (m : ZMod q) := by
      have h1 := congrArg (Int.cast (R := ZMod q)) hbez
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
        zero_add] at h1
      rw [mul_comm] at h1
      exact h1
    let t : ℕ := (Nat.gcdB q m : ZMod q).val
    have htg : ((t * m : ℕ) : ZMod q) = (g : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hbez_z]
    rw [← htg]
    exact hiter_m t x
  have hiter_g : ∀ (j : ℕ) (x : ZMod q), x + ((j * g : ℕ) : ZMod q) ∈ A ↔ x ∈ A := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      have hcast : x + (((j + 1) * g : ℕ) : ZMod q) =
          (x + ((j * g : ℕ) : ZMod q)) + (g : ZMod q) := by
        push_cast
        ring
      rw [hcast, hinv_g, ih]
  let R : Finset ℕ := (Finset.range g).filter (fun r => (r : ZMod q) ∈ A)
  let f : ℕ × ℕ → ZMod q := fun p => ((p.1 + p.2 * g : ℕ) : ZMod q)
  have hA_eq : A = (R ×ˢ Finset.range L).image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range, R, f]
    constructor
    · intro hx
      refine ⟨(x.val % g, x.val / g), ⟨⟨Nat.mod_lt _ hg_pos, ?_⟩, ?_⟩, ?_⟩
      · have hval : ((x.val % g : ℕ) : ZMod q) + (((x.val / g) * g : ℕ) : ZMod q) = x := by
          rw [← Nat.cast_add, add_comm, mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
        exact (hiter_g (x.val / g) ((x.val % g : ℕ) : ZMod q)).mp (by rw [hval]; exact hx)
      · have hxlt : x.val < g * L := by rw [hgL]; exact x.val_lt
        exact (Nat.div_lt_iff_lt_mul hg_pos).mpr (by rw [mul_comm]; exact hxlt)
      · rw [add_comm, mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
    · rintro ⟨⟨r, j⟩, ⟨⟨_, hrA⟩, _⟩, rfl⟩
      rw [Nat.cast_add]
      exact (hiter_g j (r : ZMod q)).mpr hrA
  have hinj : Set.InjOn f ↑(R ×ˢ Finset.range L) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    simp only [R, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    have hlt1 : p₁.1 + p₁.2 * g < q := by
      have : p₁.2 * g + g ≤ L * g := by
        have hle : p₁.2 + 1 ≤ L := hp₁.2
        calc p₁.2 * g + g = (p₁.2 + 1) * g := by ring
          _ ≤ L * g := Nat.mul_le_mul_right g hle
      rw [mul_comm L g, hgL] at this
      omega
    have hlt2 : p₂.1 + p₂.2 * g < q := by
      have : p₂.2 * g + g ≤ L * g := by
        have hle : p₂.2 + 1 ≤ L := hp₂.2
        calc p₂.2 * g + g = (p₂.2 + 1) * g := by ring
          _ ≤ L * g := Nat.mul_le_mul_right g hle
      rw [mul_comm L g, hgL] at this
      omega
    have hnat : p₁.1 + p₁.2 * g = p₂.1 + p₂.2 * g := by
      have hv := congrArg ZMod.val heq
      dsimp [f] at hv
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact hv
    have h1 : p₁.1 = p₂.1 := by
      have hm := congrArg (· % g) hnat
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at hm
      exact hm
    have h2 : p₁.2 = p₂.2 := by
      have hmul : p₁.2 * g = p₂.2 * g := by omega
      exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
    exact Prod.ext h1 h2
  have hcard : A.card = R.card * L := by
    rw [hA_eq, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  exact ⟨R.card, by rw [hcard, mul_comm]⟩

theorem OMA.solution : OMA.R_oeis_a054531_R1.H2 := by
  intro n k hk hkn m hm
  rcases hm with ⟨hm_pos, μ, hper⟩
  let s := μ.parts
  let N := n * (n - 1) / 2 + k
  have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => μ.parts_pos hx
  have hs_sum : s.sum = N := μ.parts_sum
  have hN_pos : 0 < N := by omega
  have hsum_pos : 0 < s.sum := by omega
  have htot : ∑ d ∈ Finset.range N, (diagSet s d).card = N := by
    rw [← W_eq_sum_diagCard, ← hs_sum, W_sum_eq_sum, hs_sum]
  let nonEmptyDiags : Finset ℕ := (Finset.range N).filter (fun d => (diagSet s d).Nonempty)
  have hne_diags : nonEmptyDiags.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ d ∈ Finset.range N, (diagSet s d).card = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hnot : d ∉ nonEmptyDiags := by rw [hemp]; exact Finset.notMem_empty d
      simp only [nonEmptyDiags, Finset.mem_filter, hd, true_and, Finset.not_nonempty_iff_eq_empty] at hnot
      rw [hnot, Finset.card_empty]
    omega
  let D := nonEmptyDiags.max' hne_diags
  have hD_mem : D ∈ nonEmptyDiags := Finset.max'_mem nonEmptyDiags hne_diags
  have hD_lt : D < N := Finset.mem_range.mp (Finset.mem_filter.mp hD_mem).1
  have hD_ne : (diagSet s D).Nonempty := (Finset.mem_filter.mp hD_mem).2
  have hD_above : ∀ d ∈ Finset.range N, D < d → (diagSet s d).card = 0 := by
    intro d hd hgt
    by_contra hne
    have hne' : (diagSet s d).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hle : d ≤ D := Finset.le_max' nonEmptyDiags d (Finset.mem_filter.mpr ⟨hd, hne'⟩)
    omega
  have hD_below : ∀ d < D, (diagSet s d).card = d + 1 := by
    intro d hd
    have hfull : diagSet s d = Finset.univ := by
      ext x
      simp only [diagSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lower_diag_full hs_pos hsum_pos hm_pos hper hd hD_ne x)
    rw [hfull, Finset.card_univ, ZMod.card]
  have hN_split : N = D * (D + 1) / 2 + (diagSet s D).card := by
    have hsub : Finset.range (D + 1) ⊆ Finset.range N :=
      Finset.range_mono (by omega)
    have hsum_eq : ∑ d ∈ Finset.range N, (diagSet s d).card =
        ∑ d ∈ Finset.range (D + 1), (diagSet s d).card := by
      symm
      refine Finset.sum_subset hsub fun d hd hnot => ?_
      have hgt : D < d := by
        simp only [Finset.mem_range] at hd hnot
        omega
      exact hD_above d hd hgt
    rw [← htot, hsum_eq, Finset.sum_range_succ]
    congr 1
    have hcongr : ∀ d ∈ Finset.range D, (diagSet s d).card = d + 1 :=
      fun d hd => hD_below d (Finset.mem_range.mp hd)
    rw [Finset.sum_congr rfl hcongr]
    have htri : ∑ d ∈ Finset.range D, (d + 1) = D * (D + 1) / 2 := by
      induction D with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : 2 * (d * (d + 1) / 2) = d * (d + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
        have h2 : 2 * ((d + 1) * (d + 1 + 1) / 2) = (d + 1) * (d + 1 + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self (d + 1)).two_dvd
        nlinarith
    exact htri
  have hc_pos : 1 ≤ (diagSet s D).card := Finset.card_pos.mpr hD_ne
  have hc_le : (diagSet s D).card ≤ D + 1 := by
    calc (diagSet s D).card ≤ (Finset.univ : Finset (ZMod (D + 1))).card :=
          Finset.card_le_univ _
      _ = D + 1 := ZMod.card (D + 1)
  have h2_D : 2 * (D * (D + 1) / 2) = D * (D + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self D).two_dvd
  have h2_n : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    have hev : Even (n * (n - 1)) := by
      cases n with
      | zero => simp
      | succ n' =>
        rw [Nat.add_sub_cancel, mul_comm]
        exact Nat.even_mul_succ_self n'
    exact Nat.mul_div_cancel' hev.two_dvd
  have h2eq : D * (D + 1) + 2 * (diagSet s D).card = n * (n - 1) + 2 * k := by
    have hN_eq : D * (D + 1) / 2 + (diagSet s D).card = n * (n - 1) / 2 + k := by
      dsimp [N] at hN_split
      omega
    omega
  have hD_eq : D + 1 = n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : D + 1 ≤ n - 1 := by omega
      have h1 : D * (D + 1) + 2 * (diagSet s D).card ≤ (D + 1) * (D + 2) := by
        nlinarith
      have h2 : (D + 1) * (D + 2) ≤ (n - 1) * n := by
        have hle2 : D + 2 ≤ n := by omega
        exact Nat.mul_le_mul hle hle2
      have h3 : (n - 1) * n = n * (n - 1) := mul_comm _ _
      nlinarith
    · have hle : n ≤ D := by omega
      have h1 : n * (n - 1) + 2 * k ≤ n * (n + 1) := by
        have : n * (n - 1) + 2 * n = n * (n + 1) := by
          cases n with
          | zero => omega
          | succ n' => simp only [Nat.add_sub_cancel]; ring
        omega
      have h2 : n * (n + 1) ≤ D * (D + 1) :=
        Nat.mul_le_mul hle (by omega)
      nlinarith
  have hc_eq : (diagSet s D).card = k := by
    have hmul : D * (D + 1) = n * (n - 1) := by
      rw [hD_eq, show D = n - 1 by omega, mul_comm]
    omega
  have hinv : ∀ x : ZMod (D + 1), x + (m : ZMod (D + 1)) ∈ diagSet s D ↔ x ∈ diagSet s D := by
    intro x
    simp only [diagSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := onDiag_iter_iff hs_pos hsum_pos hm_pos hper D m x
    rw [hper] at h
    exact h
  have hdvd_k : (D + 1) / Nat.gcd (D + 1) m ∣ k := by
    rw [← hc_eq]
    exact card_dvd_of_add_invariant (Nat.succ_pos D) (diagSet s D) hinv
  rw [hD_eq] at hdvd_k
  let g_m := Nat.gcd n m
  let L := n / g_m
  have hgm_pos : 0 < g_m := Nat.gcd_pos_of_pos_right n hm_pos
  have hgm_dvd_n : g_m ∣ n := Nat.gcd_dvd_left n m
  have hgm_mul_L : g_m * L = n := Nat.mul_div_cancel' hgm_dvd_n
  have hL_pos : 0 < L := Nat.div_pos (Nat.le_of_dvd (by omega) hgm_dvd_n) hgm_pos
  have hL_dvd_n : L ∣ n := ⟨g_m, by rw [mul_comm, hgm_mul_L]⟩
  have hL_dvd_g : L ∣ Nat.gcd n k := Nat.dvd_gcd hL_dvd_n hdvd_k
  obtain ⟨u, hu⟩ := hL_dvd_g
  have hgk_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n (by omega)
  have hu_pos : 0 < u := by
    by_contra h0
    have : u = 0 := by omega
    rw [this, mul_zero] at hu
    omega
  have hgk_mul : Nat.gcd n k * (n / Nat.gcd n k) = n :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hprod : L * (u * (n / Nat.gcd n k)) = L * g_m := by
    calc L * (u * (n / Nat.gcd n k)) = (L * u) * (n / Nat.gcd n k) := by ring
      _ = Nat.gcd n k * (n / Nat.gcd n k) := by rw [← hu]
      _ = n := hgk_mul
      _ = g_m * L := hgm_mul_L.symm
      _ = L * g_m := mul_comm _ _
  have hcancel : u * (n / Nat.gcd n k) = g_m := Nat.eq_of_mul_eq_mul_left hL_pos hprod
  have hle_gm : n / Nat.gcd n k ≤ g_m := by
    rw [← hcancel]
    exact Nat.le_mul_of_pos_left _ hu_pos
  have hgm_le_m : g_m ≤ m := Nat.le_of_dvd hm_pos (Nat.gcd_dvd_right n m)
  exact le_trans hle_gm hgm_le_m
