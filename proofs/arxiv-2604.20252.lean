import OMAStatements.S_arxiv_2604_20252

namespace OMA.P_arxiv_2604_20252

open OMA.S_arxiv_2604_20252

/-! ### Part 1: General Partial-Sum & Rotation Lemmas -/

private lemma rotate_append_len {α : Type*} (A B : List α) :
    (A ++ B).rotate A.length = B ++ A := by
  by_cases hB : B = []
  · subst hB; simp
  · have hlt : A.length ≤ (A ++ B).length := by simp
    rw [List.rotate_eq_drop_append_take hlt]
    simp

private lemma filterMap_rotate {α β : Type*} (L : List α) (f : α → Option β) (s : ℕ) :
    (L.rotate s).filterMap f =
      (L.filterMap f).rotate ((L.take (s % L.length)).filterMap f).length := by
  by_cases hL : L = []
  · subst hL; simp
  · have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
    have hle : s % L.length ≤ L.length := le_of_lt (Nat.mod_lt s hpos)
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take hle, List.filterMap_append]
    have hsplit : L.filterMap f =
        (L.take (s % L.length)).filterMap f ++ (L.drop (s % L.length)).filterMap f := by
      rw [← List.filterMap_append, List.take_append_drop]
    conv_rhs => rw [hsplit]
    exact (rotate_append_len _ _).symm

private lemma partialSumsMod_of_rotate (M : ℕ) (L : List ℤ) (hsum : L.sum = 0) (s : ℕ)
    (hrot : (partialSumsMod M (L.rotate s)).Nodup) :
    (partialSumsMod M L).Nodup := by
  by_cases hL : L = []
  · subst hL; simp [partialSumsMod]
  · have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
    let m := s % L.length
    have hm : m < L.length := Nat.mod_lt s hpos
    have hR : L.rotate s = L.drop m ++ L.take m := by
      rw [← List.rotate_mod, List.rotate_eq_drop_append_take (le_of_lt hm)]
    have hRlen : (L.rotate s).length = L.length := List.length_rotate L s
    have hdrop_sum : (L.drop m).sum = -(L.take m).sum := by
      have h1 : (L.take m).sum + (L.drop m).sum = 0 := by
        rw [← List.sum_append, List.take_append_drop, hsum]
      omega
    have hshift : ∀ p : ℕ, p < L.length →
        let q := if m ≤ p then p - m else p + (L.length - m)
        q < L.length ∧ ((L.rotate s).take (q + 1)).sum = (L.take (p + 1)).sum - (L.take m).sum := by
      intro p hp
      dsimp only
      split_ifs with hmp
      · refine ⟨by omega, ?_⟩
        rw [hR, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        have htake : L.take (p + 1) = L.take m ++ (L.drop m).take (p - m + 1) := by
          conv_lhs => rw [← List.take_append_drop m L]
          rw [List.take_append, List.take_of_length_le (by rw [List.length_take]; omega),
              List.length_take, Nat.min_eq_left (le_of_lt hm)]
          congr 2; omega
        have hsum_eq := congrArg List.sum htake
        rw [List.sum_append] at hsum_eq
        omega
      · refine ⟨by omega, ?_⟩
        rw [hR, List.take_append, List.take_of_length_le (by rw [List.length_drop]; omega),
            List.length_drop]
        have hsub : p + (L.length - m) + 1 - (L.length - m) = p + 1 := by omega
        rw [hsub, List.take_take, Nat.min_eq_left (by omega), List.sum_append, hdrop_sum]
        omega
    rw [partialSumsMod, List.nodup_iff_injective_getElem]
    rw [partialSumsMod, List.nodup_iff_injective_getElem] at hrot
    intro p₁ p₂ heq
    have hp₁ : p₁.val < L.length := by simpa using p₁.isLt
    have hp₂ : p₂.val < L.length := by simpa using p₂.isLt
    simp only [List.getElem_map, List.getElem_range] at heq
    have h1 := hshift p₁.val hp₁
    have h2 := hshift p₂.val hp₂
    set q₁ := if m ≤ p₁.val then p₁.val - m else p₁.val + (L.length - m)
    set q₂ := if m ≤ p₂.val then p₂.val - m else p₂.val + (L.length - m)
    have hqeq : ((partialSumsMod M (L.rotate s))[q₁]'(by simp [partialSumsMod, hRlen]; exact h1.1)) =
        ((partialSumsMod M (L.rotate s))[q₂]'(by simp [partialSumsMod, hRlen]; exact h2.1)) := by
      simp only [partialSumsMod, List.getElem_map, List.getElem_range, h1.2, h2.2, Int.cast_sub, heq]
    have hfin := hrot (a₁ := ⟨q₁, by simp [hRlen]; exact h1.1⟩) (a₂ := ⟨q₂, by simp [hRlen]; exact h2.1⟩) (by simpa [partialSumsMod] using hqeq)
    have hqv : q₁ = q₂ := congrArg Fin.val hfin
    apply Fin.ext
    dsimp only [q₁, q₂] at hqv
    split_ifs at hqv <;> omega

private def repMod (M : ℕ) (x : ℤ) : ℤ :=
  if 0 ≤ x then x else x + (M : ℤ)

private lemma repMod_eq_of_zmod_eq (M : ℕ) (x y : ℤ)
    (hx : -(M : ℤ) < x ∧ x < (M : ℤ)) (hy : -(M : ℤ) < y ∧ y < (M : ℤ))
    (heq : (x : ZMod M) = (y : ZMod M)) :
    repMod M x = repMod M y := by
  have hrx : (repMod M x : ZMod M) = (x : ZMod M) := by
    unfold repMod; split_ifs <;> simp
  have hry : (repMod M y : ZMod M) = (y : ZMod M) := by
    unfold repMod; split_ifs <;> simp
  have hzeq : (repMod M x : ZMod M) = (repMod M y : ZMod M) := by rw [hrx, hry, heq]
  have hdvd : (M : ℤ) ∣ (repMod M x - repMod M y) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (repMod M y) (repMod M x) M).mp hzeq.symm
    exact this
  have hbx : 0 ≤ repMod M x ∧ repMod M x < (M : ℤ) := by unfold repMod; split_ifs <;> omega
  have hby : 0 ≤ repMod M y ∧ repMod M y < (M : ℤ) := by unfold repMod; split_ifs <;> omega
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (M : ℤ) * q ≤ -(M : ℤ) := by nlinarith
      omega
    · have : (M : ℤ) ≤ (M : ℤ) * q := by nlinarith
      omega
  rw [hq0, mul_zero] at hq
  omega

private lemma nodup_partialSumsMod_of_repMod (M : ℕ) (L : List ℤ) (_hM : 0 < M)
    (hbnd : ∀ p : ℕ, p < L.length → -(M : ℤ) < (L.take (p + 1)).sum ∧ (L.take (p + 1)).sum < (M : ℤ))
    (hinj : ∀ p₁ : ℕ, p₁ < L.length → ∀ p₂ : ℕ, p₂ < L.length → p₁ < p₂ →
      repMod M (L.take (p₁ + 1)).sum = repMod M (L.take (p₂ + 1)).sum → False) :
    (partialSumsMod M L).Nodup := by
  rw [partialSumsMod, List.nodup_iff_injective_getElem]
  intro p₁ p₂ heq
  have hp₁ : p₁.val < L.length := by simpa using p₁.isLt
  have hp₂ : p₂.val < L.length := by simpa using p₂.isLt
  simp only [List.getElem_map, List.getElem_range] at heq
  have hrep := repMod_eq_of_zmod_eq M _ _ (hbnd p₁.val hp₁) (hbnd p₂.val hp₂) heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hinj p₁.val hp₁ p₂.val hp₂ h hrep
  · exact hinj p₂.val hp₂ p₁.val hp₁ h hrep.symm

/-- Given `f : Fin n → Option ℤ`, a starting offset `s < n`, and a list of distinct offsets
    `ds : List ℕ` (each `< n`), if `ds` is strictly increasing after shifting by `-s mod n`
    and `f i` is `some` iff `(i.val + n - s) % n` is in `ds.map (fun d => (d + n - s) % n)`...
    Even simpler: for any `s < n`, `((List.finRange n).rotate s).filterMap f` equals
    `(List.range n).filterMap (fun j => f ⟨(s + j) % n, _⟩)`! -/
private lemma filterMap_finRange_rotate (n s : ℕ) (hn : 0 < n) (_hs : s < n) (f : Fin n → Option ℤ) :
    ((List.finRange n).rotate s).filterMap f =
      (List.range n).filterMap fun j => f ⟨(s + j) % n, Nat.mod_lt _ hn⟩ := by
  have hrot : (List.finRange n).rotate s =
      (List.range n).map fun j => (⟨(s + j) % n, Nat.mod_lt _ hn⟩ : Fin n) := by
    refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
    have hidx : idx < n := by simpa using h2
    simp only [List.getElem_rotate, List.getElem_map, List.getElem_range, List.getElem_finRange, List.length_finRange]
    apply Fin.ext; simp only [Fin.val_cast]; congr 1; omega
  rw [hrot, List.filterMap_map]
  rfl

/-- Modular arithmetic helpers for symbolic modulus `n`. -/
private lemma mod_lt_two_mul {a n : ℕ} (ha : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma mod_eq_of_add_mod_eq {a b c n : ℕ} (h : (a + c) % n = (b + c) % n) : a % n = b % n := by
  have h1 : (a : ZMod n) + (c : ZMod n) = (b : ZMod n) + (c : ZMod n) := by
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
    exact h
  exact (ZMod.natCast_eq_natCast_iff a b n).mp (add_right_cancel h1)

private lemma mod_diag_row {n c d : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ n) (hd : d < n) :
    ((((c - 1 + d) % n) + 1) + n - c) % n = d := by
  rw [mod_lt_two_mul (a := c - 1 + d) (by omega)]; split_ifs
  · rw [show c - 1 + d + 1 + n - c = n + d by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hd]
  · rw [show c - 1 + d - n + 1 + n - c = d by omega, Nat.mod_eq_of_lt hd]

private lemma mod_diag_col {n r d : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) (hd : d < n) :
    (r + n - (((r - 1 + n - d) % n) + 1)) % n = d := by
  rw [mod_lt_two_mul (a := r - 1 + n - d) (by omega)]; split_ifs
  · rw [show r + n - (r - 1 + n - d + 1) = d by omega, Nat.mod_eq_of_lt hd]
  · rw [show r + n - (r - 1 + n - d - n + 1) = n + d by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hd]

private lemma mod_diag_zero {n r : ℕ} : (r + n - r) % n = 0 := by
  rw [Nat.add_sub_cancel_left, Nat.mod_self]

private lemma mod_diag_pred {n r : ℕ} (_hr1 : 1 ≤ r) (hr2 : r ≤ n) (hn : 2 ≤ n) :
    (r + n - ((r % n) + 1)) % n = n - 1 := by
  by_cases h : r = n
  · rw [h, Nat.mod_self, show n + n - (0 + 1) = n + (n - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (a := r) (by omega), show r + n - (r + 1) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]

private lemma mod_diag_pred2 {n r : ℕ} (_hr1 : 1 ≤ r) (hr2 : r ≤ n) (hn : 3 ≤ n) :
    (r + n - (((r + 1) % n) + 1)) % n = n - 2 := by
  rw [mod_lt_two_mul (a := r + 1) (by omega)]; split_ifs
  · rw [show r + n - (r + 1 + 1) = n - 2 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [show r + n - (r + 1 - n + 1) = n + (n - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma mod_col_shift {n c s j : ℕ} (hc : c < n) (hn : 0 < n) :
    ((((c + s) % n + j) % n + 1) + n - (c + 1)) % n = (j + s) % n := by
  rw [Nat.mod_add_mod]
  have hlt : (c + s + j) % n < n := Nat.mod_lt _ hn
  rw [show (((c + s + j) % n + 1) + n - (c + 1)) = (c + s + j) % n + (n - c) by omega,
      Nat.mod_add_mod, show c + s + j + (n - c) = n + (j + s) by omega, Nat.add_mod_left]

private lemma mod_row_shift {n r s j : ℕ} (_hr : r < n) (hsj : s + j ≤ 2 * n) (hn : 0 < n) :
    ((r + 1) + n - ((((r + s) % n + j) % n) + 1)) % n = (2 * n - s - j) % n := by
  rw [Nat.mod_add_mod]
  set q := (r + s + j) % n
  have hq : q < n := Nat.mod_lt _ hn
  rw [show (r + 1) + n - (q + 1) = r + n - q by omega]
  apply mod_eq_of_add_mod_eq (c := s + j)
  have hdiv : n * ((r + s + j) / n) + q = r + s + j := Nat.div_add_mod (r + s + j) n
  have hmul : n * ((r + s + j) / n + 1) = n * ((r + s + j) / n) + n := Nat.mul_succ _ _
  rw [show r + n - q + (s + j) = n * ((r + s + j) / n + 1) by omega, Nat.mul_mod_right,
      show 2 * n - s - j + (s + j) = n * 2 by omega, Nat.mul_mod_right]

private lemma pairwise_append_lt {A B : List ℕ} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) : (A ++ B).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨hA, hB, hAB⟩

/-- If `ds` is a strictly increasing list of natural numbers `< n` and `g : ℕ → Option ℤ` is
    `some (val j)` for `j ∈ ds` and `none` for `j ∉ ds` (`j < n`), then
    `(List.range n).filterMap g = ds.map val`. -/
private lemma filterMap_range_eq_of_sorted (n : ℕ) (ds : List ℕ)
    (hsorted : ds.Pairwise (· < ·)) (hlt : ∀ d ∈ ds, d < n)
    (g : ℕ → Option ℤ) (val : ℕ → ℤ)
    (hmem : ∀ j < n, g j = if j ∈ ds then some (val j) else none) :
    (List.range n).filterMap g = ds.map val := by
  have haux : ∀ m ≤ n, (List.range m).filterMap g = (ds.filter (· < m)).map val := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.filterMap_append, ih (by omega), List.filterMap_cons,
          List.filterMap_nil, hmem m (by omega)]
      have hflt : ds.filter (· < m + 1) =
          ds.filter (· < m) ++ if m ∈ ds then [m] else [] := by
        clear ih hmem hlt hm
        induction ds with
        | nil => simp
        | cons a tl iht =>
          rcases List.pairwise_cons.mp hsorted with ⟨ha, htl⟩
          by_cases ham : a < m
          · have hne : m ≠ a := by omega
            have ham1 : a < m + 1 := by omega
            simp only [List.filter_cons, decide_eq_true ham, decide_eq_true ham1, ↓reduceIte,
              List.mem_cons, hne, false_or, List.cons_append]
            exact congrArg (a :: ·) (iht htl)
          · by_cases haeq : a = m
            · subst haeq
              have hnotlt : ¬ a < a := lt_irrefl a
              have hlt1 : a < a + 1 := Nat.lt_succ_self a
              have htl0 : tl.filter (· < a) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
                have := ha x hx; simp; omega
              have htl1 : tl.filter (· < a + 1) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
                have := ha x hx; simp; omega
              rw [List.filter_cons, decide_eq_true hlt1, if_pos rfl, htl1,
                  List.filter_cons, decide_eq_false hnotlt, if_neg Bool.false_ne_true, htl0,
                  if_pos (List.mem_cons_self ..), List.nil_append]
            · have hgt : m + 1 ≤ a := by omega
              have h0 : (a :: tl).filter (· < m) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hxt
                · simp; omega
                · have := ha x hxt; simp; omega
              have h1 : (a :: tl).filter (· < m + 1) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hxt
                · simp; omega
                · have := ha x hxt; simp; omega
              have hnotmem : m ∉ a :: tl := fun h => by
                rcases List.mem_cons.mp h with rfl | hxt
                · omega
                · have := ha m hxt; omega
              rw [h0, h1, if_neg hnotmem, List.nil_append]
      rw [hflt, List.map_append]
      split_ifs <;> simp
  have hall : ds.filter (· < n) = ds := List.filter_eq_self.mpr fun d hd => decide_eq_true (hlt d hd)
  rw [haux n le_rfl, hall]

private lemma sum_getD_eq_sum_filterMap (n : ℕ) (f : Fin n → Option ℤ) :
    (∑ i : Fin n, (f i).getD 0) = ((List.finRange n).filterMap f).sum := by
  have h1 : (∑ i : Fin n, (f i).getD 0) = ((List.finRange n).map fun i => (f i).getD 0).sum :=
    Fin.sum_univ_def _
  rw [h1]
  have hgen : ∀ L : List (Fin n), (L.map fun i => (f i).getD 0).sum = (L.filterMap f).sum := by
    intro L; induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
      cases f a <;> simp [ih]
  exact hgen (List.finRange n)

private lemma sum_rotate_eq (L : List ℤ) (s : ℕ) : (L.rotate s).sum = L.sum := by
  exact (List.rotate_perm L s).sum_eq

private lemma card_isSome_eq_length_filterMap (n : ℕ) (f : Fin n → Option ℤ) :
    (Finset.univ.filter fun i : Fin n => (f i).isSome).card = ((List.finRange n).filterMap f).length := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_def]
  have hgen : ∀ L : List (Fin n),
      (L.map fun i => if (f i).isSome = true then 1 else 0).sum = (L.filterMap f).length := by
    intro L; induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
      cases f a <;> simp [ih, Nat.add_comm]
  exact hgen (List.finRange n)

/-- Pigeonhole uniqueness: if every row has `k` filled cells, every filled entry `x` has
    `1 ≤ |x| ≤ n * k`, and every `m ∈ {1, ..., n * k}` occurs as `|x|` in some filled cell,
    then every such `m` occurs in a UNIQUE filled cell! -/
private lemma support_unique_of_surj (n k : ℕ) (H : Fin n → Fin n → Option ℤ)
    (hrow : ∀ r : Fin n, (Finset.univ.filter fun c : Fin n => (H r c).isSome).card = k)
    (hbnd : ∀ r c : Fin n, ∀ x : ℤ, H r c = some x → 1 ≤ x.natAbs ∧ x.natAbs ≤ n * k)
    (hsurj : ∀ m : ℕ, 1 ≤ m → m ≤ n * k → ∃ p : Fin n × Fin n, ∃ x : ℤ, H p.1 p.2 = some x ∧ x.natAbs = m) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n * k → ∃! p : Fin n × Fin n, ∃ x : ℤ, H p.1 p.2 = some x ∧ x.natAbs = m := by
  let Filled : Finset (Fin n × Fin n) := Finset.univ.filter fun p => (H p.1 p.2).isSome
  have hFcard : Filled.card = n * k := by
    have h1 : Filled = (Finset.univ.sigma (fun r : Fin n => Finset.univ.filter fun c : Fin n => (H r c).isSome)).map
        ⟨fun x => (x.1, x.2), fun a b h => by
          cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩ := by
      ext ⟨r, c⟩
      simp only [Filled, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, Sigma.exists]
      exact ⟨fun h => ⟨r, c, h, rfl⟩, by rintro ⟨a, b, h, heq⟩; cases heq; exact h⟩
    rw [h1, Finset.card_map, Finset.card_sigma]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let g : Filled → Fin (n * k) := fun p =>
    ⟨((H p.val.1 p.val.2).getD 0).natAbs - 1, by
      have his : (H p.val.1 p.val.2).isSome = true := (Finset.mem_filter.mp p.prop).2
      cases hopt : H p.val.1 p.val.2 with
      | none => rw [hopt] at his; cases his
      | some x =>
        have := hbnd p.val.1 p.val.2 x hopt
        simp only [Option.getD_some]; omega⟩
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨p, x, hx, habs⟩ := hsurj (y.val + 1) (by omega) (by omega)
    have hp : p ∈ Filled := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx]; rfl⟩
    refine ⟨⟨p, hp⟩, Fin.ext ?_⟩
    dsimp only [g]
    rw [hx, Option.getD_some, habs]; omega
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, by rw [Fintype.card_coe, hFcard, Fintype.card_fin]⟩
  intro m hm1 hm2
  obtain ⟨p, x, hx, habs⟩ := hsurj m hm1 hm2
  refine ⟨p, ⟨x, hx, habs⟩, ?_⟩
  rintro q ⟨y, hy, hyabs⟩
  have hp : p ∈ Filled := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx]; rfl⟩
  have hq : q ∈ Filled := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy]; rfl⟩
  have hgeq : g ⟨q, hq⟩ = g ⟨p, hp⟩ := by
    apply Fin.ext; dsimp only [g]
    rw [hy, hx, Option.getD_some, Option.getD_some, hyabs, habs]
  exact congrArg Subtype.val (hg_bij.1 hgeq)

/-! ### Part 2: Construction for `n ≡ 3 (mod 4)` and `k ≡ 1 (mod 4)` -/

/-- Base `H(n; 5)` array for `n ≡ 3 (mod 4)`, `n ≥ 15`, using 1-indexed `(r, c) ∈ {1..n}²`. -/
private def H3Base (n r c : ℕ) : Option ℤ :=
  let h := (n + 1) / 2
  let q := (n - 3) / 4
  let d := (r + n - c) % n
  if d = 0 then
    some <|
      if r = 1 then (n : ℤ) - 1
      else if r = 2 then -(n : ℤ) + 2
      else if r ≤ h - 1 then -(n : ℤ) + (r : ℤ)
      else if r = h then -(n : ℤ)
      else if r ≤ n - 2 then (n : ℤ) - (r : ℤ)
      else if r = n - 1 then -(h : ℤ) + 1
      else 1
  else if d = n - 1 then
    some <|
      if r = 1 then 5 * (n : ℤ) - 2
      else if r = n - 1 then 5 * (n : ℤ)
      else if r = n then 3 * (n : ℤ) + 2
      else if r ≤ h - 1 then
        if r % 2 = 0 then 4 * (n : ℤ) - (((r - 2) / 2 : ℕ) : ℤ)
        else 5 * (n : ℤ) - 3 - (((r - 3) / 2 : ℕ) : ℤ)
      else if r = h then 4 * (n : ℤ) + (q : ℤ) + 1
      else
        if (r - h) % 2 = 0 then 4 * (n : ℤ) + (q : ℤ) + 1 + (((r - h) / 2 : ℕ) : ℤ)
        else 3 * (n : ℤ) + (q : ℤ) + 4 + (((r - h - 1) / 2 : ℕ) : ℤ)
  else if d = 1 then
    some <|
      if r = 1 then -5 * (n : ℤ) + 1
      else if r = 2 then -3 * (n : ℤ) - 3
      else if r = n then -3 * (n : ℤ) - 1
      else if r ≤ h then
        if r % 2 = 1 then -(4 * (n : ℤ) + 1) - (((r - 3) / 2 : ℕ) : ℤ)
        else -(3 * (n : ℤ) + 4) - (((r - 4) / 2 : ℕ) : ℤ)
      else
        if (r - h) % 2 = 1 then -(4 * (n : ℤ) - (q : ℤ)) + (((r - h - 1) / 2 : ℕ) : ℤ)
        else -(5 * (n : ℤ) - (q : ℤ) - 3) + (((r - h - 2) / 2 : ℕ) : ℤ)
  else if d = h - 1 then
    some <|
      if r = h then -2 * (n : ℤ) + 1
      else if r = n then -2 * (n : ℤ)
      else if r ≤ h - 1 then -3 * (n : ℤ) + 2 * ((r - 1 : ℕ) : ℤ)
      else -((n : ℤ) + 2) - 2 * ((r - h - 1 : ℕ) : ℤ)
  else if d = h then
    some <|
      if r = 1 then 2 * (n : ℤ) + 2
      else if r = h then 2 * (n : ℤ) + 1
      else if r ≤ h - 1 then 3 * (n : ℤ) - 1 - 2 * ((r - 2 : ℕ) : ℤ)
      else (n : ℤ) + 1 + 2 * ((r - h - 1 : ℕ) : ℤ)
  else none

/-- Full `H(n; k)` array for `n ≡ 3 (mod 4)`, `k ≡ 1 (mod 4)`, `13 ≤ k < n`, 1-indexed `(r, c)`. -/
private def H3Raw (n k r c : ℕ) : Option ℤ :=
  let h := (n + 1) / 2
  let t := (k - 5) / 4
  let d := (r + n - c) % n
  match H3Base n r c with
  | some v => some v
  | none =>
    if 2 ≤ d ∧ d ≤ 2 * t + 1 then
      if d % 2 = 0 then
        let i := d / 2
        some ((n : ℤ) + 4 * (n : ℤ) * (i : ℤ) + 1 + 2 * ((c - 1 : ℕ) : ℤ))
      else
        let i := (d - 1) / 2
        some (-3 * (n : ℤ) - 4 * (n : ℤ) * (i : ℤ) - 1 - 2 * ((c - 1 : ℕ) : ℤ))
    else if h + 1 ≤ d ∧ d ≤ h + 2 * t then
      let j := (c + n - h - 1) % n
      if (d - h) % 2 = 1 then
        let i := (d - h + 1) / 2
        some (-(n : ℤ) - 4 * (n : ℤ) * (i : ℤ) - 2 - 2 * (j : ℤ))
      else
        let i := (d - h) / 2
        some (3 * (n : ℤ) + 4 * (n : ℤ) * (i : ℤ) + 2 + 2 * (j : ℤ))
    else none

private def H3 (n k : ℕ) (r c : Fin n) : Option ℤ :=
  H3Raw n k (r.val + 1) (c.val + 1)

/-! ### Part 2A: General Pair-FlatMap Partial Sum Lemmas -/

private lemma flatMap_pair_length (t : ℕ) (f g : ℕ → ℤ) :
    ((List.range t).flatMap fun i => [f i, g i]).length = 2 * t := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega

private lemma flatMap_pair_getElem (m : ℕ) (f g : ℕ → ℤ) (j : ℕ)
    (hj : j < ((List.range m).flatMap fun i => [f i, g i]).length) :
    ((List.range m).flatMap fun i => [f i, g i])[j]'hj = if j % 2 = 0 then f (j / 2) else g (j / 2) := by
  have hj2 : j < 2 * m := by rwa [flatMap_pair_length] at hj
  have hopt : ((List.range m).flatMap fun i => [f i, g i])[j]? =
      if j < 2 * m then some (if j % 2 = 0 then f (j / 2) else g (j / 2)) else none := by
    clear hj hj2
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.flatMap_append]
      by_cases hlt : j < 2 * m
      · rw [List.getElem?_append_left (by rw [flatMap_pair_length]; exact hlt), ihm, if_pos hlt, if_pos (show j < 2 * (m + 1) by omega)]
      · rw [List.getElem?_append_right (by rw [flatMap_pair_length]; omega), flatMap_pair_length]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases h1 : j = 2 * m
        · subst h1; simp
        · by_cases h2 : j = 2 * m + 1
          · subst h2; simp [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 < 2 * (m + 1) by omega]
          · rw [List.getElem?_eq_none (by simp; omega), if_neg (by omega)]
  rw [List.getElem?_eq_getElem hj, if_pos hj2] at hopt
  exact Option.some.inj hopt

private lemma flatMap_pair_sum (t : ℕ) (f g : ℕ → ℤ) :
    ((List.range t).flatMap fun i => [f i, g i]).sum = ∑ i ∈ Finset.range t, (f i + g i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma flatMap_pair_take_sum (t : ℕ) (f g : ℕ → ℤ) (p : ℕ) (hp : p < 2 * t) :
    (((List.range t).flatMap fun i => [f i, g i]).take (p + 1)).sum =
      (∑ i ∈ Finset.range (p / 2), (f i + g i)) +
        if p % 2 = 0 then f (p / 2) else f (p / 2) + g (p / 2) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hlt : p < 2 * t
    · rw [List.take_append_of_le_length (by rw [flatMap_pair_length]; omega)]
      exact ih hlt
    · have hp_div : p / 2 = t := by omega
      rw [List.take_append, List.take_of_length_le (by rw [flatMap_pair_length]; omega),
          List.sum_append, flatMap_pair_sum, flatMap_pair_length, hp_div]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hev : p % 2 = 0
      · have h1 : p + 1 - 2 * t = 1 := by omega
        rw [h1, if_pos hev]; simp
      · have h2 : p + 1 - 2 * t = 2 := by omega
        rw [h2, if_neg hev]; simp

private lemma sum_range_const_add_point (m : ℕ) (C Δ : ℤ) (i₀ : ℕ) :
    (∑ i ∈ Finset.range m, (C + if i = i₀ then Δ else 0)) =
      (m : ℤ) * C + if i₀ < m then Δ else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    by_cases h1 : m = i₀
    · subst h1; simp only [↓reduceIte, lt_irrefl, Nat.lt_succ_self]; ring
    · have h2 : (i₀ < m + 1) ↔ (i₀ < m) := by omega
      simp only [if_neg h1, h2]; split_ifs <;> ring

/-! ### Part 2B: Exact Entry & Partial-Sum Lemmas for `H3` (`n ≡ 3 mod 4`) -/

private lemma H3Base_isSome_iff (n r c : ℕ) (_hn : 15 ≤ n) (_hn4 : n % 4 = 3)
    (_hr : 1 ≤ r ∧ r ≤ n) (_hc : 1 ≤ c ∧ c ≤ n) :
    (H3Base n r c).isSome ↔
      let d := (r + n - c) % n
      let h := (n + 1) / 2
      d = 0 ∨ d = n - 1 ∨ d = 1 ∨ d = h - 1 ∨ d = h := by
  unfold H3Base
  dsimp only
  by_cases h0 : (r + n - c) % n = 0
  · simp [h0]
  · rw [if_neg h0]
    by_cases h1 : (r + n - c) % n = n - 1
    · simp [h1]
    · rw [if_neg h1]
      by_cases h2 : (r + n - c) % n = 1
      · simp [h2]
      · rw [if_neg h2]
        by_cases h3 : (r + n - c) % n = (n + 1) / 2 - 1
        · simp [h3]
        · rw [if_neg h3]
          by_cases h4 : (r + n - c) % n = (n + 1) / 2
          · simp [h4]
          · simp [h0, h1, h2, h3, h4]

private lemma H3Raw_isSome_iff (n k r c : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) (hc : 1 ≤ c ∧ c ≤ n) :
    (H3Raw n k r c).isSome ↔
      let d := (r + n - c) % n
      let h := (n + 1) / 2
      let t := (k - 5) / 4
      d = 0 ∨ d = n - 1 ∨ d = 1 ∨ d = h - 1 ∨ d = h ∨
      (2 ≤ d ∧ d ≤ 2 * t + 1) ∨ (h + 1 ≤ d ∧ d ≤ h + 2 * t) := by
  unfold H3Raw
  dsimp only
  cases hB : H3Base n r c with
  | some v =>
    have hb := (H3Base_isSome_iff n r c (by omega) hn4 hr hc).mp (by rw [hB]; rfl)
    simp only [Option.isSome_some, true_iff]
    tauto
  | none =>
    have hnb : ¬ ((r + n - c) % n = 0 ∨ (r + n - c) % n = n - 1 ∨ (r + n - c) % n = 1 ∨
        (r + n - c) % n = (n + 1) / 2 - 1 ∨ (r + n - c) % n = (n + 1) / 2) := by
      intro h; have := (H3Base_isSome_iff n r c (by omega) hn4 hr hc).mpr h; rw [hB] at this; cases this
    split_ifs <;> simp_all

/-- The `k` filled diagonal offsets in column order starting from `d = 2`:
    `[2, 3, ..., 2t+1, h-1, h, h+1, ..., h+2t, n-1, 0, 1]` shifted by `-2 mod n`!
    Specifically `j ∈ [0, n)` corresponds to `d = (j + 2) % n`, so the sorted `j`-values are
    `[0..2t-1] ++ [h-3, h-2] ++ [h-1..h+2t-2] ++ [n-3, n-2, n-1]`! -/
private def H3ColJs (n k : ℕ) : List ℕ :=
  let h := (n + 1) / 2
  let t := (k - 5) / 4
  List.range (2 * t) ++ [h - 3, h - 2] ++ (List.range (2 * t)).map (· + (h - 1)) ++ [n - 3, n - 2, n - 1]

private lemma H3ColJs_sorted (n k : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n) :
    (H3ColJs n k).Pairwise (· < ·) ∧ ∀ j ∈ H3ColJs n k, j < n := by
  unfold H3ColJs
  dsimp only
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hbounds : 2 * t < h - 3 ∧ h - 1 + 2 * t ≤ n - 3 ∧ 2 ≤ t := by omega
  constructor
  · apply pairwise_append_lt
    · apply pairwise_append_lt
      · apply pairwise_append_lt
        · exact List.pairwise_lt_range
        · simp; omega
        · intro a ha b hb; simp only [List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases hb with rfl | rfl <;> omega
      · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab => by omega)
      · intro a ha b hb; simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases hb with ⟨y, hy, rfl⟩
        rcases ha with ha | rfl | rfl <;> omega
    · simp; omega
    · intro a ha b hb; simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with (ha | rfl | rfl) | ⟨y, hy, rfl⟩ <;> rcases hb with rfl | rfl | rfl <;> omega
  · intro j hj
    simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (((hj | rfl | rfl) | ⟨y, hy, rfl⟩) | rfl | rfl | rfl) <;> omega

private lemma H3ColJs_length (n k : ℕ) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) :
    (H3ColJs n k).length = k := by
  unfold H3ColJs; simp; omega

private lemma H3ColJs_mem_iff (n k j : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hj : j < n) :
    j ∈ H3ColJs n k ↔
      let d := (j + 2) % n
      let h := (n + 1) / 2
      let t := (k - 5) / 4
      d = 0 ∨ d = n - 1 ∨ d = 1 ∨ d = h - 1 ∨ d = h ∨
      (2 ≤ d ∧ d ≤ 2 * t + 1) ∨ (h + 1 ≤ d ∧ d ≤ h + 2 * t) := by
  unfold H3ColJs
  dsimp only
  have hmod : (j + 2) % n = if j + 2 < n then j + 2 else j + 2 - n := mod_lt_two_mul (by omega)
  rw [hmod]
  simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((h1 | rfl | rfl) | ⟨y, hy, rfl⟩) | rfl | rfl | rfl)
    · rw [if_pos (by omega)]; right; right; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; right; right; right; omega
    · rw [if_pos (by omega)]; right; left; omega
    · rw [if_neg (by omega)]; left; omega
    · rw [if_neg (by omega)]; right; right; left; omega
  · intro hd
    by_cases hlt : j + 2 < n
    · simp only [if_pos hlt] at hd
      rcases hd with h1 | h1 | h1 | h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · right; left; omega
      · omega
      · left; left; right; left; omega
      · left; left; right; right; omega
      · left; left; left; omega
      · left; right; exact ⟨j - ((n + 1) / 2 - 1), by omega, by omega⟩
    · simp only [if_neg hlt] at hd
      rcases hd with h1 | h1 | h1 | h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; left; omega
      · omega
      · right; right; right; omega
      · omega
      · omega
      · omega
      · omega

private def H3ColBase2 (n c : ℕ) : ℤ × ℤ :=
  let h := (n + 1) / 2
  if c = 1 then (-2 * (n : ℤ) + 1, (n : ℤ) + 1)
  else if c ≤ h - 1 then (-(n : ℤ) - 2 * (c : ℤ) + 2, (n : ℤ) + 2 * (c : ℤ) - 1)
  else if c = h then (-2 * (n : ℤ), 2 * (n : ℤ) + 2)
  else if c ≤ n - 1 then (-4 * (n : ℤ) + 2 * (c : ℤ) - 3, 4 * (n : ℤ) - 2 * (c : ℤ) + 2)
  else (-2 * (n : ℤ) - 3, 2 * (n : ℤ) + 1)

private def H3ColBase3 (n c : ℕ) : ℤ × ℤ × ℤ :=
  let h := (n + 1) / 2
  let q := (n - 3) / 4
  if c = 1 then (3 * (n : ℤ) + 2, (n : ℤ) - 1, -3 * (n : ℤ) - 3)
  else if c = 2 then (5 * (n : ℤ) - 2, -(n : ℤ) + 2, -4 * (n : ℤ) - 1)
  else if c ≤ h - 1 then
    if c % 2 = 1 then
      (4 * (n : ℤ) - (((c - 1) / 2 : ℕ) : ℤ) + 1, -(n : ℤ) + (c : ℤ), -3 * (n : ℤ) - (((c - 1) / 2 : ℕ) : ℤ) - 3)
    else
      (5 * (n : ℤ) - (((c / 2 : ℕ) : ℤ)) - 1, -(n : ℤ) + (c : ℤ), -4 * (n : ℤ) - (((c / 2 : ℕ) : ℤ)))
  else if c = h then
    (5 * (n : ℤ) - (q : ℤ) - 2, -(n : ℤ), -(4 * (n : ℤ) - (q : ℤ)))
  else if c ≤ n - 2 then
    if c % 2 = 1 then
      (4 * (n : ℤ) + (((c - 1) / 2 : ℕ) : ℤ), (n : ℤ) - (c : ℤ), -5 * (n : ℤ) + (((c - 1) / 2 : ℕ) : ℤ) + 2)
    else
      (3 * (n : ℤ) + (((c / 2 : ℕ) : ℤ)) + 2, (n : ℤ) - (c : ℤ), -4 * (n : ℤ) + (((c / 2 : ℕ) : ℤ)) - 1)
  else if c = n - 1 then
    (3 * (n : ℤ) + (q : ℤ) + 3 + (q : ℤ), -(h : ℤ) + 1, -3 * (n : ℤ) - 1)
  else
    (5 * (n : ℤ), 1, -5 * (n : ℤ) + 1)

private def H3ColList (n k c : ℕ) : List ℤ :=
  let h := (n + 1) / 2
  let t := (k - 5) / 4
  let jc := (c + n - h - 1) % n
  let a1 := (List.range t).flatMap fun i =>
    [(n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 1 + 2 * ((c - 1 : ℕ) : ℤ),
     -3 * (n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 1 - 2 * ((c - 1 : ℕ) : ℤ)]
  let b12 := H3ColBase2 n c
  let a2 := (List.range t).flatMap fun i =>
    [-(n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 2 - 2 * (jc : ℤ),
     3 * (n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 2 + 2 * (jc : ℤ)]
  let b345 := H3ColBase3 n c
  a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2]

private lemma H3Base_col2_eq (n c : ℕ) (hn : 15 ≤ n) (hn4 : n % 4 = 3) (hc : 1 ≤ c ∧ c ≤ n) :
    let h := (n + 1) / 2
    H3Base n (((c - 1 + (h - 1)) % n) + 1) c = some (H3ColBase2 n c).1 ∧
    H3Base n (((c - 1 + h) % n) + 1) c = some (H3ColBase2 n c).2 := by
  dsimp only
  set h := (n + 1) / 2
  have hr1 : ((c - 1 + (h - 1)) % n) + 1 = if c ≤ h then c + h - 1 else c - h := by
    split_ifs with hle
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hr2 : ((c - 1 + h) % n) + 1 = if c ≤ h - 1 then c + h else c - h + 1 := by
    split_ifs with hle
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hd1 : ((((c - 1 + (h - 1)) % n) + 1) + n - c) % n = h - 1 :=
    mod_diag_row hc.1 hc.2 (by omega)
  have hd2 : ((((c - 1 + h) % n) + 1) + n - c) % n = h :=
    mod_diag_row hc.1 hc.2 (by omega)
  constructor
  · unfold H3Base H3ColBase2; dsimp only; rw [hd1]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    congr 1; rw [hr1]
    split_ifs <;> omega
  · unfold H3Base H3ColBase2; dsimp only; rw [hd2]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    congr 1; rw [hr2]
    split_ifs <;> omega

private lemma H3Base_col3_eq1_lo (n c : ℕ) (hn : 15 ≤ n) (hn4 : n % 4 = 3)
    (hc : 1 ≤ c ∧ c ≤ (n + 1) / 2) :
    H3Base n (((c - 1 + (n - 1)) % n) + 1) c = some (H3ColBase3 n c).1 := by
  have hr1 : ((c - 1 + (n - 1)) % n) + 1 = if c = 1 then n else c - 1 := by
    split_ifs with hc1
    · subst hc1; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hd1 : ((((c - 1 + (n - 1)) % n) + 1) + n - c) % n = n - 1 :=
    mod_diag_row hc.1 (by omega) (by omega)
  have hhd1 : ¬ (n - 1 = 0) := by omega
  unfold H3ColBase3; dsimp only
  split_ifs
  all_goals first | omega | (
    dsimp only
    unfold H3Base; dsimp only; rw [hd1, if_neg hhd1, if_pos rfl]; congr 1
    rw [hr1]
    first | (rw [if_pos (show c = 1 by omega)]) | (rw [if_neg (show c ≠ 1 by omega)])
    split_ifs; all_goals omega)

private lemma H3Base_col3_eq1_hi (n c : ℕ) (hn : 15 ≤ n) (hn4 : n % 4 = 3)
    (hc : (n + 1) / 2 < c ∧ c ≤ n) :
    H3Base n (((c - 1 + (n - 1)) % n) + 1) c = some (H3ColBase3 n c).1 := by
  have hr1 : ((c - 1 + (n - 1)) % n) + 1 = c - 1 := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hd1 : ((((c - 1 + (n - 1)) % n) + 1) + n - c) % n = n - 1 :=
    mod_diag_row (by omega) hc.2 (by omega)
  have hhd1 : ¬ (n - 1 = 0) := by omega
  unfold H3ColBase3; dsimp only
  rw [if_neg (show c ≠ 1 by omega), if_neg (show c ≠ 2 by omega),
      if_neg (show ¬ (c ≤ (n + 1) / 2 - 1) by omega), if_neg (show c ≠ (n + 1) / 2 by omega)]
  by_cases hle : c ≤ n - 2
  · rw [if_pos hle]
    by_cases hodd : c % 2 = 1
    · rw [if_pos hodd]; dsimp only
      unfold H3Base; dsimp only; rw [hd1, if_neg hhd1, if_pos rfl]; congr 1
      rw [hr1]
      rw [if_neg (show c - 1 ≠ 1 by omega), if_neg (show c - 1 ≠ n - 1 by omega),
          if_neg (show c - 1 ≠ n by omega), if_neg (show ¬ (c - 1 ≤ (n + 1) / 2 - 1) by omega)]
      split_ifs; all_goals omega
    · rw [if_neg hodd]; dsimp only
      unfold H3Base; dsimp only; rw [hd1, if_neg hhd1, if_pos rfl]; congr 1
      rw [hr1]
      rw [if_neg (show c - 1 ≠ 1 by omega), if_neg (show c - 1 ≠ n - 1 by omega),
          if_neg (show c - 1 ≠ n by omega), if_neg (show ¬ (c - 1 ≤ (n + 1) / 2 - 1) by omega)]
      split_ifs; all_goals omega
  · rw [if_neg hle]
    by_cases hn1 : c = n - 1
    · rw [if_pos hn1]; dsimp only
      unfold H3Base; dsimp only; rw [hd1, if_neg hhd1, if_pos rfl]; congr 1
      rw [hr1]
      rw [if_neg (show c - 1 ≠ 1 by omega), if_neg (show c - 1 ≠ n - 1 by omega),
          if_neg (show c - 1 ≠ n by omega), if_neg (show ¬ (c - 1 ≤ (n + 1) / 2 - 1) by omega)]
      split_ifs; all_goals omega
    · rw [if_neg hn1]; dsimp only
      unfold H3Base; dsimp only; rw [hd1, if_neg hhd1, if_pos rfl]; congr 1
      rw [hr1]
      rw [if_neg (show c - 1 ≠ 1 by omega), if_pos (show c - 1 = n - 1 by omega)]

private lemma H3Base_col3_eq1 (n c : ℕ) (hn : 15 ≤ n) (hn4 : n % 4 = 3) (hc : 1 ≤ c ∧ c ≤ n) :
    H3Base n (((c - 1 + (n - 1)) % n) + 1) c = some (H3ColBase3 n c).1 := by
  by_cases hle : c ≤ (n + 1) / 2
  · exact H3Base_col3_eq1_lo n c hn hn4 ⟨hc.1, hle⟩
  · exact H3Base_col3_eq1_hi n c hn hn4 ⟨by omega, hc.2⟩

private lemma H3Base_col3_eq2 (n c : ℕ) (_hn : 15 ≤ n) (_hn4 : n % 4 = 3) (_hc : 1 ≤ c ∧ c ≤ n) :
    H3Base n c c = some (H3ColBase3 n c).2.1 := by
  have hd2 : (c + n - c) % n = 0 := mod_diag_zero
  unfold H3ColBase3; dsimp only
  split_ifs
  all_goals (
    dsimp only
    unfold H3Base; dsimp only; rw [hd2, if_pos rfl]; congr 1
    split_ifs; all_goals omega)

private lemma H3Base_col3_eq3 (n c : ℕ) (hn : 15 ≤ n) (hn4 : n % 4 = 3) (hc : 1 ≤ c ∧ c ≤ n) :
    H3Base n ((c % n) + 1) c = some (H3ColBase3 n c).2.2 := by
  have hr3 : (c % n) + 1 = if c = n then 1 else c + 1 := by
    split_ifs with hcn
    · subst hcn; simp
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hd3 : (((c % n) + 1) + n - c) % n = 1 := by
    have hc' : c % n = (c - 1 + 1) % n := by congr 1; omega
    rw [hc']; exact mod_diag_row hc.1 hc.2 (by omega)
  have hhd3a : ¬ (1 = 0) := by omega
  have hhd3b : ¬ (1 = n - 1) := by omega
  unfold H3ColBase3; dsimp only
  split_ifs
  all_goals (
    dsimp only
    unfold H3Base; dsimp only; rw [hd3, if_neg hhd3a, if_neg hhd3b, if_pos rfl]; congr 1
    rw [hr3]
    first | (rw [if_pos (show c = n by omega)]) | (rw [if_neg (show c ≠ n by omega)])
    split_ifs <;> omega)

private lemma H3Base_col3_eq (n c : ℕ) (hn : 15 ≤ n) (hn4 : n % 4 = 3) (hc : 1 ≤ c ∧ c ≤ n) :
    H3Base n (((c - 1 + (n - 1)) % n) + 1) c = some (H3ColBase3 n c).1 ∧
    H3Base n c c = some (H3ColBase3 n c).2.1 ∧
    H3Base n ((c % n) + 1) c = some (H3ColBase3 n c).2.2 :=
  ⟨H3Base_col3_eq1 n c hn hn4 hc, H3Base_col3_eq2 n c hn hn4 hc, H3Base_col3_eq3 n c hn hn4 hc⟩

private lemma H3_col_filterMap_rotate (n k : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (c : Fin n) :
    ((List.finRange n).rotate ((c.val + 2) % n)).filterMap (fun r => H3 n k r c) =
      H3ColList n k (c.val + 1) := by
  have hn : 15 ≤ n := by omega
  rw [filterMap_finRange_rotate n ((c.val + 2) % n) (by omega) (Nat.mod_lt _ (by omega))]
  have hsorted := H3ColJs_sorted n k hn4 hk4 hk13 hkn
  let val : ℕ → ℤ := fun j => (H3 n k ⟨((c.val + 2) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c).getD 0
  have hmem : ∀ j < n, H3 n k ⟨((c.val + 2) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c =
      if j ∈ H3ColJs n k then some (val j) else none := by
    intro j hj
    have hd : ((((c.val + 2) % n + j) % n + 1) + n - (c.val + 1)) % n = (j + 2) % n :=
      mod_col_shift c.isLt (by omega)
    have his := H3Raw_isSome_iff n k ((((c.val + 2) % n + j) % n) + 1) (c.val + 1)
      hn4 hk4 hk13 hkn ⟨by omega, by have := Nat.mod_lt ((c.val + 2) % n + j) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩
    have hjm := H3ColJs_mem_iff n k j hn4 hk4 hk13 hkn hj
    change (H3 n k ⟨((c.val + 2) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c).isSome ↔ _ at his
    dsimp only at his hjm
    rw [hd] at his
    by_cases h : j ∈ H3ColJs n k
    · rw [if_pos h]
      have hs : (H3 n k ⟨((c.val + 2) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c).isSome := his.mpr (hjm.mp h)
      cases hopt : H3 n k ⟨((c.val + 2) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c with
      | none => rw [hopt] at hs; cases hs
      | some v => dsimp only [val]; rw [hopt]; rfl
    · rw [if_neg h]
      have hns : ¬ (H3 n k ⟨((c.val + 2) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c).isSome :=
        fun hs => h (hjm.mpr (his.mp hs))
      cases hopt : H3 n k ⟨((c.val + 2) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c with
      | none => rfl
      | some v => rw [hopt] at hns; exact absurd rfl hns
  rw [filterMap_range_eq_of_sorted n (H3ColJs n k) hsorted.1 hsorted.2 _ val hmem]
  -- Match each of the 4 blocks of `H3ColJs` with `H3ColList`!
  unfold H3ColJs H3ColList
  dsimp only
  simp only [List.map_append, List.map_cons, List.map_nil]
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hcol2 := H3Base_col2_eq n (c.val + 1) hn hn4 ⟨by omega, by omega⟩
  have hcol3 := H3Base_col3_eq n (c.val + 1) hn hn4 ⟨by omega, by omega⟩
  have hval_base : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n → ∀ v : ℤ, H3Base n r1 (c.val + 1) = some v →
      H3Raw n k r1 (c.val + 1) = some v := fun r1 _ _ v hv => by unfold H3Raw; simp [hv]
  have hA1 : (List.range (2 * t)).map val =
      (List.range t).flatMap fun i =>
        [(n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 1 + 2 * (c.val : ℤ),
         -3 * (n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 1 - 2 * (c.val : ℤ)] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range, flatMap_pair_length]) fun idx h1 h2 => ?_
    have hidx : idx < 2 * t := by simpa using h1
    rw [List.getElem_map, List.getElem_range]
    have hd : ((((c.val + 2) % n + idx) % n + 1) + n - (c.val + 1)) % n = idx + 2 := by
      rw [mod_col_shift c.isLt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnb : H3Base n ((((c.val + 2) % n + idx) % n) + 1) (c.val + 1) = none := by
      cases hB : H3Base n ((((c.val + 2) % n + idx) % n) + 1) (c.val + 1) with
      | none => rfl
      | some _ =>
        have hb := (H3Base_isSome_iff n ((((c.val + 2) % n + idx) % n) + 1) (c.val + 1) hn hn4 ⟨by omega, by have := Nat.mod_lt ((c.val + 2) % n + idx) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩).mp (by rw [hB]; rfl)
        dsimp only at hb; rw [hd] at hb; omega
    have hval_eq : val idx =
        if (idx + 2) % 2 = 0 then
          (n : ℤ) + 4 * (n : ℤ) * (((idx + 2) / 2 : ℕ) : ℤ) + 1 + 2 * (c.val : ℤ)
        else
          -3 * (n : ℤ) - 4 * (n : ℤ) * (((idx + 2 - 1) / 2 : ℕ) : ℤ) - 1 - 2 * (c.val : ℤ) := by
      dsimp only [val, H3, H3Raw]
      rw [hnb]; dsimp only
      rw [hd, if_pos (by omega)]
      split_ifs <;> simp
    rw [hval_eq, flatMap_pair_getElem t _ _ idx h2]
    by_cases hev : idx % 2 = 0
    · rw [if_pos (by omega), if_pos hev]
      have : (idx + 2) / 2 = idx / 2 + 1 := by omega
      rw [this]
    · rw [if_neg (by omega), if_neg hev]
      have : (idx + 2 - 1) / 2 = idx / 2 + 1 := by omega
      rw [this]
  have hA2 : ((List.range (2 * t)).map (· + (h - 1))).map val =
      (List.range t).flatMap fun i =>
        [-(n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 2 - 2 * (((c.val + 1 + n - h - 1) % n : ℕ) : ℤ),
         3 * (n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 2 + 2 * (((c.val + 1 + n - h - 1) % n : ℕ) : ℤ)] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, flatMap_pair_length]) fun idx h1 h2 => ?_
    have hidx : idx < 2 * t := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    have hd : ((((c.val + 2) % n + (idx + (h - 1))) % n + 1) + n - (c.val + 1)) % n = h + 1 + idx := by
      rw [mod_col_shift c.isLt (by omega), show idx + (h - 1) + 2 = h + 1 + idx by omega, Nat.mod_eq_of_lt (by omega)]
    have hnb : H3Base n ((((c.val + 2) % n + (idx + (h - 1))) % n) + 1) (c.val + 1) = none := by
      cases hB : H3Base n ((((c.val + 2) % n + (idx + (h - 1))) % n) + 1) (c.val + 1) with
      | none => rfl
      | some _ =>
        have hb := (H3Base_isSome_iff n ((((c.val + 2) % n + (idx + (h - 1))) % n) + 1) (c.val + 1) hn hn4 ⟨by omega, by have := Nat.mod_lt ((c.val + 2) % n + (idx + (h - 1))) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩).mp (by rw [hB]; rfl)
        dsimp only at hb; rw [hd] at hb; omega
    have hval_eq : val (idx + (h - 1)) =
        if (h + 1 + idx - h) % 2 = 1 then
          -(n : ℤ) - 4 * (n : ℤ) * (((h + 1 + idx - h + 1) / 2 : ℕ) : ℤ) - 2 - 2 * (((c.val + 1 + n - h - 1) % n : ℕ) : ℤ)
        else
          3 * (n : ℤ) + 4 * (n : ℤ) * (((h + 1 + idx - h) / 2 : ℕ) : ℤ) + 2 + 2 * (((c.val + 1 + n - h - 1) % n : ℕ) : ℤ) := by
      dsimp only [val, H3, H3Raw]
      rw [hnb]; dsimp only
      rw [hd, if_neg (by omega), if_pos (by omega)]
      split_ifs <;> rfl
    rw [hval_eq, flatMap_pair_getElem t _ _ idx h2]
    by_cases hev : idx % 2 = 0
    · rw [if_pos (by omega), if_pos hev]
      have : (h + 1 + idx - h + 1) / 2 = idx / 2 + 1 := by omega
      rw [this]
    · rw [if_neg (by omega), if_neg hev]
      have : (h + 1 + idx - h) / 2 = idx / 2 + 1 := by omega
      rw [this]
  have hb1 : val (h - 3) = (H3ColBase2 n (c.val + 1)).1 := by
    dsimp only [val, H3]
    have hreq : ((c.val + 2) % n + (h - 3)) % n + 1 = ((c.val + 1 - 1 + (h - 1)) % n) + 1 := by
      rw [Nat.mod_add_mod]; congr 2; omega
    rw [hreq, hval_base _ (by omega) (by have := Nat.mod_lt (c.val + 1 - 1 + ((n + 1) / 2 - 1)) (show 0 < n by omega); omega) _ hcol2.1]; rfl
  have hb2 : val (h - 2) = (H3ColBase2 n (c.val + 1)).2 := by
    dsimp only [val, H3]
    have hreq : ((c.val + 2) % n + (h - 2)) % n + 1 = ((c.val + 1 - 1 + h) % n) + 1 := by
      rw [Nat.mod_add_mod]; congr 2; omega
    rw [hreq, hval_base _ (by omega) (by have := Nat.mod_lt (c.val + 1 - 1 + (n + 1) / 2) (show 0 < n by omega); omega) _ hcol2.2]; rfl
  have hb3 : val (n - 3) = (H3ColBase3 n (c.val + 1)).1 := by
    dsimp only [val, H3]
    have hreq : ((c.val + 2) % n + (n - 3)) % n + 1 = ((c.val + 1 - 1 + (n - 1)) % n) + 1 := by
      rw [Nat.mod_add_mod]; congr 2; omega
    rw [hreq, hval_base _ (by omega) (by have := Nat.mod_lt (c.val + 1 - 1 + (n - 1)) (show 0 < n by omega); omega) _ hcol3.1]; rfl
  have hb4 : val (n - 2) = (H3ColBase3 n (c.val + 1)).2.1 := by
    dsimp only [val, H3]
    have hreq : ((c.val + 2) % n + (n - 2)) % n + 1 = c.val + 1 := by
      rw [Nat.mod_add_mod, show c.val + 2 + (n - 2) = n + c.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt c.isLt]
    rw [hreq, hval_base _ (by omega) (by omega) _ hcol3.2.1]; rfl
  have hb5 : val (n - 1) = (H3ColBase3 n (c.val + 1)).2.2 := by
    dsimp only [val, H3]
    have hreq : ((c.val + 2) % n + (n - 1)) % n + 1 = ((c.val + 1) % n) + 1 := by
      rw [Nat.mod_add_mod, show c.val + 2 + (n - 1) = n + (c.val + 1) by omega, Nat.add_mod_left]
    rw [hreq, hval_base _ (by omega) (by have := Nat.mod_lt (c.val + 1) (show 0 < n by omega); omega) _ hcol3.2.2]; rfl
  rw [hA1, hA2, hb1, hb2, hb3, hb4, hb5]
  simp only [Nat.add_sub_cancel]

private lemma H3ColBase_props (n c : ℕ) (hn : 15 ≤ n) (hn4 : n % 4 = 3) (hc : 1 ≤ c ∧ c ≤ n) :
    let b12 := H3ColBase2 n c
    let b345 := H3ColBase3 n c
    let δ := b12.1 + b12.2
    b12.1 + b12.2 + b345.1 + b345.2.1 + b345.2.2 = 0 ∧
    -3 * (n : ℤ) ≤ b12.1 ∧ b12.1 ≤ -(n : ℤ) - 2 ∧
    -(n : ℤ) + 2 ≤ δ ∧ δ ≤ 2 ∧ δ ≠ 0 ∧
    2 * (n : ℤ) + 4 ≤ δ + b345.1 ∧ δ + b345.1 ≤ 5 * (n : ℤ) - 1 ∧
    3 * (n : ℤ) + 1 ≤ δ + b345.1 + b345.2.1 ∧ δ + b345.1 + b345.2.1 ≤ 5 * (n : ℤ) - 1 ∧
    b345.2.1 ≠ 0 := by
  unfold H3ColBase2 H3ColBase3
  dsimp only
  split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma H3ColList_hps (n k c : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hc : 1 ≤ c ∧ c ≤ n) :
    let h := (n + 1) / 2
    let t := (k - 5) / 4
    let jc := (c + n - h - 1) % n
    let b12 := H3ColBase2 n c
    let b345 := H3ColBase3 n c
    let δ := b12.1 + b12.2
    (H3ColList n k c).length = k ∧
    (H3ColList n k c).sum = 0 ∧
    ∀ p < k,
      let S := ((H3ColList n k c).take (p + 1)).sum
      if p < 2 * t then
        if p % 2 = 0 then S = 2 * (n : ℤ) * ((p / 2 : ℕ) : ℤ) + 5 * (n : ℤ) + 1 + 2 * ((c - 1 : ℕ) : ℤ)
        else S = -2 * (n : ℤ) * (((p / 2 + 1 : ℕ) : ℤ))
      else if p = 2 * t then S = -2 * (n : ℤ) * (t : ℤ) + b12.1
      else if p = 2 * t + 1 then S = -2 * (n : ℤ) * (t : ℤ) + δ
      else if p < 4 * t + 2 then
        let q := p - (2 * t + 2)
        if q % 2 = 0 then S = -2 * (n : ℤ) * (t : ℤ) - 2 * (n : ℤ) * ((q / 2 : ℕ) : ℤ) - 5 * (n : ℤ) + δ - 2 - 2 * (jc : ℤ)
        else S = -2 * (n : ℤ) * ((t - 1 - q / 2 : ℕ) : ℤ) + δ
      else if p = 4 * t + 2 then S = δ + b345.1
      else if p = 4 * t + 3 then S = δ + b345.1 + b345.2.1
      else S = 0 := by
  dsimp only
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  set jc := (c + n - h - 1) % n
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ jc < n := ⟨by omega, by omega, Nat.mod_lt _ (by omega)⟩
  set f1 : ℕ → ℤ := fun i => (n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 1 + 2 * ((c - 1 : ℕ) : ℤ)
  set g1 : ℕ → ℤ := fun i => -3 * (n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 1 - 2 * ((c - 1 : ℕ) : ℤ)
  set a1 := (List.range t).flatMap fun i => [f1 i, g1 i]
  set b12 := H3ColBase2 n c
  set f2 : ℕ → ℤ := fun i => -(n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 2 - 2 * (jc : ℤ)
  set g2 : ℕ → ℤ := fun i => 3 * (n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 2 + 2 * (jc : ℤ)
  set a2 := (List.range t).flatMap fun i => [f2 i, g2 i]
  set b345 := H3ColBase3 n c
  have hLdef : H3ColList n k c = a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2] := rfl
  have ha1_len : a1.length = 2 * t := flatMap_pair_length t f1 g1
  have ha2_len : a2.length = 2 * t := flatMap_pair_length t f2 g2
  have ha1_sum : a1.sum = -2 * (n : ℤ) * (t : ℤ) := by
    rw [flatMap_pair_sum]
    have : ∀ i, f1 i + g1 i = -2 * (n : ℤ) := fun i => by dsimp only [f1, g1]; ring
    simp_rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have ha2_sum : a2.sum = 2 * (n : ℤ) * (t : ℤ) := by
    rw [flatMap_pair_sum]
    have : ∀ i, f2 i + g2 i = 2 * (n : ℤ) := fun i => by dsimp only [f2, g2]; ring
    simp_rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hbp := H3ColBase_props n c hn hn4 hc
  dsimp only at hbp
  set δ := b12.1 + b12.2
  have hlen : (H3ColList n k c).length = k := by
    rw [hLdef]; simp only [List.length_append, List.length_cons, List.length_nil, ha1_len, ha2_len]; omega
  have hsum : (H3ColList n k c).sum = 0 := by
    rw [hLdef]; simp only [List.sum_append, List.sum_cons, List.sum_nil, ha1_sum, ha2_sum]; linarith [hbp.1]
  refine ⟨hlen, hsum, ?_⟩
  intro p hp
  rw [hLdef]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
        List.take_append_of_le_length (by simp [ha1_len]; omega),
        List.take_append_of_le_length (by omega), flatMap_pair_take_sum t f1 g1 p h1, if_pos h2]
    have hfg : ∀ i, f1 i + g1 i = -2 * (n : ℤ) := fun i => by dsimp only [f1, g1]; ring
    simp_rw [hfg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [f1]; push_cast; ring
  · rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
        List.take_append_of_le_length (by simp [ha1_len]; omega),
        List.take_append_of_le_length (by omega), flatMap_pair_take_sum t f1 g1 p h1, if_neg h2]
    have hfg : ∀ i, f1 i + g1 i = -2 * (n : ℤ) := fun i => by dsimp only [f1, g1]; ring
    simp_rw [hfg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  · rw [h3, List.take_append_of_le_length (by simp [ha1_len, ha2_len]),
        List.take_append_of_le_length (by simp [ha1_len]),
        List.take_append, List.take_of_length_le (by omega), ha1_len, show 2 * t + 1 - 2 * t = 1 by omega]
    simp [ha1_sum]
  · rw [h4, List.take_append_of_le_length (by simp [ha1_len, ha2_len]),
        List.take_append_of_le_length (by simp [ha1_len]),
        List.take_append, List.take_of_length_le (by omega), ha1_len, show 2 * t + 1 + 1 - 2 * t = 2 by omega]
    simp [ha1_sum, δ]
  · set q := p - (2 * t + 2)
    rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
        List.take_append, List.take_of_length_le (by simp [ha1_len]; omega)]
    have hlen12 : (a1 ++ [b12.1, b12.2]).length = 2 * t + 2 := by simp [ha1_len]
    rw [hlen12, show p + 1 - (2 * t + 2) = q + 1 by omega,
        List.sum_append, List.sum_append, ha1_sum, flatMap_pair_take_sum t f2 g2 q (by omega), if_pos h6]
    have hfg : ∀ i, f2 i + g2 i = 2 * (n : ℤ) := fun i => by dsimp only [f2, g2]; ring
    simp_rw [hfg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    dsimp only [f2, δ]; push_cast; ring
  · set q := p - (2 * t + 2)
    rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
        List.take_append, List.take_of_length_le (by simp [ha1_len]; omega)]
    have hlen12 : (a1 ++ [b12.1, b12.2]).length = 2 * t + 2 := by simp [ha1_len]
    rw [hlen12, show p + 1 - (2 * t + 2) = q + 1 by omega,
        List.sum_append, List.sum_append, ha1_sum, flatMap_pair_take_sum t f2 g2 q (by omega), if_neg h6]
    have hfg : ∀ i, f2 i + g2 i = 2 * (n : ℤ) := fun i => by dsimp only [f2, g2]; ring
    simp_rw [hfg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have hqt : q / 2 + 1 ≤ t := by omega
    have hsub : ((t - 1 - q / 2 : ℕ) : ℤ) = (t : ℤ) - 1 - ((q / 2 : ℕ) : ℤ) := by omega
    rw [hsub]; dsimp only [δ]; ring
  · rw [h7, List.take_append, List.take_of_length_le (by simp [ha1_len, ha2_len]; omega)]
    have hlen3 : (a1 ++ [b12.1, b12.2] ++ a2).length = 4 * t + 2 := by simp [ha1_len, ha2_len]; omega
    rw [hlen3, show 4 * t + 2 + 1 - (4 * t + 2) = 1 by omega]
    simp [ha1_sum, ha2_sum, δ]; ring
  · rw [h8, List.take_append, List.take_of_length_le (by simp [ha1_len, ha2_len]; omega)]
    have hlen3 : (a1 ++ [b12.1, b12.2] ++ a2).length = 4 * t + 2 := by simp [ha1_len, ha2_len]; omega
    rw [hlen3, show 4 * t + 3 + 1 - (4 * t + 2) = 2 by omega]
    simp [ha1_sum, ha2_sum, δ]; ring
  · have hp_last : p + 1 = (a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2]).length := by
      simp [ha1_len, ha2_len]; omega
    rw [hp_last, List.take_length, ← hLdef]; exact hsum

private lemma H3ColList_range_and_zone (n k c : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hc : 1 ≤ c ∧ c ≤ n) :
    let h := (n + 1) / 2
    let t := (k - 5) / 4
    let jc := (c + n - h - 1) % n
    let b12 := H3ColBase2 n c
    let b345 := H3ColBase3 n c
    let δ := b12.1 + b12.2
    let M : ℕ := 2 * n * k + 1
    ∀ p < k,
      let S := ((H3ColList n k c).take (p + 1)).sum
      (-(M : ℤ) < S ∧ S < (M : ℤ)) ∧
      (let R := repMod M S
       (p = 4 * t + 4 → R = 0) ∧
       (p = 4 * t + 1 ∧ 0 < δ → 1 ≤ R ∧ R ≤ 2) ∧
       (p = 4 * t + 2 → R = δ + b345.1 ∧ 2 * (n : ℤ) + 4 ≤ R ∧ R ≤ 5 * (n : ℤ) - 1) ∧
       (p = 4 * t + 3 → R = δ + b345.1 + b345.2.1 ∧ 2 * (n : ℤ) + 4 ≤ R ∧ R ≤ 5 * (n : ℤ) - 1) ∧
       (p < 2 * t ∧ p % 2 = 0 →
         R = 2 * (n : ℤ) * ((p / 2 : ℕ) : ℤ) + 5 * (n : ℤ) + 1 + 2 * ((c - 1 : ℕ) : ℤ) ∧
         5 * (n : ℤ) + 1 ≤ R ∧ R ≤ 2 * (n : ℤ) * (t : ℤ) + 5 * (n : ℤ) - 1) ∧
       (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0 →
         R = (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - 2 * (n : ℤ) * (((p - (2 * t + 2)) / 2 : ℕ) : ℤ) - 5 * (n : ℤ) + δ - 2 - 2 * (jc : ℤ) ∧
         (M : ℤ) - 4 * (n : ℤ) * (t : ℤ) - 6 * (n : ℤ) + 2 ≤ R ∧ R ≤ (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - 5 * (n : ℤ)) ∧
       (p = 2 * t →
         (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - 3 * (n : ℤ) ≤ R ∧ R ≤ (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - (n : ℤ) - 2) ∧
       (p < 2 * t ∧ p % 2 = 1 →
         R = (M : ℤ) - 2 * (n : ℤ) * (((p / 2 + 1 : ℕ) : ℤ)) ∧
         (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - (n : ℤ) + 2 ≤ R ∧ R ≤ (M : ℤ) - 1) ∧
       ((p = 2 * t + 1 ∨ (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 1 ∧ ¬ (p = 4 * t + 1 ∧ 0 < δ))) →
         (∃ v : ℕ, v ≤ t ∧ R = (M : ℤ) - 2 * (n : ℤ) * (v : ℤ) + δ ∧
           (p = 2 * t + 1 → v = t) ∧ (p ≠ 2 * t + 1 → v = t - 1 - (p - (2 * t + 2)) / 2)) ∧
         (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - (n : ℤ) + 2 ≤ R ∧ R ≤ (M : ℤ) - 1)) := by
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  set jc := (c + n - h - 1) % n
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ jc < n := ⟨by omega, by omega, Nat.mod_lt _ (by omega)⟩
  let b12 := H3ColBase2 n c
  let b345 := H3ColBase3 n c
  let δ := b12.1 + b12.2
  have hbp := H3ColBase_props n c hn hn4 hc
  dsimp only at hbp
  obtain ⟨_, _, hps⟩ := H3ColList_hps n k c hn4 hk4 hk13 hkn hc
  dsimp only at hps
  set M : ℕ := 2 * n * k + 1
  have hM : (M : ℤ) = 8 * (n : ℤ) * (t : ℤ) + 10 * (n : ℤ) + 1 := by
    dsimp only [M]; rw [hkt.1]; push_cast; ring
  dsimp only
  intro p hp
  have hsp := hps p hp
  have hnz : (15 : ℤ) ≤ (n : ℤ) := by omega
  have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
  have hc1z : ((c - 1 : ℕ) : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hjcz : (jc : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hnt_ge : 2 * (n : ℤ) ≤ (n : ℤ) * (t : ℤ) := by nlinarith only [hnz, htz]
  have hnt_le : ∀ x : ℕ, x ≤ t - 1 → 2 * (n : ℤ) * (x : ℤ) ≤ 2 * (n : ℤ) * (t : ℤ) - 2 * (n : ℤ) := by
    intro x hx
    have : (x : ℤ) + 1 ≤ (t : ℤ) := by omega
    nlinarith only [hnz, this]
  have hnt_le2 : ∀ x : ℕ, x ≤ t → 2 * (n : ℤ) * (x : ℤ) ≤ 2 * (n : ℤ) * (t : ℤ) := by
    intro x hx
    have : (x : ℤ) ≤ (t : ℤ) := by omega
    nlinarith only [hnz, this]
  split_ifs at hsp with h1 h2 h3 h4 h5 h6 h7 h8
  · -- p < 2t, p % 2 = 0
    have hle := hnt_le (p / 2) (by omega)
    have hge : 0 ≤ 2 * (n : ℤ) * ((p / 2 : ℕ) : ℤ) := by positivity
    rw [hsp]
    have hpos : 0 ≤ 2 * (n : ℤ) * ((p / 2 : ℕ) : ℤ) + 5 * (n : ℤ) + 1 + 2 * ((c - 1 : ℕ) : ℤ) := by omega
    have hltM : 2 * (n : ℤ) * ((p / 2 : ℕ) : ℤ) + 5 * (n : ℤ) + 1 + 2 * ((c - 1 : ℕ) : ℤ) < (M : ℤ) := by
      linarith only [hle, hM, hnt_ge, hnz, hc1z]
    refine ⟨⟨by linarith only [hpos, hM, hnt_ge, hnz], hltM⟩, ?_⟩
    rw [repMod, if_pos hpos]
    refine ⟨by omega, by omega, by omega, by omega, fun _ => ⟨rfl, by omega, by linarith only [hle, hc1z]⟩,
      by omega, by omega, by omega, by omega⟩
  · -- p < 2t, p % 2 = 1
    have hle := hnt_le2 (p / 2 + 1) (by omega)
    have hge : 2 * (n : ℤ) ≤ 2 * (n : ℤ) * (((p / 2 + 1 : ℕ) : ℤ)) := by
      have : (1 : ℤ) ≤ ((p / 2 + 1 : ℕ) : ℤ) := by omega
      nlinarith only [hnz, this]
    rw [hsp]
    have hneg : ¬ (0 ≤ -2 * (n : ℤ) * (((p / 2 + 1 : ℕ) : ℤ))) := by linarith only [hge, hnz]
    refine ⟨⟨by linarith only [hle, hM, hnt_ge, hnz], by linarith only [hge, hM, hnt_ge, hnz]⟩, ?_⟩
    rw [repMod, if_neg hneg]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun _ => ⟨by ring, by linarith only [hle, hnz], by linarith only [hge, hnz]⟩, by omega⟩
  · -- p = 2t
    rw [hsp]
    have hneg : ¬ (0 ≤ -2 * (n : ℤ) * (t : ℤ) + b12.1) := by linarith only [hnt_ge, hnz, hbp.2.2.1]
    refine ⟨⟨by linarith only [hM, hnt_ge, hnz, hbp.2.1], by linarith only [hM, hnt_ge, hnz, hbp.2.2.1]⟩, ?_⟩
    rw [repMod, if_neg hneg]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun _ => ⟨by linarith only [hbp.2.1], by linarith only [hbp.2.2.1]⟩, by omega, by omega⟩
  · -- p = 2t + 1
    rw [hsp]
    have hneg : ¬ (0 ≤ -2 * (n : ℤ) * (t : ℤ) + δ) := by linarith only [hnt_ge, hnz, hbp.2.2.2.2.1]
    refine ⟨⟨by linarith only [hM, hnt_ge, hnz, hbp.2.2.2.1], by linarith only [hM, hnt_ge, hnz, hbp.2.2.2.2.1]⟩, ?_⟩
    rw [repMod, if_neg hneg]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun _ => ⟨⟨t, le_rfl, by ring, fun _ => rfl, fun hne => absurd h4 hne⟩,
        by linarith only [hbp.2.2.2.1], by linarith only [hnt_ge, hnz, hbp.2.2.2.2.1]⟩⟩
  · -- 2t + 2 ≤ p < 4t + 2, q % 2 = 0
    set q := p - (2 * t + 2)
    have hle := hnt_le (q / 2) (by omega)
    have hge : 0 ≤ 2 * (n : ℤ) * ((q / 2 : ℕ) : ℤ) := by positivity
    rw [hsp]
    have hneg : ¬ (0 ≤ -2 * (n : ℤ) * (t : ℤ) - 2 * (n : ℤ) * ((q / 2 : ℕ) : ℤ) - 5 * (n : ℤ) + δ - 2 - 2 * (jc : ℤ)) := by
      linarith only [hge, hnt_ge, hnz, hbp.2.2.2.2.1, show (0 : ℤ) ≤ (jc : ℤ) by omega]
    refine ⟨⟨by linarith only [hle, hM, hnt_ge, hnz, hbp.2.2.2.1, hjcz],
      by linarith only [hge, hM, hnt_ge, hnz, hbp.2.2.2.2.1, show (0 : ℤ) ≤ (jc : ℤ) by omega]⟩, ?_⟩
    rw [repMod, if_neg hneg]
    refine ⟨by omega, by omega, by omega, by omega, by omega,
      fun _ => ⟨by ring, by linarith only [hle, hbp.2.2.2.1, hjcz],
        by linarith only [hge, hbp.2.2.2.2.1, show (0 : ℤ) ≤ (jc : ℤ) by omega]⟩, by omega, by omega, by omega⟩
  · -- 2t + 2 ≤ p < 4t + 2, q % 2 = 1
    set q := p - (2 * t + 2)
    set v := t - 1 - q / 2
    have hv_le : v ≤ t - 1 := by omega
    have hle := hnt_le v hv_le
    rw [hsp]
    by_cases hv0 : v = 0
    · have hp_last : p = 4 * t + 1 := by omega
      have hv0z : ((v : ℕ) : ℤ) = 0 := by rw [hv0]; rfl
      rw [hv0z, mul_zero, zero_add]
      by_cases hdp : 0 < δ
      · refine ⟨⟨by linarith only [hM, hnt_ge, hnz, hbp.2.2.2.1], by linarith only [hM, hnt_ge, hnz, hbp.2.2.2.2.1]⟩, ?_⟩
        rw [repMod, if_pos (le_of_lt hdp)]
        refine ⟨by omega, fun _ => ⟨by linarith only [hdp], by linarith only [hbp.2.2.2.2.1]⟩, by omega, by omega, by omega, by omega, by omega, by omega,
          fun h => by exfalso; rcases h with h | ⟨_, _, _, hna⟩; omega; exact hna ⟨hp_last, hdp⟩⟩
      · have hneg : ¬ (0 ≤ δ) := fun h => hbp.2.2.2.2.2.1 (by linarith only [h, hdp])
        refine ⟨⟨by linarith only [hM, hnt_ge, hnz, hbp.2.2.2.1], by linarith only [hM, hnt_ge, hnz, hbp.2.2.2.2.1]⟩, ?_⟩
        rw [repMod, if_neg hneg]
        refine ⟨by omega, fun h => absurd h.2 hdp, by omega, by omega, by omega, by omega, by omega, by omega,
          fun _ => ⟨⟨0, by omega, by rw [Nat.cast_zero, mul_zero, sub_zero]; ring, by omega, fun _ => hv0.symm⟩,
            by linarith only [hnt_ge, hnz, hbp.2.2.2.1], by linarith only [hneg]⟩⟩
    · have hv_ge : 2 * (n : ℤ) ≤ 2 * (n : ℤ) * (v : ℤ) := by
        have : (1 : ℤ) ≤ (v : ℤ) := by omega
        nlinarith only [hnz, this]
      have hneg : ¬ (0 ≤ -2 * (n : ℤ) * (v : ℤ) + δ) := by linarith only [hv_ge, hnz, hbp.2.2.2.2.1]
      refine ⟨⟨by linarith only [hle, hM, hnt_ge, hnz, hbp.2.2.2.1], by linarith only [hv_ge, hM, hnt_ge, hnz, hbp.2.2.2.2.1]⟩, ?_⟩
      rw [repMod, if_neg hneg]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => ⟨⟨v, by omega, by ring, by omega, fun _ => rfl⟩,
          by linarith only [hle, hnz, hbp.2.2.2.1], by linarith only [hv_ge, hnz, hbp.2.2.2.2.1]⟩⟩
  · -- p = 4t + 2
    rw [hsp]
    have hpos : 0 ≤ δ + b345.1 := by linarith only [hnz, hbp.2.2.2.2.2.2.1]
    refine ⟨⟨by linarith only [hpos, hM, hnt_ge, hnz], by linarith only [hM, hnt_ge, hnz, hbp.2.2.2.2.2.2.2.1]⟩, ?_⟩
    rw [repMod, if_pos hpos]
    refine ⟨by omega, by omega, fun _ => ⟨rfl, hbp.2.2.2.2.2.2.1, hbp.2.2.2.2.2.2.2.1⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · -- p = 4t + 3
    rw [hsp]
    have hpos : 0 ≤ δ + b345.1 + b345.2.1 := by linarith only [hnz, hbp.2.2.2.2.2.2.2.2.1]
    refine ⟨⟨by linarith only [hpos, hM, hnt_ge, hnz], by linarith only [hM, hnt_ge, hnz, hbp.2.2.2.2.2.2.2.2.2.1]⟩, ?_⟩
    rw [repMod, if_pos hpos]
    refine ⟨by omega, by omega, by omega, fun _ => ⟨rfl, by linarith only [hnz, hbp.2.2.2.2.2.2.2.2.1], hbp.2.2.2.2.2.2.2.2.2.1⟩, by omega, by omega, by omega, by omega, by omega⟩
  · -- p = 4t + 4
    have hp_eq : p = 4 * t + 4 := by omega
    rw [hsp]
    refine ⟨⟨by linarith only [hM, hnt_ge, hnz], by linarith only [hM, hnt_ge, hnz]⟩, ?_⟩
    rw [repMod, if_pos le_rfl]
    refine ⟨fun _ => rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  -- Apply `nodup_partialSumsMod_of_repMod`!

private lemma H3ColList_zone_eq (n k c : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hc : 1 ≤ c ∧ c ≤ n)
    (p1 p2 : ℕ) (hp1 : p1 < k) (hp2 : p2 < k)
    (hreq : repMod (2 * n * k + 1) ((H3ColList n k c).take (p1 + 1)).sum =
            repMod (2 * n * k + 1) ((H3ColList n k c).take (p2 + 1)).sum) :
    let t := (k - 5) / 4
    let δ := (H3ColBase2 n c).1 + (H3ColBase2 n c).2
    let zone : ℕ → ℕ := fun p =>
      if p = 4 * t + 4 then 0
      else if p = 4 * t + 1 ∧ 0 < δ then 1
      else if p = 4 * t + 2 ∨ p = 4 * t + 3 then 2
      else if p < 2 * t ∧ p % 2 = 0 then 3
      else if 2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0 then 4
      else if p = 2 * t then 5
      else 6
    zone p1 = zone p2 := by
  dsimp only
  have hn : 15 ≤ n := by omega
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t := ⟨by omega, by omega⟩
  set δ := (H3ColBase2 n c).1 + (H3ColBase2 n c).2
  set M : ℕ := 2 * n * k + 1
  have hM : (M : ℤ) = 8 * (n : ℤ) * (t : ℤ) + 10 * (n : ℤ) + 1 := by
    dsimp only [M]; rw [hkt.1]; push_cast; ring
  have hnz : (15 : ℤ) ≤ (n : ℤ) := by omega
  have hrange_and_zone := H3ColList_range_and_zone n k c hn4 hk4 hk13 hkn hc
  dsimp only at hrange_and_zone
  let zone : ℕ → ℕ := fun p =>
    if p = 4 * t + 4 then 0
    else if p = 4 * t + 1 ∧ 0 < δ then 1
    else if p = 4 * t + 2 ∨ p = 4 * t + 3 then 2
    else if p < 2 * t ∧ p % 2 = 0 then 3
    else if 2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0 then 4
    else if p = 2 * t then 5
    else 6
  let lo : ℕ → ℤ := fun
    | 0 => 0
    | 1 => 1
    | 2 => 2 * (n : ℤ) + 4
    | 3 => 5 * (n : ℤ) + 1
    | 4 => (M : ℤ) - 4 * (n : ℤ) * (t : ℤ) - 6 * (n : ℤ) + 2
    | 5 => (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - 3 * (n : ℤ)
    | _ => (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - (n : ℤ) + 2
  let hi : ℕ → ℤ := fun
    | 0 => 0
    | 1 => 2
    | 2 => 5 * (n : ℤ) - 1
    | 3 => 2 * (n : ℤ) * (t : ℤ) + 5 * (n : ℤ) - 1
    | 4 => (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - 5 * (n : ℤ)
    | 5 => (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - (n : ℤ) - 2
    | _ => (M : ℤ) - 1
  have hltz : zone p1 ≤ 6 ∧ zone p2 ≤ 6 := by dsimp only [zone]; constructor <;> split_ifs <;> decide
  have h_in : ∀ p < k, lo (zone p) ≤ repMod M ((H3ColList n k c).take (p + 1)).sum ∧
      repMod M ((H3ColList n k c).take (p + 1)).sum ≤ hi (zone p) := by
    intro p hp
    have hz := (hrange_and_zone p hp).2
    by_cases c0 : p = 4 * t + 4
    · have hzv : zone p = 0 := by dsimp only [zone]; rw [if_pos c0]
      rw [hzv]; dsimp only [lo, hi]; have := hz.1 c0; exact ⟨le_of_eq this.symm, le_of_eq this⟩
    · by_cases c1 : p = 4 * t + 1 ∧ 0 < δ
      · have hzv : zone p = 1 := by dsimp only [zone]; rw [if_neg c0, if_pos c1]
        rw [hzv]; dsimp only [lo, hi]; exact hz.2.1 c1
      · by_cases c2 : p = 4 * t + 2 ∨ p = 4 * t + 3
        · have hzv : zone p = 2 := by dsimp only [zone]; rw [if_neg c0, if_neg c1, if_pos c2]
          rw [hzv]; dsimp only [lo, hi]
          rcases c2 with rfl | rfl
          · exact ⟨(hz.2.2.1 rfl).2.1, (hz.2.2.1 rfl).2.2⟩
          · exact ⟨(hz.2.2.2.1 rfl).2.1, (hz.2.2.2.1 rfl).2.2⟩
        · by_cases c3 : p < 2 * t ∧ p % 2 = 0
          · have hzv : zone p = 3 := by dsimp only [zone]; rw [if_neg c0, if_neg c1, if_neg c2, if_pos c3]
            rw [hzv]; dsimp only [lo, hi]; exact ⟨(hz.2.2.2.2.1 c3).2.1, (hz.2.2.2.2.1 c3).2.2⟩
          · by_cases c4 : 2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0
            · have hzv : zone p = 4 := by dsimp only [zone]; rw [if_neg c0, if_neg c1, if_neg c2, if_neg c3, if_pos c4]
              rw [hzv]; dsimp only [lo, hi]; exact ⟨(hz.2.2.2.2.2.1 c4).2.1, (hz.2.2.2.2.2.1 c4).2.2⟩
            · by_cases c5 : p = 2 * t
              · have hzv : zone p = 5 := by dsimp only [zone]; rw [if_neg c0, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5]
                rw [hzv]; dsimp only [lo, hi]; exact hz.2.2.2.2.2.2.1 c5
              · have hzv : zone p = 6 := by dsimp only [zone]; rw [if_neg c0, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5]
                rw [hzv]; dsimp only [lo, hi]
                by_cases hlt2 : p < 2 * t
                · exact ⟨(hz.2.2.2.2.2.2.2.1 ⟨hlt2, by omega⟩).2.1, (hz.2.2.2.2.2.2.2.1 ⟨hlt2, by omega⟩).2.2⟩
                · have hcase : p = 2 * t + 1 ∨ (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 1 ∧ ¬ (p = 4 * t + 1 ∧ 0 < δ)) := by
                    by_cases h21 : p = 2 * t + 1
                    · exact Or.inl h21
                    · exact Or.inr ⟨by omega, by omega, by omega, c1⟩
                  exact ⟨(hz.2.2.2.2.2.2.2.2 hcase).2.1, (hz.2.2.2.2.2.2.2.2 hcase).2.2⟩
  have hnt4 : 4 * (n : ℤ) ≤ 2 * (n : ℤ) * (t : ℤ) := by nlinarith only [hnz, show (2 : ℤ) ≤ (t : ℤ) by omega]
  have hstep : ∀ z < 6, hi z < lo (z + 1) := by
    intro z hz
    rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lo, hi] <;> linarith only [hM, hnt4, hnz]
  have hle : ∀ z ≤ 6, lo z ≤ hi z := by
    intro z hz
    rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lo, hi] <;> linarith only [hM, hnt4, hnz]
  have hsep : ∀ a b, a < b → b ≤ 6 → hi a < lo b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : a = b
      · subst h; exact hstep a (by omega)
      · linarith only [ih (by omega) (by omega), hle b (by omega), hstep b (by omega)]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hsep _ _ h hltz.2; linarith only [this, (h_in p1 hp1).2, (h_in p2 hp2).1, hreq]
  · have := hsep _ _ h hltz.1; linarith only [this, (h_in p2 hp2).2, (h_in p1 hp1).1, hreq]

private lemma H3ColList_zone6_inj (n k c : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hc : 1 ≤ c ∧ c ≤ n)
    (p1 p2 : ℕ) (hp1 : p1 < k) (hp2 : p2 < k) (hlt : p1 < p2)
    (hreq : repMod (2 * n * k + 1) ((H3ColList n k c).take (p1 + 1)).sum =
            repMod (2 * n * k + 1) ((H3ColList n k c).take (p2 + 1)).sum)
    (_a0 : ¬ (p1 = 4 * ((k - 5) / 4) + 4))
    (a1 : ¬ (p1 = 4 * ((k - 5) / 4) + 1 ∧ 0 < (H3ColBase2 n c).1 + (H3ColBase2 n c).2))
    (_a2 : ¬ (p1 = 4 * ((k - 5) / 4) + 2 ∨ p1 = 4 * ((k - 5) / 4) + 3))
    (a3 : ¬ (p1 < 2 * ((k - 5) / 4) ∧ p1 % 2 = 0))
    (a4 : ¬ (2 * ((k - 5) / 4) + 2 ≤ p1 ∧ p1 < 4 * ((k - 5) / 4) + 2 ∧ (p1 - (2 * ((k - 5) / 4) + 2)) % 2 = 0))
    (a5 : ¬ (p1 = 2 * ((k - 5) / 4)))
    (b0 : ¬ (p2 = 4 * ((k - 5) / 4) + 4))
    (b1 : ¬ (p2 = 4 * ((k - 5) / 4) + 1 ∧ 0 < (H3ColBase2 n c).1 + (H3ColBase2 n c).2))
    (b2 : ¬ (p2 = 4 * ((k - 5) / 4) + 2 ∨ p2 = 4 * ((k - 5) / 4) + 3))
    (b3 : ¬ (p2 < 2 * ((k - 5) / 4) ∧ p2 % 2 = 0))
    (b4 : ¬ (2 * ((k - 5) / 4) + 2 ≤ p2 ∧ p2 < 4 * ((k - 5) / 4) + 2 ∧ (p2 - (2 * ((k - 5) / 4) + 2)) % 2 = 0))
    (b5 : ¬ (p2 = 2 * ((k - 5) / 4))) : False := by
  have hn : 15 ≤ n := by omega
  have hnz : (15 : ℤ) ≤ (n : ℤ) := by omega
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t := ⟨by omega, by omega⟩
  by_cases h1a : p1 < 2 * t
  · have hp1_odd : p1 % 2 = 1 := by omega
    by_cases h2a : p2 < 2 * t
    · have hp2_odd : p2 % 2 = 1 := by omega
      have hlt' : (((p1 / 2 + 1 : ℕ) : ℤ)) < (((p2 / 2 + 1 : ℕ) : ℤ)) := by omega
      have hr1 := ((H3ColList_range_and_zone n k c hn4 hk4 hk13 hkn hc p1 hp1).2.2.2.2.2.2.2.2.1 ⟨h1a, hp1_odd⟩).1
      have hr2 := ((H3ColList_range_and_zone n k c hn4 hk4 hk13 hkn hc p2 hp2).2.2.2.2.2.2.2.2.1 ⟨h2a, hp2_odd⟩).1
      nlinarith only [hr1, hr2, hreq, hlt', hnz]
    · have hc2 : p2 = 2 * t + 1 ∨ (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 1 ∧
          ¬ (p2 = 4 * t + 1 ∧ 0 < (H3ColBase2 n c).1 + (H3ColBase2 n c).2)) := by
        by_cases h21 : p2 = 2 * t + 1
        · exact Or.inl h21
        · exact Or.inr ⟨by omega, by omega, by omega, b1⟩
      have hbp := H3ColBase_props n c hn hn4 hc
      dsimp only at hbp
      have hr1 := ((H3ColList_range_and_zone n k c hn4 hk4 hk13 hkn hc p1 hp1).2.2.2.2.2.2.2.2.1 ⟨h1a, hp1_odd⟩).1
      obtain ⟨v, _, hr2, _, _⟩ := ((H3ColList_range_and_zone n k c hn4 hk4 hk13 hkn hc p2 hp2).2.2.2.2.2.2.2.2.2 hc2).1
      have heq_mul : 2 * (n : ℤ) * ((v : ℤ) - (((p1 / 2 + 1 : ℕ) : ℤ))) = (H3ColBase2 n c).1 + (H3ColBase2 n c).2 := by
        linarith only [hr1, hr2, hreq]
      have htri : ∀ x : ℤ, x ≤ -1 ∨ x = 0 ∨ 1 ≤ x := fun x => by omega
      rcases htri ((v : ℤ) - (((p1 / 2 + 1 : ℕ) : ℤ))) with hneg | hz0 | hpos
      · nlinarith only [heq_mul, hneg, hnz, hbp.2.2.2.1]
      · exact hbp.2.2.2.2.2.1 (by nlinarith only [heq_mul, hz0])
      · nlinarith only [heq_mul, hpos, hnz, hbp.2.2.2.2.1]
  · have hc1 : p1 = 2 * t + 1 ∨ (2 * t + 2 ≤ p1 ∧ p1 < 4 * t + 2 ∧ (p1 - (2 * t + 2)) % 2 = 1 ∧
        ¬ (p1 = 4 * t + 1 ∧ 0 < (H3ColBase2 n c).1 + (H3ColBase2 n c).2)) := by
      by_cases h11 : p1 = 2 * t + 1
      · exact Or.inl h11
      · exact Or.inr ⟨by omega, by omega, by omega, a1⟩
    have hc2 : p2 = 2 * t + 1 ∨ (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 1 ∧
        ¬ (p2 = 4 * t + 1 ∧ 0 < (H3ColBase2 n c).1 + (H3ColBase2 n c).2)) := by
      by_cases h21 : p2 = 2 * t + 1
      · exact Or.inl h21
      · exact Or.inr ⟨by omega, by omega, by omega, b1⟩
    have h2ne : p2 ≠ 2 * t + 1 := by omega
    obtain ⟨v1, _, hr1, h1t, h1nt⟩ := ((H3ColList_range_and_zone n k c hn4 hk4 hk13 hkn hc p1 hp1).2.2.2.2.2.2.2.2.2 hc1).1
    obtain ⟨v2, _, hr2, _, h2nt⟩ := ((H3ColList_range_and_zone n k c hn4 hk4 hk13 hkn hc p2 hp2).2.2.2.2.2.2.2.2.2 hc2).1
    have hv_lt : (v2 : ℤ) < (v1 : ℤ) := by
      have hv2 := h2nt h2ne
      by_cases h11 : p1 = 2 * t + 1
      · have hv1 := h1t h11
        clear hr1 hr2 hreq h1t h1nt h2nt
        omega
      · have hv1 := h1nt h11
        clear hr1 hr2 hreq h1t h1nt h2nt
        omega
    nlinarith only [hr1, hr2, hreq, hv_lt, hnz]

private lemma H3ColList_props (n k c : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hc : 1 ≤ c ∧ c ≤ n) :
    (H3ColList n k c).length = k ∧
    (H3ColList n k c).sum = 0 ∧
    (partialSumsMod (2 * n * k + 1) (H3ColList n k c)).Nodup := by
  have hn : 15 ≤ n := by omega
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t := ⟨by omega, by omega⟩
  let δ := (H3ColBase2 n c).1 + (H3ColBase2 n c).2
  have hbp := H3ColBase_props n c hn hn4 hc
  dsimp only at hbp
  obtain ⟨hlen, hsum, _⟩ := H3ColList_hps n k c hn4 hk4 hk13 hkn hc
  refine ⟨hlen, hsum, ?_⟩
  set M : ℕ := 2 * n * k + 1
  have hrange_and_zone := H3ColList_range_and_zone n k c hn4 hk4 hk13 hkn hc
  dsimp only at hrange_and_zone
  refine nodup_partialSumsMod_of_repMod M (H3ColList n k c) (by dsimp only [M]; positivity)
    (fun p hp => (hrange_and_zone p (by rw [hlen] at hp; exact hp)).1) ?_
  intro p1 hp1 p2 hp2 hlt hreq
  rw [hlen] at hp1 hp2
  have hnz : (15 : ℤ) ≤ (n : ℤ) := by omega
  have hz1 := (hrange_and_zone p1 hp1).2
  have hz2 := (hrange_and_zone p2 hp2).2
  have hzeq := H3ColList_zone_eq n k c hn4 hk4 hk13 hkn hc p1 p2 hp1 hp2 hreq
  dsimp only at hzeq
  by_cases a0 : p1 = 4 * t + 4
  · omega
  · rw [if_neg a0] at hzeq
    by_cases a1 : p1 = 4 * t + 1 ∧ 0 < δ
    · rw [if_pos a1] at hzeq; split_ifs at hzeq <;> omega
    · rw [if_neg a1] at hzeq
      by_cases a2 : p1 = 4 * t + 2 ∨ p1 = 4 * t + 3
      · rw [if_pos a2] at hzeq
        have b2 : p2 = 4 * t + 2 ∨ p2 = 4 * t + 3 := by split_ifs at hzeq <;> omega
        have hp12 : p1 = 4 * t + 2 ∧ p2 = 4 * t + 3 := by omega
        have hr1 := (hz1.2.2.1 hp12.1).1
        have hr2 := (hz2.2.2.2.1 hp12.2).1
        have hne := hbp.2.2.2.2.2.2.2.2.2.2
        exact hne (by linarith only [hr1, hr2, hreq])
      · rw [if_neg a2] at hzeq
        by_cases a3 : p1 < 2 * t ∧ p1 % 2 = 0
        · rw [if_pos a3] at hzeq
          have b3 : p2 < 2 * t ∧ p2 % 2 = 0 := by split_ifs at hzeq <;> omega
          have hr1 := (hz1.2.2.2.2.1 a3).1
          have hr2 := (hz2.2.2.2.2.1 b3).1
          have hlt' : ((p1 / 2 : ℕ) : ℤ) < ((p2 / 2 : ℕ) : ℤ) := by omega
          nlinarith only [hr1, hr2, hreq, hlt', hnz]
        · rw [if_neg a3] at hzeq
          by_cases a4 : 2 * t + 2 ≤ p1 ∧ p1 < 4 * t + 2 ∧ (p1 - (2 * t + 2)) % 2 = 0
          · rw [if_pos a4] at hzeq
            have b4 : 2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 0 := by
              split_ifs at hzeq <;> omega
            have hr1 := (hz1.2.2.2.2.2.1 a4).1
            have hr2 := (hz2.2.2.2.2.2.1 b4).1
            have hlt' : (((p1 - (2 * t + 2)) / 2 : ℕ) : ℤ) < (((p2 - (2 * t + 2)) / 2 : ℕ) : ℤ) := by omega
            nlinarith only [hr1, hr2, hreq, hlt', hnz]
          · rw [if_neg a4] at hzeq
            by_cases a5 : p1 = 2 * t
            · rw [if_pos a5] at hzeq; split_ifs at hzeq <;> omega
            · rw [if_neg a5] at hzeq
              have b_else : ¬ (p2 = 4 * t + 4) ∧ ¬ (p2 = 4 * t + 1 ∧ 0 < δ) ∧
                  ¬ (p2 = 4 * t + 2 ∨ p2 = 4 * t + 3) ∧ ¬ (p2 < 2 * t ∧ p2 % 2 = 0) ∧
                  ¬ (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 0) ∧ ¬ (p2 = 2 * t) := by
                split_ifs at hzeq <;> omega
              obtain ⟨b0, b1, b2, b3, b4, b5⟩ := b_else
              exact H3ColList_zone6_inj n k c hn4 hk4 hk13 hkn hc p1 p2 hp1 hp2 hlt hreq a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5

/-! ### Part 2C: Row Lists, Row Sums, and Row Global Simplicity for `H3` (`n ≡ 3 mod 4`) -/

/-- The `k` filled positions in row `r` starting at column `(r + 3) % n` (`d` decreasing from `n - 3`):
    `j ∈ [0, n)` corresponds to `d = (n - 3 - j) % n` (for `j ≤ n - 3`, `d = n - 3 - j`; `j = n - 2` gives `d = n - 1`).
    Sorted `j` values: `[h-4-2t .. h-5] ++ [h-4, h-3] ++ [n-4-2t .. n-5] ++ [n-4, n-3, n-2]`. -/
private def H3RowJs (n k : ℕ) : List ℕ :=
  let h := (n + 1) / 2
  let t := (k - 5) / 4
  (List.range (2 * t)).map (· + (h - 4 - 2 * t)) ++ [h - 4, h - 3] ++
    (List.range (2 * t)).map (· + (n - 4 - 2 * t)) ++ [n - 4, n - 3, n - 2]

private lemma H3RowJs_sorted (n k : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n) :
    (H3RowJs n k).Pairwise (· < ·) ∧ ∀ j ∈ H3RowJs n k, j < n := by
  unfold H3RowJs
  dsimp only
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hbounds : 2 * t ≤ h - 4 ∧ h - 3 < n - 4 - 2 * t ∧ 2 ≤ t := by omega
  constructor
  · apply pairwise_append_lt
    · apply pairwise_append_lt
      · apply pairwise_append_lt
        · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab => by omega)
        · simp; omega
        · intro a ha b hb; simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with ⟨y, hy, rfl⟩; rcases hb with rfl | rfl <;> omega
      · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab => by omega)
      · intro a ha b hb; simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases hb with ⟨z, hz, rfl⟩; rcases ha with ⟨y, hy, rfl⟩ | rfl | rfl <;> omega
    · simp; omega
    · intro a ha b hb; simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with (⟨y, hy, rfl⟩ | rfl | rfl) | ⟨y, hy, rfl⟩ <;> rcases hb with rfl | rfl | rfl <;> omega
  · intro j hj
    simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (((⟨y, hy, rfl⟩ | rfl | rfl) | ⟨y, hy, rfl⟩) | rfl | rfl | rfl) <;> omega

private lemma H3RowJs_mem_iff (n k j : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hj : j < n) :
    j ∈ H3RowJs n k ↔
      let d := (n + n - 3 - j) % n
      let h := (n + 1) / 2
      let t := (k - 5) / 4
      d = 0 ∨ d = n - 1 ∨ d = 1 ∨ d = h - 1 ∨ d = h ∨
      (2 ≤ d ∧ d ≤ 2 * t + 1) ∨ (h + 1 ≤ d ∧ d ≤ h + 2 * t) := by
  unfold H3RowJs
  dsimp only
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hmod : (n + n - 3 - j) % n = if j ≤ n - 3 then n - 3 - j else if j = n - 2 then n - 1 else n - 2 := by
    split_ifs with h1 h2
    · rw [show n + n - 3 - j = n + (n - 3 - j) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [h2, show n + n - 3 - (n - 2) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · have hj1 : j = n - 1 := by omega
      rw [hj1, show n + n - 3 - (n - 1) = n - 2 by omega, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((⟨y, hy, rfl⟩ | rfl | rfl) | ⟨y, hy, rfl⟩) | rfl | rfl | rfl)
    · rw [if_pos (by omega)]; right; right; right; right; right; right; omega
    · rw [if_pos (by omega)]; right; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; left; omega
    · rw [if_pos (by omega)]; left; omega
    · rw [if_neg (by omega), if_pos rfl]; right; left; rfl
  · intro hd
    split_ifs at hd with h1 h2
    · rcases hd with h0 | h0 | h0 | h0 | h0 | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · right; right; left; omega
      · omega
      · right; left; omega
      · left; left; right; right; omega
      · left; left; right; left; omega
      · left; right; exact ⟨j - (n - 4 - 2 * t), by omega, by omega⟩
      · left; left; left; exact ⟨j - (h - 4 - 2 * t), by omega, by omega⟩
    · right; right; right; exact h2
    · rcases hd with h0 | h0 | h0 | h0 | h0 | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

private def H3RowBase2 (n r : ℕ) : ℤ × ℤ :=
  let h := (n + 1) / 2
  let b1 : ℤ :=
    if r = 1 then 2 * (n : ℤ) + 2
    else if r = h then 2 * (n : ℤ) + 1
    else if r ≤ h - 1 then 3 * (n : ℤ) - 1 - 2 * ((r - 2 : ℕ) : ℤ)
    else (n : ℤ) + 1 + 2 * ((r - h - 1 : ℕ) : ℤ)
  let b2 : ℤ :=
    if r = h then -2 * (n : ℤ) + 1
    else if r = n then -2 * (n : ℤ)
    else if r ≤ h - 1 then -3 * (n : ℤ) + 2 * ((r - 1 : ℕ) : ℤ)
    else -((n : ℤ) + 2) - 2 * ((r - h - 1 : ℕ) : ℤ)
  (b1, b2)

private def H3RowBase3 (n r : ℕ) : ℤ × ℤ × ℤ :=
  let h := (n + 1) / 2
  let q := (n - 3) / 4
  let b3 : ℤ :=
    if r = 1 then -5 * (n : ℤ) + 1
    else if r = 2 then -3 * (n : ℤ) - 3
    else if r = n then -3 * (n : ℤ) - 1
    else if r ≤ h then
      if r % 2 = 1 then -(4 * (n : ℤ) + 1) - (((r - 3) / 2 : ℕ) : ℤ)
      else -(3 * (n : ℤ) + 4) - (((r - 4) / 2 : ℕ) : ℤ)
    else
      if (r - h) % 2 = 1 then -(4 * (n : ℤ) - (q : ℤ)) + (((r - h - 1) / 2 : ℕ) : ℤ)
      else -(5 * (n : ℤ) - (q : ℤ) - 3) + (((r - h - 2) / 2 : ℕ) : ℤ)
  let b4 : ℤ :=
    if r = 1 then (n : ℤ) - 1
    else if r = 2 then -(n : ℤ) + 2
    else if r ≤ h - 1 then -(n : ℤ) + (r : ℤ)
    else if r = h then -(n : ℤ)
    else if r ≤ n - 2 then (n : ℤ) - (r : ℤ)
    else if r = n - 1 then -(h : ℤ) + 1
    else 1
  let b5 : ℤ :=
    if r = 1 then 5 * (n : ℤ) - 2
    else if r = n - 1 then 5 * (n : ℤ)
    else if r = n then 3 * (n : ℤ) + 2
    else if r ≤ h - 1 then
      if r % 2 = 0 then 4 * (n : ℤ) - (((r - 2) / 2 : ℕ) : ℤ)
      else 5 * (n : ℤ) - 3 - (((r - 3) / 2 : ℕ) : ℤ)
    else if r = h then 4 * (n : ℤ) + (q : ℤ) + 1
    else
      if (r - h) % 2 = 0 then 4 * (n : ℤ) + (q : ℤ) + 1 + (((r - h) / 2 : ℕ) : ℤ)
      else 3 * (n : ℤ) + (q : ℤ) + 4 + (((r - h - 1) / 2 : ℕ) : ℤ)
  (b3, b4, b5)

private def H3RowList (n k r : ℕ) : List ℤ :=
  let t := (k - 5) / 4
  let a1 := (List.range t).flatMap fun s =>
    let je := (r + n - 2 - 2 * (t - s)) % n
    let jo := (r + n - 1 - 2 * (t - s)) % n
    [3 * (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 2 * (je : ℤ),
     -(n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 2 - 2 * (jo : ℤ)]
  let b12 := H3RowBase2 n r
  let a2 := (List.range t).flatMap fun s =>
    let je := (r + n - 2 - 2 * (t - s)) % n
    let jo := (r + n - 1 - 2 * (t - s)) % n
    [-3 * (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 1 - 2 * (je : ℤ),
     (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 1 + 2 * (jo : ℤ)]
  let b345 := H3RowBase3 n r
  a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2]

private lemma H3_row_filterMap_rotate (n k : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (r : Fin n) :
    ((List.finRange n).rotate ((r.val + 3) % n)).filterMap (fun c => H3 n k r c) =
      H3RowList n k (r.val + 1) := by
  have hn : 15 ≤ n := by omega
  rw [filterMap_finRange_rotate n ((r.val + 3) % n) (by omega) (Nat.mod_lt _ (by omega))]
  have hsorted := H3RowJs_sorted n k hn4 hk4 hk13 hkn
  let val : ℕ → ℤ := fun j => (H3 n k r ⟨((r.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩).getD 0
  have hd_eq : ∀ j < n, ((r.val + 1) + n - ((((r.val + 3) % n + j) % n) + 1)) % n = (n + n - 3 - j) % n := by
    intro j hj
    rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 3 - j = n + n - 3 - j by omega]
  have hmem : ∀ j < n, H3 n k r ⟨((r.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩ =
      if j ∈ H3RowJs n k then some (val j) else none := by
    intro j hj
    have his := H3Raw_isSome_iff n k (r.val + 1) ((((r.val + 3) % n + j) % n) + 1)
      hn4 hk4 hk13 hkn ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt ((r.val + 3) % n + j) (show 0 < n by omega); omega⟩
    have hjm := H3RowJs_mem_iff n k j hn4 hk4 hk13 hkn hj
    change (H3 n k r ⟨((r.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩).isSome ↔ _ at his
    dsimp only at his hjm
    rw [hd_eq j hj] at his
    by_cases h : j ∈ H3RowJs n k
    · rw [if_pos h]
      have hs := his.mpr (hjm.mp h)
      cases hopt : H3 n k r ⟨((r.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩ with
      | none => rw [hopt] at hs; cases hs
      | some v => dsimp only [val]; rw [hopt]; rfl
    · rw [if_neg h]
      have hns : ¬ (H3 n k r ⟨((r.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩).isSome :=
        fun hs => h (hjm.mpr (his.mp hs))
      cases hopt : H3 n k r ⟨((r.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩ with
      | none => rfl
      | some v => rw [hopt] at hns; exact absurd rfl hns
  rw [filterMap_range_eq_of_sorted n (H3RowJs n k) hsorted.1 hsorted.2 _ val hmem]
  unfold H3RowJs H3RowList
  dsimp only
  simp only [List.map_append, List.map_cons, List.map_nil]
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hA1 : ((List.range (2 * t)).map (· + (h - 4 - 2 * t))).map val =
      (List.range t).flatMap fun s =>
        [3 * (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 2 * (((r.val + 1 + n - 2 - 2 * (t - s)) % n : ℕ) : ℤ),
         -(n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 2 - 2 * (((r.val + 1 + n - 1 - 2 * (t - s)) % n : ℕ) : ℤ)] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, flatMap_pair_length]) fun idx h1 h2 => ?_
    have hidx : idx < 2 * t := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, flatMap_pair_getElem t _ _ idx h2]
    have hd : ((r.val + 1) + n - ((((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n) + 1)) % n = h + 2 * t - idx := by
      rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 3 - (idx + (h - 4 - 2 * t)) = n + (h + 2 * t - idx) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hnb : H3Base n (r.val + 1) ((((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n) + 1) = none := by
      cases hB : H3Base n (r.val + 1) ((((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n) + 1) with
      | none => rfl
      | some _ =>
        have hb := (H3Base_isSome_iff n (r.val + 1) ((((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n) + 1) hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt ((r.val + 3) % n + (idx + (h - 4 - 2 * t))) (show 0 < n by omega); omega⟩).mp (by rw [hB]; rfl)
        dsimp only at hb; rw [hd] at hb; omega
    dsimp only [val, H3, H3Raw]
    rw [hnb]; dsimp only
    rw [hd, if_neg (by omega), if_pos (by omega)]
    by_cases hev : idx % 2 = 0
    · rw [if_neg (by omega), if_pos hev]
      simp only [Option.getD_some]
      have hi_eq : (h + 2 * t - idx - h) / 2 = t - idx / 2 := by omega
      have hj_eq : ((((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n) + 1 + n - h - 1) % n =
          (r.val + 1 + n - 2 - 2 * (t - idx / 2)) % n := by
        rw [show ((((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n) + 1 + n - h - 1) =
              ((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n + (n - h) by omega,
            Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
        congr 1; omega
      rw [hi_eq, hj_eq]
    · rw [if_pos (by omega), if_neg hev]
      simp only [Option.getD_some]
      have hi_eq : (h + 2 * t - idx - h + 1) / 2 = t - idx / 2 := by omega
      have hj_eq : ((((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n) + 1 + n - h - 1) % n =
          (r.val + 1 + n - 1 - 2 * (t - idx / 2)) % n := by
        rw [show ((((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n) + 1 + n - h - 1) =
              ((r.val + 3) % n + (idx + (h - 4 - 2 * t))) % n + (n - h) by omega,
            Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
        congr 1; omega
      rw [hi_eq, hj_eq]
  have hA2 : ((List.range (2 * t)).map (· + (n - 4 - 2 * t))).map val =
      (List.range t).flatMap fun s =>
        [-3 * (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 1 - 2 * (((r.val + 1 + n - 2 - 2 * (t - s)) % n : ℕ) : ℤ),
         (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 1 + 2 * (((r.val + 1 + n - 1 - 2 * (t - s)) % n : ℕ) : ℤ)] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, flatMap_pair_length]) fun idx h1 h2 => ?_
    have hidx : idx < 2 * t := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, flatMap_pair_getElem t _ _ idx h2]
    have hd : ((r.val + 1) + n - ((((r.val + 3) % n + (idx + (n - 4 - 2 * t))) % n) + 1)) % n = 2 * t + 1 - idx := by
      rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 3 - (idx + (n - 4 - 2 * t)) = n + (2 * t + 1 - idx) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hnb : H3Base n (r.val + 1) ((((r.val + 3) % n + (idx + (n - 4 - 2 * t))) % n) + 1) = none := by
      cases hB : H3Base n (r.val + 1) ((((r.val + 3) % n + (idx + (n - 4 - 2 * t))) % n) + 1) with
      | none => rfl
      | some _ =>
        have hb := (H3Base_isSome_iff n (r.val + 1) ((((r.val + 3) % n + (idx + (n - 4 - 2 * t))) % n) + 1) hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt ((r.val + 3) % n + (idx + (n - 4 - 2 * t))) (show 0 < n by omega); omega⟩).mp (by rw [hB]; rfl)
        dsimp only at hb; rw [hd] at hb; omega
    dsimp only [val, H3, H3Raw]
    rw [hnb]; dsimp only
    rw [hd, if_pos (by omega)]
    by_cases hev : idx % 2 = 0
    · rw [if_neg (by omega), if_pos hev]
      simp only [Option.getD_some]
      have hi_eq : (2 * t + 1 - idx - 1) / 2 = t - idx / 2 := by omega
      have hc_eq : (((r.val + 3) % n + (idx + (n - 4 - 2 * t))) % n) =
          (r.val + 1 + n - 2 - 2 * (t - idx / 2)) % n := by
        rw [Nat.mod_add_mod]; congr 1; omega
      simp only [Nat.add_sub_cancel, hi_eq, hc_eq]
    · rw [if_pos (by omega), if_neg hev]
      simp only [Option.getD_some]
      have hi_eq : (2 * t + 1 - idx) / 2 = t - idx / 2 := by omega
      have hc_eq : (((r.val + 3) % n + (idx + (n - 4 - 2 * t))) % n) =
          (r.val + 1 + n - 1 - 2 * (t - idx / 2)) % n := by
        rw [Nat.mod_add_mod]; congr 1; omega
      simp only [Nat.add_sub_cancel, hi_eq, hc_eq]
  have hb1 : val (h - 4) = (H3RowBase2 n (r.val + 1)).1 := by
    dsimp only [val, H3, H3Raw, H3Base, H3RowBase2]
    have hd : ((r.val + 1) + n - ((((r.val + 3) % n + (h - 4)) % n) + 1)) % n = h := by
      rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 3 - (h - 4) = n + h by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hd, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
  have hb2 : val (h - 3) = (H3RowBase2 n (r.val + 1)).2 := by
    dsimp only [val, H3, H3Raw, H3Base, H3RowBase2]
    have hd : ((r.val + 1) + n - ((((r.val + 3) % n + (h - 3)) % n) + 1)) % n = h - 1 := by
      rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 3 - (h - 3) = n + (h - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hd, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
  have hb3 : val (n - 4) = (H3RowBase3 n (r.val + 1)).1 := by
    dsimp only [val, H3, H3Raw, H3Base, H3RowBase3]
    have hd : ((r.val + 1) + n - ((((r.val + 3) % n + (n - 4)) % n) + 1)) % n = 1 := by
      rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 3 - (n - 4) = n + 1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hd, if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
  have hb4 : val (n - 3) = (H3RowBase3 n (r.val + 1)).2.1 := by
    dsimp only [val, H3, H3Raw, H3Base, H3RowBase3]
    have hd : ((r.val + 1) + n - ((((r.val + 3) % n + (n - 3)) % n) + 1)) % n = 0 := by
      rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 3 - (n - 3) = n by omega, Nat.mod_self]
    rw [hd, if_pos rfl]; rfl
  have hb5 : val (n - 2) = (H3RowBase3 n (r.val + 1)).2.2 := by
    dsimp only [val, H3, H3Raw, H3Base, H3RowBase3]
    have hd : ((r.val + 1) + n - ((((r.val + 3) % n + (n - 2)) % n) + 1)) % n = n - 1 := by
      rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 3 - (n - 2) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hd, if_neg (by omega), if_pos rfl]; rfl
  rw [hA1, hA2, hb1, hb2, hb3, hb4, hb5]

private lemma H3RowBase_props (n r : ℕ) (hn : 15 ≤ n) (hn4 : n % 4 = 3) (hr : 1 ≤ r ∧ r ≤ n) :
    let b12 := H3RowBase2 n r
    let b345 := H3RowBase3 n r
    let δ := b12.1 + b12.2
    b12.1 + b12.2 + b345.1 + b345.2.1 + b345.2.2 = 0 ∧
    (n : ℤ) + 1 ≤ b12.1 ∧ b12.1 ≤ 3 * (n : ℤ) - 1 ∧
    -(n : ℤ) + 2 ≤ δ ∧ δ ≤ 2 ∧ δ ≠ 0 ∧
    (2 ≤ r ∧ r ≤ (n + 1) / 2 - 1 → δ = 1) ∧
    (r = 1 → δ + b345.1 = -6 * (n : ℤ) + 3 ∧ δ + b345.1 + b345.2.1 = -5 * (n : ℤ) + 2) ∧
    (2 ≤ r → -5 * (n : ℤ) + 1 ≤ δ + b345.1 ∧ δ + b345.1 ≤ -3 * (n : ℤ) - 2 ∧
             -5 * (n : ℤ) ≤ δ + b345.1 + b345.2.1 ∧ δ + b345.1 + b345.2.1 ≤ -3 * (n : ℤ) - 2 ∧
             (r ≠ n - 1 → -5 * (n : ℤ) + 1 ≤ δ + b345.1 + b345.2.1)) ∧
    b345.2.1 ≠ 0 := by
  unfold H3RowBase2 H3RowBase3
  dsimp only
  have hcases : r = 1 ∨ r = 2 ∨ (3 ≤ r ∧ r ≤ (n + 1) / 2 - 1) ∨ r = (n + 1) / 2 ∨
      ((n + 1) / 2 + 1 ≤ r ∧ r ≤ n - 2) ∨ r = n - 1 ∨ r = n := by omega
  rcases hcases with rfl | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | hrn
  · simp only [show ¬ (1 = (n + 1) / 2) by omega, show ¬ (1 = n) by omega, show 1 ≤ (n + 1) / 2 - 1 by omega, ↓reduceIte]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h => by omega,
      fun _ => ⟨by omega, by omega⟩, fun h => by omega, by omega⟩
  · simp only [show ¬ (2 = 1) by omega, show ¬ (2 = (n + 1) / 2) by omega, show ¬ (2 = n) by omega,
      show 2 ≤ (n + 1) / 2 - 1 by omega, show ¬ (2 = n - 1) by omega, show 2 % 2 = 0 by omega, ↓reduceIte]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega,
      False.elim, fun _ => ⟨by omega, by omega, by omega, by omega, fun _ => by omega⟩, by omega⟩
  · simp only [show ¬ (r = 1) by omega, show ¬ (r = 2) by omega, show ¬ (r = (n + 1) / 2) by omega,
      show ¬ (r = n) by omega, show ¬ (r = n - 1) by omega, show r ≤ (n + 1) / 2 - 1 by omega,
      show r ≤ (n + 1) / 2 by omega, ↓reduceIte]
    split_ifs <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega,
        False.elim, fun _ => ⟨by omega, by omega, by omega, by omega, fun _ => by omega⟩, by omega⟩
  · simp only [show ¬ ((n + 1) / 2 = 1) by omega, show ¬ ((n + 1) / 2 = 2) by omega,
      show ¬ ((n + 1) / 2 = n) by omega, show ¬ ((n + 1) / 2 = n - 1) by omega,
      show ¬ ((n + 1) / 2 ≤ (n + 1) / 2 - 1) by omega, show (n + 1) / 2 ≤ (n + 1) / 2 by omega,
      show (n + 1) / 2 % 2 = 0 by omega, ↓reduceIte]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h => False.elim h.2,
      False.elim, fun _ => ⟨by omega, by omega, by omega, by omega, fun _ => by omega⟩, by omega⟩
  · simp only [show ¬ (r = 1) by omega, show ¬ (r = 2) by omega, show ¬ (r = (n + 1) / 2) by omega,
      show ¬ (r = n) by omega, show ¬ (r = n - 1) by omega, show ¬ (r ≤ (n + 1) / 2 - 1) by omega,
      show ¬ (r ≤ (n + 1) / 2) by omega, show r ≤ n - 2 by omega, ↓reduceIte]
    split_ifs <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h => False.elim h.2,
        False.elim, fun _ => ⟨by omega, by omega, by omega, by omega, fun _ => by omega⟩, by omega⟩
  · simp only [show ¬ (n - 1 = 1) by omega, show ¬ (n - 1 = 2) by omega, show ¬ (n - 1 = (n + 1) / 2) by omega,
      show ¬ (n - 1 = n) by omega, show ¬ (n - 1 ≤ (n + 1) / 2 - 1) by omega, show ¬ (n - 1 ≤ (n + 1) / 2) by omega,
      show ¬ (n - 1 ≤ n - 2) by omega, show ¬ ((n - 1 - (n + 1) / 2) % 2 = 1) by omega, ↓reduceIte]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h => False.elim h.2,
      False.elim, fun _ => ⟨by omega, by omega, by omega, by omega, fun h => absurd rfl h⟩, by omega⟩
  · rw [hrn]
    simp only [show ¬ (n = 1) by omega, show ¬ (n = 2) by omega, show ¬ (n = (n + 1) / 2) by omega,
      show ¬ (n = n - 1) by omega, show ¬ (n ≤ (n + 1) / 2 - 1) by omega,
      show ¬ (n ≤ n - 2) by omega, ↓reduceIte]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun h => False.elim h.2,
      False.elim, fun _ => ⟨by omega, by omega, by omega, by omega, fun _ => by omega⟩, by omega⟩

private lemma H3RowList_hps (n k r : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    let t := (k - 5) / 4
    let je : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
    let jo : ℕ → ℕ := fun s => (r + n - 1 - 2 * (t - s)) % n
    let b12 := H3RowBase2 n r
    let b345 := H3RowBase3 n r
    let δ := b12.1 + b12.2
    let s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
    (H3RowList n k r).length = k ∧
    (H3RowList n k r).sum = 0 ∧
    (∀ s < t, (je s = n - 1 ↔ s = s0) ∧ (jo s = if je s = n - 1 then 0 else je s + 1) ∧ je s < n ∧ jo s < n) ∧
    (∀ s < t, (if s0 < s then 2 * (n : ℤ) else 0) + 2 * (je s : ℤ) =
      if s0 < t then 2 * (n : ℤ) + 2 * (r : ℤ) - 4 - 4 * ((t - s : ℕ) : ℤ) else 2 * (je s : ℤ)) ∧
    (∀ p < k,
      let S := ((H3RowList n k r).take (p + 1)).sum
      if p < 2 * t then
        let s := p / 2
        if p % 2 = 0 then
          S = (s : ℤ) * (2 * (n : ℤ) - 2) + (if s0 < s then 2 * (n : ℤ) else 0) +
            3 * (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 2 * (je s : ℤ)
        else
          S = ((s + 1 : ℕ) : ℤ) * (2 * (n : ℤ) - 2) + if s0 < s + 1 then 2 * (n : ℤ) else 0
      else if p = 2 * t then
        S = (t : ℤ) * (2 * (n : ℤ) - 2) + (if s0 < t then 2 * (n : ℤ) else 0) + b12.1
      else if p = 2 * t + 1 then
        S = (t : ℤ) * (2 * (n : ℤ) - 2) + (if s0 < t then 2 * (n : ℤ) else 0) + δ
      else if p < 4 * t + 2 then
        let q := p - (2 * t + 2)
        let s := q / 2
        if q % 2 = 0 then
          S = ((t - s : ℕ) : ℤ) * (2 * (n : ℤ) - 2) +
            ((if s0 < t then 2 * (n : ℤ) else 0) - (if s0 < s then 2 * (n : ℤ) else 0)) + δ -
            3 * (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 1 - 2 * (je s : ℤ)
        else
          S = ((t - 1 - s : ℕ) : ℤ) * (2 * (n : ℤ) - 2) +
            ((if s0 < t then 2 * (n : ℤ) else 0) - (if s0 < s + 1 then 2 * (n : ℤ) else 0)) + δ
      else if p = 4 * t + 2 then S = δ + b345.1
      else if p = 4 * t + 3 then S = δ + b345.1 + b345.2.1
      else S = 0) := by
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 1 ≤ h - 2 := by omega
  set je : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
  set jo : ℕ → ℕ := fun s => (r + n - 1 - 2 * (t - s)) % n
  set f1 : ℕ → ℤ := fun s => 3 * (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 2 * (je s : ℤ)
  set g1 : ℕ → ℤ := fun s => -(n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 2 - 2 * (jo s : ℤ)
  set a1 := (List.range t).flatMap fun s => [f1 s, g1 s]
  set b12 := H3RowBase2 n r
  set f2 : ℕ → ℤ := fun s => -3 * (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 1 - 2 * (je s : ℤ)
  set g2 : ℕ → ℤ := fun s => (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 1 + 2 * (jo s : ℤ)
  set a2 := (List.range t).flatMap fun s => [f2 s, g2 s]
  set b345 := H3RowBase3 n r
  have hLdef : H3RowList n k r = a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2] := rfl
  have ha1_len : a1.length = 2 * t := flatMap_pair_length t f1 g1
  have ha2_len : a2.length = 2 * t := flatMap_pair_length t f2 g2
  -- Unique jump index `s0`: `je s = n - 1` iff `s = s0` (for `s < t`)!
  set s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
  have hje_jo : ∀ s < t, (je s = n - 1 ↔ s = s0) ∧
      (jo s = if je s = n - 1 then 0 else je s + 1) ∧
      je s < n ∧ jo s < n := by
    intro s hs
    have h1 : je s < n := Nat.mod_lt _ (by omega)
    have h2 : jo s < n := Nat.mod_lt _ (by omega)
    have hstep : jo s = (je s + 1) % n := by
      dsimp only [je, jo]; rw [Nat.mod_add_mod]; congr 1; omega
    have hjo : jo s = if je s = n - 1 then 0 else je s + 1 := by
      rw [hstep]; split_ifs with hlast
      · rw [hlast, show n - 1 + 1 = n by omega, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hiff : je s = n - 1 ↔ s = s0 := by
      dsimp only [je, s0]
      rw [mod_lt_two_mul (by omega)]
      split_ifs <;> omega
    exact ⟨hiff, hjo, h1, h2⟩
  have hfg1 : ∀ s < t, f1 s + g1 s = (2 * (n : ℤ) - 2) + if s = s0 then 2 * (n : ℤ) else 0 := by
    intro s hs
    obtain ⟨hiff, hjo, _, _⟩ := hje_jo s hs
    dsimp only [f1, g1]
    rw [hjo]; by_cases hs0 : s = s0
    · rw [if_pos hs0, if_pos (hiff.mpr hs0)]; have hje := hiff.mpr hs0; rw [hje]; push_cast; omega
    · rw [if_neg hs0, if_neg (fun h => hs0 (hiff.mp h))]; push_cast; ring
  have hfg2 : ∀ s < t, f2 s + g2 s = -(2 * (n : ℤ) - 2) + if s = s0 then -2 * (n : ℤ) else 0 := by
    intro s hs
    obtain ⟨hiff, hjo, _, _⟩ := hje_jo s hs
    dsimp only [f2, g2]
    rw [hjo]; by_cases hs0 : s = s0
    · rw [if_pos hs0, if_pos (hiff.mpr hs0)]; have hje := hiff.mpr hs0; rw [hje]; push_cast; omega
    · rw [if_neg hs0, if_neg (fun h => hs0 (hiff.mp h))]; push_cast; ring
  have hsum1_prefix : ∀ m ≤ t,
      (∑ s ∈ Finset.range m, (f1 s + g1 s)) =
        (m : ℤ) * (2 * (n : ℤ) - 2) + if s0 < m then 2 * (n : ℤ) else 0 := by
    intro m hm
    rw [Finset.sum_congr rfl (fun s hs => hfg1 s (by have := Finset.mem_range.mp hs; omega))]
    exact sum_range_const_add_point m (2 * (n : ℤ) - 2) (2 * (n : ℤ)) s0
  have hsum2_prefix : ∀ m ≤ t,
      (∑ s ∈ Finset.range m, (f2 s + g2 s)) =
        (m : ℤ) * -(2 * (n : ℤ) - 2) + if s0 < m then -2 * (n : ℤ) else 0 := by
    intro m hm
    rw [Finset.sum_congr rfl (fun s hs => hfg2 s (by have := Finset.mem_range.mp hs; omega))]
    exact sum_range_const_add_point m (-(2 * (n : ℤ) - 2)) (-2 * (n : ℤ)) s0
  have ha1_sum : a1.sum = (t : ℤ) * (2 * (n : ℤ) - 2) + if s0 < t then 2 * (n : ℤ) else 0 := by
    rw [flatMap_pair_sum]; exact hsum1_prefix t le_rfl
  have ha2_sum : a2.sum = -((t : ℤ) * (2 * (n : ℤ) - 2) + if s0 < t then 2 * (n : ℤ) else 0) := by
    rw [flatMap_pair_sum, hsum2_prefix t le_rfl]; split_ifs <;> ring
  have hbp := H3RowBase_props n r hn hn4 hr
  dsimp only at hbp
  set δ := b12.1 + b12.2
  have hlen : (H3RowList n k r).length = k := by
    rw [hLdef]; simp only [List.length_append, List.length_cons, List.length_nil, ha1_len, ha2_len]; omega
  have hsum : (H3RowList n k r).sum = 0 := by
    rw [hLdef]; simp only [List.sum_append, List.sum_cons, List.sum_nil, ha1_sum, ha2_sum]; linarith [hbp.1]
  have hjump_exact : ∀ s < t,
      (if s0 < s then 2 * (n : ℤ) else 0) + 2 * (je s : ℤ) =
        if s0 < t then 2 * (n : ℤ) + 2 * (r : ℤ) - 4 - 4 * ((t - s : ℕ) : ℤ)
        else 2 * (je s : ℤ) := by
    intro s hs
    by_cases hs0t : s0 < t
    · rw [if_pos hs0t]
      have hodd : r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 := by
        dsimp only [s0] at hs0t; split_ifs at hs0t with hc; exact hc; omega
      have hs0_eq : s0 = t - (r - 1) / 2 := by dsimp only [s0]; exact if_pos hodd
      by_cases hlt : s0 < s
      · rw [if_pos hlt]
        have hje_eq : je s = r - 2 - 2 * (t - s) := by
          dsimp only [je]; rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
        rw [hje_eq]; omega
      · rw [if_neg hlt]
        have hje_eq : je s = r + n - 2 - 2 * (t - s) := by
          dsimp only [je]; exact Nat.mod_eq_of_lt (by omega)
        rw [hje_eq]; omega
    · rw [if_neg hs0t, if_neg (by omega), zero_add]
  refine ⟨hlen, hsum, hje_jo, hjump_exact, ?_⟩
  intro p hp
  dsimp only
  rw [hLdef]
  by_cases h1 : p < 2 * t
  · rw [if_pos h1]
    by_cases h2 : p % 2 = 0
    · rw [if_pos h2]
      rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
          List.take_append_of_le_length (by simp [ha1_len]; omega),
          List.take_append_of_le_length (by omega), flatMap_pair_take_sum t f1 g1 p h1, if_pos h2,
          hsum1_prefix (p / 2) (by omega)]
      dsimp only [f1]; ring
    · rw [if_neg h2]
      rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
          List.take_append_of_le_length (by simp [ha1_len]; omega),
          List.take_append_of_le_length (by omega), flatMap_pair_take_sum t f1 g1 p h1, if_neg h2,
          ← Finset.sum_range_succ, hsum1_prefix (p / 2 + 1) (by omega)]
  · rw [if_neg h1]
    by_cases h3 : p = 2 * t
    · rw [if_pos h3, h3, List.take_append_of_le_length (by simp [ha1_len, ha2_len]),
          List.take_append_of_le_length (by simp [ha1_len]),
          List.take_append, List.take_of_length_le (by omega), ha1_len, show 2 * t + 1 - 2 * t = 1 by omega]
      simp [ha1_sum, s0]
    · rw [if_neg h3]
      by_cases h4 : p = 2 * t + 1
      · rw [if_pos h4, h4, List.take_append_of_le_length (by simp [ha1_len, ha2_len]),
            List.take_append_of_le_length (by simp [ha1_len]),
            List.take_append, List.take_of_length_le (by omega), ha1_len, show 2 * t + 1 + 1 - 2 * t = 2 by omega]
        simp [ha1_sum, s0]
      · rw [if_neg h4]
        by_cases h5 : p < 4 * t + 2
        · rw [if_pos h5]
          set q := p - (2 * t + 2)
          by_cases h6 : q % 2 = 0
          · rw [if_pos h6]
            rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
                List.take_append, List.take_of_length_le (by simp [ha1_len]; omega)]
            have hlen12 : (a1 ++ [b12.1, b12.2]).length = 2 * t + 2 := by simp [ha1_len]
            rw [hlen12, show p + 1 - (2 * t + 2) = q + 1 by omega,
                List.sum_append, List.sum_append, ha1_sum, flatMap_pair_take_sum t f2 g2 q (by omega), if_pos h6,
                hsum2_prefix (q / 2) (by omega)]
            simp only [List.sum_cons, List.sum_nil, add_zero]
            have hsub : ((t - q / 2 : ℕ) : ℤ) = (t : ℤ) - ((q / 2 : ℕ) : ℤ) := by omega
            dsimp only [f2, δ]; rw [hsub]; split_ifs <;> ring
          · rw [if_neg h6]
            rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
                List.take_append, List.take_of_length_le (by simp [ha1_len]; omega)]
            have hlen12 : (a1 ++ [b12.1, b12.2]).length = 2 * t + 2 := by simp [ha1_len]
            rw [hlen12, show p + 1 - (2 * t + 2) = q + 1 by omega,
                List.sum_append, List.sum_append, ha1_sum, flatMap_pair_take_sum t f2 g2 q (by omega), if_neg h6,
                ← Finset.sum_range_succ, hsum2_prefix (q / 2 + 1) (by omega)]
            simp only [List.sum_cons, List.sum_nil, add_zero]
            have hsub : ((t - 1 - q / 2 : ℕ) : ℤ) = (t : ℤ) - ((q / 2 + 1 : ℕ) : ℤ) := by omega
            rw [hsub]; split_ifs <;> ring
        · rw [if_neg h5]
          by_cases h7 : p = 4 * t + 2
          · rw [if_pos h7, h7, List.take_append, List.take_of_length_le (by simp [ha1_len, ha2_len]; omega)]
            have hlen3 : (a1 ++ [b12.1, b12.2] ++ a2).length = 4 * t + 2 := by simp [ha1_len, ha2_len]; omega
            rw [hlen3, show 4 * t + 2 + 1 - (4 * t + 2) = 1 by omega]
            simp [ha1_sum, ha2_sum]; ring
          · rw [if_neg h7]
            by_cases h8 : p = 4 * t + 3
            · rw [if_pos h8, h8, List.take_append, List.take_of_length_le (by simp [ha1_len, ha2_len]; omega)]
              have hlen3 : (a1 ++ [b12.1, b12.2] ++ a2).length = 4 * t + 2 := by simp [ha1_len, ha2_len]; omega
              rw [hlen3, show 4 * t + 3 + 1 - (4 * t + 2) = 2 by omega]
              simp [ha1_sum, ha2_sum]; ring
            · rw [if_neg h8]
              have hp_last : p + 1 = (a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2]).length := by
                simp [ha1_len, ha2_len]; omega
              rw [hp_last, List.take_length, ← hLdef]; exact hsum

private def H3RowZone (t : ℕ) (δ : ℤ) (p : ℕ) : ℕ :=
  if p = 4 * t + 4 then 0
  else if (p < 2 * t ∧ p % 2 = 1) ∨ p = 2 * t + 1 ∨
          (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 1 ∧ ¬ (p = 4 * t + 1 ∧ δ < 0)) then 1
  else if p = 2 * t then 2
  else if p < 2 * t ∧ p % 2 = 0 then 3
  else if 2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0 then 4
  else if p = 4 * t + 2 ∨ p = 4 * t + 3 then 5
  else 6

private lemma H3RowZone_eq_1a {t p : ℕ} {δ : ℤ} (h1 : p < 2 * t) (h2 : p % 2 = 1) : H3RowZone t δ p = 1 := by
  unfold H3RowZone; rw [if_neg (by omega), if_pos (Or.inl ⟨h1, h2⟩)]
private lemma H3RowZone_eq_1b {t p : ℕ} {δ : ℤ} (h : p = 2 * t + 1) : H3RowZone t δ p = 1 := by
  unfold H3RowZone; rw [if_neg (by omega), if_pos (Or.inr (Or.inl h))]
private lemma H3RowZone_eq_1c {t p : ℕ} {δ : ℤ} (h1 : 2 * t + 2 ≤ p) (h2 : p < 4 * t + 2)
    (h3 : (p - (2 * t + 2)) % 2 = 1) (h4 : ¬ (p = 4 * t + 1 ∧ δ < 0)) : H3RowZone t δ p = 1 := by
  unfold H3RowZone; rw [if_neg (by omega), if_pos (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩))]
private lemma H3RowZone_eq_2 {t p : ℕ} {δ : ℤ} (h : p = 2 * t) : H3RowZone t δ p = 2 := by
  unfold H3RowZone; rw [if_neg (by omega), if_neg (by omega), if_pos h]
private lemma H3RowZone_eq_3 {t p : ℕ} {δ : ℤ} (h1 : p < 2 * t) (h2 : p % 2 = 0) : H3RowZone t δ p = 3 := by
  unfold H3RowZone; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
private lemma H3RowZone_eq_4 {t p : ℕ} {δ : ℤ} (h1 : 2 * t + 2 ≤ p) (h2 : p < 4 * t + 2)
    (h3 : (p - (2 * t + 2)) % 2 = 0) : H3RowZone t δ p = 4 := by
  unfold H3RowZone; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2, h3⟩]
private lemma H3RowZone_eq_5 {t p : ℕ} {δ : ℤ} (h : p = 4 * t + 2 ∨ p = 4 * t + 3) : H3RowZone t δ p = 5 := by
  unfold H3RowZone; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
private lemma H3RowZone_eq_6 {t p : ℕ} {δ : ℤ} (ht : 1 ≤ t) (h1 : p = 4 * t + 1) (h2 : δ < 0) : H3RowZone t δ p = 6 := by
  unfold H3RowZone
  rw [if_neg (by omega),
      if_neg (fun h => h.elim (fun ⟨_, _⟩ => by omega) (fun h => h.elim (fun _ => by omega) (fun ⟨_, _, _, h4⟩ => h4 ⟨h1, h2⟩))),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
private lemma h3row_ne_last (t p : ℕ) (h : t - 1 - (p - (2 * t + 2)) / 2 ≠ 0) : p ≠ 4 * t + 1 := by omega

private lemma H3RowList_ev_bnds (n k r : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    let t := (k - 5) / 4
    let je : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
    let b12 := H3RowBase2 n r
    let δ := b12.1 + b12.2
    let s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
    let Tsum : ℤ := (t : ℤ) * (2 * (n : ℤ) - 2) + if s0 < t then 2 * (n : ℤ) else 0
    (∀ s < t,
      Tsum + 5 * (n : ℤ) + 2 ≤
        (s : ℤ) * (2 * (n : ℤ) - 2) + (if s0 < s then 2 * (n : ℤ) else 0) +
          3 * (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 2 * (je s : ℤ) ∧
      (s : ℤ) * (2 * (n : ℤ) - 2) + (if s0 < s then 2 * (n : ℤ) else 0) +
          3 * (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 2 * (je s : ℤ) ≤
        4 * (n : ℤ) * (t : ℤ) + 5 * (n : ℤ)) ∧
    (∀ s < t,
      let v := ((t - s : ℕ) : ℤ) * (2 * (n : ℤ) - 2) +
        ((if s0 < t then 2 * (n : ℤ) else 0) - (if s0 < s then 2 * (n : ℤ) else 0)) + δ -
        3 * (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 1 - 2 * (je s : ℤ);
      -2 * (n : ℤ) * (t : ℤ) - 2 * (t : ℤ) - 6 * (n : ℤ) + 3 ≤ v ∧
      v ≤ (if r = 1 then -8 * (n : ℤ) + 5 else if s0 < t then -5 * (n : ℤ) else -5 * (n : ℤ) - 1)) := by
  dsimp only
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 1 ≤ h - 2 := by omega
  set je : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
  set b12 := H3RowBase2 n r
  set δ := b12.1 + b12.2
  set s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
  have hbp := H3RowBase_props n r hn hn4 hr
  dsimp only at hbp
  obtain ⟨_, _, hje_jo, hjump_exact, _⟩ := H3RowList_hps n k r hn4 hk4 hk13 hkn hr
  dsimp only at hje_jo hjump_exact
  have hjump_del : s0 < t → δ = 1 := by
    intro hs0
    have hr_rng : 2 ≤ r ∧ r ≤ h - 1 := by dsimp only [s0] at hs0; split_ifs at hs0 with hodd <;> omega
    exact hbp.2.2.2.2.2.2.1 hr_rng
  set Tsum : ℤ := (t : ℤ) * (2 * (n : ℤ) - 2) + if s0 < t then 2 * (n : ℤ) else 0
  have hnz : (15 : ℤ) ≤ (n : ℤ) := by omega
  have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
  have h2t_n : 2 * (t : ℤ) + 1 ≤ (n : ℤ) / 2 := by omega
  have ha1_ev_lb : ∀ s < t,
      Tsum + 5 * (n : ℤ) + 2 ≤
        (s : ℤ) * (2 * (n : ℤ) - 2) + (if s0 < s then 2 * (n : ℤ) else 0) +
          3 * (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 2 * (je s : ℤ) ∧
      (s : ℤ) * (2 * (n : ℤ) - 2) + (if s0 < s then 2 * (n : ℤ) else 0) +
          3 * (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 2 * (je s : ℤ) ≤
        4 * (n : ℤ) * (t : ℤ) + 5 * (n : ℤ) := by
    intro s hs
    have hjlt : (0 : ℤ) ≤ (je s : ℤ) ∧ (je s : ℤ) ≤ (n : ℤ) - 1 := by
      have hjlt' := (hje_jo s hs).2.2.1; change je s < n at hjlt'; omega
    have hsz : (0 : ℤ) ≤ (s : ℤ) := by omega
    have hsub : ((t - s : ℕ) : ℤ) = (t : ℤ) - (s : ℤ) := by omega
    have hge1 : (1 : ℤ) ≤ (t : ℤ) - (s : ℤ) := by omega
    have hj_ex := hjump_exact s hs
    rw [hsub] at hj_ex ⊢
    constructor
    · by_cases hs0t : s0 < t
      · rw [if_pos hs0t] at hj_ex
        dsimp only [Tsum]; rw [if_pos hs0t]
        have hodd : (3 : ℤ) ≤ (r : ℤ) := by
          dsimp only [s0] at hs0t; split_ifs at hs0t with hc; omega; omega
        nlinarith only [hj_ex, hge1, hnz, htz, hsz, hodd, h2t_n]
      · dsimp only [Tsum]; rw [if_neg hs0t, if_neg (by omega)]
        nlinarith only [hjlt.1, hge1, hnz, htz, hsz]
    · by_cases hs0t : s0 < t
      · rw [if_pos hs0t] at hj_ex
        have hodd : (r : ℤ) ≤ 2 * (t : ℤ) + 1 := by
          dsimp only [s0] at hs0t; split_ifs at hs0t with hc; omega; omega
        nlinarith only [hj_ex, hge1, hnz, htz, hsz, hodd, h2t_n]
      · rw [if_neg (by omega)]
        nlinarith only [hjlt.2, hge1, hnz, htz, hsz]
  have ha2_ev_bnd : ∀ s < t,
      let v := ((t - s : ℕ) : ℤ) * (2 * (n : ℤ) - 2) +
        ((if s0 < t then 2 * (n : ℤ) else 0) - (if s0 < s then 2 * (n : ℤ) else 0)) + δ -
        3 * (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 1 - 2 * (je s : ℤ);
      -2 * (n : ℤ) * (t : ℤ) - 2 * (t : ℤ) - 6 * (n : ℤ) + 3 ≤ v ∧
      v ≤ (if r = 1 then -8 * (n : ℤ) + 5 else if s0 < t then -5 * (n : ℤ) else -5 * (n : ℤ) - 1) := by
    intro s hs
    dsimp only
    have hjlt : (0 : ℤ) ≤ (je s : ℤ) ∧ (je s : ℤ) ≤ (n : ℤ) - 1 := by
      have hjlt' := (hje_jo s hs).2.2.1; change je s < n at hjlt'; omega
    have hge1 : (1 : ℤ) ≤ ((t - s : ℕ) : ℤ) := by omega
    have hlet : ((t - s : ℕ) : ℤ) ≤ (t : ℤ) := by omega
    have hdb : -(n : ℤ) + 2 ≤ δ ∧ δ ≤ 2 := ⟨hbp.2.2.2.1, hbp.2.2.2.2.1⟩
    constructor
    · by_cases hs0t : s0 < t
      · have hd1 := hjump_del hs0t
        by_cases hlt : s0 < s
        · rw [if_pos hs0t, if_pos hlt]; nlinarith only [hd1, hjlt.2, hge1, hlet, hnz, htz]
        · rw [if_pos hs0t, if_neg hlt]; nlinarith only [hd1, hjlt.2, hge1, hlet, hnz, htz]
      · rw [if_neg hs0t, if_neg (by omega)]; nlinarith only [hdb.1, hjlt.2, hge1, hlet, hnz, htz]
    · by_cases hr1 : r = 1
      · rw [if_pos hr1]
        have hs0nt : ¬ (s0 < t) := by dsimp only [s0]; rw [if_neg (by omega)]; omega
        rw [if_neg hs0nt, if_neg (by omega)]
        have hd1 : δ = -(n : ℤ) + 2 := by
          dsimp only [δ, b12, H3RowBase2]; rw [hr1]; split_ifs <;> omega
        have hje1 : (je s : ℤ) = (n : ℤ) - 1 - 2 * ((t - s : ℕ) : ℤ) := by
          dsimp only [je]; rw [hr1, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hd1, hje1]; nlinarith only [hge1, hnz]
      · rw [if_neg hr1]
        by_cases hs0t : s0 < t
        · rw [if_pos hs0t, if_pos hs0t]
          have hd1 := hjump_del hs0t
          have hje_ex := hjump_exact s hs
          rw [if_pos hs0t] at hje_ex
          have hodd : (3 : ℤ) ≤ (r : ℤ) := by
            dsimp only [s0] at hs0t; split_ifs at hs0t with hc; omega; omega
          nlinarith only [hd1, hje_ex, hodd, hge1, hnz]
        · rw [if_neg hs0t, if_neg hs0t, if_neg (by omega)]
          nlinarith only [hdb.2, hjlt.1, hge1, hnz]
  exact ⟨ha1_ev_lb, ha2_ev_bnd⟩

private lemma H3RowList_hzbnd (n k r : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    let t := (k - 5) / 4
    let b12 := H3RowBase2 n r
    let δ := b12.1 + b12.2
    let s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
    let Tsum : ℤ := (t : ℤ) * (2 * (n : ℤ) - 2) + if s0 < t then 2 * (n : ℤ) else 0
    let M : ℕ := 2 * n * k + 1
    (∀ p < k, -(M : ℤ) < ((H3RowList n k r).take (p + 1)).sum ∧
        ((H3RowList n k r).take (p + 1)).sum < (M : ℤ)) ∧
    (∀ p < k,
      let R := repMod M ((H3RowList n k r).take (p + 1)).sum
      (H3RowZone t δ p = 0 → R = 0) ∧
      (H3RowZone t δ p = 1 → 1 ≤ R ∧ R ≤ Tsum + 2) ∧
      (H3RowZone t δ p = 2 → Tsum + (n : ℤ) + 1 ≤ R ∧ R ≤ Tsum + 3 * (n : ℤ) - 1) ∧
      (H3RowZone t δ p = 3 → Tsum + 5 * (n : ℤ) + 2 ≤ R ∧ R ≤ 4 * (n : ℤ) * (t : ℤ) + 5 * (n : ℤ)) ∧
      (H3RowZone t δ p = 4 → (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - 2 * (t : ℤ) - 6 * (n : ℤ) + 3 ≤ R ∧
        R ≤ (M : ℤ) + (if r = 1 then -8 * (n : ℤ) + 5 else if s0 < t then -5 * (n : ℤ) else -5 * (n : ℤ) - 1)) ∧
      (H3RowZone t δ p = 5 → (M : ℤ) + (if r = 1 then -6 * (n : ℤ) + 3 else if s0 < t then -5 * (n : ℤ) + 1 else -5 * (n : ℤ)) ≤ R ∧
        R ≤ (M : ℤ) - 3 * (n : ℤ) - 2) ∧
      (H3RowZone t δ p = 6 → (M : ℤ) - (n : ℤ) + 2 ≤ R ∧ R ≤ (M : ℤ) - 1)) := by
  dsimp only
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 1 ≤ h - 2 := by omega
  set je : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
  set b12 := H3RowBase2 n r
  set b345 := H3RowBase3 n r
  set δ := b12.1 + b12.2
  set s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
  have hbp := H3RowBase_props n r hn hn4 hr
  dsimp only at hbp
  obtain ⟨_, _, hje_jo, hjump_exact, hps⟩ := H3RowList_hps n k r hn4 hk4 hk13 hkn hr
  dsimp only at hje_jo hjump_exact hps
  set M : ℕ := 2 * n * k + 1
  have hM : (M : ℤ) = 8 * (n : ℤ) * (t : ℤ) + 10 * (n : ℤ) + 1 := by
    dsimp only [M]; rw [hkt.1]; push_cast; ring
  have hjump_del : s0 < t → δ = 1 := by
    intro hs0
    have hr_rng : 2 ≤ r ∧ r ≤ h - 1 := by dsimp only [s0] at hs0; split_ifs at hs0 with hodd <;> omega
    exact hbp.2.2.2.2.2.2.1 hr_rng
  set Tsum : ℤ := (t : ℤ) * (2 * (n : ℤ) - 2) + if s0 < t then 2 * (n : ℤ) else 0
  have hnz : (15 : ℤ) ≤ (n : ℤ) := by omega
  have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
  have h2t_n : 2 * (t : ℤ) + 1 ≤ (n : ℤ) / 2 := by omega
  have hTsum_bnd : 2 * (n : ℤ) * (t : ℤ) - 2 * (t : ℤ) ≤ Tsum ∧
      Tsum ≤ 2 * (n : ℤ) * (t : ℤ) + 2 * (n : ℤ) - 2 * (t : ℤ) := by
    dsimp only [Tsum]; split_ifs <;> constructor <;> linarith only [hnz]
  obtain ⟨ha1_ev_lb, ha2_ev_bnd⟩ := H3RowList_ev_bnds n k r hn4 hk4 hk13 hkn hr
  dsimp only at ha1_ev_lb ha2_ev_bnd
  have hnt_ge : 2 * (n : ℤ) ≤ (n : ℤ) * (t : ℤ) := by nlinarith only [hnz, htz]
  have hnt_t : 15 * (t : ℤ) ≤ (n : ℤ) * (t : ℤ) := by nlinarith only [hnz, htz]
  constructor
  · intro p hp
    have hsp := hps p hp
    by_cases h1 : p < 2 * t
    · rw [if_pos h1] at hsp
      by_cases h2 : p % 2 = 0
      · rw [if_pos h2] at hsp
        have hb := ha1_ev_lb (p / 2) (by omega)
        rw [hsp]; constructor <;> linarith only [hb.1, hb.2, hTsum_bnd.1, hM, hnt_ge, hnt_t, hnz, htz]
      · rw [if_neg h2] at hsp; rw [hsp]
        have h1' : (1 : ℤ) ≤ (((p / 2 + 1 : ℕ) : ℤ)) ∧ (((p / 2 + 1 : ℕ) : ℤ)) ≤ (t : ℤ) := by omega
        split_ifs <;> constructor <;> nlinarith only [h1'.1, h1'.2, hM, hnt_ge, hnt_t, hnz, htz]
    · rw [if_neg h1] at hsp
      by_cases h3 : p = 2 * t
      · rw [if_pos h3] at hsp; rw [hsp]
        constructor <;> linarith only [hTsum_bnd.1, hTsum_bnd.2, hbp.2.1, hbp.2.2.1, hM, hnt_ge, hnt_t, hnz, htz]
      · rw [if_neg h3] at hsp
        by_cases h4 : p = 2 * t + 1
        · rw [if_pos h4] at hsp; rw [hsp]
          constructor <;> linarith only [hTsum_bnd.1, hTsum_bnd.2, hbp.2.2.2.1, hbp.2.2.2.2.1, hM, hnt_ge, hnt_t, hnz, htz]
        · rw [if_neg h4] at hsp
          by_cases h5 : p < 4 * t + 2
          · rw [if_pos h5] at hsp
            by_cases h6 : (p - (2 * t + 2)) % 2 = 0
            · rw [if_pos h6] at hsp
              have hb := ha2_ev_bnd ((p - (2 * t + 2)) / 2) (by omega)
              rw [hsp]
              have hup : (if r = 1 then -8 * (n : ℤ) + 5 else if s0 < t then -5 * (n : ℤ) else -5 * (n : ℤ) - 1) ≤ 0 := by
                split_ifs <;> linarith only [hnz]
              exact ⟨by linarith only [hb.1, hM, hnt_ge, hnt_t, hnz, htz], by linarith only [hb.2, hup, hM, hnt_ge, hnz]⟩
            · rw [if_neg h6] at hsp; rw [hsp]
              have h1' : (0 : ℤ) ≤ ((t - 1 - (p - (2 * t + 2)) / 2 : ℕ) : ℤ) ∧
                  ((t - 1 - (p - (2 * t + 2)) / 2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
              split_ifs <;> constructor <;> nlinarith only [h1'.1, h1'.2, hbp.2.2.2.1, hbp.2.2.2.2.1, hM, hnt_ge, hnt_t, hnz, htz]
          · rw [if_neg h5] at hsp
            by_cases h7 : p = 4 * t + 2
            · rw [if_pos h7] at hsp; rw [hsp]
              by_cases hr1 : r = 1
              · have h1' := hbp.2.2.2.2.2.2.2.1 hr1
                constructor <;> linarith only [h1'.1, hM, hnt_ge, hnz]
              · have h2' := hbp.2.2.2.2.2.2.2.2.1 (by omega)
                constructor <;> linarith only [h2'.1, h2'.2.1, hM, hnt_ge, hnz]
            · rw [if_neg h7] at hsp
              by_cases h8 : p = 4 * t + 3
              · rw [if_pos h8] at hsp; rw [hsp]
                by_cases hr1 : r = 1
                · have h1' := hbp.2.2.2.2.2.2.2.1 hr1
                  constructor <;> linarith only [h1'.2, hM, hnt_ge, hnz]
                · have h2' := hbp.2.2.2.2.2.2.2.2.1 (by omega)
                  constructor <;> linarith only [h2'.2.2.1, h2'.2.2.2.1, hM, hnt_ge, hnz]
              · rw [if_neg h8] at hsp; rw [hsp]; constructor <;> linarith only [hM, hnt_ge, hnz]
  · intro p hp
    have hsp := hps p hp
    by_cases h1 : p < 2 * t
    · rw [if_pos h1] at hsp
      by_cases h2 : p % 2 = 0
      · rw [if_pos h2] at hsp
        have hz : H3RowZone t δ p = 3 := H3RowZone_eq_3 h1 h2
        rw [hz, hsp]
        have hb := ha1_ev_lb (p / 2) (by omega)
        have hpos : 0 ≤ ((p / 2 : ℕ) : ℤ) * (2 * (n : ℤ) - 2) + (if s0 < p / 2 then 2 * (n : ℤ) else 0) +
            3 * (n : ℤ) + 4 * (n : ℤ) * ((t - p / 2 : ℕ) : ℤ) + 2 + 2 * (je (p / 2) : ℤ) := by
          linarith only [hb.1, hTsum_bnd.1, hnt_t, hnz]
        rw [repMod, if_pos hpos]
        exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hb, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · rw [if_neg h2] at hsp
        have hz : H3RowZone t δ p = 1 := H3RowZone_eq_1a h1 (by clear hsp hbp; omega)
        rw [hz, hsp]
        have h1' : (1 : ℤ) ≤ (((p / 2 + 1 : ℕ) : ℤ)) ∧ (((p / 2 + 1 : ℕ) : ℤ)) ≤ (t : ℤ) := by omega
        have hpos : 0 ≤ (((p / 2 + 1 : ℕ) : ℤ)) * (2 * (n : ℤ) - 2) + if s0 < p / 2 + 1 then 2 * (n : ℤ) else 0 := by
          split_ifs <;> nlinarith only [h1'.1, hnz]
        rw [repMod, if_pos hpos]
        refine ⟨fun h => by omega, fun _ => ⟨by split_ifs <;> nlinarith only [h1'.1, hnz], ?_⟩,
          fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        dsimp only [Tsum]; by_cases hlt' : s0 < p / 2 + 1
        · rw [if_pos hlt', if_pos (by omega)]; nlinarith only [h1'.2, hnz]
        · rw [if_neg hlt']; split_ifs <;> nlinarith only [h1'.2, hnz]
    · rw [if_neg h1] at hsp
      by_cases h3 : p = 2 * t
      · rw [if_pos h3] at hsp
        have hz : H3RowZone t δ p = 2 := H3RowZone_eq_2 h3
        rw [hz, hsp]
        have hpos : 0 ≤ Tsum + b12.1 := by linarith only [hTsum_bnd.1, hnt_t, hbp.2.1, hnz]
        rw [repMod, if_pos hpos]
        exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨by linarith only [hbp.2.1], by linarith only [hbp.2.2.1]⟩,
          fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · rw [if_neg h3] at hsp
        by_cases h4 : p = 2 * t + 1
        · rw [if_pos h4] at hsp
          have hz : H3RowZone t δ p = 1 := H3RowZone_eq_1b h4
          rw [hz, hsp]
          have hpos : 0 ≤ Tsum + δ := by linarith only [hTsum_bnd.1, hnt_ge, hnt_t, hbp.2.2.2.1, hnz]
          rw [repMod, if_pos hpos]
          exact ⟨fun h => by omega, fun _ => ⟨by linarith only [hTsum_bnd.1, hnt_ge, hnt_t, hbp.2.2.2.1, hnz], by linarith only [hbp.2.2.2.2.1]⟩,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · rw [if_neg h4] at hsp
          by_cases h5 : p < 4 * t + 2
          · rw [if_pos h5] at hsp
            by_cases h6 : (p - (2 * t + 2)) % 2 = 0
            · rw [if_pos h6] at hsp
              have hz : H3RowZone t δ p = 4 := H3RowZone_eq_4 (by clear hsp hbp; omega) h5 h6
              rw [hz, hsp]
              have hb := ha2_ev_bnd ((p - (2 * t + 2)) / 2) (by omega)
              have hneg : ¬ (0 ≤ ((t - (p - (2 * t + 2)) / 2 : ℕ) : ℤ) * (2 * (n : ℤ) - 2) +
                  ((if s0 < t then 2 * (n : ℤ) else 0) - (if s0 < (p - (2 * t + 2)) / 2 then 2 * (n : ℤ) else 0)) + δ -
                  3 * (n : ℤ) - 4 * (n : ℤ) * ((t - (p - (2 * t + 2)) / 2 : ℕ) : ℤ) - 1 - 2 * (je ((p - (2 * t + 2)) / 2) : ℤ)) := by
                have hrhs : (if r = 1 then -8 * (n : ℤ) + 5 else if s0 < t then -5 * (n : ℤ) else -5 * (n : ℤ) - 1) < 0 := by
                  split_ifs <;> linarith only [hnz]
                linarith only [hb.2, hrhs]
              rw [repMod, if_neg hneg]
              exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => ⟨by linarith only [hb.1], by linarith only [hb.2]⟩, fun h => by omega, fun h => by omega⟩
            · rw [if_neg h6] at hsp
              set q := p - (2 * t + 2)
              set w := t - 1 - q / 2
              by_cases hw0 : w = 0
              · have hp_last : p = 4 * t + 1 := by omega
                have hw0z : ((w : ℕ) : ℤ) = 0 := by rw [hw0]; rfl
                have hs_eq : q / 2 + 1 = t := by omega
                rw [hsp, hw0z, zero_mul, hs_eq, sub_self, zero_add, zero_add]
                by_cases hdn : δ < 0
                · have hz : H3RowZone t δ p = 6 := H3RowZone_eq_6 (by omega) (by clear hsp hbp; omega) hdn
                  rw [hz]
                  rw [repMod, if_neg (show ¬ (0 ≤ δ) by linarith only [hdn])]
                  exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                    fun _ => ⟨by linarith only [hbp.2.2.2.1], by linarith only [hdn]⟩⟩
                · have hz : H3RowZone t δ p = 1 := H3RowZone_eq_1c (by clear hsp hbp; omega) h5 (by clear hsp hbp; omega) (fun h => hdn h.2)
                  rw [hz]
                  have hdpos : 1 ≤ δ := by
                    have hne : δ ≠ 0 := hbp.2.2.2.2.2.1
                    have hge : 0 ≤ δ := by linarith only [hdn]
                    exact lt_of_le_of_ne hge hne.symm
                  rw [repMod, if_pos (show 0 ≤ δ by linarith only [hdpos])]
                  exact ⟨fun h => by omega, fun _ => ⟨hdpos, by linarith only [hTsum_bnd.1, hnt_t, hbp.2.2.2.2.1, hnz]⟩,
                    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
              · have hz : H3RowZone t δ p = 1 := H3RowZone_eq_1c (by clear hsp hbp hps hje_jo hjump_exact ha1_ev_lb ha2_ev_bnd; omega) h5 (by clear hsp hbp hps hje_jo hjump_exact ha1_ev_lb ha2_ev_bnd; omega) (fun h => h3row_ne_last t p hw0 h.1)
                rw [hz, hsp]
                have hw1 : (1 : ℤ) ≤ (w : ℤ) ∧ (w : ℤ) ≤ (t : ℤ) - 1 := by omega
                have hpos : 0 ≤ (w : ℤ) * (2 * (n : ℤ) - 2) +
                    ((if s0 < t then 2 * (n : ℤ) else 0) - (if s0 < q / 2 + 1 then 2 * (n : ℤ) else 0)) + δ := by
                  by_cases hlt' : s0 < q / 2 + 1
                  · rw [if_pos (by omega), if_pos hlt']; nlinarith only [hw1.1, hbp.2.2.2.1, hnz]
                  · rw [if_neg hlt']; split_ifs <;> nlinarith only [hw1.1, hbp.2.2.2.1, hnz]
                rw [repMod, if_pos hpos]
                have hlb1 : 1 ≤ (w : ℤ) * (2 * (n : ℤ) - 2) +
                    ((if s0 < t then 2 * (n : ℤ) else 0) - (if s0 < q / 2 + 1 then 2 * (n : ℤ) else 0)) + δ := by
                  by_cases hlt' : s0 < q / 2 + 1
                  · rw [if_pos (by omega), if_pos hlt']; nlinarith only [hw1.1, hbp.2.2.2.1, hnz]
                  · rw [if_neg hlt']; split_ifs <;> nlinarith only [hw1.1, hbp.2.2.2.1, hnz]
                refine ⟨fun h => by omega, fun _ => ⟨hlb1, ?_⟩,
                  fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
                change (w : ℤ) * (2 * (n : ℤ) - 2) +
                    ((if s0 < t then 2 * (n : ℤ) else 0) - (if s0 < q / 2 + 1 then 2 * (n : ℤ) else 0)) + δ ≤ Tsum + 2
                dsimp only [Tsum]
                by_cases hlt' : s0 < q / 2 + 1
                · have hs0t : s0 < t := by clear hsp hbp hps hje_jo hjump_exact ha1_ev_lb ha2_ev_bnd; omega
                  rw [if_pos hs0t, if_pos hlt']; nlinarith only [hw1.2, hbp.2.2.2.2.1, hnz]
                · rw [if_neg hlt']
                  by_cases hs0t : s0 < t
                  · rw [if_pos hs0t]; nlinarith only [hw1.2, hbp.2.2.2.2.1, hnz]
                  · rw [if_neg hs0t]; nlinarith only [hw1.2, hbp.2.2.2.2.1, hnz]
          · rw [if_neg h5] at hsp
            by_cases h7 : p = 4 * t + 2
            · rw [if_pos h7] at hsp
              have hz : H3RowZone t δ p = 5 := H3RowZone_eq_5 (Or.inl h7)
              rw [hz, hsp]
              by_cases hr1 : r = 1
              · have h1' := hbp.2.2.2.2.2.2.2.1 hr1
                rw [repMod, if_neg (show ¬ (0 ≤ δ + b345.1) by linarith only [h1'.1, hnz])]
                exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                  fun _ => by rw [if_pos hr1]; exact ⟨by linarith only [h1'.1], by linarith only [h1'.1, hnz]⟩, fun h => by omega⟩
              · have h2' := hbp.2.2.2.2.2.2.2.2.1 (by omega)
                rw [repMod, if_neg (show ¬ (0 ≤ δ + b345.1) by linarith only [h2'.2.1, hnz])]
                exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                  fun _ => by rw [if_neg hr1]; exact ⟨by split_ifs <;> linarith only [h2'.1], by linarith only [h2'.2.1]⟩, fun h => by omega⟩
            · rw [if_neg h7] at hsp
              by_cases h8 : p = 4 * t + 3
              · rw [if_pos h8] at hsp
                have hz : H3RowZone t δ p = 5 := H3RowZone_eq_5 (Or.inr h8)
                rw [hz, hsp]
                by_cases hr1 : r = 1
                · have h1' := hbp.2.2.2.2.2.2.2.1 hr1
                  rw [repMod, if_neg (show ¬ (0 ≤ δ + b345.1 + b345.2.1) by linarith only [h1'.2, hnz])]
                  exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                    fun _ => by rw [if_pos hr1]; exact ⟨by linarith only [h1'.2, hnz], by linarith only [h1'.2, hnz]⟩, fun h => by omega⟩
                · have h2' := hbp.2.2.2.2.2.2.2.2.1 (by omega)
                  rw [repMod, if_neg (show ¬ (0 ≤ δ + b345.1 + b345.2.1) by linarith only [h2'.2.2.2.1, hnz])]
                  exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                    fun _ => ⟨by
                      rw [if_neg hr1]
                      split_ifs with hs0t
                      · have hrne : r ≠ n - 1 := by dsimp only [s0] at hs0t; split_ifs at hs0t <;> omega
                        have := h2'.2.2.2.2 hrne; linarith only [this]
                      · linarith only [h2'.2.2.1],
                      by linarith only [h2'.2.2.2.1]⟩, fun h => by omega⟩
              · rw [if_neg h8] at hsp
                have hp_eq : p = 4 * t + 4 := by omega
                have hz : H3RowZone t δ p = 0 := by dsimp only [H3RowZone]; rw [if_pos hp_eq]
                rw [hz, hsp]
                rw [repMod, if_pos le_rfl]
                exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

private lemma H3RowList_zone1_inj (n k r : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n)
    (p1 p2 : ℕ) (hp1 : p1 < k) (hp2 : p2 < k) (hlt : p1 < p2)
    (hreq : repMod (2 * n * k + 1) ((H3RowList n k r).take (p1 + 1)).sum =
            repMod (2 * n * k + 1) ((H3RowList n k r).take (p2 + 1)).sum)
    (_a0 : ¬ (p1 = 4 * ((k - 5) / 4) + 4))
    (a1 : (p1 < 2 * ((k - 5) / 4) ∧ p1 % 2 = 1) ∨ p1 = 2 * ((k - 5) / 4) + 1 ∨
          (2 * ((k - 5) / 4) + 2 ≤ p1 ∧ p1 < 4 * ((k - 5) / 4) + 2 ∧ (p1 - (2 * ((k - 5) / 4) + 2)) % 2 = 1 ∧
            ¬ (p1 = 4 * ((k - 5) / 4) + 1 ∧ (H3RowBase2 n r).1 + (H3RowBase2 n r).2 < 0)))
    (_b0 : ¬ (p2 = 4 * ((k - 5) / 4) + 4))
    (b1 : (p2 < 2 * ((k - 5) / 4) ∧ p2 % 2 = 1) ∨ p2 = 2 * ((k - 5) / 4) + 1 ∨
          (2 * ((k - 5) / 4) + 2 ≤ p2 ∧ p2 < 4 * ((k - 5) / 4) + 2 ∧ (p2 - (2 * ((k - 5) / 4) + 2)) % 2 = 1 ∧
            ¬ (p2 = 4 * ((k - 5) / 4) + 1 ∧ (H3RowBase2 n r).1 + (H3RowBase2 n r).2 < 0))) : False := by
  have hn : 15 ≤ n := by omega
  have hnz : (15 : ℤ) ≤ (n : ℤ) := by omega
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 1 ≤ h - 2 := by omega
  have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
  set b12 := H3RowBase2 n r
  set δ := b12.1 + b12.2
  set s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
  have hbp := H3RowBase_props n r hn hn4 hr
  dsimp only at hbp
  have hd_lo : -(n : ℤ) + 2 ≤ δ := hbp.2.2.2.1
  have hd_hi : δ ≤ 2 := hbp.2.2.2.2.1
  have hd_ne : δ ≠ 0 := hbp.2.2.2.2.2.1
  have hjump_del : s0 < t → δ = 1 := by
    intro hs0
    have hr_rng : 2 ≤ r ∧ r ≤ h - 1 := by dsimp only [s0] at hs0; split_ifs at hs0 with hodd <;> omega
    exact hbp.2.2.2.2.2.2.1 hr_rng
  clear hbp
  obtain ⟨_, _, _, _, hps⟩ := H3RowList_hps n k r hn4 hk4 hk13 hkn hr
  dsimp only at hps
  set Tsum : ℤ := (t : ℤ) * (2 * (n : ℤ) - 2) + if s0 < t then 2 * (n : ℤ) else 0
  have hz1_form : ∀ p < k,
      ((p < 2 * t ∧ p % 2 = 1) ∨ p = 2 * t + 1 ∨
        (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 1 ∧ ¬ (p = 4 * t + 1 ∧ δ < 0))) →
      0 ≤ ((H3RowList n k r).take (p + 1)).sum ∧
      (p < 2 * t → ((H3RowList n k r).take (p + 1)).sum =
        (((p / 2 + 1 : ℕ) : ℤ)) * (2 * (n : ℤ) - 2) + if s0 < p / 2 + 1 then 2 * (n : ℤ) else 0) ∧
      (¬ (p < 2 * t) → ∃ w : ℕ, w ≤ t ∧
        (p = 2 * t + 1 → w = t) ∧ (p ≠ 2 * t + 1 → w = t - 1 - (p - (2 * t + 2)) / 2) ∧
        ((H3RowList n k r).take (p + 1)).sum =
          (w : ℤ) * (2 * (n : ℤ) - 2) +
            (if s0 < t then (if p = 2 * t + 1 then 2 * (n : ℤ) else if s0 < (p - (2 * t + 2)) / 2 + 1 then 0 else 2 * (n : ℤ)) else 0) + δ) := by
    intro p hp hc
    have hsp := hps p hp
    clear hps
    have hf : (p < 2 * t → ((H3RowList n k r).take (p + 1)).sum =
        (((p / 2 + 1 : ℕ) : ℤ)) * (2 * (n : ℤ) - 2) + if s0 < p / 2 + 1 then 2 * (n : ℤ) else 0) ∧
      (¬ (p < 2 * t) → ∃ w : ℕ, w ≤ t ∧
        (p = 2 * t + 1 → w = t) ∧ (p ≠ 2 * t + 1 → w = t - 1 - (p - (2 * t + 2)) / 2) ∧
        ((H3RowList n k r).take (p + 1)).sum =
          (w : ℤ) * (2 * (n : ℤ) - 2) +
            (if s0 < t then (if p = 2 * t + 1 then 2 * (n : ℤ) else if s0 < (p - (2 * t + 2)) / 2 + 1 then 0 else 2 * (n : ℤ)) else 0) + δ) := by
      constructor
      · intro hlt2
        rw [if_pos hlt2, if_neg (by rcases hc with ⟨_, ho⟩ | h | ⟨h, _⟩ <;> omega)] at hsp; exact hsp
      · intro hge2
        by_cases h21 : p = 2 * t + 1
        · rw [if_neg hge2, if_neg (by omega), if_pos h21] at hsp
          refine ⟨t, le_rfl, fun _ => rfl, fun hne => absurd h21 hne, ?_⟩
          rw [hsp, if_pos h21]
        · have h5' : p < 4 * t + 2 := by rcases hc with ⟨h, _⟩ | h | ⟨_, h, _⟩ <;> omega
          have h6' : (p - (2 * t + 2)) % 2 = 1 := by rcases hc with ⟨h, _⟩ | h | ⟨_, _, h, _⟩ <;> omega
          rw [if_neg hge2, if_neg (by omega), if_neg h21, if_pos h5', if_neg (by omega)] at hsp
          refine ⟨t - 1 - (p - (2 * t + 2)) / 2, by omega, fun h => absurd h h21, fun _ => rfl, ?_⟩
          rw [hsp, if_neg h21]
          change ((t - 1 - (p - (2 * t + 2)) / 2 : ℕ) : ℤ) * (2 * (n : ℤ) - 2) +
              ((if s0 < t then 2 * (n : ℤ) else 0) - if s0 < (p - (2 * t + 2)) / 2 + 1 then 2 * (n : ℤ) else 0) + δ = _
          by_cases hs0t : s0 < t
          · rw [if_pos hs0t, if_pos hs0t]
            by_cases hj : s0 < (p - (2 * t + 2)) / 2 + 1
            · rw [if_pos hj, if_pos hj]; ring
            · rw [if_neg hj, if_neg hj]; ring
          · have hnj : ¬ (s0 < (p - (2 * t + 2)) / 2 + 1) := by clear hsp; omega
            rw [if_neg hs0t, if_neg hs0t, if_neg hnj]; ring
    refine ⟨?_, hf.1, hf.2⟩
    by_cases hlt2 : p < 2 * t
    · rw [hf.1 hlt2]
      have h1 : (1 : ℤ) ≤ (((p / 2 + 1 : ℕ) : ℤ)) := by omega
      split_ifs <;> nlinarith only [h1, hnz]
    · obtain ⟨w, _, hwt, hwnt, heq⟩ := hf.2 hlt2
      rw [heq]
      by_cases hw0 : w = 0
      · have hp1 : p = 4 * t + 1 := by
          by_cases h21 : p = 2 * t + 1
          · have := hwt h21; omega
          · have := hwnt h21; rcases hc with ⟨_, _⟩ | _ | ⟨_, _, _, _⟩ <;> omega
        have hd0 : 0 ≤ δ := by
          rcases hc with ⟨_, _⟩ | _ | ⟨_, _, _, hnd⟩
          · omega
          · omega
          · by_contra hneg; exact hnd ⟨hp1, by linarith only [hneg]⟩
        rw [hw0]; simp only [Nat.cast_zero, zero_mul, zero_add]
        split_ifs <;> linarith only [hd0, hnz]
      · have hw1 : (1 : ℤ) ≤ (w : ℤ) := by omega
        split_ifs <;> nlinarith only [hw1, hd_lo, hnz]
  have hf1 := hz1_form p1 hp1 a1
  have hf2 := hz1_form p2 hp2 b1
  clear hps hz1_form
  simp only [repMod, if_pos hf1.1, if_pos hf2.1] at hreq
  by_cases h1lt : p1 < 2 * t
  · have hs1 := hf1.2.1 h1lt
    by_cases h2lt : p2 < 2 * t
    · have hs2 := hf2.2.1 h2lt
      clear hf1 hf2
      have hdiv_lt : (((p1 / 2 + 1 : ℕ) : ℤ)) < (((p2 / 2 + 1 : ℕ) : ℤ)) := by clear hs1 hs2 hreq; omega
      by_cases hj1 : s0 < p1 / 2 + 1
      · rw [if_pos hj1] at hs1; rw [if_pos (by clear hs1 hs2 hreq; omega)] at hs2
        nlinarith only [hs1, hs2, hreq, hdiv_lt, hnz]
      · rw [if_neg hj1] at hs1
        split_ifs at hs2 <;> nlinarith only [hs1, hs2, hreq, hdiv_lt, hnz]
    · obtain ⟨w, _, _, _, hs2⟩ := hf2.2.2 h2lt
      clear hf1 hf2
      rw [hs1, hs2] at hreq
      by_cases hs0t : s0 < t
      · have hd1 := hjump_del hs0t
        rw [hd1] at hreq
        have hpar : ∀ x : ℤ, x * (2 * (n : ℤ) - 2) = 2 * (x * ((n : ℤ) - 1)) := fun x => by ring
        rw [hpar, hpar] at hreq
        split_ifs at hreq <;> omega
      · rw [if_neg hs0t, if_neg (by clear hs1 hs2 hreq; omega)] at hreq
        have heq_mul : ((((p1 / 2 + 1 : ℕ) : ℤ)) - (w : ℤ)) * (2 * (n : ℤ) - 2) = δ := by linarith only [hreq]
        have htri : ∀ x : ℤ, x ≤ -1 ∨ x = 0 ∨ 1 ≤ x := fun x => by omega
        rcases htri ((((p1 / 2 + 1 : ℕ) : ℤ)) - (w : ℤ)) with hneg | hz0 | hpos
        · nlinarith only [heq_mul, hneg, hd_lo, hnz]
        · exact hd_ne (by nlinarith only [heq_mul, hz0])
        · nlinarith only [heq_mul, hpos, hd_hi, hnz]
  · have h2ge : ¬ (p2 < 2 * t) := by clear hf1 hf2 hreq; omega
    obtain ⟨w1, _, h1t, h1nt, hs1⟩ := hf1.2.2 h1lt
    obtain ⟨w2, _, _, h2nt, hs2⟩ := hf2.2.2 h2ge
    clear hf1 hf2
    rw [hs1, hs2] at hreq
    have hp2ne : p2 ≠ 2 * t + 1 := by clear hs1 hs2 hreq h1t h1nt h2nt; omega
    have hw_lt : (w2 : ℤ) < (w1 : ℤ) := by
      have hv2 := h2nt hp2ne
      by_cases h11 : p1 = 2 * t + 1
      · have hv1 := h1t h11; clear hs1 hs2 hreq h1t h1nt h2nt; omega
      · have hv1 := h1nt h11; clear hs1 hs2 hreq h1t h1nt h2nt; omega
    by_cases hs0t : s0 < t
    · simp only [hs0t, ↓reduceIte] at hreq
      by_cases h11 : p1 = 2 * t + 1
      · rw [if_pos h11, if_neg hp2ne] at hreq
        split_ifs at hreq <;> nlinarith only [hreq, hw_lt, hnz]
      · rw [if_neg h11, if_neg hp2ne] at hreq
        by_cases hj1 : s0 < (p1 - (2 * t + 2)) / 2 + 1
        · have hj2 : s0 < (p2 - (2 * t + 2)) / 2 + 1 := by clear hs1 hs2 hreq h1t h1nt h2nt; omega
          rw [if_pos hj1, if_pos hj2] at hreq
          nlinarith only [hreq, hw_lt, hnz]
        · rw [if_neg hj1] at hreq
          split_ifs at hreq <;> nlinarith only [hreq, hw_lt, hnz]
    · simp only [hs0t, ↓reduceIte] at hreq
      nlinarith only [hreq, hw_lt, hnz]

private lemma H3RowList_zone3_inj (n k r : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n)
    (p1 p2 : ℕ) (hp1 : p1 < k) (hp2 : p2 < k) (hlt : p1 < p2)
    (hreq : repMod (2 * n * k + 1) ((H3RowList n k r).take (p1 + 1)).sum =
            repMod (2 * n * k + 1) ((H3RowList n k r).take (p2 + 1)).sum)
    (a3 : p1 < 2 * ((k - 5) / 4) ∧ p1 % 2 = 0)
    (b3 : p2 < 2 * ((k - 5) / 4) ∧ p2 % 2 = 0) :
    False := by
  have hn : 15 ≤ n := by omega
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t := ⟨by omega, by omega⟩
  set je : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
  set s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
  set Tsum : ℤ := (t : ℤ) * (2 * (n : ℤ) - 2) + if s0 < t then 2 * (n : ℤ) else 0
  obtain ⟨_, _, _, hjump_exact, hps⟩ := H3RowList_hps n k r hn4 hk4 hk13 hkn hr
  obtain ⟨ha1_ev_lb, _⟩ := H3RowList_ev_bnds n k r hn4 hk4 hk13 hkn hr
  dsimp only at hjump_exact hps ha1_ev_lb
  have hsp1 := hps p1 hp1
  have hsp2 := hps p2 hp2
  clear hps
  rw [if_pos a3.1, if_pos a3.2] at hsp1
  rw [if_pos b3.1, if_pos b3.2] at hsp2
  have hpos1 := ha1_ev_lb (p1 / 2) (by omega)
  have hpos2 := ha1_ev_lb (p2 / 2) (by omega)
  clear ha1_ev_lb
  have hnz' : (15 : ℤ) ≤ (n : ℤ) := by omega
  have htz' : (2 : ℤ) ≤ (t : ℤ) := by omega
  have hTpos : 0 ≤ Tsum := by dsimp only [Tsum]; split_ifs <;> nlinarith only [hnz', htz']
  have h1_ge : Tsum + 5 * (n : ℤ) + 2 ≤ ((H3RowList n k r).take (p1 + 1)).sum := by rw [hsp1]; exact hpos1.1
  have h2_ge : Tsum + 5 * (n : ℤ) + 2 ≤ ((H3RowList n k r).take (p2 + 1)).sum := by rw [hsp2]; exact hpos2.1
  rw [repMod, repMod, if_pos (by linarith only [h1_ge, hTpos, hnz']),
      if_pos (by linarith only [h2_ge, hTpos, hnz']), hsp1, hsp2] at hreq
  set s1 := p1 / 2
  set s2 := p2 / 2
  have hs12 : s1 < s2 := by omega
  have hsub1 : ((t - s1 : ℕ) : ℤ) = (t : ℤ) - (s1 : ℤ) := by omega
  have hsub2 : ((t - s2 : ℕ) : ℤ) = (t : ℤ) - (s2 : ℤ) := by omega
  have hs12z : (s1 : ℤ) < (s2 : ℤ) := by omega
  by_cases hs0t : s0 < t
  · have hj1 := hjump_exact s1 (by omega)
    have hj2 := hjump_exact s2 (by omega)
    rw [if_pos hs0t] at hj1 hj2
    nlinarith only [hreq, hj1, hj2, hsub1, hsub2, hs12z, hnz']
  · have hns1 : ¬ (s0 < s1) := by omega
    have hns2 : ¬ (s0 < s2) := by omega
    rw [if_neg hns1, if_neg hns2] at hreq
    have hje1 : je s1 = if 2 * (t - s1) + 2 ≤ r then r - 2 - 2 * (t - s1) else r + n - 2 - 2 * (t - s1) := by
      dsimp only [je]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    have hje2 : je s2 = if 2 * (t - s2) + 2 ≤ r then r - 2 - 2 * (t - s2) else r + n - 2 - 2 * (t - s2) := by
      dsimp only [je]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    have hje_diff : (je s2 : ℤ) - (je s1 : ℤ) ≤ 2 * ((s2 : ℤ) - (s1 : ℤ)) := by
      rw [hje1, hje2]; split_ifs <;> omega
    nlinarith only [hreq, hje_diff, hsub1, hsub2, hs12z, hnz']

private lemma H3RowList_zone4_inj (n k r : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n)
    (p1 p2 : ℕ) (hp1 : p1 < k) (hp2 : p2 < k) (hlt : p1 < p2)
    (hreq : repMod (2 * n * k + 1) ((H3RowList n k r).take (p1 + 1)).sum =
            repMod (2 * n * k + 1) ((H3RowList n k r).take (p2 + 1)).sum)
    (a4 : 2 * ((k - 5) / 4) + 2 ≤ p1 ∧ p1 < 4 * ((k - 5) / 4) + 2 ∧ (p1 - (2 * ((k - 5) / 4) + 2)) % 2 = 0)
    (b4 : 2 * ((k - 5) / 4) + 2 ≤ p2 ∧ p2 < 4 * ((k - 5) / 4) + 2 ∧ (p2 - (2 * ((k - 5) / 4) + 2)) % 2 = 0) :
    False := by
  have hn : 15 ≤ n := by omega
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t := ⟨by omega, by omega⟩
  set je : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
  set s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
  obtain ⟨_, _, _, hjump_exact, hps⟩ := H3RowList_hps n k r hn4 hk4 hk13 hkn hr
  obtain ⟨_, ha2_ev_bnd⟩ := H3RowList_ev_bnds n k r hn4 hk4 hk13 hkn hr
  dsimp only at hjump_exact hps ha2_ev_bnd
  have hsp1 := hps p1 hp1
  have hsp2 := hps p2 hp2
  clear hps
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos a4.2.1, if_pos a4.2.2] at hsp1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos b4.2.1, if_pos b4.2.2] at hsp2
  set s1 := (p1 - (2 * t + 2)) / 2
  set s2 := (p2 - (2 * t + 2)) / 2
  have hs12 : s1 < s2 := by omega
  have hb1 := ha2_ev_bnd s1 (by omega)
  have hb2 := ha2_ev_bnd s2 (by omega)
  clear ha2_ev_bnd
  have hrhs_neg : (if r = 1 then -8 * (n : ℤ) + 5 else if s0 < t then -5 * (n : ℤ) else -5 * (n : ℤ) - 1) < 0 := by
    split_ifs <;> omega
  have hneg1 : ¬ (0 ≤ ((H3RowList n k r).take (p1 + 1)).sum) := by rw [hsp1]; linarith only [hb1.2, hrhs_neg]
  have hneg2 : ¬ (0 ≤ ((H3RowList n k r).take (p2 + 1)).sum) := by rw [hsp2]; linarith only [hb2.2, hrhs_neg]
  rw [repMod, repMod, if_neg hneg1, if_neg hneg2, hsp1, hsp2] at hreq
  have hnz' : (15 : ℤ) ≤ (n : ℤ) := by omega
  have hs12z : (s1 : ℤ) < (s2 : ℤ) := by omega
  have hsub1 : ((t - s1 : ℕ) : ℤ) = (t : ℤ) - (s1 : ℤ) := by omega
  have hsub2 : ((t - s2 : ℕ) : ℤ) = (t : ℤ) - (s2 : ℤ) := by omega
  by_cases hs0t : s0 < t
  · have hj1 := hjump_exact s1 (by omega)
    have hj2 := hjump_exact s2 (by omega)
    rw [if_pos hs0t] at hj1 hj2
    nlinarith only [hreq, hj1, hj2, hsub1, hsub2, hs12z, hnz']
  · have hns1 : ¬ (s0 < s1) := by omega
    have hns2 : ¬ (s0 < s2) := by omega
    rw [if_neg hs0t, if_neg hns1, if_neg hns2] at hreq
    have hje1 : je s1 = if 2 * (t - s1) + 2 ≤ r then r - 2 - 2 * (t - s1) else r + n - 2 - 2 * (t - s1) := by
      dsimp only [je]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    have hje2 : je s2 = if 2 * (t - s2) + 2 ≤ r then r - 2 - 2 * (t - s2) else r + n - 2 - 2 * (t - s2) := by
      dsimp only [je]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    have hje_diff : (je s2 : ℤ) - (je s1 : ℤ) ≤ 2 * ((s2 : ℤ) - (s1 : ℤ)) := by
      rw [hje1, hje2]; split_ifs <;> omega
    nlinarith only [hreq, hje_diff, hsub1, hsub2, hs12z, hnz']

private lemma H3RowList_props (n k r : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    (H3RowList n k r).length = k ∧
    (H3RowList n k r).sum = 0 ∧
    (partialSumsMod (2 * n * k + 1) (H3RowList n k r)).Nodup := by
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 1 ≤ h - 2 := by omega
  set je : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
  set b12 := H3RowBase2 n r
  set b345 := H3RowBase3 n r
  set δ := b12.1 + b12.2
  set s0 : ℕ := if r % 2 = 1 ∧ 3 ≤ r ∧ r ≤ 2 * t + 1 then t - (r - 1) / 2 else t
  have hbp := H3RowBase_props n r hn hn4 hr
  dsimp only at hbp
  obtain ⟨hlen, hsum, hje_jo, hjump_exact, hps⟩ := H3RowList_hps n k r hn4 hk4 hk13 hkn hr
  dsimp only at hje_jo hjump_exact hps
  obtain ⟨hrange, hzbnd⟩ := H3RowList_hzbnd n k r hn4 hk4 hk13 hkn hr
  dsimp only at hrange hzbnd
  refine ⟨hlen, hsum, ?_⟩
  set M : ℕ := 2 * n * k + 1
  have hM : (M : ℤ) = 8 * (n : ℤ) * (t : ℤ) + 10 * (n : ℤ) + 1 := by
    dsimp only [M]; rw [hkt.1]; push_cast; ring
  have hjump_del : s0 < t → δ = 1 := by
    intro hs0
    have hr_rng : 2 ≤ r ∧ r ≤ h - 1 := by dsimp only [s0] at hs0; split_ifs at hs0 with hodd <;> omega
    exact hbp.2.2.2.2.2.2.1 hr_rng
  set Tsum : ℤ := (t : ℤ) * (2 * (n : ℤ) - 2) + if s0 < t then 2 * (n : ℤ) else 0
  refine nodup_partialSumsMod_of_repMod M (H3RowList n k r) (by dsimp only [M]; positivity)
    (fun p hp => hrange p (by rw [hlen] at hp; exact hp)) ?_
  intro p1 hp1 p2 hp2 hlt hreq
  rw [hlen] at hp1 hp2
  let zone : ℕ → ℕ := H3RowZone t δ
  have hzeq : zone p1 = zone p2 := by
    let lo : ℕ → ℤ := fun
      | 0 => 0
      | 1 => 1
      | 2 => Tsum + (n : ℤ) + 1
      | 3 => Tsum + 5 * (n : ℤ) + 2
      | 4 => (M : ℤ) - 2 * (n : ℤ) * (t : ℤ) - 2 * (t : ℤ) - 6 * (n : ℤ) + 3
      | 5 => (M : ℤ) + (if r = 1 then -6 * (n : ℤ) + 3 else if s0 < t then -5 * (n : ℤ) + 1 else -5 * (n : ℤ))
      | _ => (M : ℤ) - (n : ℤ) + 2
    let hi : ℕ → ℤ := fun
      | 0 => 0
      | 1 => Tsum + 2
      | 2 => Tsum + 3 * (n : ℤ) - 1
      | 3 => 4 * (n : ℤ) * (t : ℤ) + 5 * (n : ℤ)
      | 4 => (M : ℤ) + (if r = 1 then -8 * (n : ℤ) + 5 else if s0 < t then -5 * (n : ℤ) else -5 * (n : ℤ) - 1)
      | 5 => (M : ℤ) - 3 * (n : ℤ) - 2
      | _ => (M : ℤ) - 1
    have hltz : zone p1 ≤ 6 ∧ zone p2 ≤ 6 := by dsimp only [zone, H3RowZone]; constructor <;> split_ifs <;> omega
    have h_in : ∀ p < k, lo (zone p) ≤ repMod M ((H3RowList n k r).take (p + 1)).sum ∧
        repMod M ((H3RowList n k r).take (p + 1)).sum ≤ hi (zone p) := by
      intro p hp
      have hb := hzbnd p hp
      have hzle : zone p ≤ 6 := by dsimp only [zone, H3RowZone]; split_ifs <;> omega
      rcases (show zone p = 0 ∨ zone p = 1 ∨ zone p = 2 ∨ zone p = 3 ∨ zone p = 4 ∨ zone p = 5 ∨ zone p = 6 by omega)
        with h | h | h | h | h | h | h <;> rw [h]
      · have := hb.1 h; exact ⟨le_of_eq this.symm, le_of_eq this⟩
      · exact hb.2.1 h
      · exact hb.2.2.1 h
      · exact hb.2.2.2.1 h
      · exact hb.2.2.2.2.1 h
      · exact hb.2.2.2.2.2.1 h
      · exact hb.2.2.2.2.2.2 h
    have hnz : (15 : ℤ) ≤ (n : ℤ) := by omega
    have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
    have hnt_ge : 2 * (n : ℤ) ≤ (n : ℤ) * (t : ℤ) := by nlinarith only [hnz, htz]
    have hnt_t : 15 * (t : ℤ) ≤ (n : ℤ) * (t : ℤ) := by nlinarith only [hnz, htz]
    have hM' : (M : ℤ) = 8 * ((n : ℤ) * (t : ℤ)) + 10 * (n : ℤ) + 1 := by rw [hM]; ring
    have hTsum_eq : Tsum = 2 * ((n : ℤ) * (t : ℤ)) - 2 * (t : ℤ) + (if s0 < t then 2 * (n : ℤ) else 0) := by
      dsimp only [Tsum]; ring
    have hstep : ∀ z < 6, hi z < lo (z + 1) := by
      intro z hz
      rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 by omega)
        with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [lo, hi, Nat.reduceAdd, hTsum_eq, mul_assoc] <;>
        (try split_ifs) <;> linarith only [hM', hnt_ge, hnt_t, hnz, htz]
    have hle : ∀ z ≤ 6, lo z ≤ hi z := by
      intro z hz
      rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 by omega)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [lo, hi, hTsum_eq, mul_assoc] <;>
        (try split_ifs) <;> linarith only [hM', hnt_ge, hnt_t, hnz, htz]
    have hsep : ∀ a b, a < b → b ≤ 6 → hi a < lo b := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases h : a = b
        · subst h; exact hstep a (by omega)
        · have h1 := ih (by omega) (by omega)
          have h2 := hle b (by omega)
          have h3 := hstep b (by omega)
          linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hsep _ _ h hltz.2; linarith [(h_in p1 hp1).2, (h_in p2 hp2).1, hreq]
    · have := hsep _ _ h hltz.1; linarith [(h_in p2 hp2).2, (h_in p1 hp1).1, hreq]
  -- Now `zone p1 = zone p2` and `p1 < p2`! Check injectivity in Zones 1, 3, 4, 5:
  obtain ⟨ha1_ev_lb, ha2_ev_bnd⟩ := H3RowList_ev_bnds n k r hn4 hk4 hk13 hkn hr
  dsimp only at ha1_ev_lb ha2_ev_bnd
  have hsp1 := hps p1 hp1
  have hsp2 := hps p2 hp2
  dsimp only [zone, H3RowZone] at hzeq
  by_cases a0 : p1 = 4 * t + 4
  · omega
  · rw [if_neg a0] at hzeq
    by_cases a1 : (p1 < 2 * t ∧ p1 % 2 = 1) ∨ p1 = 2 * t + 1 ∨
        (2 * t + 2 ≤ p1 ∧ p1 < 4 * t + 2 ∧ (p1 - (2 * t + 2)) % 2 = 1 ∧ ¬ (p1 = 4 * t + 1 ∧ δ < 0))
    · rw [if_pos a1] at hzeq
      have hb01 : ¬ (p2 = 4 * t + 4) ∧ ((p2 < 2 * t ∧ p2 % 2 = 1) ∨ p2 = 2 * t + 1 ∨
          (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 1 ∧ ¬ (p2 = 4 * t + 1 ∧ δ < 0))) := by
        by_cases b0 : p2 = 4 * t + 4
        · rw [if_pos b0] at hzeq; omega
        · rw [if_neg b0] at hzeq
          by_cases b1 : (p2 < 2 * t ∧ p2 % 2 = 1) ∨ p2 = 2 * t + 1 ∨
              (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 1 ∧ ¬ (p2 = 4 * t + 1 ∧ δ < 0))
          · exact ⟨b0, b1⟩
          · rw [if_neg b1] at hzeq; split_ifs at hzeq <;> omega
      exact H3RowList_zone1_inj n k r hn4 hk4 hk13 hkn hr p1 p2 hp1 hp2 hlt hreq a0 a1 hb01.1 hb01.2
    · rw [if_neg a1] at hzeq
      by_cases a2 : p1 = 2 * t
      · rw [if_pos a2] at hzeq; split_ifs at hzeq <;> omega
      · rw [if_neg a2] at hzeq
        by_cases a3 : p1 < 2 * t ∧ p1 % 2 = 0
        · rw [if_pos a3] at hzeq
          have b3 : p2 < 2 * t ∧ p2 % 2 = 0 := by split_ifs at hzeq <;> omega
          exact H3RowList_zone3_inj n k r hn4 hk4 hk13 hkn hr p1 p2 hp1 hp2 hlt hreq a3 b3
        · rw [if_neg a3] at hzeq
          by_cases a4 : 2 * t + 2 ≤ p1 ∧ p1 < 4 * t + 2 ∧ (p1 - (2 * t + 2)) % 2 = 0
          · rw [if_pos a4] at hzeq
            have b4 : 2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 0 := by split_ifs at hzeq <;> omega
            exact H3RowList_zone4_inj n k r hn4 hk4 hk13 hkn hr p1 p2 hp1 hp2 hlt hreq a4 b4
          · rw [if_neg a4] at hzeq
            by_cases a5 : p1 = 4 * t + 2 ∨ p1 = 4 * t + 3
            · rw [if_pos a5] at hzeq
              have b5 : p2 = 4 * t + 2 ∨ p2 = 4 * t + 3 := by split_ifs at hzeq <;> omega
              have hp12 : p1 = 4 * t + 2 ∧ p2 = 4 * t + 3 := by omega
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hp12.1] at hsp1
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hp12.2] at hsp2
              have hneg1 : ¬ (0 ≤ δ + b345.1) := by
                dsimp only [δ, b12, b345]
                by_cases hr1 : r = 1
                · have := hbp.2.2.2.2.2.2.2.1 hr1; omega
                · have := hbp.2.2.2.2.2.2.2.2.1 (by omega); omega
              have hneg2 : ¬ (0 ≤ δ + b345.1 + b345.2.1) := by
                dsimp only [δ, b12, b345]
                by_cases hr1 : r = 1
                · have := hbp.2.2.2.2.2.2.2.1 hr1; omega
                · have := hbp.2.2.2.2.2.2.2.2.1 (by omega); omega
              rw [hsp1, hsp2, repMod, repMod, if_neg hneg1, if_neg hneg2] at hreq
              omega

            · rw [if_neg a5] at hzeq
              have hp1_last : p1 = 4 * t + 1 := by omega
              split_ifs at hzeq <;> omega

/-! ### Part 2D: Support Bounds, Surjectivity, and `IsGloballySimpleIntHeffter` for `H3` -/

private lemma H3_bounds (n k : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n) :
    ∀ r c : Fin n, ∀ x : ℤ, H3 n k r c = some x → 1 ≤ x.natAbs ∧ x.natAbs ≤ n * k := by
  intro r c x hx
  have hn : 15 ≤ n := by omega
  have hkt : k = 4 * ((k - 5) / 4) + 5 := by omega
  dsimp only [H3, H3Raw] at hx
  cases hB : H3Base n (r.val + 1) (c.val + 1) with
  | some v =>
    rw [hB] at hx; injection hx with hxv; subst hxv
    unfold H3Base at hB; dsimp only at hB
    have h5nk : 5 * n ≤ n * k := by nlinarith
    have h1 : r.val < n := r.isLt
    by_cases hd0 : (r.val + 1 + n - (c.val + 1)) % n = 0
    · rw [if_pos hd0] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
    · rw [if_neg hd0] at hB
      by_cases hd1 : (r.val + 1 + n - (c.val + 1)) % n = n - 1
      · rw [if_pos hd1] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
      · rw [if_neg hd1] at hB
        by_cases hd2 : (r.val + 1 + n - (c.val + 1)) % n = 1
        · rw [if_pos hd2] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
        · rw [if_neg hd2] at hB
          by_cases hd3 : (r.val + 1 + n - (c.val + 1)) % n = (n + 1) / 2 - 1
          · rw [if_pos hd3] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
          · rw [if_neg hd3] at hB
            by_cases hd4 : (r.val + 1 + n - (c.val + 1)) % n = (n + 1) / 2
            · rw [if_pos hd4] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
            · rw [if_neg hd4] at hB; cases hB
  | none =>
    rw [hB] at hx
    set d := (r.val + 1 + n - (c.val + 1)) % n
    set t := (k - 5) / 4
    have h1 : r.val < n := r.isLt
    have h2 : c.val < n := c.isLt
    have h3 : (c.val + 1 + n - (n + 1) / 2 - 1) % n < n := Nat.mod_lt _ (by omega)
    have hnk : ((n * k : ℕ) : ℤ) = 4 * (n : ℤ) * (t : ℤ) + 5 * (n : ℤ) := by
      rw [hkt]; push_cast; ring
    have hnz : (15 : ℤ) ≤ (n : ℤ) := by omega
    split_ifs at hx with hA hB1 hC hD
    · cases hx
      have hi : (1 : ℤ) ≤ ((d / 2 : ℕ) : ℤ) ∧ ((d / 2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hm1 : 4 * (n : ℤ) ≤ 4 * (n : ℤ) * ((d / 2 : ℕ) : ℤ) := by nlinarith only [hi.1, hnz]
      have hm2 : 4 * (n : ℤ) * ((d / 2 : ℕ) : ℤ) ≤ 4 * (n : ℤ) * (t : ℤ) := by nlinarith only [hi.2, hnz]
      omega
    · cases hx
      have hi : (1 : ℤ) ≤ (((d - 1) / 2 : ℕ) : ℤ) ∧ (((d - 1) / 2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hm1 : 4 * (n : ℤ) ≤ 4 * (n : ℤ) * (((d - 1) / 2 : ℕ) : ℤ) := by nlinarith only [hi.1, hnz]
      have hm2 : 4 * (n : ℤ) * (((d - 1) / 2 : ℕ) : ℤ) ≤ 4 * (n : ℤ) * (t : ℤ) := by nlinarith only [hi.2, hnz]
      omega
    · cases hx
      have hi : (1 : ℤ) ≤ (((d - (n + 1) / 2 + 1) / 2 : ℕ) : ℤ) ∧ (((d - (n + 1) / 2 + 1) / 2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hm1 : 4 * (n : ℤ) ≤ 4 * (n : ℤ) * (((d - (n + 1) / 2 + 1) / 2 : ℕ) : ℤ) := by nlinarith only [hi.1, hnz]
      have hm2 : 4 * (n : ℤ) * (((d - (n + 1) / 2 + 1) / 2 : ℕ) : ℤ) ≤ 4 * (n : ℤ) * (t : ℤ) := by nlinarith only [hi.2, hnz]
      omega
    · cases hx
      have hi : (1 : ℤ) ≤ (((d - (n + 1) / 2) / 2 : ℕ) : ℤ) ∧ (((d - (n + 1) / 2) / 2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hm1 : 4 * (n : ℤ) ≤ 4 * (n : ℤ) * (((d - (n + 1) / 2) / 2 : ℕ) : ℤ) := by nlinarith only [hi.1, hnz]
      have hm2 : 4 * (n : ℤ) * (((d - (n + 1) / 2) / 2 : ℕ) : ℤ) ≤ 4 * (n : ℤ) * (t : ℤ) := by nlinarith only [hi.2, hnz]
      omega

private lemma H3_surj_base_hi1 (n k m : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n)
    (hm_lo : 3 * n < m) (hm_hi : m ≤ 4 * n) :
    ∃ p : Fin n × Fin n, ∃ x : ℤ, H3 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set q := (n - 3) / 4
  have hnq : n = 4 * q + 3 ∧ h = 2 * q + 2 := by omega
  have mk_base : ∀ r1 c1 : ℕ, 1 ≤ r1 → r1 ≤ n → 1 ≤ c1 → c1 ≤ n →
      ∀ x : ℤ, H3Base n r1 c1 = some x → x.natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H3 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 c1 hr1 hru hc1 hcu x hx habs
    refine ⟨(⟨r1 - 1, by omega⟩, ⟨c1 - 1, by omega⟩), x, ?_, habs⟩
    dsimp only [H3, H3Raw]
    rw [show r1 - 1 + 1 = r1 by omega, show c1 - 1 + 1 = c1 by omega, hx]
  have mk_d1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      ∃ c1 : ℕ, 1 ≤ c1 ∧ c1 ≤ n ∧
        H3Base n r1 c1 = some (if r1 = 1 then -5 * (n : ℤ) + 1 else if r1 = 2 then -3 * (n : ℤ) - 3
          else if r1 = n then -3 * (n : ℤ) - 1
          else if r1 ≤ h then
            if r1 % 2 = 1 then -(4 * (n : ℤ) + 1) - (((r1 - 3) / 2 : ℕ) : ℤ)
            else -(3 * (n : ℤ) + 4) - (((r1 - 4) / 2 : ℕ) : ℤ)
          else
            if (r1 - h) % 2 = 1 then -(4 * (n : ℤ) - (q : ℤ)) + (((r1 - h - 1) / 2 : ℕ) : ℤ)
            else -(5 * (n : ℤ) - (q : ℤ) - 3) + (((r1 - h - 2) / 2 : ℕ) : ℤ)) := by
    intro r1 hr1 hru
    refine ⟨((r1 - 1 + n - 1) % n) + 1, by omega, by have := Nat.mod_lt (r1 - 1 + n - 1) (show 0 < n by omega); omega, ?_⟩
    unfold H3Base; dsimp only
    rw [mod_diag_col hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have mk_dn1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      ∃ c1 : ℕ, 1 ≤ c1 ∧ c1 ≤ n ∧
        H3Base n r1 c1 = some (if r1 = 1 then 5 * (n : ℤ) - 2 else if r1 = n - 1 then 5 * (n : ℤ)
          else if r1 = n then 3 * (n : ℤ) + 2
          else if r1 ≤ h - 1 then
            if r1 % 2 = 0 then 4 * (n : ℤ) - (((r1 - 2) / 2 : ℕ) : ℤ)
            else 5 * (n : ℤ) - 3 - (((r1 - 3) / 2 : ℕ) : ℤ)
          else if r1 = h then 4 * (n : ℤ) + (q : ℤ) + 1
          else
            if (r1 - h) % 2 = 0 then 4 * (n : ℤ) + (q : ℤ) + 1 + (((r1 - h) / 2 : ℕ) : ℤ)
            else 3 * (n : ℤ) + (q : ℤ) + 4 + (((r1 - h - 1) / 2 : ℕ) : ℤ)) := by
    intro r1 hr1 hru
    refine ⟨(r1 % n) + 1, by omega, by have := Nat.mod_lt r1 (show 0 < n by omega); omega, ?_⟩
    unfold H3Base; dsimp only
    rw [mod_diag_pred hr1 hru (by omega), if_neg (by omega), if_pos rfl]
  by_cases c1 : m = 3 * n + 1
  · obtain ⟨c, hc1, hcu, hx⟩ := mk_d1 n (by omega) le_rfl
    exact mk_base _ c (by omega) le_rfl hc1 hcu _ hx (by split_ifs <;> omega)
  · by_cases c2 : m = 3 * n + 2
    · obtain ⟨c, hc1, hcu, hx⟩ := mk_dn1 n (by omega) le_rfl
      exact mk_base _ c (by omega) le_rfl hc1 hcu _ hx (by split_ifs <;> omega)
    · by_cases c3 : m = 3 * n + 3
      · obtain ⟨c, hc1, hcu, hx⟩ := mk_d1 2 (by omega) (by omega)
        exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
      · by_cases c4 : m ≤ 3 * n + q + 3
        · obtain ⟨c, hc1, hcu, hx⟩ := mk_d1 (4 + 2 * (m - (3 * n + 4))) (by omega) (by omega)
          exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
        · by_cases c5 : m ≤ 3 * n + 2 * q + 3
          · obtain ⟨c, hc1, hcu, hx⟩ := mk_dn1 (h + 1 + 2 * (m - (3 * n + q + 4))) (by omega) (by omega)
            exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
          · by_cases c6 : m ≤ 4 * n - q
            · obtain ⟨c, hc1, hcu, hx⟩ := mk_d1 (h + 1 + 2 * (4 * n - q - m)) (by omega) (by omega)
              exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
            · obtain ⟨c, hc1, hcu, hx⟩ := mk_dn1 (2 + 2 * (4 * n - m)) (by omega) (by omega)
              exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)

private lemma H3_surj_base_hi2 (n k m : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n)
    (hm_lo : 4 * n < m) (hm_hi : m ≤ 5 * n) :
    ∃ p : Fin n × Fin n, ∃ x : ℤ, H3 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set q := (n - 3) / 4
  have hnq : n = 4 * q + 3 ∧ h = 2 * q + 2 := by omega
  have mk_base : ∀ r1 c1 : ℕ, 1 ≤ r1 → r1 ≤ n → 1 ≤ c1 → c1 ≤ n →
      ∀ x : ℤ, H3Base n r1 c1 = some x → x.natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H3 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 c1 hr1 hru hc1 hcu x hx habs
    refine ⟨(⟨r1 - 1, by omega⟩, ⟨c1 - 1, by omega⟩), x, ?_, habs⟩
    dsimp only [H3, H3Raw]
    rw [show r1 - 1 + 1 = r1 by omega, show c1 - 1 + 1 = c1 by omega, hx]
  have mk_d1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      ∃ c1 : ℕ, 1 ≤ c1 ∧ c1 ≤ n ∧
        H3Base n r1 c1 = some (if r1 = 1 then -5 * (n : ℤ) + 1 else if r1 = 2 then -3 * (n : ℤ) - 3
          else if r1 = n then -3 * (n : ℤ) - 1
          else if r1 ≤ h then
            if r1 % 2 = 1 then -(4 * (n : ℤ) + 1) - (((r1 - 3) / 2 : ℕ) : ℤ)
            else -(3 * (n : ℤ) + 4) - (((r1 - 4) / 2 : ℕ) : ℤ)
          else
            if (r1 - h) % 2 = 1 then -(4 * (n : ℤ) - (q : ℤ)) + (((r1 - h - 1) / 2 : ℕ) : ℤ)
            else -(5 * (n : ℤ) - (q : ℤ) - 3) + (((r1 - h - 2) / 2 : ℕ) : ℤ)) := by
    intro r1 hr1 hru
    refine ⟨((r1 - 1 + n - 1) % n) + 1, by omega, by have := Nat.mod_lt (r1 - 1 + n - 1) (show 0 < n by omega); omega, ?_⟩
    unfold H3Base; dsimp only
    rw [mod_diag_col hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have mk_dn1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      ∃ c1 : ℕ, 1 ≤ c1 ∧ c1 ≤ n ∧
        H3Base n r1 c1 = some (if r1 = 1 then 5 * (n : ℤ) - 2 else if r1 = n - 1 then 5 * (n : ℤ)
          else if r1 = n then 3 * (n : ℤ) + 2
          else if r1 ≤ h - 1 then
            if r1 % 2 = 0 then 4 * (n : ℤ) - (((r1 - 2) / 2 : ℕ) : ℤ)
            else 5 * (n : ℤ) - 3 - (((r1 - 3) / 2 : ℕ) : ℤ)
          else if r1 = h then 4 * (n : ℤ) + (q : ℤ) + 1
          else
            if (r1 - h) % 2 = 0 then 4 * (n : ℤ) + (q : ℤ) + 1 + (((r1 - h) / 2 : ℕ) : ℤ)
            else 3 * (n : ℤ) + (q : ℤ) + 4 + (((r1 - h - 1) / 2 : ℕ) : ℤ)) := by
    intro r1 hr1 hru
    refine ⟨(r1 % n) + 1, by omega, by have := Nat.mod_lt r1 (show 0 < n by omega); omega, ?_⟩
    unfold H3Base; dsimp only
    rw [mod_diag_pred hr1 hru (by omega), if_neg (by omega), if_pos rfl]
  by_cases c8 : m ≤ 4 * n + q
  · obtain ⟨c, hc1, hcu, hx⟩ := mk_d1 (3 + 2 * (m - (4 * n + 1))) (by omega) (by omega)
    exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
  · by_cases c9 : m ≤ 4 * n + 2 * q
    · obtain ⟨c, hc1, hcu, hx⟩ := mk_dn1 (h + 2 * (m - (4 * n + q + 1))) (by omega) (by omega)
      exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
    · by_cases c10 : m ≤ 5 * n - q - 3
      · obtain ⟨c, hc1, hcu, hx⟩ := mk_d1 (h + 2 + 2 * (5 * n - q - 3 - m)) (by omega) (by omega)
        exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
      · by_cases c11 : m ≤ 5 * n - 3
        · obtain ⟨c, hc1, hcu, hx⟩ := mk_dn1 (3 + 2 * (5 * n - 3 - m)) (by omega) (by omega)
          exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
        · by_cases c12 : m = 5 * n - 2
          · obtain ⟨c, hc1, hcu, hx⟩ := mk_dn1 1 (by omega) (by omega)
            exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
          · by_cases c13 : m = 5 * n - 1
            · obtain ⟨c, hc1, hcu, hx⟩ := mk_d1 1 (by omega) (by omega)
              exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
            · obtain ⟨c, hc1, hcu, hx⟩ := mk_dn1 (n - 1) (by omega) (by omega)
              exact mk_base _ c (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)

private lemma H3_surj_base_hi (n k m : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n)
    (hm_lo : 3 * n < m) (hm_hi : m ≤ 5 * n) :
    ∃ p : Fin n × Fin n, ∃ x : ℤ, H3 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  by_cases h4n : m ≤ 4 * n
  · exact H3_surj_base_hi1 n k m hn4 hk4 hk13 hkn hm_lo h4n
  · exact H3_surj_base_hi2 n k m hn4 hk4 hk13 hkn (by omega) hm_hi

private lemma H3_surj_aug (n k m : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n)
    (h5n : ¬ m ≤ 5 * n) (hmnk : m ≤ n * k) :
    ∃ p : Fin n × Fin n, ∃ x : ℤ, H3 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set q := (n - 3) / 4
  set t := (k - 5) / 4
  have hnq : n = 4 * q + 3 ∧ h = 2 * q + 2 ∧ k = 4 * t + 5 ∧ 2 ≤ t := by omega
  set i := (m - 5 * n - 1) / (4 * n) + 1
  set u := (m - 5 * n - 1) % (4 * n)
  have hmu : m = n + 4 * n * i + 1 + u ∧ 1 ≤ i ∧ i ≤ t ∧ u < 4 * n := by
    have hdiv := Nat.div_add_mod (m - 5 * n - 1) (4 * n)
    have hmod := Nat.mod_lt (m - 5 * n - 1) (show 0 < 4 * n by omega)
    have hnk_eq : n * k = 4 * n * t + 5 * n := by rw [hnq.2.2.1]; ring
    have hi_le : (m - 5 * n - 1) / (4 * n) < t := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hmnk, hnk_eq, show m - 5 * n - 1 + 5 * n + 1 = m by omega]
    have hi1 : 1 ≤ i ∧ i ≤ t := ⟨Nat.succ_le_succ (Nat.zero_le _), hi_le⟩
    refine ⟨?_, hi1.1, hi1.2, hmod⟩
    have h1 : m - 5 * n - 1 = 4 * n * (i - 1) + u := by
      dsimp only [i, u]; rw [Nat.add_sub_cancel]; exact hdiv.symm
    have hi_sub : i = (i - 1) + 1 := by omega
    calc m = (m - 5 * n - 1) + 5 * n + 1 := by omega
      _ = (4 * n * (i - 1) + u) + 5 * n + 1 := by rw [h1]
      _ = n + 4 * n * ((i - 1) + 1) + 1 + u := by ring
      _ = n + 4 * n * i + 1 + u := by rw [← hi_sub]
  have mk_aug : ∀ d c1 : ℕ, 1 ≤ c1 → c1 ≤ n →
      ((2 ≤ d ∧ d ≤ 2 * t + 1) ∨ (h + 1 ≤ d ∧ d ≤ h + 2 * t)) →
      let r1 := ((c1 - 1 + d) % n) + 1
      H3Base n r1 c1 = none ∧ (r1 + n - c1) % n = d := by
    intro d c1 hc1 hcu hd_rng
    have hd_eq : (((c1 - 1 + d) % n) + 1 + n - c1) % n = d :=
      mod_diag_row hc1 hcu (by rcases hd_rng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    refine ⟨?_, hd_eq⟩
    cases hB : H3Base n (((c1 - 1 + d) % n) + 1) c1 with
    | none => rfl
    | some _ =>
      have hb := (H3Base_isSome_iff n (((c1 - 1 + d) % n) + 1) c1 hn hn4 ⟨by omega, by have := Nat.mod_lt (c1 - 1 + d) (show 0 < n by omega); omega⟩ ⟨hc1, hcu⟩).mp (by rw [hB]; rfl)
      dsimp only at hb; rw [hd_eq] at hb
      rcases hd_rng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hu2n : u < 2 * n
  · by_cases hev : u % 2 = 0
    · set c1 := u / 2 + 1
      set d := 2 * i
      have ⟨hnb, hdeq⟩ := mk_aug d c1 (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
      refine ⟨(⟨((c1 - 1 + d) % n), Nat.mod_lt _ (by omega)⟩, ⟨c1 - 1, by omega⟩), (m : ℤ), ?_, by omega⟩
      dsimp only [H3, H3Raw]
      rw [show c1 - 1 + 1 = c1 by omega, hnb, hdeq, if_pos (by omega), if_pos (by omega)]
      rw [show d / 2 = i by omega]
      have hm_eq : m = n + 4 * n * i + 1 + 2 * (c1 - 1) := by dsimp only [c1]; omega
      rw [hm_eq]; push_cast; ring
    · set j := (u - 1) / 2
      set c1 := ((h + j) % n) + 1
      set d := h + 2 * i - 1
      have hc1_le : c1 ≤ n := by have := Nat.mod_lt (h + j) (show 0 < n by omega); omega
      have ⟨hnb, hdeq⟩ := mk_aug d c1 (by omega) hc1_le (Or.inr ⟨by omega, by omega⟩)
      refine ⟨(⟨((c1 - 1 + d) % n), Nat.mod_lt _ (by omega)⟩, ⟨c1 - 1, by omega⟩), -(m : ℤ), ?_, by omega⟩
      dsimp only [H3, H3Raw]
      rw [show c1 - 1 + 1 = c1 by omega, hnb, hdeq, if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      have hj_back : (c1 + n - h - 1) % n = j := by
        dsimp only [c1]
        rw [show ((h + j) % n) + 1 + n - h - 1 = (h + j) % n + (n - h) by omega,
            Nat.mod_add_mod, show h + j + (n - h) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [show (d - h + 1) / 2 = i by omega, hj_back]
      have hm_eq : m = n + 4 * n * i + 2 + 2 * j := by dsimp only [j]; omega
      rw [hm_eq]; push_cast; ring
  · by_cases hev : u % 2 = 0
    · set c1 := (u - 2 * n) / 2 + 1
      set d := 2 * i + 1
      have ⟨hnb, hdeq⟩ := mk_aug d c1 (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
      refine ⟨(⟨((c1 - 1 + d) % n), Nat.mod_lt _ (by omega)⟩, ⟨c1 - 1, by omega⟩), -(m : ℤ), ?_, by omega⟩
      dsimp only [H3, H3Raw]
      rw [show c1 - 1 + 1 = c1 by omega, hnb, hdeq, if_pos (by omega), if_neg (by omega)]
      rw [show (d - 1) / 2 = i by omega]
      have hm_eq : m = 3 * n + 4 * n * i + 1 + 2 * (c1 - 1) := by dsimp only [c1]; omega
      rw [hm_eq]; push_cast; ring
    · set j := (u - 2 * n - 1) / 2
      set c1 := ((h + j) % n) + 1
      set d := h + 2 * i
      have hc1_le : c1 ≤ n := by have := Nat.mod_lt (h + j) (show 0 < n by omega); omega
      have ⟨hnb, hdeq⟩ := mk_aug d c1 (by omega) hc1_le (Or.inr ⟨by omega, by omega⟩)
      refine ⟨(⟨((c1 - 1 + d) % n), Nat.mod_lt _ (by omega)⟩, ⟨c1 - 1, by omega⟩), (m : ℤ), ?_, by omega⟩
      dsimp only [H3, H3Raw]
      rw [show c1 - 1 + 1 = c1 by omega, hnb, hdeq, if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      have hj_back : (c1 + n - h - 1) % n = j := by
        dsimp only [c1]
        rw [show ((h + j) % n) + 1 + n - h - 1 = (h + j) % n + (n - h) by omega,
            Nat.mod_add_mod, show h + j + (n - h) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [show (d - h) / 2 = i by omega, hj_back]
      have hm_eq : m = 3 * n + 4 * n * i + 2 + 2 * j := by dsimp only [j]; omega
      rw [hm_eq]; push_cast; ring

private lemma H3_surj (n k : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n * k → ∃ p : Fin n × Fin n, ∃ x : ℤ, H3 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  intro m hm1 hmnk
  have hn : 15 ≤ n := by omega
  set h := (n + 1) / 2
  set q := (n - 3) / 4
  set t := (k - 5) / 4
  have hnq : n = 4 * q + 3 ∧ h = 2 * q + 2 ∧ k = 4 * t + 5 ∧ 2 ≤ t := by omega
  -- Helper: produce `(r, c)` from 1-indexed `r1, c1 ∈ [1, n]`
  have mk_base : ∀ r1 c1 : ℕ, 1 ≤ r1 → r1 ≤ n → 1 ≤ c1 → c1 ≤ n →
      ∀ x : ℤ, H3Base n r1 c1 = some x → x.natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H3 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 c1 hr1 hru hc1 hcu x hx habs
    refine ⟨(⟨r1 - 1, by omega⟩, ⟨c1 - 1, by omega⟩), x, ?_, habs⟩
    dsimp only [H3, H3Raw]
    rw [show r1 - 1 + 1 = r1 by omega, show c1 - 1 + 1 = c1 by omega, hx]
  by_cases h5n : m ≤ 5 * n
  · by_cases h1n : m ≤ n
    · -- `m ∈ [1..n]` on `d = 0` (`c1 = r1`)
      have hd0 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
          ∃ x : ℤ, H3Base n r1 r1 = some x ∧
            x = (if r1 = 1 then (n : ℤ) - 1 else if r1 = 2 then -(n : ℤ) + 2 else if r1 ≤ h - 1 then -(n : ℤ) + (r1 : ℤ)
                 else if r1 = h then -(n : ℤ) else if r1 ≤ n - 2 then (n : ℤ) - (r1 : ℤ)
                 else if r1 = n - 1 then -(h : ℤ) + 1 else 1) := by
        intro r1 hr1 hru; refine ⟨_, ?_, rfl⟩; unfold H3Base; dsimp only; rw [mod_diag_zero, if_pos rfl]
      by_cases hm_1 : m = 1
      · obtain ⟨x, hx, hxv⟩ := hd0 n (by omega) le_rfl
        exact mk_base n n (by omega) le_rfl (by omega) le_rfl x hx (by rw [hxv]; split_ifs <;> omega)
      · by_cases hm_h1 : m = h - 1
        · obtain ⟨x, hx, hxv⟩ := hd0 (n - 1) (by omega) (by omega)
          exact mk_base (n - 1) (n - 1) (by omega) (by omega) (by omega) (by omega) x hx (by rw [hxv]; split_ifs <;> omega)
        · by_cases hm_n1 : m = n - 1
          · obtain ⟨x, hx, hxv⟩ := hd0 1 (by omega) (by omega)
            exact mk_base 1 1 (by omega) (by omega) (by omega) (by omega) x hx (by rw [hxv]; split_ifs <;> omega)
          · by_cases hm_n : m = n
            · obtain ⟨x, hx, hxv⟩ := hd0 h (by omega) (by omega)
              exact mk_base h h (by omega) (by omega) (by omega) (by omega) x hx (by rw [hxv]; split_ifs <;> omega)
            · obtain ⟨x, hx, hxv⟩ := hd0 (n - m) (by omega) (by omega)
              exact mk_base (n - m) (n - m) (by omega) (by omega) (by omega) (by omega) x hx (by rw [hxv]; split_ifs <;> omega)
    · by_cases h3n : m ≤ 3 * n
      · -- `m ∈ [n+1..3n]` on `d = h - 1` and `d = h`
        have mk_dh : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
            ∃ c1 : ℕ, 1 ≤ c1 ∧ c1 ≤ n ∧
              H3Base n r1 c1 = some (if r1 = 1 then 2 * (n : ℤ) + 2 else if r1 = h then 2 * (n : ℤ) + 1
                else if r1 ≤ h - 1 then 3 * (n : ℤ) - 1 - 2 * ((r1 - 2 : ℕ) : ℤ)
                else (n : ℤ) + 1 + 2 * ((r1 - h - 1 : ℕ) : ℤ)) := by
          intro r1 hr1 hru
          refine ⟨((r1 - 1 + n - h) % n) + 1, by omega, by have := Nat.mod_lt (r1 - 1 + n - h) (show 0 < n by omega); omega, ?_⟩
          unfold H3Base; dsimp only
          rw [mod_diag_col hr1 hru (by omega)]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        have mk_dh1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
            ∃ c1 : ℕ, 1 ≤ c1 ∧ c1 ≤ n ∧
              H3Base n r1 c1 = some (if r1 = h then -2 * (n : ℤ) + 1 else if r1 = n then -2 * (n : ℤ)
                else if r1 ≤ h - 1 then -3 * (n : ℤ) + 2 * ((r1 - 1 : ℕ) : ℤ)
                else -((n : ℤ) + 2) - 2 * ((r1 - h - 1 : ℕ) : ℤ)) := by
          intro r1 hr1 hru
          refine ⟨((r1 - 1 + n - (h - 1)) % n) + 1, by omega, by have := Nat.mod_lt (r1 - 1 + n - (h - 1)) (show 0 < n by omega); omega, ?_⟩
          unfold H3Base; dsimp only
          rw [mod_diag_col hr1 hru (by omega)]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        by_cases h2n2 : m ≤ 2 * n - 2
        · by_cases hev : m % 2 = 0
          · obtain ⟨c1, hc1, hcu, hx⟩ := mk_dh (h + 1 + (m - n - 1) / 2) (by omega) (by omega)
            exact mk_base _ c1 (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
          · obtain ⟨c1, hc1, hcu, hx⟩ := mk_dh1 (h + 1 + (m - n - 2) / 2) (by omega) (by omega)
            exact mk_base _ c1 (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
        · by_cases h2n1 : m = 2 * n - 1
          · obtain ⟨c1, hc1, hcu, hx⟩ := mk_dh1 h (by omega) (by omega)
            exact mk_base _ c1 (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
          · by_cases h2n0 : m = 2 * n
            · obtain ⟨c1, hc1, hcu, hx⟩ := mk_dh1 n (by omega) (by omega)
              exact mk_base _ c1 (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
            · by_cases h2np1 : m = 2 * n + 1
              · obtain ⟨c1, hc1, hcu, hx⟩ := mk_dh h (by omega) (by omega)
                exact mk_base _ c1 (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
              · by_cases h2np2 : m = 2 * n + 2
                · obtain ⟨c1, hc1, hcu, hx⟩ := mk_dh 1 (by omega) (by omega)
                  exact mk_base _ c1 (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
                · by_cases hev : m % 2 = 0
                  · obtain ⟨c1, hc1, hcu, hx⟩ := mk_dh (2 + (3 * n - 1 - m) / 2) (by omega) (by omega)
                    exact mk_base _ c1 (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
                  · obtain ⟨c1, hc1, hcu, hx⟩ := mk_dh1 (1 + (3 * n - m) / 2) (by omega) (by omega)
                    exact mk_base _ c1 (by omega) (by omega) hc1 hcu _ hx (by split_ifs <;> omega)
      · exact H3_surj_base_hi n k m hn4 hk4 hk13 hkn (by omega) h5n
  · exact H3_surj_aug n k m hn4 hk4 hk13 hkn h5n hmnk

private theorem H3_isGloballySimpleIntHeffter (n k : ℕ) (hn4 : n % 4 = 3) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) :
    IsGloballySimpleIntHeffter n k (H3 n k) := by
  have hrow_card : ∀ r : Fin n, (Finset.univ.filter fun c : Fin n => (H3 n k r c).isSome).card = k := by
    intro r
    rw [card_isSome_eq_length_filterMap]
    have hrot := H3_row_filterMap_rotate n k hn4 hk4 hk13 hkn r
    have hlen_eq : ((List.finRange n).filterMap fun c => H3 n k r c).length = (H3RowList n k (r.val + 1)).length := by
      rw [← hrot, filterMap_rotate, List.length_rotate]
    rw [hlen_eq]
    exact (H3RowList_props n k (r.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩).1
  have hcol_card : ∀ c : Fin n, (Finset.univ.filter fun r : Fin n => (H3 n k r c).isSome).card = k := by
    intro c
    rw [card_isSome_eq_length_filterMap]
    have hrot := H3_col_filterMap_rotate n k hn4 hk4 hk13 hkn c
    have hlen_eq : ((List.finRange n).filterMap fun r => H3 n k r c).length = (H3ColList n k (c.val + 1)).length := by
      rw [← hrot, filterMap_rotate, List.length_rotate]
    rw [hlen_eq]
    exact (H3ColList_props n k (c.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩).1
  have hbnd := H3_bounds n k hn4 hk4 hk13 hkn
  have hsurj := H3_surj n k hn4 hk4 hk13 hkn
  have huniq := support_unique_of_surj n k (H3 n k) hrow_card hbnd hsurj
  have hrow_sum : ∀ r : Fin n, (∑ c : Fin n, (H3 n k r c).getD 0) = 0 := by
    intro r
    rw [sum_getD_eq_sum_filterMap]
    have hrot := H3_row_filterMap_rotate n k hn4 hk4 hk13 hkn r
    have hsum_eq : ((List.finRange n).filterMap fun c => H3 n k r c).sum = (H3RowList n k (r.val + 1)).sum := by
      rw [← hrot, filterMap_rotate]; exact (List.rotate_perm _ _).sum_eq.symm
    rw [hsum_eq]
    exact (H3RowList_props n k (r.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩).2.1
  have hcol_sum : ∀ c : Fin n, (∑ r : Fin n, (H3 n k r c).getD 0) = 0 := by
    intro c
    rw [sum_getD_eq_sum_filterMap]
    have hrot := H3_col_filterMap_rotate n k hn4 hk4 hk13 hkn c
    have hsum_eq : ((List.finRange n).filterMap fun r => H3 n k r c).sum = (H3ColList n k (c.val + 1)).sum := by
      rw [← hrot, filterMap_rotate]; exact (List.rotate_perm _ _).sum_eq.symm
    rw [hsum_eq]
    exact (H3ColList_props n k (c.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩).2.1
  have hrow_nodup : ∀ r : Fin n, (partialSumsMod (2 * n * k + 1) ((List.finRange n).filterMap fun c => H3 n k r c)).Nodup := by
    intro r
    have hrot := H3_row_filterMap_rotate n k hn4 hk4 hk13 hkn r
    have hprops := H3RowList_props n k (r.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩
    rw [filterMap_rotate] at hrot
    have hsum0 : ((List.finRange n).filterMap fun c => H3 n k r c).sum = 0 := by
      rw [← sum_getD_eq_sum_filterMap]; exact hrow_sum r
    exact partialSumsMod_of_rotate (2 * n * k + 1) _ hsum0 _ (by rw [hrot]; exact hprops.2.2)
  have hcol_nodup : ∀ c : Fin n, (partialSumsMod (2 * n * k + 1) ((List.finRange n).filterMap fun r => H3 n k r c)).Nodup := by
    intro c
    have hrot := H3_col_filterMap_rotate n k hn4 hk4 hk13 hkn c
    have hprops := H3ColList_props n k (c.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩
    rw [filterMap_rotate] at hrot
    have hsum0 : ((List.finRange n).filterMap fun r => H3 n k r c).sum = 0 := by
      rw [← sum_getD_eq_sum_filterMap]; exact hcol_sum c
    exact partialSumsMod_of_rotate (2 * n * k + 1) _ hsum0 _ (by rw [hrot]; exact hprops.2.2)
  exact ⟨hrow_card, hcol_card, hbnd, huniq, hrow_sum, hcol_sum, hrow_nodup, hcol_nodup⟩

/-! ### Part 3: Construction for `n ≡ 0 (mod 4)` and `k ≡ 1 (mod 4)` -/

/-- Base `H(n; 5)` array for `n ≡ 0 (mod 4)`, `n ≥ 16`, using 1-indexed `(r, c) ∈ {1..n}²`. -/
private def H0Base (n r c : ℕ) : Option ℤ :=
  let h := n / 2
  let q := n / 4
  let d := (r + n - c) % n
  if d = 0 then
    some <|
      if r = 1 then 3 * (n : ℤ) - 2
      else if r ≤ h then
        if r % 2 = 0 then -(4 * (n : ℤ) - 1) - (((r - 2) / 2 : ℕ) : ℤ)
        else -(3 * (n : ℤ) + 2) - (((r - 3) / 2 : ℕ) : ℤ)
      else if r ≤ n - 2 then
        if (r - h) % 2 = 1 then -(4 * (n : ℤ) - (q : ℤ) - 2) + (((r - h - 1) / 2 : ℕ) : ℤ)
        else -(5 * (n : ℤ) - (q : ℤ) - 4) + (((r - h - 2) / 2 : ℕ) : ℤ)
      else if r = n - 1 then -3 * (n : ℤ) + 1
      else 2 * (n : ℤ) - 1
  else if d = n - 1 then
    some <|
      if r = 1 then -((n : ℤ) - 2)
      else if r ≤ h - 1 then -((n : ℤ) - 2) + ((r - 1 : ℕ) : ℤ)
      else if r = h then 5 * (n : ℤ) - 3
      else if r ≤ n - 3 then ((h : ℤ) - 2) - ((r - h - 1 : ℕ) : ℤ)
      else if r = n - 2 then -(h : ℤ) + 1
      else if r = n - 1 then -2 * (n : ℤ) + 4
      else 1
  else if d = n - 2 then
    some <|
      if r = 1 then 4 * (n : ℤ) - 2
      else if r ≤ h - 1 then
        if r % 2 = 0 then 5 * (n : ℤ) - 5 - (((r - 2) / 2 : ℕ) : ℤ)
        else 4 * (n : ℤ) - 2 - (((r - 1) / 2 : ℕ) : ℤ)
      else if r = h then 4 * (n : ℤ) + (q : ℤ) - 1
      else if r ≤ n - 3 then
        if (r - h) % 2 = 1 then 3 * (n : ℤ) + (q : ℤ) + 1 + (((r - h - 1) / 2 : ℕ) : ℤ)
        else 4 * (n : ℤ) + (q : ℤ) - 1 + (((r - h) / 2 : ℕ) : ℤ)
      else if r = n - 2 then 5 * (n : ℤ) - 2
      else if r = n - 1 then -2 * (n : ℤ)
      else 5 * (n : ℤ) - 4
  else if d = h - 1 then
    some <|
      if r = 1 then -(3 * (n : ℤ) - 3)
      else if r ≤ h - 1 then -(3 * (n : ℤ) - 3) + 2 * ((r - 1 : ℕ) : ℤ)
      else if r = h then -2 * (n : ℤ) + 2
      else if r ≤ n - 2 then -(n : ℤ) - 2 * ((r - h - 1 : ℕ) : ℤ)
      else if r = n - 1 then 5 * (n : ℤ)
      else -2 * (n : ℤ) + 3
  else if d = h then
    some <|
      if r = 1 then -3 * (n : ℤ) - 1
      else if r ≤ h - 1 then (3 * (n : ℤ) - 4) - 2 * ((r - 2 : ℕ) : ℤ)
      else if r = h then -3 * (n : ℤ)
      else if r ≤ n - 1 then ((n : ℤ) - 1) + 2 * ((r - h - 1 : ℕ) : ℤ)
      else -5 * (n : ℤ) + 1
  else none

/-- Full `H(n; k)` array for `n ≡ 0 (mod 4)`, `k ≡ 1 (mod 4)`, `13 ≤ k < n`, 1-indexed `(r, c)`. -/
private def H0Raw (n k r c : ℕ) : Option ℤ :=
  let h := n / 2
  let t := (k - 5) / 4
  let d := (r + n - c) % n
  match H0Base n r c with
  | some v => some v
  | none =>
    if 3 ≤ d ∧ d ≤ 2 * t + 2 then
      if d % 2 = 1 then
        let i := (d - 1) / 2
        some (-(n : ℤ) - 4 * (n : ℤ) * (i : ℤ) - 1 - 4 * ((c - 1 : ℕ) : ℤ))
      else
        let i := (d - 2) / 2
        some ((n : ℤ) + 4 * (n : ℤ) * (i : ℤ) + 3 + 4 * ((c - 1 : ℕ) : ℤ))
    else if h + 1 ≤ d ∧ d ≤ h + 2 * t then
      let j := (c + n - h - 3) % n
      if (d - h) % 2 = 1 then
        let i := (d - h + 1) / 2
        some ((n : ℤ) + 4 * (n : ℤ) * (i : ℤ) + 2 + 4 * (j : ℤ))
      else
        let i := (d - h) / 2
        some (-(n : ℤ) - 4 * (n : ℤ) * (i : ℤ) - 4 - 4 * (j : ℤ))
    else none

private def H0 (n k : ℕ) (r c : Fin n) : Option ℤ :=
  H0Raw n k (r.val + 1) (c.val + 1)

private lemma H0Base_isSome_iff (n r c : ℕ) (_hn : 16 ≤ n) (_hn4 : n % 4 = 0)
    (_hr : 1 ≤ r ∧ r ≤ n) (_hc : 1 ≤ c ∧ c ≤ n) :
    (H0Base n r c).isSome ↔
      let d := (r + n - c) % n
      let h := n / 2
      d = 0 ∨ d = n - 1 ∨ d = n - 2 ∨ d = h - 1 ∨ d = h := by
  unfold H0Base; dsimp only
  by_cases h0 : (r + n - c) % n = 0
  · simp [h0]
  · rw [if_neg h0]
    by_cases h1 : (r + n - c) % n = n - 1
    · simp [h1]
    · rw [if_neg h1]
      by_cases h2 : (r + n - c) % n = n - 2
      · simp [h2]
      · rw [if_neg h2]
        by_cases h3 : (r + n - c) % n = n / 2 - 1
        · simp [h3]
        · rw [if_neg h3]
          by_cases h4 : (r + n - c) % n = n / 2
          · simp [h4]
          · simp [h0, h1, h2, h3, h4]

private lemma H0Raw_isSome_iff (n k r c : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) (hc : 1 ≤ c ∧ c ≤ n) :
    (H0Raw n k r c).isSome ↔
      let d := (r + n - c) % n
      let h := n / 2
      let t := (k - 5) / 4
      d = 0 ∨ d = n - 1 ∨ d = n - 2 ∨ d = h - 1 ∨ d = h ∨
      (3 ≤ d ∧ d ≤ 2 * t + 2) ∨ (h + 1 ≤ d ∧ d ≤ h + 2 * t) := by
  unfold H0Raw; dsimp only
  cases hB : H0Base n r c with
  | some v =>
    have hb := (H0Base_isSome_iff n r c (by omega) hn4 hr hc).mp (by rw [hB]; rfl)
    simp only [Option.isSome_some, true_iff]; tauto
  | none =>
    have hnb : ¬ ((r + n - c) % n = 0 ∨ (r + n - c) % n = n - 1 ∨ (r + n - c) % n = n - 2 ∨
        (r + n - c) % n = n / 2 - 1 ∨ (r + n - c) % n = n / 2) := by
      intro h; have := (H0Base_isSome_iff n r c (by omega) hn4 hr hc).mpr h; rw [hB] at this; cases this
    split_ifs <;> simp_all

/-! ### Part 3A: Columns of `H0` (`n ≡ 0 mod 4`) -/

/-- Column rotation starts at `d = 3` (`s = (c + 3) % n`): `j ∈ [0, n)` has `d = (j + 3) % n`.
    Sorted `j`: `[0..2t-1] ++ [h-4, h-3] ++ [h-2..h+2t-3] ++ [n-5, n-4, n-3]`. -/
private def H0ColJs (n k : ℕ) : List ℕ :=
  let h := n / 2
  let t := (k - 5) / 4
  List.range (2 * t) ++ [h - 4, h - 3] ++ (List.range (2 * t)).map (· + (h - 2)) ++ [n - 5, n - 4, n - 3]

private lemma H0ColJs_sorted (n k : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n) :
    (H0ColJs n k).Pairwise (· < ·) ∧ ∀ j ∈ H0ColJs n k, j < n := by
  unfold H0ColJs; dsimp only
  set h := n / 2
  set t := (k - 5) / 4
  have hbounds : 2 * t ≤ h - 4 ∧ h - 2 + 2 * t ≤ n - 5 ∧ 2 ≤ t := by omega
  constructor
  · apply pairwise_append_lt
    · apply pairwise_append_lt
      · apply pairwise_append_lt
        · exact List.pairwise_lt_range
        · simp; omega
        · intro a ha b hb; simp only [List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases hb with rfl | rfl <;> omega
      · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab => by omega)
      · intro a ha b hb; simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases hb with ⟨y, hy, rfl⟩; rcases ha with ha | rfl | rfl <;> omega
    · simp; omega
    · intro a ha b hb; simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with (ha | rfl | rfl) | ⟨y, hy, rfl⟩ <;> rcases hb with rfl | rfl | rfl <;> omega
  · intro j hj
    simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (((hj | rfl | rfl) | ⟨y, hy, rfl⟩) | rfl | rfl | rfl) <;> omega

private lemma H0ColJs_mem_iff (n k j : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hj : j < n) :
    j ∈ H0ColJs n k ↔
      let d := (j + 3) % n
      let h := n / 2
      let t := (k - 5) / 4
      d = 0 ∨ d = n - 1 ∨ d = n - 2 ∨ d = h - 1 ∨ d = h ∨
      (3 ≤ d ∧ d ≤ 2 * t + 2) ∨ (h + 1 ≤ d ∧ d ≤ h + 2 * t) := by
  unfold H0ColJs; dsimp only
  have hmod : (j + 3) % n = if j + 3 < n then j + 3 else j + 3 - n := mod_lt_two_mul (by omega)
  rw [hmod]
  simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((h1 | rfl | rfl) | ⟨y, hy, rfl⟩) | rfl | rfl | rfl)
    · rw [if_pos (by omega)]; right; right; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; right; right; right; omega
    · rw [if_pos (by omega)]; right; right; left; omega
    · rw [if_pos (by omega)]; right; left; omega
    · rw [if_neg (by omega)]; left; omega
  · intro hd
    by_cases hlt : j + 3 < n
    · simp only [if_pos hlt] at hd
      rcases hd with h0 | h0 | h0 | h0 | h0 | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · omega
      · right; right; left; omega
      · right; left; omega
      · left; left; right; left; omega
      · left; left; right; right; omega
      · left; left; left; omega
      · left; right; exact ⟨j - (n / 2 - 2), by omega, by omega⟩
    · simp only [if_neg hlt] at hd
      rcases hd with h0 | h0 | h0 | h0 | h0 | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · right; right; right; omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega

private def H0ColBase2 (n c : ℕ) : ℤ × ℤ :=
  let h := n / 2
  let r1 := ((c - 1 + (h - 1)) % n) + 1
  let r2 := ((c - 1 + h) % n) + 1
  ((H0Base n r1 c).getD 0, (H0Base n r2 c).getD 0)

private def H0ColBase3 (n c : ℕ) : ℤ × ℤ × ℤ :=
  let r3 := ((c - 1 + (n - 2)) % n) + 1
  let r4 := ((c - 1 + (n - 1)) % n) + 1
  ((H0Base n r3 c).getD 0, (H0Base n r4 c).getD 0, (H0Base n c c).getD 0)

private def H0ColList (n k c : ℕ) : List ℤ :=
  let h := n / 2
  let t := (k - 5) / 4
  let jc := (c + n - h - 3) % n
  let a1 := (List.range t).flatMap fun i =>
    [-(n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 1 - 4 * ((c - 1 : ℕ) : ℤ),
     (n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 3 + 4 * ((c - 1 : ℕ) : ℤ)]
  let b12 := H0ColBase2 n c
  let a2 := (List.range t).flatMap fun i =>
    [(n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 2 + 4 * (jc : ℤ),
     -(n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 4 - 4 * (jc : ℤ)]
  let b345 := H0ColBase3 n c
  a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2]

private lemma H0_col_filterMap_rotate (n k : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (c : Fin n) :
    ((List.finRange n).rotate ((c.val + 3) % n)).filterMap (fun r => H0 n k r c) =
      H0ColList n k (c.val + 1) := by
  have hn : 16 ≤ n := by omega
  rw [filterMap_finRange_rotate n ((c.val + 3) % n) (by omega) (Nat.mod_lt _ (by omega))]
  have hsorted := H0ColJs_sorted n k hn4 hk4 hk13 hkn
  let val : ℕ → ℤ := fun j => (H0 n k ⟨((c.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c).getD 0
  have hmem : ∀ j < n, H0 n k ⟨((c.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c =
      if j ∈ H0ColJs n k then some (val j) else none := by
    intro j hj
    have hd : ((((c.val + 3) % n + j) % n + 1) + n - (c.val + 1)) % n = (j + 3) % n :=
      mod_col_shift c.isLt (by omega)
    have his := H0Raw_isSome_iff n k ((((c.val + 3) % n + j) % n) + 1) (c.val + 1)
      hn4 hk4 hk13 hkn ⟨by omega, by have := Nat.mod_lt ((c.val + 3) % n + j) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩
    have hjm := H0ColJs_mem_iff n k j hn4 hk4 hk13 hkn hj
    change (H0 n k ⟨((c.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c).isSome ↔ _ at his
    dsimp only at his hjm; rw [hd] at his
    by_cases h : j ∈ H0ColJs n k
    · rw [if_pos h]
      have hs := his.mpr (hjm.mp h)
      cases hopt : H0 n k ⟨((c.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c with
      | none => rw [hopt] at hs; cases hs
      | some v => dsimp only [val]; rw [hopt]; rfl
    · rw [if_neg h]
      have hns : ¬ (H0 n k ⟨((c.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c).isSome :=
        fun hs => h (hjm.mpr (his.mp hs))
      cases hopt : H0 n k ⟨((c.val + 3) % n + j) % n, Nat.mod_lt _ (by omega)⟩ c with
      | none => rfl
      | some v => rw [hopt] at hns; exact absurd rfl hns
  rw [filterMap_range_eq_of_sorted n (H0ColJs n k) hsorted.1 hsorted.2 _ val hmem]
  unfold H0ColJs H0ColList
  dsimp only
  simp only [List.map_append, List.map_cons, List.map_nil]
  set h := n / 2
  set t := (k - 5) / 4
  have hval_base : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n → (H0Base n r1 (c.val + 1)).isSome →
      (H0Raw n k r1 (c.val + 1)).getD 0 = (H0Base n r1 (c.val + 1)).getD 0 := fun r1 _ _ hs => by
    unfold H0Raw; cases hB : H0Base n r1 (c.val + 1) with
    | none => rw [hB] at hs; cases hs
    | some v => rfl
  have hA1 : (List.range (2 * t)).map val =
      (List.range t).flatMap fun i =>
        [-(n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 1 - 4 * (c.val : ℤ),
         (n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 3 + 4 * (c.val : ℤ)] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range, flatMap_pair_length]) fun idx h1 h2 => ?_
    have hidx : idx < 2 * t := by simpa using h1
    rw [List.getElem_map, List.getElem_range, flatMap_pair_getElem t _ _ idx h2]
    have hd : ((((c.val + 3) % n + idx) % n + 1) + n - (c.val + 1)) % n = idx + 3 := by
      rw [mod_col_shift c.isLt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnb : H0Base n ((((c.val + 3) % n + idx) % n) + 1) (c.val + 1) = none := by
      cases hB : H0Base n ((((c.val + 3) % n + idx) % n) + 1) (c.val + 1) with
      | none => rfl
      | some _ =>
        have hb := (H0Base_isSome_iff n ((((c.val + 3) % n + idx) % n) + 1) (c.val + 1) hn hn4 ⟨by omega, by have := Nat.mod_lt ((c.val + 3) % n + idx) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩).mp (by rw [hB]; rfl)
        dsimp only at hb; rw [hd] at hb; omega
    dsimp only [val, H0, H0Raw]
    rw [hnb]; dsimp only
    rw [hd, if_pos (by omega)]
    by_cases hev : idx % 2 = 0
    · rw [if_pos (by omega), if_pos hev]; simp only [Option.getD_some, Nat.add_sub_cancel]
      rw [show (idx + 3 - 1) / 2 = idx / 2 + 1 by omega]
    · rw [if_neg (by omega), if_neg hev]; simp only [Option.getD_some, Nat.add_sub_cancel]
      rw [show (idx + 3 - 2) / 2 = idx / 2 + 1 by omega]
  have hA2 : ((List.range (2 * t)).map (· + (h - 2))).map val =
      (List.range t).flatMap fun i =>
        [(n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 2 + 4 * (((c.val + 1 + n - h - 3) % n : ℕ) : ℤ),
         -(n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 4 - 4 * (((c.val + 1 + n - h - 3) % n : ℕ) : ℤ)] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, flatMap_pair_length]) fun idx h1 h2 => ?_
    have hidx : idx < 2 * t := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, flatMap_pair_getElem t _ _ idx h2]
    have hd : ((((c.val + 3) % n + (idx + (h - 2))) % n + 1) + n - (c.val + 1)) % n = h + 1 + idx := by
      rw [mod_col_shift c.isLt (by omega), show idx + (h - 2) + 3 = h + 1 + idx by omega, Nat.mod_eq_of_lt (by omega)]
    have hnb : H0Base n ((((c.val + 3) % n + (idx + (h - 2))) % n) + 1) (c.val + 1) = none := by
      cases hB : H0Base n ((((c.val + 3) % n + (idx + (h - 2))) % n) + 1) (c.val + 1) with
      | none => rfl
      | some _ =>
        have hb := (H0Base_isSome_iff n ((((c.val + 3) % n + (idx + (h - 2))) % n) + 1) (c.val + 1) hn hn4 ⟨by omega, by have := Nat.mod_lt ((c.val + 3) % n + (idx + (h - 2))) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩).mp (by rw [hB]; rfl)
        dsimp only at hb; rw [hd] at hb; omega
    dsimp only [val, H0, H0Raw]
    rw [hnb]; dsimp only
    rw [hd, if_neg (by omega), if_pos (by omega)]
    by_cases hev : idx % 2 = 0
    · rw [if_pos (by omega), if_pos hev]; simp only [Option.getD_some]
      rw [show (h + 1 + idx - h + 1) / 2 = idx / 2 + 1 by omega]
    · rw [if_neg (by omega), if_neg hev]; simp only [Option.getD_some]
      rw [show (h + 1 + idx - h) / 2 = idx / 2 + 1 by omega]
  have hb1 : val (h - 4) = (H0ColBase2 n (c.val + 1)).1 := by
    dsimp only [val, H0, H0ColBase2]
    have hreq : ((c.val + 3) % n + (h - 4)) % n + 1 = ((c.val + 1 - 1 + (h - 1)) % n) + 1 := by
      rw [Nat.mod_add_mod]; congr 2; omega
    rw [hreq]; apply hval_base _ (by omega) (by have := Nat.mod_lt (c.val + 1 - 1 + (h - 1)) (show 0 < n by omega); omega)
    rw [H0Base_isSome_iff n _ (c.val + 1) hn hn4 ⟨by omega, by have := Nat.mod_lt (c.val + 1 - 1 + (h - 1)) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩]
    dsimp only; rw [mod_diag_row (by omega) (by omega) (by omega)]; tauto
  have hb2 : val (h - 3) = (H0ColBase2 n (c.val + 1)).2 := by
    dsimp only [val, H0, H0ColBase2]
    have hreq : ((c.val + 3) % n + (h - 3)) % n + 1 = ((c.val + 1 - 1 + h) % n) + 1 := by
      rw [Nat.mod_add_mod]; congr 2; omega
    rw [hreq]; apply hval_base _ (by omega) (by have := Nat.mod_lt (c.val + 1 - 1 + h) (show 0 < n by omega); omega)
    rw [H0Base_isSome_iff n _ (c.val + 1) hn hn4 ⟨by omega, by have := Nat.mod_lt (c.val + 1 - 1 + h) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩]
    dsimp only; rw [mod_diag_row (by omega) (by omega) (by omega)]; tauto
  have hb3 : val (n - 5) = (H0ColBase3 n (c.val + 1)).1 := by
    dsimp only [val, H0, H0ColBase3]
    have hreq : ((c.val + 3) % n + (n - 5)) % n + 1 = ((c.val + 1 - 1 + (n - 2)) % n) + 1 := by
      rw [Nat.mod_add_mod]; congr 2; omega
    rw [hreq]; apply hval_base _ (by omega) (by have := Nat.mod_lt (c.val + 1 - 1 + (n - 2)) (show 0 < n by omega); omega)
    rw [H0Base_isSome_iff n _ (c.val + 1) hn hn4 ⟨by omega, by have := Nat.mod_lt (c.val + 1 - 1 + (n - 2)) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩]
    dsimp only; rw [mod_diag_row (by omega) (by omega) (by omega)]; tauto
  have hb4 : val (n - 4) = (H0ColBase3 n (c.val + 1)).2.1 := by
    dsimp only [val, H0, H0ColBase3]
    have hreq : ((c.val + 3) % n + (n - 4)) % n + 1 = ((c.val + 1 - 1 + (n - 1)) % n) + 1 := by
      rw [Nat.mod_add_mod]; congr 2; omega
    rw [hreq]; apply hval_base _ (by omega) (by have := Nat.mod_lt (c.val + 1 - 1 + (n - 1)) (show 0 < n by omega); omega)
    rw [H0Base_isSome_iff n _ (c.val + 1) hn hn4 ⟨by omega, by have := Nat.mod_lt (c.val + 1 - 1 + (n - 1)) (show 0 < n by omega); omega⟩ ⟨by omega, by omega⟩]
    dsimp only; rw [mod_diag_row (by omega) (by omega) (by omega)]; tauto
  have hb5 : val (n - 3) = (H0ColBase3 n (c.val + 1)).2.2 := by
    dsimp only [val, H0, H0ColBase3]
    have hreq : ((c.val + 3) % n + (n - 3)) % n + 1 = c.val + 1 := by
      rw [Nat.mod_add_mod, show c.val + 3 + (n - 3) = n + c.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt c.isLt]
    rw [hreq]; apply hval_base _ (by omega) (by omega)
    rw [H0Base_isSome_iff n _ (c.val + 1) hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    dsimp only; rw [mod_diag_zero]; tauto
  rw [hA1, hA2, hb1, hb2, hb3, hb4, hb5]
  simp only [Nat.add_sub_cancel]

private def H0ColBaseProp (n c : ℕ) : Prop :=
  let h := n / 2
  let jc := (c + n - h - 3) % n
  let b12 := H0ColBase2 n c
  let b345 := H0ColBase3 n c
  let δ := b12.1 + b12.2
  let f1 := δ + b345.1
  let f2 := δ + b345.1 + b345.2.1
  b12.1 + b12.2 + b345.1 + b345.2.1 + b345.2.2 = 0 ∧
  (δ = 1 ∨ δ = -1 ∨ δ = -(n : ℤ) + 1 ∨ δ = -5 * (n : ℤ) + 2 ∨ δ = -5 * (n : ℤ) - 1) ∧
  ∀ t : ℕ, 2 ≤ t → 4 * t + 5 < n →
    let lb := -5 * (n : ℤ) - 1 - 4 * ((c - 1 : ℕ) : ℤ)
    let ub := 5 * (n : ℤ) + 2 * (t : ℤ) + δ + 2 + 4 * (jc : ℤ)
    lb < 2 * (t : ℤ) + b12.1 ∧ lb < δ ∧ lb < f1 ∧ lb < f2 ∧
    2 * (t : ℤ) + b12.1 < ub ∧ 2 * (t : ℤ) + δ < ub ∧ 2 * (t : ℤ) < ub ∧ f1 < ub ∧ f2 < ub ∧
    2 * (t : ℤ) + b12.1 ≠ 0 ∧ f1 ≠ 0 ∧ f2 ≠ 0 ∧
    2 * (t : ℤ) + b12.1 ≠ f1 ∧ 2 * (t : ℤ) + b12.1 ≠ f2 ∧ f1 ≠ f2 ∧
    (∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) ≠ 2 * (t : ℤ) + b12.1 ∧ 2 * (u : ℤ) ≠ f1 ∧ 2 * (u : ℤ) ≠ f2) ∧
    (∀ w : ℕ, w ≤ t → 2 * (w : ℤ) + δ ≠ 0 ∧ 2 * (w : ℤ) + δ ≠ 2 * (t : ℤ) + b12.1 ∧
      2 * (w : ℤ) + δ ≠ f1 ∧ 2 * (w : ℤ) + δ ≠ f2 ∧
      (∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) ≠ 2 * (w : ℤ) + δ))

private lemma H0ColBase_props_c1 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0ColBaseProp n 1 := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc : 1 ≤ 1 ∧ 1 ≤ n := ⟨le_rfl, by omega⟩
  rw [mod_diag_row hc.1 hc.2 (by omega), mod_diag_row hc.1 hc.2 (by omega),
      mod_diag_row hc.1 hc.2 (by omega), mod_diag_row hc.1 hc.2 (by omega), mod_diag_zero]
  have h1 : ((1 - 1 + (h - 1)) % n) + 1 = h := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((1 - 1 + h) % n) + 1 = h + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : ((1 - 1 + (n - 2)) % n) + 1 = n - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h4 : ((1 - 1 + (n - 1)) % n) + 1 = n := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hjc : (1 + n - h - 3) % n = h - 2 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (h = 1) by omega, show ¬ (h ≤ h - 1) by omega, show ¬ (h + 1 = 1) by omega,
    show ¬ (h + 1 ≤ h - 1) by omega, show ¬ (h + 1 = h) by omega, show h + 1 ≤ n - 1 by omega,
    show ¬ (n - 1 = 1) by omega, show ¬ (n - 1 ≤ h - 1) by omega, show ¬ (n - 1 = h) by omega,
    show ¬ (n - 1 ≤ n - 3) by omega, show ¬ (n - 1 = n - 2) by omega,
    show ¬ (n = 1) by omega, show ¬ (n ≤ h - 1) by omega, show ¬ (n = h) by omega,
    show ¬ (n ≤ n - 3) by omega, show ¬ (n = n - 2) by omega, show ¬ (n = n - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_c2 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0ColBaseProp n 2 := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc : 1 ≤ 2 ∧ 2 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc.1 hc.2 (by omega), mod_diag_row hc.1 hc.2 (by omega),
      mod_diag_row hc.1 hc.2 (by omega), mod_diag_row hc.1 hc.2 (by omega), mod_diag_zero]
  have h1 : ((2 - 1 + (h - 1)) % n) + 1 = h + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((2 - 1 + h) % n) + 1 = h + 2 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : ((2 - 1 + (n - 2)) % n) + 1 = n := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h4 : ((2 - 1 + (n - 1)) % n) + 1 = 1 := by rw [show 2 - 1 + (n - 1) = n by omega, Nat.mod_self]
  have hjc : (2 + n - h - 3) % n = h - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (h + 1 = 1) by omega, show ¬ (h + 1 ≤ h - 1) by omega, show ¬ (h + 1 = h) by omega,
    show h + 1 ≤ n - 2 by omega, show ¬ (h + 2 = 1) by omega, show ¬ (h + 2 ≤ h - 1) by omega,
    show ¬ (h + 2 = h) by omega, show h + 2 ≤ n - 1 by omega,
    show ¬ (n = 1) by omega, show ¬ (n ≤ h - 1) by omega, show ¬ (n = h) by omega,
    show ¬ (n ≤ n - 3) by omega, show ¬ (n = n - 2) by omega, show ¬ (n = n - 1) by omega,
    show ¬ (2 = 1) by omega, show 2 ≤ h by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_c3 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0ColBaseProp n 3 := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ 3 ∧ 3 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((3 - 1 + (h - 1)) % n) + 1 = h + 2 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((3 - 1 + h) % n) + 1 = h + 3 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : ((3 - 1 + (n - 2)) % n) + 1 = 1 := by rw [show 3 - 1 + (n - 2) = n by omega, Nat.mod_self]
  have h4 : ((3 - 1 + (n - 1)) % n) + 1 = 2 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (3 + n - h - 3) % n = h := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (h + 2 = 1) by omega, show ¬ (h + 2 ≤ h - 1) by omega, show ¬ (h + 2 = h) by omega,
    show h + 2 ≤ n - 2 by omega, show ¬ (h + 3 = 1) by omega, show ¬ (h + 3 ≤ h - 1) by omega,
    show ¬ (h + 3 = h) by omega, show h + 3 ≤ n - 1 by omega,
    show ¬ (2 = 1) by omega, show 2 ≤ h - 1 by omega, show ¬ (3 = 1) by omega, show 3 ≤ h by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_lo_ev (n c : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0)
    (hc : 4 ≤ c ∧ c ≤ n / 2 - 1 ∧ c % 2 = 0) :
    H0ColBaseProp n c := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ c ∧ c ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((c - 1 + (h - 1)) % n) + 1 = c + h - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((c - 1 + h) % n) + 1 = c + h := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : ((c - 1 + (n - 2)) % n) + 1 = c - 2 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h4 : ((c - 1 + (n - 1)) % n) + 1 = c - 1 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (c + n - h - 3) % n = c + h - 3 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (c + h - 1 = 1) by omega, show ¬ (c + h - 1 ≤ h - 1) by omega,
    show ¬ (c + h - 1 = h) by omega, show c + h - 1 ≤ n - 2 by omega,
    show ¬ (c + h = 1) by omega, show ¬ (c + h ≤ h - 1) by omega,
    show ¬ (c + h = h) by omega, show c + h ≤ n - 1 by omega,
    show ¬ (c - 2 = 1) by omega, show c - 2 ≤ h - 1 by omega, show (c - 2) % 2 = 0 by omega,
    show ¬ (c - 1 = 1) by omega, show c - 1 ≤ h - 1 by omega,
    show ¬ (c = 1) by omega, show c ≤ h by omega, hc.2.2, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_lo_odd (n c : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0)
    (hc : 5 ≤ c ∧ c ≤ n / 2 - 1 ∧ c % 2 = 1) :
    H0ColBaseProp n c := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ c ∧ c ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((c - 1 + (h - 1)) % n) + 1 = c + h - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((c - 1 + h) % n) + 1 = c + h := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : ((c - 1 + (n - 2)) % n) + 1 = c - 2 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h4 : ((c - 1 + (n - 1)) % n) + 1 = c - 1 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (c + n - h - 3) % n = c + h - 3 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (c + h - 1 = 1) by omega, show ¬ (c + h - 1 ≤ h - 1) by omega,
    show ¬ (c + h - 1 = h) by omega, show c + h - 1 ≤ n - 2 by omega,
    show ¬ (c + h = 1) by omega, show ¬ (c + h ≤ h - 1) by omega,
    show ¬ (c + h = h) by omega, show c + h ≤ n - 1 by omega,
    show ¬ (c - 2 = 1) by omega, show c - 2 ≤ h - 1 by omega, show ¬ ((c - 2) % 2 = 0) by omega,
    show ¬ (c - 1 = 1) by omega, show c - 1 ≤ h - 1 by omega,
    show ¬ (c = 1) by omega, show c ≤ h by omega, show ¬ (c % 2 = 0) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_h (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0ColBaseProp n (n / 2) := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ h ∧ h ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((h - 1 + (h - 1)) % n) + 1 = n - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((h - 1 + h) % n) + 1 = n := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : ((h - 1 + (n - 2)) % n) + 1 = h - 2 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h4 : ((h - 1 + (n - 1)) % n) + 1 = h - 1 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (h + n - h - 3) % n = n - 3 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (n - 1 = 1) by omega, show ¬ (n - 1 ≤ h - 1) by omega, show ¬ (n - 1 = h) by omega,
    show ¬ (n - 1 ≤ n - 2) by omega, show ¬ (n = 1) by omega, show ¬ (n ≤ h - 1) by omega,
    show ¬ (n = h) by omega, show ¬ (n ≤ n - 1) by omega,
    show ¬ (h - 2 = 1) by omega, show h - 2 ≤ h - 1 by omega, show (h - 2) % 2 = 0 by omega,
    show ¬ (h - 1 = 1) by omega, show h - 1 ≤ h - 1 by omega,
    show ¬ (h = 1) by omega, show h ≤ h by omega, show h % 2 = 0 by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_h1 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0ColBaseProp n (n / 2 + 1) := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ h + 1 ∧ h + 1 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((h + 1 - 1 + (h - 1)) % n) + 1 = n := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((h + 1 - 1 + h) % n) + 1 = 1 := by rw [show h + 1 - 1 + h = n by omega, Nat.mod_self]
  have h3 : ((h + 1 - 1 + (n - 2)) % n) + 1 = h - 1 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h4 : ((h + 1 - 1 + (n - 1)) % n) + 1 = h := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (h + 1 + n - h - 3) % n = n - 2 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (n = 1) by omega, show ¬ (n ≤ h - 1) by omega, show ¬ (n = h) by omega,
    show ¬ (n ≤ n - 2) by omega, show ¬ (n = n - 1) by omega,
    show ¬ (h - 1 = 1) by omega, show h - 1 ≤ h - 1 by omega, show ¬ ((h - 1) % 2 = 0) by omega,
    show ¬ (h = 1) by omega, show ¬ (h ≤ h - 1) by omega,
    show ¬ (h + 1 = 1) by omega, show ¬ (h + 1 ≤ h) by omega, show h + 1 ≤ n - 2 by omega,
    show (h + 1 - h) % 2 = 1 by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_h2 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0ColBaseProp n (n / 2 + 2) := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ h + 2 ∧ h + 2 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((h + 2 - 1 + (h - 1)) % n) + 1 = 1 := by
    rw [show h + 2 - 1 + (h - 1) = n by omega, Nat.mod_self]
  have h2 : ((h + 2 - 1 + h) % n) + 1 = 2 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h3 : ((h + 2 - 1 + (n - 2)) % n) + 1 = h := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h4 : ((h + 2 - 1 + (n - 1)) % n) + 1 = h + 1 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (h + 2 + n - h - 3) % n = n - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (2 = 1) by omega, show 2 ≤ h - 1 by omega,
    show ¬ (h = 1) by omega, show ¬ (h ≤ h - 1) by omega,
    show ¬ (h + 1 = 1) by omega, show ¬ (h + 1 ≤ h - 1) by omega, show ¬ (h + 1 = h) by omega,
    show h + 1 ≤ n - 3 by omega,
    show ¬ (h + 2 = 1) by omega, show ¬ (h + 2 ≤ h) by omega, show h + 2 ≤ n - 2 by omega,
    show ¬ ((h + 2 - h) % 2 = 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_hi_odd (n c : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0)
    (hc : n / 2 + 3 ≤ c ∧ c ≤ n - 2 ∧ (c - n / 2) % 2 = 1) :
    H0ColBaseProp n c := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ c ∧ c ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((c - 1 + (h - 1)) % n) + 1 = c - h - 1 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h2 : ((c - 1 + h) % n) + 1 = c - h := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h3 : ((c - 1 + (n - 2)) % n) + 1 = c - 2 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h4 : ((c - 1 + (n - 1)) % n) + 1 = c - 1 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (c + n - h - 3) % n = c - h - 3 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (c - h - 1 = 1) by omega, show c - h - 1 ≤ h - 1 by omega,
    show ¬ (c - h = 1) by omega, show c - h ≤ h - 1 by omega,
    show ¬ (c - 2 = 1) by omega, show ¬ (c - 2 ≤ h - 1) by omega, show ¬ (c - 2 = h) by omega,
    show c - 2 ≤ n - 3 by omega, show (c - 2 - h) % 2 = 1 by omega,
    show ¬ (c - 1 = 1) by omega, show ¬ (c - 1 ≤ h - 1) by omega, show ¬ (c - 1 = h) by omega,
    show c - 1 ≤ n - 3 by omega,
    show ¬ (c = 1) by omega, show ¬ (c ≤ h) by omega, show c ≤ n - 2 by omega, show (c - h) % 2 = 1 by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_hi_ev (n c : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0)
    (hc : n / 2 + 3 ≤ c ∧ c ≤ n - 2 ∧ (c - n / 2) % 2 = 0) :
    H0ColBaseProp n c := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ c ∧ c ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((c - 1 + (h - 1)) % n) + 1 = c - h - 1 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h2 : ((c - 1 + h) % n) + 1 = c - h := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h3 : ((c - 1 + (n - 2)) % n) + 1 = c - 2 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h4 : ((c - 1 + (n - 1)) % n) + 1 = c - 1 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (c + n - h - 3) % n = c - h - 3 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (c - h - 1 = 1) by omega, show c - h - 1 ≤ h - 1 by omega,
    show ¬ (c - h = 1) by omega, show c - h ≤ h - 1 by omega,
    show ¬ (c - 2 = 1) by omega, show ¬ (c - 2 ≤ h - 1) by omega, show ¬ (c - 2 = h) by omega,
    show c - 2 ≤ n - 3 by omega, show ¬ ((c - 2 - h) % 2 = 1) by omega,
    show ¬ (c - 1 = 1) by omega, show ¬ (c - 1 ≤ h - 1) by omega, show ¬ (c - 1 = h) by omega,
    show c - 1 ≤ n - 3 by omega,
    show ¬ (c = 1) by omega, show ¬ (c ≤ h) by omega, show c ≤ n - 2 by omega, show ¬ ((c - h) % 2 = 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_n1 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0ColBaseProp n (n - 1) := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ n - 1 ∧ n - 1 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((n - 1 - 1 + (h - 1)) % n) + 1 = h - 2 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h2 : ((n - 1 - 1 + h) % n) + 1 = h - 1 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h3 : ((n - 1 - 1 + (n - 2)) % n) + 1 = n - 3 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h4 : ((n - 1 - 1 + (n - 1)) % n) + 1 = n - 2 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (n - 1 + n - h - 3) % n = h - 4 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (h - 2 = 1) by omega, show h - 2 ≤ h - 1 by omega,
    show ¬ (h - 1 = 1) by omega, show h - 1 ≤ h - 1 by omega,
    show ¬ (n - 3 = 1) by omega, show ¬ (n - 3 ≤ h - 1) by omega, show ¬ (n - 3 = h) by omega,
    show n - 3 ≤ n - 3 by omega, show (n - 3 - h) % 2 = 1 by omega,
    show ¬ (n - 2 = 1) by omega, show ¬ (n - 2 ≤ h - 1) by omega, show ¬ (n - 2 = h) by omega,
    show ¬ (n - 2 ≤ n - 3) by omega,
    show ¬ (n - 1 = 1) by omega, show ¬ (n - 1 ≤ h) by omega, show ¬ (n - 1 ≤ n - 2) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props_n (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0ColBaseProp n n := by
  unfold H0ColBaseProp H0ColBase2 H0ColBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hc' : 1 ≤ n ∧ n ≤ n := ⟨by omega, le_rfl⟩
  rw [mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega),
      mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_row hc'.1 hc'.2 (by omega), mod_diag_zero]
  have h1 : ((n - 1 + (h - 1)) % n) + 1 = h - 1 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h2 : ((n - 1 + h) % n) + 1 = h := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h3 : ((n - 1 + (n - 2)) % n) + 1 = n - 2 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have h4 : ((n - 1 + (n - 1)) % n) + 1 = n - 1 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  have hjc : (n + n - h - 3) % n = h - 3 := by
    rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [show ¬ (h - 1 = 0) by omega, show ¬ (h - 1 = n - 1) by omega, show ¬ (h - 1 = n - 2) by omega,
    show ¬ (h = 0) by omega, show ¬ (h = n - 1) by omega, show ¬ (h = n - 2) by omega,
    show ¬ (n - 2 = 0) by omega, show ¬ (n - 2 = n - 1) by omega, show ¬ (n - 1 = 0) by omega,
    show ¬ (h = h - 1) by omega, ↓reduceIte, Option.getD_some]
  rw [h1, h2, h3, h4, hjc]
  simp only [show ¬ (h - 1 = 1) by omega, show h - 1 ≤ h - 1 by omega,
    show ¬ (h = 1) by omega, show ¬ (h ≤ h - 1) by omega,
    show ¬ (n - 2 = 1) by omega, show ¬ (n - 2 ≤ h - 1) by omega, show ¬ (n - 2 = h) by omega,
    show ¬ (n - 2 ≤ n - 3) by omega,
    show ¬ (n - 1 = 1) by omega, show ¬ (n - 1 ≤ h - 1) by omega, show ¬ (n - 1 = h) by omega,
    show ¬ (n - 1 ≤ n - 3) by omega, show ¬ (n - 1 = n - 2) by omega,
    show ¬ (n = 1) by omega, show ¬ (n ≤ h) by omega, show ¬ (n ≤ n - 2) by omega, show ¬ (n = n - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, fun t ht htn => ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, fun u hu1 hu2 => by omega⟩⟩

private lemma H0ColBase_props (n c : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) (hc : 1 ≤ c ∧ c ≤ n) :
    H0ColBaseProp n c := by
  have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ (4 ≤ c ∧ c ≤ n / 2 - 1 ∧ c % 2 = 0) ∨
      (5 ≤ c ∧ c ≤ n / 2 - 1 ∧ c % 2 = 1) ∨ c = n / 2 ∨
      c = n / 2 + 1 ∨ c = n / 2 + 2 ∨ (n / 2 + 3 ≤ c ∧ c ≤ n - 2 ∧ (c - n / 2) % 2 = 1) ∨
      (n / 2 + 3 ≤ c ∧ c ≤ n - 2 ∧ (c - n / 2) % 2 = 0) ∨ c = n - 1 ∨ c = n := by omega
  rcases hcases with rfl | rfl | rfl | hlo_ev | hlo_odd | rfl | rfl | rfl | hhi_odd | hhi_ev | rfl | hcn
  · exact H0ColBase_props_c1 n hn hn4
  · exact H0ColBase_props_c2 n hn hn4
  · exact H0ColBase_props_c3 n hn hn4
  · exact H0ColBase_props_lo_ev n c hn hn4 hlo_ev
  · exact H0ColBase_props_lo_odd n c hn hn4 hlo_odd
  · exact H0ColBase_props_h n hn hn4
  · exact H0ColBase_props_h1 n hn hn4
  · exact H0ColBase_props_h2 n hn hn4
  · exact H0ColBase_props_hi_odd n c hn hn4 hhi_odd
  · exact H0ColBase_props_hi_ev n c hn hn4 hhi_ev
  · exact H0ColBase_props_n1 n hn hn4
  · rw [hcn]; exact H0ColBase_props_n n hn hn4

private lemma H0ColList_hps (n k c : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hc : 1 ≤ c ∧ c ≤ n) :
    let h := n / 2
    let t := (k - 5) / 4
    let jc := (c + n - h - 3) % n
    let b12 := H0ColBase2 n c
    let b345 := H0ColBase3 n c
    let δ := b12.1 + b12.2
    (H0ColList n k c).length = k ∧
    (H0ColList n k c).sum = 0 ∧
    ∀ p < k,
      let S := ((H0ColList n k c).take (p + 1)).sum
      if p < 2 * t then
        if p % 2 = 0 then S = -(4 * (n : ℤ) - 2) * ((p / 2 : ℕ) : ℤ) - 5 * (n : ℤ) - 1 - 4 * ((c - 1 : ℕ) : ℤ)
        else S = 2 * (((p / 2 + 1 : ℕ) : ℤ))
      else if p = 2 * t then S = 2 * (t : ℤ) + b12.1
      else if p = 2 * t + 1 then S = 2 * (t : ℤ) + δ
      else if p < 4 * t + 2 then
        let q := p - (2 * t + 2)
        if q % 2 = 0 then S = (4 * (n : ℤ) - 2) * ((q / 2 : ℕ) : ℤ) + 5 * (n : ℤ) + 2 * (t : ℤ) + δ + 2 + 4 * (jc : ℤ)
        else S = 2 * ((t - 1 - q / 2 : ℕ) : ℤ) + δ
      else if p = 4 * t + 2 then S = δ + b345.1
      else if p = 4 * t + 3 then S = δ + b345.1 + b345.2.1
      else S = 0 := by
  dsimp only
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set t := (k - 5) / 4
  set jc := (c + n - h - 3) % n
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ jc < n := ⟨by omega, by omega, Nat.mod_lt _ (by omega)⟩
  set f1 : ℕ → ℤ := fun i => -(n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 1 - 4 * ((c - 1 : ℕ) : ℤ)
  set g1 : ℕ → ℤ := fun i => (n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 3 + 4 * ((c - 1 : ℕ) : ℤ)
  set a1 := (List.range t).flatMap fun i => [f1 i, g1 i]
  set b12 := H0ColBase2 n c
  set f2 : ℕ → ℤ := fun i => (n : ℤ) + 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) + 2 + 4 * (jc : ℤ)
  set g2 : ℕ → ℤ := fun i => -(n : ℤ) - 4 * (n : ℤ) * ((i + 1 : ℕ) : ℤ) - 4 - 4 * (jc : ℤ)
  set a2 := (List.range t).flatMap fun i => [f2 i, g2 i]
  set b345 := H0ColBase3 n c
  have hLdef : H0ColList n k c = a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2] := rfl
  have ha1_len : a1.length = 2 * t := flatMap_pair_length t f1 g1
  have ha2_len : a2.length = 2 * t := flatMap_pair_length t f2 g2
  have ha1_sum : a1.sum = 2 * (t : ℤ) := by
    rw [flatMap_pair_sum]
    have : ∀ i, f1 i + g1 i = 2 := fun i => by dsimp only [f1, g1]; ring
    simp_rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have ha2_sum : a2.sum = -2 * (t : ℤ) := by
    rw [flatMap_pair_sum]
    have : ∀ i, f2 i + g2 i = -2 := fun i => by dsimp only [f2, g2]; ring
    simp_rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hbp := H0ColBase_props n c hn hn4 hc
  unfold H0ColBaseProp at hbp; dsimp only at hbp
  set δ := b12.1 + b12.2
  have hlen : (H0ColList n k c).length = k := by
    rw [hLdef]; simp only [List.length_append, List.length_cons, List.length_nil, ha1_len, ha2_len]; omega
  have hsum : (H0ColList n k c).sum = 0 := by
    rw [hLdef]; simp only [List.sum_append, List.sum_cons, List.sum_nil, ha1_sum, ha2_sum]; linarith [hbp.1]
  refine ⟨hlen, hsum, ?_⟩
  intro p hp; rw [hLdef]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
        List.take_append_of_le_length (by simp [ha1_len]; omega),
        List.take_append_of_le_length (by omega), flatMap_pair_take_sum t f1 g1 p h1, if_pos h2]
    have hfg : ∀ i, f1 i + g1 i = 2 := fun i => by dsimp only [f1, g1]; ring
    simp_rw [hfg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [f1]; push_cast; ring
  · rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
        List.take_append_of_le_length (by simp [ha1_len]; omega),
        List.take_append_of_le_length (by omega), flatMap_pair_take_sum t f1 g1 p h1, if_neg h2]
    have hfg : ∀ i, f1 i + g1 i = 2 := fun i => by dsimp only [f1, g1]; ring
    simp_rw [hfg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  · rw [h3, List.take_append_of_le_length (by simp [ha1_len, ha2_len]),
        List.take_append_of_le_length (by simp [ha1_len]),
        List.take_append, List.take_of_length_le (by omega), ha1_len, show 2 * t + 1 - 2 * t = 1 by omega]
    simp [ha1_sum]
  · rw [h4, List.take_append_of_le_length (by simp [ha1_len, ha2_len]),
        List.take_append_of_le_length (by simp [ha1_len]),
        List.take_append, List.take_of_length_le (by omega), ha1_len, show 2 * t + 1 + 1 - 2 * t = 2 by omega]
    simp [ha1_sum, δ]
  · set q := p - (2 * t + 2)
    rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
        List.take_append, List.take_of_length_le (by simp [ha1_len]; omega)]
    have hlen12 : (a1 ++ [b12.1, b12.2]).length = 2 * t + 2 := by simp [ha1_len]
    rw [hlen12, show p + 1 - (2 * t + 2) = q + 1 by omega,
        List.sum_append, List.sum_append, ha1_sum, flatMap_pair_take_sum t f2 g2 q (by omega), if_pos h6]
    have hfg : ∀ i, f2 i + g2 i = -2 := fun i => by dsimp only [f2, g2]; ring
    simp_rw [hfg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    dsimp only [f2, δ]; push_cast; ring
  · set q := p - (2 * t + 2)
    rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
        List.take_append, List.take_of_length_le (by simp [ha1_len]; omega)]
    have hlen12 : (a1 ++ [b12.1, b12.2]).length = 2 * t + 2 := by simp [ha1_len]
    rw [hlen12, show p + 1 - (2 * t + 2) = q + 1 by omega,
        List.sum_append, List.sum_append, ha1_sum, flatMap_pair_take_sum t f2 g2 q (by omega), if_neg h6]
    have hfg : ∀ i, f2 i + g2 i = -2 := fun i => by dsimp only [f2, g2]; ring
    simp_rw [hfg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have hsub : ((t - 1 - q / 2 : ℕ) : ℤ) = (t : ℤ) - 1 - ((q / 2 : ℕ) : ℤ) := by omega
    rw [hsub]; dsimp only [δ]; ring
  · rw [h7, List.take_append, List.take_of_length_le (by simp [ha1_len, ha2_len]; omega)]
    have hlen3 : (a1 ++ [b12.1, b12.2] ++ a2).length = 4 * t + 2 := by simp [ha1_len, ha2_len]; omega
    rw [hlen3, show 4 * t + 2 + 1 - (4 * t + 2) = 1 by omega]
    simp [ha1_sum, ha2_sum, δ]; ring
  · rw [h8, List.take_append, List.take_of_length_le (by simp [ha1_len, ha2_len]; omega)]
    have hlen3 : (a1 ++ [b12.1, b12.2] ++ a2).length = 4 * t + 2 := by simp [ha1_len, ha2_len]; omega
    rw [hlen3, show 4 * t + 3 + 1 - (4 * t + 2) = 2 by omega]
    simp [ha1_sum, ha2_sum, δ]; ring
  · have hp_last : p + 1 = (a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2]).length := by
      simp [ha1_len, ha2_len]; omega
    rw [hp_last, List.take_length, ← hLdef]; exact hsum

private lemma H0ColList_hSbnd (n k c : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hc : 1 ≤ c ∧ c ≤ n) :
    let h := n / 2
    let t := (k - 5) / 4
    let jc := (c + n - h - 3) % n
    let δ := (H0ColBase2 n c).1 + (H0ColBase2 n c).2
    let lb := -5 * (n : ℤ) - 1 - 4 * ((c - 1 : ℕ) : ℤ)
    let ub := 5 * (n : ℤ) + 2 * (t : ℤ) + δ + 2 + 4 * (jc : ℤ)
    let Smin := -(4 * (n : ℤ) - 2) * ((t - 1 : ℕ) : ℤ) + lb
    let Smax := (4 * (n : ℤ) - 2) * ((t - 1 : ℕ) : ℤ) + ub
    ∀ p < k,
      let S := ((H0ColList n k c).take (p + 1)).sum
      Smin ≤ S ∧ S ≤ Smax ∧
      (p < 2 * t ∧ p % 2 = 0 → S ≤ lb) ∧
      (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0 → ub ≤ S) ∧
      (¬ (p < 2 * t ∧ p % 2 = 0) ∧ ¬ (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0) → lb < S ∧ S < ub) := by
  dsimp only
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set t := (k - 5) / 4
  set jc := (c + n - h - 3) % n
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ jc < n := ⟨by omega, by omega, Nat.mod_lt _ (by omega)⟩
  set b12 := H0ColBase2 n c
  set b345 := H0ColBase3 n c
  set δ := b12.1 + b12.2
  have hbp := H0ColBase_props n c hn hn4 hc
  unfold H0ColBaseProp at hbp; dsimp only at hbp
  have hbp_t := hbp.2.2 t (by omega) (by omega)
  obtain ⟨_, _, hps⟩ := H0ColList_hps n k c hn4 hk4 hk13 hkn hc
  dsimp only at hps
  set lb := -5 * (n : ℤ) - 1 - 4 * ((c - 1 : ℕ) : ℤ)
  set ub := 5 * (n : ℤ) + 2 * (t : ℤ) + δ + 2 + 4 * (jc : ℤ)
  set Smin := -(4 * (n : ℤ) - 2) * ((t - 1 : ℕ) : ℤ) + lb
  set Smax := (4 * (n : ℤ) - 2) * ((t - 1 : ℕ) : ℤ) + ub
  have hdl : δ ≤ 1 := by dsimp only [δ, b12]; rcases hbp.2.1 with h | h | h | h | h <;> omega
  have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
  have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
  have hcz : (0 : ℤ) ≤ ((c - 1 : ℕ) : ℤ) ∧ ((c - 1 : ℕ) : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hjcz : (0 : ℤ) ≤ (jc : ℤ) ∧ (jc : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hlb_lt_ub : lb < ub := by linarith only [hbp_t.2.1, hbp_t.2.2.2.2.2.1, htz]
  have hge_t1 : (0 : ℤ) ≤ ((t - 1 : ℕ) : ℤ) := by omega
  have hpos_m : 0 ≤ (4 * (n : ℤ) - 2) * ((t - 1 : ℕ) : ℤ) := by nlinarith only [hnz, hge_t1]
  have hSmin_le : Smin ≤ lb := by dsimp only [Smin]; linarith only [hpos_m]
  have hub_le_Smax : ub ≤ Smax := by dsimp only [Smax]; linarith only [hpos_m]
  have h0_in : lb < 0 ∧ 0 < ub :=
    ⟨by dsimp only [lb]; linarith only [hnz, hcz.1], by linarith only [hbp_t.2.2.2.2.2.2.1, htz]⟩
  have h2t_in : ∀ u : ℕ, 1 ≤ u → u ≤ t → lb < 2 * (u : ℤ) ∧ 2 * (u : ℤ) < ub := fun u hu1 hu2 =>
    ⟨by dsimp only [lb]; linarith only [hnz, hcz.1, show (1 : ℤ) ≤ (u : ℤ) by omega],
     by linarith only [hbp_t.2.2.2.2.2.2.1, show (u : ℤ) ≤ (t : ℤ) by omega]⟩
  have hwd_in : ∀ w : ℕ, w ≤ t → lb < 2 * (w : ℤ) + δ ∧ 2 * (w : ℤ) + δ < ub := fun w hw =>
    ⟨by linarith only [hbp_t.2.1, show (0 : ℤ) ≤ (w : ℤ) by omega],
     by linarith only [hbp_t.2.2.2.2.2.1, show (w : ℤ) ≤ (t : ℤ) by omega]⟩
  intro p hp
  have hsp := hps p hp
  clear hps hbp
  split_ifs at hsp with h1 h2 h3 h4 h5 h6 h7 h8
  · rw [hsp]
    have hle : ((p / 2 : ℕ) : ℤ) ≤ ((t - 1 : ℕ) : ℤ) := by omega
    have hge0 : (0 : ℤ) ≤ ((p / 2 : ℕ) : ℤ) := by omega
    have hmul : (4 * (n : ℤ) - 2) * ((p / 2 : ℕ) : ℤ) ≤ (4 * (n : ℤ) - 2) * ((t - 1 : ℕ) : ℤ) := by nlinarith only [hle, hnz]
    have hmul0 : 0 ≤ (4 * (n : ℤ) - 2) * ((p / 2 : ℕ) : ℤ) := by nlinarith only [hge0, hnz]
    refine ⟨by dsimp only [Smin, lb]; linarith only [hmul], by dsimp only [Smax, lb]; linarith only [hmul0, hlb_lt_ub, hub_le_Smax],
      fun _ => by dsimp only [lb]; linarith only [hmul0], by omega, fun h => absurd ⟨h1, h2⟩ h.1⟩
  · rw [hsp]
    have h1' := h2t_in (p / 2 + 1) (by omega) (by omega)
    refine ⟨by linarith only [h1'.1, hSmin_le], by linarith only [h1'.2, hub_le_Smax],
      by omega, by omega, fun _ => h1'⟩
  · rw [hsp]
    refine ⟨by linarith only [hbp_t.1, hSmin_le], by linarith only [hbp_t.2.2.2.2.1, hub_le_Smax],
      by omega, by omega, fun _ => ⟨hbp_t.1, hbp_t.2.2.2.2.1⟩⟩
  · rw [hsp]
    have h1' := hwd_in t le_rfl
    refine ⟨by linarith only [h1'.1, hSmin_le], by linarith only [h1'.2, hub_le_Smax],
      by omega, by omega, fun _ => h1'⟩
  · rw [hsp]
    have hle : (((p - (2 * t + 2)) / 2 : ℕ) : ℤ) ≤ ((t - 1 : ℕ) : ℤ) := by omega
    have hge0 : (0 : ℤ) ≤ (((p - (2 * t + 2)) / 2 : ℕ) : ℤ) := by omega
    have hmul : (4 * (n : ℤ) - 2) * (((p - (2 * t + 2)) / 2 : ℕ) : ℤ) ≤ (4 * (n : ℤ) - 2) * ((t - 1 : ℕ) : ℤ) := by nlinarith only [hle, hnz]
    have hmul0 : 0 ≤ (4 * (n : ℤ) - 2) * (((p - (2 * t + 2)) / 2 : ℕ) : ℤ) := by nlinarith only [hge0, hnz]
    refine ⟨by dsimp only [Smin, ub]; linarith only [hmul0, hlb_lt_ub, hSmin_le], by dsimp only [Smax, ub]; linarith only [hmul],
      by omega, fun _ => by dsimp only [ub]; linarith only [hmul0], fun h => absurd ⟨by omega, h5, h6⟩ h.2⟩
  · rw [hsp]
    have h1' := hwd_in (t - 1 - (p - (2 * t + 2)) / 2) (by omega)
    refine ⟨by linarith only [h1'.1, hSmin_le], by linarith only [h1'.2, hub_le_Smax],
      by omega, by omega, fun _ => h1'⟩
  · rw [hsp]
    refine ⟨by linarith only [hbp_t.2.2.1, hSmin_le], by linarith only [hbp_t.2.2.2.2.2.2.2.1, hub_le_Smax],
      by omega, by omega, fun _ => ⟨hbp_t.2.2.1, hbp_t.2.2.2.2.2.2.2.1⟩⟩
  · rw [hsp]
    refine ⟨by linarith only [hbp_t.2.2.2.1, hSmin_le], by linarith only [hbp_t.2.2.2.2.2.2.2.2.1, hub_le_Smax],
      by omega, by omega, fun _ => ⟨hbp_t.2.2.2.1, hbp_t.2.2.2.2.2.2.2.2.1⟩⟩
  · rw [hsp]
    refine ⟨by linarith only [h0_in.1, hSmin_le], by linarith only [h0_in.2, hub_le_Smax],
      by omega, by omega, fun _ => h0_in⟩

private lemma H0ColList_mid_inj_lo (t a b : ℕ) (b1 δ f1 f2 Sa Sb : ℤ)
    (hab : a < b) (heq_ab : Sa = Sb)
    (hfa : (a < 2 * t ∧ Sa = 2 * (((a / 2 + 1 : ℕ) : ℤ))) ∨
           (a = 2 * t ∧ Sa = 2 * (t : ℤ) + b1))
    (hfb : (b < 2 * t ∧ Sb = 2 * (((b / 2 + 1 : ℕ) : ℤ))) ∨
           (b = 2 * t ∧ Sb = 2 * (t : ℤ) + b1) ∨
           (b = 2 * t + 1 ∧ Sb = 2 * (t : ℤ) + δ) ∨
           (2 * t + 2 ≤ b ∧ b < 4 * t + 2 ∧ Sb = 2 * ((t - 1 - (b - (2 * t + 2)) / 2 : ℕ) : ℤ) + δ) ∨
           (b = 4 * t + 2 ∧ Sb = f1) ∨
           (b = 4 * t + 3 ∧ Sb = f2) ∨
           (b = 4 * t + 4 ∧ Sb = 0))
    (haL : ¬ (a < 2 * t ∧ a % 2 = 0)) (hbL : ¬ (b < 2 * t ∧ b % 2 = 0))
    (hne_b10 : 2 * (t : ℤ) + b1 ≠ 0)
    (hne_b1f1 : 2 * (t : ℤ) + b1 ≠ f1) (hne_b1f2 : 2 * (t : ℤ) + b1 ≠ f2)
    (hu_all : ∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) ≠ 2 * (t : ℤ) + b1 ∧ 2 * (u : ℤ) ≠ f1 ∧ 2 * (u : ℤ) ≠ f2)
    (hw_all : ∀ w : ℕ, w ≤ t → 2 * (w : ℤ) + δ ≠ 0 ∧ 2 * (w : ℤ) + δ ≠ 2 * (t : ℤ) + b1 ∧
      2 * (w : ℤ) + δ ≠ f1 ∧ 2 * (w : ℤ) + δ ≠ f2 ∧ ∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) ≠ 2 * (w : ℤ) + δ) :
    False := by
  rcases hfa with ⟨ha1, hSa⟩ | ⟨ha1, hSa⟩
  · have ha_ge1 : 1 ≤ a / 2 + 1 := Nat.succ_pos _
    have ha_let : a / 2 + 1 ≤ t := by clear hfb hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 haL hbL heq_ab hSa; omega
    have hu := hu_all (a / 2 + 1) ha_ge1 ha_let
    rcases hfb with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · rw [hSa, hSb] at heq_ab; clear hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 hu; omega
    · rw [hSa, hSb] at heq_ab; exact hu.1 heq_ab
    · rw [hSa, hSb] at heq_ab; exact (hw_all t le_rfl).2.2.2.2 (a / 2 + 1) ha_ge1 ha_let heq_ab
    · rw [hSa, hSb] at heq_ab; exact (hw_all (t - 1 - (b - (2 * t + 2)) / 2) (Nat.sub_le_of_le_add (by omega))).2.2.2.2 (a / 2 + 1) ha_ge1 ha_let heq_ab
    · rw [hSa, hSb] at heq_ab; exact hu.2.1 heq_ab
    · rw [hSa, hSb] at heq_ab; exact hu.2.2 heq_ab
    · rw [hSa, hSb] at heq_ab; clear hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 haL hbL hu; omega
  · rcases hfb with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · clear hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 haL hbL heq_ab hSa hSb; omega
    · clear hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 haL hbL heq_ab hSa hSb; omega
    · rw [hSa, hSb] at heq_ab; exact (hw_all t le_rfl).2.1 heq_ab.symm
    · rw [hSa, hSb] at heq_ab; exact (hw_all (t - 1 - (b - (2 * t + 2)) / 2) (Nat.sub_le_of_le_add (by omega))).2.1 heq_ab.symm
    · rw [hSa, hSb] at heq_ab; exact hne_b1f1 heq_ab
    · rw [hSa, hSb] at heq_ab; exact hne_b1f2 heq_ab
    · rw [hSa, hSb] at heq_ab; exact hne_b10 heq_ab

private lemma H0ColList_mid_inj_hi (t a b : ℕ) (b1 δ f1 f2 Sa Sb : ℤ)
    (hab : a < b) (heq_ab : Sa = Sb)
    (hfa : (a = 2 * t + 1 ∧ Sa = 2 * (t : ℤ) + δ) ∨
           (2 * t + 2 ≤ a ∧ a < 4 * t + 2 ∧ Sa = 2 * ((t - 1 - (a - (2 * t + 2)) / 2 : ℕ) : ℤ) + δ) ∨
           (a = 4 * t + 2 ∧ Sa = f1) ∨
           (a = 4 * t + 3 ∧ Sa = f2) ∨
           (a = 4 * t + 4 ∧ Sa = 0))
    (hfb : (b < 2 * t ∧ Sb = 2 * (((b / 2 + 1 : ℕ) : ℤ))) ∨
           (b = 2 * t ∧ Sb = 2 * (t : ℤ) + b1) ∨
           (b = 2 * t + 1 ∧ Sb = 2 * (t : ℤ) + δ) ∨
           (2 * t + 2 ≤ b ∧ b < 4 * t + 2 ∧ Sb = 2 * ((t - 1 - (b - (2 * t + 2)) / 2 : ℕ) : ℤ) + δ) ∨
           (b = 4 * t + 2 ∧ Sb = f1) ∨
           (b = 4 * t + 3 ∧ Sb = f2) ∨
           (b = 4 * t + 4 ∧ Sb = 0))
    (haR : ¬ (2 * t + 2 ≤ a ∧ a < 4 * t + 2 ∧ (a - (2 * t + 2)) % 2 = 0))
    (hbR : ¬ (2 * t + 2 ≤ b ∧ b < 4 * t + 2 ∧ (b - (2 * t + 2)) % 2 = 0))
    (hne_f10 : f1 ≠ 0) (hne_f20 : f2 ≠ 0) (hne_f1f2 : f1 ≠ f2)
    (hw_all : ∀ w : ℕ, w ≤ t → 2 * (w : ℤ) + δ ≠ 0 ∧ 2 * (w : ℤ) + δ ≠ 2 * (t : ℤ) + b1 ∧
      2 * (w : ℤ) + δ ≠ f1 ∧ 2 * (w : ℤ) + δ ≠ f2 ∧ ∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) ≠ 2 * (w : ℤ) + δ) :
    False := by
  rcases hfa with ⟨ha1, hSa⟩ | ⟨ha1, ha2, hSa⟩ | ⟨ha1, hSa⟩ | ⟨ha1, hSa⟩ | ⟨ha1, hSa⟩
  · have hw := hw_all t le_rfl
    rcases hfb with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 haR hbR heq_ab hSa hSb; omega
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 haR hbR heq_ab hSa hSb; omega
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 haR hbR heq_ab hSa hSb; omega
    · rw [hSa, hSb] at heq_ab; clear hw_all hw hne_f10 hne_f20 hne_f1f2 haR hbR; omega
    · rw [hSa, hSb] at heq_ab; exact hw.2.2.1 heq_ab
    · rw [hSa, hSb] at heq_ab; exact hw.2.2.2.1 heq_ab
    · rw [hSa, hSb] at heq_ab; exact hw.1 heq_ab
  · have hw := hw_all (t - 1 - (a - (2 * t + 2)) / 2) (Nat.sub_le_of_le_add (by omega))
    rcases hfb with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 haR hbR heq_ab hSa hSb; omega
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 haR hbR heq_ab hSa hSb; omega
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 haR hbR heq_ab hSa hSb; omega
    · rw [hSa, hSb] at heq_ab; clear hw_all hw hne_f10 hne_f20 hne_f1f2; omega
    · rw [hSa, hSb] at heq_ab; exact hw.2.2.1 heq_ab
    · rw [hSa, hSb] at heq_ab; exact hw.2.2.2.1 heq_ab
    · rw [hSa, hSb] at heq_ab; exact hw.1 heq_ab
  · clear hw_all haR hbR
    rcases hfb with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hSa, hSb] at heq_ab; exact hne_f1f2 heq_ab
    · rw [hSa, hSb] at heq_ab; exact hne_f10 heq_ab
  · clear hw_all haR hbR
    rcases hfb with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hSa, hSb] at heq_ab; exact hne_f20 heq_ab
  · clear hw_all haR hbR heq_ab hne_f10 hne_f20 hne_f1f2
    rcases hfb with ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨hb1, hb2, _⟩ | ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨hb1, _⟩ <;> omega

private lemma H0ColList_mid_inj (t a b : ℕ) (b1 δ f1 f2 Sa Sb : ℤ)
    (_ht : 2 ≤ t) (hab : a < b) (heq_ab : Sa = Sb)
    (hfa : (a < 2 * t ∧ Sa = 2 * (((a / 2 + 1 : ℕ) : ℤ))) ∨
           (a = 2 * t ∧ Sa = 2 * (t : ℤ) + b1) ∨
           (a = 2 * t + 1 ∧ Sa = 2 * (t : ℤ) + δ) ∨
           (2 * t + 2 ≤ a ∧ a < 4 * t + 2 ∧ Sa = 2 * ((t - 1 - (a - (2 * t + 2)) / 2 : ℕ) : ℤ) + δ) ∨
           (a = 4 * t + 2 ∧ Sa = f1) ∨
           (a = 4 * t + 3 ∧ Sa = f2) ∨
           (a = 4 * t + 4 ∧ Sa = 0))
    (hfb : (b < 2 * t ∧ Sb = 2 * (((b / 2 + 1 : ℕ) : ℤ))) ∨
           (b = 2 * t ∧ Sb = 2 * (t : ℤ) + b1) ∨
           (b = 2 * t + 1 ∧ Sb = 2 * (t : ℤ) + δ) ∨
           (2 * t + 2 ≤ b ∧ b < 4 * t + 2 ∧ Sb = 2 * ((t - 1 - (b - (2 * t + 2)) / 2 : ℕ) : ℤ) + δ) ∨
           (b = 4 * t + 2 ∧ Sb = f1) ∨
           (b = 4 * t + 3 ∧ Sb = f2) ∨
           (b = 4 * t + 4 ∧ Sb = 0))
    (haL : ¬ (a < 2 * t ∧ a % 2 = 0)) (hbL : ¬ (b < 2 * t ∧ b % 2 = 0))
    (haR : ¬ (2 * t + 2 ≤ a ∧ a < 4 * t + 2 ∧ (a - (2 * t + 2)) % 2 = 0))
    (hbR : ¬ (2 * t + 2 ≤ b ∧ b < 4 * t + 2 ∧ (b - (2 * t + 2)) % 2 = 0))
    (hne_b10 : 2 * (t : ℤ) + b1 ≠ 0) (hne_f10 : f1 ≠ 0) (hne_f20 : f2 ≠ 0)
    (hne_b1f1 : 2 * (t : ℤ) + b1 ≠ f1) (hne_b1f2 : 2 * (t : ℤ) + b1 ≠ f2) (hne_f1f2 : f1 ≠ f2)
    (hu_all : ∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) ≠ 2 * (t : ℤ) + b1 ∧ 2 * (u : ℤ) ≠ f1 ∧ 2 * (u : ℤ) ≠ f2)
    (hw_all : ∀ w : ℕ, w ≤ t → 2 * (w : ℤ) + δ ≠ 0 ∧ 2 * (w : ℤ) + δ ≠ 2 * (t : ℤ) + b1 ∧
      2 * (w : ℤ) + δ ≠ f1 ∧ 2 * (w : ℤ) + δ ≠ f2 ∧ ∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) ≠ 2 * (w : ℤ) + δ) :
    False := by
  rcases hfa with h | h | h
  · exact H0ColList_mid_inj_lo t a b b1 δ f1 f2 Sa Sb hab heq_ab (Or.inl h) hfb haL hbL hne_b10 hne_b1f1 hne_b1f2 hu_all hw_all
  · exact H0ColList_mid_inj_lo t a b b1 δ f1 f2 Sa Sb hab heq_ab (Or.inr h) hfb haL hbL hne_b10 hne_b1f1 hne_b1f2 hu_all hw_all
  · exact H0ColList_mid_inj_hi t a b b1 δ f1 f2 Sa Sb hab heq_ab h hfb haR hbR hne_f10 hne_f20 hne_f1f2 hw_all

private lemma H0ColList_props (n k c : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hc : 1 ≤ c ∧ c ≤ n) :
    (H0ColList n k c).length = k ∧
    (H0ColList n k c).sum = 0 ∧
    (partialSumsMod (2 * n * k + 1) (H0ColList n k c)).Nodup := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set t := (k - 5) / 4
  set jc := (c + n - h - 3) % n
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ jc < n := ⟨by omega, by omega, Nat.mod_lt _ (by omega)⟩
  set b12 := H0ColBase2 n c
  set b345 := H0ColBase3 n c
  set δ := b12.1 + b12.2
  have hbp := H0ColBase_props n c hn hn4 hc
  unfold H0ColBaseProp at hbp; dsimp only at hbp
  have hbp_t := hbp.2.2 t (by omega) (by omega)
  obtain ⟨hlen, hsum, hps⟩ := H0ColList_hps n k c hn4 hk4 hk13 hkn hc
  dsimp only at hps
  refine ⟨hlen, hsum, ?_⟩
  set M : ℕ := 2 * n * k + 1
  have hM : (M : ℤ) = 8 * (n : ℤ) * (t : ℤ) + 10 * (n : ℤ) + 1 := by
    dsimp only [M]; rw [hkt.1]; push_cast; ring
  -- Every partial sum lies in `[Smin, Smax]` with `Smax - Smin < M`!
  -- Therefore `(S p1 : ZMod M) = (S p2 : ZMod M) ↔ S p1 = S p2` over `ℤ`!
  set lb := -5 * (n : ℤ) - 1 - 4 * ((c - 1 : ℕ) : ℤ)
  set ub := 5 * (n : ℤ) + 2 * (t : ℤ) + δ + 2 + 4 * (jc : ℤ)
  set Smin := -(4 * (n : ℤ) - 2) * ((t - 1 : ℕ) : ℤ) + lb
  set Smax := (4 * (n : ℤ) - 2) * ((t - 1 : ℕ) : ℤ) + ub
  have hdl : δ ≤ 1 := by dsimp only [δ, b12]; rcases hbp.2.1 with h | h | h | h | h <;> omega
  have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
  have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
  have hcz : (0 : ℤ) ≤ ((c - 1 : ℕ) : ℤ) ∧ ((c - 1 : ℕ) : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hjcz : (0 : ℤ) ≤ (jc : ℤ) ∧ (jc : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hSspan : Smax - Smin < (M : ℤ) := by
    have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    dsimp only [Smax, Smin, ub, lb]; rw [ht1]
    nlinarith only [hM, hdl, hnz, htz, hcz.1, hcz.2, hjcz.1, hjcz.2]
  have hSbnd := H0ColList_hSbnd n k c hn4 hk4 hk13 hkn hc
  dsimp only at hSbnd
  -- Prove `Nodup` directly using `ZMod.intCast_eq_intCast_iff_dvd_sub` + `|S1 - S2| < M`!
  unfold partialSumsMod
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro p1 hp1 p2 hp2 heq
  rw [List.mem_range, hlen] at hp1 hp2
  by_contra hne
  have hseq : ((H0ColList n k c).take (p1 + 1)).sum = ((H0ColList n k c).take (p2 + 1)).sum := by
    have hdvd : ((M : ℤ)) ∣ ((H0ColList n k c).take (p2 + 1)).sum - ((H0ColList n k c).take (p1 + 1)).sum :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp heq
    obtain ⟨m, hm⟩ := hdvd
    have hb1 := hSbnd p1 hp1
    have hb2 := hSbnd p2 hp2
    have h0 : m = 0 := by
      by_contra hm0
      have : m ≤ -1 ∨ 1 ≤ m := by omega
      rcases this with hneg | hpos
      · nlinarith only [hneg, hm, hb1.1, hb1.2, hb2.1, hb2.2, hSspan]
      · nlinarith only [hpos, hm, hb1.1, hb1.2, hb2.1, hb2.2, hSspan]
    rw [h0, mul_zero] at hm; omega
  -- WLOG `p1 < p2`:
  suffices hlt_imp : ∀ a b : ℕ, a < k → b < k → a < b →
      ((H0ColList n k c).take (a + 1)).sum ≠ ((H0ColList n k c).take (b + 1)).sum by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_imp p1 p2 hp1 hp2 h hseq
    · exact hlt_imp p2 p1 hp2 hp1 h hseq.symm
  intro a b ha hb hab heq_ab
  have hba := hSbnd a ha; have hbb := hSbnd b hb
  have hsa := hps a ha; have hsb := hps b hb
  -- Split into Left (`≤ lb`), Middle (`(lb, ub)`), Right (`≥ ub`):
  by_cases haL : a < 2 * t ∧ a % 2 = 0
  · by_cases hbL : b < 2 * t ∧ b % 2 = 0
    · rw [if_pos haL.1, if_pos haL.2] at hsa; rw [if_pos hbL.1, if_pos hbL.2] at hsb
      have hlt' : ((a / 2 : ℕ) : ℤ) < ((b / 2 : ℕ) : ℤ) := by omega
      nlinarith only [hsa, hsb, heq_ab, hlt', hnz]
    · by_cases hbR : 2 * t + 2 ≤ b ∧ b < 4 * t + 2 ∧ (b - (2 * t + 2)) % 2 = 0
      · have := hba.2.2.1 haL; have := hbb.2.2.2.1 hbR; linarith
      · have := hba.2.2.1 haL; have := hbb.2.2.2.2 ⟨hbL, hbR⟩; linarith
  · by_cases haR : 2 * t + 2 ≤ a ∧ a < 4 * t + 2 ∧ (a - (2 * t + 2)) % 2 = 0
    · by_cases hbR : 2 * t + 2 ≤ b ∧ b < 4 * t + 2 ∧ (b - (2 * t + 2)) % 2 = 0
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos haR.2.1, if_pos haR.2.2] at hsa
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hbR.2.1, if_pos hbR.2.2] at hsb
        have hlt' : (((a - (2 * t + 2)) / 2 : ℕ) : ℤ) < (((b - (2 * t + 2)) / 2 : ℕ) : ℤ) := by omega
        nlinarith only [hsa, hsb, heq_ab, hlt', hnz]
      · by_cases hbL : b < 2 * t ∧ b % 2 = 0
        · omega
        · have := hba.2.2.2.1 haR; have := hbb.2.2.2.2 ⟨hbL, hbR⟩; linarith
    · -- `a` is in Middle! So `b` MUST be in Middle too!
      have hbM : ¬ (b < 2 * t ∧ b % 2 = 0) ∧ ¬ (2 * t + 2 ≤ b ∧ b < 4 * t + 2 ∧ (b - (2 * t + 2)) % 2 = 0) := by
        constructor
        · intro hbL; have := hba.2.2.2.2 ⟨haL, haR⟩; have := hbb.2.2.1 hbL; linarith
        · intro hbR; have := hba.2.2.2.2 ⟨haL, haR⟩; have := hbb.2.2.2.1 hbR; linarith
      -- Every Middle element is one of:
      -- (1) `2*u` (`a < 2t` odd, `u = a/2 + 1 ∈ [1..t]`)
      -- (2) `2t + b12.1` (`a = 2t`)
      -- (3) `2*w + δ` (`a = 2t + 1` with `w = t`, or `2t+2 ≤ a < 4t+2` odd with `w = t - 1 - q/2 < t`)
      -- (4) `δ + b345.1` (`a = 4t + 2`)
      -- (5) `δ + b345.1 + b345.2.1` (`a = 4t + 3`)
      -- (6) `0` (`a = 4t + 4`)
      have hne_b10 := hbp_t.2.2.2.2.2.2.2.2.2.1
      have hne_f10 := hbp_t.2.2.2.2.2.2.2.2.2.2.1
      have hne_f20 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.1
      have hne_b1f1 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hne_b1f2 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hne_f1f2 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hu_all := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hw_all := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      clear hSbnd hps hbp hbp_t hba hbb hSspan
      have hmid_val : ∀ x : ℕ, x < k →
          ¬ (x < 2 * t ∧ x % 2 = 0) →
          ¬ (2 * t + 2 ≤ x ∧ x < 4 * t + 2 ∧ (x - (2 * t + 2)) % 2 = 0) →
          ∀ S : ℤ, (if x < 2 * t then if x % 2 = 0 then S = -(4 * (n : ℤ) - 2) * ((x / 2 : ℕ) : ℤ) - 5 * (n : ℤ) - 1 - 4 * ((c - 1 : ℕ) : ℤ)
            else S = 2 * (((x / 2 + 1 : ℕ) : ℤ))
            else if x = 2 * t then S = 2 * (t : ℤ) + b12.1
            else if x = 2 * t + 1 then S = 2 * (t : ℤ) + δ
            else if x < 4 * t + 2 then if (x - (2 * t + 2)) % 2 = 0 then S = (4 * (n : ℤ) - 2) * (((x - (2 * t + 2)) / 2 : ℕ) : ℤ) + 5 * (n : ℤ) + 2 * (t : ℤ) + δ + 2 + 4 * (jc : ℤ)
              else S = 2 * ((t - 1 - (x - (2 * t + 2)) / 2 : ℕ) : ℤ) + δ
            else if x = 4 * t + 2 then S = δ + b345.1
            else if x = 4 * t + 3 then S = δ + b345.1 + b345.2.1
            else S = 0) →
          (x < 2 * t ∧ S = 2 * (((x / 2 + 1 : ℕ) : ℤ))) ∨
          (x = 2 * t ∧ S = 2 * (t : ℤ) + b12.1) ∨
          (x = 2 * t + 1 ∧ S = 2 * (t : ℤ) + δ) ∨
          (2 * t + 2 ≤ x ∧ x < 4 * t + 2 ∧ S = 2 * ((t - 1 - (x - (2 * t + 2)) / 2 : ℕ) : ℤ) + δ) ∨
          (x = 4 * t + 2 ∧ S = δ + b345.1) ∨
          (x = 4 * t + 3 ∧ S = δ + b345.1 + b345.2.1) ∨
          (x = 4 * t + 4 ∧ S = 0) := by
        intro x hx hxL hxR S hS
        by_cases c1 : x < 2 * t
        · rw [if_pos c1, if_neg (by omega)] at hS; exact Or.inl ⟨c1, hS⟩
        · rw [if_neg c1] at hS
          by_cases c2 : x = 2 * t
          · rw [if_pos c2] at hS; exact Or.inr (Or.inl ⟨c2, hS⟩)
          · rw [if_neg c2] at hS
            by_cases c3 : x = 2 * t + 1
            · rw [if_pos c3] at hS; exact Or.inr (Or.inr (Or.inl ⟨c3, hS⟩))
            · rw [if_neg c3] at hS
              by_cases c4 : x < 4 * t + 2
              · rw [if_pos c4, if_neg (by omega)] at hS; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c4, hS⟩)))
              · rw [if_neg c4] at hS
                by_cases c5 : x = 4 * t + 2
                · rw [if_pos c5] at hS; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c5, hS⟩))))
                · rw [if_neg c5] at hS
                  by_cases c6 : x = 4 * t + 3
                  · rw [if_pos c6] at hS; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c6, hS⟩)))))
                  · rw [if_neg c6] at hS; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hS⟩)))))
      have hfa := hmid_val a ha haL haR _ hsa
      have hfb := hmid_val b hb hbM.1 hbM.2 _ hsb
      exact H0ColList_mid_inj t a b b12.1 δ (δ + b345.1) (δ + b345.1 + b345.2.1) _ _ hkt.2.1 hab heq_ab hfa hfb haL hbM.1 haR hbM.2 hne_b10 hne_f10 hne_f20 hne_b1f1 hne_b1f2 hne_f1f2 hu_all hw_all

/-! ### Part 3B: Rows of `H0` (`n ≡ 0 mod 4`) -/

/-- Row rotation starts at `c0 = (r0 + 4) % n` (`d` decreasing from `n - 4`):
    `j ∈ [0, n)` has `d = (n + n - 4 - j) % n`.
    Sorted `j`: `[h-4-2t .. h-5] ++ [h-4, h-3] ++ [n-6-2t .. n-7] ++ [n-4, n-3, n-2]`. -/
private def H0RowJs (n k : ℕ) : List ℕ :=
  let h := n / 2
  let t := (k - 5) / 4
  (List.range (2 * t)).map (· + (h - 4 - 2 * t)) ++ [h - 4, h - 3] ++
    (List.range (2 * t)).map (· + (n - 6 - 2 * t)) ++ [n - 4, n - 3, n - 2]

private lemma H0RowJs_sorted (n k : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n) :
    (H0RowJs n k).Pairwise (· < ·) ∧ ∀ j ∈ H0RowJs n k, j < n := by
  unfold H0RowJs; dsimp only
  set h := n / 2
  set t := (k - 5) / 4
  have hbounds : 2 * t ≤ h - 4 ∧ h - 3 < n - 6 - 2 * t ∧ 2 ≤ t := by omega
  constructor
  · apply pairwise_append_lt
    · apply pairwise_append_lt
      · apply pairwise_append_lt
        · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab => by omega)
        · simp; omega
        · intro a ha b hb; simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with ⟨y, hy, rfl⟩; rcases hb with rfl | rfl <;> omega
      · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab => by omega)
      · intro a ha b hb; simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases hb with ⟨z, hz, rfl⟩; rcases ha with ⟨y, hy, rfl⟩ | rfl | rfl <;> omega
    · simp; omega
    · intro a ha b hb; simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with (⟨y, hy, rfl⟩ | rfl | rfl) | ⟨y, hy, rfl⟩ <;> rcases hb with rfl | rfl | rfl <;> omega
  · intro j hj
    simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (((⟨y, hy, rfl⟩ | rfl | rfl) | ⟨y, hy, rfl⟩) | rfl | rfl | rfl) <;> omega

private lemma H0RowJs_mem_iff (n k j : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hj : j < n) :
    j ∈ H0RowJs n k ↔
      let d := (n + n - 4 - j) % n
      let h := n / 2
      let t := (k - 5) / 4
      d = 0 ∨ d = n - 1 ∨ d = n - 2 ∨ d = h - 1 ∨ d = h ∨
      (3 ≤ d ∧ d ≤ 2 * t + 2) ∨ (h + 1 ≤ d ∧ d ≤ h + 2 * t) := by
  unfold H0RowJs; dsimp only
  set h := n / 2
  set t := (k - 5) / 4
  have hmod : (n + n - 4 - j) % n =
      if j ≤ n - 4 then n - 4 - j else if j = n - 3 then n - 1 else if j = n - 2 then n - 2 else n - 3 := by
    split_ifs with h1 h2 h3
    · rw [show n + n - 4 - j = n + (n - 4 - j) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [h2, show n + n - 4 - (n - 3) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [h3, show n + n - 4 - (n - 2) = n - 2 by omega, Nat.mod_eq_of_lt (by omega)]
    · have hj1 : j = n - 1 := by omega
      rw [hj1, show n + n - 4 - (n - 1) = n - 3 by omega, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((⟨y, hy, rfl⟩ | rfl | rfl) | ⟨y, hy, rfl⟩) | rfl | rfl | rfl)
    · rw [if_pos (by omega)]; right; right; right; right; right; right; omega
    · rw [if_pos (by omega)]; right; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; left; omega
    · rw [if_pos (by omega)]; right; right; right; right; right; left; omega
    · rw [if_pos (by omega)]; left; omega
    · rw [if_neg (by omega), if_pos rfl]; right; left; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; right; right; left; rfl
  · intro hd
    split_ifs at hd with h1 h2 h3
    · rcases hd with h0 | h0 | h0 | h0 | h0 | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · right; left; omega
      · omega
      · omega
      · left; left; right; right; omega
      · left; left; right; left; omega
      · left; right; exact ⟨j - (n - 6 - 2 * t), by omega, by omega⟩
      · left; left; left; exact ⟨j - (h - 4 - 2 * t), by omega, by omega⟩
    · right; right; left; exact h2
    · right; right; right; exact h3
    · rcases hd with h0 | h0 | h0 | h0 | h0 | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

private def H0RowBase2 (n r : ℕ) : ℤ × ℤ :=
  let h := n / 2
  let c1 := ((r - 1 + n - h) % n) + 1
  let c2 := ((r - 1 + n - (h - 1)) % n) + 1
  ((H0Base n r c1).getD 0, (H0Base n r c2).getD 0)

private def H0RowBase3 (n r : ℕ) : ℤ × ℤ × ℤ :=
  let c4 := (r % n) + 1
  let c5 := ((r + 1) % n) + 1
  ((H0Base n r r).getD 0, (H0Base n r c4).getD 0, (H0Base n r c5).getD 0)

private def H0RowList (n k r : ℕ) : List ℤ :=
  let t := (k - 5) / 4
  let a1 := (List.range t).flatMap fun s =>
    let je := (r + n - 3 - 2 * (t - s)) % n
    let jo := (r + n - 2 - 2 * (t - s)) % n
    [-(n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je : ℤ),
     (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 4 * (jo : ℤ)]
  let b12 := H0RowBase2 n r
  let a2 := (List.range t).flatMap fun s =>
    let je := (r + n - 3 - 2 * (t - s)) % n
    let jo := (r + n - 2 - 2 * (t - s)) % n
    [(n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je : ℤ),
     -(n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 1 - 4 * (jo : ℤ)]
  let b345 := H0RowBase3 n r
  a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2]

private lemma H0_row_filterMap_rotate (n k : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (r : Fin n) :
    ((List.finRange n).rotate ((r.val + 4) % n)).filterMap (fun c => H0 n k r c) =
      H0RowList n k (r.val + 1) := by
  have hn : 16 ≤ n := by omega
  rw [filterMap_finRange_rotate n ((r.val + 4) % n) (by omega) (Nat.mod_lt _ (by omega))]
  have hsorted := H0RowJs_sorted n k hn4 hk4 hk13 hkn
  let val : ℕ → ℤ := fun j => (H0 n k r ⟨((r.val + 4) % n + j) % n, Nat.mod_lt _ (by omega)⟩).getD 0
  have hd_eq : ∀ j < n, ((r.val + 1) + n - ((((r.val + 4) % n + j) % n) + 1)) % n = (n + n - 4 - j) % n := by
    intro j hj
    rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 4 - j = n + n - 4 - j by omega]
  have hmem : ∀ j < n, H0 n k r ⟨((r.val + 4) % n + j) % n, Nat.mod_lt _ (by omega)⟩ =
      if j ∈ H0RowJs n k then some (val j) else none := by
    intro j hj
    have his := H0Raw_isSome_iff n k (r.val + 1) ((((r.val + 4) % n + j) % n) + 1)
      hn4 hk4 hk13 hkn ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt ((r.val + 4) % n + j) (show 0 < n by omega); omega⟩
    have hjm := H0RowJs_mem_iff n k j hn4 hk4 hk13 hkn hj
    change (H0 n k r ⟨((r.val + 4) % n + j) % n, Nat.mod_lt _ (by omega)⟩).isSome ↔ _ at his
    dsimp only at his hjm; rw [hd_eq j hj] at his
    by_cases h : j ∈ H0RowJs n k
    · rw [if_pos h]
      have hs := his.mpr (hjm.mp h)
      cases hopt : H0 n k r ⟨((r.val + 4) % n + j) % n, Nat.mod_lt _ (by omega)⟩ with
      | none => rw [hopt] at hs; cases hs
      | some v => dsimp only [val]; rw [hopt]; rfl
    · rw [if_neg h]
      have hns : ¬ (H0 n k r ⟨((r.val + 4) % n + j) % n, Nat.mod_lt _ (by omega)⟩).isSome :=
        fun hs => h (hjm.mpr (his.mp hs))
      cases hopt : H0 n k r ⟨((r.val + 4) % n + j) % n, Nat.mod_lt _ (by omega)⟩ with
      | none => rfl
      | some v => rw [hopt] at hns; exact absurd rfl hns
  rw [filterMap_range_eq_of_sorted n (H0RowJs n k) hsorted.1 hsorted.2 _ val hmem]
  unfold H0RowJs H0RowList
  dsimp only
  simp only [List.map_append, List.map_cons, List.map_nil]
  set h := n / 2
  set t := (k - 5) / 4
  have hval_base : ∀ c1 : ℕ, 1 ≤ c1 → c1 ≤ n → (H0Base n (r.val + 1) c1).isSome →
      (H0Raw n k (r.val + 1) c1).getD 0 = (H0Base n (r.val + 1) c1).getD 0 := fun c1 _ _ hs => by
    unfold H0Raw; cases hB : H0Base n (r.val + 1) c1 with
    | none => rw [hB] at hs; cases hs
    | some v => rfl
  have hA1 : ((List.range (2 * t)).map (· + (h - 4 - 2 * t))).map val =
      (List.range t).flatMap fun s =>
        [-(n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (((r.val + 1 + n - 3 - 2 * (t - s)) % n : ℕ) : ℤ),
         (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 4 * (((r.val + 1 + n - 2 - 2 * (t - s)) % n : ℕ) : ℤ)] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, flatMap_pair_length]) fun idx h1 h2 => ?_
    have hidx : idx < 2 * t := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, flatMap_pair_getElem t _ _ idx h2]
    have hd : ((r.val + 1) + n - ((((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n) + 1)) % n = h + 2 * t - idx := by
      rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 4 - (idx + (h - 4 - 2 * t)) = n + (h + 2 * t - idx) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hnb : H0Base n (r.val + 1) ((((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n) + 1) = none := by
      cases hB : H0Base n (r.val + 1) ((((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n) + 1) with
      | none => rfl
      | some _ =>
        have hb := (H0Base_isSome_iff n (r.val + 1) ((((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n) + 1) hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt ((r.val + 4) % n + (idx + (h - 4 - 2 * t))) (show 0 < n by omega); omega⟩).mp (by rw [hB]; rfl)
        dsimp only at hb; rw [hd] at hb; omega
    dsimp only [val, H0, H0Raw]
    rw [hnb]; dsimp only
    rw [hd, if_neg (by omega), if_pos (by omega)]
    by_cases hev : idx % 2 = 0
    · rw [if_neg (by omega), if_pos hev]; simp only [Option.getD_some]
      rw [show (h + 2 * t - idx - h) / 2 = t - idx / 2 by omega]
      rw [show ((((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n) + 1 + n - h - 3) % n =
          (r.val + 1 + n - 3 - 2 * (t - idx / 2)) % n by
            rw [show ((((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n) + 1 + n - h - 3) =
                  ((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n + (n - h - 2) by omega,
                Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]; congr 1; omega]
    · rw [if_pos (by omega), if_neg hev]; simp only [Option.getD_some]
      rw [show (h + 2 * t - idx - h + 1) / 2 = t - idx / 2 by omega]
      rw [show ((((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n) + 1 + n - h - 3) % n =
          (r.val + 1 + n - 2 - 2 * (t - idx / 2)) % n by
            rw [show ((((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n) + 1 + n - h - 3) =
                  ((r.val + 4) % n + (idx + (h - 4 - 2 * t))) % n + (n - h - 2) by omega,
                Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]; congr 1; omega]
  have hA2 : ((List.range (2 * t)).map (· + (n - 6 - 2 * t))).map val =
      (List.range t).flatMap fun s =>
        [(n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (((r.val + 1 + n - 3 - 2 * (t - s)) % n : ℕ) : ℤ),
         -(n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 1 - 4 * (((r.val + 1 + n - 2 - 2 * (t - s)) % n : ℕ) : ℤ)] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, flatMap_pair_length]) fun idx h1 h2 => ?_
    have hidx : idx < 2 * t := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, flatMap_pair_getElem t _ _ idx h2]
    have hd : ((r.val + 1) + n - ((((r.val + 4) % n + (idx + (n - 6 - 2 * t))) % n) + 1)) % n = 2 * t + 2 - idx := by
      rw [mod_row_shift r.isLt (by omega) (by omega), show 2 * n - 4 - (idx + (n - 6 - 2 * t)) = n + (2 * t + 2 - idx) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hnb : H0Base n (r.val + 1) ((((r.val + 4) % n + (idx + (n - 6 - 2 * t))) % n) + 1) = none := by
      cases hB : H0Base n (r.val + 1) ((((r.val + 4) % n + (idx + (n - 6 - 2 * t))) % n) + 1) with
      | none => rfl
      | some _ =>
        have hb := (H0Base_isSome_iff n (r.val + 1) ((((r.val + 4) % n + (idx + (n - 6 - 2 * t))) % n) + 1) hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt ((r.val + 4) % n + (idx + (n - 6 - 2 * t))) (show 0 < n by omega); omega⟩).mp (by rw [hB]; rfl)
        dsimp only at hb; rw [hd] at hb; omega
    dsimp only [val, H0, H0Raw]
    rw [hnb]; dsimp only
    rw [hd, if_pos (by omega)]
    by_cases hev : idx % 2 = 0
    · rw [if_neg (by omega), if_pos hev]; simp only [Option.getD_some, Nat.add_sub_cancel]
      rw [show (2 * t + 2 - idx - 2) / 2 = t - idx / 2 by omega]
      rw [show (((r.val + 4) % n + (idx + (n - 6 - 2 * t))) % n) =
          (r.val + 1 + n - 3 - 2 * (t - idx / 2)) % n by rw [Nat.mod_add_mod]; congr 1; omega]
    · rw [if_pos (by omega), if_neg hev]; simp only [Option.getD_some, Nat.add_sub_cancel]
      rw [show (2 * t + 2 - idx - 1) / 2 = t - idx / 2 by omega]
      rw [show (((r.val + 4) % n + (idx + (n - 6 - 2 * t))) % n) =
          (r.val + 1 + n - 2 - 2 * (t - idx / 2)) % n by rw [Nat.mod_add_mod]; congr 1; omega]
  have hb1 : val (h - 4) = (H0RowBase2 n (r.val + 1)).1 := by
    dsimp only [val, H0, H0RowBase2]
    have hceq : ((r.val + 4) % n + (h - 4)) % n + 1 = ((r.val + 1 - 1 + n - h) % n) + 1 := by
      rw [Nat.mod_add_mod]; congr 2; omega
    rw [hceq]; apply hval_base _ (by omega) (by have := Nat.mod_lt (r.val + 1 - 1 + n - h) (show 0 < n by omega); omega)
    rw [H0Base_isSome_iff n (r.val + 1) _ hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt (r.val + 1 - 1 + n - h) (show 0 < n by omega); omega⟩]
    dsimp only; rw [mod_diag_col (by omega) (by omega) (by omega)]; tauto
  have hb2 : val (h - 3) = (H0RowBase2 n (r.val + 1)).2 := by
    dsimp only [val, H0, H0RowBase2]
    have hceq : ((r.val + 4) % n + (h - 3)) % n + 1 = ((r.val + 1 - 1 + n - (h - 1)) % n) + 1 := by
      rw [Nat.mod_add_mod]; congr 2; omega
    rw [hceq]; apply hval_base _ (by omega) (by have := Nat.mod_lt (r.val + 1 - 1 + n - (h - 1)) (show 0 < n by omega); omega)
    rw [H0Base_isSome_iff n (r.val + 1) _ hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt (r.val + 1 - 1 + n - (h - 1)) (show 0 < n by omega); omega⟩]
    dsimp only; rw [mod_diag_col (by omega) (by omega) (by omega)]; tauto
  have hb3 : val (n - 4) = (H0RowBase3 n (r.val + 1)).1 := by
    dsimp only [val, H0, H0RowBase3]
    have hceq : ((r.val + 4) % n + (n - 4)) % n + 1 = r.val + 1 := by
      rw [Nat.mod_add_mod, show r.val + 4 + (n - 4) = n + r.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
    rw [hceq]; apply hval_base _ (by omega) (by omega)
    rw [H0Base_isSome_iff n (r.val + 1) _ hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    dsimp only; rw [mod_diag_zero]; tauto
  have hb4 : val (n - 3) = (H0RowBase3 n (r.val + 1)).2.1 := by
    dsimp only [val, H0, H0RowBase3]
    have hceq : ((r.val + 4) % n + (n - 3)) % n + 1 = ((r.val + 1) % n) + 1 := by
      rw [Nat.mod_add_mod, show r.val + 4 + (n - 3) = n + (r.val + 1) by omega, Nat.add_mod_left]
    rw [hceq]; apply hval_base _ (by omega) (by have := Nat.mod_lt (r.val + 1) (show 0 < n by omega); omega)
    rw [H0Base_isSome_iff n (r.val + 1) _ hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt (r.val + 1) (show 0 < n by omega); omega⟩]
    dsimp only; rw [mod_diag_pred (by omega) (by omega) (by omega)]; tauto
  have hb5 : val (n - 2) = (H0RowBase3 n (r.val + 1)).2.2 := by
    dsimp only [val, H0, H0RowBase3]
    have hceq : ((r.val + 4) % n + (n - 2)) % n + 1 = ((r.val + 1 + 1) % n) + 1 := by
      rw [Nat.mod_add_mod, show r.val + 4 + (n - 2) = n + (r.val + 1 + 1) by omega, Nat.add_mod_left]
    rw [hceq]; apply hval_base _ (by omega) (by have := Nat.mod_lt (r.val + 1 + 1) (show 0 < n by omega); omega)
    rw [H0Base_isSome_iff n (r.val + 1) _ hn hn4 ⟨by omega, by omega⟩ ⟨by omega, by have := Nat.mod_lt (r.val + 1 + 1) (show 0 < n by omega); omega⟩]
    dsimp only; rw [mod_diag_pred2 (by omega) (by omega) (by omega)]; tauto
  rw [hA1, hA2, hb1, hb2, hb3, hb4, hb5]

private def H0RowBaseProp (n r : ℕ) : Prop :=
  let h := n / 2
  let q := n / 4
  let b12 := H0RowBase2 n r
  let b345 := H0RowBase3 n r
  let δ := b12.1 + b12.2
  let f1 := δ + b345.1
  let f2 := δ + b345.1 + b345.2.1
  b12.1 + b12.2 + b345.1 + b345.2.1 + b345.2.2 = 0 ∧
  (2 ≤ r ∧ r ≤ h - 1 → δ = 1) ∧
  (h + 1 ≤ r ∧ r ≤ n - 2 → δ = -1) ∧
  (r = n - 1 → δ = 7 * (n : ℤ) - 5 ∧ b12.1 = 2 * (n : ℤ) - 5 ∧ f1 = 4 * (n : ℤ) - 4 ∧ f2 = 2 * (n : ℤ)) ∧
  (r = 1 → δ = -6 * (n : ℤ) + 2 ∧ b12.1 = -3 * (n : ℤ) - 1 ∧ f1 = -3 * (n : ℤ) ∧ f2 = -4 * (n : ℤ) + 2) ∧
  (r = h → δ = -5 * (n : ℤ) + 2 ∧ b12.1 = -3 * (n : ℤ) ∧ f1 = -9 * (n : ℤ) - (q : ℤ) + 4 ∧ f2 = -4 * (n : ℤ) - (q : ℤ) + 1) ∧
  (r = n → δ = -7 * (n : ℤ) + 4 ∧ b12.1 = -5 * (n : ℤ) + 1 ∧ f1 = -5 * (n : ℤ) + 3 ∧ f2 = -5 * (n : ℤ) + 4) ∧
  ∀ t : ℕ, 2 ≤ t → 4 * t + 5 < n →
    let s0 := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
    let J : ℤ := if s0 < t then 4 * (n : ℤ) else 0
    let b1s := 2 * (t : ℤ) - J + b12.1
    let lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
    let ub := 2 - (if s0 = t - 1 then 4 * (n : ℤ) else 0) + δ + 5 * (n : ℤ) + 3 + 4 * (((r + n - 5) % n : ℕ) : ℤ)
    lb < b1s ∧ lb < 2 * (t : ℤ) - J + δ ∧ lb < 2 - J ∧ lb < f2 ∧ (r ≠ h → lb < f1) ∧
    b1s < ub ∧ 2 * (t : ℤ) - J + δ < ub ∧ 2 * (t : ℤ) < ub ∧ f1 < ub ∧ f2 < ub ∧ 0 < ub ∧
    b1s ≠ 0 ∧ f1 ≠ 0 ∧ f2 ≠ 0 ∧ b1s ≠ f1 ∧ b1s ≠ f2 ∧ f1 ≠ f2 ∧
    (∀ u : ℕ, 1 ≤ u → u ≤ t →
      let x := 2 * (u : ℤ) - if s0 < u then 4 * (n : ℤ) else 0
      x ≠ 0 ∧ x ≠ b1s ∧ x ≠ f1 ∧ x ≠ f2 ∧ lb < x ∧ x < ub) ∧
    (∀ w : ℕ, w ≤ t →
      let e : ℤ := if s0 < t then (if w = t then 4 * (n : ℤ) else if s0 < t - w then 0 else 4 * (n : ℤ)) else 0
      let y := 2 * (w : ℤ) - e + δ
      y ≠ 0 ∧ y ≠ b1s ∧ y ≠ f1 ∧ y ≠ f2 ∧ lb < y ∧ y < ub ∧
      (∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) - (if s0 < u then 4 * (n : ℤ) else 0) ≠ y))

private lemma H0RowBase_props_r1 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0RowBaseProp n 1 := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr : 1 ≤ 1 ∧ 1 ≤ n := ⟨le_rfl, by omega⟩
  rw [mod_diag_col hr.1 hr.2 (by omega), mod_diag_col hr.1 hr.2 (by omega),
      mod_diag_zero, mod_diag_pred hr.1 hr.2 (by omega), mod_diag_pred2 hr.1 hr.2 (by omega)]
  have hr5 : (1 + n - 5) % n = n - 4 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega,
    fun _ => ⟨by omega, by omega, by omega, by omega⟩, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  simp only [show ¬ (1 % 2 = 0 ∧ 4 ≤ 1 ∧ 1 ≤ 2 * t + 2) by omega,
    show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩

private lemma H0RowBase_props_r2 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0RowBaseProp n 2 := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr : 1 ≤ 2 ∧ 2 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr.1 hr.2 (by omega), mod_diag_col hr.1 hr.2 (by omega),
      mod_diag_zero, mod_diag_pred hr.1 hr.2 (by omega), mod_diag_pred2 hr.1 hr.2 (by omega)]
  have hr5 : (2 + n - 5) % n = n - 3 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (2 = 1) by omega), if_pos (show 2 ≤ h - 1 by omega), if_pos (show 2 ≤ h by omega),
    ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun _ => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by split_ifs <;> omega⟩⟩

private lemma H0RowBase_props_r3 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0RowBaseProp n 3 := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr : 1 ≤ 3 ∧ 3 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr.1 hr.2 (by omega), mod_diag_col hr.1 hr.2 (by omega),
      mod_diag_zero, mod_diag_pred hr.1 hr.2 (by omega), mod_diag_pred2 hr.1 hr.2 (by omega)]
  have hr5 : (3 + n - 5) % n = n - 2 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (3 = 1) by omega), if_pos (show 3 ≤ h - 1 by omega), if_pos (show 3 ≤ h by omega), if_neg (show ¬ (3 % 2 = 0) by omega),
    ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun _ => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  simp only [show ¬ (3 % 2 = 0 ∧ 4 ≤ 3 ∧ 3 ≤ 2 * t + 2) by omega,
    show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩

private lemma H0RowBase_props_lo_odd (n r : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0)
    (hr : 5 ≤ r ∧ r ≤ n / 2 - 1 ∧ r % 2 = 1) :
    H0RowBaseProp n r := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr' : 1 ≤ r ∧ r ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr'.1 hr'.2 (by omega), mod_diag_col hr'.1 hr'.2 (by omega),
      mod_diag_zero, mod_diag_pred hr'.1 hr'.2 (by omega), mod_diag_pred2 hr'.1 hr'.2 (by omega)]
  have hr5 : (r + n - 5) % n = r - 5 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (r = 1) by omega), if_pos (show r ≤ h - 1 by omega), if_pos (show r ≤ h by omega),
    if_neg (show ¬ (r % 2 = 0) by omega), ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun _ => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  simp only [show ¬ (r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2) by omega,
    show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩

private lemma H0RowBase_props_r4 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0RowBaseProp n 4 := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr : 1 ≤ 4 ∧ 4 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr.1 hr.2 (by omega), mod_diag_col hr.1 hr.2 (by omega),
      mod_diag_zero, mod_diag_pred hr.1 hr.2 (by omega), mod_diag_pred2 hr.1 hr.2 (by omega)]
  have hr5 : (4 + n - 5) % n = n - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (4 = 1) by omega), if_pos (show 4 ≤ h - 1 by omega), if_pos (show 4 ≤ h by omega), ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun _ => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
    fun _ => by split_ifs <;> omega,
    by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by omega, by omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by omega,
    fun u hu1 hu2 => ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
    fun w hw => ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
      fun u hu1 hu2 => by split_ifs <;> omega⟩⟩

private lemma H0RowBase_props_lo_ev (n r : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0)
    (hr : 6 ≤ r ∧ r ≤ n / 2 - 1 ∧ r % 2 = 0) :
    H0RowBaseProp n r := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr' : 1 ≤ r ∧ r ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr'.1 hr'.2 (by omega), mod_diag_col hr'.1 hr'.2 (by omega),
      mod_diag_zero, mod_diag_pred hr'.1 hr'.2 (by omega), mod_diag_pred2 hr'.1 hr'.2 (by omega)]
  have hr5 : (r + n - 5) % n = r - 5 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (r = 1) by omega), if_pos (show r ≤ h - 1 by omega), if_pos (show r ≤ h by omega),
    if_pos hr.2.2, ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun _ => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  by_cases hrt : r ≤ 2 * t + 2
  · simp only [if_pos (show r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 by omega),
      if_pos (show t - (r - 2) / 2 < t by omega), if_pos (show t - (r - 2) / 2 < t - 1 by omega),
      if_neg (show ¬ (t - (r - 2) / 2 = t - 1) by omega)]
    refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
      by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      fun w hw => ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
        fun u hu1 hu2 => by split_ifs <;> omega⟩⟩
  · simp only [show ¬ (r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2) by omega,
      show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
    refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
      by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩

private lemma H0RowBase_props_h (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0RowBaseProp n (n / 2) := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr : 1 ≤ h ∧ h ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr.1 hr.2 (by omega), mod_diag_col hr.1 hr.2 (by omega),
      mod_diag_zero, mod_diag_pred hr.1 hr.2 (by omega), mod_diag_pred2 hr.1 hr.2 (by omega)]
  have hr5 : (h + n - 5) % n = h - 5 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (h = 1) by omega), if_neg (show ¬ (h ≤ h - 1) by omega),
    if_pos (show h ≤ h by omega), if_pos (show h % 2 = 0 by omega), ↓reduceIte, Option.getD_some]
  rw [show (((h - 2) / 2 : ℕ) : ℤ) = (q : ℤ) - 1 by omega]
  refine ⟨by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun _ => ⟨by omega, by omega, by omega, by omega⟩, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  simp only [show ¬ (h % 2 = 0 ∧ 4 ≤ h ∧ h ≤ 2 * t + 2) by omega,
    show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, fun h' => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩

private lemma H0RowBase_props_hi_odd (n r : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0)
    (hr : n / 2 + 1 ≤ r ∧ r ≤ n - 3 ∧ (r - n / 2) % 2 = 1) :
    H0RowBaseProp n r := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr' : 1 ≤ r ∧ r ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr'.1 hr'.2 (by omega), mod_diag_col hr'.1 hr'.2 (by omega),
      mod_diag_zero, mod_diag_pred hr'.1 hr'.2 (by omega), mod_diag_pred2 hr'.1 hr'.2 (by omega)]
  have hr5 : (r + n - 5) % n = r - 5 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (r = 1) by omega), if_neg (show ¬ (r ≤ h - 1) by omega),
    if_neg (show ¬ (r = h) by omega), if_neg (show ¬ (r ≤ h) by omega), if_pos (show r ≤ n - 3 by omega),
    if_pos (show r ≤ n - 2 by omega), if_pos (show r ≤ n - 1 by omega), if_pos (show (r - h) % 2 = 1 by omega), ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun h' => by omega, fun _ => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  simp only [show ¬ (r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2) by omega,
    show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩

private lemma H0RowBase_props_hi_ev (n r : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0)
    (hr : n / 2 + 1 ≤ r ∧ r ≤ n - 3 ∧ (r - n / 2) % 2 = 0) :
    H0RowBaseProp n r := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr' : 1 ≤ r ∧ r ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr'.1 hr'.2 (by omega), mod_diag_col hr'.1 hr'.2 (by omega),
      mod_diag_zero, mod_diag_pred hr'.1 hr'.2 (by omega), mod_diag_pred2 hr'.1 hr'.2 (by omega)]
  have hr5 : (r + n - 5) % n = r - 5 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (r = 1) by omega), if_neg (show ¬ (r ≤ h - 1) by omega),
    if_neg (show ¬ (r = h) by omega), if_neg (show ¬ (r ≤ h) by omega), if_pos (show r ≤ n - 3 by omega),
    if_pos (show r ≤ n - 2 by omega), if_pos (show r ≤ n - 1 by omega), if_neg (show ¬ ((r - h) % 2 = 1) by omega), ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun h' => by omega, fun _ => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  simp only [show ¬ (r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2) by omega,
    show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩

private lemma H0RowBase_props_n2 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0RowBaseProp n (n - 2) := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr : 1 ≤ n - 2 ∧ n - 2 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr.1 hr.2 (by omega), mod_diag_col hr.1 hr.2 (by omega),
      mod_diag_zero, mod_diag_pred hr.1 hr.2 (by omega), mod_diag_pred2 hr.1 hr.2 (by omega)]
  have hr5 : (n - 2 + n - 5) % n = n - 7 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (n - 2 = 1) by omega), if_neg (show ¬ (n - 2 ≤ h - 1) by omega),
    if_neg (show ¬ (n - 2 = h) by omega), if_neg (show ¬ (n - 2 ≤ h) by omega), if_neg (show ¬ (n - 2 ≤ n - 3) by omega),
    if_pos (show n - 2 ≤ n - 2 by omega), if_pos (show n - 2 ≤ n - 1 by omega), if_neg (show ¬ ((n - 2 - h) % 2 = 1) by omega),
    ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun h' => by omega, fun _ => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  simp only [show ¬ ((n - 2) % 2 = 0 ∧ 4 ≤ n - 2 ∧ n - 2 ≤ 2 * t + 2) by omega,
    show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩

private lemma H0RowBase_props_n1 (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0RowBaseProp n (n - 1) := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr : 1 ≤ n - 1 ∧ n - 1 ≤ n := ⟨by omega, by omega⟩
  rw [mod_diag_col hr.1 hr.2 (by omega), mod_diag_col hr.1 hr.2 (by omega),
      mod_diag_zero, mod_diag_pred hr.1 hr.2 (by omega), mod_diag_pred2 hr.1 hr.2 (by omega)]
  have hr5 : (n - 1 + n - 5) % n = n - 6 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (n - 1 = 1) by omega), if_neg (show ¬ (n - 1 ≤ h - 1) by omega),
    if_neg (show ¬ (n - 1 = h) by omega), if_neg (show ¬ (n - 1 ≤ h) by omega), if_neg (show ¬ (n - 1 ≤ n - 3) by omega),
    if_neg (show ¬ (n - 1 ≤ n - 2) by omega), if_neg (show ¬ (n - 1 = n - 2) by omega), if_pos (show n - 1 ≤ n - 1 by omega),
    ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun h' => by omega, fun h' => by omega,
    fun _ => ⟨by omega, by omega, by omega, by omega⟩, fun h' => by omega, fun h' => by omega, fun h' => by omega, fun t ht htn => ?_⟩
  rw [hr5]
  simp only [show ¬ ((n - 1) % 2 = 0 ∧ 4 ≤ n - 1 ∧ n - 1 ≤ 2 * t + 2) by omega,
    show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩

private lemma H0RowBase_props_n (n : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) :
    H0RowBaseProp n n := by
  unfold H0RowBaseProp H0RowBase2 H0RowBase3 H0Base; dsimp only
  set h := n / 2; set q := n / 4
  have hr : 1 ≤ n ∧ n ≤ n := ⟨by omega, le_rfl⟩
  rw [mod_diag_col hr.1 hr.2 (by omega), mod_diag_col hr.1 hr.2 (by omega),
      mod_diag_zero, mod_diag_pred hr.1 hr.2 (by omega), mod_diag_pred2 hr.1 hr.2 (by omega)]
  have hr5 : (n + n - 5) % n = n - 5 := by rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
  simp only [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega), if_neg (show ¬ (h = n - 2) by omega),
    if_neg (show ¬ (h - 1 = 0) by omega), if_neg (show ¬ (h - 1 = n - 1) by omega), if_neg (show ¬ (h - 1 = n - 2) by omega),
    if_neg (show ¬ (n - 1 = 0) by omega), if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega),
    if_neg (show ¬ (h = h - 1) by omega), if_neg (show ¬ (n = 1) by omega), if_neg (show ¬ (n ≤ h - 1) by omega),
    if_neg (show ¬ (n = h) by omega), if_neg (show ¬ (n ≤ h) by omega), if_neg (show ¬ (n ≤ n - 3) by omega),
    if_neg (show ¬ (n ≤ n - 2) by omega), if_neg (show ¬ (n = n - 2) by omega), if_neg (show ¬ (n ≤ n - 1) by omega),
    if_neg (show ¬ (n = n - 1) by omega), ↓reduceIte, Option.getD_some]
  refine ⟨by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun _ => ⟨by omega, by omega, by omega, by omega⟩, fun t ht htn => ?_⟩
  rw [hr5]
  simp only [show ¬ (n % 2 = 0 ∧ 4 ≤ n ∧ n ≤ 2 * t + 2) by omega,
    show ¬ (t < t) by omega, show ¬ (t < t - 1) by omega, show ¬ (t = t - 1) by omega, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun w hw => ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun u hu1 hu2 => by simp only [show ¬ (t < u) by omega, ↓reduceIte]; omega⟩⟩
private lemma H0RowBase_props (n r : ℕ) (hn : 16 ≤ n) (hn4 : n % 4 = 0) (hr : 1 ≤ r ∧ r ≤ n) :
    H0RowBaseProp n r := by
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ (5 ≤ r ∧ r ≤ n / 2 - 1 ∧ r % 2 = 1) ∨ r = 4 ∨
      (6 ≤ r ∧ r ≤ n / 2 - 1 ∧ r % 2 = 0) ∨ r = n / 2 ∨
      (n / 2 + 1 ≤ r ∧ r ≤ n - 3 ∧ (r - n / 2) % 2 = 1) ∨
      (n / 2 + 1 ≤ r ∧ r ≤ n - 3 ∧ (r - n / 2) % 2 = 0) ∨ r = n - 2 ∨ r = n - 1 ∨ r = n := by omega
  rcases hcases with rfl | rfl | rfl | hlo | rfl | hev | rfl | hhi_odd | hhi_ev | rfl | rfl | hrn
  · exact H0RowBase_props_r1 n hn hn4
  · exact H0RowBase_props_r2 n hn hn4
  · exact H0RowBase_props_r3 n hn hn4
  · exact H0RowBase_props_lo_odd n r hn hn4 hlo
  · exact H0RowBase_props_r4 n hn hn4
  · exact H0RowBase_props_lo_ev n r hn hn4 hev
  · exact H0RowBase_props_h n hn hn4
  · exact H0RowBase_props_hi_odd n r hn hn4 hhi_odd
  · exact H0RowBase_props_hi_ev n r hn hn4 hhi_ev
  · exact H0RowBase_props_n2 n hn hn4
  · exact H0RowBase_props_n1 n hn hn4
  · rw [hrn]; exact H0RowBase_props_n n hn hn4

private lemma H0RowList_hps (n k r : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    let t := (k - 5) / 4
    let je : ℕ → ℕ := fun s => (r + n - 3 - 2 * (t - s)) % n
    let jo : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
    let b12 := H0RowBase2 n r
    let b345 := H0RowBase3 n r
    let δ := b12.1 + b12.2
    let s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
    (H0RowList n k r).length = k ∧
    (H0RowList n k r).sum = 0 ∧
    (∀ s < t, (je s = n - 1 ↔ s = s0) ∧
      (jo s = if je s = n - 1 then 0 else je s + 1) ∧ je s < n ∧ jo s < n) ∧
    (∀ s < t,
      -(if s0 < s then 4 * (n : ℤ) else 0) - 4 * (je s : ℤ) =
        if s0 < t then -4 * (n : ℤ) - 4 * (r : ℤ) + 12 + 8 * ((t - s : ℕ) : ℤ)
        else -4 * (je s : ℤ)) ∧
    (∀ p < k,
      let S := ((H0RowList n k r).take (p + 1)).sum
      if p < 2 * t then
        let s := p / 2
        if p % 2 = 0 then
          S = 2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) -
            (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ)
        else
          S = 2 * (((s + 1 : ℕ) : ℤ)) - if s0 < s + 1 then 4 * (n : ℤ) else 0
      else if p = 2 * t then
        S = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b12.1
      else if p = 2 * t + 1 then
        S = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ
      else if p < 4 * t + 2 then
        let q' := p - (2 * t + 2)
        let s := q' / 2
        if q' % 2 = 0 then
          S = 2 * ((t - s : ℕ) : ℤ) -
            ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
            (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ)
        else
          S = 2 * ((t - 1 - s : ℕ) : ℤ) -
            ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s + 1 then 4 * (n : ℤ) else 0)) + δ
      else if p = 4 * t + 2 then S = δ + b345.1
      else if p = 4 * t + 3 then S = δ + b345.1 + b345.2.1
      else S = 0) := by
  dsimp only
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 2 ≤ h - 2 := by omega
  set je : ℕ → ℕ := fun s => (r + n - 3 - 2 * (t - s)) % n
  set jo : ℕ → ℕ := fun s => (r + n - 2 - 2 * (t - s)) % n
  set f1 : ℕ → ℤ := fun s => -(n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ)
  set g1 : ℕ → ℤ := fun s => (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 2 + 4 * (jo s : ℤ)
  set a1 := (List.range t).flatMap fun s => [f1 s, g1 s]
  set b12 := H0RowBase2 n r
  set f2 : ℕ → ℤ := fun s => (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ)
  set g2 : ℕ → ℤ := fun s => -(n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 1 - 4 * (jo s : ℤ)
  set a2 := (List.range t).flatMap fun s => [f2 s, g2 s]
  set b345 := H0RowBase3 n r
  have hLdef : H0RowList n k r = a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2] := rfl
  have ha1_len : a1.length = 2 * t := flatMap_pair_length t f1 g1
  have ha2_len : a2.length = 2 * t := flatMap_pair_length t f2 g2
  set s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
  have hje_jo : ∀ s < t, (je s = n - 1 ↔ s = s0) ∧
      (jo s = if je s = n - 1 then 0 else je s + 1) ∧ je s < n ∧ jo s < n := by
    intro s hs
    have h1 : je s < n := Nat.mod_lt _ (by omega)
    have h2 : jo s < n := Nat.mod_lt _ (by omega)
    have hstep : jo s = (je s + 1) % n := by
      dsimp only [je, jo]; rw [Nat.mod_add_mod]; congr 1; omega
    have hjo : jo s = if je s = n - 1 then 0 else je s + 1 := by
      rw [hstep]; split_ifs with hlast
      · rw [hlast, show n - 1 + 1 = n by omega, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hiff : je s = n - 1 ↔ s = s0 := by
      dsimp only [je, s0]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    exact ⟨hiff, hjo, h1, h2⟩
  have hfg1 : ∀ s < t, f1 s + g1 s = 2 + if s = s0 then -4 * (n : ℤ) else 0 := by
    intro s hs; obtain ⟨hiff, hjo, _, _⟩ := hje_jo s hs
    dsimp only [f1, g1]; rw [hjo]; by_cases hs0 : s = s0
    · rw [if_pos hs0, if_pos (hiff.mpr hs0)]; have := hiff.mpr hs0; rw [this]; push_cast; omega
    · rw [if_neg hs0, if_neg (fun h => hs0 (hiff.mp h))]; push_cast; ring
  have hfg2 : ∀ s < t, f2 s + g2 s = -2 + if s = s0 then 4 * (n : ℤ) else 0 := by
    intro s hs; obtain ⟨hiff, hjo, _, _⟩ := hje_jo s hs
    dsimp only [f2, g2]; rw [hjo]; by_cases hs0 : s = s0
    · rw [if_pos hs0, if_pos (hiff.mpr hs0)]; have := hiff.mpr hs0; rw [this]; push_cast; omega
    · rw [if_neg hs0, if_neg (fun h => hs0 (hiff.mp h))]; push_cast; ring
  have hsum1_prefix : ∀ m ≤ t,
      (∑ s ∈ Finset.range m, (f1 s + g1 s)) = 2 * (m : ℤ) - if s0 < m then 4 * (n : ℤ) else 0 := by
    intro m hm
    rw [Finset.sum_congr rfl (fun s hs => hfg1 s (by have := Finset.mem_range.mp hs; omega)),
        sum_range_const_add_point m 2 (-4 * (n : ℤ)) s0]
    split_ifs <;> ring
  have hsum2_prefix : ∀ m ≤ t,
      (∑ s ∈ Finset.range m, (f2 s + g2 s)) = -2 * (m : ℤ) + if s0 < m then 4 * (n : ℤ) else 0 := by
    intro m hm
    rw [Finset.sum_congr rfl (fun s hs => hfg2 s (by have := Finset.mem_range.mp hs; omega)),
        sum_range_const_add_point m (-2) (4 * (n : ℤ)) s0]
    split_ifs <;> ring
  have ha1_sum : a1.sum = 2 * (t : ℤ) - if s0 < t then 4 * (n : ℤ) else 0 := by
    rw [flatMap_pair_sum]; exact hsum1_prefix t le_rfl
  have ha2_sum : a2.sum = -(2 * (t : ℤ) - if s0 < t then 4 * (n : ℤ) else 0) := by
    rw [flatMap_pair_sum, hsum2_prefix t le_rfl]; split_ifs <;> ring
  have hbp := H0RowBase_props n r hn hn4 hr
  unfold H0RowBaseProp at hbp; dsimp only at hbp
  set δ := b12.1 + b12.2
  have hlen : (H0RowList n k r).length = k := by
    rw [hLdef]; simp only [List.length_append, List.length_cons, List.length_nil, ha1_len, ha2_len]; omega
  have hsum : (H0RowList n k r).sum = 0 := by
    rw [hLdef]; simp only [List.sum_append, List.sum_cons, List.sum_nil, ha1_sum, ha2_sum]; linarith [hbp.1]
  have hjump_exact : ∀ s < t,
      -(if s0 < s then 4 * (n : ℤ) else 0) - 4 * (je s : ℤ) =
        if s0 < t then -4 * (n : ℤ) - 4 * (r : ℤ) + 12 + 8 * ((t - s : ℕ) : ℤ)
        else -4 * (je s : ℤ) := by
    intro s hs
    by_cases hs0t : s0 < t
    · rw [if_pos hs0t]
      have hev : r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 := by
        dsimp only [s0] at hs0t; split_ifs at hs0t with hc; exact hc; omega
      have hs0_eq : s0 = t - (r - 2) / 2 := by dsimp only [s0]; exact if_pos hev
      by_cases hlt : s0 < s
      · rw [if_pos hlt]
        have hje_eq : je s = r - 3 - 2 * (t - s) := by
          dsimp only [je]; rw [mod_lt_two_mul (by omega), if_neg (by omega)]; omega
        rw [hje_eq]; omega
      · rw [if_neg hlt]
        have hje_eq : je s = r + n - 3 - 2 * (t - s) := by
          dsimp only [je]; exact Nat.mod_eq_of_lt (by omega)
        rw [hje_eq]; omega
    · rw [if_neg hs0t, if_neg (by omega)]; ring
  refine ⟨hlen, hsum, hje_jo, hjump_exact, ?_⟩
  intro p hp; rw [hLdef]
  by_cases h1 : p < 2 * t
  · rw [if_pos h1]
    by_cases h2 : p % 2 = 0
    · rw [if_pos h2]
      rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
          List.take_append_of_le_length (by simp [ha1_len]; omega),
          List.take_append_of_le_length (by omega), flatMap_pair_take_sum t f1 g1 p h1, if_pos h2,
          hsum1_prefix (p / 2) (by omega)]
      dsimp only [f1]; ring
    · rw [if_neg h2]
      rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
          List.take_append_of_le_length (by simp [ha1_len]; omega),
          List.take_append_of_le_length (by omega), flatMap_pair_take_sum t f1 g1 p h1, if_neg h2,
          ← Finset.sum_range_succ, hsum1_prefix (p / 2 + 1) (by omega)]
  · rw [if_neg h1]
    by_cases h3 : p = 2 * t
    · rw [if_pos h3, h3, List.take_append_of_le_length (by simp [ha1_len, ha2_len]),
          List.take_append_of_le_length (by simp [ha1_len]),
          List.take_append, List.take_of_length_le (by omega), ha1_len, show 2 * t + 1 - 2 * t = 1 by omega]
      simp [ha1_sum, s0]
    · rw [if_neg h3]
      by_cases h4 : p = 2 * t + 1
      · rw [if_pos h4, h4, List.take_append_of_le_length (by simp [ha1_len, ha2_len]),
            List.take_append_of_le_length (by simp [ha1_len]),
            List.take_append, List.take_of_length_le (by omega), ha1_len, show 2 * t + 1 + 1 - 2 * t = 2 by omega]
        simp [ha1_sum, s0, δ]
      · rw [if_neg h4]
        by_cases h5 : p < 4 * t + 2
        · rw [if_pos h5]
          set q' := p - (2 * t + 2)
          by_cases h6 : q' % 2 = 0
          · rw [if_pos h6]
            rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
                List.take_append, List.take_of_length_le (by simp [ha1_len]; omega)]
            have hlen12 : (a1 ++ [b12.1, b12.2]).length = 2 * t + 2 := by simp [ha1_len]
            rw [hlen12, show p + 1 - (2 * t + 2) = q' + 1 by omega,
                List.sum_append, List.sum_append, ha1_sum, flatMap_pair_take_sum t f2 g2 q' (by omega), if_pos h6,
                hsum2_prefix (q' / 2) (by omega)]
            simp only [List.sum_cons, List.sum_nil, add_zero]
            have hsub : ((t - q' / 2 : ℕ) : ℤ) = (t : ℤ) - ((q' / 2 : ℕ) : ℤ) := by omega
            dsimp only [f2, δ]; rw [hsub]; split_ifs <;> ring
          · rw [if_neg h6]
            rw [List.take_append_of_le_length (by simp [ha1_len, ha2_len]; omega),
                List.take_append, List.take_of_length_le (by simp [ha1_len]; omega)]
            have hlen12 : (a1 ++ [b12.1, b12.2]).length = 2 * t + 2 := by simp [ha1_len]
            rw [hlen12, show p + 1 - (2 * t + 2) = q' + 1 by omega,
                List.sum_append, List.sum_append, ha1_sum, flatMap_pair_take_sum t f2 g2 q' (by omega), if_neg h6,
                ← Finset.sum_range_succ, hsum2_prefix (q' / 2 + 1) (by omega)]
            simp only [List.sum_cons, List.sum_nil, add_zero]
            have hsub : ((t - 1 - q' / 2 : ℕ) : ℤ) = (t : ℤ) - ((q' / 2 + 1 : ℕ) : ℤ) := by omega
            rw [hsub]; split_ifs <;> ring
        · rw [if_neg h5]
          by_cases h7 : p = 4 * t + 2
          · rw [if_pos h7, h7, List.take_append, List.take_of_length_le (by simp [ha1_len, ha2_len]; omega)]
            have hlen3 : (a1 ++ [b12.1, b12.2] ++ a2).length = 4 * t + 2 := by simp [ha1_len, ha2_len]; omega
            rw [hlen3, show 4 * t + 2 + 1 - (4 * t + 2) = 1 by omega]
            simp [ha1_sum, ha2_sum]; ring
          · rw [if_neg h7]
            by_cases h8 : p = 4 * t + 3
            · rw [if_pos h8, h8, List.take_append, List.take_of_length_le (by simp [ha1_len, ha2_len]; omega)]
              have hlen3 : (a1 ++ [b12.1, b12.2] ++ a2).length = 4 * t + 2 := by simp [ha1_len, ha2_len]; omega
              rw [hlen3, show 4 * t + 3 + 1 - (4 * t + 2) = 2 by omega]
              simp [ha1_sum, ha2_sum]; ring
            · rw [if_neg h8]
              have hp_last : p + 1 = (a1 ++ [b12.1, b12.2] ++ a2 ++ [b345.1, b345.2.1, b345.2.2]).length := by
                simp [ha1_len, ha2_len]; omega
              rw [hp_last, List.take_length, ← hLdef]; exact hsum

private lemma H0RowList_mid_w_eq (n t s0 q' : ℕ) (ht : 2 ≤ t) (hq' : q' < 2 * t) :
    ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < q' / 2 + 1 then 4 * (n : ℤ) else 0)) =
    (if s0 < t then (if t - 1 - q' / 2 = t then 4 * (n : ℤ) else if s0 < t - (t - 1 - q' / 2) then 0 else 4 * (n : ℤ)) else 0) := by
  have hwt : t - 1 - q' / 2 ≠ t := by omega
  have htw : t - (t - 1 - q' / 2) = q' / 2 + 1 := by omega
  rw [if_neg hwt, htw]; split_ifs <;> omega

private lemma H0RowList_mid_inj_lo (n t s0 p1 p2 : ℕ) (b1 δ f1 f2 S1 S2 : ℤ)
    (_hn : 16 ≤ n) (ht : 2 ≤ t) (htn : 4 * t + 5 < n) (hlt : p1 < p2) (hseq : S1 = S2)
    (hf1 : (p1 < 2 * t ∧ S1 = 2 * (((p1 / 2 + 1 : ℕ) : ℤ)) - if s0 < p1 / 2 + 1 then 4 * (n : ℤ) else 0) ∨
           (p1 = 2 * t ∧ S1 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1))
    (hf2 : (p2 < 2 * t ∧ S2 = 2 * (((p2 / 2 + 1 : ℕ) : ℤ)) - if s0 < p2 / 2 + 1 then 4 * (n : ℤ) else 0) ∨
           (p2 = 2 * t ∧ S2 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1) ∨
           (p2 = 2 * t + 1 ∧ S2 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ) ∨
           (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ S2 = 2 * ((t - 1 - (p2 - (2 * t + 2)) / 2 : ℕ) : ℤ) -
             ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < (p2 - (2 * t + 2)) / 2 + 1 then 4 * (n : ℤ) else 0)) + δ) ∨
           (p2 = 4 * t + 2 ∧ S2 = f1) ∨
           (p2 = 4 * t + 3 ∧ S2 = f2) ∨
           (p2 = 4 * t + 4 ∧ S2 = 0))
    (h1L : ¬ (p1 < 2 * t ∧ p1 % 2 = 0)) (h2L : ¬ (p2 < 2 * t ∧ p2 % 2 = 0))
    (hne_b10 : 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ≠ 0)
    (hne_b1f1 : 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ≠ f1)
    (hne_b1f2 : 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ≠ f2)
    (hu_all : ∀ u : ℕ, 1 ≤ u → u ≤ t →
      let x := 2 * (u : ℤ) - if s0 < u then 4 * (n : ℤ) else 0
      x ≠ 0 ∧ x ≠ 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ∧ x ≠ f1 ∧ x ≠ f2)
    (hw_all : ∀ w : ℕ, w ≤ t →
      let e : ℤ := if s0 < t then (if w = t then 4 * (n : ℤ) else if s0 < t - w then 0 else 4 * (n : ℤ)) else 0
      let y := 2 * (w : ℤ) - e + δ
      y ≠ 0 ∧ y ≠ 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ∧ y ≠ f1 ∧ y ≠ f2 ∧
      (∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) - (if s0 < u then 4 * (n : ℤ) else 0) ≠ y)) :
    False := by
  rcases hf1 with ⟨ha1, hSa⟩ | ⟨ha1, hSa⟩
  · have h1_ge1 : 1 ≤ p1 / 2 + 1 := Nat.succ_pos _
    have h1_let : p1 / 2 + 1 ≤ t := by clear hf2 hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 h1L h2L hseq hSa; omega
    have hu := hu_all (p1 / 2 + 1) h1_ge1 h1_let; dsimp only at hu
    rcases hf2 with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · rw [hSa, hSb] at hseq; clear hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 hu; split_ifs at hseq <;> omega
    · rw [hSa, hSb] at hseq; exact hu.2.1 hseq
    · rw [hSa, hSb] at hseq; have h := (hw_all t le_rfl).2.2.2.2 (p1 / 2 + 1) h1_ge1 h1_let; rw [if_pos rfl] at h; exact h hseq
    · rw [hSa, hSb] at hseq
      have hq' : p2 - (2 * t + 2) < 2 * t := by clear hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 hu h1L h2L hseq hSa hSb; omega
      have h := (hw_all (t - 1 - (p2 - (2 * t + 2)) / 2) (Nat.sub_le_of_le_add (by omega))).2.2.2.2 (p1 / 2 + 1) h1_ge1 h1_let
      rw [← H0RowList_mid_w_eq n t s0 (p2 - (2 * t + 2)) ht hq'] at h; exact h hseq
    · rw [hSa, hSb] at hseq; exact hu.2.2.1 hseq
    · rw [hSa, hSb] at hseq; exact hu.2.2.2 hseq
    · rw [hSa, hSb] at hseq; exact hu.1 hseq
  · rcases hf2 with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · clear hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 h1L h2L hseq hSa hSb; omega
    · clear hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 h1L h2L hseq hSa hSb; omega
    · rw [hSa, hSb] at hseq; have h := (hw_all t le_rfl).2.1; rw [if_pos rfl] at h; exact h hseq.symm
    · rw [hSa, hSb] at hseq
      have hq' : p2 - (2 * t + 2) < 2 * t := by clear hu_all hw_all hne_b10 hne_b1f1 hne_b1f2 h1L h2L hseq hSa hSb; omega
      have h := (hw_all (t - 1 - (p2 - (2 * t + 2)) / 2) (Nat.sub_le_of_le_add (by omega))).2.1
      rw [← H0RowList_mid_w_eq n t s0 (p2 - (2 * t + 2)) ht hq'] at h; exact h hseq.symm
    · rw [hSa, hSb] at hseq; exact hne_b1f1 hseq
    · rw [hSa, hSb] at hseq; exact hne_b1f2 hseq
    · rw [hSa, hSb] at hseq; exact hne_b10 hseq

private lemma H0RowList_mid_inj_hi (n t s0 p1 p2 : ℕ) (b1 δ f1 f2 S1 S2 : ℤ)
    (hn : 16 ≤ n) (ht : 2 ≤ t) (htn : 4 * t + 5 < n) (hlt : p1 < p2) (hseq : S1 = S2)
    (hf1 : (p1 = 2 * t + 1 ∧ S1 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ) ∨
           (2 * t + 2 ≤ p1 ∧ p1 < 4 * t + 2 ∧ S1 = 2 * ((t - 1 - (p1 - (2 * t + 2)) / 2 : ℕ) : ℤ) -
             ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < (p1 - (2 * t + 2)) / 2 + 1 then 4 * (n : ℤ) else 0)) + δ) ∨
           (p1 = 4 * t + 2 ∧ S1 = f1) ∨
           (p1 = 4 * t + 3 ∧ S1 = f2) ∨
           (p1 = 4 * t + 4 ∧ S1 = 0))
    (hf2 : (p2 < 2 * t ∧ S2 = 2 * (((p2 / 2 + 1 : ℕ) : ℤ)) - if s0 < p2 / 2 + 1 then 4 * (n : ℤ) else 0) ∨
           (p2 = 2 * t ∧ S2 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1) ∨
           (p2 = 2 * t + 1 ∧ S2 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ) ∨
           (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ S2 = 2 * ((t - 1 - (p2 - (2 * t + 2)) / 2 : ℕ) : ℤ) -
             ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < (p2 - (2 * t + 2)) / 2 + 1 then 4 * (n : ℤ) else 0)) + δ) ∨
           (p2 = 4 * t + 2 ∧ S2 = f1) ∨
           (p2 = 4 * t + 3 ∧ S2 = f2) ∨
           (p2 = 4 * t + 4 ∧ S2 = 0))
    (h1R : ¬ (2 * t + 2 ≤ p1 ∧ p1 < 4 * t + 2 ∧ (p1 - (2 * t + 2)) % 2 = 0))
    (h2R : ¬ (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 0))
    (hne_f10 : f1 ≠ 0) (hne_f20 : f2 ≠ 0) (hne_f1f2 : f1 ≠ f2)
    (hw_all : ∀ w : ℕ, w ≤ t →
      let e : ℤ := if s0 < t then (if w = t then 4 * (n : ℤ) else if s0 < t - w then 0 else 4 * (n : ℤ)) else 0
      let y := 2 * (w : ℤ) - e + δ
      y ≠ 0 ∧ y ≠ 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ∧ y ≠ f1 ∧ y ≠ f2 ∧
      (∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) - (if s0 < u then 4 * (n : ℤ) else 0) ≠ y)) :
    False := by
  rcases hf1 with ⟨ha1, hSa⟩ | ⟨ha1, ha2, hSa⟩ | ⟨ha1, hSa⟩ | ⟨ha1, hSa⟩ | ⟨ha1, hSa⟩
  · have hw := hw_all t le_rfl; dsimp only at hw; rw [if_pos rfl] at hw
    rcases hf2 with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 h1R h2R hseq hSa hSb; omega
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 h1R h2R hseq hSa hSb; omega
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 h1R h2R hseq hSa hSb; omega
    · rw [hSa, hSb] at hseq; clear hw_all hw hne_f10 hne_f20 hne_f1f2 h1R h2R; split_ifs at hseq <;> omega
    · rw [hSa, hSb] at hseq; exact hw.2.2.1 hseq
    · rw [hSa, hSb] at hseq; exact hw.2.2.2.1 hseq
    · rw [hSa, hSb] at hseq; exact hw.1 hseq
  · have hq' : p1 - (2 * t + 2) < 2 * t := by clear hf2 hw_all hne_f10 hne_f20 hne_f1f2 h1R h2R hseq hSa; omega
    have hw := hw_all (t - 1 - (p1 - (2 * t + 2)) / 2) (Nat.sub_le_of_le_add (by omega)); dsimp only at hw
    rw [← H0RowList_mid_w_eq n t s0 (p1 - (2 * t + 2)) ht hq'] at hw
    rcases hf2 with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 h1R h2R hseq hSa hSb; omega
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 h1R h2R hseq hSa hSb; omega
    · clear hw_all hw hne_f10 hne_f20 hne_f1f2 h1R h2R hseq hSa hSb; omega
    · rw [hSa, hSb] at hseq; clear hw_all hw hne_f10 hne_f20 hne_f1f2; split_ifs at hseq <;> omega
    · rw [hSa, hSb] at hseq; exact hw.2.2.1 hseq
    · rw [hSa, hSb] at hseq; exact hw.2.2.2.1 hseq
    · rw [hSa, hSb] at hseq; exact hw.1 hseq
  · clear hw_all h1R h2R
    rcases hf2 with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hSa, hSb] at hseq; exact hne_f1f2 hseq
    · rw [hSa, hSb] at hseq; exact hne_f10 hseq
  · clear hw_all h1R h2R
    rcases hf2 with ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hb2, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩ | ⟨hb1, hSb⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hSa, hSb] at hseq; exact hne_f20 hseq
  · clear hw_all h1R h2R hseq hne_f10 hne_f20 hne_f1f2
    rcases hf2 with ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨hb1, hb2, _⟩ | ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨hb1, _⟩ <;> omega

private lemma H0RowList_mid_inj (n t s0 p1 p2 : ℕ) (b1 δ f1 f2 S1 S2 : ℤ)
    (hn : 16 ≤ n) (ht : 2 ≤ t) (htn : 4 * t + 5 < n) (hlt : p1 < p2) (hseq : S1 = S2)
    (hf1 : (p1 < 2 * t ∧ S1 = 2 * (((p1 / 2 + 1 : ℕ) : ℤ)) - if s0 < p1 / 2 + 1 then 4 * (n : ℤ) else 0) ∨
           (p1 = 2 * t ∧ S1 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1) ∨
           (p1 = 2 * t + 1 ∧ S1 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ) ∨
           (2 * t + 2 ≤ p1 ∧ p1 < 4 * t + 2 ∧ S1 = 2 * ((t - 1 - (p1 - (2 * t + 2)) / 2 : ℕ) : ℤ) -
             ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < (p1 - (2 * t + 2)) / 2 + 1 then 4 * (n : ℤ) else 0)) + δ) ∨
           (p1 = 4 * t + 2 ∧ S1 = f1) ∨
           (p1 = 4 * t + 3 ∧ S1 = f2) ∨
           (p1 = 4 * t + 4 ∧ S1 = 0))
    (hf2 : (p2 < 2 * t ∧ S2 = 2 * (((p2 / 2 + 1 : ℕ) : ℤ)) - if s0 < p2 / 2 + 1 then 4 * (n : ℤ) else 0) ∨
           (p2 = 2 * t ∧ S2 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1) ∨
           (p2 = 2 * t + 1 ∧ S2 = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ) ∨
           (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ S2 = 2 * ((t - 1 - (p2 - (2 * t + 2)) / 2 : ℕ) : ℤ) -
             ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < (p2 - (2 * t + 2)) / 2 + 1 then 4 * (n : ℤ) else 0)) + δ) ∨
           (p2 = 4 * t + 2 ∧ S2 = f1) ∨
           (p2 = 4 * t + 3 ∧ S2 = f2) ∨
           (p2 = 4 * t + 4 ∧ S2 = 0))
    (h1L : ¬ (p1 < 2 * t ∧ p1 % 2 = 0)) (h2L : ¬ (p2 < 2 * t ∧ p2 % 2 = 0))
    (h1R : ¬ (2 * t + 2 ≤ p1 ∧ p1 < 4 * t + 2 ∧ (p1 - (2 * t + 2)) % 2 = 0))
    (h2R : ¬ (2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 0))
    (hne_b10 : 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ≠ 0)
    (hne_f10 : f1 ≠ 0) (hne_f20 : f2 ≠ 0)
    (hne_b1f1 : 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ≠ f1)
    (hne_b1f2 : 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ≠ f2)
    (hne_f1f2 : f1 ≠ f2)
    (hu_all : ∀ u : ℕ, 1 ≤ u → u ≤ t →
      let x := 2 * (u : ℤ) - if s0 < u then 4 * (n : ℤ) else 0
      x ≠ 0 ∧ x ≠ 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ∧ x ≠ f1 ∧ x ≠ f2)
    (hw_all : ∀ w : ℕ, w ≤ t →
      let e : ℤ := if s0 < t then (if w = t then 4 * (n : ℤ) else if s0 < t - w then 0 else 4 * (n : ℤ)) else 0
      let y := 2 * (w : ℤ) - e + δ
      y ≠ 0 ∧ y ≠ 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b1 ∧ y ≠ f1 ∧ y ≠ f2 ∧
      (∀ u : ℕ, 1 ≤ u → u ≤ t → 2 * (u : ℤ) - (if s0 < u then 4 * (n : ℤ) else 0) ≠ y)) :
    False := by
  rcases hf1 with h | h | h
  · exact H0RowList_mid_inj_lo n t s0 p1 p2 b1 δ f1 f2 S1 S2 hn ht htn hlt hseq (Or.inl h) hf2 h1L h2L hne_b10 hne_b1f1 hne_b1f2 hu_all hw_all
  · exact H0RowList_mid_inj_lo n t s0 p1 p2 b1 δ f1 f2 S1 S2 hn ht htn hlt hseq (Or.inr h) hf2 h1L h2L hne_b10 hne_b1f1 hne_b1f2 hu_all hw_all
  · exact H0RowList_mid_inj_hi n t s0 p1 p2 b1 δ f1 f2 S1 S2 hn ht htn hlt hseq h hf2 h1R h2R hne_f10 hne_f20 hne_f1f2 hw_all

private lemma H0RowList_hmid_bnd_lo (n k r : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    let t := (k - 5) / 4
    let s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
    let lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
    let ub := 2 - (if s0 = t - 1 then 4 * (n : ℤ) else 0) + ((H0RowBase2 n r).1 + (H0RowBase2 n r).2) + 5 * (n : ℤ) + 3 + 4 * (((r + n - 5) % n : ℕ) : ℤ)
    ∀ p ≤ 2 * t + 1, ¬ (p < 2 * t ∧ p % 2 = 0) →
      let S := ((H0RowList n k r).take (p + 1)).sum;
      -10 * (n : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) < S ∧
      S < 8 * (n : ℤ) ∧ (r ≠ n / 2 ∨ p ≠ 4 * t + 2 → lb < S) ∧ S < ub ∧ (r = n - 1 → 0 ≤ S) := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 2 ≤ h - 2 := by omega
  set s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
  set lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
  have hbp := H0RowBase_props n r hn hn4 hr
  unfold H0RowBaseProp at hbp; dsimp only at hbp
  have hbp_t := hbp.2.2.2.2.2.2.2 t (by omega) (by omega)
  obtain ⟨_, _, _, _, hps⟩ := H0RowList_hps n k r hn4 hk4 hk13 hkn hr
  dsimp only at hps
  have hmod : ((r + n - 5) % n : ℕ) < n := Nat.mod_lt _ (by omega)
  have hdelta_bnd : -7 * (n : ℤ) + 4 ≤ (H0RowBase2 n r).1 + (H0RowBase2 n r).2 ∧
      (H0RowBase2 n r).1 + (H0RowBase2 n r).2 ≤ 7 * (n : ℤ) - 5 := by
    have hc : r = 1 ∨ (2 ≤ r ∧ r ≤ h - 1) ∨ r = h ∨ (h + 1 ≤ r ∧ r ≤ n - 2) ∨ r = n - 1 ∨ r = n := by omega
    rcases hc with hr1 | hr2 | hr3 | hr4 | hr5 | hr6
    · have := (hbp.2.2.2.2.1 hr1).1; omega
    · have := hbp.2.1 hr2; omega
    · have := (hbp.2.2.2.2.2.1 hr3).1; omega
    · have := hbp.2.2.1 hr4; omega
    · have := (hbp.2.2.2.1 hr5).1; omega
    · have := (hbp.2.2.2.2.2.2.1 hr6).1; omega
  dsimp only
  intro p hp hna1
  have hsp := hps p (by omega)
  have hu_all := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlb_gt : -10 * (n : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) < lb := by dsimp only [lb]; split_ifs <;> omega
  dsimp only [lb, s0, t] at hlb_gt
  have hrn1_s0 : r = n - 1 → ¬ (s0 < t) := fun hr' => by dsimp only [s0]; rw [if_neg (by omega)]; omega
  by_cases h1 : p < 2 * t
  · rw [if_pos h1] at hsp
    by_cases h2 : p % 2 = 0
    · exact absurd ⟨h1, h2⟩ hna1
    · rw [if_neg h2] at hsp; rw [hsp]; have hu := hu_all (p / 2 + 1) (by omega) (by omega)
      refine ⟨by linarith [hlb_gt, hu.2.2.2.2.1], by clear hbp hbp_t hps hu_all hu; split_ifs <;> omega,
        fun _ => hu.2.2.2.2.1, hu.2.2.2.2.2,
        fun hr' => by have hs0 := hrn1_s0 hr'; rw [if_neg (by dsimp only [s0, t] at hs0 ⊢; omega)]; omega⟩
  · rw [if_neg h1] at hsp
    by_cases h3 : p = 2 * t
    · rw [if_pos h3] at hsp; rw [hsp]
      refine ⟨by linarith [hlb_gt, hbp_t.1], by
        have hc : r = 1 ∨ (2 ≤ r ∧ r ≤ h - 1) ∨ r = h ∨ (h + 1 ≤ r ∧ r ≤ n - 2) ∨ r = n - 1 ∨ r = n := by omega
        rcases hc with hr1 | hr2 | hr3 | hr4 | hr5 | hr6
        · have := (hbp.2.2.2.2.1 hr1).2.1; split_ifs <;> omega
        · dsimp only [H0RowBase2, H0Base]; rw [mod_diag_col hr.1 hr.2 (by omega)]
          rw [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega),
              if_neg (show ¬ (h = n - 2) by omega), if_neg (show ¬ (h = h - 1) by omega), if_pos rfl]
          simp only [Option.getD_some]; split_ifs <;> omega
        · have := (hbp.2.2.2.2.2.1 hr3).2.1; split_ifs <;> omega
        · dsimp only [H0RowBase2, H0Base]; rw [mod_diag_col hr.1 hr.2 (by omega)]
          rw [if_neg (show ¬ (h = 0) by omega), if_neg (show ¬ (h = n - 1) by omega),
              if_neg (show ¬ (h = n - 2) by omega), if_neg (show ¬ (h = h - 1) by omega), if_pos rfl]
          simp only [Option.getD_some]; split_ifs <;> omega
        · have := (hbp.2.2.2.1 hr5).2.1; split_ifs <;> omega
        · have := (hbp.2.2.2.2.2.2.1 hr6).2.1; split_ifs <;> omega,
        fun _ => hbp_t.1, hbp_t.2.2.2.2.2.1,
        fun hr' => by have := (hbp.2.2.2.1 hr').2.1; have hs0 := hrn1_s0 hr'; rw [if_neg (by dsimp only [s0, t] at hs0 ⊢; exact hs0)]; omega⟩
    · have h4 : p = 2 * t + 1 := by omega
      rw [if_neg h3, if_pos h4] at hsp; rw [hsp]
      refine ⟨by linarith [hlb_gt, hbp_t.2.1], by clear hbp hbp_t hps hu_all; split_ifs <;> omega,
        fun _ => hbp_t.2.1, hbp_t.2.2.2.2.2.2.1,
        fun hr' => by have := (hbp.2.2.2.1 hr').1; have hs0 := hrn1_s0 hr'; rw [if_neg (by dsimp only [s0, t] at hs0 ⊢; exact hs0)]; omega⟩

private lemma H0RowList_hmid_bnd_hi (n k r : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    let t := (k - 5) / 4
    let s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
    let lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
    let ub := 2 - (if s0 = t - 1 then 4 * (n : ℤ) else 0) + ((H0RowBase2 n r).1 + (H0RowBase2 n r).2) + 5 * (n : ℤ) + 3 + 4 * (((r + n - 5) % n : ℕ) : ℤ)
    ∀ p < k, 2 * t + 2 ≤ p → ¬ (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0) →
      let S := ((H0RowList n k r).take (p + 1)).sum;
      -10 * (n : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) < S ∧
      S < 8 * (n : ℤ) ∧ (r ≠ n / 2 ∨ p ≠ 4 * t + 2 → lb < S) ∧ S < ub ∧ (r = n - 1 → 0 ≤ S) := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 2 ≤ h - 2 := by omega
  set s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
  set lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
  have hbp := H0RowBase_props n r hn hn4 hr
  unfold H0RowBaseProp at hbp; dsimp only at hbp
  have hbp_t := hbp.2.2.2.2.2.2.2 t (by omega) (by omega)
  obtain ⟨_, _, _, _, hps⟩ := H0RowList_hps n k r hn4 hk4 hk13 hkn hr
  dsimp only at hps
  have hmod : ((r + n - 5) % n : ℕ) < n := Nat.mod_lt _ (by omega)
  have hdelta_bnd : -7 * (n : ℤ) + 4 ≤ (H0RowBase2 n r).1 + (H0RowBase2 n r).2 ∧
      (H0RowBase2 n r).1 + (H0RowBase2 n r).2 ≤ 7 * (n : ℤ) - 5 := by
    have hc : r = 1 ∨ (2 ≤ r ∧ r ≤ h - 1) ∨ r = h ∨ (h + 1 ≤ r ∧ r ≤ n - 2) ∨ r = n - 1 ∨ r = n := by omega
    rcases hc with hr1 | hr2 | hr3 | hr4 | hr5 | hr6
    · have := (hbp.2.2.2.2.1 hr1).1; omega
    · have := hbp.2.1 hr2; omega
    · have := (hbp.2.2.2.2.2.1 hr3).1; omega
    · have := hbp.2.2.1 hr4; omega
    · have := (hbp.2.2.2.1 hr5).1; omega
    · have := (hbp.2.2.2.2.2.2.1 hr6).1; omega
  dsimp only
  intro p hp hpge hna2
  have hsp := hps p hp
  rw [if_neg (show ¬ (p < 2 * t) by omega), if_neg (show ¬ (p = 2 * t) by omega),
      if_neg (show ¬ (p = 2 * t + 1) by omega)] at hsp
  have hw_all := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlb_gt : -10 * (n : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) < lb := by dsimp only [lb]; split_ifs <;> omega
  have hlb_neg : lb < 0 := by dsimp only [lb]; split_ifs <;> omega
  dsimp only [lb, s0, t] at hlb_gt hlb_neg
  have hrn1_s0 : r = n - 1 → ¬ (s0 < t) := fun hr' => by dsimp only [s0]; rw [if_neg (by omega)]; omega
  by_cases h5 : p < 4 * t + 2
  · rw [if_pos h5] at hsp
    by_cases h6 : (p - (2 * t + 2)) % 2 = 0
    · exact absurd ⟨hpge, h5, h6⟩ hna2
    · rw [if_neg h6] at hsp; rw [hsp]
      set w := t - 1 - (p - (2 * t + 2)) / 2
      have hw := hw_all w (by omega)
      have he_eq := H0RowList_mid_w_eq n t s0 (p - (2 * t + 2)) hkt.2.1 (by omega)
      dsimp only [s0, t] at he_eq
      dsimp only [w] at hw
      rw [he_eq]
      refine ⟨by linarith [hlb_gt, hw.2.2.2.2.1], by clear hbp hbp_t hps hw_all hw he_eq; split_ifs <;> omega,
        fun _ => hw.2.2.2.2.1, hw.2.2.2.2.2.1,
        fun hr' => by have := (hbp.2.2.2.1 hr').1; have hs0 := hrn1_s0 hr'; rw [if_neg (by dsimp only [s0, t] at hs0 ⊢; exact hs0)]; omega⟩
  · rw [if_neg h5] at hsp
    by_cases h7 : p = 4 * t + 2
    · rw [if_pos h7] at hsp; rw [hsp]
      refine ⟨?_, ?_, fun h' => by rcases h' with h' | h'; exact hbp_t.2.2.2.2.1 h'; exact absurd h7 h',
        hbp_t.2.2.2.2.2.2.2.2.1, fun hr' => by have := (hbp.2.2.2.1 hr').2.2.1; omega⟩
      · by_cases hrh : r = h
        · have := (hbp.2.2.2.2.2.1 hrh).2.2.1; clear hbp hbp_t hps hw_all; split_ifs <;> omega
        · linarith [hlb_gt, hbp_t.2.2.2.2.1 hrh]
      · by_cases hrn1 : r = n - 1
        · have := (hbp.2.2.2.1 hrn1).2.2.1; omega
        · have hc : r = 1 ∨ (2 ≤ r ∧ r ≤ h - 1) ∨ r = h ∨ (h + 1 ≤ r ∧ r ≤ n - 2) ∨ r = n := by omega
          rcases hc with hr1 | hr2 | hr3 | hr4 | hr6
          · have := (hbp.2.2.2.2.1 hr1).2.2.1; omega
          · have := hbp.2.1 hr2; dsimp only [H0RowBase3, H0Base]; rw [mod_diag_zero, if_pos rfl]; simp only [Option.getD_some]; split_ifs <;> omega
          · have := (hbp.2.2.2.2.2.1 hr3).2.2.1; omega
          · have := hbp.2.2.1 hr4; dsimp only [H0RowBase3, H0Base]; rw [mod_diag_zero, if_pos rfl]; simp only [Option.getD_some]; split_ifs <;> omega
          · have := (hbp.2.2.2.2.2.2.1 hr6).2.2.1; omega
    · rw [if_neg h7] at hsp
      by_cases h8 : p = 4 * t + 3
      · rw [if_pos h8] at hsp; rw [hsp]
        refine ⟨by linarith [hlb_gt, hbp_t.2.2.2.1], ?_, fun _ => hbp_t.2.2.2.1, hbp_t.2.2.2.2.2.2.2.2.2.1,
          fun hr' => by have := (hbp.2.2.2.1 hr').2.2.2; omega⟩
        · have hsm : (H0RowBase2 n r).1 + (H0RowBase2 n r).2 + (H0RowBase3 n r).1 + (H0RowBase3 n r).2.1 = -(H0RowBase3 n r).2.2 := by
            have := hbp.1; omega
          rw [hsm]; dsimp only [H0RowBase3, H0Base]
          rw [mod_diag_pred2 hr.1 hr.2 (by omega),
              if_neg (show ¬ (n - 2 = 0) by omega), if_neg (show ¬ (n - 2 = n - 1) by omega), if_pos rfl]
          simp only [Option.getD_some]; split_ifs <;> omega
      · rw [if_neg h8] at hsp; rw [hsp]
        refine ⟨by clear hbp hbp_t hps hw_all; split_ifs <;> omega, by omega, fun _ => hlb_neg, hbp_t.2.2.2.2.2.2.2.2.2.2.1, fun _ => le_rfl⟩

private lemma H0RowList_hmid_bnd (n k r : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    let t := (k - 5) / 4
    let s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
    let lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
    let ub := 2 - (if s0 = t - 1 then 4 * (n : ℤ) else 0) + ((H0RowBase2 n r).1 + (H0RowBase2 n r).2) + 5 * (n : ℤ) + 3 + 4 * (((r + n - 5) % n : ℕ) : ℤ)
    ∀ p < k, ¬ (p < 2 * t ∧ p % 2 = 0) → ¬ (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0) →
      let S := ((H0RowList n k r).take (p + 1)).sum;
      -10 * (n : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) < S ∧
      S < 8 * (n : ℤ) ∧ (r ≠ n / 2 ∨ p ≠ 4 * t + 2 → lb < S) ∧ S < ub ∧ (r = n - 1 → 0 ≤ S) := by
  dsimp only; intro p hp hna1 hna2
  by_cases hle : p ≤ 2 * ((k - 5) / 4) + 1
  · exact H0RowList_hmid_bnd_lo n k r hn4 hk4 hk13 hkn hr p hle hna1
  · exact H0RowList_hmid_bnd_hi n k r hn4 hk4 hk13 hkn hr p hp (by omega) hna2

private lemma H0RowList_ev_props (n k r : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    let t := (k - 5) / 4
    let je : ℕ → ℕ := fun s => (r + n - 3 - 2 * (t - s)) % n
    let s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
    let δ : ℤ := (H0RowBase2 n r).1 + (H0RowBase2 n r).2
    let M : ℕ := 2 * n * k + 1
    let lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
    let ub := 2 - (if s0 = t - 1 then 4 * (n : ℤ) else 0) + δ + 5 * (n : ℤ) + 3 + 4 * (((r + n - 5) % n : ℕ) : ℤ)
    (∀ s1 s2 : ℕ, s1 < s2 → s2 < t →
      (2 * (s1 : ℤ) - (if s0 < s1 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) - 4 - 4 * (je s1 : ℤ)) <
      (2 * (s2 : ℤ) - (if s0 < s2 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) - 4 - 4 * (je s2 : ℤ))) ∧
    (∀ s1 s2 : ℕ, s1 < s2 → s2 < t →
      (2 * ((t - s2 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s2 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) + 3 + 4 * (je s2 : ℤ)) <
      (2 * ((t - s1 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s1 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) + 3 + 4 * (je s1 : ℤ))) ∧
    (2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) -
      (n : ℤ) - 4 * (n : ℤ) * ((t - (t - 1) : ℕ) : ℤ) - 4 - 4 * (je (t - 1) : ℤ) = lb) ∧
    (∀ s < t,
      -(M : ℤ) < 2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ∧
      2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ≤ lb ∧
      lb < 0) ∧
    (∀ s < t,
      0 < ub ∧
      ub ≤ 2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) ∧
      2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) < (M : ℤ)) := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 2 ≤ h - 2 := by omega
  set je : ℕ → ℕ := fun s => (r + n - 3 - 2 * (t - s)) % n
  set b12 := H0RowBase2 n r
  set s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
  have hbp := H0RowBase_props n r hn hn4 hr
  unfold H0RowBaseProp at hbp; dsimp only at hbp
  have hbp_t := hbp.2.2.2.2.2.2.2 t (by omega) (by omega)
  set δ := b12.1 + b12.2
  obtain ⟨_, _, _, hjump_exact, _⟩ := H0RowList_hps n k r hn4 hk4 hk13 hkn hr
  dsimp only at hjump_exact
  set M : ℕ := 2 * n * k + 1
  have hM : (M : ℤ) = 8 * (n : ℤ) * (t : ℤ) + 10 * (n : ℤ) + 1 := by
    dsimp only [M]; rw [hkt.1]; push_cast; ring
  have ha1_mono : ∀ s1 s2 : ℕ, s1 < s2 → s2 < t →
      (2 * (s1 : ℤ) - (if s0 < s1 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) - 4 - 4 * (je s1 : ℤ)) <
      (2 * (s2 : ℤ) - (if s0 < s2 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) - 4 - 4 * (je s2 : ℤ)) := by
    intro s1 s2 hs12 hs2t
    have hsub1 : ((t - s1 : ℕ) : ℤ) = (t : ℤ) - (s1 : ℤ) := by omega
    have hsub2 : ((t - s2 : ℕ) : ℤ) = (t : ℤ) - (s2 : ℤ) := by omega
    rw [hsub1, hsub2]
    have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
    have hs12z : (s1 : ℤ) < (s2 : ℤ) := by omega
    by_cases hs0t : s0 < t
    · have hj1 := hjump_exact s1 (by omega); have hj2 := hjump_exact s2 hs2t
      rw [if_pos hs0t, hsub1] at hj1; rw [if_pos hs0t, hsub2] at hj2
      nlinarith only [hj1, hj2, hsub1, hsub2, hs12z, hnz]
    · rw [if_neg (by omega), if_neg (by omega)]
      have hje1 : je s1 = if 2 * (t - s1) + 3 ≤ r then r - 3 - 2 * (t - s1) else r + n - 3 - 2 * (t - s1) := by
        dsimp only [je]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
      have hje2 : je s2 = if 2 * (t - s2) + 3 ≤ r then r - 3 - 2 * (t - s2) else r + n - 3 - 2 * (t - s2) := by
        dsimp only [je]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
      have hje_diff : (je s2 : ℤ) - (je s1 : ℤ) ≤ 2 * ((s2 : ℤ) - (s1 : ℤ)) := by
        rw [hje1, hje2]; split_ifs <;> omega
      nlinarith only [hje_diff, hsub1, hsub2, hs12z, hnz]
  have ha2_mono : ∀ s1 s2 : ℕ, s1 < s2 → s2 < t →
      (2 * ((t - s2 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s2 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) + 3 + 4 * (je s2 : ℤ)) <
      (2 * ((t - s1 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s1 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) + 3 + 4 * (je s1 : ℤ)) := by
    intro s1 s2 hs12 hs2t
    have hsub1 : ((t - s1 : ℕ) : ℤ) = (t : ℤ) - (s1 : ℤ) := by omega
    have hsub2 : ((t - s2 : ℕ) : ℤ) = (t : ℤ) - (s2 : ℤ) := by omega
    rw [hsub1, hsub2]
    have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
    have hs12z : (s1 : ℤ) < (s2 : ℤ) := by omega
    by_cases hs0t : s0 < t
    · have hj1 := hjump_exact s1 (by omega); have hj2 := hjump_exact s2 hs2t
      rw [if_pos hs0t, hsub1] at hj1; rw [if_pos hs0t, hsub2] at hj2
      nlinarith only [hj1, hj2, hsub1, hsub2, hs12z, hnz]
    · rw [if_neg hs0t, if_neg (by omega), if_neg (by omega)]
      have hje1 : je s1 = if 2 * (t - s1) + 3 ≤ r then r - 3 - 2 * (t - s1) else r + n - 3 - 2 * (t - s1) := by
        dsimp only [je]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
      have hje2 : je s2 = if 2 * (t - s2) + 3 ≤ r then r - 3 - 2 * (t - s2) else r + n - 3 - 2 * (t - s2) := by
        dsimp only [je]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
      have hje_diff : (je s2 : ℤ) - (je s1 : ℤ) ≤ 2 * ((s2 : ℤ) - (s1 : ℤ)) := by
        rw [hje1, hje2]; split_ifs <;> omega
      nlinarith only [hje_diff, hsub1, hsub2, hs12z, hnz]
  set lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
  set ub := 2 - (if s0 = t - 1 then 4 * (n : ℤ) else 0) + δ + 5 * (n : ℤ) + 3 + 4 * (((r + n - 5) % n : ℕ) : ℤ)
  have ha1_t1 : 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) -
      (n : ℤ) - 4 * (n : ℤ) * ((t - (t - 1) : ℕ) : ℤ) - 4 - 4 * (je (t - 1) : ℤ) = lb := by
    have h1 : t - (t - 1) = 1 := by omega
    have h2 : je (t - 1) = (r + n - 5) % n := by dsimp only [je]; rw [h1]; congr 1
    rw [h1, h2]; dsimp only [lb]; push_cast; ring
  have ha2_t1 : 2 * ((t - (t - 1) : ℕ) : ℤ) -
      ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < t - 1 then 4 * (n : ℤ) else 0)) + δ +
      (n : ℤ) + 4 * (n : ℤ) * ((t - (t - 1) : ℕ) : ℤ) + 3 + 4 * (je (t - 1) : ℤ) = ub := by
    have h1 : t - (t - 1) = 1 := by omega
    have h2 : je (t - 1) = (r + n - 5) % n := by dsimp only [je]; rw [h1]; congr 1
    have h3 : (if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) =
        if s0 = t - 1 then 4 * (n : ℤ) else 0 := by split_ifs <;> omega
    rw [h1, h2, h3]; dsimp only [ub]; push_cast; ring
  have hdelta_bnd : -7 * (n : ℤ) + 4 ≤ δ ∧ δ ≤ 7 * (n : ℤ) - 5 := by
    have hc : r = 1 ∨ (2 ≤ r ∧ r ≤ h - 1) ∨ r = h ∨ (h + 1 ≤ r ∧ r ≤ n - 2) ∨ r = n - 1 ∨ r = n := by omega
    rcases hc with hr1 | hr2 | hr3 | hr4 | hr5 | hr6
    · have := (hbp.2.2.2.2.1 hr1).1; omega
    · have := hbp.2.1 hr2; omega
    · have := (hbp.2.2.2.2.2.1 hr3).1; omega
    · have := hbp.2.2.1 hr4; omega
    · have := (hbp.2.2.2.1 hr5).1; omega
    · have := (hbp.2.2.2.2.2.2.1 hr6).1; omega
  have ha1_neg : ∀ s < t,
      -(M : ℤ) < 2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ∧
      2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ≤ lb ∧
      lb < 0 := by
    intro s hs
    have hlb_neg : lb < 0 := by dsimp only [lb]; split_ifs <;> omega
    have hle_lb : 2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ≤ lb := by
      rw [← ha1_t1]
      by_cases heq : s = t - 1
      · rw [heq]
      · exact le_of_lt (ha1_mono s (t - 1) (by omega) (by omega))
    have hge_0 : (-(n : ℤ) - 4 * (n : ℤ) * (t : ℤ) - 4 - 4 * (je 0 : ℤ)) ≤
        2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) := by
      have h0 : 2 * ((0 : ℕ) : ℤ) - (if s0 < 0 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - 0 : ℕ) : ℤ) - 4 - 4 * (je 0 : ℤ) =
          -(n : ℤ) - 4 * (n : ℤ) * (t : ℤ) - 4 - 4 * (je 0 : ℤ) := by simp
      rw [← h0]
      by_cases hs0 : s = 0
      · rw [hs0]
      · exact le_of_lt (ha1_mono 0 s (by omega) hs)
    have hje0 : (je 0 : ℤ) < (n : ℤ) := by dsimp only [je]; exact Nat.cast_lt.mpr (Nat.mod_lt _ (by omega))
    have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
    have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
    exact ⟨by nlinarith only [hge_0, hM, hje0, hnz, htz], hle_lb, hlb_neg⟩
  have ha2_pos : ∀ s < t,
      0 < ub ∧
      ub ≤ 2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) ∧
      2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) < (M : ℤ) := by
    intro s hs
    have hge_ub : ub ≤ 2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) := by
      rw [← ha2_t1]
      by_cases heq : s = t - 1
      · rw [heq]
      · exact le_of_lt (ha2_mono s (t - 1) (by omega) (by omega))
    have hle_0 : 2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) ≤
        2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ + (n : ℤ) + 4 * (n : ℤ) * (t : ℤ) + 3 + 4 * (je 0 : ℤ) := by
      have h0 : 2 * ((t - 0 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < 0 then 4 * (n : ℤ) else 0)) + δ +
          (n : ℤ) + 4 * (n : ℤ) * ((t - 0 : ℕ) : ℤ) + 3 + 4 * (je 0 : ℤ) =
          2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ + (n : ℤ) + 4 * (n : ℤ) * (t : ℤ) + 3 + 4 * (je 0 : ℤ) := by simp
      rw [← h0]
      by_cases hs0 : s = 0
      · rw [hs0]
      · exact le_of_lt (ha2_mono 0 s (by omega) hs)
    have hje0 : (je 0 : ℤ) < (n : ℤ) := by dsimp only [je]; exact Nat.cast_lt.mpr (Nat.mod_lt _ (by omega))
    have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
    have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
    have htnz : 4 * (t : ℤ) + 5 < (n : ℤ) := by omega
    have h4n_le : (0 : ℤ) ≤ if s0 < t then 4 * (n : ℤ) else 0 := by split_ifs <;> omega
    exact ⟨hbp_t.2.2.2.2.2.2.2.2.2.2.1, hge_ub, by nlinarith only [hle_0, h4n_le, hM, hdelta_bnd.2, hje0, hnz, htz, htnz]⟩
  exact ⟨ha1_mono, ha2_mono, ha1_t1, ha1_neg, ha2_pos⟩

private lemma H0RowList_ev_disjoint (n k r : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    let t := (k - 5) / 4
    let je : ℕ → ℕ := fun s => (r + n - 3 - 2 * (t - s)) % n
    let s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
    let δ : ℤ := (H0RowBase2 n r).1 + (H0RowBase2 n r).2
    let M : ℕ := 2 * n * k + 1
    (∀ s1 s2 : ℕ, s1 < t → s2 < t →
      repMod M (2 * (s1 : ℤ) - (if s0 < s1 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) - 4 - 4 * (je s1 : ℤ)) ≠
      repMod M (2 * ((t - s2 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s2 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) + 3 + 4 * (je s2 : ℤ))) ∧
    (∀ s p : ℕ, s < t → p < k →
      ¬ (p < 2 * t ∧ p % 2 = 0) → ¬ (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0) →
      repMod M (2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ)) ≠
      repMod M ((H0RowList n k r).take (p + 1)).sum) ∧
    (∀ s p : ℕ, s < t → p < k →
      ¬ (p < 2 * t ∧ p % 2 = 0) → ¬ (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0) →
      repMod M (2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ)) ≠
      repMod M ((H0RowList n k r).take (p + 1)).sum) := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set q := n / 4
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 2 ≤ h - 2 := by omega
  set je : ℕ → ℕ := fun s => (r + n - 3 - 2 * (t - s)) % n
  set b12 := H0RowBase2 n r
  set s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
  set δ := b12.1 + b12.2
  set M : ℕ := 2 * n * k + 1
  set lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
  set ub := 2 - (if s0 = t - 1 then 4 * (n : ℤ) else 0) + δ + 5 * (n : ℤ) + 3 + 4 * (((r + n - 5) % n : ℕ) : ℤ)
  have hM : (M : ℤ) = 8 * (n : ℤ) * (t : ℤ) + 10 * (n : ℤ) + 1 := by
    dsimp only [M]; rw [hkt.1]; push_cast; ring
  have hbp := H0RowBase_props n r hn hn4 hr
  unfold H0RowBaseProp at hbp; dsimp only at hbp
  obtain ⟨_, _, _, _, hps⟩ := H0RowList_hps n k r hn4 hk4 hk13 hkn hr
  dsimp only at hps
  have hev := H0RowList_ev_props n k r hn4 hk4 hk13 hkn hr
  have ha1_mono : ∀ s1 s2 : ℕ, s1 < s2 → s2 < t →
      (2 * (s1 : ℤ) - (if s0 < s1 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) - 4 - 4 * (je s1 : ℤ)) <
      (2 * (s2 : ℤ) - (if s0 < s2 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) - 4 - 4 * (je s2 : ℤ)) := hev.1
  have ha2_mono : ∀ s1 s2 : ℕ, s1 < s2 → s2 < t →
      (2 * ((t - s2 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s2 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) + 3 + 4 * (je s2 : ℤ)) <
      (2 * ((t - s1 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s1 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) + 3 + 4 * (je s1 : ℤ)) := hev.2.1
  have ha1_t1 : 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) -
      (n : ℤ) - 4 * (n : ℤ) * ((t - (t - 1) : ℕ) : ℤ) - 4 - 4 * (je (t - 1) : ℤ) = lb := hev.2.2.1
  have ha1_neg : ∀ s < t,
      -(M : ℤ) < 2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ∧
      2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ≤ lb ∧
      lb < 0 := hev.2.2.2.1
  have ha2_pos : ∀ s < t,
      0 < ub ∧
      ub ≤ 2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) ∧
      2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) < (M : ℤ) := hev.2.2.2.2
  have hmid_bnd := H0RowList_hmid_bnd n k r hn4 hk4 hk13 hkn hr
  dsimp only at hmid_bnd
  have hrm_pos : ∀ x : ℤ, 0 ≤ x → repMod M x = x := fun x hx => by unfold repMod; exact if_pos hx
  have hrm_neg : ∀ x : ℤ, ¬ (0 ≤ x) → repMod M x = x + (M : ℤ) := fun x hx => by unfold repMod; exact if_neg hx
  refine ⟨?_, ?_, ?_⟩
  · intro s1 s2 hs1 hs2 heq
    have h1 := ha1_neg s1 hs1; have h2 := ha2_pos s2 hs2
    rw [hrm_neg _ (by linarith), hrm_pos _ (by linarith)] at heq
    have hodd : δ % 2 = 1 → False := by
      intro hdo
      obtain ⟨k1, hk1⟩ : ∃ k : ℤ, 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) = 2 * k := ⟨2 * (n : ℤ) * ((t - s1 : ℕ) : ℤ), by ring⟩
      obtain ⟨k2, hk2⟩ : ∃ k : ℤ, 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) = 2 * k := ⟨2 * (n : ℤ) * ((t - s2 : ℕ) : ℤ), by ring⟩
      obtain ⟨k3, hk3⟩ : ∃ k : ℤ, 8 * (n : ℤ) * (t : ℤ) = 2 * k := ⟨4 * (n : ℤ) * (t : ℤ), by ring⟩
      rw [hM, hk1, hk2, hk3] at heq
      clear h1 h2 ha1_mono ha2_mono ha1_t1 ha1_neg ha2_pos hmid_bnd hps hbp hM hev
      split_ifs at heq <;> omega
    have hsep : δ ≤ -5 * (n : ℤ) + 2 → ¬ (s0 < t) → False := by
      intro hd hs0nt
      rw [if_neg hs0nt, if_neg (by omega), if_neg (by omega)] at heq
      have hj1 : (je s1 : ℤ) < (n : ℤ) := by dsimp only [je]; exact Nat.cast_lt.mpr (Nat.mod_lt _ (by omega))
      have hj2 : (je s2 : ℤ) < (n : ℤ) := by dsimp only [je]; exact Nat.cast_lt.mpr (Nat.mod_lt _ (by omega))
      have hts1 : ((t - s1 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hts2 : ((t - s2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hs1_0 : (0 : ℤ) ≤ (s1 : ℤ) := by omega
      have hts2_1 : (1 : ℤ) ≤ ((t - s2 : ℕ) : ℤ) := by omega
      have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
      have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
      have htnz : 4 * (t : ℤ) + 5 < (n : ℤ) := by omega
      nlinarith only [heq, hd, hM, hj1, hj2, hts1, hts2, hs1_0, hts2_1, hnz, htz, htnz]
    have hcases : r = 1 ∨ (2 ≤ r ∧ r ≤ h - 1) ∨ r = h ∨ (h + 1 ≤ r ∧ r ≤ n - 2) ∨ r = n - 1 ∨ r = n := by omega
    rcases hcases with hr1 | hr2 | hr3 | hr4 | hr5 | hr6
    · exact hsep (by have := (hbp.2.2.2.2.1 hr1).1; dsimp only [δ, b12]; omega) (by dsimp only [s0]; rw [if_neg (by omega)]; omega)
    · exact hodd (by have := hbp.2.1 hr2; dsimp only [δ, b12]; omega)
    · exact hsep (by have := (hbp.2.2.2.2.2.1 hr3).1; dsimp only [δ, b12]; omega) (by dsimp only [s0]; rw [if_neg (by omega)]; omega)
    · exact hodd (by have := hbp.2.2.1 hr4; dsimp only [δ, b12]; omega)
    · exact hodd (by have := (hbp.2.2.2.1 hr5).1; dsimp only [δ, b12]; omega)
    · exact hsep (by have := (hbp.2.2.2.2.2.2.1 hr6).1; dsimp only [δ, b12]; omega) (by dsimp only [s0]; rw [if_neg (by omega)]; omega)
  · intro s p hs hp hna1 hna2 heq
    have h1 := ha1_neg s hs
    have hm := hmid_bnd p hp hna1 hna2
    by_cases hmpos : 0 ≤ ((H0RowList n k r).take (p + 1)).sum
    · rw [hrm_neg _ (by linarith), hrm_pos _ hmpos] at heq
      have hje0 : (je 0 : ℤ) < (n : ℤ) := by dsimp only [je]; exact Nat.cast_lt.mpr (Nat.mod_lt _ (by omega))
      have hge0 : -(n : ℤ) - 4 * (n : ℤ) * (t : ℤ) - 4 - 4 * (je 0 : ℤ) ≤
          2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) := by
        have h0 : 2 * ((0 : ℕ) : ℤ) - (if s0 < 0 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - 0 : ℕ) : ℤ) - 4 - 4 * (je 0 : ℤ) =
            -(n : ℤ) - 4 * (n : ℤ) * (t : ℤ) - 4 - 4 * (je 0 : ℤ) := by simp
        rw [← h0]
        by_cases hs0 : s = 0
        · rw [hs0]
        · exact le_of_lt (ha1_mono 0 s (by omega) hs)
      have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
      have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
      nlinarith only [heq, hge0, hm.2.1, hM, hje0, hnz, htz]
    · rw [hrm_neg _ (by linarith), hrm_neg _ hmpos] at heq
      by_cases hrh : r = h ∧ p = 4 * t + 2
      · have hf1_eq : ((H0RowList n k r).take (p + 1)).sum = -9 * (n : ℤ) - (q : ℤ) + 4 := by
          have hsp := hps p hp
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hrh.2] at hsp
          rw [hsp]; exact (hbp.2.2.2.2.2.1 hrh.1).2.2.1
        rw [hf1_eq] at heq
        have hs0nt : ¬ (s0 < t) := by dsimp only [s0]; rw [if_neg (by omega)]; omega
        by_cases hst1 : s = t - 1
        · subst hst1; rw [ha1_t1] at heq
          have hje_h : (r + n - 5) % n = h - 5 := by
            clear h1 hm ha1_mono ha2_mono ha1_t1 ha1_neg ha2_pos hmid_bnd hps hbp hev
            rw [hrh.1, mod_lt_two_mul (by omega)]; split_ifs <;> omega
          dsimp only [lb] at heq; rw [if_neg (by omega), hje_h] at heq
          clear h1 hm ha1_mono ha2_mono ha1_t1 ha1_neg ha2_pos hmid_bnd hps hbp hev; omega
        · have hle_t2 : 2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ≤
              2 * ((t - 2 : ℕ) : ℤ) - (if s0 < t - 2 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - (t - 2) : ℕ) : ℤ) - 4 - 4 * (je (t - 2) : ℤ) := by
            by_cases hst2 : s = t - 2
            · rw [hst2]
            · exact le_of_lt (ha1_mono s (t - 2) (by omega) (by omega))
          have hje_t2 : je (t - 2) = h - 7 := by
            clear h1 hm ha1_mono ha2_mono ha1_t1 ha1_neg ha2_pos hmid_bnd hps hbp hev hle_t2
            dsimp only [je]; rw [hrh.1, show t - (t - 2) = 2 by omega, mod_lt_two_mul (by omega)]; split_ifs <;> omega
          rw [if_neg (by omega), show t - (t - 2) = 2 by omega, hje_t2] at hle_t2
          push_cast at hle_t2
          dsimp only [je, s0] at hle_t2
          dsimp only at heq
          clear h1 hm ha1_mono ha2_mono ha1_t1 ha1_neg ha2_pos hmid_bnd hps hbp hev
          omega
      · have hlb_lt : lb < ((H0RowList n k r).take (p + 1)).sum := hm.2.2.1 (not_and_or.mp hrh)
        linarith
  · intro s p hs hp hna1 hna2 heq
    have h2 := ha2_pos s hs
    have hm := hmid_bnd p hp hna1 hna2
    by_cases hmpos : 0 ≤ ((H0RowList n k r).take (p + 1)).sum
    · rw [hrm_pos _ (by linarith), hrm_pos _ hmpos] at heq
      have hub_gt : ((H0RowList n k r).take (p + 1)).sum < ub := hm.2.2.2.1
      linarith [hub_gt]
    · rw [hrm_pos _ (by linarith), hrm_neg _ hmpos] at heq
      have hrne : r ≠ n - 1 := fun hr' => hmpos (hm.2.2.2.2 hr')
      have hdl1 : δ ≤ 1 := by
        dsimp only [δ, b12]
        have hc : r = 1 ∨ (2 ≤ r ∧ r ≤ h - 1) ∨ r = h ∨ (h + 1 ≤ r ∧ r ≤ n - 2) ∨ r = n := by omega
        rcases hc with hr1 | hr2 | hr3 | hr4 | hr6
        · have := (hbp.2.2.2.2.1 hr1).1; omega
        · have := hbp.2.1 hr2; omega
        · have := (hbp.2.2.2.2.2.1 hr3).1; omega
        · have := hbp.2.2.1 hr4; omega
        · have := (hbp.2.2.2.2.2.2.1 hr6).1; omega
      have hje0 : (je 0 : ℤ) < (n : ℤ) := by dsimp only [je]; exact Nat.cast_lt.mpr (Nat.mod_lt _ (by omega))
      have hle_0 : 2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
          (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) ≤
          2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ + (n : ℤ) + 4 * (n : ℤ) * (t : ℤ) + 3 + 4 * (je 0 : ℤ) := by
        have h0 : 2 * ((t - 0 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < 0 then 4 * (n : ℤ) else 0)) + δ +
            (n : ℤ) + 4 * (n : ℤ) * ((t - 0 : ℕ) : ℤ) + 3 + 4 * (je 0 : ℤ) =
            2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ + (n : ℤ) + 4 * (n : ℤ) * (t : ℤ) + 3 + 4 * (je 0 : ℤ) := by simp
        rw [← h0]
        by_cases hs0 : s = 0
        · rw [hs0]
        · exact le_of_lt (ha2_mono 0 s (by omega) hs)
      have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
      have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
      have htnz : 4 * (t : ℤ) + 5 < (n : ℤ) := by omega
      have hm1' : -10 * (n : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) < ((H0RowList n k r).take (p + 1)).sum := hm.1
      have h4n_cmp : (if s0 < t - 1 then 4 * (n : ℤ) else 0) ≤ (if s0 < t then 4 * (n : ℤ) else 0) := by split_ifs <;> omega
      nlinarith only [heq, hle_0, h4n_cmp, hm1', hdl1, hM, hje0, hnz, htz, htnz]

private lemma H0RowList_props (n k r : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) (hr : 1 ≤ r ∧ r ≤ n) :
    (H0RowList n k r).length = k ∧
    (H0RowList n k r).sum = 0 ∧
    (partialSumsMod (2 * n * k + 1) (H0RowList n k r)).Nodup := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set t := (k - 5) / 4
  have hkt : k = 4 * t + 5 ∧ 2 ≤ t ∧ 2 * t + 2 ≤ h - 2 := by omega
  set je : ℕ → ℕ := fun s => (r + n - 3 - 2 * (t - s)) % n
  set b12 := H0RowBase2 n r
  set b345 := H0RowBase3 n r
  set s0 : ℕ := if r % 2 = 0 ∧ 4 ≤ r ∧ r ≤ 2 * t + 2 then t - (r - 2) / 2 else t
  have hbp := H0RowBase_props n r hn hn4 hr
  unfold H0RowBaseProp at hbp; dsimp only at hbp
  have hbp_t := hbp.2.2.2.2.2.2.2 t (by omega) (by omega)
  set δ := b12.1 + b12.2
  obtain ⟨hlen, hsum, _, _, hps⟩ := H0RowList_hps n k r hn4 hk4 hk13 hkn hr
  dsimp only at hps
  refine ⟨hlen, hsum, ?_⟩
  set M : ℕ := 2 * n * k + 1
  set lb := 2 * ((t - 1 : ℕ) : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) - 5 * (n : ℤ) - 4 - 4 * (((r + n - 5) % n : ℕ) : ℤ)
  set ub := 2 - (if s0 = t - 1 then 4 * (n : ℤ) else 0) + δ + 5 * (n : ℤ) + 3 + 4 * (((r + n - 5) % n : ℕ) : ℤ)
  have hM : (M : ℤ) = 8 * (n : ℤ) * (t : ℤ) + 10 * (n : ℤ) + 1 := by
    dsimp only [M]; rw [hkt.1]; push_cast; ring
  have hev := H0RowList_ev_props n k r hn4 hk4 hk13 hkn hr
  have ha1_mono : ∀ s1 s2 : ℕ, s1 < s2 → s2 < t →
      (2 * (s1 : ℤ) - (if s0 < s1 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) - 4 - 4 * (je s1 : ℤ)) <
      (2 * (s2 : ℤ) - (if s0 < s2 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) - 4 - 4 * (je s2 : ℤ)) := hev.1
  have ha2_mono : ∀ s1 s2 : ℕ, s1 < s2 → s2 < t →
      (2 * ((t - s2 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s2 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) + 3 + 4 * (je s2 : ℤ)) <
      (2 * ((t - s1 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s1 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) + 3 + 4 * (je s1 : ℤ)) := hev.2.1
  have ha1_neg : ∀ s < t,
      -(M : ℤ) < 2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ∧
      2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ) ≤ lb ∧
      lb < 0 := hev.2.2.2.1
  have ha2_pos : ∀ s < t,
      0 < ub ∧
      ub ≤ 2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) ∧
      2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ) < (M : ℤ) := hev.2.2.2.2
  have hmid_bnd := H0RowList_hmid_bnd n k r hn4 hk4 hk13 hkn hr
  dsimp only at hmid_bnd
  have hrange : ∀ p < k, -(M : ℤ) < ((H0RowList n k r).take (p + 1)).sum ∧ ((H0RowList n k r).take (p + 1)).sum < (M : ℤ) := by
    intro p hp
    by_cases hL : p < 2 * t ∧ p % 2 = 0
    · have hsp := hps p hp; rw [if_pos hL.1, if_pos hL.2] at hsp
      have ha := ha1_neg (p / 2) (by omega); rw [hsp]; exact ⟨ha.1, by linarith⟩
    · by_cases hR : 2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0
      · have hsp := hps p hp
        rw [if_neg (show ¬ (p < 2 * t) by omega), if_neg (show ¬ (p = 2 * t) by omega),
            if_neg (show ¬ (p = 2 * t + 1) by omega), if_pos hR.2.1, if_pos hR.2.2] at hsp
        have ha := ha2_pos ((p - (2 * t + 2)) / 2) (by omega); rw [hsp]; exact ⟨by linarith, ha.2.2⟩
      · have hm := hmid_bnd p hp hL hR
        have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
        have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
        have h4l : (if s0 < t - 1 then 4 * (n : ℤ) else 0) ≤ 4 * (n : ℤ) := by split_ifs <;> omega
        dsimp only [s0, t] at h4l
        exact ⟨by nlinarith only [hm.1, h4l, hM, hnz, htz], by nlinarith only [hm.2.1, hM, hnz, htz]⟩
  refine nodup_partialSumsMod_of_repMod M (H0RowList n k r) (by dsimp only [M]; positivity)
    (fun p hp => hrange p (by rw [hlen] at hp; exact hp)) ?_
  intro p1 hp1 p2 hp2 hlt hreq
  rw [hlen] at hp1 hp2
  have hsp1 := hps p1 hp1; have hsp2 := hps p2 hp2
  have hrm_pos : ∀ x : ℤ, 0 ≤ x → repMod M x = x := fun x hx => by unfold repMod; exact if_pos hx
  have hrm_neg : ∀ x : ℤ, ¬ (0 ≤ x) → repMod M x = x + (M : ℤ) := fun x hx => by unfold repMod; exact if_neg hx
  have hdisj := H0RowList_ev_disjoint n k r hn4 hk4 hk13 hkn hr
  have ha1_ne_a2 : ∀ s1 s2 : ℕ, s1 < t → s2 < t →
      repMod M (2 * (s1 : ℤ) - (if s0 < s1 then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s1 : ℕ) : ℤ) - 4 - 4 * (je s1 : ℤ)) ≠
      repMod M (2 * ((t - s2 : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s2 then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s2 : ℕ) : ℤ) + 3 + 4 * (je s2 : ℤ)) := hdisj.1
  have ha1_ne_mid : ∀ s p : ℕ, s < t → p < k →
      ¬ (p < 2 * t ∧ p % 2 = 0) → ¬ (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0) →
      repMod M (2 * (s : ℤ) - (if s0 < s then 4 * (n : ℤ) else 0) - (n : ℤ) - 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) - 4 - 4 * (je s : ℤ)) ≠
      repMod M ((H0RowList n k r).take (p + 1)).sum := hdisj.2.1
  have ha2_ne_mid : ∀ s p : ℕ, s < t → p < k →
      ¬ (p < 2 * t ∧ p % 2 = 0) → ¬ (2 * t + 2 ≤ p ∧ p < 4 * t + 2 ∧ (p - (2 * t + 2)) % 2 = 0) →
      repMod M (2 * ((t - s : ℕ) : ℤ) - ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < s then 4 * (n : ℤ) else 0)) + δ +
        (n : ℤ) + 4 * (n : ℤ) * ((t - s : ℕ) : ℤ) + 3 + 4 * (je s : ℤ)) ≠
      repMod M ((H0RowList n k r).take (p + 1)).sum := hdisj.2.2
  -- Now dispatch all 9 combinations of `{a1_ev, a2_ev, Middle} × {a1_ev, a2_ev, Middle}`!
  by_cases h1L : p1 < 2 * t ∧ p1 % 2 = 0
  · rw [if_pos h1L.1, if_pos h1L.2] at hsp1
    by_cases h2L : p2 < 2 * t ∧ p2 % 2 = 0
    · rw [if_pos h2L.1, if_pos h2L.2] at hsp2
      have h1 := ha1_neg (p1 / 2) (by omega); have h2 := ha1_neg (p2 / 2) (by omega)
      rw [hsp1, hsp2, hrm_neg _ (by linarith), hrm_neg _ (by linarith)] at hreq
      have := ha1_mono (p1 / 2) (p2 / 2) (by omega) (by omega); linarith
    · by_cases h2R : 2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 0
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2R.2.1, if_pos h2R.2.2] at hsp2
        rw [hsp1, hsp2] at hreq
        exact ha1_ne_a2 (p1 / 2) ((p2 - (2 * t + 2)) / 2) (by omega) (by omega) hreq
      · rw [hsp1] at hreq
        exact ha1_ne_mid (p1 / 2) p2 (by omega) hp2 h2L h2R hreq
  · by_cases h1R : 2 * t + 2 ≤ p1 ∧ p1 < 4 * t + 2 ∧ (p1 - (2 * t + 2)) % 2 = 0
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1R.2.1, if_pos h1R.2.2] at hsp1
      by_cases h2L : p2 < 2 * t ∧ p2 % 2 = 0
      · omega
      · by_cases h2R : 2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 0
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2R.2.1, if_pos h2R.2.2] at hsp2
          have h1 := ha2_pos ((p1 - (2 * t + 2)) / 2) (by omega); have h2 := ha2_pos ((p2 - (2 * t + 2)) / 2) (by omega)
          rw [hsp1, hsp2, hrm_pos _ (by linarith), hrm_pos _ (by linarith)] at hreq
          have := ha2_mono ((p1 - (2 * t + 2)) / 2) ((p2 - (2 * t + 2)) / 2) (by omega) (by omega); linarith
        · rw [hsp1] at hreq
          exact ha2_ne_mid ((p1 - (2 * t + 2)) / 2) p2 (by omega) hp2 h2L h2R hreq
    · -- `p1` is in Middle!
      by_cases h2L : p2 < 2 * t ∧ p2 % 2 = 0
      · rw [if_pos h2L.1, if_pos h2L.2] at hsp2; rw [hsp2] at hreq
        exact ha1_ne_mid (p2 / 2) p1 (by omega) hp1 h1L h1R hreq.symm
      · by_cases h2R : 2 * t + 2 ≤ p2 ∧ p2 < 4 * t + 2 ∧ (p2 - (2 * t + 2)) % 2 = 0
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2R.2.1, if_pos h2R.2.2] at hsp2
          rw [hsp2] at hreq
          exact ha2_ne_mid ((p2 - (2 * t + 2)) / 2) p1 (by omega) hp1 h1L h1R hreq.symm
        · -- Both `p1` and `p2` are in Middle: both lie in `(-10n, 8n)`, so `|S1 - S2| < 18n < M`, hence `S1 = S2`!
          have hm1 := hmid_bnd p1 hp1 h1L h1R; have hm2 := hmid_bnd p2 hp2 h2L h2R
          have hseq : ((H0RowList n k r).take (p1 + 1)).sum = ((H0RowList n k r).take (p2 + 1)).sum := by
            have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
            have htz : (2 : ℤ) ≤ (t : ℤ) := by omega
            have hm1' : -10 * (n : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) < ((H0RowList n k r).take (p1 + 1)).sum := hm1.1
            have hm2' : -10 * (n : ℤ) - (if s0 < t - 1 then 4 * (n : ℤ) else 0) < ((H0RowList n k r).take (p2 + 1)).sum := hm2.1
            have h4l : (if s0 < t - 1 then 4 * (n : ℤ) else 0) ≤ 4 * (n : ℤ) := by split_ifs <;> omega
            unfold repMod at hreq; split_ifs at hreq <;> nlinarith only [hreq, hm1', hm1.2.1, hm2', hm2.2.1, h4l, hM, hnz, htz]
          have hne_b10 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.1
          have hne_f10 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hne_f20 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hne_b1f1 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hne_b1f2 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hne_f1f2 := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hu_all := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hw_all := hbp_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          clear ha1_mono ha2_mono ha1_neg ha2_pos hmid_bnd hrange ha1_ne_a2 ha1_ne_mid ha2_ne_mid hps hbp hbp_t hm1 hm2 hreq hM hrm_pos hrm_neg hev hdisj
          have hmid_val : ∀ x : ℕ, x < k →
              ¬ (x < 2 * t ∧ x % 2 = 0) →
              ¬ (2 * t + 2 ≤ x ∧ x < 4 * t + 2 ∧ (x - (2 * t + 2)) % 2 = 0) →
              ∀ S : ℤ, (if x < 2 * t then if x % 2 = 0 then
                  S = 2 * ((x / 2 : ℕ) : ℤ) - (if s0 < x / 2 then 4 * (n : ℤ) else 0) -
                    (n : ℤ) - 4 * (n : ℤ) * ((t - x / 2 : ℕ) : ℤ) - 4 - 4 * (je (x / 2) : ℤ)
                else S = 2 * (((x / 2 + 1 : ℕ) : ℤ)) - if s0 < x / 2 + 1 then 4 * (n : ℤ) else 0
                else if x = 2 * t then S = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b12.1
                else if x = 2 * t + 1 then S = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ
                else if x < 4 * t + 2 then if (x - (2 * t + 2)) % 2 = 0 then
                    S = 2 * ((t - (x - (2 * t + 2)) / 2 : ℕ) : ℤ) -
                      ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < (x - (2 * t + 2)) / 2 then 4 * (n : ℤ) else 0)) + δ +
                      (n : ℤ) + 4 * (n : ℤ) * ((t - (x - (2 * t + 2)) / 2 : ℕ) : ℤ) + 3 + 4 * (je ((x - (2 * t + 2)) / 2) : ℤ)
                  else S = 2 * ((t - 1 - (x - (2 * t + 2)) / 2 : ℕ) : ℤ) -
                    ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < (x - (2 * t + 2)) / 2 + 1 then 4 * (n : ℤ) else 0)) + δ
                else if x = 4 * t + 2 then S = δ + b345.1
                else if x = 4 * t + 3 then S = δ + b345.1 + b345.2.1
                else S = 0) →
              (x < 2 * t ∧ S = 2 * (((x / 2 + 1 : ℕ) : ℤ)) - if s0 < x / 2 + 1 then 4 * (n : ℤ) else 0) ∨
              (x = 2 * t ∧ S = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + b12.1) ∨
              (x = 2 * t + 1 ∧ S = 2 * (t : ℤ) - (if s0 < t then 4 * (n : ℤ) else 0) + δ) ∨
              (2 * t + 2 ≤ x ∧ x < 4 * t + 2 ∧ S = 2 * ((t - 1 - (x - (2 * t + 2)) / 2 : ℕ) : ℤ) -
                ((if s0 < t then 4 * (n : ℤ) else 0) - (if s0 < (x - (2 * t + 2)) / 2 + 1 then 4 * (n : ℤ) else 0)) + δ) ∨
              (x = 4 * t + 2 ∧ S = δ + b345.1) ∨
              (x = 4 * t + 3 ∧ S = δ + b345.1 + b345.2.1) ∨
              (x = 4 * t + 4 ∧ S = 0) := by
            intro x hx hxL hxR S hS
            by_cases c1 : x < 2 * t
            · rw [if_pos c1, if_neg (by omega)] at hS; exact Or.inl ⟨c1, hS⟩
            · rw [if_neg c1] at hS
              by_cases c2 : x = 2 * t
              · rw [if_pos c2] at hS; exact Or.inr (Or.inl ⟨c2, hS⟩)
              · rw [if_neg c2] at hS
                by_cases c3 : x = 2 * t + 1
                · rw [if_pos c3] at hS; exact Or.inr (Or.inr (Or.inl ⟨c3, hS⟩))
                · rw [if_neg c3] at hS
                  by_cases c4 : x < 4 * t + 2
                  · rw [if_pos c4, if_neg (by omega)] at hS; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c4, hS⟩)))
                  · rw [if_neg c4] at hS
                    by_cases c5 : x = 4 * t + 2
                    · rw [if_pos c5] at hS; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c5, hS⟩))))
                    · rw [if_neg c5] at hS
                      by_cases c6 : x = 4 * t + 3
                      · rw [if_pos c6] at hS; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c6, hS⟩)))))
                      · rw [if_neg c6] at hS; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hS⟩)))))
          have hf1 := hmid_val p1 hp1 h1L h1R _ hsp1
          have hf2 := hmid_val p2 hp2 h2L h2R _ hsp2
          exact H0RowList_mid_inj n t s0 p1 p2 b12.1 δ (δ + b345.1) (δ + b345.1 + b345.2.1) _ _ hn hkt.2.1 (by omega) hlt hseq hf1 hf2 h1L h2L h1R h2R hne_b10 hne_f10 hne_f20 hne_b1f1 hne_b1f2 hne_f1f2
            (fun u hu1 hu2 => let h := hu_all u hu1 hu2; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
            (fun w hw => let h := hw_all w hw; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩)

/-! ### Part 3C: Support Bounds, Surjectivity, and `IsGloballySimpleIntHeffter` for `H0` -/

private lemma H0_bounds (n k : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n) :
    ∀ r c : Fin n, ∀ x : ℤ, H0 n k r c = some x → 1 ≤ x.natAbs ∧ x.natAbs ≤ n * k := by
  intro r c x hx
  have hn : 16 ≤ n := by omega
  have hkt : k = 4 * ((k - 5) / 4) + 5 := by omega
  dsimp only [H0, H0Raw] at hx
  cases hB : H0Base n (r.val + 1) (c.val + 1) with
  | some v =>
    rw [hB] at hx; injection hx with hxv; subst hxv
    unfold H0Base at hB; dsimp only at hB
    have h5nk : 5 * n ≤ n * k := by nlinarith
    have h1 : r.val < n := r.isLt
    by_cases hd0 : (r.val + 1 + n - (c.val + 1)) % n = 0
    · rw [if_pos hd0] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
    · rw [if_neg hd0] at hB
      by_cases hd1 : (r.val + 1 + n - (c.val + 1)) % n = n - 1
      · rw [if_pos hd1] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
      · rw [if_neg hd1] at hB
        by_cases hd2 : (r.val + 1 + n - (c.val + 1)) % n = n - 2
        · rw [if_pos hd2] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
        · rw [if_neg hd2] at hB
          by_cases hd3 : (r.val + 1 + n - (c.val + 1)) % n = n / 2 - 1
          · rw [if_pos hd3] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
          · rw [if_neg hd3] at hB
            by_cases hd4 : (r.val + 1 + n - (c.val + 1)) % n = n / 2
            · rw [if_pos hd4] at hB; injection hB with hv; subst hv; split_ifs <;> exact ⟨by omega, by omega⟩
            · rw [if_neg hd4] at hB; cases hB
  | none =>
    rw [hB] at hx
    set d := (r.val + 1 + n - (c.val + 1)) % n
    set t := (k - 5) / 4
    have h1 : r.val < n := r.isLt
    have h2 : c.val < n := c.isLt
    have h3 : (c.val + 1 + n - n / 2 - 3) % n < n := Nat.mod_lt _ (by omega)
    have hnk : ((n * k : ℕ) : ℤ) = 4 * (n : ℤ) * (t : ℤ) + 5 * (n : ℤ) := by
      rw [hkt]; push_cast; ring
    have hnz : (16 : ℤ) ≤ (n : ℤ) := by omega
    split_ifs at hx with hA hB1 hC hD
    · cases hx
      have hi : (1 : ℤ) ≤ (((d - 1) / 2 : ℕ) : ℤ) ∧ (((d - 1) / 2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hm1 : 4 * (n : ℤ) ≤ 4 * (n : ℤ) * (((d - 1) / 2 : ℕ) : ℤ) := by nlinarith only [hi.1, hnz]
      have hm2 : 4 * (n : ℤ) * (((d - 1) / 2 : ℕ) : ℤ) ≤ 4 * (n : ℤ) * (t : ℤ) := by nlinarith only [hi.2, hnz]
      omega
    · cases hx
      have hi : (1 : ℤ) ≤ (((d - 2) / 2 : ℕ) : ℤ) ∧ (((d - 2) / 2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hm1 : 4 * (n : ℤ) ≤ 4 * (n : ℤ) * (((d - 2) / 2 : ℕ) : ℤ) := by nlinarith only [hi.1, hnz]
      have hm2 : 4 * (n : ℤ) * (((d - 2) / 2 : ℕ) : ℤ) ≤ 4 * (n : ℤ) * (t : ℤ) := by nlinarith only [hi.2, hnz]
      omega
    · cases hx
      have hi : (1 : ℤ) ≤ (((d - n / 2 + 1) / 2 : ℕ) : ℤ) ∧ (((d - n / 2 + 1) / 2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hm1 : 4 * (n : ℤ) ≤ 4 * (n : ℤ) * (((d - n / 2 + 1) / 2 : ℕ) : ℤ) := by nlinarith only [hi.1, hnz]
      have hm2 : 4 * (n : ℤ) * (((d - n / 2 + 1) / 2 : ℕ) : ℤ) ≤ 4 * (n : ℤ) * (t : ℤ) := by nlinarith only [hi.2, hnz]
      omega
    · cases hx
      have hi : (1 : ℤ) ≤ (((d - n / 2) / 2 : ℕ) : ℤ) ∧ (((d - n / 2) / 2 : ℕ) : ℤ) ≤ (t : ℤ) := by omega
      have hm1 : 4 * (n : ℤ) ≤ 4 * (n : ℤ) * (((d - n / 2) / 2 : ℕ) : ℤ) := by nlinarith only [hi.1, hnz]
      have hm2 : 4 * (n : ℤ) * (((d - n / 2) / 2 : ℕ) : ℤ) ≤ 4 * (n : ℤ) * (t : ℤ) := by nlinarith only [hi.2, hnz]
      omega

private lemma H0_surj_base_hi1 (n k m : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n)
    (hm_lo : 3 * n + 1 < m) (hm_hi : m ≤ 4 * n - 2) :
    ∃ p : Fin n × Fin n, ∃ x : ℤ, H0 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set q := n / 4
  have hnq : n = 4 * q ∧ h = 2 * q := by omega
  have mk_base : ∀ r1 c1 : ℕ, 1 ≤ r1 → r1 ≤ n → 1 ≤ c1 → c1 ≤ n →
      ∀ x : ℤ, H0Base n r1 c1 = some x → x.natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 c1 hr1 hru hc1 hcu x hx habs
    refine ⟨(⟨r1 - 1, by omega⟩, ⟨c1 - 1, by omega⟩), x, ?_, habs⟩
    dsimp only [H0, H0Raw]
    rw [show r1 - 1 + 1 = r1 by omega, show c1 - 1 + 1 = c1 by omega, hx]
  have try_d0 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then 3 * (n : ℤ) - 2
       else if r1 ≤ h then
         if r1 % 2 = 0 then -(4 * (n : ℤ) - 1) - (((r1 - 2) / 2 : ℕ) : ℤ)
         else -(3 * (n : ℤ) + 2) - (((r1 - 3) / 2 : ℕ) : ℤ)
       else if r1 ≤ n - 2 then
         if (r1 - h) % 2 = 1 then -(4 * (n : ℤ) - (q : ℤ) - 2) + (((r1 - h - 1) / 2 : ℕ) : ℤ)
         else -(5 * (n : ℤ) - (q : ℤ) - 4) + (((r1 - h - 2) / 2 : ℕ) : ℤ)
       else if r1 = n - 1 then -3 * (n : ℤ) + 1
       else 2 * (n : ℤ) - 1).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    refine mk_base r1 r1 hr1 hru hr1 hru _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_zero, if_pos rfl]
  have try_dn2 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then 4 * (n : ℤ) - 2
       else if r1 ≤ h - 1 then
         if r1 % 2 = 0 then 5 * (n : ℤ) - 5 - (((r1 - 2) / 2 : ℕ) : ℤ)
         else 4 * (n : ℤ) - 2 - (((r1 - 1) / 2 : ℕ) : ℤ)
       else if r1 = h then 4 * (n : ℤ) + (q : ℤ) - 1
       else if r1 ≤ n - 3 then
         if (r1 - h) % 2 = 1 then 3 * (n : ℤ) + (q : ℤ) + 1 + (((r1 - h - 1) / 2 : ℕ) : ℤ)
         else 4 * (n : ℤ) + (q : ℤ) - 1 + (((r1 - h) / 2 : ℕ) : ℤ)
       else if r1 = n - 2 then 5 * (n : ℤ) - 2
       else if r1 = n - 1 then -2 * (n : ℤ)
       else 5 * (n : ℤ) - 4).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    have hcu : 1 ≤ ((r1 + 1) % n) + 1 ∧ ((r1 + 1) % n) + 1 ≤ n := ⟨by omega, by have := Nat.mod_lt (r1 + 1) (show 0 < n by omega); omega⟩
    refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_pred2 hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  by_cases i16 : m ≤ 3 * n + q
  · exact try_d0 (3 + 2 * (m - (3 * n + 2))) (by omega) (by omega) (by split_ifs <;> omega)
  · by_cases i17 : m ≤ 3 * n + 2 * q - 1
    · exact try_dn2 (h + 1 + 2 * (m - (3 * n + q + 1))) (by omega) (by omega) (by split_ifs <;> omega)
    · by_cases i18 : m ≤ 4 * n - q - 2
      · exact try_d0 (h + 1 + 2 * (4 * n - q - 2 - m)) (by omega) (by omega) (by split_ifs <;> omega)
      · exact try_dn2 (1 + 2 * (4 * n - 2 - m)) (by omega) (by omega) (by split_ifs <;> omega)

private lemma H0_surj_base_hi2 (n k m : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n)
    (hm_lo : 4 * n - 2 < m) (hm_hi : m ≤ 5 * n) :
    ∃ p : Fin n × Fin n, ∃ x : ℤ, H0 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set q := n / 4
  have hnq : n = 4 * q ∧ h = 2 * q := by omega
  have mk_base : ∀ r1 c1 : ℕ, 1 ≤ r1 → r1 ≤ n → 1 ≤ c1 → c1 ≤ n →
      ∀ x : ℤ, H0Base n r1 c1 = some x → x.natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 c1 hr1 hru hc1 hcu x hx habs
    refine ⟨(⟨r1 - 1, by omega⟩, ⟨c1 - 1, by omega⟩), x, ?_, habs⟩
    dsimp only [H0, H0Raw]
    rw [show r1 - 1 + 1 = r1 by omega, show c1 - 1 + 1 = c1 by omega, hx]
  have try_d0 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then 3 * (n : ℤ) - 2
       else if r1 ≤ h then
         if r1 % 2 = 0 then -(4 * (n : ℤ) - 1) - (((r1 - 2) / 2 : ℕ) : ℤ)
         else -(3 * (n : ℤ) + 2) - (((r1 - 3) / 2 : ℕ) : ℤ)
       else if r1 ≤ n - 2 then
         if (r1 - h) % 2 = 1 then -(4 * (n : ℤ) - (q : ℤ) - 2) + (((r1 - h - 1) / 2 : ℕ) : ℤ)
         else -(5 * (n : ℤ) - (q : ℤ) - 4) + (((r1 - h - 2) / 2 : ℕ) : ℤ)
       else if r1 = n - 1 then -3 * (n : ℤ) + 1
       else 2 * (n : ℤ) - 1).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    refine mk_base r1 r1 hr1 hru hr1 hru _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_zero, if_pos rfl]
  have try_dn1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then -((n : ℤ) - 2)
       else if r1 ≤ h - 1 then -((n : ℤ) - 2) + ((r1 - 1 : ℕ) : ℤ)
       else if r1 = h then 5 * (n : ℤ) - 3
       else if r1 ≤ n - 3 then ((h : ℤ) - 2) - ((r1 - h - 1 : ℕ) : ℤ)
       else if r1 = n - 2 then -(h : ℤ) + 1
       else if r1 = n - 1 then -2 * (n : ℤ) + 4
       else 1).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    have hcu : 1 ≤ (r1 % n) + 1 ∧ (r1 % n) + 1 ≤ n := ⟨by omega, by have := Nat.mod_lt r1 (show 0 < n by omega); omega⟩
    refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_pred hr1 hru (by omega), if_neg (by omega), if_pos rfl]
  have try_dn2 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then 4 * (n : ℤ) - 2
       else if r1 ≤ h - 1 then
         if r1 % 2 = 0 then 5 * (n : ℤ) - 5 - (((r1 - 2) / 2 : ℕ) : ℤ)
         else 4 * (n : ℤ) - 2 - (((r1 - 1) / 2 : ℕ) : ℤ)
       else if r1 = h then 4 * (n : ℤ) + (q : ℤ) - 1
       else if r1 ≤ n - 3 then
         if (r1 - h) % 2 = 1 then 3 * (n : ℤ) + (q : ℤ) + 1 + (((r1 - h - 1) / 2 : ℕ) : ℤ)
         else 4 * (n : ℤ) + (q : ℤ) - 1 + (((r1 - h) / 2 : ℕ) : ℤ)
       else if r1 = n - 2 then 5 * (n : ℤ) - 2
       else if r1 = n - 1 then -2 * (n : ℤ)
       else 5 * (n : ℤ) - 4).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    have hcu : 1 ≤ ((r1 + 1) % n) + 1 ∧ ((r1 + 1) % n) + 1 ≤ n := ⟨by omega, by have := Nat.mod_lt (r1 + 1) (show 0 < n by omega); omega⟩
    refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_pred2 hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have try_dh1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then -(3 * (n : ℤ) - 3)
       else if r1 ≤ h - 1 then -(3 * (n : ℤ) - 3) + 2 * ((r1 - 1 : ℕ) : ℤ)
       else if r1 = h then -2 * (n : ℤ) + 2
       else if r1 ≤ n - 2 then -(n : ℤ) - 2 * ((r1 - h - 1 : ℕ) : ℤ)
       else if r1 = n - 1 then 5 * (n : ℤ)
       else -2 * (n : ℤ) + 3).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    have hcu : 1 ≤ ((r1 - 1 + n - (h - 1)) % n) + 1 ∧ ((r1 - 1 + n - (h - 1)) % n) + 1 ≤ n :=
      ⟨by omega, by have := Nat.mod_lt (r1 - 1 + n - (h - 1)) (show 0 < n by omega); omega⟩
    refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_col hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have try_dh : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then -3 * (n : ℤ) - 1
       else if r1 ≤ h - 1 then (3 * (n : ℤ) - 4) - 2 * ((r1 - 2 : ℕ) : ℤ)
       else if r1 = h then -3 * (n : ℤ)
       else if r1 ≤ n - 1 then ((n : ℤ) - 1) + 2 * ((r1 - h - 1 : ℕ) : ℤ)
       else -5 * (n : ℤ) + 1).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    have hcu : 1 ≤ ((r1 - 1 + n - h) % n) + 1 ∧ ((r1 - 1 + n - h) % n) + 1 ≤ n :=
      ⟨by omega, by have := Nat.mod_lt (r1 - 1 + n - h) (show 0 < n by omega); omega⟩
    refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_col hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  by_cases i20 : m ≤ 4 * n + q - 2
  · exact try_d0 (2 + 2 * (m - (4 * n - 1))) (by omega) (by omega) (by split_ifs <;> omega)
  · by_cases i21 : m ≤ 4 * n + 2 * q - 3
    · exact try_dn2 (h + 2 * (m - (4 * n + q - 1))) (by omega) (by omega) (by split_ifs <;> omega)
    · by_cases i22 : m ≤ 5 * n - q - 4
      · exact try_d0 (h + 2 + 2 * (5 * n - q - 4 - m)) (by omega) (by omega) (by split_ifs <;> omega)
      · by_cases i23 : m ≤ 5 * n - 5
        · exact try_dn2 (2 + 2 * (5 * n - 5 - m)) (by omega) (by omega) (by split_ifs <;> omega)
        · by_cases i24 : m = 5 * n - 4
          · exact try_dn2 n (by omega) le_rfl (by split_ifs <;> omega)
          · by_cases i25 : m = 5 * n - 3
            · exact try_dn1 h (by omega) (by omega) (by split_ifs <;> omega)
            · by_cases i26 : m = 5 * n - 2
              · exact try_dn2 (n - 2) (by omega) (by omega) (by split_ifs <;> omega)
              · by_cases i27 : m = 5 * n - 1
                · exact try_dh n (by omega) le_rfl (by split_ifs <;> omega)
                · exact try_dh1 (n - 1) (by omega) (by omega) (by split_ifs <;> omega)

private lemma H0_surj_base_hi (n k m : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n)
    (hm_lo : 3 * n + 1 < m) (hm_hi : m ≤ 5 * n) :
    ∃ p : Fin n × Fin n, ∃ x : ℤ, H0 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  by_cases h4n : m ≤ 4 * n - 2
  · exact H0_surj_base_hi1 n k m hn4 hk4 hk13 hkn hm_lo h4n
  · exact H0_surj_base_hi2 n k m hn4 hk4 hk13 hkn (by omega) hm_hi

private lemma H0_surj_aug (n k m : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n)
    (h5n : ¬ m ≤ 5 * n) (hmnk : m ≤ n * k) :
    ∃ p : Fin n × Fin n, ∃ x : ℤ, H0 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set q := n / 4
  set t := (k - 5) / 4
  have hnq : n = 4 * q ∧ h = 2 * q ∧ k = 4 * t + 5 ∧ 2 ≤ t := by omega
  set i := (m - 5 * n - 1) / (4 * n) + 1
  set u := (m - 5 * n - 1) % (4 * n)
  have hmu : m = n + 4 * n * i + 1 + u ∧ 1 ≤ i ∧ i ≤ t ∧ u < 4 * n := by
    have hdiv := Nat.div_add_mod (m - 5 * n - 1) (4 * n)
    have hmod := Nat.mod_lt (m - 5 * n - 1) (show 0 < 4 * n by omega)
    have hnk_eq : n * k = 4 * n * t + 5 * n := by rw [hnq.2.2.1]; ring
    have hi_le : (m - 5 * n - 1) / (4 * n) < t := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hmnk, hnk_eq, show m - 5 * n - 1 + 5 * n + 1 = m by omega]
    have hi1 : 1 ≤ i ∧ i ≤ t := ⟨Nat.succ_le_succ (Nat.zero_le _), hi_le⟩
    refine ⟨?_, hi1.1, hi1.2, hmod⟩
    have h1 : m - 5 * n - 1 = 4 * n * (i - 1) + u := by
      dsimp only [i, u]; rw [Nat.add_sub_cancel]; exact hdiv.symm
    have hi_sub : i = (i - 1) + 1 := by omega
    calc m = (m - 5 * n - 1) + 5 * n + 1 := by omega
      _ = (4 * n * (i - 1) + u) + 5 * n + 1 := by rw [h1]
      _ = n + 4 * n * ((i - 1) + 1) + 1 + u := by ring
      _ = n + 4 * n * i + 1 + u := by rw [← hi_sub]
  have mk_aug : ∀ d c1 : ℕ, 1 ≤ c1 → c1 ≤ n →
      ((3 ≤ d ∧ d ≤ 2 * t + 2) ∨ (h + 1 ≤ d ∧ d ≤ h + 2 * t)) →
      let r1 := ((c1 - 1 + d) % n) + 1
      H0Base n r1 c1 = none ∧ (r1 + n - c1) % n = d := by
    intro d c1 hc1 hcu hd_rng
    have hd_eq : (((c1 - 1 + d) % n) + 1 + n - c1) % n = d :=
      mod_diag_row hc1 hcu (by rcases hd_rng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    refine ⟨?_, hd_eq⟩
    cases hB : H0Base n (((c1 - 1 + d) % n) + 1) c1 with
    | none => rfl
    | some _ =>
      have hb := (H0Base_isSome_iff n (((c1 - 1 + d) % n) + 1) c1 hn hn4 ⟨by omega, by have := Nat.mod_lt (c1 - 1 + d) (show 0 < n by omega); omega⟩ ⟨hc1, hcu⟩).mp (by rw [hB]; rfl)
      dsimp only at hb; rw [hd_eq] at hb
      rcases hd_rng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hu0 : u % 4 = 0
  · set c1 := u / 4 + 1
    set d := 2 * i + 1
    have ⟨hnb, hdeq⟩ := mk_aug d c1 (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
    refine ⟨(⟨((c1 - 1 + d) % n), Nat.mod_lt _ (by omega)⟩, ⟨c1 - 1, by omega⟩), -(m : ℤ), ?_, by omega⟩
    dsimp only [H0, H0Raw]
    rw [show c1 - 1 + 1 = c1 by omega, hnb, hdeq, if_pos (by omega), if_pos (by omega)]
    rw [show (d - 1) / 2 = i by omega]
    have hm_eq : m = n + 4 * n * i + 1 + 4 * (c1 - 1) := by dsimp only [c1]; omega
    rw [hm_eq]; push_cast; ring
  · by_cases hu1 : u % 4 = 1
    · set j := (u - 1) / 4
      set c1 := ((h + 2 + j) % n) + 1
      set d := h + 2 * i - 1
      have hc1_le : c1 ≤ n := by have := Nat.mod_lt (h + 2 + j) (show 0 < n by omega); omega
      have ⟨hnb, hdeq⟩ := mk_aug d c1 (by omega) hc1_le (Or.inr ⟨by omega, by omega⟩)
      refine ⟨(⟨((c1 - 1 + d) % n), Nat.mod_lt _ (by omega)⟩, ⟨c1 - 1, by omega⟩), (m : ℤ), ?_, by omega⟩
      dsimp only [H0, H0Raw]
      rw [show c1 - 1 + 1 = c1 by omega, hnb, hdeq, if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      have hj_back : (c1 + n - h - 3) % n = j := by
        dsimp only [c1]
        rw [show ((h + 2 + j) % n) + 1 + n - h - 3 = (h + 2 + j) % n + (n - h - 2) by omega,
            Nat.mod_add_mod, show h + 2 + j + (n - h - 2) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [show (d - h + 1) / 2 = i by omega, hj_back]
      have hm_eq : m = n + 4 * n * i + 2 + 4 * j := by dsimp only [j]; omega
      rw [hm_eq]; push_cast; ring
    · by_cases hu2 : u % 4 = 2
      · set c1 := (u - 2) / 4 + 1
        set d := 2 * i + 2
        have ⟨hnb, hdeq⟩ := mk_aug d c1 (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
        refine ⟨(⟨((c1 - 1 + d) % n), Nat.mod_lt _ (by omega)⟩, ⟨c1 - 1, by omega⟩), (m : ℤ), ?_, by omega⟩
        dsimp only [H0, H0Raw]
        rw [show c1 - 1 + 1 = c1 by omega, hnb, hdeq, if_pos (by omega), if_neg (by omega)]
        rw [show (d - 2) / 2 = i by omega]
        have hm_eq : m = n + 4 * n * i + 3 + 4 * (c1 - 1) := by dsimp only [c1]; omega
        rw [hm_eq]; push_cast; ring
      · set j := (u - 3) / 4
        set c1 := ((h + 2 + j) % n) + 1
        set d := h + 2 * i
        have hc1_le : c1 ≤ n := by have := Nat.mod_lt (h + 2 + j) (show 0 < n by omega); omega
        have ⟨hnb, hdeq⟩ := mk_aug d c1 (by omega) hc1_le (Or.inr ⟨by omega, by omega⟩)
        refine ⟨(⟨((c1 - 1 + d) % n), Nat.mod_lt _ (by omega)⟩, ⟨c1 - 1, by omega⟩), -(m : ℤ), ?_, by omega⟩
        dsimp only [H0, H0Raw]
        rw [show c1 - 1 + 1 = c1 by omega, hnb, hdeq, if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        have hj_back : (c1 + n - h - 3) % n = j := by
          dsimp only [c1]
          rw [show ((h + 2 + j) % n) + 1 + n - h - 3 = (h + 2 + j) % n + (n - h - 2) by omega,
              Nat.mod_add_mod, show h + 2 + j + (n - h - 2) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [show (d - h) / 2 = i by omega, hj_back]
        have hm_eq : m = n + 4 * n * i + 4 + 4 * j := by dsimp only [j]; omega
        rw [hm_eq]; push_cast; ring

private lemma H0_surj_base_mid (n k m : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n)
    (hlo : 2 * n < m) (hhi : m ≤ 3 * n + 1) :
    ∃ p : Fin n × Fin n, ∃ x : ℤ, H0 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set q := n / 4
  have mk_base : ∀ r1 c1 : ℕ, 1 ≤ r1 → r1 ≤ n → 1 ≤ c1 → c1 ≤ n →
      ∀ x : ℤ, H0Base n r1 c1 = some x → x.natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 c1 hr1 hru hc1 hcu x hx habs
    refine ⟨(⟨r1 - 1, by omega⟩, ⟨c1 - 1, by omega⟩), x, ?_, habs⟩
    dsimp only [H0, H0Raw]
    rw [show r1 - 1 + 1 = r1 by omega, show c1 - 1 + 1 = c1 by omega, hx]
  have try_d0 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then 3 * (n : ℤ) - 2
       else if r1 ≤ h then
         if r1 % 2 = 0 then -(4 * (n : ℤ) - 1) - (((r1 - 2) / 2 : ℕ) : ℤ)
         else -(3 * (n : ℤ) + 2) - (((r1 - 3) / 2 : ℕ) : ℤ)
       else if r1 ≤ n - 2 then
         if (r1 - h) % 2 = 1 then -(4 * (n : ℤ) - (q : ℤ) - 2) + (((r1 - h - 1) / 2 : ℕ) : ℤ)
         else -(5 * (n : ℤ) - (q : ℤ) - 4) + (((r1 - h - 2) / 2 : ℕ) : ℤ)
       else if r1 = n - 1 then -3 * (n : ℤ) + 1
       else 2 * (n : ℤ) - 1).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    refine mk_base r1 r1 hr1 hru hr1 hru _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_zero, if_pos rfl]
  have try_dh1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then -(3 * (n : ℤ) - 3)
       else if r1 ≤ h - 1 then -(3 * (n : ℤ) - 3) + 2 * ((r1 - 1 : ℕ) : ℤ)
       else if r1 = h then -2 * (n : ℤ) + 2
       else if r1 ≤ n - 2 then -(n : ℤ) - 2 * ((r1 - h - 1 : ℕ) : ℤ)
       else if r1 = n - 1 then 5 * (n : ℤ)
       else -2 * (n : ℤ) + 3).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    have hcu : 1 ≤ ((r1 - 1 + n - (h - 1)) % n) + 1 ∧ ((r1 - 1 + n - (h - 1)) % n) + 1 ≤ n :=
      ⟨by omega, by have := Nat.mod_lt (r1 - 1 + n - (h - 1)) (show 0 < n by omega); omega⟩
    refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_col hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have try_dh : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
      (if r1 = 1 then -3 * (n : ℤ) - 1
       else if r1 ≤ h - 1 then (3 * (n : ℤ) - 4) - 2 * ((r1 - 2 : ℕ) : ℤ)
       else if r1 = h then -3 * (n : ℤ)
       else if r1 ≤ n - 1 then ((n : ℤ) - 1) + 2 * ((r1 - h - 1 : ℕ) : ℤ)
       else -5 * (n : ℤ) + 1).natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 hr1 hru habs
    have hcu : 1 ≤ ((r1 - 1 + n - h) % n) + 1 ∧ ((r1 - 1 + n - h) % n) + 1 ≤ n :=
      ⟨by omega, by have := Nat.mod_lt (r1 - 1 + n - h) (show 0 < n by omega); omega⟩
    refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
    unfold H0Base; dsimp only; rw [mod_diag_col hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  by_cases i11 : m ≤ 3 * n - 3
  · by_cases hodd : m % 2 = 1
    · exact try_dh1 (1 + (3 * n - 3 - m) / 2) (by omega) (by omega) (by split_ifs <;> omega)
    · exact try_dh (2 + (3 * n - 4 - m) / 2) (by omega) (by omega) (by split_ifs <;> omega)
  · by_cases i12 : m = 3 * n - 2
    · exact try_d0 1 (by omega) (by omega) (by split_ifs <;> omega)
    · by_cases i13 : m = 3 * n - 1
      · exact try_d0 (n - 1) (by omega) (by omega) (by split_ifs <;> omega)
      · by_cases i14 : m = 3 * n
        · exact try_dh h (by omega) (by omega) (by split_ifs <;> omega)
        · exact try_dh 1 (by omega) (by omega) (by split_ifs <;> omega)

private lemma H0_surj (n k : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1) (hk13 : 13 ≤ k) (hkn : k < n) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n * k → ∃ p : Fin n × Fin n, ∃ x : ℤ, H0 n k p.1 p.2 = some x ∧ x.natAbs = m := by
  intro m hm1 hmnk
  have hn : 16 ≤ n := by omega
  set h := n / 2
  set q := n / 4
  set t := (k - 5) / 4
  have hnq : n = 4 * q ∧ h = 2 * q ∧ k = 4 * t + 5 ∧ 2 ≤ t := by omega
  have mk_base : ∀ r1 c1 : ℕ, 1 ≤ r1 → r1 ≤ n → 1 ≤ c1 → c1 ≤ n →
      ∀ x : ℤ, H0Base n r1 c1 = some x → x.natAbs = m →
      ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
    intro r1 c1 hr1 hru hc1 hcu x hx habs
    refine ⟨(⟨r1 - 1, by omega⟩, ⟨c1 - 1, by omega⟩), x, ?_, habs⟩
    dsimp only [H0, H0Raw]
    rw [show r1 - 1 + 1 = r1 by omega, show c1 - 1 + 1 = c1 by omega, hx]
  by_cases h5n : m ≤ 5 * n
  · have try_d0 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
        (if r1 = 1 then 3 * (n : ℤ) - 2
         else if r1 ≤ h then
           if r1 % 2 = 0 then -(4 * (n : ℤ) - 1) - (((r1 - 2) / 2 : ℕ) : ℤ)
           else -(3 * (n : ℤ) + 2) - (((r1 - 3) / 2 : ℕ) : ℤ)
         else if r1 ≤ n - 2 then
           if (r1 - h) % 2 = 1 then -(4 * (n : ℤ) - (q : ℤ) - 2) + (((r1 - h - 1) / 2 : ℕ) : ℤ)
           else -(5 * (n : ℤ) - (q : ℤ) - 4) + (((r1 - h - 2) / 2 : ℕ) : ℤ)
         else if r1 = n - 1 then -3 * (n : ℤ) + 1
         else 2 * (n : ℤ) - 1).natAbs = m →
        ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
      intro r1 hr1 hru habs
      refine mk_base r1 r1 hr1 hru hr1 hru _ ?_ habs
      unfold H0Base; dsimp only; rw [mod_diag_zero, if_pos rfl]
    have try_dn1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
        (if r1 = 1 then -((n : ℤ) - 2)
         else if r1 ≤ h - 1 then -((n : ℤ) - 2) + ((r1 - 1 : ℕ) : ℤ)
         else if r1 = h then 5 * (n : ℤ) - 3
         else if r1 ≤ n - 3 then ((h : ℤ) - 2) - ((r1 - h - 1 : ℕ) : ℤ)
         else if r1 = n - 2 then -(h : ℤ) + 1
         else if r1 = n - 1 then -2 * (n : ℤ) + 4
         else 1).natAbs = m →
        ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
      intro r1 hr1 hru habs
      have hcu : 1 ≤ (r1 % n) + 1 ∧ (r1 % n) + 1 ≤ n := ⟨by omega, by have := Nat.mod_lt r1 (show 0 < n by omega); omega⟩
      refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
      unfold H0Base; dsimp only; rw [mod_diag_pred hr1 hru (by omega), if_neg (by omega), if_pos rfl]
    have try_dn2 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
        (if r1 = 1 then 4 * (n : ℤ) - 2
         else if r1 ≤ h - 1 then
           if r1 % 2 = 0 then 5 * (n : ℤ) - 5 - (((r1 - 2) / 2 : ℕ) : ℤ)
           else 4 * (n : ℤ) - 2 - (((r1 - 1) / 2 : ℕ) : ℤ)
         else if r1 = h then 4 * (n : ℤ) + (q : ℤ) - 1
         else if r1 ≤ n - 3 then
           if (r1 - h) % 2 = 1 then 3 * (n : ℤ) + (q : ℤ) + 1 + (((r1 - h - 1) / 2 : ℕ) : ℤ)
           else 4 * (n : ℤ) + (q : ℤ) - 1 + (((r1 - h) / 2 : ℕ) : ℤ)
         else if r1 = n - 2 then 5 * (n : ℤ) - 2
         else if r1 = n - 1 then -2 * (n : ℤ)
         else 5 * (n : ℤ) - 4).natAbs = m →
        ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
      intro r1 hr1 hru habs
      have hcu : 1 ≤ ((r1 + 1) % n) + 1 ∧ ((r1 + 1) % n) + 1 ≤ n := ⟨by omega, by have := Nat.mod_lt (r1 + 1) (show 0 < n by omega); omega⟩
      refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
      unfold H0Base; dsimp only; rw [mod_diag_pred2 hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have try_dh1 : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
        (if r1 = 1 then -(3 * (n : ℤ) - 3)
         else if r1 ≤ h - 1 then -(3 * (n : ℤ) - 3) + 2 * ((r1 - 1 : ℕ) : ℤ)
         else if r1 = h then -2 * (n : ℤ) + 2
         else if r1 ≤ n - 2 then -(n : ℤ) - 2 * ((r1 - h - 1 : ℕ) : ℤ)
         else if r1 = n - 1 then 5 * (n : ℤ)
         else -2 * (n : ℤ) + 3).natAbs = m →
        ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
      intro r1 hr1 hru habs
      have hcu : 1 ≤ ((r1 - 1 + n - (h - 1)) % n) + 1 ∧ ((r1 - 1 + n - (h - 1)) % n) + 1 ≤ n :=
        ⟨by omega, by have := Nat.mod_lt (r1 - 1 + n - (h - 1)) (show 0 < n by omega); omega⟩
      refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
      unfold H0Base; dsimp only; rw [mod_diag_col hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have try_dh : ∀ r1 : ℕ, 1 ≤ r1 → r1 ≤ n →
        (if r1 = 1 then -3 * (n : ℤ) - 1
         else if r1 ≤ h - 1 then (3 * (n : ℤ) - 4) - 2 * ((r1 - 2 : ℕ) : ℤ)
         else if r1 = h then -3 * (n : ℤ)
         else if r1 ≤ n - 1 then ((n : ℤ) - 1) + 2 * ((r1 - h - 1 : ℕ) : ℤ)
         else -5 * (n : ℤ) + 1).natAbs = m →
        ∃ p : Fin n × Fin n, ∃ y : ℤ, H0 n k p.1 p.2 = some y ∧ y.natAbs = m := by
      intro r1 hr1 hru habs
      have hcu : 1 ≤ ((r1 - 1 + n - h) % n) + 1 ∧ ((r1 - 1 + n - h) % n) + 1 ≤ n :=
        ⟨by omega, by have := Nat.mod_lt (r1 - 1 + n - h) (show 0 < n by omega); omega⟩
      refine mk_base r1 _ hr1 hru hcu.1 hcu.2 _ ?_ habs
      unfold H0Base; dsimp only; rw [mod_diag_col hr1 hru (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    -- Dispatch `m ∈ [1..5n]` into exact disjoint intervals!
    by_cases i1 : m = 1
    · exact try_dn1 n (by omega) le_rfl (by split_ifs <;> omega)
    · by_cases i2 : m ≤ h - 2
      · exact try_dn1 (h + 1 + (h - 2 - m)) (by omega) (by omega) (by split_ifs <;> omega)
      · by_cases i3 : m = h - 1
        · exact try_dn1 (n - 2) (by omega) (by omega) (by split_ifs <;> omega)
        · by_cases i4 : m ≤ n - 2
          · exact try_dn1 (n - 1 - m) (by omega) (by omega) (by split_ifs <;> omega)
          · by_cases i5 : m ≤ 2 * n - 5
            · by_cases hev : m % 2 = 1
              · exact try_dh (h + 1 + (m - (n - 1)) / 2) (by omega) (by omega) (by split_ifs <;> omega)
              · exact try_dh1 (h + 1 + (m - n) / 2) (by omega) (by omega) (by split_ifs <;> omega)
            · by_cases i6 : m = 2 * n - 4
              · exact try_dn1 (n - 1) (by omega) (by omega) (by split_ifs <;> omega)
              · by_cases i7 : m = 2 * n - 3
                · exact try_dh1 n (by omega) le_rfl (by split_ifs <;> omega)
                · by_cases i8 : m = 2 * n - 2
                  · exact try_dh1 h (by omega) (by omega) (by split_ifs <;> omega)
                  · by_cases i9 : m = 2 * n - 1
                    · exact try_d0 n (by omega) le_rfl (by split_ifs <;> omega)
                    · by_cases i10 : m = 2 * n
                      · exact try_dn2 (n - 1) (by omega) (by omega) (by split_ifs <;> omega)
                      · by_cases i_mid : m ≤ 3 * n + 1
                        · exact H0_surj_base_mid n k m hn4 hk4 hk13 hkn (by omega) i_mid
                        · exact H0_surj_base_hi n k m hn4 hk4 hk13 hkn (by omega) h5n
  · exact H0_surj_aug n k m hn4 hk4 hk13 hkn h5n hmnk

private theorem H0_isGloballySimpleIntHeffter (n k : ℕ) (hn4 : n % 4 = 0) (hk4 : k % 4 = 1)
    (hk13 : 13 ≤ k) (hkn : k < n) :
    IsGloballySimpleIntHeffter n k (H0 n k) := by
  have hrow_card : ∀ r : Fin n, (Finset.univ.filter fun c : Fin n => (H0 n k r c).isSome).card = k := by
    intro r
    rw [card_isSome_eq_length_filterMap]
    have hrot := H0_row_filterMap_rotate n k hn4 hk4 hk13 hkn r
    have hlen_eq : ((List.finRange n).filterMap fun c => H0 n k r c).length = (H0RowList n k (r.val + 1)).length := by
      rw [← hrot, filterMap_rotate, List.length_rotate]
    rw [hlen_eq]
    exact (H0RowList_props n k (r.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩).1
  have hcol_card : ∀ c : Fin n, (Finset.univ.filter fun r : Fin n => (H0 n k r c).isSome).card = k := by
    intro c
    rw [card_isSome_eq_length_filterMap]
    have hrot := H0_col_filterMap_rotate n k hn4 hk4 hk13 hkn c
    have hlen_eq : ((List.finRange n).filterMap fun r => H0 n k r c).length = (H0ColList n k (c.val + 1)).length := by
      rw [← hrot, filterMap_rotate, List.length_rotate]
    rw [hlen_eq]
    exact (H0ColList_props n k (c.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩).1
  have hbnd := H0_bounds n k hn4 hk4 hk13 hkn
  have hsurj := H0_surj n k hn4 hk4 hk13 hkn
  have huniq := support_unique_of_surj n k (H0 n k) hrow_card hbnd hsurj
  have hrow_sum : ∀ r : Fin n, (∑ c : Fin n, (H0 n k r c).getD 0) = 0 := by
    intro r
    rw [sum_getD_eq_sum_filterMap]
    have hrot := H0_row_filterMap_rotate n k hn4 hk4 hk13 hkn r
    have hsum_eq : ((List.finRange n).filterMap fun c => H0 n k r c).sum = (H0RowList n k (r.val + 1)).sum := by
      rw [← hrot, filterMap_rotate]; exact (List.rotate_perm _ _).sum_eq.symm
    rw [hsum_eq]
    exact (H0RowList_props n k (r.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩).2.1
  have hcol_sum : ∀ c : Fin n, (∑ r : Fin n, (H0 n k r c).getD 0) = 0 := by
    intro c
    rw [sum_getD_eq_sum_filterMap]
    have hrot := H0_col_filterMap_rotate n k hn4 hk4 hk13 hkn c
    have hsum_eq : ((List.finRange n).filterMap fun r => H0 n k r c).sum = (H0ColList n k (c.val + 1)).sum := by
      rw [← hrot, filterMap_rotate]; exact (List.rotate_perm _ _).sum_eq.symm
    rw [hsum_eq]
    exact (H0ColList_props n k (c.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩).2.1
  have hrow_nodup : ∀ r : Fin n, (partialSumsMod (2 * n * k + 1) ((List.finRange n).filterMap fun c => H0 n k r c)).Nodup := by
    intro r
    have hrot := H0_row_filterMap_rotate n k hn4 hk4 hk13 hkn r
    have hprops := H0RowList_props n k (r.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩
    rw [filterMap_rotate] at hrot
    have hsum0 : ((List.finRange n).filterMap fun c => H0 n k r c).sum = 0 := by
      rw [← sum_getD_eq_sum_filterMap]; exact hrow_sum r
    exact partialSumsMod_of_rotate (2 * n * k + 1) _ hsum0 _ (by rw [hrot]; exact hprops.2.2)
  have hcol_nodup : ∀ c : Fin n, (partialSumsMod (2 * n * k + 1) ((List.finRange n).filterMap fun r => H0 n k r c)).Nodup := by
    intro c
    have hrot := H0_col_filterMap_rotate n k hn4 hk4 hk13 hkn c
    have hprops := H0ColList_props n k (c.val + 1) hn4 hk4 hk13 hkn ⟨by omega, by omega⟩
    rw [filterMap_rotate] at hrot
    have hsum0 : ((List.finRange n).filterMap fun r => H0 n k r c).sum = 0 := by
      rw [← sum_getD_eq_sum_filterMap]; exact hcol_sum c
    exact partialSumsMod_of_rotate (2 * n * k + 1) _ hsum0 _ (by rw [hrot]; exact hprops.2.2)
  exact ⟨hrow_card, hcol_card, hbnd, huniq, hrow_sum, hcol_sum, hrow_nodup, hcol_nodup⟩

end OMA.P_arxiv_2604_20252

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_20252.main := by
  intro n k hn4 hk4 hk13 hkn
  rcases hn4 with h3 | h0
  · exact ⟨OMA.P_arxiv_2604_20252.H3 n k, OMA.P_arxiv_2604_20252.H3_isGloballySimpleIntHeffter n k h3 hk4 hk13 hkn⟩
  · exact ⟨OMA.P_arxiv_2604_20252.H0 n k, OMA.P_arxiv_2604_20252.H0_isGloballySimpleIntHeffter n k h0 hk4 hk13 hkn⟩
