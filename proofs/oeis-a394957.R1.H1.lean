import OMAReductions.R_oeis_a394957_R1

/-!
# Step H1 of oeis-a394957.R1: non-maximal Pascal row sumsets for `n ≤ 400`

For each `n ≤ 400` outside `{6, 7, 19, 52} ∪ {d^2 - 4, d^2 - 3, d^2 - 2 : 4 ≤ d ≤ 20}`, we verify
that the strictly decreasing half-row `[C(n, ⌊n/2⌋), …, C(n, 0)]` contains no four values
`a > b ≥ c > d` with `a + d = b + c` using a structural two-pointer checker in the kernel.
Since `C(n, ·)` is strictly increasing on `[0, ⌊n/2⌋]`, any collision among pairs `i ≤ j ≤ ⌊n/2⌋`
produces such a quadruple, so `(sumset n).card = (⌊n/2⌋ + 2).choose 2`.
-/

-- Credit: @Jakeybakeypants

namespace OMA.P_oeis_a394957_R1_H1

open OMA.S_oeis_a394957 OMA.R_oeis_a394957_R1

def halfRowAux (n : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, cur, acc =>
    let nxt := (cur * (n - k)) / (k + 1)
    halfRowAux n steps (k + 1) nxt (nxt :: acc)

def halfRowRev (n : ℕ) : List ℕ :=
  halfRowAux n (n / 2) 0 1 [1]

def noDiffAux (diff : ℕ) (c : ℕ) (next : List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    let dd := d + diff
    if Nat.ble c dd then
      if Nat.beq c dd then false
      else noDiffAux diff c next ds
    else next (d :: ds)

def noDiff (diff : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | c :: cs, dk =>
    if Nat.ble c diff then true
    else noDiffAux diff c (noDiff diff cs) dk

def checkPairs (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs =>
    if Nat.ble (b + b) a then true
    else noDiff (a - b) (b :: bs) bs && checkPairs a bs

def checkList : List ℕ → Bool
  | [] => true
  | a :: as => checkPairs a as && checkList as

def isExcluded (n : ℕ) : Bool :=
  Nat.beq n 6 || Nat.beq n 7 || Nat.beq n 19 || Nat.beq n 52 ||
  ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ).any
    (fun d => let sq := d * d; Nat.beq (n + 4) sq || Nat.beq (n + 3) sq || Nat.beq (n + 2) sq)

def checkRow (n : ℕ) : Bool :=
  isExcluded n || checkList (halfRowRev n)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c01 : (List.range' 0 120).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c02 : (List.range' 120 40).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c03 : (List.range' 160 30).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c04 : (List.range' 190 25).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c05 : (List.range' 215 20).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c06 : (List.range' 235 20).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c07 : (List.range' 255 18).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c08 : (List.range' 273 16).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c09 : (List.range' 289 14).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c10 : (List.range' 303 13).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c11 : (List.range' 316 12).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c12 : (List.range' 328 12).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c13 : (List.range' 340 11).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c14 : (List.range' 351 10).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c15 : (List.range' 361 10).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c16 : (List.range' 371 10).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c17 : (List.range' 381 10).all checkRow = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem check_c18 : (List.range' 391 10).all checkRow = true := by decide +kernel

private lemma halfRowAux_eq (n : ℕ) : ∀ steps k acc, k + steps ≤ n →
    halfRowAux n steps k (n.choose k) acc =
      ((List.range' (k + 1) steps).map (Nat.choose n)).reverse ++ acc := by
  intro steps
  induction steps with
  | zero => intro k acc _; simp [halfRowAux]
  | succ steps ih =>
    intro k acc hle
    simp only [halfRowAux]
    have hnxt : n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
      rw [← Nat.choose_succ_right_eq n k, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    rw [hnxt, ih (k + 1) (n.choose (k + 1) :: acc) (by omega)]
    simp only [List.range'_succ, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private lemma halfRowRev_eq (n : ℕ) :
    halfRowRev n = ((List.range (n / 2 + 1)).map (Nat.choose n)).reverse := by
  unfold halfRowRev
  have h0 : halfRowAux n (n / 2) 0 1 [1] = halfRowAux n (n / 2) 0 (n.choose 0) [n.choose 0] := by
    simp
  rw [h0, halfRowAux_eq n (n / 2) 0 [n.choose 0] (by omega)]
  have hr : List.range (n / 2 + 1) = 0 :: List.range' 1 (n / 2) := by
    rw [List.range_eq_range', List.range'_succ]
  rw [hr, List.map_cons, List.reverse_cons]

private lemma choose_lt_succ_of_lt_half {n k : ℕ} (hk : k < n / 2) :
    n.choose k < n.choose (k + 1) := by
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hmul := Nat.choose_succ_right_eq n k
  have hlt : k + 1 < n - k := by omega
  have h1 : n.choose k * (k + 1) < n.choose k * (n - k) :=
    Nat.mul_lt_mul_of_pos_left hlt hpos
  rw [← hmul] at h1
  exact Nat.lt_of_mul_lt_mul_right h1

private lemma choose_strictMono_half {n i j : ℕ} (hij : i < j) (hj : j ≤ n / 2) :
    n.choose i < n.choose j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with h | rfl
    · exact (ih h (by omega)).trans (choose_lt_succ_of_lt_half (by omega))
    · exact choose_lt_succ_of_lt_half (by omega)

private lemma pairwise_halfRowRev (n : ℕ) : (halfRowRev n).Pairwise (· > ·) := by
  rw [halfRowRev_eq, List.pairwise_reverse, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro a b ha hb hab
  rw [List.mem_range] at ha hb
  exact choose_strictMono_half hab (by omega)

private lemma pos_halfRowRev (n : ℕ) : ∀ x ∈ halfRowRev n, 0 < x := by
  rw [halfRowRev_eq]
  intro x hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  rw [List.mem_range] at hk
  exact Nat.choose_pos (by omega)

private lemma mem_halfRowRev {n i : ℕ} (hi : i ≤ n / 2) : n.choose i ∈ halfRowRev n := by
  rw [halfRowRev_eq, List.mem_reverse, List.mem_map]
  exact ⟨i, List.mem_range.mpr (by omega), rfl⟩

private lemma noDiff_sound (diff : ℕ) : ∀ (ci ck : List ℕ),
    ci.Pairwise (· ≥ ·) → ck.Pairwise (· ≥ ·) → (∀ d ∈ ck, 0 < d) →
    noDiff diff ci ck = true → ∀ c ∈ ci, ∀ d ∈ ck, c ≠ d + diff := by
  intro ci
  induction ci with
  | nil => intro _ _ _ _ _ _ hc; simp at hc
  | cons c cs ih_ci =>
    intro ck hci hck hpos hok
    have hcs_ge : ∀ c' ∈ cs, c ≥ c' := (List.pairwise_cons.mp hci).1
    have hcs_pw : cs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hci).2
    simp only [noDiff] at hok
    cases hle1 : Nat.ble c diff
    · simp only [hle1, Bool.false_eq_true, ↓reduceIte] at hok
      induction ck with
      | nil => intro _ _ _ hd; simp at hd
      | cons d ds ih_ck =>
        have hds_ge : ∀ d' ∈ ds, d ≥ d' := (List.pairwise_cons.mp hck).1
        have hds_pw : ds.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hck).2
        simp only [noDiffAux] at hok
        cases hle2 : Nat.ble c (d + diff)
        · simp only [hle2, Bool.false_eq_true, ↓reduceIte] at hok
          have hgt : d + diff < c := by
            have hnot : ¬ c ≤ d + diff := by rw [← Nat.ble_eq, hle2]; decide
            omega
          have hrec := ih_ci (d :: ds) hcs_pw hck hpos hok
          intro c' hc' d' hd'
          rcases List.mem_cons.mp hc' with rfl | hc's
          · have hd'_le : d' ≤ d := by
              rcases List.mem_cons.mp hd' with rfl | hd's
              · exact le_rfl
              · exact hds_ge d' hd's
            omega
          · exact hrec c' hc's d' hd'
        · simp only [hle2, ↓reduceIte] at hok
          cases heq : Nat.beq c (d + diff)
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hok
            have hlt : c < d + diff := by
              have h1 : c ≤ d + diff := Nat.ble_eq.mp hle2
              have h2 : c ≠ d + diff := by
                intro h; exact Bool.false_ne_true (heq ▸ Nat.beq_eq.mpr h)
              omega
            have hrec := ih_ck hds_pw (fun x hx => hpos x (List.mem_cons_of_mem d hx)) hok
            intro c' hc' d' hd'
            rcases List.mem_cons.mp hd' with rfl | hd's
            · have hc'_le : c' ≤ c := by
                rcases List.mem_cons.mp hc' with rfl | hc's
                · exact le_rfl
                · exact hcs_ge c' hc's
              omega
            · exact hrec c' hc' d' hd's
          · simp [heq] at hok
    · have hcd : c ≤ diff := Nat.ble_eq.mp hle1
      intro c' hc' d' hd'
      have hc'_le : c' ≤ c := by
        rcases List.mem_cons.mp hc' with rfl | hc's
        · exact le_rfl
        · exact hcs_ge c' hc's
      have hd'_pos : 0 < d' := hpos d' hd'
      omega

private lemma checkPairs_sound (a : ℕ) : ∀ (as : List ℕ),
    as.Pairwise (· > ·) → (∀ x ∈ as, 0 < x) → checkPairs a as = true →
    ∀ b ∈ as, ∀ c ∈ as, ∀ d ∈ as, a > b → b ≥ c → c > d → a + d ≠ b + c := by
  intro as
  induction as with
  | nil => intro _ _ _ _ hb; simp at hb
  | cons b bs ih =>
    intro has hpos hok
    have hbs_gt : ∀ x ∈ bs, b > x := (List.pairwise_cons.mp has).1
    have hbs_pw : bs.Pairwise (· > ·) := (List.pairwise_cons.mp has).2
    simp only [checkPairs] at hok
    cases h2b : Nat.ble (b + b) a
    · simp only [h2b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      have hnd := noDiff_sound (a - b) (b :: bs) bs
        (has.imp fun h => le_of_lt h) (hbs_pw.imp fun h => le_of_lt h)
        (fun x hx => hpos x (List.mem_cons_of_mem b hx)) hok.1
      have hrec := ih hbs_pw (fun x hx => hpos x (List.mem_cons_of_mem b hx)) hok.2
      intro b' hb' c' hc' d' hd' hab hbc hcd
      rcases List.mem_cons.mp hb' with rfl | hb's
      · have hd's : d' ∈ bs := (List.mem_cons.mp hd').resolve_left (by omega)
        have hneq := hnd c' hc' d' hd's
        omega
      · have hb'_lt : b' < b := hbs_gt b' hb's
        have hc's : c' ∈ bs := (List.mem_cons.mp hc').resolve_left (by omega)
        have hd's : d' ∈ bs := (List.mem_cons.mp hd').resolve_left (by omega)
        exact hrec b' hb's c' hc's d' hd's hab hbc hcd
    · have hle : b + b ≤ a := Nat.ble_eq.mp h2b
      intro b' hb' c' hc' d' hd' _ _ _
      have hb'_le : b' ≤ b := by
        rcases List.mem_cons.mp hb' with rfl | hb's
        · exact le_rfl
        · exact le_of_lt (hbs_gt b' hb's)
      have hc'_le : c' ≤ b := by
        rcases List.mem_cons.mp hc' with rfl | hc's
        · exact le_rfl
        · exact le_of_lt (hbs_gt c' hc's)
      have hd'_pos : 0 < d' := hpos d' hd'
      omega

private lemma checkList_sound : ∀ (xs : List ℕ),
    xs.Pairwise (· > ·) → (∀ x ∈ xs, 0 < x) → checkList xs = true →
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d ∈ xs, a > b → b ≥ c → c > d → a + d ≠ b + c := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ ha; simp at ha
  | cons x xs ih =>
    intro hxs hpos hok
    have hxs_gt : ∀ y ∈ xs, x > y := (List.pairwise_cons.mp hxs).1
    have hxs_pw : xs.Pairwise (· > ·) := (List.pairwise_cons.mp hxs).2
    simp only [checkList, Bool.and_eq_true] at hok
    intro a ha b hb c hc d hd hab hbc hcd
    rcases List.mem_cons.mp ha with rfl | has
    · have hbs : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by omega)
      have hcs : c ∈ xs := (List.mem_cons.mp hc).resolve_left (by omega)
      have hds : d ∈ xs := (List.mem_cons.mp hd).resolve_left (by omega)
      exact checkPairs_sound a xs hxs_pw (fun y hy => hpos y (List.mem_cons_of_mem a hy)) hok.1
        b hbs c hcs d hds hab hbc hcd
    · have hax : a < x := hxs_gt a has
      have hbs : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by omega)
      have hcs : c ∈ xs := (List.mem_cons.mp hc).resolve_left (by omega)
      have hds : d ∈ xs := (List.mem_cons.mp hd).resolve_left (by omega)
      exact ih hxs_pw (fun y hy => hpos y (List.mem_cons_of_mem x hy)) hok.2
        a has b hbs c hcs d hds hab hbc hcd

private lemma maximal_of_checkList {n : ℕ} (hok : checkList (halfRowRev n) = true) :
    ¬ (sumset n).card < (n / 2 + 2).choose 2 := by
  have hno := checkList_sound (halfRowRev n) (pairwise_halfRowRev n) (pos_halfRowRev n) hok
  have hinj : Set.InjOn (fun ij : ℕ × ℕ => n.choose ij.1 + n.choose ij.2)
      ((((Finset.range (n / 2 + 1)) ×ˢ (Finset.range (n / 2 + 1))).filter
        fun ij : ℕ × ℕ => ij.1 ≤ ij.2) : Set (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij hkl
    rcases lt_trichotomy j l with hjl | rfl | hlj
    · have hcj : n.choose j < n.choose l := choose_strictMono_half hjl (by omega)
      have hck : n.choose k < n.choose i := by omega
      have hci : n.choose i ≤ n.choose j := by
        rcases lt_or_eq_of_le hij.2 with h | rfl
        · exact le_of_lt (choose_strictMono_half h (by omega))
        · exact le_rfl
      exact (hno (n.choose l) (mem_halfRowRev (by omega)) (n.choose j) (mem_halfRowRev (by omega))
        (n.choose i) (mem_halfRowRev (by omega)) (n.choose k) (mem_halfRowRev (by omega))
        hcj hci hck (by omega)).elim
    · have hci : n.choose i = n.choose k := by omega
      have hik : i = k := by
        rcases lt_trichotomy i k with h | h | h
        · exact absurd (choose_strictMono_half (n := n) h (by omega)) (by omega)
        · exact h
        · exact absurd (choose_strictMono_half (n := n) h (by omega)) (by omega)
      subst hik
      rfl
    · have hcl : n.choose l < n.choose j := choose_strictMono_half hlj (by omega)
      have hci : n.choose i < n.choose k := by omega
      have hck : n.choose k ≤ n.choose l := by
        rcases lt_or_eq_of_le hkl.2 with h | rfl
        · exact le_of_lt (choose_strictMono_half h (by omega))
        · exact le_rfl
      exact (hno (n.choose j) (mem_halfRowRev (by omega)) (n.choose l) (mem_halfRowRev (by omega))
        (n.choose k) (mem_halfRowRev (by omega)) (n.choose i) (mem_halfRowRev (by omega))
        hcl hck hci (by omega)).elim
  have hcard : (sumset n).card = (n / 2 + 2).choose 2 := by
    unfold sumset
    rw [Finset.card_image_of_injOn hinj, dom_card]
  omega

private lemma excluded_of_isExcluded {n : ℕ} (h : isExcluded n = true) :
    n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2) := by
  simp only [isExcluded, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | ⟨d, hd, hsq⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · right; right; right; right
    have hd4 : 4 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    refine ⟨d, hd4, ?_⟩
    simpa only [sq, or_assoc] using hsq

private lemma chunk_ok {s len : ℕ} (h : (List.range' s len).all checkRow = true) :
    ∀ n, s ≤ n → n < s + len → checkRow n = true :=
  fun n h1 h2 => List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨h1, h2⟩)

private lemma chunk_join {a b c : ℕ}
    (h1 : ∀ n, a ≤ n → n < b → checkRow n = true)
    (h2 : ∀ n, b ≤ n → n < c → checkRow n = true) :
    ∀ n, a ≤ n → n < c → checkRow n = true := by
  intro n ha hc
  by_cases h : n < b
  · exact h1 n ha h
  · exact h2 n (by omega) hc

private lemma check_all_400 : ∀ n, 0 ≤ n → n < 401 → checkRow n = true :=
  chunk_join (chunk_join (chunk_join (chunk_join (chunk_join (chunk_join
    (chunk_join (chunk_join (chunk_join (chunk_join (chunk_join (chunk_join
    (chunk_join (chunk_join (chunk_join (chunk_join (chunk_join
      (chunk_ok check_c01) (chunk_ok check_c02)) (chunk_ok check_c03))
      (chunk_ok check_c04)) (chunk_ok check_c05)) (chunk_ok check_c06))
      (chunk_ok check_c07)) (chunk_ok check_c08)) (chunk_ok check_c09))
      (chunk_ok check_c10)) (chunk_ok check_c11)) (chunk_ok check_c12))
      (chunk_ok check_c13)) (chunk_ok check_c14)) (chunk_ok check_c15))
      (chunk_ok check_c16)) (chunk_ok check_c17)) (chunk_ok check_c18)

theorem H1_proof : OMA.R_oeis_a394957_R1.H1 := by
  intro n hn hlt
  have hrow : checkRow n = true := check_all_400 n (Nat.zero_le n) (by omega)
  simp only [checkRow, Bool.or_eq_true] at hrow
  rcases hrow with hex | hok
  · exact excluded_of_isExcluded hex
  · exact (maximal_of_checkList hok hlt).elim

end OMA.P_oeis_a394957_R1_H1

theorem OMA.solution : OMA.R_oeis_a394957_R1.H1 :=
  OMA.P_oeis_a394957_R1_H1.H1_proof
