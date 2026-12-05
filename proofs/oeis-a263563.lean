import OMAStatements.S_oeis_a263563

namespace OMA.P_oeis_a263563

open OMA.S_oeis_a263563

private def repunit : ℕ → ℕ
  | 0 => 0
  | n + 1 => 10 * repunit n + 1

private lemma repunit_pos : ∀ {n : ℕ}, 0 < n → 0 < repunit n
  | _ + 1, _ => by simp [repunit]

private lemma repunit_strictMono : StrictMono repunit := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [repunit]
  omega

private lemma digits_repunit (n : ℕ) : Nat.digits 10 (repunit n) = List.replicate n 1 := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    have h1 : repunit (n + 1) = 1 + 10 * repunit n := by simp [repunit]; omega
    rw [h1, Nat.digits_add 10 (by omega) 1 (repunit n) (by omega) (Or.inl (by omega)), ih]
    rfl

private lemma digs_repunit (n : ℕ) : digs (repunit n) = List.replicate n 1 := by
  simp [digs, digits_repunit, List.reverse_replicate]

private lemma ofDigits_replicate_one (n : ℕ) : Nat.ofDigits 10 (List.replicate n 1) = repunit n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    simp [List.replicate_succ, Nat.ofDigits, ih, repunit]
    omega

private lemma eq_repunit_of_digits_all_one (m : ℕ)
    (h : ∀ i < (digs m).length, (digs m).getD i 0 = 1) :
    m = repunit (digs m).length := by
  have hlist : digs m = List.replicate (digs m).length 1 := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have := h i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
  have hrev : Nat.digits 10 m = List.replicate (digs m).length 1 := by
    have h1 : (digs m).reverse = (List.replicate (digs m).length 1).reverse := congrArg List.reverse hlist
    simpa [digs, List.reverse_replicate] using h1
  calc m = Nat.ofDigits 10 (Nat.digits 10 m) := (Nat.ofDigits_digits 10 m).symm
    _ = Nat.ofDigits 10 (List.replicate (digs m).length 1) := by rw [hrev]
    _ = repunit (digs m).length := ofDigits_replicate_one _

private def b (k : ℕ) : ℕ :=
  if k ≤ 9 then k + 1 else repunit (k - 8)

private lemma b_eq_succ {k : ℕ} (hk : k ≤ 10) : b k = k + 1 := by
  by_cases h9 : k ≤ 9
  · simp [b, h9]
  · have h10 : k = 10 := by omega
    subst h10
    simp [b, repunit]

private lemma b_eq_repunit {k : ℕ} (hk : 10 ≤ k) : b k = repunit (k - 8) := by
  by_cases h9 : k ≤ 9
  · omega
  · simp [b, h9]

private lemma b_pos (k : ℕ) : 0 < b k := by
  by_cases h9 : k ≤ 9
  · simp [b, h9]
  · simp only [b, h9, ↓reduceIte]
    exact repunit_pos (by omega)

private lemma b_strictMono : StrictMono b := by
  intro x y hxy
  by_cases hx : x ≤ 9
  · by_cases hy : y ≤ 9
    · simp only [b, hx, hy, ↓reduceIte]; omega
    · simp only [b, hx, hy, ↓reduceIte]
      have h2 : repunit 2 ≤ repunit (y - 8) := repunit_strictMono.monotone (by omega)
      have hr2 : repunit 2 = 11 := by decide
      omega
  · have hy : ¬ y ≤ 9 := by omega
    simp only [b, hx, hy, ↓reduceIte]
    exact repunit_strictMono (by omega)

private lemma digs_small {m : ℕ} (h1 : 1 ≤ m) (h9 : m ≤ 9) : digs m = [m] := by
  have hm : m ≠ 0 := by omega
  have hlt : m < 10 := by omega
  simp [digs, Nat.digits_of_lt 10 m hm hlt]

private lemma digs_ten : digs 10 = [1, 0] := by decide

private lemma digs_b_len_small {k : ℕ} (hk : k ≤ 8) : (digs (b k)).length = 1 := by
  have hbk : b k = k + 1 := b_eq_succ (by omega)
  rw [hbk, digs_small (by omega) (by omega)]
  rfl

private lemma digs_b_len_ge_ten {k : ℕ} (hk : 10 ≤ k) : (digs (b k)).length = k - 8 := by
  rw [b_eq_repunit hk, digs_repunit, List.length_replicate]

private lemma start_b_le_nine {k : ℕ} (hk : k ≤ 9) : start b k = k + 1 := by
  unfold start
  have hsum : ∑ i ∈ Finset.range k, (digs (b i)).length = ∑ _i ∈ Finset.range k, 1 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact digs_b_len_small (by omega)
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

private lemma start_b_ten : start b 10 = 12 := by
  unfold start
  rw [Finset.sum_range_succ]
  have h9 : 1 + ∑ i ∈ Finset.range 9, (digs (b i)).length = 10 := start_b_le_nine (by omega)
  have hb9 : b 9 = 10 := b_eq_succ (by omega)
  rw [hb9, digs_ten]
  simp only [List.length_cons, List.length_nil]
  omega

private lemma start_b_succ {k : ℕ} (hk : 10 ≤ k) : start b (k + 1) = start b k + (k - 8) := by
  unfold start
  rw [Finset.sum_range_succ, digs_b_len_ge_ten hk]
  omega

private lemma start_b_ge_twelve {k : ℕ} (hk : 10 ≤ k) : 12 ≤ start b k := by
  induction k, hk using Nat.le_induction with
  | base => rw [start_b_ten]
  | succ k hk ih => rw [start_b_succ hk]; omega

private lemma lt_start_b {k : ℕ} (hk : 11 ≤ k) : k + 1 < start b k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [start_b_succ (by omega), start_b_ten]
    omega
  | succ k hk ih =>
    rw [start_b_succ (by omega)]
    omega

private def D (m : ℕ) : ℕ :=
  if m ≤ 9 then m else if m = 11 then 0 else 1

private lemma b_selfDescribing : SelfDescribing b := by
  refine ⟨b_pos, b_strictMono.injective, D, ?_, ?_⟩
  · intro k i hi
    by_cases h8 : k ≤ 8
    · have hlen : (digs (b k)).length = 1 := digs_b_len_small h8
      have hi0 : i = 0 := by omega
      subst hi0
      rw [start_b_le_nine (by omega), b_eq_succ (by omega), digs_small (by omega) (by omega)]
      simp [D]
      omega
    · by_cases h9 : k = 9
      · subst h9
        rw [start_b_le_nine (by omega)]
        rw [b_eq_succ (by omega), digs_ten] at hi ⊢
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i <;> decide
      · have h10 : 10 ≤ k := by omega
        have hst : 12 ≤ start b k := start_b_ge_twelve h10
        rw [b_eq_repunit h10, digs_repunit] at hi ⊢
        simp only [List.length_replicate] at hi
        have hD : D (start b k + i) = 1 := by
          simp only [D]
          split_ifs <;> omega
        rw [hD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
        simp
  · intro k
    by_cases h8 : k ≤ 8
    · refine ⟨0, fun t ht => by omega, fun i hi => ?_⟩
      have hlen : (digs (b k)).length = 1 := digs_b_len_small h8
      have hi0 : i = 0 := by omega
      subst hi0
      rw [b_eq_succ (by omega), digs_small (by omega) (by omega)]
      simp [D]
      omega
    · by_cases h9 : k = 9
      · subst h9
        refine ⟨0, fun t ht => by omega, fun i hi => ?_⟩
        rw [b_eq_succ (by omega), digs_ten] at hi ⊢
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i <;> decide
      · by_cases h10 : k = 10
        · subst h10
          refine ⟨1, ?_, ?_⟩
          · intro t ht
            have ht0 : t = 0 := by omega
            subst ht0
            decide
          · intro i hi
            rw [b_eq_repunit (by omega), digs_repunit] at hi ⊢
            simp only [List.length_replicate] at hi
            interval_cases i <;> decide
        · have h11 : 11 ≤ k := by omega
          refine ⟨0, fun t ht => by omega, fun i hi => ?_⟩
          rw [b_eq_repunit (by omega), digs_repunit] at hi ⊢
          simp only [List.length_replicate] at hi
          have hD : D (k + 1 + 0 + i) = 1 := by
            simp only [D]
            split_ifs <;> omega
          rw [hD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
          simp

private lemma start_eq_of_eq_below {c : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, c i = b i) :
    ∀ r ≤ k, start c r = start b r := by
  intro r hr
  unfold start
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h i (by omega)]

private lemma Dc_eq_one_below {c Dc : ℕ → ℕ} {k : ℕ}
    (h_eq : ∀ i < k, c i = b i)
    (hDc1 : ∀ r i, i < (digs (c r)).length → Dc (start c r + i) = (digs (c r)).getD i 0)
    (hk : 10 ≤ k) :
    ∀ m, 12 ≤ m → m < start b k → Dc m = 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro m hm1 hm2
    rw [start_b_ten] at hm2
    omega
  | succ r hr ih =>
    intro m hm1 hm2
    by_cases hlt : m < start b r
    · exact ih (fun i hi => h_eq i (by omega)) m hm1 hlt
    · have hge : start b r ≤ m := by omega
      rw [start_b_succ hr] at hm2
      set i := m - start b r
      have hi : i < r - 8 := by omega
      have hcr : c r = b r := h_eq r (by omega)
      have hsr : start c r = start b r := start_eq_of_eq_below h_eq r (by omega)
      have hm_eq : start c r + i = m := by omega
      have hlen : (digs (c r)).length = r - 8 := by
        rw [hcr, digs_b_len_ge_ten hr]
      have h1 := hDc1 r i (by omega)
      rw [hm_eq, hcr, b_eq_repunit hr, digs_repunit] at h1
      rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
      simp

private lemma b_lexMinimal : ∀ c, SelfDescribing c → ¬ LexLt c b := by
  intro c hc hlex
  rcases hc with ⟨hc_pos, hc_inj, Dc, hDc1, hDc2⟩
  rcases hlex with ⟨k, h_eq, h_lt⟩
  by_cases hk10 : k ≤ 10
  · have hbk : b k = k + 1 := b_eq_succ hk10
    have hck_pos : 0 < c k := hc_pos k
    have hck_le : c k ≤ k := by omega
    have hidx_lt : c k - 1 < k := by omega
    have h1 : c (c k - 1) = b (c k - 1) := h_eq (c k - 1) hidx_lt
    have h2 : b (c k - 1) = c k := by
      rw [b_eq_succ (by omega)]
      omega
    have h3 : c (c k - 1) = c k := h1.trans h2
    have h4 : c k - 1 = k := hc_inj h3
    omega
  · have hk11 : 11 ≤ k := by omega
    have hDc_one : ∀ m, 12 ≤ m → m < start b k → Dc m = 1 :=
      Dc_eq_one_below h_eq hDc1 (by omega)
    have hst_k : start c k = start b k := start_eq_of_eq_below h_eq k (le_refl k)
    have hlt_st : k + 1 < start b k := lt_start_b hk11
    rcases hDc2 k with ⟨j, hj0, hj1⟩
    have hj_zero : j = 0 := by
      by_contra hjne
      have h0lt : 0 < j := Nat.pos_of_ne_zero hjne
      have h1 : Dc (k + 1) = 0 := by simpa using hj0 0 h0lt
      have h2 : Dc (k + 1) = 1 := hDc_one (k + 1) (by omega) hlt_st
      omega
    subst hj_zero
    have hall : ∀ i < (digs (c k)).length, (digs (c k)).getD i 0 = 1 := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi
        have hstep : Dc (k + 1 + i) = (digs (c k)).getD i 0 := by
          simpa using hj1 i hi
        rw [← hstep]
        by_cases hm : k + 1 + i < start b k
        · exact hDc_one (k + 1 + i) (by omega) hm
        · set i' := k + 1 + i - start b k
          have hi'_lt : i' < i := by omega
          have hi'_len : i' < (digs (c k)).length := by omega
          have hidx : start c k + i' = k + 1 + i := by omega
          have h1 := hDc1 k i' hi'_len
          rw [hidx] at h1
          rw [h1]
          exact ih i' hi'_lt hi'_len
    have hck_rep : c k = repunit (digs (c k)).length :=
      eq_repunit_of_digits_all_one (c k) hall
    set L := (digs (c k)).length
    have hL_pos : 0 < L := by
      by_contra hL0
      have hLz : L = 0 := by omega
      have : c k = 0 := by simpa [hLz, repunit] using hck_rep
      have := hc_pos k
      omega
    have hbk_rep : b k = repunit (k - 8) := b_eq_repunit (by omega)
    have hL_lt : L < k - 8 := by
      by_contra hge
      have hle : repunit (k - 8) ≤ repunit L := repunit_strictMono.monotone (by omega)
      omega
    by_cases hL1 : L = 1
    · have hck1 : c k = 1 := by simpa [hL1, repunit] using hck_rep
      have hc0 : c 0 = 1 := by
        rw [h_eq 0 (by omega), b_eq_succ (by omega)]
      have : k = 0 := hc_inj (hck1.trans hc0.symm)
      omega
    · have hL2 : 2 ≤ L := by omega
      have hi_lt : L + 8 < k := by omega
      have hci : c (L + 8) = repunit L := by
        rw [h_eq (L + 8) hi_lt, b_eq_repunit (by omega)]
        simp
      have : L + 8 = k := hc_inj (hci.trans hck_rep.symm)
      omega

private lemma b_ne_twelve (k : ℕ) : b k ≠ 12 := by
  by_cases h10 : k ≤ 10
  · rw [b_eq_succ h10]
    omega
  · rw [b_eq_repunit (by omega)]
    have h3 : repunit 3 ≤ repunit (k - 8) := repunit_strictMono.monotone (by omega)
    have hr3 : repunit 3 = 111 := by decide
    omega

end OMA.P_oeis_a263563

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263563.main) := by
  intro hmain
  have h12 := hmain OMA.P_oeis_a263563.b OMA.P_oeis_a263563.b_selfDescribing
    OMA.P_oeis_a263563.b_lexMinimal 12 (by omega)
  rcases h12 with ⟨k, hk⟩
  exact OMA.P_oeis_a263563.b_ne_twelve k hk
