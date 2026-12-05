import OMAReductions.R_oeis_a065515_R1_H2_R1

/-!
Counting perfect powers up to n, for n at least 32 with c the integer cube root of n.
Every perfect power is a square (at most the integer square root of n of them), the cube of a
non-square in [2, c] (at most c - t of them when t * t is at most c), or b ^ k with b at least 2
and k at least 5 coprime to 6, where for k = 5 the base b is not a square.
The last family is bounded by explicit integer roots on twelve blocks of c below 2 ^ 16, and for
c at least 2 ^ 16 by fifth powers of b at most c / 8 plus pairs (b, k) with k at least 7,
b at most c / (8 (3 log2 c + 3)) and k at most 3 log2 c + 2.
-/

namespace A065515Count

open Finset

theorem card_nonsq (R t : ℕ) (ht : t * t ≤ R) :
    ((Icc 2 R).filter (fun x => ¬ IsSquare x)).card ≤ R - t := by
  classical
  set Sq := (Icc 1 t).image (fun y => y * y) with hSq
  have hsub : Sq ⊆ Icc 1 R := by
    intro x hx
    simp only [hSq, mem_image, mem_Icc] at hx
    obtain ⟨y, ⟨hy1, hyt⟩, rfl⟩ := hx
    simp only [mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), le_trans (Nat.mul_le_mul hyt hyt) ht⟩
  have hcard : Sq.card = t := by
    rw [hSq, card_image_of_injective _ (fun a b h => Nat.mul_self_inj.mp h)]
    simp
  have hf : (Icc 2 R).filter (fun x => ¬ IsSquare x) ⊆ Icc 1 R \ Sq := by
    intro x hx
    simp only [mem_filter, mem_Icc] at hx
    simp only [mem_sdiff, mem_Icc]
    refine ⟨⟨by omega, hx.1.2⟩, ?_⟩
    intro hm
    simp only [hSq, mem_image] at hm
    obtain ⟨y, _, hy⟩ := hm
    exact hx.2 ⟨y, hy.symm⟩
  calc _ ≤ (Icc 1 R \ Sq).card := card_le_card hf
    _ = R - t := by rw [card_sdiff_of_subset hsub, hcard]; simp

theorem sq_mem (n y : ℕ) (hy : 1 ≤ y) (h : y ^ 2 ≤ n) :
    y ^ 2 ∈ (Icc 1 (Nat.sqrt n)).image (fun x => x ^ 2) := by
  refine mem_image.mpr ⟨y, mem_Icc.mpr ⟨hy, Nat.le_sqrt.mpr (by nlinarith)⟩, rfl⟩

theorem cover (n c t : ℕ) (F : Finset ℕ) (hn : 1 ≤ n) (hc : n < (c + 1) ^ 3) (ht : t * t ≤ c)
    (hF : ∀ b k : ℕ, 2 ≤ b → 5 ≤ k → k % 2 = 1 → k % 3 ≠ 0 → (k = 5 → ¬ IsSquare b) →
      b ^ k ≤ n → b ^ k ∈ F) :
    OMA.S_oeis_a065515.A069623 n ≤ Nat.sqrt n + (c - t) + F.card := by
  classical
  set S1 := (Icc 1 (Nat.sqrt n)).image (fun x => x ^ 2) with hS1
  set S2 := ((Icc 2 c).filter (fun x => ¬ IsSquare x)).image (fun x => x ^ 3) with hS2
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ OMA.S_oeis_a065515.IsPerfectPower m} ⊆
      ((S1 ∪ S2 ∪ F : Finset ℕ) : Set ℕ) := by
    rintro m ⟨hm1, hmn, hpp⟩
    simp only [coe_union, Set.mem_union, mem_coe]
    rcases hpp with rfl | ⟨b, k, hb, hk, rfl⟩
    · left; left
      have := sq_mem n 1 le_rfl (by simpa using hn)
      rwa [one_pow] at this
    · have hb1 : 1 ≤ b := by omega
      by_cases h2 : k % 2 = 0
      · left; left
        have hk2 : k = 2 * (k / 2) := by omega
        have e : b ^ k = (b ^ (k / 2)) ^ 2 := by rw [← pow_mul, mul_comm]; congr 1
        rw [e] at hmn ⊢
        exact sq_mem n _ (Nat.one_le_pow _ _ hb1) hmn
      by_cases h3 : k % 3 = 0
      · have e : b ^ k = (b ^ (k / 3)) ^ 3 := by
          rw [← pow_mul, mul_comm]; congr 1; omega
        have hx2 : 2 ≤ b ^ (k / 3) := le_trans hb (Nat.le_self_pow (by omega) b)
        by_cases hsq : IsSquare (b ^ (k / 3))
        · left; left
          obtain ⟨r, hr⟩ := hsq
          have e2 : b ^ k = (r ^ 3) ^ 2 := by rw [e, hr]; ring
          have hr1 : 1 ≤ r := by
            rcases Nat.eq_zero_or_pos r with h | h
            · subst h; simp at hr; omega
            · exact h
          rw [e2] at hmn ⊢
          exact sq_mem n _ (Nat.one_le_pow _ _ hr1) hmn
        · left; right
          rw [e]
          refine mem_image.mpr ⟨b ^ (k / 3), mem_filter.mpr ⟨mem_Icc.mpr ⟨hx2, ?_⟩, hsq⟩, rfl⟩
          have hlt : (b ^ (k / 3)) ^ 3 < (c + 1) ^ 3 := by rw [← e]; omega
          have := lt_of_pow_lt_pow_left₀ 3 (by positivity) hlt
          omega
      · have hk5 : 5 ≤ k := by omega
        by_cases h5 : k = 5 ∧ IsSquare b
        · left; left
          obtain ⟨hk5', r, hr⟩ := h5
          subst hk5'
          have e2 : b ^ 5 = (r ^ 5) ^ 2 := by rw [hr]; ring
          have hr1 : 1 ≤ r := by
            rcases Nat.eq_zero_or_pos r with h | h
            · subst h; simp at hr; omega
            · exact h
          rw [e2] at hmn ⊢
          exact sq_mem n _ (Nat.one_le_pow _ _ hr1) hmn
        · right
          exact hF b k hb hk5 (by omega) h3 (fun h => fun hs => h5 ⟨h, hs⟩) hmn
  have h1 : S1.card ≤ Nat.sqrt n := by
    calc S1.card ≤ (Icc 1 (Nat.sqrt n)).card := card_image_le
      _ = Nat.sqrt n := by simp
  have h2 : S2.card ≤ c - t := by
    calc S2.card ≤ ((Icc 2 c).filter (fun x => ¬ IsSquare x)).card := card_image_le
      _ ≤ c - t := card_nonsq c t ht
  calc OMA.S_oeis_a065515.A069623 n
      ≤ ((S1 ∪ S2 ∪ F : Finset ℕ) : Set ℕ).ncard := by
        unfold OMA.S_oeis_a065515.A069623
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (S1 ∪ S2 ∪ F).card := Set.ncard_coe_finset _
    _ ≤ (S1 ∪ S2).card + F.card := card_union_le _ _
    _ ≤ S1.card + S2.card + F.card := by gcongr; exact card_union_le _ _
    _ ≤ Nat.sqrt n + (c - t) + F.card := by gcongr

theorem expo (j : ℕ) (hj : 16 ≤ j) : 2 ^ 21 * (3 * j + 3) ^ 7 ≤ 2 ^ (4 * j) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : 4 * (3 * (j + 1) + 3) ≤ 5 * (3 * j + 3) := by omega
    have h2 : (4 * (3 * (j + 1) + 3)) ^ 7 ≤ (5 * (3 * j + 3)) ^ 7 := Nat.pow_le_pow_left h1 7
    rw [mul_pow, mul_pow] at h2
    have h3 : 4 ^ 7 * (2 ^ 21 * (3 * (j + 1) + 3) ^ 7) ≤ 4 ^ 7 * 2 ^ (4 * (j + 1)) := by
      calc 4 ^ 7 * (2 ^ 21 * (3 * (j + 1) + 3) ^ 7)
          = 2 ^ 21 * (4 ^ 7 * (3 * (j + 1) + 3) ^ 7) := by ring
        _ ≤ 2 ^ 21 * (5 ^ 7 * (3 * j + 3) ^ 7) := by gcongr
        _ = 5 ^ 7 * (2 ^ 21 * (3 * j + 3) ^ 7) := by ring
        _ ≤ 5 ^ 7 * 2 ^ (4 * j) := by gcongr
        _ ≤ 4 ^ 7 * 2 ^ (4 * (j + 1)) := by
          rw [show 4 * (j + 1) = 4 * j + 4 by ring, pow_add]
          have : 0 ≤ 2 ^ (4 * j) := Nat.zero_le _
          nlinarith
    exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

theorem fifth (n c b : ℕ) (hc : 256 ≤ c) (hn : n < (c + 1) ^ 3) (hb : b ^ 5 ≤ n) :
    8 * b ≤ c := by
  by_contra h
  push Not at h
  have h1 : (c + 1) ^ 5 ≤ (8 * b) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  rw [mul_pow] at h1
  have h2 : (c + 1) ^ 2 * (c + 1) ^ 3 < 8 ^ 5 * (c + 1) ^ 3 := by
    rw [← pow_add]
    calc (c + 1) ^ (2 + 3) = (c + 1) ^ 5 := by norm_num
      _ ≤ 8 ^ 5 * b ^ 5 := h1
      _ ≤ 8 ^ 5 * n := by gcongr
      _ < 8 ^ 5 * (c + 1) ^ 3 := by gcongr
  have h4 := Nat.lt_of_mul_lt_mul_right h2
  nlinarith

theorem seventh (n c b : ℕ) (hc : 2 ^ 16 ≤ c) (hn : n < (c + 1) ^ 3) (hb : b ^ 7 ≤ n) :
    8 * b * (3 * Nat.log 2 c + 3) ≤ c := by
  set j := Nat.log 2 c with hjdef
  have hj : 16 ≤ j := Nat.le_log_of_pow_le (by norm_num) hc
  have hcj : 2 ^ j < c + 1 := Nat.lt_succ_of_le (Nat.pow_log_le_self 2 (by omega))
  by_contra h
  push Not at h
  have h1 : (c + 1) ^ 7 ≤ (8 * b * (3 * j + 3)) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  rw [mul_pow, mul_pow] at h1
  have h2 : (c + 1) ^ 4 * (c + 1) ^ 3 < (8 ^ 7 * (3 * j + 3) ^ 7) * (c + 1) ^ 3 := by
    rw [← pow_add]
    calc (c + 1) ^ (4 + 3) = (c + 1) ^ 7 := by norm_num
      _ ≤ 8 ^ 7 * b ^ 7 * (3 * j + 3) ^ 7 := h1
      _ ≤ 8 ^ 7 * n * (3 * j + 3) ^ 7 := by gcongr
      _ < 8 ^ 7 * (c + 1) ^ 3 * (3 * j + 3) ^ 7 := by
        have : 0 < (3 * j + 3) ^ 7 := by positivity
        gcongr
      _ = (8 ^ 7 * (3 * j + 3) ^ 7) * (c + 1) ^ 3 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right h2
  have h4 : (2 ^ j) ^ 4 < (c + 1) ^ 4 := Nat.pow_lt_pow_left hcj (by norm_num)
  have h5 := expo j hj
  rw [← pow_mul, mul_comm] at h4
  have e : (8 : ℕ) ^ 7 = 2 ^ 21 := by norm_num
  rw [e] at h3
  omega

theorem expbound (n c b k : ℕ) (hb : 2 ≤ b) (hn : n < (c + 1) ^ 3) (h : b ^ k ≤ n) :
    k ≤ 3 * Nat.log 2 c + 2 := by
  have hc1 : c + 1 ≤ 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by norm_num) c
  have h2 : 2 ^ k < 2 ^ (3 * Nat.log 2 c + 3) := by
    calc 2 ^ k ≤ b ^ k := Nat.pow_le_pow_left hb k
      _ ≤ n := h
      _ < (c + 1) ^ 3 := hn
      _ ≤ (2 ^ (Nat.log 2 c + 1)) ^ 3 := Nat.pow_le_pow_left hc1 3
      _ = 2 ^ (3 * Nat.log 2 c + 3) := by rw [← pow_mul]; ring_nf
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  omega

theorem large (n c : ℕ) (hn1 : 1 ≤ n) (hc : 2 ^ 16 ≤ c) (hn : n < (c + 1) ^ 3) :
    OMA.S_oeis_a065515.A069623 n ≤ Nat.sqrt n + c + c / 4 := by
  classical
  set j := Nat.log 2 c with hjdef
  set R := c / (8 * (3 * j + 3)) with hRdef
  set F : Finset ℕ := (Icc 2 (c / 8)).image (fun b => b ^ 5) ∪
    (Icc 2 R ×ˢ Icc 7 (3 * j + 2)).image (fun p => p.1 ^ p.2) with hFdef
  have hF : ∀ b k : ℕ, 2 ≤ b → 5 ≤ k → k % 2 = 1 → k % 3 ≠ 0 → (k = 5 → ¬ IsSquare b) →
      b ^ k ≤ n → b ^ k ∈ F := by
    intro b k hb hk5 hodd h3 _ hbk
    rcases (show k = 5 ∨ 7 ≤ k by omega) with rfl | hk7
    · apply mem_union_left
      refine mem_image.mpr ⟨b, mem_Icc.mpr ⟨hb, ?_⟩, rfl⟩
      have := fifth n c b (by omega) hn hbk
      omega
    · apply mem_union_right
      have h7 : b ^ 7 ≤ n := le_trans (Nat.pow_le_pow_right (by omega) hk7) hbk
      have hs := seventh n c b hc hn h7
      have hkb := expbound n c b k hb hn hbk
      refine mem_image.mpr ⟨(b, k), mem_product.mpr ⟨mem_Icc.mpr ⟨hb, ?_⟩,
        mem_Icc.mpr ⟨hk7, hkb⟩⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [← hjdef] at hs; linarith [hs])
  have hcard : F.card ≤ c / 8 + c / 8 := by
    calc F.card ≤ ((Icc 2 (c / 8)).image (fun b => b ^ 5)).card +
          ((Icc 2 R ×ˢ Icc 7 (3 * j + 2)).image (fun p => p.1 ^ p.2)).card := card_union_le _ _
      _ ≤ (Icc 2 (c / 8)).card + (Icc 2 R ×ˢ Icc 7 (3 * j + 2)).card :=
          add_le_add card_image_le card_image_le
      _ ≤ c / 8 + c / 8 := by
        rw [card_product]
        simp only [Nat.card_Icc]
        have hR : R * (8 * (3 * j + 3)) ≤ c := Nat.div_mul_le_self _ _
        have h8 : R * (3 * j + 3) ≤ c / 8 :=
          (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
        have h9 : (R + 1 - 2) * (3 * j + 2 + 1 - 7) ≤ R * (3 * j + 3) :=
          Nat.mul_le_mul (Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left (by norm_num) R))
            (by omega)
        omega
  have := cover n c 0 F hn1 hn (by simp) hF
  omega

def bigF : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | p :: L => (Icc 2 p.2).image (fun b => b ^ p.1) ∪ bigF L

theorem bigF_card (L : List (ℕ × ℕ)) : (bigF L).card ≤ (L.map (fun p => p.2 - 1)).sum := by
  induction L with
  | nil => simp [bigF]
  | cons p L ih =>
    simp only [bigF, List.map_cons, List.sum_cons]
    calc _ ≤ ((Icc 2 p.2).image (fun b => b ^ p.1)).card + (bigF L).card := card_union_le _ _
      _ ≤ (Icc 2 p.2).card + (bigF L).card := Nat.add_le_add_right card_image_le _
      _ ≤ _ := by simp only [Nat.card_Icc]; omega

theorem bigF_mem (L : List (ℕ × ℕ)) (k b B : ℕ) (h : (k, B) ∈ L) (hb : 2 ≤ b) (hbB : b ≤ B) :
    b ^ k ∈ bigF L := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    simp only [bigF]
    rcases List.mem_cons.mp h with rfl | h'
    · exact mem_union_left _ (mem_image.mpr ⟨b, mem_Icc.mpr ⟨hb, hbB⟩, rfl⟩)
    · exact mem_union_right _ (ih h')

theorem small (n c lo hi B5 t5 tc kmax : ℕ) (L : List (ℕ × ℕ))
    (n1 : 1 ≤ n) (hlo : lo ≤ c) (hhi : c ≤ hi) (hn : n < (c + 1) ^ 3)
    (htc : tc * tc ≤ lo) (h5 : (hi + 1) ^ 3 ≤ (B5 + 1) ^ 5) (ht5 : t5 * t5 ≤ B5)
    (hk : (hi + 1) ^ 3 ≤ 2 ^ kmax)
    (hL : ∀ p ∈ L, (hi + 1) ^ 3 ≤ (p.2 + 1) ^ p.1)
    (hcov : ∀ k, k < kmax → (7 ≤ k ∧ k % 2 = 1 ∧ k % 3 ≠ 0) → k ∈ L.map Prod.fst)
    (hsum : (B5 - t5) + (L.map (fun p => p.2 - 1)).sum ≤ lo / 4 + tc) :
    OMA.S_oeis_a065515.A069623 n ≤ Nat.sqrt n + c + c / 4 := by
  classical
  have hN : n < (hi + 1) ^ 3 := lt_of_lt_of_le hn (Nat.pow_le_pow_left (by omega) 3)
  set F := ((Icc 2 B5).filter (fun x => ¬ IsSquare x)).image (fun b => b ^ 5) ∪ bigF L with hFdef
  have hF : ∀ b k : ℕ, 2 ≤ b → 5 ≤ k → k % 2 = 1 → k % 3 ≠ 0 → (k = 5 → ¬ IsSquare b) →
      b ^ k ≤ n → b ^ k ∈ F := by
    intro b k hb hk5 hodd h3 hsq hbk
    rcases (show k = 5 ∨ 7 ≤ k by omega) with rfl | hk7
    · apply mem_union_left
      refine mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨hb, ?_⟩, hsq rfl⟩, rfl⟩
      have h' : b ^ 5 < (B5 + 1) ^ 5 := lt_of_le_of_lt hbk (lt_of_lt_of_le hN h5)
      have := lt_of_pow_lt_pow_left₀ 5 (by positivity) h'
      omega
    · apply mem_union_right
      have hkm : k < kmax := by
        have h2 : 2 ^ k < 2 ^ kmax :=
          calc 2 ^ k ≤ b ^ k := Nat.pow_le_pow_left hb k
            _ ≤ n := hbk
            _ < (hi + 1) ^ 3 := hN
            _ ≤ 2 ^ kmax := hk
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
      obtain ⟨p, hp, hpk⟩ := List.mem_map.mp (hcov k hkm ⟨hk7, hodd, h3⟩)
      have hpL := hL p hp
      rw [hpk] at hpL
      have h' : b ^ k < (p.2 + 1) ^ k := lt_of_le_of_lt hbk (lt_of_lt_of_le hN hpL)
      have hbB := lt_of_pow_lt_pow_left₀ k (by positivity) h'
      have hpe : p = (k, p.2) := by ext <;> simp [hpk]
      exact bigF_mem L k b p.2 (hpe ▸ hp) hb (by omega)
  have hcard : F.card ≤ (B5 - t5) + (L.map (fun p => p.2 - 1)).sum := by
    calc F.card ≤ (((Icc 2 B5).filter (fun x => ¬ IsSquare x)).image (fun b => b ^ 5)).card +
          (bigF L).card := card_union_le _ _
      _ ≤ ((Icc 2 B5).filter (fun x => ¬ IsSquare x)).card + (bigF L).card :=
          Nat.add_le_add_right card_image_le _
      _ ≤ _ := add_le_add (card_nonsq B5 t5 ht5) (bigF_card L)
  have htc' : tc * tc ≤ c := le_trans htc hlo
  have hcov' := cover n c tc F n1 hn htc' hF
  have : tc ≤ c := le_trans (Nat.le_mul_self tc) htc'
  have : lo / 4 ≤ c / 4 := Nat.div_le_div_right hlo
  omega

end A065515Count

theorem OMA.solution : OMA.R_oeis_a065515_R1_H2_R1.H1 := by
  intro n c hn32 hc3 hnc
  have hn1 : 1 ≤ n := by omega
  have hc : 3 ≤ c := by
    by_contra h
    push Not at h
    have : (c + 1) ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  by_cases hbig : 2 ^ 16 ≤ c
  · exact A065515Count.large n c hn1 hbig hnc
  rcases Nat.lt_or_ge c 5 with h | h
  · exact A065515Count.small n c 3 4 2 1 1 7 [] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 12 with h | h
  · exact A065515Count.small n c 5 11 4 2 2 11 [(7, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 19 with h | h
  · exact A065515Count.small n c 12 18 5 2 3 13 [(7, 3), (11, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 25 with h | h
  · exact A065515Count.small n c 19 24 6 2 4 14 [(7, 3), (11, 2), (13, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 42 with h | h
  · exact A065515Count.small n c 25 41 9 3 5 17 [(7, 4), (11, 2), (13, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 62 with h | h
  · exact A065515Count.small n c 42 61 11 3 6 18 [(7, 5), (11, 3), (13, 2), (17, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 93 with h | h
  · exact A065515Count.small n c 62 92 15 3 7 20 [(7, 6), (11, 3), (13, 2), (17, 2), (19, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 172 with h | h
  · exact A065515Count.small n c 93 171 21 4 9 23 [(7, 9), (11, 4), (13, 3), (17, 2), (19, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 467 with h | h
  · exact A065515Count.small n c 172 466 39 6 13 27 [(7, 13), (11, 5), (13, 4), (17, 2), (19, 2), (23, 2), (25, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 2263 with h | h
  · exact A065515Count.small n c 467 2262 102 10 21 34 [(7, 27), (11, 8), (13, 5), (17, 3), (19, 3), (23, 2), (25, 2), (29, 2), (31, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  rcases Nat.lt_or_ge c 32342 with h | h
  · exact A065515Count.small n c 2263 32341 507 22 47 45 [(7, 85), (11, 16), (13, 10), (17, 6), (19, 5), (23, 3), (25, 3), (29, 2), (31, 2), (35, 2), (37, 2), (41, 2), (43, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
  exact A065515Count.small n c 32342 65535 776 27 179 48 [(7, 115), (11, 20), (13, 12), (17, 7), (19, 5), (23, 4), (25, 3), (29, 3), (31, 2), (35, 2), (37, 2), (41, 2), (43, 2), (47, 2)] hn1 (by omega) (by omega) hnc
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
        (by decide) (by norm_num)
