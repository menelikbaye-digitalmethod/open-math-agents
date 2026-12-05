import OMAReductions.R_oeis_a306631_R1

-- Proof of oeis-a306631.R1.H2
-- Credit: @tarnhold

/-! Kernel-checked finite half-integer brackets for `10 ≤ n < 121` in Alcover's partition rounding conjecture. -/

open OMA.S_oeis_a306631

namespace OeisA306631H2Proof

private def partStep (k : ℕ) (prev : ℕ → ℕ) : ℕ → ℕ
  | n =>
    if h : k + 1 ≤ n then prev n + partStep k prev (n - (k + 1))
    else prev n
termination_by n => n

private def partRec : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, n => partStep k (partRec k) n

private lemma card_partLe (k n : ℕ) :
    Fintype.card {P : Nat.Partition n // ∀ x ∈ P.parts, x ≤ k} = partRec k n := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [partRec]
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨⟨0, by simp, by simp⟩, by simp⟩, ?_⟩
      rintro ⟨⟨p, hp_pos, hp_sum⟩, _⟩
      apply Subtype.ext
      apply Nat.Partition.ext
      ext x
      simp only [Multiset.notMem_zero, Multiset.count_zero]
      by_contra hx
      have hmem : x ∈ p := Multiset.count_pos.mp (Nat.pos_of_ne_zero hx)
      have hx0 : 0 < x := hp_pos hmem
      have hle : x ≤ p.sum := Multiset.le_sum_of_mem hmem
      omega
    | succ m =>
      simp only [partRec]
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨P, hP⟩ => ?_⟩
      have hne : P.parts ≠ 0 := by
        intro h0
        have hs := P.parts_sum
        rw [h0] at hs
        simp at hs
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hxpos : 0 < x := P.parts_pos hx
      have hxle : x ≤ 0 := hP x hx
      omega
  | succ k ihk =>
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      simp only [partRec]
      rw [partStep]
      split_ifs with hkn
      · let S1 := {P : {Q : Nat.Partition n // ∀ x ∈ Q.parts, x ≤ k + 1} // k + 1 ∉ P.1.parts}
        let S2 := {P : {Q : Nat.Partition n // ∀ x ∈ Q.parts, x ≤ k + 1} // k + 1 ∈ P.1.parts}
        have hsplit : Fintype.card {Q : Nat.Partition n // ∀ x ∈ Q.parts, x ≤ k + 1} =
            Fintype.card S1 + Fintype.card S2 := by
          classical
          rw [← Fintype.card_sum]
          refine Fintype.card_congr
            { toFun := fun P => if h : k + 1 ∈ P.1.parts then Sum.inr ⟨P, h⟩ else Sum.inl ⟨P, h⟩
              invFun := fun s => s.elim Subtype.val Subtype.val
              left_inv := fun P => by by_cases h : k + 1 ∈ P.1.parts <;> simp [h]
              right_inv := by
                rintro (⟨P, h⟩ | ⟨P, h⟩) <;> simp [h] }
        have hc1 : Fintype.card S1 = partRec k n := by
          rw [← ihk n]
          refine Fintype.card_congr
            { toFun := fun ⟨⟨P, hle⟩, hnot⟩ =>
                ⟨P, fun x hx => by
                  have h1 := hle x hx
                  have h2 : x ≠ k + 1 := fun h => hnot (h ▸ hx)
                  omega⟩
              invFun := fun ⟨P, hle⟩ =>
                ⟨⟨P, fun x hx => le_trans (hle x hx) (Nat.le_succ k)⟩,
                  fun hmem => by have := hle (k + 1) hmem; omega⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        have hc2 : Fintype.card S2 = partStep k (partRec k) (n - (k + 1)) := by
          have hsub : n - (k + 1) < n := by omega
          have hrec := ihn (n - (k + 1)) hsub
          simp only [partRec] at hrec
          rw [← hrec]
          refine Fintype.card_congr
            { toFun := fun ⟨⟨P, hle⟩, hmem⟩ =>
                ⟨⟨P.parts.erase (k + 1),
                  fun {x} hx => P.parts_pos (Multiset.mem_of_mem_erase hx),
                  by
                    have hsum := P.parts_sum
                    have heq := Multiset.cons_erase hmem
                    have hsum2 : (k + 1) + (P.parts.erase (k + 1)).sum = n := by
                      rw [← Multiset.sum_cons, heq, hsum]
                    omega⟩,
                  fun x hx => hle x (Multiset.mem_of_mem_erase hx)⟩
              invFun := fun ⟨Q, hle⟩ =>
                ⟨⟨⟨(k + 1) ::ₘ Q.parts,
                  fun {x} hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'
                    · omega
                    · exact Q.parts_pos hx',
                  by
                    rw [Multiset.sum_cons, Q.parts_sum]
                    omega⟩,
                  fun x hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'
                    · exact le_rfl
                    · exact hle x hx'⟩,
                  Multiset.mem_cons_self (k + 1) Q.parts⟩
              left_inv := by
                rintro ⟨⟨P, hle⟩, hmem⟩
                apply Subtype.ext
                apply Subtype.ext
                apply Nat.Partition.ext
                exact Multiset.cons_erase hmem
              right_inv := by
                rintro ⟨Q, hle⟩
                apply Subtype.ext
                apply Nat.Partition.ext
                exact Multiset.erase_cons_head (k + 1) Q.parts }
        rw [hsplit, hc1, hc2]
      · rw [← ihk n]
        refine Fintype.card_congr
          { toFun := fun ⟨P, _⟩ =>
              ⟨P, fun x hx => by
                have hle : x ≤ P.parts.sum := Multiset.le_sum_of_mem hx
                rw [P.parts_sum] at hle
                omega⟩
            invFun := fun ⟨P, hle⟩ => ⟨P, fun x hx => le_trans (hle x hx) (Nat.le_succ k)⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }

private lemma card_partition_eq_partRec (n m : ℕ) (hnm : n ≤ m) :
    Fintype.card (Nat.Partition n) = partRec m n := by
  rw [← card_partLe m n]
  refine Fintype.card_congr
    { toFun := fun P =>
        ⟨P, fun x hx => by
          have hle : x ≤ P.parts.sum := Multiset.le_sum_of_mem hx
          rw [P.parts_sum] at hle
          omega⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private def addPeriodic : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | fuel + 1, k, prev, a :: as =>
    let cur := List.zipWith (· + ·) ((a :: as).take (k + 1)) prev
    cur ++ addPeriodic fuel k cur ((a :: as).drop (k + 1))

private lemma addPeriodic_length (fuel k : ℕ) (prev rest : List ℕ)
    (hprev : prev.length = k + 1) (hfuel : rest.length ≤ fuel) :
    (addPeriodic fuel k prev rest).length = rest.length := by
  induction fuel generalizing prev rest with
  | zero =>
    cases rest with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | succ fuel ih =>
    cases rest with
    | nil => simp [addPeriodic]
    | cons a as =>
      rw [addPeriodic]
      simp only [List.length_append, List.length_zipWith, List.length_take, hprev]
      by_cases hlen : (a :: as).length ≤ k + 1
      · have hdrop : (a :: as).drop (k + 1) = [] := List.drop_eq_nil_of_le hlen
        rw [hdrop]
        cases fuel <;> simp [addPeriodic] <;> (simp only [List.length_cons] at hlen ⊢; omega)
      · have hcur_len : (List.zipWith (· + ·) ((a :: as).take (k + 1)) prev).length = k + 1 := by
          simp only [List.length_zipWith, List.length_take, hprev]
          omega
        have hdrop_le : ((a :: as).drop (k + 1)).length ≤ fuel := by
          simp only [List.length_drop, List.length_cons] at hfuel ⊢
          omega
        rw [ih _ ((a :: as).drop (k + 1)) hcur_len hdrop_le]
        simp only [List.length_drop, List.length_cons] at hlen ⊢
        omega

private lemma addPeriodic_getD (fuel k : ℕ) (prev rest : List ℕ)
    (hprev : prev.length = k + 1) (hfuel : rest.length ≤ fuel)
    (i : ℕ) (hi : i < rest.length) :
    (addPeriodic fuel k prev rest).getD i 0 =
      if k + 1 ≤ i then
        rest.getD i 0 + (addPeriodic fuel k prev rest).getD (i - (k + 1)) 0
      else
        rest.getD i 0 + prev.getD i 0 := by
  induction fuel generalizing prev rest i with
  | zero =>
    cases rest with
    | nil => simp at hi
    | cons _ _ => simp at hfuel
  | succ fuel ih =>
    cases rest with
    | nil => simp at hi
    | cons a as =>
      rw [addPeriodic]
      let cur := List.zipWith (· + ·) ((a :: as).take (k + 1)) prev
      have hcur_get : ∀ j, j < cur.length →
          cur.getD j 0 = (a :: as).getD j 0 + prev.getD j 0 := by
        intro j hj
        have hlen_cur : cur.length = min (k + 1) (a :: as).length := by
          simp [cur, hprev]
        have hj1 : j < ((a :: as).take (k + 1)).length := by
          simp only [List.length_take]; omega
        have hj2 : j < prev.length := by omega
        simp only [List.getD_eq_getElem?_getD, cur, List.getElem?_zipWith,
          List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
          List.getElem_take, Option.map_some, Option.getD_some]
        have hj3 : j < (a :: as).length := by omega
        simp [List.getElem?_eq_getElem hj3]
      by_cases hki : k + 1 ≤ i
      · simp only [hki, ↓reduceIte]
        have hcur_len : cur.length = k + 1 := by
          simp only [cur, List.length_zipWith, List.length_take, hprev]
          omega
        have hdrop_le : ((a :: as).drop (k + 1)).length ≤ fuel := by
          simp only [List.length_drop, List.length_cons] at hfuel ⊢
          omega
        have hi_drop : i - (k + 1) < ((a :: as).drop (k + 1)).length := by
          simp only [List.length_drop]; omega
        have hget_app_r : (cur ++ addPeriodic fuel k cur ((a :: as).drop (k + 1))).getD i 0 =
            (addPeriodic fuel k cur ((a :: as).drop (k + 1))).getD (i - (k + 1)) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : cur.length ≤ i),
            hcur_len]
        rw [hget_app_r]
        rw [ih cur ((a :: as).drop (k + 1)) hcur_len hdrop_le (i - (k + 1)) hi_drop]
        have hdrop_get : ((a :: as).drop (k + 1)).getD (i - (k + 1)) 0 = (a :: as).getD i 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
          congr 2; omega
        rw [hdrop_get]
        by_cases hki2 : k + 1 ≤ i - (k + 1)
        · simp only [hki2, ↓reduceIte]
          congr 1
          change (addPeriodic fuel k cur ((a :: as).drop (k + 1))).getD (i - (k + 1) - (k + 1)) 0 =
            (cur ++ addPeriodic fuel k cur ((a :: as).drop (k + 1))).getD (i - (k + 1)) 0
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : cur.length ≤ i - (k + 1)), hcur_len]
        · simp only [hki2, ↓reduceIte]
          congr 1
          change cur.getD (i - (k + 1)) 0 =
            (cur ++ addPeriodic fuel k cur ((a :: as).drop (k + 1))).getD (i - (k + 1)) 0
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : i - (k + 1) < cur.length)]
      · simp only [hki, ↓reduceIte]
        have hj_cur : i < cur.length := by
          simp only [cur, List.length_zipWith, List.length_take, hprev]
          omega
        have hget_app_l : (cur ++ addPeriodic fuel k cur ((a :: as).drop (k + 1))).getD i 0 =
            cur.getD i 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_cur]
        rw [hget_app_l, hcur_get i hj_cur]

private def partList : ℕ → List ℕ
  | 0 => 1 :: List.replicate 120 0
  | k + 1 => addPeriodic 121 k (List.replicate (k + 1) 0) (partList k)

private lemma partList_length (k : ℕ) : (partList k).length = 121 := by
  induction k with
  | zero => simp [partList]
  | succ k ih =>
    rw [partList, addPeriodic_length 121 k _ _ (by simp) (by omega), ih]

private lemma partList_getD (k n : ℕ) (hn : n < 121) :
    (partList k).getD n 0 = partRec k n := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [partList, partRec]
    | succ m =>
      rw [partList, partRec, List.getD_cons_succ, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      simp [show m < 120 by omega]
  | succ k ihk =>
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      rw [partList, addPeriodic_getD 121 k _ _ (by simp) (by rw [partList_length]) n
        (by rw [partList_length]; exact hn)]
      simp only [partRec]
      rw [partStep]
      split_ifs with hkn
      · rw [ihk n hn]
        congr 1
        rw [← partList]
        exact ihn (n - (k + 1)) (by omega) (by omega)
      · rw [ihk n hn]
        have hrep : (List.replicate (k + 1) 0).getD n 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, show n < k + 1 by omega]
        rw [hrep, add_zero]

private def S : ℕ := 100000000
private def D : ℕ := 64 * S

private def divUp (a b : ℕ) : ℕ := (a + b - 1) / b

private def sqUp (y : ℕ) : ℕ := divUp (y * y) S
private def sqDn (y : ℕ) : ℕ := (y * y) / S

private def pow64Up (x : ℕ) : ℕ := sqUp (sqUp (sqUp (sqUp (sqUp (sqUp x)))))
private def pow64Dn (x : ℕ) : ℕ := sqDn (sqDn (sqDn (sqDn (sqDn (sqDn x)))))

private def qHi (u : ℕ) : ℕ :=
  S + divUp (u * S) D + divUp (u ^ 2 * S) (2 * D ^ 2) + divUp (u ^ 3 * S) (6 * D ^ 3) +
    divUp (u ^ 4 * S) (24 * D ^ 4) + divUp (u ^ 5 * S) (120 * D ^ 5) +
    divUp (u ^ 6 * S) (600 * D ^ 6)

private def qLo (l : ℕ) : ℕ :=
  S + (l * S) / D + (l ^ 2 * S) / (2 * D ^ 2) + (l ^ 3 * S) / (6 * D ^ 3) +
    (l ^ 4 * S) / (24 * D ^ 4) + (l ^ 5 * S) / (120 * D ^ 5)

private def checkOne (n p u l : ℕ) : Bool :=
  decide (u ≤ D) &&
  decide (3141593 ^ 2 * (2 * n - 1) * 10000 ≤ 3 * u ^ 2) &&
  decide (3 * l ^ 2 ≤ 3141592 ^ 2 * (2 * n + 1) * 10000) &&
  decide (pow64Up (qHi u) * 10000000 < p * 2 * (2 * n - 1) * 17320508 * S) &&
  decide (p * 2 * (2 * n + 1) * 17320509 * S < pow64Dn (qLo l) * 10000000)

private lemma divUp_spec {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (divUp a b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have hnat : a ≤ divUp a b * b := by
    unfold divUp
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hdiv
    omega
  exact_mod_cast hnat

private lemma divDn_spec {a b : ℕ} (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  have hnat : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  exact_mod_cast hnat

private lemma sqUp_spec (y : ℕ) : ((y : ℝ) / (S : ℝ)) ^ 2 ≤ (sqUp y : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < S := by norm_num [S]
  have h1 : ((y * y : ℕ) : ℝ) / (S : ℝ) ≤ (sqUp y : ℝ) := divUp_spec (by norm_num [S])
  have h2 : ((y : ℝ) / (S : ℝ)) ^ 2 = (((y * y : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
    push_cast; ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 hS.le

private lemma sqDn_spec (y : ℕ) : (sqDn y : ℝ) / (S : ℝ) ≤ ((y : ℝ) / (S : ℝ)) ^ 2 := by
  have hS : (0 : ℝ) < S := by norm_num [S]
  have h1 : (sqDn y : ℝ) ≤ ((y * y : ℕ) : ℝ) / (S : ℝ) := divDn_spec (by norm_num [S])
  have h2 : ((y : ℝ) / (S : ℝ)) ^ 2 = (((y * y : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
    push_cast; ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 hS.le

private lemma pow64Up_spec (x : ℕ) : ((x : ℝ) / (S : ℝ)) ^ 64 ≤ (pow64Up x : ℝ) / (S : ℝ) := by
  have step : ∀ (a b : ℕ) (k : ℕ), ((a : ℝ) / S) ^ k ≤ (b : ℝ) / S →
      ((a : ℝ) / S) ^ (2 * k) ≤ (sqUp b : ℝ) / S := by
    intro a b k h
    have hnn : 0 ≤ ((a : ℝ) / S) ^ k := by positivity
    calc
      ((a : ℝ) / S) ^ (2 * k) = (((a : ℝ) / S) ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ ((b : ℝ) / S) ^ 2 := pow_le_pow_left₀ hnn h 2
      _ ≤ (sqUp b : ℝ) / S := sqUp_spec b
  have h1 := sqUp_spec x
  have h2 := step x _ 2 h1
  have h4 := step x _ 4 h2
  have h8 := step x _ 8 h4
  have h16 := step x _ 16 h8
  have h32 := step x _ 32 h16
  simpa [pow64Up] using h32

private lemma pow64Dn_spec (x : ℕ) : (pow64Dn x : ℝ) / (S : ℝ) ≤ ((x : ℝ) / (S : ℝ)) ^ 64 := by
  have step : ∀ (a b : ℕ) (k : ℕ), (b : ℝ) / S ≤ ((a : ℝ) / S) ^ k →
      (sqDn b : ℝ) / S ≤ ((a : ℝ) / S) ^ (2 * k) := by
    intro a b k h
    have hnn : 0 ≤ (b : ℝ) / S := by positivity
    calc
      (sqDn b : ℝ) / S ≤ ((b : ℝ) / S) ^ 2 := sqDn_spec b
      _ ≤ (((a : ℝ) / S) ^ k) ^ 2 := pow_le_pow_left₀ hnn h 2
      _ = ((a : ℝ) / S) ^ (2 * k) := by rw [mul_comm, pow_mul]
  have h1 := sqDn_spec x
  have h2 := step x _ 2 h1
  have h4 := step x _ 4 h2
  have h8 := step x _ 8 h4
  have h16 := step x _ 16 h8
  have h32 := step x _ 32 h16
  simpa [pow64Dn] using h32

private lemma exp_le_qHi (u : ℕ) (hu : u ≤ D) :
    Real.exp ((u : ℝ) / (D : ℝ)) ≤ (qHi u : ℝ) / (S : ℝ) := by
  set t : ℝ := (u : ℝ) / (D : ℝ)
  have hD : (0 : ℝ) < D := by norm_num [D, S]
  have hS : (0 : ℝ) < S := by norm_num [S]
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one hD]
    exact_mod_cast hu
  have hbound := Real.exp_bound' ht0 ht1 (n := 6) (by decide)
  have hsum : (∑ m ∈ Finset.range 6, t ^ m / (m.factorial : ℝ)) +
      t ^ 6 * ((6 : ℕ) + 1) / ((Nat.factorial 6 : ℝ) * (6 : ℕ)) ≤
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 600 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
    have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
    nlinarith
  have hle : Real.exp t ≤
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 600 :=
    hbound.trans hsum
  have h1 : t * S ≤ (divUp (u * S) D : ℝ) := by
    have := divUp_spec (a := u * S) (b := D) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    rw [div_mul_eq_mul_div]; exact this
  have h2 : t ^ 2 / 2 * S ≤ (divUp (u ^ 2 * S) (2 * D ^ 2) : ℝ) := by
    have := divUp_spec (a := u ^ 2 * S) (b := 2 * D ^ 2) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    calc
      ((u : ℝ) / D) ^ 2 / 2 * S = (u : ℝ) ^ 2 * S / (2 * (D : ℝ) ^ 2) := by ring
      _ ≤ _ := this
  have h3 : t ^ 3 / 6 * S ≤ (divUp (u ^ 3 * S) (6 * D ^ 3) : ℝ) := by
    have := divUp_spec (a := u ^ 3 * S) (b := 6 * D ^ 3) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    calc
      ((u : ℝ) / D) ^ 3 / 6 * S = (u : ℝ) ^ 3 * S / (6 * (D : ℝ) ^ 3) := by ring
      _ ≤ _ := this
  have h4 : t ^ 4 / 24 * S ≤ (divUp (u ^ 4 * S) (24 * D ^ 4) : ℝ) := by
    have := divUp_spec (a := u ^ 4 * S) (b := 24 * D ^ 4) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    calc
      ((u : ℝ) / D) ^ 4 / 24 * S = (u : ℝ) ^ 4 * S / (24 * (D : ℝ) ^ 4) := by ring
      _ ≤ _ := this
  have h5 : t ^ 5 / 120 * S ≤ (divUp (u ^ 5 * S) (120 * D ^ 5) : ℝ) := by
    have := divUp_spec (a := u ^ 5 * S) (b := 120 * D ^ 5) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    calc
      ((u : ℝ) / D) ^ 5 / 120 * S = (u : ℝ) ^ 5 * S / (120 * (D : ℝ) ^ 5) := by ring
      _ ≤ _ := this
  have h6 : t ^ 6 / 600 * S ≤ (divUp (u ^ 6 * S) (600 * D ^ 6) : ℝ) := by
    have := divUp_spec (a := u ^ 6 * S) (b := 600 * D ^ 6) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    calc
      ((u : ℝ) / D) ^ 6 / 600 * S = (u : ℝ) ^ 6 * S / (600 * (D : ℝ) ^ 6) := by ring
      _ ≤ _ := this
  rw [le_div_iff₀ hS]
  have hq : (qHi u : ℝ) = (S : ℝ) + divUp (u * S) D + divUp (u ^ 2 * S) (2 * D ^ 2) +
      divUp (u ^ 3 * S) (6 * D ^ 3) + divUp (u ^ 4 * S) (24 * D ^ 4) +
      divUp (u ^ 5 * S) (120 * D ^ 5) + divUp (u ^ 6 * S) (600 * D ^ 6) := by
    unfold qHi; push_cast; ring
  rw [hq]
  have hmul := mul_le_mul_of_nonneg_right hle hS.le
  linarith

private lemma qLo_le_exp (l : ℕ) :
    (qLo l : ℝ) / (S : ℝ) ≤ Real.exp ((l : ℝ) / (D : ℝ)) := by
  set t : ℝ := (l : ℝ) / (D : ℝ)
  have hS : (0 : ℝ) < S := by norm_num [S]
  have ht0 : 0 ≤ t := by positivity
  have hbound := Real.sum_le_exp_of_nonneg ht0 6
  have hsum : ∑ m ∈ Finset.range 6, t ^ m / (m.factorial : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  rw [hsum] at hbound
  have h1 : (((l * S) / D : ℕ) : ℝ) ≤ t * S := by
    have := divDn_spec (a := l * S) (b := D) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    rw [div_mul_eq_mul_div]; exact this
  have h2 : (((l ^ 2 * S) / (2 * D ^ 2) : ℕ) : ℝ) ≤ t ^ 2 / 2 * S := by
    have := divDn_spec (a := l ^ 2 * S) (b := 2 * D ^ 2) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    calc
      _ ≤ (l : ℝ) ^ 2 * S / (2 * (D : ℝ) ^ 2) := this
      _ = ((l : ℝ) / D) ^ 2 / 2 * S := by ring
  have h3 : (((l ^ 3 * S) / (6 * D ^ 3) : ℕ) : ℝ) ≤ t ^ 3 / 6 * S := by
    have := divDn_spec (a := l ^ 3 * S) (b := 6 * D ^ 3) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    calc
      _ ≤ (l : ℝ) ^ 3 * S / (6 * (D : ℝ) ^ 3) := this
      _ = ((l : ℝ) / D) ^ 3 / 6 * S := by ring
  have h4 : (((l ^ 4 * S) / (24 * D ^ 4) : ℕ) : ℝ) ≤ t ^ 4 / 24 * S := by
    have := divDn_spec (a := l ^ 4 * S) (b := 24 * D ^ 4) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    calc
      _ ≤ (l : ℝ) ^ 4 * S / (24 * (D : ℝ) ^ 4) := this
      _ = ((l : ℝ) / D) ^ 4 / 24 * S := by ring
  have h5 : (((l ^ 5 * S) / (120 * D ^ 5) : ℕ) : ℝ) ≤ t ^ 5 / 120 * S := by
    have := divDn_spec (a := l ^ 5 * S) (b := 120 * D ^ 5) (by norm_num [D, S])
    push_cast at this; dsimp [t]
    calc
      _ ≤ (l : ℝ) ^ 5 * S / (120 * (D : ℝ) ^ 5) := this
      _ = ((l : ℝ) / D) ^ 5 / 120 * S := by ring
  rw [div_le_iff₀ hS]
  have hq : (qLo l : ℝ) = (S : ℝ) + (((l * S) / D : ℕ) : ℝ) +
      (((l ^ 2 * S) / (2 * D ^ 2) : ℕ) : ℝ) + (((l ^ 3 * S) / (6 * D ^ 3) : ℕ) : ℝ) +
      (((l ^ 4 * S) / (24 * D ^ 4) : ℕ) : ℝ) + (((l ^ 5 * S) / (120 * D ^ 5) : ℕ) : ℝ) := by
    unfold qLo; push_cast; ring
  rw [hq]
  have hmul := mul_le_mul_of_nonneg_right hbound hS.le
  linarith

private lemma checkOne_sound (n p u l : ℕ) (hn : 10 ≤ n) (hok : checkOne n p u l = true) :
    f ((n : ℝ) - 1 / 2) < (p : ℝ) ∧ (p : ℝ) < f ((n : ℝ) + 1 / 2) := by
  unfold checkOne at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨huD, hu_sq⟩, hl_sq⟩, hlo_chk⟩, hhi_chk⟩ := hok
  have hS : (0 : ℝ) < S := by norm_num [S]
  have hD : (D : ℝ) = 64 * (S : ℝ) := by norm_num [D, S]
  have hpi_lo : (3141592 : ℝ) / 1000000 < Real.pi := by
    have := Real.pi_gt_d6; linarith
  have hpi_hi : Real.pi < (3141593 : ℝ) / 1000000 := by
    have := Real.pi_lt_d6; linarith
  have hs3_lo : (17320508 : ℝ) / 10000000 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (17320509 : ℝ) / 10000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2n1_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2np1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  constructor
  · have harg : Real.pi * Real.sqrt (2 * ((n : ℝ) - 1 / 2) / 3) ≤ (u : ℝ) / S := by
      have hsq : (Real.pi * Real.sqrt (2 * ((n : ℝ) - 1 / 2) / 3)) ^ 2 ≤ ((u : ℝ) / S) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        have h1 : Real.pi ^ 2 ≤ ((3141593 : ℝ) / 1000000) ^ 2 :=
          pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
        have h2 : Real.pi ^ 2 * (2 * ((n : ℝ) - 1 / 2) / 3) ≤
            ((3141593 : ℝ) / 1000000) ^ 2 * ((2 * (n : ℝ) - 1) / 3) := by
          have : 2 * ((n : ℝ) - 1 / 2) / 3 = (2 * (n : ℝ) - 1) / 3 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right h1 (by linarith)
        have h3 : (3141593 : ℝ) ^ 2 * (2 * (n : ℝ) - 1) * 10000 ≤ 3 * (u : ℝ) ^ 2 := by
          have hcast : ((3141593 ^ 2 * (2 * n - 1) * 10000 : ℕ) : ℝ) ≤ ((3 * u ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hu_sq
          push_cast at hcast
          rw [h2n1_cast] at hcast
          linarith
        have hSval : (S : ℝ) = 100000000 := by norm_num [S]
        rw [hSval]
        nlinarith
      nlinarith [sq_nonneg ((u : ℝ) / S - Real.pi * Real.sqrt (2 * ((n : ℝ) - 1 / 2) / 3)),
        Real.pi_pos, Real.sqrt_nonneg (2 * ((n : ℝ) - 1 / 2) / 3),
        div_nonneg (Nat.cast_nonneg u) hS.le]
    have hexp : Real.exp (Real.pi * Real.sqrt (2 * ((n : ℝ) - 1 / 2) / 3)) ≤
        (pow64Up (qHi u) : ℝ) / S := by
      calc
        Real.exp (Real.pi * Real.sqrt (2 * ((n : ℝ) - 1 / 2) / 3))
            ≤ Real.exp ((u : ℝ) / S) := Real.exp_le_exp.mpr harg
        _ = (Real.exp ((u : ℝ) / D)) ^ 64 := by
            rw [← Real.exp_nat_mul, hD]; congr 1; ring
        _ ≤ ((qHi u : ℝ) / S) ^ 64 :=
            pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_qHi u huD) 64
        _ ≤ (pow64Up (qHi u) : ℝ) / S := pow64Up_spec (qHi u)
    unfold f
    have hden_pos : 0 < 4 * ((n : ℝ) - 1 / 2) * Real.sqrt 3 := by
      have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    rw [div_lt_iff₀ hden_pos]
    have hden_gt : 2 * (2 * (n : ℝ) - 1) * (17320508 / 10000000) <
        4 * ((n : ℝ) - 1 / 2) * Real.sqrt 3 := by
      have heq : 4 * ((n : ℝ) - 1 / 2) = 2 * (2 * (n : ℝ) - 1) := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_left hs3_lo (by linarith)
    have hchk : (pow64Up (qHi u) : ℝ) * 10000000 <
        (p : ℝ) * 2 * (2 * (n : ℝ) - 1) * 17320508 * S := by
      have hcast : ((pow64Up (qHi u) * 10000000 : ℕ) : ℝ) <
          ((p * 2 * (2 * n - 1) * 17320508 * S : ℕ) : ℝ) := by
        exact_mod_cast hlo_chk
      push_cast at hcast
      rw [h2n1_cast] at hcast
      linarith
    have hp_pos : (0 : ℝ) < p := by
      by_contra! hp0
      have : (p : ℝ) = 0 := le_antisymm hp0 (Nat.cast_nonneg p)
      rw [this] at hchk
      have hnn : (0 : ℝ) ≤ (pow64Up (qHi u) : ℝ) * 10000000 := by positivity
      linarith
    have hstep1 : (pow64Up (qHi u) : ℝ) / S <
        (p : ℝ) * (2 * (2 * (n : ℝ) - 1) * (17320508 / 10000000)) := by
      rw [div_lt_iff₀ hS]
      linarith
    exact hexp.trans_lt (hstep1.trans (mul_lt_mul_of_pos_left hden_gt hp_pos))
  · have harg : (l : ℝ) / S ≤ Real.pi * Real.sqrt (2 * ((n : ℝ) + 1 / 2) / 3) := by
      have hsq : ((l : ℝ) / S) ^ 2 ≤ (Real.pi * Real.sqrt (2 * ((n : ℝ) + 1 / 2) / 3)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : ((3141592 : ℝ) / 1000000) ^ 2 ≤ Real.pi ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hpi_lo.le 2
        have h2 : ((3141592 : ℝ) / 1000000) ^ 2 * ((2 * (n : ℝ) + 1) / 3) ≤
            Real.pi ^ 2 * (2 * ((n : ℝ) + 1 / 2) / 3) := by
          have : 2 * ((n : ℝ) + 1 / 2) / 3 = (2 * (n : ℝ) + 1) / 3 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : 3 * (l : ℝ) ^ 2 ≤ (3141592 : ℝ) ^ 2 * (2 * (n : ℝ) + 1) * 10000 := by
          have hcast : ((3 * l ^ 2 : ℕ) : ℝ) ≤ ((3141592 ^ 2 * (2 * n + 1) * 10000 : ℕ) : ℝ) := by
            exact_mod_cast hl_sq
          push_cast at hcast
          linarith
        have hSval : (S : ℝ) = 100000000 := by norm_num [S]
        rw [hSval]
        nlinarith
      have hnn1 : 0 ≤ Real.pi * Real.sqrt (2 * ((n : ℝ) + 1 / 2) / 3) :=
        mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ (l : ℝ) / S := div_nonneg (Nat.cast_nonneg l) hS.le
      nlinarith
    have hexp : (pow64Dn (qLo l) : ℝ) / S ≤
        Real.exp (Real.pi * Real.sqrt (2 * ((n : ℝ) + 1 / 2) / 3)) := by
      calc
        (pow64Dn (qLo l) : ℝ) / S ≤ ((qLo l : ℝ) / S) ^ 64 := pow64Dn_spec (qLo l)
        _ ≤ (Real.exp ((l : ℝ) / D)) ^ 64 :=
            pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hS.le) (qLo_le_exp l) 64
        _ = Real.exp ((l : ℝ) / S) := by
            rw [← Real.exp_nat_mul, hD]; congr 1; ring
        _ ≤ Real.exp (Real.pi * Real.sqrt (2 * ((n : ℝ) + 1 / 2) / 3)) :=
            Real.exp_le_exp.mpr harg
    unfold f
    have hden_pos : 0 < 4 * ((n : ℝ) + 1 / 2) * Real.sqrt 3 := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hden_lt : 4 * ((n : ℝ) + 1 / 2) * Real.sqrt 3 <
        2 * (2 * (n : ℝ) + 1) * (17320509 / 10000000) := by
      have heq : 4 * ((n : ℝ) + 1 / 2) = 2 * (2 * (n : ℝ) + 1) := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_left hs3_hi (by positivity)
    have hchk : (p : ℝ) * 2 * (2 * (n : ℝ) + 1) * 17320509 * S <
        (pow64Dn (qLo l) : ℝ) * 10000000 := by
      have hcast : ((p * 2 * (2 * n + 1) * 17320509 * S : ℕ) : ℝ) <
          ((pow64Dn (qLo l) * 10000000 : ℕ) : ℝ) := by
        exact_mod_cast hhi_chk
      push_cast at hcast
      linarith
    have hstep1 : (p : ℝ) * (2 * (2 * (n : ℝ) + 1) * (17320509 / 10000000)) <
        (pow64Dn (qLo l) : ℝ) / S := by
      rw [lt_div_iff₀ hS]
      linarith
    have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    exact (mul_le_mul_of_nonneg_left hden_lt.le hp_nn).trans_lt (hstep1.trans_le hexp)

private def certs : List (ℕ × ℕ) :=
  [
    (790616901, 831187115), (831187380, 869867435), (869867713, 906899493), (906899783, 942477600),
    (942477901, 976760647), (976760959, 1009880536), (1009880858, 1041948190), (1041948523, 1073057951),
    (1073058294, 1103290851), (1103291203, 1132717104), (1132717465, 1161398025), (1161398396, 1189387535),
    (1189387914, 1216733349), (1216733737, 1243477936), (1243478333, 1269659290), (1269659695, 1295311564),
    (1295311978, 1320465594), (1320466015, 1345149330), (1345149759, 1369388204), (1369388641, 1393205437),
    (1393205882, 1416622294), (1416622746, 1439658314), (1439658773, 1462331493), (1462331960, 1484658456),
    (1484658930, 1506654594), (1506655075, 1528334192), (1528334679, 1549710533), (1549711028, 1570796000),
    (1570796501, 1591602151), (1591602659, 1612139802), (1612140317, 1632419088), (1632419608, 1652449519),
    (1652450046, 1672240039), (1672240572, 1691799067), (1691799607, 1711134541), (1711135087, 1730253957),
    (1730254508, 1749164398), (1749164955, 1767872570), (1767873134, 1786384830), (1786385399, 1804707205),
    (1804707780, 1822845421), (1822846003, 1840804923), (1840805510, 1858590891), (1858591484, 1876208260),
    (1876208859, 1893661736), (1893662340, 1910955810), (1910956419, 1928094770), (1928095385, 1945082717),
    (1945083338, 1961923575), (1961924200, 1978621098), (1978621728, 1995178885), (1995179521, 2011600387),
    (2011601029, 2027888916), (2027889562, 2044047648), (2044048300, 2060079640), (2060080297, 2075987827),
    (2075988489, 2091775035), (2091775701, 2107443980), (2107444652, 2122997283), (2122997960, 2138437467),
    (2138438149, 2153766964), (2153767651, 2168988122), (2168988813, 2184103204), (2184103900, 2199114400),
    (2199115101, 2214023820), (2214024526, 2228833509), (2228834220, 2243545441), (2243546157, 2258161527),
    (2258162247, 2272683616), (2272684340, 2287113498), (2287114227, 2301452908), (2301453642, 2315703527),
    (2315704265, 2329866983), (2329867726, 2343944857), (2343945605, 2357938682), (2357939434, 2371849946),
    (2371850702, 2385680092), (2385680852, 2399430523), (2399431288, 2413102603), (2413103372, 2426697655),
    (2426698428, 2440216966), (2440217744, 2453661789), (2453662572, 2467033342), (2467034129, 2480332810),
    (2480333600, 2493561345), (2493562140, 2506720072), (2506720871, 2519810083), (2519810886, 2532832444),
    (2532833251, 2545788193), (2545789004, 2558678342), (2558679158, 2571503878), (2571504698, 2584265762),
    (2584266586, 2596964933), (2596965761, 2609602307), (2609603139, 2622178776), (2622179612, 2634695214),
    (2634696054, 2647152471), (2647153315, 2659551380), (2659552227, 2671892752), (2671893603, 2684177381),
    (2684178236, 2696406043), (2696406902, 2708579495), (2708580359, 2720698480), (2720699347, 2732763721),
    (2732764592, 2744775927), (2744776802, 2756735791), (2756736670, 2768643993), (2768644875, 2780501195),
    (2780502081, 2792308047), (2792308937, 2804065186), (2804066079, 2815773233)
  ]

private def checkAll : Bool :=
  let tbl := partList 120
  (List.range 111).all fun i =>
    let ul := certs.getD i (0, 0)
    checkOne (i + 10) (tbl.getD (i + 10) 0) ul.1 ul.2

set_option maxHeartbeats 2000000 in
private lemma checkAll_true : checkAll = true := by decide +kernel

end OeisA306631H2Proof

theorem OMA.solution : OMA.R_oeis_a306631_R1.H2 := by
  intro n hn10 hn121
  have hmem : n - 10 ∈ List.range 111 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp OeisA306631H2Proof.checkAll_true (n - 10) hmem
  have hidx : n - 10 + 10 = n := by omega
  rw [hidx] at hall
  have hp : (OeisA306631H2Proof.partList 120).getD n 0 = Fintype.card (Nat.Partition n) := by
    rw [OeisA306631H2Proof.partList_getD 120 n hn121,
      ← OeisA306631H2Proof.card_partition_eq_partRec n 120 (by omega)]
  have hbr := OeisA306631H2Proof.checkOne_sound n _ _ _ hn10 hall
  rwa [hp] at hbr
