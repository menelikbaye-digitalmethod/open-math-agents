import OMAStatements.S_oeis_a387640

namespace OMA.P_oeis_a387640

open OMA.S_oeis_a387640

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_reverse_append (k : ℕ) :
    (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  simp [terms]

private lemma terms_reverse_getD_eq (k n : ℕ) (h : n < k + 2) :
    (terms (k + 1)).reverse.getD n 0 = (terms k).reverse.getD n 0 := by
  rw [terms_reverse_append]
  have hlen : n < (terms k).reverse.length := by simp [terms_length, h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

private lemma terms_reverse_getD_of_le (k m n : ℕ) (hkm : k ≤ m) (hn : n < k + 2) :
    (terms m).reverse.getD n 0 = (terms k).reverse.getD n 0 := by
  induction hkm with
  | refl => rfl
  | @step m hkm ih =>
    have hle : k ≤ m := hkm
    rw [terms_reverse_getD_eq m n (by omega), ih]

private lemma A386482_eq_getD {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 2) :
    A386482 n = (terms k).reverse.getD (n - 1) 0 := by
  unfold A386482
  by_cases h : k ≤ n
  · exact terms_reverse_getD_of_le k n (n - 1) h (by omega)
  · exact (terms_reverse_getD_of_le n k (n - 1) (by omega) (by omega)).symm

private lemma A386482_one : A386482 1 = 1 := by
  rw [A386482_eq_getD (k := 0) (by omega) (by omega)]
  rfl

private lemma A386482_two : A386482 2 = 2 := by
  rw [A386482_eq_getD (k := 0) (by omega) (by omega)]
  rfl

private lemma A386482_succ_add_two (k : ℕ) : A386482 (k + 3) = next (terms k) := by
  rw [A386482_eq_getD (k := k + 1) (by omega) (by omega)]
  rw [terms_reverse_append]
  have hlen : (terms k).reverse.length = k + 2 := by simp [terms_length]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen]

private lemma headD_terms (k : ℕ) : (terms k).headD 0 = A386482 (k + 2) := by
  cases k with
  | zero =>
    rw [A386482_two]
    rfl
  | succ k =>
    rw [A386482_succ_add_two]
    rfl

private lemma mem_terms_iff (k x : ℕ) :
    x ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 2 ∧ A386482 i = x := by
  rw [← List.mem_reverse]
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hlen : (terms k).reverse.length = k + 2 := by simp [terms_length]
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [A386482_eq_getD (k := k) (by omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · rintro ⟨i, hi1, hi2, rfl⟩
    rw [A386482_eq_getD hi1 hi2]
    have hlen : i - 1 < (terms k).reverse.length := by simp [terms_length]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem hlen

private lemma next_spec (l : List ℕ) (hl : 2 ≤ l.headD 0) :
    2 ≤ next l ∧ next l ∉ l := by
  unfold next
  dsimp only
  set h := l.headD 0
  set P : ℕ → Prop := fun k => 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k h
  set g := Nat.findGreatest P (h - 1)
  change 2 ≤ (if g ≠ 0 then g else sInf {k : ℕ | h < k ∧ k ∉ l ∧ 1 < Nat.gcd k h}) ∧
    (if g ≠ 0 then g else sInf {k : ℕ | h < k ∧ k ∉ l ∧ 1 < Nat.gcd k h}) ∉ l
  by_cases hg : g ≠ 0
  · rw [if_pos hg]
    have hP : P g := by
      have hex : ∃ m ≤ h - 1, P m := by
        by_contra hno
        push Not at hno
        exact hg (Nat.findGreatest_eq_zero_iff.mpr fun m _ hmle => hno m hmle)
      rcases hex with ⟨m, hmle, hmP⟩
      exact Nat.findGreatest_spec hmle hmP
    have hge2 : 2 ≤ g := by
      by_contra hlt
      have hg1 : g = 1 := by omega
      have hgcd := hP.2.2
      rw [hg1, Nat.gcd_one_left] at hgcd
      omega
    exact ⟨hge2, hP.2.1⟩
  · rw [if_neg hg]
    have hne : {k : ℕ | h < k ∧ k ∉ l ∧ 1 < Nat.gcd k h}.Nonempty := by
      let M := l.foldr max h
      refine ⟨(M + 2) * h, ?_, ?_, ?_⟩
      · nlinarith
      · intro hmem
        have hle : (M + 2) * h ≤ M := by
          have : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max h := by
            intro xs
            induction xs with
            | nil => intro x hx; cases hx
            | cons a t ih =>
              intro x hx
              simp only [List.foldr_cons]
              rcases List.mem_cons.mp hx with rfl | ht
              · exact le_max_left _ _
              · exact le_trans (ih x ht) (le_max_right _ _)
          exact this l _ hmem
        nlinarith
      · rw [Nat.gcd_comm, Nat.gcd_mul_left_right]
        omega
    have hmem := Nat.sInf_mem hne
    have hgt : h < sInf {k : ℕ | h < k ∧ k ∉ l ∧ 1 < Nat.gcd k h} := hmem.1
    exact ⟨by omega, hmem.2.1⟩

private lemma A386482_ge_two (n : ℕ) (hn : 2 ≤ n) : 2 ≤ A386482 n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero => rw [A386482_two]
  | succ k ih =>
    rw [A386482_succ_add_two]
    have hhead : 2 ≤ (terms k).headD 0 := by rw [headD_terms]; exact ih (by omega)
    exact (next_spec (terms k) hhead).1

private lemma A386482_nodup_gt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    A386482 i ≠ A386482 j := by
  by_cases hj2 : j = 2
  · have hi1 : i = 1 := by omega
    rw [hi1, hj2, A386482_one, A386482_two]
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    rw [A386482_succ_add_two]
    have hhead : 2 ≤ (terms k).headD 0 := by
      rw [headD_terms]; exact A386482_ge_two (k + 2) (by omega)
    have hnot : next (terms k) ∉ terms k := (next_spec (terms k) hhead).2
    intro heq
    apply hnot
    rw [← heq, mem_terms_iff]
    exact ⟨i, hi, by omega, rfl⟩

private lemma A386482_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : A386482 i = A386482 j) :
    i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (A386482_nodup_gt hi hlt h)
  · rfl
  · exact False.elim (A386482_nodup_gt hj hgt h.symm)

private lemma step_down_even {s m : ℕ} (hs : 2 ≤ s) (hm : 2 ≤ m)
    (hcur : A386482 s = 2 * m)
    (hunused : ∀ i : ℕ, 1 ≤ i → i < s → A386482 i ≠ 2 * (m - 1)) :
    A386482 (s + 1) = 2 * (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  rw [show k + 2 + 1 = k + 3 by omega, A386482_succ_add_two]
  unfold next
  have hhead : (terms k).headD 0 = 2 * m := by rw [headD_terms, hcur]
  rw [hhead]
  set P : ℕ → Prop := fun x => 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x (2 * m)
  have hP_even : P (2 * (m - 1)) := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [mem_terms_iff]
      rintro ⟨i, hi1, hi2, hi3⟩
      by_cases his : i < k + 2
      · exact hunused i hi1 his hi3
      · have hik : i = k + 2 := by omega
        rw [hik, hcur] at hi3
        omega
    · have hdvd : 2 ∣ Nat.gcd (2 * (m - 1)) (2 * m) :=
        Nat.dvd_gcd ⟨m - 1, rfl⟩ ⟨m, rfl⟩
      have hpos : 0 < Nat.gcd (2 * (m - 1)) (2 * m) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      exact lt_of_lt_of_le (by decide) (Nat.le_of_dvd hpos hdvd)
  have hnot_odd : ¬ P (2 * m - 1) := by
    rintro ⟨_, _, hgcd⟩
    have hcop : Nat.gcd (2 * m - 1) (2 * m) = 1 := by
      have h1 : 2 * m = (2 * m - 1) + 1 := by omega
      rw [h1]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    omega
  have hfg : Nat.findGreatest P (2 * m - 1) = 2 * (m - 1) := by
    apply le_antisymm
    · have hle := Nat.findGreatest_le (P := P) (2 * m - 1)
      by_contra hgt
      have heq : Nat.findGreatest P (2 * m - 1) = 2 * m - 1 := by omega
      have hPtop : P (2 * m - 1) := by
        rw [← heq]
        exact Nat.findGreatest_spec (m := 2 * (m - 1)) (by omega) hP_even
      exact hnot_odd hPtop
    · exact Nat.le_findGreatest (by omega) hP_even
  dsimp only
  change (if Nat.findGreatest P (2 * m - 1) ≠ 0 then Nat.findGreatest P (2 * m - 1) else _) = _
  rw [hfg, if_pos (by omega)]

private lemma even_descent_block {s m u : ℕ} (hs : 2 ≤ s) (hum : u ≤ m) (hu : 1 ≤ u)
    (hcur : A386482 s = 2 * m)
    (hunused : ∀ j : ℕ, u ≤ j → j < m → ∀ i : ℕ, 1 ≤ i → i < s → A386482 i ≠ 2 * j) :
    ∀ d : ℕ, d ≤ m - u → A386482 (s + d) = 2 * (m - d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    cases d with
    | zero => simpa using hcur
    | succ d =>
      have hprev := ih d (by omega) (by omega)
      rw [← Nat.add_assoc]
      have hstep := step_down_even (s := s + d) (m := m - d) (by omega) (by omega) hprev (by
        intro i hi1 hi2
        by_cases his : i < s
        · exact hunused (m - d - 1) (by omega) (by omega) i hi1 his
        · obtain ⟨e, rfl⟩ : ∃ e, i = s + e := ⟨i - s, by omega⟩
          rw [ih e (by omega) (by omega)]
          omega)
      rw [hstep, show m - d - 1 = m - (d + 1) by omega]

private lemma even_appears_le {M : ℕ} (hM : ∃ t, 1 ≤ t ∧ A386482 t = 2 * M) :
    ∀ j : ℕ, 1 ≤ j → j ≤ M → ∃ t, 1 ≤ t ∧ A386482 t = 2 * j := by
  intro j hj1 hjM
  by_contra hno
  push Not at hno
  let S : Set ℕ := {t | 1 ≤ t ∧ ∃ m : ℕ, j < m ∧ A386482 t = 2 * m}
  have hSne : S.Nonempty := by
    rcases hM with ⟨t, ht1, ht2⟩
    have hjlt : j < M := by
      rcases lt_or_eq_of_le hjM with hlt | rfl
      · exact hlt
      · exact False.elim (hno t ht1 ht2)
    exact ⟨t, ht1, M, hjlt, ht2⟩
  let s := sInf S
  have hs_mem : s ∈ S := Nat.sInf_mem hSne
  rcases hs_mem with ⟨hs1, m, hjm, hcur⟩
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs_eq : s = 1 := by omega
    rw [hs_eq, A386482_one] at hcur
    omega
  have hunused : ∀ r : ℕ, j ≤ r → r < m → ∀ i : ℕ, 1 ≤ i → i < s → A386482 i ≠ 2 * r := by
    intro r hr1 hr2 i hi1 his heq
    by_cases hrj : r = j
    · subst hrj; exact hno i hi1 heq
    · have hiS : i ∈ S := ⟨hi1, r, by omega, heq⟩
      exact absurd (Nat.sInf_le hiS) (by omega)
  have hdesc := even_descent_block hs2 (by omega) hj1 hcur hunused (m - j) (le_refl _)
  have hsub : m - (m - j) = j := by omega
  rw [hsub] at hdesc
  exact hno (s + (m - j)) (by omega) hdesc

private lemma even_block_exists {x : ℕ} (hx : 2 ≤ x)
    (hex : ∃ t, 1 ≤ t ∧ A386482 t = 2 * x) :
    ∃ L M s : ℕ, 2 ≤ L ∧ L ≤ x ∧ x ≤ M ∧ 3 ≤ s ∧
      (∀ j : ℕ, 1 ≤ j → j < L → ∃ t, 1 ≤ t ∧ t < s ∧ A386482 t = 2 * j) ∧
      (∀ j : ℕ, L ≤ j → j ≤ M → A386482 (s + (M - j)) = 2 * j) ∧
      (∀ j t : ℕ, M < j → 1 ≤ t → A386482 t = 2 * j → s + (M - L) < t) := by
  let S : Set ℕ := {t | 1 ≤ t ∧ ∃ m : ℕ, x ≤ m ∧ A386482 t = 2 * m}
  have hSne : S.Nonempty := by
    rcases hex with ⟨t, ht1, ht2⟩
    exact ⟨t, ht1, x, le_refl _, ht2⟩
  let s := sInf S
  have hs_mem : s ∈ S := Nat.sInf_mem hSne
  rcases hs_mem with ⟨hs1, M, hxM, hcur⟩
  have hs3 : 3 ≤ s := by
    by_contra hlt
    have : s = 1 ∨ s = 2 := by omega
    rcases this with hs1' | hs2'
    · rw [hs1', A386482_one] at hcur; omega
    · rw [hs2', A386482_two] at hcur; omega
  let U : Set ℕ := {u | 1 ≤ u ∧ u ≤ x ∧
    ∀ j : ℕ, u ≤ j → j < M → ∀ i : ℕ, 1 ≤ i → i < s → A386482 i ≠ 2 * j}
  have hUne : U.Nonempty := by
    refine ⟨x, by omega, le_refl _, ?_⟩
    intro j hj1 _ i hi1 his heq
    have hiS : i ∈ S := ⟨hi1, j, hj1, heq⟩
    exact absurd (Nat.sInf_le hiS) (by omega)
  let L := sInf U
  have hL_mem : L ∈ U := Nat.sInf_mem hUne
  rcases hL_mem with ⟨hL1, hLx, hLunused⟩
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL_eq : L = 1 := by omega
    rw [hL_eq] at hLunused
    exact hLunused 1 (le_refl _) (by omega) 2 (by omega) (by omega) A386482_two
  have hdesc : ∀ j : ℕ, L ≤ j → j ≤ M → A386482 (s + (M - j)) = 2 * j := by
    intro j hjL hjM
    have h := even_descent_block (by omega) (by omega) (by omega) hcur hLunused (M - j) (by omega)
    rwa [show M - (M - j) = j by omega] at h
  have hbelow : ∀ j : ℕ, 1 ≤ j → j < L → ∃ t, 1 ≤ t ∧ t < s ∧ A386482 t = 2 * j := by
    have hLm1 : ∃ t, 1 ≤ t ∧ t < s ∧ A386482 t = 2 * (L - 1) := by
      by_contra hno
      push Not at hno
      have hLm1U : L - 1 ∈ U := by
        refine ⟨by omega, by omega, ?_⟩
        intro j hj1 hj2 i hi1 his heq
        by_cases hjeq : j = L - 1
        · subst hjeq; exact hno i hi1 his heq
        · exact hLunused j (by omega) hj2 i hi1 his heq
      exact absurd (Nat.sInf_le hLm1U) (by omega)
    intro j hj1 hjL
    by_cases hjeq : j = L - 1
    · subst hjeq; exact hLm1
    · by_contra hno
      push Not at hno
      let T : Set ℕ := {t | 1 ≤ t ∧ t < s ∧ ∃ m : ℕ, j < m ∧ A386482 t = 2 * m}
      have hTne : T.Nonempty := by
        rcases hLm1 with ⟨t, ht1, hts, ht2⟩
        exact ⟨t, ht1, hts, L - 1, by omega, ht2⟩
      let t0 := sInf T
      have ht0_mem : t0 ∈ T := Nat.sInf_mem hTne
      rcases ht0_mem with ⟨ht0_1, ht0_s, m0, hjm0, ht0_cur⟩
      have hm0_lt_x : m0 < x := by
        by_contra hge
        have ht0S : t0 ∈ S := ⟨ht0_1, m0, by omega, ht0_cur⟩
        exact absurd (Nat.sInf_le ht0S) (by omega)
      have ht0_2 : 2 ≤ t0 := by
        by_contra hlt
        have : t0 = 1 := by omega
        rw [this, A386482_one] at ht0_cur
        omega
      have ht0_unused : ∀ r : ℕ, j ≤ r → r < m0 → ∀ i : ℕ, 1 ≤ i → i < t0 → A386482 i ≠ 2 * r := by
        intro r hr1 hr2 i hi1 hit0 heq
        by_cases hrj : r = j
        · subst hrj; exact hno i hi1 (by omega) heq
        · have hiT : i ∈ T := ⟨hi1, by omega, r, by omega, heq⟩
          exact absurd (Nat.sInf_le hiT) (by omega)
      have hdesc0 := even_descent_block ht0_2 (by omega) hj1 ht0_cur ht0_unused
      have hlt_s : t0 + (m0 - j) < s := by
        by_contra hge
        have hd_le : s - t0 ≤ m0 - j := by omega
        have hs_val := hdesc0 (s - t0) hd_le
        rw [show t0 + (s - t0) = s by omega, hcur] at hs_val
        omega
      have hj_val := hdesc0 (m0 - j) (le_refl _)
      rw [show m0 - (m0 - j) = j by omega] at hj_val
      exact hno (t0 + (m0 - j)) (by omega) hlt_s hj_val
  have habove : ∀ j t : ℕ, M < j → 1 ≤ t → A386482 t = 2 * j → s + (M - L) < t := by
    intro j t hjM ht1 ht2
    have hts : s ≤ t := Nat.sInf_le ⟨ht1, j, by omega, ht2⟩
    by_contra hle
    have hd : t - s ≤ M - L := by omega
    have hval := hdesc (M - (t - s)) (by omega) (by omega)
    rw [show M - (M - (t - s)) = t - s by omega, show s + (t - s) = t by omega, ht2] at hval
    omega
  exact ⟨L, M, s, hL2, hLx, hxM, hs3, hbelow, hdesc, habove⟩

private lemma firstIdx_two : firstIdx 2 = 2 := by
  unfold firstIdx
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, by rw [A386482_two]⟩
  · have hne : {k : ℕ | 1 ≤ k ∧ 2 ∣ A386482 k}.Nonempty := ⟨2, by omega, by rw [A386482_two]⟩
    have hm := Nat.sInf_mem hne
    have hm1 := hm.1
    by_contra hlt
    have h1 : sInf {k : ℕ | 1 ≤ k ∧ 2 ∣ A386482 k} = 1 := by omega
    have hdvd := hm.2
    rw [h1, A386482_one] at hdvd
    omega

private lemma appears_two : Appears 2 := ⟨2, by omega, by rw [A386482_two]⟩

private lemma firstIdx_odd_eq {p t : ℕ} (hconj : ConjA387523) (hp : p.Prime) (hp2 : 2 < p)
    (ht1 : 1 ≤ t) (ht2 : A386482 t = 2 * p) : firstIdx p = t := by
  have happ : Appears p := ⟨t, ht1, by rw [ht2]; exact dvd_mul_left p 2⟩
  have hm := Nat.sInf_mem happ
  have hmin : ∀ m : ℕ, 1 ≤ m → m < firstIdx p → ¬ p ∣ A386482 m := by
    intro m hm1 hmlt hdvd
    have hle : firstIdx p ≤ m := Nat.sInf_le ⟨hm1, hdvd⟩
    omega
  have hval : A386482 (firstIdx p) = 2 * p := hconj p hp hp2 (firstIdx p) hm.1 hm.2 hmin
  exact A386482_inj hm.1 ht1 (hval.trans ht2.symm)

private lemma firstIdx_odd_gt_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (happ : Appears p) :
    2 < firstIdx p := by
  have hm := Nat.sInf_mem happ
  have hm1 : 1 ≤ firstIdx p := hm.1
  have hm2 : p ∣ A386482 (firstIdx p) := hm.2
  by_contra hle
  have : firstIdx p = 1 ∨ firstIdx p = 2 := by omega
  rcases this with h1 | h2
  · rw [h1, A386482_one] at hm2
    exact absurd (Nat.le_of_dvd (by omega) hm2) (by omega)
  · rw [h2, A386482_two] at hm2
    exact absurd (Nat.le_of_dvd (by omega) hm2) (by omega)

private lemma rank_two_zero : Rank 2 0 := by
  refine ⟨Nat.prime_two, appears_two, ?_⟩
  have hempty : {q : ℕ | q.Prime ∧ Appears q ∧
      (firstIdx q < firstIdx 2 ∨ (firstIdx q = firstIdx 2 ∧ q < 2))} = ∅ := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hq happ hord
    rw [firstIdx_two] at hord
    by_cases hq2 : q = 2
    · subst hq2; rw [firstIdx_two] at hord; omega
    · have hgt := firstIdx_odd_gt_two hq (by have := hq.two_le; omega) happ
      omega
  rw [hempty, Set.ncard_empty]

private lemma ncard_primes_lt_nth (k : ℕ) :
    Set.ncard {q : ℕ | q.Prime ∧ q < Nat.nth Nat.Prime k} = k := by
  have hinf := Nat.infinite_setOfPred_prime
  have hset : {q : ℕ | q.Prime ∧ q < Nat.nth Nat.Prime k} =
      ((Finset.range (Nat.nth Nat.Prime k)).filter Nat.Prime : Set ℕ) := by
    ext q
    simp [Finset.mem_range, and_comm]
  rw [hset, Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range,
    Nat.count_nth_of_infinite hinf k]

private lemma nth_prime_mem_block {L M k : ℕ}
    (hL : 2 ≤ L)
    (hA : Set.ncard {q : ℕ | q.Prime ∧ (q = 2 ∨ q < L)} ≤ k)
    (hB : k < Set.ncard {q : ℕ | q.Prime ∧ q ≤ M}) :
    2 < Nat.nth Nat.Prime k ∧ L ≤ Nat.nth Nat.Prime k ∧ Nat.nth Nat.Prime k ≤ M := by
  set p := Nat.nth Nat.Prime k
  have hp : p.Prime := Nat.prime_nth_prime k
  have hk : Set.ncard {q : ℕ | q.Prime ∧ q < p} = k := ncard_primes_lt_nth k
  have hfinM : {q : ℕ | q.Prime ∧ q ≤ M}.Finite :=
    (Set.finite_le_nat M).subset fun _ h => h.2
  have hfinL : {q : ℕ | q.Prime ∧ (q = 2 ∨ q < L)}.Finite :=
    (Set.finite_le_nat L).subset fun q h => by change q ≤ L; rcases h.2 with rfl | hlt <;> omega
  have hp_gt2 : 2 < p := by
    by_contra hle
    have hp2 : p = 2 := by have := hp.two_le; omega
    have h2mem : (2 : ℕ) ∈ {q : ℕ | q.Prime ∧ (q = 2 ∨ q < L)} := ⟨Nat.prime_two, Or.inl rfl⟩
    have hpos : 0 < Set.ncard {q : ℕ | q.Prime ∧ (q = 2 ∨ q < L)} :=
      (Set.ncard_pos hfinL).mpr ⟨2, h2mem⟩
    have hk0 : k = 0 := by
      rw [← hk, hp2]
      have : {q : ℕ | q.Prime ∧ q < 2} = ∅ := by
        ext q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hq; have := hq.two_le; omega
      rw [this, Set.ncard_empty]
    omega
  have hpL : L ≤ p := by
    by_contra hlt
    have hss : {q : ℕ | q.Prime ∧ q < p} ⊂ {q : ℕ | q.Prime ∧ (q = 2 ∨ q < L)} := by
      refine ⟨fun q hq => ⟨hq.1, Or.inr (by have := hq.2; omega)⟩, ?_⟩
      intro hsub
      have hpmem : p ∈ {q : ℕ | q.Prime ∧ (q = 2 ∨ q < L)} := ⟨hp, Or.inr (by omega)⟩
      exact absurd (hsub hpmem).2 (lt_irrefl p)
    have hlt_card := Set.ncard_lt_ncard hss hfinL
    omega
  have hpM : p ≤ M := by
    by_contra hgt
    have hss : {q : ℕ | q.Prime ∧ q ≤ M} ⊆ {q : ℕ | q.Prime ∧ q < p} :=
      fun q hq => ⟨hq.1, by have := hq.2; omega⟩
    have hfinP : {q : ℕ | q.Prime ∧ q < p}.Finite :=
      (Set.finite_lt_nat p).subset fun _ h => h.2
    have hle_card := Set.ncard_le_ncard hss hfinP
    omega
  exact ⟨hp_gt2, hpL, hpM⟩

end OMA.P_oeis_a387640

theorem OMA.solution : type_of% @OMA.S_oeis_a387640.main := by
  open OMA.S_oeis_a387640 OMA.P_oeis_a387640 in
  intro hconj n m hn hm hrank
  by_cases hm1 : m = 1
  · subst hm1
    have hnth0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    simp only [Nat.sub_self, hnth0] at hrank ⊢
    have hn1 : n - 1 = 0 := by
      have h2 := rank_two_zero.2.2
      exact hrank.2.2.symm.trans h2
    have hn_eq : n = 1 := by omega
    subst hn_eq
    simpa [hnth0] using rank_two_zero
  · set p := Nat.nth Nat.Prime (m - 1)
    have hp : p.Prime := Nat.prime_nth_prime (m - 1)
    have hp2 : 2 < p := by
      have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      have : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (m - 1) := hmono (by omega)
      rwa [Nat.nth_prime_zero_eq_two] at this
    have happ_p : Appears p := hrank.2.1
    have hfirst_val_p : A386482 (firstIdx p) = 2 * p := by
      have hm_mem := Nat.sInf_mem happ_p
      refine hconj p hp hp2 (firstIdx p) hm_mem.1 hm_mem.2 ?_
      intro j hj1 hjlt hdvd
      have hle : firstIdx p ≤ j := Nat.sInf_le ⟨hj1, hdvd⟩
      omega
    have hex_p : ∃ t, 1 ≤ t ∧ A386482 t = 2 * p :=
      ⟨firstIdx p, (Nat.sInf_mem happ_p).1, hfirst_val_p⟩
    obtain ⟨L, M, s, hL2, hLp, hpM, hs3, hbelow, hdesc, habove⟩ :=
      even_block_exists (by omega) hex_p
    let P_below : Set ℕ := {q : ℕ | q.Prime ∧ (q = 2 ∨ q < L)}
    let P_block : Set ℕ := {q : ℕ | q.Prime ∧ 2 < q ∧ L ≤ q ∧ q ≤ M}
    have hfin_below : P_below.Finite :=
      (Set.finite_le_nat L).subset fun q h => by change q ≤ L; rcases h.2 with rfl | hlt <;> omega
    have hfin_block : P_block.Finite :=
      (Set.finite_le_nat M).subset fun _ h => h.2.2.2
    have hdisj : Disjoint P_below P_block := by
      rw [Set.disjoint_left]
      rintro q ⟨_, hq2 | hqL⟩ ⟨_, hgt2, hgeL, _⟩ <;> omega
    have hunion : P_below ∪ P_block = {q : ℕ | q.Prime ∧ q ≤ M} := by
      ext q
      simp only [Set.mem_union, Set.mem_setOf_eq, P_below, P_block]
      constructor
      · rintro (⟨hq, rfl | hqL⟩ | ⟨hq, _, _, hqM⟩)
        · exact ⟨hq, by omega⟩
        · exact ⟨hq, by omega⟩
        · exact ⟨hq, hqM⟩
      · rintro ⟨hq, hqM⟩
        by_cases hq2 : q = 2
        · exact Or.inl ⟨hq, Or.inl hq2⟩
        · by_cases hqL : q < L
          · exact Or.inl ⟨hq, Or.inr hqL⟩
          · exact Or.inr ⟨hq, by have := hq.two_le; omega, by omega, hqM⟩
    have hblock_firstIdx : ∀ y ∈ P_block, Appears y ∧ firstIdx y = s + (M - y) := by
      rintro y ⟨hy, hy2, hyL, hyM⟩
      have hval := hdesc y hyL hyM
      refine ⟨⟨s + (M - y), by omega, by rw [hval]; exact dvd_mul_left y 2⟩, ?_⟩
      exact firstIdx_odd_eq hconj hy hy2 (by omega) hval
    have hbelow_lt : ∀ q ∈ P_below, Appears q ∧ firstIdx q < s := by
      rintro q ⟨hq, rfl | hqL⟩
      · exact ⟨appears_two, by rw [firstIdx_two]; omega⟩
      · by_cases hq2 : q = 2
        · subst hq2; exact ⟨appears_two, by rw [firstIdx_two]; omega⟩
        · obtain ⟨t, ht1, hts, ht2⟩ := hbelow q (by have := hq.two_le; omega) hqL
          have hfi := firstIdx_odd_eq hconj hq (by have := hq.two_le; omega) ht1 ht2
          exact ⟨⟨t, ht1, by rw [ht2]; exact dvd_mul_left q 2⟩, by omega⟩
    have hrank_eq : ∀ y ∈ P_block,
        Set.ncard {q : ℕ | q.Prime ∧ Appears q ∧
          (firstIdx q < firstIdx y ∨ (firstIdx q = firstIdx y ∧ q < y))} =
        P_below.ncard + Set.ncard {q ∈ P_block | y < q} := by
      intro y hy
      have hset : {q : ℕ | q.Prime ∧ Appears q ∧
          (firstIdx q < firstIdx y ∨ (firstIdx q = firstIdx y ∧ q < y))} =
          P_below ∪ {q ∈ P_block | y < q} := by
        ext q
        simp only [Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨hq, happ_q, hord⟩
          by_cases hq_b : q ∈ P_below
          · exact Or.inl hq_b
          · right
            have hq2 : 2 < q := by
              have := hq.two_le
              by_contra hle
              exact hq_b ⟨hq, Or.inl (by omega)⟩
            have hqL : L ≤ q := by
              by_contra hlt
              exact hq_b ⟨hq, Or.inr (by omega)⟩
            have hfy := (hblock_firstIdx y hy).2
            have hqM : q ≤ M := by
              by_contra hgt
              have hq_val : A386482 (firstIdx q) = 2 * q := by
                have hm_q := Nat.sInf_mem happ_q
                refine hconj q hq hq2 (firstIdx q) hm_q.1 hm_q.2 ?_
                intro j hj1 hjlt hdvd
                have hle : firstIdx q ≤ j := Nat.sInf_le ⟨hj1, hdvd⟩
                omega
              have hgt_t := habove q (firstIdx q) (by omega) (Nat.sInf_mem happ_q).1 hq_val
              have hyL := hy.2.2.1
              omega
            have hq_blk : q ∈ P_block := ⟨hq, hq2, hqL, hqM⟩
            have hfq := (hblock_firstIdx q hq_blk).2
            have hyM := hy.2.2.2
            refine ⟨hq_blk, ?_⟩
            rcases hord with hlt | ⟨heq, hltq⟩
            · omega
            · omega
        · rintro (hq_b | ⟨hq_blk, hyq⟩)
          · obtain ⟨happ_q, hlt_s⟩ := hbelow_lt q hq_b
            have hfy := (hblock_firstIdx y hy).2
            exact ⟨hq_b.1, happ_q, Or.inl (by omega)⟩
          · obtain ⟨happ_q, hfq⟩ := hblock_firstIdx q hq_blk
            have hfy := (hblock_firstIdx y hy).2
            have hqM := hq_blk.2.2.2
            exact ⟨hq_blk.1, happ_q, Or.inl (by omega)⟩
      rw [hset]
      have hdisj' : Disjoint P_below {q ∈ P_block | y < q} :=
        hdisj.mono_right (fun _ h => h.1)
      exact Set.ncard_union_eq hdisj' hfin_below (hfin_block.subset fun _ h => h.1)
    have hlt_eq : ∀ y ∈ P_block,
        Set.ncard {q : ℕ | q.Prime ∧ q < y} =
        P_below.ncard + Set.ncard {q ∈ P_block | q < y} := by
      intro y hy
      have hset : {q : ℕ | q.Prime ∧ q < y} = P_below ∪ {q ∈ P_block | q < y} := by
        ext q
        simp only [Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨hq, hqy⟩
          by_cases hq_b : q ∈ P_below
          · exact Or.inl hq_b
          · right
            have hq2 : 2 < q := by
              have := hq.two_le; by_contra hle; exact hq_b ⟨hq, Or.inl (by omega)⟩
            have hqL : L ≤ q := by
              by_contra hlt; exact hq_b ⟨hq, Or.inr (by omega)⟩
            exact ⟨⟨hq, hq2, hqL, by have := hy.2.2.2; omega⟩, hqy⟩
        · rintro (hq_b | ⟨hq_blk, hqy⟩)
          · refine ⟨hq_b.1, ?_⟩
            rcases hq_b.2 with rfl | hqL
            · exact hy.2.1
            · have := hy.2.2.1; omega
          · exact ⟨hq_blk.1, hqy⟩
      rw [hset]
      have hdisj' : Disjoint P_below {q ∈ P_block | q < y} :=
        hdisj.mono_right (fun _ h => h.1)
      exact Set.ncard_union_eq hdisj' hfin_below (hfin_block.subset fun _ h => h.1)
    have hsum_block : ∀ y ∈ P_block,
        Set.ncard {q ∈ P_block | q < y} + 1 + Set.ncard {q ∈ P_block | y < q} = P_block.ncard := by
      intro y hy
      have hpart : {q ∈ P_block | q < y} ∪ {y} ∪ {q ∈ P_block | y < q} = P_block := by
        ext q
        simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ((⟨hq, _⟩ | rfl) | ⟨hq, _⟩) <;> assumption
        · intro hq
          rcases lt_trichotomy q y with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨hq, hlt⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hq, hgt⟩
      have hd1 : Disjoint {q ∈ P_block | q < y} {y} := by
        rw [Set.disjoint_singleton_right]; rintro ⟨_, hlt⟩; exact lt_irrefl y hlt
      have hd2 : Disjoint ({q ∈ P_block | q < y} ∪ {y}) {q ∈ P_block | y < q} := by
        rw [Set.disjoint_left]
        rintro q (⟨_, h1⟩ | rfl) ⟨_, h2⟩ <;> omega
      have hfin1 : {q ∈ P_block | q < y}.Finite := hfin_block.subset fun _ h => h.1
      have hfin2 : {q ∈ P_block | y < q}.Finite := hfin_block.subset fun _ h => h.1
      conv_rhs => rw [← hpart]
      rw [Set.ncard_union_eq hd2 (hfin1.union (Set.finite_singleton y)) hfin2,
        Set.ncard_union_eq hd1 hfin1 (Set.finite_singleton y), Set.ncard_singleton]
    have hp_blk : p ∈ P_block := ⟨hp, hp2, hLp, hpM⟩
    have hm_sum : m - 1 = P_below.ncard + Set.ncard {q ∈ P_block | q < p} := by
      rw [← hlt_eq p hp_blk, ncard_primes_lt_nth (m - 1)]
    have hn_sum : n - 1 = P_below.ncard + Set.ncard {q ∈ P_block | p < q} := by
      rw [← hrank_eq p hp_blk, hrank.2.2]
    have hcard_union : Set.ncard {q : ℕ | q.Prime ∧ q ≤ M} = P_below.ncard + P_block.ncard := by
      rw [← hunion, Set.ncard_union_eq hdisj hfin_below hfin_block]
    have hp_tot := hsum_block p hp_blk
    have hn_ge : P_below.ncard ≤ n - 1 := by omega
    have hn_lt : n - 1 < Set.ncard {q : ℕ | q.Prime ∧ q ≤ M} := by omega
    set q := Nat.nth Nat.Prime (n - 1)
    have hq_prime : q.Prime := Nat.prime_nth_prime (n - 1)
    obtain ⟨hq2, hqL, hqM⟩ := nth_prime_mem_block hL2 hn_ge hn_lt
    have hq_blk : q ∈ P_block := ⟨hq_prime, hq2, hqL, hqM⟩
    have hq_lt : n - 1 = P_below.ncard + Set.ncard {r ∈ P_block | r < q} := by
      rw [← hlt_eq q hq_blk, ncard_primes_lt_nth (n - 1)]
    have hq_tot := hsum_block q hq_blk
    refine ⟨hq_prime, (hblock_firstIdx q hq_blk).1, ?_⟩
    rw [hrank_eq q hq_blk]
    omega
