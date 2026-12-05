import OMAStatements.S_oeis_a356111

namespace A356111Proof

/-! ## Part 1: Baxter generating tree via 3x3 binomial determinant -/

private def bin (n k : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ k then (Nat.choose n.toNat k.toNat : ℤ) else 0

private lemma bin_neg_l {n k : ℤ} (h : n < 0) : bin n k = 0 := by simp [bin]; omega
private lemma bin_neg_r {n k : ℤ} (h : k < 0) : bin n k = 0 := by simp [bin]; omega

private lemma bin_lt {n k : ℤ} (h : n < k) : bin n k = 0 := by
  unfold bin; split_ifs with h1
  · simp [Nat.choose_eq_zero_of_lt (by omega : n.toNat < k.toNat)]
  · rfl

private lemma bin_nat (n k : ℕ) : bin (n : ℤ) (k : ℤ) = (Nat.choose n k : ℤ) := by simp [bin]
private lemma bin_zero {n : ℤ} (hn : 0 ≤ n) : bin n 0 = 1 := by simp [bin, hn]
private lemma bin_self {n : ℤ} (hn : 0 ≤ n) : bin n n = 1 := by simp [bin, hn]

private lemma bin_pascal (n k : ℤ) (hn : 0 ≤ n) : bin (n + 1) k = bin n k + bin n (k - 1) := by
  by_cases hk : k < 0
  · rw [bin_neg_r hk, bin_neg_r hk, bin_neg_r (by omega)]; ring
  · by_cases hk0 : k = 0
    · subst hk0; rw [bin_zero (by omega), bin_zero hn, bin_neg_r (by omega)]; ring
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, (r : ℤ) = n := ⟨n.toNat, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + 1 = k := ⟨(k - 1).toNat, by omega⟩
      subst hm
      rw [show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
          show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
          bin_nat (r + 1) (m + 1), bin_nat r (m + 1),
          show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
          bin_nat r m, Nat.choose_succ_succ, Nat.cast_add]; ring

private abbrev Vec3 := ℤ × ℤ × ℤ

private def col (n k : ℤ) : Vec3 := (bin n k, bin n (k - 1), bin n (k - 2))
private def sub3 (u v : Vec3) : Vec3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
private def add3 (u v : Vec3) : Vec3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

private lemma col_pascal (n k : ℤ) (hn : 0 ≤ n) :
    col (n + 1) k = add3 (col n k) (col n (k - 1)) := by
  simp only [col, add3, Prod.mk.injEq]
  exact ⟨bin_pascal n k hn, bin_pascal n (k - 1) hn,
    by rw [bin_pascal n (k - 2) hn, show k - 2 - 1 = k - 1 - 2 by ring]⟩

private lemma col_sub_left (n k : ℤ) (hn : 0 ≤ n) :
    sub3 (col (n + 1) k) (col n (k - 1)) = col n k := by
  rw [col_pascal n k hn]; simp [sub3, add3]

private lemma col_sub_right (n k : ℤ) (hn : 0 ≤ n) :
    sub3 (col (n + 1) k) (col n k) = col n (k - 1) := by
  rw [col_pascal n k hn]; simp [sub3, add3]

private def det3 (u v w : Vec3) : ℤ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

private lemma det3_sub_left (u₁ u₂ v w : Vec3) :
    det3 (sub3 u₁ u₂) v w = det3 u₁ v w - det3 u₂ v w := by simp only [det3, sub3]; ring

private lemma det3_sub_right (u v w₁ w₂ : Vec3) :
    det3 u v (sub3 w₁ w₂) = det3 u v w₁ - det3 u v w₂ := by simp only [det3, sub3]; ring

private lemma det3_add_mid (u v₁ v₂ w : Vec3) :
    det3 u (add3 v₁ v₂) w = det3 u v₁ w + det3 u v₂ w := by simp only [det3, add3]; ring

private lemma det3_eq_left_mid (v w : Vec3) : det3 v v w = 0 := by simp only [det3]; ring
private lemma det3_eq_mid_right (u v : Vec3) : det3 u v v = 0 := by simp only [det3]; ring
private lemma det3_zero_left (v w : Vec3) : det3 (0, 0, 0) v w = 0 := by simp only [det3]; ring
private lemma det3_zero_right (u v : Vec3) : det3 u v (0, 0, 0) = 0 := by simp only [det3]; ring

private def uVec (p q a : ℕ) : Vec3 := col ((p : ℤ) + q - a + 1) ((p : ℤ) - a + 1)
private def vVec (p q : ℕ) : Vec3 := col ((p : ℤ) + q) ((p : ℤ) + 1)
private def wVec (p q b : ℕ) : Vec3 := col ((p : ℤ) + q - b + 1) ((p : ℤ) + 2)
private def S_det (p q a b : ℕ) : ℤ := det3 (uVec p q a) (vVec p q) (wVec p q b)
private def M_det (p q a b : ℕ) : ℤ :=
  S_det p q a b - S_det p q (a + 1) b - S_det p q a (b + 1) + S_det p q (a + 1) (b + 1)

private lemma S_det_zero_left {p q a b : ℕ} (h : p + 1 < a) : S_det p q a b = 0 := by
  have hu : uVec p q a = (0, 0, 0) := by
    simp only [uVec, col, Prod.mk.injEq]
    exact ⟨bin_neg_r (by omega), bin_neg_r (by omega), bin_neg_r (by omega)⟩
  rw [S_det, hu, det3_zero_left]

private lemma S_det_zero_right {p q a b : ℕ} (h : q + 1 < b) : S_det p q a b = 0 := by
  have hw : wVec p q b = (0, 0, 0) := by
    simp only [wVec, col, Prod.mk.injEq]
    exact ⟨bin_lt (by omega), bin_lt (by omega), bin_lt (by omega)⟩
  rw [S_det, hw, det3_zero_right]

private lemma uVec_sub (p q a : ℕ) (hq : 1 ≤ q) (ha : a ≤ p + 1) :
    sub3 (uVec p q a) (uVec p q (a + 1)) = uVec p (q - 1) a := by
  unfold uVec
  rw [show (p : ℤ) + q - a + 1 = ((p : ℤ) + q - a) + 1 by ring,
      show (p : ℤ) + q - ↑(a + 1) + 1 = (p : ℤ) + q - a by push_cast; ring,
      show (p : ℤ) - ↑(a + 1) + 1 = ((p : ℤ) - a + 1) - 1 by push_cast; ring,
      show (p : ℤ) + ↑(q - 1) - a + 1 = (p : ℤ) + q - a by omega]
  exact col_sub_left ((p : ℤ) + q - a) ((p : ℤ) - a + 1) (by omega)

private lemma wVec_sub (p q b : ℕ) (hp : 1 ≤ p) (hb : b ≤ q + 1) :
    sub3 (wVec p q b) (wVec p q (b + 1)) = wVec (p - 1) q b := by
  unfold wVec
  rw [show (p : ℤ) + q - b + 1 = ((p : ℤ) + q - b) + 1 by ring,
      show (p : ℤ) + q - ↑(b + 1) + 1 = (p : ℤ) + q - b by push_cast; ring,
      show (↑(p - 1) : ℤ) + q - b + 1 = (p : ℤ) + q - b by omega,
      show (↑(p - 1) : ℤ) + 2 = (p : ℤ) + 2 - 1 by omega]
  exact col_sub_right ((p : ℤ) + q - b) ((p : ℤ) + 2) (by omega)

private lemma vVec_add (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    vVec p q = add3 (vVec p (q - 1)) (vVec (p - 1) q) := by
  have h := col_pascal ((p : ℤ) + q - 1) ((p : ℤ) + 1) (by omega)
  simpa [vVec, show (p : ℤ) + q - 1 + 1 = (p : ℤ) + q by ring,
    show (p : ℤ) + ↑(q - 1) = (p : ℤ) + q - 1 by omega,
    show (↑(p - 1) : ℤ) + q = (p : ℤ) + q - 1 by omega,
    show (↑(p - 1) : ℤ) + 1 = (p : ℤ) + 1 - 1 by omega] using h

private lemma uVec_shift_eq (p q a : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (ha : 2 ≤ a) (hal : a ≤ p + 1) :
    sub3 (uVec (p - 1) q (a - 1)) (uVec (p - 1) q a) = uVec p (q - 1) a := by
  have h := uVec_sub (p - 1) q (a - 1) hq (by omega)
  rw [show a - 1 + 1 = a by omega] at h
  rw [h]; simp only [uVec]; congr 1 <;> omega

private lemma wVec_shift_eq (p q b : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hb : 2 ≤ b) (hbl : b ≤ q + 1) :
    sub3 (wVec p (q - 1) (b - 1)) (wVec p (q - 1) b) = wVec (p - 1) q b := by
  have h := wVec_sub p (q - 1) (b - 1) hp (by omega)
  rw [show b - 1 + 1 = b by omega] at h
  rw [h]; simp only [wVec]; (congr 1; omega)

private lemma uVec_one_eq_vVec (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    uVec p (q - 1) 1 = vVec (p - 1) q := by
  simp only [uVec, vVec]; congr 1 <;> omega

private lemma wVec_one_eq_vVec (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    wVec (p - 1) q 1 = vVec p (q - 1) := by
  simp only [wVec, vVec]; congr 1 <;> omega

private lemma S_det_zero_p (q a b : ℕ) (ha : 1 ≤ a) :
    S_det 0 q a b = if a = 1 ∧ b ≤ q + 1 then 1 else 0 := by
  by_cases ha1 : a = 1
  · subst ha1
    unfold S_det uVec vVec wVec col det3
    simp only [Nat.cast_zero, Nat.cast_one]
    have hu1 : bin (0 + (q : ℤ) - 1 + 1) (0 - 1 + 1) = 1 := by
      rw [show (0 : ℤ) + q - 1 + 1 = q by ring, show (0 : ℤ) - 1 + 1 = 0 by ring]; exact bin_zero (by omega)
    have hu2 : bin (0 + (q : ℤ) - 1 + 1) (0 - 1 + 1 - 1) = 0 := bin_neg_r (by omega)
    have hu3 : bin (0 + (q : ℤ) - 1 + 1) (0 - 1 + 1 - 2) = 0 := bin_neg_r (by omega)
    have hv2 : bin (0 + (q : ℤ)) (0 + 1 - 1) = 1 := by
      rw [show (0 : ℤ) + q = q by ring, show (0 : ℤ) + 1 - 1 = 0 by ring]; exact bin_zero (by omega)
    have hv3 : bin (0 + (q : ℤ)) (0 + 1 - 2) = 0 := bin_neg_r (by omega)
    rw [hu1, hu2, hu3, hv2, hv3]
    by_cases hbq : b ≤ q + 1
    · rw [show (0 : ℤ) + 2 - 2 = 0 by ring, bin_zero (by omega)]; simp [hbq]
    · rw [show (0 : ℤ) + 2 - 2 = 0 by ring, bin_neg_l (by omega)]; simp [hbq]
  · simpa [ha1] using S_det_zero_left (p := 0) (q := q) (a := a) (b := b) (by omega)

private lemma S_det_zero_q (p a b : ℕ) (hb : 1 ≤ b) :
    S_det p 0 a b = if b = 1 ∧ a ≤ p + 1 then 1 else 0 := by
  by_cases hb1 : b = 1
  · subst hb1
    unfold S_det uVec vVec wVec col det3
    simp only [Nat.cast_zero, Nat.cast_one]
    have hw1 : bin ((p : ℤ) + 0 - 1 + 1) ((p : ℤ) + 2) = 0 := bin_lt (by omega)
    have hw2 : bin ((p : ℤ) + 0 - 1 + 1) ((p : ℤ) + 2 - 1) = 0 := bin_lt (by omega)
    have hw3 : bin ((p : ℤ) + 0 - 1 + 1) ((p : ℤ) + 2 - 2) = 1 := by
      rw [show (p : ℤ) + 0 - 1 + 1 = p by ring, show (p : ℤ) + 2 - 2 = p by ring]; exact bin_self (by omega)
    have hv1 : bin ((p : ℤ) + 0) ((p : ℤ) + 1) = 0 := bin_lt (by omega)
    have hv2 : bin ((p : ℤ) + 0) ((p : ℤ) + 1 - 1) = 1 := by
      rw [show (p : ℤ) + 0 = p by ring, show (p : ℤ) + 1 - 1 = p by ring]; exact bin_self (by omega)
    rw [hw1, hw2, hw3, hv1, hv2]
    by_cases hap : a ≤ p + 1
    · rw [show (p : ℤ) + 0 - a + 1 = (p : ℤ) - a + 1 by ring, bin_self (by omega)]; simp [hap]
    · rw [bin_neg_r (by omega)]; simp [hap]
  · simpa [hb1] using S_det_zero_right (p := p) (q := 0) (a := a) (b := b) (by omega)

private lemma M_det_rec (p q a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hpq : 0 < p + q) :
    M_det p q a b =
      (if 1 ≤ q ∧ 2 ≤ b then S_det p (q - 1) a (b - 1) - S_det p (q - 1) a b else 0) +
      (if 1 ≤ p ∧ 2 ≤ a then S_det (p - 1) q (a - 1) b - S_det (p - 1) q a b else 0) := by
  by_cases hp0 : p = 0
  · subst hp0; unfold M_det
    by_cases hb2 : 2 ≤ b
    · rw [if_pos ⟨by omega, hb2⟩, if_neg (by omega),
          S_det_zero_p q a b ha, S_det_zero_p q (a + 1) b (by omega),
          S_det_zero_p q a (b + 1) ha, S_det_zero_p q (a + 1) (b + 1) (by omega),
          S_det_zero_p (q - 1) a (b - 1) ha, S_det_zero_p (q - 1) a b ha]
      split_ifs <;> omega
    · rw [if_neg (by omega), if_neg (by omega),
          S_det_zero_p q a b ha, S_det_zero_p q (a + 1) b (by omega),
          S_det_zero_p q a (b + 1) ha, S_det_zero_p q (a + 1) (b + 1) (by omega)]
      split_ifs <;> omega
  · by_cases hq0 : q = 0
    · subst hq0; unfold M_det
      by_cases ha2 : 2 ≤ a
      · rw [if_neg (by omega), if_pos ⟨by omega, ha2⟩,
            S_det_zero_q p a b hb, S_det_zero_q p (a + 1) b hb,
            S_det_zero_q p a (b + 1) (by omega), S_det_zero_q p (a + 1) (b + 1) (by omega),
            S_det_zero_q (p - 1) (a - 1) b hb, S_det_zero_q (p - 1) a b hb]
        split_ifs <;> omega
      · rw [if_neg (by omega), if_neg (by omega),
            S_det_zero_q p a b hb, S_det_zero_q p (a + 1) b hb,
            S_det_zero_q p a (b + 1) (by omega), S_det_zero_q p (a + 1) (b + 1) (by omega)]
        split_ifs <;> omega
    · have hp1 : 1 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      by_cases hap : p + 1 < a
      · unfold M_det
        rw [S_det_zero_left hap, S_det_zero_left (a := a + 1) (by omega),
            S_det_zero_left hap, S_det_zero_left (a := a + 1) (by omega),
            S_det_zero_left (q := q - 1) hap, S_det_zero_left (q := q - 1) hap,
            S_det_zero_left (p := p - 1) (by omega), S_det_zero_left (p := p - 1) (by omega)]
        split_ifs <;> ring
      · by_cases hbq : q + 1 < b
        · unfold M_det
          rw [S_det_zero_right hbq, S_det_zero_right hbq,
              S_det_zero_right (b := b + 1) (by omega), S_det_zero_right (b := b + 1) (by omega),
              S_det_zero_right (q := q - 1) (by omega), S_det_zero_right (q := q - 1) (by omega),
              S_det_zero_right (p := p - 1) hbq, S_det_zero_right (p := p - 1) hbq]
          split_ifs <;> ring
        · have hM : M_det p q a b = det3 (uVec p (q - 1) a) (vVec p q) (wVec (p - 1) q b) := by
            unfold M_det S_det
            rw [← uVec_sub p q a hq1 (by omega), ← wVec_sub p q b hp1 (by omega),
                det3_sub_left, det3_sub_right, det3_sub_right]; ring
          rw [hM, vVec_add p q hp1 hq1, det3_add_mid]
          congr 1
          · by_cases hb2 : 2 ≤ b
            · rw [if_pos ⟨hq1, hb2⟩, ← wVec_shift_eq p q b hp1 hq1 hb2 (by omega), det3_sub_right]; rfl
            · obtain rfl : b = 1 := by omega
              rw [if_neg (by omega), wVec_one_eq_vVec p q hp1 hq1, det3_eq_mid_right]
          · by_cases ha2 : 2 ≤ a
            · rw [if_pos ⟨hp1, ha2⟩, ← uVec_shift_eq p q a hp1 hq1 ha2 (by omega), det3_sub_left]; rfl
            · obtain rfl : a = 1 := by omega
              rw [if_neg (by omega), uVec_one_eq_vVec p q hp1 hq1, det3_eq_left_mid]

private lemma sum_Icc_tel (a m : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.Icc a (a + m), (f i - f (i + 1)) = f a - f (a + m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc a (a + (m + 1)) = insert (a + m + 1) (Finset.Icc a (a + m)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    ring

private lemma sum_M_det_left (p q a b : ℕ) :
    ∑ i ∈ Finset.Icc a (p + 1), M_det p q i b = S_det p q a b - S_det p q a (b + 1) := by
  by_cases hal : a ≤ p + 1
  · have h := sum_Icc_tel a (p + 1 - a) (fun i => S_det p q i b - S_det p q i (b + 1))
    have hM : ∀ i, M_det p q i b =
        (S_det p q i b - S_det p q i (b + 1)) - (S_det p q (i + 1) b - S_det p q (i + 1) (b + 1)) := by
      intro i; unfold M_det; ring
    simp_rw [← hM] at h
    rw [show a + (p + 1 - a) = p + 1 by omega] at h
    rw [h, S_det_zero_left (a := p + 1 + 1) (by omega), S_det_zero_left (a := p + 1 + 1) (by omega)]
    ring
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        S_det_zero_left (by omega), S_det_zero_left (by omega)]; ring

private lemma sum_M_det_right (p q a b : ℕ) :
    ∑ j ∈ Finset.Icc b (q + 1), M_det p q a j = S_det p q a b - S_det p q (a + 1) b := by
  by_cases hbl : b ≤ q + 1
  · have h := sum_Icc_tel b (q + 1 - b) (fun j => S_det p q a j - S_det p q (a + 1) j)
    have hM : ∀ j, M_det p q a j =
        (S_det p q a j - S_det p q (a + 1) j) - (S_det p q a (j + 1) - S_det p q (a + 1) (j + 1)) := by
      intro j; unfold M_det; ring
    simp_rw [← hM] at h
    rw [show b + (q + 1 - b) = q + 1 by omega] at h
    rw [h, S_det_zero_right (b := q + 1 + 1) (by omega), S_det_zero_right (b := q + 1 + 1) (by omega)]
    ring
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        S_det_zero_right (by omega), S_det_zero_right (by omega)]; ring

private lemma sum_M_det_all (p q : ℕ) :
    ∑ a ∈ Finset.Icc 1 (p + 1), ∑ b ∈ Finset.Icc 1 (q + 1), M_det p q a b = S_det p q 1 1 := by
  simp_rw [sum_M_det_right p q _ 1]
  have h := sum_Icc_tel 1 p (fun a => S_det p q a 1)
  rw [show 1 + p = p + 1 by omega] at h
  rw [h, S_det_zero_left (a := p + 2) (by omega)]; ring

private def B : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | d + 1, a, b =>
    (∑ i ∈ Finset.Icc 1 a, B d i (b + 1)) + (∑ j ∈ Finset.Icc 1 b, B d (a + 1) j)

private lemma B_symm : ∀ d a b, B d a b = B d b a
  | 0, _, _ => rfl
  | d + 1, a, b => by
    simp only [B]; rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => B_symm d (a + 1) j
    · exact Finset.sum_congr rfl fun i _ => B_symm d i (b + 1)

private lemma sum_Icc_swap {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → ℕ → α) :
    ∑ a ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 a, f a i =
    ∑ i ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc i N, f a i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : ∀ k, k ≤ N + 1 → Finset.Icc k (N + 1) = insert (N + 1) (Finset.Icc k N) := fun k hk => by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc 1 (by omega), Finset.sum_insert (by simp), ih,
        Finset.sum_insert (by simp), Finset.Icc_self, Finset.sum_singleton]
    have hs : ∀ i ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc i (N + 1), f a i = f (N + 1) i + ∑ a ∈ Finset.Icc i N, f a i :=
      fun i hi => by
        rw [hIcc i (by have := (Finset.mem_Icc.mp hi).2; omega), Finset.sum_insert (by simp)]
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, hIcc 1 (by omega), Finset.sum_insert (by simp)]
    abel

private lemma sum_Icc_insert_one {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = f 1 + ∑ k ∈ Finset.Icc 1 n, f (k + 1) := by
  rw [show Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  congr 1
  refine (Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_).symm
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro _ _ _ _ h; dsimp at h; omega
  · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
    exact ⟨y - 1, by simp; omega, by dsimp; omega⟩
  · intro _ _; rfl

private lemma B_forward_step (d k : ℕ) (hk : k < d) :
    (∑ q ∈ Finset.range (k + 1), ∑ a ∈ Finset.Icc 1 (k - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
      M_det (k - q) q a b * (B (d - k) a b : ℤ)) =
    (∑ q ∈ Finset.range (k + 2), ∑ a ∈ Finset.Icc 1 (k + 1 - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
      M_det (k + 1 - q) q a b * (B (d - (k + 1)) a b : ℤ)) := by
  set r := d - (k + 1)
  have hd : d - k = r + 1 := by omega
  rw [hd]
  have hexp : ∀ q a b, M_det (k - q) q a b * (B (r + 1) a b : ℤ) =
      (∑ i ∈ Finset.Icc 1 a, M_det (k - q) q a b * (B r i (b + 1) : ℤ)) +
      (∑ j ∈ Finset.Icc 1 b, M_det (k - q) q a b * (B r (a + 1) j : ℤ)) := fun q a b => by
    simp only [B, Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum]
  simp_rw [hexp, Finset.sum_add_distrib]
  have hPartA :
      (∑ q ∈ Finset.range (k + 1), ∑ a ∈ Finset.Icc 1 (k - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
        ∑ i ∈ Finset.Icc 1 a, M_det (k - q) q a b * (B r i (b + 1) : ℤ)) =
      (∑ q ∈ Finset.range (k + 2), ∑ a ∈ Finset.Icc 1 (k + 1 - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
        (if 1 ≤ q ∧ 2 ≤ b then S_det (k + 1 - q) (q - 1) a (b - 1) - S_det (k + 1 - q) (q - 1) a b else 0) *
          (B r a b : ℤ)) := by
    conv_rhs => rw [Finset.sum_range_succ']
    rw [show (∑ a ∈ Finset.Icc 1 (k + 1 - 0 + 1), ∑ b ∈ Finset.Icc 1 (0 + 1),
        (if 1 ≤ 0 ∧ 2 ≤ b then S_det (k + 1 - 0) (0 - 1) a (b - 1) - S_det (k + 1 - 0) (0 - 1) a b else 0) *
          (B r a b : ℤ)) = 0 by simp, add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqk : q ≤ k := by simp only [Finset.mem_range] at hq; omega
    rw [show k + 1 - (q + 1) = k - q by omega]
    calc ∑ a ∈ Finset.Icc 1 (k - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
            ∑ i ∈ Finset.Icc 1 a, M_det (k - q) q a b * (B r i (b + 1) : ℤ)
        = ∑ a ∈ Finset.Icc 1 (k - q + 1), ∑ i ∈ Finset.Icc 1 a,
            ∑ b ∈ Finset.Icc 1 (q + 1), M_det (k - q) q a b * (B r i (b + 1) : ℤ) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 1 (k - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
            (∑ a ∈ Finset.Icc i (k - q + 1), M_det (k - q) q a b) * (B r i (b + 1) : ℤ) := by
          rw [sum_Icc_swap]; exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_Icc_insert_one (q + 1)]
          rw [show (if 1 ≤ q + 1 ∧ 2 ≤ 1 then
              S_det (k - q) (q + 1 - 1) i (1 - 1) - S_det (k - q) (q + 1 - 1) i 1 else 0) * (B r i 1 : ℤ) = 0 by simp,
            zero_add]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          rw [sum_M_det_left, if_pos (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hPartB :
      (∑ q ∈ Finset.range (k + 1), ∑ a ∈ Finset.Icc 1 (k - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
        ∑ j ∈ Finset.Icc 1 b, M_det (k - q) q a b * (B r (a + 1) j : ℤ)) =
      (∑ q ∈ Finset.range (k + 2), ∑ a ∈ Finset.Icc 1 (k + 1 - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
        (if 1 ≤ k + 1 - q ∧ 2 ≤ a then S_det (k + 1 - q - 1) q (a - 1) b - S_det (k + 1 - q - 1) q a b else 0) *
          (B r a b : ℤ)) := by
    conv_rhs => rw [Finset.sum_range_succ]
    rw [show (∑ a ∈ Finset.Icc 1 (k + 1 - (k + 1) + 1), ∑ b ∈ Finset.Icc 1 (k + 1 + 1),
        (if 1 ≤ k + 1 - (k + 1) ∧ 2 ≤ a then
          S_det (k + 1 - (k + 1) - 1) (k + 1) (a - 1) b - S_det (k + 1 - (k + 1) - 1) (k + 1) a b else 0) *
          (B r a b : ℤ)) = 0 by simp, add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqk : q ≤ k := by simp only [Finset.mem_range] at hq; omega
    have hinner : ∀ a,
        (∑ b ∈ Finset.Icc 1 (q + 1), ∑ j ∈ Finset.Icc 1 b, M_det (k - q) q a b * (B r (a + 1) j : ℤ)) =
        ∑ j ∈ Finset.Icc 1 (q + 1), (S_det (k - q) q a j - S_det (k - q) q (a + 1) j) * (B r (a + 1) j : ℤ) :=
      fun a => by
        rw [sum_Icc_swap]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, sum_M_det_right]
    simp_rw [hinner]
    rw [show k + 1 - q = (k - q) + 1 by omega, sum_Icc_insert_one (k - q + 1)]
    rw [show (∑ b ∈ Finset.Icc 1 (q + 1), (if 1 ≤ k - q + 1 ∧ 2 ≤ 1 then
        S_det (k - q + 1 - 1) q (1 - 1) b - S_det (k - q + 1 - 1) q 1 b else 0) * (B r 1 b : ℤ)) = 0 by simp,
      zero_add]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun j _ => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [if_pos (by omega), show k - q + 1 - 1 = k - q by omega, Nat.add_sub_cancel]
  rw [hPartA, hPartB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqk : q ≤ k + 1 := by simp only [Finset.mem_range] at hq; omega
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  rw [← add_mul, ← M_det_rec (k + 1 - q) q a b ha1 hb1 (by omega)]

private lemma B_eq_sum_S_det (d : ℕ) :
    (B d 1 1 : ℤ) = ∑ q ∈ Finset.range (d + 1), S_det (d - q) q 1 1 := by
  have hinv : ∀ k ≤ d, (B d 1 1 : ℤ) =
      ∑ q ∈ Finset.range (k + 1), ∑ a ∈ Finset.Icc 1 (k - q + 1), ∑ b ∈ Finset.Icc 1 (q + 1),
        M_det (k - q) q a b * (B (d - k) a b : ℤ) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Finset.Icc_self]
      have hM00 : M_det 0 0 1 1 = 1 := by
        unfold M_det
        rw [S_det_zero_p 0 1 1 (by omega), S_det_zero_p 0 2 1 (by omega),
            S_det_zero_p 0 1 2 (by omega), S_det_zero_p 0 2 2 (by omega)]
        norm_num
      rw [hM00, one_mul]
    | succ k ih => rw [ih (by omega), B_forward_step d k (by omega)]
  simpa [B, sum_M_det_all] using hinv d le_rfl

private lemma choose_ratio_succ (n k : ℕ) :
    ((Nat.choose n (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) =
      ((Nat.choose n k : ℕ) : ℚ) * ((n : ℚ) - (k : ℚ)) := by
  by_cases h : k ≤ n
  · have hq : ((Nat.choose n (k + 1) * (k + 1) : ℕ) : ℚ) = ((Nat.choose n k * (n - k) : ℕ) : ℚ) :=
      congrArg Nat.cast (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at hq; exact hq
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k + 1), Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma bin_symm_pq (p q : ℕ) (k : ℤ) :
    bin ((p : ℤ) + q) ((p : ℤ) - k) = bin ((p : ℤ) + q) ((q : ℤ) + k) := by
  by_cases h1 : (p : ℤ) - k < 0
  · rw [bin_neg_r h1, bin_lt (by omega)]
  · by_cases h2 : (q : ℤ) + k < 0
    · rw [bin_lt (by omega), bin_neg_r h2]
    · unfold bin
      simp only [show 0 ≤ (p : ℤ) + q ∧ 0 ≤ (p : ℤ) - k by omega,
        show 0 ≤ (p : ℤ) + q ∧ 0 ≤ (q : ℤ) + k by omega, and_self, ↓reduceIte]
      congr 1
      rw [← Nat.choose_symm (by omega : ((p : ℤ) - k).toNat ≤ ((p : ℤ) + q).toNat),
          show ((p : ℤ) + q).toNat - ((p : ℤ) - k).toNat = ((q : ℤ) + k).toNat by omega]

private lemma bin_ratio_p1 (p q : ℕ) :
    (bin ((p : ℤ) + q) ((p : ℤ) + 1) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * (q : ℚ) / ((p : ℚ) + 1) := by
  rw [show (p : ℤ) + q = ((p + q : ℕ) : ℤ) by push_cast; rfl,
      show (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by push_cast; rfl, bin_nat]
  have hr := choose_ratio_succ (p + q) p
  have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hp1]; push_cast at hr ⊢; linarith

private lemma bin_ratio_p2 (p q : ℕ) :
    (bin ((p : ℤ) + q) ((p : ℤ) + 2) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * (q : ℚ) * ((q : ℚ) - 1) / (((p : ℚ) + 1) * ((p : ℚ) + 2)) := by
  rw [show (p : ℤ) + q = ((p + q : ℕ) : ℤ) by push_cast; rfl,
      show (p : ℤ) + 2 = ((p + 2 : ℕ) : ℤ) by push_cast; rfl, bin_nat]
  have hr1 := choose_ratio_succ (p + q) p
  have hr2 := choose_ratio_succ (p + q) (p + 1)
  rw [eq_div_iff (by positivity : ((p : ℚ) + 1) * ((p : ℚ) + 2) ≠ 0)]
  push_cast at hr1 hr2 ⊢
  calc (Nat.choose (p + q) (p + 2) : ℚ) * (((p : ℚ) + 1) * ((p : ℚ) + 2))
      = (Nat.choose (p + q) (p + 2) : ℚ) * (((p : ℚ) + 1) + 1) * ((p : ℚ) + 1) := by ring
    _ = (Nat.choose (p + q) (p + 1) : ℚ) * ((p : ℚ) + 1) * ((q : ℚ) - 1) := by rw [hr2]; ring
    _ = _ := by rw [hr1]; ring

private lemma choose_top_add1 (n k : ℕ) (hk : k ≤ n) :
    ((Nat.choose (n + 1) k : ℕ) : ℚ) * ((n : ℚ) + 1 - k) =
      ((Nat.choose n k : ℕ) : ℚ) * ((n : ℚ) + 1) := by
  have hnat : Nat.choose (n + 1) k * (n + 1 - k) = Nat.choose n k * (n + 1) := by
    induction n generalizing k with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; simp
    | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
        have h1 := ih k (by omega)
        by_cases hkn : k + 1 ≤ n
        · have h2 := ih (k + 1) hkn
          rw [show n + 1 + 1 - (k + 1) = n + 1 - k by omega, Nat.choose_succ_succ (n + 1) k]
          have hR := Nat.choose_succ_succ n k
          zify [show k ≤ n + 1 by omega, show k + 1 ≤ n + 1 by omega] at h1 h2 hR ⊢; nlinarith
        · obtain rfl : k = n := by omega
          rw [← Nat.choose_symm (by omega : k + 1 ≤ k + 1 + 1),
              show k + 1 + 1 - (k + 1) = 1 by omega, Nat.choose_one_right, Nat.choose_self]; ring
  have hq : ((Nat.choose (n + 1) k * (n + 1 - k) : ℕ) : ℚ) = ((Nat.choose n k * (n + 1) : ℕ) : ℚ) :=
    congrArg Nat.cast hnat
  push_cast [Nat.cast_sub (by omega : k ≤ n + 1)] at hq; exact hq

private lemma choose_add2_q (p q : ℕ) :
    ((Nat.choose (p + q + 2) q : ℕ) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * ((p : ℚ) + q + 2) * ((p : ℚ) + q + 1) /
        (((p : ℚ) + 2) * ((p : ℚ) + 1)) := by
  have h1 := choose_top_add1 (p + q) q (by omega)
  have h2 := choose_top_add1 (p + q + 1) q (by omega)
  have hsym : Nat.choose (p + q) q = Nat.choose (p + q) p := by
    simpa [Nat.add_sub_cancel] using (Nat.choose_symm (show q ≤ p + q by omega)).symm
  rw [hsym] at h1
  rw [eq_div_iff (by positivity : ((p : ℚ) + 2) * ((p : ℚ) + 1) ≠ 0)]
  push_cast at h1 h2 ⊢
  calc (Nat.choose (p + q + 2) q : ℚ) * (((p : ℚ) + 2) * ((p : ℚ) + 1))
      = (Nat.choose (p + q + 2) q : ℚ) * ((p : ℚ) + q + 1 + 1 - q) * ((p : ℚ) + 1) := by ring
    _ = (Nat.choose (p + q + 1) q : ℚ) * ((p : ℚ) + q + 1 - q) * ((p : ℚ) + q + 2) := by rw [h2]; ring
    _ = _ := by rw [h1]; ring

private lemma S_det_eq_baxter_term (p q : ℕ) :
    (S_det p q 1 1 : ℚ) =
      (((p + q + 2).choose q : ℚ) * ((p + q + 2).choose (q + 1) : ℚ) *
        ((p + q + 2).choose (q + 2) : ℚ)) /
      (((p + q + 2).choose 1 : ℚ) * ((p + q + 2).choose 2 : ℚ)) := by
  unfold S_det uVec vVec wVec col det3
  dsimp only
  rw [show (p : ℤ) + q - (1 : ℕ) + 1 = (p : ℤ) + q by omega,
      show (p : ℤ) - (1 : ℕ) + 1 = (p : ℤ) by omega,
      show (p : ℤ) + 1 - 1 = (p : ℤ) by ring,
      show (p : ℤ) + 1 - 2 = (p : ℤ) - 1 by ring,
      show (p : ℤ) + 2 - 2 = (p : ℤ) by ring,
      show (p : ℤ) + 2 - 1 = (p : ℤ) + 1 by ring]
  have hb0 : (bin ((p : ℤ) + q) (p : ℤ) : ℚ) = ((Nat.choose (p + q) p : ℕ) : ℚ) := by
    rw [show (p : ℤ) + q = ((p + q : ℕ) : ℤ) by push_cast; rfl, bin_nat]; rfl
  have hm1 : (bin ((p : ℤ) + q) ((p : ℤ) - 1) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * (p : ℚ) / ((q : ℚ) + 1) := by
    rw [bin_symm_pq p q 1, show (p : ℤ) + q = (q : ℤ) + p by ring, bin_ratio_p1 q p, Nat.add_comm q p,
        show Nat.choose (p + q) q = Nat.choose (p + q) p from by
          simpa [Nat.add_sub_cancel] using (Nat.choose_symm (by omega : q ≤ p + q)).symm]
  have hm2 : (bin ((p : ℤ) + q) ((p : ℤ) - 2) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * (p : ℚ) * ((p : ℚ) - 1) / (((q : ℚ) + 1) * ((q : ℚ) + 2)) := by
    rw [bin_symm_pq p q 2, show (p : ℤ) + q = (q : ℤ) + p by ring, bin_ratio_p2 q p, Nat.add_comm q p,
        show Nat.choose (p + q) q = Nat.choose (p + q) p from by
          simpa [Nat.add_sub_cancel] using (Nat.choose_symm (by omega : q ≤ p + q)).symm]
  have hsym_qp : Nat.choose (q + p) q = Nat.choose (p + q) p := by
    rw [Nat.add_comm q p]; simpa [Nat.add_sub_cancel] using (Nat.choose_symm (by omega : q ≤ p + q)).symm
  have hcq1 : ((Nat.choose (p + q + 2) (q + 1) : ℕ) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * ((p : ℚ) + q + 2) * ((p : ℚ) + q + 1) / (((p : ℚ) + 1) * ((q : ℚ) + 1)) := by
    have hr := choose_ratio_succ (p + q + 2) q
    rw [choose_add2_q p q] at hr
    have hq1 : ((q : ℚ) + 1) ≠ 0 := by positivity
    have hp2 : ((p : ℚ) + 2) ≠ 0 := by positivity
    have hp1 : ((p : ℚ) + 1) ≠ 0 := by positivity
    push_cast at hr ⊢; field_simp at hr ⊢; apply mul_right_cancel₀ hp2; nlinarith
  have hcq2 : ((Nat.choose (p + q + 2) (q + 2) : ℕ) : ℚ) =
      ((Nat.choose (p + q) p : ℕ) : ℚ) * ((p : ℚ) + q + 2) * ((p : ℚ) + q + 1) / (((q : ℚ) + 2) * ((q : ℚ) + 1)) := by
    rw [show Nat.choose (p + q + 2) (q + 2) = Nat.choose (p + q + 2) p from by
          simpa [show p + q + 2 - (q + 2) = p by omega] using (Nat.choose_symm (by omega : q + 2 ≤ p + q + 2)).symm,
        show p + q + 2 = q + p + 2 by omega, choose_add2_q q p, hsym_qp]; ring
  have hc1 : ((Nat.choose (p + q + 2) 1 : ℕ) : ℚ) = (p : ℚ) + q + 2 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have hc2 : ((Nat.choose (p + q + 2) 2 : ℕ) : ℚ) = ((p : ℚ) + q + 2) * ((p : ℚ) + q + 1) / 2 := by
    rw [Nat.choose_two_right]
    have hq : (((p + q + 2) * (p + q + 1) / 2 : ℕ) : ℚ) * 2 = (((p + q + 2) * (p + q + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (by simpa [Nat.mul_comm] using Nat.even_mul_succ_self (p + q + 1) |>.two_dvd)
    rw [show p + q + 2 - 1 = p + q + 1 by omega]; push_cast at hq; linarith
  push_cast
  rw [hb0, bin_ratio_p1, bin_ratio_p2, hm1, hm2, choose_add2_q, hcq1, hcq2, hc1, hc2]
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  have hp2 : (p : ℚ) + 2 ≠ 0 := by positivity
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hq2 : (q : ℚ) + 2 ≠ 0 := by positivity
  have hpq1 : (p : ℚ) + q + 1 ≠ 0 := by positivity
  have hpq2 : (p : ℚ) + q + 2 ≠ 0 := by positivity
  field_simp; ring

/-! ## Part 2: Convolution identity between `(P, Q)` and `B` -/

private def P : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | d + 1, a, b => (∑ i ∈ Finset.Icc 1 a, P d i (b + 1)) + (∑ j ∈ Finset.Icc 1 b, P d (a + 1) j) + Q d a b 1
where
  Q : ℕ → ℕ → ℕ → ℕ → ℕ
    | 0, _, _, _ => 1
    | d + 1, a, b, c =>
      Q d a b (c + 1) + (∑ r ∈ Finset.Icc 1 c, P d r 1) +
      (∑ i ∈ Finset.Icc 1 a, P d (i + c) 1) + (∑ j ∈ Finset.Icc 1 b, P d (j + c) 1)

private def hSeq : ℕ → ℕ
  | 0 => 1
  | k + 1 => B k 2 1

private lemma two_mul_hSeq_succ (k : ℕ) : 2 * hSeq (k + 1) = B (k + 1) 1 1 := by
  simp only [hSeq, B, Finset.Icc_self, Finset.sum_singleton]
  rw [show (1 : ℕ) + 1 = 2 from rfl, B_symm k 1 2]; omega

private lemma sum_Icc_add (c m : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + c), f k = (∑ k ∈ Finset.Icc 1 c, f k) + ∑ i ∈ Finset.Icc 1 m, f (i + c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + c = m + c + 1 by omega,
        show Finset.Icc 1 (m + c + 1) = insert (m + c + 1) (Finset.Icc 1 (m + c)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih,
        show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), show m + 1 + c = m + c + 1 by omega]
    omega

private lemma conv_PQ_B (d : ℕ) :
    (∀ a b, 1 ≤ a → 1 ≤ b → ∑ k ∈ Finset.range (d + 1), P k a b * hSeq (d - k) = B d (a + 1) (b + 1)) ∧
    (∀ a b c, 1 ≤ c →
      (∑ k ∈ Finset.range (d + 1), P.Q k a b c * hSeq (d - k)) + B d (c + 1) 1 =
        B d (a + c + 1) 1 + B d (b + c + 1) 1) := by
  induction d with
  | zero => exact ⟨fun _ _ _ _ => by simp [P, hSeq, B], fun _ _ _ _ => by simp [P.Q, hSeq, B]⟩
  | succ d ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    constructor
    · intro a b ha hb
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, P, one_mul, Nat.add_sub_add_right, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 a),
          Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 b)]
      have hS1 : ∑ i ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (d + 1), P k i (b + 1) * hSeq (d - k) =
          ∑ i ∈ Finset.Icc 1 a, B d (i + 1) (b + 2) :=
        Finset.sum_congr rfl fun i hi => ihP i (b + 1) (Finset.mem_Icc.mp hi).1 (by omega)
      have hS2 : ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.range (d + 1), P k (a + 1) j * hSeq (d - k) =
          ∑ j ∈ Finset.Icc 1 b, B d (a + 2) (j + 1) :=
        Finset.sum_congr rfl fun j hj => ihP (a + 1) j (by omega) (Finset.mem_Icc.mp hj).1
      have hQ1 := ihQ a b 1 (by omega)
      have hBexp : B (d + 1) (a + 1) (b + 1) =
          (B d 1 (b + 2) + ∑ i ∈ Finset.Icc 1 a, B d (i + 1) (b + 2)) +
          (B d (a + 2) 1 + ∑ j ∈ Finset.Icc 1 b, B d (a + 2) (j + 1)) := by
        simp only [B, sum_Icc_insert_one]
      have hsym : B d 1 (b + 2) = B d (b + 2) 1 := B_symm d 1 (b + 2)
      rw [hS1, hS2, hBexp, show hSeq (d + 1) = B d 2 1 from rfl, hsym]
      rw [show (1 : ℕ) + 1 = 2 from rfl, show a + 1 + 1 = a + 2 by omega,
          show b + 1 + 1 = b + 2 by omega] at hQ1
      omega
    · intro a b c hc
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, P.Q, one_mul, Nat.add_sub_add_right, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 c),
          Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 a),
          Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc 1 b)]
      have hSc : ∑ r ∈ Finset.Icc 1 c, ∑ k ∈ Finset.range (d + 1), P k r 1 * hSeq (d - k) =
          ∑ r ∈ Finset.Icc 1 c, B d (r + 1) 2 :=
        Finset.sum_congr rfl fun r hr => ihP r 1 (Finset.mem_Icc.mp hr).1 (by omega)
      have hSa : ∑ i ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (d + 1), P k (i + c) 1 * hSeq (d - k) =
          ∑ i ∈ Finset.Icc 1 a, B d (i + c + 1) 2 :=
        Finset.sum_congr rfl fun i hi => ihP (i + c) 1 (by have := (Finset.mem_Icc.mp hi).1; omega) (by omega)
      have hSb : ∑ j ∈ Finset.Icc 1 b, ∑ k ∈ Finset.range (d + 1), P k (j + c) 1 * hSeq (d - k) =
          ∑ j ∈ Finset.Icc 1 b, B d (j + c + 1) 2 :=
        Finset.sum_congr rfl fun j hj => ihP (j + c) 1 (by have := (Finset.mem_Icc.mp hj).1; omega) (by omega)
      have hQnext := ihQ a b (c + 1) (by omega)
      have hB1 : ∀ m, B (d + 1) m 1 = (∑ k ∈ Finset.Icc 1 m, B d k 2) + B d (m + 1) 1 := fun m => by simp [B]
      rw [hSc, hSa, hSb, hB1 (c + 1), hB1 (a + c + 1), hB1 (b + c + 1),
          show a + c + 1 = a + (c + 1) by omega, show b + c + 1 = b + (c + 1) by omega,
          sum_Icc_add (c + 1) a, sum_Icc_add (c + 1) b, sum_Icc_insert_one c]
      have hsym12 : B d 1 2 = B d 2 1 := B_symm d 1 2
      rw [show hSeq (d + 1) = B d 2 1 from rfl, hsym12]
      simp only [show ∀ i, i + (c + 1) = i + c + 1 from fun _ => by omega] at hQnext ⊢
      omega

private lemma Q001_conv_hSeq (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), P.Q k 0 0 1 * hSeq (d - k) = hSeq (d + 1) := by
  have h := (conv_PQ_B d).2 0 0 1 (by omega)
  simp only [Nat.zero_add, hSeq, show (1 : ℕ) + 1 = 2 from rfl] at h ⊢; omega

/-! ## Part 3: Generating tree for `1+1+1`-free ordered posets -/

private def IsValid {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  (∀ x y, r x y = true → x < y) ∧
  (∀ x y z, r x y = true → r y z = true → r x z = true) ∧
  (∀ x y z, ¬ ((x ≠ y ∧ r x y = false ∧ r y x = false) ∧
               (y ≠ z ∧ r y z = false ∧ r z y = false) ∧
               (x ≠ z ∧ r x z = false ∧ r z x = false)))

private instance {n : ℕ} (r : Fin n → Fin n → Bool) : Decidable (IsValid r) := by
  unfold IsValid; infer_instance

private def ValidSet (n : ℕ) : Finset (Fin n → Fin n → Bool) := Finset.univ.filter IsValid
private def leR {n : ℕ} (r : Fin n → Fin n → Bool) (x y : Fin n) : Prop := x = y ∨ r x y = true
private instance {n : ℕ} (r : Fin n → Fin n → Bool) (x y : Fin n) : Decidable (leR r x y) := by
  unfold leR; infer_instance
private def incomp {n : ℕ} (r : Fin n → Fin n → Bool) (x y : Fin n) : Prop := x ≠ y ∧ r x y = false ∧ r y x = false

private lemma leR_refl {n : ℕ} (r : Fin n → Fin n → Bool) (x : Fin n) : leR r x x := Or.inl rfl

private lemma leR_le {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {x y : Fin n} (h : leR r x y) : x ≤ y := by
  rcases h with rfl | h; exact le_rfl; exact le_of_lt (hr.1 x y h)

private lemma leR_trans {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {x y z : Fin n}
    (h1 : leR r x y) (h2 : leR r y z) : leR r x z := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2; exact Or.inr h1; exact Or.inr (hr.2.1 x y z h1 h2)

private lemma r_irrefl {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) (x : Fin n) : r x x = false := by
  cases h : r x x; rfl; exact False.elim (lt_irrefl x (hr.1 x x h))

private lemma incomp_iff {n : ℕ} (r : Fin n → Fin n → Bool) (x y : Fin n) :
    incomp r x y ↔ ¬ leR r x y ∧ ¬ leR r y x := by
  simp only [incomp, leR, not_or, Bool.not_eq_true]
  exact ⟨fun ⟨h, h1, h2⟩ => ⟨⟨h, h1⟩, ⟨h.symm, h2⟩⟩, fun ⟨⟨h, h1⟩, ⟨_, h2⟩⟩ => ⟨h, h1, h2⟩⟩

private lemma incomp_symm {n : ℕ} {r : Fin n → Fin n → Bool} {x y : Fin n} (h : incomp r x y) : incomp r y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private def upSet {n : ℕ} (r : Fin n → Fin n → Bool) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => leR r u v)

@[simp] private lemma mem_upSet {n : ℕ} (r : Fin n → Fin n → Bool) (u v : Fin n) :
    v ∈ upSet r u ↔ leR r u v := by simp [upSet]

private lemma upSet_inj {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {u v : Fin n}
    (h : upSet r u = upSet r v) : u = v := by
  have h1 : leR r u v := (mem_upSet r u v).mp (h ▸ (mem_upSet r v v).mpr (leR_refl r v))
  have h2 : leR r v u := (mem_upSet r v u).mp (h.symm ▸ (mem_upSet r u u).mpr (leR_refl r u))
  exact le_antisymm (leR_le hr h1) (leR_le hr h2)

private def IsChain {n : ℕ} (S : Finset (Fin n)) (r : Fin n → Fin n → Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, leR r x y ∨ leR r y x

private instance {n : ℕ} (S : Finset (Fin n)) (r : Fin n → Fin n → Bool) : Decidable (IsChain S r) := by
  unfold IsChain; infer_instance

private lemma IsChain.leR_iff_le {n : ℕ} {S : Finset (Fin n)} {r : Fin n → Fin n → Bool}
    (hr : IsValid r) (hS : IsChain S r) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) :
    leR r x y ↔ x ≤ y :=
  ⟨leR_le hr, fun hxy => by
    rcases hS x hx y hy with h | h; exact h
    obtain rfl : x = y := le_antisymm hxy (leR_le hr h); exact leR_refl r x⟩

private lemma sum_over_chain {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    (C A : Finset (Fin n)) (hC : IsChain C r) (hdisj : Disjoint C A)
    (hup : ∀ u ∈ C, upSet r u = C.filter (fun v => leR r u v) ∪ A) (f : ℕ → ℕ) :
    ∑ u ∈ C, f (upSet r u).card = ∑ k ∈ Finset.Icc 1 C.card, f (k + A.card) := by
  let e : Fin C.card ↪o Fin n := C.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin C.card, e i ∈ C := fun i => Finset.orderEmbOfFin_mem C rfl i
  have hcard_u : ∀ i : Fin C.card, (upSet r (e i)).card = (C.card - i.val) + A.card := fun i => by
    rw [hup (e i) (he_mem i), Finset.card_union_of_disjoint (Disjoint.mono_left (Finset.filter_subset _ C) hdisj)]
    congr 1
    have hfilt : C.filter (fun v => leR r (e i) v) =
        (Finset.univ.filter (fun j : Fin C.card => i ≤ j)).map e.toEmbedding := by
      ext v; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hvC, hle⟩
        obtain ⟨j, rfl⟩ := (Set.ext_iff.mp (Finset.range_orderEmbOfFin C rfl) v).mpr hvC
        exact ⟨j, e.le_iff_le.mp (leR_le hr hle), rfl⟩
      · rintro ⟨j, hij, rfl⟩; exact ⟨he_mem j, (hC.leR_iff_le hr (he_mem i) (he_mem j)).mpr (e.le_iff_le.mpr hij)⟩
    rw [hfilt, Finset.card_map]
    have hbij : (Finset.univ.filter (fun j : Fin C.card => i ≤ j)).card = (Finset.Ico i.val C.card).card :=
      Finset.card_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hsumC : ∑ u ∈ C, f (upSet r u).card = ∑ i : Fin C.card, f ((C.card - i.val) + A.card) := by
    have hCeq : C = Finset.univ.map e.toEmbedding := by
      ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      exact (Set.ext_iff.mp (Finset.range_orderEmbOfFin C rfl) v).symm
    conv_lhs => rw [hCeq, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => by simp only [RelEmbedding.coe_toEmbedding, hcard_u i]
  rw [hsumC]
  refine Finset.sum_nbij (fun i : Fin C.card => C.card - i.val) ?_ ?_ ?_ ?_
  · intro i _; simp [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; dsimp at h; exact Fin.ext (by omega)
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨⟨C.card - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _; rfl

private def CU {n : ℕ} (r : Fin n → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun u => IsChain (upSet r u) r)

@[simp] private lemma mem_CU {n : ℕ} (r : Fin n → Fin n → Bool) (u : Fin n) :
    u ∈ CU r ↔ IsChain (upSet r u) r := by simp [CU]

private lemma CU_upward {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {u v : Fin n}
    (hu : u ∈ CU r) (huv : leR r u v) : v ∈ CU r := by
  rw [mem_CU] at hu ⊢
  exact fun x hx y hy => hu x ((mem_upSet _ _ _).mpr (leR_trans hr huv ((mem_upSet _ _ _).mp hx)))
    y ((mem_upSet _ _ _).mpr (leR_trans hr huv ((mem_upSet _ _ _).mp hy)))

private def maxElts {n : ℕ} (r : Fin n → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun m => ∀ v, r m v = false)

@[simp] private lemma mem_maxElts {n : ℕ} (r : Fin n → Fin n → Bool) (m : Fin n) :
    m ∈ maxElts r ↔ ∀ v, r m v = false := by simp [maxElts]

private lemma maxElts_leR_eq {n : ℕ} {r : Fin n → Fin n → Bool} {m x : Fin n}
    (hm : m ∈ maxElts r) (h : leR r m x) : x = m := by
  rcases h with rfl | h; rfl; rw [(mem_maxElts r m).mp hm x] at h; contradiction

private lemma maxElts_mem_CU {n : ℕ} {r : Fin n → Fin n → Bool} {m : Fin n} (hm : m ∈ maxElts r) : m ∈ CU r := by
  rw [mem_CU]; intro x hx y hy
  have hxm : x = m := maxElts_leR_eq hm ((mem_upSet r m x).mp hx)
  have hym : y = m := maxElts_leR_eq hm ((mem_upSet r m y).mp hy)
  subst hxm; subst hym; exact Or.inl (leR_refl r _)

private lemma exists_max_above {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) (u : Fin n) :
    ∃ m ∈ maxElts r, leR r u m := by
  suffices ∀ k, ∀ x : Fin n, n - 1 - x.val ≤ k → ∃ m ∈ maxElts r, leR r x m from this (n - 1 - u.val) u le_rfl
  intro k; induction k with
  | zero =>
    intro x hx; refine ⟨x, (mem_maxElts r x).mpr fun v => ?_, leR_refl r x⟩
    cases h : r x v; rfl; have := hr.1 x v h; have := v.isLt; omega
  | succ k ih =>
    intro x hx; by_cases hm : ∀ v, r x v = false
    · exact ⟨x, (mem_maxElts r x).mpr hm, leR_refl r x⟩
    · push Not at hm; obtain ⟨v, hv⟩ := hm
      have hvtrue : r x v = true := by cases h : r x v <;> simp_all
      have := hr.1 x v hvtrue; have := v.isLt
      obtain ⟨m, hm_max, hvm⟩ := ih v (by omega)
      exact ⟨m, hm_max, leR_trans hr (Or.inr hvtrue) hvm⟩

private def restrict {n : ℕ} (r' : Fin (n + 1) → Fin (n + 1) → Bool) : Fin n → Fin n → Bool :=
  fun x y => r' x.castSucc y.castSucc

private lemma restrict_valid {n : ℕ} {r' : Fin (n + 1) → Fin (n + 1) → Bool} (hr' : IsValid r') :
    IsValid (restrict r') :=
  ⟨fun x y h => Fin.castSucc_lt_castSucc_iff.mp (hr'.1 x.castSucc y.castSucc h),
   fun x y z h1 h2 => hr'.2.1 x.castSucc y.castSucc z.castSucc h1 h2,
   fun x y z h => hr'.2.2 x.castSucc y.castSucc z.castSucc (by simpa [restrict, Fin.castSucc_inj] using h)⟩

private def extend {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n)) :
    Fin (n + 1) → Fin (n + 1) → Bool := fun x y =>
  if hx : x.val < n then
    if hy : y.val < n then r ⟨x.val, hx⟩ ⟨y.val, hy⟩
    else match opt with | none => true | some u => !(decide (leR r u ⟨x.val, hx⟩))
  else false

@[simp] private lemma extend_castSucc_castSucc {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n))
    (x y : Fin n) : extend r opt x.castSucc y.castSucc = r x y := by simp [extend, x.isLt, y.isLt]

@[simp] private lemma extend_castSucc_last {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n))
    (x : Fin n) : extend r opt x.castSucc (Fin.last n) =
      match opt with | none => true | some u => !(decide (leR r u x)) := by simp [extend, x.isLt]

@[simp] private lemma extend_last {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n))
    (y : Fin (n + 1)) : extend r opt (Fin.last n) y = false := by simp [extend]

@[simp] private lemma restrict_extend {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n)) :
    restrict (extend r opt) = r := by funext x y; simp [restrict]

@[simp] private lemma leR_extend_cast {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n))
    (x y : Fin n) : leR (extend r opt) x.castSucc y.castSucc ↔ leR r x y := by simp [leR]

private lemma extend_valid {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    (opt : Option (Fin n)) (hopt : ∀ u, opt = some u → u ∈ CU r) :
    IsValid (extend r opt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    by_cases hx : x.val < n
    · by_cases hy : y.val < n
      · simp only [extend, hx, hy, ↓reduceDIte] at h; exact hr.1 ⟨x.val, hx⟩ ⟨y.val, hy⟩ h
      · have := y.isLt; exact Fin.mk_lt_mk.mpr (by omega)
    · simp only [extend, hx, ↓reduceDIte] at h; contradiction
  · intro x y z
    refine Fin.lastCases (Fin.lastCases (fun h1 _ => by simp at h1) (fun x0 =>
      Fin.lastCases (fun _ h2 => by simp at h2) (fun y0 h1 h2 => by
        simp only [extend_castSucc_castSucc, extend_castSucc_last] at h1 h2 ⊢
        cases opt with
        | none => rfl
        | some u =>
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2 ⊢
          exact fun hux => h2 (leR_trans hr hux (Or.inr h1))) y) x)
      (fun z0 => Fin.lastCases (fun _ h2 => by simp at h2) (fun y0 =>
        Fin.lastCases (fun h1 _ => by simp at h1) (fun x0 h1 h2 => by
          simp only [extend_castSucc_castSucc] at h1 h2 ⊢; exact hr.2.1 x0 y0 z0 h1 h2) x) y) z
  · intro x y z
    have haux : ∀ a b : Fin n,
        (a.castSucc ≠ b.castSucc ∧ extend r opt a.castSucc b.castSucc = false ∧ extend r opt b.castSucc a.castSucc = false) →
        extend r opt a.castSucc (Fin.last n) = false → extend r opt b.castSucc (Fin.last n) = false → False := by
      rintro a b ⟨hab, h1, h2⟩ haL hbL
      simp only [extend_castSucc_castSucc, extend_castSucc_last] at h1 h2 haL hbL
      cases hopt_eq : opt with
      | none => rw [hopt_eq] at haL; contradiction
      | some u =>
        rw [hopt_eq] at haL hbL
        simp only [Bool.not_eq_false', decide_eq_true_eq] at haL hbL
        rcases (mem_CU r u).mp (hopt u hopt_eq) a ((mem_upSet r u a).mpr haL) b ((mem_upSet r u b).mpr hbL) with h | h
        · rcases h with rfl | h; exact hab rfl; rw [h] at h1; contradiction
        · rcases h with rfl | h; exact hab rfl; rw [h] at h2; contradiction
    refine Fin.lastCases (Fin.lastCases (fun ⟨h, _⟩ => h.1 rfl) (fun y0 =>
      Fin.lastCases (fun ⟨_, _, h⟩ => h.1 rfl) (fun z0 ⟨hxy, hyz, hxz⟩ => haux y0 z0 hyz hxy.2.2 hxz.2.2) z) y)
      (fun x0 => Fin.lastCases (Fin.lastCases (fun ⟨_, h, _⟩ => h.1 rfl)
        (fun z0 ⟨hxy, hyz, hxz⟩ => haux x0 z0 hxz hxy.2.1 hyz.2.2) z)
        (fun y0 => Fin.lastCases (fun ⟨hxy, hyz, hxz⟩ => haux x0 y0 hxy hxz.2.1 hyz.2.1)
          (fun z0 ⟨hxy, hyz, hxz⟩ => by
            apply hr.2.2 x0 y0 z0
            simp only [extend_castSucc_castSucc, ne_eq, Fin.castSucc_inj] at hxy hyz hxz
            exact ⟨hxy, hyz, hxz⟩) z) y) x

private lemma extend_inj {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {opt₁ opt₂ : Option (Fin n)} (heq : extend r opt₁ = extend r opt₂) : opt₁ = opt₂ := by
  cases opt₁ with
  | none =>
    cases opt₂ with
    | none => rfl
    | some u₂ =>
      have h := congrFun (congrFun heq u₂.castSucc) (Fin.last n)
      simp [leR_refl] at h
  | some u₁ =>
    cases opt₂ with
    | none =>
      have h := congrFun (congrFun heq u₁.castSucc) (Fin.last n)
      simp [leR_refl] at h
    | some u₂ =>
      congr 1; apply upSet_inj hr; ext x
      have h := congrFun (congrFun heq x.castSucc) (Fin.last n)
      simp only [extend_castSucc_last, Bool.not_inj_iff, decide_eq_decide] at h
      simp [h]

private lemma exists_extend_of_restrict {n : ℕ} {r' : Fin (n + 1) → Fin (n + 1) → Bool} (hr' : IsValid r') :
    ∃ opt : Option (Fin n), (∀ u, opt = some u → u ∈ CU (restrict r')) ∧ r' = extend (restrict r') opt := by
  let r := restrict r'; have hr : IsValid r := restrict_valid hr'
  let U : Finset (Fin n) := Finset.univ.filter (fun x => r' x.castSucc (Fin.last n) = false)
  by_cases hU : U = ∅
  · refine ⟨none, by simp, ?_⟩; funext x y
    refine Fin.lastCases (Fin.lastCases (by simp [r_irrefl hr']) (fun x0 => by
      simp only [extend_castSucc_last]; cases h : r' x0.castSucc (Fin.last n)
      · have hxU : x0 ∈ U := by simp [U, h]
        rw [hU] at hxU; exact False.elim (Finset.notMem_empty x0 hxU)
      · rfl) x) (fun y0 => Fin.lastCases (by
        simp only [extend_last]; cases h : r' (Fin.last n) y0.castSucc
        · rfl
        · exact False.elim (not_lt.mpr (Fin.le_last _) (hr'.1 _ _ h))) (fun x0 => by simp [restrict]) x) y
  · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
    let u := U.min' hUne; have huU : u ∈ U := Finset.min'_mem U hUne
    have hUchain : IsChain U r := by
      intro x hx y hy; by_contra hnot; push Not at hnot
      have hinc := (incomp_iff r x y).mpr hnot
      have hLx : r' (Fin.last n) x.castSucc = false := by
        cases h : r' (Fin.last n) x.castSucc; rfl; exact False.elim (not_lt.mpr (Fin.le_last _) (hr'.1 _ _ h))
      have hLy : r' (Fin.last n) y.castSucc = false := by
        cases h : r' (Fin.last n) y.castSucc; rfl; exact False.elim (not_lt.mpr (Fin.le_last _) (hr'.1 _ _ h))
      exact hr'.2.2 x.castSucc y.castSucc (Fin.last n)
        ⟨⟨by simpa [Fin.castSucc_inj] using hinc.1, hinc.2.1, hinc.2.2⟩,
         ⟨Fin.castSucc_ne_last y, (Finset.mem_filter.mp hy).2, hLy⟩,
         ⟨Fin.castSucc_ne_last x, (Finset.mem_filter.mp hx).2, hLx⟩⟩
    have hUeq : upSet r u = U := by
      ext x; rw [mem_upSet]; constructor
      · rintro (rfl | hux)
        · exact huU
        · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hxL : r' x.castSucc (Fin.last n); rfl
          have huL := hr'.2.1 u.castSucc x.castSucc (Fin.last n) hux hxL
          rw [(Finset.mem_filter.mp huU).2] at huL; contradiction
      · exact fun hxU => (hUchain.leR_iff_le hr huU hxU).mpr (Finset.min'_le U x hxU)
    refine ⟨some u, fun w hw => by cases hw; rw [mem_CU, hUeq]; exact hUchain, ?_⟩
    funext x y; refine Fin.lastCases (Fin.lastCases (by simp [r_irrefl hr']) (fun x0 => by
      simp only [extend_castSucc_last]
      have hmem : leR (restrict r') u x0 ↔ r' x0.castSucc (Fin.last n) = false := by
        simpa [r, U] using (Finset.ext_iff.mp hUeq x0)
      cases h : r' x0.castSucc (Fin.last n)
      · simp [hmem.mpr h]
      · simp [show ¬ leR (restrict r') u x0 from fun hc => by rw [hmem.mp hc] at h; contradiction]) x)
      (fun y0 => Fin.lastCases (by
        simp only [extend_last]; cases h : r' (Fin.last n) y0.castSucc
        · rfl
        · exact False.elim (not_lt.mpr (Fin.le_last _) (hr'.1 _ _ h))) (fun x0 => by simp [restrict]) x) y

private def IsStateT2 {n : ℕ} (r : Fin n → Fin n → Bool) (a b : ℕ) : Prop :=
  ∃ m₁ m₂ : Fin n, m₁ ≠ m₂ ∧ maxElts r = {m₁, m₂} ∧
    ((CU r).filter (fun u => leR r u m₁)).card = a ∧
    ((CU r).filter (fun u => leR r u m₂)).card = b

private def IsStateT1 {n : ℕ} (r : Fin n → Fin n → Bool) (a b c : ℕ) : Prop :=
  ∃ m : Fin n, maxElts r = {m} ∧
    let C₀ := (CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)
    ∃ C₁ C₂ : Finset (Fin n), Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧
      CU r = C₀ ∪ C₁ ∪ C₂ ∧ IsChain C₁ r ∧ IsChain C₂ r ∧
      (∀ u ∈ C₁, ∀ v ∈ C₂, incomp r u v) ∧ C₁.card = a ∧ C₂.card = b ∧ C₀.card = c

private lemma IsStateT2.symm {n : ℕ} {r : Fin n → Fin n → Bool} {a b : ℕ} (h : IsStateT2 r a b) : IsStateT2 r b a :=
  let ⟨m₁, m₂, hne, hmax, hc1, hc2⟩ := h; ⟨m₂, m₁, hne.symm, by rw [hmax, Finset.pair_comm], hc2, hc1⟩

private lemma T2_side_prop {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {m₁ m₂ : Fin n} (hm₁ : m₁ ∈ maxElts r) (hm₂ : m₂ ∈ maxElts r)
    (hinc : ∀ u ∈ (CU r).filter (fun u => leR r u m₁), ∀ v ∈ (CU r).filter (fun u => leR r u m₂), incomp r u v) :
    IsChain ((CU r).filter (fun u => leR r u m₁)) r ∧
    ∀ u ∈ (CU r).filter (fun u => leR r u m₁), upSet r u = ((CU r).filter (fun u => leR r u m₁)).filter (fun v => leR r u v) := by
  set C₁ := (CU r).filter (fun u => leR r u m₁)
  set C₂ := (CU r).filter (fun u => leR r u m₂)
  refine ⟨fun x hx y hy => by
    by_contra hnot; push Not at hnot
    have hm2C2 : m₂ ∈ C₂ := Finset.mem_filter.mpr ⟨maxElts_mem_CU hm₂, leR_refl r m₂⟩
    exact hr.2.2 x y m₂ ⟨(incomp_iff r x y).mpr hnot, hinc y hy m₂ hm2C2, hinc x hx m₂ hm2C2⟩, fun u hu => by
    have huCU := (Finset.mem_filter.mp hu).1; have hum1 := (Finset.mem_filter.mp hu).2
    ext v; simp only [mem_upSet, Finset.mem_filter, C₁]
    exact ⟨fun huv => ⟨⟨CU_upward hr huCU huv, by
      rcases (mem_CU r u).mp huCU v ((mem_upSet r u v).mpr huv) m₁ ((mem_upSet r u m₁).mpr hum1) with h | h
      · exact h
      · rw [maxElts_leR_eq hm₁ h]; exact leR_refl r m₁⟩, huv⟩, fun h => h.2⟩⟩

private lemma T2_decomp {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {m₁ m₂ : Fin n} (hne : m₁ ≠ m₂) (hmax : maxElts r = {m₁, m₂}) :
    let C₁ := (CU r).filter (fun u => leR r u m₁)
    let C₂ := (CU r).filter (fun u => leR r u m₂)
    Disjoint C₁ C₂ ∧ CU r = C₁ ∪ C₂ ∧ IsChain C₁ r ∧ IsChain C₂ r ∧
    (∀ u ∈ C₁, ∀ v ∈ C₂, incomp r u v) ∧
    (∀ u ∈ C₁, upSet r u = C₁.filter (fun v => leR r u v)) ∧
    (∀ u ∈ C₂, upSet r u = C₂.filter (fun v => leR r u v)) := by
  intro C₁ C₂
  have hm₁ : m₁ ∈ maxElts r := by rw [hmax]; simp
  have hm₂ : m₂ ∈ maxElts r := by rw [hmax]; simp
  have hdisj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun u hu1 hu2 => by
    rcases (mem_CU r u).mp (Finset.mem_filter.mp hu1).1 m₁ ((mem_upSet r u m₁).mpr (Finset.mem_filter.mp hu1).2)
        m₂ ((mem_upSet r u m₂).mpr (Finset.mem_filter.mp hu2).2) with h | h
    · exact hne (maxElts_leR_eq hm₁ h).symm
    · exact hne (maxElts_leR_eq hm₂ h)
  have hunion : CU r = C₁ ∪ C₂ := by
    ext u; simp only [Finset.mem_union, C₁, C₂, Finset.mem_filter]
    refine ⟨fun hu => ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    obtain ⟨m, hm, hum⟩ := exists_max_above hr u
    rw [hmax, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exact Or.inl ⟨hu, hum⟩; exact Or.inr ⟨hu, hum⟩
  have hinc : ∀ u ∈ C₁, ∀ v ∈ C₂, incomp r u v := fun u hu v hv => (incomp_iff r u v).mpr
    ⟨fun huv => Finset.disjoint_left.mp hdisj hu (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, leR_trans hr huv (Finset.mem_filter.mp hv).2⟩),
     fun hvu => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, leR_trans hr hvu (Finset.mem_filter.mp hu).2⟩) hv⟩
  obtain ⟨hC1ch, hup1⟩ := T2_side_prop hr hm₁ hm₂ hinc
  obtain ⟨hC2ch, hup2⟩ := T2_side_prop hr hm₂ hm₁ fun v hv u hu => incomp_symm (hinc u hu v hv)
  exact ⟨hdisj, hunion, hC1ch, hC2ch, hinc, hup1, hup2⟩

private lemma upSet_extend_none_cast {n : ℕ} (r : Fin n → Fin n → Bool) (x : Fin n) :
    upSet (extend r none) x.castSucc = insert (Fin.last n) ((upSet r x).map Fin.castSuccEmb) := by
  ext y; refine Fin.lastCases (by simp [leR]) (fun _ => by simp [Fin.castSucc_ne_last]) y

private lemma upSet_extend_last {n : ℕ} (r : Fin n → Fin n → Bool) (opt : Option (Fin n)) :
    upSet (extend r opt) (Fin.last n) = {Fin.last n} := by
  ext y; refine Fin.lastCases (by simp [leR]) (fun y0 => by simp [leR, (Fin.castSucc_ne_last y0).symm]) y

private lemma CU_extend_none {n : ℕ} (r : Fin n → Fin n → Bool) :
    CU (extend r none) = insert (Fin.last n) ((CU r).map Fin.castSuccEmb) := by
  ext x; refine Fin.lastCases (by
    simp only [mem_CU, upSet_extend_last, Finset.mem_insert, true_or, iff_true]
    intro a ha b hb; obtain rfl := Finset.mem_singleton.mp ha; obtain rfl := Finset.mem_singleton.mp hb
    exact Or.inl (leR_refl _ _)) (fun x0 => by
    simp only [mem_CU, Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
      Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, upSet_extend_none_cast]
    refine ⟨fun h a ha b hb => by
      simpa using h a.castSucc (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
        b.castSucc (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, hb, rfl⟩)), fun h a ha b hb => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply] at ha hb
    rcases ha with rfl | ⟨a0, ha0, rfl⟩ <;> rcases hb with rfl | ⟨b0, hb0, rfl⟩
    · exact Or.inl (leR_refl _ _)
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inl (Or.inr (by simp))
    · simpa using h a0 ha0 b0 hb0) x

private lemma maxElts_extend_none {n : ℕ} (r : Fin n → Fin n → Bool) :
    maxElts (extend r none) = {Fin.last n} := by
  ext x; refine Fin.lastCases (by simp) (fun x0 => by
    simp only [mem_maxElts, Finset.mem_singleton, Fin.castSucc_ne_last, iff_false, not_forall]
    exact ⟨Fin.last n, by simp⟩) x

private lemma trans_T2_none {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) {a b : ℕ}
    (h : IsStateT2 r a b) : IsStateT1 (extend r none) a b 1 := by
  obtain ⟨m₁, m₂, hne, hmax, hc1, hc2⟩ := h
  have hm₁ : m₁ ∈ maxElts r := by rw [hmax]; simp
  have hm₂ : m₂ ∈ maxElts r := by rw [hmax]; simp
  obtain ⟨hdisj, hunion, hC1ch, hC2ch, hinc, _, _⟩ := T2_decomp hr hne hmax
  set C₁ := (CU r).filter (fun u => leR r u m₁); set C₂ := (CU r).filter (fun u => leR r u m₂)
  refine ⟨Fin.last n, maxElts_extend_none r, ?_⟩; dsimp only
  set C₀' := (CU (extend r none)).filter (fun u => ∀ v ∈ CU (extend r none), leR (extend r none) u v ∨ leR (extend r none) v u)
  have hC0' : C₀' = {Fin.last n} := by
    ext x; simp only [C₀', Finset.mem_filter, CU_extend_none, Finset.mem_insert, Finset.mem_map,
      Fin.castSuccEmb_apply, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | ⟨x0, hx0, rfl⟩, hall⟩; rfl; exfalso
      rw [hunion, Finset.mem_union] at hx0; rcases hx0 with hx1 | hx2
      · have hm2C2 : m₂ ∈ C₂ := Finset.mem_filter.mpr ⟨maxElts_mem_CU hm₂, leR_refl r m₂⟩
        have hin := (incomp_iff r x0 m₂).mp (hinc x0 hx1 m₂ hm2C2)
        rcases hall m₂.castSucc (Or.inr ⟨m₂, maxElts_mem_CU hm₂, rfl⟩) with h1 | h2 <;> simp_all
      · have hm1C1 : m₁ ∈ C₁ := Finset.mem_filter.mpr ⟨maxElts_mem_CU hm₁, leR_refl r m₁⟩
        have hin := (incomp_iff r m₁ x0).mp (hinc m₁ hm1C1 x0 hx2)
        rcases hall m₁.castSucc (Or.inr ⟨m₁, maxElts_mem_CU hm₁, rfl⟩) with h1 | h2 <;> simp_all
    · rintro rfl; refine ⟨Or.inl rfl, ?_⟩
      rintro v (rfl | ⟨v0, _, rfl⟩); exact Or.inl (leR_refl _ _); exact Or.inr (Or.inr (by simp))
  refine ⟨C₁.map Fin.castSuccEmb, C₂.map Fin.castSuccEmb, by rw [hC0']; simp [Fin.castSucc_ne_last],
    by rw [hC0']; simp [Fin.castSucc_ne_last], (Finset.disjoint_map Fin.castSuccEmb).mpr hdisj,
    by rw [hC0', CU_extend_none, hunion, Finset.map_union]; ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto,
    fun x hx y hy => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
      simpa using hC1ch x0 hx0 y0 hy0,
    fun x hx y hy => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
      simpa using hC2ch x0 hx0 y0 hy0,
    fun x hx y hy => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
      have hi := hinc x0 hx0 y0 hy0; exact ⟨by simpa [Fin.castSucc_inj] using hi.1, by simp [hi.2.1], by simp [hi.2.2]⟩,
    by rw [Finset.card_map, hc1], by rw [Finset.card_map, hc2], by rw [hC0', Finset.card_singleton]⟩

private lemma trans_T1_none {n : ℕ} {r : Fin n → Fin n → Bool} {a b c : ℕ}
    (h : IsStateT1 r a b c) : IsStateT1 (extend r none) a b (c + 1) := by
  obtain ⟨m, hmax, C₁, C₂, hd01, hd02, hd12, hunion, hC1ch, hC2ch, hinc, hc1, hc2, hc0⟩ := h
  set C₀ := (CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)
  refine ⟨Fin.last n, maxElts_extend_none r, ?_⟩; dsimp only
  set C₀' := (CU (extend r none)).filter (fun u => ∀ v ∈ CU (extend r none), leR (extend r none) u v ∨ leR (extend r none) v u)
  have hC0' : C₀' = insert (Fin.last n) (C₀.map Fin.castSuccEmb) := by
    ext x; refine Fin.lastCases (by
      simp only [C₀', Finset.mem_filter, CU_extend_none, Finset.mem_insert, true_or, true_and, iff_true]
      rintro v hv
      simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hv
      rcases hv with rfl | ⟨v0, _, rfl⟩
      · exact Or.inl (leR_refl _ _)
      · exact Or.inr (Or.inr (by simp))) (fun x0 => by
      simp only [C₀', C₀, Finset.mem_filter, CU_extend_none, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, exists_eq_right]
      refine ⟨fun ⟨hx0, hall⟩ => ⟨hx0, fun v hv => by simpa using hall v.castSucc (Or.inr ⟨v, hv, rfl⟩)⟩,
        fun ⟨hx0, hall⟩ => ⟨hx0, fun v hv => by
          rcases hv with rfl | ⟨v0, hv0, rfl⟩; exact Or.inl (Or.inr (by simp)); simpa using hall v0 hv0⟩⟩) x
  refine ⟨C₁.map Fin.castSuccEmb, C₂.map Fin.castSuccEmb,
    by rw [hC0', Finset.disjoint_insert_left]; exact ⟨by simp [Fin.castSucc_ne_last], (Finset.disjoint_map _).mpr hd01⟩,
    by rw [hC0', Finset.disjoint_insert_left]; exact ⟨by simp [Fin.castSucc_ne_last], (Finset.disjoint_map _).mpr hd02⟩,
    (Finset.disjoint_map Fin.castSuccEmb).mpr hd12,
    by rw [hC0', CU_extend_none, hunion, Finset.map_union, Finset.map_union]; ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto,
    fun x hx y hy => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
      simpa using hC1ch x0 hx0 y0 hy0,
    fun x hx y hy => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
      simpa using hC2ch x0 hx0 y0 hy0,
    fun x hx y hy => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
      have hi := hinc x0 hx0 y0 hy0; exact ⟨by simpa [Fin.castSucc_inj] using hi.1, by simp [hi.2.1], by simp [hi.2.2]⟩,
    by rw [Finset.card_map, hc1], by rw [Finset.card_map, hc2],
    by rw [hC0', Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map, hc0]⟩

private lemma upSet_extend_some_in {n : ℕ} (r : Fin n → Fin n → Bool) (u x : Fin n) (hux : leR r u x) :
    upSet (extend r (some u)) x.castSucc = (upSet r x).map Fin.castSuccEmb := by
  ext y; refine Fin.lastCases (by rw [mem_upSet, leR, extend_castSucc_last]; simp [hux, Fin.castSucc_ne_last]) (fun _ => by simp) y

private lemma upSet_extend_some_out {n : ℕ} (r : Fin n → Fin n → Bool) (u x : Fin n) (hux : ¬ leR r u x) :
    upSet (extend r (some u)) x.castSucc = insert (Fin.last n) ((upSet r x).map Fin.castSuccEmb) := by
  ext y; refine Fin.lastCases (by rw [mem_upSet, leR, extend_castSucc_last]; simp [hux]) (fun _ => by simp [Fin.castSucc_ne_last]) y

private lemma not_in_CU_extend_some_below {n : ℕ} {r : Fin n → Fin n → Bool} {u x m : Fin n}
    (hum : leR r u m) (hxm : leR r x m) (hch : IsChain (upSet (extend r (some u)) x.castSucc) (extend r (some u)))
    (hnot : ¬ leR r u x) : False := by
  have hm_in : m.castSucc ∈ upSet (extend r (some u)) x.castSucc := by simp [hxm]
  have hL_in : Fin.last n ∈ upSet (extend r (some u)) x.castSucc := by
    rw [upSet_extend_some_out r u x hnot]; simp
  rcases hch m.castSucc hm_in (Fin.last n) hL_in with h | h
  · rcases h with h | h; exact Fin.castSucc_ne_last m h; simp [hum] at h
  · rcases h with h | h; exact Fin.castSucc_ne_last m h.symm; simp at h

private lemma CU_extend_some_in_cast {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {u x : Fin n} (hu : u ∈ CU r) (hux : leR r u x) :
    x.castSucc ∈ CU (extend r (some u)) := by
  rw [mem_CU, upSet_extend_some_in r u x hux]
  intro a ha b hb
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb
  simpa using (mem_CU r x).mp (CU_upward hr hu hux) a0 ha0 b0 hb0

private lemma trans_T1_some {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {m : Fin n} (hmax : maxElts r = {m}) {u : Fin n} (hu : u ∈ CU r) :
    IsStateT2 (extend r (some u)) (upSet r u).card 1 := by
  have hall_m : ∀ x : Fin n, leR r x m := fun x => by
    obtain ⟨m', hm', hxm'⟩ := exists_max_above hr x
    rw [hmax, Finset.mem_singleton] at hm'; subst hm'; exact hxm'
  have hum := hall_m u
  have hmax' : maxElts (extend r (some u)) = {m.castSucc, Fin.last n} := by
    ext x; refine Fin.lastCases (by simp) (fun x0 => by
      simp only [mem_maxElts, Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj, Fin.castSucc_ne_last, or_false]
      refine ⟨fun hx => ?_, fun hx0m => Fin.lastCases (by subst hx0m; simp [hum])
        (fun y0 => by subst hx0m; simp; exact (mem_maxElts r x0).mp (by rw [hmax]; simp) y0)⟩
      rcases hall_m x0 with rfl | hxm; rfl; have := hx m.castSucc; simp [hxm] at this) x
  refine ⟨m.castSucc, Fin.last n, Fin.castSucc_ne_last m, hmax', ?_, ?_⟩
  · have hC1' : (CU (extend r (some u))).filter (fun x => leR (extend r (some u)) x m.castSucc) =
        (upSet r u).map Fin.castSuccEmb := by
      ext x; refine Fin.lastCases (by
        simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last,
          and_false, exists_false, iff_false, not_and]
        rintro _ (h | h); exact Fin.castSucc_ne_last m h.symm; simp at h) (fun x0 => by
        simp only [Finset.mem_filter, mem_CU, Finset.mem_map, Fin.castSuccEmb_apply,
          Fin.castSucc_inj, exists_eq_right, mem_upSet]
        refine ⟨fun ⟨hch, _⟩ => by_contra fun hnot => not_in_CU_extend_some_below hum (hall_m x0) hch hnot,
          fun hux => ⟨(mem_CU _ _).mp (CU_extend_some_in_cast hr hu hux), by simp [hall_m x0]⟩⟩) x
    rw [hC1', Finset.card_map]
  · have hC2' : (CU (extend r (some u))).filter (fun x => leR (extend r (some u)) x (Fin.last n)) = {Fin.last n} := by
      ext x; refine Fin.lastCases (by
        simp only [Finset.mem_filter, mem_CU, upSet_extend_last, Finset.mem_singleton, iff_true]
        refine ⟨fun a ha b hb => ?_, leR_refl _ _⟩
        obtain rfl := Finset.mem_singleton.mp ha; obtain rfl := Finset.mem_singleton.mp hb
        exact Or.inl (leR_refl _ _)) (fun x0 => by
        simp only [Finset.mem_filter, mem_CU, Finset.mem_singleton, Fin.castSucc_ne_last, iff_false]
        rintro ⟨hch, (h | h)⟩; exact Fin.castSucc_ne_last x0 h
        simp only [extend_castSucc_last, Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact not_in_CU_extend_some_below hum (hall_m x0) hch h) x
    rw [hC2', Finset.card_singleton]

private lemma trans_T2_some_left {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {m₁ m₂ : Fin n} (hne : m₁ ≠ m₂) (hmax : maxElts r = {m₁, m₂})
    {u : Fin n} (hu : u ∈ (CU r).filter (fun x => leR r x m₁)) :
    IsStateT2 (extend r (some u)) (upSet r u).card (((CU r).filter (fun x => leR r x m₂)).card + 1) := by
  have hm₁ : m₁ ∈ maxElts r := by rw [hmax]; simp
  have hm₂ : m₂ ∈ maxElts r := by rw [hmax]; simp
  have huCU := (Finset.mem_filter.mp hu).1; have hum₁ := (Finset.mem_filter.mp hu).2
  obtain ⟨hdisj, hunion, _, _, hinc, _, _⟩ := T2_decomp hr hne hmax
  set C₁ := (CU r).filter (fun x => leR r x m₁); set C₂ := (CU r).filter (fun x => leR r x m₂)
  have hnot_um₂ : ¬ leR r u m₂ := fun h => Finset.disjoint_left.mp hdisj hu (Finset.mem_filter.mpr ⟨huCU, h⟩)
  have hmax' : maxElts (extend r (some u)) = {m₁.castSucc, Fin.last n} := by
    ext x; refine Fin.lastCases (by simp) (fun x0 => by
      simp only [mem_maxElts, Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj, Fin.castSucc_ne_last, or_false]
      refine ⟨fun hx => ?_, fun hx0m => Fin.lastCases (by subst hx0m; simp [hum₁])
        (fun y0 => by subst hx0m; simp; exact (mem_maxElts r x0).mp hm₁ y0)⟩
      have hx_max : x0 ∈ maxElts r := (mem_maxElts r x0).mpr fun v => by simpa using hx v.castSucc
      rw [hmax, Finset.mem_insert, Finset.mem_singleton] at hx_max
      rcases hx_max with rfl | rfl; rfl
      have hL := hx (Fin.last n); simp [hnot_um₂] at hL) x
  refine ⟨m₁.castSucc, Fin.last n, Fin.castSucc_ne_last m₁, hmax', ?_, ?_⟩
  · have hC1' : (CU (extend r (some u))).filter (fun x => leR (extend r (some u)) x m₁.castSucc) =
        (upSet r u).map Fin.castSuccEmb := by
      ext x; refine Fin.lastCases (by
        simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last,
          and_false, exists_false, iff_false, not_and]
        rintro _ (h | h); exact Fin.castSucc_ne_last m₁ h.symm; simp at h) (fun x0 => by
        simp only [Finset.mem_filter, mem_CU, Finset.mem_map, Fin.castSuccEmb_apply,
          Fin.castSucc_inj, exists_eq_right, mem_upSet]
        refine ⟨fun ⟨hch, hxm1⟩ => by_contra fun hnot => not_in_CU_extend_some_below hum₁ (by simpa using hxm1) hch hnot,
          fun hux => ?_⟩
        have hxm1 : leR r x0 m₁ := by
          rcases (mem_CU r u).mp huCU x0 ((mem_upSet r u x0).mpr hux) m₁ ((mem_upSet r u m₁).mpr hum₁) with h | h
          · exact h
          · rw [maxElts_leR_eq hm₁ h]; exact leR_refl r m₁
        exact ⟨(mem_CU _ _).mp (CU_extend_some_in_cast hr huCU hux), by simp [hxm1]⟩) x
    rw [hC1', Finset.card_map]
  · have hC2' : (CU (extend r (some u))).filter (fun x => leR (extend r (some u)) x (Fin.last n)) =
        insert (Fin.last n) (C₂.map Fin.castSuccEmb) := by
      ext x; refine Fin.lastCases (by
        simp only [Finset.mem_filter, mem_CU, upSet_extend_last, Finset.mem_insert, true_or, iff_true]
        refine ⟨fun a ha b hb => ?_, leR_refl _ _⟩
        obtain rfl := Finset.mem_singleton.mp ha; obtain rfl := Finset.mem_singleton.mp hb
        exact Or.inl (leR_refl _ _)) (fun x0 => by
        simp only [Finset.mem_filter, mem_CU, Finset.mem_insert, Fin.castSucc_ne_last, false_or,
          Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, C₂]
        constructor
        · rintro ⟨hch, hxL⟩
          have hnot_ux : ¬ leR r u x0 := by
            rcases hxL with h | h; exact False.elim (Fin.castSucc_ne_last x0 h); simp at h; exact h
          have hx0CU : x0 ∈ CU r := (mem_CU r x0).mpr fun a ha b hb => by
            simpa using hch a.castSucc (by rw [upSet_extend_some_out r u x0 hnot_ux]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
              b.castSucc (by rw [upSet_extend_some_out r u x0 hnot_ux]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, hb, rfl⟩))
          have hnot_xm1 : ¬ leR r x0 m₁ := fun hxm1 => not_in_CU_extend_some_below hum₁ hxm1 hch hnot_ux
          have hx0_C2 : x0 ∈ C₂ := by
            rcases Finset.mem_union.mp (hunion ▸ hx0CU) with hx1 | hx2
            · exact False.elim (hnot_xm1 (Finset.mem_filter.mp hx1).2)
            · exact hx2
          exact ⟨(mem_CU r x0).mp hx0CU, (Finset.mem_filter.mp hx0_C2).2⟩
        · rintro ⟨hx0CU', hxm2⟩
          have hx0CU := (mem_CU r x0).mpr hx0CU'
          have hnot_ux : ¬ leR r u x0 := ((incomp_iff r u x0).mp (hinc u hu x0 (Finset.mem_filter.mpr ⟨hx0CU, hxm2⟩))).1
          refine ⟨?_, Or.inr (by simp [hnot_ux])⟩
          rw [upSet_extend_some_out r u x0 hnot_ux]
          have hnot_above : ∀ w ∈ upSet r x0, ¬ leR r u w := fun w hw =>
            ((incomp_iff r u w).mp (hinc u hu w (Finset.mem_filter.mpr ⟨CU_upward hr hx0CU ((mem_upSet r x0 w).mp hw), by
              rcases (mem_CU r x0).mp hx0CU w hw m₂ ((mem_upSet r x0 m₂).mpr hxm2) with h | h
              · exact h
              · rw [maxElts_leR_eq hm₂ h]; exact leR_refl r m₂⟩))).1
          intro a ha b hb
          simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply] at ha hb
          rcases ha with rfl | ⟨a0, ha0, rfl⟩ <;> rcases hb with rfl | ⟨b0, hb0, rfl⟩
          · exact Or.inl (leR_refl _ _)
          · exact Or.inr (Or.inr (by simp [hnot_above b0 hb0]))
          · exact Or.inl (Or.inr (by simp [hnot_above a0 ha0]))
          · simpa using (mem_CU r x0).mp hx0CU a0 ha0 b0 hb0) x
    rw [hC2', Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]

private lemma T1_decomp {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r)
    {C₁ C₂ : Finset (Fin n)}
    (hd01 : Disjoint ((CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)) C₁)
    (hd02 : Disjoint ((CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)) C₂)
    (hunion : CU r = ((CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)) ∪ C₁ ∪ C₂)
    (hinc : ∀ u ∈ C₁, ∀ v ∈ C₂, incomp r u v) :
    let C₀ := (CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)
    IsChain C₀ r ∧ (∀ u ∈ C₀, upSet r u = C₀.filter (fun v => leR r u v) ∪ ∅) ∧
    (∀ u ∈ C₁, upSet r u = C₁.filter (fun v => leR r u v) ∪ C₀) ∧
    (∀ u ∈ C₂, upSet r u = C₂.filter (fun v => leR r u v) ∪ C₀) := by
  intro C₀
  have hC0_up : ∀ u ∈ C₀, ∀ w, leR r u w → w ∈ C₀ := fun u hu w huw =>
    Finset.mem_filter.mpr ⟨CU_upward hr (Finset.mem_filter.mp hu).1 huw, fun v hv => by
      rcases (Finset.mem_filter.mp hu).2 v hv with huv | hvu
      · exact (mem_CU r u).mp (Finset.mem_filter.mp hu).1 w ((mem_upSet r u w).mpr huw) v ((mem_upSet r u v).mpr huv)
      · exact Or.inr (leR_trans hr hvu huw)⟩
  have hC1_sub : C₁ ⊆ CU r := fun u hu => by rw [hunion]; simp [hu]
  have hC2_sub : C₂ ⊆ CU r := fun u hu => by rw [hunion]; simp [hu]
  refine ⟨fun x hx y hy => (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).1,
    fun u hu => by ext w; simp [Finset.union_empty]; exact hC0_up u hu w,
    fun u hu => by
      ext w; simp only [mem_upSet, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun huw => ?_, ?_⟩
      · have hwCU := CU_upward hr (hC1_sub hu) huw
        rw [hunion, Finset.mem_union, Finset.mem_union] at hwCU
        rcases hwCU with (hw0 | hw1) | hw2
        · exact Or.inr hw0
        · exact Or.inl ⟨hw1, huw⟩
        · exact False.elim (((incomp_iff r u w).mp (hinc u hu w hw2)).1 huw)
      · rintro (⟨_, huw⟩ | hw0); exact huw
        rcases (Finset.mem_filter.mp hw0).2 u (hC1_sub hu) with hwu | huw
        · exact False.elim (Finset.disjoint_left.mp hd01 (hC0_up w hw0 u hwu) hu)
        · exact huw,
    fun u hu => by
      ext w; simp only [mem_upSet, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun huw => ?_, ?_⟩
      · have hwCU := CU_upward hr (hC2_sub hu) huw
        rw [hunion, Finset.mem_union, Finset.mem_union] at hwCU
        rcases hwCU with (hw0 | hw1) | hw2
        · exact Or.inr hw0
        · exact False.elim (((incomp_iff r w u).mp (hinc w hw1 u hu)).2 huw)
        · exact Or.inl ⟨hw2, huw⟩
      · rintro (⟨_, huw⟩ | hw0); exact huw
        rcases (Finset.mem_filter.mp hw0).2 u (hC2_sub hu) with hwu | huw
        · exact False.elim (Finset.disjoint_left.mp hd02 (hC0_up w hw0 u hwu) hu)
        · exact huw⟩

private def descCount : (d : ℕ) → {n : ℕ} → (Fin n → Fin n → Bool) → ℕ
  | 0, _, _ => 1
  | d + 1, n, r => ∑ r' ∈ (ValidSet (n + 1)).filter (fun r' => restrict r' = r), descCount d r'

private lemma descCount_succ_eq {n d : ℕ} {r : Fin n → Fin n → Bool} (hr : IsValid r) :
    descCount (d + 1) r = descCount d (extend r none) + ∑ u ∈ CU r, descCount d (extend r (some u)) := by
  have hST : (ValidSet (n + 1)).filter (fun r' => restrict r' = r) =
      insert (extend r none) ((CU r).image (fun u => extend r (some u))) := by
    ext r'; simp only [ValidSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hr', hres⟩
      obtain ⟨opt, hopt, heq⟩ := exists_extend_of_restrict hr'; rw [hres] at hopt heq
      cases opt with
      | none => exact Or.inl heq
      | some u => exact Or.inr ⟨u, hopt u rfl, heq.symm⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨extend_valid hr none (by simp), restrict_extend r none⟩
      · exact ⟨extend_valid hr (some u) (fun w hw => by cases hw; exact hu), restrict_extend r (some u)⟩
  change ∑ r' ∈ (ValidSet (n + 1)).filter (fun r' => restrict r' = r), descCount d r' = _
  rw [hST, Finset.sum_insert (by simp; intro u _ h; have := extend_inj hr h; contradiction)]
  congr 1; exact Finset.sum_image fun x _ y _ h => Option.some.inj (extend_inj hr h)

private lemma descCount_eq (d : ℕ) :
    (∀ {n : ℕ} (r : Fin n → Fin n → Bool), IsValid r → ∀ a b, IsStateT2 r a b → descCount d r = P d a b) ∧
    (∀ {n : ℕ} (r : Fin n → Fin n → Bool), IsValid r → ∀ a b c, IsStateT1 r a b c → descCount d r = P.Q d a b c) := by
  induction d with
  | zero => exact ⟨fun _ _ _ _ _ => by simp [descCount, P], fun _ _ _ _ _ _ => by simp [descCount, P.Q]⟩
  | succ d ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    refine ⟨fun r hr a b hst => ?_, fun r hr a b c hst => ?_⟩
    · rw [descCount_succ_eq hr]
      have hnone := ihQ (extend r none) (extend_valid hr none (by simp)) a b 1 (trans_T2_none hr hst)
      obtain ⟨m₁, m₂, hne, hmax, hc1, hc2⟩ := hst
      obtain ⟨hdisj, hunion, hC1ch, hC2ch, _, hup1, hup2⟩ := T2_decomp hr hne hmax
      set C₁ := (CU r).filter (fun u => leR r u m₁); set C₂ := (CU r).filter (fun u => leR r u m₂)
      rw [hunion, Finset.sum_union hdisj]
      have hsum1 : ∑ u ∈ C₁, descCount d (extend r (some u)) = ∑ i ∈ Finset.Icc 1 a, P d i (b + 1) := by
        have hpt : ∀ u ∈ C₁, descCount d (extend r (some u)) = P d (upSet r u).card (b + 1) := fun u hu => by
          have hst' := trans_T2_some_left hr hne hmax hu; rw [hc2] at hst'
          exact ihP _ (extend_valid hr (some u) fun w hw => by cases hw; exact (Finset.mem_filter.mp hu).1) _ _ hst'
        rw [Finset.sum_congr rfl hpt]
        simpa [hc1] using sum_over_chain hr C₁ ∅ hC1ch (Finset.disjoint_empty_right _)
          (fun u hu => by rw [Finset.union_empty]; exact hup1 u hu) (fun k => P d k (b + 1))
      have hsum2 : ∑ u ∈ C₂, descCount d (extend r (some u)) = ∑ j ∈ Finset.Icc 1 b, P d (a + 1) j := by
        have hpt : ∀ u ∈ C₂, descCount d (extend r (some u)) = P d (a + 1) (upSet r u).card := fun u hu => by
          have hst' := (trans_T2_some_left hr hne.symm (by rw [hmax, Finset.pair_comm]) hu).symm; rw [hc1] at hst'
          exact ihP _ (extend_valid hr (some u) fun w hw => by cases hw; exact (Finset.mem_filter.mp hu).1) _ _ hst'
        rw [Finset.sum_congr rfl hpt]
        simpa [hc2] using sum_over_chain hr C₂ ∅ hC2ch (Finset.disjoint_empty_right _)
          (fun u hu => by rw [Finset.union_empty]; exact hup2 u hu) (fun k => P d (a + 1) k)
      rw [hnone, hsum1, hsum2]; simp [P]; omega
    · rw [descCount_succ_eq hr]
      have hnone := ihQ (extend r none) (extend_valid hr none (by simp)) a b (c + 1) (trans_T1_none hst)
      obtain ⟨m, hmax, C₁, C₂, hd01, hd02, hd12, hunion, hC1ch, hC2ch, hinc, hc1, hc2, hc0⟩ := hst
      set C₀ := (CU r).filter (fun u => ∀ v ∈ CU r, leR r u v ∨ leR r v u)
      obtain ⟨hC0ch, hup0, hup1, hup2⟩ := T1_decomp hr hd01 hd02 hunion hinc
      have hpt : ∀ u ∈ CU r, descCount d (extend r (some u)) = P d (upSet r u).card 1 := fun u hu =>
        ihP _ (extend_valid hr (some u) fun w hw => by cases hw; exact hu) _ _ (trans_T1_some hr hmax hu)
      rw [Finset.sum_congr rfl hpt, hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
          Finset.sum_union hd01]
      have hsum0 := sum_over_chain hr C₀ ∅ hC0ch (Finset.disjoint_empty_right C₀) hup0 (fun k => P d k 1)
      have hsum1 := sum_over_chain hr C₁ C₀ hC1ch hd01.symm hup1 (fun k => P d k 1)
      have hsum2 := sum_over_chain hr C₂ C₀ hC2ch hd02.symm hup2 (fun k => P d k 1)
      simp only [Finset.card_empty, add_zero, hc0, hc1, hc2] at hsum0 hsum1 hsum2
      rw [hnone, hsum0, hsum1, hsum2]; simp [P.Q]; omega

private lemma card_ValidSet_add (d : ℕ) : ∀ n, (ValidSet (n + d)).card = ∑ r ∈ ValidSet n, descCount d r := by
  induction d with
  | zero => intro n; simp [descCount]
  | succ d ih =>
    intro n; rw [show n + (d + 1) = (n + 1) + d by omega, ih (n + 1)]
    have hmaps : ∀ r' ∈ ValidSet (n + 1), restrict r' ∈ ValidSet n := fun r' hr' => by
      simp only [ValidSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢; exact restrict_valid hr'
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]; rfl

private lemma card_ValidSet_succ (d : ℕ) : (ValidSet (d + 1)).card = P.Q d 0 0 1 := by
  have h1 := card_ValidSet_add d 1; rw [show 1 + d = d + 1 by omega] at h1
  let r₀ : Fin 1 → Fin 1 → Bool := fun _ _ => false
  have hr₀ : IsValid r₀ := ⟨fun _ _ h => by simp [r₀] at h, fun _ _ _ h => by simp [r₀] at h,
    fun x y _ ⟨⟨hne, _⟩, _⟩ => hne (Subsingleton.elim x y)⟩
  have hV1 : ValidSet 1 = {r₀} := by
    ext r; simp only [ValidSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hr => funext fun x => funext fun y => by
      obtain rfl : x = y := Subsingleton.elim x y; exact r_irrefl hr x, by rintro rfl; exact hr₀⟩
  rw [h1, hV1, Finset.sum_singleton]
  have hst0 : IsStateT1 r₀ 0 0 1 := by
    refine ⟨0, by ext x; simp [r₀, Subsingleton.elim x 0], ∅, ∅, by simp, by simp, by simp,
      by ext x; simp [mem_CU, r₀, leR, Subsingleton.elim x 0], by simp [IsChain], by simp [IsChain],
      by simp, rfl, rfl, ?_⟩
    have hCU : CU r₀ = {0} := by ext x; simp [r₀, leR, Subsingleton.elim x 0, IsChain]
    rw [show (CU r₀).filter (fun u => ∀ v ∈ CU r₀, leR r₀ u v ∨ leR r₀ v u) = {0} by
      rw [hCU]; ext x; simp [leR]; tauto, Finset.card_singleton]
  exact (descCount_eq d).2 r₀ hr₀ 0 0 1 hst0

/-! ## Part 4: Combining Parts 1, 2, 3 -/

private lemma a_zero : OMA.S_oeis_a356111.a 0 = 1 := by
  rw [show OMA.S_oeis_a356111.a 0 = (ValidSet 0).card from by unfold OMA.S_oeis_a356111.a ValidSet; congr 1]
  have h : ValidSet 0 = {Fin.elim0} := by
    ext r; simp only [ValidSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => funext fun x => x.elim0, by rintro rfl; exact ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩⟩
  rw [h, Finset.card_singleton]

private lemma a_succ (d : ℕ) : OMA.S_oeis_a356111.a (d + 1) = P.Q d 0 0 1 := by
  rw [show OMA.S_oeis_a356111.a (d + 1) = (ValidSet (d + 1)).card from by unfold OMA.S_oeis_a356111.a ValidSet; congr 1,
      card_ValidSet_succ]

private lemma baxter_succ (d : ℕ) : OMA.S_oeis_a356111.baxter (d + 1) = (B d 1 1 : ℚ) := by
  have hB : (B d 1 1 : ℚ) = ∑ q ∈ Finset.range (d + 1), (S_det (d - q) q 1 1 : ℚ) := by
    simpa using congrArg (Int.cast : ℤ → ℚ) (B_eq_sum_S_det d)
  rw [hB]; unfold OMA.S_oeis_a356111.baxter; rw [if_neg (Nat.succ_ne_zero d)]
  refine (Finset.sum_nbij (· + 1) (fun q hq => by
      simp only [Finset.mem_range] at hq; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h => by dsimp at h; omega)
    (fun k hk => by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; exact ⟨k - 1, by simp; omega, by dsimp; omega⟩)
    (fun q hq => by
      have hqd : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have ht := S_det_eq_baxter_term (d - q) q
      rw [show d - q + q + 2 = d + 1 + 1 by omega] at ht
      simpa [Nat.add_sub_cancel] using ht)).symm

private lemma main_proof :
    (PowerSeries.mk (fun n => (OMA.S_oeis_a356111.a n : ℚ))) *
        (PowerSeries.mk (fun n => OMA.S_oeis_a356111.baxter n) - 1 + PowerSeries.X)
      = 2 * (PowerSeries.mk (fun n => OMA.S_oeis_a356111.baxter n) - 1 + PowerSeries.X)
        - 2 * PowerSeries.X := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => (OMA.S_oeis_a356111.a n : ℚ))
  set D : PowerSeries ℚ := PowerSeries.mk (fun n => OMA.S_oeis_a356111.baxter n) - 1 + PowerSeries.X
  have hA : ∀ i, PowerSeries.coeff i A = (OMA.S_oeis_a356111.a i : ℚ) := fun i => PowerSeries.coeff_mk i _
  have hD0 : PowerSeries.coeff 0 D = 0 := by simp [D, OMA.S_oeis_a356111.baxter]
  have hDs : ∀ k, PowerSeries.coeff (k + 1) D = 2 * (hSeq k : ℚ) := fun k => by
    cases k with
    | zero => simp [D, baxter_succ 0, B, hSeq]; norm_num
    | succ k =>
      have hne0 : k + 1 + 1 ≠ 0 := by omega
      have hne1 : k + 1 + 1 ≠ 1 := by omega
      simp only [D, map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        PowerSeries.coeff_X, hne0, hne1, ↓reduceIte, sub_zero, add_zero]
      rw [baxter_succ (k + 1), ← two_mul_hSeq_succ k]; push_cast; ring
  ext m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i A * PowerSeries.coeff j D), two_mul D, two_mul PowerSeries.X]
  simp only [map_sub, map_add]
  cases m with
  | zero => simp [hD0, PowerSeries.coeff_X]
  | succ m =>
    cases m with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, hD0, mul_zero, add_zero, PowerSeries.coeff_X,
        ↓reduceIte, hA, a_zero, hDs 0, hSeq, Nat.cast_one]
      norm_num
    | succ d =>
      have hne1 : d + 1 + 1 ≠ 1 := by omega
      simp only [PowerSeries.coeff_X, hne1, ↓reduceIte, add_zero, sub_zero]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, hD0, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, hA, a_zero, Nat.cast_one, one_mul, hDs (d + 1)]
      have hterm : ∀ k ∈ Finset.range (d + 1),
          (OMA.S_oeis_a356111.a (k + 1) : ℚ) * PowerSeries.coeff (d + 1 + 1 - (k + 1)) D =
          2 * ((P.Q k 0 0 1 * hSeq (d - k) : ℕ) : ℚ) := fun k hk => by
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show d + 1 + 1 - (k + 1) = (d - k) + 1 by omega, hDs (d - k), a_succ k]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, Q001_conv_hSeq d]

end A356111Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356111.main :=
  A356111Proof.main_proof
