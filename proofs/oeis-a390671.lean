import OMAStatements.S_oeis_a390671

namespace Proof_S_oeis_a390671

open OMA.S_oeis_a390671

private abbrev H := hyperoperation

private theorem hyper_rec (r x z : ℕ) : H (r + 1) x (z + 1) = H r x (H (r + 1) x z) :=
  hyperoperation_recursion r x z

private theorem hyper_one_arg (r x : ℕ) (hr : 2 ≤ r) : H r x 1 = x := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  exact hyperoperation_ge_two_eq_self s x

private theorem hyper_one_base (r z : ℕ) (hr : 3 ≤ r) : H r 1 z = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  exact hyperoperation_ge_three_one s z

private theorem hyper_two_args (r : ℕ) (hr : 1 ≤ r) : H r 2 2 = 4 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  exact hyperoperation_two_two_eq_four s

private theorem hyper_at_two (r x : ℕ) (hr : 1 ≤ r) :
    H (r + 1) x 2 = H r x x := by
  rw [hyper_rec r x 1, hyper_one_arg _ _ (by omega)]

private theorem hyper_arg_lt (r x z : ℕ) (hx : 2 ≤ x) (hz : 1 ≤ z) :
    z < H r x z := by
  induction r generalizing z with
  | zero => simp [H]
  | succ r ihr =>
    obtain ⟨u, rfl⟩ : ∃ u, z = u + 1 := ⟨z - 1, by omega⟩
    induction u with
    | zero =>
      by_cases hr : r = 0
      · subst r
        simp [H]
        omega
      · rw [hyper_one_arg _ _ (by omega)]
        omega
    | succ u ihu =>
      rw [hyper_rec]
      have hp := ihu (by omega)
      exact lt_of_le_of_lt (by omega) (ihr _ (by omega))

private theorem hyper_right_step (r x z : ℕ) (hx : 2 ≤ x) (hz : 1 ≤ z) :
    H r x z < H r x (z + 1) := by
  cases r with
  | zero => simp [H]
  | succ r =>
    rw [hyper_rec]
    have hp := hyper_arg_lt (r + 1) x z hx hz
    exact hyper_arg_lt r x _ hx (by omega)

private theorem hyper_right_mono (r : ℕ) {x u v : ℕ} (hx : 2 ≤ x)
    (hu : 1 ≤ u) (huv : u ≤ v) : H r x u ≤ H r x v := by
  induction v, huv using Nat.le_induction with
  | base => exact le_rfl
  | succ v huv ih =>
    exact ih.trans (le_of_lt (hyper_right_step r x v hx (hu.trans huv)))

private theorem hyper_base_mono (r : ℕ) {x y z : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hz : 1 ≤ z) : H r x z ≤ H r y z := by
  induction r generalizing z with
  | zero => simp [H]
  | succ r ihr =>
    obtain ⟨u, rfl⟩ : ∃ u, z = u + 1 := ⟨z - 1, by omega⟩
    induction u with
    | zero =>
      by_cases hr : r = 0
      · subst r
        simpa [H] using hxy
      · rw [hyper_one_arg _ _ (by omega), hyper_one_arg _ _ (by omega)]
        exact hxy
    | succ u ihu =>
      rw [hyper_rec r x (u + 1), hyper_rec r y (u + 1)]
      have hp := hyper_arg_lt (r + 1) x (u + 1) hx (by omega)
      exact (ihr (by omega)).trans
        (hyper_right_mono r (hx.trans hxy) (by omega) (ihu (by omega)))

private theorem hyper_rank_step (r : ℕ) {x z : ℕ} (hx : 2 ≤ x) (hz : 2 ≤ z) :
    H r x z ≤ H (r + 1) x z := by
  induction r generalizing z with
  | zero =>
    simp [H]
    omega
  | succ r ihr =>
    cases r with
    | zero =>
      simp [H]
      obtain ⟨u, rfl⟩ : ∃ u, x = u + 2 := ⟨x - 2, by omega⟩
      obtain ⟨v, rfl⟩ : ∃ v, z = v + 2 := ⟨z - 2, by omega⟩
      nlinarith
    | succ r =>
      obtain ⟨u, rfl⟩ : ∃ u, z = u + 2 := ⟨z - 2, by omega⟩
      induction u with
      | zero =>
        rw [hyper_at_two (r + 1) x (by omega), hyper_at_two (r + 2) x (by omega)]
        exact ihr hx
      | succ u ihu =>
        change H (r + 2) x ((u + 2) + 1) ≤ H (r + 3) x ((u + 2) + 1)
        rw [hyper_rec (r + 1) x (u + 2), hyper_rec (r + 2) x (u + 2)]
        have hp := hyper_arg_lt (r + 2) x (u + 2) hx (by omega)
        have hprev : H (r + 2) x (u + 2) ≤ H (r + 3) x (u + 2) := ihu (by omega)
        have hpos : 2 ≤ H (r + 2) x (u + 2) := by omega
        exact (ihr hpos).trans
          (hyper_right_mono (r + 2) hx (by omega) hprev)

private theorem hyper_rank_mono {r s x z : ℕ} (hx : 2 ≤ x) (hz : 2 ≤ z)
    (hrs : r ≤ s) : H r x z ≤ H s x z := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact ih.trans (hyper_rank_step s hx hz)

private theorem hyper_mono {r s x y u v : ℕ} (hx : 2 ≤ x) (hu : 2 ≤ u)
    (hrs : r ≤ s) (hxy : x ≤ y) (huv : u ≤ v) : H r x u ≤ H s y v :=
  (hyper_rank_mono hx hu hrs).trans
    ((hyper_base_mono s hx hxy (by omega)).trans
      (hyper_right_mono s (hx.trans hxy) (by omega) huv))

private def F (r : ℕ) : ℕ := H r 3 2

private theorem F_succ (r : ℕ) (hr : 1 ≤ r) : F (r + 1) = H r 3 3 :=
  hyper_at_two r 3 hr

private theorem F_ge (r : ℕ) : 3 ≤ F r :=
  hyper_arg_lt r 3 2 (by decide) (by decide)

private theorem F_strict : StrictMono F := by
  apply strictMono_nat_of_lt_succ
  intro r
  cases r with
  | zero => norm_num [F, H]
  | succ r =>
    rw [F_succ (r + 1) (by omega)]
    exact hyper_right_step (r + 1) 3 2 (by decide) (by decide)

private theorem F_triple (r : ℕ) (hr : 3 ≤ r) : 3 * F r ≤ F (r + 1) := by
  rw [F_succ r (by omega)]
  have hrec := hyper_rec (r - 1) 3 2
  rw [show r - 1 + 1 = r by omega] at hrec
  calc
    3 * F r = H 2 3 (F r) := by simp [H]
    _ ≤ H (r - 1) 3 (F r) := hyper_rank_mono (by decide) (by have := F_ge r; omega)
      (by omega)
    _ = H r 3 3 := hrec.symm

private theorem F_square (r : ℕ) (hr : 3 ≤ r) : r * r ≤ F r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [F, H]
  | succ r hr ih =>
    have hmul := Nat.mul_le_mul_left r hr
    have hs : (r + 1) * (r + 1) ≤ 3 * (r * r) := by nlinarith
    exact hs.trans ((Nat.mul_le_mul_left 3 ih).trans (F_triple r hr))

private theorem F_pow_two (r : ℕ) (hr : 3 ≤ r) : 2 ^ r ≤ F r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [F, H]
  | succ r hr ih =>
    rw [pow_succ]
    have ht := F_triple r hr
    omega

private theorem square_le_three_pow (t : ℕ) : t * t ≤ 3 ^ t := by
  by_cases ht : 2 ≤ t
  · induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ]
      have hmul := Nat.mul_le_mul_left t ht
      have hs : (t + 1) * (t + 1) ≤ 3 * (t * t) := by nlinarith
      omega
  · interval_cases t <;> decide

private theorem hyper_three_growth {r z : ℕ} (hr : 3 ≤ r) (hz : 2 ≤ z) :
    z * z ≤ H r 3 z :=
  (square_le_three_pow z).trans
    ((hyperoperation_three 3 z).ge.trans (hyper_rank_mono (by decide) hz hr))

private theorem hyper_against_three (r x z : ℕ) (hr : 3 ≤ r) (hx : 2 ≤ x)
    (hz : 1 ≤ z) : H r x z ≤ H r 3 (x * z) := by
  induction r, hr using Nat.le_induction generalizing z with
  | base =>
    simp only [H, hyperoperation_three, pow_mul]
    have hp : x ≤ 3 ^ x := (by nlinarith : x ≤ x * x).trans (square_le_three_pow x)
    exact Nat.pow_le_pow_left hp z
  | succ r hr ihr =>
    obtain ⟨u, rfl⟩ : ∃ u, z = u + 1 := ⟨z - 1, by omega⟩
    induction u with
    | zero =>
      rw [hyper_one_arg _ _ (by omega)]
      simp only [zero_add, mul_one]
      exact le_of_lt (hyper_arg_lt (r + 1) 3 x (by decide) (by omega))
    | succ u ihu =>
      let d := x * (u + 1)
      let v := H (r + 1) 3 d
      have hd : x ≤ d := by dsimp [d]; nlinarith
      have hv : d < v := hyper_arg_lt (r + 1) 3 d (by decide) (by omega)
      have hprev := ihu (by omega)
      change H (r + 1) x (u + 1) ≤ v at hprev
      have hval := hyper_arg_lt (r + 1) x (u + 1) hx (by omega)
      have hmul : x * H (r + 1) x (u + 1) ≤ H (r + 1) 3 (d + 1) := by
        rw [hyper_rec r 3 d]
        exact (Nat.mul_le_mul (show x ≤ v by omega) hprev).trans
          (hyper_three_growth hr (by omega))
      change H (r + 1) x ((u + 1) + 1) ≤ H (r + 1) 3 (x * (u + 1 + 1))
      rw [hyper_rec r x]
      calc
        _ ≤ H r 3 (x * H (r + 1) x (u + 1)) := ihr _ (by omega)
        _ ≤ H r 3 (H (r + 1) 3 (d + 1)) :=
          hyper_right_mono r (by decide) (by exact Nat.mul_pos (by omega) (by omega)) hmul
        _ = H (r + 1) 3 (d + 2) := (hyper_rec r 3 (d + 1)).symm
        _ ≤ H (r + 1) 3 (x * (u + 1 + 1)) :=
          hyper_right_mono (r + 1) (by decide) (by omega) (by
            dsimp [d]
            rw [Nat.mul_add x (u + 1) 1, Nat.mul_one]
            omega)

private theorem F_two (r : ℕ) (hr : 2 ≤ r) :
    F (r + 2) = H r 3 (F (r + 1)) := by
  rw [F_succ (r + 1) (by omega)]
  exact hyper_rec r 3 2

private theorem hyper_box {r x z t : ℕ} (ht : 3 ≤ t) (hx : 2 ≤ x) (hz : 2 ≤ z)
    (hr : r ≤ t) (hxt : x ≤ t) (hzt : z ≤ t) : H r x z ≤ F (t + 2) := by
  rw [F_two t (by omega)]
  calc
    H r x z ≤ H t t t := hyper_mono hx hz hr hxt hzt
    _ ≤ H t 3 (t * t) := hyper_against_three t t t ht (by omega) (by omega)
    _ ≤ H t 3 (F (t + 1)) :=
      hyper_right_mono t (by decide) (Nat.mul_pos (by omega) (by omega))
        ((Nat.mul_le_mul (Nat.le_succ t) (Nat.le_succ t)).trans (F_square (t + 1) (by omega)))

private theorem hyper_two_four (r : ℕ) (hr : 2 ≤ r) : H r 2 4 ≤ H r 3 3 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [F, H]
  | succ r hr ih =>
    have hleft : H (r + 1) 2 3 = H r 2 4 := by
      rw [hyper_rec r 2 2, hyper_two_args _ (by omega)]
    rw [hyper_rec r 2 3, hleft, hyper_rec r 3 2]
    have ht := hyper_arg_lt r 2 4 (by decide) (by decide)
    exact (hyper_base_mono r (by decide) (by decide) (by omega)).trans
      (hyper_right_mono r (by decide) (by omega) (ih.trans (le_of_eq (F_succ r (by omega)).symm)))

private theorem hyper_swap (r : ℕ) (hr : 2 ≤ r) : H r 2 3 ≤ F r := by
  by_cases h : r = 2
  · subst r
    norm_num [F, H]
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [F_succ s (by omega), hyper_rec s 2 2, hyper_two_args _ (by omega)]
    exact hyper_two_four s (by omega)

private theorem B_four (n : ℕ) : B (n + 4) = F (B n) := by
  rw [B]
  rfl

private theorem B_as_F (k : ℕ) (hk : 4 ≤ k) : B k = F (B (k - 4)) := by
  conv_lhs => rw [show k = (k - 4) + 4 by omega]
  exact B_four (k - 4)

private theorem B_strict : StrictMono B := by
  apply strictMono_nat_of_lt_succ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [B]
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
      rw [B_four, show n + 4 + 1 = n + 1 + 4 by omega, B_four]
      exact F_strict (ih n (by omega))

private theorem B_ge (k : ℕ) : k + 1 ≤ B k := by
  induction k with
  | zero => norm_num [B]
  | succ k ih =>
    have h : B k < B (k + 1) := B_strict (Nat.lt_succ_self k)
    change k + 1 + 1 ≤ B (k + 1)
    omega

private theorem B_triple (k : ℕ) (hk : 6 ≤ k) : 3 * B k ≤ B (k + 1) := by
  rw [B_as_F k (by omega), B_as_F (k + 1) (by omega)]
  have hge := B_ge (k - 4)
  have hlt := B_strict (show k - 4 < k + 1 - 4 by omega)
  exact (F_triple (B (k - 4)) (by omega)).trans (F_strict.monotone (by omega))

private theorem B_gap (k : ℕ) (hk : 5 ≤ k) : B k + 2 ≤ B (k + 1) := by
  by_cases h : k = 5
  · subst k
    norm_num [B]
  · have hg := B_ge k
    have ht := B_triple k (by omega)
    omega

private theorem B_add (i j : ℕ) : B i + B j ≤ B (i + j + 1) := by
  by_cases h : 6 ≤ i + j
  · have hi := B_strict.monotone (show i ≤ i + j by omega)
    have hj := B_strict.monotone (show j ≤ i + j by omega)
    have ht := B_triple (i + j) h
    omega
  · have hi : i ≤ 5 := by omega
    have hj : j ≤ 5 := by omega
    interval_cases i <;> interval_cases j <;> norm_num [B] <;> omega

private theorem F_five : F 5 = 3 ^ 27 := by
  rw [F_succ 4 (by decide), hyper_rec 3 3 2, hyper_at_two 3 3 (by decide)]
  norm_num [H]

private theorem F_five_ge : 65536 ≤ F 5 := by
  rw [F_five]
  norm_num

private theorem hyper_four_two_four : H 4 2 4 = 65536 := by
  rw [hyper_rec 3 2 3, hyper_rec 3 2 2, hyper_two_args 4 (by decide)]
  norm_num [H]

private theorem B_eight : B 8 = F 5 := by
  rw [B_four 4, show B 4 = 5 by norm_num [B]]

private theorem B_nine : B 9 = F 6 := by
  rw [B_four 5, show B 5 = 6 by norm_num [B]]

private theorem hyper_at_cost_eight {i j l : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (him : i ≤ 3) (hjm : j ≤ 3) (hlm : l ≤ 3) (hc : i + j + l + 1 = 8) :
    H (B i) (B j) (B l) ≤ B 8 := by
  rw [B_eight]
  by_cases hit : i ≤ 2
  · have hiB : B i ≤ 3 := (B_strict.monotone hit).trans (by norm_num [B])
    have hjB : B j ≤ 4 := (B_strict.monotone hjm).trans (by norm_num [B])
    have hlB : B l ≤ 4 := (B_strict.monotone hlm).trans (by norm_num [B])
    have hgj := B_ge j
    have hgl := B_ge l
    refine (hyper_mono (by omega) (by omega) hiB hjB hlB).trans ?_
    calc
      H 3 4 4 = 256 := by norm_num [H]
      _ ≤ F 5 := (by decide : 256 ≤ 65536).trans F_five_ge
  · have hi' : i = 3 := by omega
    subst i
    obtain h | h | h : (j = 1 ∧ l = 3) ∨ (j = 2 ∧ l = 2) ∨ (j = 3 ∧ l = 1) := by omega
    · obtain ⟨rfl, rfl⟩ := h
      change H 4 2 4 ≤ F 5
      rw [hyper_four_two_four]
      exact F_five_ge
    · obtain ⟨rfl, rfl⟩ := h
      exact (F_succ 4 (by decide)).ge
    · obtain ⟨rfl, rfl⟩ := h
      change H 4 4 2 ≤ F 5
      rw [hyper_at_two 3 4 (by decide)]
      have h : H 3 4 4 ≤ 65536 := by norm_num [H]
      exact h.trans F_five_ge

private theorem hyper_four_bound {r x z : ℕ} (hr : r ≤ 4) (hx : 2 ≤ x) (hz : 2 ≤ z)
    (hxm : x ≤ 5) (hzm : z ≤ 5) : H r x z ≤ F 6 := by
  rw [F_two 4 (by decide)]
  calc
    H r x z ≤ H 4 5 5 := hyper_mono hx hz hr hxm hzm
    _ ≤ H 4 3 25 := hyper_against_three 4 5 5 (by decide) (by decide) (by decide)
    _ ≤ H 4 3 (F 5) := hyper_right_mono 4 (by decide) (by decide)
      ((by decide : 25 ≤ 65536).trans F_five_ge)

private theorem hyper_at_cost_nine {i j l : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (him : i ≤ 4) (hjm : j ≤ 4) (hlm : l ≤ 4) (hc : i + j + l + 1 = 9) :
    H (B i) (B j) (B l) ≤ B 9 := by
  rw [B_nine]
  by_cases hit : i ≤ 3
  · have hiB : B i ≤ 4 := (B_strict.monotone hit).trans (by norm_num [B])
    have hjB : B j ≤ 5 := (B_strict.monotone hjm).trans (by norm_num [B])
    have hlB : B l ≤ 5 := (B_strict.monotone hlm).trans (by norm_num [B])
    have hgj := B_ge j
    have hgl := B_ge l
    exact hyper_four_bound hiB (by omega) (by omega) hjB hlB
  · have hi' : i = 4 := by omega
    subst i
    rw [show B 4 = 5 by norm_num [B]]
    obtain h | h | h : (j = 1 ∧ l = 3) ∨ (j = 2 ∧ l = 2) ∨ (j = 3 ∧ l = 1) := by omega
    · obtain ⟨rfl, rfl⟩ := h
      change H 5 2 4 ≤ F 6
      rw [F_two 4 (by decide), hyper_rec 4 2 3, hyper_rec 4 2 2,
        hyper_two_args 5 (by decide), hyper_four_two_four]
      exact (hyper_base_mono 4 (by decide) (by decide) (by decide)).trans
        (hyper_right_mono 4 (by decide) (by decide) F_five_ge)
    · obtain ⟨rfl, rfl⟩ := h
      exact (F_succ 5 (by decide)).ge
    · obtain ⟨rfl, rfl⟩ := h
      change H 5 4 2 ≤ F 6
      rw [hyper_at_two 4 4 (by decide)]
      exact hyper_four_bound (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem B_hyper_large_rank {k i j l : ℕ} (hk : 7 ≤ k) (hi : k - 4 ≤ i)
    (hj : 1 ≤ j) (hl : 1 ≤ l) (hc : i + j + l + 1 = k) :
    H (B i) (B j) (B l) ≤ B k := by
  by_cases h : j = 1 ∧ l = 1
  · obtain ⟨rfl, rfl⟩ := h
    change H (B i) 2 2 ≤ B k
    have hib := B_ge i
    rw [hyper_two_args _ (by omega)]
    have hkb := B_ge k
    omega
  · have hi' : i = k - 4 := by omega
    subst i
    rw [B_as_F k (by omega)]
    obtain h | h : (j = 1 ∧ l = 2) ∨ (j = 2 ∧ l = 1) := by omega
    · obtain ⟨rfl, rfl⟩ := h
      have hb := B_ge (k - 4)
      exact hyper_swap _ (by omega)
    · obtain ⟨rfl, rfl⟩ := h
      exact le_rfl

private theorem B_hyper_large_arg {k i j l : ℕ} (hk : 7 ≤ k) (hi : 1 ≤ i)
    (hj : 1 ≤ j) (hl : k - 4 ≤ l) (hc : i + j + l + 1 = k) :
    H (B i) (B j) (B l) ≤ B k ∧ H (B i) (B l) (B j) ≤ B k := by
  by_cases h : i = 1
  · subst i
    change H 2 (B j) (B l) ≤ B k ∧ H 2 (B l) (B j) ≤ B k
    have hj' : B j ≤ 3 := (B_strict.monotone (show j ≤ 2 by omega)).trans (by norm_num [B])
    have hl' : B l ≤ B (k - 1) := B_strict.monotone (by omega)
    have ht := B_triple (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at ht
    have hmul := (Nat.mul_le_mul hj' hl').trans ht
    simpa only [H, hyperoperation_two, Nat.mul_comm (B l) (B j), and_self] using hmul
  · have hi' : i = 2 := by omega
    have hj' : j = 1 := by omega
    have hl' : l = k - 4 := by omega
    subst i j l
    rw [B_as_F k (by omega)]
    have hb := B_ge (k - 4)
    change H 3 2 (B (k - 4)) ≤ F (B (k - 4)) ∧
      H 3 (B (k - 4)) 2 ≤ F (B (k - 4))
    have hp := F_pow_two (B (k - 4)) (by omega)
    have hs := F_square (B (k - 4)) (by omega)
    simpa only [H, hyperoperation_three, pow_two] using ⟨hp, hs⟩

-- When every argument has spare operations, the jump in rank absorbs the whole box of values.
private theorem B_hyper_interior {k i j l : ℕ} (hk : 7 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (him : i ≤ k - 5) (hjm : j ≤ k - 5) (hlm : l ≤ k - 5)
    (hc : i + j + l + 1 = k) : H (B i) (B j) (B l) ≤ B k := by
  by_cases h : 10 ≤ k
  · rw [B_as_F k (by omega)]
    have ht := B_ge (k - 5)
    have hgj := B_ge j
    have hgl := B_ge l
    have hg := B_gap (k - 5) (by omega)
    rw [show k - 5 + 1 = k - 4 by omega] at hg
    exact (hyper_box (by omega) (by omega) (by omega)
      (B_strict.monotone him) (B_strict.monotone hjm) (B_strict.monotone hlm)).trans
      (F_strict.monotone hg)
  · interval_cases k
    · have hib : B i ≤ 3 := (B_strict.monotone (show i ≤ 2 by omega)).trans (by norm_num [B])
      have hjb : B j ≤ 3 := (B_strict.monotone (show j ≤ 2 by omega)).trans (by norm_num [B])
      have hlb : B l ≤ 3 := (B_strict.monotone (show l ≤ 2 by omega)).trans (by norm_num [B])
      have hgj := B_ge j
      have hgl := B_ge l
      rw [B_four 3]
      exact (hyper_mono (by omega) (by omega) hib hjb hlb).trans (F_succ 3 (by decide)).ge
    · exact hyper_at_cost_eight hi hj hl (by omega) (by omega) (by omega) hc
    · exact hyper_at_cost_nine hi hj hl (by omega) (by omega) (by omega) hc

private theorem B_hyper {k i j l : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (hc : i + j + l + 1 = k) : H (B i) (B j) (B l) ≤ B k := by
  by_cases hk : 7 ≤ k
  · by_cases hir : k - 4 ≤ i
    · exact B_hyper_large_rank hk hir hj hl hc
    by_cases hla : k - 4 ≤ l
    · exact (B_hyper_large_arg hk hi hj hla hc).1
    by_cases hja : k - 4 ≤ j
    · exact (B_hyper_large_arg hk hi hl hja (by omega)).2
    exact B_hyper_interior hk hi hj hl (by omega) (by omega) (by omega) hc
  · have him : i ≤ 3 := by omega
    have hjm : j ≤ 3 := by omega
    have hlm : l ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases l <;>
      first | omega | (subst k; norm_num [B, H, hyperoperation_two_two_eq_four 3])

private theorem B_index_pos {i r : ℕ} (hr : 2 ≤ r) (hb : r ≤ B i) : 1 ≤ i := by
  by_contra! hi
  have : i = 0 := by omega
  subst i
  simp [B] at hb
  omega

private theorem hyper_budget {r x z i j l : ℕ} (hr : 1 ≤ r) (hx : 1 ≤ x) (hz : 1 ≤ z)
    (hri : r ≤ B i) (hxj : x ≤ B j) (hzl : z ≤ B l) :
    1 ≤ H r x z ∧ H r x z ≤ B (i + j + l + 1) := by
  have hj : x ≤ B (i + j + l + 1) := hxj.trans (B_strict.monotone (by omega))
  have hl : z ≤ B (i + j + l + 1) := hzl.trans (B_strict.monotone (by omega))
  by_cases hr1 : r = 1
  · subst r
    simp only [H, hyperoperation_one]
    exact ⟨by omega, (Nat.add_le_add hxj hzl).trans
      ((B_add j l).trans (B_strict.monotone (by omega)))⟩
  have hr2 : 2 ≤ r := by omega
  by_cases hz1 : z = 1
  · subst z
    rw [hyper_one_arg _ _ hr2]
    exact ⟨hx, hj⟩
  by_cases hx1 : x = 1
  · subst x
    by_cases hr' : r = 2
    · subst r
      simpa [H] using And.intro hz hl
    · rw [hyper_one_base _ _ (by omega)]
      exact ⟨le_rfl, hz.trans hl⟩
  have hgt := hyper_arg_lt r x z (by omega) hz
  refine ⟨by omega, (hyper_mono (by omega) (by omega) hri hxj hzl).trans ?_⟩
  exact B_hyper (B_index_pos hr2 hri) (B_index_pos (by omega) hxj)
    (B_index_pos (by omega) hzl) rfl

private theorem reach_one : Reach 1 0 := by
  intro S h _
  exact h

private theorem reach_hyper {r x z i j l : ℕ}
    (hr : Reach r i) (hx : Reach x j) (hz : Reach z l) :
    Reach (H r x z) (i + j + l + 1) := by
  intro S h₁ hH
  exact hH r x z i j l (hr S h₁ hH) (hx S h₁ hH) (hz S h₁ hH)

private theorem reach_bounded {n c : ℕ} (h : Reach n c) : 1 ≤ n ∧ n ≤ B c := by
  refine h (fun n c => 1 ≤ n ∧ n ≤ B c) ?_ ?_
  · simp [B]
  · intro r x z i j l hr hx hz
    exact hyper_budget hr.1 hx.1 hz.1 hr.2 hx.2 hz.2

private theorem reach_succ (m : ℕ) : Reach (m + 1) m := by
  induction m with
  | zero => exact reach_one
  | succ m ih =>
    have h := reach_hyper reach_one reach_one ih
    simpa [H, Nat.add_comm] using h

private theorem reach_B (k : ℕ) : Reach (B k) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 4
    · interval_cases k <;> exact reach_succ _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
      rw [B_four]
      exact reach_hyper (ih n (by omega)) (reach_succ 2) (reach_succ 1)

private theorem reach_min {n : ℕ} (hn : 1 ≤ n) : Reach n (a n) := by
  apply Nat.sInf_mem (s := {c : ℕ | Reach n c})
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨m, reach_succ m⟩

private theorem B_min (k : ℕ) : a (B k) = k := by
  have hle : a (B k) ≤ k := Nat.sInf_le (s := {c : ℕ | Reach (B k) c}) (reach_B k)
  have hBk := reach_bounded (reach_B k)
  have hge := (reach_bounded (reach_min hBk.1)).2
  exact le_antisymm hle (B_strict.le_iff_le.mp hge)

private theorem greatest_B (k : ℕ) : IsGreatest {n : ℕ | 1 ≤ n ∧ a n = k} (B k) := by
  refine ⟨⟨(reach_bounded (reach_B k)).1, B_min k⟩, ?_⟩
  rintro n ⟨hn, hn'⟩
  simpa only [hn'] using (reach_bounded (reach_min hn)).2

end Proof_S_oeis_a390671

theorem OMA.solution : type_of% @OMA.S_oeis_a390671.main := by
  exact Proof_S_oeis_a390671.greatest_B
