import OMAStatements.S_oeis_a344083

namespace OMA.S_oeis_a344083

lemma poly_one (k : ℕ) : polygonal k 1 = 1 := by simp [polygonal]

lemma poly_two (k : ℕ) (hk : 2 ≤ k) : polygonal k 2 = k := by
  simp [polygonal]; omega

lemma poly_ge (k i : ℕ) (hk : 3 ≤ k) (hi : 3 ≤ i) : 3 * k - 3 ≤ polygonal k i := by
  unfold polygonal
  have h32 : Nat.choose 3 2 = 3 := by decide
  have h1 : 3 ≤ i.choose 2 := by
    have := Nat.choose_le_choose 2 hi
    omega
  have h2 : (k - 2) * 3 ≤ (k - 2) * i.choose 2 := Nat.mul_le_mul_left _ h1
  omega

lemma exists_order (m : ℕ) (hm : 3 ≤ m) :
    ∃ k : ℕ, 3 ≤ k ∧ ∃ i : ℕ, 1 ≤ i ∧ polygonal k i = m :=
  ⟨m, hm, 2, by norm_num, poly_two m (by omega)⟩

open Classical in
lemma leastOrder_spec (m : ℕ) (hm : 3 ≤ m) :
    3 ≤ leastOrder m ∧ ∃ i : ℕ, 1 ≤ i ∧ polygonal (leastOrder m) i = m := by
  have h := exists_order m hm
  unfold leastOrder
  rw [dif_pos h]
  exact Nat.find_spec h

open Classical in
lemma leastOrder_min (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k < leastOrder m) :
    ¬ (3 ≤ k ∧ ∃ i : ℕ, 1 ≤ i ∧ polygonal k i = m) := by
  have h := exists_order m hm
  unfold leastOrder at hk
  rw [dif_pos h] at hk
  exact Nat.find_min h hk

open Classical in
lemma f_spec (m : ℕ) (hm : 3 ≤ m) :
    1 ≤ f m ∧ polygonal (leastOrder m) (f m) = m := by
  obtain ⟨hL, i, hi, hpi⟩ := leastOrder_spec m hm
  have h : ∃ i : ℕ, 3 ≤ leastOrder m ∧ 1 ≤ i ∧ polygonal (leastOrder m) i = m :=
    ⟨i, hL, hi, hpi⟩
  unfold f
  rw [dif_pos h]
  exact ⟨(Nat.find_spec h).2.1, (Nat.find_spec h).2.2⟩

lemma f_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ f m := by
  obtain ⟨h1, hp⟩ := f_spec m hm
  by_contra hc
  have : f m = 1 := by omega
  rw [this, poly_one] at hp
  omega

lemma f_eq_two_iff (m : ℕ) (hm : 3 ≤ m) : f m = 2 ↔ inA090467 m := by
  obtain ⟨h1, hp⟩ := f_spec m hm
  obtain ⟨hL, _⟩ := leastOrder_spec m hm
  constructor
  · intro h2
    rw [h2, poly_two _ (by omega)] at hp
    refine ⟨by omega, ?_⟩
    rintro ⟨k, i, hk, hi, hpk⟩
    have := poly_ge k i hk hi
    exact leastOrder_min m hm k (by omega) ⟨hk, i, by omega, hpk⟩
  · intro hA
    by_contra hne
    rcases Nat.lt_or_ge (f m) 2 with hlt | hge
    · have : f m = 1 := by omega
      rw [this, poly_one] at hp
      omega
    · exact hA.2 ⟨leastOrder m, f m, hL, by omega, hp⟩

lemma pyth_nat {x y z : ℕ} (h : PythagoreanTriple (x : ℤ) y z) : x * x + y * y = z * z := by
  unfold PythagoreanTriple at h
  exact_mod_cast h

lemma sides_ge {x y z : ℕ} (h : x * x + y * y = z * z) (hx : 0 < x) (hxy : x ≤ y) :
    3 ≤ x ∧ y < z := by
  have hyz : y < z := by
    by_contra hc
    have : z ≤ y := by omega
    have : z * z ≤ y * y := Nat.mul_le_mul this this
    nlinarith
  refine ⟨?_, hyz⟩
  by_contra hc
  have : y + 1 ≤ z := hyz
  have : (y + 1) * (y + 1) ≤ z * z := Nat.mul_le_mul this this
  nlinarith

lemma three_dvd {x y z : ℕ} (h : x * x + y * y = z * z) : 3 ∣ x ∨ 3 ∣ y := by
  have h' : (x : ZMod 3) * x + y * y = z * z := by
    have := congrArg (Nat.cast : ℕ → ZMod 3) h
    push_cast at this
    exact this
  have key : ∀ a b c : ZMod 3, a * a + b * b = c * c → a = 0 ∨ b = 0 := by decide
  rcases key _ _ _ h' with ha | hb
  · left; exact (CharP.cast_eq_zero_iff (ZMod 3) 3 x).mp ha
  · right; exact (CharP.cast_eq_zero_iff (ZMod 3) 3 y).mp hb

lemma dvd3_A (m : ℕ) (hm : 3 ≤ m) (h3 : 3 ∣ m) (hA : inA090467 m) : m = 3 := by
  obtain ⟨t, rfl⟩ := h3
  by_contra hne
  apply hA.2
  refine ⟨t + 1, 3, by omega, le_refl _, ?_⟩
  have h32 : Nat.choose 3 2 = 3 := by decide
  unfold polygonal
  rw [h32]
  omega

lemma leg_x3 {y z : ℕ} (h : 3 * 3 + y * y = z * z) (hy : 3 ≤ y) (hyz : y < z) :
    y = 4 ∧ z = 5 := by
  have h1 : y + 1 ≤ z := hyz
  have : (y + 1) * (y + 1) ≤ z * z := Nat.mul_le_mul h1 h1
  have hy4 : y ≤ 4 := by nlinarith
  have hz5 : z ≤ 5 := by nlinarith
  interval_cases y <;> interval_cases z <;> omega

lemma leg_y3 {x z : ℕ} (h : x * x + 3 * 3 = z * z) (hx : 3 ≤ x) (hxy : x ≤ 3) (hyz : 3 < z) :
    False := by
  have : x = 3 := by omega
  subst this
  have hz : z ≤ 4 := by nlinarith
  interval_cases z <;> omega

lemma triple_of_A {x y z : ℕ} (hl : listedTriple x y z) (hx : inA090467 x)
    (hy : inA090467 y) (_hz : inA090467 z) : x = 3 ∧ y = 4 ∧ z = 5 := by
  obtain ⟨hx0, hxy, _, hp⟩ := hl
  have h := pyth_nat hp
  obtain ⟨hx3, hyz⟩ := sides_ge h hx0 hxy
  rcases three_dvd h with h3 | h3
  · have := dvd3_A x hx3 h3 hx
    subst this
    exact ⟨rfl, leg_x3 h hxy hyz⟩
  · have := dvd3_A y (by omega) h3 hy
    subst this
    exact (leg_y3 h hx3 hxy hyz).elim

lemma listed_ge3 {x y z : ℕ} (hl : listedTriple x y z) : 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z := by
  obtain ⟨hx0, hxy, _, hp⟩ := hl
  obtain ⟨hx3, hyz⟩ := sides_ge (pyth_nat hp) hx0 hxy
  omega

lemma A_small (m : ℕ) (h0 : 0 < m) (h5 : m ≤ 5) : inA090467 m :=
  ⟨h0, fun ⟨k, i, hk, hi, hp⟩ => by have := poly_ge k i hk hi; omega⟩

lemma listed345 : listedTriple 3 4 5 :=
  ⟨by norm_num, by norm_num, by norm_num, by unfold PythagoreanTriple; norm_num⟩

end OMA.S_oeis_a344083

open OMA.S_oeis_a344083 in
theorem OMA.solution : type_of% @OMA.S_oeis_a344083.main := by
  intro x y z
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hl, hs⟩
    obtain ⟨hx3, hy3, hz3⟩ := listed_ge3 hl
    have a := f_ge_two x hx3
    have b := f_ge_two y hy3
    have c := f_ge_two z hz3
    unfold score at hs
    exact triple_of_A hl ((f_eq_two_iff x hx3).mp (by omega))
      ((f_eq_two_iff y hy3).mp (by omega)) ((f_eq_two_iff z hz3).mp (by omega))
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨listed345, ?_⟩
    unfold score
    rw [(f_eq_two_iff 3 le_rfl).mpr (A_small 3 (by norm_num) (by norm_num)),
      (f_eq_two_iff 4 (by norm_num)).mpr (A_small 4 (by norm_num) (by norm_num)),
      (f_eq_two_iff 5 (by norm_num)).mpr (A_small 5 (by norm_num) (by norm_num))]
  · rintro ⟨hl, hx, hy, hz⟩
    exact triple_of_A hl hx hy hz
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨listed345, A_small 3 (by norm_num) (by norm_num),
      A_small 4 (by norm_num) (by norm_num), A_small 5 (by norm_num) (by norm_num)⟩
