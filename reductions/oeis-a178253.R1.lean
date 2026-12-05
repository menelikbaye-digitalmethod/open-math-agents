import OMAStatements.S_oeis_a178253

-- Reduction oeis-a178253.R1 of A178253
-- Credit: @DevinWatson
-- Proves all weight-2 evil bases and shifted Mersenne evil bases 2^r * (2^k - 1),
-- reducing to evil bases of binary weight 4 and >= 6 (excluding shifted Mersenne).

namespace OMA.R_oeis_a178253_R1

def H1 : Prop :=
  ∀ x : ℕ, 0 < x → (Nat.digits 2 x).sum = 4 →
    (¬ ∃ r : ℕ, x = 2 ^ r * (2 ^ 4 - 1)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (x ^ m)).sum

def H2 : Prop :=
  ∀ x : ℕ, 0 < x → 6 ≤ (Nat.digits 2 x).sum → Even (Nat.digits 2 x).sum →
    (¬ ∃ r k : ℕ, 2 ≤ k ∧ x = 2 ^ r * (2 ^ k - 1)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (x ^ m)).sum

namespace W2

lemma digits_two_mul_two {n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  have h : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
    exact Nat.digits_base_mul (by norm_num) hn
  rw [h, List.sum_cons, zero_add]

lemma digits_two_pow_mul {r n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 (2 ^ r * n)).sum = (Nat.digits 2 n).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, digits_two_mul_two (by positivity), ih]

lemma digits_two_one_add_two_mul {n : ℕ} :
    (Nat.digits 2 (1 + 2 * n)).sum = 1 + (Nat.digits 2 n).sum := by
  rw [Nat.digits_add 2 (by norm_num) 1 n (by norm_num) (Or.inl (by norm_num))]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

lemma digits_two_one_add_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    (Nat.digits 2 (1 + 2 ^ k * n)).sum = 1 + (Nat.digits 2 n).sum := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [add_comm k' 1, pow_add, pow_one, mul_assoc, digits_two_one_add_two_mul,
    digits_two_pow_mul hn]

lemma popcount_weight_two (r a : ℕ) (ha : 1 ≤ a) :
    (Nat.digits 2 (2 ^ r * (1 + 2 ^ a))).sum = 2 := by
  rw [digits_two_pow_mul (by positivity)]
  have h1 : 1 + 2 ^ a = 1 + 2 ^ a * 1 := by ring
  rw [h1, digits_two_one_add_pow ha (by norm_num)]
  norm_num

theorem weight_two_odious_power (r a : ℕ) (ha : 1 ≤ a) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((2 ^ r * (1 + 2 ^ a)) ^ m)).sum := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · refine ⟨4, by norm_num, ?_⟩
    rw [mul_pow, ← pow_mul, digits_two_pow_mul (by norm_num)]
    have h81 : (1 + 2 ^ 1) ^ 4 = 81 := by norm_num
    rw [h81]
    decide
  · refine ⟨2, by norm_num, ?_⟩
    rw [mul_pow, ← pow_mul, digits_two_pow_mul (by positivity)]
    have hsq : (1 + 2 ^ a) ^ 2 = 1 + 2 ^ (a + 1) * (1 + 2 ^ (a - 1)) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ha2
      have hd : d + 2 - 1 = d + 1 := by omega
      rw [hd]
      ring
    rw [hsq, digits_two_one_add_pow (by omega) (by positivity)]
    have h2 : 1 + 2 ^ (a - 1) = 1 + 2 ^ (a - 1) * 1 := by ring
    rw [h2, digits_two_one_add_pow (by omega) (by norm_num)]
    decide


end W2

namespace IFam

lemma digits_two_mul_two {n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  have h : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n :=
    Nat.digits_base_mul (by norm_num) hn
  rw [h, List.sum_cons, zero_add]

lemma digits_two_pow_mul {r n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 (2 ^ r * n)).sum = (Nat.digits 2 n).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, digits_two_mul_two (by positivity), ih]

lemma digits_two_one_add_two_mul {n : ℕ} :
    (Nat.digits 2 (1 + 2 * n)).sum = 1 + (Nat.digits 2 n).sum := by
  rw [Nat.digits_add 2 (by norm_num) 1 n (by norm_num) (Or.inl (by norm_num))]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

lemma digits_two_one_add_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    (Nat.digits 2 (1 + 2 ^ k * n)).sum = 1 + (Nat.digits 2 n).sum := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [add_comm k' 1, pow_add, pow_one, mul_assoc, digits_two_one_add_two_mul,
    digits_two_pow_mul hn]

lemma digits_two_pow_sub_one (m : ℕ) :
    (Nat.digits 2 (2 ^ m - 1)).sum = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h : 2 ^ (m + 1) - 1 = 1 + 2 * (2 ^ m - 1) := by
      rw [pow_succ']
      omega
    rw [h, digits_two_one_add_two_mul, ih]
    omega

lemma digits_two_add_pow_of_lt {a b k : ℕ} (ha : a < 2 ^ k) (hb : 0 < b) :
    (Nat.digits 2 (a + 2 ^ k * b)).sum = (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  induction k generalizing a with
  | zero =>
    simp at ha
    subst ha
    simp
  | succ k ih =>
    have h2 : 1 < 2 := by norm_num
    rw [pow_succ', mul_assoc]
    have ha_div : a / 2 < 2 ^ k := by
      rw [pow_succ'] at ha
      omega
    have hsplit : a + 2 * (2 ^ k * b) = a % 2 + 2 * (a / 2 + 2 ^ k * b) := by omega
    rw [hsplit]
    have hmod : a % 2 < 2 := Nat.mod_lt a (by norm_num)
    have hpos : 0 < a / 2 + 2 ^ k * b := by
      have : 0 < 2 ^ k * b := by positivity
      omega
    rw [Nat.digits_add 2 h2 (a % 2) (a / 2 + 2 ^ k * b) hmod (Or.inr hpos.ne')]
    rw [List.sum_cons, ih ha_div]
    have ha_decomp : a = a % 2 + 2 * (a / 2) := by omega
    rcases eq_or_ne (a / 2) 0 with hq | hq
    · have ha_lt : a < 2 := by omega
      rw [hq]
      simp only [Nat.digits_zero, List.sum_nil, zero_add]
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · have : Nat.digits 2 a = [a] := Nat.digits_of_lt 2 a ha0 ha_lt
        rw [this]
        simp [Nat.mod_eq_of_lt ha_lt]
    · conv_rhs => rw [ha_decomp]
      rw [Nat.digits_add 2 h2 (a % 2) (a / 2) hmod (Or.inr hq), List.sum_cons]
      ring

theorem mersenne_fourth_power_popcount (r k : ℕ) (hk : 2 ≤ k) :
    (Nat.digits 2 ((2 ^ r * (2 ^ k - 1)) ^ 4)).sum = 2 * k - 1 := by
  have hpos_m : 0 < 2 ^ k - 1 := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  rw [mul_pow, ← pow_mul, digits_two_pow_mul (pow_pos hpos_m 4)]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have h81 : (2 ^ 2 - 1) ^ 4 = 81 := by norm_num
    rw [h81]
    decide
  · have hp1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ 2 (by norm_num)
    have hp2 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have hp3 : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by norm_num)
    have hD_pos : 0 < 2 ^ (k - 2) - 1 := by
      have : 2 ≤ 2 ^ (k - 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hY_pos : 0 < 1 + 2 ^ k * (2 ^ (k - 2) - 1) := by positivity
    have hX_pos : 0 < (2 ^ (k - 1) - 1) + 2 ^ k * (1 + 2 ^ k * (2 ^ (k - 2) - 1)) := by positivity
    have hB_lt : 2 ^ (k - 1) - 1 < 2 ^ k := by
      have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdecomp : (2 ^ k - 1) ^ 4 =
        1 + 2 ^ (k + 2) * ((2 ^ (k - 1) - 1) + 2 ^ k * (1 + 2 ^ k * (2 ^ (k - 2) - 1))) := by
      zify [hp1, hp2, hp3]
      have e0 : (2 : ℤ) ^ k = 4 * 2 ^ (k - 2) := by
        have hk2 : k = (k - 2) + 2 := by omega
        conv_lhs => rw [hk2, pow_add]
        ring
      have e1 : (2 : ℤ) ^ (k + 2) = 16 * 2 ^ (k - 2) := by
        rw [pow_add, e0]; ring
      have e2 : (2 : ℤ) ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        have hk1 : k - 1 = (k - 2) + 1 := by omega
        conv_lhs => rw [hk1, pow_add]
        ring
      rw [e0, e1, e2]
      ring
    rw [hdecomp, digits_two_one_add_pow (by omega) hX_pos]
    rw [digits_two_add_pow_of_lt hB_lt hY_pos, digits_two_pow_sub_one (k - 1)]
    rw [digits_two_one_add_pow (by omega) hD_pos, digits_two_pow_sub_one (k - 2)]
    omega

theorem mersenne_odious_fourth_power (r k : ℕ) (hk : 2 ≤ k) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((2 ^ r * (2 ^ k - 1)) ^ m)).sum := by
  refine ⟨4, by norm_num, ?_⟩
  rw [mersenne_fourth_power_popcount r k hk]
  refine ⟨k - 1, ?_⟩
  omega

lemma popcount_sum_pow_two_aux (M : ℕ) :
    ∀ S : Finset ℕ, (∀ e ∈ S, e < M) →
      (Nat.digits 2 (∑ e ∈ S, 2 ^ e)).sum = S.card := by
  induction M with
  | zero =>
    intro S hS
    have h0 : S = ∅ := Finset.ext (fun e => by simp only [Finset.notMem_empty, iff_false]; intro he; exact Nat.not_lt_zero e (hS e he))
    subst h0; simp
  | succ M ih =>
    intro S hS
    let S' := (S.erase 0).image (· - 1)
    have hS' : ∀ e ∈ S', e < M := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hxM : x < M + 1 := hS x (Finset.mem_erase.mp hx).2
      omega
    have hinj : Set.InjOn (· - 1) (S.erase 0 : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      omega
    have hcard : S.card = (if 0 ∈ S then 1 else 0) + S'.card := by
      dsimp only [S']
      rw [Finset.card_image_of_injOn hinj]
      by_cases h0 : (0 : ℕ) ∈ S
      · rw [if_pos h0, Finset.card_erase_of_mem h0]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
        omega
      · rw [if_neg h0, Finset.erase_eq_of_notMem h0, zero_add]
    have hsum : ∑ e ∈ S, 2 ^ e = (if 0 ∈ S then 1 else 0) + 2 * ∑ e ∈ S', 2 ^ e := by
      rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      rw [Finset.mul_sum]
      have hpow : ∑ x ∈ S.erase 0, 2 * 2 ^ (x - 1) = ∑ x ∈ S.erase 0, 2 ^ x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
        have hxsub : x = (x - 1) + 1 := (Nat.sub_add_cancel hx1).symm
        conv_rhs => rw [hxsub, pow_add, pow_one, mul_comm]
      rw [hpow]
      by_cases h0 : (0 : ℕ) ∈ S
      · rw [if_pos h0, ← Finset.add_sum_erase S (fun x => 2 ^ x) h0]
        simp
      · rw [if_neg h0, Finset.erase_eq_of_notMem h0, zero_add]
    rw [hsum, hcard]
    rcases eq_or_ne (∑ e ∈ S', 2 ^ e) 0 with hz | hnz
    · have hS'_empty : S' = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hxpos : 0 < 2 ^ x := by positivity
        have hsplit : ∑ e ∈ S', 2 ^ e = 2 ^ x + ∑ e ∈ S'.erase x, 2 ^ e := (Finset.add_sum_erase S' (fun e => 2 ^ e) hx).symm
        omega
      rw [hz, hS'_empty]
      by_cases h0 : (0 : ℕ) ∈ S <;> simp [h0]
    · by_cases h0 : (0 : ℕ) ∈ S
      · rw [if_pos h0, digits_two_one_add_two_mul, ih S' hS']
      · rw [if_neg h0, zero_add, digits_two_mul_two (Nat.pos_of_ne_zero hnz), zero_add, ih S' hS']

lemma popcount_sum_pow_two (S : Finset ℕ) :
    (Nat.digits 2 (∑ e ∈ S, 2 ^ e)).sum = S.card := by
  by_cases hne : S.Nonempty
  · exact popcount_sum_pow_two_aux (S.max' hne + 1) S (fun e he => Nat.lt_succ_of_le (S.le_max' e he))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

theorem lacunary_square_popcount (A : Finset ℕ)
    (hlac : ∀ a ∈ A, ∀ b ∈ A, a < b → 2 * a + 2 ≤ b) :
    (Nat.digits 2 ((∑ a ∈ A, 2 ^ a) ^ 2)).sum = A.card * (A.card + 1) / 2 := by
  let P := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have hsq : (∑ a ∈ A, 2 ^ a) ^ 2 =
      ∑ a ∈ A, 2 ^ (2 * a) + ∑ p ∈ P, 2 ^ (p.1 + p.2 + 1) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hsplit : ∑ p ∈ A ×ˢ A, 2 ^ p.1 * 2 ^ p.2 =
        ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 = p.2), 2 ^ p.1 * 2 ^ p.2 +
        ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ≠ p.2), 2 ^ p.1 * 2 ^ p.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun p => p.1 = p.2)
        (fun p => 2 ^ p.1 * 2 ^ p.2)]
    rw [hsplit]
    have hdiag : ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 = p.2), 2 ^ p.1 * 2 ^ p.2 =
        ∑ a ∈ A, 2 ^ (2 * a) := by
      have heq : (A ×ˢ A).filter (fun p => p.1 = p.2) = A.image (fun a => (a, a)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
        · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
      rw [heq, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← pow_add, two_mul]
    have hoff : ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ≠ p.2), 2 ^ p.1 * 2 ^ p.2 =
        ∑ p ∈ P, 2 ^ (p.1 + p.2 + 1) := by
      have hne_split : (A ×ˢ A).filter (fun p => p.1 ≠ p.2) =
          P ∪ (A ×ˢ A).filter (fun p => p.2 < p.1) := by
        ext ⟨x, y⟩
        simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        rcases lt_trichotomy x y with hxy | rfl | hxy <;> [simp [hxy, ne_of_lt hxy]; simp; simp [hxy, ne_of_gt hxy]] <;> omega
      have hdisj : Disjoint P ((A ×ˢ A).filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [P, Finset.mem_filter] at h1 h2
        omega
      rw [hne_split, Finset.sum_union hdisj]
      have hswap : ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), 2 ^ p.1 * 2 ^ p.2 =
          ∑ p ∈ P, 2 ^ p.1 * 2 ^ p.2 := by
        have himg : (A ×ˢ A).filter (fun p => p.2 < p.1) = P.image Prod.swap := by
          ext ⟨x, y⟩
          simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
            Prod.swap_prod_mk, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, hy⟩, h⟩; exact ⟨y, x, ⟨⟨hy, hx⟩, h⟩, rfl, rfl⟩
          · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl, rfl⟩; exact ⟨⟨hb, ha⟩, h⟩
        rw [himg, Finset.sum_image (fun a _ b _ h => Prod.swap_inj.mp h)]
        refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => by simp [mul_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
      rw [← pow_add, pow_succ']
      ring
    rw [hdiag, hoff]
  let S1 := A.image (2 * ·)
  let S2 := P.image (fun p => p.1 + p.2 + 1)
  have hinj1 : Set.InjOn (2 * ·) (A : Set ℕ) := fun a _ b _ h => by dsimp only at h; omega
  have hinj2 : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2 + 1) (P : Set (ℕ × ℕ)) := by
    intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 h
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h1 h2
    dsimp only at h
    rcases lt_trichotomy b1 b2 with hb | rfl | hb
    · have hl1 := hlac b1 h1.1.2 b2 h2.1.2 hb
      have hl2 := hlac a1 h1.1.1 b1 h1.1.2 h1.2
      omega
    · ext <;> omega
    · have hl1 := hlac b2 h2.1.2 b1 h1.1.2 hb
      have hl2 := hlac a2 h2.1.1 b2 h2.1.2 h2.2
      omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨⟨a, b⟩, hab, h⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hab
    dsimp only at h
    have hab_lac := hlac a hab.1.1 b hab.1.2 hab.2
    rcases lt_trichotomy c b with hcb | rfl | hcb
    · rcases le_or_gt c a with hca | hac
      · omega
      · have hcb_lac := hlac c hc b hab.1.2 hcb
        omega
    · omega
    · have hbc_lac := hlac b hab.1.2 c hc hcb
      omega
  have hsum_eq : (∑ a ∈ A, 2 ^ a) ^ 2 = ∑ e ∈ S1 ∪ S2, 2 ^ e := by
    rw [hsq, Finset.sum_union hdisj]
    rw [Finset.sum_image (fun a ha b hb h => hinj1 ha hb h)]
    rw [Finset.sum_image (fun a ha b hb h => hinj2 ha hb h)]
  rw [hsum_eq, popcount_sum_pow_two, Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
  have hP_card : 2 * P.card + A.card = A.card * A.card := by
    have h1 : (A ×ˢ A).card =
        ((A ×ˢ A).filter (fun p => p.1 = p.2)).card +
        ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := A ×ˢ A) (p := fun p : ℕ × ℕ => p.1 = p.2)]
    have hdiag_c : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
      have heq : (A ×ˢ A).filter (fun p => p.1 = p.2) = A.image (fun a => (a, a)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
        · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
      rw [heq, Finset.card_image_of_injOn (fun a _ b _ h => (Prod.mk.inj h).1)]
    have hoff_c : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card = 2 * P.card := by
      have hne_split : (A ×ˢ A).filter (fun p => p.1 ≠ p.2) =
          P ∪ (A ×ˢ A).filter (fun p => p.2 < p.1) := by
        ext ⟨x, y⟩
        simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        rcases lt_trichotomy x y with hxy | rfl | hxy <;> [simp [hxy, ne_of_lt hxy]; simp; simp [hxy, ne_of_gt hxy]] <;> omega
      have hd : Disjoint P ((A ×ˢ A).filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [P, Finset.mem_filter] at h1 h2
        omega
      have himg : (A ×ˢ A).filter (fun p => p.2 < p.1) = P.image Prod.swap := by
        ext ⟨x, y⟩
        simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
          Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, h⟩; exact ⟨y, x, ⟨⟨hy, hx⟩, h⟩, rfl, rfl⟩
        · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl, rfl⟩; exact ⟨⟨hb, ha⟩, h⟩
      rw [hne_split, Finset.card_union_of_disjoint hd, himg,
        Finset.card_image_of_injOn (fun a _ b _ h => Prod.swap_inj.mp h)]
      ring
    rw [Finset.card_product, hdiag_c, hoff_c] at h1
    omega
  have h2 : 2 * (A.card + P.card) = A.card * (A.card + 1) := by
    linarith [hP_card, (by ring : A.card * (A.card + 1) = A.card * A.card + A.card)]
  rw [← h2, Nat.mul_div_right _ (by norm_num)]

theorem lacunary_square_odious (A : Finset ℕ) (hw : A.card % 4 = 2)
    (hlac : ∀ a ∈ A, ∀ b ∈ A, a < b → 2 * a + 2 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ a ∈ A, 2 ^ a) ^ m)).sum := by
  refine ⟨2, by norm_num, ?_⟩
  rw [lacunary_square_popcount A hlac]
  obtain ⟨k, hk⟩ : ∃ k, A.card = 4 * k + 2 := ⟨A.card / 4, by omega⟩
  rw [hk]
  have hval : (4 * k + 2) * (4 * k + 2 + 1) / 2 = 2 * (4 * k ^ 2 + 5 * k + 1) + 1 := by
    have : (4 * k + 2) * (4 * k + 2 + 1) = 2 * (2 * (4 * k ^ 2 + 5 * k + 1) + 1) := by ring
    rw [this]
    omega
  rw [hval]
  exact ⟨4 * k ^ 2 + 5 * k + 1, rfl⟩


end IFam

lemma evil_infinite : Set.Infinite {k : ℕ | OMA.S_oeis_a178253.IsEvil k} := by
  refine Set.infinite_of_forall_exists_gt fun N => ⟨2 ^ (N + 1) * 3, ?_, ?_⟩
  · change Even (Nat.digits 2 (2 ^ (N + 1) * 3)).sum
    have h3 : (1 + 2 ^ 1 : ℕ) = 3 := by norm_num
    rw [← h3, W2.popcount_weight_two (N + 1) 1 (by norm_num)]
    exact ⟨1, rfl⟩
  · have hpow : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self)
    omega

lemma decomp_weight_one (k : ℕ) (hk : (Nat.digits 2 k).sum = 1) :
    ∃ b : ℕ, k = 2 ^ b := by
  induction k using Nat.strong_induction_on with
  | h m ihm =>
    have hm0 : m ≠ 0 := by rintro rfl; simp at hk
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hm_eq : m = 2 * t := by omega
      have ht_pos : 0 < t := by omega
      have hdm : Nat.digits 2 m = 0 :: Nat.digits 2 t := by
        rw [hm_eq]
        exact Nat.digits_base_mul (by norm_num) ht_pos
      rw [hdm, List.sum_cons, zero_add] at hk
      obtain ⟨b, rfl⟩ := ihm t (by omega) hk
      exact ⟨b + 1, by rw [hm_eq, pow_succ']⟩
    · have hdm : Nat.digits 2 m = 1 :: Nat.digits 2 t := by
        rw [show m = 1 + 2 * t by omega, Nat.digits_def' (by norm_num) (by omega)]
        simp [Nat.add_mod, Nat.mul_mod_right]
        omega
      rw [hdm, List.sum_cons] at hk
      have ht0 : (Nat.digits 2 t).sum = 0 := by omega
      have hteq : t = 0 := by
        by_contra htne
        have hdne : Nat.digits 2 t ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr htne
        have hlast : (Nat.digits 2 t).getLast hdne ≠ 0 := Nat.getLast_digit_ne_zero 2 htne
        have hle : (Nat.digits 2 t).getLast hdne ≤ (Nat.digits 2 t).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem hdne)
        omega
      subst hteq
      exact ⟨0, by omega⟩

lemma decomp_weight_two (x : ℕ) (hx : (Nat.digits 2 x).sum = 2) :
    ∃ r a : ℕ, 1 ≤ a ∧ x = 2 ^ r * (1 + 2 ^ a) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : x = 2 * k := by omega
      have hk_pos : 0 < k := by omega
      have hdig : Nat.digits 2 x = 0 :: Nat.digits 2 k := by
        rw [hk_eq]
        exact Nat.digits_base_mul (by norm_num) hk_pos
      rw [hdig, List.sum_cons, zero_add] at hx
      obtain ⟨r, a, ha, hkr⟩ := ih k (by omega) hx
      exact ⟨r + 1, a, ha, by rw [hk_eq, hkr]; ring⟩
    · have hdig : Nat.digits 2 x = 1 :: Nat.digits 2 k := by
        rw [show x = 1 + 2 * k by omega, Nat.digits_def' (by norm_num) (by omega)]
        simp [Nat.add_mod, Nat.mul_mod_right]
        omega
      rw [hdig, List.sum_cons] at hx
      have hk1 : (Nat.digits 2 k).sum = 1 := by omega
      obtain ⟨b, rfl⟩ := decomp_weight_one k hk1
      refine ⟨0, b + 1, by omega, ?_⟩
      rw [pow_zero, one_mul, pow_succ']
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178253.main := by
  intro h1 h2 n hn
  set x := OMA.S_oeis_a178253.evil n
  have hx_evil : OMA.S_oeis_a178253.IsEvil x := Nat.nth_mem_of_infinite evil_infinite (n - 1)
  have hx_pos : 0 < x := by
    have h0 : OMA.S_oeis_a178253.IsEvil 0 := by simp [OMA.S_oeis_a178253.IsEvil]
    have he1 : OMA.S_oeis_a178253.evil 1 = 0 := by
      simp [OMA.S_oeis_a178253.evil]
      exact Nat.nth_eq_zero.mpr (Or.inl ⟨h0, rfl⟩)
    have hlt : OMA.S_oeis_a178253.evil 1 < x :=
      Nat.nth_strictMono evil_infinite (by omega : 1 - 1 < n - 1)
    omega
  have hx_even : Even (Nat.digits 2 x).sum := hx_evil
  have hx_ne0 : (Nat.digits 2 x).sum ≠ 0 := by
    intro h0
    have hdne : Nat.digits 2 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast : (Nat.digits 2 x).getLast hdne ≠ 0 := Nat.getLast_digit_ne_zero 2 (by omega)
    have hle : (Nat.digits 2 x).getLast hdne ≤ (Nat.digits 2 x).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem hdne)
    omega
  by_cases h2w : (Nat.digits 2 x).sum = 2
  · obtain ⟨r, a, ha, hxa⟩ := decomp_weight_two x h2w
    rw [hxa]
    exact W2.weight_two_odious_power r a ha
  · by_cases hm : ∃ r k : ℕ, 2 ≤ k ∧ x = 2 ^ r * (2 ^ k - 1)
    · obtain ⟨r, k, hk, hxk⟩ := hm
      rw [hxk]
      exact IFam.mersenne_odious_fourth_power r k hk
    · by_cases h4w : (Nat.digits 2 x).sum = 4
      · refine h1 x hx_pos h4w ?_
        intro ⟨r, hr⟩
        exact hm ⟨r, 4, by norm_num, hr⟩
      · have hge6 : 6 ≤ (Nat.digits 2 x).sum := by
          rcases hx_even with ⟨t, ht⟩
          omega
        exact h2 x hx_pos hge6 hx_even hm

end OMA.R_oeis_a178253_R1
