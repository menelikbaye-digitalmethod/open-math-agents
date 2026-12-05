import OMAStatements.S_mse_4498168

/-!
# Reduction of mse-4498168 (`A^8 + B^8 = C^8 + D^8`)

Reduces the Diophantine equation `A^8 + B^8 = C^8 + D^8` in positive integers to:
* `H1`: all-odd primitive ordered solutions with `B > 15`;
* `H2`: mixed-parity primitive ordered solutions with `C < D` and `B > 15`.

Proved here:
1. Symmetry normalization to `0 < A < C ≤ D < B`.
2. Primitive reduction dividing out `gcd(gcd A B, gcd C D)`.
3. Exhaustive kernel check eliminating `B ≤ 15`.
4. Mod-16 parity classification eliminating the all-even case and splitting into `H1` and `H2`.

Credit: @ardadogan05
-/

namespace OMA.R_mse_4498168_R1

/-- All-odd primitive ordered case with `B > 15`. -/
def H1 : Prop :=
  ∀ A B C D : ℕ, 0 < A → A < C → C ≤ D → D < B → 15 < B →
    Nat.gcd (Nat.gcd A B) (Nat.gcd C D) = 1 →
    Odd A → Odd B → Odd C → Odd D →
    A ^ 8 + B ^ 8 ≠ C ^ 8 + D ^ 8

/-- Mixed-parity primitive ordered case (`A, B` opposite parity; `C < D` opposite parity) with `B > 15`. -/
def H2 : Prop :=
  ∀ A B C D : ℕ, 0 < A → A < C → C < D → D < B → 15 < B →
    Nat.gcd (Nat.gcd A B) (Nat.gcd C D) = 1 →
    (Even A ↔ Odd B) → (Even C ↔ Odd D) →
    A ^ 8 + B ^ 8 ≠ C ^ 8 + D ^ 8

lemma pow_eight_eq_iff {a b : ℕ} (h : a ^ 8 = b ^ 8) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hlt' : a ^ 8 < b ^ 8 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  · rfl
  · have hlt' : b ^ 8 < a ^ 8 := Nat.pow_lt_pow_left hgt (by decide)
    omega

lemma pow_eight_lt_iff {a b : ℕ} (h : a ^ 8 < b ^ 8) : a < b := by
  by_contra hle
  have hle' : b ≤ a := Nat.le_of_not_lt hle
  have hpow : b ^ 8 ≤ a ^ 8 := Nat.pow_le_pow_left hle' 8
  omega

lemma mod_sixteen_even {r : ℕ} (hr : r < 16) (he : r % 2 = 0) : r ^ 8 % 16 = 0 := by
  have hcert : (List.range 16).all (fun k => !(k % 2 == 0) || (k ^ 8 % 16 == 0)) = true := by
    decide
  have hmem := List.all_eq_true.mp hcert r (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hmem
  rcases hmem with hne | hok
  · exact absurd he hne
  · exact hok

lemma mod_sixteen_odd {r : ℕ} (hr : r < 16) (ho : r % 2 = 1) : r ^ 8 % 16 = 1 := by
  have hcert : (List.range 16).all (fun k => !(k % 2 == 1) || (k ^ 8 % 16 == 1)) = true := by
    decide
  have hmem := List.all_eq_true.mp hcert r (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hmem
  rcases hmem with hne | hok
  · exact absurd ho hne
  · exact hok

lemma pow_eight_mod_sixteen_even {x : ℕ} (hx : Even x) : x ^ 8 % 16 = 0 := by
  rw [Nat.pow_mod]
  have hlt : x % 16 < 16 := Nat.mod_lt x (by decide)
  have he : (x % 16) % 2 = 0 := by
    obtain ⟨k, rfl⟩ := hx
    omega
  exact mod_sixteen_even hlt he

lemma pow_eight_mod_sixteen_odd {x : ℕ} (hx : Odd x) : x ^ 8 % 16 = 1 := by
  rw [Nat.pow_mod]
  have hlt : x % 16 < 16 := Nat.mod_lt x (by decide)
  have ho : (x % 16) % 2 = 1 := by
    obtain ⟨k, rfl⟩ := hx
    omega
  exact mod_sixteen_odd hlt ho

lemma sort_pair (x y : ℕ) :
    ∃ u v : ℕ, u ≤ v ∧ x ^ 8 + y ^ 8 = u ^ 8 + v ^ 8 ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
  by_cases h : x ≤ y
  · exact ⟨x, y, h, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨y, x, Nat.le_of_not_le h, Nat.add_comm _ _, Or.inr ⟨rfl, rfl⟩⟩

lemma order_reduction {A B C D : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (heq : A ^ 8 + B ^ 8 = C ^ 8 + D ^ 8)
    (hnt : ¬ ((A = C ∧ B = D) ∨ (A = D ∧ B = C))) :
    ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c ≤ d ∧ d < b ∧ a ^ 8 + b ^ 8 = c ^ 8 + d ^ 8 := by
  obtain ⟨a, b, hab, heq1, hsw1⟩ := sort_pair A B
  obtain ⟨c, d, hcd, heq2, hsw2⟩ := sort_pair C D
  have ha_pos : 0 < a := by rcases hsw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hc_pos : 0 < c := by rcases hsw2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hsum : a ^ 8 + b ^ 8 = c ^ 8 + d ^ 8 := heq1.symm.trans (heq.trans heq2)
  have hne : ¬ (a = c ∧ b = d) := by
    rintro ⟨rfl, rfl⟩
    apply hnt
    rcases hsw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hsw2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  rcases lt_trichotomy a c with hac | hac | hca
  · have hlt_pow : a ^ 8 < c ^ 8 := Nat.pow_lt_pow_left hac (by decide)
    have hdb_pow : d ^ 8 < b ^ 8 := by omega
    have hdb : d < b := pow_eight_lt_iff hdb_pow
    exact ⟨a, b, c, d, ha_pos, hac, hcd, hdb, hsum⟩
  · exfalso
    apply hne
    refine ⟨hac, ?_⟩
    rw [hac] at hsum
    exact pow_eight_eq_iff (Nat.add_left_cancel hsum)
  · have hlt_pow : c ^ 8 < a ^ 8 := Nat.pow_lt_pow_left hca (by decide)
    have hbd_pow : b ^ 8 < d ^ 8 := by omega
    have hbd : b < d := pow_eight_lt_iff hbd_pow
    exact ⟨c, d, a, b, hc_pos, hca, hab, hbd, hsum.symm⟩

lemma primitive_reduction {a b c d : ℕ}
    (ha : 0 < a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (heq : a ^ 8 + b ^ 8 = c ^ 8 + d ^ 8) :
    ∃ a' b' c' d' : ℕ, 0 < a' ∧ a' < c' ∧ c' ≤ d' ∧ d' < b' ∧
      Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = 1 ∧
      a' ^ 8 + b' ^ 8 = c' ^ 8 + d' ^ 8 := by
  let g : ℕ := Nat.gcd (Nat.gcd a b) (Nat.gcd c d)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hga : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgc : g ∣ c := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgd : g ∣ d := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  let a' := a / g
  let b' := b / g
  let c' := c / g
  let d' := d / g
  have hma : g * a' = a := Nat.mul_div_cancel' hga
  have hmb : g * b' = b := Nat.mul_div_cancel' hgb
  have hmc : g * c' = c := Nat.mul_div_cancel' hgc
  have hmd : g * d' = d := Nat.mul_div_cancel' hgd
  have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha hga) hg_pos
  have hac' : a' < c' := by
    by_contra hle
    have : c' ≤ a' := Nat.le_of_not_lt hle
    have : g * c' ≤ g * a' := Nat.mul_le_mul_left g this
    omega
  have hcd' : c' ≤ d' := by
    by_contra hlt
    have : d' < c' := Nat.lt_of_not_ge hlt
    have : g * d' < g * c' := Nat.mul_lt_mul_of_pos_left this hg_pos
    omega
  have hdb' : d' < b' := by
    by_contra hle
    have : b' ≤ d' := Nat.le_of_not_lt hle
    have : g * b' ≤ g * d' := Nat.mul_le_mul_left g this
    omega
  have hpow : a' ^ 8 + b' ^ 8 = c' ^ 8 + d' ^ 8 := by
    have hg8 : 0 < g ^ 8 := Nat.pow_pos hg_pos
    apply Nat.eq_of_mul_eq_mul_left hg8
    calc
      g ^ 8 * (a' ^ 8 + b' ^ 8) = (g * a') ^ 8 + (g * b') ^ 8 := by ring
      _ = a ^ 8 + b ^ 8 := by rw [hma, hmb]
      _ = c ^ 8 + d ^ 8 := heq
      _ = (g * c') ^ 8 + (g * d') ^ 8 := by rw [hmc, hmd]
      _ = g ^ 8 * (c' ^ 8 + d' ^ 8) := by ring
  have hcop : Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = 1 := by
    let k : ℕ := Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d')
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha')
    have hka : k ∣ a' := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hkb : k ∣ b' := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hkc : k ∣ c' := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hkd : k ∣ d' := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hgk_a : g * k ∣ a := hma ▸ Nat.mul_dvd_mul_left g hka
    have hgk_b : g * k ∣ b := hmb ▸ Nat.mul_dvd_mul_left g hkb
    have hgk_c : g * k ∣ c := hmc ▸ Nat.mul_dvd_mul_left g hkc
    have hgk_d : g * k ∣ d := hmd ▸ Nat.mul_dvd_mul_left g hkd
    have hgk_g : g * k ∣ g := Nat.dvd_gcd (Nat.dvd_gcd hgk_a hgk_b) (Nat.dvd_gcd hgk_c hgk_d)
    have hle : g * k ≤ g := Nat.le_of_dvd hg_pos hgk_g
    nlinarith
  exact ⟨a', b', c', d', ha', hac', hcd', hdb', hcop, hpow⟩

lemma small_bound {a b c d : ℕ}
    (ha : 0 < a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (hb : b ≤ 15) :
    a ^ 8 + b ^ 8 ≠ c ^ 8 + d ^ 8 := by
  have hcert : (List.range 16).all (fun b0 =>
      (List.range b0).all (fun d0 =>
        (List.range (d0 + 1)).all (fun c0 =>
          (List.range c0).all (fun a0 =>
            !(0 < a0 && a0 ^ 8 + b0 ^ 8 == c0 ^ 8 + d0 ^ 8))))) = true := by
    decide
  have h1 := List.all_eq_true.mp hcert b (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hdb)
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr (by omega))
  have h4 := List.all_eq_true.mp h3 a (List.mem_range.mpr hac)
  simp only [Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
    decide_eq_false_iff_not, beq_eq_false_iff_ne] at h4
  rcases h4 with hnot | hne
  · exact absurd ha hnot
  · exact hne

theorem main : H1 → H2 → type_of% @OMA.S_mse_4498168.main := by
  intro h1 h2 A B C D hA hB hC hD heq
  by_contra hnt
  obtain ⟨a0, b0, c0, d0, ha0, hac0, hcd0, hdb0, heq0⟩ :=
    order_reduction hA hB hC hD heq hnt
  obtain ⟨a, b, c, d, ha, hac, hcd, hdb, hcop, heq1⟩ :=
    primitive_reduction ha0 hac0 hcd0 hdb0 heq0
  have hb_big : 15 < b := by
    by_contra hle
    exact small_bound ha hac hcd hdb (Nat.le_of_not_lt hle) heq1
  have hmod16 : (a ^ 8 + b ^ 8) % 16 = (c ^ 8 + d ^ 8) % 16 := congrArg (· % 16) heq1
  have hpow_bit (x : ℕ) : (Even x ∧ x ^ 8 % 16 = 0) ∨ (Odd x ∧ x ^ 8 % 16 = 1) := by
    rcases Nat.even_or_odd x with hx | hx
    · exact Or.inl ⟨hx, pow_eight_mod_sixteen_even hx⟩
    · exact Or.inr ⟨hx, pow_eight_mod_sixteen_odd hx⟩
  rcases hpow_bit a with ⟨haE, haM⟩ | ⟨haO, haM⟩ <;>
  rcases hpow_bit b with ⟨hbE, hbM⟩ | ⟨hbO, hbM⟩ <;>
  rcases hpow_bit c with ⟨hcE, hcM⟩ | ⟨hcO, hcM⟩ <;>
  rcases hpow_bit d with ⟨hdE, hdM⟩ | ⟨hdO, hdM⟩
  all_goals
    try (
      exfalso
      have hm : (a ^ 8 % 16 + b ^ 8 % 16) % 16 = (c ^ 8 % 16 + d ^ 8 % 16) % 16 := by
        simpa [Nat.add_mod] using hmod16
      rw [haM, hbM, hcM, hdM] at hm
      omega)
  · have h2dvd : 2 ∣ Nat.gcd (Nat.gcd a b) (Nat.gcd c d) :=
      Nat.dvd_gcd
        (Nat.dvd_gcd (even_iff_two_dvd.mp haE) (even_iff_two_dvd.mp hbE))
        (Nat.dvd_gcd (even_iff_two_dvd.mp hcE) (even_iff_two_dvd.mp hdE))
    rw [hcop] at h2dvd
    omega
  · have hcd_lt : c < d := by
      rcases lt_or_eq_of_le hcd with hlt | rfl
      · exact hlt
      · exact absurd hdO (Nat.not_odd_iff_even.mpr hcE)
    exact h2 a b c d ha hac hcd_lt hdb hb_big hcop
      ⟨fun _ => hbO, fun _ => haE⟩ ⟨fun _ => hdO, fun _ => hcE⟩ heq1
  · have hcd_lt : c < d := by
      rcases lt_or_eq_of_le hcd with hlt | rfl
      · exact hlt
      · exact absurd hcO (Nat.not_odd_iff_even.mpr hdE)
    exact h2 a b c d ha hac hcd_lt hdb hb_big hcop
      ⟨fun _ => hbO, fun _ => haE⟩ ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hcO), fun h => absurd h (Nat.not_odd_iff_even.mpr hdE)⟩ heq1
  · have hcd_lt : c < d := by
      rcases lt_or_eq_of_le hcd with hlt | rfl
      · exact hlt
      · exact absurd hdO (Nat.not_odd_iff_even.mpr hcE)
    exact h2 a b c d ha hac hcd_lt hdb hb_big hcop
      ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr haO), fun h => absurd h (Nat.not_odd_iff_even.mpr hbE)⟩ ⟨fun _ => hdO, fun _ => hcE⟩ heq1
  · have hcd_lt : c < d := by
      rcases lt_or_eq_of_le hcd with hlt | rfl
      · exact hlt
      · exact absurd hcO (Nat.not_odd_iff_even.mpr hdE)
    exact h2 a b c d ha hac hcd_lt hdb hb_big hcop
      ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr haO), fun h => absurd h (Nat.not_odd_iff_even.mpr hbE)⟩
      ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hcO), fun h => absurd h (Nat.not_odd_iff_even.mpr hdE)⟩ heq1
  · exact h1 a b c d ha hac hcd hdb hb_big hcop haO hbO hcO hdO heq1

end OMA.R_mse_4498168_R1