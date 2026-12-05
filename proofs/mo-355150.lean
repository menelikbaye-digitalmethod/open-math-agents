import OMAStatements.S_mo_355150

namespace OMA

open CliffordAlgebra OMA.S_mo_355150

section FiniteFieldSquares

private lemma two_ne_zero_of_invertible (F : Type*) [Field F] [Invertible (2 : F)] :
    (2 : F) ≠ 0 := by
  intro h
  exact one_ne_zero <| calc
    (1 : F) = 2 * ⅟(2 : F) := (mul_invOf_self (2 : F)).symm
    _ = 0 * ⅟(2 : F) := congrArg (· * ⅟(2 : F)) h
    _ = 0 := zero_mul _

private lemma ringChar_ne_two (F : Type*) [Field F] [Invertible (2 : F)] :
    ringChar F ≠ 2 := by
  intro h
  have h2 := two_ne_zero_of_invertible F
  have : ((2 : ℕ) : F) = 0 := by
    rw [← h]
    exact ringChar.Nat.cast_ringChar
  exact h2 (by simpa using this)

private lemma odd_card_of_invertible_two (F : Type*) [Field F] [Fintype F]
    [Invertible (2 : F)] : Fintype.card F % 2 = 1 :=
  FiniteField.odd_card_of_char_ne_two (ringChar_ne_two F)

private lemma neg_one_ne_one (F : Type*) [Field F] [Invertible (2 : F)] :
    (-1 : F) ≠ 1 := by
  intro h
  have h2 : (2 : F) = 0 := by
    calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 - (-1 : F) := by ring
    _ = 0 := by rw [h, sub_self]
  exact two_ne_zero_of_invertible F h2

private lemma isSquare_neg_one_iff (F : Type*) [Field F] [Fintype F]
    [Invertible (2 : F)] :
    IsSquare (-1 : F) ↔ (Fintype.card F : ℤ) ≡ 1 [ZMOD 4] := by
  have hrc := ringChar_ne_two F
  have hsq := FiniteField.isSquare_iff (F := F) hrc (a := -1) (by simp)
  have hodd := odd_card_of_invertible_two F
  rw [hsq]
  have hpow : (-1 : F) ^ (Fintype.card F / 2) = 1 ↔ Even (Fintype.card F / 2) := by
    rcases Nat.even_or_odd (Fintype.card F / 2) with he | ho
    · simp [he, he.neg_one_pow]
    · simp [ho, ho.neg_one_pow, neg_one_ne_one F]
  rw [hpow, Int.ModEq, Nat.even_iff]
  have hnat : Fintype.card F / 2 % 2 = 0 ↔ Fintype.card F % 4 = 1 := by omega
  rw [hnat]
  norm_cast

private lemma isSquare_two_iff (F : Type*) [Field F] [Fintype F]
    [Invertible (2 : F)] :
    IsSquare (2 : F) ↔ Fintype.card F % 8 = 1 ∨ Fintype.card F % 8 = 7 := by
  have hrc := ringChar_ne_two F
  have h2ne := two_ne_zero_of_invertible F
  rw [FiniteField.isSquare_iff hrc h2ne]
  obtain ⟨n_pos, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hfact : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  set p : ℕ := ringChar F
  set n : ℕ := (n_pos : ℕ)
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hrc
  have hgeom : Fintype.card F / 2 = (p / 2) * ∑ i ∈ Finset.range n, p ^ i := by
    have hq : Fintype.card F - 1 = (p - 1) * ∑ i ∈ Finset.range n, p ^ i := by
      rw [hcard]
      clear hcard
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
        have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        have hp_le : 1 ≤ p := hp.one_le
        have hp_mul : 1 ≤ p ^ k * p := Nat.mul_pos hp1 hp.pos
        zify [hp1, hp_le, hp_mul]
        ring
    have hq2 : Fintype.card F / 2 * 2 = Fintype.card F - 1 := by
      have hodd := odd_card_of_invertible_two F
      omega
    have hp2 : (p / 2) * 2 = p - 1 := by omega
    have hmul : (Fintype.card F / 2) * 2 = ((p / 2) * ∑ i ∈ Finset.range n, p ^ i) * 2 := by
      rw [hq2, hq, ← hp2]
      ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
  let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hφ2 : φ (2 : ZMod p) = (2 : F) := by
    change φ ((2 : ℕ) : ZMod p) = ((2 : ℕ) : F)
    exact map_natCast φ 2
  have h2p_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    apply h2ne
    rw [← hφ2, h, map_zero]
  have hp_sq_eq : (2 : ZMod p) ^ (p / 2) = 1 ∨ (2 : ZMod p) ^ (p / 2) = -1 := by
    have hsq1 : ((2 : ZMod p) ^ (p / 2)) ^ 2 = 1 := by
      rw [← pow_mul]
      have hpm : (p / 2) * 2 = p - 1 := by omega
      rw [hpm]
      exact ZMod.pow_card_sub_one_eq_one h2p_ne
    exact sq_eq_one_iff.mp hsq1
  have hsum_mod : (∑ i ∈ Finset.range n, p ^ i) % 2 = n % 2 := by
    have hmod : ∀ i ∈ Finset.range n, p ^ i % 2 = 1 := by
      intro i _
      induction i with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih (Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp ‹_›))),
          hp_odd]
    calc (∑ i ∈ Finset.range n, p ^ i) % 2
        = (∑ i ∈ Finset.range n, p ^ i % 2) % 2 := by rw [Finset.sum_nat_mod]
      _ = (∑ _i ∈ Finset.range n, 1) % 2 := by
          congr 1
          exact Finset.sum_congr rfl hmod
      _ = n % 2 := by simp
  have hq_mod8 : Fintype.card F % 8 = if Even n then 1 else p % 8 := by
    rw [hcard]
    have hp2_mod8 : p ^ 2 % 8 = 1 := by
      have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      rcases this with h | h | h | h <;>
        · rw [pow_two, Nat.mul_mod, h]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have he : Even n := ⟨k, hk⟩
      simp only [he, ↓reduceIte]
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hp2_mod8]
      simp
    · have ho : Odd n := ⟨k, hk⟩
      have hodd_n : ¬ Even n := Nat.not_even_iff_odd.mpr ho
      simp only [hodd_n, ↓reduceIte]
      rw [hk, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2_mod8]
      simp
  have hp_zmod_sq : (2 : ZMod p) ^ (p / 2) = 1 ↔ p % 8 = 1 ∨ p % 8 = 7 := by
    rw [← ZMod.exists_sq_eq_two_iff (p := p) hrc]
    have hrc_zmod : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hrc
    simpa [ZMod.card] using (FiniteField.isSquare_iff (F := ZMod p) hrc_zmod h2p_ne).symm
  rw [hgeom, pow_mul, ← hφ2, ← map_pow]
  rcases hp_sq_eq with h1 | hm1
  · have hpm : p % 8 = 1 ∨ p % 8 = 7 := hp_zmod_sq.mp h1
    have hqm : Fintype.card F % 8 = 1 ∨ Fintype.card F % 8 = 7 := by
      rw [hq_mod8]
      split_ifs <;> omega
    simp [h1, hqm]
  · rw [hm1, map_neg, map_one]
    rcases Nat.even_or_odd n with he | ho
    · have hse : Even (∑ i ∈ Finset.range n, p ^ i) := by
        rw [Nat.even_iff, hsum_mod, ← Nat.even_iff]
        exact he
      have hqm : Fintype.card F % 8 = 1 := by
        rw [hq_mod8, if_pos he]
      simp [hse.neg_one_pow, hqm]
    · have hso : Odd (∑ i ∈ Finset.range n, p ^ i) := by
        rw [Nat.odd_iff, hsum_mod, ← Nat.odd_iff]
        exact ho
      have hne1 : (-1 : F) ≠ 1 := neg_one_ne_one F
      have hnp : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by
        rw [← hp_zmod_sq, hm1]
        intro h
        have h20 : (2 : ZMod p) = 0 := by
          have : (-1 : ZMod p) = 1 := h
          calc (2 : ZMod p) = 1 - (-1) := by ring
          _ = 0 := by rw [this, sub_self]
        exact h2p_ne h20
      have hnq : ¬ (Fintype.card F % 8 = 1 ∨ Fintype.card F % 8 = 7) := by
        rw [hq_mod8, if_neg (Nat.not_even_iff_odd.mpr ho)]
        exact hnp
      simp [hso.neg_one_pow, hne1, hnq]

private lemma pow_mod_four_and_eight_of_odd {q : ℕ} (hq : q % 2 = 1) (m : ℕ)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hqm : ((q : ℤ) ^ m) ≡ ε [ZMOD 4]) :
    (((q : ℤ) ^ m) ≡ ε [ZMOD 8]) ↔ (Even m ∨ q % 8 = 1 ∨ q % 8 = 7) := by
  have hq2 : (q : ℤ) ^ 2 ≡ 1 [ZMOD 8] := by
    have hq8 : (q : ℤ) % 8 = 1 ∨ (q : ℤ) % 8 = 3 ∨ (q : ℤ) % 8 = 5 ∨ (q : ℤ) % 8 = 7 := by
      omega
    rw [Int.ModEq, pow_two]
    rcases hq8 with h | h | h | h <;>
      · rw [Int.mul_emod, h]
        norm_num
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hqm8 : (q : ℤ) ^ (k + k) ≡ 1 [ZMOD 8] := by
      rw [← two_mul, pow_mul]
      exact (hq2.pow k).trans (by norm_num)
    have hε1 : ε = 1 := by
      have hqm4 : (q : ℤ) ^ (k + k) ≡ 1 [ZMOD 4] := by
        rw [Int.ModEq] at hqm8 ⊢
        omega
      have h1ε : (1 : ℤ) ≡ ε [ZMOD 4] := hqm4.symm.trans hqm
      rcases hε with rfl | rfl
      · rfl
      · exfalso
        rw [Int.ModEq] at h1ε
        omega
    simp [hqm8, hε1]
  · have hodd_m : ¬ Even (2 * k + 1) := by
      rintro ⟨j, hj⟩
      omega
    have hqm8 : (q : ℤ) ^ (2 * k + 1) ≡ (q : ℤ) [ZMOD 8] := by
      rw [pow_add, pow_one, pow_mul]
      simpa using ((hq2.pow k).mul_right (q : ℤ))
    have hqm4 : (q : ℤ) ^ (2 * k + 1) ≡ (q : ℤ) [ZMOD 4] := by
      rw [Int.ModEq] at hqm8 ⊢
      omega
    have hqε4 : (q : ℤ) ≡ ε [ZMOD 4] := hqm4.symm.trans hqm
    have heqv : ((q : ℤ) ^ (2 * k + 1) ≡ ε [ZMOD 8]) ↔ ((q : ℤ) ≡ ε [ZMOD 8]) :=
      ⟨fun h => hqm8.symm.trans h, fun h => hqm8.trans h⟩
    rw [heqv]
    simp only [hodd_m, false_or]
    rcases hε with rfl | rfl
    · rw [Int.ModEq] at hqε4 ⊢
      omega
    · rw [Int.ModEq] at hqε4 ⊢
      omega

private lemma isSquare_pow_two_iff_mod_eight (F : Type*) [Field F] [Fintype F]
    [Invertible (2 : F)] (m : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hqm : ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 4]) :
    IsSquare ((2 : F) ^ m) ↔ ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8] := by
  have hodd := odd_card_of_invertible_two F
  rw [pow_mod_four_and_eight_of_odd hodd m ε hε hqm, ← isSquare_two_iff F]
  constructor
  · intro h
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; exact ⟨k, rfl⟩
    · right
      rcases h with ⟨x, hx⟩
      have hx' : (2 : F) ^ (2 * k + 1) = x * x := hx
      have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_invertible F
      have hxne : x ≠ 0 := by
        intro hx0
        rw [hx0, mul_zero] at hx'
        exact pow_ne_zero _ h2ne hx'
      have hpow : (2 : F) = (x / (2 : F) ^ k) * (x / (2 : F) ^ k) := by
        field_simp
        calc (2 : F) * (2 ^ k) ^ 2 = (2 : F) ^ (2 * k + 1) := by ring
          _ = x * x := hx'
          _ = x ^ 2 := (sq x).symm
      exact ⟨x / (2 : F) ^ k, hpow⟩
  · rintro (⟨k, rfl⟩ | ⟨r, hr⟩)
    · exact ⟨(2 : F) ^ k, by rw [pow_add]⟩
    · exact ⟨r ^ m, by rw [hr, mul_pow]⟩

private lemma isSquare_mul_iff_of_finite (F : Type*) [Field F] [Fintype F]
    [Invertible (2 : F)] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  have hrc := ringChar_ne_two F
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [FiniteField.isSquare_iff hrc hab, FiniteField.isSquare_iff hrc ha,
      FiniteField.isSquare_iff hrc hb, mul_pow]
  have ha2 : (a ^ (Fintype.card F / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have hodd := odd_card_of_invertible_two F
    have hpm : Fintype.card F / 2 * 2 = Fintype.card F - 1 := by omega
    rw [hpm]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  have hb2 : (b ^ (Fintype.card F / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have hodd := odd_card_of_invertible_two F
    have hpm : Fintype.card F / 2 * 2 = Fintype.card F - 1 := by omega
    rw [hpm]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  rcases sq_eq_one_iff.mp ha2 with ha1 | ha1 <;>
    rcases sq_eq_one_iff.mp hb2 with hb1 | hb1 <;>
    simp [ha1, hb1, neg_one_ne_one F]

end FiniteFieldSquares

section QuadraticForms

private lemma polar_eq_two_mul_associated {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) (x y : V) :
    QuadraticMap.polar Q x y = 2 * QuadraticMap.associated Q x y := by
  have h1 := QuadraticMap.associated_apply (S := F) Q x y
  change QuadraticMap.associated Q x y = ⅟(2 : F) * (Q (x + y) - Q x - Q y) at h1
  have h2 := QuadraticMap.map_add Q x y
  have h3 : QuadraticMap.polar Q x y = Q (x + y) - Q x - Q y := by
    rw [h2]
    ring
  rw [h1, h3]
  have hinv : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
  calc Q (x + y) - Q x - Q y
      = ((2 : F) * ⅟(2 : F)) * (Q (x + y) - Q x - Q y) := by rw [hinv, one_mul]
    _ = 2 * (⅟(2 : F) * (Q (x + y) - Q x - Q y)) := by ring

private lemma two_mul_associated_add {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) (x y : V) :
    Q (x + y) = Q x + Q y + 2 * QuadraticMap.associated Q x y := by
  rw [QuadraticMap.map_add Q x y, polar_eq_two_mul_associated]

private lemma exists_repr_two {F : Type*} [Field F] [Fintype F] [Invertible (2 : F)]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (t : F) :
    ∃ x y : F, x ^ 2 * a + y ^ 2 * b = t := by
  classical
  let f : F → F := fun x => x ^ 2 * a
  let g : F → F := fun y => t - y ^ 2 * b
  have hcard_sq : ∀ c : F, c ≠ 0 →
      Fintype.card F + 1 ≤ 2 * (Finset.image (fun x : F => x ^ 2 * c) Finset.univ).card := by
    intro c hc
    let S := Finset.image (fun x : F => x ^ 2 * c) Finset.univ
    have hle : ∀ y ∈ S, (Finset.univ.filter (fun x : F => x ^ 2 * c = y)).card ≤ 2 := by
      intro y _
      by_cases hy : y = 0
      · subst hy
        have hsub : Finset.univ.filter (fun x : F => x ^ 2 * c = 0) ⊆ {0} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_eq_zero,
            sq_eq_zero_iff] at hx
          exact Finset.mem_singleton.mpr (hx.resolve_right hc)
        exact (Finset.card_le_card hsub).trans (by simp)
      · obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp (‹y ∈ S›)
        have hsub : Finset.univ.filter (fun x : F => x ^ 2 * c = y) ⊆ {x₀, -x₀} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hx2 : x ^ 2 = x₀ ^ 2 := mul_right_cancel₀ hc (hx.trans hx₀.symm)
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hsum : (Finset.univ : Finset F).card =
        ∑ y ∈ S, (Finset.univ.filter (fun x : F => x ^ 2 * c = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, S,
          Finset.mem_image, true_iff]
        exact ⟨x ^ 2 * c, ⟨x, rfl⟩, rfl⟩
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter] at hx₁ hx₂
        exact hne (hx₁.2.symm.trans hx₂.2)
    have hle_sum : Fintype.card F ≤ ∑ _y ∈ S, 2 := by
      rw [← Finset.card_univ, hsum]
      exact Finset.sum_le_sum hle
    simp only [Finset.sum_const, smul_eq_mul, mul_comm S.card 2] at hle_sum
    dsimp only [S] at hle_sum
    have hodd := odd_card_of_invertible_two F
    omega
  have hS1 : Fintype.card F + 1 ≤ 2 * (Finset.image f Finset.univ).card := hcard_sq a ha
  have hS2 : Fintype.card F + 1 ≤ 2 * (Finset.image (fun y : F => y ^ 2 * b) Finset.univ).card :=
    hcard_sq b hb
  have hS2' : (Finset.image g Finset.univ).card =
      (Finset.image (fun y : F => y ^ 2 * b) Finset.univ).card := by
    have : Finset.image g Finset.univ =
        (Finset.image (fun y : F => y ^ 2 * b) Finset.univ).image (fun z => t - z) := by
      ext z
      simp [g]
    rw [this, Finset.card_image_of_injective _ (fun x y h => sub_right_inj.mp h)]
  have hsum_gt : Fintype.card F <
      (Finset.image f Finset.univ).card + (Finset.image g Finset.univ).card := by
    rw [hS2']
    omega
  have hnotdisj : ¬ Disjoint (Finset.image f Finset.univ) (Finset.image g Finset.univ) := by
    intro hdisj
    have hcard_le : (Finset.image f Finset.univ ∪ Finset.image g Finset.univ).card ≤
        Fintype.card F := (Finset.card_le_univ _).trans (le_refl _)
    rw [Finset.card_union_of_disjoint hdisj] at hcard_le
    omega
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnotdisj
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz2
  refine ⟨x, y, ?_⟩
  dsimp only [f, g] at hy ⊢
  linear_combination -hy

private lemma exists_orth_basis {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    {n : ℕ} (hn : Module.finrank F V = n) :
    ∃ b : Module.Basis (Fin n) F V,
      (∀ i, Q (b i) ≠ 0) ∧ (∀ i j, i ≠ j → QuadraticMap.associated Q (b i) (b j) = 0) := by
  obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate' Q hQ
  let b1 : Module.Basis (Fin n) F V :=
    ((Pi.basisFun F (Fin (Module.finrank F V))).map e.toLinearEquiv.symm).reindex (finCongr hn)
  have hb1 : ∀ i, b1 i = e.symm (Pi.single ((finCongr hn).symm i) 1) := by
    intro i
    simp [b1, Module.Basis.map_apply, Module.Basis.reindex_apply, Pi.basisFun_apply]
  have hQ_single : ∀ j : Fin (Module.finrank F V),
      Q (e.symm (Pi.single j 1)) = (w j : F) := by
    intro j
    rw [e.symm.map_app]
    simp [QuadraticMap.weightedSumSquares_apply, Units.smul_def, Pi.single_apply]
  refine ⟨b1, ?_, ?_⟩
  · intro i
    rw [hb1, hQ_single]
    exact Units.ne_zero _
  · intro i j hij
    have hne : (finCongr hn).symm i ≠ (finCongr hn).symm j := by
      intro h
      exact hij ((finCongr hn).symm.injective h)
    rw [hb1 i, hb1 j]
    have hadd := two_mul_associated_add Q
      (e.symm (Pi.single ((finCongr hn).symm i) 1))
      (e.symm (Pi.single ((finCongr hn).symm j) 1))
    rw [← map_add, e.symm.map_app] at hadd
    have hsum : QuadraticMap.weightedSumSquares F w
        (Pi.single ((finCongr hn).symm i) 1 + Pi.single ((finCongr hn).symm j) 1) =
        (w ((finCongr hn).symm i) : F) + (w ((finCongr hn).symm j) : F) := by
      simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, Units.smul_def,
        smul_eq_mul, Pi.single_apply]
      trans (∑ k, ((if k = Fin.cast hn.symm i then (w k : F) else 0) +
          (if k = Fin.cast hn.symm j then (w k : F) else 0)))
      · refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : k = Fin.cast hn.symm i <;>
          by_cases hkj : k = Fin.cast hn.symm j <;>
          simp [hki, hkj, hij, hij.symm]
      · rw [Finset.sum_add_distrib]
        simp
    rw [hsum, hQ_single, hQ_single] at hadd
    have h2z : 2 * QuadraticMap.associated Q
        (e.symm (Pi.single ((finCongr hn).symm i) 1))
        (e.symm (Pi.single ((finCongr hn).symm j) 1)) = 0 := by
      linear_combination -hadd
    exact (mul_eq_zero.mp h2z).resolve_left (two_ne_zero_of_invertible F)

private lemma orth_basis_prod_sq {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {n : ℕ}
    (Q : QuadraticForm F V)
    (b₁ b₂ : Module.Basis (Fin n) F V)
    (hb₁ : ∀ i j, i ≠ j → QuadraticMap.associated Q (b₁ i) (b₁ j) = 0)
    (hb₂ : ∀ i j, i ≠ j → QuadraticMap.associated Q (b₂ i) (b₂ j) = 0) :
    ∃ c : Fˣ, ∏ i, Q (b₂ i) = (c : F) ^ 2 * ∏ i, Q (b₁ i) := by
  let B := QuadraticMap.associated (R := F) Q
  let P : Matrix (Fin n) (Fin n) F := b₁.toMatrix b₂
  let Qmat : Matrix (Fin n) (Fin n) F := b₂.toMatrix b₁
  have hPQ : P * Qmat = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hPdet : IsUnit P.det := by
    refine ⟨⟨P.det, Qmat.det, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    · have hQP : Qmat * P = 1 := by
        rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
      rw [← Matrix.det_mul, hQP, Matrix.det_one]
  let G₁ : Matrix (Fin n) (Fin n) F := Matrix.diagonal (fun i => Q (b₁ i))
  let G₂ : Matrix (Fin n) (Fin n) F := Matrix.diagonal (fun j => Q (b₂ j))
  have hG₁ : ∀ i l, B (b₁ i) (b₁ l) = G₁ i l := by
    intro i l
    by_cases h : i = l
    · subst h
      simp [G₁, B, QuadraticMap.associated_eq_self_apply]
    · simp [G₁, B, h, hb₁ i l h]
  have hG₂ : ∀ j k, B (b₂ j) (b₂ k) = G₂ j k := by
    intro j k
    by_cases h : j = k
    · subst h
      simp [G₂, B, QuadraticMap.associated_eq_self_apply]
    · simp [G₂, B, h, hb₂ j k h]
  have hmat : G₂ = Matrix.transpose P * G₁ * P := by
    ext j k
    rw [← hG₂ j k]
    have hbj : b₂ j = ∑ i, P i j • b₁ i := (b₁.sum_toMatrix_smul_self b₂ j).symm
    have hbk : b₂ k = ∑ l, P l k • b₁ l := (b₁.sum_toMatrix_smul_self b₂ k).symm
    rw [hbj, hbk]
    simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hG₁, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  obtain ⟨c, hc⟩ := hPdet
  refine ⟨c, ?_⟩
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_diagonal, ← hc] at hdet
  rw [hdet]
  ring

private def orthCompl2 {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) (s t : V) : Submodule F V where
  carrier := {v | QuadraticMap.associated Q s v = 0 ∧ QuadraticMap.associated Q t v = 0}
  add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := fun c {a} ha => ⟨by simp [ha.1], by simp [ha.2]⟩

private lemma subspace_orth_compl_split {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    (s t : V) (hs : Q s = 0) (ht : Q t = 0) (hst : QuadraticMap.associated Q s t = 1) :
    IsCompl (Submodule.span F {s, t}) (orthCompl2 Q s t) ∧
      Module.finrank F (Submodule.span F {s, t}) = 2 ∧
      (QuadraticMap.associated (R := F) (Q.comp (orthCompl2 Q s t).subtype)).SeparatingLeft := by
  let H : Submodule F V := Submodule.span F {s, t}
  let Hperp : Submodule F V := orthCompl2 Q s t
  have hts : QuadraticMap.associated Q t s = 1 :=
    (QuadraticMap.associated_isSymm (S := F) Q s t).symm.trans hst
  have hss : QuadraticMap.associated Q s s = 0 := by
    simpa [QuadraticMap.associated_eq_self_apply] using hs
  have htt : QuadraticMap.associated Q t t = 0 := by
    simpa [QuadraticMap.associated_eq_self_apply] using ht
  have hlin : LinearIndependent F ![s, t] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hs0 : QuadraticMap.associated Q s (∑ j : Fin 2, c j • ![s, t] j) = 0 := by
      rw [hc, map_zero]
    have ht0 : QuadraticMap.associated Q t (∑ j : Fin 2, c j • ![s, t] j) = 0 := by
      rw [hc, map_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
      map_smul, smul_eq_mul, hss, htt, hst, hts, mul_zero, add_zero, zero_add,
      mul_one] at hs0 ht0
    fin_cases i
    · exact ht0
    · exact hs0
  have hdimH : Module.finrank F H = 2 := by
    have hsp : H = Submodule.span F (Set.range ![s, t]) := by
      simp [H, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
    rw [hsp, finrank_span_eq_card hlin]
    simp
  have hcompl : IsCompl H Hperp := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Submodule.mem_inf] at hx
      rcases hx with ⟨hxH, hxP⟩
      rw [Submodule.mem_span_pair] at hxH
      obtain ⟨a, b, rfl⟩ := hxH
      have h1 : QuadraticMap.associated Q s (a • s + b • t) = 0 := hxP.1
      have h2 : QuadraticMap.associated Q t (a • s + b • t) = 0 := hxP.2
      simp only [map_add, map_smul, smul_eq_mul, hss, htt, hst, hts, mul_zero,
        add_zero, zero_add, mul_one] at h1 h2
      rw [h1, h2]
      simp
    · intro x _
      rw [Submodule.mem_sup]
      refine ⟨QuadraticMap.associated Q t x • s + QuadraticMap.associated Q s x • t, ?_,
        x - (QuadraticMap.associated Q t x • s + QuadraticMap.associated Q s x • t), ?_, ?_⟩
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · refine ⟨?_, ?_⟩
        · simp [hss, hst]
        · simp [hts, htt]
      · simp
  refine ⟨hcompl, hdimH, ?_⟩
  intro x hx
  ext1
  apply hQ
  intro y
  have hy : y ∈ H ⊔ Hperp := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hy
  obtain ⟨h, hh, p, hp, rfl⟩ := hy
  have hxh : QuadraticMap.associated Q (x : V) h = 0 := by
    rw [Submodule.mem_span_pair] at hh
    obtain ⟨a, b, rfl⟩ := hh
    have hx1 : QuadraticMap.associated Q s (x : V) = 0 := x.2.1
    have hx2 : QuadraticMap.associated Q t (x : V) = 0 := x.2.2
    have hx1' : QuadraticMap.associated Q (x : V) s = 0 :=
      (QuadraticMap.associated_isSymm (S := F) Q s (x : V)).symm.trans hx1
    have hx2' : QuadraticMap.associated Q (x : V) t = 0 :=
      (QuadraticMap.associated_isSymm (S := F) Q t (x : V)).symm.trans hx2
    simp [hx1', hx2']
  have hxp : QuadraticMap.associated Q (x : V) p = 0 := by
    have := hx ⟨p, hp⟩
    simpa [QuadraticMap.associated_comp] using this
  simp [hxh, hxp]

private lemma exists_hyperbolic_partner {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    (s : V) (hs0 : s ≠ 0) (hs : Q s = 0) :
    ∃ t : V, Q t = 0 ∧ QuadraticMap.associated Q s t = 1 := by
  have hne : ∃ w : V, QuadraticMap.associated Q s w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs0 (hQ s hall)
  obtain ⟨w, hw⟩ := hne
  let w' : V := (QuadraticMap.associated Q s w)⁻¹ • w
  have hw' : QuadraticMap.associated Q s w' = 1 := by
    simp [w', inv_mul_cancel₀ hw]
  let t : V := w' - (⅟(2 : F) * Q w') • s
  refine ⟨t, ?_, ?_⟩
  · have hadd := two_mul_associated_add Q w' (-(⅟(2 : F) * Q w') • s)
    have ht_eq : t = w' + (-(⅟(2 : F) * Q w')) • s := by
      simp [t, sub_eq_add_neg, neg_smul]
    have hs_smul : ∀ a : F, Q (a • s) = 0 := fun a => by
      rw [QuadraticMap.map_smul, hs, smul_zero]
    rw [ht_eq, hadd, hs_smul, add_zero]
    have hws : QuadraticMap.associated Q w' s = 1 :=
      (QuadraticMap.associated_isSymm (S := F) Q s w').symm.trans hw'
    rw [map_smul (QuadraticMap.associated Q w'), smul_eq_mul, neg_mul, hws, mul_one]
    have h2 : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
    calc Q w' + 2 * -(⅟(2 : F) * Q w')
        = Q w' - ((2 : F) * ⅟(2 : F)) * Q w' := by ring
      _ = 0 := by rw [h2, one_mul, sub_self]
  · have hss : QuadraticMap.associated Q s s = 0 := by
      simpa [QuadraticMap.associated_eq_self_apply] using hs
    simp [t, sub_eq_add_neg, hw', hss]

private lemma comb_basis_of_split {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (s t : V)
    (hs : Q s = 0) (ht : Q t = 0) (hst : QuadraticMap.associated Q s t = 1)
    {k : ℕ} (hdim : Module.finrank F V = 2 * (k + 1))
    (b' : Module.Basis (Fin (2 * k)) F (orthCompl2 Q s t))
    (hb'_orth : ∀ i j, i ≠ j →
      QuadraticMap.associated (Q.comp (orthCompl2 Q s t).subtype) (b' i) (b' j) = 0) :
    ∃ b : Module.Basis (Fin (2 * (k + 1))) F V,
      (∀ i j, i ≠ j → QuadraticMap.associated Q (b i) (b j) = 0) ∧
      ∏ i, Q (b i) = (-4 : F) * ∏ i, Q (b' i : V) := by
  let H : Submodule F V := Submodule.span F {s, t}
  let Hperp : Submodule F V := orthCompl2 Q s t
  have hts : QuadraticMap.associated Q t s = 1 :=
    (QuadraticMap.associated_isSymm (S := F) Q s t).symm.trans hst
  have hss : QuadraticMap.associated Q s s = 0 := by
    simpa [QuadraticMap.associated_eq_self_apply] using hs
  have htt : QuadraticMap.associated Q t t = 0 := by
    simpa [QuadraticMap.associated_eq_self_apply] using ht
  have hQst_plus : Q (s + t) = 2 := by
    rw [two_mul_associated_add, hs, ht, hst]
    ring
  have hQst_minus : Q (s - t) = -2 := by
    have h := two_mul_associated_add Q s (-t)
    rw [sub_eq_add_neg, h, hs, QuadraticMap.map_neg, ht, map_neg, hst]
    ring
  have hBst_pm : QuadraticMap.associated Q (s + t) (s - t) = 0 := by
    simp [sub_eq_add_neg, hss, htt, hst, hts]
  let e2 : Equiv (Fin (2 + 2 * k)) (Fin (2 * (k + 1))) := finCongr (by ring)
  let vfun : Fin (2 + 2 * k) → V := Fin.append ![s + t, s - t] (fun i => (b' i : V))
  have hvlin : LinearIndependent F vfun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsplit : (c (Fin.castAdd (2 * k) 0) • (s + t) + c (Fin.castAdd (2 * k) 1) • (s - t)) +
        ∑ j : Fin (2 * k), c (Fin.natAdd 2 j) • (b' j : V) = 0 := by
      have happ := Fin.sum_univ_add (fun x : Fin (2 + 2 * k) => c x • vfun x)
      rw [Fin.sum_univ_two] at happ
      simp only [vfun, Fin.append_left, Fin.append_right, Matrix.cons_val_zero,
        Matrix.cons_val_one] at happ
      rw [← happ, hc]
    set u := c (Fin.castAdd (2 * k) 0) • (s + t) + c (Fin.castAdd (2 * k) 1) • (s - t)
    set p := ∑ j : Fin (2 * k), c (Fin.natAdd 2 j) • (b' j : V)
    have hpP : p ∈ Hperp := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b' j).2
    have hup0 : u = -p := eq_neg_of_add_eq_zero_left hsplit
    have hBsu : QuadraticMap.associated Q s u = 0 := by
      rw [hup0, map_neg, hpP.1, neg_zero]
    have hBtu : QuadraticMap.associated Q t u = 0 := by
      rw [hup0, map_neg, hpP.2, neg_zero]
    have hu0 : u = 0 := by
      have hc01 : c (Fin.castAdd (2 * k) 0) + c (Fin.castAdd (2 * k) 1) = 0 ∧
          c (Fin.castAdd (2 * k) 0) - c (Fin.castAdd (2 * k) 1) = 0 := by
        have h1 : QuadraticMap.associated Q s u =
            c (Fin.castAdd (2 * k) 0) - c (Fin.castAdd (2 * k) 1) := by
          simp [u, sub_eq_add_neg, hss, hst]
        have h2 : QuadraticMap.associated Q t u =
            c (Fin.castAdd (2 * k) 0) + c (Fin.castAdd (2 * k) 1) := by
          simp [u, sub_eq_add_neg, htt, hts]
        exact ⟨h2.symm.trans hBtu, h1.symm.trans hBsu⟩
      have h2 := two_ne_zero_of_invertible F
      have hc0 : c (Fin.castAdd (2 * k) 0) = 0 := by
        have : 2 * c (Fin.castAdd (2 * k) 0) = 0 := by linear_combination hc01.1 + hc01.2
        exact (mul_eq_zero.mp this).resolve_left h2
      have hc1 : c (Fin.castAdd (2 * k) 1) = 0 := by linear_combination hc01.1 - hc0
      simp [u, hc0, hc1]
    have hp0 : p = 0 := by
      have : -p = 0 := hup0.symm.trans hu0
      exact neg_eq_zero.mp this
    have hp0' : ∑ j : Fin (2 * k), c (Fin.natAdd 2 j) • b' j = 0 := by
      ext1
      simpa [p] using hp0
    have hc_right : ∀ j : Fin (2 * k), c (Fin.natAdd 2 j) = 0 :=
      (Fintype.linearIndependent_iff.mp b'.linearIndependent) _ hp0'
    have hc_left : c (Fin.castAdd (2 * k) 0) = 0 ∧ c (Fin.castAdd (2 * k) 1) = 0 := by
      have h1 : QuadraticMap.associated Q (s + t) u = 0 := by rw [hu0, map_zero]
      have h2 : QuadraticMap.associated Q (s - t) u = 0 := by rw [hu0, map_zero]
      have h1' : QuadraticMap.associated Q (s + t) (s + t) = 2 :=
        (QuadraticMap.associated_eq_self_apply F Q (s + t)).trans hQst_plus
      have h2' : QuadraticMap.associated Q (s - t) (s - t) = -2 :=
        (QuadraticMap.associated_eq_self_apply F Q (s - t)).trans hQst_minus
      have hBst_mp : QuadraticMap.associated Q (s - t) (s + t) = 0 :=
        (QuadraticMap.associated_isSymm (S := F) Q (s + t) (s - t)).symm.trans hBst_pm
      have h1_eq : QuadraticMap.associated Q (s + t) u = 2 * c (Fin.castAdd (2 * k) 0) := by
        rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
          h1', hBst_pm, mul_zero, add_zero, mul_comm]
      have h2_eq : QuadraticMap.associated Q (s - t) u = -2 * c (Fin.castAdd (2 * k) 1) := by
        rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
          hBst_mp, h2', mul_zero, zero_add]
        ring
      have h2ne := two_ne_zero_of_invertible F
      exact ⟨(mul_eq_zero.mp (h1_eq.symm.trans h1)).resolve_left h2ne,
        (mul_eq_zero.mp (h2_eq.symm.trans h2)).resolve_left (neg_ne_zero.mpr h2ne)⟩
    refine Fin.addCases ?_ ?_ i
    · intro j
      fin_cases j
      · exact hc_left.1
      · exact hc_left.2
    · exact hc_right
  let b_raw : Module.Basis (Fin (2 + 2 * k)) F V :=
    basisOfLinearIndependentOfCardEqFinrank hvlin (by rw [Fintype.card_fin, hdim]; ring)
  let b : Module.Basis (Fin (2 * (k + 1))) F V := b_raw.reindex e2
  have hb_eq : ∀ i, b i = vfun (e2.symm i) := fun i => by
    simp [b, b_raw, Module.Basis.reindex_apply]
  have hv_orth : ∀ a c : Fin (2 + 2 * k), a ≠ c →
      QuadraticMap.associated Q (vfun a) (vfun c) = 0 := by
    have horth_Hp : ∀ (x : V) (hx : x ∈ Hperp),
        QuadraticMap.associated Q (s + t) x = 0 ∧
        QuadraticMap.associated Q (s - t) x = 0 := by
      intro x hx
      simp only [LinearMap.map_add, LinearMap.add_apply, LinearMap.map_sub, LinearMap.sub_apply,
        hx.1, hx.2, add_zero, sub_zero, true_and]
    refine Fin.addCases (fun a₁ => Fin.addCases ?_ ?_) (fun a₂ => Fin.addCases ?_ ?_)
    · intro c₁ hne
      fin_cases a₁ <;> fin_cases c₁
      · exact (hne rfl).elim
      · simpa [vfun, Fin.append_left] using hBst_pm
      · simpa [vfun, Fin.append_left] using
          (QuadraticMap.associated_isSymm (S := F) Q (s + t) (s - t)).symm.trans hBst_pm
      · exact (hne rfl).elim
    · intro c₂ _
      fin_cases a₁
      · simpa [vfun, Fin.append_left, Fin.append_right] using
          (horth_Hp _ (b' c₂).2).1
      · simpa [vfun, Fin.append_left, Fin.append_right] using
          (horth_Hp _ (b' c₂).2).2
    · intro c₁ _
      have := horth_Hp _ (b' a₂).2
      fin_cases c₁
      · simpa [vfun, Fin.append_left, Fin.append_right] using
          (QuadraticMap.associated_isSymm (S := F) Q (s + t) (b' a₂ : V)).symm.trans this.1
      · simpa [vfun, Fin.append_left, Fin.append_right] using
          (QuadraticMap.associated_isSymm (S := F) Q (s - t) (b' a₂ : V)).symm.trans this.2
    · intro c₂ hne
      have hne' : a₂ ≠ c₂ := fun h => hne (congrArg (Fin.natAdd 2) h)
      simpa [vfun, Fin.append_right, QuadraticMap.associated_comp] using hb'_orth a₂ c₂ hne'
  refine ⟨b, ?_, ?_⟩
  · intro i j hij
    rw [hb_eq i, hb_eq j]
    exact hv_orth _ _ (fun h => hij (e2.symm.injective h))
  · calc ∏ i, Q (b i)
        = ∏ i, Q (vfun (e2.symm i)) := Finset.prod_congr rfl fun i _ => congrArg Q (hb_eq i)
      _ = ∏ j : Fin (2 + 2 * k), Q (vfun j) :=
          Fintype.prod_equiv e2.symm _ (fun j => Q (vfun j)) (fun _ => rfl)
      _ = (∏ j : Fin 2, Q (vfun (Fin.castAdd (2 * k) j))) *
          (∏ j : Fin (2 * k), Q (vfun (Fin.natAdd 2 j))) := Fin.prod_univ_add _
      _ = (Q (s + t) * Q (s - t)) * ∏ i, Q (b' i : V) := by
          simp [vfun, Fin.append_left, Fin.append_right, Fin.prod_univ_two]
      _ = (-4 : F) * ∏ i, Q (b' i : V) := by
          rw [hQst_plus, hQst_minus]
          ring

private lemma exists_isotropic_of_ge_three {F V : Type*} [Field F] [Fintype F]
    [Invertible (2 : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    {n : ℕ} (hn : Module.finrank F V = n) (h3 : 3 ≤ n) :
    ∃ s : V, s ≠ 0 ∧ Q s = 0 := by
  obtain ⟨b, hbnz, hborth⟩ := exists_orth_basis Q hQ hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  obtain ⟨x, y, hxy⟩ := exists_repr_two (hbnz i0) (hbnz i1) (-Q (b i2))
  refine ⟨x • b i0 + y • b i1 + b i2, ?_, ?_⟩
  · intro hs0
    have hcoeff := congrArg (fun v => b.repr v i2) hs0
    simp [b.repr_self, h02.symm, h12.symm] at hcoeff
  · have hadd1 := two_mul_associated_add Q (x • b i0 + y • b i1) (b i2)
    have hadd2 := two_mul_associated_add Q (x • b i0) (y • b i1)
    rw [hadd1, hadd2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      QuadraticMap.map_smul, hborth i0 i1 h01, hborth i0 i2 h02, hborth i1 i2 h12,
      mul_zero, add_zero]
    linear_combination hxy

private lemma exists_isotropic_subspace_of_disc {F : Type*} [Field F] [Fintype F]
    [Invertible (2 : F)] :
    ∀ (m : ℕ), 1 ≤ m → ∀ (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = 2 * m →
      ∀ (Q : QuadraticForm F V), (QuadraticMap.associated (R := F) Q).SeparatingLeft →
      ∀ (b : Module.Basis (Fin (2 * m)) F V),
      (∀ i, Q (b i) ≠ 0) →
      (∀ i j, i ≠ j → QuadraticMap.associated Q (b i) (b j) = 0) →
      IsSquare ((-1 : F) ^ m * ∏ i, Q (b i)) →
      ∃ S : Submodule F V, Module.finrank F S = m ∧ ∀ v ∈ S, Q v = 0 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ V _ _ _ hdim Q hQ b hbnz hborth hdisc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hdisc' : IsSquare (- (Q (b 0) * Q (b 1))) := by
        simpa [Fin.prod_univ_two, mul_assoc] using hdisc
      obtain ⟨c, hc⟩ := hdisc'
      let s : V := c • b 0 + Q (b 0) • b 1
      have hs0 : s ≠ 0 := by
        intro h
        have hc1 := congrArg (fun v => b.repr v 1) h
        simp [s, b.repr_self] at hc1
        exact hbnz 0 hc1
      have hsQ : Q s = 0 := by
        rw [two_mul_associated_add]
        simp [QuadraticMap.map_smul, hborth 0 1 (by simp)]
        have hc2 : c * c = -(Q (b 0) * Q (b 1)) := hc.symm
        linear_combination Q (b 0) * hc2
      refine ⟨Submodule.span F {s}, finrank_span_singleton hs0, ?_⟩
      intro v hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨a, rfl⟩ := hv
      simp [QuadraticMap.map_smul, hsQ]
    · have h3 : 3 ≤ 2 * (k + 1) := by omega
      obtain ⟨s, hs0, hsQ⟩ := exists_isotropic_of_ge_three Q hQ hdim h3
      obtain ⟨t, htQ, hst⟩ := exists_hyperbolic_partner Q hQ s hs0 hsQ
      have ⟨hcompl, hdimH, hQp⟩ := subspace_orth_compl_split Q hQ s t hsQ htQ hst
      set H : Submodule F V := Submodule.span F {s, t}
      set Hperp : Submodule F V := orthCompl2 Q s t
      have hdim_sum := Submodule.finrank_add_eq_of_isCompl hcompl
      have hdim_p : Module.finrank F Hperp = 2 * k := by omega
      obtain ⟨b', hb'nz, hb'orth⟩ := exists_orth_basis (Q.comp Hperp.subtype) hQp hdim_p
      obtain ⟨b_comb, hbc_orth, hbc_prod⟩ :=
        comb_basis_of_split Q s t hsQ htQ hst hdim b' hb'orth
      obtain ⟨d, hd⟩ := orth_basis_prod_sq Q b b_comb hborth hbc_orth
      have hdisc_p : IsSquare ((-1 : F) ^ k * ∏ i, Q (b' i : V)) := by
        obtain ⟨u, hu⟩ := hdisc
        have h2ne := two_ne_zero_of_invertible F
        have hdne : (d : F) ≠ 0 := Units.ne_zero _
        have hcalc : (2 : F) ^ 2 * ((-1 : F) ^ k * ∏ i, Q (b' i : V)) =
            (d : F) ^ 2 * (u * u) := by
          calc (2 : F) ^ 2 * ((-1 : F) ^ k * ∏ i, Q (b' i : V))
              = (-1 : F) ^ (k + 1) * ((-4 : F) * ∏ i, Q (b' i : V)) := by
                rw [pow_succ]; ring
            _ = (-1 : F) ^ (k + 1) * ∏ i, Q (b_comb i) := by rw [← hbc_prod]
            _ = (-1 : F) ^ (k + 1) * ((d : F) ^ 2 * ∏ i, Q (b i)) := by rw [hd]
            _ = (d : F) ^ 2 * ((-1 : F) ^ (k + 1) * ∏ i, Q (b i)) := by ring
            _ = (d : F) ^ 2 * (u * u) := by rw [← hu]
        refine ⟨(d : F) * u * ⅟(2 : F), ?_⟩
        have h2inv : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
        have hsq : ((d : F) * u * ⅟(2 : F)) * ((d : F) * u * ⅟(2 : F)) =
            ⅟(2 : F) ^ 2 * ((d : F) ^ 2 * (u * u)) := by ring
        rw [hsq, ← hcalc]
        exact (calc ⅟(2 : F) ^ 2 * ((2 : F) ^ 2 * ((-1 : F) ^ k * ∏ i, Q (b' i : V)))
            = ((2 : F) * ⅟(2 : F)) ^ 2 * ((-1 : F) ^ k * ∏ i, Q (b' i : V)) := by ring
          _ = (-1 : F) ^ k * ∏ i, Q (b' i : V) := by rw [h2inv, one_pow, one_mul]).symm
      obtain ⟨S', hS'dim, hS'Q⟩ :=
        ih hk Hperp hdim_p (Q.comp Hperp.subtype) hQp b' hb'nz hb'orth hdisc_p
      let S1 : Submodule F V := Submodule.span F {s}
      let S2 : Submodule F V := S'.map Hperp.subtype
      have hS1_H : S1 ≤ H := by
        rw [Submodule.span_le]
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        subst hx
        exact Submodule.subset_span (by simp)
      have hS2_Hp : S2 ≤ Hperp := by
        intro x hx
        rw [Submodule.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.2
      have hdisj : Disjoint S1 S2 := hcompl.disjoint.mono hS1_H hS2_Hp
      refine ⟨S1 ⊔ S2, ?_, ?_⟩
      · have hmod := Submodule.finrank_sup_add_finrank_inf_eq S1 S2
        rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
        have hdimS1 : Module.finrank F S1 = 1 := finrank_span_singleton hs0
        have hdimS2 : Module.finrank F S2 = k := by
          rw [Submodule.finrank_map_subtype_eq]
          exact hS'dim
        omega
      · intro v hv
        rw [Submodule.mem_sup] at hv
        obtain ⟨v1, hv1, v2, hv2, rfl⟩ := hv
        rw [Submodule.mem_span_singleton] at hv1
        obtain ⟨a, rfl⟩ := hv1
        rw [Submodule.mem_map] at hv2
        obtain ⟨y, hy, rfl⟩ := hv2
        rw [two_mul_associated_add, QuadraticMap.map_smul, hsQ, smul_zero, zero_add]
        have hyQ : Q (y : V) = 0 := hS'Q y hy
        have hsy : QuadraticMap.associated Q s (y : V) = 0 := y.2.1
        simp [hyQ, hsy]

private lemma disc_of_isotropic_subspace {F : Type*} [Field F] [Invertible (2 : F)] :
    ∀ (m : ℕ) (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = 2 * m →
      ∀ (Q : QuadraticForm F V), (QuadraticMap.associated (R := F) Q).SeparatingLeft →
      ∀ (S : Submodule F V), Module.finrank F S = m → (∀ v ∈ S, Q v = 0) →
      ∀ (b : Module.Basis (Fin (2 * m)) F V),
      (∀ i j, i ≠ j → QuadraticMap.associated Q (b i) (b j) = 0) →
      IsSquare ((-1 : F) ^ m * ∏ i, Q (b i)) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ hdim Q hQ S hSdim hSQ b hborth
    have h20 : (∏ i : Fin (2 * 0), Q (b i)) = 1 := Fin.prod_univ_zero _
    rw [pow_zero, one_mul, h20]
    exact ⟨1, (one_mul 1).symm⟩
  | succ k ih =>
    intro V _ _ _ hdim Q hQ S hSdim hSQ b hborth
    have hSpos : 0 < Module.finrank F S := by omega
    have : Nontrivial S := Module.finrank_pos_iff.mp hSpos
    obtain ⟨⟨s, hsS⟩, hs0'⟩ := exists_ne (0 : S)
    have hs0 : s ≠ 0 := fun h => hs0' (Subtype.ext h)
    have hsQ : Q s = 0 := hSQ s hsS
    obtain ⟨t, htQ, hst⟩ := exists_hyperbolic_partner Q hQ s hs0 hsQ
    have ⟨hcompl, hdimH, hQp⟩ := subspace_orth_compl_split Q hQ s t hsQ htQ hst
    set H : Submodule F V := Submodule.span F {s, t}
    set Hperp : Submodule F V := orthCompl2 Q s t
    have hdim_sum := Submodule.finrank_add_eq_of_isCompl hcompl
    have hdim_p : Module.finrank F Hperp = 2 * k := by omega
    let φ : S →ₗ[F] F :=
      { toFun := fun v => QuadraticMap.associated Q t (v : V)
        map_add' := fun u v => by simp
        map_smul' := fun c u => by simp }
    have hφ_surj : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨c • ⟨s, hsS⟩, ?_⟩
      simp [φ, (QuadraticMap.associated_isSymm (S := F) Q s t).symm.trans hst]
    have hker_dim : Module.finrank F (LinearMap.ker φ) = k := by
      have hrank := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ_surj, finrank_top, Module.finrank_self, hSdim] at hrank
      omega
    let S' : Submodule F Hperp := (S ⊓ Hperp).comap Hperp.subtype
    have hS_orth_s : ∀ v ∈ S, QuadraticMap.associated Q s v = 0 := by
      intro v hv
      have hadd := two_mul_associated_add Q s v
      rw [hSQ (s + v) (S.add_mem hsS hv), hsQ, hSQ v hv, zero_add, zero_add] at hadd
      exact (mul_eq_zero.mp hadd.symm).resolve_left (two_ne_zero_of_invertible F)
    have hS'dim : Module.finrank F S' = k := by
      let e_ker : LinearMap.ker φ ≃ₗ[F] S' :=
        { toFun := fun ⟨v, hv⟩ => ⟨⟨(v : V), hS_orth_s v v.2, hv⟩, ⟨v.2, hS_orth_s v v.2, hv⟩⟩
          invFun := fun ⟨u, hu⟩ => ⟨⟨(u : V), hu.1⟩, hu.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [← e_ker.finrank_eq, hker_dim]
    have hS'Q : ∀ v ∈ S', Q.comp Hperp.subtype v = 0 := by
      intro v hv
      exact hSQ (v : V) hv.1
    obtain ⟨b', _, hb'orth⟩ := exists_orth_basis (Q.comp Hperp.subtype) hQp hdim_p
    have hIH := ih Hperp hdim_p (Q.comp Hperp.subtype) hQp S' hS'dim hS'Q b' hb'orth
    obtain ⟨b_comb, hbc_orth, hbc_prod⟩ :=
      comb_basis_of_split Q s t hsQ htQ hst hdim b' hb'orth
    obtain ⟨d, hd⟩ := orth_basis_prod_sq Q b_comb b hbc_orth hborth
    obtain ⟨u, hu⟩ := hIH
    have hu' : (-1 : F) ^ k * ∏ i, Q (b' i : V) = u * u := by
      simpa [QuadraticMap.comp_apply] using hu
    refine ⟨2 * (d : F) * u, ?_⟩
    exact (calc (2 * (d : F) * u) * (2 * (d : F) * u)
        = (d : F) ^ 2 * ((4 : F) * (u * u)) := by ring
      _ = (d : F) ^ 2 * ((4 : F) * ((-1 : F) ^ k * ∏ i, Q (b' i : V))) := by rw [← hu']
      _ = (-1 : F) ^ (k + 1) * ((d : F) ^ 2 * ((-4 : F) * ∏ i, Q (b' i : V))) := by
          rw [pow_succ]; ring
      _ = (-1 : F) ^ (k + 1) * ((d : F) ^ 2 * ∏ i, Q (b_comb i)) := by rw [← hbc_prod]
      _ = (-1 : F) ^ (k + 1) * ∏ i, Q (b i) := by rw [← hd]).symm

private lemma basis_swap_pair_orth {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {n : ℕ}
    (Q : QuadraticForm F V) (b : Module.Basis (Fin n) F V)
    (hbnz : ∀ i, Q (b i) ≠ 0)
    (hborth : ∀ i j, i ≠ j → QuadraticMap.associated Q (b i) (b j) = 0)
    (i₀ i₁ : Fin n) (hi : i₀ ≠ i₁) (x y : F)
    (hxy : x ^ 2 * Q (b i₀) + y ^ 2 * Q (b i₁) = 1) :
    let u : V := x • b i₀ + y • b i₁
    let v : V := (y * Q (b i₁)) • b i₀ - (x * Q (b i₀)) • b i₁
    let f : Fin n → V := fun k => if k = i₀ then u else if k = i₁ then v else b k
    ∃ b' : Module.Basis (Fin n) F V,
      (∀ k, b' k = f k) ∧
      (∀ k, Q (b' k) ≠ 0) ∧
      (∀ j k, j ≠ k → QuadraticMap.associated Q (b' j) (b' k) = 0) ∧
      Q (b' i₀) = 1 ∧
      Q (b' i₁) = Q (b i₀) * Q (b i₁) ∧
      (∀ k, k ≠ i₀ → k ≠ i₁ → b' k = b k) ∧
      ∏ k, Q (b' k) = ∏ k, Q (b k) := by
  intro u v f
  have hQ01 : QuadraticMap.associated Q (b i₀) (b i₁) = 0 := hborth i₀ i₁ hi
  have hQu : Q u = 1 := by
    rw [two_mul_associated_add]
    simp only [QuadraticMap.map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, hQ01,
      mul_zero, add_zero]
    simpa [sq] using hxy
  have hQv : Q v = Q (b i₀) * Q (b i₁) := by
    have hv_eq : v = (y * Q (b i₁)) • b i₀ + (-(x * Q (b i₀))) • b i₁ := by
      simp [v, sub_eq_add_neg, neg_smul]
    rw [hv_eq, two_mul_associated_add]
    simp [QuadraticMap.map_smul, hQ01]
    linear_combination Q (b i₀) * Q (b i₁) * hxy
  have hBuv : QuadraticMap.associated Q u v = 0 := by
    simp only [u, v, sub_eq_add_neg, map_add, map_neg, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hQ01,
      (QuadraticMap.associated_isSymm (S := F) Q (b i₀) (b i₁)).symm.trans hQ01,
      QuadraticMap.associated_eq_self_apply]
    ring
  have hlin : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    let c' : Fin n → F := fun j =>
      if j = i₀ then c i₀ * x + c i₁ * y * Q (b i₁)
      else if j = i₁ then c i₀ * y - c i₁ * x * Q (b i₀)
      else c j
    have hsum_eq : ∑ j : Fin n, c' j • b j = ∑ j : Fin n, c j • f j := by
      have hf_diff : ∑ j : Fin n, (c' j • b j - c j • f j) =
          (c' i₀ • b i₀ - c i₀ • u) + (c' i₁ • b i₁ - c i₁ • v) := by
        have hterm : ∀ j : Fin n, c' j • b j - c j • f j =
            (if j = i₀ then c' i₀ • b i₀ - c i₀ • u else 0) +
            (if j = i₁ then c' i₁ • b i₁ - c i₁ • v else 0) := by
          intro j
          by_cases hj0 : j = i₀ <;> by_cases hj1 : j = i₁
          · exfalso; exact hi (hj0.symm.trans hj1)
          · subst hj0; simp [f, hi]
          · subst hj1; simp [f, hi.symm]
          · simp [c', f, hj0, hj1]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      have hzero : (c' i₀ • b i₀ - c i₀ • u) + (c' i₁ • b i₁ - c i₁ • v) = 0 := by
        simp only [c', ↓reduceIte, hi.symm, u, v]
        module
      exact sub_eq_zero.mp (by rw [← Finset.sum_sub_distrib, hf_diff, hzero])
    have hcoeff : ∀ j : Fin n, c' j = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) c' (hsum_eq.trans hc)
    have h0eq : c i₀ * x + c i₁ * y * Q (b i₁) = 0 := by simpa [c'] using hcoeff i₀
    have h1eq : c i₀ * y - c i₁ * x * Q (b i₀) = 0 := by simpa [c', hi.symm] using hcoeff i₁
    have hci0 : c i₀ = 0 := by
      linear_combination (x * Q (b i₀)) * h0eq + (y * Q (b i₁)) * h1eq - c i₀ * hxy
    have hci1 : c i₁ = 0 := by
      have hmul : c i₁ * (x ^ 2 * Q (b i₀) + y ^ 2 * Q (b i₁)) = 0 := by
        linear_combination y * h0eq - x * h1eq
      rw [hxy, mul_one] at hmul
      exact hmul
    by_cases hk0 : k = i₀
    · subst hk0; exact hci0
    · by_cases hk1 : k = i₁
      · subst hk1; exact hci1
      · simpa [c', hk0, hk1] using hcoeff k
  have hcard : Fintype.card (Fin n) = Module.finrank F V :=
    (Module.finrank_eq_card_basis b).symm
  let _ : Nonempty (Fin n) := ⟨i₀⟩
  let b' : Module.Basis (Fin n) F V := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hbf : ∀ k, b' k = f k := fun k => by
    simp [b']
  have hB_other : ∀ k, k ≠ i₀ → k ≠ i₁ →
      QuadraticMap.associated Q u (b k) = 0 ∧ QuadraticMap.associated Q v (b k) = 0 := by
    intro k hk0 hk1
    simp [u, v, sub_eq_add_neg, hborth i₀ k hk0.symm, hborth i₁ k hk1.symm]
  have hprod : ∏ k, Q (b' k) = ∏ k, Q (b k) := by
    have hi1_mem : i₁ ∈ (Finset.univ : Finset (Fin n)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
    have hp1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun k => Q (b' k))
      (Finset.mem_univ i₀)
    have hp2 := Finset.mul_prod_erase _ (fun k => Q (b' k)) hi1_mem
    have hq1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun k => Q (b k))
      (Finset.mem_univ i₀)
    have hq2 := Finset.mul_prod_erase _ (fun k => Q (b k)) hi1_mem
    rw [← hp1, ← hp2, ← hq1, ← hq2, hbf i₀, hbf i₁]
    simp only [f, ↓reduceIte, hi.symm]
    rw [hQu, hQv]
    have hrest : (∏ k ∈ (Finset.univ.erase i₀).erase i₁, Q (b' k)) =
        ∏ k ∈ (Finset.univ.erase i₀).erase i₁, Q (b k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      rw [hbf k]
      simp [f, hk.1, hk.2.1]
    rw [hrest]
    ring
  refine ⟨b', hbf, ?_, ?_, ?_, ?_, ?_, hprod⟩
  · intro k
    rw [hbf k]
    dsimp only [f]
    split_ifs with hk0 hk1
    · rw [hQu]; exact one_ne_zero
    · rw [hQv]; exact mul_ne_zero (hbnz i₀) (hbnz i₁)
    · exact hbnz k
  · intro j k hjk
    rw [hbf j, hbf k]
    dsimp only [f]
    by_cases hj0 : j = i₀
    · rw [if_pos hj0]
      by_cases hk0 : k = i₀
      · exact (hjk (hj0.trans hk0.symm)).elim
      · rw [if_neg hk0]
        by_cases hk1 : k = i₁
        · rw [if_pos hk1]; exact hBuv
        · rw [if_neg hk1]; exact (hB_other k hk0 hk1).1
    · rw [if_neg hj0]
      by_cases hj1 : j = i₁
      · rw [if_pos hj1]
        by_cases hk0 : k = i₀
        · rw [if_pos hk0]
          exact (QuadraticMap.associated_isSymm (S := F) Q u v).symm.trans hBuv
        · rw [if_neg hk0]
          by_cases hk1 : k = i₁
          · exact (hjk (hj1.trans hk1.symm)).elim
          · rw [if_neg hk1]; exact (hB_other k hk0 hk1).2
      · rw [if_neg hj1]
        by_cases hk0 : k = i₀
        · rw [if_pos hk0]
          exact (QuadraticMap.associated_isSymm (S := F) Q u (b j)).symm.trans (hB_other j hj0 hj1).1
        · rw [if_neg hk0]
          by_cases hk1 : k = i₁
          · rw [if_pos hk1]
            exact (QuadraticMap.associated_isSymm (S := F) Q v (b j)).symm.trans (hB_other j hj0 hj1).2
          · rw [if_neg hk1]; exact hborth j k hjk
  · rw [hbf i₀]; simp [f, hQu]
  · rw [hbf i₁]; simp [f, hi.symm, hQv]
  · intro k hk0 hk1; rw [hbf k]; simp [f, hk0, hk1]

private lemma exists_orthonormal_basis {F V : Type*} [Field F] [Fintype F]
    [Invertible (2 : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    {n : ℕ} (hn : Module.finrank F V = n) (hn_pos : 1 ≤ n)
    (hdisc : ∀ b : Module.Basis (Fin n) F V,
      (∀ i j, i ≠ j → QuadraticMap.associated Q (b i) (b j) = 0) →
      IsSquare (∏ i, Q (b i))) :
    ∃ e : Module.Basis (Fin n) F V,
      (∀ i, Q (e i) = 1) ∧ (∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) := by
  have hstep : ∀ k : ℕ, k < n →
      ∃ b : Module.Basis (Fin n) F V,
        (∀ i, Q (b i) ≠ 0) ∧
        (∀ i j, i ≠ j → QuadraticMap.associated Q (b i) (b j) = 0) ∧
        (∀ i : Fin n, (i : ℕ) < k → Q (b i) = 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨b, hbnz, hborth⟩ := exists_orth_basis Q hQ hn
      exact ⟨b, hbnz, hborth, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      intro hm1
      obtain ⟨b, hbnz, hborth, hpref⟩ := ih (Nat.lt_of_succ_lt hm1)
      let i0 : Fin n := ⟨m, Nat.lt_of_succ_lt hm1⟩
      let i1 : Fin n := ⟨m + 1, hm1⟩
      have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      obtain ⟨x, y, hxy⟩ := exists_repr_two (hbnz i0) (hbnz i1) 1
      obtain ⟨b', _, hb'nz, hb'orth, hb'0, _, hb'other, _⟩ :=
        basis_swap_pair_orth Q b hbnz hborth i0 i1 hi x y hxy
      refine ⟨b', hb'nz, hb'orth, ?_⟩
      intro i hi_lt
      by_cases him : (i : ℕ) = m
      · have hii0 : i = i0 := Fin.ext him
        rw [hii0, hb'0]
      · have hi_lt_m : (i : ℕ) < m := by omega
        have hii0 : i ≠ i0 := fun h => him (congrArg Fin.val h)
        have hii1 : i ≠ i1 := fun h => by
          have := congrArg Fin.val h
          dsimp [i1] at this
          omega
        rw [hb'other i hii0 hii1]
        exact hpref i hi_lt_m
  obtain ⟨b, hbnz, hborth, hpref⟩ := hstep (n - 1) (by omega)
  have hsq : IsSquare (∏ i, Q (b i)) := hdisc b hborth
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hprod_eq : ∏ i, Q (b i) = Q (b ilast) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => Q (b i)) (Finset.mem_univ ilast)]
    have hrest : ∏ i ∈ Finset.univ.erase ilast, Q (b i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ ilast := (Finset.mem_erase.mp hi).1
      have hlt : (i : ℕ) < n - 1 := by
        have := i.isLt
        have : (i : ℕ) ≠ n - 1 := fun h => hne (Fin.ext h)
        omega
      exact hpref i hlt
    rw [hrest, mul_one]
  rw [hprod_eq] at hsq
  obtain ⟨c, hc⟩ := hsq
  have hcne : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc
    exact hbnz ilast hc
  let e : Module.Basis (Fin n) F V :=
    b.unitsSMul (fun i => if i = ilast then Units.mk0 c⁻¹ (inv_ne_zero hcne) else 1)
  refine ⟨e, ?_, ?_⟩
  · intro i
    by_cases hi : i = ilast
    · subst hi
      simp only [e, Module.Basis.unitsSMul_apply, ↓reduceIte, Units.smul_def, Units.val_mk0]
      rw [QuadraticMap.map_smul, smul_eq_mul, hc]
      field_simp
    · simp only [e, Module.Basis.unitsSMul_apply, if_neg hi, one_smul]
      have hlt : (i : ℕ) < n - 1 := by
        have := i.isLt
        have : (i : ℕ) ≠ n - 1 := fun h => hi (Fin.ext h)
        omega
      exact hpref i hlt
  · intro i j hij
    simp only [e, Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hborth i j hij, mul_zero]

end QuadraticForms

section CliffordAlgebraTools

private lemma algebraMap_injective_clifford {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) :
    Function.Injective (algebraMap F (CliffordAlgebra Q)) :=
  RingHom.injective (algebraMap F (CliffordAlgebra Q))

private lemma ι_injective_of_invertible_two {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) :
    Function.Injective (CliffordAlgebra.ι Q) := by
  intro x y h
  have := congrArg (CliffordAlgebra.equivExterior Q) h
  simpa using this

private lemma star_mem_even {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.even Q) : star x ∈ CliffordAlgebra.even Q := by
  suffices h : ∀ y ∈ CliffordAlgebra.evenOdd Q 0, star y ∈ CliffordAlgebra.even Q from
    h x ((CliffordAlgebra.even_toSubmodule Q) ▸ hx)
  intro y hy0
  induction y, hy0 using CliffordAlgebra.even_induction with
  | algebraMap r =>
    simp only [star_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ iha ihb =>
    simp only [star_add]
    exact Subalgebra.add_mem _ iha ihb
  | ι_mul_ι_mul m₁ m₂ a _ iha =>
    simp only [star_mul, star_ι, neg_mul, mul_neg, neg_neg, mul_assoc]
    have h12 : ι Q m₂ * ι Q m₁ ∈ CliffordAlgebra.even Q := by
      change ι Q m₂ * ι Q m₁ ∈ (CliffordAlgebra.even Q).toSubmodule
      rw [CliffordAlgebra.even_toSubmodule]
      exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q m₂ m₁
    exact Subalgebra.mul_mem _ iha h12

private lemma commutator_even_eq_two_smul_contractLeft {F V : Type*} [Field F]
    [Invertible (2 : F)] [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    (v : V) {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.even Q) :
    ι Q v * x - x * ι Q v =
      (2 : F) • CliffordAlgebra.contractLeft (QuadraticMap.associated Q v) x := by
  suffices h : ∀ y ∈ CliffordAlgebra.evenOdd Q 0,
      ι Q v * y - y * ι Q v =
        (2 : F) • CliffordAlgebra.contractLeft (QuadraticMap.associated Q v) y from
    h x ((CliffordAlgebra.even_toSubmodule Q) ▸ hx)
  intro y hy0
  induction y, hy0 using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [Algebra.commutes, sub_self, CliffordAlgebra.contractLeft_algebraMap, smul_zero]
  | add a b _ _ iha ihb =>
    simp only [mul_add, add_mul, map_add, smul_add]
    calc ι Q v * a + ι Q v * b - (a * ι Q v + b * ι Q v)
        = (ι Q v * a - a * ι Q v) + (ι Q v * b - b * ι Q v) := by abel
      _ = _ := by rw [iha, ihb]
  | ι_mul_ι_mul m₁ m₂ x _ ihx =>
    have hswap : ∀ a b : V, ι Q a * ι Q b =
        (2 * QuadraticMap.associated Q a b) • (1 : CliffordAlgebra Q) - ι Q b * ι Q a := by
      intro a b
      have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) a b
      rw [polar_eq_two_mul_associated, Algebra.algebraMap_eq_smul_one] at h
      exact eq_sub_of_add_eq h
    have hcomm12 : ι Q v * (ι Q m₁ * ι Q m₂) - (ι Q m₁ * ι Q m₂) * ι Q v =
        (2 : F) • (QuadraticMap.associated Q v m₁ • ι Q m₂ -
          QuadraticMap.associated Q v m₂ • ι Q m₁) := by
      have h1 : ι Q v * (ι Q m₁ * ι Q m₂) =
          (2 * QuadraticMap.associated Q v m₁) • ι Q m₂ -
          (2 * QuadraticMap.associated Q v m₂) • ι Q m₁ +
          ι Q m₁ * ι Q m₂ * ι Q v := by
        calc ι Q v * (ι Q m₁ * ι Q m₂)
            = (ι Q v * ι Q m₁) * ι Q m₂ := (mul_assoc _ _ _).symm
          _ = ((2 * QuadraticMap.associated Q v m₁) • (1 : CliffordAlgebra Q) -
                ι Q m₁ * ι Q v) * ι Q m₂ := by rw [hswap v m₁]
          _ = (2 * QuadraticMap.associated Q v m₁) • ι Q m₂ - ι Q m₁ * (ι Q v * ι Q m₂) := by
                simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc]
          _ = (2 * QuadraticMap.associated Q v m₁) • ι Q m₂ -
                ι Q m₁ * ((2 * QuadraticMap.associated Q v m₂) • (1 : CliffordAlgebra Q) -
                  ι Q m₂ * ι Q v) := by rw [hswap v m₂]
          _ = (2 * QuadraticMap.associated Q v m₁) • ι Q m₂ -
                (2 * QuadraticMap.associated Q v m₂) • ι Q m₁ +
                ι Q m₁ * ι Q m₂ * ι Q v := by
                simp only [mul_sub, mul_smul_comm, mul_one, mul_assoc]
                abel
      rw [h1, add_sub_cancel_right, smul_sub, ← mul_smul, ← mul_smul]
    have hcl : CliffordAlgebra.contractLeft (QuadraticMap.associated Q v)
        (ι Q m₁ * ι Q m₂ * x) =
        (QuadraticMap.associated Q v m₁ • ι Q m₂ -
          QuadraticMap.associated Q v m₂ • ι Q m₁) * x +
        ι Q m₁ * ι Q m₂ *
          CliffordAlgebra.contractLeft (QuadraticMap.associated Q v) x := by
      rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
          CliffordAlgebra.contractLeft_ι_mul]
      simp only [mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc, mul_assoc]
      abel
    calc ι Q v * (ι Q m₁ * ι Q m₂ * x) - (ι Q m₁ * ι Q m₂ * x) * ι Q v
        = (ι Q v * (ι Q m₁ * ι Q m₂) - (ι Q m₁ * ι Q m₂) * ι Q v) * x +
          ι Q m₁ * ι Q m₂ * (ι Q v * x - x * ι Q v) := by noncomm_ring
      _ = (2 : F) • (QuadraticMap.associated Q v m₁ • ι Q m₂ -
            QuadraticMap.associated Q v m₂ • ι Q m₁) * x +
          ι Q m₁ * ι Q m₂ *
            ((2 : F) • CliffordAlgebra.contractLeft (QuadraticMap.associated Q v) x) := by
          rw [hcomm12, ihx]
      _ = (2 : F) • CliffordAlgebra.contractLeft (QuadraticMap.associated Q v)
            (ι Q m₁ * ι Q m₂ * x) := by
          rw [hcl, smul_add, smul_mul_assoc, mul_smul_comm]


private noncomputable def listProd {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {n : ℕ} (e : Module.Basis (Fin n) F V)
    (L : List (Fin n)) : CliffordAlgebra Q :=
  (L.map (fun i => ι Q (e i))).prod

private noncomputable def basisProd {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {n : ℕ} (e : Module.Basis (Fin n) F V)
    (S : Finset (Fin n)) : CliffordAlgebra Q :=
  listProd e ((List.finRange n).filter (· ∈ S))

private lemma basisProd_empty {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {n : ℕ} (e : Module.Basis (Fin n) F V) :
    basisProd (Q := Q) e ∅ = 1 := by
  simp [basisProd, listProd]

private lemma ι_e_sq_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {n : ℕ} (e : Module.Basis (Fin n) F V)
    (he1 : ∀ i, Q (e i) = 1) (i : Fin n) :
    ι Q (e i) * ι Q (e i) = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, he1, map_one]

private lemma ι_e_mul_swap {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {n : ℕ}
    (e : Module.Basis (Fin n) F V)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    {i j : Fin n} (hij : i ≠ j) :
    ι Q (e i) * ι Q (e j) = -(ι Q (e j) * ι Q (e i)) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) (e i) (e j)
  rw [polar_eq_two_mul_associated, heorth i j hij, mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma contractLeft_listProd_not_mem {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {n : ℕ}
    (e : Module.Basis (Fin n) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (i : Fin n) :
    ∀ L : List (Fin n), i ∉ L →
      CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e i)) (listProd (Q := Q) e L) = 0
  | [], _ => by
    simp only [listProd, List.map_nil, List.prod_nil]
    rw [← map_one (algebraMap F (CliffordAlgebra Q)), CliffordAlgebra.contractLeft_algebraMap]
  | a :: t, hi => by
    have hia : i ≠ a := fun h => hi (h ▸ List.mem_cons_self)
    have hit : i ∉ t := fun h => hi (List.mem_cons_of_mem _ h)
    simp only [listProd, List.map_cons, List.prod_cons, CliffordAlgebra.contractLeft_ι_mul]
    rw [heorth i a hia, zero_smul, zero_sub]
    have ih := contractLeft_listProd_not_mem e he1 heorth i t hit
    change -(ι Q (e a) * CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e i))
      (listProd e t)) = 0
    rw [ih, mul_zero, neg_zero]

private lemma contractLeft_listProd_mem {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {n : ℕ}
    (e : Module.Basis (Fin n) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (i : Fin n) :
    ∀ L : List (Fin n), L.Nodup → i ∈ L →
      ∃ s : F, (s = 1 ∨ s = -1) ∧
        CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e i)) (listProd (Q := Q) e L) =
          s • listProd (Q := Q) e (L.erase i)
  | [], _, hi => (List.not_mem_nil hi).elim
  | a :: t, hnd, hi => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hat, htnd⟩
    by_cases hia : a = i
    · subst hia
      simp only [listProd, List.map_cons, List.prod_cons, CliffordAlgebra.contractLeft_ι_mul,
        List.erase_cons_head]
      have hda : QuadraticMap.associated Q (e a) (e a) = 1 :=
        (QuadraticMap.associated_eq_self_apply F Q (e a)).trans (he1 a)
      rw [hda, one_smul]
      have h0 := contractLeft_listProd_not_mem e he1 heorth a t hat
      refine ⟨1, Or.inl rfl, ?_⟩
      change listProd (Q := Q) e t -
        ι Q (e a) * CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e a)) (listProd e t) = _
      rw [h0, mul_zero, sub_zero, one_smul]
      rfl
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hia)
      obtain ⟨s, hs, ih⟩ := contractLeft_listProd_mem e he1 heorth i t htnd hit
      refine ⟨-s, by rcases hs with rfl | rfl <;> simp, ?_⟩
      have herase : (a :: t).erase i = a :: t.erase i := by
        simp only [List.erase_cons, beq_iff_eq, hia, ↓reduceIte]
      rw [herase]
      simp only [listProd, List.map_cons, List.prod_cons, CliffordAlgebra.contractLeft_ι_mul]
      have hda : QuadraticMap.associated Q (e i) (e a) = 0 := heorth i a (Ne.symm hia)
      rw [hda, zero_smul, zero_sub]
      change -(ι Q (e a) * CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e i))
        (listProd e t)) = _
      rw [ih, mul_smul_comm, neg_smul]
      rfl

private lemma erase_filter_nodup {n : ℕ} (L : List (Fin n)) (hnodup : L.Nodup)
    (S : Finset (Fin n)) (i : Fin n) :
    (L.filter (· ∈ S)).erase i = L.filter (· ∈ S.erase i) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hat, ht⟩
    by_cases haS : a ∈ S <;> by_cases hai : a = i
    · subst hai
      rw [List.filter_cons, List.filter_cons, if_pos (decide_eq_true haS),
        if_neg (by simp), List.erase_cons_head]
      symm
      refine List.filter_congr fun x hx => ?_
      have hxa : x ≠ a := fun h => hat (h ▸ hx)
      simp [Finset.mem_erase, hxa]
    · have herase : (a :: t.filter (· ∈ S)).erase i = a :: (t.filter (· ∈ S)).erase i := by
        simp only [List.erase_cons, beq_iff_eq, hai, ↓reduceIte]
      simp only [List.filter_cons, decide_eq_true_eq, haS, ↓reduceIte, herase,
        Finset.mem_erase, ne_eq, hai, not_false_eq_true, true_and, ih ht]
    · subst hai
      simp only [List.filter_cons, haS, Bool.false_eq_true, ↓reduceIte,
        Finset.mem_erase, ne_eq, not_true_eq_false, false_and, decide_false, ih ht]
    · simp only [List.filter_cons, decide_eq_true_eq, haS, ↓reduceIte,
        Finset.mem_erase, ne_eq, hai, not_false_eq_true, true_and, ih ht]

private lemma filter_finRange_erase {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    ((List.finRange n).filter (· ∈ S)).erase i =
      (List.finRange n).filter (· ∈ S.erase i) :=
  erase_filter_nodup (List.finRange n) (List.nodup_finRange n) S i

private noncomputable def contractSeq {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {n : ℕ}
    (e : Module.Basis (Fin n) F V) : List (Fin n) → CliffordAlgebra Q →ₗ[F] CliffordAlgebra Q
  | [] => LinearMap.id
  | a :: t => (CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e a))).comp (contractSeq e t)

private lemma contractSeq_basisProd {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {n : ℕ}
    (e : Module.Basis (Fin n) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) :
    ∀ (L : List (Fin n)) (T : Finset (Fin n)), L.Nodup →
      (∃ i ∈ L, i ∉ T) ∧ contractSeq (Q := Q) e L (basisProd (Q := Q) e T) = 0 ∨
      (∀ i ∈ L, i ∈ T) ∧ ∃ s : F, (s = 1 ∨ s = -1) ∧
        contractSeq (Q := Q) e L (basisProd (Q := Q) e T) = s • basisProd (Q := Q) e (T \ L.toFinset) := by
  intro L
  induction L with
  | nil =>
    intro T _
    right
    refine ⟨fun _ h => (List.not_mem_nil h).elim, 1, Or.inl rfl, ?_⟩
    simp [contractSeq, one_smul]
  | cons a t ih =>
    intro T hnd
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hat, htnd⟩
    rcases ih T htnd with ⟨⟨j, hjL, hjT⟩, h0⟩ | ⟨htsub, s, hs, hval⟩
    · left
      refine ⟨⟨j, List.mem_cons_of_mem _ hjL, hjT⟩, ?_⟩
      simp [contractSeq, h0]
    · by_cases haT : a ∈ T
      · right
        refine ⟨fun i hi => by
          rcases List.mem_cons.mp hi with rfl | hit
          · exact haT
          · exact htsub i hit, ?_⟩
        have ha_diff : a ∈ T \ t.toFinset := Finset.mem_sdiff.mpr ⟨haT, by simpa using hat⟩
        have ha_mem : a ∈ (List.finRange n).filter (· ∈ T \ t.toFinset) := by
          rw [List.mem_filter]
          exact ⟨List.mem_finRange a, by simpa using ha_diff⟩
        obtain ⟨s', hs', hcl⟩ := contractLeft_listProd_mem e he1 heorth a _
          ((List.nodup_finRange n).filter _) ha_mem
        refine ⟨s' * s, by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp, ?_⟩
        simp only [contractSeq, LinearMap.comp_apply]
        rw [hval, map_smul]
        change s • CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e a))
          (listProd (Q := Q) e ((List.finRange n).filter (· ∈ T \ t.toFinset))) = _
        rw [hcl, smul_smul, mul_comm s s']
        congr 1
        dsimp only [basisProd]
        rw [filter_finRange_erase]
        congr 2
        ext x
        simp only [Finset.mem_erase, List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert,
          decide_eq_decide]
        tauto
      · left
        refine ⟨⟨a, List.mem_cons_self, haT⟩, ?_⟩
        simp only [contractSeq, LinearMap.comp_apply]
        rw [hval, map_smul]
        have ha_not : a ∉ (List.finRange n).filter (· ∈ T \ t.toFinset) := by
          rw [List.mem_filter]
          intro h
          have : a ∈ T \ t.toFinset := by simpa using h.2
          exact haT (Finset.mem_sdiff.mp this).1
        have h0 := contractLeft_listProd_not_mem e he1 heorth a _ ha_not
        change s • CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e a))
          (listProd (Q := Q) e ((List.finRange n).filter (· ∈ T \ t.toFinset))) = 0
        rw [h0, smul_zero]

private lemma basisProd_linearIndependent {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {n : ℕ}
    (e : Module.Basis (Fin n) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) :
    LinearIndependent F (basisProd (Q := Q) e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdesc : ∀ k : ℕ, ∀ S : Finset (Fin n), n - S.card ≤ k → c S = 0 := by
    intro k
    induction k with
    | zero =>
      intro S hk
      have hS_univ : S = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
        rw [Fintype.card_fin]
        omega
      let L := S.toList
      have hnd : L.Nodup := Finset.nodup_toList S
      have happ := congrArg (contractSeq e L) hc
      rw [map_zero, map_sum] at happ
      have hterm : ∀ T : Finset (Fin n),
          contractSeq (Q := Q) e L (c T • basisProd (Q := Q) e T) =
            if T = S then c S • (contractSeq (Q := Q) e L (basisProd (Q := Q) e S)) else 0 := by
        intro T
        rw [map_smul]
        by_cases hTS : T = S
        · subst hTS; simp
        · rw [if_neg hTS]
          have hex : ∃ i ∈ L, i ∉ T := by
            by_contra hall
            push Not at hall
            have hsub : S ⊆ T := fun i hi => hall i (Finset.mem_toList.mpr hi)
            have : T = S := by
              rw [hS_univ] at hsub ⊢
              exact Finset.eq_univ_iff_forall.mpr fun i => hsub (Finset.mem_univ i)
            exact hTS this
          rcases contractSeq_basisProd e he1 heorth L T hnd with ⟨_, h0⟩ | ⟨hsub, _⟩
          · rw [h0, smul_zero]
          · exfalso
            rcases hex with ⟨i, hiL, hiT⟩
            exact hiT (hsub i hiL)
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
      rcases contractSeq_basisProd e he1 heorth L S hnd with ⟨⟨i, hiL, hiS⟩, _⟩ | ⟨_, s, hs, hval⟩
      · exact (hiS (Finset.mem_toList.mp hiL)).elim
      · have hsdiff : S \ L.toFinset = ∅ := by
          ext i
          simp [L]
        rw [hval, hsdiff, basisProd_empty, smul_smul] at happ
        have h1ne : (1 : CliffordAlgebra Q) ≠ 0 := one_ne_zero
        have hsc : c S * s = 0 := by
          by_contra hnz
          apply h1ne
          have := congrArg ((c S * s)⁻¹ • ·) happ
          simp only [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_zero] at this
          exact this
        rcases mul_eq_zero.mp hsc with h | rfl
        · exact h
        · rcases hs with h1 | hm1
          · exact (one_ne_zero h1.symm).elim
          · exact (neg_ne_zero.mpr one_ne_zero hm1.symm).elim
    | succ k ih =>
      intro S hk
      by_cases hk' : n - S.card ≤ k
      · exact ih S hk'
      · let L := S.toList
        have hnd : L.Nodup := Finset.nodup_toList S
        have happ := congrArg (contractSeq e L) hc
        rw [map_zero, map_sum] at happ
        have hterm : ∀ T : Finset (Fin n),
            contractSeq (Q := Q) e L (c T • basisProd (Q := Q) e T) =
              if T = S then c S • (contractSeq (Q := Q) e L (basisProd (Q := Q) e S)) else 0 := by
          intro T
          rw [map_smul]
          by_cases hTS : T = S
          · subst hTS; simp
          · rw [if_neg hTS]
            by_cases hTbig : S.card < T.card
            · have hTc : c T = 0 := ih T (by omega)
              rw [hTc, zero_smul]
            · have hTle : T.card ≤ S.card := Nat.le_of_not_lt hTbig
              have hex : ∃ i ∈ L, i ∉ T := by
                by_contra hall
                push Not at hall
                have hsub : S ⊆ T := fun i hi => hall i (Finset.mem_toList.mpr hi)
                exact hTS (Finset.eq_of_subset_of_card_le hsub hTle).symm
              rcases contractSeq_basisProd e he1 heorth L T hnd with ⟨_, h0⟩ | ⟨hsub, _⟩
              · rw [h0, smul_zero]
              · exfalso
                rcases hex with ⟨i, hiL, hiT⟩
                exact hiT (hsub i hiL)
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
        rcases contractSeq_basisProd e he1 heorth L S hnd with ⟨⟨i, hiL, hiS⟩, _⟩ | ⟨_, s, hs, hval⟩
        · exact (hiS (Finset.mem_toList.mp hiL)).elim
        · have hsdiff : S \ L.toFinset = ∅ := by
            ext i
            simp [L]
          rw [hval, hsdiff, basisProd_empty, smul_smul] at happ
          have h1ne : (1 : CliffordAlgebra Q) ≠ 0 := one_ne_zero
          have hsc : c S * s = 0 := by
            by_contra hnz
            apply h1ne
            have := congrArg ((c S * s)⁻¹ • ·) happ
            simp only [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_zero] at this
            exact this
          rcases mul_eq_zero.mp hsc with h | rfl
          · exact h
          · rcases hs with h1 | hm1
            · exact (one_ne_zero h1.symm).elim
            · exact (neg_ne_zero.mpr one_ne_zero hm1.symm).elim
  intro S
  exact hdesc (n - S.card) S le_rfl

private lemma ι_mul_listProd_filter {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {n : ℕ}
    (e : Module.Basis (Fin n) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (i : Fin n) :
    ∀ (M : List (Fin n)) (S : Finset (Fin n)), M.Nodup → i ∈ M →
      ∃ s : F, (s = 1 ∨ s = -1) ∧
        ι Q (e i) * listProd e (M.filter (· ∈ S)) =
          s • listProd e (M.filter (· ∈ symmDiff {i} S)) := by
  intro M
  induction M with
  | nil => intro _ _ hi; exact (List.not_mem_nil hi).elim
  | cons a t ih =>
    intro S hnd hi
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hat, htnd⟩
    by_cases hai : a = i
    · subst hai
      by_cases haS : a ∈ S
      · have ha_not : a ∉ symmDiff ({a} : Finset (Fin n)) S := by
          simp [Finset.mem_symmDiff, haS]
        refine ⟨1, Or.inl rfl, ?_⟩
        simp only [List.filter_cons, decide_eq_true_eq, haS, ↓reduceIte, ha_not,
          listProd, List.map_cons, List.prod_cons, ← mul_assoc, ι_e_sq_one e he1 a, one_mul,
          one_smul]
        congr 2
        refine List.filter_congr fun x hx => ?_
        have hxa : x ≠ a := fun h => hat (h ▸ hx)
        simp [Finset.mem_symmDiff, hxa]
      · have ha_in : a ∈ symmDiff ({a} : Finset (Fin n)) S := by
          simp [Finset.mem_symmDiff, haS]
        refine ⟨1, Or.inl rfl, ?_⟩
        simp only [List.filter_cons, decide_eq_true_eq, haS, ↓reduceIte,
          ha_in, listProd, List.map_cons, List.prod_cons, one_smul]
        congr 3
        refine List.filter_congr fun x hx => ?_
        have hxa : x ≠ a := fun h => hat (h ▸ hx)
        simp [Finset.mem_symmDiff, hxa]
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      obtain ⟨s, hs, ihs⟩ := ih S htnd hit
      by_cases haS : a ∈ S
      · have ha_in : a ∈ symmDiff ({i} : Finset (Fin n)) S := by
          simp [Finset.mem_symmDiff, hai, haS]
        refine ⟨-s, by rcases hs with rfl | rfl <;> simp, ?_⟩
        simp only [List.filter_cons, decide_eq_true_eq, haS, ↓reduceIte, ha_in,
          listProd, List.map_cons, List.prod_cons]
        calc ι Q (e i) * (ι Q (e a) * listProd e (t.filter (· ∈ S)))
            = (ι Q (e i) * ι Q (e a)) * listProd e (t.filter (· ∈ S)) := (mul_assoc _ _ _).symm
          _ = (-(ι Q (e a) * ι Q (e i))) * listProd e (t.filter (· ∈ S)) := by
                rw [ι_e_mul_swap e heorth (Ne.symm hai)]
          _ = -(ι Q (e a) * (ι Q (e i) * listProd e (t.filter (· ∈ S)))) := by
                simp only [neg_mul, mul_assoc]
          _ = -(ι Q (e a) * (s • listProd e (t.filter (· ∈ symmDiff {i} S)))) := by
                rw [ihs]
          _ = (-s) • (ι Q (e a) * listProd e (t.filter (· ∈ symmDiff {i} S))) := by
                rw [mul_smul_comm, neg_smul]
      · have ha_not : a ∉ symmDiff ({i} : Finset (Fin n)) S := by
          simp [Finset.mem_symmDiff, hai, haS]
        refine ⟨s, hs, ?_⟩
        simp only [List.filter_cons, decide_eq_true_eq, haS, ↓reduceIte,
          ha_not]
        exact ihs

private lemma ι_mul_basisProd {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {n : ℕ}
    (e : Module.Basis (Fin n) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (i : Fin n) (S : Finset (Fin n)) :
    ∃ s : F, (s = 1 ∨ s = -1) ∧
      ι Q (e i) * basisProd e S = s • basisProd e (symmDiff {i} S) :=
  ι_mul_listProd_filter e he1 heorth i (List.finRange n) S
    (List.nodup_finRange n) (List.mem_finRange i)

private lemma basisProd_span {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {n : ℕ}
    (e : Module.Basis (Fin n) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (x : CliffordAlgebra Q) :
    ∃ c : Finset (Fin n) → F, x = ∑ S : Finset (Fin n), c S • basisProd e S := by
  let P : CliffordAlgebra Q → Prop :=
    fun y => ∃ c : Finset (Fin n) → F, y = ∑ S : Finset (Fin n), c S • basisProd e S
  have hP_smul : ∀ (a : F) (y : CliffordAlgebra Q), P y → P (a • y) := by
    rintro a y ⟨c, rfl⟩
    refine ⟨fun S => a * c S, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => by rw [smul_smul]
  have hP_add : ∀ y z, P y → P z → P (y + z) := by
    rintro y z ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨fun S => c₁ S + c₂ S, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => (add_smul _ _ _).symm
  have hP_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → CliffordAlgebra Q),
      (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => refine ⟨fun _ => 0, by simp⟩
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact hP_add _ _ (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hP_ι_e_mul : ∀ (i : Fin n) (y : CliffordAlgebra Q), P y → P (ι Q (e i) * y) := by
    rintro i y ⟨c, rfl⟩
    rw [Finset.mul_sum]
    refine hP_sum _ _ fun S _ => ?_
    rw [mul_smul_comm]
    obtain ⟨s, _, hs⟩ := ι_mul_basisProd e he1 heorth i S
    rw [hs, smul_smul]
    refine hP_smul _ _ ⟨fun T => if T = symmDiff {i} S then 1 else 0, by simp [Finset.sum_ite_eq']⟩
  have hP_ι_mul : ∀ (v : V) (y : CliffordAlgebra Q), P y → P (ι Q v * y) := by
    intro v y hy
    have hv : v = ∑ i, e.repr v i • e i := (e.sum_repr v).symm
    rw [hv, map_sum, Finset.sum_mul]
    refine hP_sum _ _ fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    exact hP_smul _ _ (hP_ι_e_mul i y hy)
  have hP_prod_mul : ∀ (S : Finset (Fin n)) (y : CliffordAlgebra Q),
      P y → P (basisProd e S * y) := by
    intro S y hy
    have hL : ∀ L : List (Fin n), P y → P (listProd e L * y) := by
      intro L hy
      induction L with
      | nil => simpa [listProd] using hy
      | cons a t ih =>
        simp only [listProd, List.map_cons, List.prod_cons, mul_assoc]
        exact hP_ι_e_mul a _ ih
    exact hL _ hy
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    refine ⟨fun S => if S = ∅ then r else 0, ?_⟩
    simp [Finset.sum_ite_eq', basisProd_empty, Algebra.algebraMap_eq_smul_one]
  | ι v =>
    have := hP_ι_mul v 1 ⟨fun S => if S = ∅ then 1 else 0, by
      simp [Finset.sum_ite_eq', basisProd_empty]⟩
    simpa using this
  | mul a b iha ihb =>
    rcases iha with ⟨c, rfl⟩
    rw [Finset.sum_mul]
    refine hP_sum _ _ fun S _ => ?_
    rw [smul_mul_assoc]
    exact hP_smul _ _ (hP_prod_mul S b ihb)
  | add a b iha ihb => exact hP_add a b iha ihb

private lemma mem_range_algebraMap_of_comm_ι {F V : Type*} [Field F]
    [Invertible (2 : F)] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) {n : ℕ}
    (e : Module.Basis (Fin n) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    {x : CliffordAlgebra Q} (hxeven : x ∈ CliffordAlgebra.even Q)
    (hcomm : ∀ v : V, ι Q v * x = x * ι Q v) :
    ∃ r : F, x = algebraMap F (CliffordAlgebra Q) r := by
  obtain ⟨c, hx⟩ := basisProd_span e he1 heorth x
  have hc0 : ∀ S : Finset (Fin n), S ≠ ∅ → c S = 0 := by
    intro S hSne
    obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    have h2cl : (2 : F) • CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e i)) x = 0 := by
      rw [← commutator_even_eq_two_smul_contractLeft Q (e i) hxeven, hcomm (e i), sub_self]
    have hcl0 : CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e i)) x = 0 := by
      have := congrArg (⅟(2 : F) • ·) h2cl
      simpa [smul_smul, invOf_mul_self] using this
    rw [hx, map_sum] at hcl0
    let sgns : Finset (Fin n) → F := fun T =>
      if h : i ∈ T then
        Classical.choose (contractLeft_listProd_mem e he1 heorth i _
          ((List.nodup_finRange n).filter (fun x : Fin n => decide (x ∈ T)))
          (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩))
      else 0
    have hsgns : ∀ T (h : i ∈ T),
        (sgns T = 1 ∨ sgns T = -1) ∧
        CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e i)) (basisProd (Q := Q) e T) =
          sgns T • basisProd (Q := Q) e (T.erase i) := by
      intro T h
      dsimp only [sgns]
      rw [dif_pos h]
      have hspec := Classical.choose_spec (contractLeft_listProd_mem e he1 heorth i _
        ((List.nodup_finRange n).filter (fun x : Fin n => decide (x ∈ T)))
        (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩))
      refine ⟨hspec.1, ?_⟩
      exact hspec.2.trans (by
        dsimp only [basisProd]
        congr 2
        exact filter_finRange_erase T i)
    have hterm : ∀ T : Finset (Fin n),
        CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e i))
          (c T • basisProd (Q := Q) e T) =
          if i ∈ T then (c T * sgns T) • basisProd (Q := Q) e (T.erase i) else 0 := by
      intro T
      rw [map_smul]
      split_ifs with hiT
      · rw [(hsgns T hiT).2, smul_smul]
      · have hnt : i ∉ (List.finRange n).filter (· ∈ T) := by
          rw [List.mem_filter]
          intro h
          exact hiT (by simpa using h.2)
        have h0 := contractLeft_listProd_not_mem e he1 heorth i _ hnt
        change c T • CliffordAlgebra.contractLeft (QuadraticMap.associated Q (e i))
          (listProd (Q := Q) e ((List.finRange n).filter (· ∈ T))) = 0
        rw [h0, smul_zero]
    simp_rw [hterm, ← Finset.sum_filter] at hcl0
    let d : Finset (Fin n) → F := fun U =>
      if i ∈ U then 0 else c (insert i U) * sgns (insert i U)
    have hsum_eq : ∑ U : Finset (Fin n), d U • basisProd (Q := Q) e U = 0 := by
      trans (∑ U ∈ Finset.univ.filter (i ∉ ·),
          (c (insert i U) * sgns (insert i U)) • basisProd (Q := Q) e U)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => ?_
        dsimp only [d]
        split_ifs <;> simp
      · rw [← hcl0]
        symm
        refine Finset.sum_bij (fun T _ => T.erase i) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          simp [Finset.mem_erase]
        · intro T₁ h₁ T₂ h₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          rw [← Finset.insert_erase h₁, ← Finset.insert_erase h₂, heq]
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
          exact ⟨insert i U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
            Finset.erase_insert hU⟩
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          rw [Finset.insert_erase hT]
    have hd := (Fintype.linearIndependent_iff.mp (basisProd_linearIndependent e he1 heorth)) d
      hsum_eq (S.erase i)
    dsimp only [d] at hd
    rw [if_neg (by simp [Finset.mem_erase]), Finset.insert_erase hiS] at hd
    rcases mul_eq_zero.mp hd with h | hs0
    · exact h
    · rcases (hsgns S hiS).1 with h1 | hm1
      · exact (one_ne_zero (h1.symm.trans hs0)).elim
      · exact (neg_ne_zero.mpr one_ne_zero (hm1.symm.trans hs0)).elim
  rw [hx, Finset.sum_eq_single ∅]
  · rw [basisProd_empty, ← Algebra.algebraMap_eq_smul_one]
    exact ⟨c ∅, rfl⟩
  · intro S _ hSne
    rw [hc0 S hSne, zero_smul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end CliffordAlgebraTools

section CentersAndSquares

private noncomputable def unitOfVector {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (v : V) (hv : Q v ≠ 0) : (CliffordAlgebra Q)ˣ where
  val := ι Q v
  inv := (Q v)⁻¹ • ι Q v
  val_inv := by
    rw [mul_smul_comm, CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hv, one_smul]
  inv_val := by
    rw [smul_mul_assoc, CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hv, one_smul]

private lemma unitOfVector_mem_lipschitz {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (v : V) (hv : Q v ≠ 0) :
    unitOfVector Q v hv ∈ lipschitzGroup Q :=
  Subgroup.subset_closure ⟨v, rfl⟩

private lemma star_ι_mul_ι {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (u v : V) :
    star (ι Q u * ι Q v) * (ι Q u * ι Q v) = algebraMap F (CliffordAlgebra Q) (Q u * Q v) := by
  calc star (ι Q u * ι Q v) * (ι Q u * ι Q v)
      = (-(ι Q v) * -(ι Q u)) * (ι Q u * ι Q v) := by simp [star_mul, star_ι]
    _ = ι Q v * (ι Q u * ι Q u) * ι Q v := by noncomm_ring
    _ = ι Q v * algebraMap F (CliffordAlgebra Q) (Q u) * ι Q v := by
          rw [CliffordAlgebra.ι_sq_scalar]
    _ = Q u • (ι Q v * ι Q v) := by
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
    _ = algebraMap F (CliffordAlgebra Q) (Q u * Q v) := by
          rw [CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one,
            Algebra.algebraMap_eq_smul_one, smul_smul]

private lemma ι_mul_ι_star {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (u v : V) :
    (ι Q u * ι Q v) * star (ι Q u * ι Q v) = algebraMap F (CliffordAlgebra Q) (Q u * Q v) := by
  have h := star_ι_mul_ι Q v u
  simpa [star_mul, star_ι, mul_comm (Q v) (Q u)] using h

private lemma pair_mem_spinGroup {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (u v : V) (huv : Q u * Q v = 1) :
    ι Q u * ι Q v ∈ spinGroup Q := by
  have hu : Q u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hv : Q v ≠ 0 := right_ne_zero_of_mul_eq_one huv
  rw [spinGroup.mem_iff, pinGroup.mem_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ⟨unitOfVector Q u hu * unitOfVector Q v hv,
      Submonoid.mul_mem _ (unitOfVector_mem_lipschitz Q u hu)
        (unitOfVector_mem_lipschitz Q v hv), rfl⟩
  · rw [Unitary.mem_iff]
    exact ⟨by rw [star_ι_mul_ι, huv, map_one], by rw [ι_mul_ι_star, huv, map_one]⟩
  · change ι Q u * ι Q v ∈ (CliffordAlgebra.even Q).toSubmodule
    rw [CliffordAlgebra.even_toSubmodule]
    exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q u v

private lemma quad_mem_spinGroup {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (u₁ v₁ u₂ v₂ : V) (huv : Q u₁ * Q v₁ * (Q u₂ * Q v₂) = 1) :
    (ι Q u₁ * ι Q v₁) * (ι Q u₂ * ι Q v₂) ∈ spinGroup Q := by
  have h12 : Q u₁ * Q v₁ ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have h34 : Q u₂ * Q v₂ ≠ 0 := right_ne_zero_of_mul_eq_one huv
  have hu₁ : Q u₁ ≠ 0 := left_ne_zero_of_mul h12
  have hv₁ : Q v₁ ≠ 0 := right_ne_zero_of_mul h12
  have hu₂ : Q u₂ ≠ 0 := left_ne_zero_of_mul h34
  have hv₂ : Q v₂ ≠ 0 := right_ne_zero_of_mul h34
  rw [spinGroup.mem_iff, pinGroup.mem_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨(unitOfVector Q u₁ hu₁ * unitOfVector Q v₁ hv₁) *
        (unitOfVector Q u₂ hu₂ * unitOfVector Q v₂ hv₂), ?_, rfl⟩
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (unitOfVector_mem_lipschitz Q u₁ hu₁) (unitOfVector_mem_lipschitz Q v₁ hv₁))
      (Submonoid.mul_mem _ (unitOfVector_mem_lipschitz Q u₂ hu₂) (unitOfVector_mem_lipschitz Q v₂ hv₂))
  · rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩
    · calc star ((ι Q u₁ * ι Q v₁) * (ι Q u₂ * ι Q v₂)) *
            ((ι Q u₁ * ι Q v₁) * (ι Q u₂ * ι Q v₂))
          = star (ι Q u₂ * ι Q v₂) * (star (ι Q u₁ * ι Q v₁) * (ι Q u₁ * ι Q v₁)) *
              (ι Q u₂ * ι Q v₂) := by rw [star_mul]; noncomm_ring
        _ = (Q u₁ * Q v₁) • (star (ι Q u₂ * ι Q v₂) * (ι Q u₂ * ι Q v₂)) := by
              rw [star_ι_mul_ι, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
                smul_mul_assoc]
        _ = (Q u₁ * Q v₁ * (Q u₂ * Q v₂)) • 1 := by
              rw [star_ι_mul_ι, Algebra.algebraMap_eq_smul_one, smul_smul]
        _ = 1 := by rw [huv, one_smul]
    · calc (ι Q u₁ * ι Q v₁) * (ι Q u₂ * ι Q v₂) *
            star ((ι Q u₁ * ι Q v₁) * (ι Q u₂ * ι Q v₂))
          = (ι Q u₁ * ι Q v₁) * ((ι Q u₂ * ι Q v₂) * star (ι Q u₂ * ι Q v₂)) *
              star (ι Q u₁ * ι Q v₁) := by rw [star_mul]; noncomm_ring
        _ = (Q u₂ * Q v₂) • ((ι Q u₁ * ι Q v₁) * star (ι Q u₁ * ι Q v₁)) := by
              rw [ι_mul_ι_star, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
                smul_mul_assoc]
        _ = (Q u₂ * Q v₂ * (Q u₁ * Q v₁)) • 1 := by
              rw [ι_mul_ι_star, Algebra.algebraMap_eq_smul_one, smul_smul]
        _ = 1 := by rw [mul_comm, huv, one_smul]
  · have h1 : ι Q u₁ * ι Q v₁ ∈ CliffordAlgebra.even Q := by
      change ι Q u₁ * ι Q v₁ ∈ (CliffordAlgebra.even Q).toSubmodule
      rw [CliffordAlgebra.even_toSubmodule]
      exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q u₁ v₁
    have h2 : ι Q u₂ * ι Q v₂ ∈ CliffordAlgebra.even Q := by
      change ι Q u₂ * ι Q v₂ ∈ (CliffordAlgebra.even Q).toSubmodule
      rw [CliffordAlgebra.even_toSubmodule]
      exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q u₂ v₂
    exact Subalgebra.mul_mem _ h1 h2

private lemma spinHom_ι_eq {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    (g : spinGroup Q) (y : V) :
    ι Q (spinHom Q hQ g y) =
      (g : CliffordAlgebra Q) * ι Q y * ((spinGroup.toUnits g)⁻¹).val := by
  have hspec := Classical.choose_spec (spinGroup.conjAct_smul_ι_mem_range_ι
    (Q := Q) (x := spinGroup.toUnits g) g.2 y)
  change ι Q (Classical.choose _) = _
  rw [hspec, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
  rfl

private lemma spinHom_mul_comm {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    (g : spinGroup Q) (y : V) :
    ι Q (spinHom Q hQ g y) * (g : CliffordAlgebra Q) = (g : CliffordAlgebra Q) * ι Q y := by
  rw [spinHom_ι_eq]
  change (g : CliffordAlgebra Q) * ι Q y *
      ((spinGroup.toUnits g)⁻¹).val *
      (spinGroup.toUnits g).val = _
  rw [mul_assoc ((g : CliffordAlgebra Q) * ι Q y), ← Units.val_mul, inv_mul_cancel, Units.val_one,
    mul_one]

private lemma spinHom_preserves_Q {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    (g : spinGroup Q) (x : V) :
    Q (spinHom Q hQ g x) = Q x := by
  apply algebraMap_injective_clifford Q
  rw [← CliffordAlgebra.ι_sq_scalar, spinHom_ι_eq]
  have hgu : ((spinGroup.toUnits g)⁻¹).val * (g : CliffordAlgebra Q) = 1 := by
    change ((spinGroup.toUnits g)⁻¹).val *
      (spinGroup.toUnits g).val = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc (g : CliffordAlgebra Q) * ι Q x * ((spinGroup.toUnits g)⁻¹).val *
        ((g : CliffordAlgebra Q) * ι Q x * ((spinGroup.toUnits g)⁻¹).val)
      = (g : CliffordAlgebra Q) * ι Q x *
          (((spinGroup.toUnits g)⁻¹).val * (g : CliffordAlgebra Q)) *
          ι Q x * ((spinGroup.toUnits g)⁻¹).val := by noncomm_ring
    _ = (g : CliffordAlgebra Q) * (ι Q x * ι Q x) *
          ((spinGroup.toUnits g)⁻¹).val := by
          rw [hgu, mul_one]; noncomm_ring
    _ = (g : CliffordAlgebra Q) * algebraMap F (CliffordAlgebra Q) (Q x) *
          ((spinGroup.toUnits g)⁻¹).val := by
          rw [CliffordAlgebra.ι_sq_scalar]
    _ = algebraMap F (CliffordAlgebra Q) (Q x) *
          ((g : CliffordAlgebra Q) * ((spinGroup.toUnits g)⁻¹).val) := by
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
            smul_mul_assoc, one_mul]
    _ = algebraMap F (CliffordAlgebra Q) (Q x) := by
          have hg2 : (g : CliffordAlgebra Q) * ((spinGroup.toUnits g)⁻¹).val = 1 := by
            change (spinGroup.toUnits g).val *
              ((spinGroup.toUnits g)⁻¹).val = 1
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [hg2, mul_one]

private lemma spinHom_preserves_associated {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    (g : spinGroup Q) (x y : V) :
    QuadraticMap.associated Q (spinHom Q hQ g x) (spinHom Q hQ g y) =
      QuadraticMap.associated Q x y := by
  have h1 := QuadraticMap.associated_apply (S := F) Q (spinHom Q hQ g x) (spinHom Q hQ g y)
  have h2 := QuadraticMap.associated_apply (S := F) Q x y
  change QuadraticMap.associated Q (spinHom Q hQ g x) (spinHom Q hQ g y) = _ at h1
  change QuadraticMap.associated Q x y = _ at h2
  rw [h1, h2, ← map_add, spinHom_preserves_Q, spinHom_preserves_Q, spinHom_preserves_Q]

private noncomputable def reflVec {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) (w y : V) : V :=
  y - (2 * QuadraticMap.associated Q w y / Q w) • w

private lemma conj_unitOfVector_ι {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    (w : V) (hw : Q w ≠ 0) (y : V) :
    ConjAct.toConjAct (unitOfVector Q w hw) • ι Q y = - ι Q (reflVec Q w y) := by
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
  change ι Q w * ι Q y * ((Q w)⁻¹ • ι Q w) =
    - ι Q (y - (2 * QuadraticMap.associated Q w y / Q w) • w)
  have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) w y
  rw [polar_eq_two_mul_associated, Algebra.algebraMap_eq_smul_one] at hswap
  have hwy : ι Q w * ι Q y = (2 * QuadraticMap.associated Q w y) • 1 - ι Q y * ι Q w :=
    eq_sub_of_add_eq hswap
  calc ι Q w * ι Q y * ((Q w)⁻¹ • ι Q w)
      = ((2 * QuadraticMap.associated Q w y) • (1 : CliffordAlgebra Q) - ι Q y * ι Q w) *
          ((Q w)⁻¹ • ι Q w) := by rw [hwy]
    _ = ((2 * QuadraticMap.associated Q w y) * (Q w)⁻¹) • ι Q w -
          (Q w)⁻¹ • (ι Q y * (ι Q w * ι Q w)) := by
          simp only [sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc, smul_sub,
            smul_smul, mul_comm (Q w)⁻¹]
    _ = (2 * QuadraticMap.associated Q w y / Q w) • ι Q w - ι Q y := by
          rw [CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
            mul_one, smul_smul, inv_mul_cancel₀ hw, one_smul, div_eq_mul_inv]
    _ = - ι Q (y - (2 * QuadraticMap.associated Q w y / Q w) • w) := by
          rw [map_sub, map_smul, neg_sub]

private lemma conj_pair_unitOfVector_ι {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    (w₁ w₂ : V) (hw₁ : Q w₁ ≠ 0) (hw₂ : Q w₂ ≠ 0) (y : V) :
    ConjAct.toConjAct (unitOfVector Q w₁ hw₁ * unitOfVector Q w₂ hw₂) • ι Q y =
      ι Q (reflVec Q w₁ (reflVec Q w₂ y)) := by
  rw [map_mul, mul_smul, conj_unitOfVector_ι, smul_neg, conj_unitOfVector_ι, neg_neg]

private lemma spinHom_pair_eq {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    (w₁ w₂ : V) (hw : Q w₁ * Q w₂ = 1) (y : V) :
    spinHom Q hQ ⟨ι Q w₁ * ι Q w₂, pair_mem_spinGroup Q w₁ w₂ hw⟩ y =
      reflVec Q w₁ (reflVec Q w₂ y) := by
  apply ι_injective_of_invertible_two Q
  have hw₁ : Q w₁ ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have hw₂ : Q w₂ ≠ 0 := right_ne_zero_of_mul_eq_one hw
  rw [spinHom_ι_eq, ← conj_pair_unitOfVector_ι Q w₁ w₂ hw₁ hw₂ y,
    ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
  have hu_eq : spinGroup.toUnits ⟨ι Q w₁ * ι Q w₂, pair_mem_spinGroup Q w₁ w₂ hw⟩ =
      unitOfVector Q w₁ hw₁ * unitOfVector Q w₂ hw₂ := Units.ext rfl
  rw [hu_eq]
  rfl

private lemma reflVec_orth {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    {w y : V} (h : QuadraticMap.associated Q w y = 0) :
    reflVec Q w y = y := by
  simp [reflVec, h]

private lemma reflVec_self {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) {w : V} (hw : Q w ≠ 0) :
    reflVec Q w w = -w := by
  have hww : QuadraticMap.associated Q w w = Q w :=
    QuadraticMap.associated_eq_self_apply F Q w
  simp only [reflVec, hww, mul_div_cancel_right₀ _ hw, two_smul]
  abel

private lemma reflVec_sub_pair {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    (u₀ u₁ : V) (hu₀ : Q u₀ ≠ 0) (hu₁ : Q u₁ = Q u₀)
    (horth : QuadraticMap.associated Q u₀ u₁ = 0) :
    Q (u₀ - u₁) = 2 * Q u₀ ∧
    reflVec Q u₀ (reflVec Q (u₀ - u₁) u₀) = u₁ ∧
    reflVec Q u₀ (reflVec Q (u₀ - u₁) u₁) = -u₀ := by
  have h10 : QuadraticMap.associated Q u₁ u₀ = 0 :=
    (QuadraticMap.associated_isSymm (S := F) Q u₀ u₁).symm.trans horth
  have hQdiff : Q (u₀ - u₁) = 2 * Q u₀ := by
    have h := two_mul_associated_add Q u₀ (-u₁)
    rw [sub_eq_add_neg, h, QuadraticMap.map_neg, hu₁, map_neg, horth]
    ring
  have hB0 : QuadraticMap.associated Q (u₀ - u₁) u₀ = Q u₀ := by
    simp [LinearMap.sub_apply, QuadraticMap.associated_eq_self_apply, h10]
  have hB1 : QuadraticMap.associated Q (u₀ - u₁) u₁ = -Q u₀ := by
    simp [LinearMap.sub_apply, QuadraticMap.associated_eq_self_apply, horth, hu₁]
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_invertible F
  have hQu1 : reflVec Q (u₀ - u₁) u₀ = u₁ := by
    simp only [reflVec, hQdiff, hB0]
    have hcoef : 2 * Q u₀ / (2 * Q u₀) = 1 := div_self (mul_ne_zero h2ne hu₀)
    rw [hcoef, one_smul]
    abel
  have hQu2 : reflVec Q (u₀ - u₁) u₁ = u₀ := by
    simp only [reflVec, hQdiff, hB1]
    have hcoef : 2 * (-Q u₀) / (2 * Q u₀) = -1 := by field_simp
    rw [hcoef, neg_one_smul]
    abel
  refine ⟨hQdiff, ?_, ?_⟩
  · rw [hQu1, reflVec_orth Q horth]
  · rw [hQu2, reflVec_self Q hu₀]

private noncomputable def pairSpin {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {m : ℕ} (e : Module.Basis (Fin (2 * m)) F V) (k : Fin m) :
    CliffordAlgebra Q :=
  ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩)

private lemma pairSpin_mem_spinGroup {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {m : ℕ} (e : Module.Basis (Fin (2 * m)) F V)
    (he1 : ∀ i, Q (e i) = 1) (k : Fin m) :
    pairSpin (Q := Q) e k ∈ spinGroup Q :=
  pair_mem_spinGroup Q _ _ (by rw [he1, he1, mul_one])

private lemma pairSpin_sq {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {m : ℕ}
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) (k : Fin m) :
    pairSpin (Q := Q) e k * pairSpin e k = -1 := by
  let i0 : Fin (2 * m) := ⟨2 * k.1, by omega⟩
  let i1 : Fin (2 * m) := ⟨2 * k.1 + 1, by omega⟩
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  calc pairSpin (Q := Q) e k * pairSpin e k
      = ι Q (e i0) * (ι Q (e i1) * ι Q (e i0)) * ι Q (e i1) := by
          dsimp [pairSpin]; noncomm_ring
    _ = ι Q (e i0) * (-(ι Q (e i0) * ι Q (e i1))) * ι Q (e i1) := by
          rw [ι_e_mul_swap e heorth hne]
    _ = -((ι Q (e i0) * ι Q (e i0)) * (ι Q (e i1) * ι Q (e i1))) := by noncomm_ring
    _ = -1 := by rw [ι_e_sq_one e he1, ι_e_sq_one e he1, mul_one]

private lemma pairSpin_comm {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {m : ℕ}
    (e : Module.Basis (Fin (2 * m)) F V)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) (j k : Fin m) :
    pairSpin (Q := Q) e j * pairSpin e k = pairSpin e k * pairSpin e j := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · have hne : ∀ (a b : ℕ) (ha : 2 * j.1 + a < 2 * m) (hb : 2 * k.1 + b < 2 * m),
        a < 2 → b < 2 → (⟨2 * j.1 + a, ha⟩ : Fin (2 * m)) ≠ ⟨2 * k.1 + b, hb⟩ := by
      intro a b ha hb ha2 hb2 h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have hjk' : j.1 ≠ k.1 := fun he => hjk (Fin.ext he)
      omega
    have h00 := ι_e_mul_swap e heorth (hne 0 0 (by omega) (by omega) (by omega) (by omega))
    have h01 := ι_e_mul_swap e heorth (hne 0 1 (by omega) (by omega) (by omega) (by omega))
    have h10 := ι_e_mul_swap e heorth (hne 1 0 (by omega) (by omega) (by omega) (by omega))
    have h11 := ι_e_mul_swap e heorth (hne 1 1 (by omega) (by omega) (by omega) (by omega))
    dsimp only [Nat.add_zero] at h00 h01 h10 h11
    dsimp only [pairSpin]
    calc ι Q (e ⟨2 * j.1, by omega⟩) * ι Q (e ⟨2 * j.1 + 1, by omega⟩) *
          (ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩))
        = ι Q (e ⟨2 * j.1, by omega⟩) *
            (ι Q (e ⟨2 * j.1 + 1, by omega⟩) * ι Q (e ⟨2 * k.1, by omega⟩)) *
            ι Q (e ⟨2 * k.1 + 1, by omega⟩) := by noncomm_ring
      _ = -(ι Q (e ⟨2 * j.1, by omega⟩) * ι Q (e ⟨2 * k.1, by omega⟩) *
            (ι Q (e ⟨2 * j.1 + 1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩))) := by
            rw [h10]; noncomm_ring
      _ = (ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * j.1, by omega⟩)) *
            (-(ι Q (e ⟨2 * k.1 + 1, by omega⟩) * ι Q (e ⟨2 * j.1 + 1, by omega⟩))) := by
            rw [h00, h11]; noncomm_ring
      _ = -(ι Q (e ⟨2 * k.1, by omega⟩) * (ι Q (e ⟨2 * j.1, by omega⟩) *
            ι Q (e ⟨2 * k.1 + 1, by omega⟩)) * ι Q (e ⟨2 * j.1 + 1, by omega⟩)) := by
            noncomm_ring
      _ = ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩) *
            (ι Q (e ⟨2 * j.1, by omega⟩) * ι Q (e ⟨2 * j.1 + 1, by omega⟩)) := by
            rw [h01]; noncomm_ring

private lemma ι_e_mul_pairSpin {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {m : ℕ}
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (i : Fin (2 * m)) (k : Fin m) :
    ι Q (e i) * pairSpin e k =
      if i.1 / 2 = k.1 then -(pairSpin e k * ι Q (e i)) else pairSpin e k * ι Q (e i) := by
  dsimp only [pairSpin]
  split_ifs with hik
  · have hcases : i.1 = 2 * k.1 ∨ i.1 = 2 * k.1 + 1 := by omega
    rcases hcases with hi0 | hi1
    · have hi_eq : i = ⟨2 * k.1, by omega⟩ := Fin.ext hi0
      have hne : i ≠ ⟨2 * k.1 + 1, by omega⟩ := by simp [Fin.ext_iff, hi0]
      calc ι Q (e i) * (ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩))
          = (ι Q (e i) * ι Q (e i)) * ι Q (e ⟨2 * k.1 + 1, by omega⟩) := by
              rw [← hi_eq, mul_assoc]
        _ = ι Q (e ⟨2 * k.1 + 1, by omega⟩) := by rw [ι_e_sq_one e he1, one_mul]
        _ = ι Q (e i) * (-(ι Q (e ⟨2 * k.1 + 1, by omega⟩) * ι Q (e i))) := by
              rw [← ι_e_mul_swap e heorth hne, ← mul_assoc, ι_e_sq_one e he1, one_mul]
        _ = -(ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩) * ι Q (e i)) := by
              rw [← hi_eq]; noncomm_ring
    · have hi_eq : i = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext hi1
      have hne : i ≠ ⟨2 * k.1, by omega⟩ := by simp [Fin.ext_iff, hi1]
      calc ι Q (e i) * (ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩))
          = (ι Q (e i) * ι Q (e ⟨2 * k.1, by omega⟩)) * ι Q (e i) := by
              rw [← hi_eq, mul_assoc]
        _ = -(ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e i)) * ι Q (e i) := by
              rw [ι_e_mul_swap e heorth hne]
        _ = -(ι Q (e ⟨2 * k.1, by omega⟩) * (ι Q (e i) * ι Q (e i))) := by noncomm_ring
        _ = -(ι Q (e ⟨2 * k.1, by omega⟩) * 1) := by rw [ι_e_sq_one e he1]
        _ = -(ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e i) * ι Q (e i)) := by
              rw [mul_assoc, ι_e_sq_one e he1]
        _ = -(ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩) * ι Q (e i)) := by
              exact congrArg (fun x => -(ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e x) * ι Q (e i))) hi_eq
  · have hne0 : i ≠ ⟨2 * k.1, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hne1 : i ≠ ⟨2 * k.1 + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    calc ι Q (e i) * (ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩))
        = (ι Q (e i) * ι Q (e ⟨2 * k.1, by omega⟩)) * ι Q (e ⟨2 * k.1 + 1, by omega⟩) :=
            (mul_assoc _ _ _).symm
      _ = -(ι Q (e ⟨2 * k.1, by omega⟩) * (ι Q (e i) * ι Q (e ⟨2 * k.1 + 1, by omega⟩))) := by
            rw [ι_e_mul_swap e heorth hne0]; noncomm_ring
      _ = ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩) * ι Q (e i) := by
            rw [ι_e_mul_swap e heorth hne1]; noncomm_ring

private noncomputable def zVal {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {m : ℕ} (e : Module.Basis (Fin (2 * m)) F V) :
    CliffordAlgebra Q :=
  ((List.finRange m).map (pairSpin e)).prod

private lemma zVal_mem_spinGroup {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {m : ℕ} (e : Module.Basis (Fin (2 * m)) F V)
    (he1 : ∀ i, Q (e i) = 1) :
    zVal (Q := Q) e ∈ spinGroup Q := by
  have hprod : ∀ L : List (Fin m), (∀ k ∈ L, pairSpin (Q := Q) e k ∈ spinGroup Q) →
      (L.map (pairSpin e)).prod ∈ spinGroup Q := by
    intro L hL
    induction L with
    | nil => exact Submonoid.one_mem _
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Submonoid.mul_mem _ (hL a List.mem_cons_self)
        (ih fun k hk => hL k (List.mem_cons_of_mem _ hk))
  exact hprod _ fun k _ => pairSpin_mem_spinGroup e he1 k

private lemma zVal_sq {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {m : ℕ}
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) :
    zVal (Q := Q) e * zVal e = (-1 : CliffordAlgebra Q) ^ m := by
  have hcomm_list : ∀ (a : Fin m) (L : List (Fin m)),
      pairSpin (Q := Q) e a * (L.map (pairSpin e)).prod =
        (L.map (pairSpin e)).prod * pairSpin e a := by
    intro a L
    induction L with
    | nil => simp
    | cons b t ih =>
      simp only [List.map_cons, List.prod_cons]
      calc pairSpin e a * (pairSpin e b * (t.map (pairSpin e)).prod)
          = (pairSpin e a * pairSpin e b) * (t.map (pairSpin e)).prod := (mul_assoc _ _ _).symm
        _ = pairSpin e b * (pairSpin e a * (t.map (pairSpin e)).prod) := by
              rw [pairSpin_comm e heorth a b, mul_assoc]
        _ = pairSpin e b * (t.map (pairSpin e)).prod * pairSpin e a := by
              rw [ih, mul_assoc]
  have hL_sq : ∀ L : List (Fin m),
      (L.map (pairSpin (Q := Q) e)).prod * (L.map (pairSpin e)).prod =
        (-1 : CliffordAlgebra Q) ^ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      calc (pairSpin e a * (t.map (pairSpin e)).prod) *
            (pairSpin e a * (t.map (pairSpin e)).prod)
          = pairSpin e a * ((t.map (pairSpin e)).prod * pairSpin e a) *
              (t.map (pairSpin e)).prod := by noncomm_ring
        _ = (pairSpin e a * pairSpin e a) *
              ((t.map (pairSpin e)).prod * (t.map (pairSpin e)).prod) := by
              rw [← hcomm_list a t]; noncomm_ring
        _ = (-1) * (-1 : CliffordAlgebra Q) ^ t.length := by
              rw [pairSpin_sq e he1 heorth a, ih]
        _ = (-1 : CliffordAlgebra Q) ^ t.length * (-1) := by
              rw [Commute.neg_one_left]
  simpa [zVal, List.length_finRange] using hL_sq (List.finRange m)

private lemma ι_e_mul_zVal {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {m : ℕ}
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (i : Fin (2 * m)) :
    ι Q (e i) * zVal e = -(zVal e * ι Q (e i)) := by
  have hL : ∀ L : List (Fin m), L.Nodup →
      ι Q (e i) * (L.map (pairSpin e)).prod =
        if (⟨i.1 / 2, by omega⟩ : Fin m) ∈ L then
          -((L.map (pairSpin e)).prod * ι Q (e i))
        else (L.map (pairSpin e)).prod * ι Q (e i) := by
    intro L hnd
    induction L with
    | nil => simp
    | cons k t ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hkt, htnd⟩
      have iht := ih htnd
      simp only [List.map_cons, List.prod_cons, List.mem_cons]
      by_cases hik : i.1 / 2 = k.1
      · have hkeq : (⟨i.1 / 2, by omega⟩ : Fin m) = k := Fin.ext hik
        have hnot : ¬ (⟨i.1 / 2, by omega⟩ : Fin m) ∈ t := fun hmem => hkt (hkeq ▸ hmem)
        rw [if_neg hnot] at iht
        simp only [hkeq, true_or, ↓reduceIte]
        calc ι Q (e i) * (pairSpin e k * (t.map (pairSpin e)).prod)
            = (ι Q (e i) * pairSpin e k) * (t.map (pairSpin e)).prod := (mul_assoc _ _ _).symm
          _ = (-(pairSpin e k * ι Q (e i))) * (t.map (pairSpin e)).prod := by
                rw [ι_e_mul_pairSpin e he1 heorth i k, if_pos hik]
          _ = -(pairSpin e k * (ι Q (e i) * (t.map (pairSpin e)).prod)) := by noncomm_ring
          _ = -(pairSpin e k * ((t.map (pairSpin e)).prod * ι Q (e i))) := by rw [iht]
          _ = -(pairSpin e k * (t.map (pairSpin e)).prod * ι Q (e i)) := by noncomm_ring
      · have hkne : (⟨i.1 / 2, by omega⟩ : Fin m) ≠ k := fun h => hik (congrArg Fin.val h)
        simp only [hkne, false_or]
        split_ifs at iht ⊢ with hit
        · calc ι Q (e i) * (pairSpin e k * (t.map (pairSpin e)).prod)
              = (ι Q (e i) * pairSpin e k) * (t.map (pairSpin e)).prod := (mul_assoc _ _ _).symm
            _ = pairSpin e k * (ι Q (e i) * (t.map (pairSpin e)).prod) := by
                  rw [ι_e_mul_pairSpin e he1 heorth i k, if_neg hik, mul_assoc]
            _ = pairSpin e k * (-((t.map (pairSpin e)).prod * ι Q (e i))) := by rw [iht]
            _ = -(pairSpin e k * (t.map (pairSpin e)).prod * ι Q (e i)) := by noncomm_ring
        · calc ι Q (e i) * (pairSpin e k * (t.map (pairSpin e)).prod)
              = (ι Q (e i) * pairSpin e k) * (t.map (pairSpin e)).prod := (mul_assoc _ _ _).symm
            _ = pairSpin e k * (ι Q (e i) * (t.map (pairSpin e)).prod) := by
                  rw [ι_e_mul_pairSpin e he1 heorth i k, if_neg hik, mul_assoc]
            _ = pairSpin e k * (t.map (pairSpin e)).prod * ι Q (e i) := by
                  rw [iht, mul_assoc]
  have := hL (List.finRange m) (List.nodup_finRange m)
  simpa [zVal, List.mem_finRange] using this

private lemma ι_mul_zVal {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {m : ℕ}
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (v : V) :
    ι Q v * zVal e = -(zVal e * ι Q v) := by
  have hv : v = ∑ i, e.repr v i • e i := (e.sum_repr v).symm
  rw [hv, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_mul_assoc, mul_smul_comm, ι_e_mul_zVal e he1 heorth, smul_neg]

private lemma zVal_comm_even {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {m : ℕ}
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.even Q) :
    x * zVal e = zVal e * x := by
  suffices h : ∀ y ∈ CliffordAlgebra.evenOdd Q 0, y * zVal e = zVal e * y from
    h x ((CliffordAlgebra.even_toSubmodule Q) ▸ hx)
  intro y hy0
  induction y, hy0 using CliffordAlgebra.even_induction with
  | algebraMap r => exact Algebra.commutes r (zVal (Q := Q) e)
  | add a b _ _ iha ihb => simp only [add_mul, mul_add]; rw [iha, ihb]
  | ι_mul_ι_mul m₁ m₂ a _ iha =>
    calc ι Q m₁ * ι Q m₂ * a * zVal e
        = ι Q m₁ * ι Q m₂ * (a * zVal e) := by noncomm_ring
      _ = ι Q m₁ * (ι Q m₂ * zVal e) * a := by rw [iha]; noncomm_ring
      _ = ι Q m₁ * (-(zVal e * ι Q m₂)) * a := by rw [ι_mul_zVal e he1 heorth]
      _ = (-(ι Q m₁ * zVal e)) * ι Q m₂ * a := by noncomm_ring
      _ = (-(-(zVal e * ι Q m₁))) * ι Q m₂ * a := by rw [ι_mul_zVal e he1 heorth]
      _ = zVal e * (ι Q m₁ * ι Q m₂ * a) := by simp only [neg_neg, mul_assoc]

private lemma spinHom_zVal {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    {m : ℕ} (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) (v : V) :
    spinHom Q hQ ⟨zVal e, zVal_mem_spinGroup e he1⟩ v = -v := by
  apply ι_injective_of_invertible_two Q
  have h1 := spinHom_mul_comm Q hQ ⟨zVal e, zVal_mem_spinGroup e he1⟩ v
  have h2 : ι Q (-v) * zVal e = zVal e * ι Q v := by
    rw [map_neg, neg_mul, ι_mul_zVal e he1 heorth, neg_neg]
  have hu : IsUnit (zVal (Q := Q) e) :=
    ⟨spinGroup.toUnits ⟨zVal e, zVal_mem_spinGroup e he1⟩, rfl⟩
  exact hu.mul_left_inj.mp (h1.trans h2.symm)

private lemma zVal_ne_one_and_neg_one {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {m : ℕ} (hm : 3 ≤ m)
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) :
    zVal (Q := Q) e ≠ 1 ∧ zVal (Q := Q) e ≠ -1 := by
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  let i1 : Fin (2 * m) := ⟨1, by omega⟩
  let k0 : Fin m := ⟨0, by omega⟩
  let d0 := QuadraticMap.associated (R := F) Q (e i0)
  have htail : ∀ L : List (Fin m), k0 ∉ L →
      CliffordAlgebra.contractLeft d0 (ι Q (e i1) * (L.map (pairSpin e)).prod) = 0 := by
    intro L hL
    have hd1 : d0 (e i1) = 0 := heorth i0 i1 (by simp [i0, i1, Fin.ext_iff])
    have hL0 : CliffordAlgebra.contractLeft d0 ((L.map (pairSpin (Q := Q) e)).prod) = 0 := by
      induction L with
      | nil =>
        simp only [List.map_nil, List.prod_nil]
        rw [← map_one (algebraMap F (CliffordAlgebra Q)), CliffordAlgebra.contractLeft_algebraMap]
      | cons k t ih =>
        have hk0 : k ≠ k0 := fun h => hL (h ▸ List.mem_cons_self)
        have ht0 : k0 ∉ t := fun h => hL (List.mem_cons_of_mem _ h)
        have hka : i0 ≠ ⟨2 * k.1, by omega⟩ := by
          simp [i0, Fin.ext_iff]; exact fun h => hk0 (Fin.ext (by omega))
        have hkb : i0 ≠ ⟨2 * k.1 + 1, by omega⟩ := by
          simp [i0, Fin.ext_iff]
        simp only [List.map_cons, List.prod_cons, pairSpin, mul_assoc,
          CliffordAlgebra.contractLeft_ι_mul]
        rw [show d0 (e ⟨2 * k.1, by omega⟩) = 0 from heorth _ _ hka,
            show d0 (e ⟨2 * k.1 + 1, by omega⟩) = 0 from heorth _ _ hkb,
            ih ht0]
        simp
    rw [CliffordAlgebra.contractLeft_ι_mul, hd1, hL0]
    simp
  let m1 : ℕ := m - 1
  have hm_eq : m = m1 + 1 := by omega
  let tail : List (Fin m) := (List.finRange m1).map (fun k => ⟨k.1 + 1, by omega⟩)
  have hfr : List.finRange m = k0 :: tail := by
    apply List.ext_getElem
    · simp [tail, hm_eq]
    · intro n hn1 hn2
      rcases n with _ | n
      · simp [k0]
      · simp [tail, List.getElem_finRange]
  have h0nt : k0 ∉ tail := by
    simp only [tail, List.mem_map, List.mem_finRange, k0, Fin.ext_iff]
    rintro ⟨k, _, hk⟩
    omega
  let rest : CliffordAlgebra Q := ι Q (e i1) * (tail.map (pairSpin e)).prod
  have hrest_unit : IsUnit rest := by
    have h1u : IsUnit (ι Q (e i1)) :=
      ⟨unitOfVector Q (e i1) (by rw [he1]; exact one_ne_zero), rfl⟩
    have htu : IsUnit ((tail.map (pairSpin (Q := Q) e)).prod) := by
      have hm_tail : (tail.map (pairSpin (Q := Q) e)).prod ∈ spinGroup Q := by
        have : ∀ L : List (Fin m), (L.map (pairSpin (Q := Q) e)).prod ∈ spinGroup Q := by
          intro L
          induction L with
          | nil => exact Submonoid.one_mem _
          | cons a t ih =>
            simp only [List.map_cons, List.prod_cons]
            exact Submonoid.mul_mem _ (pairSpin_mem_spinGroup e he1 a) ih
        exact this tail
      exact ⟨spinGroup.toUnits ⟨_, hm_tail⟩, rfl⟩
    exact h1u.mul htu
  have hcl_z : CliffordAlgebra.contractLeft d0 (zVal e) = rest := by
    have hz_eq : zVal (Q := Q) e = ι Q (e i0) * rest := by
      dsimp only [zVal, rest]
      rw [hfr, List.map_cons, List.prod_cons, pairSpin, mul_assoc]
      rfl
    rw [hz_eq, CliffordAlgebra.contractLeft_ι_mul, htail tail h0nt]
    have hd00 : d0 (e i0) = 1 := (QuadraticMap.associated_eq_self_apply F Q (e i0)).trans (he1 i0)
    rw [hd00, one_smul, mul_zero, sub_zero]
  have hcl_one : CliffordAlgebra.contractLeft d0 (1 : CliffordAlgebra Q) = 0 := by
    rw [← map_one (algebraMap F (CliffordAlgebra Q)), CliffordAlgebra.contractLeft_algebraMap]
  have hcl_neg : CliffordAlgebra.contractLeft d0 (-1 : CliffordAlgebra Q) = 0 := by
    rw [map_neg, hcl_one, neg_zero]
  refine ⟨fun h => hrest_unit.ne_zero (by rw [← hcl_z, h, hcl_one]),
    fun h => hrest_unit.ne_zero (by rw [← hcl_z, h, hcl_neg])⟩

private lemma spinGroup_neg_one_mem {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} {m : ℕ} (hm : 3 ≤ m)
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) :
    (-1 : CliffordAlgebra Q) ∈ spinGroup Q := by
  have hmem := Submonoid.mul_mem (spinGroup Q)
    (pairSpin_mem_spinGroup e he1 ⟨0, by omega⟩)
    (pairSpin_mem_spinGroup e he1 ⟨0, by omega⟩)
  rw [pairSpin_sq e he1 heorth ⟨0, by omega⟩] at hmem
  exact hmem

private lemma spinHom_neg_one {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    (hm1 : (-1 : CliffordAlgebra Q) ∈ spinGroup Q) :
    spinHom Q hQ ⟨-1, hm1⟩ = 1 := by
  ext v
  apply ι_injective_of_invertible_two Q
  have h1 := spinHom_mul_comm Q hQ ⟨-1, hm1⟩ v
  change ι Q (spinHom Q hQ ⟨-1, hm1⟩ v) * (-1 : CliffordAlgebra Q) =
    (-1 : CliffordAlgebra Q) * ι Q v at h1
  simpa using h1

private lemma ker_spinHom_eq {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    {m : ℕ} (_hm : 3 ≤ m)
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (g : spinGroup Q) (hg : spinHom Q hQ g = 1) :
    (g : CliffordAlgebra Q) = 1 ∨ (g : CliffordAlgebra Q) = -1 := by
  have hcomm : ∀ v : V, ι Q v * (g : CliffordAlgebra Q) = (g : CliffordAlgebra Q) * ι Q v := by
    intro v
    have := spinHom_mul_comm Q hQ g v
    rw [hg, LinearEquiv.coe_one, id_eq] at this
    exact this
  obtain ⟨r, hr⟩ := mem_range_algebraMap_of_comm_ι Q e he1 heorth (spinGroup.mem_even g.2) hcomm
  have hstar : star (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) = 1 :=
    spinGroup.star_mul_self_of_mem g.2
  rw [hr, star_algebraMap, ← map_mul, ← map_one (algebraMap F (CliffordAlgebra Q))] at hstar
  have hr2 : r * r = 1 := algebraMap_injective_clifford Q hstar
  rcases mul_self_eq_one_iff.mp hr2 with rfl | rfl
  · left; rw [hr, map_one]
  · right; rw [hr, map_neg, map_one]

private lemma center_omega_eq {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    {m : ℕ} (hm : 3 ≤ m)
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (A : omegaGroup Q hQ) (hA : A ∈ Subgroup.center (omegaGroup Q hQ)) :
    (A : V ≃ₗ[F] V) = 1 ∨ ∀ v : V, (A : V ≃ₗ[F] V) v = -v := by
  have hA_diag : ∀ i : Fin (2 * m), ∃ c : F, (c = 1 ∨ c = -1) ∧
      (A : V ≃ₗ[F] V) (e i) = c • e i := by
    intro i
    have hcoeff0 : ∀ k : Fin (2 * m), k ≠ i → e.repr ((A : V ≃ₗ[F] V) (e i)) k = 0 := by
      intro k hki
      have hexj : ∃ j : Fin (2 * m), j ≠ i ∧ j ≠ k := by
        have hcard : 3 ≤ (Finset.univ : Finset (Fin (2 * m))).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        have hne : (Finset.univ \ ({i, k} : Finset (Fin (2 * m)))).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h0
          have hsub : (Finset.univ : Finset (Fin (2 * m))) ⊆ {i, k} :=
            Finset.sdiff_eq_empty_iff_subset.mp h0
          have := (Finset.card_le_card hsub).trans Finset.card_le_two
          omega
        obtain ⟨j, hj⟩ := hne
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hj
        exact ⟨j, hj.1, hj.2⟩
      obtain ⟨j, hji, hjk⟩ := hexj
      let gij : spinGroup Q := ⟨ι Q (e i) * ι Q (e j),
        pair_mem_spinGroup Q _ _ (by rw [he1, he1, mul_one])⟩
      let Tij : omegaGroup Q hQ := ⟨spinHom Q hQ gij, gij, rfl⟩
      have hcomm := (Subgroup.mem_center_iff.mp hA) Tij
      have hT_apply : ∀ y : V, (Tij : V ≃ₗ[F] V) y = reflVec Q (e i) (reflVec Q (e j) y) :=
        fun y => spinHom_pair_eq Q hQ (e i) (e j) (by rw [he1, he1, mul_one]) y
      have hTei : (Tij : V ≃ₗ[F] V) (e i) = -e i := by
        rw [hT_apply, reflVec_orth Q (heorth j i hji),
          reflVec_self Q (by rw [he1]; exact one_ne_zero)]
      have hTA : (Tij : V ≃ₗ[F] V) ((A : V ≃ₗ[F] V) (e i)) = -((A : V ≃ₗ[F] V) (e i)) := by
        have := congrArg (fun (f : omegaGroup Q hQ) => (f : V ≃ₗ[F] V) (e i)) hcomm
        change (Tij : V ≃ₗ[F] V) ((A : V ≃ₗ[F] V) (e i)) =
          (A : V ≃ₗ[F] V) ((Tij : V ≃ₗ[F] V) (e i)) at this
        rw [this, hTei, map_neg]
      have hTA_k : e.repr ((Tij : V ≃ₗ[F] V) ((A : V ≃ₗ[F] V) (e i))) k =
          e.repr ((A : V ≃ₗ[F] V) (e i)) k := by
        have hA_exp : (A : V ≃ₗ[F] V) (e i) = ∑ l, e.repr ((A : V ≃ₗ[F] V) (e i)) l • e l :=
          (e.sum_repr _).symm
        conv_lhs => rw [hA_exp, map_sum]
        have hTel : ∀ l : Fin (2 * m), (Tij : V ≃ₗ[F] V) (e l) =
            if l = i ∨ l = j then -(e l) else e l := by
          intro l
          rw [hT_apply]
          by_cases hli : l = i
          · subst hli; rw [if_pos (Or.inl rfl), reflVec_orth Q (heorth j l hji),
              reflVec_self Q (by rw [he1]; exact one_ne_zero)]
          · by_cases hlj : l = j
            · subst hlj; rw [if_pos (Or.inr rfl), reflVec_self Q (by rw [he1]; exact one_ne_zero),
                reflVec_orth Q (by rw [map_neg, heorth i l hji.symm, neg_zero])]
            · rw [if_neg (not_or.mpr ⟨hli, hlj⟩), reflVec_orth Q (heorth j l (Ne.symm hlj)),
                reflVec_orth Q (heorth i l (Ne.symm hli))]
        have hsum_T : ∑ l : Fin (2 * m), e.repr ((A : V ≃ₗ[F] V) (e i)) l •
            (if l = i ∨ l = j then -e l else e l) =
            ∑ l : Fin (2 * m), (if l = i ∨ l = j then -e.repr ((A : V ≃ₗ[F] V) (e i)) l
              else e.repr ((A : V ≃ₗ[F] V) (e i)) l) • e l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> simp [smul_neg, neg_smul]
        simp_rw [map_smul, hTel, hsum_T, map_sum, map_smul, e.repr_self,
          Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ l : Fin (2 * m),
            (if l = i ∨ l = j then -e.repr ((A : V ≃ₗ[F] V) (e i)) l
              else e.repr ((A : V ≃ₗ[F] V) (e i)) l) *
              (Finsupp.single l (1 : F) : Fin (2 * m) → F) k =
            if l = k then e.repr ((A : V ≃ₗ[F] V) (e i)) k else 0 := by
          intro l
          by_cases hlk : l = k
          · subst hlk
            rw [if_neg (not_or.mpr ⟨hki, hjk.symm⟩), Finsupp.single_eq_same, mul_one, if_pos rfl]
          · rw [if_neg hlk, Finsupp.single_eq_of_ne (Ne.symm hlk), mul_zero]
        simp_rw [hterm, Finset.sum_ite_eq']
        simp
      have hneg_k : e.repr (-((A : V ≃ₗ[F] V) (e i))) k =
          -e.repr ((A : V ≃ₗ[F] V) (e i)) k := by simp
      have h2eq : (2 : F) * e.repr ((A : V ≃ₗ[F] V) (e i)) k = 0 := by
        have heq := hTA_k.symm.trans (congrArg (fun v => e.repr v k) hTA |>.trans hneg_k)
        linear_combination heq
      exact (mul_eq_zero.mp h2eq).resolve_left (two_ne_zero_of_invertible F)
    let c : F := e.repr ((A : V ≃ₗ[F] V) (e i)) i
    have hAi : (A : V ≃ₗ[F] V) (e i) = c • e i := by
      conv_lhs => rw [← e.sum_repr ((A : V ≃ₗ[F] V) (e i))]
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        rw [hcoeff0 k hki, zero_smul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    obtain ⟨gA, hgA⟩ := A.2
    have hQA : Q ((A : V ≃ₗ[F] V) (e i)) = Q (e i) := by
      rw [← hgA]
      exact spinHom_preserves_Q Q hQ gA (e i)
    rw [hAi, QuadraticMap.map_smul, he1 i, smul_eq_mul, mul_one] at hQA
    exact ⟨c, mul_self_eq_one_iff.mp hQA, hAi⟩
  have hsame : ∀ i j : Fin (2 * m), i ≠ j →
      e.repr ((A : V ≃ₗ[F] V) (e i)) i = e.repr ((A : V ≃ₗ[F] V) (e j)) j := by
    intro i j hij
    have hkl : ∃ k l : Fin (2 * m), k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
      have hk_ne : (Finset.univ \ ({i, j} : Finset (Fin (2 * m)))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have hsub : (Finset.univ : Finset (Fin (2 * m))) ⊆ {i, j} :=
          Finset.sdiff_eq_empty_iff_subset.mp h0
        have := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨k, hk⟩ := hk_ne
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hk
      have hl_ne : (Finset.univ \ ({i, j, k} : Finset (Fin (2 * m)))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have hsub : (Finset.univ : Finset (Fin (2 * m))) ⊆ {i, j, k} :=
          Finset.sdiff_eq_empty_iff_subset.mp h0
        have h3 : ({i, j, k} : Finset (Fin (2 * m))).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (by
            have := Finset.card_le_two (a := j) (b := k); omega)
        have := (Finset.card_le_card hsub).trans h3
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨l, hl⟩ := hl_ne
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hl
      exact ⟨k, l, Ne.symm hl.2.2, hk.1, hk.2, hl.1, hl.2.1⟩
    obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := hkl
    let v₁ : V := e i + e j
    let v₂ : V := e k + e l
    have hv₁Q : Q v₁ = 2 := by
      rw [two_mul_associated_add, he1, he1, heorth i j hij]
      ring
    have hv₂Q : Q v₂ = 2 := by
      rw [two_mul_associated_add, he1, he1, heorth k l hkl]
      ring
    have hv₁₂_prod : Q (⅟(2 : F) • v₁) * Q v₂ = 1 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, hv₁Q, hv₂Q]
      have h2 := mul_invOf_self (2 : F)
      calc (⅟(2 : F) * ⅟(2 : F)) * 2 * 2 = (⅟(2 : F) * 2) * (⅟(2 : F) * 2) := by ring
        _ = 1 * 1 := by rw [mul_comm (⅟(2 : F)) 2, h2]
        _ = 1 := one_mul 1
    let g₁₂ : spinGroup Q := ⟨ι Q (⅟(2 : F) • v₁) * ι Q v₂,
      pair_mem_spinGroup Q _ _ hv₁₂_prod⟩
    let S₁₂ : omegaGroup Q hQ := ⟨spinHom Q hQ g₁₂, g₁₂, rfl⟩
    have hS_apply : ∀ y : V, (S₁₂ : V ≃ₗ[F] V) y = reflVec Q (⅟(2 : F) • v₁) (reflVec Q v₂ y) :=
      fun y => spinHom_pair_eq Q hQ _ _ hv₁₂_prod y
    have hBv₁₂ : QuadraticMap.associated Q v₂ v₁ = 0 := by
      simp [v₁, v₂, heorth k i hki, heorth k j hkj, heorth l i hli, heorth l j hlj]
    have hSv₁ : (S₁₂ : V ≃ₗ[F] V) v₁ = -v₁ := by
      rw [hS_apply, reflVec_orth Q hBv₁₂]
      have hq : Q (⅟(2 : F) • v₁) = ⅟(2 : F) := by
        rw [QuadraticMap.map_smul, smul_eq_mul, hv₁Q]
        have h2 := mul_invOf_self (2 : F)
        calc ⅟(2 : F) * ⅟(2 : F) * 2 = ⅟(2 : F) * (2 * ⅟(2 : F)) := by ring
          _ = ⅟(2 : F) := by rw [h2, mul_one]
      have hb : QuadraticMap.associated Q (⅟(2 : F) • v₁) v₁ = 1 := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, QuadraticMap.associated_eq_self_apply,
          hv₁Q, mul_comm, mul_invOf_self]
      simp only [reflVec, hq, hb, mul_one]
      have hdiv : (2 : F) / ⅟(2 : F) = 4 := by
        have h2 := mul_invOf_self (2 : F)
        rw [div_eq_mul_inv]
        have hinv : (⅟(2 : F))⁻¹ = 2 := inv_eq_of_mul_eq_one_left h2
        rw [hinv]; norm_num
      rw [hdiv, smul_smul]
      have h42 : (4 : F) * ⅟(2 : F) = 2 := by
        have h2 := mul_invOf_self (2 : F)
        calc (4 : F) * ⅟(2 : F) = 2 * (2 * ⅟(2 : F)) := by ring
          _ = 2 := by rw [h2, mul_one]
      rw [h42, two_smul]
      abel
    have hSA : (S₁₂ : V ≃ₗ[F] V) ((A : V ≃ₗ[F] V) v₁) = -((A : V ≃ₗ[F] V) v₁) := by
      have hcomm := (Subgroup.mem_center_iff.mp hA) S₁₂
      have := congrArg (fun (f : omegaGroup Q hQ) => (f : V ≃ₗ[F] V) v₁) hcomm
      change (S₁₂ : V ≃ₗ[F] V) ((A : V ≃ₗ[F] V) v₁) =
        (A : V ≃ₗ[F] V) ((S₁₂ : V ≃ₗ[F] V) v₁) at this
      rw [this, hSv₁, map_neg]
    obtain ⟨ci, _, hAi⟩ := hA_diag i
    obtain ⟨cj, _, hAj⟩ := hA_diag j
    have hci : ci = e.repr ((A : V ≃ₗ[F] V) (e i)) i := by
      rw [hAi]; simp [e.repr_self]
    have hcj : cj = e.repr ((A : V ≃ₗ[F] V) (e j)) j := by
      rw [hAj]; simp [e.repr_self]
    have hAv₁ : (A : V ≃ₗ[F] V) v₁ = ci • e i + cj • e j := by
      simp [v₁, hAi, hAj]
    have hSA_eval : (S₁₂ : V ≃ₗ[F] V) (ci • e i + cj • e j) = (-cj) • e i + (-ci) • e j := by
      rw [hS_apply]
      have hB2 : QuadraticMap.associated Q v₂ (ci • e i + cj • e j) = 0 := by
        simp [v₂, heorth k i hki, heorth k j hkj, heorth l i hli, heorth l j hlj]
      rw [reflVec_orth Q hB2]
      have hq : Q (⅟(2 : F) • v₁) = ⅟(2 : F) := by
        rw [QuadraticMap.map_smul, smul_eq_mul, hv₁Q]
        calc ⅟(2 : F) * ⅟(2 : F) * 2 = ⅟(2 : F) * (2 * ⅟(2 : F)) := by ring
          _ = ⅟(2 : F) := by rw [mul_invOf_self, mul_one]
      have hb : QuadraticMap.associated Q (⅟(2 : F) • v₁) (ci • e i + cj • e j) =
          ⅟(2 : F) * (ci + cj) := by
        simp only [v₁, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
          QuadraticMap.associated_eq_self_apply, he1, heorth i j hij, heorth j i hij.symm,
          add_zero, zero_add, mul_one]
        ring
      simp only [reflVec, hq, hb]
      have hcoef : (2 * (⅟(2 : F) * (ci + cj)) / ⅟(2 : F)) • (⅟(2 : F) • v₁) =
          (ci + cj) • (e i + e j) := by
        rw [smul_smul]
        have h2 := mul_invOf_self (2 : F)
        have hval : (2 * (⅟(2 : F) * (ci + cj)) / ⅟(2 : F)) * ⅟(2 : F) = ci + cj := by
          rw [div_mul_cancel₀ _ (by intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2)]
          calc 2 * (⅟(2 : F) * (ci + cj)) = (2 * ⅟(2 : F)) * (ci + cj) := by ring
            _ = ci + cj := by rw [h2, one_mul]
        rw [hval]
      rw [hcoef]
      module
    rw [hAv₁, hSA_eval] at hSA
    have heq_i := congrArg (fun v => e.repr v i) hSA
    simp only [map_neg, map_add, map_smul, e.repr_self, Finsupp.coe_neg, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, mul_one, mul_zero,
      add_zero] at heq_i
    rw [← hci, ← hcj]
    exact neg_inj.mp heq_i.symm
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  obtain ⟨c, hc, hAi0⟩ := hA_diag i0
  have hAe : ∀ i : Fin (2 * m), (A : V ≃ₗ[F] V) (e i) = c • e i := by
    intro i
    obtain ⟨ci, _, hAi⟩ := hA_diag i
    by_cases hii : i = i0
    · subst hii; exact hAi0
    · have hci0 : ci = c := by
        have := hsame i i0 hii
        rw [hAi, hAi0] at this
        simpa [e.repr_self] using this
      rw [hAi, hci0]
  rcases hc with rfl | rfl
  · left
    exact LinearEquiv.ext fun v => by
      rw [← e.sum_repr v, map_sum]
      simp_rw [map_smul, hAe, one_smul]
      rfl
  · right
    intro v
    rw [← e.sum_repr v, map_sum]
    simp_rw [map_smul, hAe, neg_one_smul, smul_neg, Finset.sum_neg_distrib]

private lemma center_spin_eq {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    {m : ℕ} (hm : 3 ≤ m)
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0) :
    let hm1 : (-1 : CliffordAlgebra Q) ∈ spinGroup Q := spinGroup_neg_one_mem hm e he1 heorth
    let neg1 : spinGroup Q := ⟨-1, hm1⟩
    let z : spinGroup Q := ⟨zVal e, zVal_mem_spinGroup e he1⟩
    ∀ g : spinGroup Q, g ∈ Subgroup.center (spinGroup Q) ↔
      (g = 1 ∨ g = neg1 ∨ g = z ∨ g = neg1 * z) := by
  intro hm1 neg1 z g
  constructor
  · intro hg
    have hg_om : (⟨spinHom Q hQ g, g, rfl⟩ : omegaGroup Q hQ) ∈
        Subgroup.center (omegaGroup Q hQ) := by
      rw [Subgroup.mem_center_iff]
      rintro ⟨B, gB, rfl⟩
      ext v
      have := congrArg (fun x : spinGroup Q => spinHom Q hQ x v)
        ((Subgroup.mem_center_iff.mp hg) gB)
      simpa [map_mul] using this
    rcases center_omega_eq Q hQ hm e he1 heorth _ hg_om with h1 | hm_id
    · have hker : spinHom Q hQ g = 1 := h1
      rcases ker_spinHom_eq Q hQ hm e he1 heorth g hker with h | h
      · left; exact Subtype.ext h
      · right; left; exact Subtype.ext h
    · have hzg : spinHom Q hQ (z⁻¹ * g) = 1 := by
        rw [map_mul, map_inv]
        ext v
        have hzv : spinHom Q hQ z v = -v := spinHom_zVal hQ e he1 heorth v
        have hgv : spinHom Q hQ g v = -v := hm_id v
        have hzinv : (spinHom Q hQ z)⁻¹ (-v) = v := by
          have := congrArg (fun w => (spinHom Q hQ z)⁻¹ w) hzv
          simpa using this.symm
        simp [hgv, hzinv]
      rcases ker_spinHom_eq Q hQ hm e he1 heorth (z⁻¹ * g) hzg with h | h
      · right; right; left
        have hz1 : z⁻¹ * g = 1 := Subtype.ext h
        exact (eq_of_inv_mul_eq_one hz1).symm
      · right; right; right
        have hzn : z⁻¹ * g = neg1 := Subtype.ext h
        have hg_eq : g = z * neg1 := eq_mul_of_inv_mul_eq hzn
        rw [hg_eq]
        ext1
        simp [neg1]
  · rintro (rfl | rfl | rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro y; ext1; simp [neg1]
    · rw [Subgroup.mem_center_iff]
      intro y; ext1
      simp only [Submonoid.coe_mul, z]
      exact zVal_comm_even e he1 heorth (spinGroup.mem_even y.2)
    · rw [Subgroup.mem_center_iff]
      intro y; ext1
      have hc := zVal_comm_even e he1 heorth (spinGroup.mem_even y.2)
      simp only [Submonoid.coe_mul, neg1, z, neg_mul, one_mul, mul_neg]
      rw [hc]

private lemma evenList_exists_unit_and_norm {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) :
    ∀ (L : List (V × V)), (∀ p ∈ L, Q p.1 ≠ 0 ∧ Q p.2 ≠ 0) →
      ∃ u : (CliffordAlgebra Q)ˣ,
        (u : CliffordAlgebra Q) = (L.map (fun p => ι Q p.1 * ι Q p.2)).prod ∧
        u ∈ lipschitzGroup Q ∧
        (u : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q ∧
        ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q ∧
        star (u : CliffordAlgebra Q) * (u : CliffordAlgebra Q) =
          algebraMap F (CliffordAlgebra Q) (L.map (fun p => Q p.1 * Q p.2)).prod := by
  intro L hL
  induction L with
  | nil =>
    refine ⟨1, by simp, Subgroup.one_mem _, Subalgebra.one_mem _, Subalgebra.one_mem _, by simp⟩
  | cons p t ih =>
    have hp := hL p List.mem_cons_self
    obtain ⟨ut, hut_val, hut_lip, hut_ev, hut_inv_ev, hut_star⟩ :=
      ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    let up : (CliffordAlgebra Q)ˣ := unitOfVector Q p.1 hp.1 * unitOfVector Q p.2 hp.2
    have hup_lip : up ∈ lipschitzGroup Q :=
      Subgroup.mul_mem _ (unitOfVector_mem_lipschitz Q p.1 hp.1)
        (unitOfVector_mem_lipschitz Q p.2 hp.2)
    have hup_ev : (up : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q := by
      change (up : CliffordAlgebra Q) ∈ (CliffordAlgebra.even Q).toSubmodule
      rw [CliffordAlgebra.even_toSubmodule]
      exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q p.1 p.2
    have hup_inv_ev : ((up⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q := by
      have hinv : ((up⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
          (Q p.1 * Q p.2)⁻¹ • star (up : CliffordAlgebra Q) := by
        have hmul : ((Q p.1 * Q p.2)⁻¹ • star (up : CliffordAlgebra Q)) *
            (up : CliffordAlgebra Q) = 1 := by
          change ((Q p.1 * Q p.2)⁻¹ • star (ι Q p.1 * ι Q p.2)) * (ι Q p.1 * ι Q p.2) = 1
          rw [smul_mul_assoc, star_ι_mul_ι, Algebra.algebraMap_eq_smul_one, smul_smul,
            inv_mul_cancel₀ (mul_ne_zero hp.1 hp.2), one_smul]
        calc ((up⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
            = 1 * ((up⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := (one_mul _).symm
          _ = ((Q p.1 * Q p.2)⁻¹ • star (up : CliffordAlgebra Q)) * (up : CliffordAlgebra Q) *
                ((up⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by rw [hmul]
          _ = (Q p.1 * Q p.2)⁻¹ • star (up : CliffordAlgebra Q) := by
                rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      change ((up⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q
      rw [hinv]
      exact Subalgebra.smul_mem _ (star_mem_even Q hup_ev) _
    refine ⟨up * ut, ?_, Subgroup.mul_mem _ hup_lip hut_lip,
      Subalgebra.mul_mem _ hup_ev hut_ev, ?_, ?_⟩
    · simp only [Units.val_mul, List.map_cons, List.prod_cons, hut_val]
      rfl
    · rw [mul_inv_rev, Units.val_mul]
      exact Subalgebra.mul_mem _ hut_inv_ev hup_inv_ev
    · simp only [Units.val_mul, List.map_cons, List.prod_cons, star_mul]
      calc star (ut : CliffordAlgebra Q) * star (up : CliffordAlgebra Q) *
            ((up : CliffordAlgebra Q) * (ut : CliffordAlgebra Q))
          = star (ut : CliffordAlgebra Q) *
              (star (up : CliffordAlgebra Q) * (up : CliffordAlgebra Q)) *
              (ut : CliffordAlgebra Q) := by noncomm_ring
        _ = (Q p.1 * Q p.2) •
              (star (ut : CliffordAlgebra Q) * (ut : CliffordAlgebra Q)) := by
              change star (ut : CliffordAlgebra Q) *
                (star (ι Q p.1 * ι Q p.2) * (ι Q p.1 * ι Q p.2)) *
                (ut : CliffordAlgebra Q) = _
              rw [star_ι_mul_ι, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
                smul_mul_assoc]
        _ = algebraMap F (CliffordAlgebra Q)
              (Q p.1 * Q p.2 * (t.map (fun q => Q q.1 * Q q.2)).prod) := by
              rw [hut_star, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                smul_smul]

private lemma exists_anisotropic_mem_of_separating {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (W : Submodule F V)
    (hW : (QuadraticMap.associated (R := F) (Q.comp W.subtype)).SeparatingLeft)
    (hpos : 0 < Module.finrank F W) :
    ∃ u ∈ W, Q u ≠ 0 := by
  have : Nontrivial W := Module.finrank_pos_iff.mp hpos
  obtain ⟨⟨x, hxW⟩, hx0⟩ := exists_ne (0 : W)
  by_cases hQx : Q x ≠ 0
  · exact ⟨x, hxW, hQx⟩
  · push Not at hQx
    have hex : ∃ y : W, QuadraticMap.associated (Q.comp W.subtype) ⟨x, hxW⟩ y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx0 (hW ⟨x, hxW⟩ hall)
    obtain ⟨⟨y, hyW⟩, hy⟩ := hex
    by_cases hQy : Q y ≠ 0
    · exact ⟨y, hyW, hQy⟩
    · push Not at hQy
      refine ⟨x + y, W.add_mem hxW hyW, ?_⟩
      rw [two_mul_associated_add, hQx, hQy, zero_add, zero_add]
      have hy' : QuadraticMap.associated Q x y ≠ 0 := by
        simpa [QuadraticMap.associated_comp] using hy
      exact mul_ne_zero (two_ne_zero_of_invertible F) hy'

private lemma omega_sq_neg_one_imp_isSquare_pow_two {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
    {m : ℕ} (_hm : 3 ≤ m) (hdim : Module.finrank F V = 2 * m)
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (g : spinGroup Q) (hg : ∀ v : V, spinHom Q hQ g (spinHom Q hQ g v) = -v) :
    IsSquare ((2 : F) ^ m) := by
  let B := spinHom Q hQ g
  have hBQ : ∀ v, Q (B v) = Q v := fun v => spinHom_preserves_Q Q hQ g v
  have hBassoc : ∀ x y, QuadraticMap.associated Q (B x) (B y) = QuadraticMap.associated Q x y :=
    fun x y => spinHom_preserves_associated Q hQ g x y
  have hBB : ∀ v, B (B v) = -v := hg
  have hind : ∀ (k : ℕ) (W : Submodule F V),
      Module.finrank F W = 2 * k →
      (∀ w ∈ W, B w ∈ W) →
      (QuadraticMap.associated (R := F) (Q.comp W.subtype)).SeparatingLeft →
      ∃ (L : List (V × V)) (hL : ∀ p ∈ L, Q p.1 ≠ 0 ∧ Q p.2 ≠ 0) (c : Fˣ),
        (L.map (fun p => Q p.1 * Q p.2)).prod = (2 : F) ^ k * (c : F) ^ 2 ∧
        ∃ u : (CliffordAlgebra Q)ˣ,
          (u : CliffordAlgebra Q) = (L.map (fun p => ι Q p.1 * ι Q p.2)).prod ∧
          u ∈ lipschitzGroup Q ∧
          (u : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q ∧
          ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q ∧
          (∀ v ∈ W, (u : CliffordAlgebra Q) * ι Q v *
            ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q (B v)) ∧
          (∀ v : V, (∀ w ∈ W, QuadraticMap.associated Q w v = 0) →
            (u : CliffordAlgebra Q) * ι Q v *
              ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q v) := by
    intro k
    induction k with
    | zero =>
      intro W hWdim _ _
      have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      refine ⟨[], fun _ h => (List.not_mem_nil h).elim, 1, by simp, 1, by simp,
        Subgroup.one_mem _, Subalgebra.one_mem _, Subalgebra.one_mem _, ?_, ?_⟩
      · intro v hv
        rw [hWbot, Submodule.mem_bot] at hv
        subst hv; simp
      · intro v _; simp
    | succ j ih =>
      intro W hWdim hBW hWsep
      have hpos : 0 < Module.finrank F W := by omega
      obtain ⟨u₀, hu₀W, hu₀Q⟩ := exists_anisotropic_mem_of_separating Q W hWsep hpos
      let u₁ : V := B u₀
      have hu₁W : u₁ ∈ W := hBW u₀ hu₀W
      have hu₁Q : Q u₁ = Q u₀ := hBQ u₀
      have h01 : QuadraticMap.associated Q u₀ u₁ = 0 := by
        have h1 : QuadraticMap.associated Q u₀ u₁ = QuadraticMap.associated Q (B u₀) (B u₁) :=
          (hBassoc u₀ u₁).symm
        have hBB0 : B u₁ = -u₀ := hBB u₀
        rw [hBB0, map_neg] at h1
        have h2 : QuadraticMap.associated Q u₁ u₀ = QuadraticMap.associated Q u₀ u₁ :=
          (QuadraticMap.associated_isSymm (S := F) Q u₀ u₁).symm
        rw [h2] at h1
        have h2z : (2 : F) * QuadraticMap.associated Q u₀ u₁ = 0 := by linear_combination h1
        exact (mul_eq_zero.mp h2z).resolve_left (two_ne_zero_of_invertible F)
      have h10 : QuadraticMap.associated Q u₁ u₀ = 0 :=
        (QuadraticMap.associated_isSymm (S := F) Q u₀ u₁).symm.trans h01
      let H : Submodule F V := Submodule.span F {u₀, u₁}
      let W' : Submodule F V := W ⊓ orthCompl2 Q u₀ u₁
      have hHW : H ≤ W := by
        rw [Submodule.span_le]
        intro x hx
        rcases hx with rfl | rfl <;> assumption
      have hH_lin : LinearIndependent F ![u₀, u₁] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hB0 : QuadraticMap.associated Q u₀ (∑ l : Fin 2, c l • ![u₀, u₁] l) = 0 := by
          rw [hc, map_zero]
        have hB1 : QuadraticMap.associated Q u₁ (∑ l : Fin 2, c l • ![u₀, u₁] l) = 0 := by
          rw [hc, map_zero]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
          smul_eq_mul, QuadraticMap.associated_eq_self_apply, h01, h10, hu₁Q, mul_zero,
          add_zero, zero_add] at hB0 hB1
        fin_cases i
        · exact (mul_eq_zero.mp hB0).resolve_right hu₀Q
        · exact (mul_eq_zero.mp hB1).resolve_right hu₀Q
      have hH_dim : Module.finrank F H = 2 := by
        have hsp : H = Submodule.span F (Set.range ![u₀, u₁]) := by
          simp [H, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
        rw [hsp, finrank_span_eq_card hH_lin]
        simp
      have hH_split : ∀ x ∈ W, ∃ h ∈ H, ∃ w' ∈ W', x = h + w' := by
        intro x hxW
        let a : F := QuadraticMap.associated Q u₀ x / Q u₀
        let b : F := QuadraticMap.associated Q u₁ x / Q u₀
        let h : V := a • u₀ + b • u₁
        have hhH : h ∈ H := Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        refine ⟨h, hhH, x - h, ⟨W.sub_mem hxW (hHW hhH), ?_, ?_⟩, by abel⟩
        · simp [h, QuadraticMap.associated_eq_self_apply, h01, a, div_mul_cancel₀ _ hu₀Q]
        · simp [h, QuadraticMap.associated_eq_self_apply, h10, hu₁Q, b, div_mul_cancel₀ _ hu₀Q]
      have hHW'_disj : Disjoint H W' := by
        rw [disjoint_iff, eq_bot_iff]
        intro x hx
        rw [Submodule.mem_inf] at hx
        rcases hx with ⟨hxH, hxW'⟩
        rw [Submodule.mem_span_pair] at hxH
        obtain ⟨a, b, rfl⟩ := hxH
        have h1 : QuadraticMap.associated Q u₀ (a • u₀ + b • u₁) = 0 := hxW'.2.1
        have h2 : QuadraticMap.associated Q u₁ (a • u₀ + b • u₁) = 0 := hxW'.2.2
        simp only [map_add, map_smul, smul_eq_mul, QuadraticMap.associated_eq_self_apply,
          h01, h10, hu₁Q, mul_zero, add_zero, zero_add] at h1 h2
        rw [(mul_eq_zero.mp h1).resolve_right hu₀Q, (mul_eq_zero.mp h2).resolve_right hu₀Q]
        simp
      have hHW'_sup : H ⊔ W' = W := by
        apply le_antisymm
        · exact sup_le hHW inf_le_left
        · intro x hx
          obtain ⟨h, hh, w', hw', rfl⟩ := hH_split x hx
          exact Submodule.add_mem _ (Submodule.mem_sup_left hh) (Submodule.mem_sup_right hw')
      have hW'_dim : Module.finrank F W' = 2 * j := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq H W'
        rw [hHW'_sup, hHW'_disj.eq_bot, finrank_bot, add_zero, hWdim, hH_dim] at hmod
        omega
      have hBW' : ∀ w ∈ W', B w ∈ W' := by
        intro w hw
        refine ⟨hBW w hw.1, ?_, ?_⟩
        · calc QuadraticMap.associated Q u₀ (B w)
              = QuadraticMap.associated Q (B u₀) (B (B w)) := (hBassoc u₀ (B w)).symm
            _ = QuadraticMap.associated Q u₁ (-w) := by rw [hBB w]
            _ = -QuadraticMap.associated Q u₁ w := map_neg _ _
            _ = 0 := by rw [hw.2.2, neg_zero]
        · calc QuadraticMap.associated Q u₁ (B w)
              = QuadraticMap.associated Q (B u₁) (B (B w)) := (hBassoc u₁ (B w)).symm
            _ = QuadraticMap.associated Q (-u₀) (-w) := by rw [hBB u₀, hBB w]
            _ = QuadraticMap.associated Q u₀ w := by simp
            _ = 0 := hw.2.1
      have hW'_sep : (QuadraticMap.associated (R := F) (Q.comp W'.subtype)).SeparatingLeft := by
        intro ⟨x, hxW'⟩ hx
        ext1
        have hxW : x ∈ W := hxW'.1
        have hW_zero : ∀ y ∈ W, QuadraticMap.associated Q x y = 0 := by
          intro y hyW
          obtain ⟨h, hhH, w', hw'W', rfl⟩ := hH_split y hyW
          have hxh : QuadraticMap.associated Q x h = 0 := by
            rw [Submodule.mem_span_pair] at hhH
            obtain ⟨a, b, rfl⟩ := hhH
            have h0' := (QuadraticMap.associated_isSymm (S := F) Q u₀ x).symm.trans hxW'.2.1
            have h1' := (QuadraticMap.associated_isSymm (S := F) Q u₁ x).symm.trans hxW'.2.2
            simp [h0', h1']
          have hxw' : QuadraticMap.associated Q x w' = 0 := by
            simpa [QuadraticMap.associated_comp] using hx ⟨w', hw'W'⟩
          rw [map_add, hxh, hxw', add_zero]
        have h0 : (⟨x, hxW⟩ : W) = 0 := hWsep ⟨x, hxW⟩ fun ⟨y, hyW⟩ => by
          simpa [QuadraticMap.associated_comp] using hW_zero y hyW
        exact congrArg (fun z : W => (z : V)) h0
      obtain ⟨L', hL', c', hnorm', u', hu'_val, hu'_lip, hu'_ev, hu'_inv_ev, hu'_W', hu'_perp⟩ :=
        ih W' hW'_dim hBW' hW'_sep
      obtain ⟨hQdiff, hrefl0, hrefl1⟩ := reflVec_sub_pair Q u₀ u₁ hu₀Q hu₁Q h01
      have hdiff_nz : Q (u₀ - u₁) ≠ 0 := by
        rw [hQdiff]; exact mul_ne_zero (two_ne_zero_of_invertible F) hu₀Q
      let L : List (V × V) := (u₀, u₀ - u₁) :: L'
      have hL : ∀ p ∈ L, Q p.1 ≠ 0 ∧ Q p.2 ≠ 0 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hu₀Q, hdiff_nz⟩
        · exact hL' p hp'
      obtain ⟨u, hu_val, hu_lip, hu_ev, hu_inv_ev, _⟩ := evenList_exists_unit_and_norm Q L hL
      let cu₀ : Fˣ := Units.mk0 (Q u₀) hu₀Q
      refine ⟨L, hL, cu₀ * c', ?_, u, hu_val, hu_lip, hu_ev, hu_inv_ev, ?_, ?_⟩
      · simp only [L, List.map_cons, List.prod_cons, hQdiff, hnorm', Units.val_mul, cu₀,
          Units.val_mk0]
        ring
      · let us : (CliffordAlgebra Q)ˣ :=
          unitOfVector Q u₀ hu₀Q * unitOfVector Q (u₀ - u₁) hdiff_nz
        have hu_eq : u = us * u' := by
          ext1
          rw [hu_val, Units.val_mul, hu'_val]
          simp [L, us, unitOfVector]
        have hu_conj : ∀ y : V, (u : CliffordAlgebra Q) * ι Q y *
            ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
            ConjAct.toConjAct us • (ConjAct.toConjAct u' • ι Q y) := by
          intro y
          rw [← ConjAct.ofConjAct_toConjAct u, ← ConjAct.units_smul_def, hu_eq, map_mul, mul_smul]
        have hus_act : ∀ y : V, ConjAct.toConjAct us • ι Q y =
            ι Q (reflVec Q u₀ (reflVec Q (u₀ - u₁) y)) :=
          fun y => conj_pair_unitOfVector_ι Q u₀ (u₀ - u₁) hu₀Q hdiff_nz y
        have hu_act_W' : ∀ y ∈ W', (u : CliffordAlgebra Q) * ι Q y *
            ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q (B y) := by
          intro y hyW'
          rw [hu_conj]
          have hu'y : ConjAct.toConjAct u' • ι Q y = ι Q (B y) := by
            rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
            exact hu'_W' y hyW'
          rw [hu'y, hus_act]
          have hByW' : B y ∈ W' := hBW' y hyW'
          have hBdiff : QuadraticMap.associated Q (u₀ - u₁) (B y) = 0 := by
            simp [LinearMap.sub_apply, hByW'.2.1, hByW'.2.2]
          rw [reflVec_orth Q hBdiff, reflVec_orth Q hByW'.2.1]
        have hu_act_H : ∀ y ∈ H, (u : CliffordAlgebra Q) * ι Q y *
            ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q (B y) := by
          intro y hyH
          have hy_orth_W' : ∀ w ∈ W', QuadraticMap.associated Q w y = 0 := by
            intro w hwW'
            rw [Submodule.mem_span_pair] at hyH
            obtain ⟨a, b, rfl⟩ := hyH
            have h0' := (QuadraticMap.associated_isSymm (S := F) Q u₀ w).symm.trans hwW'.2.1
            have h1' := (QuadraticMap.associated_isSymm (S := F) Q u₁ w).symm.trans hwW'.2.2
            simp [h0', h1']
          rw [hu_conj]
          have hu'y : ConjAct.toConjAct u' • ι Q y = ι Q y := by
            rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
            exact hu'_perp y hy_orth_W'
          rw [hu'y, hus_act]
          rw [Submodule.mem_span_pair] at hyH
          obtain ⟨a, b, rfl⟩ := hyH
          have hlin_refl : ∀ c₁ c₂ : F,
              reflVec Q u₀ (reflVec Q (u₀ - u₁) (c₁ • u₀ + c₂ • u₁)) =
              c₁ • reflVec Q u₀ (reflVec Q (u₀ - u₁) u₀) +
              c₂ • reflVec Q u₀ (reflVec Q (u₀ - u₁) u₁) := by
            intro c₁ c₂
            simp only [reflVec, map_add, map_sub, map_smul, smul_eq_mul]
            module
          rw [hlin_refl, hrefl0, hrefl1]
          simp only [map_add, map_smul, u₁, hBB u₀]
        intro v hvW
        obtain ⟨h, hhH, w', hw'W', rfl⟩ := hH_split v hvW
        rw [map_add, mul_add, add_mul, map_add, map_add, hu_act_H h hhH, hu_act_W' w' hw'W']
      · intro v hv_perp
        have hu_eq : u = (unitOfVector Q u₀ hu₀Q * unitOfVector Q (u₀ - u₁) hdiff_nz) * u' := by
          ext1
          rw [hu_val, Units.val_mul, hu'_val]
          simp [L, unitOfVector]
        have hv0 : QuadraticMap.associated Q u₀ v = 0 := hv_perp u₀ hu₀W
        have hv1 : QuadraticMap.associated Q u₁ v = 0 := hv_perp u₁ hu₁W
        have hvd : QuadraticMap.associated Q (u₀ - u₁) v = 0 := by
          simp [LinearMap.sub_apply, hv0, hv1]
        have hvp' : ∀ w ∈ W', QuadraticMap.associated Q w v = 0 :=
          fun w hw => hv_perp w hw.1
        change (u : CliffordAlgebra Q) * ι Q v *
          ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q v
        rw [← ConjAct.ofConjAct_toConjAct u, ← ConjAct.units_smul_def, hu_eq, map_mul, mul_smul]
        have hu'v : ConjAct.toConjAct u' • ι Q v = ι Q v := by
          rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
          exact hu'_perp v hvp'
        rw [hu'v, conj_pair_unitOfVector_ι, reflVec_orth Q hvd, reflVec_orth Q hv0]
  have htop_dim : Module.finrank F (⊤ : Submodule F V) = 2 * m := by
    rw [finrank_top, hdim]
  have htop_sep : (QuadraticMap.associated (R := F)
      (Q.comp (⊤ : Submodule F V).subtype)).SeparatingLeft := by
    intro ⟨x, _⟩ hx
    ext1
    apply hQ
    intro y
    simpa [QuadraticMap.associated_comp] using hx ⟨y, Submodule.mem_top⟩
  obtain ⟨L, hL, c, hnorm, u, hu_val, _, hu_ev, hu_inv_ev, hu_top, _⟩ :=
    hind m (⊤ : Submodule F V) htop_dim (fun _ _ => Submodule.mem_top) htop_sep
  obtain ⟨u₂, hu₂_val, _, _, _, hu₂_star⟩ := evenList_exists_unit_and_norm Q L hL
  have hu_eq2 : (u : CliffordAlgebra Q) = (u₂ : CliffordAlgebra Q) := hu_val.trans hu₂_val.symm
  let q : (CliffordAlgebra Q)ˣ := u⁻¹ * spinGroup.toUnits g
  have hq_ev : (q : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q := by
    rw [Units.val_mul]
    exact Subalgebra.mul_mem _ hu_inv_ev (spinGroup.mem_even g.2)
  have hq_comm : ∀ v : V, ι Q v * (q : CliffordAlgebra Q) = (q : CliffordAlgebra Q) * ι Q v := by
    intro v
    have huv : (u : CliffordAlgebra Q) * ι Q v *
        ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q (B v) :=
      hu_top v Submodule.mem_top
    have huv' : ι Q v * ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
        ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q (B v) := by
      have := congrArg (((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ·) huv
      simpa [mul_assoc, ← Units.val_mul] using this
    calc ι Q v * (q : CliffordAlgebra Q)
        = (ι Q v * ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) *
            (g : CliffordAlgebra Q) := by rw [Units.val_mul, mul_assoc]; rfl
      _ = ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            (ι Q (B v) * (g : CliffordAlgebra Q)) := by rw [huv', mul_assoc]
      _ = ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((g : CliffordAlgebra Q) * ι Q v) := by rw [spinHom_mul_comm Q hQ g v]
      _ = (q : CliffordAlgebra Q) * ι Q v := by rw [Units.val_mul, ← mul_assoc]; rfl
  obtain ⟨r, hr⟩ := mem_range_algebraMap_of_comm_ι Q e he1 heorth hq_ev hq_comm
  have hg_eq : (g : CliffordAlgebra Q) = algebraMap F (CliffordAlgebra Q) r *
      (u : CliffordAlgebra Q) := by
    have := congrArg ((u : CliffordAlgebra Q) * ·) hr
    have huq : (u : CliffordAlgebra Q) * (q : CliffordAlgebra Q) = (g : CliffordAlgebra Q) := by
      change (u : CliffordAlgebra Q) * (((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        (g : CliffordAlgebra Q)) = _
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [huq, (Algebra.commutes r (u : CliffordAlgebra Q)).symm] at this
    exact this
  have hstar_g : star (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) = 1 :=
    spinGroup.star_mul_self_of_mem g.2
  rw [hg_eq, star_mul, star_algebraMap] at hstar_g
  have hstar_eq : star (u : CliffordAlgebra Q) *
      (algebraMap F (CliffordAlgebra Q) r * (algebraMap F (CliffordAlgebra Q) r *
        (u : CliffordAlgebra Q))) =
      algebraMap F (CliffordAlgebra Q) (r * r * (2 : F) ^ m * (c : F) ^ 2) := by
    calc star (u : CliffordAlgebra Q) *
          (algebraMap F (CliffordAlgebra Q) r * (algebraMap F (CliffordAlgebra Q) r *
            (u : CliffordAlgebra Q)))
        = algebraMap F (CliffordAlgebra Q) (r * r) *
            (star (u₂ : CliffordAlgebra Q) * (u₂ : CliffordAlgebra Q)) := by
            rw [hu_eq2, ← mul_assoc (algebraMap F (CliffordAlgebra Q) r)
              (algebraMap F (CliffordAlgebra Q) r) (u₂ : CliffordAlgebra Q), ← map_mul,
              ← mul_assoc, ← Algebra.commutes (r * r) (star (u₂ : CliffordAlgebra Q)), mul_assoc]
      _ = algebraMap F (CliffordAlgebra Q) (r * r * (2 : F) ^ m * (c : F) ^ 2) := by
            rw [hu₂_star, hnorm, ← map_mul]
            ring_nf
  rw [mul_assoc, hstar_eq, ← map_one (algebraMap F (CliffordAlgebra Q))] at hstar_g
  have h1eq : r * r * (2 : F) ^ m * (c : F) ^ 2 = 1 := algebraMap_injective_clifford Q hstar_g
  have hrc_ne : r * (c : F) ≠ 0 := by
    intro h0
    have : r * r * (2 : F) ^ m * (c : F) ^ 2 = (r * (c : F)) ^ 2 * (2 : F) ^ m := by ring
    rw [this, h0, zero_pow (by norm_num), zero_mul] at h1eq
    exact zero_ne_one h1eq
  have hr_ne : r ≠ 0 := left_ne_zero_of_mul hrc_ne
  have hc_ne : (c : F) ≠ 0 := c.ne_zero
  refine ⟨(r * (c : F))⁻¹, ?_⟩
  have hsq : (r * (c : F)) ^ 2 * (2 : F) ^ m = 1 := by linear_combination h1eq
  calc (2 : F) ^ m = (r * (c : F))⁻¹ * (r * (c : F))⁻¹ * ((r * (c : F)) ^ 2 * (2 : F) ^ m) := by
        field_simp [hr_ne, hc_ne]
    _ = (r * (c : F))⁻¹ * (r * (c : F))⁻¹ := by rw [hsq, mul_one]

private lemma commute_prod_sq {M : Type*} [Monoid M]
    (L : List M) (hcomm : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a) :
    L.prod * L.prod = (L.map (fun x => x * x)).prod := by
  have hcomm_prod : ∀ (a : M) (t : List M), (∀ b ∈ t, a * b = b * a) → a * t.prod = t.prod * a := by
    intro a t hat
    induction t with
    | nil => simp
    | cons x xs ih =>
      simp only [List.prod_cons]
      calc a * (x * xs.prod) = (a * x) * xs.prod := (mul_assoc _ _ _).symm
        _ = x * (a * xs.prod) := by rw [hat x List.mem_cons_self, mul_assoc]
        _ = x * xs.prod * a := by rw [ih fun b hb => hat b (List.mem_cons_of_mem _ hb), mul_assoc]
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons]
    have ha_t : a * t.prod = t.prod * a :=
      hcomm_prod a t fun b hb => hcomm a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
    calc (a * t.prod) * (a * t.prod)
        = a * (t.prod * a) * t.prod := by simp only [mul_assoc]
      _ = (a * a) * (t.prod * t.prod) := by rw [← ha_t]; simp only [mul_assoc]
      _ = (a * a) * (t.map (fun x => x * x)).prod := by
          rw [ih fun x hx y hy => hcomm x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]

private lemma exists_spin_sq_z_and_neg_z {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {m : ℕ} (hm : 3 ≤ m)
    (e : Module.Basis (Fin (2 * m)) F V) (he1 : ∀ i, Q (e i) = 1)
    (heorth : ∀ i j, i ≠ j → QuadraticMap.associated Q (e i) (e j) = 0)
    (hcond : Even m ∨ IsSquare (2 : F)) :
    let hm1 : (-1 : CliffordAlgebra Q) ∈ spinGroup Q := spinGroup_neg_one_mem hm e he1 heorth
    let neg1 : spinGroup Q := ⟨-1, hm1⟩
    let z : spinGroup Q := ⟨zVal e, zVal_mem_spinGroup e he1⟩
    (∃ g₁ : spinGroup Q, g₁ * g₁ = z) ∧ (∃ g₂ : spinGroup Q, g₂ * g₂ = neg1 * z) := by
  intro hm1 neg1 z
  have hzVal_eq_spin : ∀ g : spinGroup Q, (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) = zVal e →
      g * g = z := fun g h => Subtype.ext h
  have hnegzVal_eq_spin : ∀ g : spinGroup Q,
      (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) = -zVal e → g * g = neg1 * z :=
    fun g h => Subtype.ext (by simpa [neg1, z] using h)
  rcases hcond with ⟨t, rfl⟩ | ⟨r, hr⟩
  · have htpos : 1 ≤ t := by omega
    let mkBlock : Fin t → F → CliffordAlgebra Q := fun j sgn =>
      let i0 : Fin (2 * (t + t)) := ⟨4 * j.1, by omega⟩
      let i1 : Fin (2 * (t + t)) := ⟨4 * j.1 + 1, by omega⟩
      let i2 : Fin (2 * (t + t)) := ⟨4 * j.1 + 2, by omega⟩
      let i3 : Fin (2 * (t + t)) := ⟨4 * j.1 + 3, by omega⟩
      (ι Q (⅟(2 : F) • (e i0 - sgn • e i1)) * ι Q (e i0)) *
        (ι Q (e i2 - e i3) * ι Q (e i2))
    have hmkBlock_mem : ∀ j sgn, sgn = 1 ∨ sgn = -1 → mkBlock j sgn ∈ spinGroup Q := by
      intro j sgn hsgn
      dsimp only [mkBlock]
      apply quad_mem_spinGroup
      have h2inv : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
      have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
      have h01 : Q (⅟(2 : F) • (e ⟨4 * j.1, by omega⟩ - sgn • e ⟨4 * j.1 + 1, by omega⟩)) =
          ⅟(2 : F) := by
        rw [QuadraticMap.map_smul, sub_eq_add_neg, two_mul_associated_add,
          QuadraticMap.map_neg, QuadraticMap.map_smul, he1, he1, smul_eq_mul, smul_eq_mul,
          map_neg, map_smul, smul_eq_mul, heorth _ _ (by simp [Fin.ext_iff])]
        simp only [mul_zero, neg_zero, add_zero, hsq, mul_one]
        calc ⅟(2 : F) * ⅟(2 : F) * (1 + 1)
            = ⅟(2 : F) * (⅟(2 : F) * 2) := by rw [one_add_one_eq_two]; ring
          _ = ⅟(2 : F) := by rw [mul_comm (⅟(2 : F)) 2, h2inv, mul_one]
      have h23 : Q (e ⟨4 * j.1 + 2, by omega⟩ - e ⟨4 * j.1 + 3, by omega⟩) = 2 := by
        rw [sub_eq_add_neg, two_mul_associated_add, QuadraticMap.map_neg, he1, he1, map_neg,
          heorth _ _ (by simp [Fin.ext_iff])]
        ring
      rw [h01, he1, h23, he1, mul_one, mul_one, mul_comm (⅟(2 : F)) 2, h2inv]
    have hmkBlock_form : ∀ j sgn,
        mkBlock j sgn =
          ⅟(2 : F) • ((1 + sgn • pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩) *
            (1 + pairSpin e ⟨2 * j.1 + 1, by omega⟩)) := by
      intro j sgn
      dsimp only [mkBlock, pairSpin]
      let i0 : Fin (2 * (t + t)) := ⟨4 * j.1, by omega⟩
      let i1 : Fin (2 * (t + t)) := ⟨4 * j.1 + 1, by omega⟩
      let i2 : Fin (2 * (t + t)) := ⟨4 * j.1 + 2, by omega⟩
      let i3 : Fin (2 * (t + t)) := ⟨4 * j.1 + 3, by omega⟩
      have h10 : ι Q (e i1) * ι Q (e i0) = -(ι Q (e i0) * ι Q (e i1)) :=
        ι_e_mul_swap e heorth (by simp [i0, i1, Fin.ext_iff])
      have h32 : ι Q (e i3) * ι Q (e i2) = -(ι Q (e i2) * ι Q (e i3)) :=
        ι_e_mul_swap e heorth (by simp [i2, i3, Fin.ext_iff])
      have hleft : ι Q (⅟(2 : F) • (e i0 - sgn • e i1)) * ι Q (e i0) =
          ⅟(2 : F) • (1 + sgn • (ι Q (e i0) * ι Q (e i1))) := by
        rw [map_smul, map_sub, map_smul, smul_mul_assoc, sub_mul, ι_e_sq_one e he1,
          smul_mul_assoc, h10, smul_neg, sub_neg_eq_add]
      have hright : ι Q (e i2 - e i3) * ι Q (e i2) = 1 + ι Q (e i2) * ι Q (e i3) := by
        rw [map_sub, sub_mul, ι_e_sq_one e he1, h32, sub_neg_eq_add]
      have hi0 : i0 = ⟨2 * (⟨2 * j.1, by omega⟩ : Fin (t + t)).1, by omega⟩ := by
        ext; simp [i0]; omega
      have hi1 : i1 = ⟨2 * (⟨2 * j.1, by omega⟩ : Fin (t + t)).1 + 1, by omega⟩ := by
        ext; simp [i1]; omega
      have hi2 : i2 = ⟨2 * (⟨2 * j.1 + 1, by omega⟩ : Fin (t + t)).1, by omega⟩ := by
        ext; simp [i2]; omega
      have hi3 : i3 = ⟨2 * (⟨2 * j.1 + 1, by omega⟩ : Fin (t + t)).1 + 1, by omega⟩ := by
        ext; simp [i3]; omega
      rw [hleft, hright, smul_mul_assoc, hi0, hi1, hi2, hi3]
    have hmkBlock_sq : ∀ j sgn, sgn = 1 ∨ sgn = -1 →
        mkBlock j sgn * mkBlock j sgn =
          sgn • (pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩ *
            pairSpin e ⟨2 * j.1 + 1, by omega⟩) := by
      intro j sgn hsgn
      rw [hmkBlock_form]
      set p1 := pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩
      set p2 := pairSpin (Q := Q) e ⟨2 * j.1 + 1, by omega⟩
      have hcomm12 : p1 * p2 = p2 * p1 := pairSpin_comm e heorth _ _
      have hp1_sq : p1 * p1 = -1 := pairSpin_sq e he1 heorth _
      have hp2_sq : p2 * p2 = -1 := pairSpin_sq e he1 heorth _
      have hsq_sgn : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
      have h1p1 : (1 + sgn • p1) * (1 + sgn • p1) = (2 * sgn) • p1 := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
          hp1_sq]
        rw [smul_smul, hsq_sgn]
        module
      have h1p2 : (1 + p2) * (1 + p2) = (2 : F) • p2 := by
        simp only [add_mul, mul_add, one_mul, mul_one, hp2_sq]
        module
      have hcomm_factors : (1 + p2) * (1 + sgn • p1) = (1 + sgn • p1) * (1 + p2) := by
        simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, hcomm12]
        module
      have h2inv : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
      calc ⅟(2 : F) • ((1 + sgn • p1) * (1 + p2)) * (⅟(2 : F) • ((1 + sgn • p1) * (1 + p2)))
          = (⅟(2 : F) * ⅟(2 : F)) •
              (((1 + sgn • p1) * (1 + p2)) * ((1 + sgn • p1) * (1 + p2))) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = (⅟(2 : F) * ⅟(2 : F)) •
              (((1 + sgn • p1) * (1 + sgn • p1)) * ((1 + p2) * (1 + p2))) := by
              congr 1
              calc (1 + sgn • p1) * (1 + p2) * ((1 + sgn • p1) * (1 + p2))
                  = (1 + sgn • p1) * ((1 + p2) * (1 + sgn • p1)) * (1 + p2) := by noncomm_ring
                _ = (1 + sgn • p1) * ((1 + sgn • p1) * (1 + p2)) * (1 + p2) := by
                      rw [hcomm_factors]
                _ = (1 + sgn • p1) * (1 + sgn • p1) * ((1 + p2) * (1 + p2)) := by noncomm_ring
        _ = (⅟(2 : F) * ⅟(2 : F)) • (((2 * sgn) • p1) * ((2 : F) • p2)) := by
              rw [h1p1, h1p2]
        _ = sgn • (p1 * p2) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
              congr 1
              calc ⅟(2 : F) * ⅟(2 : F) * (2 * sgn) * 2
                  = (2 * ⅟(2 : F)) * (2 * ⅟(2 : F)) * sgn := by ring
                _ = sgn := by rw [h2inv, one_mul, one_mul]
    have hmkBlock_comm_pair : ∀ j sgn l,
        mkBlock j sgn * pairSpin (Q := Q) e l = pairSpin e l * mkBlock j sgn := by
      intro j sgn l
      rw [hmkBlock_form]
      have hc1 := pairSpin_comm e heorth ⟨2 * j.1, by omega⟩ l
      have hc2 := pairSpin_comm e heorth ⟨2 * j.1 + 1, by omega⟩ l
      simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one]
      congr 1
      rw [hc1, hc2, mul_assoc (pairSpin e ⟨2 * j.1, by omega⟩) (pairSpin e ⟨2 * j.1 + 1, by omega⟩)
        (pairSpin e l), hc2, ← mul_assoc (pairSpin e ⟨2 * j.1, by omega⟩) (pairSpin e l), hc1,
        mul_assoc]
    have hmkBlock_comm : ∀ j k sgn₁ sgn₂,
        mkBlock j sgn₁ * mkBlock k sgn₂ = mkBlock k sgn₂ * mkBlock j sgn₁ := by
      intro j k sgn₁ sgn₂
      rw [hmkBlock_form k sgn₂]
      simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
      rw [← mul_assoc (mkBlock j sgn₁) (pairSpin e ⟨2 * k.1, by omega⟩)
          (pairSpin e ⟨2 * k.1 + 1, by omega⟩),
        hmkBlock_comm_pair j sgn₁ ⟨2 * k.1, by omega⟩,
        mul_assoc (pairSpin e ⟨2 * k.1, by omega⟩) (mkBlock j sgn₁),
        hmkBlock_comm_pair j sgn₁ ⟨2 * k.1 + 1, by omega⟩]
      simp only [mul_assoc]
    have hz_pair : ((List.finRange t).map (fun j =>
        pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩ * pairSpin e ⟨2 * j.1 + 1, by omega⟩)).prod =
        zVal e := by
      dsimp only [zVal]
      have h_pair_range : ∀ k : ℕ, (hk : k ≤ t) →
          ((List.finRange k).map (fun j =>
            pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩ * pairSpin e ⟨2 * j.1 + 1, by omega⟩)).prod =
          ((List.finRange (k + k)).map (fun x => pairSpin (Q := Q) e ⟨x.1, by omega⟩)).prod := by
        intro k hk
        induction k with
        | zero => simp
        | succ k' ih =>
          have hfin1 : List.finRange (k' + 1) =
              (List.finRange k').map Fin.castSucc ++ [Fin.last k'] := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.getElem_finRange, List.getElem_append, List.length_map,
                List.length_finRange, List.getElem_singleton, Fin.ext_iff]
              split_ifs with hlt
              · simp
              · simp at hi1; simp; omega
          have h2a : List.finRange (k' + 1 + (k' + 1)) =
              (List.finRange (k' + k')).map (fun x => ⟨x.1, by omega⟩) ++
                [⟨2 * k', by omega⟩, ⟨2 * k' + 1, by omega⟩] := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              simp only [List.getElem_finRange, List.getElem_append, List.length_map,
                List.length_finRange, Fin.ext_iff]
              split_ifs with hlt
              · simp
              · have hge : k' + k' ≤ i := Nat.le_of_not_lt hlt
                have hlt' : i < k' + 1 + (k' + 1) := by simpa using hi1
                have : i = k' + k' ∨ i = k' + k' + 1 := by omega
                rcases this with rfl | rfl
                · simp [two_mul]
                · simp [show k' + k' + 1 - (k' + k') = 1 from by omega, two_mul]
          rw [hfin1, List.map_append, List.map_map, List.prod_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one]
          have hih := ih (by omega)
          have hleft_map : List.map ((fun j => pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩ *
              pairSpin e ⟨2 * j.1 + 1, by omega⟩) ∘ Fin.castSucc) (List.finRange k') =
              List.map (fun j => pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩ *
                pairSpin e ⟨2 * j.1 + 1, by omega⟩) (List.finRange k') := by
            refine List.map_congr_left fun j _ => rfl
          rw [hleft_map, hih, h2a, List.map_append, List.map_map, List.prod_append,
            List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
            List.prod_nil, mul_one]
          have hright_map : List.map ((fun x : Fin (k' + 1 + (k' + 1)) =>
              pairSpin (Q := Q) e ⟨x.1, by omega⟩) ∘
              fun x : Fin (k' + k') => ⟨x.1, by omega⟩) (List.finRange (k' + k')) =
              List.map (fun x : Fin (k' + k') => pairSpin (Q := Q) e ⟨x.1, by omega⟩)
                (List.finRange (k' + k')) := by
            refine List.map_congr_left fun j _ => rfl
          rw [hright_map]
          simp only [Fin.val_last]
      exact (h_pair_range t le_rfl).trans rfl
    classical
    have hprod_even : ∀ sgnFn : Fin t → F, (∀ j, sgnFn j = 1 ∨ sgnFn j = -1) →
        ∃ g : spinGroup Q, g * g = if ∏ j, sgnFn j = 1 then z else neg1 * z := by
      intro sgnFn hsgn
      let L : List (CliffordAlgebra Q) := (List.finRange t).map (fun j => mkBlock j (sgnFn j))
      have hL_mem : L.prod ∈ spinGroup Q := by
        have hmem : ∀ M : List (Fin t), (M.map (fun j => mkBlock j (sgnFn j))).prod ∈ spinGroup Q := by
          intro M
          induction M with
          | nil => exact Submonoid.one_mem _
          | cons a rest ih =>
            simp only [List.map_cons, List.prod_cons]
            exact Submonoid.mul_mem _ (hmkBlock_mem a (sgnFn a) (hsgn a)) ih
        exact hmem (List.finRange t)
      let g : spinGroup Q := ⟨L.prod, hL_mem⟩
      refine ⟨g, ?_⟩
      have hcomm : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a := by
        intro a ha b hb
        obtain ⟨ja, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨jb, _, rfl⟩ := List.mem_map.mp hb
        exact hmkBlock_comm ja jb (sgnFn ja) (sgnFn jb)
      have hsq : L.prod * L.prod =
          ((List.finRange t).map (fun j =>
            sgnFn j • (pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩ *
              pairSpin e ⟨2 * j.1 + 1, by omega⟩))).prod := by
        rw [commute_prod_sq L hcomm, List.map_map]
        congr 1
        refine List.map_congr_left fun j _ => hmkBlock_sq j (sgnFn j) (hsgn j)
      have hpull : ∀ M : List (Fin t),
          (M.map (fun j => sgnFn j • (pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩ *
            pairSpin e ⟨2 * j.1 + 1, by omega⟩))).prod =
          (M.map sgnFn).prod • (M.map (fun j =>
            pairSpin (Q := Q) e ⟨2 * j.1, by omega⟩ *
              pairSpin e ⟨2 * j.1 + 1, by omega⟩)).prod := by
        intro M
        induction M with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, smul_smul]
          rw [mul_comm (List.map sgnFn rest).prod (sgnFn a)]
      have hL_sq' : (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) =
          (∏ j : Fin t, sgnFn j) • zVal e := by
        change L.prod * L.prod = _
        rw [hsq, hpull, hz_pair]
        have hmp : (List.map sgnFn (List.finRange t)).prod = ∏ j : Fin t, sgnFn j :=
          (congrArg List.prod (List.ofFn_eq_map (f := sgnFn))).symm.trans (Fin.prod_ofFn sgnFn)
        rw [hmp]
      have hprod_pm : (∏ j : Fin t, sgnFn j) = 1 ∨ (∏ j : Fin t, sgnFn j) = -1 := by
        have : ∀ s : Finset (Fin t), (∏ j ∈ s, sgnFn j) = 1 ∨ (∏ j ∈ s, sgnFn j) = -1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => left; simp
          | @insert a rest ha ih =>
            rw [Finset.prod_insert ha]
            rcases hsgn a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
        exact this Finset.univ
      split_ifs with h1
      · apply Subtype.ext
        simpa [h1, z] using hL_sq'
      · have hm1' : (∏ j : Fin t, sgnFn j) = -1 := hprod_pm.resolve_left h1
        apply Subtype.ext
        simpa [hm1', neg1, z] using hL_sq'
    have h1 : ∃ g₁ : spinGroup Q, g₁ * g₁ = z := by
      obtain ⟨g₁, hg₁⟩ := hprod_even (fun _ => 1) (fun _ => Or.inl rfl)
      exact ⟨g₁, by simpa using hg₁⟩
    have h2 : ∃ g₂ : spinGroup Q, g₂ * g₂ = neg1 * z := by
      let j0 : Fin t := ⟨0, htpos⟩
      obtain ⟨g₂, hg₂⟩ := hprod_even (fun j => if j = j0 then -1 else 1) (fun j => by
        by_cases hj : j = j0 <;> simp [hj])
      have hprod_neg : (∏ j : Fin t, if j = j0 then (-1 : F) else 1) = -1 := by
        simp [Finset.prod_ite_eq']
      rw [hprod_neg, if_neg (fun h => neg_one_ne_one F h)] at hg₂
      exact ⟨g₂, hg₂⟩
    exact ⟨h1, h2⟩
  · have hr_ne : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact two_ne_zero_of_invertible F hr
    let mkHalf : Fin m → F → CliffordAlgebra Q := fun k sgn =>
      ι Q (r⁻¹ • (e ⟨2 * k.1, by omega⟩ - sgn • e ⟨2 * k.1 + 1, by omega⟩)) *
        ι Q (e ⟨2 * k.1, by omega⟩)
    have hmkHalf_mem : ∀ k sgn, sgn = 1 ∨ sgn = -1 → mkHalf k sgn ∈ spinGroup Q := by
      intro k sgn hsgn
      dsimp only [mkHalf]
      apply pair_mem_spinGroup
      have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
      have hq : Q (r⁻¹ • (e ⟨2 * k.1, by omega⟩ - sgn • e ⟨2 * k.1 + 1, by omega⟩)) =
          (r⁻¹ * r⁻¹) * 2 := by
        rw [QuadraticMap.map_smul, sub_eq_add_neg, two_mul_associated_add,
          QuadraticMap.map_neg, QuadraticMap.map_smul, he1, he1, smul_eq_mul, smul_eq_mul,
          map_neg, map_smul, smul_eq_mul, heorth _ _ (by simp [Fin.ext_iff])]
        simp only [mul_zero, neg_zero, add_zero, hsq, mul_one, one_add_one_eq_two]
      rw [hq, he1, mul_one, hr]
      field_simp [hr_ne]
    have hmkHalf_form : ∀ k sgn,
        mkHalf k sgn = r⁻¹ • (1 + sgn • pairSpin (Q := Q) e k) := by
      intro k sgn
      dsimp only [mkHalf, pairSpin]
      have h10 : ι Q (e ⟨2 * k.1 + 1, by omega⟩) * ι Q (e ⟨2 * k.1, by omega⟩) =
          -(ι Q (e ⟨2 * k.1, by omega⟩) * ι Q (e ⟨2 * k.1 + 1, by omega⟩)) :=
        ι_e_mul_swap e heorth (by simp [Fin.ext_iff])
      rw [map_smul, map_sub, map_smul, smul_mul_assoc, sub_mul, ι_e_sq_one e he1,
        smul_mul_assoc, h10, smul_neg, sub_neg_eq_add]
    have hmkHalf_sq : ∀ k sgn, sgn = 1 ∨ sgn = -1 →
        mkHalf k sgn * mkHalf k sgn = sgn • pairSpin (Q := Q) e k := by
      intro k sgn hsgn
      rw [hmkHalf_form]
      set p := pairSpin (Q := Q) e k
      have hp_sq : p * p = -1 := pairSpin_sq e he1 heorth k
      have hsq_sgn : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
      have h1p : (1 + sgn • p) * (1 + sgn • p) = (2 * sgn) • p := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
          hp_sq]
        rw [smul_smul, hsq_sgn]
        module
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, h1p, smul_smul]
      congr 1
      rw [hr]
      field_simp [hr_ne]
    have hmkHalf_comm : ∀ j k sgn₁ sgn₂,
        mkHalf j sgn₁ * mkHalf k sgn₂ = mkHalf k sgn₂ * mkHalf j sgn₁ := by
      intro j k sgn₁ sgn₂
      rw [hmkHalf_form j sgn₁, hmkHalf_form k sgn₂]
      simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, smul_smul]
      congr 1
      rw [pairSpin_comm e heorth j k]
      module
    classical
    have hprod_half : ∀ sgnFn : Fin m → F, (∀ k, sgnFn k = 1 ∨ sgnFn k = -1) →
        ∃ g : spinGroup Q, g * g = if ∏ k, sgnFn k = 1 then z else neg1 * z := by
      intro sgnFn hsgn
      let L : List (CliffordAlgebra Q) := (List.finRange m).map (fun k => mkHalf k (sgnFn k))
      have hL_mem : L.prod ∈ spinGroup Q := by
        have hmem : ∀ M : List (Fin m), (M.map (fun k => mkHalf k (sgnFn k))).prod ∈ spinGroup Q := by
          intro M
          induction M with
          | nil => exact Submonoid.one_mem _
          | cons a rest ih =>
            simp only [List.map_cons, List.prod_cons]
            exact Submonoid.mul_mem _ (hmkHalf_mem a (sgnFn a) (hsgn a)) ih
        exact hmem (List.finRange m)
      let g : spinGroup Q := ⟨L.prod, hL_mem⟩
      refine ⟨g, ?_⟩
      have hcomm : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a := by
        intro a ha b hb
        obtain ⟨ka, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨kb, _, rfl⟩ := List.mem_map.mp hb
        exact hmkHalf_comm ka kb (sgnFn ka) (sgnFn kb)
      have hsq : L.prod * L.prod =
          ((List.finRange m).map (fun k => sgnFn k • pairSpin (Q := Q) e k)).prod := by
        rw [commute_prod_sq L hcomm, List.map_map]
        congr 1
        refine List.map_congr_left fun k _ => hmkHalf_sq k (sgnFn k) (hsgn k)
      have hpull : ∀ M : List (Fin m),
          (M.map (fun k => sgnFn k • pairSpin (Q := Q) e k)).prod =
          (M.map sgnFn).prod • (M.map (pairSpin (Q := Q) e)).prod := by
        intro M
        induction M with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, smul_smul]
          rw [mul_comm (List.map sgnFn rest).prod (sgnFn a)]
      have hL_sq' : (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) =
          (∏ k : Fin m, sgnFn k) • zVal e := by
        change L.prod * L.prod = _
        rw [hsq, hpull]
        change (List.map sgnFn (List.finRange m)).prod • zVal e = _
        have hmp : (List.map sgnFn (List.finRange m)).prod = ∏ k : Fin m, sgnFn k :=
          (congrArg List.prod (List.ofFn_eq_map (f := sgnFn))).symm.trans (Fin.prod_ofFn sgnFn)
        rw [hmp]
      have hprod_pm : (∏ k : Fin m, sgnFn k) = 1 ∨ (∏ k : Fin m, sgnFn k) = -1 := by
        have : ∀ s : Finset (Fin m), (∏ k ∈ s, sgnFn k) = 1 ∨ (∏ k ∈ s, sgnFn k) = -1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => left; simp
          | @insert a rest ha ih =>
            rw [Finset.prod_insert ha]
            rcases hsgn a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
        exact this Finset.univ
      split_ifs with h1
      · apply Subtype.ext
        simpa [h1, z] using hL_sq'
      · have hm1' : (∏ k : Fin m, sgnFn k) = -1 := hprod_pm.resolve_left h1
        apply Subtype.ext
        simpa [hm1', neg1, z] using hL_sq'
    have h1 : ∃ g₁ : spinGroup Q, g₁ * g₁ = z := by
      obtain ⟨g₁, hg₁⟩ := hprod_half (fun _ => 1) (fun _ => Or.inl rfl)
      exact ⟨g₁, by simpa using hg₁⟩
    have h2 : ∃ g₂ : spinGroup Q, g₂ * g₂ = neg1 * z := by
      let k0 : Fin m := ⟨0, by omega⟩
      obtain ⟨g₂, hg₂⟩ := hprod_half (fun k => if k = k0 then -1 else 1) (fun k => by
        by_cases hk : k = k0 <;> simp [hk])
      have hprod_neg : (∏ k : Fin m, if k = k0 then (-1 : F) else 1) = -1 := by
        simp [Finset.prod_ite_eq']
      rw [hprod_neg, if_neg (fun h => neg_one_ne_one F h)] at hg₂
      exact ⟨g₂, hg₂⟩
    exact ⟨h1, h2⟩

end CentersAndSquares

end OMA

open CliffordAlgebra OMA.S_mo_355150 OMA in
theorem OMA.solution : type_of% @OMA.S_mo_355150.main := by
  intro F _ _ m hm ε hε hqm _ V _ _ _ hdim Q hQ htype
  have hdisc_orth : ∀ b : Module.Basis (Fin (2 * m)) F V,
      (∀ i j, i ≠ j → QuadraticMap.associated Q (b i) (b j) = 0) →
      (IsSquare ((-1 : F) ^ m * ∏ i, Q (b i)) ↔ ε = 1) := by
    intro b hborth
    have hbnz : ∀ i : Fin (2 * m), Q (b i) ≠ 0 := by
      intro i hiQ
      have hb0 : b i = 0 := by
        apply hQ
        intro y
        rw [← b.sum_repr y, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          rw [QuadraticMap.associated_eq_self_apply, hiQ, mul_zero]
        · rw [hborth i j hij, mul_zero]
      exact b.ne_zero i hb0
    constructor
    · intro hdisc
      obtain ⟨S, hSdim, hSQ⟩ :=
        exists_isotropic_subspace_of_disc m (by omega) V hdim Q hQ b hbnz hborth hdisc
      exact htype.mp ⟨S, hSdim, hSQ⟩
    · intro hε1
      obtain ⟨S, hSdim, hSQ⟩ := htype.mpr hε1
      exact disc_of_isotropic_subspace m V hdim Q hQ S hSdim hSQ b hborth
  have hneg1_pow : IsSquare ((-1 : F) ^ m) ↔ ε = 1 := by
    have hodd := odd_card_of_invertible_two F
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have he : (-1 : F) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      have hqm4 : ((Fintype.card F : ℤ) ^ (k + k)) ≡ 1 [ZMOD 4] := by
        have hq2 : (Fintype.card F : ℤ) ^ 2 ≡ 1 [ZMOD 4] := by
          have : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
          rw [Int.ModEq, pow_two]
          rcases this with h | h
          · have hz : (Fintype.card F : ℤ) % 4 = 1 := by omega
            simp [Int.mul_emod, hz]
          · have hz : (Fintype.card F : ℤ) % 4 = 3 := by omega
            simp [Int.mul_emod, hz]
        rw [← two_mul, pow_mul]
        exact (hq2.pow k).trans (by norm_num)
      have h1ε : (1 : ℤ) ≡ ε [ZMOD 4] := hqm4.symm.trans hqm
      have hε1 : ε = 1 := by
        rcases hε with rfl | rfl
        · rfl
        · exfalso; rw [Int.ModEq] at h1ε; omega
      simp [he, hε1]
    · have ho : (-1 : F) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [ho, isSquare_neg_one_iff]
      have hqm4 : ((Fintype.card F : ℤ) ^ (2 * k + 1)) ≡ (Fintype.card F : ℤ) [ZMOD 4] := by
        have hq2 : (Fintype.card F : ℤ) ^ 2 ≡ 1 [ZMOD 4] := by
          have : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
          rw [Int.ModEq, pow_two]
          rcases this with h | h
          · have hz : (Fintype.card F : ℤ) % 4 = 1 := by omega
            simp [Int.mul_emod, hz]
          · have hz : (Fintype.card F : ℤ) % 4 = 3 := by omega
            simp [Int.mul_emod, hz]
        rw [pow_add, pow_one, pow_mul]
        simpa using (hq2.pow k).mul_right (Fintype.card F : ℤ)
      have hqε : (Fintype.card F : ℤ) ≡ ε [ZMOD 4] := hqm4.symm.trans hqm
      rcases hε with rfl | rfl
      · simp only [iff_true]
        exact hqε
      · simp only [show (-1 : ℤ) ≠ 1 by norm_num, iff_false]
        intro hq1
        have h1m1 : (1 : ℤ) ≡ -1 [ZMOD 4] := hq1.symm.trans hqε
        rw [Int.ModEq] at h1m1
        omega
  have hdisc_all : ∀ b : Module.Basis (Fin (2 * m)) F V,
      (∀ i j, i ≠ j → QuadraticMap.associated Q (b i) (b j) = 0) →
      IsSquare (∏ i, Q (b i)) := by
    intro b hborth
    have hbnz : ∀ i : Fin (2 * m), Q (b i) ≠ 0 := by
      intro i hiQ
      have hb0 : b i = 0 := by
        apply hQ
        intro y
        rw [← b.sum_repr y, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; rw [QuadraticMap.associated_eq_self_apply, hiQ, mul_zero]
        · rw [hborth i j hij, mul_zero]
      exact b.ne_zero i hb0
    have hprod_nz : (∏ i : Fin (2 * m), Q (b i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hbnz i
    have hpow_nz : (-1 : F) ^ m ≠ 0 := pow_ne_zero m (by simp)
    have hmul := isSquare_mul_iff_of_finite F hpow_nz hprod_nz
    rw [hdisc_orth b hborth, hneg1_pow] at hmul
    tauto
  obtain ⟨e, he1, heorth⟩ := exists_orthonormal_basis Q hQ hdim (by omega) hdisc_all
  have hm1 : (-1 : CliffordAlgebra Q) ∈ spinGroup Q := spinGroup_neg_one_mem hm e he1 heorth
  let neg1 : spinGroup Q := ⟨-1, hm1⟩
  let z : spinGroup Q := ⟨zVal e, zVal_mem_spinGroup e he1⟩
  have hneg1_ne : neg1 ≠ 1 := by
    intro h
    have hval : (-1 : CliffordAlgebra Q) = 1 := congrArg Subtype.val h
    rw [← map_one (algebraMap F (CliffordAlgebra Q)), ← map_neg] at hval
    exact neg_one_ne_one F (algebraMap_injective_clifford Q hval)
  obtain ⟨hz1, hz_neg1⟩ := zVal_ne_one_and_neg_one hm e he1 heorth
  have hz_ne1 : z ≠ 1 := fun h => hz1 (congrArg Subtype.val h)
  have hz_ne_neg1 : z ≠ neg1 := fun h => hz_neg1 (congrArg Subtype.val h)
  have hnz_ne1 : neg1 * z ≠ 1 := by
    intro h
    apply hz_ne_neg1
    have := congrArg (neg1 * ·) h
    have hnn : neg1 * neg1 = 1 := by ext1; simp [neg1]
    simpa [← mul_assoc, hnn] using this
  have hnz_ne_neg1 : neg1 * z ≠ neg1 := by
    intro h
    apply hz_ne1
    have := congrArg (neg1 * ·) h
    have hnn : neg1 * neg1 = 1 := by ext1; simp [neg1]
    simpa [← mul_assoc, hnn] using this
  have hnz_ne_z : neg1 * z ≠ z := by
    intro h
    exact hneg1_ne (mul_right_cancel (b := z) (by simpa using h))
  have hcenter := center_spin_eq Q hQ hm e he1 heorth
  have hcard_spin : Nat.card (Subgroup.center (spinGroup Q)) = 4 := by
    let f : Fin 4 → Subgroup.center (spinGroup Q) := fun i =>
      match i with
      | 0 => ⟨1, (hcenter 1).mpr (Or.inl rfl)⟩
      | 1 => ⟨neg1, (hcenter neg1).mpr (Or.inr (Or.inl rfl))⟩
      | 2 => ⟨z, (hcenter z).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
      | 3 => ⟨neg1 * z, (hcenter (neg1 * z)).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp only [f, Subtype.mk.injEq] at hab <;>
          first
          | rfl
          | exact (hneg1_ne hab.symm).elim
          | exact (hz_ne1 hab.symm).elim
          | exact (hnz_ne1 hab.symm).elim
          | exact (hneg1_ne hab).elim
          | exact (hz_ne_neg1 hab.symm).elim
          | exact (hnz_ne_neg1 hab.symm).elim
          | exact (hz_ne1 hab).elim
          | exact (hz_ne_neg1 hab).elim
          | exact (hnz_ne_z hab.symm).elim
          | exact (hnz_ne1 hab).elim
          | exact (hnz_ne_neg1 hab).elim
          | exact (hnz_ne_z hab).elim
      · rintro ⟨g, hg⟩
        rcases (hcenter g).mp hg with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
  have hz_sq_spin : z * z = if Even m then 1 else neg1 := by
    have hsq := zVal_sq e he1 heorth
    rcases Nat.even_or_odd m with he | ho
    · rw [if_pos he]
      rw [he.neg_one_pow] at hsq
      exact Subtype.ext hsq
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
      rw [ho.neg_one_pow] at hsq
      exact Subtype.ext hsq
  have hcyc : (∃ w : spinGroup Q, Subgroup.zpowers w = Subgroup.center (spinGroup Q)) ↔ Odd m := by
    constructor
    · rintro ⟨w, hw⟩
      by_contra hnot
      have hev : Even m := Nat.not_odd_iff_even.mp hnot
      have hw_mem : w ∈ Subgroup.center (spinGroup Q) := hw ▸ Subgroup.mem_zpowers w
      have hw_sq1 : w * w = 1 := by
        rcases (hcenter w).mp hw_mem with rfl | rfl | rfl | rfl
        · simp
        · ext1; simp
        · change z * z = 1; rw [hz_sq_spin, if_pos hev]
        · change (neg1 * z) * (neg1 * z) = 1
          have hz1 : z * z = 1 := by rw [hz_sq_spin, if_pos hev]
          calc (neg1 * z) * (neg1 * z) = (neg1 * neg1) * (z * z) := by
                have hzc := (Subgroup.mem_center_iff.mp ((hcenter z).mpr
                  (Or.inr (Or.inr (Or.inl rfl))))) neg1
                rw [mul_assoc neg1 z (neg1 * z), ← mul_assoc z neg1 z, ← hzc, mul_assoc]
                simp [← mul_assoc]
            _ = 1 := by
                have hnn : neg1 * neg1 = 1 := by ext1; simp [neg1]
                rw [hnn, hz1, mul_one]
      have hsub : (Subgroup.zpowers w : Set (spinGroup Q)) ⊆ {1, w} := by
        intro y hy
        rw [SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hy
        obtain ⟨n, rfl⟩ := hy
        have hpow_int : ∀ n : ℤ, w ^ n = 1 ∨ w ^ n = w := by
          intro n
          rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · left
            have : w ^ (k + k) = (w * w) ^ k := by
              rw [← two_mul, zpow_mul, zpow_two]
            rw [this, hw_sq1, one_zpow]
          · right
            have : w ^ (2 * k + 1) = (w * w) ^ k * w := by
              rw [zpow_add, zpow_mul, zpow_two, zpow_one]
            rw [this, hw_sq1, one_zpow, one_mul]
        rcases hpow_int n with h | h <;> simp [h]
      have hle : Nat.card (Subgroup.zpowers w) ≤ 2 := by
        classical
        let g : Subgroup.zpowers w → Fin 2 := fun x => if x.1 = 1 then 0 else 1
        have hg_inj : Function.Injective g := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          ext1
          rcases hsub hx with hx1 | hxw <;> rcases hsub hy with hy1 | hyw
          · exact hx1.trans hy1.symm
          · have hyw' : y = w := Set.mem_singleton_iff.mp hyw
            by_cases hw1 : w = 1
            · exact hx1.trans (hyw'.trans hw1).symm
            · simp only [g, hx1, hyw', hw1, ↓reduceIte] at hxy
              cases hxy
          · have hxw' : x = w := Set.mem_singleton_iff.mp hxw
            by_cases hw1 : w = 1
            · exact (hxw'.trans hw1).trans hy1.symm
            · simp only [g, hxw', hy1, hw1, ↓reduceIte] at hxy
              cases hxy
          · exact (Set.mem_singleton_iff.mp hxw).trans (Set.mem_singleton_iff.mp hyw).symm
        simpa using Nat.card_le_card_of_injective g hg_inj
      rw [hw, hcard_spin] at hle
      omega
    · intro hodd
      refine ⟨z, le_antisymm ?_ ?_⟩
      · rw [Subgroup.zpowers_le]
        exact (hcenter z).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · intro g hg
        have hz2 : z * z = neg1 := by
          rw [hz_sq_spin, if_neg (Nat.not_even_iff_odd.mpr hodd)]
        rcases (hcenter g).mp hg with rfl | rfl | rfl | rfl
        · exact Subgroup.one_mem _
        · change neg1 ∈ Subgroup.zpowers z
          rw [← hz2, ← pow_two]
          exact Subgroup.pow_mem _ (Subgroup.mem_zpowers z) 2
        · exact Subgroup.mem_zpowers z
        · change neg1 * z ∈ Subgroup.zpowers z
          have hzc := (Subgroup.mem_center_iff.mp ((hcenter z).mpr
            (Or.inr (Or.inr (Or.inl rfl))))) neg1
          have hz3 : z ^ (3 : ℕ) = neg1 * z := by
            rw [pow_succ, pow_two, hz2, hzc]
          rw [← hz3]
          exact Subgroup.pow_mem _ (Subgroup.mem_zpowers z) 3
  have hspin_z_sq_iff : ∀ w : spinGroup Q,
      (w = z ∨ w = neg1 * z) →
      ((∃ g : spinGroup Q, g * g = w) ↔ ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8]) := by
    intro w hw
    constructor
    · rintro ⟨g, hg⟩
      rw [← isSquare_pow_two_iff_mod_eight F m ε hε hqm]
      apply omega_sq_neg_one_imp_isSquare_pow_two hQ hm hdim e he1 heorth g
      intro v
      have := congrArg (fun x : spinGroup Q => spinHom Q hQ x v) hg
      simp only [map_mul, LinearEquiv.mul_apply] at this
      rw [this]
      rcases hw with rfl | rfl
      · exact spinHom_zVal hQ e he1 heorth v
      · rw [map_mul, spinHom_neg_one Q hQ hm1, one_mul]
        exact spinHom_zVal hQ e he1 heorth v
    · intro hmod8
      have hsq2m : IsSquare ((2 : F) ^ m) :=
        (isSquare_pow_two_iff_mod_eight F m ε hε hqm).mpr hmod8
      have hcond : Even m ∨ IsSquare (2 : F) := by
        rw [isSquare_two_iff F, ← pow_mod_four_and_eight_of_odd (odd_card_of_invertible_two F) m ε hε hqm]
        exact hmod8
      obtain ⟨h1, h2⟩ := exists_spin_sq_z_and_neg_z hm e he1 heorth hcond
      rcases hw with rfl | rfl
      · exact h1
      · exact h2
  have hgen_sq : ∀ w : spinGroup Q,
      Subgroup.zpowers w = Subgroup.center (spinGroup Q) →
      ((∃ g : spinGroup Q, g * g = w) ↔ ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8]) := by
    intro w hw
    have hw_mem : w ∈ Subgroup.center (spinGroup Q) := hw ▸ Subgroup.mem_zpowers w
    have hw_ne1 : w ≠ 1 := by
      intro h
      subst h
      have hcard1 : Nat.card (Subgroup.zpowers (1 : spinGroup Q)) = 1 := by
        simp [Subgroup.zpowers_one_eq_bot]
      rw [hw, hcard_spin] at hcard1
      omega
    have hw_ne_neg1 : w ≠ neg1 := by
      intro h
      subst h
      have hnn : neg1 * neg1 = 1 := by ext1; simp [neg1]
      have hsub : (Subgroup.zpowers neg1 : Set (spinGroup Q)) ⊆ {1, neg1} := by
        intro y hy
        rw [SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hy
        obtain ⟨n, rfl⟩ := hy
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left; rw [← two_mul, zpow_mul, zpow_two, hnn, one_zpow]
        · right; rw [zpow_add, zpow_mul, zpow_two, hnn, one_zpow, one_mul, zpow_one]; rfl
      have hle : Nat.card (Subgroup.zpowers neg1) ≤ 2 := by
        classical
        let g : Subgroup.zpowers neg1 → Fin 2 := fun x => if x.1 = 1 then 0 else 1
        have hg_inj : Function.Injective g := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          rcases hsub hx with rfl | rfl <;> rcases hsub hy with rfl | rfl
          · rfl
          · simp [g, hneg1_ne] at hxy
          · simp [g, hneg1_ne] at hxy
          · rfl
        simpa using Nat.card_le_card_of_injective g hg_inj
      rw [hw, hcard_spin] at hle
      omega
    have hw_z : w = z ∨ w = neg1 * z := by
      rcases (hcenter w).mp hw_mem with rfl | rfl | rfl | rfl
      · exact (hw_ne1 rfl).elim
      · exact (hw_ne_neg1 rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact hspin_z_sq_iff w hw_z
  have hcenter_sq : ∀ w ∈ Subgroup.center (spinGroup Q),
      (∃ g : spinGroup Q, g * g = w) ↔
        (spinHom Q hQ w = 1 ∨ ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8]) := by
    intro w hw
    rcases (hcenter w).mp hw with rfl | rfl | rfl | rfl
    · simp only [map_one, true_or, iff_true]
      exact ⟨1, mul_one 1⟩
    · change (∃ g : spinGroup Q, g * g = neg1) ↔
        (spinHom Q hQ neg1 = 1 ∨ ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8])
      have h1 : spinHom Q hQ neg1 = 1 := spinHom_neg_one Q hQ hm1
      simp only [h1, true_or, iff_true]
      refine ⟨⟨pairSpin e ⟨0, by omega⟩, pairSpin_mem_spinGroup e he1 _⟩, ?_⟩
      apply Subtype.ext
      exact pairSpin_sq e he1 heorth ⟨0, by omega⟩
    · change (∃ g : spinGroup Q, g * g = z) ↔
        (spinHom Q hQ z = 1 ∨ ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8])
      have hne : spinHom Q hQ z ≠ 1 := by
        intro h
        have hv := congrArg (fun f : V ≃ₗ[F] V => f (e ⟨0, by omega⟩)) h
        rw [spinHom_zVal hQ e he1 heorth] at hv
        have h2e : (2 : F) • e ⟨0, by omega⟩ = 0 := by
          rw [two_smul]
          exact (congrArg (· + e ⟨0, by omega⟩) hv).symm.trans (neg_add_cancel _)
        have h2 := two_ne_zero_of_invertible F
        exact e.ne_zero ⟨0, by omega⟩ ((smul_eq_zero.mp h2e).resolve_left h2)
      simp only [hne, false_or]
      exact hspin_z_sq_iff z (Or.inl rfl)
    · change (∃ g : spinGroup Q, g * g = neg1 * z) ↔
        (spinHom Q hQ (neg1 * z) = 1 ∨ ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8])
      have hne : spinHom Q hQ (neg1 * z) ≠ 1 := by
        intro h
        rw [map_mul, spinHom_neg_one Q hQ hm1, one_mul] at h
        have hv := congrArg (fun f : V ≃ₗ[F] V => f (e ⟨0, by omega⟩)) h
        rw [spinHom_zVal hQ e he1 heorth] at hv
        have h2e : (2 : F) • e ⟨0, by omega⟩ = 0 := by
          rw [two_smul]
          exact (congrArg (· + e ⟨0, by omega⟩) hv).symm.trans (neg_add_cancel _)
        have h2 := two_ne_zero_of_invertible F
        exact e.ne_zero ⟨0, by omega⟩ ((smul_eq_zero.mp h2e).resolve_left h2)
      simp only [hne, false_or]
      exact hspin_z_sq_iff (neg1 * z) (Or.inr rfl)
  let z₀ : omegaGroup Q hQ := ⟨spinHom Q hQ z, z, rfl⟩
  have hz₀_apply : ∀ v : V, (z₀ : V ≃ₗ[F] V) v = -v := fun v => spinHom_zVal hQ e he1 heorth v
  have hz₀_ne1 : z₀ ≠ 1 := by
    intro h
    have hv := congrArg (fun f : omegaGroup Q hQ => (f : V ≃ₗ[F] V) (e ⟨0, by omega⟩)) h
    rw [hz₀_apply] at hv
    have h2e : (2 : F) • e ⟨0, by omega⟩ = 0 := by
      rw [two_smul]
      exact (congrArg (· + e ⟨0, by omega⟩) hv).symm.trans (neg_add_cancel _)
    exact e.ne_zero ⟨0, by omega⟩ ((smul_eq_zero.mp h2e).resolve_left (two_ne_zero_of_invertible F))
  have hz₀_sq : z₀ ^ 2 = 1 := by
    ext v
    simp [pow_two, hz₀_apply]
  refine ⟨⟨hcard_spin, hcyc, hgen_sq, hcenter_sq⟩, z₀, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro B
    ext v
    simp [hz₀_apply]
  · exact orderOf_eq_prime hz₀_sq hz₀_ne1
  · intro B hB
    have hBc := Subgroup.mem_center_iff.mp hB
    have hBc' : B ∈ Subgroup.center (omegaGroup Q hQ) := hB
    rcases center_omega_eq Q hQ hm e he1 heorth B hBc' with h1 | hm_id
    · left; exact Subtype.ext h1
    · right
      ext v
      rw [hm_id v, hz₀_apply]
  · constructor
    · rintro ⟨⟨B, g, rfl⟩, hg⟩
      rw [← isSquare_pow_two_iff_mod_eight F m ε hε hqm]
      apply omega_sq_neg_one_imp_isSquare_pow_two hQ hm hdim e he1 heorth g
      intro v
      have := congrArg (fun f : omegaGroup Q hQ => (f : V ≃ₗ[F] V) v) hg
      simpa [hz₀_apply] using this
    · intro hmod8
      have hcond : Even m ∨ IsSquare (2 : F) := by
        rw [isSquare_two_iff F,
          ← pow_mod_four_and_eight_of_odd (odd_card_of_invertible_two F) m ε hε hqm]
        exact hmod8
      obtain ⟨⟨g₁, hg₁⟩, _⟩ := exists_spin_sq_z_and_neg_z hm e he1 heorth hcond
      refine ⟨⟨spinHom Q hQ g₁, g₁, rfl⟩, ?_⟩
      ext1
      change spinHom Q hQ g₁ * spinHom Q hQ g₁ = spinHom Q hQ z
      rw [← map_mul, hg₁]

