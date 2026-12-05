import OMAStatements.S_arxiv_2201_02751
namespace OMA.P_arxiv_2201_02751

/-- The group-theoretic core: the kernel of a surjective sign character whose kernel consists of
squares and `m` times squares is the unique subgroup of index two containing `m`. -/
lemma key {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℤˣ) (hs : Function.Surjective χ)
    (m : G) (hm : χ m = 1) (hker : ∀ x, χ x = 1 → ∃ y, x = y ^ 2 ∨ x = m * y ^ 2) :
    2 * Nat.card χ.ker = Nat.card G ∧ m ∈ χ.ker ∧
      ∀ H : Subgroup G, 2 * Nat.card H = Nat.card G → m ∈ H → H = χ.ker := by
  have hrange : Nat.card χ.range = 2 := by
    rw [MonoidHom.range_eq_top.2 hs, Subgroup.card_top, Nat.card_eq_fintype_card]
    rfl
  have hcard : 2 * Nat.card χ.ker = Nat.card G := by
    rw [← Subgroup.card_mul_index χ.ker, Subgroup.index_ker, hrange, mul_comm]
  refine ⟨hcard, hm, fun H hH hmH => ?_⟩
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hidx : H.index = 2 := by
    have h1 := Subgroup.card_mul_index H
    have h2 : Nat.card H * H.index = Nat.card H * 2 := by rw [h1, ← hH, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hpos h2
  have hle : χ.ker ≤ H := by
    intro x hx
    obtain ⟨y, rfl | rfl⟩ := hker x hx
    · exact Subgroup.sq_mem_of_index_two hidx y
    · exact H.mul_mem hmH (Subgroup.sq_mem_of_index_two hidx y)
  exact (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm

lemma int_units (u : ℤˣ) (h : u ≠ 1) : u = -1 := by
  rcases Int.units_eq_one_or u with h' | h'
  · exact absurd h' h
  · exact h'

lemma isSquare_iff_exists (p : ℕ) (a : ZMod p) : IsSquare a ↔ ∃ x : ZMod p, x ^ 2 = a := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [hr, sq]⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [← hr, sq]⟩

lemma mem_iff_unit {n p : ℕ} (hc : p.Coprime n) (L : Subgroup (ZMod n)ˣ) :
    (∃ c ∈ L, (c : ZMod n) = (p : ZMod n)) ↔ ZMod.unitOfCoprime p hc ∈ L := by
  constructor
  · rintro ⟨c, hc', hcp⟩
    have : c = ZMod.unitOfCoprime p hc := Units.ext (by rw [hcp, ZMod.coe_unitOfCoprime])
    rwa [← this]
  · intro h
    exact ⟨_, h, ZMod.coe_unitOfCoprime p hc⟩

lemma coprime_of (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q) :
    p.Coprime (4 * q) := by
  apply Nat.Coprime.mul_right
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  · exact (Nat.coprime_primes hp hq).2 hpq

section odd

variable {q : ℕ} [hqf : Fact q.Prime]

lemma cop4 (hq2 : q ≠ 2) : Nat.Coprime 4 q := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
  exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hqf.out).2 hq2.symm)

/-- `U_{4q} ≃ U_4 × U_q` by the Chinese remainder theorem. -/
noncomputable def e (hq2 : q ≠ 2) : (ZMod (4 * q))ˣ ≃* (ZMod 4)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder (cop4 hq2)).toMulEquiv).trans MulEquiv.prodUnits

lemma e_fst (hq2 : q ≠ 2) (u : (ZMod (4 * q))ˣ) :
    (((e hq2 u).1 : (ZMod 4)ˣ) : ZMod 4) = (ZMod.chineseRemainder (cop4 hq2) (u : ZMod (4 * q))).1 :=
  rfl

lemma e_snd (hq2 : q ≠ 2) (u : (ZMod (4 * q))ˣ) :
    (((e hq2 u).2 : (ZMod q)ˣ) : ZMod q) = (ZMod.chineseRemainder (cop4 hq2) (u : ZMod (4 * q))).2 :=
  rfl

noncomputable def chiP (q : ℕ) [Fact q.Prime] : (ZMod 4)ˣ × (ZMod q)ˣ →* ℤˣ :=
  if q % 4 = 1 then ((quadraticChar (ZMod q)).toUnitHom).comp (MonoidHom.snd _ _)
  else (ZMod.χ₄.toUnitHom.comp (MonoidHom.fst _ _)) *
    ((quadraticChar (ZMod q)).toUnitHom).comp (MonoidHom.snd _ _)

lemma units4 (s : (ZMod 4)ˣ) : s = 1 ∨ s = -1 := by
  revert s
  decide

lemma chiq_iff (hq2 : q ≠ 2) (t : (ZMod q)ˣ) :
    ((quadraticChar (ZMod q)).toUnitHom t = 1 ↔ IsSquare (t : ZMod q)) := by
  rw [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
  exact quadraticChar_one_iff_isSquare t.ne_zero

lemma hchar (hq2 : q ≠ 2) : ringChar (ZMod q) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

lemma chiq_neg (hq2 : q ≠ 2) (t : (ZMod q)ˣ) :
    ((quadraticChar (ZMod q)).toUnitHom t = -1 ↔ ¬ IsSquare (t : ZMod q)) := by
  rw [← chiq_iff hq2]
  constructor
  · intro h h'
    rw [h] at h'
    exact absurd h' (by decide)
  · exact int_units _

lemma chi4_one : ZMod.χ₄.toUnitHom (1 : (ZMod 4)ˣ) = 1 := map_one _

lemma chi4_neg : ZMod.χ₄.toUnitHom (-1 : (ZMod 4)ˣ) = -1 := by
  rw [Units.ext_iff, MulChar.coe_toUnitHom]
  decide

lemma chiP_iff (hq2 : q ≠ 2) (s : (ZMod 4)ˣ) (t : (ZMod q)ˣ) :
    chiP q (s, t) = 1 ↔ (IsSquare (t : ZMod q) ↔ (q % 4 = 1 ∨ s = 1)) := by
  unfold chiP
  split_ifs with h
  · simp only [MonoidHom.comp_apply, MonoidHom.coe_snd, chiq_iff hq2, h, true_or, iff_true]
  · simp only [h, false_or, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
      MonoidHom.coe_snd]
    rcases units4 s with rfl | rfl
    · rw [chi4_one, one_mul, chiq_iff hq2]
      simp
    · rw [chi4_neg]
      have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
      simp only [hne, iff_false]
      rw [← chiq_neg hq2]
      constructor
      · intro h1
        have := congrArg (fun z => -z) h1
        simpa using this
      · intro h1
        rw [h1]
        rfl

lemma q_mod (hq2 : q ≠ 2) : q % 4 = 1 ∨ q % 4 = 3 := by
  have := hqf.out.eq_one_or_self_of_dvd 2
  have hodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · exfalso
      rcases this (Nat.dvd_of_mod_eq_zero h) with h' | h'
      · omega
      · exact hq2 h'.symm
    · exact h
  omega

lemma e_neg_one (hq2 : q ≠ 2) : e hq2 (-1) = (-1, -1) := by
  ext
  · rw [e_fst]
    simp
  · rw [e_snd]
    simp

theorem odd_case (hq2 : q ≠ 2) :
    ∃ L : Subgroup (ZMod (4 * q))ˣ,
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q →
        ((∃ x : ZMod p, x ^ 2 = (q : ZMod p)) ↔
          ∃ c ∈ L, (c : ZMod (4 * q)) = (p : ZMod (4 * q)))) ∧
      2 * Nat.card L = Nat.card (ZMod (4 * q))ˣ ∧
      (-1 : (ZMod (4 * q))ˣ) ∈ L ∧
      ∀ H : Subgroup (ZMod (4 * q))ˣ, 2 * Nat.card H = Nat.card (ZMod (4 * q))ˣ →
        (-1 : (ZMod (4 * q))ˣ) ∈ H → H = L := by
  set χ : (ZMod (4 * q))ˣ →* ℤˣ := (chiP q).comp (e hq2).toMonoidHom with hχ
  have hχx : ∀ x, χ x = 1 ↔
      (IsSquare (((e hq2 x).2 : (ZMod q)ˣ) : ZMod q) ↔ (q % 4 = 1 ∨ (e hq2 x).1 = 1)) := by
    intro x
    rw [← chiP_iff hq2]
    rfl
  have hneg1 : IsSquare (-1 : ZMod q) ↔ q % 4 = 1 := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    have := q_mod hq2
    omega
  have hne4 : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
  have hm : χ (-1) = 1 := by
    rw [hχx, e_neg_one hq2]
    simp only [Units.val_neg, Units.val_one, hneg1, hne4, or_false]
  have hs : Function.Surjective χ := by
    obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (hchar hq2)
    have hg0 : g ≠ 0 := fun h => hg (h ▸ ⟨0, by ring⟩)
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨(e hq2).symm (1, Units.mk0 g hg0), int_units _ ?_⟩
      intro h
      rw [hχx, MulEquiv.apply_symm_apply] at h
      exact hg (h.2 (Or.inr rfl))
  have hker : ∀ x, χ x = 1 → ∃ y, x = y ^ 2 ∨ x = -1 * y ^ 2 := by
    intro x hx
    rw [hχx] at hx
    set s := (e hq2 x).1 with hs_def
    set t := (e hq2 x).2 with ht_def
    have hx' : e hq2 x = (s, t) := rfl
    by_cases hsq : IsSquare (t : ZMod q)
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact t.ne_zero (by rw [hr, mul_zero])
      rcases units4 s with hs1 | hs1
      · refine ⟨(e hq2).symm (1, Units.mk0 r hr0), Or.inl ?_⟩
        apply (e hq2).injective
        rw [map_pow, MulEquiv.apply_symm_apply, hx', hs1]
        ext
        · simp
        · simp [hr, sq]
      · have hq1 : q % 4 = 1 := by
          have := hx.1 ⟨r, hr⟩
          rw [hs1] at this
          rcases this with h | h
          · exact h
          · exact absurd h hne4
        obtain ⟨i, hi⟩ := hneg1.2 hq1
        have hi0 : i ≠ 0 := by
          rintro rfl
          simp at hi
        refine ⟨(e hq2).symm (1, Units.mk0 (i * r) (mul_ne_zero hi0 hr0)), Or.inr ?_⟩
        apply (e hq2).injective
        rw [map_mul, map_pow, MulEquiv.apply_symm_apply, hx', hs1, e_neg_one hq2]
        ext
        · simp
        · simp only [Prod.snd_mul, Prod.pow_snd, Units.val_mul, Units.val_neg, Units.val_one,
            Units.val_pow_eq_pow_val, Units.val_mk0]
          rw [hr]
          linear_combination (-(r * r)) * hi
    · have h2 : ¬ (q % 4 = 1 ∨ s = 1) := fun h => hsq (hx.2 h)
      rw [not_or] at h2
      have hs1 : s = -1 := (units4 s).resolve_left h2.2
      have hnt : IsSquare (-(t : ZMod q)) := by
        have h3 : quadraticChar (ZMod q) (-(t : ZMod q)) = 1 := by
          rw [neg_eq_neg_one_mul, map_mul]
          have hm1 : quadraticChar (ZMod q) (-1) = -1 := by
            have h4 : ¬ IsSquare (-1 : ZMod q) := fun h => h2.1 (hneg1.1 h)
            rcases quadraticChar_dichotomy (F := ZMod q) (neg_ne_zero.2 one_ne_zero) with h | h
            · exact absurd ((quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).1 h) h4
            · exact h
          have ht : quadraticChar (ZMod q) (t : ZMod q) = -1 := by
            rcases quadraticChar_dichotomy (F := ZMod q) t.ne_zero with h | h
            · exact absurd ((quadraticChar_one_iff_isSquare t.ne_zero).1 h) hsq
            · exact h
          rw [hm1, ht]
          norm_num
        exact (quadraticChar_one_iff_isSquare (neg_ne_zero.2 t.ne_zero)).1 h3
      obtain ⟨r, hr⟩ := hnt
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact t.ne_zero (by rw [← neg_neg (t : ZMod q), hr, mul_zero, neg_zero])
      refine ⟨(e hq2).symm (1, Units.mk0 r hr0), Or.inr ?_⟩
      apply (e hq2).injective
      rw [map_mul, map_pow, MulEquiv.apply_symm_apply, hx', hs1, e_neg_one hq2]
      ext
      · simp
      · simp only [Prod.snd_mul, Prod.pow_snd, Units.val_mul, Units.val_neg, Units.val_one,
          Units.val_pow_eq_pow_val, Units.val_mk0]
        linear_combination (-1 : ZMod q) * hr
  obtain ⟨hcard, hmem, huniq⟩ := key χ hs (-1) hm hker
  refine ⟨χ.ker, ?_, hcard, hmem, huniq⟩
  intro p hp hp2 hpq
  haveI : Fact p.Prime := ⟨hp⟩
  have hc := coprime_of p q hp hp2 hqf.out hpq
  rw [mem_iff_unit hc, MonoidHom.mem_ker, hχx, ← isSquare_iff_exists]
  have hfst : ((e hq2 (ZMod.unitOfCoprime p hc)).1 = 1) ↔ p % 4 = 1 := by
    rw [Units.ext_iff, e_fst, ZMod.coe_unitOfCoprime, map_natCast, Prod.fst_natCast,
      Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  have hsnd : (((e hq2 (ZMod.unitOfCoprime p hc)).2 : (ZMod q)ˣ) : ZMod q) = (p : ZMod q) := by
    rw [e_snd, ZMod.coe_unitOfCoprime, map_natCast, Prod.snd_natCast]
  rw [hfst, hsnd]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have := hp.eq_one_or_self_of_dvd 2
    have hodd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · exfalso
        rcases this (Nat.dvd_of_mod_eq_zero h) with h' | h'
        · omega
        · exact hp2 h'.symm
      · exact h
    omega
  rcases q_mod hq2 with hq1 | hq3
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 hp2]
    simp [hq1]
  · have hq1 : ¬ q % 4 = 1 := by omega
    simp only [hq1, false_or]
    rcases hp4 with hp1 | hp3
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp1 hq2]
      simp [hp1]
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 hq3 hpq]
      have : ¬ p % 4 = 1 := by omega
      simp [this]

end odd

theorem two_case :
    ∃ L : Subgroup (ZMod (4 * 2))ˣ,
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 2 →
        ((∃ x : ZMod p, x ^ 2 = ((2 : ℕ) : ZMod p)) ↔
          ∃ c ∈ L, (c : ZMod (4 * 2)) = (p : ZMod (4 * 2)))) ∧
      2 * Nat.card L = Nat.card (ZMod (4 * 2))ˣ ∧
      (-1 : (ZMod (4 * 2))ˣ) ∈ L ∧
      ∀ H : Subgroup (ZMod (4 * 2))ˣ, 2 * Nat.card H = Nat.card (ZMod (4 * 2))ˣ →
        (-1 : (ZMod (4 * 2))ˣ) ∈ H → H = L := by
  let χ : (ZMod 8)ˣ →* ℤˣ := ZMod.χ₈.toUnitHom
  have hχ : ∀ x : (ZMod 8)ˣ, χ x = 1 ↔ ZMod.χ₈ (x : ZMod 8) = 1 := by
    intro x
    rw [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
  have hm : χ (-1) = 1 := by
    rw [hχ]
    decide
  have hs : Function.Surjective χ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨ZMod.unitOfCoprime 3 (by norm_num), int_units _ ?_⟩
      rw [Ne, hχ, ZMod.coe_unitOfCoprime]
      decide
  have hker : ∀ x, χ x = 1 → ∃ y, x = y ^ 2 ∨ x = -1 * y ^ 2 := by
    intro x hx
    rw [hχ] at hx
    have h8 : ∀ a : ZMod 8, ZMod.χ₈ a = 1 → a = 1 ∨ a = -1 := by decide
    refine ⟨1, ?_⟩
    rcases h8 _ hx with h | h
    · left
      rw [one_pow]
      exact Units.ext h
    · right
      rw [one_pow, mul_one]
      exact Units.ext (by rw [h, Units.val_neg, Units.val_one])
  obtain ⟨hcard, hmem, huniq⟩ := key χ hs (-1) hm hker
  refine ⟨χ.ker, ?_, hcard, hmem, huniq⟩
  intro p hp hp2 _
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : p.Coprime (4 * 2) := coprime_of p 2 hp hp2 Nat.prime_two hp2
  rw [mem_iff_unit hc, MonoidHom.mem_ker, ← isSquare_iff_exists, Nat.cast_ofNat,
    ZMod.exists_sq_eq_two_iff hp2]
  have : χ (ZMod.unitOfCoprime p hc) = 1 ↔ ZMod.χ₈ (p : ZMod 8) = 1 := by
    rw [hχ, ZMod.coe_unitOfCoprime]
  rw [this, ZMod.χ₈_nat_eq_if_mod_eight]
  have hodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exfalso
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'
      · omega
      · exact hp2 h'.symm
    · exact h
  have h0 : ¬ p % 2 = 0 := by omega
  simp only [h0, if_false]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem main_proof (q : ℕ) (hq : q.Prime) :
    ∃ L : Subgroup (ZMod (4 * q))ˣ,
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q →
        ((∃ x : ZMod p, x ^ 2 = (q : ZMod p)) ↔
          ∃ c ∈ L, (c : ZMod (4 * q)) = (p : ZMod (4 * q)))) ∧
      2 * Nat.card L = Nat.card (ZMod (4 * q))ˣ ∧
      (-1 : (ZMod (4 * q))ˣ) ∈ L ∧
      ∀ H : Subgroup (ZMod (4 * q))ˣ, 2 * Nat.card H = Nat.card (ZMod (4 * q))ˣ →
        (-1 : (ZMod (4 * q))ˣ) ∈ H → H = L := by
  by_cases hq2 : q = 2
  · subst hq2
    exact two_case
  · haveI : Fact q.Prime := ⟨hq⟩
    exact odd_case hq2

end OMA.P_arxiv_2201_02751

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_02751.main :=
  OMA.P_arxiv_2201_02751.main_proof
