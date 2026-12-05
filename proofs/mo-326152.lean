import OMAStatements.S_mo_326152

-- Problem: Supremum of certain modified zeta functions at 1
-- Upstream: formal-conjectures statements/mo-326152.lean:0 (declaration OMA.S_mo_326152.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: Direct proof, see the helper lemmas in the file.


namespace OMA.S_mo_326152


lemma coeff_mod (d n : ℕ) : coeff d (n % (4 * d)) = coeff d n := by
  unfold coeff
  have hpar : Odd (n % (4 * d)) ↔ Odd n := by
    rw [Nat.odd_iff, Nat.odd_iff, Nat.mod_mod_of_dvd n (Dvd.intro (2 * d) (by ring))]
  by_cases h : Odd n
  · rw [if_pos (hpar.2 h), if_pos h, jacobiSym.mod_right _ h]
    simp
  · rw [if_neg (mt hpar.1 h), if_neg h]

lemma coeff_mul (d a b : ℕ) : coeff d (a * b) = coeff d a * coeff d b := by
  unfold coeff
  by_cases ha : Odd a
  · by_cases hb : Odd b
    · rw [if_pos (ha.mul hb), if_pos ha, if_pos hb]
      exact jacobiSym.mul_right' _ (by rintro rfl; simp at ha) (by rintro rfl; simp at hb)
    · rw [if_neg (fun h => hb (Nat.odd_mul.1 h).2), if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha (Nat.odd_mul.1 h).1), if_neg ha, zero_mul]

lemma coeff_one (d : ℕ) : coeff d 1 = 1 := by
  unfold coeff
  rw [if_pos odd_one, jacobiSym.one_right]

lemma coeff_nonunit (d b : ℕ) (h : ¬ b.Coprime (4 * d)) : coeff d b = 0 := by
  unfold coeff
  split_ifs with hb
  · rw [jacobiSym.eq_zero_iff]
    refine ⟨by rintro rfl; simp at hb, ?_⟩
    intro hg
    apply h
    have h1 : Nat.Coprime b d := by
      have hg' : Nat.gcd d b = 1 := by simpa [Int.gcd_natCast_natCast] using hg
      exact Nat.Coprime.symm hg'
    have h2 : Nat.Coprime b 4 := by
      have := (Nat.coprime_two_right (n := b)).2 hb
      simpa using Nat.Coprime.pow_right 2 this
    exact Nat.Coprime.mul_right h2 h1
  · rfl

noncomputable def chi (d : ℕ) [NeZero d] : DirichletCharacter ℂ (4 * d) where
  toFun a := ((coeff d a.val : ℤ) : ℂ)
  map_one' := by
    have hd := NeZero.ne d
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), coeff_one]
    simp
  map_mul' a b := by
    rw [ZMod.val_mul, coeff_mod, coeff_mul]
    push_cast
    ring
  map_nonunit' a ha := by
    rw [coeff_nonunit]
    · simp
    · intro hc
      apply ha
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.isUnit_iff_coprime _ _).2 hc

lemma chi_apply (d : ℕ) [NeZero d] (a : ZMod (4 * d)) : chi d a = ((coeff d a.val : ℤ) : ℂ) := rfl

lemma value_eq (m : ℕ) : value m = (DirichletCharacter.LFunction (chi (m + 1)) 1).re := rfl

lemma coeff_pred (d b : ℕ) (h : 4 * d = b + 1) (hd : 1 ≤ d) : coeff d b = -1 := by
  have hb : Odd b := by rw [Nat.odd_iff]; omega
  have hb4 : b % 4 = 3 := by omega
  unfold coeff
  rw [if_pos hb]
  have h1 : jacobiSym ((4 : ℤ) * d) b = 1 := by
    rw [jacobiSym.mod_left]
    have e : ((4 : ℤ) * d) = 1 + b := by omega
    rw [e, Int.add_emod_right, Int.emod_eq_of_lt (by norm_num) (by omega), jacobiSym.one_left]
  have h2 : jacobiSym ((4 : ℤ) * d) b = jacobiSym d b := by
    rw [jacobiSym.mul_left, jacobiSym.at_four hb, one_mul]
  rw [show (-(d : ℤ)) = -1 * d by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hb, ← h2, h1,
    ZMod.χ₄_nat_three_mod_four hb4]
  norm_num

lemma chi_neg_one (d : ℕ) [NeZero d] : chi d (-1) = -1 := by
  have hd := NeZero.ne d
  rw [chi_apply, ZMod.neg_val, if_neg, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega),
    coeff_pred d (4 * d - 1) (by omega) (by omega)]
  · simp
  · intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
    exact one_ne_zero this

lemma chi_ne_one (d : ℕ) [NeZero d] : chi d ≠ 1 := by
  intro h
  have := chi_neg_one d
  rw [h, MulChar.one_apply isUnit_one.neg] at this
  norm_num at this


lemma coeff_le_one (d n : ℕ) : coeff d n ≤ 1 := by
  unfold coeff
  split_ifs
  · rcases jacobiSym.trichotomy (-(d : ℤ)) n with h | h | h <;> rw [h] <;> norm_num
  · norm_num

lemma L_real_pos (d : ℕ) [NeZero d] {x : ℝ} (hx : 1 < x) :
    ∃ r : ℝ, 0 < r ∧ DirichletCharacter.LFunction (chi d) x = r := by
  have hs : 1 < (x : ℂ).re := by simpa using hx
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log _ hs]
  set g : Nat.Primes → ℝ := fun p =>
    -Real.log (1 - (coeff d (p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-x)) with hg
  have key : ∀ p : Nat.Primes, -Complex.log (1 - chi d ((p : ℕ) : ZMod (4 * d)) *
      ((p : ℕ) : ℂ) ^ (-(x : ℂ))) = (g p : ℂ) := by
    intro p
    have hp : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    have hy : ((p : ℕ) : ℝ) ^ (-x) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have hy0 : 0 < ((p : ℕ) : ℝ) ^ (-x) := Real.rpow_pos_of_pos (by linarith) _
    have hc : (coeff d (p : ℕ) : ℝ) ≤ 1 := by exact_mod_cast coeff_le_one d p
    have hpos : 0 ≤ 1 - (coeff d (p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-x) := by nlinarith
    rw [chi_apply, ZMod.val_natCast, coeff_mod]
    simp only [hg]
    rw [Complex.ofReal_neg, Complex.ofReal_log hpos]
    have hcp : ((((p : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ) = ((p : ℕ) : ℂ) ^ (-(x : ℂ)) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast
      rfl
    push_cast
    rw [hcp]
  have e : (∑' p : Nat.Primes, -Complex.log (1 - chi d ((p : ℕ) : ZMod (4 * d)) *
      ((p : ℕ) : ℂ) ^ (-(x : ℂ)))) = ∑' p, (g p : ℂ) := tsum_congr key
  rw [e, ← Complex.ofReal_tsum, ← Complex.ofReal_exp]
  exact ⟨_, Real.exp_pos _, rfl⟩

lemma L_one (d : ℕ) [NeZero d] :
    (DirichletCharacter.LFunction (chi d) 1).im = 0 ∧
      0 ≤ (DirichletCharacter.LFunction (chi d) 1).re := by
  have hc : Continuous fun x : ℝ => DirichletCharacter.LFunction (chi d) x :=
    (DirichletCharacter.differentiable_LFunction (chi_ne_one d)).continuous.comp
      Complex.continuous_ofReal
  have ht : Filter.Tendsto (fun x : ℝ => DirichletCharacter.LFunction (chi d) x)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (DirichletCharacter.LFunction (chi d) 1)) := by
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using this
  have hev : ∀ᶠ x : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      (DirichletCharacter.LFunction (chi d) (x : ℂ)).im = 0 ∧
        0 ≤ (DirichletCharacter.LFunction (chi d) (x : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨r, hr, e⟩ := L_real_pos d hx
    rw [e]
    simp [hr.le]
  have hre := (Complex.continuous_re.tendsto _).comp ht
  have him := (Complex.continuous_im.tendsto _).comp ht
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · exact le_of_tendsto him (hev.mono fun x hx => hx.1.le)
  · exact ge_of_tendsto him (hev.mono fun x hx => hx.1.ge)
  · exact ge_of_tendsto hre (hev.mono fun x hx => hx.2)

lemma value_nonneg (m : ℕ) : 0 ≤ value m := by
  rw [value_eq]
  exact (L_one (m + 1)).2

lemma value_zero_pos : 0 < value 0 := by
  rw [value_eq]
  rcases (L_one (0 + 1)).2.lt_or_eq with h | h
  · exact h
  · exfalso
    apply DirichletCharacter.LFunction_apply_one_ne_zero (chi_ne_one (0 + 1))
    exact Complex.ext (by simp [← h]) (by simp [(L_one (0 + 1)).1])

lemma coeff_sq (k b : ℕ) (hb : b.Coprime (4 * k ^ 2)) : coeff (k ^ 2) b = coeff 1 b := by
  have hodd : Odd b := by
    have : b.Coprime 2 := Nat.Coprime.coprime_dvd_right (Dvd.intro (2 * k ^ 2) (by ring)) hb
    exact Nat.coprime_two_right.1 this
  have hk : Int.gcd (k : ℤ) b = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (Nat.Coprime.coprime_dvd_right (Dvd.intro (4 * k) (by ring)) hb).symm
  unfold coeff
  rw [if_pos hodd, if_pos hodd]
  push_cast
  rw [show -((k : ℤ) ^ 2) = -1 * (k : ℤ) ^ 2 by ring, jacobiSym.mul_left, jacobiSym.sq_one' hk,
    mul_one]

lemma chi_sq (k : ℕ) [NeZero k] :
    chi (k ^ 2) = DirichletCharacter.changeLevel
      (show 4 * 1 ∣ 4 * k ^ 2 from ⟨k ^ 2, by ring⟩) (chi 1) := by
  ext a
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, chi_apply, chi_apply, ZMod.cast_eq_val,
    ZMod.val_natCast, coeff_mod, coeff_sq k _ (ZMod.val_coe_unit_coprime a)]

lemma L_sq (k : ℕ) [NeZero k] :
    DirichletCharacter.LFunction (chi (k ^ 2)) 1 = DirichletCharacter.LFunction (chi 1) 1 *
      ∏ p ∈ (4 * k ^ 2).primeFactors, ((1 - (coeff 1 p : ℝ) / p : ℝ) : ℂ) := by
  rw [chi_sq k, DirichletCharacter.LFunction_changeLevel _ _ (Or.inl (chi_ne_one 1))]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [chi_apply, ZMod.val_natCast, coeff_mod, Complex.cpow_neg_one]
  push_cast
  ring

lemma value_sub (d : ℕ) [NeZero d] :
    value (d - 1) = (DirichletCharacter.LFunction (chi d) 1).re := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  simp [value_eq]

lemma coeff_one_three (p : ℕ) (h : p % 4 = 3) : coeff 1 p = -1 := by
  have hb : Odd p := by rw [Nat.odd_iff]; omega
  unfold coeff
  rw [if_pos hb]
  push_cast
  rw [jacobiSym.at_neg_one hb, ZMod.χ₄_nat_three_mod_four h]

lemma one_add_sum_le_prod (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p) :
    1 + ∑ p ∈ S, g p ≤ ∏ p ∈ S, (1 + g p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun p hp => hg p (Finset.mem_insert_of_mem hp))
    have h2 := hg a (Finset.mem_insert_self a S)
    have h3 : 0 ≤ ∑ p ∈ S, g p := Finset.sum_nonneg fun p hp => hg p (Finset.mem_insert_of_mem hp)
    nlinarith

lemma value_big (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3) :
    value 0 * (1 + ∑ p ∈ S, (1 / p : ℝ)) ≤ value ((∏ p ∈ S, p) ^ 2 - 1) := by
  set k := ∏ p ∈ S, p with hk
  have hk0 : k ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).1.ne_zero
  have : NeZero k := ⟨hk0⟩
  rw [value_sub, L_sq, ← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  have hv : value 0 = (DirichletCharacter.LFunction (chi 1) 1).re := value_eq 0
  rw [← hv]
  apply mul_le_mul_of_nonneg_left _ (value_nonneg 0)
  have hsub : S ⊆ (4 * k ^ 2).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors]
    refine ⟨(hS p hp).1, ?_, by positivity⟩
    exact Dvd.dvd.mul_left (Dvd.dvd.pow (Finset.dvd_prod_of_mem _ hp) two_ne_zero) 4
  rw [← Finset.prod_subset hsub]
  · calc 1 + ∑ p ∈ S, (1 / p : ℝ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℝ)) :=
          one_add_sum_le_prod S _ (fun p _ => by positivity)
      _ = _ := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [coeff_one_three p (hS p hp).2]
          push_cast
          ring
  · intro p hp hpS
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨pp, hdvd, -⟩ := hp
    have h2 : p = 2 := by
      rcases (Nat.Prime.dvd_mul pp).1 hdvd with h | h
      · have : p ∣ 2 ^ 2 := by norm_num; exact h
        exact (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow this)
      · exfalso
        have h' : p ∣ k := pp.dvd_of_dvd_pow h
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff pp.prime _).1 h'
        have := (Nat.prime_dvd_prime_iff_eq pp (hS q hq).1).1 hpq
        exact hpS (this ▸ hq)
    subst h2
    simp [coeff]


lemma not_summable_three_mod_four :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n % 4 = 3 then (1 / n : ℝ) else 0) := by
  set F : ℕ → ℝ := fun n => if n.Prime ∧ n % 4 = 3 then (1 / n : ℝ) else 0 with hF
  intro hFs
  have hF0 : ∀ n, 0 ≤ F n := fun n => by
    simp only [hF]
    split_ifs <;> positivity
  set a : ZMod 4 := 3 with ha_def
  have ha : IsUnit a := by
    have := (ZMod.isUnit_iff_coprime 3 4).2 (by norm_num)
    exact_mod_cast this
  have htot : ((Nat.totient 4 : ℕ) : ℝ)⁻¹ = 1 / 2 := by
    rw [show Nat.totient 4 = 2 by decide]
    norm_num
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, ∑' k, F (k + Y) < 1 / 4 :=
    ((tendsto_order.1 (tendsto_sum_nat_add F)).2 (1 / 4) (by norm_num)).exists
  set T : ℕ → ℝ := fun n => if Y ≤ n then F n else 0 with hT
  have hT0 : ∀ n, 0 ≤ T n := fun n => by
    simp only [hT]
    split_ifs
    · exact hF0 n
    · exact le_rfl
  have hTs : Summable T := Summable.of_nonneg_of_le hT0 (fun n => by
    simp only [hT]
    split_ifs
    · exact le_rfl
    · exact hF0 n) hFs
  have hTsum : ∑' n, T n ≤ 1 / 4 := by
    rw [← hTs.sum_add_tsum_nat_add Y]
    have h1 : ∑ i ∈ Finset.range Y, T i = 0 := Finset.sum_eq_zero fun i hi => by
      simp only [hT]
      rw [if_neg]
      simp at hi
      omega
    have h2 : ∑' i, T (i + Y) = ∑' i, F (i + Y) :=
      tsum_congr fun i => by
        simp only [hT]
        rw [if_pos (by omega)]
    rw [h1, h2]
    linarith
  set g : ℕ → ℝ := fun n =>
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n +
      (if n < Y then Real.log Y else 0) with hg
  have hgs : Summable g := by
    apply Summable.add (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a)
    apply summable_of_ne_finset_zero (s := Finset.range Y)
    intro n hn
    simp at hn
    rw [if_neg (by omega)]
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]
    have h1 : 0 ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) := by
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
    have h2 : 0 ≤ (if n < Y then Real.log Y else 0) := by
      split_ifs
      · exact Real.log_natCast_nonneg Y
      · exact le_rfl
    have h3 := div_nonneg h1 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  set G := ∑' n, g n
  have key : ∀ x : ℝ, x ∈ Set.Ioc 1 2 → (1 / 4) / (x - 1) ≤ C + G := by
    intro x hx
    have hx1 : 0 < x - 1 := by linarith [hx.1]
    have bound : ∀ n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x ≤
        g n + T n / (x - 1) := by
      intro n
      have hres0 := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
      have hgn := hg0 n
      have hTn : 0 ≤ T n / (x - 1) := div_nonneg (hT0 n) hx1.le
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [ArithmeticFunction.vonMangoldt.residueClass_apply_zero, zero_div]
        linarith
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnx : (n : ℝ) ≤ (n : ℝ) ^ x := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hx.1.le
      have hnxpos : 0 < (n : ℝ) ^ x := by linarith
      by_cases hp : n.Prime
      · by_cases hYn : n < Y
        · have e1 : ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x ≤
              ArithmeticFunction.vonMangoldt.residueClass a n := div_le_self hres0 (by linarith)
          have e2 : ArithmeticFunction.vonMangoldt.residueClass a n ≤ Real.log n :=
            (ArithmeticFunction.vonMangoldt.residueClass_le a n).trans
              ArithmeticFunction.vonMangoldt_le_log
          have e3 : Real.log n ≤ Real.log Y :=
            Real.log_le_log (by positivity) (by exact_mod_cast hYn.le)
          have e4 : g n = 0 / n + Real.log Y := by simp only [hg, if_pos hp, if_pos hYn]
          rw [e4]
          simp only [zero_div, zero_add]
          linarith
        · by_cases hmod : (n : ZMod 4) = a
          · have hres : ArithmeticFunction.vonMangoldt.residueClass a n = Real.log n := by
              rw [← ArithmeticFunction.vonMangoldt_apply_prime hp]
              exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 4) = a}) hmod _
            have h4 : n % 4 = 3 := by
              have := congrArg ZMod.val hmod
              rw [ZMod.val_natCast] at this
              exact this
            have hTe : T n = 1 / n := by
              simp only [hT, hF]
              rw [if_pos (by omega), if_pos ⟨hp, h4⟩]
            rw [hTe, hres, div_le_iff₀ hnxpos]
            have hl := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) n) hx1
            have hsub : (n : ℝ) ^ (x - 1) = (n : ℝ) ^ x / n :=
              Real.rpow_sub_one (by positivity) x
            rw [hsub] at hl
            have : (n : ℝ) ^ x / n / (x - 1) = 1 / n / (x - 1) * (n : ℝ) ^ x := by
              field_simp
            rw [this] at hl
            nlinarith
          · have hres : ArithmeticFunction.vonMangoldt.residueClass a n = 0 :=
              Set.indicator_of_notMem (s := {n : ℕ | (n : ZMod 4) = a}) hmod _
            rw [hres, zero_div]
            linarith
      · have e4 : g n = ArithmeticFunction.vonMangoldt.residueClass a n / n +
            (if n < Y then Real.log Y else 0) := by simp only [hg, if_neg hp]
        have e5 : 0 ≤ (if n < Y then Real.log Y else 0) := by
          split_ifs
          · exact Real.log_natCast_nonneg Y
          · exact le_rfl
        have e6 : ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x ≤
            ArithmeticFunction.vonMangoldt.residueClass a n / n :=
          div_le_div_of_nonneg_left hres0 (by positivity) hnx
        rw [e4]
        linarith
    have hL : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt <|
          by exact_mod_cast hx.1
    have hR : Summable fun n => g n + T n / (x - 1) := hgs.add (hTs.div_const _)
    have h1 := Summable.tsum_le_tsum bound hL hR
    rw [Summable.tsum_add hgs (hTs.div_const _), tsum_div_const] at h1
    have h2 := hC hx
    rw [htot] at h2
    have h3 : (∑' n, T n) / (x - 1) ≤ (1 / 4) / (x - 1) := div_le_div_of_nonneg_right hTsum hx1.le
    have h4 : (1 / 2) / (x - 1) = (1 / 4) / (x - 1) + (1 / 4) / (x - 1) := by ring
    linarith
  set K := C + G
  set t : ℝ := 1 / (8 * (|K| + 1)) with ht_def
  have hK := abs_nonneg K
  have ht : 0 < t := by positivity
  have ht8 : t * (8 * (|K| + 1)) = 1 := by
    rw [ht_def]
    field_simp
  have htle : t ≤ 1 := by nlinarith
  have hkey := key (1 + t) ⟨by linarith, by linarith⟩
  rw [show 1 + t - 1 = t by ring, div_le_iff₀ ht] at hkey
  have := mul_le_mul_of_nonneg_right (le_abs_self K) ht.le
  nlinarith

theorem main_aux : ¬ BddAbove (Set.range value) ∧ ∀ m, 0 ≤ value m := by
  refine ⟨?_, value_nonneg⟩
  rintro ⟨M, hM⟩
  have hF0 : ∀ n : ℕ, 0 ≤ (if n.Prime ∧ n % 4 = 3 then (1 / n : ℝ) else 0) := fun n => by
    split_ifs <;> positivity
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hF0).1 not_summable_three_mod_four
  obtain ⟨N, hN⟩ := (hdiv.eventually_gt_atTop (M / value 0)).exists
  set S := (Finset.range N).filter (fun n => n.Prime ∧ n % 4 = 3) with hS_def
  have hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 := fun p hp => (Finset.mem_filter.1 hp).2
  have hsum : ∑ p ∈ S, (1 / p : ℝ) = ∑ i ∈ Finset.range N,
      (if i.Prime ∧ i % 4 = 3 then (1 / i : ℝ) else 0) := Finset.sum_filter _ _
  have hb := value_big S hS
  have hle := hM (Set.mem_range_self ((∏ p ∈ S, p) ^ 2 - 1))
  have hc := value_zero_pos
  rw [hsum] at hb
  rw [div_lt_iff₀' hc] at hN
  nlinarith


end OMA.S_mo_326152

theorem OMA.solution : type_of% @OMA.S_mo_326152.main := @OMA.S_mo_326152.main_aux
