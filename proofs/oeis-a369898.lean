import OMAStatements.S_oeis_a369898

open OMA.S_oeis_a369898

private theorem admissiblePair {a b p : ℕ} (hp : p.Prime) (heven : Even a ∨ Even b)
    (x y : ℤ) (hxy : (b : ℤ) * y - (a : ℤ) * x = 1) :
    ∃ n : ℕ, ¬ ((p : ℤ) ∣ (b : ℤ) * n + x) ∧ ¬ ((p : ℤ) ∣ (a : ℤ) * n + y) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b
  let X : ZMod p := x
  let Y : ZMod p := y
  have hbase : B * Y - A * X = 1 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
      using congrArg (fun z : ℤ => (z : ZMod p)) hxy
  have hline (t : ZMod p) : B * (A * t + Y) - A * (B * t + X) = 1 := by
    linear_combination hbase
  have lift (c : ℕ) (d : ℤ) (t : ZMod p)
      (ht : (c : ZMod p) * t + (d : ZMod p) ≠ 0) :
      ¬ ((p : ℤ) ∣ (c : ℤ) * t.val + d) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using ht
  suffices ∃ t : ZMod p, B * t + X ≠ 0 ∧ A * t + Y ≠ 0 by
    obtain ⟨t, ht₁, ht₂⟩ := this
    exact ⟨t.val, lift b x t ht₁, lift a y t ht₂⟩
  by_cases hB : B = 0
  -- When one slope vanishes, the identity forces that form to be nonzero.
  · have hA : A ≠ 0 := by
      intro h
      simp [hB, h] at hbase
    let t := (1 - Y) / A
    have ht : A * t + Y = 1 := by
      dsimp [t]
      rw [mul_div_cancel₀ _ hA, sub_add_cancel]
    refine ⟨t, ?_, ?_⟩
    · intro h
      have hcontra := hline t
      rw [h, mul_zero, hB, zero_mul, sub_zero] at hcontra
      exact zero_ne_one hcontra
    · exact ht.trans_ne one_ne_zero
  · by_cases hA : A = 0
    · let t := (1 - X) / B
      have ht : B * t + X = 1 := by
        dsimp [t]
        rw [mul_div_cancel₀ _ hB, sub_add_cancel]
      refine ⟨t, ht.trans_ne one_ne_zero, ?_⟩
      intro h
      have hcontra := hline t
      rw [h, mul_zero, hA, zero_mul, sub_zero] at hcontra
      exact zero_ne_one hcontra
    -- If both slopes are nonzero, choose the parameter so that the two
    -- scaled values are 1 and 2. Evenness ensures that 2 is nonzero here.
    · have htwo : (2 : ZMod p) ≠ 0 := by
        intro h
        rcases heven with ⟨d, hd⟩ | ⟨d, hd⟩
        · apply hA
          change (a : ZMod p) = 0
          rw [hd, Nat.cast_add, ← two_mul, h, zero_mul]
        · apply hB
          change (b : ZMod p) = 0
          rw [hd, Nat.cast_add, ← two_mul, h, zero_mul]
      let t := (A⁻¹ - X) / B
      have ht : B * t + X = A⁻¹ := by
        dsimp [t]
        rw [mul_div_cancel₀ _ hB, sub_add_cancel]
      refine ⟨t, ht.trans_ne (inv_ne_zero hA), ?_⟩
      have hprod : B * (A * t + Y) = 2 := by
        have h := hline t
        rw [ht, mul_inv_cancel₀ hA] at h
        linear_combination h
      intro hz
      rw [hz, mul_zero] at hprod
      exact htwo hprod.symm

private theorem castPrimeValue {z : ℤ} (hz : z.toNat.Prime) : (z.toNat : ℤ) = z := by
  have := hz.pos
  exact Int.toNat_of_nonneg (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a369898.main := by
  intro a b ha hb hcop heven hd
  let x : ℤ := -a.gcdA b
  let y : ℤ := a.gcdB b
  have hxy : (b : ℤ) * y - (a : ℤ) * x = 1 := by
    calc
      (b : ℤ) * y - (a : ℤ) * x = (a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b := by
        dsimp [x, y]
        ring
      _ = 1 := by rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one]; rfl
  let slope : Fin 2 → ℤ := ![b, a]
  let intercept : Fin 2 → ℤ := ![x, y]
  let f (n : ℕ) : ℕ := ((b : ℤ) * n + x).toNat
  let g (n : ℕ) : ℕ := ((a : ℤ) * n + y).toNat
  have hslopes (i : Fin 2) : 1 ≤ slope i := by
    have ha₁ : (1 : ℤ) ≤ a := by exact_mod_cast ha.1
    have hb₁ : (1 : ℤ) ≤ b := by exact_mod_cast hb.1
    fin_cases i
    · exact hb₁
    · exact ha₁
  have hadm (p : ℕ) (hp : p.Prime) :
      ∃ n : ℕ, ∀ i, ¬ ((p : ℤ) ∣ slope i * n + intercept i) := by
    obtain ⟨n, hn₁, hn₂⟩ := admissiblePair hp heven x y hxy
    refine ⟨n, fun i => ?_⟩
    fin_cases i
    · exact hn₁
    · exact hn₂
  have hparams : Set.Infinite {n : ℕ | ∀ i, (slope i * n + intercept i).toNat.Prime} :=
    hd 2 slope intercept hslopes hadm
  have hinf : Set.Infinite {n : ℕ | (f n).Prime ∧ (g n).Prime} := by
    refine hparams.mono ?_
    intro n hn
    change ∀ i, (slope i * n + intercept i).toNat.Prime at hn
    exact ⟨hn 0, hn 1⟩
  refine Set.infinite_of_injOn_mapsTo (f := fun n => a * f n) ?_ ?_ hinf
  · intro m hm n hn heq
    have hfn : f m = f n := mul_left_cancel₀ (Nat.ne_of_gt ha.1) heq
    have hlinear : (b : ℤ) * m + x = (b : ℤ) * n + x := by
      calc
        (b : ℤ) * m + x = (f m : ℤ) := (castPrimeValue hm.1).symm
        _ = (f n : ℤ) := congrArg (fun v : ℕ => (v : ℤ)) hfn
        _ = (b : ℤ) * n + x := castPrimeValue hn.1
    have hb₀ : (b : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb.1
    have hinj := mul_left_cancel₀ hb₀ (add_right_cancel hlinear)
    exact_mod_cast hinj
  · intro n hn
    have hf : (f n).Prime := hn.1
    have hg : (g n).Prime := hn.2
    have hnext : a * f n + 1 = b * g n := by
      have hnextZ : (a : ℤ) * (f n : ℤ) + 1 = (b : ℤ) * (g n : ℤ) := by
        rw [castPrimeValue hf, castPrimeValue hg]
        linear_combination -hxy
      exact_mod_cast hnextZ
    refine ⟨⟨⟨Nat.mul_pos ha.1 hf.pos, ?_⟩, ⟨Nat.succ_pos _, ?_⟩⟩,
      f n, g n, hf, hg, rfl, hnext⟩
    · rw [ArithmeticFunction.cardFactors_mul (Nat.ne_of_gt ha.1) hf.ne_zero,
        ha.2, ArithmeticFunction.cardFactors_apply_prime hf]
    · rw [hnext, ArithmeticFunction.cardFactors_mul (Nat.ne_of_gt hb.1) hg.ne_zero,
        hb.2, ArithmeticFunction.cardFactors_apply_prime hg]
