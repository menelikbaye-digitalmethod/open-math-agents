import OMAStatements.S_oeis_a369897

open OMA.S_oeis_a369897

private theorem affine_takes_value {K : Type*} [Field K] {m : K} (hm : m ≠ 0)
    (c y : K) : ∃ t : K, m * t + c = y := by
  refine ⟨(y - c) / m, ?_⟩
  rw [mul_comm m, div_mul_cancel₀ _ hm, sub_add_cancel]

-- The two forms have no common zero. If both slopes are nonzero,
-- choose the first form so that the weighted values are 1 and 2.
private theorem local_avoidance {K : Type*} [Field K] {a b u v : K}
    (h : b * v = a * u + 1) (h₂ : (2 : K) ≠ 0 ∨ a = 0 ∨ b = 0) :
    ∃ t : K, b * t + u ≠ 0 ∧ a * t + v ≠ 0 := by
  have relation (t : K) : b * (a * t + v) = a * (b * t + u) + 1 := by
    linear_combination h
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      simp [ha, hb] at h
    obtain ⟨t, ht⟩ := affine_takes_value hb u 1
    refine ⟨t, ht.trans_ne one_ne_zero, ?_⟩
    intro hz
    have hr := relation t
    rw [hz, ha, mul_zero, zero_mul, zero_add] at hr
    exact zero_ne_one hr
  by_cases hb : b = 0
  · obtain ⟨t, ht⟩ := affine_takes_value ha v 1
    refine ⟨t, ?_, ht.trans_ne one_ne_zero⟩
    intro hz
    have hr := relation t
    rw [hz, hb, zero_mul, mul_zero, zero_add] at hr
    exact zero_ne_one hr
  have htwo : (2 : K) ≠ 0 := h₂.resolve_right (not_or_intro ha hb)
  obtain ⟨t, ht⟩ := affine_takes_value hb u a⁻¹
  refine ⟨t, ht.trans_ne (inv_ne_zero ha), ?_⟩
  intro hz
  have hr := relation t
  rw [hz, mul_zero, ht, mul_inv_cancel₀ ha, one_add_one_eq_two] at hr
  exact htwo hr.symm

private theorem admissible_pair {a b : ℕ} {u v : ℤ}
    (h : (b : ℤ) * v = (a : ℤ) * u + 1) (he : Even a ∨ Even b)
    (p : ℕ) (hp : p.Prime) :
    ∃ t : ℤ, ¬ (p : ℤ) ∣ (b : ℤ) * t + u ∧ ¬ (p : ℤ) ∣ (a : ℤ) * t + v := by
  let : Fact p.Prime := ⟨hp⟩
  have hmod : (b : ZMod p) * (v : ZMod p) = (a : ZMod p) * (u : ZMod p) + 1 := by
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] using
      congrArg (fun z : ℤ => (z : ZMod p)) h
  have h₂ : (2 : ZMod p) ≠ 0 ∨ (a : ZMod p) = 0 ∨ (b : ZMod p) = 0 := by
    by_cases htwo : p = 2
    · subst p
      refine Or.inr (he.imp ?_ ?_)
      · exact fun ha => (ZMod.natCast_eq_zero_iff a 2).2 (even_iff_two_dvd.mp ha)
      · exact fun hb => (ZMod.natCast_eq_zero_iff b 2).2 (even_iff_two_dvd.mp hb)
    · refine Or.inl ?_
      intro hz
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      exact htwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  obtain ⟨t, ht₀, ht₁⟩ := local_avoidance hmod h₂
  refine ⟨(t.val : ℤ), ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] using ht₀
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] using ht₁

private theorem intCast_prime_toNat {x : ℤ} (h : x.toNat.Prime) : (x.toNat : ℤ) = x := by
  have hpos := h.pos
  exact Int.toNat_of_nonneg (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a369897.main := by
  intro a b ha hb hab he dickson
  have ha₀ : a ≠ 0 := ha.1
  have hb₀ : b ≠ 0 := hb.1
  let u : ℤ := -a.gcdA b
  let v : ℤ := a.gcdB b
  have hbezout : (b : ℤ) * v = (a : ℤ) * u + 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hab.gcd_eq_one, Nat.cast_one] at h
    dsimp [u, v]
    linear_combination -h
  let A : Fin 2 → ℕ := ![b, a]
  let B : Fin 2 → ℤ := ![u, v]
  have hA : ∀ i, 0 < A i := by
    intro i
    fin_cases i
    · exact Nat.pos_of_ne_zero hb₀
    · exact Nat.pos_of_ne_zero ha₀
  have hAdm : ∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ i,
      ¬ (p : ℤ) ∣ (A i : ℤ) * t + B i := by
    intro p hp
    obtain ⟨t, ht₀, ht₁⟩ := admissible_pair hbezout he p hp
    refine ⟨t, ?_⟩
    intro i
    fin_cases i
    · exact ht₀
    · exact ht₁
  have hInf := dickson 2 (by decide) A B hA hAdm
  let k (n : ℕ) : ℕ := a * ((b : ℤ) * (n : ℤ) + u).toNat
  refine Set.infinite_of_injOn_mapsTo (f := k) ?_ ?_ hInf
  · intro m hm n hn hmn
    have hpm : ((b : ℤ) * (m : ℤ) + u).toNat.Prime := hm.2 0
    have hpn : ((b : ℤ) * (n : ℤ) + u).toNat.Prime := hn.2 0
    have hq := mul_left_cancel₀ ha₀ hmn
    have hx := congrArg (fun j : ℕ => (j : ℤ)) hq
    rw [intCast_prime_toNat hpm, intCast_prime_toNat hpn] at hx
    have hbZ : (b : ℤ) ≠ 0 := by exact_mod_cast hb₀
    have hcast : (m : ℤ) = (n : ℤ) :=
      mul_left_cancel₀ hbZ (add_right_cancel hx)
    exact_mod_cast hcast
  · intro n hn
    let p : ℕ := ((b : ℤ) * (n : ℤ) + u).toNat
    let q : ℕ := ((a : ℤ) * (n : ℤ) + v).toNat
    have hp : p.Prime := hn.2 0
    have hq : q.Prime := hn.2 1
    have hNext : k n + 1 = b * q := by
      change a * p + 1 = b * q
      have hpCast : (p : ℤ) = (b : ℤ) * (n : ℤ) + u := intCast_prime_toNat hp
      have hqCast : (q : ℤ) = (a : ℤ) * (n : ℤ) + v := intCast_prime_toNat hq
      have hCast : (a : ℤ) * (p : ℤ) + 1 = (b : ℤ) * (q : ℤ) := by
        rw [hpCast, hqCast]
        linear_combination -hbezout
      exact_mod_cast hCast
    refine ⟨⟨Nat.IsAlmostPrime.mul ha hp.isAlmostPrime_one, ?_⟩, p, q, hp, hq, rfl, hNext⟩
    rw [hNext]
    exact Nat.IsAlmostPrime.mul hb hq.isAlmostPrime_one
