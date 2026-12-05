import FormalConjectures.Wikipedia.Mahler32

/-! Shorter proof of `Mahler32.mahler_conjecture.variants.flatto_lagarias_pollington`. -/

open Filter Finset Mahler32 Int

lemma si {x : ℝ} (hz : ∃ z : ℤ, x = z) (hx : |x| < 1) : x = 0 := by
  obtain ⟨z, rfl⟩ := hz; have := abs_lt.mp hx
  norm_cast at this ⊢; omega

lemma cl (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n < 1)
    {ρ ε : ℝ} (hρ : 0 < ρ) (R : ρ < 1) (he : 0 < ε)
    (back : ∀ i j, |f (i + 1) - f (j + 1)| < ε → |f i - f j| = ρ * |f (i + 1) - f (j + 1)|) :
    ∃ i j, i < j ∧ f i = f j := by
  classical
  by_contra! a1
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  let g (v : Fin (K + 1) × Fin (K + 1)) : ℝ := if v.1 = v.2 then 1 else |f v.1 - f v.2|
  have a2 v : 0 < g v := by
    dsimp [g]; split
    · norm_num
    · rename_i hn
      exact abs_pos.mpr (sub_ne_zero.mpr ((lt_or_gt_of_ne hn).elim (a1 _ _) fun h => (a1 _ _ h).symm))
  let δ := univ.inf' (univ_nonempty : (univ : Finset (Fin (K + 1) × Fin (K + 1))).Nonempty) g
  have hd : 0 < δ := (lt_inf'_iff _).mpr fun i _ => a2 i
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos hd he) R
  let bn (i : Fin (K + 1)) := ⌊f (i.val + t) / ε⌋₊
  have a3 i : bn i < K := (Nat.floor_lt (div_nonneg (h0 _) he.le)).mpr <|
    ((div_lt_div_iff_of_pos_right he).mpr (h1 _)).trans hK
  obtain ⟨i, j, hij, b1⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨bn i, a3 i⟩ : Fin K)) (by simp)
  have a5 : |f (i.val + t) - f (j.val + t)| < ε := by
    have H (u : Fin (K + 1)) : (bn u : ℝ) * ε ≤ f (u.val + t) ∧ f (u.val + t) < (bn u + 1) * ε :=
      ⟨(le_div_iff₀ he).mp (Nat.floor_le (div_nonneg (h0 _) he.le)),
       (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)⟩
    have hi := H i; have hj := H j; rw [show bn i = bn j from congrArg Fin.val b1] at hi
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have a6 : ∀ (t i j : ℕ), |f (i + t) - f (j + t)| < ε →
      |f i - f j| ≤ ρ ^ t * |f (i + t) - f (j + t)| := fun t => by
    induction t with
    | zero => intros; simp
    | succ t ih =>
      intro i j h
      have h3 := back (i + t) (j + t) (by simpa [add_assoc] using h)
      have hs : |f (i + t) - f (j + t)| < ε :=
        h3 ▸ (mul_le_of_le_one_left (abs_nonneg _) R.le).trans_lt (by simpa [add_assoc] using h)
      exact (ih i j hs).trans_eq (by rw [h3, pow_succ]; simp [add_assoc, mul_assoc])
  have a4 : δ ≤ |f i - f j| := by simpa [g, hij] using inf'_le g (mem_univ (i, j))
  exact (not_lt_of_ge a4) ((a6 t i j a5).trans_lt
    ((mul_lt_mul_of_pos_left a5 (pow_pos hρ _)).trans ((lt_div_iff₀ he).mp ht)))

theorem OMA.solution : type_of% @Mahler32.mahler_conjecture.variants.flatto_lagarias_pollington := by
  intro p q hq hc hp
  let r := (p : ℝ) / q
  have P : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have Q : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have R : (q : ℝ) < p := by exact_mod_cast hp
  rw [Ω]
  refine le_csInf ⟨_, 1, by norm_num, rfl⟩ ?_
  rintro _ ⟨θ₀, t0, rfl⟩
  let F (n : ℕ) := fract (θ₀ * r ^ n)
  let U := limsup F atTop; let L := liminf F atTop
  change 1 / (p : ℝ) ≤ U - L
  by_contra! hn
  let δ := (1 / (p : ℝ) - (U - L)) / 4
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hu := eventually_lt_of_limsup_lt (show U < U + δ by linarith)
    (isBoundedUnder_of ⟨1, fun _ => (fract_lt_one _).le⟩)
  have hl := eventually_lt_of_lt_liminf (show L - δ < L by linarith)
    (isBoundedUnder_of ⟨0, fun _ => fract_nonneg _⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.and hu)
  let θ := θ₀ * r ^ N; let l := L - δ; let u := U + δ
  have t1 : 0 < θ := mul_pos t0 (pow_pos (div_pos P Q) _)
  have T : (p : ℝ) * (u - l) < 1 := by
    have : u - l < 1 / (p : ℝ) := by dsimp [u, l, δ]; linarith
    linarith [(lt_div_iff₀ P).mp this]
  let f (n : ℕ) := fract (θ * r ^ n)
  have Bd (n : ℕ) : f n ∈ Set.Icc l u := by
    have h3 := hN (N + n) (by omega)
    have : f n = F (N + n) := by dsimp [f, F, θ]; rw [mul_assoc, ← pow_add]
    rw [this]; exact ⟨h3.1.le, h3.2.le⟩
  have B (i j : ℕ) : |f i - f j| ≤ u - l := by
    obtain ⟨h1, h2⟩ := Bd i; obtain ⟨h3, h4⟩ := Bd j
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have S (n : ℕ) : ∃ z : ℤ, (p : ℝ) * f n - q * f (n + 1) = z := by
    refine ⟨(q : ℤ) * ⌊θ * r ^ (n + 1)⌋ - (p : ℤ) * ⌊θ * r ^ n⌋, ?_⟩
    simp only [f, fract, cast_sub, cast_mul, cast_natCast]
    have h3 : (q : ℝ) * r = p := by dsimp [r]; field_simp
    rw [pow_succ]; linear_combination -(θ * r ^ n) * h3
  have D (i j : ℕ) : ∃ z : ℤ, (p : ℝ) * (f i - f j) - q * (f (i + 1) - f (j + 1)) = z := by
    obtain ⟨x, hx⟩ := S i; obtain ⟨y, hy⟩ := S j; exact ⟨x - y, by push_cast; linarith⟩
  let ε := (1 - (p : ℝ) * (u - l)) / q
  have he : 0 < ε := div_pos (by linarith) Q
  have E2 : (q : ℝ) * ε = 1 - (p : ℝ) * (u - l) := by dsimp [ε]; field_simp
  have back (i j : ℕ) (h3 : |f (i + 1) - f (j + 1)| < ε) :
      |f i - f j| = ((q : ℝ) / p) * |f (i + 1) - f (j + 1)| := by
    have ha := abs_sub ((p : ℝ) * (f i - f j)) ((q : ℝ) * (f (i + 1) - f (j + 1)))
    simp only [abs_mul, abs_of_pos P, abs_of_pos Q] at ha
    have hz := si (D i j) (ha.trans_lt (by
      linarith only [mul_le_mul_of_nonneg_left (B i j) P.le, mul_lt_mul_of_pos_left h3 Q, E2]))
    have h4 := congrArg abs (sub_eq_zero.mp hz)
    simp only [abs_mul, abs_of_pos P, abs_of_pos Q] at h4; field_simp; linarith
  obtain ⟨i, j, hij, E3⟩ := cl f (fun _ => fract_nonneg _) (fun _ => fract_lt_one _)
    (div_pos Q P) ((div_lt_one P).mpr R) he back
  have eq (k : ℕ) : f (j + k) = f (i + k) := by
    induction k with
    | zero => simpa using E3.symm
    | succ k ih =>
      have ht := D (j + k) (i + k); rw [ih, sub_self, mul_zero, zero_sub] at ht
      have G := (abs_nonneg (f 0 - f 0)).trans (B 0 0)
      have h3 := mul_le_mul_of_nonneg_left (B (j + k + 1) (i + k + 1)) Q.le
      have h5 := si ht (by
        rw [abs_neg, abs_mul, abs_of_pos Q]; linarith [mul_le_mul_of_nonneg_right R.le G])
      exact sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h5)).resolve_left Q.ne')
  obtain ⟨z, hz⟩ := fract_eq_fract.mp (eq 0)
  change θ * r ^ (j + 0) - θ * r ^ (i + 0) = z at hz; simp only [Nat.add_zero] at hz
  have Z : 0 < z := by
    have := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ ((one_lt_div Q).mpr R) hij) t1
    exact_mod_cast (show (0 : ℝ) < z by linarith)
  let k := z.natAbs
  obtain ⟨w, hw⟩ := fract_eq_fract.mp (eq k)
  change θ * r ^ (j + k) - θ * r ^ (i + k) = w at hw
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← sub_mul, hz] at hw
  change (z : ℝ) * ((p : ℝ) / q) ^ k = w at hw
  rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ Q.ne')] at hw
  have he : z * (p : ℤ) ^ k = w * (q : ℤ) ^ k := by exact_mod_cast hw
  have hd : q ^ k ∣ p ^ k * z.natAbs := by
    simpa [natAbs_mul, natAbs_pow, Nat.mul_comm] using
      natAbs_dvd_natAbs.mpr (show (q : ℤ) ^ k ∣ z * (p : ℤ) ^ k from he ▸ dvd_mul_left _ _)
  exact (Nat.not_le_of_lt (Nat.lt_pow_self (n := k) hq))
    (Nat.le_of_dvd (natAbs_pos.mpr Z.ne') ((hc.symm.pow k k).dvd_of_dvd_mul_left hd))
