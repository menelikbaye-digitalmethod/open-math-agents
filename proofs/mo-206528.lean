import OMAStatements.S_mo_206528

/-!
Proof of `OMA.S_mo_206528.main` (MathOverflow 206528, the recursion with `f = cos`).

Outline. Note `π/2 = [1; 2/(π-2)]`, and let `t n` be the complete quotients of `2/(π-2)`
(`t 0 = 2/(π-2)`, `t (n+1) = 1 / fract (t n)`); they are irrational and `> 1`.
1. Mittag-Leffler expansion of cot (Mathlib's `summable_cotTerm` and
   `tendsto_logDeriv_euler_cot_sub`, behind `cot_series_rep'`): at a real `y` with `cos y ≠ 0`
   the paired series sums to `-tan y - 1/(y - π/2)` (`hasSum_term`); `f' / f = -tan`, so the floor
   argument becomes `(-1)^h / (q_h^2 (π/2 - r_h)) - q_(h-1)/q_h`.
2. Invariant (`invariant`), by induction on `h`: `q h ≥ 1`, `q (h-1) ≥ 0`,
   `p h q (h-1) - p (h-1) q h = (-1)^(h+1)` and `π/2 (q h t h + q (h-1)) = p h t h + p (h-1)`.
   Under it the floor argument equals `t h` exactly (`floor_arg_eq`), so `c (h+1) = ⌊t h⌋`.
3. `r h` is rational and `π` irrational, so `cos (r h) ≠ 0`: no division by zero, no pole.
4. `⌊t n⌋` is the partial quotient number `n` of `2/(π-2)` in Mathlib's `GenContFract.of`.
-/

open Real

namespace OMA.P206528
open OMA.S_mo_206528

theorem hasSum_cot_real (z : ℝ) (hz : ∀ m : ℤ, (m : ℝ) ≠ z) :
    HasSum (fun n : ℕ => 1 / (z - (n + 1)) + 1 / (z + (n + 1)))
      (π * Real.cot (π * z) - 1 / z) := by
  have hzC : (z : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨m, hm⟩
    exact hz m (by exact_mod_cast hm)
  have h1 := (Summable.hasSum_iff_tendsto_nat (summable_cotTerm hzC)).mpr
    (tendsto_logDeriv_euler_cot_sub hzC)
  rw [← Complex.hasSum_ofReal]
  convert h1 using 1
  · funext n
    push_cast
    rfl
  · push_cast [Complex.ofReal_cot]
    rfl

/-- The paired series of the question, summed: `∑ term x j = -tan x - 1/(x - π/2)`. -/
theorem hasSum_term (x : ℝ) (hx : Real.cos x ≠ 0) :
    HasSum (term x) (-(Real.sin x / Real.cos x) - 1 / (x - π / 2)) := by
  set z : ℝ := x / π - 1 / 2 with hzdef
  have hpz : π * z = x - π / 2 := by
    rw [hzdef]; field_simp
  have hz : ∀ m : ℤ, (m : ℝ) ≠ z := by
    intro m hm
    apply hx
    rw [Real.cos_eq_zero_iff]
    refine ⟨m, ?_⟩
    rw [hm]
    linear_combination -hpz
  have H := (hasSum_cot_real z hz).mul_left π⁻¹
  set g : ℕ → ℝ := fun n => π⁻¹ * (1 / (z - (n : ℝ)) + 1 / (z + (n : ℝ))) with hg
  have hterm : term x = fun j : ℕ+ => g j := by
    funext j
    simp only [term, k, div_one, hg]
    have e1 : x - (((j : ℕ) : ℝ) + 1 / 2) * π = π * (z - ((j : ℕ) : ℝ)) := by
      rw [mul_sub, hpz]; ring
    have e2 : x - (-((j : ℕ) : ℝ) + 1 / 2) * π = π * (z + ((j : ℕ) : ℝ)) := by
      rw [mul_add, hpz]; ring
    rw [e1, e2]
    simp only [one_div, mul_inv]
    ring
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have H2 : HasSum (fun n : ℕ => g (n + 1)) (-(Real.sin x / Real.cos x) - 1 / (x - π / 2)) := by
    have e : (fun n : ℕ => g (n + 1)) =
        fun i : ℕ => π⁻¹ * (1 / (z - ((i : ℝ) + 1)) + 1 / (z + ((i : ℝ) + 1))) := by
      funext n
      simp only [hg]
      push_cast
      ring
    have v : -(Real.sin x / Real.cos x) - 1 / (x - π / 2) =
        π⁻¹ * (π * Real.cot (π * z) - 1 / z) := by
      have hzpi : 1 / (x - π / 2) = π⁻¹ * (1 / z) := by
        rw [← hpz]; simp only [one_div, mul_inv]
      rw [hzpi, hpz, Real.cot_eq_cos_div_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
        div_neg, mul_sub, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    rw [e, v]
    exact H
  rw [hterm]
  exact (hasSum_pnat_iff_hasSum_succ (f := g)).mpr H2

/-- The complete quotients of `2/(π-2)`. -/
noncomputable def t : ℕ → ℝ
  | 0 => 2 / (π - 2)
  | n + 1 => (Int.fract (t n))⁻¹

theorem t_irrational : ∀ n, Irrational (t n)
  | 0 => by
      show Irrational (2 / (π - 2))
      have h1 : Irrational (π - ((2 : ℕ) : ℝ)) := irrational_pi.sub_natCast 2
      have h2 := h1.natCast_div (m := 2) (by norm_num)
      simpa using h2
  | n + 1 => by
      show Irrational (Int.fract (t n))⁻¹
      rw [Int.fract]
      exact ((t_irrational n).sub_intCast _).inv

theorem t_fract_ne_zero (n : ℕ) : Int.fract (t n) ≠ 0 := by
  rw [Int.fract]
  exact ((t_irrational n).sub_intCast _).ne_zero

theorem one_lt_t : ∀ n, 1 < t n
  | 0 => by
      show 1 < 2 / (π - 2)
      rw [lt_div_iff₀ (by linarith [Real.pi_gt_three])]
      linarith [Real.pi_lt_d2]
  | n + 1 => by
      show 1 < (Int.fract (t n))⁻¹
      have h0 : 0 < Int.fract (t n) :=
        lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (t_fract_ne_zero n))
      exact (one_lt_inv₀ h0).mpr (Int.fract_lt_one _)

theorem stream_eq (n : ℕ) : GenContFract.IntFractPair.stream (2 / (π - 2) : ℝ) n =
    some (GenContFract.IntFractPair.of (t n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GenContFract.IntFractPair.stream_succ_of_some ih (t_fract_ne_zero n)]
    rfl

theorem of_h_eq : (GenContFract.of (2 / (π - 2) : ℝ)).h = (⌊t 0⌋ : ℝ) :=
  GenContFract.of_h_eq_floor

theorem of_partDens_eq (n : ℕ) :
    (GenContFract.of (2 / (π - 2) : ℝ)).partDens.get? n = some (⌊t (n + 1)⌋ : ℝ) := by
  rw [GenContFract.partDen_eq_s_b
    (GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (stream_eq (n + 1)))]
  rfl

theorem cos_rat_ne_zero (a b : ℤ) : Real.cos ((a : ℝ) / (b : ℝ)) ≠ 0 := by
  intro h
  rw [Real.cos_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  have h2m : (2 * (m : ℝ) + 1) ≠ 0 := by
    have : (2 * m + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hπ : π = 2 * ((a : ℝ) / b) / (2 * m + 1) := by
    rw [hm]; field_simp
  apply irrational_pi
  refine ⟨2 * ((a : ℚ) / b) / (2 * m + 1), ?_⟩
  rw [hπ]
  push_cast
  ring

theorem f_eq : f = Real.cos := by
  funext x
  simp [f, k]

theorem deriv_f (x : ℝ) : deriv f x = -Real.sin x := by
  rw [f_eq, Real.deriv_cos]

/-- The algebra behind the floor formula, over abstract reals. -/
theorem alg_identity (r τ b b' u sn cs : ℝ) (hb0 : b ≠ 0) (hcs : cs ≠ 0) (hu2 : u * u = 1)
    (hdiff : (r - π / 2) * (b * (b * τ + b')) = -u) :
    (-u) * (-sn) / (b ^ 2 * cs) - b' / b + u / b ^ 2 * (-(sn / cs) - 1 / (r - π / 2)) = τ := by
  have hd0 : r - π / 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdiff
    have hu0 : u = 0 := by linarith
    rw [hu0] at hu2
    norm_num at hu2
  have hinv : 1 / (r - π / 2) = -(u * (b * (b * τ + b'))) := by
    rw [div_eq_iff hd0]
    linear_combination u * hdiff - hu2
  rw [hinv]
  calc (-u) * (-sn) / (b ^ 2 * cs) - b' / b + u / b ^ 2 * (-(sn / cs) - -(u * (b * (b * τ + b'))))
      = (u * u) * (b * τ + b') / b - b' / b := by field_simp; ring
    _ = τ := by rw [hu2]; field_simp; ring

/-- One step: if the convergent data at step `h` satisfy the invariant, the question's floor
argument equals the complete quotient `t h`. -/
theorem floor_arg_eq (a a' b b' : ℤ) (h : ℕ) (hb : 1 ≤ b)
    (hdet : a * b' - a' * b = (-1) ^ (h + 1))
    (hx : π / 2 * ((b : ℝ) * t h + b') = (a : ℝ) * t h + a') :
    (-1 : ℝ) ^ (h + 1) * deriv f ((a : ℝ) / b) / ((b : ℝ) ^ 2 * f ((a : ℝ) / b))
        - (b' : ℝ) / (b : ℝ)
        + (-1 : ℝ) ^ h / (b : ℝ) ^ 2 * ∑' j : ℕ+, term ((a : ℝ) / b) j = t h := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hcos : Real.cos ((a : ℝ) / b) ≠ 0 := cos_rat_ne_zero a b
  have hdetR : (a : ℝ) * b' - a' * b = (-1) ^ (h + 1) := by exact_mod_cast hdet
  have hu2 : ((-1 : ℝ) ^ h) * ((-1 : ℝ) ^ h) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpow : ((-1 : ℝ) ^ (h + 1)) = -((-1 : ℝ) ^ h) := by rw [pow_succ]; ring
  have hab : (a : ℝ) / b * b = a := div_mul_cancel₀ _ hb0
  have hdiff : ((a : ℝ) / b - π / 2) * (b * (b * t h + b')) = -((-1 : ℝ) ^ h) := by
    linear_combination ((b : ℝ) * t h + b') * hab - (b : ℝ) * hx + hdetR + hpow
  rw [(hasSum_term _ hcos).tsum_eq, deriv_f, f_eq, hpow]
  exact alg_identity _ _ _ _ _ _ _ hb0 hcos hu2 hdiff

/-- The invariant of the recursion: `q h ≥ 1`, `q (h - 1) ≥ 0`, the determinant identity, and
`π/2 = (p h t + p (h-1)) / (q h t + q (h-1))` with `t` the complete quotient. -/
theorem invariant (p q c : ℤ → ℤ) (r : ℤ → ℝ)
    (hp0 : p 0 = 1) (hpm : p (-1) = 1) (hq0 : q 0 = 1) (hqm : q (-1) = 0)
    (hp : ∀ h : ℤ, 1 ≤ h → p h = c h * p (h - 1) + p (h - 2))
    (hq : ∀ h : ℤ, 1 ≤ h → q h = c h * q (h - 1) + q (h - 2))
    (hr : ∀ h : ℤ, r h = (p h : ℝ) / (q h : ℝ))
    (hc : ∀ h : ℕ, c ((h : ℤ) + 1) =
      ⌊(-1 : ℝ) ^ (h + 1) * deriv f (r h) / ((q h : ℝ) ^ 2 * f (r h))
        - (q ((h : ℤ) - 1) : ℝ) / (q h : ℝ)
        + (-1 : ℝ) ^ h / (q h : ℝ) ^ 2 * ∑' j : ℕ+, term (r h) j⌋) :
    ∀ h : ℕ, 1 ≤ q h ∧ 0 ≤ q ((h : ℤ) - 1) ∧
      p h * q ((h : ℤ) - 1) - p ((h : ℤ) - 1) * q h = (-1) ^ (h + 1) ∧
      π / 2 * ((q h : ℝ) * t h + q ((h : ℤ) - 1)) = (p h : ℝ) * t h + p ((h : ℤ) - 1) := by
  intro h
  induction h with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, hp0, hpm, hq0, hqm]
    refine ⟨le_refl _, le_refl _, by norm_num, ?_⟩
    show π / 2 * (((1 : ℤ) : ℝ) * (2 / (π - 2)) + ((0 : ℤ) : ℝ)) =
      ((1 : ℤ) : ℝ) * (2 / (π - 2)) + ((1 : ℤ) : ℝ)
    have : π - 2 ≠ 0 := by linarith [Real.pi_gt_three]
    push_cast
    field_simp
    ring
  | succ h ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hcf : c ((h : ℤ) + 1) = ⌊t h⌋ := by
      rw [hc h, hr h, floor_arg_eq (p h) (p ((h : ℤ) - 1)) (q h) (q ((h : ℤ) - 1)) h h1 h3 h4]
    have hp' := hp ((h : ℤ) + 1) (by omega)
    have hq' := hq ((h : ℤ) + 1) (by omega)
    have e1 : (h : ℤ) + 1 - 1 = h := by ring
    have e2 : (h : ℤ) + 1 - 2 = h - 1 := by ring
    rw [e1, e2, hcf] at hp' hq'
    have e3 : ((h + 1 : ℕ) : ℤ) = (h : ℤ) + 1 := by omega
    rw [e3, e1, hp', hq']
    have hfl : 1 ≤ ⌊t h⌋ := by
      rw [Int.le_floor]
      push_cast
      exact (one_lt_t h).le
    refine ⟨by nlinarith, by omega, by linear_combination (-1 : ℤ) * h3, ?_⟩
    have hfr : Int.fract (t h) ≠ 0 := t_fract_ne_zero h
    have ht1 : t (h + 1) = (Int.fract (t h))⁻¹ := rfl
    have hE : (⌊t h⌋ : ℝ) * t (h + 1) + 1 = t h * t (h + 1) := by
      rw [ht1]
      have hφ := mul_inv_cancel₀ hfr
      have hsplit := Int.floor_add_fract (t h)
      linear_combination (Int.fract (t h))⁻¹ * hsplit - hφ
    push_cast
    linear_combination t (h + 1) * h4 + (π / 2 * (q h : ℝ) - p h) * hE

end OMA.P206528

theorem OMA.solution : type_of% @OMA.S_mo_206528.main := by
  intro p q c r hp0 hpm hq0 hqm hp hq hr hc
  have inv := OMA.P206528.invariant p q c r hp0 hpm hq0 hqm hp hq hr hc
  have hcf : ∀ h : ℕ, c ((h : ℤ) + 1) = ⌊OMA.P206528.t h⌋ := by
    intro h
    obtain ⟨h1, _, h3, h4⟩ := inv h
    rw [hc h, hr h, OMA.P206528.floor_arg_eq _ _ _ _ h h1 h3 h4]
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, ?_, fun n => ?_⟩
  · have h1 : (1 : ℝ) ≤ q h := by exact_mod_cast (inv h).1
    exact ne_of_gt (by linarith)
  · rw [OMA.P206528.f_eq, hr h]
    exact OMA.P206528.cos_rat_ne_zero _ _
  · rw [hr h]
    exact (OMA.P206528.hasSum_term _ (OMA.P206528.cos_rat_ne_zero _ _)).summable
  · rw [OMA.P206528.of_h_eq]
    have h0 := hcf 0
    simp only [Nat.cast_zero, zero_add] at h0
    rw [h0]
  · rw [OMA.P206528.of_partDens_eq]
    have h0 := hcf (n + 1)
    have e : (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 2 := by omega
    rw [e] at h0
    rw [h0]
