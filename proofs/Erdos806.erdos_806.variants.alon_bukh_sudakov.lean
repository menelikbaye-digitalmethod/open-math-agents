import FormalConjectures.ErdosProblems.«806»

/-!
Short proof of the Alon-Bukh-Sudakov (2009) additive basis bound using exact
`q ^ k`-blocks, monotone `(block, chunk)`-pair counting, digit-by-digit shifts,
and elementary log/exp estimates.
-/

open Finset Filter Real
open scoped Pointwise

private lemma exists_shift {q : ℕ} (hq : 0 < q) (f : ℕ → ℕ) :
    ∀ k, ∃ t < q ^ k, ∀ i < k, (f i + t) / q ^ i % q = 0
  | 0 => ⟨0, by simp, by omega⟩
  | k + 1 => by
    obtain ⟨t, ht, hi⟩ := exists_shift hq f k
    let c := (q - (f k + t) / q ^ k % q) % q
    have hc : c < q := Nat.mod_lt _ hq
    refine ⟨t + q ^ k * c, by rw [pow_succ]; nlinarith, fun i hik => ?_⟩
    rw [← add_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
    · rw [show q ^ k = q ^ i * (q * q ^ (k - 1 - i)) by
          rw [← pow_succ', ← pow_add]; congr 1; omega,
        mul_assoc, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hq _), Nat.add_mul_mod_self_left]
      exact hi i hlt
    · rw [Nat.add_mul_div_left _ _ (pow_pos hq _)]
      dsimp only [c]
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt _ hq).le, Nat.mod_self]

theorem OMA.solution : type_of% @Erdos806.erdos_806.variants.alon_bukh_sudakov := by
  refine ⟨15, ?_⟩
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hL.eventually_ge_atTop 2000,
    (tendsto_log_atTop.comp hL).eventually_ge_atTop 6] with n hn hL3 hD6 A hA hAcard
  set L := log (n : ℝ); set D := log L; set s := √(n : ℝ); set W := D / L * s
  change 2000 ≤ L at hL3; change 6 ≤ D at hD6
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hs : 0 < s := by positivity
  have hls : ∀ x > 0, log x ≤ 2 * √x := fun x hx => by
    linarith [log_sqrt hx.le, log_le_sub_one_of_pos (sqrt_pos.mpr hx)]
  set k := ⌊L / (6 * D)⌋₊
  have hk_hi : (k : ℝ) ≤ L / (6 * D) := Nat.floor_le (by positivity)
  have hk_lo : L / (12 * D) ≤ k := by
    have : 12 * D ≤ L := by nlinarith [hls L hL0, sq_sqrt hL0.le, sq_nonneg (√L - 24)]
    have : L / (12 * D) + 1 ≤ L / (6 * D) := by field_simp; nlinarith
    linarith [Nat.sub_one_lt_floor (L / (6 * D))]
  have hk0 : 0 < k := Nat.cast_pos.mp <| lt_of_lt_of_le (by positivity) hk_lo
  have hkL : (k : ℝ) ≤ L := hk_hi.trans (div_le_self hL0.le (by linarith))
  set r := exp ((L / 2 + D) / k)
  have hr0 : 0 < r := exp_pos _
  have hr_pow : r ^ k = s * L := by
    rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity), exp_add, exp_log hL0,
      ← log_sqrt hn0.le, exp_log hs]
  have hr_ge : L ^ 3 ≤ r := by
    rw [← exp_log hL0, ← exp_nat_mul]
    refine exp_le_exp.mpr <| (le_div_iff₀ (by positivity)).mpr ?_
    calc (3 : ℝ) * D * k ≤ 3 * D * (L / (6 * D)) := by gcongr
      _ ≤ L / 2 + D := by field_simp; nlinarith
  set q := ⌊r⌋₊ + 1
  have hq0 : 0 < q := Nat.succ_pos _
  have hq_lo : r < q := by simpa [q] using Nat.lt_floor_add_one r
  have hqk_hi : (q : ℝ) ^ k ≤ s * L * 3 := by
    have hq1 : (q : ℝ) ≤ r * exp r⁻¹ := by
      have := add_one_le_exp r⁻¹; have := Nat.floor_le hr0.le
      nlinarith [mul_inv_cancel₀ hr0.ne', show (q : ℝ) = ⌊r⌋₊ + 1 by simp [q]]
    calc (q : ℝ) ^ k ≤ (r * exp r⁻¹) ^ k := by gcongr
      _ = s * L * exp ((k : ℝ) / r) := by rw [mul_pow, hr_pow, ← exp_nat_mul, div_eq_mul_inv]
      _ ≤ s * L * 3 := by gcongr; linarith [exp_le_exp.mpr ((div_le_one hr0).mpr <|
          hkL.trans <| (le_self_pow₀ (by linarith) (by norm_num)).trans hr_ge), exp_one_lt_d9]
  set m := q ^ k with hm_def
  let U : Finset ℤ := (range k).biUnion fun i =>
    (range (2 * q ^ (k - 1 - i)) ×ˢ range (q ^ i)).image fun p => (q ^ (i + 1) * p.1 + p.2 : ℕ)
  let e := A.orderIsoOfFin rfl
  let f c i := if h : k * c + i < A.card then (e ⟨k * c + i, h⟩ : ℕ) % m else 0
  choose t ht using fun c => exists_shift hq0 (f c) k
  let P := (univ : Finset (Fin A.card)).image fun p => ((e p : ℕ) / m, p.1 / k)
  let T := P.image fun x => (x.1 * m : ℤ) - t x.2
  refine ⟨U ∪ T, ?_, ?_⟩
  · rintro _ hz
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hz
    let p := e.symm ⟨a, ha⟩
    have hp : (e p : ℕ) = a := congrArg Subtype.val (e.apply_symm_apply _)
    set c := p.1 / k; set i := p.1 % k; set x := a % m + t c with hx_def
    have hi : i < k := Nat.mod_lt _ hk0
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero <| show x / q ^ i % q = 0 by
      have hf : f c i = a % m := by simp [f, c, i, Nat.div_add_mod, p.2, hp]
      rw [hx_def, ← hf]; exact (ht c).2 i hi
    have hxu : q ^ (i + 1) * u + x % q ^ i = x := by rw [pow_succ, mul_assoc, ← hu, Nat.div_add_mod]
    have hxU : (x : ℤ) ∈ U := by
      simp only [U, mem_biUnion, mem_range, mem_image, mem_product]
      refine ⟨i, hi, (u, x % q ^ i), ⟨?_, Nat.mod_lt _ (pow_pos hq0 _)⟩, congrArg Nat.cast hxu⟩
      dsimp only; rw [← Nat.mul_lt_mul_left (pow_pos hq0 (i + 1))]
      have : q ^ (i + 1) * (2 * q ^ (k - 1 - i)) = 2 * m := by
        rw [hm_def, mul_left_comm, ← pow_add]; congr 2; omega
      linarith [Nat.mod_lt a (by positivity : 0 < m), (ht c).1, hm_def, hx_def, Nat.zero_le (x % q ^ i)]
    have hT : ((a / m : ℕ) * (m : ℤ) - t c) ∈ T :=
      mem_image.mpr ⟨(a / m, c), mem_image.mpr ⟨p, mem_univ _, by simp [hp, c]⟩, rfl⟩
    convert Finset.add_mem_add (mem_union_left T hxU) (mem_union_right U hT) using 1
    have : (m : ℤ) * (a / m : ℕ) + (a % m : ℕ) = a := by exact_mod_cast Nat.div_add_mod a m
    simp only [Nat.castEmbedding_apply, hx_def, Nat.cast_add]; linarith
  · have hU : U.card ≤ 2 * k * q ^ (k - 1) := card_biUnion_le.trans <|
      (sum_le_card_nsmul _ _ (2 * q ^ (k - 1)) fun i hi => card_image_le.trans_eq <| by
        rw [mem_range] at hi; simp [mul_assoc, ← pow_add, show k - 1 - i + i = k - 1 by omega]).trans_eq
        (by simp; ring)
    have hP : P.card ≤ n / m + A.card / k + 1 := (card_le_card_of_injOn (fun x => x.1 + x.2)
      (by rintro _ h; obtain ⟨p, _, rfl⟩ := mem_image.mp h
          exact mem_range.mpr <| Nat.lt_succ_of_le <| Nat.add_le_add
            (Nat.div_le_div_right (mem_Icc.mp (hA (e p).2)).2) (Nat.div_le_div_right p.2.le))
      (by rintro _ h1 _ h2 hxy
          obtain ⟨p, _, rfl⟩ := mem_image.mp h1; obtain ⟨p', _, rfl⟩ := mem_image.mp h2
          rcases le_total p p' with h | h <;>
            (have := Nat.div_le_div_right (c := m) (e.monotone h)
             have := Nat.div_le_div_right (c := k) h
             ext <;> dsimp at hxy ⊢ <;> omega))).trans_eq (card_range _)
    calc ((U ∪ T).card : ℝ)
        ≤ 2 * (k : ℝ) * (q : ℝ) ^ (k - 1) + ((A.card / k : ℕ) : ℝ) + ((n / m : ℕ) : ℝ) + 1 := by
          exact_mod_cast (card_union_le U T).trans <| by
            have : T.card ≤ P.card := card_image_le; omega
      _ ≤ W + 12 * W + W + W := by
          gcongr
          · refine le_of_mul_le_mul_right (a := (q : ℝ)) ?_ (by positivity)
            calc 2 * (k : ℝ) * (q : ℝ) ^ (k - 1) * q
                = 2 * (k : ℝ) * (q : ℝ) ^ k := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk0]
              _ ≤ 2 * L * (s * L * 3) := by gcongr
              _ = 6 * (s * L ^ 2) := by ring
              _ ≤ D * (s * L ^ 2) := by gcongr
              _ = W * L ^ 3 := by dsimp only [W]; field_simp
              _ ≤ W * q := by gcongr; exact hr_ge.trans hq_lo.le
          · refine Nat.cast_div_le.trans <| (div_le_iff₀ (by positivity)).mpr ?_
            calc (A.card : ℝ) ≤ s := hAcard
              _ = 12 * W * (L / (12 * D)) := by dsimp only [W]; field_simp
              _ ≤ 12 * W * k := by gcongr
          · refine Nat.cast_div_le.trans ?_
            rw [hm_def, Nat.cast_pow, div_le_iff₀ (by positivity)]
            calc (n : ℝ) = s ^ 2 := (sq_sqrt hn0.le).symm
              _ ≤ D * s ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
              _ = W * r ^ k := by rw [hr_pow]; dsimp only [W]; field_simp
              _ ≤ W * (q : ℝ) ^ k := by gcongr
          · rw [show W = D * s / L by ring, one_le_div hL0]; nlinarith [hls n hn0]
      _ = 15 * D / L * s := by dsimp only [W]; ring
