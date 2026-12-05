import OMAStatements.S_oeis_a398141

namespace OMA.A398141

def scale : ℕ := 10000000000000000000000000000000000000000
def numerator : ℕ := 15707963267948966192313216916397514420985
def target : ℕ := 54571758838729449
def bestDenominator : ℕ := 34741460689610487
def errorDenominator : ℕ := 10000000000000000

private def lower (i : Fin 56) : ℕ := 2 ^ i.val
private def upper (i : Fin 56) : ℕ := min target (2 ^ (i.val + 1))

private structure Basis where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  u : ℕ
  v : ℕ
  deriving Inhabited

private def bases : Array Basis := #[
  ⟨2, 1, 3, 2, 200000000000000000000000000000001, 1, 1⟩,
  ⟨11, 7, 3, 2, 141421356237309504880168872420970, 1, 1⟩,
  ⟨11, 7, 344, 219, 100000000000000000000000000000001, 1, 1⟩,
  ⟨11, 7, 344, 219, 70710678118654752440084436210485, 1, 1⟩,
  ⟨11, 7, 344, 219, 50000000000000000000000000000001, 1, 1⟩,
  ⟨11, 7, 344, 219, 35355339059327376220042218105243, 1, 1⟩,
  ⟨11, 7, 344, 219, 25000000000000000000000000000001, 1, 1⟩,
  ⟨355, 226, 51819, 32989, 17677669529663688110021109052622, 1, 1⟩,
  ⟨355, 226, 51819, 32989, 12500000000000000000000000000001, 1, 1⟩,
  ⟨355, 226, 51819, 32989, 8838834764831844055010554526311, 1, 1⟩,
  ⟨355, 226, 51819, 32989, 6250000000000000000000000000001, 1, 1⟩,
  ⟨355, 226, 51819, 32989, 4419417382415922027505277263156, 1, 1⟩,
  ⟨355, 226, 51819, 32989, 3125000000000000000000000000001, 1, 1⟩,
  ⟨355, 226, 51819, 32989, 2209708691207961013752638631578, 1, 1⟩,
  ⟨355, 226, 51819, 32989, 1562500000000000000000000000001, 1, 1⟩,
  ⟨52174, 33215, 260515, 165849, 1104854345603980506876319315789, 1, 1⟩,
  ⟨52174, 33215, 260515, 165849, 781250000000000000000000000001, 1, 1⟩,
  ⟨573204, 364913, 260515, 165849, 552427172801990253438159657895, 1, 1⟩,
  ⟨573204, 364913, 4846147, 3085153, 390625000000000000000000000001, 1, 1⟩,
  ⟨573204, 364913, 4846147, 3085153, 276213586400995126719079828948, 1, 1⟩,
  ⟨573204, 364913, 4846147, 3085153, 195312500000000000000000000001, 1, 1⟩,
  ⟨5419351, 3450066, 37362253, 23785549, 138106793200497563359539914474, 1, 1⟩,
  ⟨5419351, 3450066, 37362253, 23785549, 97656250000000000000000000001, 1, 1⟩,
  ⟨5419351, 3450066, 37362253, 23785549, 69053396600248781679769957237, 1, 1⟩,
  ⟨42781604, 27235615, 37362253, 23785549, 48828125000000000000000000001, 1, 1⟩,
  ⟨42781604, 27235615, 122925461, 78256779, 34526698300124390839884978619, 1, 1⟩,
  ⟨411557987, 262005952, 122925461, 78256779, 24414062500000000000000000001, 1, 1⟩,
  ⟨411557987, 262005952, 122925461, 78256779, 17263349150062195419942489310, 1, 1⟩,
  ⟨2549491779, 1623056876, 534483448, 340262731, 12207031250000000000000000001, 1, 1⟩,
  ⟨2549491779, 1623056876, 534483448, 340262731, 8631674575031097709971244655, 1, 1⟩,
  ⟨2549491779, 1623056876, 3083975227, 1963319607, 6103515625000000000000000001, 1, 1⟩,
  ⟨17969367914, 11439654911, 3083975227, 1963319607, 4315837287515548854985622328, 1, 1⟩,
  ⟨17969367914, 11439654911, 3083975227, 1963319607, 3051757812500000000000000001, 1, 1⟩,
  ⟨881156436695, 560961610149, 21053343141, 13402974518, 2157918643757774427492811164, 1, 1⟩,
  ⟨881156436695, 560961610149, 21053343141, 13402974518, 1525878906250000000000000001, 1, 1⟩,
  ⟨881156436695, 560961610149, 21053343141, 13402974518, 1078959321878887213746405582, 1, 1⟩,
  ⟨881156436695, 560961610149, 21053343141, 13402974518, 762939453125000000000000001, 1, 1⟩,
  ⟨881156436695, 560961610149, 21053343141, 13402974518, 539479660939443606873202791, 1, 1⟩,
  ⟨881156436695, 560961610149, 21053343141, 13402974518, 381469726562500000000000001, 1, 1⟩,
  ⟨2685575996367, 1709690779483, 902209779836, 574364584667, 269739830469721803436601396, 1, 1⟩,
  ⟨2685575996367, 1709690779483, 8958937768937, 5703436923116, 190734863281250000000000001, 1, 1⟩,
  ⟨2685575996367, 1709690779483, 8958937768937, 5703436923116, 134869915234860901718300698, 1, 1⟩,
  ⟨65398140378926, 41633749241295, 8958937768937, 5703436923116, 95367431640625000000000001, 1, 1⟩,
  ⟨65398140378926, 41633749241295, 8958937768937, 5703436923116, 67434957617430450859150349, 1, 1⟩,
  ⟨65398140378926, 41633749241295, 8958937768937, 5703436923116, 47683715820312500000000001, 1, 1⟩,
  ⟨139755218526789, 88970935405706, 74357078147863, 47337186164411, 33717478808715225429575175, 1, 1⟩,
  ⟨139755218526789, 88970935405706, 214112296674652, 136308121570117, 23841857910156250000000001, 1, 2⟩,
  ⟨139755218526789, 88970935405706, 214112296674652, 136308121570117, 16858739404357612714787588, 1, 3⟩,
  ⟨139755218526789, 88970935405706, 214112296674652, 136308121570117, 11920928955078125000000001, 1, 5⟩,
  ⟨5920787228742393, 3769290217798865, 214112296674652, 136308121570117, 8429369702178806357393794, 1, 4⟩,
  ⟨5920787228742393, 3769290217798865, 214112296674652, 136308121570117, 5960464477539062500000001, 1, 3⟩,
  ⟨5920787228742393, 3769290217798865, 214112296674652, 136308121570117, 4214684851089403178696897, 2, 3⟩,
  ⟨5920787228742393, 3769290217798865, 214112296674652, 136308121570117, 2980232238769531250000001, 3, 3⟩,
  ⟨12055686754159438, 7674888557167847, 6134899525417045, 3905598339368982, 2107342425544701589348449, 3, 3⟩,
  ⟨12055686754159438, 7674888557167847, 18190586279576483, 11580486896536829, 1490116119384765625000001, 3, 4⟩,
  ⟨12055686754159438, 7674888557167847, 18190586279576483, 11580486896536829, 1053671212772350794674225, 3, 5⟩
]

private def basis (i : Fin 56) : Basis := bases[i.val]!

private def Basis.denominatorError (p q : ℕ) : ℤ :=
  |(numerator : ℤ) * q - (scale : ℤ) * p|

private def Basis.excludes (r : Basis) (i : Fin 56) (u v : ℤ) : Prop :=
  let j : ℤ := u * r.a + v * r.c
  let q : ℤ := u * r.b + v * r.d
  ¬ ((lower i : ℤ) ≤ j ∧ j < upper i ∧ 0 < q ∧ q ≤ j ∧
    j % 2 = 1 ∧ q % 4 = 3 ∧ |(scale : ℤ) * j - (numerator : ℤ) * q| ≤ r.e + q)

private def Basis.valid (r : Basis) (i : Fin 56) : Prop :=
  (r.a : ℤ) * r.d - (r.c : ℤ) * r.b = 1 ∧
  4 * scale ^ 2 < errorDenominator * lower i * r.e ^ 2 ∧
  ((r.e : ℤ) + upper i) * r.d + Basis.denominatorError r.c r.d * upper i ≤
    (scale : ℤ) * r.u ∧
  ((r.e : ℤ) + upper i) * r.b + Basis.denominatorError r.a r.b * upper i ≤
    (scale : ℤ) * r.v ∧
  ∀ uu : Fin (2 * r.u + 1), ∀ vv : Fin (2 * r.v + 1),
    r.excludes i ((uu.val : ℤ) - r.u) ((vv.val : ℤ) - r.v)

private instance (r : Basis) (i : Fin 56) (u v : ℤ) : Decidable (r.excludes i u v) :=
  by unfold Basis.excludes; infer_instance

private instance (r : Basis) (i : Fin 56) : Decidable (r.valid i) := by
  unfold Basis.valid
  infer_instance

private theorem bases_valid : ∀ i : Fin 56, (basis i).valid i := by decide +kernel

private theorem abs_of_determinant_coordinate (r : Basis) (i : Fin 56)
    {j q : ℤ} (hq : 0 < q) (hqhi : q ≤ upper i)
    (hclose : |(scale : ℤ) * j - (numerator : ℤ) * q| ≤ r.e + q)
    (hb : ((r.e : ℤ) + upper i) * r.d + Basis.denominatorError r.c r.d * upper i ≤
      (scale : ℤ) * r.u) : |j * r.d - (r.c : ℤ) * q| ≤ r.u := by
  have hscale : 0 < (scale : ℤ) := by norm_num [scale]
  refine le_of_mul_le_mul_left ?_ hscale
  calc
    (scale : ℤ) * |j * r.d - (r.c : ℤ) * q| =
        |(scale : ℤ) * (j * r.d - (r.c : ℤ) * q)| := by
      rw [abs_mul, abs_of_nonneg hscale.le]
    _ = |((scale : ℤ) * j - (numerator : ℤ) * q) * r.d +
          ((numerator : ℤ) * r.d - (scale : ℤ) * r.c) * q| := by
      congr 1
      ring
    _ ≤ |((scale : ℤ) * j - (numerator : ℤ) * q) * r.d| +
          |((numerator : ℤ) * r.d - (scale : ℤ) * r.c) * q| := abs_add_le _ _
    _ ≤ (r.e + (upper i : ℤ)) * r.d + Basis.denominatorError r.c r.d * upper i := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg r.d), abs_of_pos hq]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (hclose.trans (add_le_add (le_refl _) hqhi)) (Int.natCast_nonneg _))
        (mul_le_mul_of_nonneg_left hqhi (abs_nonneg _))
    _ ≤ _ := hb

private theorem Basis.no_close (r : Basis) (i : Fin 56) (hr : r.valid i)
    {j q : ℤ} (hj : (lower i : ℤ) ≤ j) (hjhi : j < upper i)
    (hq : 0 < q) (hqj : q ≤ j) (hjodd : j % 2 = 1) (hq3 : q % 4 = 3)
    (hclose : |(scale : ℤ) * j - (numerator : ℤ) * q| ≤ r.e + q) : False := by
  obtain ⟨hdet, -, hu, hv, hfinite⟩ := hr
  let x : ℤ := j * r.d - (r.c : ℤ) * q
  let y : ℤ := (r.a : ℤ) * q - j * r.b
  have hqhi : q ≤ upper i := hqj.trans hjhi.le
  have hx : |x| ≤ r.u := abs_of_determinant_coordinate r i hq hqhi hclose hu
  let flipped : Basis := ⟨r.c, r.d, r.a, r.b, r.e, r.v, r.u⟩
  have hy : |y| ≤ r.v := by
    have hw := abs_of_determinant_coordinate flipped i hq hqhi hclose hv
    change |j * r.b - (r.a : ℤ) * q| ≤ r.v at hw
    simpa only [y, abs_sub_comm] using hw
  have hxx := abs_le.mp hx
  have hyy := abs_le.mp hy
  let uu : Fin (2 * r.u + 1) := ⟨(x + r.u).toNat, by omega⟩
  let vv : Fin (2 * r.v + 1) := ⟨(y + r.v).toNat, by omega⟩
  have huval : (uu.val : ℤ) - r.u = x := by
    change (((x + r.u).toNat : ℕ) : ℤ) - r.u = x
    omega
  have hvval : (vv.val : ℤ) - r.v = y := by
    change (((y + r.v).toNat : ℕ) : ℤ) - r.v = y
    omega
  have hjrep : x * r.a + y * r.c = j := by
    dsimp only [x, y]
    linear_combination j * hdet
  have hqrep : x * r.b + y * r.d = q := by
    dsimp only [x, y]
    linear_combination q * hdet
  have h := hfinite uu vv
  rw [huval, hvval] at h
  apply h
  rw [hjrep, hqrep]
  exact ⟨hj, hjhi, hq, hqj, hjodd, hq3, hclose⟩

/-- Every smaller odd numerator at a negative sine peak has a strictly smaller score. -/
theorem predecessor_error {α : ℝ} (hlo : (numerator : ℝ) / scale ≤ α)
    (hhi : α ≤ ((numerator : ℝ) + 1) / scale)
    {j q : ℕ} (hj : 0 < j) (hjK : j < target) (hq : 0 < q) (hqj : q ≤ j)
    (hjodd : j % 2 = 1) (hq3 : q % 4 = 3) :
    4 / (errorDenominator : ℝ) < (j : ℝ) * ((j : ℝ) - (q : ℝ) * α) ^ 2 := by
  let δ : ℝ := (j : ℝ) - (q : ℝ) * α
  by_contra! hscore
  change (j : ℝ) * δ ^ 2 ≤ 4 / (errorDenominator : ℝ) at hscore
  have hjlog : 2 ^ j.log2 ≤ j ∧ j < 2 ^ (j.log2 + 1) :=
    (Nat.log2_eq_iff hj.ne').mp rfl
  have hlog : j.log2 < 56 := by
    by_contra! h
    have hp : 2 ^ 56 ≤ (2 : ℕ) ^ j.log2 := Nat.pow_le_pow_right (by decide) h
    exact (not_lt_of_ge (hp.trans hjlog.1)) (hjK.trans (by decide))
  let i : Fin 56 := ⟨j.log2, hlog⟩
  let r := basis i
  have hr := bases_valid i
  have hjl : lower i ≤ j := hjlog.1
  have hjh : j < upper i := lt_min hjK hjlog.2
  have hD : 0 < (scale : ℝ) := by norm_num [scale]
  have hT : 0 < (errorDenominator : ℝ) := by norm_num [errorDenominator]
  have hradius : (4 / (errorDenominator : ℝ)) * (scale : ℝ) ^ 2 <
      (lower i : ℝ) * (r.e : ℝ) ^ 2 := by
    have hh : (4 : ℝ) * (scale : ℝ) ^ 2 <
        (errorDenominator : ℝ) * (lower i : ℝ) * (r.e : ℝ) ^ 2 := by
      exact_mod_cast hr.2.1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hT]
    linarith only [show (errorDenominator : ℝ) * lower i * (r.e : ℝ) ^ 2 =
      (lower i : ℝ) * (r.e : ℝ) ^ 2 * errorDenominator by ring, hh]
  have habs : |(scale : ℝ) * δ| ≤ r.e := by
    by_contra! hh
    have hsq : (r.e : ℝ) ^ 2 < ((scale : ℝ) * δ) ^ 2 :=
      sq_lt_sq.mpr (by simpa only [abs_of_nonneg (Nat.cast_nonneg r.e : (0 : ℝ) ≤ (r.e : ℝ))] using hh)
    have hlposN : 0 < lower i := by unfold lower; positivity
    have hlpos : 0 < (lower i : ℝ) := by exact_mod_cast hlposN
    have hjlR : (lower i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjl
    have hincr : (lower i : ℝ) * (r.e : ℝ) ^ 2 <
        (j : ℝ) * ((scale : ℝ) * δ) ^ 2 :=
      (mul_lt_mul_of_pos_left hsq hlpos).trans_le
        (mul_le_mul_of_nonneg_right hjlR (sq_nonneg _))
    have hdec : (j : ℝ) * ((scale : ℝ) * δ) ^ 2 ≤
        (4 / (errorDenominator : ℝ)) * (scale : ℝ) ^ 2 := by
      calc
        _ = ((j : ℝ) * δ ^ 2) * (scale : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hscore (sq_nonneg _)
    exact (not_lt_of_ge hdec) (hradius.trans hincr)
  have hp : |(scale : ℝ) * α - (numerator : ℝ)| ≤ 1 := by
    have hl' := (div_le_iff₀ hD).mp hlo
    have hu' := (le_div_iff₀ hD).mp hhi
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [mul_comm (scale : ℝ) α]
  have herr : |(scale : ℝ) * j - (numerator : ℝ) * q| ≤ (r.e : ℝ) + q := by
    rw [show (scale : ℝ) * (j : ℝ) - (numerator : ℝ) * q =
      (scale : ℝ) * δ + ((scale : ℝ) * α - (numerator : ℝ)) * q by dsimp [δ]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [show |((scale : ℝ) * α - (numerator : ℝ)) * q| =
      |(scale : ℝ) * α - (numerator : ℝ)| * q by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]]
    exact add_le_add habs (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg q : (0 : ℝ) ≤ q))
  exact r.no_close i hr (j := j) (q := q) (by exact_mod_cast hjl) (by exact_mod_cast hjh)
    (by exact_mod_cast hq) (by exact_mod_cast hqj) (by exact_mod_cast hjodd)
      (by exact_mod_cast hq3) (by exact_mod_cast herr)

end OMA.A398141

open Filter
open scoped Topology

namespace OMA.A398141

private noncomputable def atanTerm (x : ℝ) (i : ℕ) : ℝ := x ^ (2 * i + 1) / (2 * i + 1 : ℕ)

private theorem atanTerm_antitone {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Antitone (atanTerm x) := by
  apply antitone_nat_of_succ_le
  intro i
  have hp : x ^ (2 * (i + 1) + 1) ≤ x ^ (2 * i + 1) := by
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx1 : x ^ 2 ≤ 1)
        (pow_nonneg hx (2 * i + 1))
  have hd : (↑(2 * i + 1 : ℕ) : ℝ) ≤ ↑(2 * (i + 1) + 1 : ℕ) := by
    exact_mod_cast (show 2 * i + 1 ≤ 2 * (i + 1) + 1 by omega)
  unfold atanTerm
  exact (div_le_div_of_nonneg_right hp (by positivity)).trans
    (div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity) hd)

private theorem atan_tendsto {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * atanTerm x i)
      atTop (𝓝 (Real.arctan x)) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx]
  simpa only [atanTerm, mul_div_assoc] using (Real.hasSum_arctan hnorm).tendsto_sum_nat

private def atanPartial (d n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i * ((d : ℚ)⁻¹) ^ (2 * i + 1) / (2 * i + 1 : ℕ)

private theorem coe_atanPartial (d n : ℕ) :
    (atanPartial d n : ℝ) = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * atanTerm (d : ℝ)⁻¹ i := by
  simp only [atanPartial, atanTerm, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, mul_div_assoc]

private theorem atanPartial_lower (d k : ℕ) (hd : 1 < d) :
    (atanPartial d (2 * k) : ℝ) ≤ Real.arctan (d : ℝ)⁻¹ := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hd₀ : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hd₁ : (d : ℝ)⁻¹ < 1 := by
    simpa only [one_div, inv_one] using (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd')
  rw [coe_atanPartial]
  exact (atanTerm_antitone hd₀ hd₁.le).alternating_series_le_tendsto (atan_tendsto hd₀ hd₁) k

private theorem atanPartial_upper (d k : ℕ) (hd : 1 < d) :
    Real.arctan (d : ℝ)⁻¹ ≤ (atanPartial d (2 * k + 1) : ℝ) := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hd₀ : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hd₁ : (d : ℝ)⁻¹ < 1 := by
    simpa only [one_div, inv_one] using (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd')
  rw [coe_atanPartial]
  exact (atanTerm_antitone hd₀ hd₁.le).tendsto_le_alternating_series (atan_tendsto hd₀ hd₁) k

theorem alpha_bounds :
    (numerator : ℝ) / scale ≤ Real.pi / 2 ∧
      Real.pi / 2 ≤ ((numerator : ℝ) + 1) / scale := by
  have hl5 := atanPartial_lower 5 15 (by decide)
  have hu5 := atanPartial_upper 5 15 (by decide)
  have hl239 := atanPartial_lower 239 5 (by decide)
  have hu239 := atanPartial_upper 239 5 (by decide)
  have hml : (numerator : ℚ) / scale ≤ 8 * atanPartial 5 30 - 2 * atanPartial 239 11 := by
    decide +kernel
  have hmu : 8 * atanPartial 5 31 - 2 * atanPartial 239 10 ≤ ((numerator : ℚ) + 1) / scale := by
    decide +kernel
  have hml' := (Rat.cast_le (K := ℝ)).mpr hml
  have hmu' := (Rat.cast_le (K := ℝ)).mpr hmu
  push_cast at hml' hmu'
  norm_num only [Nat.cast_ofNat] at hl5 hu5 hl239 hu239
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  constructor <;> linarith

end OMA.A398141

namespace OMA.A398141

open S_oeis_a398141

private def partials : Array ℕ :=
  #[1, 1, 1, 3, 31, 1, 145, 1, 4, 2, 8, 1, 6, 1, 2, 3, 1, 4, 1, 5, 1, 41, 1, 2,
    3, 7, 1, 1, 1, 27, 1, 1, 1, 2, 1]

private def cfTerm (m : ℕ) : ℕ := partials[m]!

private def rationalBox : ℕ → ℚ × ℚ
  | 0 => ((numerator : ℚ) / scale, ((numerator : ℚ) + 1) / scale)
  | m + 1 =>
    let previous := rationalBox m
    ((previous.2 - (cfTerm m : ℚ))⁻¹, (previous.1 - (cfTerm m : ℚ))⁻¹)

private def rationalBoxGood (m : ℕ) : Prop :=
  (cfTerm m : ℚ) < (rationalBox m).1 ∧
    (rationalBox m).2 < (cfTerm m : ℚ) + 1

private instance (m : ℕ) : Decidable (rationalBoxGood m) := by
  unfold rationalBoxGood
  infer_instance

private theorem rationalBox_good : ∀ m : Fin 35, rationalBoxGood m.val := by
  decide +kernel

private theorem rationalBox_lt_lower {m : ℕ} (hm : m < 35) :
    (cfTerm m : ℝ) < ((rationalBox m).1 : ℝ) := by
  exact_mod_cast (rationalBox_good ⟨m, hm⟩).1

private theorem rationalBox_lt_upper {m : ℕ} (hm : m < 35) :
    ((rationalBox m).2 : ℝ) < (cfTerm m : ℝ) + 1 := by
  exact_mod_cast (rationalBox_good ⟨m, hm⟩).2

private theorem bounds_x (m : ℕ) (hm : m ≤ 35) :
    ((rationalBox m).1 : ℝ) ≤ x m ∧ x m ≤ ((rationalBox m).2 : ℝ) := by
  induction m with
  | zero =>
      simpa only [rationalBox, x, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
        alpha_bounds
  | succ m ih =>
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      have hl := rationalBox_lt_lower (show m < 35 by omega)
      have hu := rationalBox_lt_upper (show m < 35 by omega)
      have hf : ⌊x m⌋ = (cfTerm m : ℤ) := by
        apply Int.floor_eq_iff.mpr
        simpa only [Int.cast_natCast] using ⟨(hl.trans_le hlo).le, hhi.trans_lt hu⟩
      have h₁ : 0 < ((rationalBox m).1 : ℝ) - cfTerm m := sub_pos.mpr hl
      have h₂ : 0 < x m - cfTerm m := sub_pos.mpr (hl.trans_le hlo)
      have h₃ : 0 < ((rationalBox m).2 : ℝ) - cfTerm m :=
        sub_pos.mpr (hl.trans_le (hlo.trans hhi))
      simp only [rationalBox, x, Int.fract, hf, Int.cast_natCast, Rat.cast_inv, Rat.cast_sub,
        Rat.cast_natCast]
      exact ⟨(inv_le_inv₀ h₃ h₂).mpr (sub_le_sub_right hhi _),
        (inv_le_inv₀ h₂ h₁).mpr (sub_le_sub_right hlo _)⟩

private theorem c_eq_partial {m : ℕ} (hm : m < 35) : c m = cfTerm m := by
  obtain ⟨hlo, hhi⟩ := bounds_x m hm.le
  have hl := (rationalBox_lt_lower hm).trans_le hlo
  have hu := hhi.trans_lt (rationalBox_lt_upper hm)
  have hx : 0 ≤ x m := (Nat.cast_nonneg _).trans hl.le
  exact (Nat.floor_eq_iff hx).mpr ⟨hl.le, hu⟩

private theorem irrational_x (m : ℕ) : Irrational (x m) := by
  induction m with
  | zero =>
      simpa [x] using irrational_pi.div_natCast (m := 2) (by decide)
  | succ m hm =>
      rw [x, Int.fract]
      exact (hm.sub_intCast _).inv

private theorem c_pos (m : ℕ) : 1 ≤ c m := by
  rw [c, Nat.one_le_floor_iff]
  cases m with
  | zero => exact (show (1 : ℝ) ≤ Real.pi / 2 by linarith [Real.pi_gt_three])
  | succ m =>
      rw [x]
      have hI : Irrational (Int.fract (x m)) := (irrational_x m).sub_intCast _
      have hf : 0 < Int.fract (x m) := lt_of_le_of_ne (Int.fract_nonneg _) hI.ne_zero.symm
      simpa only [inv_one] using
        (inv_le_inv₀ (show (0 : ℝ) < 1 by norm_num) hf).mpr (Int.fract_lt_one _).le

private theorem P_mono : Monotone P := by
  apply monotone_nat_of_le_succ
  intro m
  cases m with
  | zero => simp [P]
  | succ m =>
      change P (m + 1) ≤ P (m + 2)
      rw [show P (m + 2) = c m * P (m + 1) + P m from rfl]
      calc
        P (m + 1) = 1 * P (m + 1) := (one_mul _).symm
        _ ≤ c m * P (m + 1) := Nat.mul_le_mul_right _ (c_pos m)
        _ ≤ _ := Nat.le_add_right _ _

private def pPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | m + 1 =>
    let previous := pPair m
    (previous.2, cfTerm m * previous.2 + previous.1)

private def tableP (m : ℕ) : ℕ := (pPair m).1

private theorem tableP_step (m : ℕ) :
    tableP (m + 2) = cfTerm m * tableP (m + 1) + tableP m := rfl

private theorem P_eq_table (m : ℕ) (hm : m ≤ 36) : P m = tableP m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m hm₀ hm₁ =>
      rw [show P (m + 2) = c m * P (m + 1) + P m from rfl, tableP_step,
        c_eq_partial (by omega), hm₀ (by omega), hm₁ (by omega)]

private def excludesIndex (m : ℕ) : Prop :=
  (∀ j : Fin (cfTerm m + 1), 1 ≤ j.val →
    target ≠ tableP m + j.val * tableP (m + 1)) ∧
  target ≠ tableP (m + 2) + 2 * tableP (m + 1)

private instance (m : ℕ) : Decidable (excludesIndex m) := by
  unfold excludesIndex
  infer_instance

private theorem small_indices_excluded : ∀ m : Fin 35, excludesIndex m.val := by
  decide +kernel

private theorem target_lt_P36 : target < P 36 := by
  rw [P_eq_table 36 le_rfl]
  decide +kernel

theorem not_in_convergent_families :
    ¬ ((∃ m j : ℕ, 1 ≤ j ∧ j ≤ c m ∧ target = P m + j * P (m + 1)) ∨
        ∃ m : ℕ, 1 ≤ m ∧ target = P (m + 2) + 2 * P (m + 1)) := by
  rintro (⟨m, j, hj, hjc, h⟩ | ⟨m, _, h⟩)
  · by_cases hm : m < 35
    · rw [c_eq_partial hm] at hjc
      let jj : Fin (cfTerm m + 1) := ⟨j, Nat.lt_succ_of_le hjc⟩
      apply (small_indices_excluded ⟨m, hm⟩).1 jj hj
      simpa only [jj, P_eq_table m (by omega), P_eq_table (m + 1) (by omega)] using h
    · have h₁ : P 36 ≤ P (m + 1) := P_mono (by omega)
      have h₂ : P (m + 1) ≤ j * P (m + 1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (P (m + 1)) hj
      have h₃ : j * P (m + 1) ≤ P m + j * P (m + 1) := Nat.le_add_left _ _
      exact (not_lt_of_ge ((h₁.trans (h₂.trans h₃)).trans_eq h.symm)) target_lt_P36
  · by_cases hm : m < 35
    · apply (small_indices_excluded ⟨m, hm⟩).2
      simpa only [P_eq_table (m + 2) (by omega), P_eq_table (m + 1) (by omega)] using h
    · have h₁ : P 36 ≤ P (m + 2) := P_mono (by omega)
      have h₂ : P (m + 2) ≤ P (m + 2) + 2 * P (m + 1) := Nat.le_add_right _ _
      exact (not_lt_of_ge ((h₁.trans h₂).trans_eq h.symm)) target_lt_P36

end OMA.A398141

namespace OMA.A398141
open OMA.S_oeis_a398141

private theorem sin_eq_neg_cos {x : ℝ} {q : ℕ} (hq : q % 4 = 3) :
    Real.sin x = -Real.cos (x - (q : ℝ) * (Real.pi / 2)) := by
  let t := q / 4
  have hq' : q = 4 * t + 3 := by
    dsimp only [t]
    omega
  have hqℝ : (q : ℝ) = 4 * (t : ℝ) + 3 := by exact_mod_cast hq'
  calc
    Real.sin x = Real.sin (x - t * (2 * Real.pi)) :=
      (Real.sin_sub_nat_mul_two_pi x t).symm
    _ = Real.sin ((x - (q : ℝ) * (Real.pi / 2) - Real.pi / 2) + 2 * Real.pi) := by
      congr 1
      rw [hqℝ]
      ring
    _ = -Real.cos (x - (q : ℝ) * (Real.pi / 2)) := by
      rw [Real.sin_add_two_pi, Real.sin_sub_pi_div_two]

private theorem nearest_negative_phase {j : ℕ} (hs : Real.sin j < 0) :
    ∃ q : ℕ, 0 < q ∧ q ≤ j ∧ q % 4 = 3 ∧
      (j : ℝ) - (q : ℝ) * (Real.pi / 2) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let t := ⌊(j : ℝ) / (2 * Real.pi)⌋₊
  let r := (j : ℝ) - t * (2 * Real.pi)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlo : (t : ℝ) * (2 * Real.pi) ≤ j :=
    (le_div_iff₀ hπ).mp (Nat.floor_le (by positivity))
  have hhi : (j : ℝ) < ((t : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ hπ).mp (Nat.lt_floor_add_one ((j : ℝ) / (2 * Real.pi)))
  have hrlo : 0 ≤ r := sub_nonneg.mpr hlo
  have hrhi : r < 2 * Real.pi := by
    dsimp only [r]
    rw [add_mul, one_mul] at hhi
    linarith only [hhi]
  have hs' : Real.sin r < 0 := by
    dsimp only [r]
    rwa [Real.sin_sub_nat_mul_two_pi]
  have hrπ : Real.pi < r := by
    by_contra h
    exact (not_lt_of_ge (Real.sin_nonneg_of_nonneg_of_le_pi hrlo (le_of_not_gt h))) hs'
  let q := 4 * t + 3
  have hq : (q : ℝ) = 4 * (t : ℝ) + 3 := by simp [q]
  have htp : (t : ℝ) * 4 ≤ t * (2 * Real.pi) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [Real.pi_gt_three]
  have hqj : (q : ℝ) ≤ j := by
    dsimp only [r] at hrπ
    linarith only [hq, hrπ, htp, Real.pi_gt_three]
  refine ⟨q, by dsimp [q]; omega, by exact_mod_cast hqj, by dsimp [q]; omega, ?_⟩
  have hδ : (j : ℝ) - (q : ℝ) * (Real.pi / 2) = r - 3 * Real.pi / 2 := by
    rw [hq]
    dsimp only [r]
    ring
  rw [hδ]
  exact ⟨by linarith only [hrπ], by linarith only [hrhi]⟩

private theorem cos_power_sq_bound {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (j : ℕ) :
    (Real.cos δ ^ j) ^ 2 * (1 + (j : ℝ) * δ ^ 2) ≤ 1 := by
  have hc₀ := (Real.cos_pos_of_mem_Ioo hδ).le
  have hπ := Real.pi_pos
  have hc := Real.cos_le_one_div_sqrt_sq_add_one
    (show -(3 * Real.pi / 2) ≤ δ by linarith [hδ.1])
    (show δ ≤ 3 * Real.pi / 2 by linarith [hδ.2])
  have hs : 0 < Real.sqrt (δ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hm := (le_div_iff₀ hs).mp hc
  have hm₀ : 0 ≤ Real.cos δ * Real.sqrt (δ ^ 2 + 1) := mul_nonneg hc₀ hs.le
  have hsq := pow_le_pow_left₀ hm₀ hm 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + 1), one_pow, add_comm (δ ^ 2)] at hsq
  have hpow := pow_le_pow_left₀ (show 0 ≤ Real.cos δ ^ 2 * (1 + δ ^ 2) by positivity) hsq j
  have hber := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ ^ 2 by linarith [sq_nonneg δ]) j
  calc
    (Real.cos δ ^ j) ^ 2 * (1 + (j : ℝ) * δ ^ 2) ≤
        (Real.cos δ ^ j) ^ 2 * (1 + δ ^ 2) ^ j :=
      mul_le_mul_of_nonneg_left hber (sq_nonneg _)
    _ = (Real.cos δ ^ 2 * (1 + δ ^ 2)) ^ j := by
      rw [mul_pow, pow_right_comm (Real.cos δ) 2 j]
    _ ≤ 1 := by simpa only [one_pow] using hpow

private noncomputable def recordMargin : ℝ := 1 - 18 / 100000000000000000

private theorem recordMargin_pos : 0 < recordMargin := by norm_num [recordMargin]

private theorem candidate_sine_power : Real.sin target ^ target ≤ -recordMargin := by
  let δ := (target : ℝ) - (bestDenominator : ℝ) * (Real.pi / 2)
  have den₀ : 0 ≤ (bestDenominator : ℝ) := Nat.cast_nonneg _
  have hlo := mul_le_mul_of_nonneg_left alpha_bounds.1 den₀
  have hhi := mul_le_mul_of_nonneg_left alpha_bounds.2 den₀
  have herr : |δ| ≤ (8 : ℝ) / 100000000000000000 := by
    rw [abs_le]
    dsimp only [δ]
    norm_num [target, bestDenominator, numerator, scale] at hlo hhi ⊢
    exact ⟨by linarith only [hhi], by linarith only [hlo]⟩
  have he2 : δ ^ 2 ≤ ((8 : ℝ) / 100000000000000000) ^ 2 := by
    rw [← sq_abs δ]
    exact pow_le_pow_left₀ (abs_nonneg _) herr 2
  have hc := Real.one_sub_sq_div_two_le_cos (x := δ)
  have hbase : 0 ≤ 1 - δ ^ 2 / 2 := by
    norm_num at he2
    linarith only [he2]
  have hb := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - δ ^ 2 / 2 by linarith) target
  have hl : recordMargin ≤ (1 - δ ^ 2 / 2) ^ target := by
    apply le_trans _ hb
    norm_num [recordMargin, target] at he2 ⊢
    linarith only [he2]
  have hc' := hl.trans (pow_le_pow_left₀ hbase hc target)
  have hq : bestDenominator % 4 = 3 := by decide
  have hodd : Odd target := Nat.odd_iff.mpr (by decide)
  change Real.sin (target : ℝ) ^ target ≤ -recordMargin
  rw [sin_eq_neg_cos hq, hodd.neg_pow]
  exact neg_le_neg hc'

private theorem other_sine_power {j : ℕ} (hj : j < target) :
    -recordMargin < Real.sin j ^ j := by
  by_cases hodd : Odd j
  · by_cases hs : Real.sin (j : ℝ) < 0
    · obtain ⟨q, hq, hqj, hq₃, hδ⟩ := nearest_negative_phase hs
      let δ := (j : ℝ) - (q : ℝ) * (Real.pi / 2)
      have hj₀ : 0 < j := lt_of_lt_of_le hq hqj
      have herr : (4 : ℝ) / errorDenominator < (j : ℝ) * δ ^ 2 :=
        predecessor_error alpha_bounds.1 alpha_bounds.2 hj₀ hj hq hqj (Nat.odd_iff.mp hodd) hq₃
      have hsquare := cos_power_sq_bound hδ j
      have hl : Real.cos δ ^ j < recordMargin := by
        by_contra h
        have hc : recordMargin ≤ Real.cos δ ^ j := le_of_not_gt h
        have hsq := pow_le_pow_left₀ recordMargin_pos.le hc 2
        have hscale : 0 ≤ 1 + (j : ℝ) * δ ^ 2 := by positivity
        have hcalc : (1 : ℝ) < recordMargin ^ 2 * (1 + (4 : ℝ) / errorDenominator) := by
          norm_num [recordMargin, errorDenominator]
        have hstep : recordMargin ^ 2 * (1 + (4 : ℝ) / errorDenominator) <
            recordMargin ^ 2 * (1 + (j : ℝ) * δ ^ 2) :=
          mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt (le_refl 1) herr)
            (sq_pos_of_pos recordMargin_pos)
        exact (not_lt_of_ge hsquare) ((hcalc.trans hstep).trans_le
          (mul_le_mul_of_nonneg_right hsq hscale))
      change -recordMargin < Real.sin (j : ℝ) ^ j
      rw [sin_eq_neg_cos hq₃, hodd.neg_pow]
      exact neg_lt_neg hl
    · exact (neg_lt_zero.mpr recordMargin_pos).trans_le (pow_nonneg (le_of_not_gt hs) _)
  · have heven : Even j := Nat.not_odd_iff_even.mp hodd
    exact (neg_lt_zero.mpr recordMargin_pos).trans_le (heven.pow_nonneg _)

theorem record_target : IsRecordLow target := by
  intro j hj
  exact candidate_sine_power.trans_lt (other_sine_power hj)

end OMA.A398141

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a398141.main) := by
  intro h
  exact OMA.A398141.not_in_convergent_families
    (h OMA.A398141.target (by decide +kernel) OMA.A398141.record_target)
