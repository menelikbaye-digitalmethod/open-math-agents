import OMAStatements.S_oeis_a243229

namespace OMA.P_oeis_a243229

open OMA.S_oeis_a243229

-- Part 1: PowerSeries generating functions and uniqueness for the recurrence L

noncomputable def W (j i t : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d => (ways d i t j : ℚ)

noncomputable def Lps (F : ℕ → ℕ → PowerSeries ℚ) (i t : ℕ) : PowerSeries ℚ :=
  F i t - PowerSeries.X * F i (t + 1) -
    PowerSeries.X * ∑ k ∈ Finset.range i, F k t

private lemma coeff_W (j i t d : ℕ) :
    PowerSeries.coeff d (W j i t) = (ways d i t j : ℚ) := by
  simp [W]

private lemma list_range_map_sum_eq_finset {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma ways_succ_split (d i t j : ℕ) (h : i ≤ t + 1) :
    (ways (d + 1) i t j : ℚ) =
      (ways d i (t + 1) j : ℚ) +
      (∑ k ∈ Finset.range i, (ways d k t j : ℚ)) +
      (if j = 0 then 0 else ∑ k ∈ Finset.Ico (i + 1) (t + 2), (ways d k t (j - 1) : ℚ)) := by
  have hraw : ways (d + 1) i t j =
      ∑ k ∈ Finset.range (t + 2),
        if i < k then (if j = 0 then 0 else ways d k t (j - 1))
        else ways d k (if k = i then t + 1 else t) j := by
    simp only [ways, list_range_map_sum_eq_finset]
  rw [hraw]
  have h1 : Finset.range (t + 2) = Finset.range (i + 1) ∪ Finset.Ico (i + 1) (t + 2) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (i + 1)) (Finset.Ico (i + 1) (t + 2)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
  have hlt : ∀ k ∈ Finset.range i,
      (if i < k then (if j = 0 then 0 else ways d k t (j - 1))
       else ways d k (if k = i then t + 1 else t) j) = ways d k t j := by
    intro k hk
    have hki : k < i := Finset.mem_range.mp hk
    rw [if_neg (by omega), if_neg (by omega)]
  have hgt : ∀ k ∈ Finset.Ico (i + 1) (t + 2),
      (if i < k then (if j = 0 then 0 else ways d k t (j - 1))
       else ways d k (if k = i then t + 1 else t) j) =
      (if j = 0 then 0 else ways d k t (j - 1)) := by
    intro k hk
    have hki : i + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [if_pos (by omega)]
  rw [Finset.sum_congr rfl hlt, Finset.sum_congr rfl hgt]
  rw [if_neg (lt_irrefl i), if_pos rfl]
  split_ifs with hj
  · simp [add_comm]
  · push_cast
    ring

private lemma coeff_X_mul_zero (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private lemma coeff_X_mul_succ (d : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff (d + 1) (PowerSeries.X * f) = PowerSeries.coeff d f := by
  simp [PowerSeries.coeff_succ_X_mul]

private lemma Lps_W_zero (i t : ℕ) (h : i ≤ t + 1) :
    Lps (W 0) i t = 1 := by
  ext d
  unfold Lps
  cases d with
  | zero =>
    simp only [map_sub, coeff_X_mul_zero, sub_zero, coeff_W, ways, PowerSeries.coeff_one,
      ↓reduceIte, Nat.cast_one]
  | succ d =>
    simp only [map_sub, coeff_X_mul_succ, map_sum, coeff_W, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte]
    have hs := ways_succ_split d i t 0 h
    simp only [↓reduceIte, add_zero] at hs
    linarith

private lemma Lps_W_succ (j i t : ℕ) (h : i ≤ t + 1) :
    Lps (W (j + 1)) i t = PowerSeries.X * ∑ k ∈ Finset.Ico (i + 1) (t + 2), W j k t := by
  ext d
  unfold Lps
  cases d with
  | zero =>
    simp only [map_sub, coeff_X_mul_zero, sub_zero, coeff_W, ways, Nat.succ_ne_zero,
      ↓reduceIte, Nat.cast_zero]
  | succ d =>
    simp only [map_sub, coeff_X_mul_succ, map_sum, coeff_W]
    have hs := ways_succ_split d i t (j + 1) h
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hs
    linarith

private lemma eq_of_Lps_eq {F G : ℕ → ℕ → PowerSeries ℚ}
    (hL : ∀ i t, i ≤ t + 1 → Lps F i t = Lps G i t) :
    ∀ i t, i ≤ t + 1 → F i t = G i t := by
  have hcoeff : ∀ d i t, i ≤ t + 1 →
      PowerSeries.coeff d (F i t) = PowerSeries.coeff d (G i t) := by
    intro d
    induction d with
    | zero =>
      intro i t hit
      have h0 := congrArg (PowerSeries.coeff 0) (hL i t hit)
      simpa only [Lps, map_sub, coeff_X_mul_zero, sub_zero] using h0
    | succ d ih =>
      intro i t hit
      have hd := congrArg (PowerSeries.coeff (d + 1)) (hL i t hit)
      simp only [Lps, map_sub, coeff_X_mul_succ, map_sum] at hd
      have ht1 : PowerSeries.coeff d (F i (t + 1)) = PowerSeries.coeff d (G i (t + 1)) :=
        ih i (t + 1) (by omega)
      have hsum : (∑ k ∈ Finset.range i, PowerSeries.coeff d (F k t)) =
          ∑ k ∈ Finset.range i, PowerSeries.coeff d (G k t) := by
        refine Finset.sum_congr rfl fun k hk => ih k t ?_
        have := Finset.mem_range.mp hk
        omega
      linarith
  intro i t hit
  ext d
  exact hcoeff d i t hit

-- Part 2: Embedding RatFunc ℚ into FractionRing (PowerSeries ℚ) and regularity

noncomputable abbrev PSFrac := FractionRing (PowerSeries ℚ)

noncomputable def toRF : Polynomial ℚ →+* RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ)

noncomputable def toPS : Polynomial ℚ →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom

noncomputable def psToFrac : PowerSeries ℚ →+* PSFrac :=
  algebraMap (PowerSeries ℚ) PSFrac

private lemma psToFrac_injective : Function.Injective psToFrac :=
  IsFractionRing.injective (PowerSeries ℚ) PSFrac

private lemma toPS_injective : Function.Injective toPS :=
  Polynomial.coe_injective ℚ

noncomputable def toPSF : RatFunc ℚ →+* PSFrac :=
  IsFractionRing.lift (A := Polynomial ℚ) (K := RatFunc ℚ)
    (g := psToFrac.comp toPS) (psToFrac_injective.comp toPS_injective)

private lemma toPSF_toRF (P : Polynomial ℚ) :
    toPSF (toRF P) = psToFrac (toPS P) := by
  exact IsFractionRing.lift_algebraMap _ P

private lemma toPSF_X : toPSF RatFunc.X = psToFrac PowerSeries.X := by
  have h1 : RatFunc.X = toRF Polynomial.X := rfl
  rw [h1, toPSF_toRF]
  simp [toPS]

def IsRegular (r : RatFunc ℚ) : Prop :=
  ∃ f : PowerSeries ℚ, psToFrac f = toPSF r

private lemma isRegular_one : IsRegular 1 :=
  ⟨1, by simp⟩

private lemma isRegular_natCast (n : ℕ) : IsRegular (n : RatFunc ℚ) :=
  ⟨(n : PowerSeries ℚ), by simp⟩

private lemma isRegular_add {a b : RatFunc ℚ} (ha : IsRegular a) (hb : IsRegular b) :
    IsRegular (a + b) := by
  rcases ha with ⟨fa, hfa⟩
  rcases hb with ⟨fb, hfb⟩
  exact ⟨fa + fb, by simp [map_add, hfa, hfb]⟩

private lemma isRegular_mul {a b : RatFunc ℚ} (ha : IsRegular a) (hb : IsRegular b) :
    IsRegular (a * b) := by
  rcases ha with ⟨fa, hfa⟩
  rcases hb with ⟨fb, hfb⟩
  exact ⟨fa * fb, by simp [map_mul, hfa, hfb]⟩

private lemma isRegular_pow {a : RatFunc ℚ} (ha : IsRegular a) (n : ℕ) :
    IsRegular (a ^ n) := by
  rcases ha with ⟨fa, hfa⟩
  exact ⟨fa ^ n, by simp [map_pow, hfa]⟩

private lemma isRegular_div_poly {P Q : Polynomial ℚ} (hQ : Q.coeff 0 ≠ 0) :
    IsRegular (toRF P / toRF Q) := by
  have hu : IsUnit (toPS Q) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff (toPS Q) = Q.coeff 0 := by
      simp [toPS]
    rw [hcc]
    exact isUnit_iff_ne_zero.mpr hQ
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨toPS P * (u⁻¹ : (PowerSeries ℚ)ˣ), ?_⟩
  rw [map_div₀, toPSF_toRF, toPSF_toRF, map_mul]
  have hQne : psToFrac (toPS Q) ≠ 0 := by
    intro h0
    have := psToFrac_injective (h0.trans (map_zero psToFrac).symm)
    have := toPS_injective (this.trans (map_zero toPS).symm)
    rw [this] at hQ
    simp at hQ
  rw [eq_div_iff hQne, mul_assoc, ← map_mul, ← hu_eq]
  simp

private lemma toRF_ne_zero_of_coeff_zero {Q : Polynomial ℚ} (hQ : Q.coeff 0 ≠ 0) :
    toRF Q ≠ 0 := by
  intro h0
  have hQ0 : Q = 0 := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
    (h0.trans (map_zero toRF).symm)
  rw [hQ0] at hQ
  simp at hQ

-- Part 3: Universal binomial-geometric summation formulas in any field K

section FieldSums

variable {K : Type*} [Field K]

private lemma sum_choose_mul_pow_step (p : K) (a i : ℕ) :
    (p - 1) * ∑ k ∈ Finset.range i, (Nat.choose k (a + 1) : K) * p ^ k =
      (Nat.choose i (a + 1) : K) * p ^ i -
        p * ∑ k ∈ Finset.range i, (Nat.choose k a : K) * p ^ k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, Nat.choose_succ_succ]
    push_cast
    ring

private lemma sum_range_pow_eq {p : K} (hp : p - 1 ≠ 0) (i : ℕ) :
    ∑ k ∈ Finset.range i, p ^ k = (p ^ i - 1) / (p - 1) := by
  have h : (p - 1) * ∑ k ∈ Finset.range i, p ^ k = p ^ i - 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  exact eq_div_of_mul_eq hp (by rw [mul_comm]; exact h)

private lemma sum_range_choose1 {p : K} (hp : p - 1 ≠ 0) (i : ℕ) :
    ∑ k ∈ Finset.range i, (Nat.choose k 1 : K) * p ^ k =
      (Nat.choose i 1 : K) * p ^ i / (p - 1) - p * (p ^ i - 1) / (p - 1) ^ 2 := by
  have h := sum_choose_mul_pow_step p 0 i
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  rw [sum_range_pow_eq hp i] at h
  apply mul_left_cancel₀ hp
  rw [h]
  field_simp [hp]

private lemma sum_range_choose2 {p : K} (hp : p - 1 ≠ 0) (i : ℕ) :
    ∑ k ∈ Finset.range i, (Nat.choose k 2 : K) * p ^ k =
      (Nat.choose i 2 : K) * p ^ i / (p - 1) -
      p * (Nat.choose i 1 : K) * p ^ i / (p - 1) ^ 2 +
      p ^ 2 * (p ^ i - 1) / (p - 1) ^ 3 := by
  have h := sum_choose_mul_pow_step p 1 i
  rw [sum_range_choose1 hp i] at h
  apply mul_left_cancel₀ hp
  rw [h]
  field_simp [hp]
  ring

private lemma sum_range_choose3 {p : K} (hp : p - 1 ≠ 0) (i : ℕ) :
    ∑ k ∈ Finset.range i, (Nat.choose k 3 : K) * p ^ k =
      (Nat.choose i 3 : K) * p ^ i / (p - 1) -
      p * (Nat.choose i 2 : K) * p ^ i / (p - 1) ^ 2 +
      p ^ 2 * (Nat.choose i 1 : K) * p ^ i / (p - 1) ^ 3 -
      p ^ 3 * (p ^ i - 1) / (p - 1) ^ 4 := by
  have h := sum_choose_mul_pow_step p 2 i
  rw [sum_range_choose2 hp i] at h
  apply mul_left_cancel₀ hp
  rw [h]
  field_simp [hp]
  ring

private lemma sum_Ico_eq_sub_range (f : ℕ → K) {i t : ℕ} (h : i ≤ t + 1) :
    ∑ k ∈ Finset.Ico (i + 1) (t + 2), f k =
      (∑ k ∈ Finset.range (t + 2), f k) - ∑ k ∈ Finset.range (i + 1), f k := by
  rw [← Finset.sum_range_add_sum_Ico f (m := i + 1) (n := t + 2) (by omega)]
  ring

-- Operator L over a field K with parameter x
def Lf (x : K) (F : ℕ → ℕ → K) (i t : ℕ) : K :=
  F i t - x * F i (t + 1) - x * ∑ k ∈ Finset.range i, F k t

-- Basis function E(p, q, a, b)(i, t) = C(i, a) * C(t, b) * p^i * q^t
def Eb (p q : K) (a b i t : ℕ) : K :=
  (Nat.choose i a : K) * (Nat.choose t b : K) * p ^ i * q ^ t

-- Pure t-basis function Tb(q, b)(t) = C(t, b) * q^t
def Tb (q : K) (b t : ℕ) : K :=
  (Nat.choose t b : K) * q ^ t

private lemma Lf_add (x : K) (F G : ℕ → ℕ → K) (i t : ℕ) :
    Lf x (fun i t => F i t + G i t) i t = Lf x F i t + Lf x G i t := by
  unfold Lf
  rw [Finset.sum_add_distrib]
  ring

private lemma Lf_smul (x c : K) (F : ℕ → ℕ → K) (i t : ℕ) :
    Lf x (fun i t => c * F i t) i t = c * Lf x F i t := by
  unfold Lf
  rw [← Finset.mul_sum]
  ring

-- Resonant case: p - 1 = x / s where s = 1 - x * q (with x ≠ 0, s ≠ 0)
private lemma Lf_Eb_a0 {x p q s : K} (hs : s = 1 - x * q) (hs0 : s ≠ 0) (hx : x ≠ 0)
    (hp : p - 1 = x / s) (b i t : ℕ) :
    Lf x (Eb p q 0 b) i t =
      s * Tb q b t - (if b = 0 then 0 else x * q * Eb p q 0 (b - 1) i t) := by
  have hp1 : p - 1 ≠ 0 := by rw [hp]; exact div_ne_zero hx hs0
  unfold Lf Eb Tb
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsum : ∑ k ∈ Finset.range i, (Nat.choose t b : K) * p ^ k * q ^ t =
      (Nat.choose t b : K) * q ^ t * ∑ k ∈ Finset.range i, p ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, sum_range_pow_eq hp1 i]
  cases b with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ↓reduceIte, sub_zero]
    rw [hp, hs]
    field_simp [hs0, hx]
    ring
  | succ b =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast
    rw [hp, hs]
    field_simp [hs0, hx]
    ring

private lemma Lf_Eb_a1 {x p q s : K} (hs : s = 1 - x * q) (hs0 : s ≠ 0) (hx : x ≠ 0)
    (hp : p - 1 = x / s) (b i t : ℕ) :
    Lf x (Eb p q 1 b) i t =
      (p * s ^ 2 / x) * (Eb p q 0 b i t - Tb q b t) -
        (if b = 0 then 0 else x * q * Eb p q 1 (b - 1) i t) := by
  have hp1 : p - 1 ≠ 0 := by rw [hp]; exact div_ne_zero hx hs0
  unfold Lf Eb Tb
  have hsum : ∑ k ∈ Finset.range i, (Nat.choose k 1 : K) * (Nat.choose t b : K) * p ^ k * q ^ t =
      (Nat.choose t b : K) * q ^ t * ∑ k ∈ Finset.range i, (Nat.choose k 1 : K) * p ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, sum_range_choose1 hp1 i]
  cases b with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, ↓reduceIte, sub_zero]
    rw [hp, hs]
    field_simp [hs0, hx]
    ring
  | succ b =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast
    rw [hp, hs]
    field_simp [hs0, hx]
    ring

private lemma Lf_Eb_a2 {x p q s : K} (hs : s = 1 - x * q) (hs0 : s ≠ 0) (hx : x ≠ 0)
    (hp : p - 1 = x / s) (b i t : ℕ) :
    Lf x (Eb p q 2 b) i t =
      (p * s ^ 2 / x) * Eb p q 1 b i t -
      (p ^ 2 * s ^ 3 / x ^ 2) * (Eb p q 0 b i t - Tb q b t) -
        (if b = 0 then 0 else x * q * Eb p q 2 (b - 1) i t) := by
  have hp1 : p - 1 ≠ 0 := by rw [hp]; exact div_ne_zero hx hs0
  unfold Lf Eb Tb
  have hsum : ∑ k ∈ Finset.range i, (Nat.choose k 2 : K) * (Nat.choose t b : K) * p ^ k * q ^ t =
      (Nat.choose t b : K) * q ^ t * ∑ k ∈ Finset.range i, (Nat.choose k 2 : K) * p ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, sum_range_choose2 hp1 i]
  cases b with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, ↓reduceIte, sub_zero]
    rw [hp, hs]
    field_simp [hs0, hx]
    ring
  | succ b =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast
    rw [hp, hs]
    field_simp [hs0, hx]
    ring

private lemma Lf_Eb_a3_b0 {x p q s : K} (hs : s = 1 - x * q) (hs0 : s ≠ 0) (hx : x ≠ 0)
    (hp : p - 1 = x / s) (i t : ℕ) :
    Lf x (Eb p q 3 0) i t =
      (p * s ^ 2 / x) * Eb p q 2 0 i t -
      (p ^ 2 * s ^ 3 / x ^ 2) * Eb p q 1 0 i t +
      (p ^ 3 * s ^ 4 / x ^ 3) * (Eb p q 0 0 i t - Tb q 0 t) := by
  have hp1 : p - 1 ≠ 0 := by rw [hp]; exact div_ne_zero hx hs0
  unfold Lf Eb Tb
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
  have hsum : ∑ k ∈ Finset.range i, (Nat.choose k 3 : K) * p ^ k * q ^ t =
      q ^ t * ∑ k ∈ Finset.range i, (Nat.choose k 3 : K) * p ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, sum_range_choose3 hp1 i, hp, hs]
  field_simp [hs0, hx]
  ring

-- Upper sum x * ∑_{k=i+1}^{t+1} Eb p q a b k t
private lemma xmul_sum_Ico_Eb_a0 {x p q s : K} (hs0 : s ≠ 0) (hx : x ≠ 0)
    (hp : p - 1 = x / s) (b : ℕ) {i t : ℕ} (hit : i ≤ t + 1) :
    x * ∑ k ∈ Finset.Ico (i + 1) (t + 2), Eb p q 0 b k t =
      (s * p ^ 2) * Tb (p * q) b t - (s * p) * Eb p q 0 b i t := by
  have hp1 : p - 1 ≠ 0 := by rw [hp]; exact div_ne_zero hx hs0
  unfold Eb Tb
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hfac : ∑ k ∈ Finset.Ico (i + 1) (t + 2), (Nat.choose t b : K) * p ^ k * q ^ t =
      (Nat.choose t b : K) * q ^ t * ∑ k ∈ Finset.Ico (i + 1) (t + 2), p ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, sum_Ico_eq_sub_range _ hit, sum_range_pow_eq hp1, sum_range_pow_eq hp1, hp]
  rw [mul_pow]
  field_simp [hs0, hx]
  ring

private lemma xmul_sum_Ico_Eb_a1_b0 {x p q s : K} (hs0 : s ≠ 0) (hx : x ≠ 0)
    (hp : p - 1 = x / s) {i t : ℕ} (hit : i ≤ t + 1) :
    x * ∑ k ∈ Finset.Ico (i + 1) (t + 2), Eb p q 1 0 k t =
      (s * p ^ 2) * Tb (p * q) 1 t + (2 * s * p ^ 2 - s ^ 2 * p ^ 3 / x) * Tb (p * q) 0 t -
      (s * p) * Eb p q 1 0 i t - (s * p - s ^ 2 * p ^ 2 / x) * Eb p q 0 0 i t := by
  have hp1 : p - 1 ≠ 0 := by rw [hp]; exact div_ne_zero hx hs0
  unfold Eb Tb
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
  have hfac : ∑ k ∈ Finset.Ico (i + 1) (t + 2), (Nat.choose k 1 : K) * p ^ k * q ^ t =
      q ^ t * ∑ k ∈ Finset.Ico (i + 1) (t + 2), (Nat.choose k 1 : K) * p ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, sum_Ico_eq_sub_range _ hit, sum_range_choose1 hp1, sum_range_choose1 hp1, hp]
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_pow]
  field_simp [hs0, hx]
  ring

private lemma xmul_sum_Ico_Eb_a2_b0 {x p q s : K} (hs0 : s ≠ 0) (hx : x ≠ 0)
    (hp : p - 1 = x / s) {i t : ℕ} (hit : i ≤ t + 1) :
    x * ∑ k ∈ Finset.Ico (i + 1) (t + 2), Eb p q 2 0 k t =
      (s * p ^ 2) * Tb (p * q) 2 t +
      (2 * s * p ^ 2 - s ^ 2 * p ^ 3 / x) * Tb (p * q) 1 t +
      (s * p ^ 2 - 2 * s ^ 2 * p ^ 3 / x + s ^ 3 * p ^ 4 / x ^ 2) * Tb (p * q) 0 t -
      (s * p) * Eb p q 2 0 i t -
      (s * p - s ^ 2 * p ^ 2 / x) * Eb p q 1 0 i t -
      (-(s ^ 2 * p ^ 2 / x) + s ^ 3 * p ^ 3 / x ^ 2) * Eb p q 0 0 i t := by
  have hp1 : p - 1 ≠ 0 := by rw [hp]; exact div_ne_zero hx hs0
  unfold Eb Tb
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
  have hfac : ∑ k ∈ Finset.Ico (i + 1) (t + 2), (Nat.choose k 2 : K) * p ^ k * q ^ t =
      q ^ t * ∑ k ∈ Finset.Ico (i + 1) (t + 2), (Nat.choose k 2 : K) * p ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, sum_Ico_eq_sub_range _ hit, sum_range_choose2 hp1, sum_range_choose2 hp1, hp]
  have hct2 : (Nat.choose (t + 2) 2 : K) = (Nat.choose t 2 : K) + 2 * (Nat.choose t 1 : K) + 1 := by
    have h : Nat.choose (t + 2) 2 = Nat.choose t 2 + 2 * Nat.choose t 1 + 1 := by
      simp [Nat.choose_succ_succ]; ring
    have hK := congrArg (Nat.cast (R := K)) h
    simpa using hK
  have hci2 : (Nat.choose (i + 1) 2 : K) = (Nat.choose i 2 : K) + (Nat.choose i 1 : K) := by
    have h : Nat.choose (i + 1) 2 = Nat.choose i 2 + Nat.choose i 1 := by
      rw [Nat.choose_succ_succ, add_comm]
    have hK := congrArg (Nat.cast (R := K)) h
    simpa using hK
  rw [hct2, hci2]
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_pow]
  field_simp [hs0, hx]
  ring

end FieldSums

-- Part 4: Concrete polynomials, bases (p_m, q_m, s_m), and closed forms F_0..F_3

private abbrev P := Polynomial ℚ
private noncomputable abbrev X_ : P := Polynomial.X

private noncomputable def D0 : P := 1 - X_
private noncomputable def D1 : P := 1 - 2 * X_
private noncomputable def D2 : P := 1 - 4 * X_ + 3 * X_ ^ 2 + X_ ^ 3
private noncomputable def D3 : P := 1 - 8 * X_ + 21 * X_ ^ 2 - 18 * X_ ^ 3 - 3 * X_ ^ 4 + 5 * X_ ^ 5 + 3 * X_ ^ 6
private noncomputable def N1 : P := 1 - X_ - X_ ^ 2
private noncomputable def N2 : P := 1 - 3 * X_ + 3 * X_ ^ 3
private noncomputable def N3 : P := 1 - 7 * X_ + 14 * X_ ^ 2 - X_ ^ 3 - 19 * X_ ^ 4 + 8 * X_ ^ 5 + 5 * X_ ^ 6

private lemma coeff0_D0 : D0.coeff 0 = 1 := by simp [D0, X_]
private lemma coeff0_D1 : D1.coeff 0 = 1 := by simp [D1, X_]
private lemma coeff0_D2 : D2.coeff 0 = 1 := by simp [D2, X_, Polynomial.coeff_X_pow]
private lemma coeff0_D3 : D3.coeff 0 = 1 := by simp [D3, X_, Polynomial.coeff_X_pow]
private lemma coeff0_N1 : N1.coeff 0 = 1 := by simp [N1, X_, Polynomial.coeff_X_pow]
private lemma coeff0_N2 : N2.coeff 0 = 1 := by simp [N2, X_, Polynomial.coeff_X_pow]

private lemma toRF_X_ne : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
private lemma toRF_D0_ne : toRF D0 ≠ 0 := toRF_ne_zero_of_coeff_zero (by rw [coeff0_D0]; norm_num)
private lemma toRF_D1_ne : toRF D1 ≠ 0 := toRF_ne_zero_of_coeff_zero (by rw [coeff0_D1]; norm_num)
private lemma toRF_D2_ne : toRF D2 ≠ 0 := toRF_ne_zero_of_coeff_zero (by rw [coeff0_D2]; norm_num)
private lemma toRF_D3_ne : toRF D3 ≠ 0 := toRF_ne_zero_of_coeff_zero (by rw [coeff0_D3]; norm_num)
private lemma toRF_N1_ne : toRF N1 ≠ 0 := toRF_ne_zero_of_coeff_zero (by rw [coeff0_N1]; norm_num)
private lemma toRF_N2_ne : toRF N2 ≠ 0 := toRF_ne_zero_of_coeff_zero (by rw [coeff0_N2]; norm_num)

private lemma coeff0_mul_eq_one {A B : P} (hA : A.coeff 0 = 1) (hB : B.coeff 0 = 1) :
    (A * B).coeff 0 = 1 := by
  rw [Polynomial.mul_coeff_zero, hA, hB, mul_one]

private lemma coeff0_pow_eq_one {A : P} (hA : A.coeff 0 = 1) (n : ℕ) :
    (A ^ n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coeff0_mul_eq_one ih hA]

private noncomputable abbrev rX : RatFunc ℚ := RatFunc.X
private noncomputable abbrev rD0 : RatFunc ℚ := toRF D0
private noncomputable abbrev rD1 : RatFunc ℚ := toRF D1
private noncomputable abbrev rD2 : RatFunc ℚ := toRF D2
private noncomputable abbrev rD3 : RatFunc ℚ := toRF D3
private noncomputable abbrev rN1 : RatFunc ℚ := toRF N1
private noncomputable abbrev rN2 : RatFunc ℚ := toRF N2
private noncomputable abbrev rN3 : RatFunc ℚ := toRF N3

private lemma toRF_X : toRF X_ = rX := rfl
private lemma toRF_D0 : toRF D0 = 1 - rX := by
  simp [D0, map_sub, map_one, toRF_X]
private lemma toRF_D1 : toRF D1 = 1 - 2 * rX := by
  simp [D1, map_sub, map_mul, map_one, map_ofNat, toRF_X]
private lemma toRF_D2 : toRF D2 = 1 - 4 * rX + 3 * rX ^ 2 + rX ^ 3 := by
  simp [D2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, toRF_X]
private lemma toRF_D3 : toRF D3 =
    1 - 8 * rX + 21 * rX ^ 2 - 18 * rX ^ 3 - 3 * rX ^ 4 + 5 * rX ^ 5 + 3 * rX ^ 6 := by
  simp [D3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, toRF_X]
private lemma toRF_N1 : toRF N1 = 1 - rX - rX ^ 2 := by
  simp [N1, map_sub, map_pow, map_one, toRF_X]
private lemma toRF_N2 : toRF N2 = 1 - 3 * rX + 3 * rX ^ 3 := by
  simp [N2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, toRF_X]
private lemma toRF_N3 : toRF N3 =
    1 - 7 * rX + 14 * rX ^ 2 - rX ^ 3 - 19 * rX ^ 4 + 8 * rX ^ 5 + 5 * rX ^ 6 := by
  simp [N3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, toRF_X]

private noncomputable def p0 : RatFunc ℚ := 1 / rD0
private noncomputable def q0 : RatFunc ℚ := 1
private noncomputable def s0 : RatFunc ℚ := rD0

private noncomputable def p1 : RatFunc ℚ := rN1 / rD1
private noncomputable def q1 : RatFunc ℚ := 1 / rD0
private noncomputable def s1 : RatFunc ℚ := rD1 / rD0

private noncomputable def p2 : RatFunc ℚ := rN2 / rD2
private noncomputable def q2 : RatFunc ℚ := rN1 / (rD0 * rD1)
private noncomputable def s2 : RatFunc ℚ := rD2 / (rD0 * rD1)

private noncomputable def p3 : RatFunc ℚ := rN3 / rD3
private noncomputable def q3 : RatFunc ℚ := (rN1 * rN2) / (rD0 * rD1 * rD2)
private noncomputable def s3 : RatFunc ℚ := rD3 / (rD0 * rD1 * rD2)

-- Basic relations among p_m, q_m, s_m

private lemma s0_eq : s0 = 1 - rX * q0 := by
  unfold s0 q0; simp only [toRF_D0]; ring

private lemma s0_ne : s0 ≠ 0 := toRF_D0_ne

private lemma p0_sub_one : p0 - 1 = rX / s0 := by
  unfold p0 s0; field_simp [toRF_D0_ne]; simp only [toRF_D0]; ring

private lemma p0_mul_q0 : p0 * q0 = q1 := by
  simp [p0, q0, q1]

private lemma s1_eq : s1 = 1 - rX * q1 := by
  unfold s1 q1; field_simp [toRF_D0_ne]; simp only [toRF_D0, toRF_D1]; ring

private lemma s1_ne : s1 ≠ 0 := div_ne_zero toRF_D1_ne toRF_D0_ne

private lemma p1_sub_one : p1 - 1 = rX / s1 := by
  unfold p1 s1; field_simp [toRF_D0_ne, toRF_D1_ne]; simp only [toRF_N1, toRF_D0, toRF_D1]; ring

private lemma p1_mul_q1 : p1 * q1 = q2 := by
  unfold p1 q1 q2; ring

private lemma s2_eq : s2 = 1 - rX * q2 := by
  unfold s2 q2; field_simp [toRF_D0_ne, toRF_D1_ne]; simp only [toRF_D0, toRF_D1, toRF_D2, toRF_N1]; ring

private lemma s2_ne : s2 ≠ 0 := div_ne_zero toRF_D2_ne (mul_ne_zero toRF_D0_ne toRF_D1_ne)

private lemma p2_sub_one : p2 - 1 = rX / s2 := by
  unfold p2 s2; field_simp [toRF_D0_ne, toRF_D1_ne, toRF_D2_ne]
  simp only [toRF_N2, toRF_D0, toRF_D1, toRF_D2]; ring

private lemma p2_mul_q2 : p2 * q2 = q3 := by
  unfold p2 q2 q3; ring

private lemma s3_eq : s3 = 1 - rX * q3 := by
  unfold s3 q3; field_simp [toRF_D0_ne, toRF_D1_ne, toRF_D2_ne]
  simp only [toRF_D0, toRF_D1, toRF_D2, toRF_D3, toRF_N1, toRF_N2]; ring

private lemma s3_ne : s3 ≠ 0 :=
  div_ne_zero toRF_D3_ne (mul_ne_zero (mul_ne_zero toRF_D0_ne toRF_D1_ne) toRF_D2_ne)

private lemma p3_sub_one : p3 - 1 = rX / s3 := by
  unfold p3 s3; field_simp [toRF_D0_ne, toRF_D1_ne, toRF_D2_ne, toRF_D3_ne]
  simp only [toRF_N3, toRF_D0, toRF_D1, toRF_D2, toRF_D3]; ring

-- Exact coefficients of F0, F1, F2, F3
private noncomputable def c0_0_0_0 : RatFunc ℚ := toRF 1 / toRF D0

private noncomputable def c1_0_0_0 : RatFunc ℚ := toRF (-1) / toRF (D0 ^ 2)
private noncomputable def c1_0_1_0 : RatFunc ℚ := toRF (-X_) / toRF (D0 ^ 2)
private noncomputable def c1_1_0_0 : RatFunc ℚ := toRF 1 / toRF (D0 * D1)

private noncomputable def c2_0_0_0 : RatFunc ℚ := toRF X_ / toRF (D0 ^ 3)
private noncomputable def c2_0_1_0 : RatFunc ℚ := toRF (X_ + X_ ^ 2) / toRF (D0 ^ 3)
private noncomputable def c2_0_2_0 : RatFunc ℚ := toRF (X_ ^ 2) / toRF (D0 ^ 3)
private noncomputable def c2_1_0_0 : RatFunc ℚ := toRF (-1 + 3 * X_ ^ 2 - X_ ^ 3) / toRF (D0 ^ 2 * D1 ^ 2)
private noncomputable def c2_1_0_1 : RatFunc ℚ := toRF (-X_) / toRF (D0 ^ 2 * D1)
private noncomputable def c2_1_1_0 : RatFunc ℚ := toRF (-X_ + 2 * X_ ^ 2 - X_ ^ 3 - X_ ^ 4) / toRF (D0 * D1 ^ 2 * N1)
private noncomputable def c2_2_0_0 : RatFunc ℚ := toRF (1 - 2 * X_ - X_ ^ 2 + 2 * X_ ^ 3 + X_ ^ 4) / toRF (D0 * D1 * D2)

private noncomputable def c3_0_0_0 : RatFunc ℚ := toRF (-X_ ^ 2) / toRF (D0 ^ 4)
private noncomputable def c3_0_1_0 : RatFunc ℚ := toRF (-2 * X_ ^ 2 - X_ ^ 3) / toRF (D0 ^ 4)
private noncomputable def c3_0_2_0 : RatFunc ℚ := toRF (-X_ ^ 2 - 2 * X_ ^ 3) / toRF (D0 ^ 4)
private noncomputable def c3_0_3_0 : RatFunc ℚ := toRF (-X_ ^ 3) / toRF (D0 ^ 4)
private noncomputable def c3_1_0_0 : RatFunc ℚ := toRF (3 * X_ - 8 * X_ ^ 2 + 3 * X_ ^ 3 + 6 * X_ ^ 4 - 4 * X_ ^ 5 + X_ ^ 6) / toRF (D0 ^ 3 * D1 ^ 3)
private noncomputable def c3_1_0_1 : RatFunc ℚ := toRF (X_ + X_ ^ 2 - 5 * X_ ^ 3 + X_ ^ 4) / toRF (D0 ^ 3 * D1 ^ 2)
private noncomputable def c3_1_0_2 : RatFunc ℚ := toRF (X_ ^ 2) / toRF (D0 ^ 3 * D1)
private noncomputable def c3_1_1_0 : RatFunc ℚ := toRF (X_ - X_ ^ 2 - 5 * X_ ^ 3 + 13 * X_ ^ 4 - 9 * X_ ^ 5 - 2 * X_ ^ 6 + 2 * X_ ^ 7) / toRF (D0 ^ 2 * D1 ^ 3 * N1)
private noncomputable def c3_1_1_1 : RatFunc ℚ := toRF (X_ ^ 2 - 2 * X_ ^ 3 + X_ ^ 4 + X_ ^ 5) / toRF (D0 ^ 2 * D1 ^ 2 * N1)
private noncomputable def c3_1_2_0 : RatFunc ℚ := toRF (X_ ^ 2 - 4 * X_ ^ 3 + 6 * X_ ^ 4 - 2 * X_ ^ 5 - 3 * X_ ^ 6 + 2 * X_ ^ 7 + X_ ^ 8) / toRF (D0 * D1 ^ 3 * N1 ^ 2)
private noncomputable def c3_2_0_0 : RatFunc ℚ := toRF (-1 + 4 * X_ + 8 * X_ ^ 2 - 65 * X_ ^ 3 + 111 * X_ ^ 4 - 33 * X_ ^ 5 - 77 * X_ ^ 6 + 49 * X_ ^ 7 + 16 * X_ ^ 8 - 10 * X_ ^ 9 - X_ ^ 10) / toRF (D0 ^ 2 * D1 ^ 2 * D2 ^ 2)
private noncomputable def c3_2_0_1 : RatFunc ℚ := toRF (-2 * X_ + 8 * X_ ^ 2 - 8 * X_ ^ 3 - 4 * X_ ^ 4 + 7 * X_ ^ 5 + X_ ^ 6 - X_ ^ 7) / toRF (D0 ^ 2 * D1 ^ 2 * D2)
private noncomputable def c3_2_1_0 : RatFunc ℚ := toRF (-X_ + 8 * X_ ^ 2 - 24 * X_ ^ 3 + 27 * X_ ^ 4 + 11 * X_ ^ 5 - 47 * X_ ^ 6 + 17 * X_ ^ 7 + 25 * X_ ^ 8 - 12 * X_ ^ 9 - 6 * X_ ^ 10 + X_ ^ 11) / toRF (D0 * D1 * D2 ^ 2 * N2)
private noncomputable def c3_3_0_0 : RatFunc ℚ := toRF (1 - 8 * X_ + 20 * X_ ^ 2 - 4 * X_ ^ 3 - 50 * X_ ^ 4 + 42 * X_ ^ 5 + 48 * X_ ^ 6 - 48 * X_ ^ 7 - 27 * X_ ^ 8 + 18 * X_ ^ 9 + 9 * X_ ^ 10) / toRF (D0 * D1 * D2 * D3)

private noncomputable def F0 (i t : ℕ) : RatFunc ℚ :=
  c0_0_0_0 * Eb p0 q0 0 0 i t

private noncomputable def F1 (i t : ℕ) : RatFunc ℚ :=
  c1_0_0_0 * Eb p0 q0 0 0 i t +
  c1_0_1_0 * Eb p0 q0 1 0 i t +
  c1_1_0_0 * Eb p1 q1 0 0 i t

private noncomputable def F2 (i t : ℕ) : RatFunc ℚ :=
  c2_0_0_0 * Eb p0 q0 0 0 i t +
  c2_0_1_0 * Eb p0 q0 1 0 i t +
  c2_0_2_0 * Eb p0 q0 2 0 i t +
  c2_1_0_0 * Eb p1 q1 0 0 i t +
  c2_1_0_1 * Eb p1 q1 0 1 i t +
  c2_1_1_0 * Eb p1 q1 1 0 i t +
  c2_2_0_0 * Eb p2 q2 0 0 i t

private noncomputable def F3 (i t : ℕ) : RatFunc ℚ :=
  c3_0_0_0 * Eb p0 q0 0 0 i t +
  c3_0_1_0 * Eb p0 q0 1 0 i t +
  c3_0_2_0 * Eb p0 q0 2 0 i t +
  c3_0_3_0 * Eb p0 q0 3 0 i t +
  c3_1_0_0 * Eb p1 q1 0 0 i t +
  c3_1_0_1 * Eb p1 q1 0 1 i t +
  c3_1_0_2 * Eb p1 q1 0 2 i t +
  c3_1_1_0 * Eb p1 q1 1 0 i t +
  c3_1_1_1 * Eb p1 q1 1 1 i t +
  c3_1_2_0 * Eb p1 q1 2 0 i t +
  c3_2_0_0 * Eb p2 q2 0 0 i t +
  c3_2_0_1 * Eb p2 q2 0 1 i t +
  c3_2_1_0 * Eb p2 q2 1 0 i t +
  c3_3_0_0 * Eb p3 q3 0 0 i t

-- Regularity of bases and F0..F3
private lemma isRegular_Eb {p q : RatFunc ℚ} (hp : IsRegular p) (hq : IsRegular q)
    (a b i t : ℕ) : IsRegular (Eb p q a b i t) := by
  unfold Eb
  exact isRegular_mul (isRegular_mul (isRegular_mul (isRegular_natCast _) (isRegular_natCast _))
    (isRegular_pow hp i)) (isRegular_pow hq t)

private lemma isRegular_poly_div {A B : P} (hB : B.coeff 0 = 1) :
    IsRegular (toRF A / toRF B) :=
  isRegular_div_poly (by rw [hB]; norm_num)

private lemma isRegular_p0 : IsRegular p0 := by
  have : p0 = toRF 1 / toRF D0 := by simp [p0]
  rw [this]; exact isRegular_poly_div coeff0_D0

private lemma isRegular_q0 : IsRegular q0 := isRegular_one
private lemma isRegular_p1 : IsRegular p1 := isRegular_poly_div coeff0_D1
private lemma isRegular_q1 : IsRegular q1 := isRegular_p0
private lemma isRegular_p2 : IsRegular p2 := isRegular_poly_div coeff0_D2

private lemma isRegular_q2 : IsRegular q2 := by
  have : q2 = toRF N1 / toRF (D0 * D1) := by simp [q2, map_mul]
  rw [this]; exact isRegular_poly_div (coeff0_mul_eq_one coeff0_D0 coeff0_D1)

private lemma isRegular_p3 : IsRegular p3 := isRegular_poly_div coeff0_D3

private lemma isRegular_q3 : IsRegular q3 := by
  have : q3 = toRF (N1 * N2) / toRF (D0 * D1 * D2) := by simp [q3, map_mul]
  rw [this]
  exact isRegular_poly_div (coeff0_mul_eq_one (coeff0_mul_eq_one coeff0_D0 coeff0_D1) coeff0_D2)

private lemma isRegular_F0 (i t : ℕ) : IsRegular (F0 i t) :=
  isRegular_mul (isRegular_poly_div coeff0_D0) (isRegular_Eb isRegular_p0 isRegular_q0 0 0 i t)

private lemma isRegular_F1 (i t : ℕ) : IsRegular (F1 i t) := by
  unfold F1
  refine isRegular_add (isRegular_add ?_ ?_) ?_
  · exact isRegular_mul (isRegular_poly_div (coeff0_pow_eq_one coeff0_D0 _)) (isRegular_Eb isRegular_p0 isRegular_q0 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (coeff0_pow_eq_one coeff0_D0 _)) (isRegular_Eb isRegular_p0 isRegular_q0 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (coeff0_mul_eq_one coeff0_D0 coeff0_D1)) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)

private lemma isRegular_F2 (i t : ℕ) : IsRegular (F2 i t) := by
  unfold F2
  refine isRegular_add (isRegular_add (isRegular_add (isRegular_add (isRegular_add (isRegular_add
    ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_pow_eq_one, coeff0_D0])) (isRegular_Eb isRegular_p0 isRegular_q0 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_pow_eq_one, coeff0_D0])) (isRegular_Eb isRegular_p0 isRegular_q0 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_pow_eq_one, coeff0_D0])) (isRegular_Eb isRegular_p0 isRegular_q0 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1])) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1])) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1, coeff0_N1])) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_D0, coeff0_D1, coeff0_D2])) (isRegular_Eb isRegular_p2 isRegular_q2 _ _ i t)

private lemma isRegular_F3 (i t : ℕ) : IsRegular (F3 i t) := by
  unfold F3
  refine isRegular_add (isRegular_add (isRegular_add (isRegular_add (isRegular_add (isRegular_add
    (isRegular_add (isRegular_add (isRegular_add (isRegular_add (isRegular_add (isRegular_add
      (isRegular_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_pow_eq_one, coeff0_D0])) (isRegular_Eb isRegular_p0 isRegular_q0 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_pow_eq_one, coeff0_D0])) (isRegular_Eb isRegular_p0 isRegular_q0 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_pow_eq_one, coeff0_D0])) (isRegular_Eb isRegular_p0 isRegular_q0 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_pow_eq_one, coeff0_D0])) (isRegular_Eb isRegular_p0 isRegular_q0 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1])) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1])) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1])) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1, coeff0_N1])) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1, coeff0_N1])) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1, coeff0_N1])) (isRegular_Eb isRegular_p1 isRegular_q1 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1, coeff0_D2])) (isRegular_Eb isRegular_p2 isRegular_q2 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1, coeff0_D2])) (isRegular_Eb isRegular_p2 isRegular_q2 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_pow_eq_one, coeff0_D0, coeff0_D1, coeff0_D2, coeff0_N2])) (isRegular_Eb isRegular_p2 isRegular_q2 _ _ i t)
  · exact isRegular_mul (isRegular_poly_div (by simp [coeff0_mul_eq_one, coeff0_D0, coeff0_D1, coeff0_D2, coeff0_D3])) (isRegular_Eb isRegular_p3 isRegular_q3 _ _ i t)

-- Part 5: Verifying Lf rX F_j = RHS_j in RatFunc ℚ

private lemma Lf_F0 (i t : ℕ) : Lf rX F0 i t = 1 := by
  unfold F0
  rw [Lf_smul, Lf_Eb_a0 s0_eq s0_ne toRF_X_ne p0_sub_one]
  simp only [↓reduceIte, sub_zero, Tb, Nat.choose_zero_right, Nat.cast_one, q0, one_pow,
    mul_one, c0_0_0_0, s0, map_one]
  exact div_mul_cancel₀ 1 toRF_D0_ne

private lemma Lf_F1 (i t : ℕ) (hit : i ≤ t + 1) :
    Lf rX F1 i t = rX * ∑ k ∈ Finset.Ico (i + 1) (t + 2), F0 k t := by
  unfold F1 F0
  rw [Lf_add, Lf_add, Lf_smul, Lf_smul, Lf_smul]
  rw [Lf_Eb_a0 s0_eq s0_ne toRF_X_ne p0_sub_one,
      Lf_Eb_a1 s0_eq s0_ne toRF_X_ne p0_sub_one,
      Lf_Eb_a0 s1_eq s1_ne toRF_X_ne p1_sub_one]
  rw [← Finset.mul_sum, mul_left_comm rX c0_0_0_0,
      xmul_sum_Ico_Eb_a0 s0_ne toRF_X_ne p0_sub_one 0 hit, p0_mul_q0]
  simp only [↓reduceIte, sub_zero]
  have hD0 := toRF_D0_ne; have hD1 := toRF_D1_ne; have hX := toRF_X_ne
  have h00 : c1_0_1_0 * (p0 * s0 ^ 2 / rX) = -(c0_0_0_0 * (s0 * p0)) := by
    unfold c1_0_1_0 c0_0_0_0 p0 s0
    simp only [map_pow, map_neg, map_one, toRF_X]
    field_simp [hD0, hX]
  have ht0 : c1_0_0_0 * s0 - c1_0_1_0 * (p0 * s0 ^ 2 / rX) = 0 := by
    unfold c1_0_0_0 c1_0_1_0 p0 s0
    simp only [map_pow, map_neg, map_one, toRF_X]
    field_simp [hD0, hX]; ring
  have ht1 : c1_1_0_0 * s1 = c0_0_0_0 * (s0 * p0 ^ 2) := by
    unfold c1_1_0_0 c0_0_0_0 p0 s0 s1
    simp only [map_mul, map_one]
    field_simp [hD0, hD1]
  linear_combination
    h00 * Eb p0 q0 0 0 i t + ht0 * Tb q0 0 t + ht1 * Tb q1 0 t

private lemma Lf_F2 (i t : ℕ) (hit : i ≤ t + 1) :
    Lf rX F2 i t = rX * ∑ k ∈ Finset.Ico (i + 1) (t + 2), F1 k t := by
  unfold F2 F1
  simp only [Lf_add, Lf_smul, Finset.sum_add_distrib, mul_add]
  rw [Lf_Eb_a0 s0_eq s0_ne toRF_X_ne p0_sub_one,
      Lf_Eb_a1 s0_eq s0_ne toRF_X_ne p0_sub_one,
      Lf_Eb_a2 s0_eq s0_ne toRF_X_ne p0_sub_one,
      Lf_Eb_a0 s1_eq s1_ne toRF_X_ne p1_sub_one,
      Lf_Eb_a0 s1_eq s1_ne toRF_X_ne p1_sub_one,
      Lf_Eb_a1 s1_eq s1_ne toRF_X_ne p1_sub_one,
      Lf_Eb_a0 s2_eq s2_ne toRF_X_ne p2_sub_one]
  simp only [← Finset.mul_sum]
  rw [mul_left_comm rX c1_0_0_0, xmul_sum_Ico_Eb_a0 s0_ne toRF_X_ne p0_sub_one 0 hit, p0_mul_q0]
  rw [mul_left_comm rX c1_0_1_0, xmul_sum_Ico_Eb_a1_b0 s0_ne toRF_X_ne p0_sub_one hit, p0_mul_q0]
  rw [mul_left_comm rX c1_1_0_0, xmul_sum_Ico_Eb_a0 s1_ne toRF_X_ne p1_sub_one 0 hit, p1_mul_q1]
  simp only [↓reduceIte, sub_zero, Nat.succ_ne_zero]
  have hD0 := toRF_D0_ne; have hD1 := toRF_D1_ne; have hD2 := toRF_D2_ne
  have hN1 := toRF_N1_ne; have hX := toRF_X_ne
  have k_E0_10 : c2_0_2_0 * (p0 * s0 ^ 2 / rX) = -(c1_0_1_0 * (s0 * p0)) := by
    unfold c2_0_2_0 c1_0_1_0 p0 s0
    simp only [map_pow, map_neg, toRF_X]
    field_simp [hD0, hX]
  have k_E0_00 : c2_0_1_0 * (p0 * s0 ^ 2 / rX) - c2_0_2_0 * (p0 ^ 2 * s0 ^ 3 / rX ^ 2) =
      -(c1_0_0_0 * (s0 * p0)) - c1_0_1_0 * (s0 * p0 - s0 ^ 2 * p0 ^ 2 / rX) := by
    unfold c2_0_1_0 c2_0_2_0 c1_0_0_0 c1_0_1_0 p0 s0
    simp only [map_pow, map_add, map_neg, map_one, toRF_X]
    field_simp [hD0, hX]; ring
  have k_T0_0 : c2_0_0_0 * s0 - c2_0_1_0 * (p0 * s0 ^ 2 / rX) + c2_0_2_0 * (p0 ^ 2 * s0 ^ 3 / rX ^ 2) = 0 := by
    unfold c2_0_0_0 c2_0_1_0 c2_0_2_0 p0 s0
    simp only [map_pow, map_add, toRF_X]
    field_simp [hD0, hX]; ring
  have k_E1_00 : -c2_1_0_1 * (rX * q1) + c2_1_1_0 * (p1 * s1 ^ 2 / rX) = -(c1_1_0_0 * (s1 * p1)) := by
    unfold c2_1_0_1 c2_1_1_0 c1_1_0_0 p1 q1 s1
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hN1, hX]; simp only [toRF_D0, toRF_D1, toRF_N1]; ring
  have k_T1_1 : c2_1_0_1 * s1 = c1_0_1_0 * (s0 * p0 ^ 2) := by
    unfold c2_1_0_1 c1_0_1_0 p0 s0 s1
    simp only [map_mul, map_pow, map_neg, toRF_X]
    field_simp [hD0, hD1]
  have k_T1_0 : c2_1_0_0 * s1 - c2_1_1_0 * (p1 * s1 ^ 2 / rX) =
      c1_0_0_0 * (s0 * p0 ^ 2) + c1_0_1_0 * (2 * s0 * p0 ^ 2 - s0 ^ 2 * p0 ^ 3 / rX) := by
    unfold c2_1_0_0 c2_1_1_0 c1_0_0_0 c1_0_1_0 p0 s0 p1 s1
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hN1, hX]; simp only [toRF_D1]; ring
  have k_T2_0 : c2_2_0_0 * s2 = c1_1_0_0 * (s1 * p1 ^ 2) := by
    unfold c2_2_0_0 c1_1_0_0 p1 s1 s2
    simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hD2]; simp only [toRF_N1]; ring
  linear_combination
    k_E0_10 * Eb p0 q0 1 0 i t +
    k_E0_00 * Eb p0 q0 0 0 i t +
    k_T0_0 * Tb q0 0 t +
    k_E1_00 * Eb p1 q1 0 0 i t +
    k_T1_1 * Tb q1 1 t +
    k_T1_0 * Tb q1 0 t +
    k_T2_0 * Tb q2 0 t

set_option maxHeartbeats 800000 in
private lemma Lf_F3 (i t : ℕ) (hit : i ≤ t + 1) :
    Lf rX F3 i t = rX * ∑ k ∈ Finset.Ico (i + 1) (t + 2), F2 k t := by
  unfold F3 F2
  simp only [Lf_add, Lf_smul, Finset.sum_add_distrib, mul_add]
  rw [Lf_Eb_a0 s0_eq s0_ne toRF_X_ne p0_sub_one,
      Lf_Eb_a1 s0_eq s0_ne toRF_X_ne p0_sub_one,
      Lf_Eb_a2 s0_eq s0_ne toRF_X_ne p0_sub_one,
      Lf_Eb_a3_b0 s0_eq s0_ne toRF_X_ne p0_sub_one,
      Lf_Eb_a0 s1_eq s1_ne toRF_X_ne p1_sub_one,
      Lf_Eb_a0 s1_eq s1_ne toRF_X_ne p1_sub_one,
      Lf_Eb_a0 s1_eq s1_ne toRF_X_ne p1_sub_one,
      Lf_Eb_a1 s1_eq s1_ne toRF_X_ne p1_sub_one,
      Lf_Eb_a1 s1_eq s1_ne toRF_X_ne p1_sub_one,
      Lf_Eb_a2 s1_eq s1_ne toRF_X_ne p1_sub_one,
      Lf_Eb_a0 s2_eq s2_ne toRF_X_ne p2_sub_one,
      Lf_Eb_a0 s2_eq s2_ne toRF_X_ne p2_sub_one,
      Lf_Eb_a1 s2_eq s2_ne toRF_X_ne p2_sub_one,
      Lf_Eb_a0 s3_eq s3_ne toRF_X_ne p3_sub_one]
  simp only [← Finset.mul_sum]
  rw [mul_left_comm rX c2_0_0_0, xmul_sum_Ico_Eb_a0 s0_ne toRF_X_ne p0_sub_one 0 hit, p0_mul_q0]
  rw [mul_left_comm rX c2_0_1_0, xmul_sum_Ico_Eb_a1_b0 s0_ne toRF_X_ne p0_sub_one hit, p0_mul_q0]
  rw [mul_left_comm rX c2_0_2_0, xmul_sum_Ico_Eb_a2_b0 s0_ne toRF_X_ne p0_sub_one hit, p0_mul_q0]
  rw [mul_left_comm rX c2_1_0_0, xmul_sum_Ico_Eb_a0 s1_ne toRF_X_ne p1_sub_one 0 hit, p1_mul_q1]
  rw [mul_left_comm rX c2_1_0_1, xmul_sum_Ico_Eb_a0 s1_ne toRF_X_ne p1_sub_one 1 hit, p1_mul_q1]
  rw [mul_left_comm rX c2_1_1_0, xmul_sum_Ico_Eb_a1_b0 s1_ne toRF_X_ne p1_sub_one hit, p1_mul_q1]
  rw [mul_left_comm rX c2_2_0_0, xmul_sum_Ico_Eb_a0 s2_ne toRF_X_ne p2_sub_one 0 hit, p2_mul_q2]
  simp only [↓reduceIte, sub_zero, Nat.succ_ne_zero]
  have hD0 := toRF_D0_ne; have hD1 := toRF_D1_ne; have hD2 := toRF_D2_ne; have hD3 := toRF_D3_ne
  have hN1 := toRF_N1_ne; have hN2 := toRF_N2_ne; have hX := toRF_X_ne
  -- Block m = 0 (4 identities)
  have k_E0_20 : c3_0_3_0 * (p0 * s0 ^ 2 / rX) = -(c2_0_2_0 * (s0 * p0)) := by
    unfold c3_0_3_0 c2_0_2_0 p0 s0
    simp only [map_pow, map_neg, toRF_X]
    field_simp [hD0, hX]
  have k_E0_10 : c3_0_2_0 * (p0 * s0 ^ 2 / rX) - c3_0_3_0 * (p0 ^ 2 * s0 ^ 3 / rX ^ 2) =
      -(c2_0_1_0 * (s0 * p0)) - c2_0_2_0 * (s0 * p0 - s0 ^ 2 * p0 ^ 2 / rX) := by
    unfold c3_0_2_0 c3_0_3_0 c2_0_1_0 c2_0_2_0 p0 s0
    simp only [map_pow, map_add, map_sub, map_mul, map_neg, map_ofNat, toRF_X]
    field_simp [hD0, hX]; ring
  have k_E0_00 : c3_0_1_0 * (p0 * s0 ^ 2 / rX) - c3_0_2_0 * (p0 ^ 2 * s0 ^ 3 / rX ^ 2) +
      c3_0_3_0 * (p0 ^ 3 * s0 ^ 4 / rX ^ 3) =
      -(c2_0_0_0 * (s0 * p0)) - c2_0_1_0 * (s0 * p0 - s0 ^ 2 * p0 ^ 2 / rX) -
      c2_0_2_0 * (-(s0 ^ 2 * p0 ^ 2 / rX) + s0 ^ 3 * p0 ^ 3 / rX ^ 2) := by
    unfold c3_0_1_0 c3_0_2_0 c3_0_3_0 c2_0_0_0 c2_0_1_0 c2_0_2_0 p0 s0
    simp only [map_pow, map_add, map_sub, map_mul, map_neg, map_ofNat, toRF_X]
    field_simp [hD0, hX]; ring
  have k_T0_0 : c3_0_0_0 * s0 - c3_0_1_0 * (p0 * s0 ^ 2 / rX) + c3_0_2_0 * (p0 ^ 2 * s0 ^ 3 / rX ^ 2) -
      c3_0_3_0 * (p0 ^ 3 * s0 ^ 4 / rX ^ 3) = 0 := by
    unfold c3_0_0_0 c3_0_1_0 c3_0_2_0 c3_0_3_0 p0 s0
    simp only [map_pow, map_sub, map_mul, map_neg, map_ofNat, toRF_X]
    field_simp [hD0, hX]; ring
  -- Block m = 1 (6 identities)
  have k_E1_10 : -c3_1_1_1 * (rX * q1) + c3_1_2_0 * (p1 * s1 ^ 2 / rX) = -(c2_1_1_0 * (s1 * p1)) := by
    unfold c3_1_1_1 c3_1_2_0 c2_1_1_0 p1 q1 s1
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hN1, hX]; simp only [toRF_D0, toRF_D1, toRF_N1]; ring
  have k_E1_01 : -c3_1_0_2 * (rX * q1) + c3_1_1_1 * (p1 * s1 ^ 2 / rX) = -(c2_1_0_1 * (s1 * p1)) := by
    unfold c3_1_0_2 c3_1_1_1 c2_1_0_1 p1 q1 s1
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hN1, hX]; simp only [toRF_D0, toRF_N1]; ring
  have k_E1_00 : -c3_1_0_1 * (rX * q1) + c3_1_1_0 * (p1 * s1 ^ 2 / rX) -
      c3_1_2_0 * (p1 ^ 2 * s1 ^ 3 / rX ^ 2) =
      -(c2_1_0_0 * (s1 * p1)) - c2_1_1_0 * (s1 * p1 - s1 ^ 2 * p1 ^ 2 / rX) := by
    unfold c3_1_0_1 c3_1_1_0 c3_1_2_0 c2_1_0_0 c2_1_1_0 p1 q1 s1
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hN1, hX]; simp only [toRF_D0, toRF_N1]; ring
  have k_T1_2 : c3_1_0_2 * s1 = c2_0_2_0 * (s0 * p0 ^ 2) := by
    unfold c3_1_0_2 c2_0_2_0 p0 s0 s1
    simp only [map_mul, map_pow, toRF_X]
    field_simp [hD0, hD1]
  have k_T1_1 : c3_1_0_1 * s1 - c3_1_1_1 * (p1 * s1 ^ 2 / rX) =
      c2_0_1_0 * (s0 * p0 ^ 2) + c2_0_2_0 * (2 * s0 * p0 ^ 2 - s0 ^ 2 * p0 ^ 3 / rX) := by
    unfold c3_1_0_1 c3_1_1_1 c2_0_1_0 c2_0_2_0 p0 s0 p1 s1
    simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hN1, hX]; simp only [toRF_D1]; ring
  have k_T1_0 : c3_1_0_0 * s1 - c3_1_1_0 * (p1 * s1 ^ 2 / rX) + c3_1_2_0 * (p1 ^ 2 * s1 ^ 3 / rX ^ 2) =
      c2_0_0_0 * (s0 * p0 ^ 2) + c2_0_1_0 * (2 * s0 * p0 ^ 2 - s0 ^ 2 * p0 ^ 3 / rX) +
      c2_0_2_0 * (s0 * p0 ^ 2 - 2 * s0 ^ 2 * p0 ^ 3 / rX + s0 ^ 3 * p0 ^ 4 / rX ^ 2) := by
    unfold c3_1_0_0 c3_1_1_0 c3_1_2_0 c2_0_0_0 c2_0_1_0 c2_0_2_0 p0 s0 p1 s1
    simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hN1, hX]; simp only [toRF_D1]; ring
  -- Block m = 2 (3 identities)
  have k_E2_00 : -c3_2_0_1 * (rX * q2) + c3_2_1_0 * (p2 * s2 ^ 2 / rX) = -(c2_2_0_0 * (s2 * p2)) := by
    unfold c3_2_0_1 c3_2_1_0 c2_2_0_0 p2 q2 s2
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hD2, hN2, hX]; simp only [toRF_D0, toRF_D1, toRF_N1, toRF_N2]; ring
  have k_T2_1 : c3_2_0_1 * s2 = c2_1_0_1 * (s1 * p1 ^ 2) + c2_1_1_0 * (s1 * p1 ^ 2) := by
    unfold c3_2_0_1 c2_1_0_1 c2_1_1_0 p1 s1 s2
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hD2, hN1]; simp only [toRF_D0, toRF_D1, toRF_N1]; ring
  have k_T2_0 : c3_2_0_0 * s2 - c3_2_1_0 * (p2 * s2 ^ 2 / rX) =
      c2_1_0_0 * (s1 * p1 ^ 2) + c2_1_1_0 * (2 * s1 * p1 ^ 2 - s1 ^ 2 * p1 ^ 3 / rX) := by
    unfold c3_2_0_0 c3_2_1_0 c2_1_0_0 c2_1_1_0 p1 s1 p2 s2
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hD2, hN1, hN2, hX]; simp only [toRF_D0, toRF_D2, toRF_N1]; ring
  -- Block m = 3 (1 identity)
  have k_T3_0 : c3_3_0_0 * s3 = c2_2_0_0 * (s2 * p2 ^ 2) := by
    unfold c3_3_0_0 c2_2_0_0 p2 s2 s3
    simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, toRF_X]
    field_simp [hD0, hD1, hD2, hD3]; simp only [toRF_N2]; ring
  linear_combination
    k_E0_20 * Eb p0 q0 2 0 i t +
    k_E0_10 * Eb p0 q0 1 0 i t +
    k_E0_00 * Eb p0 q0 0 0 i t +
    k_T0_0 * Tb q0 0 t +
    k_E1_10 * Eb p1 q1 1 0 i t +
    k_E1_01 * Eb p1 q1 0 1 i t +
    k_E1_00 * Eb p1 q1 0 0 i t +
    k_T1_2 * Tb q1 2 t +
    k_T1_1 * Tb q1 1 t +
    k_T1_0 * Tb q1 0 t +
    k_E2_00 * Eb p2 q2 0 0 i t +
    k_T2_1 * Tb q2 1 t +
    k_T2_0 * Tb q2 0 t +
    k_T3_0 * Tb q3 0 t

-- Part 6: Bridge back to PowerSeries ℚ via PSFrac

private lemma toPSF_F_eq_W :
    ∀ j ≤ 3, ∀ i t, i ≤ t + 1 →
      psToFrac (W j i t) =
        toPSF (match j with | 0 => F0 i t | 1 => F1 i t | 2 => F2 i t | _ => F3 i t) := by
  have lift_step : ∀ (F : ℕ → ℕ → RatFunc ℚ) (hreg : ∀ i t, IsRegular (F i t))
      (W' : ℕ → ℕ → PowerSeries ℚ)
      (hL : ∀ i t, i ≤ t + 1 → psToFrac (Lps W' i t) = toPSF (Lf rX F i t)),
      ∀ i t, i ≤ t + 1 → psToFrac (W' i t) = toPSF (F i t) := by
    intro F hreg W' hL
    choose G hG using hreg
    have hLG : ∀ i t, i ≤ t + 1 → Lps W' i t = Lps G i t := by
      intro i t hit
      apply psToFrac_injective
      rw [hL i t hit]
      unfold Lps Lf
      simp only [map_sub, map_mul, map_sum, hG, toPSF_X]
    intro i t hit
    rw [eq_of_Lps_eq hLG i t hit, hG]
  have h0 : ∀ i t, i ≤ t + 1 → psToFrac (W 0 i t) = toPSF (F0 i t) :=
    lift_step F0 isRegular_F0 (W 0) fun i t hit => by
      rw [Lps_W_zero i t hit, Lf_F0 i t, map_one, map_one]
  have h1 : ∀ i t, i ≤ t + 1 → psToFrac (W 1 i t) = toPSF (F1 i t) :=
    lift_step F1 isRegular_F1 (W 1) fun i t hit => by
      rw [Lps_W_succ 0 i t hit, Lf_F1 i t hit, map_mul, map_sum, map_mul, map_sum, ← toPSF_X]
      congr 1
      refine Finset.sum_congr rfl fun k hk => h0 k t (by have := (Finset.mem_Ico.mp hk).2; omega)
  have h2 : ∀ i t, i ≤ t + 1 → psToFrac (W 2 i t) = toPSF (F2 i t) :=
    lift_step F2 isRegular_F2 (W 2) fun i t hit => by
      rw [Lps_W_succ 1 i t hit, Lf_F2 i t hit, map_mul, map_sum, map_mul, map_sum, ← toPSF_X]
      congr 1
      refine Finset.sum_congr rfl fun k hk => h1 k t (by have := (Finset.mem_Ico.mp hk).2; omega)
  have h3 : ∀ i t, i ≤ t + 1 → psToFrac (W 3 i t) = toPSF (F3 i t) :=
    lift_step F3 isRegular_F3 (W 3) fun i t hit => by
      rw [Lps_W_succ 2 i t hit, Lf_F3 i t hit, map_mul, map_sum, map_mul, map_sum, ← toPSF_X]
      congr 1
      refine Finset.sum_congr rfl fun k hk => h2 k t (by have := (Finset.mem_Ico.mp hk).2; omega)
  intro j hj i t hit
  interval_cases j
  · exact h0 i t hit
  · exact h1 i t hit
  · exact h2 i t hit
  · exact h3 i t hit

-- Part 7: Barker's numerator and denominator polynomials

private noncomputable def numPoly : P :=
  17 * X_ ^ 6 - 213 * X_ ^ 7 + 1118 * X_ ^ 8 - 3135 * X_ ^ 9 + 4851 * X_ ^ 10 -
  3492 * X_ ^ 11 - 262 * X_ ^ 12 + 1707 * X_ ^ 13 + 82 * X_ ^ 14 - 1050 * X_ ^ 15 +
  189 * X_ ^ 16 + 297 * X_ ^ 17 - 122 * X_ ^ 18 + 11 * X_ ^ 19 + 3 * X_ ^ 20

private noncomputable def denPoly : P :=
  1 - 26 * X_ + 309 * X_ ^ 2 - 2222 * X_ ^ 3 + 10779 * X_ ^ 4 - 37197 * X_ ^ 5 +
  93680 * X_ ^ 6 - 173362 * X_ ^ 7 + 232960 * X_ ^ 8 - 218316 * X_ ^ 9 + 127777 * X_ ^ 10 -
  29017 * X_ ^ 11 - 14249 * X_ ^ 12 + 8163 * X_ ^ 13 + 3770 * X_ ^ 14 - 3577 * X_ ^ 15 +
  137 * X_ ^ 16 + 466 * X_ ^ 17 - 52 * X_ ^ 18 - 24 * X_ ^ 19

private lemma denPoly_eq_prod : denPoly = D0 ^ 4 * D1 ^ 3 * D2 ^ 2 * D3 := by
  simp only [denPoly, D0, D1, D2, D3]
  ring

private lemma toRF_numPoly : toRF numPoly =
    17 * rX ^ 6 - 213 * rX ^ 7 + 1118 * rX ^ 8 - 3135 * rX ^ 9 + 4851 * rX ^ 10 -
    3492 * rX ^ 11 - 262 * rX ^ 12 + 1707 * rX ^ 13 + 82 * rX ^ 14 - 1050 * rX ^ 15 +
    189 * rX ^ 16 + 297 * rX ^ 17 - 122 * rX ^ 18 + 11 * rX ^ 19 + 3 * rX ^ 20 := by
  simp [numPoly, map_add, map_sub, map_mul, map_pow, map_ofNat, toRF_X]

private lemma coeff_numPoly (n : ℕ) :
    numPoly.coeff n = ((numerator[n]?.getD 0 : ℤ) : ℚ) := by
  by_cases hn : n < 21
  · interval_cases n <;>
      simp [numPoly, numerator, X_, Polynomial.coeff_X_pow]
  · have hdeg : numPoly.natDegree ≤ 20 := by
      unfold numPoly X_
      compute_degree!
    have h1 : numPoly.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : numerator[n]? = none := List.getElem?_eq_none (by simp [numerator]; omega)
    simp [h1, h2]

private lemma coeff_denPoly (n : ℕ) :
    denPoly.coeff n = ((denominator[n]?.getD 0 : ℤ) : ℚ) := by
  by_cases hn : n < 20
  · interval_cases n <;>
      simp [denPoly, denominator, X_, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  · have hdeg : denPoly.natDegree ≤ 19 := by
      unfold denPoly X_
      compute_degree!
    have h1 : denPoly.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : denominator[n]? = none := List.getElem?_eq_none (by simp [denominator]; omega)
    simp [h1, h2]

private lemma F3_zero_zero_mul_den :
    rX * F3 0 0 * toRF denPoly = toRF numPoly := by
  have hF3 : F3 0 0 = c3_0_0_0 + c3_1_0_0 + c3_2_0_0 + c3_3_0_0 := by
    unfold F3 Eb
    simp [Nat.choose_eq_zero_of_lt]
  rw [hF3, denPoly_eq_prod]
  unfold c3_0_0_0 c3_1_0_0 c3_2_0_0 c3_3_0_0
  have hD0 := toRF_D0_ne; have hD1 := toRF_D1_ne; have hD2 := toRF_D2_ne; have hD3 := toRF_D3_ne
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat, toRF_X]
  field_simp [hD0, hD1, hD2, hD3]
  rw [toRF_numPoly, toRF_D0, toRF_D1, toRF_D2, toRF_D3]
  ring

private lemma powerSeries_eq :
    toPS denPoly * (PowerSeries.X * W 3 0 0) = toPS numPoly := by
  apply psToFrac_injective
  have hW : psToFrac (W 3 0 0) = toPSF (F3 0 0) := toPSF_F_eq_W 3 le_rfl 0 0 (by omega)
  rw [map_mul, map_mul, hW, ← toPSF_X, ← toPSF_toRF, ← toPSF_toRF]
  rw [← map_mul, ← map_mul, mul_comm (toRF denPoly), F3_zero_zero_mul_den]

private lemma coeff_X_mul_W3 (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * W 3 0 0) = (a n : ℚ) := by
  cases n with
  | zero => simp [coeff_X_mul_zero, a]
  | succ n => simp [coeff_W, a]

lemma main_proof : ∀ n : ℕ, ((List.range (n + 1)).map fun k =>
    (denominator[k]?.getD 0) * a (n - k)).sum = numerator[n]?.getD 0 := by
  intro n
  have hq : (((List.range (n + 1)).map fun k =>
      (denominator[k]?.getD 0) * a (n - k)).sum : ℚ) = ((numerator[n]?.getD 0 : ℤ) : ℚ) := by
    have hc := congrArg (PowerSeries.coeff n) powerSeries_eq
    rw [PowerSeries.coeff_mul] at hc
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (toPS denPoly) * PowerSeries.coeff j (PowerSeries.X * W 3 0 0))] at hc
    have hnum : PowerSeries.coeff n (toPS numPoly) = ((numerator[n]?.getD 0 : ℤ) : ℚ) := by
      simp [toPS, coeff_numPoly]
    rw [hnum] at hc
    rw [← hc]
    rw [list_range_map_sum_eq_finset]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [toPS, coeff_denPoly, coeff_X_mul_W3]
  exact_mod_cast hq

end OMA.P_oeis_a243229

theorem OMA.solution : type_of% @OMA.S_oeis_a243229.main :=
  OMA.P_oeis_a243229.main_proof
