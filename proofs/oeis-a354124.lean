import OMAStatements.S_oeis_a354124

-- Problem: A354124: G.f. A(x) satisfies: 1 = Sum_{n>=0} x^n * (1 + x^n*A(x))^n / (1 + x^(n+1)*A(x))^(n+1).
-- Upstream: formal-conjectures statements/oeis-a354124.lean:0 (declaration OMA.S_oeis_a354124.main)
-- Credit: @tmarkovich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Refutation: the coefficient of index 526 = 7*75+1 is positive, but the conjecture makes it negative.
open PowerSeries
namespace OMA354

/-! part 1 : existence -/
noncomputable def u (A : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ := (1 + X ^ (n+1) * A)⁻¹

lemma u_mul (A : PowerSeries ℚ) (n : ℕ) : (1 + X ^ (n+1) * A) * u A n = 1 := by
  unfold u
  apply PowerSeries.mul_inv_cancel
  simp

lemma cc_u (A : PowerSeries ℚ) (n : ℕ) : constantCoeff (u A n) = 1 := by
  have h := congrArg (constantCoeff (R := ℚ)) (u_mul A n)
  simpa using h

noncomputable def tm (A : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  X ^ n * (1 + X ^ n * A) ^ n * u A n ^ (n+1)

noncomputable def G (N : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ := ∑ n ∈ Finset.range N, tm A n

lemma tm_eq (A : PowerSeries ℚ) (n : ℕ) :
    X ^ n * (1 + X ^ n * A) ^ n * ((1 + X ^ (n + 1) * A) ^ (n + 1))⁻¹ = tm A n := by
  unfold tm
  congr 1
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  rw [← mul_pow, mul_comm (u A n), u_mul, one_pow]

lemma u_sub (A B : PowerSeries ℚ) (n : ℕ) :
    u B n - u A n = -(X ^ (n+1) * (B - A) * (u A n * u B n)) := by
  have ha := u_mul A n
  have hb := u_mul B n
  linear_combination (-(u B n)) * ha + (u A n) * hb

lemma tm_sub (A B : PowerSeries ℚ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ v, tm B n - tm A n = X * (B - A) * (X * v) := by
  obtain ⟨p, hp⟩ : (X ^ (n+1) * (B - A)) ∣ u B n ^ (n+1) - u A n ^ (n+1) := by
    refine Dvd.dvd.trans ?_ (sub_dvd_pow_sub_pow _ _ _)
    rw [u_sub]
    exact (Dvd.intro _ rfl).neg_right
  obtain ⟨q, hq⟩ : (X ^ n * (B - A)) ∣ (1 + X ^ n * B) ^ n - (1 + X ^ n * A) ^ n := by
    refine Dvd.dvd.trans ?_ (sub_dvd_pow_sub_pow _ _ _)
    exact ⟨1, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨X ^ (2*k+1) * (1 + X ^ (k+1) * B) ^ (k+1) * p + X ^ (2*k) * q * u A (k+1) ^ (k+1+1), ?_⟩
  unfold tm
  linear_combination (X ^ (k+1) * (1 + X ^ (k+1) * B) ^ (k+1)) * hp + (X ^ (k+1) * u A (k+1) ^ (k+1+1)) * hq

lemma G_sub (A B : PowerSeries ℚ) (N : ℕ) :
    ∃ w, constantCoeff w = 1 ∧ G (N+1) B - G (N+1) A = -(X * (B - A) * w) := by
  induction N with
  | zero =>
    refine ⟨u A 0 * u B 0, by simp [cc_u], ?_⟩
    have e : ∀ C, G (0+1) C = u C 0 := by intro C; simp [G, tm]
    have := u_sub A B 0
    rw [e, e]
    simpa using this
  | succ N ih =>
    obtain ⟨w, hw, h⟩ := ih
    obtain ⟨v, hv⟩ := tm_sub A B (N+1) (by omega)
    refine ⟨w - X * v, by simp [hw], ?_⟩
    have e : ∀ C, G (N+1+1) C = G (N+1) C + tm C (N+1) := fun C => Finset.sum_range_succ _ _
    rw [e, e]
    linear_combination h + hv

lemma G_coeff (A : PowerSeries ℚ) (m N : ℕ) (h : m + 1 ≤ N) : coeff m (G N A) = coeff m (G (m+1) A) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have e : G (N+1) A = G N A + tm A N := Finset.sum_range_succ _ _
    rw [e, map_add, ih]
    have : coeff m (tm A N) = 0 := by
      unfold tm
      rw [mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
    rw [this, add_zero]

lemma G_coeff_of_dvd (A B : PowerSeries ℚ) (p m : ℕ) (hd : X ^ p ∣ B - A) (hm : m ≤ p) :
    coeff m (G (m+1) B) = coeff m (G (m+1) A) := by
  obtain ⟨w, -, h⟩ := G_sub A B m
  obtain ⟨c, hc⟩ := hd
  have h2 : G (m+1) B = G (m+1) A - X ^ (p+1) * (c * w) := by
    rw [hc] at h; linear_combination h
  rw [h2, map_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero]

lemma G_coeff_step (A : PowerSeries ℚ) (p : ℕ) (c : ℚ) :
    coeff (p+1) (G (p+2) (A + X ^ p * C c)) = coeff (p+1) (G (p+2) A) - c := by
  obtain ⟨w, hw, h⟩ := G_sub A (A + X ^ p * C c) (p+1)
  have h2 : G (p+2) (A + X ^ p * C c) = G (p+2) A - X ^ (p+1) * (C c * w) := by
    linear_combination h
  rw [h2, map_sub, coeff_X_pow_mul', if_pos (le_refl _)]
  simp [hw]

noncomputable def dl (m : ℕ) : ℚ := if m = 0 then 1 else 0

noncomputable def sq (L : PowerSeries ℚ) (p : ℕ) : ℕ → PowerSeries ℚ
  | 0 => L
  | k+1 => sq L p k + X ^ (p+k) * C (coeff (p+k+1) (G (p+k+2) (sq L p k)))

lemma sq_inv (L : PowerSeries ℚ) (p : ℕ) (hL : ∀ m ≤ p, coeff m (G (m+1) L) = dl m) (k : ℕ) :
    ∀ m ≤ p + k, coeff m (G (m+1) (sq L p k)) = dl m := by
  induction k with
  | zero => exact hL
  | succ k ih =>
    intro m hm
    rcases Nat.lt_or_ge m (p+k+1) with h | h
    · rw [G_coeff_of_dvd (sq L p k) _ (p+k) m ?_ (by omega)]
      · exact ih m (by omega)
      · rw [sq, add_sub_cancel_left]; exact dvd_mul_right _ _
    · obtain rfl : m = p+k+1 := by omega
      rw [sq]
      have := G_coeff_step (sq L p k) (p+k) (coeff (p+k+1) (G (p+k+2) (sq L p k)))
      rw [this]
      simp [dl]

lemma sq_dvd (L : PowerSeries ℚ) (p k l : ℕ) (h : k ≤ l) : X ^ (p+k) ∣ sq L p l - sq L p k := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have : sq L p (l+1) - sq L p k = (sq L p l - sq L p k) + X ^ (p+l) * C (coeff (p+l+1) (G (p+l+2) (sq L p l))) := by
      rw [sq]; ring
    rw [this]
    exact dvd_add ih (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)

lemma sq_coeff (L : PowerSeries ℚ) (p k l i : ℕ) (h : k ≤ l) (hi : i < p + k) :
    coeff i (sq L p l) = coeff i (sq L p k) := by
  have := (X_pow_dvd_iff.mp (sq_dvd L p k l h)) i hi
  rw [map_sub] at this
  linarith

theorem exists_sol (L : PowerSeries ℚ) (p : ℕ) (hL : ∀ m ≤ p, coeff m (G (m+1) L) = dl m) :
    ∃ A, OMA.S_oeis_a354124.IsGF A ∧ ∀ i < p, coeff i A = coeff i L := by
  let A : PowerSeries ℚ := PowerSeries.mk fun i => coeff i (sq L p (i+1))
  have hA : ∀ k, X ^ (p+k) ∣ A - sq L p k := by
    intro k
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, coeff_mk]
    rcases le_total k (i+1) with h | h
    · rw [sq_coeff L p k (i+1) i h hi, sub_self]
    · rw [sq_coeff L p (i+1) k i h (by omega), sub_self]
  refine ⟨A, ?_, ?_⟩
  · intro m
    have e : ∑ n ∈ Finset.range (m + 1),
        X ^ n * (1 + X ^ n * A) ^ n * ((1 + X ^ (n + 1) * A) ^ (n + 1))⁻¹ = G (m+1) A :=
      Finset.sum_congr rfl fun n _ => tm_eq A n
    rw [e, G_coeff_of_dvd (sq L p m) A (p+m) m (hA m) (by omega), sq_inv L p hL m m (by omega)]
    rfl
  · intro i hi
    have := (X_pow_dvd_iff.mp (hA 0)) i hi
    rw [map_sub] at this
    have e : sq L p 0 = L := rfl
    rw [e] at this
    linarith
end OMA354
open PowerSeries
namespace OMA354

/-! part 2 : evaluation at a nilpotent -/
section ev
variable {R : Type*} [CommRing R]

noncomputable def ev (M : ℕ) (x : R) (f : PowerSeries ℤ) : R :=
  (trunc M f).eval₂ (Int.castRingHom R) x

lemma ev_eq (M : ℕ) (x : R) (f : PowerSeries ℤ) :
    ev M x f = ∑ i ∈ Finset.range M, ((coeff i f : ℤ) : R) * x ^ i := by
  unfold ev
  rw [eval₂_trunc_eq_sum_range]
  rfl

lemma ev_poly (M : ℕ) (x : R) (hx : x ^ M = 0) (p : Polynomial ℤ) :
    ev M x (p : PowerSeries ℤ) = p.eval₂ (Int.castRingHom R) x := by
  rw [ev_eq, Polynomial.eval₂_eq_sum_range' (Int.castRingHom R) (n := M + (p.natDegree + 1)) (by omega),
    Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range (p.natDegree+1)), add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_coe]; rfl
  · intro i _
    rw [pow_add, hx]; ring

lemma ev_mul (M : ℕ) (x : R) (hx : x ^ M = 0) (f g : PowerSeries ℤ) :
    ev M x (f * g) = ev M x f * ev M x g := by
  have h1 : ev M x (f * g) = ev M x ((trunc M f * trunc M g : Polynomial ℤ) : PowerSeries ℤ) := by
    unfold ev
    rw [Polynomial.coe_mul, trunc_trunc_mul_trunc]
  rw [h1, ev_poly M x hx, Polynomial.eval₂_mul]
  rfl

noncomputable def evh (M : ℕ) (x : R) (hx : x ^ M = 0) : PowerSeries ℤ →+* R where
  toFun := ev M x
  map_one' := by
    have := ev_poly M x hx 1
    simpa using this
  map_zero' := by
    have := ev_poly M x hx 0
    simpa using this
  map_add' f g := by
    simp only [ev, map_add, Polynomial.eval₂_add]
  map_mul' := ev_mul M x hx

lemma evh_X (M : ℕ) (x : R) (hx : x ^ M = 0) : evh M x hx X = x := by
  have := ev_poly M x hx Polynomial.X
  rw [Polynomial.coe_X, Polynomial.eval₂_X] at this
  exact this
end ev

/-! weighted norm -/
noncomputable def nm (m : ℕ) (f : PowerSeries ℤ) : ℚ := ∑ i ∈ Finset.range m, |((coeff i f : ℤ) : ℚ)| * (1/8) ^ i

lemma nm_nonneg (m : ℕ) (f : PowerSeries ℤ) : 0 ≤ nm m f := by
  unfold nm; positivity

lemma nm_add (m : ℕ) (f g : PowerSeries ℤ) : nm m (f + g) ≤ nm m f + nm m g := by
  unfold nm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [map_add, Int.cast_add]
  exact abs_add_le _ _

lemma nm_neg (m : ℕ) (f : PowerSeries ℤ) : nm m (-f) = nm m f := by
  unfold nm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_neg, Int.cast_neg, abs_neg]

lemma nm_mul (m : ℕ) (f g : PowerSeries ℤ) : nm m (f * g) ≤ nm m f * nm m g := by
  unfold nm
  have h1 : ∀ i ∈ Finset.range m, |((coeff i (f*g) : ℤ) : ℚ)| * (1/8) ^ i ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, (|((coeff p.1 f : ℤ) : ℚ)| * (1/8)^p.1) * (|((coeff p.2 g : ℤ) : ℚ)| * (1/8)^p.2) := by
    intro i _
    rw [coeff_mul, Int.cast_sum]
    refine le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => le_of_eq ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Int.cast_mul, abs_mul, pow_add]; ring
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (s := ((Finset.range m).sigma fun i => Finset.HasAntidiagonal.antidiagonal i).image fun p => p.2) ?_ ?_)
  · rw [Finset.sum_image]
    rintro ⟨i, a⟩ ha ⟨j, b⟩ hb h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
    obtain rfl : a = b := h
    obtain rfl : i = j := by rw [← ha.2, ← hb.2]
    rfl
  · intro q hq
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at *
    obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := hq
    omega
  · intros; positivity

lemma nm_one (m : ℕ) : nm m 1 ≤ 1 := by
  unfold nm
  rcases m with _ | m
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro i _; rw [coeff_one]; simp

lemma nm_X (m : ℕ) : nm m X ≤ 1/8 := by
  unfold nm
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show m ≤ m + 2 by omega))
    (fun _ _ _ => by positivity)) ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [coeff_X]
  · intro i _; rw [coeff_X]; simp

lemma nm_pow (m : ℕ) (f : PowerSeries ℤ) (c : ℚ) (hf : nm m f ≤ c) (n : ℕ) : nm m (f ^ n) ≤ c ^ n := by
  have hc := (nm_nonneg m f).trans hf
  induction n with
  | zero => simpa using nm_one m
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (nm_mul _ _ _).trans (mul_le_mul ih hf (nm_nonneg _ _) (by positivity))

lemma nm_mul_le (m : ℕ) (f g : PowerSeries ℤ) (c d : ℚ) (hf : nm m f ≤ c) (hg : nm m g ≤ d) :
    nm m (f * g) ≤ c * d :=
  (nm_mul _ _ _).trans (mul_le_mul hf hg (nm_nonneg _ _) ((nm_nonneg m f).trans hf))

lemma nm_inv (m : ℕ) (w v : PowerSeries ℤ) (h : (1 + w) * v = 1) (hw : nm m w ≤ 1/4) :
    nm m v ≤ 4/3 := by
  have e : v = 1 + -(w * v) := by linear_combination h
  have h1 : nm m v ≤ 1 + 1/4 * nm m v := by
    calc nm m v = nm m (1 + -(w * v)) := by rw [← e]
      _ ≤ nm m 1 + nm m (-(w*v)) := nm_add _ _ _
      _ ≤ 1 + 1/4 * nm m v := by
        rw [nm_neg]
        exact add_le_add (nm_one m) (nm_mul_le _ _ _ _ _ hw le_rfl)
  linarith

/-- integer version -/
noncomputable def uz (A : PowerSeries ℤ) (n : ℕ) : PowerSeries ℤ := invOfUnit (1 + X ^ (n+1) * A) 1

lemma uz_mul (A : PowerSeries ℤ) (n : ℕ) : (1 + X ^ (n+1) * A) * uz A n = 1 :=
  mul_invOfUnit _ _ (by simp)

noncomputable def E (N : ℕ) (A : PowerSeries ℤ) : PowerSeries ℤ :=
  ∑ n ∈ Finset.range N, X ^ n * (1 + X ^ n * A) ^ n * uz A n ^ (n+1)

lemma E_nm (m N : ℕ) (A : PowerSeries ℤ) (hA : nm m A ≤ 2) : nm m (E N A) ≤ 2 := by
  have key : nm m (E N A) ≤ 2 * (1 - (1/3 : ℚ)^N) := by
    induction N with
    | zero =>
      simp [E, nm]
    | succ N ih =>
      have e : E (N+1) A = E N A + X ^ N * (1 + X ^ N * A) ^ N * uz A N ^ (N+1) := Finset.sum_range_succ _ _
      have hx : nm m (X ^ N) ≤ (1/8)^N := nm_pow _ _ _ (nm_X m) N
      have hs : nm m ((1 + X ^ N * A) ^ N) ≤ (5/4)^N := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simpa using nm_one m
        · refine nm_pow _ _ _ ?_ N
          refine (nm_add _ _ _).trans ?_
          have h1 := nm_mul_le m (X^N) A _ _ hx hA
          have h2 : (1/8 : ℚ)^N ≤ (1/8)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
          have := nm_one m
          linarith
      have hu : nm m (uz A N ^ (N+1)) ≤ (4/3)^(N+1) := by
        refine nm_pow _ _ _ (nm_inv m _ _ (uz_mul A N) ?_) _
        have h1 := nm_mul_le m (X^(N+1)) A _ _ (nm_pow _ _ _ (nm_X m) (N+1)) hA
        have h2 : (1/8 : ℚ)^(N+1) ≤ (1/8)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have h3 := nm_mul_le m _ _ _ _ (nm_mul_le m _ _ _ _ hx hs) hu
      have h4 : (1/8 : ℚ)^N * (5/4)^N * (4/3)^(N+1) ≤ 4/3 * (1/3)^N := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, ← mul_pow]
        have : ((1/8 : ℚ) * (5/4) * (4/3))^N ≤ (1/3)^N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
        linarith
      rw [e]
      refine (nm_add _ _ _).trans ?_
      rw [pow_succ (1/3 : ℚ) N]
      linarith
  have : (0:ℚ) ≤ (1/3)^N := by positivity
  linarith

lemma coeff_le (m i : ℕ) (hi : i < m) (f : PowerSeries ℤ) (c : ℚ) (hf : nm m f ≤ c) :
    |((coeff i f : ℤ) : ℚ)| ≤ c * 8 ^ i := by
  have h1 : |((coeff i f : ℤ) : ℚ)| * (1/8) ^ i ≤ nm m f :=
    Finset.single_le_sum (f := fun i => |((coeff i f : ℤ) : ℚ)| * (1/8) ^ i)
      (fun _ _ => by positivity) (Finset.mem_range.mpr hi)
  have h2 : |((coeff i f : ℤ) : ℚ)| = |((coeff i f : ℤ) : ℚ)| * (1/8) ^ i * 8 ^ i := by
    rw [mul_assoc, ← mul_pow]; norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_right (h1.trans hf) (by positivity)

lemma digits (b : ℤ) (hb : 0 < b) : ∀ (M : ℕ) (e : ℕ → ℤ), (∀ i < M, |e i| < b) →
    b ^ M ∣ ∑ i ∈ Finset.range M, e i * b ^ i → ∀ i < M, e i = 0 := by
  intro M
  induction M with
  | zero => intro e _ _ i hi; omega
  | succ M ih =>
    intro e he hd
    have hs : ∑ i ∈ Finset.range (M+1), e i * b ^ i = b * (∑ i ∈ Finset.range M, e (i+1) * b ^ i) + e 0 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hs] at hd
    have h0 : e 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ?_ (he 0 (by omega))
      have : b ∣ b * (∑ i ∈ Finset.range M, e (i+1) * b ^ i) + e 0 := (dvd_pow_self b (by omega)).trans hd
      exact (dvd_add_right (dvd_mul_right _ _)).mp this
    rw [h0, add_zero, pow_succ, mul_comm] at hd
    have h2 := ih (fun i => e (i+1)) (fun i hi => he (i+1) (by omega)) ((mul_dvd_mul_iff_left hb.ne').mp hd)
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact h2 i (by omega)
end OMA354

namespace OMA354
def pe (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + b * pe b l

def pm (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => a ^ n % q
  | f+1, a, n => bif Nat.beq n 0 then 1 % q else
      bif Nat.beq (n % 2) 1 then pm q f (a * a % q) (n / 2) * a % q else pm q f (a * a % q) (n / 2)

def iv (q t : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | f+1, y => bif Nat.beq (t * y % q) 1 then y else iv q t f (y * (q + 2 - t * y % q) % q)

def run (b M β : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc % b ^ M
  | f+1, n, acc =>
    bif Nat.beq ((1 + b ^ (n+1) * β) * iv (b ^ (M - n)) (1 + b ^ (n+1) * β) 12 1 % b ^ (M - n)) 1 then
      run b M β f (n+1) (acc + b ^ n *
        (pm (b ^ (M - n)) 10 (1 + b ^ n * β) n * pm (b ^ (M - n)) 10 (iv (b ^ (M - n)) (1 + b ^ (n+1) * β) 12 1) (n+1) % b ^ (M - n)))
    else 0

lemma pm_spec (q f : ℕ) : ∀ a n, pm q f a n ≡ a ^ n [MOD q] := by
  induction f with
  | zero => intro a n; exact Nat.mod_modEq _ _
  | succ f ih =>
    intro a n
    rw [pm]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using Nat.mod_modEq 1 q
    · have h0 : Nat.beq n 0 = false := by
        cases n with
        | zero => omega
        | succ n => rfl
      rw [h0, cond_false]
      have h1 : pm q f (a * a % q) (n / 2) ≡ (a * a) ^ (n / 2) [MOD q] :=
        (ih _ _).trans ((Nat.mod_modEq _ _).pow _)
      have h2 : (a * a) ^ (n / 2) = a ^ (2 * (n / 2)) := by rw [pow_mul, pow_two]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h3 : Nat.beq (n % 2) 1 = false := by rw [h]; rfl
        rw [h3, cond_false]
        have : 2 * (n / 2) = n := by omega
        rw [h2, this] at h1
        exact h1
      · have h3 : Nat.beq (n % 2) 1 = true := by rw [h]; rfl
        rw [h3, cond_true]
        have : n = 2 * (n / 2) + 1 := by omega
        have h4 : a ^ n = (a * a) ^ (n / 2) * a := by rw [h2, ← pow_succ, ← this]
        rw [h4]
        exact (Nat.mod_modEq _ _).trans (h1.mul_right a)

lemma shift_eq (b M n a c : ℕ) (hn : n ≤ M) (h : a ≡ c [MOD b ^ (M - n)]) :
    (b : ZMod (b ^ M)) ^ n * (a : ZMod (b ^ M)) = (b : ZMod (b ^ M)) ^ n * (c : ZMod (b ^ M)) := by
  have h1 : b ^ n * a ≡ b ^ n * c [MOD b ^ n * b ^ (M - n)] := Nat.ModEq.mul_left' _ h
  rw [← pow_add, Nat.add_sub_cancel' hn] at h1
  have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  push_cast at this
  exact this

lemma run_spec (b M β : ℕ) (υ : ℕ → ZMod (b ^ M))
    (hυ : ∀ k < M, (1 + (b : ZMod (b ^ M)) ^ (k+1) * (β : ZMod (b ^ M))) * υ k = 1) :
    ∀ f n acc, n + f = M → run b M β f n acc = 1 →
    (acc : ZMod (b ^ M)) + ∑ k ∈ Finset.range f,
      (b : ZMod (b ^ M)) ^ (n+k) * (1 + (b : ZMod (b ^ M)) ^ (n+k) * (β : ZMod (b ^ M))) ^ (n+k) * υ (n+k) ^ (n+k+1) = 1 := by
  intro f
  induction f with
  | zero =>
    intro n acc _ h
    rw [run] at h
    have : ((acc % b ^ M : ℕ) : ZMod (b ^ M)) = ((1 : ℕ) : ZMod (b ^ M)) := by rw [h]
    rw [ZMod.natCast_mod] at this
    simpa using this
  | succ f ih =>
    intro n acc hn h
    rw [run] at h
    set y := iv (b ^ (M - n)) (1 + b ^ (n+1) * β) 12 1 with hy
    rcases hc : Nat.beq ((1 + b ^ (n+1) * β) * y % b ^ (M - n)) 1 with _ | _
    · rw [hc, cond_false] at h
      exact absurd h (by norm_num)
    · rw [hc, cond_true] at h
      have h2 := ih _ _ (by omega) h
      have hc2 : (1 + b ^ (n+1) * β) * y ≡ 1 [MOD b ^ (M - n)] := by
        have := Nat.eq_of_beq_eq_true hc
        have h4 := Nat.mod_modEq ((1 + b ^ (n+1) * β) * y) (b ^ (M - n))
        rw [this] at h4
        exact h4.symm
      have ht := shift_eq b M n _ _ (by omega) hc2
      push_cast at ht
      have hu := hυ n (by omega)
      have hy1 : (b : ZMod (b ^ M)) ^ n * (y : ZMod (b ^ M)) = (b : ZMod (b ^ M)) ^ n * υ n := by
        linear_combination (υ n) * ht - (b : ZMod (b ^ M)) ^ n * (y : ZMod (b ^ M)) * hu
      have hyk : ∀ k : ℕ, (b : ZMod (b ^ M)) ^ n * (y : ZMod (b ^ M)) ^ k = (b : ZMod (b ^ M)) ^ n * υ n ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, pow_succ]
          linear_combination (y : ZMod (b ^ M)) * ihk + υ n ^ k * hy1
      have hv := shift_eq b M n _ _ (by omega) ((Nat.mod_modEq
        (pm (b ^ (M - n)) 10 (1 + b ^ n * β) n * pm (b ^ (M - n)) 10 y (n+1)) (b ^ (M - n))).trans
        ((pm_spec (b ^ (M-n)) 10 (1 + b ^ n * β) n).mul (pm_spec (b ^ (M-n)) 10 y (n+1))))
      rw [Finset.sum_range_succ', Nat.add_zero]
      refine Eq.trans ?_ h2
      have e1 : ∀ k, n + (k+1) = n+1+k := by intro k; omega
      rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.range f) => by rw [e1 k] :
        ∀ k ∈ Finset.range f, (b : ZMod (b ^ M)) ^ (n+(k+1)) * (1 + (b : ZMod (b ^ M)) ^ (n+(k+1)) * (β : ZMod (b ^ M))) ^ (n+(k+1)) * υ (n+(k+1)) ^ (n+(k+1)+1)
          = (b : ZMod (b ^ M)) ^ (n+1+k) * (1 + (b : ZMod (b ^ M)) ^ (n+1+k) * (β : ZMod (b ^ M))) ^ (n+1+k) * υ (n+1+k) ^ (n+1+k+1))]
      push_cast at hv ⊢
      linear_combination -hv - (1 + (b : ZMod (b ^ M)) ^ n * (β : ZMod (b ^ M))) ^ n * hyk (n+1)

/-! list to series -/
noncomputable def Lz (l : List ℤ) : PowerSeries ℤ := PowerSeries.mk fun i => l.getD i 0

lemma pe_eq (b : ℤ) : ∀ (l : List ℤ) (N : ℕ), l.length ≤ N →
    ∑ i ∈ Finset.range N, l.getD i 0 * b ^ i = pe b l := by
  intro l
  induction l with
  | nil => intro N _; simp [pe]
  | cons a l ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ', pe, ← ih N (by simpa using hN), Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ]; ring

def wn : List ℤ → ℕ
  | [] => 0
  | a :: l => a.natAbs * 8 ^ l.length + wn l

lemma wn_eq : ∀ (l : List ℤ) (N : ℕ), l.length ≤ N →
    ∑ i ∈ Finset.range N, |((l.getD i 0 : ℤ) : ℚ)| * (1/8) ^ i = (wn l : ℚ) * 8 / 8 ^ l.length := by
  intro l
  induction l with
  | nil => intro N _; simp [wn]
  | cons a l ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    have h := ih N (by simpa using hN)
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range N, |((((a :: l).getD (i+1) 0 : ℤ)) : ℚ)| * (1/8 : ℚ) ^ (i+1) =
        (1/8) * ∑ i ∈ Finset.range N, |((l.getD i 0 : ℤ) : ℚ)| * (1/8 : ℚ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ]; ring
    rw [e, h, wn]
    have ha : ((a.natAbs : ℕ) : ℚ) = |(a : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rw [ha, List.length_cons, pow_succ]
    simp only [List.getD_cons_zero, pow_zero, mul_one]
    field_simp
    ring

theorem E_coeff (M : ℕ) (l : List ℤ) (hl : l.length ≤ M) (hM : 0 < M)
    (hw : wn l * 8 ≤ 2 * 8 ^ l.length)
    (hrun : Nat.beq (run (8 ^ M) M (pe (8 ^ M) l % (8 ^ M) ^ M).toNat M 0 0) 1 = true) :
    ∀ j < M, coeff j (E M (Lz l)) = if j = 0 then 1 else 0 := by
  have hrun := Nat.eq_of_beq_eq_true hrun
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 8 ^ M := ⟨_, rfl⟩
  have hbz : (8 : ℤ) ^ M = (b : ℤ) := by rw [hb]; push_cast; rfl
  rw [hbz, ← hb] at hrun
  have hbpos : 0 < b := by rw [hb]; positivity
  set β : ℕ := (pe (b : ℤ) l % (b : ℤ) ^ M).toNat with hβ
  have hx : (b : ZMod (b ^ M)) ^ M = 0 := by
    have := ZMod.natCast_self (b ^ M)
    push_cast at this
    exact this
  have hβc : (β : ZMod (b ^ M)) = ((pe (b : ℤ) l : ℤ) : ZMod (b ^ M)) := by
    have h1 : ((β : ℕ) : ℤ) = pe (b : ℤ) l % ((b ^ M : ℕ) : ℤ) := by
      rw [hβ, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
      push_cast; rfl
    have h2 : (((β : ℕ) : ℤ) : ZMod (b ^ M)) = ((pe (b : ℤ) l : ℤ) : ZMod (b ^ M)) := by
      rw [h1, ZMod.intCast_mod]
    rw [← h2]; push_cast; rfl
  let φ := evh M (b : ZMod (b ^ M)) hx
  have hφX : φ X = (b : ZMod (b ^ M)) := evh_X M _ hx
  have hφL : φ (Lz l) = (β : ZMod (b ^ M)) := by
    have h1 : φ (Lz l) = ev M (b : ZMod (b ^ M)) (Lz l) := rfl
    rw [h1, ev_eq, hβc, ← pe_eq (b : ℤ) l M hl]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Lz]
  have hυ : ∀ k < M, (1 + (b : ZMod (b ^ M)) ^ (k+1) * (β : ZMod (b ^ M))) * φ (uz (Lz l) k) = 1 := by
    intro k _
    have := congrArg φ (uz_mul (Lz l) k)
    simpa only [map_mul, map_add, map_one, map_pow, hφX, hφL] using this
  have hr := run_spec b M β (fun k => φ (uz (Lz l) k)) hυ M 0 0 (by omega) hrun
  have hE : φ (E M (Lz l)) = 1 := by
    rw [← hr, E, map_sum]
    simp only [Nat.cast_zero, zero_add, map_mul, map_add, map_one, map_pow, hφX, hφL]
  have hnm : nm M (Lz l) ≤ 2 := by
    have h1 := wn_eq l M hl
    have h2 : nm M (Lz l) = (wn l : ℚ) * 8 / 8 ^ l.length := by
      rw [← h1]; simp only [nm, Lz, coeff_mk]
    rw [h2, div_le_iff₀ (by positivity)]
    exact_mod_cast hw
  have hEn := E_nm M M (Lz l) hnm
  let e : ℕ → ℤ := fun j => coeff j (E M (Lz l)) - if j = 0 then 1 else 0
  have hlt : ∀ i < M, |e i| < (b : ℤ) := by
    intro i hi
    have h1 := coeff_le M i hi _ _ hEn
    have h2 : |(coeff i (E M (Lz l)) : ℤ)| ≤ 2 * 8 ^ i := by exact_mod_cast h1
    have h3 : |e i| ≤ |(coeff i (E M (Lz l)) : ℤ)| + 1 := by
      refine (abs_sub _ _).trans ?_
      split_ifs <;> simp
    have h4 : (8 : ℤ) ^ (i+1) ≤ 8 ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : (1 : ℤ) ≤ 8 ^ i := one_le_pow₀ (by norm_num)
    rw [pow_succ, hbz] at h4
    linarith
  have hdvd : (b : ℤ) ^ M ∣ ∑ i ∈ Finset.range M, e i * (b : ℤ) ^ i := by
    have h1 : ((∑ i ∈ Finset.range M, e i * (b : ℤ) ^ i : ℤ) : ZMod (b ^ M)) = 0 := by
      have h2 : φ (E M (Lz l)) = ev M (b : ZMod (b ^ M)) (E M (Lz l)) := rfl
      rw [h2, ev_eq] at hE
      have h3 : φ 1 = ev M (b : ZMod (b ^ M)) 1 := rfl
      rw [map_one, ev_eq] at h3
      rw [h3] at hE
      push_cast
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hE
      rw [← hE]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e, coeff_one]
      push_cast
      ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    push_cast at this
    exact this
  intro j hj
  have := digits (b : ℤ) (by positivity) M e hlt hdvd j hj
  simpa [e, sub_eq_zero] using this

lemma map_E (M : ℕ) (A : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (E M A) = G M (PowerSeries.map (Int.castRingHom ℚ) A) := by
  unfold E G
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hu : PowerSeries.map (Int.castRingHom ℚ) (uz A n) = u (PowerSeries.map (Int.castRingHom ℚ) A) n := by
    unfold u
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    have := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (uz_mul A n)
    simp only [map_mul, map_add, map_one, map_pow, PowerSeries.map_X] at this
    rw [mul_comm]; exact this
  unfold tm
  simp only [map_mul, map_add, map_one, map_pow, PowerSeries.map_X, hu]

theorem final (M : ℕ) (l : List ℤ) (hl : l.length ≤ M + 1)
    (hw : wn l * 8 ≤ 2 * 8 ^ l.length)
    (hrun : Nat.beq (run (8 ^ (M+1)) (M+1) (pe (8 ^ (M+1)) l % (8 ^ (M+1)) ^ (M+1)).toNat (M+1) 0 0) 1 = true) :
    ∃ A, OMA.S_oeis_a354124.IsGF A ∧ ∀ i < M, coeff i A = ((l.getD i 0 : ℤ) : ℚ) := by
  have h := E_coeff (M+1) l hl (by omega) hw hrun
  obtain ⟨A, hA, hc⟩ := exists_sol (PowerSeries.map (Int.castRingHom ℚ) (Lz l)) M (by
    intro m hm
    rw [← G_coeff _ m (M+1) (by omega), ← map_E, coeff_map, h m (by omega)]
    unfold dl
    split_ifs <;> simp)
  refine ⟨A, hA, fun i hi => ?_⟩
  rw [hc i hi, coeff_map, Lz, coeff_mk]
  rfl
end OMA354

namespace OMA354
def L0 : List ℤ := [1, 3, 7, 17, 37, 77, 143, 218, 205, -260, -2120, -7359, -18850, -36275, -38243, 75763, 636582, 2518615, 7562260, 18326392, 33734309, 29439139, -106574279, -745021520, -2876904500, -8612026926, -20904359944, -38363726381, -31422406713, 137039078742, 925573761117, 3573198894533, 10746094635272, 26219603491803, 48232404652427, 38459468560216, -182550463766760, -1220188657021242, -4724031904261645, -14273917476827582]
def L1 : List ℤ := [-34991281076074084, -64568517278609996, -50838277172551568, 252535751678523480, 1682426251069154365, 6534367893198865982, 19824580229772301229, 48797439893433208872, 90352178208893594178, 70912199139504580925, -359613788725185940979, -2397591506510825552918, -9342839786919980388369, -28448985095435170118510, -70285514912700659469592, -130614212454700282882657, -102862782006654165342482, 523698323511378770275003, 3503387766466582717452038, 13698205936346761838984481, 41852111584405076226655415, 103754840543380622165240718, 193546162155520753632627101, 153630655571099519199088321, -776423755136131176297113365, -5220800041862696035393410613, -20483423104083997817376828562, -62781822009894210843780095305, -156147133330293903040573617705, -292417969363845608838200060259, -234653221053853894311690479085, 1168039293622068798514998128133, 7904316146416560005809249842392, 31119191683078701517287942027305, 95668922364801967381935347712684, 238680679989966753233291037941964, 448751851409842366447944704490880, 364785258646931358261478308467390, -1778573090011348496441555408755143, -12124100986114208538712610717999663]
def L2 : List ℤ := [-47897914068753048695122006290247659, -147679146700434989767113568389916689, -369541229487899319546312681274090662, -697565208486054229299206754006582312, -575195133368987838920436473284836096, 2735906844878400729366230768230618484, 18800453237508284975377877148802947779, 74531812909448075763798022525346069267, 230443380446947543003001833324977307205, 578317475892749075572411474544207950887, 1096043175460500529285985848285137594247, 917586819205904813319682089657390265836, -4245063374454780797994238486500026754214, -29424153504869235671299463086504259237824, -117054163639211464039025933154247425873995, -362908950227440616104591182164929651822127, -913327291967512813952178008698115839070496, -1737915048193603243673304280955189512301924, -1478033467880588869019901208112482913431125, 6635753188083266858687895476931638216222101, 46418379791490415472511448303431400774558094, 185304546944255085442069175844339555272086369, 576049375450636409128668356911486405222981239, 1453747399198429831961739785770555003782397514, 2777342733543317324238826289700485083762149251, 2400302250157975988228484479457100639447786517, -10439715143888920444363688641404239564537111994, -73734511744835258936626023033797230871782455603, -295382314958715313150897344493996569486260275368, -920662247638201603525932329689520939841805415912, -2329743240440300109856909005817536353889360524764, -4468708324731341411430435215467145683623695358933, -3925266600726224301188388904032851835320327850147, 16516752074843567952679740293707685033142910639880, 117835138131139736217094558389827827080876474343770, 473708526970854059618068736420873881769377888109750, 1480309145194095412057457862682874495108197411168799, 3755950811389576254925776076832961692139249836528396, 7233031189533356385847368301386917999650048996179207, 6457636513316328192576289299216918658694724661685809]
def L3 : List ℤ := [-26260467939083578525238967497393240175683456038180582, -189319275113498442810876482779565177183118456460397194, -763765077971380465215017319124090480755052751247460628, -2392833867642319446215319363197589160728206482273086887, -6087284688427480145261288392058063229490747019277483344, -11769071284342793866168958685259792115916232025492809288, -10679155317694036912415091625166108633542258446033884043, 41934628752805429241756035259418088940718635230814690373, 305614601053710020558428209502451647755658007653188562567, 1237297757477842828109906714455827327907664664267860042229, 3886217156691177932330497098725676629209522725312283087209, 9912144759935399027745036726806738517577018139555552632810, 19239551583432450941227633449901600313132336187920863949386, 17740955282741077586611917125306019060055113344344633845045, -67223861833532772614000028208832342754270746402977805055030, -495445404660092878147805550617765799013970406367380119192233, -2012974851058260509975076983274622516550219592243036169616916, -6338431343602031034307791722209829934355995464794340038004477, -16208374396342695148304004739237224781498225412413553855131313, -31583867659823013595340797827542853207087387449913424551030091, -29590958689092518232453272590023541729150598081683949146671468, 108136442912952200140309375750498156414445999309173193279334595, 806260184100480714448972643508892534943861964694482434328809939, 3287517364255463061949056600528127404694005168622050860843061341, 10377535320130569022998777435397337427768407857286327188293720539, 26604675243712980181794874283733613196615413179956364419380129437, 52044110991333324493234996441224861734279153302133063692921540890, 49531974171344853611021640097216031363644455019793782196032273027, -174486019064808688377882613291357758677091456543855099998159147654, -1316599340818170733409486670962987280774322628637026708253003950997, -5387722674164371325903237016222932320927905188507418787384677483778, -17049340242715769018975391066885697220141150731456751413191446991382, -43819509707845127816503899906658345256147477156137873903395576380585, -86051362535376444508206868835201897183199247427304417775749414884958, -83174374151366716374583456543446760637740506423638225930367411498197, 282326115599180553770582046113012650038762972557210597226859711686754, 2156719855779817001483575906958574589530132854455997282545266745939290, 8857539444981843464967754796924288896503544674128565459755116529633102, 28098698071055461021856942734117494112089789050937226725209190076919933, 72399141017493903077311306754788446876921035621225549054537217614681246]
def L4 : List ℤ := [142721297454348715554024389043489003471601778598349254009010858397341160, 140064446140268180790850514324072542587667100975515595136654389898028030, -457953926993354327999435598840691322750076782613417222262048748194193167, -3543038613598282162499706074886841957122856088115801526976850832189494025, -14604023082767611053603411412532701135138782684643114088424112942754930645, -46442105226328068246571399856158564264655810380417209584135646516207210427, -119960507640572283154663092917507800117037099100716041120581046936478989139, -237381641988218174210049344384002644019846943572855887053010604512904685116, -236471010985575839264712624485484309477541137576354922156821487025013158447, 744500603497211543870892020280983644328850900068067883952217285567785273201, 5835730312167085400311686413341153169616650014879385089249258061767488064594, 24142324942457063320166126987300783159187815134804982522358999810794495389383, 76962842796259294721038339392122867869749035990550208480992985027792886943438, 199287141365447620758477629973383553431010388434841738320778608143534657080546, 395849205036110901407260460142238641256362132352426189806397896267206429723102, 400159604687078518134707212318296448236311092310118348181839518239558568120966, -1212787198608457876610638654744433093509225679218866832700985009357672695968814, -9635167862945798078215085677668381802327517619722845719841503849476508860994041, -40007448295213435492984795637926890062041085665483804474242914950890621201227741, -127850526624489835051658298325357343712992644004362866416779788281488178648392418, -331868228858945095956814855475070431607951269153146652047570513067369517992373252, -661676902965159547063956064735895224528641579196071181003434829579015605589128315, -678580528909794362359362943914556827005597617354177340956441752771621924595416743, 1979219237794855397069583621896827795167717867553449286135290120404886305185208642, 15943593038720466579275138678119067831777255502629649521498823428208916195920561867, 66447145169773486081035192790302956612931821243009787356123895273717617281589919266, 212860606870043810048843596539156337354631587104529191075978147978696443997578913401, 553881875291797542147725738232212307557567387538234111327469180937809928999060828419, 1108448091100963676198568817459774774745412302316362316212742361841017890088960993541, 1152925857179775252651396530572666776357226431138663722719576246195681004456138952249, -3235300553580027966519375208542239128079719300477256606767435189139620653403274330721, -26436444531537785459098593696253024926455072045155058639253121339345307759544080052768, -110589275805862998435097505294230380804368602280395458880727595709335908951199854758324, -355130077386278357220535516841160640417462764821405231246691036362245724890328303587099, -926322459633098749434462495810314216398460871590097835033913429635312194737033446203172, -1860657478569419449295431367531686516923238523580247831818446718611477470831099939518601, -1962284546281523275482338897034501941189934060642481828457779553022171383500551867438102, 5296334840238022817771312781438588816963748534921120976527059347543624517623987298348457, 43918209094466297814975771470535779386593284919545125313149676653588844707720692548375133, 184410699334951712544217703259276279408628299451959464238558938088493730960060726449652472]
def L5 : List ℤ := [593628396845216168389129403704146984569883029957770051260438639451012864968650119711394390, 1552161356270399500258492540900690739543402271058001006654568956226954706290000672750432507, 3129214301521700352206059575232851357551942249386793282956738491659759888029865118408995691, 3345186067767863167771601538234926900163410152805579353833541515974274509834070219598981334, -8681821831797499857501339121898406860762219187113141481425233983232793636261803808908936549, -73089061554884458663877741249134943812682779389456224746005689692425193592574700896654229577, -308061534313963510391478776405252394702538728799898939239349217551253244382093443563875013630, -994075087340043544346857818216221420335842052482143990300103935518969457123430853900748919828, -2605456264069311929728679883050572009614701048004393765498695794131743991326026234799675598347, -5271869646663907863900840456408400879462473163755495357082490413197415677784917608017238655574, -5711108695304641854875071929069628649978135659732784863881526484006280543986738744136836250368, 14248217082618120093053617168983659012548669243675937861259161338279076070270890697727724037170, 121835421137886314501407744654378378824235574934786866095931455134449237497365447274838081518681, 515483422389225575472686711182066260331991113139132594020313929377491213027768394276497057868996, 1667435345534426737390712743267472378408076588872268138911682455843187984398994599237330228346819, 4380778091720742605226440245505518452127861765659216815672010287513381423336723128468105131562644, 8896166200341867159843712955359536709285940239556786437036486453656245786837060282731017524675787, 9763660553188937122621283839985467394705613545165549541766557868496292619688066013567094389680829, -23408212261479238465140617279024738828330746774837390210454592700291834718368608127042111160575500, -203404444211178776243449945525971505606025354076198314887672804443947350875113405232653229342012019, -863913858069388180295719661846844925700335975841522243553668428470980460279928629834590557184247559, -2801283590909752006978540772281350932924799266834528721869914775461225084825843844141103426481988507, -7377216413134026595768324779735824462261990589641462330189971619810859318407355338698870490316438461, -15034996703446670130332853045119043856939266036970290181788521594604423658370881596129416206637376498, -16712927400263965377807061431692802680700404968214401645724596408399077024130544812643582978181669792, 38492976531591926451079333446510812340842152651042430393325413031609152642830390535984905235992166304, 340071053368717514032890333453285847030651959256463431752057264828972554118156165080937961641876072388, 1449979051613587403829081527333455772097468488427850664364333345372961023026896420950991862531451179286, 4713035960143471202962183865768431819731974381519408365078115957026428553180014110263968198630040071463, 12441283719561474576417834421359759558940376840940056519557821517984132880576572913430307062237722252581, 25446246129109545948278913679900030901815262008935560314590655155186843646670235042960605474862453093384, 28641783723927975650407197977094397096865445229116256460003391543723067513426290502134775245314508934238, -63350602668156269119529094690186056859660780931086152589683359882081564850480657550419493439332808394140, -569327034448986623689507911068263823853633576651074057403025642555705774806865114303728754517960283585032, -2436966053751902415330044518767909199574424538455439205849934575657649255531799091534298644350828110977478, -7940378749330957529122740944130557639762482895345921872486241890490507409628625620620324943380283995329167, -21010224179230638832955254670356893669430903209618576940499523806738656752775477201299820721578579232945577, -43124650756576518348732746792971585337057810315683732374536249396325255339176612556071870948513717544749414, -49138209120248013614159434978997255646890387927078844699700631854061989628362795757865963908620028870764517, 104334758534010709963608291700691404867722515849403045451612848965515150178857663206349791389152896851185541]
def L6 : List ℤ := [954334954820079441523284096677771714182171874612317192662442745524352998868905039974661579285728287333116410, 4101078012000475701572081589244337683335175786603412809259830380995073698176694632661556662700364931950451001, 13395010426474209621377775314146361248561764831981627641344776115470355246115586071233189128957427166217199409, 35526612381862510484978691736300022930016659058334180147272432422666013476203318780904050913406806177367561800, 73176876388144013998571656692992460753390128363800432368983857739253082343811959878372318971319417224770189111, 84387446482681364772942283213453326656906198630592342751245854321466828743139482574137901760287723299339505423, -171937793025028493985785874006115004983747182353609770480701212257613396361332865353128488020243457420785389225, -1601598840688042551821922595289823099389186637582525819035034194016403023659457628022185902362862005698762788252, -6909947494684768647771049862684429737178755017903866854583563534416215328835535128700663192851269855143398648947, -22624232828018694772376846278283488398999784268037324212476188914032576424571667173933612854032961971980279329362, -60145386324375497323840361211938011533898215938349083195073648277827138202679485605304934593969172105687310050422, -124318705848165373359708400262562501799810105276515598895539027411562259633029860776029710746892329358422286502988, -145059511949548361724667188769191258369502094861564256033253092318464224132148257492912878186002560159659297342318, 283487849036508854566511657626393032245566834028725978846648149249687005398188463643205799424080783435857949763287, 2690854732221741387771771944135616771858307136972134941736134216713273126856173760854928898120834649944962587075601, 11656004141802862025572557071922073152165446029603819643029699869904778139635379483425071008599504009121183570348413, 38256383265617380622961814179389555927919115437629026359111954925582474261360335231024923304654760034137234141395755, 101940487209545717379400499466723642835914084449410914224273772267885265982099571396869094972304498828413096793971954, 211438479428615443165134664923157070134581682184029445413854824476900725446047668219354046678282915335585155604311882, 249573061366480313768847377754435232858063849858697811942062923735100856372557675550586129379904430229403341846638630, -467601904697180543086497006087469185713641982659916732158212512715847125623669190354639901422025528525402154859818483, -4525665587526724140728388239038953299233583603967201953671474807220872806814565581870326371150702691785163123095855151, -19683183341807065198568032418979937207067719800153714918238264532642558601863756913053050219651814127827805547289621898, -64759854933960808459051878067966574493873855101861724707027375509704984472595584186133932157894934227581766185984247485, -172965620535938862843420068706654286883899088269117932295309519546010756655331400128064095226465201165509337116403821771, -359989210895136581323011072892942215750099047796174696427342116923590224869603847737818122530850662528752751269371604723, -429742194157048465534317203413281640237963507994404633243411867215934809942551502880759910103123172142282585108545908200, 771535046430372530008998666817600300127040275169412896791609155079014095712031559408399706577986106074118037358009636604, 7619116729384654302351018855454107052627622520762000666175812592653523890692554846853515170232287237753469333214397151217, 33272566861171392399655776266841696422515843401641931912453886302821389317395812654253427834210731960852658467029918758146, 109737368743620660096660645791843245917973013967390703655049696601707986431639687671571130915841552903904916154774023073536, 293776150168401951484164492726123270496481490599459304843368240367783157542279385192404064557310686377689519472133297743551, 613518927374777440616159319433370024805152508316678354543043102889961523614173122807694521094930504538262042375980115659050, 740550824202977634881030830060309533067333593907120477368283819989366825192034204898581532977171535394740745978561012445621, -1273303664324011406930858814859975153918238241053521047531672007757724071206239410122653473351349760864679187602248194682055, -12839051698082723422347377068775020715102445156833847684909500014891604730709500824325305381763084570658298165437788950184865, -56298802708210477934125959809440890096046827320479888335930236906462245038196897559266420562506243601227447577553197629224068, -186134410357098730748267753355530546856428272806361600984478238067437724140604300313752395210332000720127348921664786171535456, -499452072284659427319881453398651252977115069700755007742349790704238783627477513079564456390360134207382772750989943528621872, -1046589792538544064483695616412653603786382462242791047808714278225134436748393555968883387630895844358058284565312087217877076]
def L7 : List ℤ := [-1277079683181979199978613486684924719155634174010528535989178013186652611851030771861347163333713791381295347478474788331087280, 2101671504617936959916092492258826331306337093758426282240301384649328939166538387199868868466935942848042563681063672970872837, 21654359948263563434354689791689903721737950825084418182020860555248082784814623683608897878765802999355416813382175689563102127, 95348133853583111957629131578820162568805852842259690350221297340333271385945889958777763441863670226137144988973218987511891261, 316009914003830690122536529662507477029203955887813671512670427544110592256574001271781468981618177813204817807133378177010430515, 849904721046762574268868050172159797584591484645587318798301416441726363100722029824240411746169455048198041670271241772879399865, 1786955852392591017950865865816063456684655814884913764898308255705960781279901841417789539174140164285827377908354129454209915462, 2203833248602197450320909834643667170959676192224197061236287138167314562302810068867164671743288148221030781500425048666448128116, -3469074450515091834504415510550574144294332600714113418039068993821309391310510966709973830627541104681512162665009580420030177270, -36552857933277827066594069357831397690114325955476755853935220180776468525542061183646027101551238506909997337992338444332170493281, -161623794111537754826359484689245035341633005118913390138453898105230280812719496795960261102809428967363974672096367533389259914063, -536978245309770118226569891843165276370193801980680302956463141005517495810797860387575013624951219029172095134206118996658050426479, -1447524617692618934729295045355595665947810126779912150581269316606467599862795061692888304347052908434702858045354098856579946726217, -3053657034428124231343621701227025614546087090475545208094792554229637866567322920878427623843046758383091054642362453283219000122255, -3805571956373176278335959786395478227391275711115025767190922564580070157869032208272103108415988272904606952127420549085631145514040, 5725814295332708899345912381095584217263475509501945272471731950137818326392484597693294154384402556261085713294368541983548130231028, 61750691701409195493982847683799451077231392254254561102702322950164569717241545688205029718740485374741918694199589213655206422527362, 274195143716213728477228751280253584832769346086343904563144482558257691794344341978122641631653454245554923114337375652116056625886572, 913221367785576633935624243659942090705820124056220059456656300602185845453423220984220278402273843449359792813910932122126356677918696, 2467416901356768692617019161737637440932091541579094716652105864478110459798607223876242448902065034900406623388185559465376400035970422, 5222488806383229975183597277389233606349474234059755847722021217163232365563122193153210272642423149788347524344507124419150042788266268, 6575455380592950954156913474587725927367828962361463369326821651026812275098303941282506118015672640044389697719212830430401646697179176, -9449172821665896143615067928594405636989479221058053095669564523810639994285433018543603604548759962435390505675900384639732425358202744, -104397240818285266435621568900578217312135472754726118383355119710158277495718127442977671026631669835653966109967455791884630788872257262, -465541254330674457661626280946610123773219392767987612932457096954576555803466219933157296135712984509448271887386923164420155364234283385, -1554324020801532086266596872833916317963703691538820343036786313814206646390393859996212253830223295442984957302584853861752732256019353191, -4209231549260728622843000813342744133909153405553090571338788466037019152188516531220488392602643218610779844039526447492600495723171525901, -8938581350069169156991206418234106054700842972094620200881473135887345002231665918456106719417462527814203746966902232727555120579044026198, -11367942250823216755577101736435161573328443534469585038116619298400654411334090349749736358205379611846676909785152329120175173865755490708, 15589780323067521835255663414345805673740336988354868308677234539939658530356545331269661017631194374355729853939401787463831896188692240802, 176622607925192259011665086580563054136498287108577486062282680921223172781654169119198980593643440180743100242601507797562008928723662291152, 791014246297537669494598914981479441971441438292734499555244775889536415572864292593129610888068916800248713133527663573329101246046199505860, 2647506738266918385685646555740027028358308779788041181796797835864949493169117237215472681132241257169573354878762997520254913331116675120215, 7186059545495778745248272783611511112702871129128605785573798035608661121404964381622442645007389196612967702919866689652760531875701882888629, 15310086877889884751675477294960363956750765184420646710047264484884275335809173105829521754626224143193653481322910059241726387788342917397517, 19664121358681877915680429945161974165166567455361919521661346636921618297957261404875809958199906733052641485635331813893788919195756929217658, -25711709157083379555202926077361973662157455391391058489676981784432619822521388055796530564765926332474136769727250260759375409771799152858363, -299018515528590769511123945604185595395073505454246701190560169598239353661981751343774439454574125502571348463906385506023393284223554944817547, -1345002200982077417149338075350863295516064668693016923639507490701959809912350111299591022424012536889332398695535199393004516698223749222012003, -4512815489511786249931699327148130092022994108776162145165635012859612829135798250740569891498666388330725888566020114977320092217045846053323603]
def L8 : List ℤ := [-12276981128921719645602952310366323957798473234144743102553541307360456800079844712669117899592079891918574437202182713516201248732664338824071811, -26241575825341730273233796784857925120629866894913335213602216487792714890598868955409335268604520981505985201816723747057543496056077809942628349, -34032309998845403490829906898725938160918614398069157033057978724029059026390407559360611809269707363375188314021456630128556461185192335513699128, 42385718929410042875464534384886759625453245601461173735858053307884634848949553152710010873550679461247804036599171956902316128257292799915099288, 506558715783125226927601447078332272706302673673557873368263903405774953426549720745881247339315502185684079252725224613923930396933464474239624235, 2288548167065776454012700365792174718805438985780879867519072026899705114109279568344155130655197666988119168150482362398101425264655440995539765234, 7697665034148541210458937419289545271578354813657483077973387507474089067566698191952056048011416182443337499357064652733120759438863502027588729924, 20988972823180349296311209161861308285828232425362461264936056519240863220146370289520025724487282899640238405812552269074774004700892972056260038807, 45008190428333062025924331714483585414988377601908158664438153232034028864534753434111232444009557511474076577357928903121460687186895829615576493223, 58927896812395557785400916282407177861694112449247617207260915029251467679953539385904966145296245410759494144134052512563663132662292965898432478714, -69832247631941774223484386085496407444240071455540705751881540931587506378835098478884817223185907578090460503889501844836006223815601639796472310413, -858672828914766542122249370639997598405068221773799397768396412412773137689899613224679006798917572373112059118971658268085721668299553845932141890037, -3896567497344613436674774125685404556534918296209871582622843001468471007380185512479403256909381931359039035037508153024724051023103313072200869683276, -13138875573129286158538926110324680446264832518137158832516739419284118898663044869692401585361706877453054695674108807332290466750336112152777998043746, -35906785526848273710417864018927532858318895027469025933749274547526423073369439055389696536102581046361490450415488895729008821894043482450628206454223, -77244870897069753115740255355999329772234200113367047769939389920312028963310290628731278409895835411994300956976568378962129092964343944322527307811371, -102082744358027607773371553292098929608012057013419868611972230653114612891023710408392775207924482296330261965313126686668517528723019921124846709020186, 114970716142894443486714111281915552497284165358181456524471386847068321266034254130758903250447176706255205063833139080859043026046034331497385304018153, 1456394308778445458423669429694301673720296311150511779071913343533582414409017219584448940376120506437681447389145459661942786386591479145592172647627455, 6638607088121060715246909784121087539574492971922062248874852155054349646210644085369853786921193590286634872315853044070804707048457521626397611313063273, 22440513972358199721984860213689455899280741047078220726586984539529675177021381729791750333888976601557038234103478783995595574336285772544668592913746909, 61466057019030954131203813056084450230471389337717966746166312429028843832036054318829569462435784875414795744444381327122502353193253651078594545037729639, 132651478434369953033269483840354279426596541964264077186064265857993381885481842370710544491317080670834651984535753754529566752577960888134483863970381478, 176919464435730885847755422614691098516363713826150654634972092264599106007642664364981078799695093763798626985652410404056568771210999746747207757999235820, -189128104662850225446090791504731059778970526146238926886956290108968953973290946778479892240386349771277529638550526347181993558592387755700778667582002215, -2471561381833012677462247829326211069370991278342548394774361166384555631653594817210711783517418754954051150901125314881105711194367607942389621024880707356, -11317034200878091493944861681552394846059358173109864230555695049868945074989250597022276544491993983566174727795923276107479603756002896504617000117539211109, -38350515704234987914666404138483029599235539106153018912611943833836265247664971481037894650554964184422047617168331645360827343715217292789595237647141324616, -105282491106369440686646854782280197557197790277092350268951309904298194125754470684484395220082614979456503672049735361692080568735319920665405848873800733157, -227933160779570052492172371552255257938352949085646204383958439532717125228954879891627159279719635225437567139656783060519908512924942735988950385821395309069, -306747801131185071596998446077327246837785724444651889222625468842582609173626693908946808330858434192672064849683396021388109561701654415298169740038685851006, 310813975492452798172350918150757806345523680112742711984661630391397813466912957667089401726704293327182707528111615022526440920328235177247932083239919781087, 4196560983536597263177604701877707816395873978235806805332537698423626038527327988613924978103286631112620853874239997652424021951642105789637829255843708377126, 19303593893124421703598522537714817081244241909485757745353064518973343720871181089548880520842763639223101232546534139196578849485328894585201723636344699950856, 65578656800072624906152843977544500615421921564587306177820672228124657101326703092950437720003701037036635988029082935696248896893221478466343937004870279023877, 180438037831556849242794021522249290880460227265276666372510033059920468557039410237609266449165961772317856825727809970807451669406561712113616546625695792377052, 391872894492615193432197724281516887045519115027680644851702836159147495855751836123405453995147378775412268978123587957871721855530911853065202655699627168237237, 532060680256657699323064037953513855807444825589584784265929521895529775672748177679974192431791319096642685638009471276463259435566434326556293322834039548044167, -510214523876231508781728764325555651032114043230064618941276841621662708812139690069564878576536644277158308856143406233806453710629653092439928362590473335862677, -7129097443250432459185573495949036862206707499214338422313511175234777012541876877342029583945593892621969821960872220618084896274619634037248796256991304350462623]
def L9 : List ℤ := [-32944522433112831384530330700271678314881894637210948467498491537761857485607929384158873917670413462826416499210109284583293005758110294173041556450266064908879486, -112200929430805437130542750746183858316239086229442309299052449764600556711058789307506008276671095251703112949187628751585085583387283056841356549733516377776842450, -309414736390508460840955561917711615012874540331363537837728025714621444909778971882586423967125500962933942660905719670718190436605031173764566001412876157823068763, -674085803803654312874446806000746782553886917217657877135236215487233498915150077342032286790230517421865354417234042447450381362224393121227711726829856648005816942, -923222984747911360088776821053943882822743275752520012812576519350402399992114945021446094741534939640761015729608518910428296901504703534074859155583759598686339773, 836446283622471606592667348757430905829141846223717755826662253999314841957271973253379831885022862329347521346147049803607252887113223585844320469091907700022060148, 12116695146151224668011469537301175455428838585077467294498978818264591605776891936496011583029659937828108673062787924209888512561109095707899111609784784155038219183, 56254590776809557876577722224568919512741619734086994725611182132576464469449623915899330891014902090514724416910534615347757458288506121546233736452909325717096065260, 192071681075032824294046007478491519740781412914896586560274178774945776577802165112728893211441575389809537894560525374967122702812525803929670251464696152113081740368, 530866403826632943783351586470069770772434237341272373106094222744453284341307409840801993492891666654432921444936763199468509680009493714739505520233709359516043124513, 1160133364737651067345820874628471912599828155326560739711114498927458612084237740773160891667909031844069544391186874480360713285527517703952056438121769797252483350010, 1602544800668698908076193370712885894102024316070180747071030260225713683076858186814892734660221363554254395164796873218076207708153092579018442815718624641515900853908, -1369219037455449513397731256326826609631163373608204805691076032440605609243031761925462459732039066736973127953096453704990751070762298580371235198432334856703689885044, -20603106516338481420045379266724483349260078617685710151084234845662701832662550311881019340327596860772601414992974987352101305965394980691853534933115921154719733388345, -96106594362998677282570898060520885278713789185606443190474645708105662034830498373869392132719186255409350103910794846083008987186568542211958851019643791685937382313318, -328968282440143406040971829576312356145990278639755848269570872760364480113939807085269811955937048218342653287846345914564031780366297551655115488702781899228416174351678, -911279868032288127138811553307124921341759241920952706165836425744710536797707331679839381190948120339543245151707278102286069643227393036075384612704829192797150257412401, -1997627500304581465210055053217953878740234405169147603036977629225682661434744776832696771497328297303768865993650305336412653428274637046781512283858435345086779515040579, -2782689511456461450997654720870065056122141980856663315802278677448529322707165853563124113363252434367102522090511028906617530017651034240402893631458267488274739662864722, 2237504177255457653829518989798133698970428593753885511990039614877347781276849889559660866687078764115048715270141962430637539651716124311783892683950975384163349423071871, 35048618319870091644336228069607605409760303617852175772389251835527720025082197277881526776125147362407223578065460001220232183112825978605855023089841654678273680646037270, 164270708901096385328535742607055384798712180383130190161279502575560769477447256774763108764555221716972364856304758156346436727426041507317673508626952386535624760654128766, 563715387064787072233587134039872396022165376969704171394081263159800674793424008772474749202346194055582287373300532436844880186550231553755550006410705361665122868720805861, 1565063761336562116940750408087594653221549567771341791582201425834463336553775626064747664000403356034579473825606641918847978164603864797886778842198332009421841040899843073, 3441331658324781466955439160694017842647631581002680038158258758910656640867396389069390931158303476683097525380934902307936552280100434596421860538029938268509958770712121470, 4833521290775359797195358860704938914242641923787524833844507067782206517357760350968405331310071518467361539475424876598568548535397281486326758916902996384684639567493509416, -3649259748223795887112999818849804690178037242079128453253842895986705384599093253366633758745095821768247985990590483845464691520356533799509530314987017693994454247087316367, -59647190353333899348508390521854883313610794834175047508026862230217461089654662519463709470146442259346996444417552774789620361125904224861638202695854272284066763020286117779, -280912153817176191466745522760273953824094013352247862798046046780831964025650177853184400503151739042435665808915111965324349861221737125790373387820828315243162755601640225364, -966435237428570005668890218402062563120760321713497614780900535674267082973507325887344265248125221716673900278613200369160367076691436389355150153529455173167294723288984289499, -2689167939280108163002624757700428556585535816125059934570322446959284638332386660313234938073099698165652556888934905801837063281579806374858289339478386935076643082159055948294, -5931110583368536677931953145465782406366399464074490737398462465257048963196697102607327835303908239467380690314962197235689233601321093538069194832397548271418127631640394190341, -8398477308817419044098218836316998532497123015507565047280143533699663698367507387757398637542358436949997494907158912156877953211664681714561525070436807985482480181043989218955, 5938467203785352443984460681302368396370488175020708374579154888122061312327040735561113176531808217038668237799765021090386958963061710487699992945161513188517396919332850314691, 101550396961442650263959010383047399633560231167074142108625006294556979735598562033715104159725461208131056345092375466237659200381313332805250262260256916581196281235819246499588, 480592011190439336924325105378819451025851082543907121415359245335001538171758387059078576575723847406232910387427931271345449918795227287786944693930447701962414949839270761654565, 1657619685838659632387821642448418998523897402533165681071602036687389582524191513408827382777844734362888836332023974524553720790142477033355099563560310221432416595803527436843945, 4622764619538637151529987441657730125590785457988025776906064289866700007621746416258344033846947623604571681010341041098313322774124631731992616693714579169105043845634391419710697, 10226698511160723858836278162956996374548337325042857531098319147834621941302367396680769276210731685888210750147182455961330458632094320774598029633544144185492660241287853260153054, 14597201290396695506690908750224030510303443704512439990551123284996900292099160362464633570803248621115177125000845212407735829294496612675711427133428391956904703642163304222133483]
def L10 : List ℤ := [-9639009836191212664442131913627732036380297859257046925906870777152232343473010464637427374000182968151272751861403168724055453872736184858430797338423442731503316384856081695553587, -172956880960164210674165082413409803514540383686663324716569525328550818380092328676783930993978214836333979173787775718542240942610013794207915430531522459957813942651940125789488621, -822565998855439986594726347775750091311148049300844662568015635524604578937572436444098709831538291346594520244267572592730497166303162834189277168877876041800907305955375531749251482, -2844388920621891632243742121136069921147684826531555582301308460274233340541110263239679873330919565043254783890855488499737430559135824311482749055134834292042704040731702630720870469, -7950168661894998649587959554416538419453233453310420316557292292866800649619885047381994726762838097684234502446333014853974309698233095768441567720184432761546129823639053037681839889, -17640776380443444948016957396791120945840500416708941727304478512522382006448619157466128223967038567339662508677588645127421928082719867699281315973253909703904639020615792992727288094, -25378456632977515420265156266668857802273150209398739476328411515602452348418794938139436824729733926572371431599775615513509117377513659121549112723086884867657458213142879350874876174, 15599665186522506907265798609211691951186326977797263997867864298105447903775214845651976330836492112905752322649659726083599228963497610047584226508607784230602144433017223197286223837, 294680265325092091167522445688940475381210199460043081609397882426533443116825909157982168634628587853415876550344517888353098025541225264922527883863097525521685174400385384178318724764, 1408465115700100238233098125699175619985395816489086089334937353740994088418449558446662482480289648757250096322134348423331671918509179742842972206191423932486642303753918752159241817488, 4882902487043077082757461793895854883832142984783759367514149999550671042431982632013605155715827374475003957026645223193146626035940023022678505571002668739992789725252142421449662728332, 13678381842366665853930170170546554916401348382931479750111042929226580291225460156876600559496983973184766493297692565521157037798153114505979602121951586166251874136476531386369273924940, 30442196868959782490558283524373493061733058572317285512834423843329040144540067806067549945884012339760048473600103018518186138201758500870712222111679233546344828863126266664895880894056, 44134899873323989129041837808345130569050104634679656576618239932823659813862820652999611567823707211671526059268358467122753162285265195757218719549289319082054794831511367701819623412338, -25161100894205914063505369305663364969283167616873128014567838032052134657665816087856651489886701486460231156518647710024059769558103299051535432771685389832317452796061748471324885483243, -502243108873871018908816692109899907244722141274321969705376313561045586392690185256493619412529262472002965609825615293843556623503199580775717901052752555869563539778204791776350527798371, -2412658578959558877225459910617317436835723991078847262445199049379563045721057378950240855257527462568245750621128125218321864066360667906465941928983786779363316871449052539855418439515719, -8385819552069643020640661408074445327868299892397263955457446021301724765256506682211367825496839421598007353192019905651934932483540979709235132571100958518600320727160520510859501432557618, -23543465346389258823341777906093313089009468306107272076005893865716098952082987965743455398357649367369922396896670239951486922186049196329027941295193280170318437523712861920911357507502253, -52553776521519029088785238395498754749624912355054559473611747471277096608864520926659449075718693518137547281540923874654492063984052013705670009426055640328209348030286861283956252573637217, -76774230051709123710759561925940771096019880566638045237589755949706387218735898028831322433073170131170320401956660673065439433156904064123003869250023251649028607596017790294760352749122962, 40424480663567715881535753219629186683658211933035324341639283832356151119764346303702686110660234297894041345406694425559911666582592879477937931162347980375326007468184233532618908511223697, 856287686651182637512842955154478420148624601010110856234321002463083051889435712096285851552351806802702859618939299489164142971464083546359480305835356033715174161936693625607100023435720289, 4134411483146497734539927322455220720560934456482505370396773959032553655235597925707383077969327744317308372895501417354643225161744562110125996208771849185523353523598980527871244632052396366, 14407382564797574832458928128223917479044907449437731056475799135754914679129639508599804377986573227745863563045091638014929194397781613145310974299988376166363641059543998673291295935242119778, 40539381824849450832286160716683672836259154820278033648688256907162127603824371824369177132138710617776587150143438541792084187997258877720058483153264954558216138558323667016030862266869754560, 90760196821544204541952010437102755449690222670830954839572690709789091622196911384771792870356519303961653142122386713327541725203411061434465174295612044740382674632650760130165013972241356709, 133585866851571088037153946715183550646384279473072314156443410449416737310075013004519362282362575198361549256333254070222756129509127121793542332400921648784441315777218551115612629697461631083, -64651666294492060041938087411357683974533026790099634555474382435873147949209235634239703201558067857721941628964343727109424817892571539710793640369590985665356737742167945750778238592935558452, -1460365383213143694547054501691614181814408971811821940733842840098595346054833317484742553557198069796847390775477796628517807604254425805140619445488053103621609581875346097159761513330926682611, -7087507247868909052444529159919631665141138358771932673265747111016524210871709487237641812227647332742455757217598100362619189246345996270153332440547694044486015218019681773828587877114900783405, -24762290198638885873806421492112073303762254701684731463379176760480634409626053832700293985180386922748418554791686135667617048267319761499431636172989903568632338863854385018173343028829484259436, -69831122471298926352328268793019544864772986267266757343444031735223680388780929077111600494254404608793071376748443779647907163904140947857500854853348755308178725581425013920396018156858936205680, -156799511544589459333689517503273236112716744288209746713326902975303224515421963415767215028918470826818525053837599293819564079033822064250996603600515049172218904702066746588525254879196585298704, -232494597121244323177764160959324590852589459105050984925994827839765485042298709510252306140970398128459096605019452945978243458664297066538441067324047920763340567397428205254195914800708454929302, 102846855808039323286043867651683981422344378684227673705383944002948639218526525157360953057888767549208179172960389274832804218705497717427992413570461987181774170908598312837047481164548012610391, 2491340505599878928656777977566953979612372688860918976280148407130418037752264505913873342321482999659964486898226374084797472199116395960027498937345273264655955748108891717652849722645042615985051, 12154288449609489851388021433699225594687746201019940762916496016946034819521407843529392840152171976768431289767184864082562251181862289604970964519558653304955662266403623046278873113326766542219044, 42575228995555927836762681832561634423469812000719678403997641473031853646929840806704696430827883582492938533396989856949564274407823564736099314340052205616657509899352373898066271741442442275842216, 120331815473653393609732297006846159671325374351395130487481818692076213033047807523959566905107625258569164842225599642764170528060525885251284347596165669484657315596435104492022269533049774604251296]
def L11 : List ℤ := [270985629533976130643362885652086667474765211601608935163029408082699109648989276132545539134318004082065919170823181581878917277283302334618394255989954840790398642680336063784861305225862841548762171, 404732754685382301919941120172849439345618873794288383198234213877532011584111357026519333295931150290950368206425829717033895277977556438308023628709718938728786312178928038099948203896787805574002003, -162572572046653667570039536572133814132563352769421459825044102177333400837852606291492754821146391855137893998653273031496991042969381496481305429202629821835017430575229797923993289463283983078747285, -4251363473637376288029407460796170062622350001822832847805066083901977758163780051694829512305219614004521209237992714006537801489430127928661386104095956890114147003705929451432656769056590628218323481, -20850489364549739861735140407462340820926994456471746574179553215868772128892481599709701613727209416250055521123989458516171002893797977272649606235416308161911277297889105196625746401188312612485666967, -73228177399004449075606334653040360530247687336473631436441230950138835437117034875188673613229028467585128891586667768343889875975885430890073107668452929631497796343086622651904506178791060704942447689, -207427391816731377236841259808469327599752006454365519229353031039054098157941778613114800420669239799136317421634676874810261651923529404523488556495814235570973766691336472858252999403602607252292603153, -468484106156931930119692328198000125584192833764379012884683942590078499171683914052269775487421468337317022708718545620644040849941561882159442248813488029293522335104147541049015805444348922412889077461, -704730432512040826230910733453283874480577477611317984489512151403706207021776893054724992568570934763374469947313605092372209058545612051475316231762348166183292285359593560639458224272966984817074457359, 255034117327424816112839162927683396720761031051109582469999096495250103459711923719831337638739301841875303133772854440687537796368754711515818600669701187348922953846959512663156369027860657162772035866, 7256731693619967690851120308376023029171125574205967435086532885117432388204949845103062204806250780905185713148448955777304831416184966593119350633133045304918572794578829314182459218126340711180178132700, 35780663771503587069159769495012616230472988209963120184743949146290371095529784647480379531689426232775881628940965743324887098309730413326348521341239404448337929281178061734110966970909334305785206493851, 125993849036078313890555480375533973393573997890729918680320347465828982149101251205744750861814081511162746240798016561006287141638186259299733409634461288416891281387981453736721080674471512374361071082178, 357685086234820917460960289875599747120380047107543537555329859457401333778285726039566702219410613412643430463313727990792553408445211849191042043435599707539829660791228537192268461621759581182481447149624, 810187472437258787247701213587708459287378480362474810114805500979490728051579488690675728512247525608748672496252987009422453147112559756483213567703000957151298139824978954573506174548884918350433386909481, 1227363320282695952790386560086153616266875255487486615195667579861443192613231028912586225867734453553457357816232357212382514206129770774786766439701389939928781041477919306817271886343804457072322896877598, -396392430812964791286077195786378053603245973775742898377560095412800453463961252530544397302426515726679420995733015372725984385748175449225699043124901828821982201248180400820758610568412321798155366103572, -12389845347053454289554719253495981089898437259471103892850252062206414250722926739156912351376751406605402212272737951823538524532528853215052891885800434115378542616134673848198644192240558344504623472232922, -61421572780306232475321411720622989706410406357649541409303250327768690004792031277989784633108244093016784327595332327103680108921249252140983728827829470318825428509125876479073752567880227261976170623843851, -216852993522565434544067721140648156079220421384198240406281872109688309364409226513026973723454835832723135378597559741509772287992523478413092188760520696746333069767757546760919469703144203979497317330338202, -616992349455124097788541580210860582850285982288106995658771517326741225829750345438685927467266669184893738739984596339289278388451381577445758319611593239266791253890399194819426217038962931731720957276126277, -1401565813500865894172038302370822767399366533371364472950874118118588832199315044091033151807654718140792198620130591630299630641226069711250743037923144678303051520637953977698024232128012675798633898345025253, -2138036641468160795301393823864296593897641821293221948160550372945224134710995474815084319026065404520676258083923693076881759909812539717173800481301692262668399115729444798066373927284510084344771114071681583, 609064951758429757197770309601032101120262805602980288057254230951932798042901842648185206547612763646335618061352369821785364404907192222569651674474913361340297968615099602916803551730630495522356121218808310, 21159100691242142754198431815764847237261918539555883754053199256738538739366731847588373937716689686576357657790832491875376038940415890629974832052813701940113360487707168701157404826492945333106795850985223117, 105470029119769347560883103592032962876537644068791860126252926160961573224820643492437467714410478293873671787454403642203453199948664404568954428412171664393619803395591335840737863952722247260624469773298903393, 373354813110588810585023759295304434379380608695258702579129475940140599839467480537715763321022020308491429618981300033444249167679816218139989794266167055035250314702887481261690072076126172263050524164872160417, 1064629016802816670994119374115155677563895542183930677070166806402007889532663589791864416913656721201151313820481017369019216965611398153523754425619232037673083178245829276377305426956522954859934687362726668126, 2425349029411683656318056368869644354532173927857361335226817868380769444026191870089709868795542350597669273300552572018365710997594850190544242893896059075259746746715801054063550521748072723333941541162194390956, 3725166300360556112245779280742676867403553143863134662510817180525654078001885367846068669278307598396419536607844003503475320152757000962397269169183774734471436609018876861887113465071960186078505929195657373573, -922302969775905050644396990974882005797927669990176844529557301591197471458662132547389908513935297818505087196590897876970766467506987839132184540706517426074284331696124665885851776729621168673509594677410180419, -36143459783860255195448384887439335229339817322160197870563379912942494577772933872473753581986345602159475866656741656398625629526988367332540000938700903629824911643518634056115721089744865071131095468663090179072, -181162453398910496881061546192306365489628609635807567509794964167964496074099174245517835545943538354254761860481393367083640480165448912337973657326312225860695554149056612223309330441593099673419411652782185964259, -643004252769594057525860772066098981022771014744658401728822038675239873474997483155831759749455174666175381670206202767690975918001684057566176630656615164221783816005719396699975538609609274423358029923181097994061, -1837604107770060374642875952401253859129875025634053351223592920245427661762643779747241408576788029093619474406994664199540471821110108396609506737764275609586914891646528150990527245133002922628143068169072102391527, -4198203141936573047653027501166398471346444681127245309539692079739460153335964576296503184977310044940213096066297553922708622545877324566925086304067122020473484535578989661647064903645412971051839194781485335253670, -6491745748885215393637729164150155508345194857533015592097054652116252105732846934334058007330084907417776400198391654775064180160447641149696856325675951506115482996437623802937060988217656855157285222092726857319960, 1370303332601211829993550026882395892421507243476583477354641394540773234478647461369460624459741758304364612600480842276327903320420137790572079469918078588223135023699787260724997078798424905183211854812918057195664, 61753035100052831573964612394761911412678629991491668325396240441505712900384990461977076593233444659632555440755033811367327975710101291354932607779705774806965495933028765811941284876146610138493782387929185076332736, 311267596997291992381929674805320182616209109630880957700638396408199734695797660697454252606011004071597609984006561119926188986473807355379270172690037675531746917405255179855366501697937764021337050037948596838519208]
def L12 : List ℤ := [1107738867664693466563686472841806458841540474330260295088258654973224767772533985797271854635194968536627440163559444115618770724885660006776518278836965790494779389962592908822774049003325617832200590417795826991254625, 3172754712260439985283089471612720968225211283506502583841997593338355899410764235879339004741124557970796486539714578174958168561821429077427641003289861082097238779825795966283987619498730460015184952456754779996744880, 7269038565565529872416320767906067289152448011849226574063579012369338121302437812720754042604128192391822870057541325363409220987712994322115301288082614976695011372066884082215278455851416768984675382448405304609583512, 11315131585997574908781301013294207388653731683648166171451338590528763988954220113895513309708339237897967207076263277104910430734481171224861249318044018897426724257994083216370446357123559279405887491587339609950263798, -1983956064025685163437187129636508411264475080671589613022918748064838392311448302639394226439152960757103134227721652524428884400221548940727378113389598833800759510453548088895096653783497400655785212953447784380777251, -105530499180851786540187103111741686785243774145579533556789621061183578140489995738225767192881629341023509898307952209588947880418317947518206440846190454671192115578452359577447421094355412587214767565883455860964527928, -534960856605423994980338546259082612874509353966575817651597048257036523246716451706930356896107878506141256333748343435713254296848574632998678710852814326728956678928993084583995825595199728076512081417550446916078336101, -1908922451676361461602086673412217248387864517651626547863509338018375056891840696677451314775235754914899693376149193591321848207198993334823355313765596094628900284620932088074780850735505733548308831973180145319426280870, -5479587595357099277410244448785136241916869121179162795725157663983278073016079617416943801239030562798453272251455410056592320104031945347949932891105606605466096708511935749266665450333363806342631566959701566556242062978, -12589569162522648905731518878342492555471417579051672762035886021339790370000032448228586806891710834754026860526280156731740810623187834622513589078841404526506181914224273616494500570625714961214644377657840163540578341079, -19725911836009305649906404579314590040497202552398355236401012971533638248487484785906038607179273257976042405488589345088645036845974814197432771917124267660879948080149057742750853733033581773644333795164355884188398258999, 2767951957857470487417346154274358480432174205013862805900598194407424275305778809292208229999433516198548289487613537200010606207267143672096688428458924659011931131884297843742088236058307582947007238982835787088367530463, 180378162447145414107526646840249594750144403162597297243448208398480039379588262346790046149652568034311494032384198934310422712797878409637801194049725926796921558078599769499796898375764859201683789956024167159134754093567, 919662390812549348462646336224348721526302713687576409785995671257071197837544174691468155486249747417788418130875913531613706382870513472956936255602697182782090364738657758564523552252453625866397578537000534779185423367620, 3290505184492728870304392831616200939214748508202862217981028956486074323368271570278027386140043355706311471775765726869303911927274217950820181878331655100200709882108238372683125676761895327022636927847311967307388419137314, 9466342106583856811708829698469248660128859719805018298272820255781997594835598339883609076454224254897240142311574163814200950746755817540141731544792692006594935550383428645451145838105420627642787056607010267828451384843889, 21810285835499299347163749834290485130396480298524618666128511638958301031303458992943621840205677753026652934278287965056866239604611660917318244426488405950636827092365632099740890943392377360486103395273676895380975518298920, 34394672614424791471242648613137264435064828510312134247098856374186336355359805352282328868955797040540249147948200821033789902865712066756642845880846459547425642214309586866537473192101958790866575050276602113859081493141806, -3646279098744513537914601660667654630631307621273592058570309590047698822958144908678096869071270351425534425298411405071046710910425420514718944772644931023597011206152874964956331287309743778709779836280298041199735307171249, -308369577163784045972876728380371390941259469409772675141899174299387672778947356363664434146362776091689195121873244184317602863966131428815413607683997372211998558756681534102834452602389368789600731611963327750245034652162082, -1581427528525190038162926193169911767298642809694485799828691690606608534088139172339316348885394751969648007587245042481190446768236426795369841583757664645760985917498257908240291883401927330000317199877255092822083939771957501, -5673571055257091760464533800996904329804668276112569013277784918212660366934807854544076145357211039160171875609195207496527612048053573646535785098877901239450845430026807954036256473246240579130619394248887171076160219582804820, -16358208565119981767511645219354420172027827342840329131869639180556523467903266618133127916513094003763120304649908759811164962282166887765315393196159859530332025097478299411563995661606562619118302576764256278304104096323442941, -37794171195250273444966078189986862210781985554770216958968580934694371452872982887795247266848447129739827527043230530825361071940295965044177770235023600386020568912897947911958882818096683058448617047945165388318065900616521330, -59981767159005276889677670324269861519115993176180238505272630125336817699303018697020927303816954129036048985975171358088778788824129687375497659121027020932763451384669395043487315470488486933069724579250680028971745623176562274, 4342147809840421436308658649445126534883137077731124908084209342141177722300001486819233285306295920010405699908428137350724910360816182906119462826448142265776105907833669854847004339483003742423538619201556859964100981662715783, 527273738638314314022623582126741325829831187481429117505720924229971371847670590444797194811224132071778850090227731733350598315516773130809792596336645026653491415438043378564644539055004127942843576978768115978390580633509032604, 2720075021899592552577191402847882995828807431257555061652851317202646311751909652121578922613617702007590338673394105247966858671132553422680900708784652050188559433600201591869288750093812342714946794747034959474858830082354963691, 9785125982532374830219505388825782850386901191480107990501447093403577544715996494802172500801385381862544489032978551187055900152376503107238223906060930619176798914387270320195934558294025183984818226612536868515806223157288599368, 28275151713172714347182682674199369161818929941067589256726286856940707623706878289906703796350842859167475397817483680922356318252092738945679558756498564982272947798904977949300197986784328247154695879284152899439992208890898677633, 65508523743066969656010031793147944628536830801116184940592074749201644945673511436201761851691395088860546487687999798141258104131931482401158668042940364980291722436621108745350115481425000666001495385612022082144853059559615122010, 104620986542450728021176524906824396298061152136945959210745944513089280576064110317445702934418196870684548048201986610620279450993933185404136861114563602096397786567753955493893480053064199172817632004567370002791611554999777447977, -4125611798576089399669874303009210254398029512823768936159197291844936531858708931248231032413899497278563742124500055107883070392155056422901386973761996715883172714144164366851375246786388353562643064734486991805147130524638309337, -901723469902256064004990460803388023983361968322844552657021524943659347085119611860391479153536993697564298151191202378350514629624707618387765230109232802268704411039759653910528061541804234563277616422520228207718143087613603973885, -4679717203562885714924862330811579242057899256948647973995491944397270104402122969486023199459729620339757446019637797180882742255943149304968626287152088526462341817620754904505813398313230194196698343250132354467396518721541853851686, -16880638709460931571180778726819555801765961393029748512373110769813170178760870067589292546306127678831459819384704815267926085562573900317685459221895821948086049974003386243667602906118969662030995527523580635027428479622168021878372, -48886211618802909993654376322267308523342882570348042693718789148404532901573630222015553587410057822225422613357672217539792209801749782104957289347743276207760237787279797402361125383852278473051844223927781624012726620388741561318553, -113573497605324866004698515288172949787823852164647834438736408909124881431766874940617255941655648467870928558231066246001673095582862446581509771316536744716679943804130170201711532330694350957707980501036307485161479047341309627842089, -182510330363857860443896520970050307666161321887658264523850576915913459055100150767915095508284087406759450692982515348275684775682930670797697054910635657250309106539224100586693057085751633609892992182786140907952014649082591056319186, 1299587100767865143110686321556329668738477621629134155246353086241970966171509980902761743645813988431301575966915048278487611677400173718585645273391332349088884626440486229459725873154088602348081857027375267214663002123439840880615]
def L13 : List ℤ := [1542335652141301291925954230133350174114366081662824900381539918408784886948762788794571524610143539672360298603418985111518999451649812527909628163940287854703937181475041802828045722137934271942935082930965241720837584128885619445460621, 8053080346586515506286095440886783673056641809736984418206901025361378683246366867159031953390205442114457392368953078983219741961758001404818738681580745798087851133196556483334706598135285208825894472679967395988741708604840565515296018, 29128661130739388474570363062189384829246594918211542058424959909779970232843153887378675059432804253115806389614913669263248639701937744823129978838651398790406535749694847941389849008572318704795916670614069095269790188820266043355743418, 84542829320197952772277760617262106113697151556900959239132300401717854240667169967856833452584545821375972350649036876485518497109934912995516839743435167507148248488504698456120895786941933390212157338306513509918932188804847828834858493, 196951462512953590050958414582790359906613245783206106971940969243400847801891880690211563152468571053177830685850075327069853033649218032195872503939526821894293480780819140890961814741797724211641272174806856691669378787937036485067610069, 318436538050193047977102511600436950321431523123645019635366640837807727040173855242182058310215246112370983478450823913661247896646832558720295595882707025163212042136409818243542430605102762987017412592505952091190598749785294828104650733, 7823472514585844174036901168448796605334857584960136680492930499241005880512064141975984279095368586486334209564632927085191151677578588502484335084826532469017246935260138066227315635248766029150547299350109060906402540154828974696934928]
def LL : List ℤ := L0 ++ (L1 ++ (L2 ++ (L3 ++ (L4 ++ (L5 ++ (L6 ++ (L7 ++ (L8 ++ (L9 ++ (L10 ++ (L11 ++ (L12 ++ (L13)))))))))))))

set_option maxRecDepth 100000 in
theorem chk_len : LL.length = 527 := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_w : Nat.ble (wn LL * 8) (2 * 8 ^ LL.length) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_neg : decide (0 < LL.getD 526 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk : Nat.beq (run (8 ^ (527+1)) (527+1) (pe (8 ^ (527+1)) LL % (8 ^ (527+1)) ^ (527+1)).toNat (527+1) 0 0) 1 = true := by decide +kernel
end OMA354

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354124.main) := by
  intro h
  obtain ⟨A, hA, hc⟩ := OMA354.final 527 OMA354.LL (by rw [OMA354.chk_len]; norm_num)
    (Nat.le_of_ble_eq_true OMA354.chk_w) OMA354.chk
  have h1 := h A hA 75 (by norm_num) 1 (by norm_num) (by norm_num)
  have h2 := hc 526 (by norm_num)
  have h3 : (0 : ℤ) < OMA354.LL.getD 526 0 := of_decide_eq_true OMA354.chk_neg
  have h4 : ((-1 : ℚ)) ^ 75 = -1 := by norm_num
  have h5 : 7 * 75 + 1 = 526 := by norm_num
  rw [h5, h2, h4] at h1
  have h6 : (0 : ℚ) < ((OMA354.LL.getD 526 0 : ℤ) : ℚ) := by exact_mod_cast h3
  linarith
