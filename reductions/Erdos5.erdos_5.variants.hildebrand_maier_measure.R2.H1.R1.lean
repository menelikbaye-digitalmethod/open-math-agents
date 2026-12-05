import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2
import Mathlib

/-!
# The analytic inputs to the one-gap Maier matrix

Hildebrand and Maier, *Gaps between prime numbers*, Proc. Amer. Math. Soc.
104 (1988), pp. 3–8. The dyadic prime supply in good primorial moduli
(Lemmas 1–2) and the density estimates for individual reduced offsets
(Lemma 4) suffice for the matrix in R2.H1.

For the first input use an integer `D > 1` above the threshold of Lemma 1
and put `R = q^(D-1)`. The Chebyshev bounds give `log q ≍ z`, and
`log (R*q) / log R = D/(D-1)`. The dyadic count tends uniformly to infinity,
so increasing the constant absorbs the loss of two entries per column.

For the second input put `K = T/(4*C)` and take the density parameter
`δ = c₀/K`, with `c₀` sufficiently large in terms of `C`. Lemma 4 thus
gives a full count comparable to `c₀ * V(z) * z`, where `V(z) = φ(q)/q`.
For fixed `T` and `M` and large `z`, the clipped intervals can be enlarged
inside the window to the smaller of the window and the mesh width. Both
lengths eventually exceed `z/log z`. The two logarithmic scale bounds
then give the stated upper bounds, with constants uniform in `T` and `M`.
The factor 4 leaves room for integer endpoints under the width bound.
The CRT shift is at most `q` and `2*K*z + 2 ≤ q` eventually, so the
integer half-open window can be taken inside `[0, 2*q]`.

The prime-index logarithmic estimate below is the merged R1.H2 proof by
@ivillar (also used in PR #4060), with the Chebyshev lower bound from
@mucoucah's Erdős 32 proof (PR #3525).
-/

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1

open Finset Filter Real
open scoped Topology Classical

/-- The dyadic prime lower bound along arbitrarily large good primorials.
The loss of two allows offsets as high as the second period. -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ Z : ℕ, ∃ z R : ℕ,
  let q := primorial z
  let W := (q.totient : ℝ) / q * log R
  let L := log (R * q : ℕ)
  Z ≤ z ∧ 2 ≤ z ∧ z ≤ R ∧ (z : ℝ) / C ≤ log R ∧ L ≤ C * z ∧
  ∀ a : ℕ, a.Coprime q → (R : ℝ) ≤ C * W *
    ((((Ioc (R * q) ((2 * R) * q)).filter
      (fun p => p.Prime ∧ a ≡ p [MOD q])).card : ℝ) - 2)

/-- A shifted window with a controlled number of individual reduced offsets,
both in the entire window and in each clipped subinterval. -/
def H2 : Prop := ∀ C : ℝ, 0 < C → ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
  ∀ M : ℕ, 0 < M → ∃ Z : ℕ, ∀ z R : ℕ,
  let q := primorial z
  let W := (q.totient : ℝ) / q * log R
  let L := log (R * q : ℕ)
  Z ≤ z → 2 ≤ z → z ≤ R → (z : ℝ) / C ≤ log R → L ≤ C * z →
  ∃ c w : ℕ,
    let S := (Ico c (c + w)).filter (fun a => a.Coprime q)
    w ≤ q ∧ w ≤ z^2 ∧ (w : ℝ) ≤ (T / 2) * L ∧ c + w ≤ 2 * q ∧
    2 * C * W ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * W ∧
    ∀ a : ℕ,
      ((S.filter (fun b => a ≤ b ∧ b < a + ⌈(T / M) * L⌉₊)).card : ℝ) * M ≤ A * W

lemma eventually_theta_ge_half : ∀ᶠ x : ℝ in atTop, x / 2 ≤ Chebyshev.theta x := by
  have hsqrt : sqrt =o[atTop] (id : ℝ → ℝ) := by
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_ge_atTop ((1 / ε) ^ 2)] with x hx
    have hx0 : 0 ≤ x := (sq_nonneg _).trans hx
    have hh : 1 / ε ≤ sqrt x := le_sqrt_of_sq_le hx
    have he : 1 ≤ ε * sqrt x := by
      rw [div_le_iff₀ hε] at hh
      simpa [mul_comm] using hh
    simp only [id_eq, norm_eq_abs, abs_of_nonneg hx0,
      abs_of_nonneg (sqrt_nonneg x)]
    calc
      sqrt x = 1 * sqrt x := (one_mul _).symm
      _ ≤ (ε * sqrt x) * sqrt x :=
        mul_le_mul_of_nonneg_right he (sqrt_nonneg x)
      _ = ε * x := by rw [mul_assoc, mul_self_sqrt hx0]
  have herr := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt).bound
    (show (0 : ℝ) < 1 / 16 by norm_num)
  have hlog := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [herr, hlog, eventually_ge_atTop (32 : ℝ)] with x he hl hx
  have hx0 : 0 ≤ x := by linarith
  simp only [id_eq, norm_eq_abs, abs_of_nonneg hx0] at he hl
  have hl' := (le_abs_self (log x)).trans hl
  have hlogadd : log (x + 2) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have hpsi := Chebyshev.psi_ge' hx0
  have hdiff := (le_abs_self (Chebyshev.psi x - Chebyshev.theta x)).trans he
  have hprod := mul_le_mul_of_nonneg_left
    (show (2 / 3 : ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (show 0 ≤ x - 1 by linarith)
  linarith [log_two_lt_d9]

lemma pi_lower : ∀ᶠ x : ℝ in atTop, x / (2 * log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  filter_upwards [eventually_theta_ge_half, eventually_ge_atTop (3 : ℝ)] with x hx hx3
  have hlog : 0 < log x := log_pos (by linarith)
  have h1 := Chebyshev.theta_le_psi x
  have h2 := Chebyshev.psi_le_primeCounting_mul_log' x
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma tendsto_x : Tendsto (fun n : ℕ => 5 * (n : ℝ) * log n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => log n) atTop atTop := Real.tendsto_log_atTop.comp h1
  have h3 := h1.atTop_mul_atTop₀ h2
  have h4 := h3.const_mul_atTop (show (0:ℝ) < 5 by norm_num)
  refine h4.congr fun n => ?_
  ring

lemma nth_le : ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) ≤ 5 * n * log n := by
  have hA := tendsto_x.eventually pi_lower
  have hB : ∀ᶠ n : ℕ in atTop, log n ≤ 1 / 5 * n := by
    have := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 5 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this] with n hn
    simp only [id_eq, norm_eq_abs] at hn
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_of_nonneg h0] at hn
    exact (le_abs_self _).trans hn
  filter_upwards [hA, hB, eventually_ge_atTop 4] with n hA hB hn4
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlogn : 1 < log n := by
    rw [lt_log_iff_exp_lt (by linarith)]
    linarith [exp_one_lt_d9]
  set x := 5 * (n : ℝ) * log n with hxdef
  have hxpos : 0 < x := by positivity
  have hx2 : x ≤ (n : ℝ) ^ 2 := by
    rw [hxdef, sq]; nlinarith
  have hlogx : log x ≤ 2 * log n := by
    have := log_le_log hxpos hx2
    rwa [log_pow, Nat.cast_ofNat] at this
  have hlogxpos : 0 < log x := log_pos (by nlinarith)
  have hcount : (n : ℝ) + 1 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    refine le_trans ?_ hA
    rw [le_div_iff₀ (by positivity)]
    have : 2 * log x ≤ 4 * log n := by linarith
    calc ((n:ℝ) + 1) * (2 * log x) ≤ ((n:ℝ) + 1) * (4 * log n) := by
          apply mul_le_mul_of_nonneg_left this; positivity
      _ ≤ x := by rw [hxdef]; nlinarith
  have hlt : n < Nat.count Nat.Prime (⌊x⌋₊ + 1) := by
    have : n + 1 ≤ Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast hcount
    unfold Nat.primeCounting Nat.primeCounting' at this
    omega
  have := Nat.nth_lt_of_lt_count hlt
  have h3 : Nat.nth Nat.Prime n ≤ ⌊x⌋₊ := by omega
  calc (Nat.nth Nat.Prime n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h3
    _ ≤ x := Nat.floor_le hxpos.le

theorem prime_index_log_limit : Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n : ℝ) / log n) atTop (𝓝 1) := by
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun y : ℝ => (log 5 + log y) / y) atTop (𝓝 0) := by
    have a := (tendsto_const_nhds (x := log 5)).div_atTop tendsto_id
    have b := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have := a.add b
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp [add_div]
  have hup : Tendsto (fun n : ℕ => 1 + (log 5 + log (log n)) / log n) atTop (𝓝 1) := by
    simpa using (hsmall.comp hL).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < log n := log_pos (by linarith)
    rw [le_div_iff₀ hlog, one_mul]
    apply log_le_log (by linarith)
    have := Nat.add_two_le_nth_prime n
    exact_mod_cast (by omega : n ≤ Nat.nth Nat.Prime n)
  · filter_upwards [nth_le, eventually_ge_atTop 3] with n hp hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 1 < log n := by
      rw [lt_log_iff_exp_lt (by linarith)]
      linarith [exp_one_lt_d9]
    have hppos : (0 : ℝ) < Nat.nth Nat.Prime n := by
      have := Nat.add_two_le_nth_prime n
      exact_mod_cast (by omega : 0 < Nat.nth Nat.Prime n)
    have h1 : log (Nat.nth Nat.Prime n) ≤ log (5 * n * log n) :=
      log_le_log hppos hp
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity)] at h1
    rw [div_le_iff₀ (by linarith), add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
    linarith

theorem uniform_window
    (h : Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n : ℝ) / log n) atTop (𝓝 1))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ X : ℝ, 0 < X →
      X ≤ (Nat.nth Nat.Prime n : ℝ) → (Nat.nth Nat.Prime n : ℝ) ≤ 3*X →
      |log X / log n - 1| ≤ ε := by
  have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => log 3 / log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  filter_upwards [(tendsto_order.mp h).1 (1-ε/2) (by linarith),
    (tendsto_order.mp h).2 (1+ε/2) (by linarith),
    (tendsto_order.mp hsmall).2 (ε/2) (by linarith), hl.eventually_gt_atTop 0]
      with n hlo hhi hdelta hlog
  intro X hX hXp hpX
  change 1-ε/2 < log (Nat.nth Nat.Prime n : ℝ) / log n at hlo
  change log (Nat.nth Nat.Prime n : ℝ) / log n < 1+ε/2 at hhi
  change log 3 / log n < ε/2 at hdelta
  have hp : (0 : ℝ) < Nat.nth Nat.Prime n := hX.trans_le hXp
  have hu := div_le_div_of_nonneg_right (Real.log_le_log hX hXp) hlog.le
  have hd := Real.log_le_log hp hpX
  rw [Real.log_mul (by norm_num) hX.ne'] at hd
  have hlow := div_le_div_of_nonneg_right hd hlog.le
  rw [add_div] at hlow
  rw [abs_le]
  constructor <;> linarith

theorem on_matrix
    (h : Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n : ℝ) / log n) atTop (𝓝 1))
    {M : ℕ} (hM : 0 < M) : ∀ᶠ n : ℕ in atTop, ∀ R q r a : ℕ,
      1 ≤ R → 1 ≤ q → R ≤ r → r ≤ 2*R → a ≤ R*q →
      Nat.nth Nat.Prime n = r*q + a → |log (R*q : ℕ) / log n - 1| ≤ 1/(M:ℝ) := by
  have hε : (0 : ℝ) < 1/(M : ℝ) := by positivity
  filter_upwards [uniform_window h hε] with n hn
  intro R q r a hR hq hr hr' ha hp
  apply hn
  · positivity
  · exact_mod_cast (show R*q ≤ Nat.nth Nat.Prime n by rw [hp]; nlinarith [Nat.mul_le_mul_right q hr])
  · have hbound : Nat.nth Nat.Prime n ≤ 3*(R*q) := by
      rw [hp]; nlinarith [Nat.mul_le_mul_right q hr']
    exact_mod_cast hbound

theorem uniform_row_cutoff {M : ℕ} (hM : 0 < M) (N : ℕ) :
    ∃ B : ℕ, ∀ R q r a n : ℕ, B ≤ R*q → 1 ≤ R → 1 ≤ q →
      R ≤ r → r ≤ 2*R → a ≤ R*q → Nat.nth Nat.Prime n = r*q+a →
      N ≤ n ∧ 2 ≤ n ∧ |log (R*q : ℕ) / log n - 1| ≤ 1/(M : ℝ) := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 (on_matrix prime_index_log_limit hM)
  let k := max j (max N 2)
  refine ⟨Nat.nth Nat.Prime k + 1,?_⟩
  intro R q r a n hB hR hq hr hr' ha hp
  have hkn : k < n := by
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    change Nat.nth Nat.Prime k < Nat.nth Nat.Prime n
    have hentry := Nat.mul_le_mul_right q hr
    omega
  have hk : j ≤ k ∧ N ≤ k ∧ 2 ≤ k := by dsimp [k]; omega
  exact ⟨by omega, by omega, hj n (by omega) R q r a hR hq hr hr' ha hp⟩

/-- A shift by at most B periods costs at most B prime entries in one column. -/
theorem progression_count_le_column_add {q R B a : ℕ} (hq : 0 < q)
    (hB : B ≤ R) (ha : a ≤ B*q) :
    ((Ioc (R*q) ((2*R)*q)).filter (fun p => p.Prime ∧ a ≡ p [MOD q])).card ≤
      ((Ioc R (2*R)).filter (fun r => (r*q+a).Prime)).card + B := by
  classical
  let primeRow := fun r : ℕ => (r*q+a).Prime
  let left := (Ioc (R-B) R).filter primeRow
  let right := (Ioc R (2*R)).filter primeRow
  have haR : a ≤ R*q := ha.trans (Nat.mul_le_mul_right q hB)
  have hstart : (R-B)*q+a ≤ R*q := by
    have heq : (R-B)*q+B*q=R*q := by rw [←Nat.add_mul,Nat.sub_add_cancel hB]
    omega
  have hsub : (Ioc (R*q) ((2*R)*q)).filter (fun p => p.Prime ∧ a ≡ p [MOD q])
      ⊆ (right ∪ left).image (fun r => r*q+a) := by
    intro p hp
    obtain ⟨hin,hprime,hmod⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hin
    obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' (haR.trans hlo.le)).mp hmod
    have he : r*q+a=p := by rw [Nat.mul_comm,←hr]; omega
    have hrl : R-B < r := by
      by_contra! hs
      have hv := Nat.mul_le_mul_right q hs
      omega
    have hru : r ≤ 2*R := by
      by_contra! hs
      have hv := Nat.mul_lt_mul_of_pos_right hs hq
      omega
    refine mem_image.mpr ⟨r,?_,he⟩
    have hrp : primeRow r := by simpa [primeRow,he] using hprime
    by_cases h : R < r
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hru⟩,hrp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrl,by omega⟩,hrp⟩)
  have hleft : left.card ≤ B := by
    calc
      _ ≤ (Ioc (R-B) R).card := card_le_card (filter_subset _ _)
      _ = B := by rw [Nat.card_Ioc]; omega
  exact (card_le_card hsub).trans (card_image_le.trans
    (card_union_le _ _ |>.trans (Nat.add_le_add_left hleft right.card)))

/-- Translate an integer row into its column offsets. -/
theorem card_row_as_offsets (base c w : ℕ) :
    ((Ico (base + c) (base + c + w)).filter Nat.Prime).card =
      ((Ico c (c + w)).filter (fun a => (base + a).Prime)).card := by
  let e : ℕ ↪ ℕ := ⟨(base + ·), fun _ _ h => Nat.add_left_cancel h⟩
  have hmap : (Ico c (c + w)).map e = Ico (base + c) (base + c + w) := by
    ext x
    simp only [Finset.mem_map, mem_Ico]
    constructor
    · rintro ⟨a, ⟨hl, hu⟩, rfl⟩
      change base + c ≤ base + a ∧ base + a < base + c + w
      omega
    · rintro ⟨hl, hu⟩
      refine ⟨x - base, ⟨by omega, by omega⟩, ?_⟩
      change base + (x - base) = x
      omega
  rw [← hmap, filter_map, card_map]
  rfl

/-- Sum the dyadic progression lower bounds, accounting for shifted endpoints. -/
theorem matrix_prime_supply {q R c w : ℕ} {C W : ℝ} (hq : 0 < q) (hR : 2 ≤ R)
    (hCW : 0 < C * W) (hw : c + w ≤ 2 * q)
    (hS : 2 * C * W ≤ (((Ico c (c + w)).filter (fun a => a.Coprime q)).card : ℝ))
    (hprog : ∀ a : ℕ, a.Coprime q → (R : ℝ) ≤ C * W *
      ((((Ioc (R * q) ((2 * R) * q)).filter
        (fun p => p.Prime ∧ a ≡ p [MOD q])).card : ℝ) - 2)) :
    2 * R ≤ ∑ r ∈ Ioc R (2 * R), ((Ico (r * q + c) (r * q + c + w)).filter Nat.Prime).card := by
  let rows := Ioc R (2 * R)
  let S := (Ico c (c + w)).filter (fun a => a.Coprime q)
  let f (a : ℕ) := (rows.filter (fun r => (r * q + a).Prime)).card
  have hcol (a : ℕ) (ha : a ∈ S) : (R : ℝ) ≤ (C * W) * (f a : ℝ) := by
    have halim : a ≤ 2 * q := ((mem_Ico.mp (mem_filter.mp ha).1).2.le).trans hw
    have hend := progression_count_le_column_add hq hR halim
    have hend' : (((Ioc (R * q) ((2 * R) * q)).filter
        (fun p => p.Prime ∧ a ≡ p [MOD q])).card : ℝ) ≤ (f a : ℝ) + 2 := by
      dsimp [f, rows]
      exact_mod_cast hend
    exact (hprog a (mem_filter.mp ha).2).trans (mul_le_mul_of_nonneg_left (by linarith) hCW.le)
  have hsum : (S.card : ℝ) * (R : ℝ) ≤ (C * W) * ((∑ a ∈ S, f a : ℕ) : ℝ) := by
    calc
      _ = ∑ _ ∈ S, (R : ℝ) := by simp
      _ ≤ ∑ a ∈ S, (C * W) * (f a : ℝ) := sum_le_sum hcol
      _ = _ := by rw [Nat.cast_sum, mul_sum]
  have htwo : 2 * R ≤ ∑ a ∈ S, f a := by
    have hlo := mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    have hreal : 2 * (R : ℝ) ≤ ((∑ a ∈ S, f a : ℕ) : ℝ) := by
      apply (mul_le_mul_iff_left₀ hCW).mp
      nlinarith only [hlo, hsum]
    exact_mod_cast hreal
  calc
    _ ≤ ∑ a ∈ S, f a := htwo
    _ ≤ ∑ a ∈ Ico c (c + w), f a :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ a ∈ Ico c (c + w), ∑ r ∈ rows, if (r * q + a).Prime then (1 : ℕ) else 0 := by
      simp only [sum_boole, Nat.cast_id, f]
    _ = ∑ r ∈ rows, ∑ a ∈ Ico c (c + w), if (r * q + a).Prime then (1 : ℕ) else 0 := sum_comm
    _ = _ := by simp only [sum_boole, Nat.cast_id, card_row_as_offsets, rows]

/-- The prime indices of one row form an interval. Lose at most its last
prime, and retain actual consecutive prime pairs with their coordinates. -/
theorem matrix_of_prime_supply {q R c w : ℕ} (hq : 0 < q) (hR : 2 ≤ R)
    (hsupply : 2 * R ≤ ∑ r ∈ Ioc R (2 * R),
      ((Ico (r * q + c) (r * q + c + w)).filter Nat.Prime).card) :
    let S := (Ico c (c + w)).filter (fun a => a.Coprime q)
    let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
    ∃ G : Finset (ℕ × (ℕ × ℕ)), R ≤ G.card ∧
      ∀ u ∈ G, u.1 ∈ Ioc R (2 * R) ∧ u.2 ∈ P ∧ ∃ n : ℕ,
        Nat.nth Nat.Prime n = u.1 * q + u.2.1 ∧
        Nat.nth Nat.Prime (n + 1) = u.1 * q + u.2.2 := by
  dsimp only
  let Rset := Ioc R (2 * R)
  let p := Nat.nth Nat.Prime
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let lo (r : ℕ) := r * q + c
  let hi (r : ℕ) := lo r + w
  let indices (r : ℕ) := Ico (Nat.count Nat.Prime (lo r)) (Nat.count Nat.Prime (hi r))
  let starts (r : ℕ) := (indices r).filter (fun n => n + 1 ∈ indices r)
  let cells := Rset.sigma starts
  let coord (u : Σ _ : ℕ, ℕ) : ℕ × (ℕ × ℕ) :=
    (u.1, (p u.2 - u.1 * q, p (u.2 + 1) - u.1 * q))
  have hindex {r n : ℕ} : n ∈ indices r ↔ lo r ≤ p n ∧ p n < hi r := by
    change n ∈ Ico (Nat.count Nat.Prime (lo r)) (Nat.count Nat.Prime (hi r)) ↔ _
    rw [mem_Ico, Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime,
      Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime]
  have hcard (r : ℕ) : ((Ico (lo r) (hi r)).filter Nat.Prime).card = (indices r).card := by
    have himage : (indices r).image p = (Ico (lo r) (hi r)).filter Nat.Prime := by
      ext a
      constructor
      · intro ha
        obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
        exact mem_filter.mpr ⟨mem_Ico.mpr (hindex.mp hn), Nat.prime_nth_prime n⟩
      · intro ha
        obtain ⟨hrow, hprime⟩ := mem_filter.mp ha
        refine mem_image.mpr ⟨Nat.count Nat.Prime a, hindex.mpr ?_, Nat.nth_count hprime⟩
        change lo r ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime a) ∧
          Nat.nth Nat.Prime (Nat.count Nat.Prime a) < hi r
        simpa only [Nat.nth_count hprime] using mem_Ico.mp hrow
    rw [← himage, card_image_of_injective _ hp.injective]
  have hloss (r : ℕ) : (indices r).card ≤ (starts r).card + 1 := by
    apply OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2.adjacent_indices
    intro a ha b hb t hat htb
    exact mem_Ico.mpr ⟨(mem_Ico.mp ha).1.trans hat, htb.trans_lt (mem_Ico.mp hb).2⟩
  have hsum : 2 * R ≤ cells.card + R := by
    calc
      _ ≤ ∑ r ∈ Rset, ((Ico (lo r) (hi r)).filter Nat.Prime).card := hsupply
      _ = ∑ r ∈ Rset, (indices r).card := sum_congr rfl fun r _ => hcard r
      _ ≤ ∑ r ∈ Rset, ((starts r).card + 1) := sum_le_sum fun r _ => hloss r
      _ = _ := by
        rw [sum_add_distrib, show cells.card = _ from card_sigma _ _, sum_const]
        simp [Rset]
        omega
  have hentry {u : Σ _ : ℕ, ℕ} (hu : u ∈ cells) :
      (coord u).2.1 ∈ Ico c (c + w) ∧ (coord u).2.2 ∈ Ico c (c + w) ∧
      p u.2 = u.1 * q + (coord u).2.1 ∧ p (u.2 + 1) = u.1 * q + (coord u).2.2 ∧
      (coord u).2.1 < (coord u).2.2 := by
    obtain ⟨ha, hb⟩ := mem_filter.mp (mem_sigma.mp hu).2
    have h₁ := hindex.mp ha
    have h₂ := hindex.mp hb
    have hlt : p u.2 < p (u.2 + 1) := hp (Nat.lt_succ_self u.2)
    simp only [lo, hi] at h₁ h₂
    simp only [coord, mem_Ico]
    omega
  have hinj : Set.InjOn coord (cells : Set _) := by
    intro u hu v hv he
    have hr : u.1 = v.1 := congrArg Prod.fst he
    have hc := congrArg (fun x : ℕ × (ℕ × ℕ) => x.2.1) he
    have hu' := (hentry hu).2.2.1
    have hv' := (hentry hv).2.2.1
    have hn : u.2 = v.2 := hp.injective (hu'.trans (by rw [hr, hc, ← hv']))
    cases u
    cases v
    cases hr
    cases hn
    rfl
  refine ⟨cells.image coord, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    omega
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    have hr := (mem_sigma.mp hv).1
    have hr' : 1 < v.1 := by have := (mem_Ioc.mp hr).1; omega
    have ⟨ha, hb, hpa, hpb, hlt⟩ := hentry hv
    have hc (a n : ℕ) (he : p n = v.1 * q + a) : a.Coprime q := by
      have hq' : q < v.1 * q := by
        simpa using Nat.mul_lt_mul_of_pos_right hr' hq
      have hnp : q < p n := by omega
      have hc := (Nat.prime_nth_prime n).coprime_iff_not_dvd.mpr
        (fun hd => (not_le_of_gt hnp) (Nat.le_of_dvd hq hd))
      apply (Nat.coprime_add_mul_right_left a q v.1).mp
      simpa only [add_comm a (v.1 * q), ← he] using hc
    refine ⟨hr, mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hlt⟩, v.2, hpa, hpb⟩
    · exact mem_filter.mpr ⟨ha, hc _ _ hpa⟩
    · exact mem_filter.mpr ⟨hb, hc _ _ hpb⟩

/-- From individual offset counts to bounds on the number of pairs in each bin. -/
theorem finite_bins_of_clipped_counts (S : Finset ℕ) (P : Finset (ℕ × ℕ))
    {M : ℕ} (hM : 0 < M) {T L U : ℝ} (hT : 0 < T) (hL : 0 < L)
    (hsize : (S.card:ℝ) ≤ U)
    (hpairs : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧ ((p.2-p.1:ℕ):ℝ) ≤ (T/2)*L)
    (hclip : ∀ s : ℕ, ((S.filter (fun b => s ≤ b ∧ b < s+⌈(T/M)*L⌉₊)).card:ℝ)*M ≤ U) :
    ∃ bin : ℕ × ℕ → Fin M,
      (∀ p ∈ P, ((p.2-p.1:ℕ):ℝ)/L ≤ T/2 ∧
        |((p.2-p.1:ℕ):ℝ)/L - (bin p).val*(T/M)| ≤ T/M) ∧
      ∀ j, ((P.filter (fun p => bin p = j)).card:ℝ)*M ≤ U^2 := by
  classical
  let D := (T/M)*L
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hD : 0 < D := by dsimp [D]; positivity
  have hU : 0 ≤ U := (Nat.cast_nonneg _).trans hsize
  let gap (p : ℕ × ℕ) : ℕ := p.2-p.1
  let ix (p : ℕ × ℕ) := ⌊(gap p : ℝ)/D⌋₊
  let bin (p : ℕ × ℕ) : Fin M := ⟨min (ix p) (M-1), by omega⟩
  have hmd : (M:ℝ)*D = T*L := by dsimp [D]; field_simp
  have cutoff (p) (hp : p ∈ P) : (bin p).val = ix p := by
    have hg := (hpairs p hp).2.2.2
    have hlt : ix p < M := by
      apply (Nat.floor_lt (by positivity : 0 ≤ (gap p:ℝ)/D)).mpr
      apply (div_lt_iff₀ hD).mpr
      rw [hmd]
      dsimp [gap]
      nlinarith [mul_pos hT hL]
    exact min_eq_left (by omega)
  have low (p) : (ix p:ℝ)*D ≤ (gap p:ℝ) :=
    (le_div_iff₀ hD).mp (Nat.floor_le (by positivity))
  have high (p) : (gap p:ℝ) < ((ix p:ℝ)+1)*D :=
    (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one _)
  refine ⟨bin,?_,?_⟩
  · intro p hp
    refine ⟨(div_le_iff₀ hL).mpr (hpairs p hp).2.2.2,?_⟩
    rw [cutoff p hp]
    have h₀ : (ix p:ℝ)*(T/M) ≤ (gap p:ℝ)/L := by
      apply (le_div_iff₀ hL).mpr
      simpa [D,mul_assoc] using low p
    rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hL).mpr
    have hh := high p
    dsimp [D,gap] at hh
    linarith only [hh]
  · intro j
    let F := P.filter (fun p => bin p = j)
    let k := ⌈(j.val:ℝ)*D⌉₊
    have fiber (a : ℕ) : ((F.filter (fun p => p.1 = a)).card:ℝ)*M ≤ U := by
      have incl : (F.filter (fun p => p.1 = a)).card ≤
          (S.filter (fun b => a+k ≤ b ∧ b < a+k+⌈D⌉₊)).card := by
        apply card_le_card_of_injOn Prod.snd
        · rintro ⟨u,b⟩ h
          obtain ⟨hf,ha⟩ := mem_filter.mp h
          obtain ⟨hp,hj⟩ := mem_filter.mp hf
          change u = a at ha
          subst u
          have hj' : ix (a,b) = j.val := (cutoff _ hp).symm.trans (congrArg Fin.val hj)
          have hlow := low (a,b)
          have hu := high (a,b)
          rw [hj'] at hlow hu
          have hk : k ≤ gap (a,b) := Nat.ceil_le.mpr hlow
          have hr : (gap (a,b):ℝ) < (k:ℝ)+(⌈D⌉₊:ℝ) := by
            dsimp [k]
            linarith [Nat.le_ceil ((j.val:ℝ)*D),Nat.le_ceil D]
          have hi : gap (a,b) < k+⌈D⌉₊ := by exact_mod_cast hr
          have hab := (hpairs (a,b) hp).2.2.1
          change a ≤ b at hab
          change k ≤ b-a at hk
          change b-a < k+⌈D⌉₊ at hi
          exact mem_filter.mpr ⟨(hpairs _ hp).2.1, by change a+k ≤ b ∧ b < a+k+⌈D⌉₊; omega⟩
        · rintro ⟨b,e⟩ h₁ ⟨d,f⟩ h₂ hef
          have hb : b=a := (mem_filter.mp h₁).2
          have hd : d=a := (mem_filter.mp h₂).2
          exact Prod.ext (hb.trans hd.symm) hef
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr incl) hm.le).trans (hclip (a+k))
    have he : F.card = ∑ a ∈ S, (F.filter (fun p => p.1 = a)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (hpairs p (mem_filter.mp hp).1).1)
    change (F.card:ℝ)*M ≤ _
    rw [he,Nat.cast_sum,sum_mul]
    calc
      _ ≤ ∑ _a ∈ S, U := sum_le_sum (fun a _ => fiber a)
      _ = S.card*U := by simp
      _ ≤ U^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hsize hU

/-- A clipped test interval can be moved into the window. The comparison interval
has length min(h,w), including when the test interval covers the whole window. -/
theorem clipped_count_le_interior (S : Finset ℕ) (c w h s : ℕ)
    (hS : S ⊆ Ico c (c+w)) :
    ∃ u, c ≤ u ∧ u+min h w ≤ c+w ∧
      (S.filter (fun b => s ≤ b ∧ b < s+h)).card ≤
        (S.filter (fun b => u ≤ b ∧ b < u+min h w)).card := by
  let u := max c (min s (c+w-min h w))
  refine ⟨u,by dsimp [u]; omega,by dsimp [u]; omega,card_le_card ?_⟩
  intro b hb
  obtain ⟨hmem,hl,hu⟩ := mem_filter.mp hb
  have ⟨hc,hw⟩ := mem_Ico.mp (hS hmem)
  exact mem_filter.mpr ⟨hmem,by dsimp [u]; omega⟩

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2.H1 := by
  rintro ⟨C, hC, hprogressions⟩ hwindows
  obtain ⟨A, hA, hlarge⟩ := hwindows C hC
  refine ⟨A ^ 2, sq_pos_of_pos hA, ?_⟩
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℝ)] with T hT hTp
  intro M hM N
  obtain ⟨Z, hwindow⟩ := hT M hM
  obtain ⟨B, hcutoff⟩ := uniform_row_cutoff hM N
  obtain ⟨z, R, hZ, hz, hzR, hscale₁, hscale₂, hprog⟩ := hprogressions (max Z B)
  let q := primorial z
  let W := (q.totient : ℝ) / q * log R
  let L := log (R * q : ℕ)
  have hq : 0 < q := primorial_pos z
  have hR : 2 ≤ R := hz.trans hzR
  have hRq : R ≤ R * q := Nat.le_mul_of_pos_right R hq
  have hB : B ≤ R * q := ((le_max_right Z B).trans hZ).trans (hzR.trans hRq)
  have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < R * q by omega))
  have hW : 0 < W :=
    mul_pos (div_pos (by exact_mod_cast Nat.totient_pos.mpr hq) (by exact_mod_cast hq))
      (log_pos (by exact_mod_cast (show 1 < R by omega)))
  obtain ⟨c, w, _, hwz, hwT, hlim, hthinlo, hthinhi, hclip⟩ :=
    hwindow z R ((le_max_left Z B).trans hZ) hz hzR hscale₁ hscale₂
  let S := (Ico c (c + w)).filter (fun a => a.Coprime q)
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  have hcols (p : ℕ × ℕ) (hp : p ∈ P) :
      p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ p.2 - p.1 < w := by
    obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hmem
    have hlo := (mem_Ico.mp (mem_filter.mp ha).1).1
    have hhi := (mem_Ico.mp (mem_filter.mp hb).1).2
    exact ⟨ha, hb, hlt, by omega⟩
  obtain ⟨bin, hgap, hbin⟩ := finite_bins_of_clipped_counts S P hM hTp hL
    (show (S.card : ℝ) ≤ A * W from hthinhi) (by
      intro p hp
      obtain ⟨ha, hb, hlt, hd⟩ := hcols p hp
      have hd' : ((p.2 - p.1 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hd.le
      exact ⟨ha, hb, hlt.le, hd'.trans hwT⟩) hclip
  have hsupply := matrix_prime_supply hq hR (mul_pos hC hW) hlim hthinlo hprog
  obtain ⟨G, hG, hrows⟩ := matrix_of_prime_supply hq hR hsupply
  refine ⟨z, R, P, G, bin, hz, hR, hG, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, _, hlt, hd⟩ := hcols p hp
    exact ⟨hlt, hd.trans_le hwz, hgap p hp⟩
  · intro j
    change _ ≤ A ^ 2 * W ^ 2
    simpa only [mul_pow] using hbin j
  · intro u hu
    obtain ⟨hr, hp, n, h₁, h₂⟩ := hrows u hu
    have ha : u.2.1 ≤ R * q := by
      have hout := (mem_Ico.mp (mem_filter.mp (hcols u.2 hp).1).1).2
      exact (hout.le.trans hlim).trans (Nat.mul_le_mul_right q hR)
    have ⟨hrlo, hrhi⟩ := mem_Ioc.mp hr
    have ⟨hn, hn₂, he⟩ := hcutoff R q u.1 u.2.1 n hB (by omega) hq hrlo.le hrhi ha h₁
    exact ⟨hr, hp, n, hn, h₁, h₂, hn₂, he⟩

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1
