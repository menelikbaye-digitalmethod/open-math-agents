import OMAReductions.R_itp_shannon_capacity_c7_R2

/-!
# Reduction of the general odd-cycle Shannon capacity gap (`k ≥ 4`)

This reduction proves the universal Lovász Fourier weighted erasure bound for every odd cycle
`C_{2k+1}` with `k ≥ 4`:
  `C.card * ∑ j ∈ range (t + 1), (n.choose j) * (ϑ(C_{2k+1}) - 1)^j ≤ ϑ(C_{2k+1})^n`
for every code `C ⊆ (Fin n → Fin (2k+1))` whose distinct pairs have more than `2t` separating
coordinates. Since `ϑ(C_{2k+1}) ≥ 4` for all `k ≥ 4`, taking blocks of length `400` yields the
uniform exponential erasure packing bound
  `3^(n / 400) * B.card ≤ (ϑ(C_{2k+1}) * 400^(-1/400))^n`
for every `(n / 200)`-robust code at lengths divisible by `400`, with no numerical case splits.

Combined with greedy packing and the odd-cycle balanced checksum identity `∑ i, x i = 0`, this
reduces `OMA.R_itp_shannon_capacity_c7_R2.H2` to two hypotheses for all `k ≥ 4`:
* `H1`: an exponential packing bound for adaptive forbidden-distance prescriptions at separating
  radius `n / 3`.
* `H2`: an exponential upper bound on balanced, checksum-zero, erasure-concentrated codes where
  all but an exponentially small fraction of codewords have exponentially many close neighbours
  under every forbidden-distance prescription.
-/

namespace OMA.R_itp_shannon_capacity_c7_R2_H2_R1

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators ComplexConjugate

noncomputable section

private abbrev mlen (k : ℕ) : ℕ := 2 * k + 1

private noncomputable def ccos (k : ℕ) : ℝ :=
  Real.cos (Real.pi / (mlen k : ℝ))

private noncomputable def theta (k : ℕ) : ℝ :=
  lovaszThetaOddCycle (mlen k)

private noncomputable def w (k : ℕ) (a : Fin (mlen k)) : ℝ :=
  theta k / (mlen k : ℝ) *
    (1 + Real.cos (2 * Real.pi * (a.val : ℝ) / (mlen k : ℝ)) / ccos k)

private noncomputable def ch (k : ℕ) (a : Fin (mlen k)) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (mlen k : ℂ))

private noncomputable def tone (k : ℕ) {n : ℕ} (s x : Fin n → Fin (mlen k)) : ℂ :=
  ∏ i : Fin n, ch k (s i * x i)

private noncomputable def amplitude (k : ℕ) {n : ℕ}
    (C : Finset (Fin n → Fin (mlen k))) (s : Fin n → Fin (mlen k)) : ℂ :=
  ∑ x ∈ C, tone k s x

private noncomputable def mass (k : ℕ) {n : ℕ} (s : Fin n → Fin (mlen k)) : ℝ :=
  ∏ i : Fin n, w k (s i)

private noncomputable def spectralPower (k : ℕ) {n : ℕ}
    (C : Finset (Fin n → Fin (mlen k))) (s : Fin n → Fin (mlen k)) : ℝ :=
  mass k s * Complex.normSq (amplitude k C s)

private noncomputable def zeroFeature (k : ℕ) (a : Fin (mlen k)) : ℝ :=
  (if a = 0 then theta k else 0) - 1

private noncomputable def erasureFeature (k : ℕ) {n : ℕ}
    (S : Finset (Fin n)) (s : Fin n → Fin (mlen k)) : ℝ :=
  ∏ i ∈ S, zeroFeature k (s i)

private def separating {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) (x y : Fin d → V) : Finset (Fin d) :=
  univ.filter fun i => x i ≠ y i ∧ ¬G.Adj (x i) (y i)

private def robust {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) (r : ℕ) (C : Finset (Fin d → V)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r < (separating G x y).card

private lemma mlen_pos (k : ℕ) : 0 < mlen k := by unfold mlen; omega

private lemma mlen_ne_zero (k : ℕ) : mlen k ≠ 0 := (mlen_pos k).ne'

private lemma mlen_pos_real (k : ℕ) : (0 : ℝ) < (mlen k : ℝ) := by
  exact_mod_cast mlen_pos k

private lemma ccos_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ccos k := by
  unfold ccos
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · exact lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)))
      (div_pos Real.pi_pos (mlen_pos_real k))
  · rw [div_lt_div_iff₀ (mlen_pos_real k) (by positivity : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) < (mlen k : ℝ) := by exact_mod_cast (show 2 < 2 * k + 1 by omega)
    nlinarith [Real.pi_pos]

private lemma theta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < theta k := by
  unfold theta lovaszThetaOddCycle
  have hc : 0 < Real.cos (Real.pi / (mlen k : ℝ)) := ccos_pos hk
  exact div_pos (mul_pos (mlen_pos_real k) hc) (by linarith)

private lemma theta_ge_four {k : ℕ} (hk : 4 ≤ k) : (4 : ℝ) ≤ theta k := by
  have hm9 : (9 : ℝ) ≤ (mlen k : ℝ) := by exact_mod_cast (show 9 ≤ 2 * k + 1 by omega)
  have hpi6 : Real.pi / (mlen k : ℝ) ≤ Real.pi / 6 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hcos_ge : Real.sqrt 3 / 2 ≤ ccos k := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) hpi6
  have h45 : (4 / 5 : ℝ) ≤ ccos k := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hcpos : 0 < ccos k := by linarith
  unfold theta lovaszThetaOddCycle
  change 4 ≤ (mlen k : ℝ) * ccos k / (1 + ccos k)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

private lemma w_zero {k : ℕ} (hk : 1 ≤ k) : w k 0 = 1 := by
  unfold w theta lovaszThetaOddCycle ccos
  have hcpos : 0 < Real.cos (Real.pi / (mlen k : ℝ)) := ccos_pos hk
  have hc : Real.cos (Real.pi / (mlen k : ℝ)) ≠ 0 := hcpos.ne'
  have hc1 : 1 + Real.cos (Real.pi / (mlen k : ℝ)) ≠ 0 := by linarith
  have hm : (mlen k : ℝ) ≠ 0 := (mlen_pos_real k).ne'
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
  field_simp [hc, hc1, hm]
  ring

private lemma w_nonneg {k : ℕ} (hk : 1 ≤ k) (a : Fin (mlen k)) : 0 ≤ w k a := by
  unfold w
  have ht : 0 ≤ theta k / (mlen k : ℝ) := div_nonneg (theta_pos hk).le (mlen_pos_real k).le
  have hc : 0 < ccos k := ccos_pos hk
  apply mul_nonneg ht
  rw [show (1 : ℝ) + Real.cos (2 * Real.pi * (a.val : ℝ) / (mlen k : ℝ)) / ccos k =
      (ccos k + Real.cos (2 * Real.pi * (a.val : ℝ) / (mlen k : ℝ))) / ccos k by
        field_simp [hc.ne']]
  apply div_nonneg _ hc.le
  have hha : a.val < 2 * k + 1 := a.isLt
  have hm_pos : (0 : ℝ) < (mlen k : ℝ) := mlen_pos_real k
  by_cases hle : 2 * a.val ≤ 2 * k + 1
  · let d : ℕ := 2 * k + 1 - 2 * a.val
    have hd1 : 1 ≤ d := by omega
    have hdm : d ≤ 2 * k + 1 := by omega
    have hang : 2 * Real.pi * (a.val : ℝ) / (mlen k : ℝ) =
        Real.pi - Real.pi * (d : ℝ) / (mlen k : ℝ) := by
      have hd_cast : (d : ℝ) = (mlen k : ℝ) - 2 * (a.val : ℝ) := by
        unfold d mlen; push_cast [show 2 * a.val ≤ 2 * k + 1 from hle]; ring
      rw [hd_cast]
      field_simp [hm_pos.ne']
      ring
    rw [hang, Real.cos_pi_sub]
    have hcos_le : Real.cos (Real.pi * (d : ℝ) / (mlen k : ℝ)) ≤ ccos k := by
      unfold ccos
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      · rw [div_le_iff₀ hm_pos]
        have : (d : ℝ) ≤ (mlen k : ℝ) := by exact_mod_cast hdm
        nlinarith [Real.pi_pos]
      · rw [div_le_div_iff_of_pos_right hm_pos]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith [Real.pi_pos]
    linarith
  · let d : ℕ := 2 * a.val - (2 * k + 1)
    have hd1 : 1 ≤ d := by omega
    have hdm : d ≤ 2 * k + 1 := by omega
    have hang : 2 * Real.pi * (a.val : ℝ) / (mlen k : ℝ) =
        Real.pi * (d : ℝ) / (mlen k : ℝ) + Real.pi := by
      have hd_cast : (d : ℝ) = 2 * (a.val : ℝ) - (mlen k : ℝ) := by
        unfold d mlen; push_cast [show 2 * k + 1 ≤ 2 * a.val by omega]; ring
      rw [hd_cast]
      field_simp [hm_pos.ne']
      ring
    rw [hang, Real.cos_add_pi]
    have hcos_le : Real.cos (Real.pi * (d : ℝ) / (mlen k : ℝ)) ≤ ccos k := by
      unfold ccos
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      · rw [div_le_iff₀ hm_pos]
        have : (d : ℝ) ≤ (mlen k : ℝ) := by exact_mod_cast hdm
        nlinarith [Real.pi_pos]
      · rw [div_le_div_iff_of_pos_right hm_pos]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith [Real.pi_pos]
    linarith

private lemma ch_eq_exp_nat (k : ℕ) (t : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t % mlen k : ℕ) : ℂ) / (mlen k : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) / (mlen k : ℂ)) := by
  have hm : (mlen k : ℂ) ≠ 0 := by exact_mod_cast mlen_ne_zero k
  have hdiv : (t : ℂ) = ((t % mlen k : ℕ) : ℂ) + ((t / mlen k : ℕ) : ℂ) * (mlen k : ℂ) := by
    have h : t = t % mlen k + t / mlen k * mlen k := by
      rw [Nat.mul_comm, Nat.mod_add_div]
    exact_mod_cast h
  rw [hdiv]
  have harg : 2 * (Real.pi : ℂ) * Complex.I *
      (((t % mlen k : ℕ) : ℂ) + ((t / mlen k : ℕ) : ℂ) * (mlen k : ℂ)) / (mlen k : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((t % mlen k : ℕ) : ℂ) / (mlen k : ℂ) +
      ((t / mlen k : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hm]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma ch_zero (k : ℕ) : ch k 0 = 1 := by
  simp [ch]

private lemma ch_add (k : ℕ) (a b : Fin (mlen k)) : ch k (a + b) = ch k a * ch k b := by
  unfold ch
  rw [Fin.val_add, ch_eq_exp_nat, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ch_mul (k : ℕ) (a b : Fin (mlen k)) :
    ch k (a * b) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) * (b.val : ℂ) / (mlen k : ℂ)) := by
  unfold ch
  rw [Fin.val_mul, ch_eq_exp_nat]
  congr 1
  push_cast
  ring

private lemma ch_neg (k : ℕ) (a : Fin (mlen k)) : ch k (-a) = conj (ch k a) := by
  have h1 : ch k (-a) * ch k a = 1 := by rw [← ch_add, neg_add_cancel, ch_zero]
  have h2 : conj (ch k a) * ch k a = 1 := by
    unfold ch
    rw [← Complex.exp_conj]
    have harg : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (mlen k : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (mlen k : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [harg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hne : ch k a ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma ch_sub (k : ℕ) (a b : Fin (mlen k)) : ch k (a - b) = ch k a * conj (ch k b) := by
  rw [sub_eq_add_neg, ch_add, ch_neg]

private lemma sum_ch (k : ℕ) (z : Fin (mlen k)) :
    ∑ a : Fin (mlen k), ch k (a * z) = if z = 0 then (mlen k : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z.val : ℂ) / (mlen k : ℂ))
  have hpow : ∀ t : ℕ, ζ ^ t = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (z.val : ℂ) / (mlen k : ℂ)) := by
    intro t
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hrew : ∑ a : Fin (mlen k), ch k (a * z) = ∑ i ∈ range (mlen k), ζ ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ζ ^ i)]
    refine sum_congr rfl fun a _ => ?_
    rw [ch_mul, hpow]
  rw [hrew]
  by_cases hz : z = 0
  · subst hz
    have hζ : ζ = 1 := by simp [ζ]
    rw [if_pos rfl, hζ]
    simp
  · rw [if_neg hz]
    have hζne : ζ ≠ 1 := by
      intro h1
      have hdvd : mlen k ∣ z.val :=
        (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := z.val) (N := mlen k) (mlen_ne_zero k)).mp
          (by simpa [ζ, mul_assoc, mul_comm, mul_left_comm] using h1)
      have hz0 : z.val = 0 := by
        rcases eq_or_ne z.val 0 with h0 | hne
        · exact h0
        · exfalso; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
      exact hz (Fin.ext hz0)
    rw [geom_sum_eq hζne]
    have hζn : ζ ^ mlen k = 1 := by
      rw [hpow]
      have hm : (mlen k : ℂ) ≠ 0 := by exact_mod_cast mlen_ne_zero k
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (mlen k : ℂ) * (z.val : ℂ) / (mlen k : ℂ) =
          (z.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hm]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I z.val
    rw [hζn, sub_self, zero_div]

private lemma cos_as_ch (k : ℕ) (a : Fin (mlen k)) :
    (Real.cos (2 * Real.pi * (a.val : ℝ) / (mlen k : ℝ)) : ℂ) =
      (ch k a + ch k (-a)) / 2 := by
  rw [ch_neg]
  have h1 : ch k a = Complex.exp ((2 * Real.pi * (a.val : ℝ) / (mlen k : ℝ) : ℝ) * Complex.I) := by
    unfold ch; congr 1; push_cast; ring
  rw [h1, Complex.exp_mul_I]
  simp only [map_add, map_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma kernel_eval {k : ℕ} (hk : 1 ≤ k) (z : Fin (mlen k)) :
    (∑ a : Fin (mlen k), (w k a : ℂ) * ch k (a * z)) =
      (theta k : ℂ) / (mlen k : ℂ) *
        ((if z = 0 then (mlen k : ℂ) else 0) +
          ((if z + 1 = 0 then (mlen k : ℂ) else 0) +
           (if z - 1 = 0 then (mlen k : ℂ) else 0)) / (2 * (ccos k : ℂ))) := by
  have hc : (ccos k : ℂ) ≠ 0 := by exact_mod_cast (ccos_pos hk).ne'
  have hterm : ∀ a : Fin (mlen k), (w k a : ℂ) * ch k (a * z) =
      (theta k : ℂ) / (mlen k : ℂ) *
        (ch k (a * z) + (ch k (a * (z + 1)) + ch k (a * (z - 1))) / (2 * (ccos k : ℂ))) := by
    intro a
    unfold w
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_natCast, cos_as_ch]
    have hp : ch k a * ch k (a * z) = ch k (a * (z + 1)) := by
      rw [← ch_add]; congr 1; rw [mul_add, mul_one, add_comm]
    have hm : ch k (-a) * ch k (a * z) = ch k (a * (z - 1)) := by
      rw [← ch_add]; congr 1; rw [mul_sub, mul_one, sub_eq_add_neg, add_comm]
    rw [← hp, ← hm]
    have hmn : (mlen k : ℂ) ≠ 0 := by exact_mod_cast mlen_ne_zero k
    field_simp [hc, hmn]
  simp_rw [hterm, ← mul_sum, sum_add_distrib, ← sum_div, sum_add_distrib, sum_ch]

private lemma sum_w {k : ℕ} (hk : 1 ≤ k) : ∑ a : Fin (mlen k), w k a = theta k := by
  have h := kernel_eval hk 0
  have h1 : (0 : Fin (mlen k)) + 1 ≠ 0 := by
    intro eq
    rw [zero_add] at eq
    have hval := congrArg Fin.val eq
    have hm : 1 < mlen k := by unfold mlen; omega
    have : NeZero (mlen k) := ⟨mlen_ne_zero k⟩
    rw [Fin.val_one' (mlen k), Fin.val_zero, Nat.mod_eq_of_lt hm] at hval
    exact one_ne_zero hval
  have hneg1 : (0 : Fin (mlen k)) - 1 ≠ 0 := by
    intro eq
    apply h1
    rw [zero_add]
    rw [zero_sub, neg_eq_zero] at eq
    exact eq
  simp only [mul_zero, ch_zero, mul_one, ↓reduceIte, h1, hneg1, add_zero, zero_div] at h
  have hm : (mlen k : ℂ) ≠ 0 := by exact_mod_cast mlen_ne_zero k
  have h2 : ((∑ a : Fin (mlen k), w k a : ℝ) : ℂ) = (theta k : ℂ) := by
    push_cast
    rw [h]
    field_simp [hm]
  exact_mod_cast h2

private lemma kernel_far {k : ℕ} (hk : 1 ≤ k) {z : Fin (mlen k)}
    (h0 : z ≠ 0) (hp : z ≠ 1) (hm : z ≠ -1) :
    (∑ a : Fin (mlen k), (w k a : ℂ) * ch k (a * z)) = 0 := by
  have h := kernel_eval hk z
  have hp' : z + 1 ≠ 0 := by
    intro eq; apply hm; exact eq_neg_of_add_eq_zero_left eq
  have hm' : z - 1 ≠ 0 := by
    intro eq; apply hp; exact sub_eq_zero.mp eq
  simp only [h0, hp', hm', ↓reduceIte, add_zero, zero_div, mul_zero] at h
  exact h

private lemma cycleGraph_far {k : ℕ} (hk : 1 ≤ k) (a b : Fin (mlen k))
    (hne : a ≠ b) (hnadj : ¬(cycleGraph (mlen k)).Adj a b) :
    a - b ≠ 0 ∧ a - b ≠ 1 ∧ a - b ≠ -1 := by
  cases k with
  | zero => omega
  | succ k' =>
    refine ⟨sub_ne_zero.mpr hne, ?_, ?_⟩
    · intro h1
      apply hnadj
      change (cycleGraph ((2 * k' + 1) + 2)).Adj a b
      rw [cycleGraph_adj]
      left
      exact h1
    · intro hm1
      apply hnadj
      change (cycleGraph ((2 * k' + 1) + 2)).Adj a b
      rw [cycleGraph_adj]
      right
      rw [← neg_sub, hm1, neg_neg]

private lemma tone_difference (k : ℕ) {n : ℕ} (s x y : Fin n → Fin (mlen k)) :
    tone k s x * conj (tone k s y) = ∏ i : Fin n, ch k (s i * (x i - y i)) := by
  unfold tone
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_sub, ch_sub]

private lemma amplitude_zero (k : ℕ) {n : ℕ} (C : Finset (Fin n → Fin (mlen k))) :
    amplitude k C 0 = (C.card : ℂ) := by
  unfold amplitude tone
  simp [ch_zero]

private lemma mass_nonneg {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (s : Fin n → Fin (mlen k)) :
    0 ≤ mass k s :=
  prod_nonneg fun i _ => w_nonneg hk (s i)

private lemma mass_zero {k : ℕ} (hk : 1 ≤ k) {n : ℕ} :
    mass k (0 : Fin n → Fin (mlen k)) = 1 := by
  unfold mass
  simp [w_zero hk]

private lemma spectral_marginal {k : ℕ} (hk : 1 ≤ k) {n r : ℕ}
    (C : Finset (Fin n → Fin (mlen k))) (safe : robust (cycleGraph (mlen k)) r C)
    (T : Finset (Fin n)) (small : T.card ≤ r) (f : Fin n → Fin (mlen k) → ℝ)
    (base : ∀ i, i ∉ T → f i = w k) :
    (∑ s : Fin n → Fin (mlen k), (∏ i, f i (s i)) * Complex.normSq (amplitude k C s)) =
      (C.card : ℝ) * ∏ i, ∑ a : Fin (mlen k), f i a := by
  let ker (i : Fin n) (z : Fin (mlen k)) : ℂ := ∑ a : Fin (mlen k), (f i a : ℂ) * ch k (a * z)
  have expand' (x y : Fin n → Fin (mlen k)) :
      (∏ i, ker i (x i - y i)) =
        ∑ s : Fin n → Fin (mlen k), ((∏ i, f i (s i) : ℝ) : ℂ) * (tone k s x * conj (tone k s y)) := by
    simp only [ker, Fintype.prod_sum]
    apply sum_congr rfl; intro s _
    rw [prod_mul_distrib, tone_difference]
    simp
  have diagonal (x y : Fin n → Fin (mlen k)) (hx : x ∈ C) (hy : y ∈ C) :
      (∏ i, ker i (x i - y i)) = if x = y then ((∏ i, ∑ a : Fin (mlen k), f i a : ℝ) : ℂ) else 0 := by
    by_cases eq : x = y
    · subst y; simp [ker, ch_zero]
    · rw [if_neg eq]
      obtain ⟨i, inside, out⟩ : ∃ i, i ∈ separating (cycleGraph (mlen k)) x y ∧ i ∉ T := by
        by_contra! subset
        exact (not_le.mpr (safe x hx y hy eq)) ((card_le_card subset).trans small)
      have hinside' : x i ≠ y i ∧ ¬(cycleGraph (mlen k)).Adj (x i) (y i) := by
        simpa [separating] using inside
      obtain ⟨hne, hnadj⟩ := hinside'
      obtain ⟨h0, hp, hm⟩ := cycleGraph_far hk (x i) (y i) hne hnadj
      apply prod_eq_zero (mem_univ i)
      dsimp only [ker]
      rw [base i out]
      exact kernel_far hk h0 hp hm
  have all : (∑ x ∈ C, ∑ y ∈ C, ∏ i, ker i (x i - y i)) =
      (C.card : ℂ) * ((∏ i, ∑ a : Fin (mlen k), f i a : ℝ) : ℂ) := by
    calc _ = ∑ x ∈ C, ∑ y ∈ C, if x = y then ((∏ i, ∑ a : Fin (mlen k), f i a : ℝ) : ℂ) else 0 :=
          sum_congr rfl fun x hx => sum_congr rfl fun y hy => diagonal x y hx hy
      _ = _ := by simp
  have regroup : (∑ x ∈ C, ∑ y ∈ C, ∏ i, ker i (x i - y i)) =
      ∑ s : Fin n → Fin (mlen k),
        ((∏ i, f i (s i) : ℝ) : ℂ) * (amplitude k C s * conj (amplitude k C s)) := by
    simp_rw [expand']
    calc _ = ∑ x ∈ C, ∑ s : Fin n → Fin (mlen k), ∑ y ∈ C,
            ((∏ i, f i (s i) : ℝ) : ℂ) * (tone k s x * conj (tone k s y)) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ s : Fin n → Fin (mlen k), ∑ x ∈ C, ∑ y ∈ C,
            ((∏ i, f i (s i) : ℝ) : ℂ) * (tone k s x * conj (tone k s y)) := sum_comm
      _ = _ := by
          apply sum_congr rfl; intro s _
          simp only [amplitude, map_sum, sum_mul, mul_sum]; exact sum_comm
  have val := regroup.symm.trans all
  simp_rw [Complex.mul_conj] at val
  exact_mod_cast val

private lemma feature_mean {k : ℕ} (hk : 1 ≤ k) :
    (∑ a : Fin (mlen k), w k a * zeroFeature k a) = 0 := by
  simp [zeroFeature, mul_sub, mul_ite, sum_sub_distrib, w_zero hk, sum_w hk]

private lemma feature_variance {k : ℕ} (hk : 1 ≤ k) :
    (∑ a : Fin (mlen k), w k a * (zeroFeature k a) ^ 2) = theta k * (theta k - 1) := by
  have e (a : Fin (mlen k)) : w k a * (zeroFeature k a) ^ 2 =
      (theta k - 2) * (w k a * zeroFeature k a) + (theta k - 1) * w k a := by
    by_cases z : a = 0 <;> simp [zeroFeature, z] <;> ring
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, feature_mean hk, sum_w hk]
  ring

private lemma erasure_orthogonal {k : ℕ} (hk : 1 ≤ k) {n r : ℕ}
    (C : Finset (Fin n → Fin (mlen k))) (safe : robust (cycleGraph (mlen k)) r C)
    (S T : Finset (Fin n)) (small : (S ∪ T).card ≤ r) :
    (∑ s : Fin n → Fin (mlen k), spectralPower k C s * (erasureFeature k S s * erasureFeature k T s)) =
      if S = T then (C.card : ℝ) * (theta k) ^ n * (theta k - 1) ^ S.card else 0 := by
  let factor (Q : Finset (Fin n)) (i : Fin n) (a : Fin (mlen k)) : ℝ :=
    if i ∈ Q then zeroFeature k a else 1
  let f (i : Fin n) (a : Fin (mlen k)) : ℝ := w k a * (factor S i a * factor T i a)
  have same (Q : Finset (Fin n)) (s : Fin n → Fin (mlen k)) :
      (∏ i, factor Q i (s i)) = erasureFeature k Q s := by
    simp [factor, erasureFeature]
  have val (s : Fin n → Fin (mlen k)) :
      spectralPower k C s * (erasureFeature k S s * erasureFeature k T s) =
        (∏ i, f i (s i)) * Complex.normSq (amplitude k C s) := by
    simp only [spectralPower, f, prod_mul_distrib, same, mass]; ring
  simp_rw [val]
  rw [spectral_marginal hk C safe (S ∪ T) small f (by
    intro i hi; funext a
    obtain ⟨hs, ht⟩ := not_or.mp (fun h => hi (mem_union.mpr h))
    simp [f, factor, hs, ht])]
  by_cases eq : S = T
  · subst T; rw [if_pos rfl]
    have one (i : Fin n) : (∑ a : Fin (mlen k), f i a) =
        theta k * (if i ∈ S then theta k - 1 else 1) := by
      by_cases h : i ∈ S
      · simpa [f, factor, h, pow_two] using feature_variance hk
      · simp [f, factor, h, sum_w hk]
    simp_rw [one]; rw [prod_mul_distrib]
    have onSet : (∏ i : Fin n, if i ∈ S then theta k - 1 else 1) = (theta k - 1) ^ S.card := by
      simp
    rw [onSet]; simp [mul_assoc]
  · rw [if_neg eq]
    obtain ⟨i, diff⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! every; exact eq (ext every)
    have zero : (∑ a : Fin (mlen k), f i a) = 0 := by
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [f, factor, feature_mean hk]
    rw [prod_eq_zero (mem_univ i) zero, mul_zero]

private lemma weighted_support_bound {k : ℕ} (hk : 4 ≤ k) {n r : ℕ}
    (C : Finset (Fin n → Fin (mlen k))) (safe : robust (cycleGraph (mlen k)) r C)
    (B : Finset (Finset (Fin n))) (empty : ∅ ∈ B) (fits : ∀ S ∈ B, ∀ T ∈ B, (S ∪ T).card ≤ r) :
    (C.card : ℝ) * (∑ S ∈ B, (theta k - 1) ^ S.card) ≤ (theta k) ^ n := by
  have hk1 : 1 ≤ k := by omega
  let D := ∑ S ∈ B, (theta k - 1) ^ S.card
  let F (s : Fin n → Fin (mlen k)) := ∑ S ∈ B, erasureFeature k S s
  have positive : 0 < theta k - 1 := by linarith [theta_ge_four hk]
  have dp : 0 < D := by
    have h := single_le_sum (f := fun S : Finset (Fin n) => (theta k - 1) ^ S.card)
      (fun S _ => pow_nonneg positive.le S.card) empty
    simpa [D] using (lt_of_lt_of_le (by simp : (0 : ℝ) < (theta k - 1) ^ (∅ : Finset (Fin n)).card) h)
  have atZero : F 0 = D := by simp [F, D, erasureFeature, zeroFeature]
  have powerZero : spectralPower k C 0 = (C.card : ℝ) ^ 2 := by
    simp [spectralPower, mass_zero hk1, amplitude_zero, sq]
  have nonneg (s : Fin n → Fin (mlen k)) : 0 ≤ spectralPower k C s :=
    mul_nonneg (mass_nonneg hk1 s) (Complex.normSq_nonneg _)
  have value : (∑ s : Fin n → Fin (mlen k), spectralPower k C s * (F s) ^ 2) =
      (C.card : ℝ) * (theta k) ^ n * D := by
    calc _ = ∑ s : Fin n → Fin (mlen k), ∑ S ∈ B, ∑ T ∈ B,
            spectralPower k C s * (erasureFeature k S s * erasureFeature k T s) := by
          simp only [F, pow_two, sum_mul, mul_sum]
          apply sum_congr rfl; intro s _; apply sum_congr rfl; intro S _
          apply sum_congr rfl; intro T _; ring
      _ = ∑ S ∈ B, ∑ T ∈ B, ∑ s : Fin n → Fin (mlen k),
            spectralPower k C s * (erasureFeature k S s * erasureFeature k T s) := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ S ∈ B, ∑ T ∈ B, if S = T then (C.card : ℝ) * (theta k) ^ n * (theta k - 1) ^ S.card else 0 := by
          apply sum_congr rfl; intro S hS; apply sum_congr rfl; intro T hT
          exact erasure_orthogonal hk1 C safe S T (fits S hS T hT)
      _ = _ := by simp [D, mul_sum]
  have hpeak := single_le_sum (f := fun s : Fin n → Fin (mlen k) => spectralPower k C s * (F s) ^ 2)
    (fun s _ => mul_nonneg (nonneg s) (sq_nonneg _)) (mem_univ (0 : Fin n → Fin (mlen k)))
  rw [atZero, powerZero, value] at hpeak
  by_cases emptyC : C.card = 0
  · simp [emptyC, (theta_pos hk1).le]
  · have cpos : (0 : ℝ) < C.card := by exact_mod_cast Nat.pos_of_ne_zero emptyC
    have product : ((C.card : ℝ) * D) * ((C.card : ℝ) * D) ≤ ((C.card : ℝ) * D) * (theta k) ^ n := by
      nlinarith only [hpeak]
    exact le_of_mul_le_mul_left product (mul_pos cpos dp)

private lemma weighted_erasure_bound {k : ℕ} (hk : 4 ≤ k) {n t : ℕ}
    (C : Finset (Fin n → Fin (mlen k))) (safe : robust (cycleGraph (mlen k)) (2 * t) C) :
    (C.card : ℝ) * (∑ j ∈ range (t + 1), (n.choose j : ℝ) * (theta k - 1) ^ j) ≤ (theta k) ^ n := by
  let B := (univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ t
  have bound := weighted_support_bound hk C safe B (by simp [B]) (by
    intro S hs T ht
    have a := (mem_filter.mp hs).2; have b := (mem_filter.mp ht).2
    exact (card_union_le S T).trans (by omega))
  have maps (S) (hs : S ∈ B) : S.card ∈ range (t + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  have eq : (∑ S ∈ B, (theta k - 1) ^ S.card) =
      ∑ j ∈ range (t + 1), (n.choose j : ℝ) * (theta k - 1) ^ j := by
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl; intro j hj
    have fiber : B.filter (fun S => S.card = j) = (univ : Finset (Fin n)).powersetCard j := by
      ext S; have small : j ≤ t := Nat.le_of_lt_succ (mem_range.mp hj)
      simp [B, mem_powersetCard]; omega
    calc _ = ∑ _S ∈ B.filter (fun S => S.card = j), (theta k - 1) ^ j :=
          sum_congr rfl fun S hs => by rw [(mem_filter.mp hs).2]
      _ = _ := by simp [fiber]
  rwa [← eq]

private lemma block_choose (m h s : ℕ) : (m.choose h) ^ s ≤ (m * s).choose (h * s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ, Nat.add_choose_eq]
    apply (Nat.mul_le_mul_right _ ih).trans
    exact single_le_sum (f := fun ij : ℕ × ℕ => (m * s).choose ij.1 * m.choose ij.2)
      (fun _ _ => Nat.zero_le _) (show (h * s, h) ∈ antidiagonal (h * s + h) by simp)

/-- Universal exponential erasure packing bound for every odd cycle `C_{2k+1}` with `k ≥ 4`. -/
theorem universal_erasure_packing (k : ℕ) (hk : 4 ≤ k) :
    ∃ q : ℝ, 0 < q ∧ q < lovaszThetaOddCycle (2 * k + 1) ∧
      ∀ n : ℕ, 400 ∣ n → 400 ≤ n → ∀ B : Finset (Fin n → Fin (2 * k + 1)),
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
          n / 200 < (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph (2 * k + 1)).Adj (x i) (y i))).card) →
        (3 : ℝ) ^ (n / 400) * B.card ≤ q ^ n := by
  have hk1 : 1 ≤ k := by omega
  let r : ℝ := ((400 : ℝ) ^ (1 / 400 : ℝ))⁻¹
  let q : ℝ := theta k * r
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp [r]
    rw [inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hth_pos : 0 < theta k := theta_pos hk1
  refine ⟨q, mul_pos hth_pos hr_pos, ?_, ?_⟩
  · change theta k * r < theta k
    nlinarith
  · intro n hdiv hlarge B hsep
    obtain ⟨s, rfl⟩ := hdiv
    have hs : 0 < s := by omega
    have hdiv200 : 400 * s / 200 = 2 * s := by omega
    have hdiv400 : 400 * s / 400 = s := by omega
    rw [hdiv200] at hsep
    rw [hdiv400]
    have hsafe : robust (cycleGraph (mlen k)) (2 * s) B := by
      intro x hx y hy hne
      have h := hsep x hx y hy hne
      convert h using 2
      ext i
      simp [separating]
    have hbound := weighted_erasure_bound hk (t := s) B hsafe
    have hch : ((400 : ℝ) ^ s) ≤ ((400 * s).choose s : ℝ) := by
      have hc1 : (400 : ℕ).choose 1 = 400 := Nat.choose_one_right 400
      have hbc := block_choose 400 1 s
      rw [hc1, one_mul] at hbc
      exact_mod_cast hbc
    have hth3 : (3 : ℝ) ≤ theta k - 1 := by linarith [theta_ge_four hk]
    have hterm_le : (400 : ℝ) ^ s * (3 : ℝ) ^ s ≤
        ∑ j ∈ range (s + 1), ((400 * s).choose j : ℝ) * (theta k - 1) ^ j := by
      have hterm1 : (400 : ℝ) ^ s * (3 : ℝ) ^ s ≤ ((400 * s).choose s : ℝ) * (theta k - 1) ^ s :=
        mul_le_mul hch (pow_le_pow_left₀ (by norm_num) hth3 s) (by positivity) (by positivity)
      exact hterm1.trans (single_le_sum
        (f := fun j => ((400 * s).choose j : ℝ) * (theta k - 1) ^ j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        (by simp))
    have hB : (B.card : ℝ) * ((400 : ℝ) ^ s * (3 : ℝ) ^ s) ≤ (theta k) ^ (400 * s) :=
      (mul_le_mul_of_nonneg_left hterm_le (Nat.cast_nonneg _)).trans hbound
    have hr400 : r ^ 400 = (400 : ℝ)⁻¹ := by
      dsimp [r]
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 400)]
      norm_num
    have hqpow : q ^ (400 * s) = (theta k) ^ (400 * s) / (400 : ℝ) ^ s := by
      dsimp [q]
      rw [mul_pow, pow_mul r 400 s, hr400, inv_pow, div_eq_mul_inv]
    rw [hqpow, le_div_iff₀ (by positivity)]
    linarith

/-- Every balanced word over an odd alphabet `Fin (2k+1)` has zero checksum. -/
theorem checksum_balanced {k n l : ℕ} (x : Fin n → Fin (2 * k + 1))
    (h : ∀ s, (univ.filter (fun i => x i = s)).card = l) : ∑ i, x i = 0 := by
  have eq : (∑ s : Fin (2 * k + 1), ∑ i : Fin n, if x i = s then s else 0) = ∑ i, x i := by
    rw [sum_comm]; simp
  rw [← eq]
  simp_rw [sum_ite, sum_const_zero, add_zero, sum_const, h]
  rw [← smul_sum]
  have hsum_zero : (∑ s : Fin (2 * k + 1), s) = 0 := by
    let S : Fin (2 * k + 1) := ∑ s : Fin (2 * k + 1), s
    have hneg : ∑ s : Fin (2 * k + 1), (-s) = S := by
      dsimp only [S]
      exact Equiv.sum_comp (Equiv.neg (Fin (2 * k + 1))) (fun s => s)
    have h2S : S + S = 0 := by
      calc S + S = (∑ s : Fin (2 * k + 1), s) + (∑ s : Fin (2 * k + 1), (-s)) := by rw [hneg]
        _ = ∑ s : Fin (2 * k + 1), (s + (-s)) := (sum_add_distrib).symm
        _ = 0 := by simp
    have hmod : (S.val + S.val) % (2 * k + 1) = 0 := by
      have h := congrArg Fin.val h2S
      rw [Fin.val_add, Fin.val_zero] at h
      exact h
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hlt : S.val < 2 * k + 1 := S.isLt
    have hq0 : q = 0 := by
      rcases q with _ | _ | q'
      · rfl
      · omega
      · nlinarith
    have h0 : S.val = 0 := by rw [hq0, mul_zero] at hq; omega
    exact Fin.ext h0
  rw [hsum_zero, smul_zero]

private lemma greedy_packing {V : Type*} [DecidableEq V] (C : Finset V)
    (near : V → V → Prop) [DecidableRel near] (refl : ∀ x, near x x)
    (symm : ∀ {x y}, near x y → near y x) (T : ℕ) (E : Finset V)
    (inside : E ⊆ C) (small : ∀ x ∈ E, (C.filter (near x)).card ≤ T) :
    ∃ B ⊆ E, (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬near x y) ∧ E.card ≤ T * B.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | present
    · exact ⟨∅, Subset.rfl, fun x hx => False.elim ((Finset.notMem_empty x) hx), by simp⟩
    obtain ⟨x, hx⟩ := present
    let D := E.filter (near x)
    have sub : D ⊆ E := filter_subset _ _
    have here : x ∈ D := mem_filter.mpr ⟨hx, refl x⟩
    let F := E \ D
    have cut : F ⊂ E := sdiff_ssubset sub ⟨x, here⟩
    have fe : F ⊆ E := sdiff_subset
    obtain ⟨B, hB, sep, size⟩ := ih F cut (fun _ h => inside (fe h)) (fun y hy => small y (fe hy))
    have far (y : V) (hy : y ∈ B) : ¬near x y := by
      have h := mem_sdiff.mp (hB hy)
      exact fun hxy => h.2 (mem_filter.mpr ⟨h.1, hxy⟩)
    have notB : x ∉ B := fun h => far x h (refl x)
    have bound : D ⊆ C.filter (near x) := fun y hy =>
      mem_filter.mpr ⟨inside (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
    refine ⟨insert x B, insert_subset hx (fun y hy => fe (hB hy)), ?_, ?_⟩
    · intro u hu v hv ne
      rcases mem_insert.mp hu with eq | hu
      · subst u; rcases mem_insert.mp hv with eq | hv
        · subst v; exact False.elim (ne rfl)
        · exact far _ hv
      · rcases mem_insert.mp hv with eq | hv
        · subst v; exact fun h => far _ hu (symm h)
        · exact sep _ hu _ hv ne
    · rw [card_insert_of_notMem notB, Nat.mul_add, Nat.mul_one, ← card_sdiff_add_card_eq_card sub]
      exact Nat.add_le_add size ((card_le_card bound).trans (small x hx))

private lemma exists_reserve {a a' : ℝ} (ha : 0 < a) (hlt : a < a') :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ n : ℕ, L ∣ n → L ≤ n →
      2 * (4 : ℝ) ^ (n / L) * a ^ n ≤ a' ^ n := by
  have hratio : 1 < a' / a := (one_lt_div ha).mpr hlt
  obtain ⟨L0, hL0⟩ := pow_unbounded_of_one_lt (8 : ℝ) hratio
  let L := max L0 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hblock : (8 : ℝ) ≤ (a' / a) ^ L :=
    hL0.le.trans (pow_le_pow_right₀ hratio.le (le_max_left _ _))
  refine ⟨L, hL1, ?_⟩
  intro n hdiv hlarge
  obtain ⟨s, rfl⟩ := hdiv
  have hs : 1 ≤ s := Nat.pos_of_ne_zero (by rintro rfl; simp at hlarge; omega)
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < L)]
  have hbase : 2 * (4 : ℝ) ^ s ≤ (8 : ℝ) ^ s := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs)) (by positivity)
  have hpow : 2 * (4 : ℝ) ^ s ≤ (a' / a) ^ (L * s) := by
    rw [pow_mul]
    exact hbase.trans (pow_le_pow_left₀ (by norm_num) hblock s)
  rw [div_pow, le_div_iff₀ (pow_pos ha _)] at hpow
  exact hpow

private lemma forbidden_dist_ne_zero {k : ℕ} (hk : 4 ≤ k) (r : Fin (k - 1)) :
    Fin.ofNat (2 * k + 1) (r.val + 2) ≠ 0 := by
  intro eq
  have hval := congrArg Fin.val eq
  simp only [Fin.val_ofNat, Fin.val_zero] at hval
  have hlt : r.val + 2 < 2 * k + 1 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hval
  omega

end

/-- Adaptive forbidden-distance packing bound at separating radius `n / 3` for every odd cycle
`C_{2k+1}` with `k ≥ 4`. Each word prescribes one forbidden non-edge cyclic distance in
`{2, ..., k}` at every coordinate. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ a : ℝ, 0 < a ∧ a < lovaszThetaOddCycle (2 * k + 1) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ B : Finset (Fin (3 * m) → Fin (2 * k + 1)),
      ∀ t : (Fin (3 * m) → Fin (2 * k + 1)) → Fin (3 * m) → Fin (k - 1),
      (let ok := fun (x y : Fin (3 * m) → Fin (2 * k + 1)) =>
         ∀ i, let f : Fin (2 * k + 1) := Fin.ofNat (2 * k + 1) ((t x i).val + 2)
              x i - y i ≠ f ∧ x i - y i ≠ -f
       ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬(ok x y ∧ ok y x ∧
         (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph (2 * k + 1)).Adj (x i) (y i))).card ≤ m)) →
      (B.card : ℝ) ≤ 2 * a ^ (3 * m)

/-- Exponential upper bound for balanced, checksum-zero, erasure-concentrated codes in
`C_{2k+1}^⊠((2k+1) * j!)` (`k ≥ 4`) where, outside an exponentially small exceptional set,
every word has exponentially many close neighbours for every forbidden-distance prescription. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ L : ℕ, 1 ≤ L → ∃ b : ℝ, 0 < b ∧ b < lovaszThetaOddCycle (2 * k + 1) ∧
    ∀ J : ℕ, ∃ j ≥ J, ∀ C : Finset (Fin ((2 * k + 1) * j.factorial) → Fin (2 * k + 1)),
      (strongPow (cycleGraph (2 * k + 1)) ((2 * k + 1) * j.factorial)).IsIndepSet (C : Set _) →
      (∀ x ∈ C, ∀ s, (univ.filter (fun i => x i = s)).card = j.factorial) →
      (∀ x ∈ C, ∑ i, x i = 0) →
      (let n := (2 * k + 1) * j.factorial
       let dist := fun (x y : Fin n → Fin (2 * k + 1)) =>
         (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph (2 * k + 1)).Adj (x i) (y i))).card
       3 ^ (n / 400) * (C.filter (fun x => (C.filter (fun y => dist x y ≤ n / 200)).card
         ≤ 2 ^ (n / 400))).card ≤ 2 ^ (n / 400) * C.card) →
      (let n := (2 * k + 1) * j.factorial
       let row := fun (x : Fin n → Fin (2 * k + 1)) (t : Fin n → Fin (k - 1)) =>
         C.filter (fun y =>
           (∀ i, let f : Fin (2 * k + 1) := Fin.ofNat (2 * k + 1) ((t i).val + 2)
                 x i - y i ≠ f ∧ x i - y i ≠ -f) ∧
           (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph (2 * k + 1)).Adj (x i) (y i))).card ≤ n / 3)
       2 ^ (n / L) * (C.filter (fun x => ∃ t, (row x t).card ≤ 2 ^ (n / L))).card ≤ C.card) →
      (C.card : ℝ) ≤ b ^ ((2 * k + 1) * j.factorial)

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2.H2 := by
  intro hpack hdense k hk
  obtain ⟨q, hqp, hqt, herase⟩ := universal_erasure_packing k hk
  obtain ⟨a, hap, hat, hadap⟩ := hpack k hk
  let a' : ℝ := (a + lovaszThetaOddCycle (2 * k + 1)) / 2
  have ha'p : 0 < a' := by dsimp [a']; linarith
  have ha_lt_a' : a < a' := by dsimp [a']; linarith
  have ha't : a' < lovaszThetaOddCycle (2 * k + 1) := by dsimp [a']; linarith
  obtain ⟨L, hL1, hres⟩ := exists_reserve hap ha_lt_a'
  obtain ⟨b, hbp, hbt, hbound⟩ := hdense k hk L hL1
  let Bnd : ℝ := max (max q a') b
  have hBp : 0 < Bnd := hqp.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hBt : Bnd < lovaszThetaOddCycle (2 * k + 1) := max_lt (max_lt hqt ha't) hbt
  refine ⟨Bnd, hBp, hBt, ?_⟩
  intro J
  obtain ⟨j, hj, hrestr⟩ := hbound (max (max J 400) (3 * L))
  refine ⟨j, (le_max_left _ _).trans ((le_max_left _ _).trans hj), ?_⟩
  intro C hind hbal
  let n : ℕ := (2 * k + 1) * j.factorial
  have hj400 : 400 ≤ j := (le_max_right _ _).trans ((le_max_left _ _).trans hj)
  have hj3L : 3 * L ≤ j := (le_max_right _ _).trans hj
  have hdvd (d : ℕ) (hdp : 0 < d) (hdj : d ≤ j) : d ∣ n :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hdp hdj) _
  have hdiv400 : 400 ∣ n := hdvd 400 (by decide) hj400
  have hlarge400 : 400 ≤ n :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.factorial_pos _)) hdiv400
  have hdiv3L : 3 * L ∣ n := hdvd (3 * L) (by omega) hj3L
  have hdiv3 : 3 ∣ n := dvd_trans (dvd_mul_right 3 L) hdiv3L
  have hdivL : L ∣ n := dvd_trans (dvd_mul_left L 3) hdiv3L
  have hlargeL : L ≤ n :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.factorial_pos _)) hdivL
  by_cases hlowq : (C.card : ℝ) ≤ q ^ n
  · exact hlowq.trans (pow_le_pow_left₀ hqp.le ((le_max_left _ _).trans (le_max_left _ _)) _)
  by_cases hlowa' : (C.card : ℝ) ≤ a' ^ n
  · exact hlowa'.trans (pow_le_pow_left₀ ha'p.le ((le_max_right _ _).trans (le_max_left _ _)) _)
  -- Step 1: Derive erasure concentration from universal_erasure_packing + greedy_packing
  let dist := fun (x y : Fin n → Fin (2 * k + 1)) =>
    (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph (2 * k + 1)).Adj (x i) (y i))).card
  have hdist_sym : ∀ x y : Fin n → Fin (2 * k + 1), dist y x = dist x y := by
    intro x y
    unfold dist
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [ne_comm, adj_comm]
  have herase_conc : 3 ^ (n / 400) * (C.filter (fun x => (C.filter (fun y => dist x y ≤ n / 200)).card
      ≤ 2 ^ (n / 400))).card ≤ 2 ^ (n / 400) * C.card := by
    let near1 := fun (x y : Fin n → Fin (2 * k + 1)) => dist x y ≤ n / 200
    have hdiag1 (x) : near1 x x := by simp [near1, dist]
    have hsym1 {x y} (h : near1 x y) : near1 y x := by simpa [near1, hdist_sym] using h
    let E1 := C.filter (fun x => (C.filter (near1 x)).card ≤ 2 ^ (n / 400))
    obtain ⟨B1, _, hsep1, hcnt1⟩ := greedy_packing C near1 hdiag1 (fun h => hsym1 h)
      (2 ^ (n / 400)) E1 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    have hS1 : (3 : ℝ) ^ (n / 400) * B1.card ≤ C.card :=
      (herase n hdiv400 hlarge400 B1 (fun x hx y hy hne =>
        lt_of_not_ge (hsep1 x hx y hy hne))).trans (le_of_not_ge hlowq)
    have hS1n : 3 ^ (n / 400) * B1.card ≤ C.card := by exact_mod_cast hS1
    exact (Nat.mul_le_mul_left (3 ^ (n / 400)) hcnt1).trans (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hS1n)
  -- Step 2: Derive local density under every prescription from H1 + greedy_packing + reserve
  let ok := fun (t : Fin n → Fin (k - 1)) (x y : Fin n → Fin (2 * k + 1)) =>
    ∀ i, let f : Fin (2 * k + 1) := Fin.ofNat (2 * k + 1) ((t i).val + 2)
         x i - y i ≠ f ∧ x i - y i ≠ -f
  let row := fun (x : Fin n → Fin (2 * k + 1)) (t : Fin n → Fin (k - 1)) =>
    C.filter (fun y => ok t x y ∧ dist x y ≤ n / 3)
  have hlocal_dense : 2 ^ (n / L) * (C.filter (fun x => ∃ t, (row x t).card ≤ 2 ^ (n / L))).card ≤ C.card := by
    let T := 2 ^ (n / L)
    let E2 := C.filter (fun x => ∃ t, (row x t).card ≤ T)
    let t := fun x => if h : ∃ p, (row x p).card ≤ T then Classical.choose h else fun _ => ⟨0, by omega⟩
    let near2 := fun x y => ok (t x) x y ∧ ok (t y) y x ∧ dist x y ≤ n / 3
    have hdiag2 (x) : near2 x x := by
      refine ⟨?_, ?_, by simp [dist]⟩
      · intro i
        have hnz := forbidden_dist_ne_zero hk (t x i)
        simp only [sub_self]
        exact ⟨hnz.symm, fun h => hnz (neg_eq_zero.mp h.symm)⟩
      · intro i
        have hnz := forbidden_dist_ne_zero hk (t x i)
        simp only [sub_self]
        exact ⟨hnz.symm, fun h => hnz (neg_eq_zero.mp h.symm)⟩
    have hsym2 {x y} (h : near2 x y) : near2 y x := ⟨h.2.1, h.1, hdist_sym x y ▸ h.2.2⟩
    have hdeg2 (x) (hx : x ∈ E2) : (C.filter (near2 x)).card ≤ T := by
      have hgood := (mem_filter.mp hx).2
      have hprice : (row x (t x)).card ≤ T := by
        simpa only [t, dif_pos hgood] using Classical.choose_spec hgood
      apply (card_le_card ?_).trans hprice
      exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1, (mem_filter.mp hy).2.2.2⟩
    obtain ⟨B2, _, hsep2, hcnt2⟩ := greedy_packing C near2 hdiag2 (fun h => hsym2 h)
      T E2 (filter_subset _ _) hdeg2
    have hB2_cap : (B2.card : ℝ) ≤ 2 * a ^ n := by
      obtain ⟨m, hm⟩ := hdiv3
      have hm1 : 1 ≤ m := by
        have hn0 : 0 < n := Nat.mul_pos (by omega) (Nat.factorial_pos _)
        omega
      have hcast : ∀ {p : ℕ} (eq : p = 3 * m) (B : Finset (Fin p → Fin (2 * k + 1)))
          (t' : (Fin p → Fin (2 * k + 1)) → Fin p → Fin (k - 1)),
          (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬(
            (∀ i, let f : Fin (2 * k + 1) := Fin.ofNat (2 * k + 1) ((t' x i).val + 2)
                  x i - y i ≠ f ∧ x i - y i ≠ -f) ∧
            (∀ i, let f : Fin (2 * k + 1) := Fin.ofNat (2 * k + 1) ((t' y i).val + 2)
                  y i - x i ≠ f ∧ y i - x i ≠ -f) ∧
            (univ.filter (fun i => x i ≠ y i ∧ ¬(cycleGraph (2 * k + 1)).Adj (x i) (y i))).card ≤ p / 3)) →
          (B.card : ℝ) ≤ 2 * a ^ p := by
        intro p eq B t' hsep
        subst eq
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hsep
        exact hadap m hm1 B t' hsep
      exact hcast hm B2 t hsep2
    have hcnt2R : (E2.card : ℝ) ≤ (T : ℝ) * B2.card := by exact_mod_cast hcnt2
    have htightR : (T : ℝ) * E2.card ≤ C.card := calc
      (T : ℝ) * E2.card ≤ (T : ℝ) * ((T : ℝ) * B2.card) :=
        mul_le_mul_of_nonneg_left hcnt2R (Nat.cast_nonneg _)
      _ ≤ (T : ℝ) * ((T : ℝ) * (2 * a ^ n)) := by gcongr
      _ = 2 * (4 : ℝ) ^ (n / L) * a ^ n := by
        simp only [T, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        ring
      _ ≤ a' ^ n := hres n hdivL hlargeL
      _ ≤ C.card := le_of_not_ge hlowa'
    exact_mod_cast htightR
  -- Step 3: Apply H2 using checksum_balanced + erasure concentration + local density
  have hsum0 : ∀ x ∈ C, ∑ i, x i = 0 := fun x hx => checksum_balanced x (hbal x hx)
  exact (hrestr C hind hbal hsum0 herase_conc hlocal_dense).trans
    (pow_le_pow_left₀ hbp.le (le_max_right _ _) _)

end OMA.R_itp_shannon_capacity_c7_R2_H2_R1
