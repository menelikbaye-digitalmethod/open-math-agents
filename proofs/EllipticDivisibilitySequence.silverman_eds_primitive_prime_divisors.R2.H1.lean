import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R2

-- Step EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R2.H1: hypothesis H1 of reduction EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R2
-- Credit: @dicksonsam

/-!
# Ward's rank of apparition and p-adic valuation lifting for elliptic divisibility sequences

For a normalized elliptic divisibility sequence `W : ℤ → ℤ` with `W 1 = 1` and `W n ≠ 0`
for all `n ≠ 0`, let `S` consist of `2` and the prime divisors of `W 2` and `W 3`.
For every prime `p ∉ S`:

1. No two consecutive terms `W m, W (m + 1)` (`m : ℕ`) are both divisible by `p`
   (by induction using the elliptic relation at `(m, 2, 1)`).
2. Consequently, if `p` divides some positive-index term, the least such index `r > 0`
   is the rank of apparition: `p ∣ (W n).natAbs ↔ r ∣ n` for all `n > 0`.
3. For any `m > 0` with `p ∣ (W m).natAbs`, writing `W (k * m) = W m * v k` and
   `lam = -(W (m + 1) * W (m - 1))` in `ZMod (p ^ 2)`, the elliptic relations yield
   `W (k * m + 1) * W (k * m - 1) = -lam ^ (k ^ 2)` and `(v 2) ^ 2 = 4 * lam ^ 3` in
   `ZMod (p ^ 2)`. Setting `c = v 2 / (2 * lam)` gives `c ^ 2 = lam` and
   `c * v k = k * c ^ (k ^ 2)` in `ZMod (p ^ 2)` for every `k : ℕ`, by strong induction
   using step 1 when `p ∤ k - 1` and step 2 when `p ∣ k - 1`. Evaluating at any prime `q`
   gives `v_p(W (m * q)) ≤ v_p(W m) + v_p(q)`.
-/

namespace OMA.WardEDS

open EllipticDivisibilitySequence

private lemma rel_one {W : ℤ → ℤ} (hseq : IsEllipticSequence W) (h1 : W 1 = 1) (a b : ℤ) :
    W (a + b) * W (a - b) - W (a + 1) * W (a - 1) * W b ^ 2 +
      W (b + 1) * W (b - 1) * W a ^ 2 = 0 := by
  have h := hseq a b 1
  simp only [IsEllipticNet.rel, add_zero, h1] at h
  linear_combination h

private lemma w_zero {W : ℤ → ℤ} (hseq : IsEllipticSequence W)
    (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0) : W 0 = 0 := by
  have h := hseq 1 1 0
  simp only [IsEllipticNet.rel, add_zero, sub_self] at h
  have h2 : W 2 * W 0 ^ 3 = 0 := by
    have heq : (1 : ℤ) + 1 = 2 := by norm_num
    have hsub : (1 : ℤ) - 0 = 1 := by norm_num
    rw [heq, hsub] at h
    linear_combination h
  rcases mul_eq_zero.mp h2 with h20 | h03
  · exact (hnz 2 (by decide) h20).elim
  · exact eq_zero_of_pow_eq_zero h03

private lemma w_neg {W : ℤ → ℤ} (hseq : IsEllipticSequence W) (h1 : W 1 = 1)
    (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0) (n : ℤ) : W (-n) = -W n := by
  have h0 : W 0 = 0 := w_zero hseq hnz
  have hm1 : W (-1) = -1 := by
    have h := hseq 1 0 1
    simp only [IsEllipticNet.rel, add_zero, zero_add, sub_zero, zero_sub, h0, h1] at h
    linarith
  by_cases hn : n = 0
  · subst hn; simp [h0]
  · have h := rel_one hseq h1 0 n
    simp only [zero_add, zero_sub, h0, hm1, h1] at h
    have hfac : W n * (W (-n) + W n) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with hwn | hsum
    · exact (hnz n hn hwn).elim
    · linarith

private lemma not_dvd_consec {W : ℤ → ℤ} (hseq : IsEllipticSequence W) (h1 : W 1 = 1)
    {p : ℕ} (hp : p.Prime) (hp3 : ¬ ((p : ℤ) ∣ W 3)) :
    ∀ m : ℕ, ¬ ((p : ℤ) ∣ W m ∧ (p : ℤ) ∣ W (m + 1)) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro m
  induction m with
  | zero =>
    rintro ⟨_, h1d⟩
    rw [Nat.cast_zero, zero_add, h1] at h1d
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1d)
  | succ m ih =>
    rintro ⟨hm1, hm2⟩
    have hrel := rel_one hseq h1 (m : ℤ) 2
    have h2 : (m : ℤ) + 2 = ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    have h1' : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have h3 : (2 : ℤ) + 1 = 3 := by norm_num
    have h4 : (2 : ℤ) - 1 = 1 := by norm_num
    rw [h2, h1', h3, h4, h1] at hrel
    have hdvd : (p : ℤ) ∣ W 3 * W m ^ 2 := by
      have heq : W 3 * W m ^ 2 =
          W (((m + 1 : ℕ) : ℤ)) * W ((m : ℤ) - 1) * W 2 ^ 2 -
          W (((m + 1 : ℕ) : ℤ) + 1) * W ((m : ℤ) - 2) := by
        linear_combination hrel
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm1 _) _)
        (dvd_mul_of_dvd_left hm2 _)
    have hm : (p : ℤ) ∣ W m := by
      rcases hpZ.dvd_or_dvd hdvd with h3d | hmsq
      · exact (hp3 h3d).elim
      · exact hpZ.dvd_of_dvd_pow hmsq
    have hm1' : (p : ℤ) ∣ W ((m : ℤ) + 1) := by simpa only [← h1'] using hm1
    exact ih ⟨hm, hm1'⟩

private lemma rank_of_apparition {W : ℤ → ℤ} (hseq : IsEllipticSequence W)
    (hdvd : IsDvdSequence W) (h1 : W 1 = 1) {p : ℕ} (hp : p.Prime)
    (hp3 : ¬ ((p : ℤ) ∣ W 3)) (hex : ∃ n : ℕ, 0 < n ∧ p ∣ (W n).natAbs) :
    ∃ r : ℕ, 0 < r ∧ ∀ n : ℕ, 0 < n → (p ∣ (W n).natAbs ↔ r ∣ n) := by
  classical
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let r : ℕ := Nat.find hex
  have hr_spec : 0 < r ∧ p ∣ (W r).natAbs := Nat.find_spec hex
  have hr_pos : 0 < r := hr_spec.1
  have hr_dvd : (p : ℤ) ∣ W r := Int.natCast_dvd.mpr hr_spec.2
  refine ⟨r, hr_pos, fun n hn => ⟨?_, ?_⟩⟩
  · intro hpn
    have hpnZ : (p : ℤ) ∣ W n := Int.natCast_dvd.mpr hpn
    set q := n / r with hq_def
    set s := n % r with hs_def
    have hdiv : r * q + s = n := Nat.div_add_mod n r
    have hs_lt : s < r := Nat.mod_lt n hr_pos
    by_contra hnr
    have hs_ne : s ≠ 0 := fun h0 => hnr (Nat.dvd_of_mod_eq_zero h0)
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq_eq : q = 0 := Nat.eq_zero_of_not_pos hq0
      have hns : n = s := by rw [← hdiv, hq_eq, mul_zero, zero_add]
      exact Nat.find_min hex hs_lt ⟨hs_pos, hns ▸ hpn⟩
    have hrq_pos : 0 < r * q := Nat.mul_pos hr_pos hq_pos
    have hrq_dvd : (p : ℤ) ∣ W ((r * q : ℕ) : ℤ) :=
      hr_dvd.trans (hdvd (r : ℤ) ((r * q : ℕ) : ℤ) (by exact_mod_cast dvd_mul_right r q))
    have hnot_prev : ¬ ((p : ℤ) ∣ W (((r * q : ℕ) : ℤ) - 1)) := by
      intro hprev
      have heq1 : (((r * q - 1 : ℕ) : ℤ)) = ((r * q : ℕ) : ℤ) - 1 := by omega
      have heq2 : (((r * q - 1 : ℕ) : ℤ)) + 1 = ((r * q : ℕ) : ℤ) := by omega
      exact not_dvd_consec hseq h1 hp hp3 (r * q - 1) ⟨heq1 ▸ hprev, heq2 ▸ hrq_dvd⟩
    have hnot_next : ¬ ((p : ℤ) ∣ W (((r * q : ℕ) : ℤ) + 1)) := fun hnext =>
      not_dvd_consec hseq h1 hp hp3 (r * q) ⟨hrq_dvd, hnext⟩
    have hrel := rel_one hseq h1 ((r * q : ℕ) : ℤ) (s : ℤ)
    have hsum_eq : ((r * q : ℕ) : ℤ) + (s : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
    rw [hsum_eq] at hrel
    have hprod_dvd : (p : ℤ) ∣ W (((r * q : ℕ) : ℤ) + 1) * W (((r * q : ℕ) : ℤ) - 1) * W s ^ 2 := by
      have heq : W (((r * q : ℕ) : ℤ) + 1) * W (((r * q : ℕ) : ℤ) - 1) * W s ^ 2 =
          W n * W (((r * q : ℕ) : ℤ) - s) +
          W ((s : ℤ) + 1) * W ((s : ℤ) - 1) * W ((r * q : ℕ) : ℤ) ^ 2 := by
        linear_combination -hrel
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left hpnZ _)
        (dvd_mul_of_dvd_right (dvd_pow hrq_dvd (by decide : 2 ≠ 0)) _)
    have hpsZ : (p : ℤ) ∣ W s := by
      rcases hpZ.dvd_or_dvd hprod_dvd with h12 | hs2
      · rcases hpZ.dvd_or_dvd h12 with h1' | h2'
        · exact (hnot_next h1').elim
        · exact (hnot_prev h2').elim
      · exact hpZ.dvd_of_dvd_pow hs2
    exact Nat.find_min hex hs_lt ⟨hs_pos, Int.natCast_dvd.mp hpsZ⟩
  · intro hrn
    have hZ : (p : ℤ) ∣ W n :=
      hr_dvd.trans (hdvd (r : ℤ) (n : ℤ) (Int.natCast_dvd_natCast.mpr hrn))
    exact Int.natCast_dvd.mp hZ

private lemma isUnit_natCast_zmod_sq {p n : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ n) :
    IsUnit (n : ZMod (p ^ 2)) := by
  have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  exact (ZMod.isUnit_iff_coprime n (p ^ 2)).mpr (hcop.pow_right 2)

private lemma isUnit_intCast_zmod_sq {p : ℕ} (hp : p.Prime) {x : ℤ} (hnd : ¬ ((p : ℤ) ∣ x)) :
    IsUnit (x : ZMod (p ^ 2)) := by
  have hnat : ¬ p ∣ x.natAbs := fun h => hnd (Int.natCast_dvd.mpr h)
  have hu : IsUnit ((x.natAbs : ℕ) : ZMod (p ^ 2)) := isUnit_natCast_zmod_sq hp hnat
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx, Int.cast_natCast]; exact hu
  · have hx' : x = -(x.natAbs : ℤ) := by omega
    rw [hx', Int.cast_neg, Int.cast_natCast]
    exact hu.neg

private lemma zmod_sq_eq_zero_of_dvd_sq {p : ℕ} {x : ℤ} (h : (p : ℤ) ^ 2 ∣ x) :
    (x : ZMod (p ^ 2)) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Nat.cast_pow] using h

private lemma adj_prod_zmod {W : ℤ → ℤ} (hseq : IsEllipticSequence W)
    (h1 : W 1 = 1) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    {p m : ℕ} (hp : p.Prime) (hpm : (p : ℤ) ∣ W m)
    (hpa : ¬ ((p : ℤ) ∣ W ((m : ℤ) + 1))) (hpb : ¬ ((p : ℤ) ∣ W ((m : ℤ) - 1))) :
    let lam : ZMod (p ^ 2) := -((W ((m : ℤ) + 1) : ZMod (p ^ 2)) * (W ((m : ℤ) - 1) : ZMod (p ^ 2)))
    ∀ k : ℕ, (W ((k : ℤ) * m + 1) : ZMod (p ^ 2)) * (W ((k : ℤ) * m - 1) : ZMod (p ^ 2)) =
      -lam ^ (k ^ 2) := by
  intro lam
  have hlam_unit : IsUnit lam :=
    ((isUnit_intCast_zmod_sq hp hpa).mul (isUnit_intCast_zmod_sq hp hpb)).neg
  let u (k : ℕ) : ZMod (p ^ 2) := (W ((k : ℤ) * m + 1) : ZMod (p ^ 2))
  let w (k : ℕ) : ZMod (p ^ 2) := (W ((k : ℤ) * m - 1) : ZMod (p ^ 2))
  let P (k : ℕ) : ZMod (p ^ 2) := u k * w k
  have hP0 : P 0 = -lam ^ (0 ^ 2) := by
    have hm1 : W (-1) = -1 := by simpa [h1] using w_neg hseq h1 hnz 1
    simp [P, u, w, h1, hm1]
  have hP1 : P 1 = -lam ^ (1 ^ 2) := by
    simp only [P, u, w, lam, Nat.cast_one, one_mul, one_pow, pow_one, neg_neg]
  have hstep : ∀ k : ℕ, 1 ≤ k → P (k + 1) * P (k - 1) = lam ^ 2 * P k ^ 2 := by
    intro k hk
    have hpm2 : (p : ℤ) ^ 2 ∣ W m ^ 2 := pow_dvd_pow_of_dvd hpm 2
    have hu_rec : u (k + 1) * u (k - 1) = lam * u k ^ 2 := by
      have hr := rel_one hseq h1 ((k : ℤ) * m + 1) (m : ℤ)
      have ha : ((k : ℤ) * m + 1) + (m : ℤ) = ((k + 1 : ℕ) : ℤ) * m + 1 := by push_cast; ring
      have hb : ((k : ℤ) * m + 1) - (m : ℤ) = ((k - 1 : ℕ) : ℤ) * m + 1 := by
        rw [Nat.cast_sub hk]; push_cast; ring
      have hc : ((k : ℤ) * m + 1) + 1 = (k : ℤ) * m + 2 := by ring
      have hd : ((k : ℤ) * m + 1) - 1 = (k : ℤ) * m := by ring
      rw [ha, hb, hc, hd] at hr
      have hcast := congrArg (Int.cast (R := ZMod (p ^ 2))) hr
      have hz : ((W ((k : ℤ) * m + 2) * W ((k : ℤ) * m) * W m ^ 2 : ℤ) : ZMod (p ^ 2)) = 0 :=
        zmod_sq_eq_zero_of_dvd_sq (dvd_mul_of_dvd_right hpm2 _)
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_zero] at hcast hz
      rw [hz, sub_zero] at hcast
      dsimp only [u, lam]
      linear_combination hcast
    have hw_rec : w (k + 1) * w (k - 1) = lam * w k ^ 2 := by
      have hr := rel_one hseq h1 ((k : ℤ) * m - 1) (m : ℤ)
      have ha : ((k : ℤ) * m - 1) + (m : ℤ) = ((k + 1 : ℕ) : ℤ) * m - 1 := by push_cast; ring
      have hb : ((k : ℤ) * m - 1) - (m : ℤ) = ((k - 1 : ℕ) : ℤ) * m - 1 := by
        rw [Nat.cast_sub hk]; push_cast; ring
      have hc : ((k : ℤ) * m - 1) + 1 = (k : ℤ) * m := by ring
      have hd : ((k : ℤ) * m - 1) - 1 = (k : ℤ) * m - 2 := by ring
      rw [ha, hb, hc, hd] at hr
      have hcast := congrArg (Int.cast (R := ZMod (p ^ 2))) hr
      have hz : ((W ((k : ℤ) * m) * W ((k : ℤ) * m - 2) * W m ^ 2 : ℤ) : ZMod (p ^ 2)) = 0 :=
        zmod_sq_eq_zero_of_dvd_sq (dvd_mul_of_dvd_right hpm2 _)
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_zero] at hcast hz
      rw [hz, sub_zero] at hcast
      dsimp only [w, lam]
      linear_combination hcast
    dsimp only [P]
    calc
      u (k + 1) * w (k + 1) * (u (k - 1) * w (k - 1))
          = (u (k + 1) * u (k - 1)) * (w (k + 1) * w (k - 1)) := by ring
      _ = (lam * u k ^ 2) * (lam * w k ^ 2) := by rw [hu_rec, hw_rec]
      _ = lam ^ 2 * (u k * w k) ^ 2 := by ring
  have hmain : ∀ k : ℕ, P k = -lam ^ (k ^ 2) ∧ P (k + 1) = -lam ^ ((k + 1) ^ 2) := by
    intro k
    induction k with
    | zero => exact ⟨hP0, hP1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hst := hstep (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hst
      rw [ih.1, ih.2] at hst
      have hexp : 2 + 2 * (k + 1) ^ 2 = (k + 1 + 1) ^ 2 + k ^ 2 := by ring
      have hrhs : lam ^ 2 * (-lam ^ ((k + 1) ^ 2)) ^ 2 =
          (-lam ^ ((k + 1 + 1) ^ 2)) * (-lam ^ (k ^ 2)) := by
        calc
          lam ^ 2 * (-lam ^ ((k + 1) ^ 2)) ^ 2 = lam ^ 2 * lam ^ (2 * (k + 1) ^ 2) := by
            rw [neg_sq (lam ^ ((k + 1) ^ 2)), ← pow_mul, mul_comm ((k + 1) ^ 2) 2]
          _ = lam ^ (2 + 2 * (k + 1) ^ 2) := by rw [← pow_add]
          _ = lam ^ ((k + 1 + 1) ^ 2 + k ^ 2) := by rw [hexp]
          _ = (-lam ^ ((k + 1 + 1) ^ 2)) * (-lam ^ (k ^ 2)) := by rw [pow_add, neg_mul_neg]
      rw [hrhs] at hst
      exact (hlam_unit.pow (k ^ 2)).neg.mul_right_cancel hst
  intro k
  exact (hmain k).1

private lemma sum_sq_dvd {W : ℤ → ℤ} (hseq : IsEllipticSequence W) (h1 : W 1 = 1)
    {p m : ℕ} (hp : p.Prime) (hp2 : ¬ ((p : ℤ) ∣ W 2)) (hp3 : ¬ ((p : ℤ) ∣ W 3))
    (hpm : (p : ℤ) ∣ W m) (hpa : ¬ ((p : ℤ) ∣ W ((m : ℤ) + 1)))
    (hpb : ¬ ((p : ℤ) ∣ W ((m : ℤ) - 1))) :
    (p : ℤ) ∣ W ((m : ℤ) - 1) ^ 2 * W ((m : ℤ) + 2) +
      W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have cast_ne {x : ℤ} (hx : ¬ ((p : ℤ) ∣ x)) : (x : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hw2 : (W 2 : ZMod p) ≠ 0 := cast_ne hp2
  have hw3 : (W 3 : ZMod p) ≠ 0 := cast_ne hp3
  have hA : (W ((m : ℤ) + 1) : ZMod p) ≠ 0 := cast_ne hpa
  have hB : (W ((m : ℤ) - 1) : ZMod p) ≠ 0 := cast_ne hpb
  have hM : (W m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (W m) p).mpr hpm
  have hr0 : (W ((m : ℤ) + 2) : ZMod p) * (W ((m : ℤ) - 2) : ZMod p) =
      (W ((m : ℤ) + 1) : ZMod p) * (W ((m : ℤ) - 1) : ZMod p) * (W 2 : ZMod p) ^ 2 := by
    have h := rel_one hseq h1 (m : ℤ) 2
    have h3 : (2 : ℤ) + 1 = 3 := by norm_num
    have h4 : (2 : ℤ) - 1 = 1 := by norm_num
    rw [h3, h4, h1] at h
    have hc := congrArg (Int.cast (R := ZMod p)) h
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_zero, hM] at hc
    linear_combination hc
  have hr1 : (W ((m : ℤ) + 3) : ZMod p) * (W ((m : ℤ) - 1) : ZMod p) =
      -(W 3 : ZMod p) * (W ((m : ℤ) + 1) : ZMod p) ^ 2 := by
    have h := rel_one hseq h1 ((m : ℤ) + 1) 2
    have h3 : (2 : ℤ) + 1 = 3 := by norm_num
    have h4 : (2 : ℤ) - 1 = 1 := by norm_num
    have ha : ((m : ℤ) + 1) + 2 = (m : ℤ) + 3 := by ring
    have hb : ((m : ℤ) + 1) - 2 = (m : ℤ) - 1 := by ring
    have hc' : ((m : ℤ) + 1) + 1 = (m : ℤ) + 2 := by ring
    have hd' : ((m : ℤ) + 1) - 1 = (m : ℤ) := by ring
    rw [h3, h4, h1, ha, hb, hc', hd'] at h
    have hc := congrArg (Int.cast (R := ZMod p)) h
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_zero, hM] at hc
    linear_combination hc
  have hr2 : (W 3 : ZMod p) * (W ((m : ℤ) + 2) : ZMod p) ^ 2 =
      (W ((m : ℤ) + 3) : ZMod p) * (W ((m : ℤ) + 1) : ZMod p) * (W 2 : ZMod p) ^ 2 := by
    have h := rel_one hseq h1 ((m : ℤ) + 2) 2
    have h3 : (2 : ℤ) + 1 = 3 := by norm_num
    have h4 : (2 : ℤ) - 1 = 1 := by norm_num
    have hb : ((m : ℤ) + 2) - 2 = (m : ℤ) := by ring
    have hc' : ((m : ℤ) + 2) + 1 = (m : ℤ) + 3 := by ring
    have hd' : ((m : ℤ) + 2) - 1 = (m : ℤ) + 1 := by ring
    rw [h3, h4, h1, hb, hc', hd'] at h
    have hc := congrArg (Int.cast (R := ZMod p)) h
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_zero, hM] at hc
    linear_combination hc
  have hw_m2_ne : (W ((m : ℤ) + 2) : ZMod p) ≠ 0 := by
    intro hz
    have hprod_ne : (W ((m : ℤ) + 1) : ZMod p) * (W ((m : ℤ) - 1) : ZMod p) * (W 2 : ZMod p) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hA hB) (pow_ne_zero 2 hw2)
    rw [hz, zero_mul] at hr0
    exact hprod_ne hr0.symm
  have hB_sq : (W ((m : ℤ) - 1) : ZMod p) * (W ((m : ℤ) + 2) : ZMod p) ^ 2 =
      -(W ((m : ℤ) + 1) : ZMod p) ^ 3 * (W 2 : ZMod p) ^ 2 := by
    have hmul : (W 3 : ZMod p) * ((W ((m : ℤ) - 1) : ZMod p) * (W ((m : ℤ) + 2) : ZMod p) ^ 2) =
        (W 3 : ZMod p) * (-(W ((m : ℤ) + 1) : ZMod p) ^ 3 * (W 2 : ZMod p) ^ 2) := by
      calc
        (W 3 : ZMod p) * ((W ((m : ℤ) - 1) : ZMod p) * (W ((m : ℤ) + 2) : ZMod p) ^ 2)
            = (W ((m : ℤ) - 1) : ZMod p) * ((W 3 : ZMod p) * (W ((m : ℤ) + 2) : ZMod p) ^ 2) := by ring
        _ = (W ((m : ℤ) - 1) : ZMod p) *
            ((W ((m : ℤ) + 3) : ZMod p) * (W ((m : ℤ) + 1) : ZMod p) * (W 2 : ZMod p) ^ 2) := by rw [hr2]
        _ = ((W ((m : ℤ) + 3) : ZMod p) * (W ((m : ℤ) - 1) : ZMod p)) *
            (W ((m : ℤ) + 1) : ZMod p) * (W 2 : ZMod p) ^ 2 := by ring
        _ = (-(W 3 : ZMod p) * (W ((m : ℤ) + 1) : ZMod p) ^ 2) *
            (W ((m : ℤ) + 1) : ZMod p) * (W 2 : ZMod p) ^ 2 := by rw [hr1]
        _ = (W 3 : ZMod p) * (-(W ((m : ℤ) + 1) : ZMod p) ^ 3 * (W 2 : ZMod p) ^ 2) := by ring
    exact mul_left_cancel₀ hw3 hmul
  have hmul2 : (W ((m : ℤ) + 2) : ZMod p) *
      (((W ((m : ℤ) - 1) ^ 2 * W ((m : ℤ) + 2) +
        W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 2) : ℤ) : ZMod p)) = 0 := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow]
    calc
      (W ((m : ℤ) + 2) : ZMod p) *
          ((W ((m : ℤ) - 1) : ZMod p) ^ 2 * (W ((m : ℤ) + 2) : ZMod p) +
            (W ((m : ℤ) + 1) : ZMod p) ^ 2 * (W ((m : ℤ) - 2) : ZMod p))
          = (W ((m : ℤ) - 1) : ZMod p) *
              ((W ((m : ℤ) - 1) : ZMod p) * (W ((m : ℤ) + 2) : ZMod p) ^ 2) +
            (W ((m : ℤ) + 1) : ZMod p) ^ 2 *
              ((W ((m : ℤ) + 2) : ZMod p) * (W ((m : ℤ) - 2) : ZMod p)) := by ring
      _ = (W ((m : ℤ) - 1) : ZMod p) *
              (-(W ((m : ℤ) + 1) : ZMod p) ^ 3 * (W 2 : ZMod p) ^ 2) +
            (W ((m : ℤ) + 1) : ZMod p) ^ 2 *
              ((W ((m : ℤ) + 1) : ZMod p) * (W ((m : ℤ) - 1) : ZMod p) * (W 2 : ZMod p) ^ 2) := by
          rw [hB_sq, hr0]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul2).resolve_left hw_m2_ne

private lemma v_two_sq_zmod {W : ℤ → ℤ} (hseq : IsEllipticSequence W)
    (h1 : W 1 = 1) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hp2 : ¬ ((p : ℤ) ∣ W 2)) (hp3 : ¬ ((p : ℤ) ∣ W 3))
    (hpm : (p : ℤ) ∣ W m) (hpa : ¬ ((p : ℤ) ∣ W ((m : ℤ) + 1)))
    (hpb : ¬ ((p : ℤ) ∣ W ((m : ℤ) - 1))) {v2 : ℤ} (hv2 : W (2 * (m : ℤ)) = W m * v2) :
    (v2 : ZMod (p ^ 2)) ^ 2 =
      4 * (-((W ((m : ℤ) + 1) : ZMod (p ^ 2)) * (W ((m : ℤ) - 1) : ZMod (p ^ 2)))) ^ 3 := by
  have heven := hseq ((m : ℤ) + 1) ((m : ℤ) - 1) 1
  rw [IsEllipticNet.rel_even, h1, hv2] at heven
  have hwm_ne : W m ≠ 0 := hnz m (by omega)
  have hlin : v2 * W 2 =
      W ((m : ℤ) - 1) ^ 2 * W ((m : ℤ) + 2) - W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 2) := by
    have hfac : W m * (v2 * W 2 -
        (W ((m : ℤ) - 1) ^ 2 * W ((m : ℤ) + 2) - W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 2))) = 0 := by
      linear_combination heven
    rcases mul_eq_zero.mp hfac with h0 | hdiff
    · exact (hwm_ne h0).elim
    · linarith
  have hprod : W ((m : ℤ) + 2) * W ((m : ℤ) - 2) =
      W ((m : ℤ) + 1) * W ((m : ℤ) - 1) * W 2 ^ 2 - W 3 * W m ^ 2 := by
    have hr := rel_one hseq h1 (m : ℤ) 2
    have h3 : (2 : ℤ) + 1 = 3 := by norm_num
    have h4 : (2 : ℤ) - 1 = 1 := by norm_num
    rw [h3, h4, h1] at hr
    linear_combination hr
  have hid : (W 2) ^ 2 * (v2 ^ 2 - 4 * (-(W ((m : ℤ) + 1) * W ((m : ℤ) - 1))) ^ 3) =
      (W ((m : ℤ) - 1) ^ 2 * W ((m : ℤ) + 2) + W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 2)) ^ 2 +
        4 * W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 1) ^ 2 * W 3 * W m ^ 2 := by
    have hsq : (v2 * W 2) ^ 2 =
        (W ((m : ℤ) - 1) ^ 2 * W ((m : ℤ) + 2) + W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 2)) ^ 2 -
          4 * W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 1) ^ 2 *
            (W ((m : ℤ) + 2) * W ((m : ℤ) - 2)) := by
      rw [hlin]; ring
    rw [hprod] at hsq
    linear_combination hsq
  have hdvd_sum := sum_sq_dvd hseq h1 hp hp2 hp3 hpm hpa hpb
  have hdvd_rhs : (p : ℤ) ^ 2 ∣
      (W ((m : ℤ) - 1) ^ 2 * W ((m : ℤ) + 2) + W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 2)) ^ 2 +
        4 * W ((m : ℤ) + 1) ^ 2 * W ((m : ℤ) - 1) ^ 2 * W 3 * W m ^ 2 :=
    dvd_add (pow_dvd_pow_of_dvd hdvd_sum 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpm 2) _)
  have hzero : (((W 2) ^ 2 * (v2 ^ 2 - 4 * (-(W ((m : ℤ) + 1) * W ((m : ℤ) - 1))) ^ 3) : ℤ) :
      ZMod (p ^ 2)) = 0 := by
    rw [hid]
    exact zmod_sq_eq_zero_of_dvd_sq hdvd_rhs
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_neg, Int.cast_ofNat] at hzero
  have hu2 : IsUnit ((W 2 : ZMod (p ^ 2)) ^ 2) := (isUnit_intCast_zmod_sq hp hp2).pow 2
  have hsub : (v2 : ZMod (p ^ 2)) ^ 2 -
      4 * (-((W ((m : ℤ) + 1) : ZMod (p ^ 2)) * (W ((m : ℤ) - 1) : ZMod (p ^ 2)))) ^ 3 = 0 :=
    hu2.mul_right_eq_zero.mp hzero
  exact sub_eq_zero.mp hsub

private lemma valuation_lift {W : ℤ → ℤ} (hseq : IsEllipticSequence W)
    (hdvd : IsDvdSequence W) (h1 : W 1 = 1) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    {p m q : ℕ} (hp : p.Prime) (hp_ne2 : p ≠ 2)
    (hp2 : ¬ ((p : ℤ) ∣ W 2)) (hp3 : ¬ ((p : ℤ) ∣ W 3))
    (hm : 0 < m) (hpm : p ∣ (W m).natAbs) (hq : q.Prime) :
    (W (↑(m * q) : ℤ)).natAbs.factorization p ≤
      (W (m : ℤ)).natAbs.factorization p + q.factorization p := by
  have hpmZ : (p : ℤ) ∣ W m := Int.natCast_dvd.mpr hpm
  have hpa : ¬ ((p : ℤ) ∣ W ((m : ℤ) + 1)) := fun ha =>
    not_dvd_consec hseq h1 hp hp3 m ⟨hpmZ, ha⟩
  have hpb : ¬ ((p : ℤ) ∣ W ((m : ℤ) - 1)) := by
    intro hb
    have h1' : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by omega
    have h2' : (((m - 1 : ℕ) : ℤ)) + 1 = (m : ℤ) := by omega
    exact not_dvd_consec hseq h1 hp hp3 (m - 1) ⟨h1' ▸ hb, h2' ▸ hpmZ⟩
  let v (k : ℕ) : ℤ := W ((k : ℤ) * m) / W m
  have hv_mul (k : ℕ) : W ((k : ℤ) * m) = W m * v k := by
    have hd : W m ∣ W ((k : ℤ) * m) := hdvd (m : ℤ) ((k : ℤ) * m) (dvd_mul_left _ _)
    exact (Int.mul_ediv_cancel' hd).symm
  have hwm_ne : W m ≠ 0 := hnz m (by omega)
  have hv0 : v 0 = 0 := by
    have h := hv_mul 0
    rw [Nat.cast_zero, zero_mul, w_zero hseq hnz] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hwm_ne
  have hv1 : v 1 = 1 := by
    have h := hv_mul 1
    rw [Nat.cast_one, one_mul] at h
    exact mul_left_cancel₀ hwm_ne (by simpa using h.symm)
  let lam : ZMod (p ^ 2) := -((W ((m : ℤ) + 1) : ZMod (p ^ 2)) * (W ((m : ℤ) - 1) : ZMod (p ^ 2)))
  have hlam_unit : IsUnit lam :=
    ((isUnit_intCast_zmod_sq hp hpa).mul (isUnit_intCast_zmod_sq hp hpb)).neg
  have h2_unit : IsUnit (2 : ZMod (p ^ 2)) := by
    have hnd2 : ¬ p ∣ 2 := fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simpa only [Nat.cast_ofNat] using isUnit_natCast_zmod_sq hp hnd2
  have hv2_sq : (v 2 : ZMod (p ^ 2)) ^ 2 = 4 * lam ^ 3 :=
    v_two_sq_zmod hseq h1 hnz hp hm hp2 hp3 hpmZ hpa hpb (by simpa using hv_mul 2)
  have h2lam_unit : IsUnit (2 * lam) := h2_unit.mul hlam_unit
  obtain ⟨u2lam, hu2lam⟩ := h2lam_unit
  let c : ZMod (p ^ 2) := (v 2 : ZMod (p ^ 2)) * (↑u2lam⁻¹ : ZMod (p ^ 2))
  have hc_mul_2lam : (2 * lam) * c = (v 2 : ZMod (p ^ 2)) := by
    dsimp only [c]
    rw [← hu2lam, mul_comm (u2lam : ZMod (p ^ 2)), mul_assoc, Units.inv_mul, mul_one]
  have hc_sq : c ^ 2 = lam := by
    have hsq : (2 * lam) ^ 2 * c ^ 2 = (2 * lam) ^ 2 * lam := by
      calc
        (2 * lam) ^ 2 * c ^ 2 = ((2 * lam) * c) ^ 2 := by ring
        _ = (v 2 : ZMod (p ^ 2)) ^ 2 := by rw [hc_mul_2lam]
        _ = 4 * lam ^ 3 := hv2_sq
        _ = (2 * lam) ^ 2 * lam := by ring
    exact ((h2_unit.mul hlam_unit).pow 2).mul_left_cancel hsq
  have hc_unit : IsUnit c := by
    have hcc : IsUnit (c * c) := by
      rw [← sq, hc_sq]
      exact hlam_unit
    exact isUnit_of_mul_isUnit_left hcc
  have hcv2 : c * (v 2 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) * c ^ (2 ^ 2) := by
    calc
      c * (v 2 : ZMod (p ^ 2)) = c * ((2 * lam) * c) := by rw [hc_mul_2lam]
      _ = 2 * lam * c ^ 2 := by ring
      _ = 2 * c ^ 2 * c ^ 2 := by rw [hc_sq]
      _ = (2 : ZMod (p ^ 2)) * c ^ (2 ^ 2) := by ring
  have hadj := adj_prod_zmod hseq h1 hnz hp hpmZ hpa hpb
  have hv_rec : ∀ a b : ℕ, b ≤ a →
      (c * (v (a + b) : ZMod (p ^ 2))) * (c * (v (a - b) : ZMod (p ^ 2))) =
        c ^ (2 * b ^ 2) * (c * (v a : ZMod (p ^ 2))) ^ 2 -
          c ^ (2 * a ^ 2) * (c * (v b : ZMod (p ^ 2))) ^ 2 := by
    intro a b hba
    have hr := rel_one hseq h1 ((a : ℤ) * m) ((b : ℤ) * m)
    have hab1 : (a : ℤ) * m + (b : ℤ) * m = ((a + b : ℕ) : ℤ) * m := by push_cast; ring
    have hab2 : (a : ℤ) * m - (b : ℤ) * m = ((a - b : ℕ) : ℤ) * m := by
      rw [Nat.cast_sub hba]; ring
    rw [hab1, hab2, hv_mul (a + b), hv_mul (a - b), hv_mul a, hv_mul b] at hr
    have hZ : v (a + b) * v (a - b) -
        W ((a : ℤ) * m + 1) * W ((a : ℤ) * m - 1) * v b ^ 2 +
        W ((b : ℤ) * m + 1) * W ((b : ℤ) * m - 1) * v a ^ 2 = 0 := by
      have hfac : W m ^ 2 * (v (a + b) * v (a - b) -
          W ((a : ℤ) * m + 1) * W ((a : ℤ) * m - 1) * v b ^ 2 +
          W ((b : ℤ) * m + 1) * W ((b : ℤ) * m - 1) * v a ^ 2) = 0 := by
        linear_combination hr
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hwm_ne)
    have hcast := congrArg (Int.cast (R := ZMod (p ^ 2))) hZ
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_zero] at hcast
    have ha' : (W ((a : ℤ) * m + 1) : ZMod (p ^ 2)) * (W ((a : ℤ) * m - 1) : ZMod (p ^ 2)) =
        -lam ^ (a ^ 2) := hadj a
    have hb' : (W ((b : ℤ) * m + 1) : ZMod (p ^ 2)) * (W ((b : ℤ) * m - 1) : ZMod (p ^ 2)) =
        -lam ^ (b ^ 2) := hadj b
    rw [ha', hb'] at hcast
    have hbase : (v (a + b) : ZMod (p ^ 2)) * (v (a - b) : ZMod (p ^ 2)) =
        lam ^ (b ^ 2) * (v a : ZMod (p ^ 2)) ^ 2 - lam ^ (a ^ 2) * (v b : ZMod (p ^ 2)) ^ 2 := by
      linear_combination hcast
    calc
      (c * (v (a + b) : ZMod (p ^ 2))) * (c * (v (a - b) : ZMod (p ^ 2)))
          = c ^ 2 * ((v (a + b) : ZMod (p ^ 2)) * (v (a - b) : ZMod (p ^ 2))) := by ring
      _ = c ^ 2 * (lam ^ (b ^ 2) * (v a : ZMod (p ^ 2)) ^ 2 -
            lam ^ (a ^ 2) * (v b : ZMod (p ^ 2)) ^ 2) := by rw [hbase]
      _ = (c ^ 2) ^ (b ^ 2) * (c * (v a : ZMod (p ^ 2))) ^ 2 -
            (c ^ 2) ^ (a ^ 2) * (c * (v b : ZMod (p ^ 2))) ^ 2 := by rw [← hc_sq]; ring
      _ = c ^ (2 * b ^ 2) * (c * (v a : ZMod (p ^ 2))) ^ 2 -
            c ^ (2 * a ^ 2) * (c * (v b : ZMod (p ^ 2))) ^ 2 := by rw [← pow_mul, ← pow_mul]
  have hcv : ∀ k : ℕ, c * (v k : ZMod (p ^ 2)) = (k : ZMod (p ^ 2)) * c ^ (k ^ 2) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simp [hv0]
      | 1 => simp [hv1]
      | 2 => simpa only [Nat.cast_ofNat] using hcv2
      | n + 3 =>
        have hp3_le : 3 ≤ p := by have := hp.two_le; omega
        by_cases hdiv : p ∣ n + 1
        · have hn_ge2 : 2 ≤ n := by
            have := Nat.le_of_dvd (by omega : 0 < n + 1) hdiv
            omega
          have hnd_sub : ¬ p ∣ n - 1 := by
            intro hsub
            have h2d : p ∣ (n + 1) - (n - 1) := Nat.dvd_sub hdiv hsub
            have heq : (n + 1) - (n - 1) = 2 := by omega
            rw [heq] at h2d
            exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
          have hrec := hv_rec (n + 1) 2 (by omega)
          have hadd : (n + 1) + 2 = n + 3 := by omega
          have hsub : (n + 1) - 2 = n - 1 := by omega
          rw [hadd, hsub] at hrec
          rw [ih (n + 1) (by omega), ih 2 (by omega), ih (n - 1) (by omega)] at hrec
          have hunit : IsUnit (((n - 1 : ℕ) : ZMod (p ^ 2)) * c ^ ((n - 1) ^ 2)) :=
            (isUnit_natCast_zmod_sq hp hnd_sub).mul (hc_unit.pow _)
          have hexp1 : 2 * 2 ^ 2 + 2 * (n + 1) ^ 2 = (n + 3) ^ 2 + (n - 1) ^ 2 := by
            zify [show 1 ≤ n by omega]; ring
          have hexp2 : 2 * (n + 1) ^ 2 + 2 * 2 ^ 2 = (n + 3) ^ 2 + (n - 1) ^ 2 := by omega
          have hcast_diff : ((n + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 - ((2 : ℕ) : ZMod (p ^ 2)) ^ 2 =
              ((n + 3 : ℕ) : ZMod (p ^ 2)) * ((n - 1 : ℕ) : ZMod (p ^ 2)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
          have hrhs : c ^ (2 * 2 ^ 2) * (((n + 1 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 1) ^ 2)) ^ 2 -
              c ^ (2 * (n + 1) ^ 2) * (((2 : ℕ) : ZMod (p ^ 2)) * c ^ (2 ^ 2)) ^ 2 =
              (((n + 3 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 3) ^ 2)) *
                (((n - 1 : ℕ) : ZMod (p ^ 2)) * c ^ ((n - 1) ^ 2)) := by
            calc
              c ^ (2 * 2 ^ 2) * (((n + 1 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 1) ^ 2)) ^ 2 -
                  c ^ (2 * (n + 1) ^ 2) * (((2 : ℕ) : ZMod (p ^ 2)) * c ^ (2 ^ 2)) ^ 2
                  = ((n + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
                      (c ^ (2 * 2 ^ 2) * c ^ (2 * (n + 1) ^ 2)) -
                    ((2 : ℕ) : ZMod (p ^ 2)) ^ 2 *
                      (c ^ (2 * (n + 1) ^ 2) * c ^ (2 * 2 ^ 2)) := by
                      rw [mul_pow ((n + 1 : ℕ) : ZMod (p ^ 2)), mul_pow ((2 : ℕ) : ZMod (p ^ 2)),
                        ← pow_mul, ← pow_mul, mul_comm ((n + 1) ^ 2) 2, mul_comm (2 ^ 2) 2]; ring
              _ = (((n + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 - ((2 : ℕ) : ZMod (p ^ 2)) ^ 2) *
                    c ^ ((n + 3) ^ 2 + (n - 1) ^ 2) := by
                    rw [← pow_add, ← pow_add, hexp1, hexp2]; ring
              _ = (((n + 3 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 3) ^ 2)) *
                    (((n - 1 : ℕ) : ZMod (p ^ 2)) * c ^ ((n - 1) ^ 2)) := by
                    rw [hcast_diff, pow_add]; ring
          rw [hrhs] at hrec
          exact hunit.mul_right_cancel hrec
        · have hrec := hv_rec (n + 2) 1 (by omega)
          have hadd : (n + 2) + 1 = n + 3 := by omega
          have hsub : (n + 2) - 1 = n + 1 := by omega
          rw [hadd, hsub] at hrec
          rw [ih (n + 2) (by omega), ih 1 (by omega), ih (n + 1) (by omega)] at hrec
          have hunit : IsUnit (((n + 1 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 1) ^ 2)) :=
            (isUnit_natCast_zmod_sq hp hdiv).mul (hc_unit.pow _)
          have hexp1 : 2 * 1 ^ 2 + 2 * (n + 2) ^ 2 = (n + 3) ^ 2 + (n + 1) ^ 2 := by ring
          have hexp2 : 2 * (n + 2) ^ 2 + 2 * 1 ^ 2 = (n + 3) ^ 2 + (n + 1) ^ 2 := by ring
          have hcast_diff : ((n + 2 : ℕ) : ZMod (p ^ 2)) ^ 2 - ((1 : ℕ) : ZMod (p ^ 2)) ^ 2 =
              ((n + 3 : ℕ) : ZMod (p ^ 2)) * ((n + 1 : ℕ) : ZMod (p ^ 2)) := by
            push_cast; ring
          have hrhs : c ^ (2 * 1 ^ 2) * (((n + 2 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 2) ^ 2)) ^ 2 -
              c ^ (2 * (n + 2) ^ 2) * (((1 : ℕ) : ZMod (p ^ 2)) * c ^ (1 ^ 2)) ^ 2 =
              (((n + 3 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 3) ^ 2)) *
                (((n + 1 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 1) ^ 2)) := by
            calc
              c ^ (2 * 1 ^ 2) * (((n + 2 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 2) ^ 2)) ^ 2 -
                  c ^ (2 * (n + 2) ^ 2) * (((1 : ℕ) : ZMod (p ^ 2)) * c ^ (1 ^ 2)) ^ 2
                  = ((n + 2 : ℕ) : ZMod (p ^ 2)) ^ 2 *
                      (c ^ (2 * 1 ^ 2) * c ^ (2 * (n + 2) ^ 2)) -
                    ((1 : ℕ) : ZMod (p ^ 2)) ^ 2 *
                      (c ^ (2 * (n + 2) ^ 2) * c ^ (2 * 1 ^ 2)) := by
                      rw [mul_pow ((n + 2 : ℕ) : ZMod (p ^ 2)), mul_pow ((1 : ℕ) : ZMod (p ^ 2)),
                        ← pow_mul, ← pow_mul, mul_comm ((n + 2) ^ 2) 2, mul_comm (1 ^ 2) 2]; ring
              _ = (((n + 2 : ℕ) : ZMod (p ^ 2)) ^ 2 - ((1 : ℕ) : ZMod (p ^ 2)) ^ 2) *
                    c ^ ((n + 3) ^ 2 + (n + 1) ^ 2) := by
                    rw [← pow_add, ← pow_add, hexp1, hexp2]; ring
              _ = (((n + 3 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 3) ^ 2)) *
                    (((n + 1 : ℕ) : ZMod (p ^ 2)) * c ^ ((n + 1) ^ 2)) := by
                    rw [hcast_diff, pow_add]; ring
          rw [hrhs] at hrec
          exact hunit.mul_right_cancel hrec
  have hmq_eq : W (↑(m * q) : ℤ) = W m * v q := by
    have hcomm : (↑(m * q) : ℤ) = (q : ℤ) * m := by push_cast; ring
    rw [hcomm, hv_mul q]
  have hmq_ne : W (↑(m * q) : ℤ) ≠ 0 := hnz _ (by exact_mod_cast (Nat.mul_pos hm hq.pos).ne')
  have hvq_ne : v q ≠ 0 := fun h0 => hmq_ne (by rw [hmq_eq, h0, mul_zero])
  have hnat_mul : (W (↑(m * q) : ℤ)).natAbs = (W m).natAbs * (v q).natAbs := by
    rw [hmq_eq, Int.natAbs_mul]
  rw [hnat_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hwm_ne) (Int.natAbs_ne_zero.mpr hvq_ne),
    Finsupp.add_apply]
  refine Nat.add_le_add_left ?_ _
  have hcvq := hcv q
  by_cases hqp : q = p
  · subst hqp
    rw [hp.factorization_self]
    by_contra hgt
    have h2le : 2 ≤ (v q).natAbs.factorization q := by omega
    have hq2 : q ^ 2 ∣ (v q).natAbs :=
      (Nat.pow_dvd_pow q h2le).trans (Nat.ordProj_dvd _ _)
    have hq2Z : (q : ℤ) ^ 2 ∣ v q := by
      have h' : ((q ^ 2 : ℕ) : ℤ) ∣ v q := Int.natCast_dvd.mpr hq2
      simpa only [Nat.cast_pow] using h'
    have hvq0 : (v q : ZMod (q ^ 2)) = 0 := zmod_sq_eq_zero_of_dvd_sq hq2Z
    rw [hvq0, mul_zero] at hcvq
    have hq0 : (q : ZMod (q ^ 2)) = 0 := (hc_unit.pow (q ^ 2)).mul_left_eq_zero.mp hcvq.symm
    have hdvd_self : q ^ 2 ∣ q := (ZMod.natCast_eq_zero_iff q (q ^ 2)).mp hq0
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos hdvd_self
    nlinarith [hq.two_le]
  · have hnd_vq : ¬ p ∣ (v q).natAbs := by
      intro hpv
      have hpvZ : (p : ℤ) ∣ v q := Int.natCast_dvd.mpr hpv
      have hmul0 : (p : ZMod (p ^ 2)) * (v q : ZMod (p ^ 2)) = 0 := by
        have h' : ((((p : ℤ) * v q : ℤ)) : ZMod (p ^ 2)) = 0 := by
          apply zmod_sq_eq_zero_of_dvd_sq
          rw [sq]
          exact mul_dvd_mul_left (p : ℤ) hpvZ
        simpa only [Int.cast_mul, Int.cast_natCast] using h'
      have h0 : ((p * q : ℕ) : ZMod (p ^ 2)) * c ^ (q ^ 2) = 0 := by
        calc
          ((p * q : ℕ) : ZMod (p ^ 2)) * c ^ (q ^ 2)
              = (p : ZMod (p ^ 2)) * ((q : ZMod (p ^ 2)) * c ^ (q ^ 2)) := by push_cast; ring
          _ = (p : ZMod (p ^ 2)) * (c * (v q : ZMod (p ^ 2))) := by rw [← hcvq]
          _ = c * ((p : ZMod (p ^ 2)) * (v q : ZMod (p ^ 2))) := by ring
          _ = 0 := by rw [hmul0, mul_zero]
      have hpq0 : ((p * q : ℕ) : ZMod (p ^ 2)) = 0 :=
        (hc_unit.pow (q ^ 2)).mul_left_eq_zero.mp h0
      have hp2pq : p ^ 2 ∣ p * q := (ZMod.natCast_eq_zero_iff (p * q) (p ^ 2)).mp hpq0
      have hpq : p ∣ q := by
        rw [sq] at hp2pq
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2pq
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq).symm
    rw [Nat.factorization_eq_zero_of_not_dvd hnd_vq]
    exact Nat.zero_le _

end OMA.WardEDS

theorem OMA.solution :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R2.H1 := by
  rintro W ⟨⟨hseq, hdvd⟩, h1, _⟩ hnz
  refine ⟨({2} : Finset ℕ) ∪ (W 2).natAbs.primeFactors ∪ (W 3).natAbs.primeFactors, ?_⟩
  intro p hpS hp hex
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hpS
  obtain ⟨⟨hp_ne2, hp_n2⟩, hp_n3⟩ := hpS
  have hp2 : ¬ ((p : ℤ) ∣ W 2) := by
    intro h
    exact hp_n2 (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp h,
      Int.natAbs_ne_zero.mpr (hnz 2 (by decide))⟩)
  have hp3 : ¬ ((p : ℤ) ∣ W 3) := by
    intro h
    exact hp_n3 (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp h,
      Int.natAbs_ne_zero.mpr (hnz 3 (by decide))⟩)
  exact ⟨OMA.WardEDS.rank_of_apparition hseq hdvd h1 hp hp3 hex,
    fun m q hm hpm hq => OMA.WardEDS.valuation_lift hseq hdvd h1 hnz hp hp_ne2 hp2 hp3 hm hpm hq⟩
