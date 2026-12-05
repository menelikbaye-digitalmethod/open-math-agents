import OMAStatements.S_oeis_a081767
import Mathlib
import Mathlib.Algebra.Order.Floor.Semifield

-- LogScale
section
open Filter
open scoped Topology

namespace A081767Scale

variable {ι : Type*} {l : Filter ι} {X f g : ι → ℝ} {a b : ℝ}

/-- The magnitude f is X raised to a+o(1) along l. -/
structure HasScale (l : Filter ι) (X f : ι → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < f i
  limit : Tendsto (fun i => Real.log (f i) / Real.log (X i)) l (𝓝 a)

theorem self (hX : Tendsto X l atTop) : HasScale l X X 1 := by
  have he := hX.eventually (eventually_gt_atTop (1:ℝ))
  refine ⟨he.mono (fun _ h => lt_trans zero_lt_one h), ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with i hi
  simp [(Real.log_pos hi).ne']

theorem const (hX : Tendsto X l atTop) {c : ℝ} (hc : 0 < c) :
    HasScale l X (fun _ => c) 0 :=
  ⟨Eventually.of_forall (fun _ => hc),
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hX)⟩

theorem HasScale.mul (hf : HasScale l X f a) (hg : HasScale l X g b) :
    HasScale l X (fun i => f i*g i) (a+b) := by
  refine ⟨hf.pos.and hg.pos |>.mono (fun _ h => mul_pos h.1 h.2), ?_⟩
  apply (hf.limit.add hg.limit).congr'
  filter_upwards [hf.pos,hg.pos] with i hi hj
  rw [Real.log_mul hi.ne' hj.ne', add_div]

theorem HasScale.div (hf : HasScale l X f a) (hg : HasScale l X g b) :
    HasScale l X (fun i => f i/g i) (a-b) := by
  refine ⟨hf.pos.and hg.pos |>.mono (fun _ h => div_pos h.1 h.2), ?_⟩
  apply (hf.limit.sub hg.limit).congr'
  filter_upwards [hf.pos,hg.pos] with i hi hj
  rw [Real.log_div hi.ne' hj.ne', sub_div]

theorem HasScale.rpow (hf : HasScale l X f a) (k : ℝ) :
    HasScale l X (fun i => (f i)^k) (k*a) := by
  refine ⟨hf.pos.mono (fun _ h => Real.rpow_pos_of_pos h _), ?_⟩
  apply (hf.limit.const_mul k).congr'
  filter_upwards [hf.pos] with i hi
  rw [Real.log_rpow hi, mul_div_assoc]

theorem HasScale.npow (hf : HasScale l X f a) (k : ℕ) :
    HasScale l X (fun i => (f i)^k) ((k:ℝ)*a) := by
  simpa only [Real.rpow_natCast] using hf.rpow (k:ℝ)

theorem HasScale.congr' (hf : HasScale l X f a) (he : f =ᶠ[l] g) :
    HasScale l X g a := by
  refine ⟨?_, hf.limit.congr' ?_⟩
  · filter_upwards [hf.pos,he] with i hi h; rwa [← h]
  · filter_upwards [he] with i h; rw [h]

/-- Strictly separated exponents imply a uniform eventual inequality. -/
theorem HasScale.eventually_lt (hf : HasScale l X f a) (hg : HasScale l X g b)
    (hX : Tendsto X l atTop) (h : a < b) :
    ∀ᶠ i in l, f i < g i := by
  have he := Filter.Tendsto.eventually_lt hf.limit hg.limit h
  filter_upwards [he, hf.pos, hg.pos, hX.eventually (eventually_gt_atTop (1:ℝ))]
    with i hi hp hq hb
  have hh : Real.log (f i) < Real.log (g i) := (div_lt_div_iff_of_pos_right (Real.log_pos hb)).mp hi
  exact (Real.log_lt_log_iff hp hq).mp hh

/-- Positive constant factors leave the exponent unchanged. -/
theorem HasScale.const_mul (hf : HasScale l X f a) (hX : Tendsto X l atTop)
    {c : ℝ} (hc : 0 < c) : HasScale l X (fun i => c*f i) a := by
  simpa using (const hX hc).mul hf

theorem of_bounds (hX : Tendsto X l atTop) {lo hi : ι → ℝ}
    (hl : HasScale l X lo a) (hu : HasScale l X hi a)
    (hb : ∀ᶠ i in l, lo i ≤ f i ∧ f i ≤ hi i) : HasScale l X f a := by
  have hp : ∀ᶠ i in l, 0 < f i := by
    filter_upwards [hl.pos,hb] with i h h'; exact h.trans_le h'.1
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' hl.limit hu.limit ?_ ?_⟩
  · filter_upwards [hl.pos,hb,hX.eventually (eventually_gt_atTop (1:ℝ))] with i hlo hh hx
    exact div_le_div_of_nonneg_right (Real.log_le_log hlo hh.1) (Real.log_pos hx).le
  · filter_upwards [hp,hb,hX.eventually (eventually_gt_atTop (1:ℝ))] with i hf hh hx
    exact div_le_div_of_nonneg_right (Real.log_le_log hf hh.2) (Real.log_pos hx).le

/-- Addition of signed terms of different orders cannot destroy the larger
order, even if their signs vary. -/
theorem abs_add_of_lt (hX : Tendsto X l atTop)
    (hf : HasScale l X (fun i => |f i|) a) (hg : HasScale l X (fun i => |g i|) b)
    (h : b < a) : HasScale l X (fun i => |f i+g i|) a := by
  have hl := hf.const_mul hX (by norm_num : (0:ℝ) < 1/2)
  have hu := hf.const_mul hX (by norm_num : (0:ℝ) < 3/2)
  apply of_bounds hX hl hu
  filter_upwards [hg.eventually_lt hl hX h] with i hi
  have h₁ := abs_add_le (f i) (g i)
  have h₂ := abs_sub_le (f i+g i) 0 (g i)
  rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at h₂
  constructor <;> linarith

end A081767Scale
end

-- RationalSpacing
section
namespace A081767Spacing

/-- A nonintegral multiple of a reduced rational stays at least one
denominator step from every integer. -/
theorem rat_multiple_gap (q : ℚ) {n : ℕ} (hn : 0 < n) (hsmall : n < q.den)
    (z : ℤ) : 1 / (q.den : ℝ) ≤ |(n : ℝ) * q - z| := by
  have hc : IsCoprime q.num (q.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using q.reduced)
  have hne : q.num * (n : ℤ) - z * q.den ≠ 0 := by
    intro h
    have hdiv : (q.den : ℤ) ∣ q.num * n := ⟨z, by linarith⟩
    have hd := Int.le_of_dvd (show (0 : ℤ) < n by exact_mod_cast hn)
      (hc.symm.dvd_of_dvd_mul_left hdiv)
    exact (not_le_of_gt (show (n : ℤ) < q.den by exact_mod_cast hsmall)) hd
  have hone : (1 : ℤ) ≤ |q.num * (n : ℤ) - z * q.den| := by
    have := abs_pos.mpr hne
    omega
  have hcast : (1 : ℝ) ≤ |(q.num : ℝ) * n - z * (q.den : ℝ)| := by
    exact_mod_cast hone
  have hk : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  apply (div_le_iff₀ hk).mpr
  calc
    (1 : ℝ) ≤ |(q.num : ℝ) * n - z * (q.den : ℝ)| := hcast
    _ = |((n : ℝ) * q - z) * q.den| := by
      congr 1
      rw [Rat.cast_def]
      field_simp
    _ = _ := by rw [abs_mul, abs_of_pos hk]

/-- Every difference of size at most half the approximant denominator is
separated from every integer, uniformly in the integer. -/
theorem real_multiple_gap (α : ℝ) (q : ℚ) (happrox : |α - q| ≤ 1 / (q.den : ℝ)^2)
    {n : ℕ} (hn : 0 < n) (hhalf : 2*n ≤ q.den) (z : ℤ) :
    1 / (2 * (q.den : ℝ)) ≤ |(n : ℝ) * α - z| := by
  have hk : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hn' : (2 : ℝ)*n ≤ q.den := by exact_mod_cast hhalf
  have hdist : |(n : ℝ) * q - n * α| ≤ 1 / (2 * (q.den : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left happrox (Nat.cast_nonneg n)).trans
    field_simp
    nlinarith
  have htri := abs_sub_le ((n : ℝ) * q) (n * α) z
  have hgap := rat_multiple_gap q hn (by omega) z
  have hscale : 1 / (q.den : ℝ) = 2 * (1 / (2 * (q.den : ℝ))) := by field_simp
  linarith

/-- Pack signed residues lying in [-d,d] into bins of width 1/L. -/
theorem card_of_separated {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {d L : ℝ} (hd : 0 ≤ d) (hL : 0 < L)
    (hnear : ∀ i ∈ s, |f i| ≤ d)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / L ≤ |f i - f j|) :
    (s.card : ℝ) ≤ 2 * d * L + 1 := by
  let bin (i : ι) : ℤ := ⌊(f i + d) * L⌋
  let cap : ℤ := ⌊2*d*L⌋
  have hm : Set.MapsTo bin (s : Set ι) (Finset.Icc 0 cap : Finset ℤ) := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hnear i hi)
    exact Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (by linarith) hL.le),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hL.le)⟩
  have hinj : Set.InjOn bin (s : Set ι) := by
    intro i hi j hj heq
    by_contra hn
    have hdist := (div_le_iff₀ hL).mp (hsep i hi j hj hn)
    change ⌊(f i + d) * L⌋ = ⌊(f j + d) * L⌋ at heq
    have hi₀ := Int.floor_le ((f i + d)*L)
    have hi₁ := Int.lt_floor_add_one ((f i + d)*L)
    rw [heq] at hi₀ hi₁
    have hj₀ := Int.floor_le ((f j + d)*L)
    have hj₁ := Int.lt_floor_add_one ((f j + d)*L)
    rw [← abs_of_pos hL, ← abs_mul] at hdist
    have h := abs_lt.mpr
      (show -(1 : ℝ) < (f i - f j)*L ∧ (f i - f j)*L < 1 from
        ⟨by linarith, by linarith⟩)
    exact (not_lt_of_ge hdist) h
  have hcount := Finset.card_le_card_of_injOn bin hm hinj
  rw [Int.card_Icc, sub_zero] at hcount
  have hcap : 0 ≤ cap := Int.floor_nonneg.mpr (by positivity)
  have hc : (s.card : ℤ) ≤ cap + 1 :=
    (Int.ofNat_le.mpr hcount).trans_eq (Int.toNat_of_nonneg (by omega))
  have hc' : (s.card : ℝ) ≤ (cap : ℝ) + 1 := by exact_mod_cast hc
  have hfloor : (cap : ℝ) ≤ 2*d*L := Int.floor_le _
  linarith

/-- In any interval of length at most half the denominator, only
`1 + 4*d*q.den` indices can lie within `d` of the nearest integer. -/
theorem near_card_in_block (α : ℝ) (q : ℚ) (happrox : |α - q| ≤ 1 / (q.den : ℝ)^2)
    (s : Finset ℕ) {d : ℝ} (hd : 0 ≤ d)
    (span : ∀ i ∈ s, ∀ j ∈ s, i < j → 2*(j-i) ≤ q.den)
    (near : ∀ i ∈ s, |(i : ℝ)*α - (round ((i : ℝ)*α) : ℤ)| ≤ d) :
    (s.card : ℝ) ≤ 4*d*q.den + 1 := by
  let res (i : ℕ) : ℝ := (i : ℝ)*α - (round ((i : ℝ)*α) : ℤ)
  have hk : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have sep (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i < j) :
      1 / (2 * (q.den : ℝ)) ≤ |res j - res i| := by
    have h := real_multiple_gap α q happrox (Nat.sub_pos_of_lt hij) (span i hi j hj hij)
      (round ((j : ℝ)*α) - round ((i : ℝ)*α))
    dsimp only [res]
    rw [Nat.cast_sub hij.le, Int.cast_sub] at h
    convert h using 2
    ring
  have h := card_of_separated s res hd (show 0 < 2*(q.den : ℝ) by positivity) near
    (fun i hi j hj hn => by
      rcases lt_or_gt_of_ne hn with h | h
      · rw [abs_sub_comm]
        exact sep i hi j hj h
      · exact sep j hj i hi h)
  linarith

/-- Split a block of geometric row bounds at distance `d` from the
nearest integer. Rows at zero distance are covered by `trivial_bound`. -/
theorem sum_rows_in_block (α : ℝ) (q : ℚ) (happrox : |α - q| ≤ 1 / (q.den : ℝ)^2)
    (s : Finset ℕ) {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) (row : ℕ → ℝ)
    (span : ∀ i ∈ s, ∀ j ∈ s, i < j → 2*(j-i) ≤ q.den)
    (trivial_bound : ∀ i ∈ s, row i ≤ T)
    (away_bound : ∀ i ∈ s, d < |(i : ℝ)*α - (round ((i : ℝ)*α) : ℤ)| →
      row i ≤ 1/d) :
    ∑ i ∈ s, row i ≤ (4*d*q.den + 1)*T + s.card / d := by
  classical
  let near (i : ℕ) := |(i : ℝ)*α - (round ((i : ℝ)*α) : ℤ)| ≤ d
  have hcount := near_card_in_block α q happrox (s.filter near) hd.le
    (fun i hi j hj h => span i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 h)
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  calc
    ∑ i ∈ s, row i ≤ ∑ i ∈ s, ((if near i then T else 0) + 1/d) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : near i
      · rw [if_pos h]
        exact (trivial_bound i hi).trans (le_add_of_nonneg_right (by positivity))
      · rw [if_neg h, zero_add]
        exact away_bound i hi (lt_of_not_ge h)
    _ = ((s.filter near).card : ℝ) * T + s.card / d := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [div_eq_mul_inv]
    _ ≤ _ := by gcongr

/-- A full interval of arbitrary length. The mesh of adjacent blocks has
width `(q.den+1)/2`; the bound applies equally to short or long intervals. -/
theorem sum_rows_in_interval (α : ℝ) (q : ℚ) (happrox : |α - q| ≤ 1 / (q.den : ℝ)^2)
    (start width : ℕ) {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) (row : ℕ → ℝ)
    (trivial_bound : ∀ i ∈ Finset.Ico start (start+width), row i ≤ T)
    (away_bound : ∀ i ∈ Finset.Ico start (start+width),
      d < |(i : ℝ)*α - (round ((i : ℝ)*α) : ℤ)| → row i ≤ 1/d) :
    ∑ i ∈ Finset.Ico start (start+width), row i ≤
      (2*width/(q.den : ℝ) + 1)*(4*d*q.den + 1)*T + width/d := by
  classical
  let s := Finset.Ico start (start+width)
  let len := (q.den+1)/2
  let tags := Finset.range (width/len+1)
  let tag := fun i : ℕ => (i-start)/len
  let bucket := fun k => s.filter (fun i => tag i = k)
  have hk := q.pos
  have hlen : 0 < len := by dsimp [len]; omega
  have hmaps : ∀ i ∈ s, tag i ∈ tags := by
    intro i hi
    have h := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hspan (k i j : ℕ) (hi : i ∈ bucket k) (hj : j ∈ bucket k) (h : i < j) :
      2*(j-i) ≤ q.den := by
    obtain ⟨him, hit⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjm, hjt⟩ := Finset.mem_filter.mp hj
    have h₁ := (Finset.mem_Ico.mp him).1
    have h₂ := (Finset.mem_Ico.mp hjm).1
    change (i-start)/len = k at hit
    change (j-start)/len = k at hjt
    have hlo := Nat.div_mul_le_self (i-start) len
    rw [hit, mul_comm] at hlo
    have hhi := Nat.lt_mul_div_succ (j-start) hlen
    rw [hjt, Nat.mul_add, Nat.mul_one] at hhi
    have hlen' : 2*len ≤ q.den+1 := by dsimp [len]; omega
    omega
  have hb (k : ℕ) : ∑ i ∈ bucket k, row i ≤
      (4*d*q.den+1)*T + (bucket k).card/d :=
    sum_rows_in_block α q happrox (bucket k) hd hT row
      (fun i hi j hj => hspan k i j hi hj)
      (fun i hi => trivial_bound i (Finset.mem_filter.mp hi).1)
      (fun i hi => away_bound i (Finset.mem_filter.mp hi).1)
  have hc : ∑ k ∈ tags, ((bucket k).card : ℝ) = (width : ℝ) := by
    have h : ∑ k ∈ tags, (bucket k).card = width := by
      calc
        _ = s.card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
        _ = width := by simp [s]
    exact_mod_cast h
  have htags : (tags.card : ℝ) ≤ 2*width/(q.den : ℝ)+1 := by
    have hkl : q.den ≤ 2*len := by dsimp [len]; omega
    have hnat := (Nat.mul_le_mul_left (width/len) hkl).trans
      (show width/len*(2*len) ≤ 2*width by
        have h := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self width len)
        simpa [Nat.mul_left_comm, Nat.mul_assoc] using h)
    have hreal : (↑(width/len) : ℝ) * q.den ≤ 2*width := by exact_mod_cast hnat
    have := (le_div_iff₀ (show (0 : ℝ) < q.den by exact_mod_cast hk)).mpr hreal
    simpa [tags] using add_le_add_left this 1
  change ∑ i ∈ s, row i ≤ _
  calc
    _ = ∑ k ∈ tags, ∑ i ∈ bucket k, row i :=
      (Finset.sum_fiberwise_of_maps_to hmaps row).symm
    _ ≤ ∑ k ∈ tags, ((4*d*q.den+1)*T + (bucket k).card/d) :=
      Finset.sum_le_sum (fun k _ => hb k)
    _ = tags.card*((4*d*q.den+1)*T) + width/d := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, hc]
      simp
    _ ≤ _ := by
      rw [mul_assoc (2*width/(q.den : ℝ)+1)]
      gcongr

end A081767Spacing
end

-- Bilinear
section
namespace A081767Bilinear

/-- If no multiple of order at most L is near an integer, Dirichlet's
reduced approximant at height N automatically has denominator larger than L. -/
theorem separated_denominator (x : ℝ) (L N : ℕ) (hN : 0 < N)
    (sep : ∀ k : ℕ, 0 < k → k ≤ L → ∀ a : ℤ,
      1 / ((N : ℝ) + 1) < |(k : ℝ) * x - (a : ℝ)|) :
    ∃ q : ℚ, L < q.den ∧ q.den ≤ N ∧ |x - q| ≤ 1 / (q.den : ℝ)^2 := by
  obtain ⟨q, h, hn⟩ := Real.exists_rat_abs_sub_le_and_den_le x hN
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hd' : (q.den : ℝ) ≤ N := by exact_mod_cast hn
  have he : (q : ℝ) * q.den = q.num := by
    have hq : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
    rw [hq, div_mul_cancel₀ _ hd.ne']
  refine ⟨q, ?_, hn, ?_⟩
  · by_contra! hsmall
    have he' : |(q.den : ℝ) * x - (q.num : ℝ)| = |x - q| * q.den := by
      rw [← he, mul_comm (q.den : ℝ) x, ← sub_mul, abs_mul, abs_of_pos hd]
    have h' := sep q.den q.pos hsmall q.num
    rw [he'] at h'
    rw [← div_div] at h
    exact (not_lt_of_ge ((le_div_iff₀ hd).mp h)) h'
  · exact h.trans (one_div_le_one_div_of_le (by positivity)
      (show (q.den : ℝ)^2 ≤ ((N : ℝ) + 1) * q.den by rw [pow_two]; gcongr; linarith))

/-- The length bound for one geometric progression, including the resonant case. -/
theorem row_length (z : ℂ) (hz : ‖z‖ = 1) (a b : ℕ) :
    ‖∑ t ∈ Finset.Ico a b, z^t‖ ≤ (b - a : ℕ) := by
  calc
    _ ≤ ∑ t ∈ Finset.Ico a b, ‖z^t‖ := norm_sum_le _ _
    _ = _ := by simp [norm_pow, hz]

/-- A nonresonant row is bounded uniformly in its length. -/
theorem row_oscillation (z : ℂ) (hz : ‖z‖ = 1) (h : z ≠ 1) {a b : ℕ} (hab : a ≤ b) :
    ‖∑ t ∈ Finset.Ico a b, z^t‖ ≤ 2 / ‖z-1‖ := by
  rw [geom_sum_Ico h hab, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖z ^ b‖ + ‖z ^ a‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow, hz]; norm_num

/-- Remove any prime mask after summing along the unrestricted variable.
Only rows near resonance pay the full row length T. -/
theorem masked_rows (z : ℂ) (hz : ‖z‖ = 1) (rows mask : Finset ℕ)
    (hmask : mask ⊆ rows) (lo hi : ℕ → ℕ)
    (ordered : ∀ r ∈ mask, lo r ≤ hi r) (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ)
    (length : ∀ r ∈ mask, ((hi r - lo r : ℕ) : ℝ) ≤ T) :
    ‖∑ r ∈ mask, ∑ t ∈ Finset.Ico (lo r) (hi r), (z^r)^t‖ ≤
      ((rows.filter (fun r => ‖z^r-1‖ < δ)).card : ℝ) * T + rows.card * (2/δ) := by
  classical
  by_cases hm : mask.Nonempty
  · calc
      _ ≤ ∑ r ∈ mask, ‖∑ t ∈ Finset.Ico (lo r) (hi r), (z^r)^t‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ mask, ((if ‖z^r-1‖ < δ then (1 : ℝ) else 0) * T + 2/δ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hzr : ‖z^r‖ = 1 := by simp [norm_pow, hz]
        by_cases hnear : ‖z^r-1‖ < δ
        · simp only [if_pos hnear, one_mul]
          exact ((row_length _ hzr _ _).trans (length r hr)).trans
            (le_add_of_nonneg_right (by positivity))
        · simp only [if_neg hnear, zero_mul, zero_add]
          have hd : δ ≤ ‖z^r-1‖ := le_of_not_gt hnear
          have hne : z^r ≠ 1 := by intro he; simp [he] at hd; linarith
          exact (row_oscillation _ hzr hne (ordered r hr)).trans
            (div_le_div_of_nonneg_left (by norm_num) hδ hd)
      _ ≤ ∑ r ∈ rows, ((if ‖z^r-1‖ < δ then (1 : ℝ) else 0) * T + 2/δ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hmask
        intro r _ _
        split_ifs <;> positivity
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
        simp
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hm, Finset.sum_empty, norm_zero]
    positivity

end A081767Bilinear
end

-- Nonresonance
section
namespace A081767Nonresonance

/-- A separated family of real frequencies of width 2W can approach only
O(W+1) integers. Each such integer accounts for at most 1+2δL frequencies
when their spacing is at least 1/L. -/
theorem integer_bands {ι : Type*} (s : Finset ι) (f : ι → ℝ) (center W δ L : ℝ)
    (hw : 0 ≤ W) (hd : 0 ≤ δ) (hL : 0 < L)
    (window : ∀ i ∈ s, |f i - center| ≤ W)
    (spacing : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / L ≤ |f i - f j|) :
    ((s.filter (fun i => |f i - round (f i)| ≤ δ)).card : ℝ) ≤
      (2*(W+δ)+1) * (2*δ*L+1) := by
  classical
  let bad := s.filter fun i => |f i - round (f i)| ≤ δ
  let b (i : ι) := round (f i)
  change (bad.card : ℝ) ≤ _
  have image_bound : ((bad.image b).card : ℝ) ≤ 2*(W+δ)+1 := by
    have h := A081767Spacing.card_of_separated (bad.image b)
      (fun k : ℤ => (k : ℝ)-center) (add_nonneg hw hd) (by norm_num : (0:ℝ) < 1)
    simp only [one_div_one, mul_one] at h
    apply h
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have hclose := (Finset.mem_filter.mp hi).2
      have hwin := window i (Finset.mem_filter.mp hi).1
      change |((round (f i) : ℤ) : ℝ) - center| ≤ _
      linarith [abs_sub_le (round (f i) : ℝ) (f i) center, abs_sub_comm (f i) (round (f i) : ℝ)]
    · intro i _ j _ hij
      rw [sub_sub_sub_cancel_right]
      have hz : (1 : ℤ) ≤ |i-j| := by
        have : 0 < |i-j| := abs_pos.mpr (sub_ne_zero.mpr hij)
        omega
      exact_mod_cast hz
  have hnat := Finset.card_eq_sum_card_image b bad
  have hreal : (bad.card : ℝ) =
      ∑ k ∈ bad.image b, ((bad.filter (fun i => b i = k)).card : ℝ) := by exact_mod_cast hnat
  rw [hreal]
  calc
    _ ≤ ∑ _k ∈ bad.image b, (2*δ*L+1) := by
      apply Finset.sum_le_sum
      intro k _
      apply A081767Spacing.card_of_separated _ (fun i => f i-(k:ℝ)) hd hL
      · intro i hi
        obtain ⟨hib, hi'⟩ := Finset.mem_filter.mp hi
        rw [← hi']
        exact (Finset.mem_filter.mp hib).2
      · intro i hi j hj hij
        rw [sub_sub_sub_cancel_right]
        exact spacing i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
          j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1 hij
    _ = ((bad.image b).card : ℝ) * (2*δ*L+1) := by simp [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right image_bound (by positivity)

/-- Each inverse-power Fourier coordinate varies slowly on x,y ≥ P. -/
theorem inverse_power_difference (j : ℕ) {x y P : ℝ}
    (hP : 1 ≤ P) (hx : P ≤ x) (hy : P ≤ y) :
    |x⁻¹ ^ j - y⁻¹ ^ j| ≤ (j : ℝ) * |x-y| / P^2 := by
  have hp : 0 < P := by linarith
  have hx' := hp.trans_le hx
  have hy' := hp.trans_le hy
  have h1 : max |x⁻¹| |y⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hx'.le), abs_of_nonneg (inv_nonneg.mpr hy'.le)]
    exact max_le (inv_le_one_of_one_le₀ (hP.trans hx)) (inv_le_one_of_one_le₀ (hP.trans hy))
  have hi : |x⁻¹-y⁻¹| = |x-y| / (x*y) := by
    have h : x⁻¹-y⁻¹=(y-x)/(x*y) := by field_simp
    rw [h, abs_div, abs_of_pos (mul_pos hx' hy'), abs_sub_comm y x]
  calc
    _ ≤ |x⁻¹-y⁻¹| * j * max |x⁻¹| |y⁻¹| ^ (j-1) := abs_pow_sub_pow_le _ _ _
    _ ≤ |x⁻¹-y⁻¹| * j * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_one₀ ((abs_nonneg _).trans (le_max_left _ _)) h1
    _ = (j : ℝ) * |x-y| / (x*y) := by rw [hi]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [pow_two]
      gcongr

/-- Finite perturbation in the two-prime phase when the larger prime varies. -/
noncomputable def inversePart (s : Finset ℕ) (h : ℕ → ℝ) (q x : ℝ) : ℝ :=
  q * ∑ j ∈ s, h j * x⁻¹ ^ j

theorem inversePart_difference (s : Finset ℕ) (h : ℕ → ℝ) {q x y P : ℝ}
    (hq : 0 ≤ q) (hP : 1 ≤ P) (hx : P ≤ x) (hy : P ≤ y) :
    |inversePart s h q x - inversePart s h q y| ≤
      (q * (∑ j ∈ s, |h j| * j) / P^2) * |x-y| := by
  have he : inversePart s h q x - inversePart s h q y =
      q * ∑ j ∈ s, h j * (x⁻¹ ^ j - y⁻¹ ^ j) := by
    simp only [inversePart, mul_sub, Finset.sum_sub_distrib]
  rw [he, abs_mul, abs_of_nonneg hq]
  have hs : |∑ j ∈ s, h j * (x⁻¹ ^ j - y⁻¹ ^ j)| ≤
      (∑ j ∈ s, |h j| * j) * (|x-y| / P^2) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [abs_mul]
    calc
      _ ≤ |h j| * ((j:ℝ) * |x-y| / P^2) :=
        mul_le_mul_of_nonneg_left (inverse_power_difference j hP hx hy) (abs_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hs hq).trans_eq (by ring)

/-- In a dyadic block a frequency with a linear part of slope A and a
perturbation of Lipschitz constant at most |A|/2 is nonresonant outside
the indicated number of integers. This bound does not assume the integers
being counted are prime. -/
theorem linear_perturbation (P : ℕ) (A δ : ℝ) (g : ℕ → ℝ)
    (hA : A ≠ 0) (hd : 0 ≤ δ)
    (gdiff : ∀ i ∈ Finset.Icc P (2*P), ∀ j ∈ Finset.Icc P (2*P),
      |g i - g j| ≤ (|A|/2) * |(i:ℝ)-j|) :
    (((Finset.Icc P (2*P)).filter (fun i =>
      |(A*i+g i) - round (A*i+g i)| ≤ δ)).card : ℝ) ≤
      (2 * ((3/2:ℝ) * |A| * P + δ) + 1) * (2*δ*(2 / |A|)+1) := by
  let s := Finset.Icc P (2*P)
  let f (n : ℕ) : ℝ := A*n + g n
  have hpos := abs_pos.mpr hA
  have hp : P ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have he (i j : ℕ) : f i-f j = A*((i:ℝ)-j)+(g i-g j) := by dsimp [f]; ring
  apply integer_bands s f (f P) _ _ _ (by positivity) hd (by positivity)
  · intro i hi
    have hlo := (Finset.mem_Icc.mp hi).1
    have hhi := (Finset.mem_Icc.mp hi).2
    have hle : |(i:ℝ)-P| ≤ P := by
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo))]
      have : (i:ℝ) ≤ 2*P := by exact_mod_cast hhi
      linarith
    rw [he]
    calc
      _ ≤ |A*((i:ℝ)-P)| + |g i-g P| := abs_add_le _ _
      _ ≤ |A| * |(i:ℝ)-P| + (|A|/2) * |(i:ℝ)-P| := by
        rw [abs_mul]; gcongr; exact gdiff i hi P hp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hle hpos.le]
  · intro i hi j hj hn
    have hdist : (1:ℝ) ≤ |(i:ℝ)-j| := by
      have hij : (i:ℤ) ≠ j := by exact_mod_cast hn
      have : (1:ℤ) ≤ |(i:ℤ)-j| := by
        have h := abs_pos.mpr (sub_ne_zero.mpr hij)
        omega
      exact_mod_cast this
    have h₁ := abs_sub_le (f i-f j) 0 (g i-g j)
    have hdif : (f i-f j)-(g i-g j) = A*((i:ℝ)-j) := by rw [he]; ring
    rw [hdif, abs_mul, sub_zero, zero_sub, abs_neg] at h₁
    have hh := gdiff i hi j hj
    have ha : (1:ℝ)/(2/|A|)=|A|/2 := by field_simp
    rw [ha]
    nlinarith [mul_le_mul_of_nonneg_left hdist hpos.le]

/-- A small phase is automatically separated at all low multiples when its
magnitude is in the indicated window. -/
theorem small_phase_denominator (x : ℝ) (L N : ℕ) (hN : 0 < N)
    (hsmall : (L : ℝ) * |x| ≤ 1/2) (hlarge : 1/((N:ℝ)+1) < |x|) :
    ∃ q : ℚ, L < q.den ∧ q.den ≤ N ∧ |x-q| ≤ 1/(q.den:ℝ)^2 := by
  apply A081767Bilinear.separated_denominator x L N hN
  intro k hk hkl a
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkl' : (k:ℝ) ≤ L := by exact_mod_cast hkl
  have he : |(k:ℝ)*x| = (k:ℝ)*|x| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hlow : |x| ≤ |(k:ℝ)*x| := by
    rw [he]; simpa using mul_le_mul_of_nonneg_right hk' (abs_nonneg x)
  by_cases ha : a=0
  · simpa [ha] using hlarge.trans_le hlow
  have ha' : (1:ℝ) ≤ |(a:ℝ)| := by
    have hi : (1:ℤ) ≤ |a| := by have := abs_pos.mpr ha; omega
    exact_mod_cast hi
  have hup : |(k:ℝ)*x| ≤ 1/2 := by
    rw [he]; exact (mul_le_mul_of_nonneg_right hkl' (abs_nonneg x)).trans hsmall
  have h := abs_sub_le (a:ℝ) ((k:ℝ)*x) 0
  rw [sub_zero, sub_zero, abs_sub_comm (a:ℝ)] at h
  linarith

/-- Points with some resonant multiple at most L are the only possible
exceptions to the denominator conclusion. -/
noncomputable def resonant (points : Finset ℕ) (f : ℕ → ℝ) (L : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 L).biUnion fun k =>
    points.filter fun i => |(k:ℝ)*f i - round ((k:ℝ)*f i)| ≤ δ

theorem denominator_off_resonant (points : Finset ℕ) (f : ℕ → ℝ) (L N : ℕ)
    (hN : 0 < N) {i : ℕ} (hi : i ∈ points)
    (hgood : i ∉ resonant points f L (1/((N:ℝ)+1))) :
    ∃ q : ℚ, L < q.den ∧ q.den ≤ N ∧ |f i-q| ≤ 1/(q.den:ℝ)^2 := by
  apply A081767Bilinear.separated_denominator _ L N hN
  intro k hk hkl a
  have hn : 1/((N:ℝ)+1) < |(k:ℝ)*f i - round ((k:ℝ)*f i)| := by
    by_contra! h
    exact hgood (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hkl⟩,
      Finset.mem_filter.mpr ⟨hi, h⟩⟩)
  exact hn.trans_le (round_le _ _)

theorem resonant_count (P L : ℕ) (A δ : ℝ) (g : ℕ → ℝ)
    (hA : A ≠ 0) (hd : 0 ≤ δ)
    (gdiff : ∀ i ∈ Finset.Icc P (2*P), ∀ j ∈ Finset.Icc P (2*P),
      |g i - g j| ≤ (|A|/2) * |(i:ℝ)-j|) :
    ((resonant (Finset.Icc P (2*P)) (fun i => A*i+g i) L δ).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 L,
        (2 * ((3/2:ℝ) * |(k:ℝ)*A| * P + δ) + 1) * (2*δ*(2 / |(k:ℝ)*A|)+1) := by
  classical
  let points := Finset.Icc P (2*P)
  let E (k : ℕ) := points.filter fun i =>
    |(k:ℝ)*(A*i+g i)-round ((k:ℝ)*(A*i+g i))| ≤ δ
  change (((Finset.Icc 1 L).biUnion E).card : ℝ) ≤ _
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 L, ((E k).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hkpos : (0:ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have h := linear_perturbation P ((k:ℝ)*A) δ (fun i => (k:ℝ)*g i)
        (mul_ne_zero hkpos.ne' hA) hd
      have hpoint : ∀ i ∈ points, ∀ j ∈ points,
          |(k:ℝ)*g i - (k:ℝ)*g j| ≤ (|(k:ℝ)*A| / 2) * |(i:ℝ)-j| := by
        intro i hi j hj
        rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hkpos]
        calc
          _ ≤ (k:ℝ)*((|A|/2)*|(i:ℝ)-j|) :=
            mul_le_mul_of_nonneg_left (gdiff i hi j hj) hkpos.le
          _ = _ := by ring
      simpa only [E, points, mul_add, mul_assoc] using h hpoint

end A081767Nonresonance
end

-- PrimePairPhase
section
open A081767Nonresonance

namespace A081767PairPhase

/-- The rational-function frequency after writing n=mpq. The coefficient
functions are integer Fourier modes cast to reals in applications. -/
noncomputable def phase (S J : Finset ℕ) (h k : ℕ → ℝ) (p q : ℝ) : ℝ :=
  p * (∑ j ∈ J, k j * q⁻¹ ^ j) + inversePart S h q p

/-- The linear coefficient is approximated by its first nonzero term. -/
theorem leading_error {r : ℕ} (S : Finset ℕ) (k : ℕ → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (hr : r ∈ S) (hle : ∀ j ∈ S, r ≤ j) :
    |(∑ j ∈ S, k j * q⁻¹ ^ j) - k r * q⁻¹ ^ r| ≤
       (∑ j ∈ S.erase r, |k j|) * q⁻¹ ^ (r+1) := by
  classical
  have hq0 : 0 < q := by linarith
  have hneg := inv_nonneg.mpr hq0.le
  have hqi := inv_le_one_of_one_le₀ hq
  rw [← Finset.sum_erase_add S (fun j => k j * q⁻¹ ^ j) hr, add_sub_cancel_right, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [abs_mul, abs_of_nonneg (pow_nonneg hneg _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hne := (Finset.mem_erase.mp hj).1
  have hge := hle j (Finset.mem_erase.mp hj).2
  exact pow_le_pow_of_le_one hneg hqi (by omega)

/-- Concrete two-sided comparison with the first nonzero monomial. -/
theorem coefficient_bounds {r : ℕ} (S : Finset ℕ) (k : ℕ → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (hr : r ∈ S) (hle : ∀ j ∈ S, r ≤ j)
    (hdom : 2 * (∑ j ∈ S.erase r, |k j|) ≤ q * |k r|) :
    (|k r| / 2) * q⁻¹ ^ r ≤ |∑ j ∈ S, k j * q⁻¹ ^ j| ∧
      |∑ j ∈ S, k j * q⁻¹ ^ j| ≤ (3 * |k r| / 2) * q⁻¹ ^ r := by
  have hq0 : 0 < q := by linarith
  have hqe : 0 ≤ q⁻¹ ^ r := pow_nonneg (inv_nonneg.mpr hq0.le) _
  have err := leading_error S k hq hr hle
  have hdiv : (∑ j ∈ S.erase r, |k j|) / q ≤ |k r| / 2 := by
    apply (div_le_iff₀ hq0).mpr
    linarith
  have he : (∑ j ∈ S.erase r, |k j|) * q⁻¹ ^ (r+1) ≤ (|k r| / 2) * q⁻¹ ^ r := by
    rw [pow_succ]; calc
      _ = ((∑ j ∈ S.erase r, |k j|)/q) * q⁻¹ ^ r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiv hqe
  have habs : |k r * q⁻¹ ^ r| = |k r| * q⁻¹ ^ r := by rw [abs_mul, abs_of_nonneg hqe]
  have hl := abs_sub_le (k r * q⁻¹ ^ r) (∑ j ∈ S, k j * q⁻¹ ^ j) 0
  have hu := abs_sub_le (∑ j ∈ S, k j * q⁻¹ ^ j) (k r * q⁻¹ ^ r) 0
  rw [sub_zero, sub_zero, habs, abs_sub_comm] at hl
  rw [sub_zero, sub_zero, habs] at hu
  constructor <;> nlinarith [err.trans he]

/-- Bound the exceptional larger integers p on a dyadic block for this actual
two-prime phase. The inequality on the linear coefficient guarantees that
the inverse-power perturbation cannot cancel its slope. -/
theorem exceptional_large (P L : ℕ) (S J : Finset ℕ) (h k : ℕ → ℝ) (q δ : ℝ)
    (hP : 1 ≤ P) (hq : 0 ≤ q) (hd : 0 ≤ δ)
    (hB : (∑ j ∈ J, k j * q⁻¹ ^ j) ≠ 0)
    (hdom : q * (∑ j ∈ S, |h j| * j) / (P:ℝ)^2 ≤ |∑ j ∈ J, k j * q⁻¹ ^ j| / 2) :
    let B := ∑ j ∈ J, k j * q⁻¹ ^ j
    ((resonant (Finset.Icc P (2*P)) (fun p => phase S J h k p q) L δ).card : ℝ) ≤
      ∑ l ∈ Finset.Icc 1 L,
        (2*((3/2:ℝ) * |(l:ℝ)*B| * P + δ)+1) * (2*δ*(2 / |(l:ℝ)*B|)+1) := by
  dsimp only
  let B := ∑ j ∈ J, k j * q⁻¹ ^ j
  have gdiff : ∀ i ∈ Finset.Icc P (2*P), ∀ j ∈ Finset.Icc P (2*P),
      |inversePart S h q i - inversePart S h q j| ≤ (|B| / 2) * |(i:ℝ)-j| := by
    intro i hi j hj
    have hPi := (Finset.mem_Icc.mp hi).1
    have hPj := (Finset.mem_Icc.mp hj).1
    exact (inversePart_difference S h hq (by exact_mod_cast hP : (1:ℝ) ≤ P)
      (by exact_mod_cast hPi) (by exact_mod_cast hPj)).trans
        (mul_le_mul_of_nonneg_right hdom (abs_nonneg _))
  simpa only [phase, B, mul_comm B] using
    resonant_count P L B δ (fun i => inversePart S h q i) hB hd gdiff

/-- A four-term bound for the union over low multiples. The denominator
exclusion will be applied with L very small compared with P, 1/ |B|, and
1/δ, and P|B| large. -/
theorem relative_resonant_count (P L : ℕ) (B δ : ℝ) (g : ℕ → ℝ)
    (hP : 0 < P) (hB : B ≠ 0) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (gdiff : ∀ i ∈ Finset.Icc P (2*P), ∀ j ∈ Finset.Icc P (2*P),
      |g i-g j| ≤ (|B| / 2) * |(i:ℝ)-j|) :
    ((resonant (Finset.Icc P (2*P)) (fun i => B*i+g i) L δ).card : ℝ) / P ≤
      12*(L:ℝ)^2*δ + 3*(L:ℝ)^2* |B| +
      12*L*δ/((P:ℝ)* |B|) + 3*L/P := by
  have hb := abs_pos.mpr hB
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hbound := resonant_count P L B δ g hB hd gdiff
  let F := (3*(L:ℝ)* |B| * P+3) * (4*δ/ |B|+1)
  have hterm (l : ℕ) (hl : l ∈ Finset.Icc 1 L) :
      (2*((3/2:ℝ) * |(l:ℝ)*B| * P + δ)+1) * (2*δ*(2 / |(l:ℝ)*B|)+1) ≤ F := by
    have hlo : (1:ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
    have hhi : (l:ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.mp hl).2
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
    have hcomp : |B| ≤ (l:ℝ)* |B| := by
      simpa using mul_le_mul_of_nonneg_right hlo hb.le
    have hcomp' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhi hb.le) hp.le
    have hrec : 2/((l:ℝ)* |B|) ≤ 2/ |B| := div_le_div_of_nonneg_left (by norm_num) hb hcomp
    dsimp only [F]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · nlinarith
    · calc
        _ ≤ 2*δ*(2/ |B|)+1 := by gcongr
        _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  simp only [Nat.add_one_sub_one] at hsum
  calc
    _ ≤ (L:ℝ)*F/P := div_le_div_of_nonneg_right (hbound.trans hsum) hp.le
    _ = _ := by dsimp [F]; field_simp; ring

/-- An explicit power saving in the large-frequency region. E is free to
grow with X, and only the displayed scale separations are needed. -/
theorem exceptional_fraction (P L : ℕ) (B δ E : ℝ) (g : ℕ → ℝ)
    (hP : 0 < P) (hB : B ≠ 0) (hE : 1 ≤ E) (hL : (L:ℝ) ≤ E)
    (hd : 0 ≤ δ) (hδ : δ ≤ 1/E^5) (hcoef : |B| ≤ 1/E^5)
    (hsize : E^5 ≤ (P:ℝ)) (hmain : 1 ≤ (P:ℝ) * |B|)
    (gdiff : ∀ i ∈ Finset.Icc P (2*P), ∀ j ∈ Finset.Icc P (2*P),
      |g i-g j| ≤ (|B|/2) * |(i:ℝ)-j|) :
    ((resonant (Finset.Icc P (2*P)) (fun i => B*i+g i) L δ).card : ℝ) / P ≤ 30/E^3 := by
  have he : 0 < E := zero_lt_one.trans_le hE
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have h5 : (1:ℝ) ≤ E^5 := one_le_pow₀ hE
  have inv5 : 1/E^5 ≤ (1:ℝ) := (div_le_one (by positivity)).mpr h5
  have coeff1 (z:ℝ) (hz : 0 ≤ z) (ht : z ≤ 1/E^5) : (L:ℝ)^2*z ≤ 1/E^3 := by
    calc
      _ ≤ E^2*(1/E^5) := by gcongr
      _ = _ := by field_simp
  have lδ : (L:ℝ)*δ ≤ 1/E^3 := by
    calc
      _ ≤ E*(1/E^5) := by gcongr
      _ ≤ E^2*(1/E^5) := by gcongr; nlinarith
      _ = _ := by field_simp
  have lP : (L:ℝ)/P ≤ 1/E^3 := by
    calc
      _ ≤ E/E^5 := div_le_div₀ (by positivity) hL (by positivity) hsize
      _ ≤ E^2/E^5 := by gcongr; nlinarith
      _ = _ := by field_simp
  have lb : (L:ℝ)*δ/((P:ℝ)*|B|) ≤ 1/E^3 := by
    exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) hd) hmain).trans lδ
  have bound := relative_resonant_count P L B δ g hP hB hd (hδ.trans inv5) gdiff
  apply bound.trans
  calc
    _ = 12*((L:ℝ)^2*δ) + 3*((L:ℝ)^2 * |B|) +
        12*((L:ℝ)*δ/((P:ℝ) * |B|)) + 3*((L:ℝ)/P) := by ring
    _ ≤ 12*(1/E^3)+3*(1/E^3)+12*(1/E^3)+3*(1/E^3) := by
      gcongr
      · exact coeff1 _ hd hδ
      · exact coeff1 _ (abs_nonneg _) hcoef
    _ = _ := by ring

end A081767PairPhase
end

-- PhaseScale
section
open Filter A081767Scale
open scoped Topology

namespace A081767PhaseScale

variable {ι : Type*} {l : Filter ι} {X p q : ι → ℝ} {u v : ℝ}

theorem to_top (hX : Tendsto X l atTop) (hf : HasScale l X q v) (hv : 0 < v) :
    Tendsto q l atTop := by
  apply tendsto_atTop.2
  intro t
  have h := (A081767Scale.const hX (show 0 < max t 1 from lt_of_lt_of_le zero_lt_one (le_max_right _ _))).eventually_lt hf hX hv
  exact h.mono fun i hi => (le_max_left _ _).trans hi.le

/-- A nonzero inverse-power polynomial has the exponent of its first term. -/
theorem coefficient_scale (hX : Tendsto X l atTop) (hq : HasScale l X q v) (hv : 0 < v)
    (S : Finset ℕ) (k : ℕ → ℝ) {r : ℕ} (hr : r ∈ S)
    (hmin : ∀ j ∈ S, r ≤ j) (hk : k r ≠ 0) :
    HasScale l X (fun i => |∑ j ∈ S, k j * (q i)⁻¹ ^ j|) (-(r:ℝ)*v) := by
  have ht := to_top hX hq hv
  have hki := abs_pos.mpr hk
  have hqinv : HasScale l X (fun i => (q i)⁻¹) (-v) := by
    simpa using (A081767Scale.const hX zero_lt_one).div hq
  have hp : HasScale l X (fun i => (q i)⁻¹ ^ r) (-(r:ℝ)*v) := by
    simpa only [neg_mul, mul_neg] using hqinv.npow r
  have hl := hp.const_mul hX (show 0 < |k r|/2 by positivity)
  have hu := hp.const_mul hX (show 0 < 3 * |k r|/2 by positivity)
  refine of_bounds hX hl hu ?_
  filter_upwards [ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (2*(∑ j ∈ S.erase r, |k j|)/ |k r|)] with i h1 h2
  exact A081767PairPhase.coefficient_bounds S k h1 hr hmin ((div_le_iff₀ hki).mp h2)

theorem abs_phase (hX : Tendsto X l atTop) (hp : HasScale l X p u) (hq : HasScale l X q v)
    (hu : 0 < u) (hv : 0 < v) (S J : Finset ℕ) (h k : ℕ → ℝ) {s r : ℕ}
    (hs : s ∈ S) (hsmin : ∀ j ∈ S, s ≤ j) (h₀ : h s ≠ 0)
    (hr : r ∈ J) (hrmin : ∀ j ∈ J, r ≤ j) (k₀ : k r ≠ 0)
    (hne : u-r*v ≠ v-s*u) :
    HasScale l X (fun i => |A081767PairPhase.phase S J h k (p i) (q i)|)
      (max (u-r*v) (v-s*u)) := by
  let A (i : ι) := p i * ∑ j ∈ J, k j * (q i)⁻¹ ^ j
  let B (i : ι) := A081767Nonresonance.inversePart S h (q i) (p i)
  have hA : HasScale l X (fun i => |A i|) (u-r*v) := by
    have e := hp.mul (coefficient_scale hX hq hv J k hr hrmin k₀)
    rw [neg_mul, ← sub_eq_add_neg] at e
    apply e.congr'
    filter_upwards [hp.pos] with i hi
    simp [A,abs_mul,abs_of_pos hi]
  have hB : HasScale l X (fun i => |B i|) (v-s*u) := by
    have e := hq.mul (coefficient_scale hX hp hu S h hs hsmin h₀)
    rw [neg_mul, ← sub_eq_add_neg] at e
    apply e.congr'
    filter_upwards [hq.pos] with i hi
    simp [B,A081767Nonresonance.inversePart,abs_mul,abs_of_pos hi]
  rcases lt_or_gt_of_ne hne with hh|hh
  · rw [max_eq_right hh.le]
    have bound := abs_add_of_lt hX hB hA hh
    apply bound.congr'
    exact Eventually.of_forall fun i => by
      change |B i + A i| = |A i + B i|
      rw [add_comm]
  · rw [max_eq_left hh.le]
    exact abs_add_of_lt hX hA hB hh

/-- Large linear phase on an exponent tile. All four size inequalities
feeding the integer-band power saving hold eventually. Here p is the
base of the dyadic block in the larger prime. -/
theorem large_regime (hX : Tendsto X l atTop) (hp : HasScale l X p u) (hq : HasScale l X q v)
    (hv : 0 < v) (J : Finset ℕ) (k : ℕ → ℝ) {r : ℕ}
    (hr : r ∈ J) (hrmin : ∀ j ∈ J, r ≤ j) (k₀ : k r ≠ 0)
    (D : ℝ) (hD : 0 < D) {ε : ℝ}
    (hEP : 5*ε < u) (hEB : 5*ε < r*v) (hPB : r*v < u)
    (hslope : v-2*u < -(r:ℝ)*v) :
    let B := fun i => ∑ j ∈ J, k j * (q i)⁻¹ ^ j
    ∀ᶠ i in l, (X i)^(5*ε) ≤ p i ∧ |B i| ≤ 1/(X i)^(5*ε) ∧
      1 ≤ p i * |B i| ∧ q i * D / (p i)^2 ≤ |B i| / 2 := by
  dsimp only
  let B (i : ι) := ∑ j ∈ J, k j * (q i)⁻¹ ^ j
  have hb : HasScale l X (fun i => |B i|) (-(r:ℝ)*v) :=
    coefficient_scale hX hq hv J k hr hrmin k₀
  have he : HasScale l X (fun i => (X i)^(5*ε)) (5*ε) := by
    simpa using (A081767Scale.self hX).rpow (5*ε)
  have hei := (A081767Scale.const hX zero_lt_one).div he
  have hmul := hp.mul hb
  have hconst := A081767Scale.const hX (show (0:ℝ) < 1 by norm_num)
  have hder := (hq.const_mul hX hD).div (hp.npow 2)
  have hhalf := hb.const_mul hX (show (0:ℝ) < 1/2 by norm_num)
  have h₁ := he.eventually_lt hp hX hEP
  have h₂ := hb.eventually_lt hei hX (by linarith)
  have h₃ := hconst.eventually_lt hmul hX (by linarith)
  have h₄ := hder.eventually_lt hhalf hX (by norm_num; linarith)
  filter_upwards [h₁,h₂,h₃,h₄] with i e₁ e₂ e₃ e₄
  refine ⟨e₁.le,e₂.le,e₃.le,?_⟩
  change q i * D / p i ^ 2 ≤ |B i| / 2
  change D * q i / p i ^ 2 < (1/2) * |B i| at e₄
  rw [mul_comm D (q i)] at e₄
  linarith

/-- In the small-phase region, Dirichlet separation holds directly at all
multipliers up to floor(X^ε), with no exceptional integers to count.
M is the free cofactor scale. -/
theorem small_regime {M f : ι → ℝ} {μ t ε : ℝ} (hX : Tendsto X l atTop)
    (hM : HasScale l X M μ) (hf : HasScale l X (fun i => |f i|) t)
    (hlow : ε-μ < t) (hhi : ε+t < 0) (hμ : ε < μ) :
    ∀ᶠ i in l,
      let L := ⌊(X i)^ε⌋₊
      let N := ⌊M i/(X i)^ε⌋₊
      0 < N ∧
        (∀ k : ℕ, 0 < k → k ≤ L → ∀ z : ℤ,
          1/((N:ℝ)+1) < |(k:ℝ)*f i - z|) := by
  have he : HasScale l X (fun i => (X i)^ε) ε := by
    simpa using (A081767Scale.self hX).rpow ε
  have hh := (he.mul hf).eventually_lt
    (A081767Scale.const hX (by norm_num : (0:ℝ) < 1/2)) hX hhi
  have hlo := (he.div hM).eventually_lt hf hX hlow
  have hz := (A081767Scale.const hX zero_lt_one).eventually_lt (hM.div he) hX
    (sub_pos.mpr hμ)
  filter_upwards [hh,hlo,hz,hM.pos,he.pos] with i hhi' hlo' hz' hm hx
  let E := (X i)^ε
  let L := ⌊E⌋₊
  let N := ⌊M i/E⌋₊
  change 0 < N ∧ _
  have hn : 0 < N := Nat.floor_pos.mpr hz'.le
  have hsmall : (L:ℝ) * |f i| ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le hx.le) (abs_nonneg _)).trans hhi'.le
  have hNlt : M i/E < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hlarge : 1/((N:ℝ)+1) < |f i| := by
    apply lt_trans _ hlo'
    rw [show (X i)^ε / M i = 1/(M i/E) by dsimp [E]; field_simp]
    exact one_div_lt_one_div_of_lt (div_pos hm hx) hNlt
  refine ⟨hn, ?_⟩
  intro k hk hkl z
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkl' : (k:ℝ) ≤ L := by exact_mod_cast hkl
  have heq : |(k:ℝ)*f i| = (k:ℝ)*|f i| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h₁ : |f i| ≤ |(k:ℝ)*f i| := by
    rw [heq]; simpa using mul_le_mul_of_nonneg_right hk' (abs_nonneg (f i))
  by_cases h : z=0
  · simpa [h] using hlarge.trans_le h₁
  have hz₁ : (1:ℝ) ≤ |(z:ℝ)| := by
    have hh : (1:ℤ) ≤ |z| := by have := abs_pos.mpr h; omega
    exact_mod_cast hh
  have h₂ : |(k:ℝ)*f i| ≤ 1/2 := by
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hkl' (abs_nonneg _)).trans hsmall
  have h₃ := abs_sub_le (z:ℝ) ((k:ℝ)*f i) 0
  rw [sub_zero, sub_zero, abs_sub_comm (z:ℝ)] at h₃
  linarith

end A081767PhaseScale
end

-- ModeRegime
section
open Filter A081767Scale A081767PhaseScale
open scoped Topology

namespace A081767Mode

variable {ι : Type*} {l : Filter ι} {X p q : ι → ℝ} {u v : ℝ}

theorem cofactor_scale (hX : Tendsto X l atTop)
    (hp : HasScale l X p u) (hq : HasScale l X q v) :
    HasScale l X (fun i => X i / (p i*q i)) (1-u-v) := by
  convert (A081767Scale.self hX).div (hp.mul hq) using 1 <;> ring

theorem choose_small_exponent {μ t : ℝ} (hm : 0 < μ) (ht : t < 0) (hmt : 0 < μ+t) :
    ∃ ε : ℝ, 0 < ε ∧ ε-μ < t ∧ ε+t < 0 ∧ ε < μ := by
  obtain ⟨ε,hε,hb⟩ := exists_between (lt_min (lt_min hmt (neg_pos.mpr ht)) hm)
  obtain ⟨h,hm'⟩ := lt_min_iff.mp hb
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exact ⟨ε,hε,by linarith,by linarith,hm'⟩

/-- Both sides of a nonzero mode have a leading term. Below the transition
line u=r*v, and away from ties, the true two-prime phase satisfies Dirichlet
separation at a power scale. -/
theorem small_two_sided (hX : Tendsto X l atTop) (hp : HasScale l X p u) (hq : HasScale l X q v)
    (hu : 0 < u) (hv : 0 < v) (hvu : v<u) (hsum : u+v<1)
    (S J : Finset ℕ) (h k : ℕ → ℝ) {s r : ℕ} (hspos : 1 ≤ s)
    (hs : s ∈ S) (hsmin : ∀ j ∈ S, s ≤ j) (h₀ : h s ≠ 0)
    (hr : r ∈ J) (hrmin : ∀ j ∈ J, r ≤ j) (k₀ : k r ≠ 0)
    (hsv : (s+1:ℕ)*u<1) (hrv : (r+1:ℕ)*v<1)
    (hlinear : u < r*v) (hne : u-r*v ≠ v-s*u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l,
      let L := ⌊(X i)^ε⌋₊
      let N := ⌊(X i/(p i*q i))/(X i)^ε⌋₊
      0 < N ∧ (∀ m : ℕ, 0 < m → m ≤ L → ∀ z : ℤ,
        1/((N:ℝ)+1) < |(m:ℝ)*A081767PairPhase.phase S J h k (p i) (q i) - z|) := by
  have hf := abs_phase hX hp hq hu hv S J h k hs hsmin h₀ hr hrmin k₀ hne
  have hsu : u ≤ (s:ℝ)*u := by
    have hh : (1:ℝ) ≤ s := by exact_mod_cast hspos
    simpa using mul_le_mul_of_nonneg_right hh hu.le
  have ht : max (u-r*v) (v-s*u) < 0 := max_lt (by linarith) (by linarith)
  push_cast at hsv hrv
  have hmt : 0 < (1-u-v) + max (u-r*v) (v-s*u) := by
    have := le_max_left (u-r*v) (v-s*u)
    nlinarith
  obtain ⟨ε,he,hl,hh,hm⟩ := choose_small_exponent (by linarith : 0 < 1-u-v) ht hmt
  exact ⟨ε,he,small_regime hX (cofactor_scale hX hp hq) hf hl hh hm⟩

/-- Eventual bounds holding for every admissible selection hold uniformly
over the finite or infinite fibers; used for partners in a dyadic block. -/
theorem uniform_of_selections {κ : Type*} (A : ι → Set κ) (P : ι → κ → Prop) (base : ι → κ)
    (hbase : ∀ᶠ i in l, base i ∈ A i)
    (h : ∀ z : ι → κ, (∀ᶠ i in l, z i ∈ A i) → ∀ᶠ i in l, P i (z i)) :
    ∀ᶠ i in l, ∀ z ∈ A i, P i z := by
  classical
  let z (i : ι) := if e : ∃ t ∈ A i, ¬P i t then e.choose else base i
  have hz : ∀ᶠ i in l, z i ∈ A i := by
    filter_upwards [hbase] with i hi
    dsimp only [z]
    split
    · rename_i e; exact e.choose_spec.1
    · exact hi
  filter_upwards [h z hz] with i hi
  by_contra! hh
  have hx := hh.choose_spec.2
  rw [show z i = hh.choose by simp only [z, dif_pos hh]] at hi
  exact hx hi

end A081767Mode
end

-- CompactBlocks
section
open Filter A081767Scale
open scoped Topology

namespace A081767Compact

/-- Extract the exponents of an occupied dyadic partner block. The left
endpoint of that block may lie below its power rectangle by a factor two. -/
theorem exponent_subsequence (X P q : ℕ → ℝ) {a b c d : ℝ}
    (hx : Tendsto X atTop atTop)
    (hp : ∀ᶠ n in atTop, 0 < P n) (hq : ∀ᶠ n in atTop, 0 < q n)
    (hb : ∀ᶠ n in atTop,
      a*Real.log (X n)-Real.log 2 ≤ Real.log (P n) ∧
      Real.log (P n) ≤ b*Real.log (X n) ∧
      c*Real.log (X n) ≤ Real.log (q n) ∧ Real.log (q n) ≤ d*Real.log (X n)) :
    ∃ u ∈ Set.Icc a b, ∃ v ∈ Set.Icc c d, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      HasScale atTop (X ∘ φ) (P ∘ φ) u ∧ HasScale atTop (X ∘ φ) (q ∘ φ) v := by
  let U n := Real.log (P n)/Real.log (X n)
  let V n := Real.log (q n)/Real.log (X n)
  let e n := Real.log 2 / Real.log (X n)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hx)
  have h : ∀ᶠ n in atTop, a-e n ≤ U n ∧ U n ≤ b ∧ c ≤ V n ∧ V n ≤ d := by
    filter_upwards [hb,hx.eventually (eventually_gt_atTop (1:ℝ))] with n hn hxn
    have hl := Real.log_pos hxn
    refine ⟨?_, (div_le_iff₀ hl).2 hn.2.1, (le_div_iff₀ hl).2 hn.2.2.1,
      (div_le_iff₀ hl).2 hn.2.2.2⟩
    apply (le_div_iff₀ hl).2
    simpa [e,sub_mul,hl.ne'] using hn.1
  have hin : ∀ᶠ n in atTop, (U n,V n) ∈ (Set.Icc (a-1) b) ×ˢ (Set.Icc c d) := by
    filter_upwards [h, he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hne
    exact ⟨⟨by linarith [hn.1],hn.2.1⟩,hn.2.2⟩
  obtain ⟨w,hw,φ,hφ,hw'⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hin.frequently
  have hu : Tendsto (U ∘ φ) atTop (𝓝 w.1) := hw'.fst_nhds
  have hv : Tendsto (V ∘ φ) atTop (𝓝 w.2) := hw'.snd_nhds
  have ha : a ≤ w.1 := by
    have he' := (tendsto_const_nhds (x := a)).sub (he.comp hφ.tendsto_atTop)
    have line : ∀ᶠ n in atTop, a-e (φ n) ≤ U (φ n) :=
      (hφ.tendsto_atTop.eventually h).mono fun n hn => hn.1
    simpa using le_of_tendsto_of_tendsto he' hu line
  exact ⟨w.1,⟨ha,hw.1.2⟩,w.2,hw.2,φ,hφ,
    ⟨hφ.tendsto_atTop.eventually hp,hu⟩,⟨hφ.tendsto_atTop.eventually hq,hv⟩⟩

end A081767Compact
end

-- BlockRegime
section
open Filter A081767Scale A081767PhaseScale A081767PairPhase
open scoped Topology

namespace A081767BlockRegime

noncomputable section

/-- Integer denominator parameters for a dyadic interval [P,2P]. -/
def L (X : ℕ) (ζ : ℝ) := ⌊(X:ℝ)^ζ⌋₊
def M (X P q : ℕ) := (X:ℝ)/(2*(P:ℝ)*q)
def N (X P q : ℕ) (ζ : ℝ) := ⌊M X P q/(X:ℝ)^ζ⌋₊
def delta (X P q : ℕ) (ζ : ℝ) := 1/((N X P q ζ:ℝ)+1)

structure Parameters (X P q : ℕ) (ζ η τ : ℝ) : Prop where
  hx : 2 ≤ X
  hq : 0 < q
  hP : 0 < P
  hN : 0 < N X P q ζ
  hPmin : 2*(X:ℝ)^η ≤ P
  hW : (X:ℝ)^η ≤ (X:ℝ)^τ
  hLmin : (X:ℝ)^η ≤ L X ζ
  hM : (X:ℝ)^η * N X P q ζ ≤ M X P q
  hE : 1 ≤ (X:ℝ)^ζ
  hL : (L X ζ:ℝ) ≤ (X:ℝ)^ζ
  hδ : delta X P q ζ ≤ 1/((X:ℝ)^ζ)^5

def Separated (X P q : ℕ) (ζ : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ p ∈ Finset.Icc P (2*P), ∀ m : ℕ, 0 < m → m ≤ L X ζ → ∀ z : ℤ,
    delta X P q ζ < |(m:ℝ)*f p - z|

def Large (X P : ℕ) (ζ B : ℝ) (g : ℕ → ℝ) : Prop :=
  B ≠ 0 ∧ |B| ≤ 1/((X:ℝ)^ζ)^5 ∧ ((X:ℝ)^ζ)^5 ≤ (P:ℝ) ∧ 1 ≤ (P:ℝ)*|B| ∧
  ∀ i ∈ Finset.Icc P (2*P), ∀ j ∈ Finset.Icc P (2*P),
    |g i-g j| ≤ (|B|/2)*|(i:ℝ)-j|

variable {ι : Type*} {l : Filter ι} {X P q : ι → ℕ} {u v : ℝ}

theorem half_cofactor_scale
    (hx : Tendsto (fun i => (X i:ℝ)) l atTop)
    (hP : HasScale l (fun i => (X i:ℝ)) (fun i => (P i:ℝ)) u)
    (hq : HasScale l (fun i => (X i:ℝ)) (fun i => (q i:ℝ)) v) :
    HasScale l (fun i => (X i:ℝ)) (fun i => M (X i) (P i) (q i)) (1-u-v) := by
  apply ((A081767Mode.cofactor_scale hx hP hq).const_mul hx (by norm_num : (0:ℝ)<1/2)).congr'
  exact Eventually.of_forall fun i => by unfold M; ring

theorem dyadic_scale
    (hx : Tendsto (fun i => (X i:ℝ)) l atTop)
    (hP : HasScale l (fun i => (X i:ℝ)) (fun i => (P i:ℝ)) u)
    (p : ι → ℕ) (hmem : ∀ᶠ i in l, p i ∈ Finset.Icc (P i) (2*P i)) :
    HasScale l (fun i => (X i:ℝ)) (fun i => (p i:ℝ)) u := by
  apply of_bounds hx hP (hP.const_mul hx (by norm_num : (0:ℝ)<2))
  filter_upwards [hmem] with i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem parameters
    (hx : Tendsto (fun i => (X i:ℝ)) l atTop)
    (hP : HasScale l (fun i => (X i:ℝ)) (fun i => (P i:ℝ)) u)
    (hq : HasScale l (fun i => (X i:ℝ)) (fun i => (q i:ℝ)) v)
    {ζ η τ : ℝ} (hz : 0<ζ) (hzμ : 6*ζ < 1-u-v)
    (hηζ : η < ζ) (hηu : η<u) (hητ : η<τ) :
    ∀ᶠ i in l, Parameters (X i) (P i) (q i) ζ η τ := by
  let A (i : ι) := (X i:ℝ)
  have power (t : ℝ) : HasScale l A (fun i => (A i)^t) t := by
    simpa using (A081767Scale.self hx).rpow t
  have hm := half_cofactor_scale hx hP hq
  have he := power ζ
  have hT := power η
  have hn := hm.div he
  have he5 := he.npow 5
  have hfloor := (hT.const_mul hx (by norm_num : (0:ℝ)<2)).eventually_lt he hx hηζ
  have hfloor' := (A081767Scale.const hx (by norm_num : (0:ℝ)<2)).eventually_lt he hx hz
  have hnlarge := he5.eventually_lt hn hx (by norm_num; linarith)
  have hEL := (A081767Scale.const hx zero_lt_one).eventually_lt he hx hz
  have h2p := (hT.const_mul hx (by norm_num : (0:ℝ)<2)).eventually_lt hP hx hηu
  have hW := hT.eventually_lt (power τ) hx hητ
  filter_upwards [hx.eventually_ge_atTop 2, hP.pos, hq.pos, hfloor, hfloor',
    hnlarge, hEL, h2p, hW, hm.pos, he.pos] with i hxi hpi hqi hf hf' hn' hel hmin hw hm' he'
  let E := (A i)^ζ
  let R := M (X i) (P i) (q i)
  change E^5 < R/E at hn'
  change 1 < E at hel
  change 2 * A i ^ η < E at hf
  change 2 < E at hf'
  have e5 : 1 ≤ E^5 := one_le_pow₀ hel.le
  have hnl : 0 < N (X i) (P i) (q i) ζ := Nat.floor_pos.mpr (e5.trans hn'.le)
  have hfl : E < (L (X i) ζ:ℝ)+1 := Nat.lt_floor_add_one E
  have hnfl : (N (X i) (P i) (q i) ζ:ℝ) ≤ R/E := Nat.floor_le (div_pos hm' he').le
  have hnr : R/E < (N (X i) (P i) (q i) ζ:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨by exact_mod_cast hxi,by exact_mod_cast hqi,by exact_mod_cast hpi,hnl,
    hmin.le,hw.le,?_,?_,hel.le,Nat.floor_le he'.le,?_⟩
  · change A i ^ η ≤ (L (X i) ζ:ℝ)
    linarith
  · change A i ^ η * (N (X i) (P i) (q i) ζ:ℝ) ≤ R
    have ht : A i^η ≤ E := by linarith
    calc
      _ ≤ E*(R/E) := mul_le_mul ht hnfl (Nat.cast_nonneg _) he'.le
      _ = R := by field_simp
  · exact one_div_le_one_div_of_le (pow_pos he' _) (hn'.trans hnr).le

end
end A081767BlockRegime
end

-- ModeAlternatives
section
open Filter Finset A081767Scale A081767PhaseScale A081767PairPhase A081767BlockRegime
open scoped Topology

namespace A081767Alternatives
noncomputable section

variable {ι : Type*} {l : Filter ι} {X P q : ι → ℕ} {u v τ : ℝ}

def Usable (X P q : ℕ) (ζ η τ B : ℝ) (g : ℕ → ℝ) : Prop :=
  Parameters X P q ζ η τ ∧
    (Separated X P q ζ (fun p => B*p+g p) ∨ Large X P ζ B g)

theorem small
    (hx : Tendsto (fun i => (X i:ℝ)) l atTop)
    (hP : HasScale l (fun i => (X i:ℝ)) (fun i => (P i:ℝ)) u)
    (hq : HasScale l (fun i => (X i:ℝ)) (fun i => (q i:ℝ)) v)
    (hu : 0<u) (hτ : 0<τ) {t : ℝ} (ht : t<0) (hmt : 0 < (1-u-v)+t)
    (B : ι → ℝ) (g : ι → ℕ → ℝ)
    (hphase : ∀ p : ι → ℕ, (∀ᶠ i in l, p i ∈ Icc (P i) (2*P i)) →
      HasScale l (fun i => (X i:ℝ)) (fun i => |B i*(p i)+g i (p i)|) t) :
    ∃ ζ η : ℝ, 0<ζ ∧ 0<η ∧ ∀ᶠ i in l,
      Usable (X i) (P i) (q i) ζ η τ (B i) (g i) := by
  have hm : 0 < 1-u-v := by linarith
  obtain ⟨ζ,hζ,hb⟩ := exists_between
    (lt_min (lt_min (by linarith : 0 < (1-u-v)/6) (neg_pos.mpr ht)) hmt)
  obtain ⟨hh1,h2⟩ := lt_min_iff.mp hb
  obtain ⟨h0,h1⟩ := lt_min_iff.mp hh1
  obtain ⟨η,hη,hupp⟩ := exists_between (lt_min (lt_min hζ hu) hτ)
  obtain ⟨hη',hητ⟩ := lt_min_iff.mp hupp
  obtain ⟨hηζ,hηu⟩ := lt_min_iff.mp hη'
  have params := parameters hx hP hq hζ (by linarith) hηζ hηu hητ
  have hunif : ∀ᶠ i in l, Separated (X i) (P i) (q i) ζ (fun p => B i*p+g i p) := by
    apply A081767Mode.uniform_of_selections
      (fun i => (↑(Icc (P i) (2*P i)) : Set ℕ)) _ P
    · exact Eventually.of_forall fun i => mem_Icc.mpr ⟨le_rfl,by omega⟩
    · intro p hp
      have h := small_regime hx (half_cofactor_scale hx hP hq) (hphase p hp)
        (ε := ζ) (by linarith) (by linarith) (by linarith)
      exact h.mono fun i hi => hi.2
  exact ⟨ζ,η,hζ,hη,(params.and hunif).mono fun _ h => ⟨h.1,Or.inl h.2⟩⟩

theorem large
    (hx : Tendsto (fun i => (X i:ℝ)) l atTop)
    (hP : HasScale l (fun i => (X i:ℝ)) (fun i => (P i:ℝ)) u)
    (hq : HasScale l (fun i => (X i:ℝ)) (fun i => (q i:ℝ)) v)
    (hv : 0<v) (hvu : v<u) (hm : u+v<1) (hτ : 0<τ)
    (S J : Finset ℕ) (h k : ℕ → ℝ) {r : ℕ} (hr : r ∈ J)
    (hmin : ∀ j ∈ J, r ≤ j) (hk : k r ≠ 0) (hrpos : 0 < r)
    (hrv : (r:ℝ)*v < u) :
    ∃ ζ η : ℝ, 0<ζ ∧ 0<η ∧ ∀ᶠ i in l,
      Usable (X i) (P i) (q i) ζ η τ (∑ j ∈ J, k j*(q i:ℝ)⁻¹^j)
        (fun p => A081767Nonresonance.inversePart S h (q i) p) := by
  have hu := hv.trans hvu
  have hrv' : 0 < (r:ℝ)*v := mul_pos (Nat.cast_pos.mpr hrpos) hv
  obtain ⟨ζ,hζ,hh⟩ := exists_between
    (lt_min (lt_min (by linarith : 0 < (1-u-v)/6) (by linarith : 0<u/5))
      (by linarith : 0<(r:ℝ)*v/5))
  obtain ⟨hz',hzv⟩ := lt_min_iff.mp hh
  obtain ⟨hzμ,hzu⟩ := lt_min_iff.mp hz'
  obtain ⟨η,hη,hupp⟩ := exists_between (lt_min (lt_min hζ hu) hτ)
  obtain ⟨hη',hητ⟩ := lt_min_iff.mp hupp
  obtain ⟨hηζ,hηu⟩ := lt_min_iff.mp hη'
  let D := ∑ j ∈ S, |h j| * (j:ℝ)
  have hD : 0 ≤ D := sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  have params := parameters hx hP hq hζ (by linarith) hηζ hηu hητ
  have hbig := large_regime hx hP hq hv J k hr hmin hk (1+D) (by linarith)
    (ε := ζ) (by linarith) (by linarith) hrv (by linarith)
  refine ⟨ζ,η,hζ,hη,?_⟩
  filter_upwards [params,hbig,hP.pos,hq.pos] with i par hb hp' hq'
  let B := ∑ j ∈ J, k j*(q i:ℝ)⁻¹^j
  have poweq : ((X i:ℝ)^ζ)^5 = (X i:ℝ)^(5*ζ) := by
    rw [mul_comm (5:ℝ),Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  refine ⟨par,Or.inr ⟨?_,poweq ▸ hb.2.1,poweq ▸ hb.1,hb.2.2.1,?_⟩⟩
  · intro hz
    have := hb.2.2.1
    rw [hz,abs_zero,mul_zero] at this
    norm_num at this
  · intro x hxp y hyp
    apply (A081767Nonresonance.inversePart_difference S h hq'.le (by exact_mod_cast par.hP)
      (Nat.cast_le.mpr (mem_Icc.mp hxp).1) (Nat.cast_le.mpr (mem_Icc.mp hyp).1)).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply le_trans _ hb.2.2.2
    change (q i:ℝ)*D/(P i:ℝ)^2 ≤ (q i:ℝ)*(1+D)/(P i:ℝ)^2
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith

end
end A081767Alternatives
end

-- ModeCore
section
open Filter Finset A081767Scale A081767PhaseScale A081767PairPhase A081767BlockRegime
open A081767Alternatives A081767Nonresonance
open scoped Topology

namespace A081767ModeCore
noncomputable section

variable {ι : Type*} {l : Filter ι} {X P q : ι → ℕ} {u v τ : ℝ}

/-- Every supported mode on a regular exponent rectangle admits the same
pair of denominator parameters throughout its selected dyadic intervals.
The exponent can depend on the limiting point and on the mode. -/
theorem mode
    (hx : Tendsto (fun i => (X i:ℝ)) l atTop)
    (hP : HasScale l (fun i => (X i:ℝ)) (fun i => (P i:ℝ)) u)
    (hq : HasScale l (fun i => (X i:ℝ)) (fun i => (q i:ℝ)) v)
    (hv : 0<v) (hvu : v<u) (hm : u+v<1) (hτ : 0<τ)
    (S J : Finset ℕ) (h k : ℕ → ℝ) (hnon : S.Nonempty ∨ J.Nonempty)
    (hsupp : ∀ s ∈ S, 0<s ∧ h s ≠ 0 ∧ ((s:ℝ)+1)*u < 1)
    (jsupp : ∀ r ∈ J, 0<r ∧ k r ≠ 0 ∧ ((r:ℝ)+1)*v < 1 ∧ u ≠ r*v)
    (hline : ∀ s ∈ S, ∀ r ∈ J, u-r*v ≠ v-s*u) :
    ∃ ζ η : ℝ, 0<ζ ∧ 0<η ∧ ∀ᶠ i in l,
      Usable (X i) (P i) (q i) ζ η τ (∑ j ∈ J, k j*(q i:ℝ)⁻¹^j)
        (fun p => inversePart S h (q i) p) := by
  have hu := hv.trans hvu
  by_cases hJ : J.Nonempty
  · let r := J.min' hJ
    have hr : r ∈ J := min'_mem _ _
    have hmin : ∀ j ∈ J, r ≤ j := fun j hj => min'_le _ _ hj
    obtain ⟨hrpos,hk,href,hneq⟩ := jsupp r hr
    rcases lt_or_gt_of_ne hneq with hlo|hhi
    · by_cases hS : S.Nonempty
      · let s := S.min' hS
        have hs : s ∈ S := min'_mem _ _
        have hsmin : ∀ j ∈ S, s ≤ j := fun j hj => min'_le _ _ hj
        obtain ⟨hspos,hh,hsref⟩ := hsupp s hs
        have hsu : u ≤ (s:ℝ)*u := by
          have h1 : (1:ℝ) ≤ s := by exact_mod_cast hspos
          simpa using mul_le_mul_of_nonneg_right h1 hu.le
        apply A081767Alternatives.small hx hP hq hu hτ
          (t := max (u-r*v) (v-s*u)) (max_lt (by linarith) (by linarith))
          (by nlinarith [le_max_left (u-r*v) (v-s*u)])
        intro p hp
        have H := abs_phase hx (dyadic_scale hx hP p hp) hq hu hv
          S J h k hs hsmin hh hr hmin hk (hline s hs r hr)
        simpa only [phase,mul_comm (p _ : ℝ)] using H
      · have hS0 := Finset.not_nonempty_iff_eq_empty.mp hS
        subst S
        apply A081767Alternatives.small hx hP hq hu hτ (t := u-r*v) (by linarith) (by nlinarith)
        intro p hp
        have hps := dyadic_scale hx hP p hp
        have hbs := coefficient_scale hx hq hv J k hr hmin hk
        have H := hbs.mul hps
        convert H using 1
        · funext i
          simp [inversePart,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ p i from Nat.cast_nonneg _)]
        · ring
    · exact A081767Alternatives.large hx hP hq hv hvu hm hτ S J h k hr hmin hk hrpos hhi
  · have hj := Finset.not_nonempty_iff_eq_empty.mp hJ
    have hS := hnon.resolve_right hJ
    subst J
    let s := S.min' hS
    have hs : s ∈ S := min'_mem _ _
    have hmin : ∀ j ∈ S, s ≤ j := fun j hj => min'_le _ _ hj
    obtain ⟨hspos,hh,hsref⟩ := hsupp s hs
    have hsu : u ≤ (s:ℝ)*u := by
      have h1 : (1:ℝ) ≤ s := by exact_mod_cast hspos
      simpa using mul_le_mul_of_nonneg_right h1 hu.le
    apply A081767Alternatives.small hx hP hq hu hτ (t := v-s*u) (by linarith) (by nlinarith)
    intro p hp
    have hps := dyadic_scale hx hP p hp
    have hh' := coefficient_scale hx hps hu S h hs hmin hh
    have H := hq.mul hh'
    convert H using 1
    · funext i
      simp [inversePart,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ q i from Nat.cast_nonneg _)]
    · ring

end
end A081767ModeCore
end

-- PrimeHarmonic
section
open Finset Filter Asymptotics
open scoped Topology

namespace A081767PrimeHarmonic

noncomputable def mangoldtSum (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt n / n

theorem floor_divisor_sum (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (N / n : ℕ) * (ArithmeticFunction.vonMangoldt n : ℝ)) =
      Real.log (Nat.factorial N) := by
  classical
  have hd (m : ℕ) (hm : m ∈ Ioc 0 N) :
      (∑ n ∈ Ioc 0 N, if n ∣ m then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) =
        Real.log m := by
    rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
    congr 1
    ext n
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    have hm' := mem_Ioc.mp hm
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hm'.1, (Nat.le_of_dvd hm'.1 h).trans hm'.2⟩, h⟩
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N,
          if n ∣ m then (ArithmeticFunction.vonMangoldt n : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
    _ = ∑ m ∈ Ioc 0 N, Real.log m := by rw [sum_comm]; exact sum_congr rfl hd
    _ = Real.log (Nat.factorial N) := by
      clear hd
      induction N with
      | zero => simp
      | succ n ih =>
        rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity), add_comm]

theorem mangoldt_bounds (N : ℕ) (hN : 0 < N) :
    Real.log N - 1 ≤ mangoldtSum N ∧
      mangoldtSum N ≤ Real.log N + (Real.log 4 + 4) := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsum : (N : ℝ) * mangoldtSum N =
      ∑ n ∈ Ioc 0 N, ((N : ℝ) / n) * (ArithmeticFunction.vonMangoldt n : ℝ) := by
    simp only [mangoldtSum, mul_sum]
    apply sum_congr rfl
    intros; ring
  have hflo (n : ℕ) (hn : n ∈ Ioc 0 N) :
      ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n ∧
        (N : ℝ) / n ≤ ((N / n : ℕ) : ℝ) + 1 := by
    have h : 0 ≤ (N : ℝ) / n := by positivity
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact ⟨Nat.floor_le h, le_of_lt (Nat.lt_floor_add_one _)⟩
  have h₁ : Real.log (Nat.factorial N) ≤ (N : ℝ) * mangoldtSum N := by
    rw [← floor_divisor_sum, hsum]
    exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hflo n hn).1
      ArithmeticFunction.vonMangoldt_nonneg
  have h₂ : (N : ℝ) * mangoldtSum N ≤ Real.log (Nat.factorial N) + Chebyshev.psi N := by
    rw [hsum, ← floor_divisor_sum, Chebyshev.psi, Nat.floor_natCast, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right (hflo n hn).2
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))
  have hs := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hN)
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hp : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hu : Real.log (Nat.factorial N) ≤ (N : ℝ) * Real.log N := by
    have hh := Nat.factorial_le_pow N
    have hx := Real.log_le_log (show (0 : ℝ) < (Nat.factorial N : ℝ) by positivity)
      (show (Nat.factorial N : ℝ) ≤ (N : ℝ)^N by exact_mod_cast hh)
    simpa only [Real.log_pow] using hx
  have hc := Chebyshev.psi_le_const_mul_self (le_of_lt hpos)
  constructor
  · apply (le_of_mul_le_mul_left (a := (N : ℝ)) ?_ hpos)
    nlinarith
  · apply (le_of_mul_le_mul_left (a := (N : ℝ)) ?_ hpos)
    nlinarith

theorem mangoldt_floor_error {x : ℝ} (hx : 1 ≤ x) :
    |mangoldtSum ⌊x⌋₊ - Real.log x| ≤ Real.log 4 + 4 + 1 + Real.log 2 := by
  have hn : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hp : 0 < (⌊x⌋₊ : ℝ) := by exact_mod_cast hn
  have hfloor := Nat.floor_le (show 0 ≤ x by linarith)
  have hfloor' := Nat.lt_floor_add_one x
  have h₁ : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hp hfloor
  have htwo : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
    have : 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn
    linarith
  have h₂ := Real.log_le_log (show 0 < x by linarith) htwo
  rw [Real.log_mul (by norm_num) hp.ne'] at h₂
  have hfour : 0 ≤ Real.log 4 := by positivity
  have hlogtwo : 0 ≤ Real.log 2 := by positivity
  have hb := mangoldt_bounds _ hn
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

noncomputable def primeLogBand (u v : ℝ) : ℝ :=
  ∑ p ∈ Ioc ⌊u⌋₊ ⌊v⌋₊ with p.Prime, Real.log p / p

theorem primeLogBand_error :
    ∃ C : ℝ, ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ u^2 →
      |primeLogBand u v - (Real.log v - Real.log u)| ≤ C := by
  obtain ⟨M, hM⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := Real.log 4 + 4 + 1 + Real.log 2
  refine ⟨2*A + |M|, ?_⟩
  intro u v hu huv hvu
  let F := Ioc ⌊u⌋₊ ⌊v⌋₊
  let w : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n / n
  have hband : ∑ n ∈ F, w n = mangoldtSum ⌊v⌋₊ - mangoldtSum ⌊u⌋₊ := by
    have h := sum_Ioc_consecutive w (Nat.zero_le ⌊u⌋₊) (Nat.floor_le_floor huv)
    change mangoldtSum ⌊u⌋₊ + ∑ n ∈ F, w n = mangoldtSum ⌊v⌋₊ at h
    linarith
  have hsplit : primeLogBand u v + (∑ n ∈ F with ¬n.Prime, w n) = ∑ n ∈ F, w n := by
    have heq : primeLogBand u v = ∑ n ∈ F with n.Prime, w n := by
      apply sum_congr rfl
      intro n hn
      simp only [w, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
    rw [heq, sum_filter_add_sum_filter_not]
  have hnonneg : 0 ≤ ∑ n ∈ F with ¬n.Prime, w n := by
    exact sum_nonneg fun n _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hnle : u * (∑ n ∈ F with ¬n.Prime, w n) ≤ Chebyshev.psi v - Chebyshev.theta v := by
    rw [mul_sum, Chebyshev.psi_sub_theta_eq_sum_not_prime]
    refine (sum_le_sum fun n hn => ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · have hnat := (mem_Ioc.mp (mem_filter.mp hn).1).1
      have hur : u < (n : ℝ) := (Nat.floor_lt' (by linarith)).mp hnat
      have hnp : (0:ℝ) < n := by linarith
      change u * (ArithmeticFunction.vonMangoldt n / n) ≤ ArithmeticFunction.vonMangoldt n
      rw [← mul_div_assoc, div_le_iff₀ hnp]
      nlinarith [mul_le_mul_of_nonneg_right hur.le
        (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
    · intro n hn
      obtain ⟨hf, hnp⟩ := mem_filter.mp hn
      obtain ⟨hu', hv'⟩ := mem_Ioc.mp hf
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hv'⟩, hnp⟩
    · intro n _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hsqrt : Real.sqrt v ≤ u := (Real.sqrt_le_iff.mpr ⟨by linarith, hvu⟩)
  have hnhi : (∑ n ∈ F with ¬n.Prime, w n) ≤ |M| := by
    apply le_of_mul_le_mul_left (a := u) _ (by linarith : 0 < u)
    calc
      _ ≤ M * Real.sqrt v := hnle.trans (hM v)
      _ ≤ |M| * u := mul_le_mul (le_abs_self _) hsqrt (Real.sqrt_nonneg _) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have h₁ : |mangoldtSum ⌊u⌋₊ - Real.log u| ≤ A := mangoldt_floor_error hu
  have h₂ : |mangoldtSum ⌊v⌋₊ - Real.log v| ≤ A := mangoldt_floor_error (hu.trans huv)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, abs_nonneg M]

theorem logscale_prime_weight {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ 2*a) :
    Tendsto (fun T : ℝ => primeLogBand (Real.exp (a*T)) (Real.exp (b*T)) / T)
      atTop (𝓝 (b-a)) := by
  obtain ⟨C, hC⟩ := primeLogBand_error
  have hpair (T : ℝ) (hT : 0 < T) :
      (b-a) - C/T ≤ primeLogBand (Real.exp (a*T)) (Real.exp (b*T)) / T ∧
      primeLogBand (Real.exp (a*T)) (Real.exp (b*T)) / T ≤ (b-a) + C/T := by
    have hu : 1 ≤ Real.exp (a*T) := Real.one_le_exp (by positivity)
    have hv : Real.exp (a*T) ≤ Real.exp (b*T) := Real.exp_le_exp.mpr (by nlinarith)
    have hvu : Real.exp (b*T) ≤ Real.exp (a*T)^2 := by
      rw [sq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hba hT.le]
    have h := abs_le.mp (hC _ _ hu hv hvu)
    rw [Real.log_exp, Real.log_exp] at h
    constructor
    · apply (le_div_iff₀ hT).mpr
      rw [sub_mul, div_mul_cancel₀ _ hT.ne']
      linarith [h.1]
    · apply (div_le_iff₀ hT).mpr
      rw [add_mul, div_mul_cancel₀ _ hT.ne']
      linarith [h.2]
  have hz : Tendsto (fun T : ℝ => C/T) atTop (𝓝 0) := tendsto_id.const_div_atTop C
  have hconst : Tendsto (fun _ : ℝ => b-a) atTop (𝓝 (b-a)) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun T : ℝ => (b-a) - C/T)
    (h := fun T : ℝ => (b-a) + C/T)
  · simpa only [sub_zero] using hconst.sub hz
  · simpa only [add_zero] using hconst.add hz
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using (hpair T hT).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using (hpair T hT).2

noncomputable def primeHarmonicBand (a b T : ℝ) : ℝ :=
  ∑ n ∈ Ioc ⌊Real.exp (a*T)⌋₊ ⌊Real.exp (b*T)⌋₊,
    if n.Prime then (1:ℝ)/n else 0

private theorem hband_add {a b c T : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hT : 0 ≤ T) :
    primeHarmonicBand a b T + primeHarmonicBand b c T = primeHarmonicBand a c T := by
  exact sum_Ioc_consecutive _ (Nat.floor_le_floor (Real.exp_le_exp.mpr (by gcongr)))
    (Nat.floor_le_floor (Real.exp_le_exp.mpr (by gcongr)))

private theorem hband_local :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b T : ℝ, 0 < a → a ≤ b → b ≤ 2*a → 0 < T →
      |primeHarmonicBand a b T - (Real.log b - Real.log a)| ≤
        ((b-a)/a)^2 + C/(a*T) := by
  obtain ⟨M,hM⟩ := primeLogBand_error
  refine ⟨|M|, abs_nonneg _, ?_⟩
  intro a b T ha hab hba hT
  have hb : 0 < b := ha.trans_le hab
  set P := (Ioc ⌊Real.exp (a*T)⌋₊ ⌊Real.exp (b*T)⌋₊).filter Nat.Prime
  let H := primeHarmonicBand a b T
  let W := primeLogBand (Real.exp (a*T)) (Real.exp (b*T))
  have heq : H = ∑ n ∈ P, (1:ℝ)/n := by simp [H, primeHarmonicBand, P, sum_filter]
  have logrange {n : ℕ} (hn : n ∈ P) : a*T ≤ Real.log n ∧ Real.log n ≤ b*T := by
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have h₁ : Real.exp (a*T) < n := (Nat.floor_lt' (by omega)).mp hl
    have h₂ : (n:ℝ) ≤ Real.exp (b*T) := (Nat.le_floor_iff (by positivity)).mp hr
    have hnpos : (0:ℝ) < n := (Real.exp_pos _).trans h₁
    exact ⟨by simpa using Real.log_le_log (Real.exp_pos _) h₁.le,
      by simpa using Real.log_le_log hnpos h₂⟩
  have hwlo : (a*T)*H ≤ W := by
    rw [heq, mul_sum]
    apply sum_le_sum
    intro n hn
    simpa only [mul_one_div] using div_le_div_of_nonneg_right (logrange hn).1 (Nat.cast_nonneg n)
  have hwhi : W ≤ (b*T)*H := by
    rw [heq, mul_sum]
    apply sum_le_sum
    intro n hn
    simpa only [mul_one_div] using div_le_div_of_nonneg_right (logrange hn).2 (Nat.cast_nonneg n)
  have hM' := (hM (Real.exp (a*T)) (Real.exp (b*T)) (Real.one_le_exp (by positivity))
    (Real.exp_le_exp.mpr (by gcongr)) (by
      rw [sq, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hba hT.le])).trans (le_abs_self M)
  rw [Real.log_exp, Real.log_exp, abs_le] at hM'
  change -|M| ≤ W - (b*T-a*T) ∧ W - (b*T-a*T) ≤ |M| at hM'
  have upper : H ≤ (b-a)/a + |M|/(a*T) := by
    apply (le_div_iff₀ (mul_pos ha hT)).mpr ?_ |>.trans_eq
      (show ((b-a)*T+|M|)/(a*T) = (b-a)/a + |M|/(a*T) by field_simp)
    nlinarith [hM'.2]
  have lower : (b-a)/b - |M|/(a*T) ≤ H := by
    have hh : (b-a)/b - |M|/(b*T) ≤ H := by
      rw [show (b-a)/b - |M|/(b*T) = ((b-a)*T-|M|)/(b*T) by field_simp]
      apply (div_le_iff₀ (mul_pos hb hT)).mpr
      nlinarith [hM'.1]
    refine le_trans ?_ hh
    gcongr
  have ldhi : Real.log b - Real.log a ≤ (b-a)/a := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    exact h.trans_eq (by field_simp)
  have ldlo : (b-a)/b ≤ Real.log b - Real.log a := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    have hsub : (b-a)/b = 1-a/b := by field_simp
    linarith
  have gap : (b-a)/a - (b-a)/b ≤ ((b-a)/a)^2 := by
    calc _ = ((b-a)/a) * ((b-a)/b) := by field_simp
         _ ≤ ((b-a)/a) * ((b-a)/a) := by gcongr
         _ = _ := (sq _).symm
  change |H - (Real.log b - Real.log a)| ≤ _
  rw [abs_le]; constructor <;> linarith

theorem prime_harmonic_logscale {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun T : ℝ => primeHarmonicBand a b T) atTop (𝓝 (Real.log b - Real.log a)) := by
  obtain ⟨C,hC,hlocal⟩ := hband_local
  have hgrid {h T : ℝ} (hh : 0 ≤ h) (hha : h ≤ a) (hT : 0 < T) (k : ℕ) :
      |primeHarmonicBand a (a+k*h) T - (Real.log (a+k*h) - Real.log a)| ≤
        k * ((h/a)^2+C/(a*T)) := by
    induction k with
    | zero => simp [primeHarmonicBand]
    | succ k ih =>
      let x := a + (k:ℝ)*h
      have hax : a ≤ x := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh)
      have hx : 0 < x := ha.trans_le hax
      have hb := hlocal x (x+h) T hx (by linarith) (by linarith) hT
      rw [add_sub_cancel_left] at hb
      have h₁ : h/x ≤ h/a := by gcongr
      have h₂ : C/(x*T) ≤ C/(a*T) := by gcongr
      have hsq : (h/x)^2 ≤ (h/a)^2 := by gcongr
      have hnext : a + ((k+1:ℕ):ℝ)*h = x+h := by dsimp [x]; push_cast; ring
      rw [hnext, ← hband_add hax (show x ≤ x+h by linarith) hT.le]
      have eqn : primeHarmonicBand a x T + primeHarmonicBand x (x+h) T -
          (Real.log (x+h) - Real.log a) =
          (primeHarmonicBand a x T - (Real.log x - Real.log a)) +
          (primeHarmonicBand x (x+h) T - (Real.log (x+h) - Real.log x)) := by ring
      rw [eqn]
      calc _ ≤ _ := abs_add_le _ _
           _ ≤ (k:ℝ)*((h/a)^2+C/(a*T)) + ((h/a)^2+C/(a*T)) :=
             add_le_add ih (hb.trans (add_le_add hsq h₂))
           _ = _ := by push_cast; ring
  rw [Metric.tendsto_atTop']
  intro ε he
  let D := (b-a)/a
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr hab) ha.le
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (max D (D^2/(ε/2))))
  have hk' : 0 < (k:ℝ) := lt_trans zero_lt_one ((le_max_left ..).trans_lt hk)
  have hkD : D < (k:ℝ) := (le_max_left ..).trans_lt ((le_max_right ..).trans_lt hk)
  have hkE : D^2/(ε/2) < (k:ℝ) := (le_max_right ..).trans_lt ((le_max_right ..).trans_lt hk)
  let h := (b-a)/(k:ℝ)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hk'.le
  have hha : h ≤ a := by
    apply (div_le_iff₀ hk').mpr
    have h' := (div_lt_iff₀ ha).mp hkD
    nlinarith
  have hend : a + (k:ℝ)*h = b := by dsimp [h]; field_simp; ring
  refine ⟨max 0 ((k:ℝ)*C/(a*(ε/2))), ?_⟩
  intro T hT
  have hTpos := (le_max_left ..).trans_lt hT
  have hTbig := (le_max_right ..).trans_lt hT
  have hδ : D^2/(k:ℝ) < ε/2 := by
    apply (div_lt_iff₀ hk').mpr
    have := (div_lt_iff₀ (show 0 < ε/2 by linarith)).mp hkE
    nlinarith
  have hE : (k:ℝ)*C/(a*T) < ε/2 := by
    apply (div_lt_iff₀ (mul_pos ha hTpos)).mpr
    have := (div_lt_iff₀ (mul_pos ha (show 0 < ε/2 by linarith))).mp hTbig
    nlinarith
  have hbound := hgrid hh hha hTpos k
  rw [hend] at hbound
  rw [Real.dist_eq]
  apply hbound.trans_lt
  calc (k:ℝ)*((h/a)^2 + C/(a*T)) = D^2/k + k*C/(a*T) := by
            dsimp [D,h]; field_simp
       _ < ε := by linarith


/-- Mertens' reciprocal-prime sum on a compact interval of positive log scales. -/
theorem prime_harmonic_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun X : ℝ =>
      ∑ p ∈ Ioc ⌊X^a⌋₊ ⌊X^b⌋₊ with p.Prime, (1:ℝ)/p) atTop (𝓝 (Real.log (b/a))) := by
  rw [Real.log_div (ha.trans_le hab).ne' ha.ne']
  apply ((prime_harmonic_logscale ha hab).comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  simp only [Function.comp_apply, primeHarmonicBand, Real.rpow_def_of_pos hX, sum_filter]
  rw [mul_comm a, mul_comm b]

end A081767PrimeHarmonic
end

-- PrimeBoxes
section
open Finset Filter
open scoped Topology

namespace A081767PrimeBoxes

noncomputable section

def band (a b : ℝ) (X : ℕ) : Finset ℕ :=
  (Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊).filter Nat.Prime

def multiplicity (X h : ℕ) := (2*X) / h - X / h

/-- The number of integers m with X < hm ≤ 2X differs from X/h by at most one. -/
theorem multiplicity_error (X h : ℕ) :
    |(multiplicity X h : ℝ) - (X:ℝ)/h| ≤ 1 := by
  have hf (n : ℕ) : ((n/h:ℕ):ℝ) ≤ (n:ℝ)/h ∧ (n:ℝ)/h ≤ ((n/h:ℕ):ℝ)+1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  have h₁ := hf (2*X)
  have h₂ := hf X
  have hm : X/h ≤ (2*X)/h := Nat.div_le_div_right (by omega)
  rw [multiplicity, Nat.cast_sub hm]
  push_cast at h₁
  rw [mul_div_assoc] at h₁
  rw [abs_le]
  constructor <;> linarith

theorem reciprocal_mass {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) :
    Tendsto (fun X : ℕ => ∑ p ∈ band a b X, ∑ q ∈ band c d X, (1:ℝ) / ((p:ℝ)*q))
      atTop (𝓝 (Real.log (b/a) * Real.log (d/c))) := by
  have hp := (A081767PrimeHarmonic.prime_harmonic_interval ha hab).comp tendsto_natCast_atTop_atTop
  have hq := (A081767PrimeHarmonic.prime_harmonic_interval hc hcd).comp tendsto_natCast_atTop_atTop
  apply (hp.mul hq).congr
  intro X
  change (∑ p ∈ band a b X, (1:ℝ)/p) * (∑ q ∈ band c d X, (1:ℝ)/q) = _
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

/-- Before testing any carries, the pair/cofactor sample has an explicit
mass in each power rectangle with upper exponents b+d<1. -/
theorem unrestricted_mass {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hbox : b+d < 1) :
    Tendsto (fun X : ℕ => (∑ p ∈ band a b X, ∑ q ∈ band c d X,
      (multiplicity X (p*q) : ℝ)) / X)
      atTop (𝓝 (Real.log (b/a) * Real.log (d/c))) := by
  let lhs (X : ℕ) : ℝ :=
    (∑ p ∈ band a b X, ∑ q ∈ band c d X, (multiplicity X (p*q):ℝ)) / X
  let rhs (X : ℕ) : ℝ := ∑ p ∈ band a b X, ∑ q ∈ band c d X, (1:ℝ)/((p:ℝ)*q)
  have hmain : Tendsto rhs atTop (𝓝 (Real.log (b/a)*Real.log (d/c))) :=
    reciprocal_mass ha hab hc hcd
  have hcB (e f : ℝ) (X : ℕ) : ((band e f X).card : ℝ) ≤ (X:ℝ)^f := by
    have h1 : (band e f X).card ≤ ⌊(X:ℝ)^f⌋₊ := by
      calc
        _ ≤ (Ioc ⌊(X:ℝ)^e⌋₊ ⌊(X:ℝ)^f⌋₊).card := card_le_card (filter_subset _ _)
        _ ≤ _ := by rw [Nat.card_Ioc]; omega
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have error (X : ℕ) (hX : 0 < X) : |lhs X-rhs X| ≤ (X:ℝ)^(b+d-1) := by
    have hXR : (0:ℝ) < X := Nat.cast_pos.mpr hX
    have hf : lhs X-rhs X = (∑ p ∈ band a b X, ∑ q ∈ band c d X,
        ((multiplicity X (p*q):ℝ)-(X:ℝ)/((p:ℝ)*q))) / X := by
      dsimp only [lhs,rhs]
      simp only [sum_sub_distrib]
      rw [sub_div]
      congr 1
      simp only [sum_div]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      field_simp
    rw [hf, abs_div, abs_of_pos hXR]
    have hsum : |∑ p ∈ band a b X, ∑ q ∈ band c d X,
        ((multiplicity X (p*q):ℝ)-(X:ℝ)/((p:ℝ)*q))| ≤
        ((band a b X).card:ℝ) * (band c d X).card := by
      calc
        _ ≤ ∑ p ∈ band a b X, |∑ q ∈ band c d X,
              ((multiplicity X (p*q):ℝ)-(X:ℝ)/((p:ℝ)*q))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ band a b X, ∑ _q ∈ band c d X, (1:ℝ) := by
          apply sum_le_sum
          intro p _
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
          intro q _
          exact_mod_cast multiplicity_error X (p*q)
        _ = _ := by simp
    calc
      _ ≤ ((X:ℝ)^b * (X:ℝ)^d)/X := by
        apply div_le_div_of_nonneg_right _ hXR.le
        exact hsum.trans (mul_le_mul (hcB a b X) (hcB c d X)
          (Nat.cast_nonneg _) (Real.rpow_nonneg hXR.le _))
      _ = _ := by rw [Real.rpow_sub hXR, Real.rpow_add hXR, Real.rpow_one]
  have hz : Tendsto (fun X : ℕ => (X:ℝ)^(b+d-1)) atTop (𝓝 0) := by
    rw [show b+d-1 = -(1-(b+d)) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < 1-(b+d))).comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun X => lhs X-rhs X) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
    filter_upwards [eventually_gt_atTop 0] with X hX
    exact error X hX
  simpa only [sub_add_cancel, zero_add] using hdiff.add hmain

end
end A081767PrimeBoxes
end

-- TorusBox
section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace A081767Torus

variable {d ι : Type*} [Fintype d]

private theorem integral_map_dist_le (μ : ProbabilityMeasure (UnitAddTorus d))
    (f g : C(UnitAddTorus d, ℂ)) :
    dist (∫ x, f x ∂(μ : Measure _)) (∫ x, g x ∂(μ : Measure _)) ≤ dist f g := by
  have hint (h : C(UnitAddTorus d, ℂ)) : Integrable h (μ : Measure _) :=
    h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (hint f) (hint g)]
  have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure _))
    (ae_of_all _ fun x => (show ‖f x-g x‖ ≤ dist f g from
      by simpa only [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) x))
  simpa using h

/-- The multivariate Weyl criterion for an arbitrary probability limit on
the unit torus, on any filter of indices. -/
theorem weak_of_fourier {l : Filter ι} (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (ν : ProbabilityMeasure (UnitAddTorus d))
    (hm : ∀ n : d → ℤ, Tendsto
      (fun i => ∫ x, UnitAddTorus.mFourier n x ∂(μ i : Measure _))
      l (𝓝 (∫ x, UnitAddTorus.mFourier n x ∂(ν : Measure _)))) :
    Tendsto μ l (𝓝 ν) := by
  let V := Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := d)))
  have hspan (g : C(UnitAddTorus d, ℂ)) (hg : g ∈ V) :
      Tendsto (fun i => ∫ x, g x ∂(μ i : Measure _)) l (𝓝 (∫ x, g x ∂(ν : Measure _))) := by
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨n, rfl⟩ := h
      exact hm n
    | zero => simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))
    | add g h _ _ hg hh =>
      have hint (m : ProbabilityMeasure (UnitAddTorus d)) (f : C(UnitAddTorus d, ℂ)) :
          Integrable f (m : Measure _) :=
        f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      simpa only [ContinuousMap.add_apply, integral_add (hint _ g) (hint _ h)] using hg.add hh
    | smul c g _ hg =>
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] using hg.const_mul c
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  let F : C(UnitAddTorus d, ℂ) := f.toContinuousMap
  change Tendsto (fun i => ∫ x, F x ∂(μ i : Measure _)) l (𝓝 (∫ x, F x ∂(ν : Measure _)))
  have hf : F ∈ closure (V : Set C(UnitAddTorus d, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, show V.topologicalClosure = ⊤ from
      UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hspan g hg) (ε/3) (by positivity)] with i hi
  have h := dist_triangle4 (∫ x, F x ∂(μ i : Measure _)) (∫ x, g x ∂(μ i : Measure _))
    (∫ x, g x ∂(ν : Measure _)) (∫ x, F x ∂(ν : Measure _))
  have h₁ := integral_map_dist_le (μ i) F g
  have h₂ := integral_map_dist_le ν g F
  rw [dist_comm g F] at h₂
  linarith

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- Product Haar probability measure on the unit torus. -/
noncomputable def uniform (d : Type*) [Fintype d] : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨volume, inferInstance⟩

private theorem integral_circle_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ z : UnitAddCircle, fourier k z = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  rw [Pi.single_eq_of_ne (Ne.symm hk)] at h
  simpa only [fourierCoeff, neg_zero, fourier_zero, one_smul,
    AddCircle.integral_haarAddCircle, inv_one] using h

/-- Every nontrivial character has zero Haar mean. -/
theorem integral_mode_zero {n : d → ℤ} (hn : n ≠ 0) :
    ∫ x : UnitAddTorus d, UnitAddTorus.mFourier n x = 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  change (∫ x : UnitAddTorus d, ∏ j, fourier (n j) (x j)) = 0
  rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_circle_zero hi)

/-- Vanishing nonzero Fourier modes implies weak convergence to Haar. -/
theorem weak_uniform_of_vanishing {l : Filter ι} (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (hm : ∀ n : d → ℤ, n ≠ 0 → Tendsto
      (fun i => ∫ x, UnitAddTorus.mFourier n x ∂(μ i : Measure _)) l (𝓝 0)) :
    Tendsto μ l (𝓝 (uniform d)) := by
  apply weak_of_fourier
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, integral_const, probReal_univ,
      one_smul]
    exact tendsto_const_nhds
  · change Tendsto _ l (𝓝 (∫ x : UnitAddTorus d, UnitAddTorus.mFourier n x))
    rw [integral_mode_zero hn]
    exact hm n hn

/-- The limit applies to any choice of open, closed, or half-open endpoints
on the arcs, by sandwiching between the open and closed product boxes. -/
theorem half_box_of_vanishing {l : Filter ι} (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (hm : ∀ n : d → ℤ, n ≠ 0 → Tendsto
      (fun i => ∫ x, UnitAddTorus.mFourier n x ∂(μ i : Measure _)) l (𝓝 0))
    (c : UnitAddTorus d) (B : Set (UnitAddTorus d))
    (hopen : Set.univ.pi (fun i => Metric.ball (c i) (1/4 : ℝ)) ⊆ B)
    (hclosed : B ⊆ Set.univ.pi (fun i => Metric.closedBall (c i) (1/4 : ℝ))) :
    Tendsto (fun i => (μ i : Measure _) B) l
      (𝓝 ((ENNReal.ofReal (1/2 : ℝ))^(Fintype.card d))) := by
  let O := Set.univ.pi (fun i => Metric.ball (c i) (1/4 : ℝ))
  let C := Set.univ.pi (fun i => Metric.closedBall (c i) (1/4 : ℝ))
  have ho : IsOpen O := isOpen_set_pi (Set.toFinite _) (fun _ _ => Metric.isOpen_ball)
  have hc : IsClosed C := isClosed_set_pi (fun _ _ => Metric.isClosed_closedBall)
  have mclosed : volume C = ENNReal.ofReal (1/2 : ℝ)^(Fintype.card d) := by
    rw [volume_pi, Measure.pi_pi]
    norm_num [AddCircle.volume_closedBall]
  have mo : volume O = volume C := by
    rw [volume_pi, Measure.pi_pi, Measure.pi_pi]
    exact Finset.prod_congr rfl (fun _ _ => measure_congr AddCircle.closedBall_ae_eq_ball.symm)
  have hfront : volume (frontier B) = 0 := by
    apply measure_mono_null (t := C \ O)
    · intro x hx
      exact ⟨closure_minimal hclosed hc hx.1,
        fun h => hx.2 (by have := interior_mono hopen; rw [ho.interior_eq] at this; exact this h)⟩
    · rw [measure_sdiff (hopen.trans hclosed) ho.measurableSet.nullMeasurableSet (measure_ne_top _ _),
        mo, tsub_self]
  have mB : volume B = volume C :=
    le_antisymm (measure_mono hclosed) (mo ▸ measure_mono hopen)
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (weak_uniform_of_vanishing μ hm) (E := B) hfront
  change Tendsto _ _ (𝓝 (volume B)) at hlim
  rwa [mB, mclosed] at hlim

/-- The quotient image of the half-open arc [0, 1/2). -/
def halfArc : Set UnitAddCircle := (fun x : ℝ => (x : UnitAddCircle)) '' Set.Ico 0 (1/2)

theorem mem_halfArc_iff (x : ℝ) :
    (x : UnitAddCircle) ∈ halfArc ↔ Int.fract x < 1/2 := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hy' : y ∈ Set.Ico (0 : ℝ) (0+1) := ⟨hy.1, by linarith [hy.2]⟩
    have h1 : ((AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle)) : ℝ) = y := by
      rw [← he]
      exact AddCircle.equivIco_coe_of_mem hy'
    have h2 := AddCircle.coe_equivIco_mk_apply (1 : ℝ) x
    change ((AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle)) : ℝ) = _ at h2
    simpa [← h1, h2] using hy.2
  · intro h
    exact ⟨Int.fract x, ⟨Int.fract_nonneg _, h⟩, AddCircle.coe_fract _⟩

private theorem quarter_dist (x : ℝ) (h : |x - 1/4| ≤ 1/2) :
    dist (x : UnitAddCircle) ((1/4 : ℝ) : UnitAddCircle) = |x - 1/4| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa using h)

private theorem ball_subset_halfArc :
    Metric.ball ((1/4 : ℝ) : UnitAddCircle) (1/4) ⊆ halfArc := by
  intro z hz
  let x : ℝ := AddCircle.equivIco (1 : ℝ) (-(1/4) : ℝ) z
  have hx := (AddCircle.equivIco (1 : ℝ) (-(1/4) : ℝ) z).property
  change -(1/4) ≤ x ∧ x < -(1/4)+1 at hx
  have he : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
  rw [Metric.mem_ball, ← he, quarter_dist x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)] at hz
  obtain ⟨hl, hu⟩ := abs_lt.mp hz
  exact ⟨x, ⟨by linarith, by linarith⟩, he⟩

private theorem halfArc_subset_closedBall :
    halfArc ⊆ Metric.closedBall ((1/4 : ℝ) : UnitAddCircle) (1/4) := by
  rintro z ⟨x, ⟨hl, hu⟩, rfl⟩
  rw [Metric.mem_closedBall, quarter_dist x (abs_le.mpr ⟨by linarith, by linarith⟩)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem halfArc_box_of_vanishing {l : Filter ι} (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (hm : ∀ n : d → ℤ, n ≠ 0 → Tendsto
      (fun i => ∫ x, UnitAddTorus.mFourier n x ∂(μ i : Measure _)) l (𝓝 0)) :
    Tendsto (fun i => (μ i : Measure _) (Set.univ.pi fun _ : d => halfArc)) l
      (𝓝 ((ENNReal.ofReal (1/2 : ℝ))^(Fintype.card d))) :=
  half_box_of_vanishing μ hm (fun _ => ((1/4 : ℝ) : UnitAddCircle)) _
    (fun _ hx i hi => ball_subset_halfArc (hx i hi))
    (fun _ hx i hi => halfArc_subset_closedBall (hx i hi))

/-- The torus character on real representatives is the exponential of the
single real linear phase used in the prime-pair estimate. -/
theorem mFourier_real (n : d → ℤ) (x : d → ℝ) :
    UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (∑ i, (n i : ℝ)*x i) : ℝ) : ℂ)) := by
  change (∏ i, fourier (n i) (x i : UnitAddCircle)) = _
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

section Empirical

variable {κ : Type*}

private noncomputable def empirical (s : Finset κ) (hs : s.Nonempty)
    (x : κ → UnitAddTorus d) : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨(s.card : ℝ≥0∞)⁻¹ • ∑ a ∈ s, Measure.dirac (x a), ⟨by
    have h : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    simp [Measure.smul_apply, Measure.finsetSum_apply, ENNReal.inv_mul_cancel h]⟩⟩

private theorem empirical_integral (s : Finset κ) (hs : s.Nonempty)
    (x : κ → UnitAddTorus d) (f : C(UnitAddTorus d, ℂ)) :
    ∫ t, f t ∂(empirical s hs x : Measure _) = (∑ a ∈ s, f (x a))/(s.card : ℂ) := by
  change (∫ t, f t ∂ ((s.card : ℝ≥0∞)⁻¹ • ∑ a ∈ s, Measure.dirac (x a))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ =>
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp [integral_dirac, Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem empirical_value (s : Finset κ) (hs : s.Nonempty)
    (x : κ → UnitAddTorus d) (E : Set (UnitAddTorus d)) [DecidablePred (fun a => x a ∈ E)] :
    (empirical s hs x : Measure _) E =
      ((s.filter fun a => x a ∈ E).card : ℝ≥0∞)/(s.card : ℝ≥0∞) := by
  classical
  change ((s.card : ℝ≥0∞)⁻¹ • ∑ a ∈ s, Measure.dirac (x a)) E = _
  simp [Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply,
    Set.indicator_apply, Finset.sum_boole, div_eq_mul_inv, mul_comm]

/-- Direct form for the prime-pair application. The samples may repeat,
and their coordinates and finite index sets can depend on the outer index. -/
theorem empirical_half_box {l : Filter ι} (s : ι → Finset κ) (hs : ∀ i, (s i).Nonempty)
    (x : ι → κ → d → ℝ)
    (hchar : ∀ n : d → ℤ, n ≠ 0 → Tendsto (fun i =>
      (∑ a ∈ s i, Complex.exp (Complex.I *
        ((2*Real.pi*(∑ j, (n j : ℝ)*x i a j) : ℝ) : ℂ))) / ((s i).card : ℂ)) l (𝓝 0)) :
    Tendsto (fun i => ((s i).filter (fun a => ∀ j, Int.fract (x i a j) < 1/2)).card /
      ((s i).card : ℝ)) l (𝓝 ((1/2 : ℝ)^(Fintype.card d))) := by
  classical
  let pt (i : ι) (a : κ) : UnitAddTorus d := fun j => ((x i a j : ℝ) : UnitAddCircle)
  let μ (i : ι) := empirical (s i) (hs i) (pt i)
  have hm (n : d → ℤ) (hn : n ≠ 0) : Tendsto
      (fun i => ∫ z, UnitAddTorus.mFourier n z ∂(μ i : Measure _)) l (𝓝 0) := by
    simpa only [μ, empirical_integral, pt, mFourier_real] using hchar n hn
  have h := halfArc_box_of_vanishing μ hm
  have hlim := (ENNReal.tendsto_toReal (by finiteness :
      (ENNReal.ofReal (1/2 : ℝ)) ^ Fintype.card d ≠ ∞)).comp h
  simpa [Function.comp_def, μ, empirical_value, pt, Set.mem_pi, mem_halfArc_iff,
    ENNReal.toReal_div] using hlim

end Empirical
end A081767Torus
end

-- ScaledBox
section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace A081767ScaledBox

variable {d ι κ : Type*} [Fintype d]

private noncomputable def sampleMass (s : Finset κ) (x : κ → UnitAddTorus d) :=
  ∑ a ∈ s, Measure.dirac (x a)

private noncomputable def padded (s : Finset κ) (x : κ → UnitAddTorus d)
    (Y : ℝ) (hY : 0 < Y) (hN : (s.card : ℝ) ≤ Y) : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨ENNReal.ofReal (1/Y) • sampleMass s x +
    ENNReal.ofReal (1 - s.card/Y) • (A081767Torus.uniform d : Measure _), ⟨by
    have hnon : 0 ≤ 1-(s.card : ℝ)/Y := sub_nonneg.mpr ((div_le_one hY).mpr hN)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, sampleMass,
      Measure.finsetSum_apply, measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast s.card, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) hnon]
    ring_nf
    simp⟩⟩

private theorem padded_fourier (s : Finset κ) (x : κ → UnitAddTorus d)
    (Y : ℝ) (hY : 0 < Y) (hN : (s.card : ℝ) ≤ Y) (n : d → ℤ) (hn : n ≠ 0) :
    ∫ z, UnitAddTorus.mFourier n z ∂(padded s x Y hY hN : Measure _) =
      (∑ a ∈ s, UnitAddTorus.mFourier n (x a)) / (Y : ℂ) := by
  let f := UnitAddTorus.mFourier n
  have hi (μ : Measure (UnitAddTorus d)) [IsFiniteMeasure μ] :
      Integrable f μ := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ z, f z ∂(ENNReal.ofReal (1/Y) • (∑ a ∈ s, Measure.dirac (x a)) +
    ENNReal.ofReal (1 - s.card/Y) • (A081767Torus.uniform d : Measure _))) = _
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_finsetSum_measure fun _ _ => hi _]
  change _ + _ • (∫ z : UnitAddTorus d, UnitAddTorus.mFourier n z) = _
  rw [A081767Torus.integral_mode_zero hn, smul_zero, add_zero,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / Y)]
  simp [f, integral_dirac, Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem half_mass :
    (A081767Torus.uniform d : Measure _) (univ.pi fun _ : d => A081767Torus.halfArc) =
      ENNReal.ofReal (1/2 : ℝ) ^ Fintype.card d := by
  have h := A081767Torus.halfArc_box_of_vanishing (l := atTop (α := ℕ))
    (fun _ => A081767Torus.uniform d) (fun n hn => by
      change Tendsto (fun _ : ℕ => ∫ x : UnitAddTorus d, UnitAddTorus.mFourier n x) _ _
      rw [A081767Torus.integral_mode_zero hn]
      exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds h

private theorem padded_half_real (s : Finset κ) (x : κ → d → ℝ)
    (Y : ℝ) (hY : 0 < Y) (hN : (s.card : ℝ) ≤ Y) :
    ((padded s (fun a j => (x a j : UnitAddCircle)) Y hY hN : Measure _)
      (univ.pi fun _ : d => A081767Torus.halfArc)).toReal =
      ((s.filter fun a => ∀ j, Int.fract (x a j) < 1/2).card : ℝ)/Y +
        (1 - s.card/Y)*(1/2 : ℝ)^Fintype.card d := by
  classical
  have hnon : 0 ≤ 1-(s.card : ℝ)/Y := sub_nonneg.mpr ((div_le_one hY).mpr hN)
  simp only [padded, ProbabilityMeasure.coe_mk, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    sampleMass, Measure.finsetSum_apply, Measure.dirac_apply, indicator_apply, Pi.one_apply,
    Set.mem_pi, mem_univ, forall_const, A081767Torus.mem_halfArc_iff, Finset.sum_boole, half_mass]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnon,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/Y)]
  simp [div_eq_mul_inv, mul_comm]

/-- Scaled Weyl box estimate without a limit for the total mass. Empty
samples are allowed. All nonzero modes and both counts use the same X. -/
theorem scaled_half_box {l : Filter ι} (s : ι → Finset κ) (x : ι → κ → d → ℝ)
    (X : ι → ℝ) (hX : ∀ i, 0 < X i) {C : ℝ} (hC : 0 < C)
    (hcard : ∀ i, ((s i).card : ℝ) ≤ C*X i)
    (hchar : ∀ n : d → ℤ, n ≠ 0 → Tendsto (fun i =>
      (∑ a ∈ s i, Complex.exp (Complex.I *
        ((2*Real.pi*(∑ j, (n j : ℝ)*x i a j) : ℝ) : ℂ))) / (X i : ℂ)) l (𝓝 0)) :
    Tendsto (fun i =>
      ((s i).filter (fun a => ∀ j, Int.fract (x i a j) < 1/2)).card / X i -
      (1/2 : ℝ)^Fintype.card d * ((s i).card / X i)) l (𝓝 0) := by
  classical
  let μ (i : ι) := padded (s i) (fun a j => (x i a j : UnitAddCircle))
    (C*X i) (mul_pos hC (hX i)) (hcard i)
  have hm (n : d → ℤ) (hn : n ≠ 0) : Tendsto
      (fun i => ∫ z, UnitAddTorus.mFourier n z ∂(μ i : Measure _)) l (𝓝 0) := by
    have h := (hchar n hn).div_const (C : ℂ)
    simpa only [μ, padded_fourier _ _ _ _ _ n hn, A081767Torus.mFourier_real,
      Complex.ofReal_mul, div_div, mul_comm (C : ℂ), zero_div] using h
  have h := A081767Torus.halfArc_box_of_vanishing μ hm
  let v := (1/2 : ℝ)^Fintype.card d
  have hreal := (ENNReal.tendsto_toReal (by finiteness :
    ENNReal.ofReal (1/2 : ℝ) ^ Fintype.card d ≠ ∞)).comp h
  have hp : Tendsto (fun i =>
      ((s i).filter (fun a => ∀ j, Int.fract (x i a j) < 1/2)).card / (C*X i) +
        (1 - (s i).card/(C*X i))*v) l (𝓝 v) := by
    simpa [Function.comp_def, μ, padded_half_real, v] using hreal
  have hh := (hp.sub_const v).const_mul C
  simp only [sub_self, mul_zero] at hh
  refine hh.congr (fun i => ?_)
  unfold v
  field_simp [hC.ne', (hX i).ne']
  ring

/-- Asymptotic version allowing finitely many or filter-negligible
exceptions to the scale and cardinality assumptions. -/
theorem scaled_half_box_eventually {l : Filter ι} (s : ι → Finset κ) (x : ι → κ → d → ℝ)
    (X : ι → ℝ) {C : ℝ} (hC : 0 < C)
    (hgood : ∀ᶠ i in l, 0 < X i ∧ ((s i).card : ℝ) ≤ C*X i)
    (hchar : ∀ n : d → ℤ, n ≠ 0 → Tendsto (fun i =>
      (∑ a ∈ s i, Complex.exp (Complex.I *
        ((2*Real.pi*(∑ j, (n j : ℝ)*x i a j) : ℝ) : ℂ))) / (X i : ℂ)) l (𝓝 0)) :
    Tendsto (fun i =>
      ((s i).filter (fun a => ∀ j, Int.fract (x i a j) < 1/2)).card / X i -
      (1/2 : ℝ)^Fintype.card d * ((s i).card / X i)) l (𝓝 0) := by
  classical
  let good i := 0 < X i ∧ ((s i).card : ℝ) ≤ C*X i
  let mask i := if good i then s i else ∅
  let scale i := if good i then X i else 1
  have pos (i) : 0 < scale i := by
    by_cases hi : good i
    · simpa [scale, hi] using hi.1
    · simp [scale, hi]
  have card (i) : ((mask i).card : ℝ) ≤ C*scale i := by
    by_cases hi : good i
    · simpa [mask, scale, hi] using hi.2
    · simpa [mask, scale, hi] using hC.le
  have hg : ∀ᶠ i in l, good i := hgood
  apply Filter.Tendsto.congr' _ (scaled_half_box mask x scale pos hC card ?_)
  · filter_upwards [hg] with i hi
    simp [mask, scale, hi]
  · intro n hn
    apply Filter.Tendsto.congr' _ (hchar n hn)
    filter_upwards [hg] with i hi
    simp [mask, scale, hi]

end A081767ScaledBox
end

-- RoughMass
section
open Finset Filter
open scoped Topology

namespace A081767RoughMass

noncomputable section

def rows (p : ℕ) (y : ℝ) := (Nat.primesLE ⌊y⌋₊).filter (p < ·)

/-- Multiplicity of all certificates (r,t) with r prime, r>p, X<h*r*t≤2X. -/
def roughCount (X h p : ℕ) : ℝ :=
  ∑ r ∈ rows p (2*(X:ℝ)/h), (A081767PrimeBoxes.multiplicity X (h*r) : ℝ)

/-- Multiplicity of certificates with a short remaining integer t. -/
def shortCount (X h p : ℕ) (W : ℝ) : ℝ :=
  ∑ t ∈ Icc 1 ⌊W⌋₊,
    (((rows p (2*(X:ℝ)/(h*t))).filter (fun r => X < h*r*t)).card : ℝ)

/-- Finite mask with coordinates (r,t), ready for the scaled box criterion. -/
def roughSample (X h p : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (rows p (2*(X:ℝ)/h)).sigma fun r => Ioc (X/(h*r)) ((2*X)/(h*r))

/-- Short-mask coordinates are (t,r), so each short row uses one theta bound. -/
def shortSample (X h p : ℕ) (W : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 ⌊W⌋₊).sigma fun t => (rows p (2*(X:ℝ)/(h*t))).filter (fun r => X < h*r*t)

theorem card_roughSample (X h p : ℕ) :
    ((roughSample X h p).card : ℝ) = roughCount X h p := by
  simp [roughSample, roughCount, card_sigma, Nat.card_Ioc, A081767PrimeBoxes.multiplicity]

theorem card_shortSample (X h p : ℕ) (W : ℝ) :
    ((shortSample X h p W).card : ℝ) = shortCount X h p W := by
  simp [shortSample, shortCount, card_sigma]

theorem mem_roughSample {X h p r t : ℕ} (hh : 0 < h) :
    (⟨r,t⟩ : Σ _ : ℕ, ℕ) ∈ roughSample X h p ↔
      r.Prime ∧ p < r ∧ X < h*r*t ∧ h*r*t ≤ 2*X := by
  simp only [roughSample, mem_sigma, rows, mem_filter, Nat.mem_primesLE, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨_, hr⟩, hp⟩, ht, ht'⟩
    have hd := Nat.mul_pos hh hr.pos
    exact ⟨hr, hp, by simpa [mul_comm t] using (Nat.div_lt_iff_lt_mul hd).mp ht,
      by simpa [mul_comm t] using (Nat.le_div_iff_mul_le hd).mp ht'⟩
  · rintro ⟨hr,hp,hl,hu⟩
    have hd := Nat.mul_pos hh hr.pos
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
    have hrle := (Nat.le_mul_of_pos_right (h*r) ht).trans hu
    have hf : r ≤ ⌊2*(X:ℝ)/h⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      apply (le_div_iff₀ (by exact_mod_cast hh : (0:ℝ) < h)).mpr
      exact_mod_cast (mul_comm h r ▸ hrle : r*h ≤ 2*X)
    exact ⟨⟨⟨hf, hr⟩, hp⟩, (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm t] using hl),
      (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm t] using hu)⟩

theorem mem_shortSample {X h p r t : ℕ} {W : ℝ} (hh : 0 < h) (hW : 0 ≤ W) :
    (⟨t,r⟩ : Σ _ : ℕ, ℕ) ∈ shortSample X h p W ↔
      (t:ℝ) ≤ W ∧ (⟨r,t⟩ : Σ _ : ℕ, ℕ) ∈ roughSample X h p := by
  rw [mem_roughSample hh]
  simp only [shortSample, mem_sigma, mem_Icc, rows, mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨ht,hw⟩, ⟨⟨hy,hr⟩,hp⟩,hl⟩
    have hd : (0:ℝ) < (h:ℝ)*t := by exact_mod_cast Nat.mul_pos hh ht
    have hu := (le_div_iff₀ hd).mp ((Nat.le_floor_iff (by positivity)).mp hy)
    exact ⟨(Nat.le_floor_iff hW).mp hw, hr, hp, hl, by
      have hnat : r*(h*t) ≤ 2*X := by exact_mod_cast hu
      simpa [mul_comm, mul_assoc, mul_left_comm] using hnat⟩
  · rintro ⟨hw,hr,hp,hl,hu⟩
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
    have hd : (0:ℝ) < (h:ℝ)*t := by exact_mod_cast Nat.mul_pos hh ht
    refine ⟨⟨ht,(Nat.le_floor_iff hW).mpr hw⟩, ⟨⟨?_,hr⟩,hp⟩,hl⟩
    apply (Nat.le_floor_iff (by positivity)).mpr
    apply (le_div_iff₀ hd).mpr
    exact_mod_cast (show r*(h*t) ≤ 2*X by simpa [mul_comm, mul_assoc, mul_left_comm] using hu)

/-- Restricting to primes with log r ≥ u absorbs the additive floor errors
in the elementary Chebyshev estimate, including when y is small. -/
theorem row_card (p : ℕ) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 < u)
    (hlog : u ≤ Real.log p) : ((rows p y).card : ℝ) ≤ Real.log 4*y/u := by
  apply (le_div_iff₀ hu).mpr
  calc
    _ = ∑ _r ∈ rows p y, u := by simp
    _ ≤ ∑ r ∈ rows p y, Real.log r := by
      apply sum_le_sum
      intro r hr
      have hp : 0 < (p : ℝ) := by
        by_contra! hh
        have hz : p = 0 := Nat.cast_eq_zero.mp (le_antisymm hh (Nat.cast_nonneg p))
        simp [hz] at hlog
        linarith
      exact hlog.trans (Real.log_le_log hp (by exact_mod_cast (mem_filter.mp hr).2.le))
    _ ≤ ∑ r ∈ Nat.primesLE ⌊y⌋₊, Real.log r := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro r hr _
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hr).one_le)
    _ ≤ _ := (Chebyshev.theta_eq_sum_primesLE y) ▸ Chebyshev.theta_le_log4_mul_x hy

/-- The contribution of short t, uniform in h, with exact dependence on W. -/
theorem short_count_le (X h p : ℕ) {W u : ℝ} (hW : 1 ≤ W) (hu : 0 < u)
    (hlog : u ≤ Real.log p) :
    shortCount X h p W ≤ (2*Real.log 4)*((X:ℝ)/h)/u*(1 + Real.log W) := by
  let A := (2*Real.log 4)*((X:ℝ)/h)/u
  have hA : 0 ≤ A := by unfold A; positivity
  have hs : (∑ t ∈ Icc 1 ⌊W⌋₊, (t : ℝ)⁻¹) ≤ 1 + Real.log W := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_floor_le_one_add_log W hW
  calc
    _ ≤ ∑ t ∈ Icc 1 ⌊W⌋₊, A*(t:ℝ)⁻¹ := by
      apply sum_le_sum
      intro t _
      calc
        _ ≤ ((rows p (2*(X:ℝ)/(h*t))).card : ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
        _ ≤ _ := (row_card p (by positivity) hu hlog).trans_eq (by unfold A; ring)
    _ = A * ∑ t ∈ Icc 1 ⌊W⌋₊, (t:ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hA

/-- Uniform floor-error estimate on the entire rough-prime cofactor sample. -/
theorem rough_count_le (X h p : ℕ) {u : ℝ} (hu : 0 < u) (hlog : u ≤ Real.log p) :
    roughCount X h p ≤ ((X:ℝ)/h) *
      ((∑ r ∈ rows p (2*(X:ℝ)/h), (1:ℝ)/r) + 2*Real.log 4/u) := by
  let S := rows p (2*(X:ℝ)/h)
  have hc : (S.card : ℝ) ≤ Real.log 4*(2*(X:ℝ)/h)/u := row_card p (by positivity) hu hlog
  calc
    _ ≤ ∑ r ∈ S, (((X:ℝ)/h)*(1/r) + 1) := by
      apply sum_le_sum
      intro r _
      have hm := (abs_le.mp (A081767PrimeBoxes.multiplicity_error X (h*r))).2
      rw [Nat.cast_mul] at hm
      calc
        _ ≤ (X:ℝ)/((h:ℝ)*r) + 1 := by linarith
        _ = _ := by ring
    _ = ((X:ℝ)/h) * (∑ r ∈ S, (1:ℝ)/r) + S.card := by simp [sum_add_distrib, mul_sum]
    _ ≤ _ + Real.log 4*(2*(X:ℝ)/h)/u := add_le_add le_rfl hc
    _ = _ := by change (X:ℝ)/h * (∑ r ∈ S, (1:ℝ)/r) + _ = (X:ℝ)/h * ((∑ r ∈ S, (1:ℝ)/r) + _); ring

open A081767PrimeBoxes

private theorem band_lower {a b : ℝ} {X p : ℕ} (hp : p ∈ band a b X) :
    (X:ℝ)^a < p :=
  (Nat.floor_lt' (mem_filter.mp hp).2.ne_zero).mp (mem_Ioc.mp (mem_filter.mp hp).1).1

private theorem rows_subset {a f : ℝ} {X p : ℕ} {y : ℝ} (hl : (X:ℝ)^a ≤ p)
    (hy : y ≤ (X:ℝ)^f) : rows p y ⊆ band a f X := by
  intro r hr
  obtain ⟨hr,hpr⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨(Nat.floor_lt' (Nat.prime_of_mem_primesLE hr).ne_zero).mpr
      (hl.trans_lt (Nat.cast_lt.mpr hpr)), (Nat.le_of_mem_primesLE hr).trans
        (Nat.floor_le_floor hy)⟩, Nat.prime_of_mem_primesLE hr⟩

/-- The normalized sum in a rectangle inherits any common multiplicative
bound relative to the natural weight X/(pq). -/
theorem box_domination {a b c d H : ℝ} (X : ℕ) (hX : 0 < X) (F : ℕ → ℕ → ℝ)
    (hF : ∀ p ∈ band a b X, ∀ q ∈ band c d X, F p q ≤ (X:ℝ)/(p*q)*H) :
    (∑ p ∈ band a b X, ∑ q ∈ band c d X, F p q)/(X:ℝ) ≤
    (∑ p ∈ band a b X, ∑ q ∈ band c d X, (1:ℝ)/((p:ℝ)*q))*H := by
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  apply (div_le_iff₀ hx).mpr
  calc
    _ ≤ ∑ p ∈ band a b X, ∑ q ∈ band c d X, (X:ℝ)/(p*q)*H :=
      sum_le_sum fun p hp => sum_le_sum (hF p hp)
    _ = _ := by
      simp only [sum_mul]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      ring

theorem box_short_estimate {a b c d τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ)
    (X : ℕ) (hx : 1 < (X:ℝ)) :
    (∑ p ∈ band a b X, ∑ q ∈ band c d X, shortCount X (p*q) p ((X:ℝ)^τ))/(X:ℝ) ≤
    (∑ p ∈ band a b X, ∑ q ∈ band c d X, (1:ℝ)/((p:ℝ)*q)) *
      (2*Real.log 4/a*(1/Real.log X + τ)) := by
  have hx' : 0 < (X:ℝ) := by linarith
  have hl := Real.log_pos hx
  refine box_domination X (Nat.cast_pos.mp hx') _ (fun p hp q _ => ?_)
  have hp' := band_lower hp
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx' a) hp'.le
  rw [Real.log_rpow hx'] at hlog
  have h := short_count_le X (p*q) p (Real.one_le_rpow hx.le hτ)
    (mul_pos ha hl) hlog
  rw [Real.log_rpow hx', Nat.cast_mul] at h
  exact h.trans_eq (by field_simp)

theorem box_rough_estimate {a b c d f δ : ℝ} (ha : 0 < a) (hfc : 1 ≤ f+a+c)
    (X : ℕ) (hx : 1 < (X:ℝ)) (hδ : 2 ≤ (X:ℝ)^δ) :
    (∑ p ∈ band a b X, ∑ q ∈ band c d X, roughCount X (p*q) p)/(X:ℝ) ≤
    (∑ p ∈ band a b X, ∑ q ∈ band c d X, (1:ℝ)/((p:ℝ)*q)) *
      ((∑ r ∈ band a (f+δ) X, (1:ℝ)/r) + 2*Real.log 4/(a*Real.log X)) := by
  have hx' : 0 < (X:ℝ) := by linarith
  refine box_domination X (Nat.cast_pos.mp hx') _ (fun p hp q hq => ?_)
  have hpl := band_lower hp
  have hql := band_lower hq
  have hp' := (Real.rpow_pos_of_pos hx' a).trans hpl
  have hq' := (Real.rpow_pos_of_pos hx' c).trans hql
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx' a) hpl.le
  rw [Real.log_rpow hx'] at hlog
  have hy : 2*(X:ℝ)/((p:ℝ)*q) ≤ (X:ℝ)^(f+δ) := by
    apply (div_le_iff₀ (mul_pos hp' hq')).mpr
    calc
      _ ≤ (X:ℝ)^δ*X := mul_le_mul_of_nonneg_right hδ hx'.le
      _ = (X:ℝ)^(δ+1) := by rw [Real.rpow_add hx', Real.rpow_one]
      _ ≤ (X:ℝ)^((f+δ)+(a+c)) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ = (X:ℝ)^(f+δ)*((X:ℝ)^a*(X:ℝ)^c) := by rw [Real.rpow_add hx', Real.rpow_add hx' a c]
      _ ≤ _ := by gcongr
  have hs := rows_subset hpl.le hy
  have hg : (∑ r ∈ rows p (2*(X:ℝ)/((p:ℝ)*q)), (1:ℝ)/r) ≤
      ∑ r ∈ band a (f+δ) X, (1:ℝ)/r := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
  have h := rough_count_le X (p*q) p (mul_pos ha (Real.log_pos hx)) hlog
  rw [Nat.cast_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hg le_rfl) (by positivity))

private theorem tendsto_log_nat : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Uniformly summed over the two prime bands, discarding all t≤X^τ costs
at most a constant times τ in the asymptotic normalized count. -/
theorem short_box_eventually_lt {a b c d τ Z : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hτ : 0 ≤ τ)
    (hz : (Real.log (b/a)*Real.log (d/c)) * (2*Real.log 4/a*τ) < Z) :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ band a b X, ∑ q ∈ band c d X,
      shortCount X (p*q) p ((X:ℝ)^τ))/(X:ℝ) < Z := by
  have hsmall := tendsto_log_nat.const_div_atTop (1:ℝ)
  have h := (reciprocal_mass ha hab hc hcd).mul
    ((hsmall.add_const τ).const_mul (2*Real.log 4/a))
  simp only [zero_add] at h
  have hb := h.eventually (gt_mem_nhds hz)
  filter_upwards [hb, eventually_gt_atTop 1] with X he hX
  exact (box_short_estimate ha hτ X (by exact_mod_cast hX)).trans_lt he

private theorem rough_box_with_margin {a b c d f δ Z : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (haf : a ≤ f) (hfc : 1 ≤ f+a+c) (hδ : 0 < δ)
    (hz : (Real.log (b/a)*Real.log (d/c)) * Real.log ((f+δ)/a) < Z) :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ band a b X, ∑ q ∈ band c d X,
      roughCount X (p*q) p)/(X:ℝ) < Z := by
  have hr : Tendsto (fun X : ℕ => ∑ r ∈ band a (f+δ) X, (1:ℝ)/r) atTop
      (𝓝 (Real.log ((f+δ)/a))) :=
    (A081767PrimeHarmonic.prime_harmonic_interval ha (by linarith : a ≤ f+δ)).comp
      tendsto_natCast_atTop_atTop
  have hsmall := tendsto_log_nat.const_div_atTop (2*Real.log 4/a)
  have h := (reciprocal_mass ha hab hc hcd).mul (hr.add hsmall)
  simp only [add_zero, div_div] at h
  have hb := h.eventually (gt_mem_nhds hz)
  have hp := ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hb, hp, eventually_gt_atTop 1] with X he hd hX
  exact (box_rough_estimate ha hfc X (by exact_mod_cast hX) hd).trans_lt he

/-- Sharp one-sided zero-mode cutoff, with the empty range accounted for by
the maximum. For every strict enlargement of this bound, the inequality
holds for all sufficiently large X. -/
theorem rough_box_eventually_lt {a b c d Z : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d)
    (hz : (Real.log (b/a)*Real.log (d/c)) * Real.log (max a (1-a-c)/a) < Z) :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ band a b X, ∑ q ∈ band c d X,
      roughCount X (p*q) p)/(X:ℝ) < Z := by
  let f := max a (1-a-c)
  have hfa : a ≤ f := le_max_left ..
  have hfc : 1 ≤ f+a+c := by have : 1-a-c ≤ f := le_max_right ..; linarith
  have hf : 0 < f := ha.trans_le hfa
  have hcont : ContinuousAt (fun δ : ℝ =>
      (Real.log (b/a)*Real.log (d/c)) * Real.log ((f+δ)/a)) 0 := by
    fun_prop (disch := positivity)
  have hnear : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (Real.log (b/a)*Real.log (d/c)) * Real.log ((f+δ)/a) < Z :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa [f] using hz))
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hz'⟩ := (hpos.and hnear).exists
  exact rough_box_with_margin ha hab hc hcd hfa hfc hδ hz'

/-- The four marked coordinates (p,q,r,t), indexed as nested dependent
pairs so that fibers of different sizes form a single finite sample. -/
def roughBox (a b c d : ℝ) (X : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (band a b X).sigma fun p => (band c d X).sigma fun q => roughSample X (p*q) p

theorem card_roughBox (a b c d : ℝ) (X : ℕ) :
    ((roughBox a b c d X).card : ℝ) =
      ∑ p ∈ band a b X, ∑ q ∈ band c d X, roughCount X (p*q) p := by
  simp only [roughBox, card_sigma, Nat.cast_sum, card_roughSample]

/-- Exactly the bounded-total-mass input for the scaled Fourier/half-box
theorem, on the actual rough arithmetic sample. -/
theorem roughBox_bounded_mass {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      0 < (X:ℝ) ∧ ((roughBox a b c d X).card : ℝ) ≤ C*(X:ℝ) := by
  let L := (Real.log (b/a)*Real.log (d/c)) * Real.log (max a (1-a-c)/a)
  refine ⟨|L|+1, by positivity, ?_⟩
  have hz : L < |L|+1 := by linarith [le_abs_self L]
  filter_upwards [rough_box_eventually_lt ha hab hc hcd hz, eventually_gt_atTop 0] with X hh hx
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  exact ⟨hX, (card_roughBox a b c d X) ▸ (div_lt_iff₀ hX).mp hh |>.le⟩

/-- Joint carry-box counting on the actual four-coordinate sample needs
only the nonzero Fourier sums; the bounded-mass hypothesis is discharged. -/
theorem roughBox_half_event {J : Type*} [Fintype J] {a b c d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (x : ℕ → (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) → J → ℝ)
    (hchar : ∀ n : J → ℤ, n ≠ 0 → Tendsto (fun X : ℕ =>
      (∑ m ∈ roughBox a b c d X, Complex.exp (Complex.I *
        ((2*Real.pi*(∑ j, (n j : ℝ)*x X m j) : ℝ) : ℂ))) / (X : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ =>
      ((roughBox a b c d X).filter (fun m => ∀ j, Int.fract (x X m j) < 1/2)).card / (X:ℝ) -
      (1/2 : ℝ)^Fintype.card J * ((roughBox a b c d X).card / (X:ℝ))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hmass⟩ := roughBox_bounded_mass ha hab hc hcd
  exact A081767ScaledBox.scaled_half_box_eventually _ _ _ hC hmass hchar

/-- Converts the carry-test asymptotic into the required one-sided upper
veto with the factor w. For joint half-circle tests use roughBox_half_event. -/
theorem roughBox_weighted_upper {a b c d w Z : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hw : 0 < w) (events : ℕ → ℝ)
    (hdiff : Tendsto (fun X : ℕ => events X/(X:ℝ) -
      w*((roughBox a b c d X).card / (X:ℝ))) atTop (𝓝 0))
    (hz : w*((Real.log (b/a)*Real.log (d/c))*Real.log (max a (1-a-c)/a)) < Z) :
    ∀ᶠ X : ℕ in atTop, events X/(X:ℝ) < Z := by
  let L := (Real.log (b/a)*Real.log (d/c))*Real.log (max a (1-a-c)/a)
  have hL : L < Z/w := (lt_div_iff₀ hw).mpr (by simpa [L, mul_comm w] using hz)
  obtain ⟨mid,hlo,hhi⟩ := exists_between hL
  have hgap : 0 < Z-w*mid := by have := (lt_div_iff₀ hw).mp hhi; nlinarith
  filter_upwards [hdiff.eventually (gt_mem_nhds hgap),
    rough_box_eventually_lt ha hab hc hcd hlo] with X he hm
  rw [← card_roughBox] at hm
  change events X/(X:ℝ) - w*((roughBox a b c d X).card/(X:ℝ)) < Z-w*mid at he
  linarith [mul_lt_mul_of_pos_left hm hw]

end
end A081767RoughMass
end

-- CofactorSums
section
namespace A081767Cofactor

/-- The additive character x ↦ exp(2πix) on the real line. -/
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*x : ℝ) : ℂ))

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_nat_mul (n : ℕ) (x : ℝ) : phase ((n : ℝ)*x) = phase x ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Jordan's sine inequality in the fundamental interval about the
nearest integer yields a chord bound valid for every real argument. -/
theorem distance_le_chord (x : ℝ) :
    4 * |x - (round x : ℤ)| ≤ ‖phase x - 1‖ := by
  have hhalf := abs_sub_round x
  have hangle : |Real.pi*(x-(round x : ℤ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hhalf)]
  have hs := Real.mul_abs_le_abs_sin hangle
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs
  have hsin : |Real.sin (Real.pi*(x-(round x : ℤ)))| = |Real.sin (Real.pi*x)| := by
    rw [show Real.pi*(x-(round x : ℤ)) = Real.pi*x - (round x : ℤ)*Real.pi by ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    norm_num
  rw [hsin, show 2 / Real.pi * (Real.pi * |x - (round x : ℤ)|) =
    2 * |x - (round x : ℤ)| by field_simp] at hs
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*Real.pi*x)/2 = Real.pi*x by ring, Real.norm_eq_abs, abs_mul]
  norm_num [abs_of_nonneg]
  linarith

/-- A finite bilinear bound with arbitrary prime selection and arbitrary
row intervals. The mask can impose primality or any other condition. -/
theorem masked_bilinear_sum (α : ℝ) (q : ℚ) (happrox : |α - q| ≤ 1/(q.den : ℝ)^2)
    (start width : ℕ) (mask : Finset ℕ) (hmask : mask ⊆ Finset.Ico start (start+width))
    (lo hi : ℕ → ℕ) (ordered : ∀ r ∈ mask, lo r ≤ hi r)
    {T d : ℝ} (hT : 0 ≤ T) (hd : 0 < d)
    (length : ∀ r ∈ mask, (↑(hi r - lo r) : ℝ) ≤ T) :
    ‖∑ r ∈ mask, ∑ t ∈ Finset.Ico (lo r) (hi r), phase ((t : ℝ)*((r : ℝ)*α))‖ ≤
      (2*width/(q.den : ℝ)+1)*(4*d*q.den+1)*T + width/d := by
  classical
  let row (r : ℕ) : ℝ := if r ∈ mask then
    ‖∑ t ∈ Finset.Ico (lo r) (hi r), phase ((t : ℝ)*((r : ℝ)*α))‖ else 0
  have trivial_bound (r : ℕ) (_ : r ∈ Finset.Ico start (start+width)) : row r ≤ T := by
    by_cases hr : r ∈ mask
    · simpa only [row, if_pos hr, phase_nat_mul] using
        (A081767Bilinear.row_length _ (norm_phase (r*α)) _ _).trans (length r hr)
    · simpa only [row, if_neg hr] using hT
  have away (r : ℕ) (_ : r ∈ Finset.Ico start (start+width))
      (hfar : d < |(r : ℝ)*α - (round ((r : ℝ)*α) : ℤ)|) : row r ≤ 1/d := by
    by_cases hr : r ∈ mask
    · have hch := distance_le_chord ((r : ℝ)*α)
      have hpos : 0 < ‖phase ((r : ℝ)*α)-1‖ := by linarith
      have hne : phase ((r : ℝ)*α) ≠ 1 := by intro he; simp [he] at hpos
      have hdiv : 2 / ‖phase ((r : ℝ)*α)-1‖ ≤ 1/d :=
        (div_le_div_iff₀ hpos hd).mpr (by linarith)
      simpa only [row, if_pos hr, phase_nat_mul] using
        (A081767Bilinear.row_oscillation _ (norm_phase (r*α)) hne (ordered r hr)).trans hdiv
    · simp only [row, if_neg hr]
      positivity
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ r ∈ mask, row r := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [row, if_pos hr]
    _ ≤ ∑ r ∈ Finset.Ico start (start+width), row r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hmask
      intro r _ h
      simp only [row, if_neg h, le_refl]
    _ ≤ _ := A081767Spacing.sum_rows_in_interval α q happrox start width hd hT row trivial_bound away

end A081767Cofactor
end

-- RoughPower
section
open Filter
open scoped Topology

namespace A081767Rough

/-- Substitute the near-residue cutoff E/T. The free constant C allows
the product of the dyadic widths to be comparable to the cofactor size. -/
theorem substitute_cutoff {R T K E C : ℝ} (hE : 1 ≤ E)
    (hR : E^2 ≤ R) (hT : E^2 ≤ T) (hK : E^2 ≤ K)
    (hupper : E^2*K ≤ C*(R*T)) :
    (2*R/K+1)*(4*(E/T)*K+1)*T + R/(E/T) ≤ (12+4*C)*(R*T)/E := by
  have ep : 0 < E := by linarith
  have e2 : E ≤ E^2 := by nlinarith [sq_nonneg (E-1)]
  have rp : 0 < R := ep.trans_le (e2.trans hR)
  have tp : 0 < T := ep.trans_le (e2.trans hT)
  have kp : 0 < K := ep.trans_le (e2.trans hK)
  have bt : E/T ≤ 1/E := (div_le_div_iff₀ tp ep).mpr (by nlinarith)
  have bk : 1/K ≤ 1/E := one_div_le_one_div_of_le ep (e2.trans hK)
  have br : 1/R ≤ 1/E := one_div_le_one_div_of_le ep (e2.trans hR)
  have bc : E*K/(R*T) ≤ C/E := (div_le_div_iff₀ (mul_pos rp tp) ep).mpr (by nlinarith)
  calc
    _ = (R*T)*(8*(E/T)+2*(1/K)+4*(E*K/(R*T))+1/R+1/E) := by
      field_simp
      ring
    _ ≤ (R*T)*(8*(1/E)+2*(1/E)+4*(C/E)+1/E+1/E) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg rp.le tp.le)
    _ = _ := by ring

/-- Power saving for a single masked cofactor block, with arbitrary row
endpoints and width. With E=X^ε the relative error is O(X^(-ε)). -/
theorem cofactor_block (α : ℝ) (q : ℚ) (happrox : |α - q| ≤ 1/(q.den : ℝ)^2)
    (a R : ℕ) (mask : Finset ℕ) (hmask : mask ⊆ Finset.Ico a (a+R))
    (lo hi : ℕ → ℕ) (ordered : ∀ r ∈ mask, lo r ≤ hi r)
    {T E C : ℝ} (hE : 1 ≤ E) (hR : E^2 ≤ R) (hT : E^2 ≤ T)
    (hK : E^2 ≤ q.den) (hupper : E^2*q.den ≤ C*(R*T))
    (length : ∀ r ∈ mask, (↑(hi r-lo r) : ℝ) ≤ T) :
    ‖∑ r ∈ mask, ∑ t ∈ Finset.Ico (lo r) (hi r),
      A081767Cofactor.phase ((t : ℝ)*((r : ℝ)*α))‖ ≤ (12+4*C)*(R*T)/E := by
  have e : 0 < E := by linarith
  have tp : 0 < T := (sq_pos_of_pos e).trans_le hT
  exact (A081767Cofactor.masked_bilinear_sum α q happrox a R mask hmask lo hi ordered
    tp.le (div_pos e tp) length).trans (substitute_cutoff hE hR hT hK hupper)

/-- At the cofactor scale M, four lower bounds with exponent η imply an
explicit η/2 saving. U,V are the two comparison constants for R*T and M. -/
theorem cofactor_block_from_scales (α : ℝ) (q : ℚ) (happrox : |α - q| ≤ 1/(q.den : ℝ)^2)
    (a R : ℕ) (mask : Finset ℕ) (hmask : mask ⊆ Finset.Ico a (a+R))
    (lo hi : ℕ → ℕ) (ordered : ∀ r ∈ mask, lo r ≤ hi r)
    {T M U V X η : ℝ} (hX : 1 ≤ X) (hη : 0 ≤ η) (hU : 0 ≤ U)
    (hR : X^η ≤ R) (hT : X^η ≤ T) (hK : X^η ≤ q.den) (hMK : X^η ≤ M/q.den)
    (hupper : M ≤ U*(R*T)) (hlower : R*T ≤ V*M)
    (length : ∀ r ∈ mask, (↑(hi r-lo r) : ℝ) ≤ T) :
    ‖∑ r ∈ mask, ∑ t ∈ Finset.Ico (lo r) (hi r),
      A081767Cofactor.phase ((t : ℝ)*((r : ℝ)*α))‖ ≤ (12+4*U)*V*M/X^(η/2) := by
  have hx : 0 < X := by linarith
  have hpow : (X^(η/2))^2 = X^η := by
    rw [sq, ← Real.rpow_add hx]
    congr 1
    ring
  have he := Real.one_le_rpow hX (by linarith : 0 ≤ η/2)
  have hk : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have h := cofactor_block α q happrox a R mask hmask lo hi ordered
    (E := X^(η/2)) he (hpow ▸ hR) (hpow ▸ hT) (hpow ▸ hK)
    (hpow ▸ ((le_div_iff₀ hk).mp hMK).trans hupper) length
  exact h.trans (by
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
    calc
      _ ≤ (12+4*U)*(V*M) := mul_le_mul_of_nonneg_left hlower (by linarith)
      _ = _ := by ring)

/-- The same estimate with Dirichlet separation as its only frequency input.
The inequalities X^η ≤ L and X^η N ≤ M enforce both denominator margins. -/
theorem separated_cofactor_block (α : ℝ) (L N : ℕ) (hN : 0 < N)
    (sep : ∀ k : ℕ, 0 < k → k ≤ L → ∀ b : ℤ,
      1/((N : ℝ)+1) < |(k : ℝ)*α - (b : ℝ)|)
    (a R : ℕ) (mask : Finset ℕ) (hmask : mask ⊆ Finset.Ico a (a+R))
    (lo hi : ℕ → ℕ) (ordered : ∀ r ∈ mask, lo r ≤ hi r)
    {T M U V X η : ℝ} (hX : 1 ≤ X) (hη : 0 ≤ η) (hU : 0 ≤ U)
    (hR : X^η ≤ R) (hT : X^η ≤ T) (hL : X^η ≤ L) (hMN : X^η*N ≤ M)
    (hupper : M ≤ U*(R*T)) (hlower : R*T ≤ V*M)
    (length : ∀ r ∈ mask, (↑(hi r-lo r) : ℝ) ≤ T) :
    ‖∑ r ∈ mask, ∑ t ∈ Finset.Ico (lo r) (hi r),
      A081767Cofactor.phase ((t : ℝ)*((r : ℝ)*α))‖ ≤ (12+4*U)*V*M/X^(η/2) := by
  obtain ⟨q, hqL, hqN, happrox⟩ := A081767Bilinear.separated_denominator α L N hN sep
  have hk : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hK : X^η ≤ q.den := hL.trans (by exact_mod_cast hqL.le)
  have hqN' : (q.den : ℝ) ≤ N := by exact_mod_cast hqN
  have hMK : X^η ≤ M/q.den := (le_div_iff₀ hk).mpr
    ((mul_le_mul_of_nonneg_left hqN' (Real.rpow_nonneg (by linarith : 0 ≤ X) _)).trans hMN)
  exact cofactor_block_from_scales α q happrox a R mask hmask lo hi ordered
    hX hη hU hR hT hK hMK hupper hlower length

private theorem log_blocks_bound {κ : Type*} {X M ε A B : ℝ} (s : Finset κ) (z : κ → ℂ)
    (hx : 0 < X) (hm : 0 < M) (ha : 0 ≤ A) (hc : (s.card : ℝ) ≤ B*Real.log X)
    (hb : ∀ k ∈ s, ‖z k‖ ≤ A*M/X^ε) :
    ‖∑ k ∈ s, z k‖/M ≤ (A*B)*(Real.log X/X^ε) := by
  have hp : 0 < X^ε := Real.rpow_pos_of_pos hx _
  apply (div_le_iff₀ hm).mpr
  calc
    _ ≤ ∑ k ∈ s, ‖z k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ s, (A*M/X^ε) := Finset.sum_le_sum hb
    _ = (s.card : ℝ)*(A*M/X^ε) := by simp
    _ ≤ (B*Real.log X)*(A*M/X^ε) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- Summing logarithmically many uniform O(M/X^ε) estimates preserves
an explicit positive exponent: eventually the sum is ≤ A B M/X^(ε/2). -/
theorem log_blocks_eventually_power {ι κ : Type*} {l : Filter ι}
    (X M : ι → ℝ) (hX : Tendsto X l atTop) (s : ι → Finset κ)
    (z : ι → κ → ℂ) {ε A B : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : ∀ᶠ i in l, 0 < M i)
    (hcount : ∀ᶠ i in l, ((s i).card : ℝ) ≤ B*Real.log (X i))
    (hblock : ∀ᶠ i in l, ∀ k ∈ s i, ‖z i k‖ ≤ A*M i/(X i)^ε) :
    ∀ᶠ i in l, ‖∑ k ∈ s i, z i k‖ / M i ≤ (A*B)/(X i)^(ε/2) := by
  have hh : 0 < ε/2 := by linarith
  have hl := ((isLittleO_log_rpow_atTop hh).tendsto_div_nhds_zero).comp hX
  have hsmall := hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hM, hcount, hblock, hX.eventually_gt_atTop 0, hsmall] with i hm hc hb hx hs
  have hp : 0 < (X i)^(ε/2) := Real.rpow_pos_of_pos hx _
  change Real.log (X i)/(X i)^(ε/2) < 1 at hs
  have small := ((div_lt_one hp).mp hs).le
  have hpow : (X i)^ε = (X i)^(ε/2)*(X i)^(ε/2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ (A*B)*(Real.log (X i)/(X i)^ε) := log_blocks_bound (s i) (z i) hx hm hA hc hb
    _ ≤ (A*B)*((X i)^(ε/2)/(X i)^ε) := by gcongr
    _ = _ := by rw [hpow]; field_simp

/-- The logarithmically many dyadic blocks still give a vanishing
normalized error. The natural size M may vary independently of X. -/
theorem log_blocks_tendsto_zero {ι κ : Type*} {l : Filter ι}
    (X M : ι → ℝ) (hX : Tendsto X l atTop) (s : ι → Finset κ)
    (z : ι → κ → ℂ) {ε A B : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (hM : ∀ᶠ i in l, 0 < M i)
    (hcount : ∀ᶠ i in l, ((s i).card : ℝ) ≤ B*Real.log (X i))
    (hblock : ∀ᶠ i in l, ∀ k ∈ s i, ‖z i k‖ ≤ A*M i/(X i)^ε) :
    Tendsto (fun i => ‖∑ k ∈ s i, z i k‖ / M i) l (𝓝 0) := by
  have hl := ((isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero).comp hX
  have hl' : Tendsto (fun i => (A*B)*(Real.log (X i)/(X i)^ε)) l (𝓝 0) := by
    simpa using hl.const_mul (A*B)
  refine squeeze_zero' ?_ ?_ hl'
  · filter_upwards [hM] with i hm
    exact div_nonneg (norm_nonneg _) hm.le
  · filter_upwards [hM, hcount, hblock, hX.eventually_gt_atTop 0] with i hm hc hb hx
    exact log_blocks_bound (s i) (z i) hx hm hA hc hb

end A081767Rough
end

-- PairBlock
section
open Finset
open A081767Nonresonance

namespace A081767PairBlock

noncomputable section

theorem separated_off {s : Finset ℕ} {f : ℕ → ℝ} {i k L : ℕ} {δ : ℝ}
    (hi : i ∈ s) (hg : i ∉ resonant s f L δ) (hk : 0 < k) (hl : k ≤ L) (a : ℤ) :
    δ < |(k:ℝ)*f i - (a:ℝ)| := by
  have h : δ < |(k:ℝ)*f i - round ((k:ℝ)*f i)| := by
    by_contra! hh
    exact hg (mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk, hl⟩, mem_filter.mpr ⟨hi, hh⟩⟩)
  exact h.trans_le (round_le _ _)

/-- Bound a sum over an arbitrary subset, including a prime mask, by
separating the exceptional and ordinary rows. -/
theorem rows_with_exceptions (s mask bad : Finset ℕ) (hm : mask ⊆ s)
    (row : ℕ → ℂ) {T G : ℝ} (hT : 0 ≤ T) (hG : 0 ≤ G)
    (trivial : ∀ i ∈ mask, ‖row i‖ ≤ T)
    (ordinary : ∀ i ∈ mask, i ∉ bad → ‖row i‖ ≤ G) :
    ‖∑ i ∈ mask, row i‖ ≤ bad.card*T + s.card*G := by
  calc
    _ ≤ ∑ i ∈ mask, ‖row i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ mask, ((if i ∈ bad then (1:ℝ) else 0)*T+G) := by
      apply sum_le_sum
      intro i hi
      by_cases hb : i ∈ bad
      · simpa only [if_pos hb, one_mul] using (trivial i hi).trans (le_add_of_nonneg_right hG)
      · simpa only [if_neg hb, zero_mul, zero_add] using ordinary i hi hb
    _ = ((mask.filter (· ∈ bad)).card:ℝ)*T+mask.card*G := by
      simp only [sum_add_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hb : mask.filter (· ∈ bad) ⊆ bad := fun i hi => (mem_filter.mp hi).2
      gcongr

/-- Kernel-checked exceptional-row estimate for the larger prime of a pair.
The good-row hypothesis is expressed in precisely the low-frequency
separation needed by Dirichlet approximation and the bilinear cofactor sum. -/
theorem dyadic_partner_sum (P L : ℕ) (B δ E : ℝ) (g : ℕ → ℝ)
    (hP : 0 < P) (hB : B ≠ 0) (hE : 1 ≤ E) (hL : (L:ℝ) ≤ E)
    (hd : 0 ≤ δ) (hδ : δ ≤ 1/E^5) (hcoef : |B| ≤ 1/E^5)
    (hsize : E^5 ≤ (P:ℝ)) (hmain : 1 ≤ (P:ℝ) * |B|)
    (gdiff : ∀ i ∈ Icc P (2*P), ∀ j ∈ Icc P (2*P),
      |g i-g j| ≤ (|B|/2) * |(i:ℝ)-j|)
    (mask : Finset ℕ) (hm : mask ⊆ Icc P (2*P)) (row : ℕ → ℂ) {T G : ℝ}
    (hT : 0 ≤ T) (hG : 0 ≤ G) (trivial : ∀ i ∈ mask, ‖row i‖ ≤ T)
    (ordinary : ∀ i ∈ mask,
      (∀ k : ℕ, 0 < k → k ≤ L → ∀ a : ℤ, δ < |(k:ℝ)*(B*i+g i) - a|) → ‖row i‖ ≤ G) :
    ‖∑ i ∈ mask, row i‖ ≤ (30/E^3) * P*T + ((P:ℝ)+1)*G := by
  let bad := resonant (Icc P (2*P)) (fun i => B*i+g i) L δ
  have hb : (bad.card:ℝ) ≤ (30/E^3)*P :=
    (div_le_iff₀ (Nat.cast_pos.mpr hP)).mp (A081767PairPhase.exceptional_fraction P L B δ E g
      hP hB hE hL hd hδ hcoef hsize hmain gdiff)
  have ho (i) (hi : i ∈ mask) (hg : i ∉ bad) : ‖row i‖ ≤ G :=
    ordinary i hi (fun _ hk hl a => separated_off (hm hi) hg hk hl a)
  have hc : (Icc P (2*P)).card = P+1 := by rw [Nat.card_Icc]; omega
  have hsum := rows_with_exceptions _ _ bad hm row hT hG trivial ho
  rw [hc, Nat.cast_add, Nat.cast_one] at hsum
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hb hT) le_rfl)

/-- The ordinary unrestricted cofactor sum on any integer interval. -/
theorem geometric_cofactor (x δ : ℝ) (hd : 0 < δ)
    (hsep : δ < |x - (round x : ℝ)|) (a b : ℕ) (hab : a ≤ b) :
    ‖∑ m ∈ Ico a b, A081767Cofactor.phase ((m:ℝ)*x)‖ ≤ 1/δ := by
  have hch := A081767Cofactor.distance_le_chord x
  have hp : 0 < ‖A081767Cofactor.phase x-1‖ := by linarith
  have hne : A081767Cofactor.phase x ≠ 1 := by intro h; simp [h] at hp
  simp only [A081767Cofactor.phase_nat_mul]
  apply (A081767Bilinear.row_oscillation _ (A081767Cofactor.norm_phase x) hne hab).trans
  apply (div_le_div_iff₀ hp hd).mpr
  linarith

end
end A081767PairBlock
end

-- RoughCharacters
section
open Finset Filter A081767RoughMass A081767PrimeBoxes
open scoped Topology

namespace A081767RoughCharacters

noncomputable section

abbrev Tuple := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

def row (X h r : ℕ) (α : ℝ) : ℂ := ∑ t ∈ Ioc (X/(h*r)) ((2*X)/(h*r)),
  A081767Cofactor.phase ((t:ℝ)*((r:ℝ)*α))

def fullSum (X h p : ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ rows p (2*(X:ℝ)/h), row X h r α

def keepRows (X h p : ℕ) (W : ℝ) :=
  (rows p (2*(X:ℝ)/h)).filter (fun r => W ≤ (((2*X)/(h*r) : ℕ) : ℝ))

def retained (X h p : ℕ) (W α : ℝ) : ℂ := ∑ r ∈ keepRows X h p W, row X h r α

def carryCoord (S J : Finset ℕ) (z : Tuple) : (↥S ⊕ ↥J) → ℝ
  | Sum.inl i => ((z.2.2.2:ℝ)*z.2.2.1) * z.2.1 * (z.1:ℝ)⁻¹^(i:ℕ)
  | Sum.inr i => ((z.2.2.2:ℝ)*z.2.2.1) * z.1 * (z.2.1:ℝ)⁻¹^(i:ℕ)

theorem carryCoord_left_eq_div (S J : Finset ℕ) (p q r t : ℕ) (hp : 0 < p) (j : ↥S) :
    carryCoord S J ⟨p,q,r,t⟩ (.inl j) = (↑(p*q*r*t) : ℝ)/(p:ℝ)^((j:ℕ)+1) := by
  have h : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [carryCoord, Nat.cast_mul, pow_succ, inv_pow]
  field_simp

theorem carryCoord_right_eq_div (S J : Finset ℕ) (p q r t : ℕ) (hq : 0 < q) (j : ↥J) :
    carryCoord S J ⟨p,q,r,t⟩ (.inr j) = (↑(p*q*r*t) : ℝ)/(q:ℝ)^((j:ℕ)+1) := by
  have h : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [carryCoord, Nat.cast_mul, pow_succ, inv_pow]
  field_simp

def leftMode (S J : Finset ℕ) (v : (↥S ⊕ ↥J) → ℤ) (j : ℕ) : ℝ :=
  if h : j ∈ S then (v (.inl ⟨j,h⟩) : ℝ) else 0

def rightMode (S J : Finset ℕ) (v : (↥S ⊕ ↥J) → ℤ) (j : ℕ) : ℝ :=
  if h : j ∈ J then (v (.inr ⟨j,h⟩) : ℝ) else 0

theorem split_phase (S J : Finset ℕ) (v : (↥S ⊕ ↥J) → ℤ) (p q r t : ℕ) :
    (∑ j, (v j:ℝ)*carryCoord S J ⟨p,q,r,t⟩ j) =
    (t:ℝ)*(r*A081767PairPhase.phase S J (leftMode S J v) (rightMode S J v) p q) := by
  rw [Fintype.sum_sum_type]
  unfold A081767PairPhase.phase A081767Nonresonance.inversePart
  rw [← sum_attach S, ← sum_attach J]
  simp only [carryCoord, leftMode, rightMode, mul_add,
    mul_sum, ← Finset.univ_eq_attach]
  rw [add_comm]
  apply congrArg₂ (·+·) <;> apply sum_congr rfl <;> intro j _ <;> rw [dif_pos j.property] <;> ring

/-- Fourier sum on the four actual integer coordinates, as the nested
sum over the two prime bands of the concrete cofactor phase. -/
theorem rough_fourier_eq (S J : Finset ℕ) (v : (↥S ⊕ ↥J) → ℤ)
    (a b c d : ℝ) (X : ℕ) :
    (∑ z ∈ roughBox a b c d X, A081767Cofactor.phase (∑ j, (v j:ℝ)*carryCoord S J z j)) =
      ∑ p ∈ band a b X, ∑ q ∈ band c d X, fullSum X (p*q) p
        (A081767PairPhase.phase S J (leftMode S J v) (rightMode S J v) p q) := by
  simp only [roughBox, roughSample, sum_sigma, fullSum, row, split_phase]

private theorem upper_real (X h r : ℕ) :
    (((2*X)/(h*r) : ℕ) : ℝ) ≤ (2*((X:ℝ)/h))/r := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  have hf := Nat.floor_le (show 0 ≤ ((2*X : ℕ):ℝ)/((h*r : ℕ):ℝ) by positivity)
  exact hf.trans_eq (by push_cast; ring)

private theorem row_norm (X h r : ℕ) (α : ℝ) :
    ‖row X h r α‖ ≤ (2*((X:ℝ)/h))/r := by
  refine (norm_sum_le _ _).trans ?_
  simp only [A081767Cofactor.norm_phase, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (upper_real X h r)

private theorem prime_row_le {X h p r : ℕ} (hh : 0 < h)
    (hr : r ∈ rows p (2*(X:ℝ)/h)) : r ≤ 2*X := by
  have hl := Nat.le_of_mem_primesLE (mem_filter.mp hr).1
  have h' : (r:ℝ) ≤ 2*(X:ℝ)/h := (Nat.le_floor_iff (by positivity)).mp hl
  exact_mod_cast h'.trans (div_le_self (by positivity) (by exact_mod_cast hh))

/-- Uniform bad-row bound, requiring only h>0 and X>0. -/
private theorem rows_trivial (X h p : ℕ) (hh : 0 < h) (α : ℝ) (R : Finset ℕ)
    (hR : R ⊆ rows p (2*(X:ℝ)/h)) :
    ‖∑ r ∈ R, row X h r α‖ ≤ 2*((X:ℝ)/h)*(1+Real.log (2*(X:ℝ))) := by
  have hs : R ⊆ Icc 1 (2*X) := by
    intro r hr
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp (hR hr)).1).one_le, prime_row_le hh (hR hr)⟩
  have harm := harmonic_le_one_add_log (2*X)
  rw [harmonic_eq_sum_Icc] at harm
  push_cast at harm
  calc
    _ ≤ ∑ r ∈ R, ‖row X h r α‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ R, 2*((X:ℝ)/h)*(r:ℝ)⁻¹ := sum_le_sum fun _ _ => row_norm .. 
    _ = 2*((X:ℝ)/h)*∑ r ∈ R, (r:ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ 2*((X:ℝ)/h)*∑ r ∈ Icc 1 (2*X), (r:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left harm (by positivity)

theorem full_trivial (X h p : ℕ) (hh : 0 < h) (α : ℝ) :
    ‖fullSum X h p α‖ ≤ 2*((X:ℝ)/h)*(1+Real.log (2*(X:ℝ))) :=
  rows_trivial X h p hh α _ Subset.rfl

theorem retained_trivial (X h p : ℕ) (hh : 0 < h) (W α : ℝ) :
    ‖retained X h p W α‖ ≤ 2*((X:ℝ)/h)*(1+Real.log (2*(X:ℝ))) :=
  rows_trivial X h p hh α _ (filter_subset _ _)

private def discarded (X h p : ℕ) (W : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  ((rows p (2*(X:ℝ)/h)).filter fun r => ¬W ≤ (((2*X)/(h*r):ℕ):ℝ)).sigma
    fun r => Ioc (X/(h*r)) ((2*X)/(h*r))

theorem truncation (X h p : ℕ) (hh : 0 < h) {W : ℝ} (hW : 0 ≤ W) (α : ℝ) :
    ‖fullSum X h p α - retained X h p W α‖ ≤ shortCount X h p W := by
  let D := discarded X h p W
  have hd : fullSum X h p α - retained X h p W α =
      ∑ s ∈ D, A081767Cofactor.phase ((s.2:ℝ)*((s.1:ℝ)*α)) := by
    have hs := sum_filter_add_sum_filter_not (rows p (2*(X:ℝ)/h))
      (fun r => W ≤ (((2*X)/(h*r):ℕ):ℝ)) (fun r => row X h r α)
    rw [sub_eq_iff_eq_add, add_comm]
    simpa only [retained, keepRows, fullSum, D, discarded, sum_sigma, row] using hs.symm
  have hcard : D.card ≤ (shortSample X h p W).card := by
    apply card_le_card_of_injOn (fun s : Σ _ : ℕ, ℕ => (⟨s.2,s.1⟩ : Σ _ : ℕ, ℕ))
    · intro s hs
      obtain ⟨⟨hr,hw⟩, ht⟩ := (show s.1 ∈ (rows p (2*(X:ℝ)/h)).filter
         (fun r => ¬W ≤ (((2*X)/(h*r):ℕ):ℝ)) ∧ s.2 ∈ Ioc (X/(h*s.1)) ((2*X)/(h*s.1)) from
         mem_sigma.mp hs) |>.imp_left mem_filter.mp
      apply (mem_shortSample hh hW).mpr
      exact ⟨(Nat.cast_le.mpr (mem_Ioc.mp ht).2).trans (lt_of_not_ge hw).le, mem_sigma.mpr ⟨hr, ht⟩⟩
    · intro s _ t _ he
      cases s; cases t; simpa [and_comm] using he
  rw [hd, ← card_shortSample]
  exact (norm_sum_le _ _).trans (by simpa only [A081767Cofactor.norm_phase, sum_const,
    nsmul_eq_mul, mul_one] using Nat.cast_le.mpr hcard)

def dyadicRows (X h p : ℕ) (W : ℝ) (j : ℕ) :=
  (keepRows X h p W).filter fun r => Nat.log 2 r = j

private theorem dyadic_mem {X h p r j : ℕ} {W : ℝ} (hr : r ∈ dyadicRows X h p W j) :
    2^j ≤ r ∧ r < 2^j + 2^j := by
  obtain ⟨hk, hj⟩ := mem_filter.mp hr
  have hprime := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hk).1).1
  subst j
  exact ⟨Nat.pow_log_le_self 2 hprime.ne_zero, by
    simpa [pow_succ, mul_two] using Nat.lt_pow_succ_log_self (b := 2) (by decide) r⟩

/-- A retained dyadic block of the genuine r,t sample. The row length bound
is T=2X/(hR). Nonemptiness alone gives T≥W and 2R>p. -/
theorem dyadic_good (X h p j L N : ℕ) (α W η : ℝ)
    (hx : 1 ≤ (X:ℝ)) (hη : 0 ≤ η) (hp : 2*(X:ℝ)^η ≤ p)
    (hW : (X:ℝ)^η ≤ W) (hL : (X:ℝ)^η ≤ L) (hN : 0 < N)
    (hMN : (X:ℝ)^η*N ≤ (X:ℝ)/h)
    (sep : ∀ k : ℕ, 0 < k → k ≤ L → ∀ z : ℤ,
      1/((N:ℝ)+1) < |(k:ℝ)*α - z|) :
    ‖∑ r ∈ dyadicRows X h p W j, row X h r α‖ ≤ 32*((X:ℝ)/h)/(X:ℝ)^(η/2) := by
  let M := (X:ℝ)/h
  let R := 2^j
  let T := 2*M/(R:ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  have hRn : 0 < R := by unfold R; positivity
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hRn
  by_cases hn : (dyadicRows X h p W j).Nonempty
  · obtain ⟨r,hr⟩ := hn
    have hbin := dyadic_mem hr
    have hright : 2*(X:ℝ)^η < (R:ℝ)+R := hp.trans_lt
      ((Nat.cast_lt.mpr (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).2).trans
        (by exact_mod_cast hbin.2))
    have hRT : (R:ℝ)*T = 2*M := by unfold T; field_simp
    have width (u : ℕ) (hu : u ∈ dyadicRows X h p W j) : (((2*X)/(h*u):ℕ):ℝ) ≤ T := by
      apply (upper_real X h u).trans
      exact div_le_div_of_nonneg_left (by positivity) hR' (by exact_mod_cast (dyadic_mem hu).1)
    have ht : (X:ℝ)^η ≤ T :=
      hW.trans ((mem_filter.mp (mem_filter.mp hr).1).2.trans (width r hr))
    have hsum := A081767Rough.separated_cofactor_block α L N hN sep R R
      (dyadicRows X h p W j) (fun u hu => mem_Ico.mpr (dyadic_mem hu))
      (fun u => X/(h*u)+1) (fun u => (2*X)/(h*u)+1)
      (fun u _ => Nat.succ_le_succ (Nat.div_le_div_right (by omega)))
      (T := T) (M := M) (U := 1) (V := 2) (η := η) hx hη (by norm_num)
      (by linarith) ht hL hMN (by rw [one_mul, hRT]; linarith) hRT.le
      (fun u hu => (Nat.cast_le.mpr (show (2*X)/(h*u)+1-(X/(h*u)+1) ≤ (2*X)/(h*u) by
        simp only [Nat.add_sub_add_right]; exact Nat.sub_le _ _)).trans
        (width u hu))
    simpa only [Ico_add_one_add_one_eq_Ioc, row, M, show (12+4*(1:ℝ))*2=32 by norm_num] using hsum
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, norm_zero]
    positivity

theorem retained_eq_dyadic (X h p : ℕ) (hh : 0 < h) (W α : ℝ) :
    retained X h p W α = ∑ j ∈ range (Nat.log 2 (2*X)+1),
      ∑ r ∈ dyadicRows X h p W j, row X h r α := by
  symm
  apply sum_fiberwise_of_maps_to
  intro r hr
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (prime_row_le hh (mem_filter.mp hr).1)))

private theorem bin_count {X : ℕ} (hx : 2 ≤ X) :
    ((range (Nat.log 2 (2*X)+1)).card : ℝ) ≤ (3/Real.log 2)*Real.log X := by
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hx : (2:ℝ) ≤ X)
  have hpow : (2:ℝ)^(Nat.log 2 (2*X)) ≤ 2*X := by
    exact_mod_cast Nat.pow_log_le_self 2 (show 2*X ≠ 0 by omega)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) hX.ne'] at h
  simp only [card_range, Nat.cast_add, Nat.cast_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  nlinarith

/-- Uniform finite cutoff on the retained arithmetic sample. -/
theorem retained_good (X h p L N : ℕ) (hh : 0 < h) (α W η : ℝ)
    (hx : 2 ≤ X) (hη : 0 ≤ η) (hp : 2*(X:ℝ)^η ≤ p)
    (hW : (X:ℝ)^η ≤ W) (hL : (X:ℝ)^η ≤ L) (hN : 0 < N)
    (hMN : (X:ℝ)^η*N ≤ (X:ℝ)/h)
    (sep : ∀ k : ℕ, 0 < k → k ≤ L → ∀ z : ℤ,
      1/((N:ℝ)+1) < |(k:ℝ)*α - z|) :
    ‖retained X h p W α‖ ≤ (96/Real.log 2) * ((X:ℝ)/h) * Real.log X/(X:ℝ)^(η/2) := by
  let s := range (Nat.log 2 (2*X)+1)
  rw [retained_eq_dyadic X h p hh]
  calc
    _ ≤ ∑ j ∈ s, ‖∑ r ∈ dyadicRows X h p W j, row X h r α‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ s, 32*((X:ℝ)/h)/(X:ℝ)^(η/2) := sum_le_sum fun j _ =>
      dyadic_good X h p j L N α W η (by exact_mod_cast (show 1 ≤ X by omega)) hη hp hW hL hN hMN sep
    _ = (s.card:ℝ)*(32*((X:ℝ)/h)/(X:ℝ)^(η/2)) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (bin_count hx) (by positivity)).trans_eq (by ring)

/-- Combine the actual cofactor rows with the exceptional-partner estimate
in one p-block. The final weight X/q is independent of the dyadic P. -/
theorem partner_block (X q P L N : ℕ) (B δ E W η : ℝ) (g : ℕ → ℝ)
    (hx : 2 ≤ X) (hq : 0 < q) (hP : 0 < P) (hN : 0 < N) (hη : 0 ≤ η)
    (hp : 2*(X:ℝ)^η ≤ P) (hW : (X:ℝ)^η ≤ W) (hl : (X:ℝ)^η ≤ L)
    (hmx : (X:ℝ)^η*N ≤ (X:ℝ)/(2*P*q)) (hdmin : 1/((N:ℝ)+1) ≤ δ)
    (hB : B ≠ 0) (hE : 1 ≤ E) (hL : (L:ℝ) ≤ E) (hδ : δ ≤ 1/E^5)
    (hcoef : |B| ≤ 1/E^5) (hsize : E^5 ≤ (P:ℝ)) (hmain : 1 ≤ (P:ℝ)*|B|)
    (gdiff : ∀ i ∈ Icc P (2*P), ∀ j ∈ Icc P (2*P),
      |g i-g j| ≤ (|B|/2)*|(i:ℝ)-j|) (mask : Finset ℕ) (hm : mask ⊆ Icc P (2*P)) :
    ‖∑ p ∈ mask, retained X (p*q) p W (B*p+g p)‖ ≤ ((X:ℝ)/q)*
      ((60/E^3)*(1+Real.log (2*(X:ℝ))) +
       (192/Real.log 2)*Real.log X/(X:ℝ)^(η/2)) := by
  let M := (X:ℝ)/((P:ℝ)*q)
  have hP' : (0:ℝ) < P := Nat.cast_pos.mpr hP
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hlog : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by linarith)
  have hlog' := Real.log_nonneg (by linarith : 1 ≤ (X:ℝ))
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hM : 0 ≤ M := by unfold M; positivity
  have hPM : (P:ℝ)*M = (X:ℝ)/q := by unfold M; field_simp
  have bounds (p : ℕ) (hi : p ∈ mask) :
      0 < p ∧ (X:ℝ)/(2*P*q) ≤ (X:ℝ)/((p:ℝ)*q) ∧ (X:ℝ)/((p:ℝ)*q) ≤ M := by
    obtain ⟨hu,hv⟩ := mem_Icc.mp (hm hi)
    have pp := hP.trans_le hu
    refine ⟨pp, div_le_div_of_nonneg_left (by positivity) (by positivity) ?_,
      div_le_div_of_nonneg_left (by positivity) (mul_pos hP' hq') ?_⟩
    · exact_mod_cast Nat.mul_le_mul_right q hv
    · exact_mod_cast Nat.mul_le_mul_right q hu
  let T := 2*M*(1+Real.log (2*(X:ℝ)))
  let G := (96/Real.log 2)*M*Real.log X/(X:ℝ)^(η/2)
  have hT : 0 ≤ T := by unfold T; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have H := A081767PairBlock.dyadic_partner_sum P L B δ E g hP hB hE hL
    ((by positivity : 0 ≤ 1/((N:ℝ)+1)).trans hdmin) hδ hcoef hsize hmain gdiff
    mask hm (fun p => retained X (p*q) p W (B*p+g p)) hT hG
    (fun p hi => by
      obtain ⟨pp,_,hhi⟩ := bounds p hi
      have hh := retained_trivial X (p*q) p (Nat.mul_pos pp hq) W (B*p+g p)
      rw [Nat.cast_mul] at hh
      exact hh.trans (by unfold T; gcongr))
    (fun p hi sep => by
      obtain ⟨pp,hlo,hhi⟩ := bounds p hi
      have H := retained_good X (p*q) p L N (Nat.mul_pos pp hq) (B*p+g p) W η hx hη
        (hp.trans (Nat.cast_le.mpr (mem_Icc.mp (hm hi)).1)) hW hl hN
        (by rw [Nat.cast_mul]; exact hmx.trans hlo)
        (fun k hk hk' z => hdmin.trans_lt (sep k hk hk' z))
      rw [Nat.cast_mul] at H
      exact H.trans (by unfold G; gcongr))
  apply H.trans
  calc
    _ ≤ (30/E^3)*P*T + (2*P)*G := by gcongr; exact_mod_cast (show P+1 ≤ 2*P by omega)
    _ = _ := by dsimp [T,G]; rw [← hPM]; ring

/-- The other generic phase regime: every p in the block is already
separated. No slope or exceptional-set estimate is needed. -/
theorem partner_block_all_separated (X q P L N : ℕ) (W η : ℝ) (α : ℕ → ℝ)
    (hx : 2 ≤ X) (hq : 0 < q) (hP : 0 < P) (hN : 0 < N) (hη : 0 ≤ η)
    (hp : 2*(X:ℝ)^η ≤ P) (hW : (X:ℝ)^η ≤ W) (hl : (X:ℝ)^η ≤ L)
    (hmx : (X:ℝ)^η*N ≤ (X:ℝ)/(2*P*q))
    (mask : Finset ℕ) (hm : mask ⊆ Icc P (2*P))
    (sep : ∀ p ∈ mask, ∀ k : ℕ, 0 < k → k ≤ L → ∀ z : ℤ,
      1/((N:ℝ)+1) < |(k:ℝ)*α p-z|) :
    ‖∑ p ∈ mask, retained X (p*q) p W (α p)‖ ≤ ((X:ℝ)/q)*
      ((192/Real.log 2)*Real.log X/(X:ℝ)^(η/2)) := by
  let M := (X:ℝ)/((P:ℝ)*q)
  let G := (96/Real.log 2)*M*Real.log X/(X:ℝ)^(η/2)
  have hP' : (0:ℝ) < P := Nat.cast_pos.mpr hP
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega) : 1 ≤ (X:ℝ))
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hM : 0 ≤ M := by unfold M; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hPM : (P:ℝ)*M = (X:ℝ)/q := by unfold M; field_simp
  have hc : mask.card ≤ 2*P := by
    have hh := card_le_card hm
    rw [Nat.card_Icc] at hh
    omega
  calc
    _ ≤ ∑ p ∈ mask, ‖retained X (p*q) p W (α p)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ mask, G := by
      apply sum_le_sum
      intro p hi
      obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp (hm hi)
      have pp := hP.trans_le hp₁
      have vlo : (X:ℝ)/(2*P*q) ≤ (X:ℝ)/((p:ℝ)*q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.mul_le_mul_right q hp₂)
      have vhi : (X:ℝ)/((p:ℝ)*q) ≤ M :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hP' hq') (by exact_mod_cast Nat.mul_le_mul_right q hp₁)
      have h := retained_good X (p*q) p L N (Nat.mul_pos pp hq) (α p) W η hx hη
        (hp.trans (Nat.cast_le.mpr hp₁)) hW hl hN (by rw [Nat.cast_mul]; exact hmx.trans vlo) (sep p hi)
      rw [Nat.cast_mul] at h
      exact h.trans (by unfold G; gcongr)
    _ = (mask.card:ℝ)*G := by simp
    _ ≤ (2*P)*G := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hG
    _ = _ := by unfold G; rw [← hPM]; ring

private theorem band_le_self {a b : ℝ} {X p : ℕ} (hX : 1 ≤ X) (hb : b ≤ 1)
    (hp : p ∈ band a b X) : p ≤ X := by
  have h := (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hu := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X) hb
  rw [Real.rpow_one] at hu
  exact Nat.cast_le.mp (h.trans hu)

def pBlock (a b : ℝ) (X j : ℕ) := (band a b X).filter fun p => Nat.log 2 p = j

theorem pBlock_subset (a b : ℝ) (X j : ℕ) : pBlock a b X j ⊆ Icc (2^j) (2*(2^j)) := by
  intro p hp
  obtain ⟨hb, hj⟩ := mem_filter.mp hp
  have hprime := (mem_filter.mp hb).2
  subst j
  exact mem_Icc.mpr ⟨Nat.pow_log_le_self _ hprime.ne_zero, by
    simpa [pow_succ, mul_comm] using (Nat.lt_pow_succ_log_self (b := 2) (by decide) p).le⟩

theorem band_log_bounds {a b : ℝ} {X p : ℕ} (hx : 0 < X) (hp : p ∈ band a b X) :
    a*Real.log X < Real.log p ∧ Real.log p ≤ b*Real.log X := by
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  obtain ⟨hband,hprime⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hband
  have hlo := Real.log_lt_log (Real.rpow_pos_of_pos hX a) ((Nat.floor_lt' hprime.ne_zero).mp hl)
  have hhi := Real.log_le_log (Nat.cast_pos.mpr hprime.pos : (0:ℝ)<p)
    ((Nat.le_floor_iff (Real.rpow_nonneg hX.le b)).mp hu)
  simpa only [Real.log_rpow hX] using And.intro hlo hhi

theorem pBlock_log_bounds {a b : ℝ} {X j : ℕ} (hx : 0 < X)
    (hne : (pBlock a b X j).Nonempty) :
    a*Real.log X-Real.log 2 ≤ Real.log ((2^j:ℕ):ℝ) ∧
    Real.log ((2^j:ℕ):ℝ) ≤ b*Real.log X := by
  obtain ⟨p,hp⟩ := hne
  have hband := band_log_bounds hx (mem_filter.mp hp).1
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp (pBlock_subset a b X j hp)
  have h' := Real.log_le_log (by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.pos : (0:ℝ)<p)
    (by exact_mod_cast hhi : (p:ℝ) ≤ 2*((2^j:ℕ):ℝ))
  rw [Real.log_mul (by norm_num) (by positivity)] at h'
  exact ⟨by linarith [hband.1], (Real.log_le_log (by positivity) (Nat.cast_le.mpr hlo)).trans hband.2⟩

/-- Sum the actual p-bands by dyadic intervals, and then q by a harmonic
bound. A cost (X/q)D per partner block costs O(D(log X)^2) after normalization. -/
theorem rectangle_rows {a b c d D : ℝ} (X : ℕ) (hX : 2 ≤ X)
    (hb : b ≤ 1) (hd : d ≤ 1) (hD : 0 ≤ D) (F : ℕ → ℕ → ℂ)
    (hblocks : ∀ q ∈ band c d X, ∀ j ∈ range (Nat.log 2 (2*X)+1),
      ‖∑ p ∈ pBlock a b X j, F p q‖ ≤ ((X:ℝ)/q)*D) :
    ‖∑ p ∈ band a b X, ∑ q ∈ band c d X, F p q‖/(X:ℝ) ≤
      (3/Real.log 2)*Real.log X*(1+Real.log X)*D := by
  let s := range (Nat.log 2 (2*X)+1)
  have hx : 1 ≤ X := by omega
  have hxr : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have harm := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at harm
  push_cast at harm
  have hQ : band c d X ⊆ Icc 1 X := fun q hq =>
    mem_Icc.mpr ⟨(mem_filter.mp hq).2.one_le, band_le_self hx hd hq⟩
  have hqsum : (∑ q ∈ band c d X, (q:ℝ)⁻¹) ≤ 1+Real.log X :=
    (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)).trans harm
  have f (q : ℕ) (hq : q ∈ band c d X) :
      ‖∑ p ∈ band a b X, F p q‖ ≤ (s.card:ℝ)*(((X:ℝ)/q)*D) := by
    have hm : ∀ p ∈ band a b X, Nat.log 2 p ∈ s := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((band_le_self hx hb hp).trans (by omega))))
    rw [← sum_fiberwise_of_maps_to hm (fun p => F p q)]
    exact (norm_sum_le _ _).trans ((sum_le_sum (hblocks q hq)).trans_eq (by simp [s]))
  apply (div_le_iff₀ hxr).mpr
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ band c d X, ‖∑ p ∈ band a b X, F p q‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ band c d X, (s.card:ℝ)*(((X:ℝ)/q)*D) := sum_le_sum f
    _ = (s.card:ℝ)*((X:ℝ)*D)*(∑ q ∈ band c d X, (q:ℝ)⁻¹) := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ ((3/Real.log 2)*Real.log X)*((X:ℝ)*D)*(1+Real.log X) := by
      gcongr
      exact bin_count hX
    _ = _ := by ring

theorem retained_rectangle {a b c d D W : ℝ} (X : ℕ) (hX : 2 ≤ X)
    (hb : b ≤ 1) (hd : d ≤ 1) (hD : 0 ≤ D) (α : ℕ → ℕ → ℝ)
    (hblocks : ∀ q ∈ band c d X, ∀ j ∈ range (Nat.log 2 (2*X)+1),
      ‖∑ p ∈ pBlock a b X j, retained X (p*q) p W (α p q)‖ ≤ ((X:ℝ)/q)*D) :
    ‖∑ p ∈ band a b X, ∑ q ∈ band c d X, retained X (p*q) p W (α p q)‖/(X:ℝ) ≤
      (3/Real.log 2)*Real.log X*(1+Real.log X)*D :=
  rectangle_rows X hX hb hd hD _ hblocks

def logCost (X : ℕ) := (3/Real.log 2)*Real.log (X:ℝ)*(1+Real.log X)

private theorem logCost_pos {X : ℕ} (hx : 2 ≤ X) : 0 < logCost X := by
  have hlog := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  unfold logCost
  positivity

/-- A fixed failure of cancellation forces an occupied partner block.
The witness ratio q/X includes all dyadic losses in the explicit logCost. -/
theorem exists_large_block {a b c d ε : ℝ} (X : ℕ) (hX : 2 ≤ X)
    (hb : b ≤ 1) (hd : d ≤ 1) (he : 0 < ε) (F : ℕ → ℕ → ℂ)
    (hfail : ε < ‖∑ p ∈ band a b X, ∑ q ∈ band c d X, F p q‖/(X:ℝ)) :
    ∃ q ∈ band c d X, ∃ j ∈ range (Nat.log 2 (2*X)+1), (pBlock a b X j).Nonempty ∧
      ε < logCost X * (((q:ℝ)/X)*‖∑ p ∈ pBlock a b X j, F p q‖) := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hcost := logCost_pos hX
  by_contra! hnone
  have H := rectangle_rows X hX hb hd (div_nonneg he.le hcost.le) F
    (fun q hq j hj => by
      have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hq).2.pos
      by_cases hne : (pBlock a b X j).Nonempty
      · have hh := (le_div_iff₀ hcost).mpr (by simpa only [mul_comm (logCost X)] using hnone q hq j hj hne)
        calc
          _ = ((X:ℝ)/q) * (((q:ℝ)/X) *
            ‖∑ p ∈ pBlock a b X j, F p q‖) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
      · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
        positivity)
  change _ ≤ logCost X * (ε/logCost X) at H
  rw [show logCost X*(ε/logCost X) = ε by field_simp] at H
  exact hfail.not_ge H

theorem exists_large_partner_block {a b c d W ε : ℝ} (X : ℕ) (hX : 2 ≤ X)
    (hb : b ≤ 1) (hd : d ≤ 1) (he : 0 < ε) (α : ℕ → ℕ → ℝ)
    (hfail : ε < ‖∑ p ∈ band a b X, ∑ q ∈ band c d X, retained X (p*q) p W (α p q)‖/(X:ℝ)) :
    ∃ q ∈ band c d X, ∃ j ∈ range (Nat.log 2 (2*X)+1), (pBlock a b X j).Nonempty ∧
      ε < logCost X * (((q:ℝ)/X)*‖∑ p ∈ pBlock a b X j, retained X (p*q) p W (α p q)‖) :=
  exists_large_block X hX hb hd he _ hfail

/-- Sequential version for compact logarithmic chambers. The normalized
partner frequency need only decay along one subsequence of each selection
of occupied blocks; no uniform exponent is assumed. -/
theorem of_partner_subsequences {a b c d : ℝ} (hb : b ≤ 1) (hd : d ≤ 1)
    (F : ℕ → ℕ → ℕ → ℂ)
    (hsub : ∀ X q j : ℕ → ℕ, Tendsto X atTop atTop →
      (∀ n, q n ∈ band c d (X n)) →
      (∀ n, j n ∈ range (Nat.log 2 (2*X n)+1)) →
      (∀ n, (pBlock a b (X n) (j n)).Nonempty) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k =>
        logCost (X (φ k))*(((q (φ k):ℝ)/X (φ k))*‖∑ p ∈ pBlock a b (X (φ k)) (j (φ k)),
          F (X (φ k)) p (q (φ k))‖)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (∑ p ∈ band a b X, ∑ q ∈ band c d X,
      F X p q)/(X:ℂ)) atTop (𝓝 0) := by
  by_contra no
  rw [Metric.tendsto_atTop] at no
  push Not at no
  obtain ⟨ε,he,hbad⟩ := no
  choose X hge hlarge using fun n : ℕ => hbad (max 2 n)
  have hX : Tendsto X atTop atTop := tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hge n)) tendsto_id
  have hw (n : ℕ) := exists_large_block (X n) ((le_max_left _ _).trans (hge n))
    hb hd (show 0 < ε/2 by linarith) (F (X n)) (by
      have H := hlarge n
      rw [dist_zero_right, norm_div, Complex.norm_natCast] at H
      exact (half_lt_self he).trans_le H)
  choose q hq j hj hm hf using hw
  obtain ⟨φ,_,hs⟩ := hsub X q j hX hq hj hm
  obtain ⟨k,hk⟩ := (hs.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/2))).exists
  exact (hf (φ k)).not_ge (le_of_lt hk)

theorem retained_of_partner_subsequences {a b c d : ℝ} (hb : b ≤ 1) (hd : d ≤ 1)
    (W : ℕ → ℝ) (α : ℕ → ℕ → ℝ)
    (hsub : ∀ X q j : ℕ → ℕ, Tendsto X atTop atTop →
      (∀ n, q n ∈ band c d (X n)) →
      (∀ n, j n ∈ range (Nat.log 2 (2*X n)+1)) →
      (∀ n, (pBlock a b (X n) (j n)).Nonempty) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k =>
        logCost (X (φ k))*(((q (φ k):ℝ)/X (φ k))*‖∑ p ∈ pBlock a b (X (φ k)) (j (φ k)),
          retained (X (φ k)) (p*q (φ k)) p (W (X (φ k))) (α p (q (φ k)))‖)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (∑ p ∈ band a b X, ∑ q ∈ band c d X,
      retained X (p*q) p (W X) (α p q))/(X:ℂ)) atTop (𝓝 0) :=
  of_partner_subsequences hb hd _ hsub

/-- Removing complete rows outside the cutoff costs at most the actual
short-cofactor count, after summation over both prime bands. -/
theorem rectangle_truncation (a b c d : ℝ) (X : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (α : ℕ → ℕ → ℝ) :
    ‖(∑ p ∈ band a b X, ∑ q ∈ band c d X, fullSum X (p*q) p (α p q)) -
      ∑ p ∈ band a b X, ∑ q ∈ band c d X, retained X (p*q) p W (α p q)‖ ≤
      ∑ p ∈ band a b X, ∑ q ∈ band c d X, shortCount X (p*q) p W := by
  simp only [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun p hp => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
  exact truncation X (p*q) p (Nat.mul_pos (mem_filter.mp hp).2.pos (mem_filter.mp hq).2.pos) hW _

/-- Send the short-cofactor exponent to zero. Vanishing of each
power-truncated arithmetic sum suffices for the full untruncated sum. -/
theorem full_rectangle_of_retained {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (α : ℕ → ℕ → ℝ)
    (hret : ∀ τ : ℝ, 0 < τ → Tendsto (fun X : ℕ =>
      (∑ p ∈ band a b X, ∑ q ∈ band c d X, retained X (p*q) p ((X:ℝ)^τ) (α p q)) /
      (X:ℂ)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (∑ p ∈ band a b X, ∑ q ∈ band c d X, fullSum X (p*q) p (α p q)) /
      (X:ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := (Real.log (b/a)*Real.log (d/c))*(2*Real.log 4/a)
  let τ := (ε/4)/(|C|+1)
  have ht : 0 < τ := by unfold τ; positivity
  have hbound : (Real.log (b/a)*Real.log (d/c))*(2*Real.log 4/a*τ) < ε/2 := by
    rw [← mul_assoc]
    change C*τ < ε/2
    have H : (|C|+1)*τ = ε/4 := by unfold τ; field_simp
    have := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith : |C| ≤ |C|+1)) ht.le
    linarith
  have hb := short_box_eventually_lt ha hab hc hcd ht.le hbound
  have hr := (tendsto_zero_iff_norm_tendsto_zero.mp (hret τ ht)).eventually
    (gt_mem_nhds (by linarith : (0:ℝ) < ε/2))
  filter_upwards [hb, hr, eventually_gt_atTop 0] with X hshort hsmall hX
  rw [norm_div, Complex.norm_natCast] at hsmall
  rw [dist_zero_right, norm_div, Complex.norm_natCast]
  have H := rectangle_truncation a b c d X (Real.rpow_nonneg (Nat.cast_nonneg X) τ) α
  have hxr : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ((norm_le_norm_sub_add _ _).trans
    (add_le_add H le_rfl)) hxr.le) ?_
  rw [add_div]
  linarith

def blockError (X ζ η : ℝ) := (60/(X^ζ)^3)*(1+Real.log (2*X)) +
  (192/Real.log 2)*Real.log X/X^(η/2)

theorem partner_small_error (X q P L N : ℕ) (W ζ η : ℝ) (α : ℕ → ℝ)
    (hx : 2 ≤ X) (hq : 0 < q) (hP : 0 < P) (hN : 0 < N) (hη : 0 ≤ η)
    (hp : 2*(X:ℝ)^η ≤ P) (hW : (X:ℝ)^η ≤ W) (hl : (X:ℝ)^η ≤ L)
    (hmx : (X:ℝ)^η*N ≤ (X:ℝ)/(2*P*q))
    (mask : Finset ℕ) (hm : mask ⊆ Icc P (2*P))
    (sep : ∀ p ∈ mask, ∀ k : ℕ, 0 < k → k ≤ L → ∀ z : ℤ,
      1/((N:ℝ)+1) < |(k:ℝ)*α p-z|) :
    ‖∑ p ∈ mask, retained X (p*q) p W (α p)‖ ≤ ((X:ℝ)/q)*blockError X ζ η := by
  have H := partner_block_all_separated X q P L N W η α hx hq hP hN hη hp hW hl hmx mask hm sep
  have hX : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hh := Real.log_nonneg (by linarith : 1 ≤ 2*(X:ℝ))
  exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

private theorem log_power_decay (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun X : ℕ => (Real.log (X:ℝ))^n / (X:ℝ)^β) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    ((isLittleO_log_rpow_rpow_atTop (n:ℝ) hβ).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun X:ℕ => (X:ℝ)) _ _))

theorem blockError_decay {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    Tendsto (fun X : ℕ => (3/Real.log 2)*Real.log (X:ℝ)*(1+Real.log X)*
      blockError X ζ η) atTop (𝓝 0) := by
  have h₁ : 0 < ζ*3 := by positivity
  have h₂ : 0 < η/2 := by positivity
  have hh := (((((log_power_decay 1 h₁).const_mul (1+Real.log 2)).add
      ((log_power_decay 2 h₁).const_mul (2+Real.log 2))).add (log_power_decay 3 h₁)).const_mul 60).add
      (((log_power_decay 2 h₂).add (log_power_decay 3 h₂)).const_mul (192/Real.log 2))
  have H := hh.const_mul (3/Real.log 2)
  simp only [mul_zero, add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hp : ((X:ℝ)^ζ)^3 = (X:ℝ)^(ζ*3) := by
    rw [Real.rpow_mul hx.le]; norm_cast
  unfold blockError
  rw [Real.log_mul (by norm_num) hx.ne', hp]
  ring

/-- Summation and normalization of the explicit p-block error. Exponents
can depend on the Fourier mode and the fixed rectangle. -/
theorem retained_vanishes {a b c d ζ η τ : ℝ} (hb : b ≤ 1) (hd : d ≤ 1)
    (hζ : 0 < ζ) (hη : 0 < η) (α : ℕ → ℕ → ℝ)
    (hblocks : ∀ᶠ X : ℕ in atTop, ∀ q ∈ band c d X, ∀ j ∈ range (Nat.log 2 (2*X)+1),
      ‖∑ p ∈ pBlock a b X j, retained X (p*q) p ((X:ℝ)^τ) (α p q)‖ ≤
        ((X:ℝ)/q)*blockError X ζ η) :
    Tendsto (fun X : ℕ => (∑ p ∈ band a b X, ∑ q ∈ band c d X,
      retained X (p*q) p ((X:ℝ)^τ) (α p q))/(X:ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (blockError_decay hζ hη)
  filter_upwards [hblocks, eventually_ge_atTop 2] with X hh hx
  have hX : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hl := Real.log_nonneg (by linarith : 1 ≤ (X:ℝ))
  have hl' := Real.log_nonneg (by linarith : 1 ≤ 2*(X:ℝ))
  have he : 0 ≤ blockError X ζ η := by unfold blockError; positivity
  rw [norm_div, Complex.norm_natCast]
  exact retained_rectangle X hx hb hd he α hh

/-- Actual character hypothesis for roughBox_half_event, reduced to the
explicit finite retained-partner estimate in each occupied power rectangle. -/
theorem rough_fourier_vanishes_of_blocks (S J : Finset ℕ) (v : (↥S ⊕ ↥J) → ℤ)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hblocks : ∀ τ : ℝ, 0 < τ → ∃ ζ η : ℝ, 0 < ζ ∧ 0 < η ∧
      ∀ᶠ X : ℕ in atTop, ∀ q ∈ band c d X, ∀ j ∈ range (Nat.log 2 (2*X)+1),
        ‖∑ p ∈ pBlock a b X j, retained X (p*q) p ((X:ℝ)^τ)
          (A081767PairPhase.phase S J (leftMode S J v) (rightMode S J v) p q)‖ ≤
        ((X:ℝ)/q)*blockError X ζ η) :
    Tendsto (fun X : ℕ =>
      (∑ z ∈ roughBox a b c d X, Complex.exp (Complex.I*
        ((2*Real.pi*(∑ j, (v j:ℝ)*carryCoord S J z j) : ℝ):ℂ)))/(X:ℂ)) atTop (𝓝 0) := by
  let α (p q : ℕ) := A081767PairPhase.phase S J (leftMode S J v) (rightMode S J v) p q
  have H := full_rectangle_of_retained ha hab hc hcd α (fun τ ht => by
    obtain ⟨ζ,η,hζ,hη,hs⟩ := hblocks τ ht
    exact retained_vanishes hb hd hζ hη α hs)
  apply H.congr
  intro X
  exact congrArg (fun z : ℂ => z/(X:ℂ)) (rough_fourier_eq S J v a b c d X).symm

end
end A081767RoughCharacters
end

-- SmallPrimeTail
section
open Filter Finset
open scoped Topology

namespace A081767SmallPrimeTail

private theorem digit_forces {p n i : ℕ} (hp : p.Prime) (h : p ≤ 2 * (n / p ^ i % p)) :
    p ∣ n.centralBinom := by
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  let b := Nat.log p (n + n) + i + 3
  rw [Nat.factorization_choose' hp (by dsimp [b]; omega : Nat.log p (n + n) < b)]
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩⟩
  rw [pow_succ, Nat.mod_mul]
  rw [two_mul] at h
  have hh := Nat.mul_le_mul_left (p ^ i) h
  rw [mul_add] at hh
  exact hh.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))

/-- A central binomial coefficient is nonzero modulo a prime precisely when
each individual base-`p` digit can be doubled without a carry. -/
theorem no_carry_iff (p n : ℕ) (hp : p.Prime) :
    ¬ p ∣ n.centralBinom ↔ ∀ j : ℕ, 2 * (n / p ^ j % p) < p := by
  constructor
  · intro h j
    exact lt_of_not_ge (fun hh => h (digit_forces hp hh))
  · intro h hdiv
    have hr (i : ℕ) : 2 * (n % p ^ i) < p ^ i := by
      induction i with
      | zero => simp [Nat.mod_one]
      | succ i ih =>
        let d := n / p ^ i % p
        have hd : 2 * d + 1 ≤ p := h i
        have hh := Nat.mul_le_mul_left (p ^ i) hd
        rw [pow_succ, Nat.mod_mul]
        dsimp [d] at hh
        nlinarith only [hh, ih]
    have hf := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mp hdiv
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self _)] at hf
    have hem : ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := (Finset.mem_filter.mp hi).2
      have := hr i
      omega
    rw [hem] at hf
    simp at hf

/-- Multiplication by `p` appends one zero digit. The test applies unchanged
when the cofactor is itself a product such as `q*m`. -/
theorem strip_prime (p m : ℕ) (hp : p.Prime) :
    p ∣ (p * m).centralBinom ↔ p ∣ m.centralBinom := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := 2 * m) (b := m)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (p * m) = p * (2 * m) by ring]
  exact h.dvd_iff (dvd_refl p)

/-- Only the indicated finite prefix is needed when it covers the integer. -/
theorem finite_no_carry (p n D : ℕ) (hp : p.Prime) (hn : n < p ^ D) :
    ¬ p ∣ n.centralBinom ↔ ∀ j < D, 2 * (n / p ^ j % p) < p := by
  rw [no_carry_iff p n hp]
  refine ⟨fun h j _ => h j, ?_⟩
  intro h j
  by_cases hj : j < D
  · exact h j hj
  · have hx := hn.trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_of_not_gt hj))
    simpa only [Nat.div_eq_of_lt hx, Nat.zero_mod, Nat.mul_zero] using hp.pos

/-- Two simultaneous failures at `p*q*m` are a pair of explicit finite digit
tests, one on `q*m` in base `p` and one on `p*m` in base `q`. -/
theorem pair_no_carry (p q m D E : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hD : q * m < p ^ D) (hE : p * m < q ^ E) :
    (¬ p ∣ (p*q*m).centralBinom) ∧ (¬ q ∣ (p*q*m).centralBinom) ↔
      (∀ j < D, 2 * (q*m / p^j % p) < p) ∧ (∀ j < E, 2 * (p*m / q^j % q) < q) := by
  have ha : p ∣ (p*q*m).centralBinom ↔ p ∣ (q*m).centralBinom := by
    rw [mul_assoc, strip_prime p _ hp]
  have hb : q ∣ (p*q*m).centralBinom ↔ q ∣ (p*m).centralBinom := by
    rw [show p*q*m = q*(p*m) by ring, strip_prime q _ hq]
  rw [ha, hb, finite_no_carry p _ D hp hD, finite_no_carry q _ E hq hE]

private def blocks (p c top : ℕ) : ℕ → Finset ℕ
  | 0 => Finset.range top
  | d + 1 => (((blocks p c top d).product (Finset.range c)).image
      (fun z => z.1 * p + z.2))

private theorem blocks_card (p c top d : ℕ) : (blocks p c top d).card ≤ top * c ^ d := by
  induction d with
  | zero => simp [blocks]
  | succ d ih =>
    calc
      _ ≤ ((blocks p c top d).product (Finset.range c)).card := Finset.card_image_le
      _ ≤ _ := by simpa [pow_succ, mul_assoc] using Nat.mul_le_mul_right c ih

private theorem mem_blocks {p c top d n : ℕ} (ht : n / p ^ d < top)
    (hl : ∀ j < d, n / p ^ j % p < c) : n ∈ blocks p c top d := by
  induction d generalizing n with
  | zero => simpa [blocks] using ht
  | succ d ih =>
    have hq : n / p ∈ blocks p c top d := ih
      (by simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using ht)
      (by intro j hj; simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hl (j+1) (by omega))
    have hu := hl 0 (by omega)
    simp only [pow_zero, Nat.div_one] at hu
    apply Finset.mem_image.mpr
    refine ⟨(n/p, n%p), Finset.mem_product.mpr ⟨hq, Finset.mem_range.mpr hu⟩, ?_⟩
    simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div n p

/-- Uniform bound counting all nonnegative cofactors `m ≤ M`, including zero. -/
theorem cofactor_bound (p M D : ℕ) (hp : p.Prime) :
    Nat.count (fun m : ℕ => ¬ p ∣ (p * m).centralBinom) (M + 1) ≤
      (M / p ^ D + 1) * ((p + 1) / 2) ^ D := by
  rw [Nat.count_eq_card_filter_range]
  refine (Finset.card_le_card ?_).trans (blocks_card p ((p + 1) / 2) (M / p ^ D + 1) D)
  intro m hm
  obtain ⟨hx, he⟩ := Finset.mem_filter.mp hm
  have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  apply mem_blocks (Nat.lt_succ_of_le (Nat.div_le_div_right hmM))
  intro j hj
  have hh := (no_carry_iff p m hp).mp (fun hd => he ((strip_prime p m hp).mpr hd)) j
  omega

/-- Cofactors up to `X/p` whose central binomial coefficient fails at `p`. -/
abbrev occurrences (p X : ℕ) :=
  Nat.count (fun m : ℕ => ¬ p ∣ (p * m).centralBinom) (X / p + 1)

theorem relative_cofactor_bound (p X D : ℕ) (hp : p.Prime) (hX : p ^ (D + 1) ≤ X) :
    (occurrences p X : ℝ) ≤ 2 * X / p * (2 / 3 : ℝ) ^ D := by
  let h := (p + 1) / 2
  let a := X / p ^ (D + 1)
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by simpa using hX)
  have hc : occurrences p X ≤ (a + 1) * h ^ D := by
    simpa only [occurrences, a, h, Nat.div_div_eq_div_mul, ← pow_succ'] using
      cofactor_bound p (X / p) D hp
  have hnat := hc.trans (Nat.mul_le_mul_right (h ^ D) (by omega : a + 1 ≤ 2 * a))
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hf : (a : ℝ) ≤ X / (p : ℝ) ^ (D + 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self X (p ^ (D + 1))
  have hhalf : (h : ℝ) / p ≤ 2 / 3 := by
    apply (div_le_iff₀ hp0).mpr
    have hh : 3 * h ≤ 2 * p := by
      dsimp [h]
      have := hp.two_le
      omega
    have hh' : 3 * (h : ℝ) ≤ 2 * p := by exact_mod_cast hh
    linarith
  calc
    (occurrences p X : ℝ) ≤ 2 * (a : ℝ) * (h : ℝ) ^ D := by exact_mod_cast hnat
    _ ≤ 2 * ((X : ℝ) / (p : ℝ) ^ (D + 1)) * (h : ℝ) ^ D := by gcongr
    _ = 2 * X / p * ((h : ℝ) / p) ^ D := by rw [div_pow, pow_succ]; ring
    _ ≤ _ := by gcongr

private theorem geometric_decay (D : ℕ) :
    ((D : ℝ) + 2) * (2 / 3 : ℝ) ^ D ≤ 8 * (3 / 4 : ℝ) ^ D := by
  have hh (k : ℕ) : (k : ℝ) + 8 ≤ 8 * (9 / 8 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      nlinarith only [ih, Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ (8 * (9 / 8 : ℝ) ^ D) * (2 / 3 : ℝ) ^ D := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [hh D]
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

theorem weighted_cofactor_bound (p X U : ℕ) (hp : p.Prime) (hX : p ^ (U + 1) ≤ X) :
    (occurrences p X : ℝ) ≤ (16 * X * (3 / 4 : ℝ) ^ U / Real.log X) * (Real.log p / p) := by
  let D := Nat.log p X - 1
  have hu := Nat.le_log_of_pow_le hp.one_lt hX
  have hD : U ≤ D := by dsimp [D]; omega
  have hDL : D + 1 = Nat.log p X := by dsimp [D]; omega
  have hpX : p ≤ X := (show p ≤ p ^ (U + 1) by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ U + 1)).trans hX
  have hx1 : 1 < X := hp.one_lt.trans_le hpX
  have hL := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hx1)
  have hlp := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hDLX : p ^ (D + 1) ≤ X := by rw [hDL]; exact Nat.pow_log_le_self _ (by omega)
  have hXlt : (X : ℝ) ≤ (p : ℝ) ^ (D + 2) := by
    exact_mod_cast (show X < p ^ (D + 2) by
      simpa only [← hDL] using Nat.lt_pow_succ_log_self hp.one_lt X).le
  have hlog : Real.log X ≤ ((D : ℝ) + 2) * Real.log p := by
    simpa [Real.log_pow] using Real.log_le_log (show 0 < (X : ℝ) by positivity) hXlt
  have hb := relative_cofactor_bound p X D hp hDLX
  have hd := geometric_decay D
  have hde : (3/4 : ℝ)^D ≤ (3/4 : ℝ)^U := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
  have hg : (occurrences p X : ℝ) * Real.log X ≤ (2 * X / (p : ℝ)) *
      (((D : ℝ) + 2) * (2/3 : ℝ)^D) * Real.log p := by
    calc
      _ ≤ (2 * X / (p : ℝ) * (2 / 3 : ℝ)^D) * (((D : ℝ) + 2) * Real.log p) :=
        mul_le_mul hb hlog hL.le (by positivity)
      _ = _ := by ring
  have hdu := hd.trans (mul_le_mul_of_nonneg_left hde (by norm_num : (0 : ℝ) ≤ 8))
  apply (le_div_iff₀ hL).mpr at hg
  calc
    _ ≤ (2 * X / (p : ℝ)) * (((D : ℝ) + 2) * (2/3 : ℝ)^D) * Real.log p / Real.log X := hg
    _ ≤ (2 * X / (p : ℝ)) * (8 * (3/4 : ℝ)^U) * Real.log p / Real.log X := by gcongr
    _ = _ := by ring

/-- The cutoff exponent convention is `p^(U+1) ≤ X`. -/
def smallPrimes (U X : ℕ) := (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ p^(U+1) ≤ X)

noncomputable def tailConstant : ℝ := 16 * (1 + (Real.log 4 + 4) / Real.log 2)

/-- The sum of all small-prime multiplicities is uniformly bounded by an
exponentially decreasing fraction of `X`. -/
theorem total_occurrences (U X : ℕ) (hX : 2 ≤ X) :
    (∑ p ∈ smallPrimes U X, (occurrences p X : ℝ)) ≤
      tailConstant * (3 / 4 : ℝ)^U * X := by
  have hx1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hL := Real.log_pos hx1
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hC : 0 ≤ Real.log 4 + 4 := by positivity
  let K : ℝ := 16 * X * (3/4 : ℝ)^U / Real.log X
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsum : ∑ p ∈ smallPrimes U X, Real.log p / p ≤ A081767PrimeHarmonic.mangoldtSum X := by
    calc
      _ = ∑ p ∈ smallPrimes U X, ArithmeticFunction.vonMangoldt p / p := by
        apply sum_congr rfl
        intro p h
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp h).2.1]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        intro p _ _
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hratio : (Real.log 4 + 4) / Real.log X ≤ (Real.log 4 + 4) / Real.log 2 :=
    div_le_div_of_nonneg_left hC hL2 hlog2
  calc
    _ ≤ ∑ p ∈ smallPrimes U X, K * (Real.log p / p) := by
      apply Finset.sum_le_sum
      intro p hp
      exact weighted_cofactor_bound p X U (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    _ = K * ∑ p ∈ smallPrimes U X, Real.log p / p := (Finset.mul_sum ..).symm
    _ ≤ K * (Real.log X + (Real.log 4 + 4)) :=
      mul_le_mul_of_nonneg_left (hsum.trans (A081767PrimeHarmonic.mangoldt_bounds X (by omega)).2) hK
    _ = (16 * X * (3/4 : ℝ)^U) * (1 + (Real.log 4 + 4) / Real.log X) := by
      dsimp [K]
      field_simp
    _ ≤ (16 * X * (3/4 : ℝ)^U) * (1 + (Real.log 4 + 4) / Real.log 2) := by gcongr
    _ = _ := by unfold tailConstant; ring

/-- Integers with a first-power failure at any moving prime below the cutoff. -/
abbrev smallFailure (U X n : ℕ) : Prop :=
  ∃ p ∈ n.primeFactors, p^(U+1) ≤ X ∧ ¬ p ∣ n.centralBinom

theorem uniform_tail (U X : ℕ) (hX : 2 ≤ X) :
    (Nat.count (smallFailure U X) (X + 1) : ℝ) / X ≤ tailConstant * (3/4 : ℝ)^U := by
  let A := fun p => (Finset.range (X / p + 1)).filter (fun m : ℕ => ¬ p ∣ (p * m).centralBinom)
  let B := fun p => (A p).image (fun m => p * m)
  have hsub : (Finset.range (X + 1)).filter (smallFailure U X) ⊆ (smallPrimes U X).biUnion B := by
    intro n hn
    obtain ⟨hnX, p, hp, hpow, hbad⟩ := Finset.mem_filter.mp hn
    have hn' : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnX)
    obtain ⟨hp', hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hd : p * (n / p) = n := by simpa [mul_comm] using Nat.div_mul_cancel hpn
    have hx : p ≤ X := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn).trans hn'
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hp'.pos, hx⟩, hp', hpow⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨n / p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hn')), by simpa only [hd] using hbad⟩, hd⟩
  have hnat : Nat.count (smallFailure U X) (X + 1) ≤
      ∑ p ∈ smallPrimes U X, occurrences p X := by
    rw [Nat.count_eq_card_filter_range]
    refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
    apply Finset.sum_le_sum
    intro p _
    change (B p).card ≤ Nat.count _ _
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_image_le
  apply (div_le_iff₀ (show (0 : ℝ) < X by exact_mod_cast (by omega : 0 < X))).mpr
  exact (show (Nat.count (smallFailure U X) (X + 1) : ℝ) ≤
    ∑ p ∈ smallPrimes U X, (occurrences p X : ℝ) by exact_mod_cast hnat).trans (total_occurrences U X hX)

theorem uniform_tail_vanishes (ε : ℝ) (hε : 0 < ε) :
    ∃ U : ℕ, ∀ X : ℕ, 2 ≤ X → (Nat.count (smallFailure U X) (X + 1) : ℝ) / X < ε := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)).const_mul tailConstant
  have hz : Tendsto (fun U : ℕ => tailConstant * (3/4 : ℝ)^U) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim
  obtain ⟨U, hU⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  exact ⟨U, fun X hX => (uniform_tail U X hX).trans_lt hU⟩

end A081767SmallPrimeTail
end

-- PairDigits
section
namespace A081767PairDigits

noncomputable section

/-- The two Fourier frequencies after removing the factor being tested. -/
def frequency (p q D E : ℕ) : Fin D ⊕ Fin E → ℝ :=
  Sum.elim (fun j => (q : ℝ) / (p : ℝ) ^ (j.val+1))
    (fun j => (p : ℝ) / (q : ℝ) ^ (j.val+1))

/-- The real coordinates of the cofactor sample before reduction modulo one. -/
def coords (p q m D E : ℕ) (i : Fin D ⊕ Fin E) : ℝ :=
  (m : ℝ) * frequency p q D E i

/-- Each power of the prime detects one possible carry in Kummer's formula. -/
theorem no_carry_residue (p y : ℕ) (hp : p.Prime) :
    (¬ p ∣ y.centralBinom) ↔ ∀ j : ℕ, 2 * (y % p^(j+1)) < p^(j+1) := by
  constructor
  · intro hn j
    by_contra! hh
    apply hn
    apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    let b := Nat.log p (y+y) + j + 3
    rw [Nat.factorization_choose' hp (by dsimp [b]; omega : Nat.log p (y+y) < b)]
    apply Nat.succ_le_of_lt
    apply Finset.card_pos.mpr
    exact ⟨j+1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩,
      by omega⟩⟩
  · intro h hdiv
    have hf := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mp hdiv
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self _)] at hf
    have hem : ((Finset.Ico 1 (Nat.log p (y+y)+1)).filter
        (fun i => p^i ≤ y % p^i + y % p^i)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hpos, hbad⟩ := Finset.mem_filter.mp hi
      cases i with
      | zero => simp at hpos
      | succ j => have := h j; omega
    rw [hem] at hf
    simp at hf

theorem fract_half_iff (y t : ℕ) (ht : 0 < t) :
    Int.fract ((y : ℝ) / t) < 1/2 ↔ 2 * (y % t) < t := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod,
    div_lt_div_iff₀ (Nat.cast_pos.mpr ht) (by norm_num), one_mul, mul_comm]
  exact_mod_cast Iff.rfl

/-- The upper size bound makes all tests beyond the first D automatic. -/
theorem finite_half (p y D : ℕ) (hp : p.Prime) (hy : 2*y < p^(D+1)) :
    (¬ p ∣ y.centralBinom) ↔
      ∀ j : Fin D, Int.fract ((y : ℝ) / (p : ℝ)^(j.val+1)) < 1/2 := by
  simp_rw [← Nat.cast_pow, fract_half_iff y _ (pow_pos hp.pos _)]
  rw [no_carry_residue p y hp]
  refine ⟨fun h j => h j, ?_⟩
  intro h j
  by_cases hj : j < D
  · exact h ⟨j,hj⟩
  · exact (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)).trans_lt
      (hy.trans_le (Nat.pow_le_pow_right hp.pos (by omega)))

/-- Both failed prime divisibilities are exactly membership of the cofactor
sample in the half-box on the sum of the two coordinate types. -/
theorem pair_half_box (X p q m D E : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hn : p*q*m ≤ 2*X) (hD : 4*X < p^(D+2)) (hE : 4*X < q^(E+2)) :
    (¬ p ∣ (p*q*m).centralBinom) ∧ (¬ q ∣ (p*q*m).centralBinom) ↔
      ∀ i : Fin D ⊕ Fin E, Int.fract (coords p q m D E i) < 1/2 := by
  have small (r s d : ℕ) (hr : 0 < r) (hn' : r*s*m ≤ 2*X)
      (hd : 4*X < r^(d+2)) : 2*(s*m) < r^(d+1) := by
    apply (Nat.mul_lt_mul_left hr).mp
    calc
      r*(2*(s*m)) = 2*(r*s*m) := by ring
      _ ≤ 4*X := by omega
      _ < _ := by simpa only [pow_succ' r (d+1)] using hd
  have ha : p ∣ (p*q*m).centralBinom ↔ p ∣ (q*m).centralBinom := by
    rw [mul_assoc, A081767SmallPrimeTail.strip_prime p _ hp]
  have hb : q ∣ (p*q*m).centralBinom ↔ q ∣ (p*m).centralBinom := by
    rw [show p*q*m = q*(p*m) by ring, A081767SmallPrimeTail.strip_prime q _ hq]
  rw [ha, hb, finite_half p _ D hp (small p q D hp.pos hn hD),
    finite_half q _ E hq (small q p E hq.pos (by simpa only [mul_comm q p] using hn) hE)]
  simp only [Sum.forall, coords, frequency, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_left_comm, mul_assoc]

end
end A081767PairDigits
end

-- FixedPrime
section
open Filter
open scoped Topology

namespace A081767FixedPrime

private theorem residue_at_top {w D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (hdiv : d ∣ D) (hr : w % D = D - 1) : w % d = d - 1 := by
  have hw : D ∣ w + 1 := by
    refine ⟨w / D + 1, ?_⟩
    have hh := Nat.mod_add_div w D
    rw [mul_add, mul_one]
    omega
  have hmd := Nat.mod_eq_zero_of_dvd (hdiv.trans hw)
  have hh : (w % d + 1) % d = 0 := by simpa only [Nat.mod_add_mod] using hmd
  have hlt := Nat.mod_lt w hd
  by_contra hn
  rw [Nat.mod_eq_of_lt (by omega : w % d + 1 < d)] at hh
  omega

/-- A block of `a` consecutive maximal base-`p` digits forces `a` carries in
the addition `n+n`, independently of the other digits. -/
theorem divides_of_block {p a n u : ℕ} (hp : p.Prime)
    (h : n / p ^ u % p ^ a = p ^ a - 1) : p ^ a ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  let b := Nat.log p (n + n) + u + a + 2
  rw [Nat.factorization_choose' hp (by dsimp [b]; omega : Nat.log p (n + n) < b)]
  have hsub : Finset.Ico (u + 1) (u + 1 + a) ⊆
      (Finset.Ico 1 b).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    intro i hi
    obtain ⟨hil, hiu⟩ := Finset.mem_Ico.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    let t := i - u
    have ht : 0 < t := by dsimp [t]; omega
    have hta : t ≤ a := by dsimp [t]; omega
    have hi' : i = u + t := by dsimp [t]; omega
    have hr := residue_at_top (pow_pos hp.pos a) (pow_pos hp.pos t)
      (pow_dvd_pow p hta) h
    have htwo : 1 < p ^ t := Nat.one_lt_pow ht.ne' hp.one_lt
    have hle := Nat.mul_le_mul_left (p ^ u)
      (show p ^ t ≤ (p ^ t - 1) + (p ^ t - 1) by omega)
    rw [mul_add] at hle
    rw [hi', pow_add, Nat.mod_mul, hr]
    exact hle.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  simpa using Finset.card_le_card hsub

private def restricted (b : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (((restricted b k).product (Finset.range (b - 1))).image
      (fun z => z.1 * b + z.2))

private theorem card_restricted (b k : ℕ) :
    (restricted b k).card ≤ (b - 1) ^ k := by
  induction k with
  | zero => simp [restricted]
  | succ k ih =>
    calc
      _ ≤ ((restricted b k).product (Finset.range (b - 1))).card := Finset.card_image_le
      _ ≤ _ := by simpa [pow_succ] using Nat.mul_le_mul_right (b - 1) ih

private theorem mem_restricted {b k n : ℕ} (hb : 0 < b) (hn : n < b ^ k)
    (h : ∀ j < k, n / b ^ j % b ≠ b - 1) : n ∈ restricted b k := by
  induction k generalizing n with
  | zero => have : n = 0 := by simpa using hn
            simp [restricted, this]
  | succ k ih =>
    have ht : n / b < b ^ k := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using hn)
    have hh : n / b ∈ restricted b k := ih ht (by
      intro j hj
      simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using h (j + 1) (by omega))
    have hr := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at hr
    have hrem := Nat.mod_lt n hb
    apply Finset.mem_image.mpr
    refine ⟨(n / b, n % b), Finset.mem_product.mpr ⟨hh, Finset.mem_range.mpr (by omega)⟩, ?_⟩
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n b

/-- At most `(p^a-1)^k` integers below `(p^a)^k` fail divisibility by `p^a`. -/
theorem exceptional_count (p a k : ℕ) (hp : p.Prime) :
    Nat.count (fun n : ℕ => ¬ p ^ a ∣ n.centralBinom) ((p ^ a) ^ k) ≤
      (p ^ a - 1) ^ k := by
  rw [Nat.count_eq_card_filter_range]
  refine (Finset.card_le_card ?_).trans (card_restricted (p ^ a) k)
  intro n hn
  obtain ⟨hx, hbad⟩ := Finset.mem_filter.mp hn
  apply mem_restricted (pow_pos hp.pos a) (Finset.mem_range.mp hx)
  intro j hj hblock
  exact hbad (divides_of_block (u := a * j) hp (by simpa only [pow_mul] using hblock))

private theorem geometric_count_density {b : ℕ} (hb : 1 < b)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k : ℕ, Nat.count P (b ^ k) ≤ (b - 1) ^ k) :
    Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n) atTop (𝓝 0) := by
  let r : ℝ := ((b - 1 : ℕ) : ℝ) / b
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hr : r < 1 := by
    apply (div_lt_one hbpos).mpr
    exact_mod_cast (by omega : b - 1 < b)
  have hlog : Tendsto (Nat.log b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (b ^ k)] with n hn
    exact Nat.le_log_of_pow_le hb hn
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by dsimp [r]; positivity : 0 ≤ r) hr).comp hlog).const_mul ((b - 1 : ℕ) : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => ((b - 1 : ℕ) : ℝ) * r ^ Nat.log b n) atTop (𝓝 0) by
      simpa only [Function.comp_apply, mul_zero] using hlim)
  · filter_upwards with n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let k := Nat.log b n
    have hs : Nat.count P n ≤ (b - 1) ^ (k + 1) :=
      ((Nat.count_monotone P) (Nat.lt_pow_succ_log_self hb n).le).trans (hP (k + 1))
    have hx : b ^ k ≤ n := Nat.pow_log_le_self b hn.ne'
    calc
      (Nat.count P n : ℝ) / n ≤ ((b - 1 : ℕ) : ℝ) ^ (k + 1) / (b : ℝ) ^ k :=
        div_le_div₀ (by positivity) (by exact_mod_cast hs) (by positivity) (by exact_mod_cast hx)
      _ = ((b - 1 : ℕ) : ℝ) * r ^ Nat.log b n := by
        rw [pow_succ', mul_div_assoc, ← div_pow]

/-- For a fixed prime power, the divisibility obstruction has natural density zero. -/
theorem fixed_power_density (p a : ℕ) (hp : p.Prime) :
    Tendsto (fun n : ℕ => (Nat.count (fun m : ℕ => ¬ p ^ a ∣ m.centralBinom) n : ℝ) / n)
      atTop (𝓝 0) := by
  by_cases ha : a = 0
  · simp [ha]
  exact geometric_count_density (Nat.one_lt_pow ha hp.one_lt) _
    (fun k => exceptional_count p a k hp)

private theorem count_or_le (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (n : ℕ) :
    Nat.count (fun m => P m ∨ Q m) n ≤ Nat.count P n + Nat.count Q n := by
  simp only [Nat.count_eq_card_filter_range, Finset.filter_or]
  exact Finset.card_union_le _ _

private theorem union_density_zero (S : Finset ℕ) (R : ℕ → ℕ → Prop) [∀ p, DecidablePred (R p)]
    (hS : ∀ p ∈ S, Tendsto (fun n : ℕ => (Nat.count (R p) n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Nat.count (fun m : ℕ => ∃ p ∈ S, R p m) n : ℝ) / n)
      atTop (𝓝 0) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    let P := R p
    let Q := fun m : ℕ => ∃ q ∈ s, R q m
    have h₁ := hS p (Finset.mem_insert_self _ _)
    have h₂ := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hu : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n + (Nat.count Q n : ℝ) / n)
        atTop (𝓝 0) := by simpa only [add_zero] using h₁.add h₂
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · intro n
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro n
      have hcount := (Nat.count_mono_left (p := fun m : ℕ =>
        ∃ q ∈ insert p s, R q m) (q := fun m => P m ∨ Q m) (n := n)
        (fun m _ hm => by simpa [P, Q, Finset.exists_mem_insert] using hm)).trans (count_or_le P Q n)
      change _ ≤ (Nat.count P n : ℝ) / n + (Nat.count Q n : ℝ) / n
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact_mod_cast hcount

/-- A finite list of prime powers divides the central binomial coefficient
simultaneously outside a set of natural density zero. -/
theorem finite_power_density (S : Finset ℕ) (a : ℕ → ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Tendsto (fun n : ℕ => (Nat.count (fun m : ℕ => ∃ p ∈ S, ¬ p ^ a p ∣ m.centralBinom) n : ℝ) / n)
      atTop (𝓝 0) :=
  union_density_zero S (fun p m => ¬ p ^ a p ∣ m.centralBinom)
    (fun p hp => fixed_power_density p (a p) (hS p hp))

private theorem count_multiples (d n : ℕ) :
    Nat.count (fun m => d ∣ m) n ≤ n / d + 1 := by
  rw [Nat.count_eq_card_filter_range]
  calc
    _ ≤ (Finset.range (n / d + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun m => m / d)
      · intro m hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).le))
      · intro i hi j hj he
        change i / d = j / d at he
        have h₁ := Nat.div_mul_cancel (Finset.mem_filter.mp hi).2
        have h₂ := Nat.div_mul_cancel (Finset.mem_filter.mp hj).2
        exact h₁.symm.trans ((congrArg (fun x => x * d) he).trans h₂)
    _ = _ := Finset.card_range _

/-- The obstruction at a fixed prime remains negligible when its required
exponent is the full valuation of the integer being tested. -/
theorem fixed_prime_obstruction (p : ℕ) (hp : p.Prime) :
    Tendsto (fun n : ℕ => (Nat.count
      (fun m : ℕ => ¬ p ^ m.factorization p ∣ m.centralBinom) n : ℝ) / n) atTop (𝓝 0) := by
  let R := fun m : ℕ => ¬ p ^ m.factorization p ∣ m.centralBinom
  have hpR : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards with n
    exact hx.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro ε hε
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hpR)
    obtain ⟨a, ha⟩ := (hg.eventually (gt_mem_nhds (by linarith : 0 < ε / 3))).exists
    let d := p ^ a
    have hd : 0 < d := pow_pos hp.pos _
    have hdinv : (1 : ℝ) / d < ε / 3 := by simpa [d, one_div] using ha
    let P := fun m : ℕ => ¬ d ∣ m.centralBinom
    let Q := fun m : ℕ => d ∣ m
    have hbound (n : ℕ) : Nat.count R n ≤ Nat.count P n + Nat.count Q n := by
      refine (Nat.count_mono_left (q := fun m => P m ∨ Q m) ?_).trans (count_or_le P Q n)
      intro m _ hm
      by_cases hq : d ∣ m
      · exact Or.inr hq
      · left
        have hm0 : m ≠ 0 := by rintro rfl; exact hq (dvd_zero _)
        have he : m.factorization p ≤ a := by
          by_contra! hn
          exact hq ((hp.pow_dvd_iff_le_factorization hm0).mpr hn.le)
        exact fun hpow => hm ((pow_dvd_pow p he).trans hpow)
    have hbad := (fixed_power_density p a hp).eventually
      (gt_mem_nhds (by linarith : 0 < ε / 3))
    have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (by linarith : 0 < ε / 3))
    filter_upwards [hbad, hone, eventually_gt_atTop 0] with n hn h1 hnpos
    change (Nat.count P n : ℝ) / n < ε / 3 at hn
    change (1 : ℝ) / n < ε / 3 at h1
    change (Nat.count R n : ℝ) / n < ε
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hmult : (Nat.count Q n : ℝ) ≤ (n : ℝ) / d + 1 := by
      have hu : (Nat.count Q n : ℝ) ≤ (↑(n / d) : ℝ) + 1 := by exact_mod_cast count_multiples d n
      refine hu.trans (add_le_add_left ?_ _)
      apply (le_div_iff₀ hdR).mpr
      exact_mod_cast Nat.div_mul_le_self n d
    have hh : (Nat.count R n : ℝ) ≤ Nat.count P n + (Nat.count Q n : ℝ) := by
      exact_mod_cast hbound n
    calc
      _ ≤ ((Nat.count P n : ℝ) + ((n : ℝ) / d + 1)) / n := by
        exact div_le_div_of_nonneg_right (hh.trans (add_le_add_right hmult _)) hnR.le
      _ = (Nat.count P n : ℝ) / n + (1 / d + 1 / n) := by field_simp
      _ < ε := by linarith

/-- Obstructions from any fixed finite set of primes have natural density
zero, including the complete prime-power requirements imposed by `m`. -/
theorem finite_prime_obstructions (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Tendsto (fun n : ℕ => (Nat.count (fun m : ℕ =>
      ∃ p ∈ S, ¬ p ^ m.factorization p ∣ m.centralBinom) n : ℝ) / n) atTop (𝓝 0) :=
  union_density_zero S (fun p m => ¬ p ^ m.factorization p ∣ m.centralBinom)
    (fun p hp => fixed_prime_obstruction p (hS p hp))

end A081767FixedPrime
end

-- Bridge
section
/-!
The two divisibility tests underlying OEIS A081767 agree after shifting the
index by one, except possibly when the new index plus one is a power of two.
-/

namespace A081767Bridge

private theorem odd_choose_step (n : ℕ) :
    (2 * n + 1).choose n ≡ n.choose (n / 2) [MOD 2] := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := 2) (n := 2 * n + 1) (k := n)
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  have h₁ : (1 : ℕ).choose (n % 2) = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  simpa only [hm, hd, h₁, one_mul] using h

private theorem power_of_odd_choose (n : ℕ) (h : ¬ 2 ∣ (2 * n + 1).choose n) :
    ∃ e : ℕ, n + 1 = 2 ^ e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0, by simp [hz]⟩
    have hh : ¬ 2 ∣ n.choose (n / 2) := by
      simpa only [(odd_choose_step n).dvd_iff (dvd_refl 2)] using h
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have heq : 2 * (n / 2) = n := by omega
      have hd := Nat.two_dvd_centralBinom_of_one_le (n := n / 2) (by omega)
      rw [Nat.centralBinom_eq_two_mul_choose, heq] at hd
      exact (hh hd).elim
    · have heq : 2 * (n / 2) + 1 = n := by omega
      obtain ⟨e, hpow⟩ := ih (n / 2) (by omega) (by rwa [heq])
      exact ⟨e + 1, by rw [pow_succ, ← hpow]; omega⟩

private theorem choose_as_catalan (n : ℕ) :
    (2 * n + 1).choose n = (2 * n + 1) * catalan n := by
  have h := Nat.choose_mul_succ_eq (2 * n) n
  rw [show 2 * n + 1 - n = n + 1 by omega,
    ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at h
  apply Nat.eq_of_mul_eq_mul_right (m := n + 1) (by omega)
  calc
    _ = ((n + 1) * catalan n) * (2 * n + 1) := h.symm
    _ = _ := by ring

theorem two_dvd_catalan_of_not_pow (n : ℕ) (h : ¬ ∃ e : ℕ, n + 1 = 2 ^ e) :
    2 ∣ catalan n := by
  by_contra hn
  apply h
  apply power_of_odd_choose
  rw [choose_as_catalan, Nat.Prime.dvd_mul Nat.prime_two]
  exact fun hh => hh.elim (by omega) hn

private theorem catalan_recurrence (m : ℕ) :
    (m + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
  have h := Nat.succ_mul_centralBinom_succ m
  rw [← succ_mul_catalan_eq_centralBinom (m + 1),
    ← succ_mul_catalan_eq_centralBinom m] at h
  apply Nat.eq_of_mul_eq_mul_left (n := m + 1) (by omega)
  simpa only [Nat.add_assoc, Nat.reduceAdd, mul_assoc, mul_left_comm, mul_comm] using h

/-- The left side is the registered OEIS A081767 membership predicate at `m+1`.
The right side is the divisibility predicate of Ford and Konyagin. -/
theorem shifted_term_iff (m : ℕ) (h : ¬ ∃ e : ℕ, m + 2 = 2 ^ e) :
    (m + 1) ^ 2 - 1 ∣ (2 * (m + 1)).choose (m + 1) ↔ m ∣ m.centralBinom := by
  obtain ⟨u, hu⟩ := two_dvd_catalan_of_not_pow (m + 1) h
  have hr := catalan_recurrence m
  rw [hu] at hr
  have heq : m * u + catalan (m + 1) = m * (2 * catalan m) + catalan m := by
    rw [hu]
    nlinarith [hr]
  have hc : catalan (m + 1) ≡ catalan m [MOD m] := by
    simpa [Nat.ModEq, Nat.add_mod] using congrArg (fun x => x % m) heq
  have hb : m.centralBinom ≡ catalan m [MOD m] := by
    rw [← succ_mul_catalan_eq_centralBinom, add_mul, one_mul]
    simp [Nat.ModEq, Nat.add_mod]
  have hf : (m + 1) ^ 2 - 1 = (m + 2) * m := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [hf, ← Nat.centralBinom_eq_two_mul_choose,
    ← succ_mul_catalan_eq_centralBinom (m + 1)]
  exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < m + 2)).trans
    ((hc.trans hb.symm).dvd_iff (dvd_refl m))

private theorem odd_choose_at_power (e n : ℕ) (h : n + 1 = 2 ^ e) :
    ¬ 2 ∣ (2 * n + 1).choose n := by
  induction e generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn]
  | succ e ih =>
    rw [pow_succ] at h
    have hlow : n / 2 + 1 = 2 ^ e := by omega
    have hn : 2 * (n / 2) + 1 = n := by omega
    rw [(odd_choose_step n).dvd_iff (dvd_refl 2)]
    simpa only [hn] using ih (n / 2) hlow

/-- The exceptional powers of two never give A081767 terms. -/
theorem shifted_term_iff_full (m : ℕ) :
    (m + 1) ^ 2 - 1 ∣ (2 * (m + 1)).choose (m + 1) ↔
      m ∣ m.centralBinom ∧ ¬ ∃ e : ℕ, m + 2 = 2 ^ e := by
  by_cases h : ∃ e : ℕ, m + 2 = 2 ^ e
  · obtain ⟨e, hp⟩ := h
    have hm : 2 ∣ m := by
      cases e with
      | zero => simp at hp
      | succ e => rw [pow_succ] at hp; omega
    have ho := odd_choose_at_power e (m + 1) hp
    rw [choose_as_catalan] at ho
    have hn : ¬ 2 ∣ catalan (m + 1) := fun hd => ho (dvd_mul_of_dvd_right hd _)
    have hf : (m + 1) ^ 2 - 1 = (m + 2) * m := by apply Nat.sub_eq_of_eq_add; ring
    rw [hf, ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom,
      Nat.mul_dvd_mul_iff_left (by omega : 0 < m + 2)]
    exact ⟨fun hd => (hn (hm.trans hd)).elim, fun hh => (hh.2 ⟨e, hp⟩).elim⟩
  · simpa only [not_false_eq_true, h, and_true] using shifted_term_iff m h

/-- Up to `X`, the difference between the two counting functions is bounded by
the number of possible exponents of powers of two up to `X+1`. Here
`Nat.count p t` counts the indices strictly below `t`. -/
theorem count_error (X : ℕ) :
    let A := fun k : ℕ => k ^ 2 - 1 ∣ (2 * k).choose k
    let B := fun m : ℕ => m ∣ m.centralBinom
    Nat.count A (X + 1) ≤ Nat.count B X ∧
      Nat.count B X - Nat.count A (X + 1) ≤ Nat.log 2 (X + 1) + 1 := by
  classical
  dsimp only
  rw [Nat.count_succ']
  simp only [Nat.mul_zero, Nat.choose_zero_right, zero_pow (by decide : 2 ≠ 0),
    Nat.zero_sub, zero_dvd_iff, Nat.one_ne_zero, if_false, Nat.add_zero]
  let s := (Finset.range X).filter fun m : ℕ => m ∣ m.centralBinom
  let t := (Finset.range X).filter fun m : ℕ =>
    (m + 1) ^ 2 - 1 ∣ (2 * (m + 1)).choose (m + 1)
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  change t.card ≤ s.card ∧ s.card - t.card ≤ Nat.log 2 (X + 1) + 1
  have hsub : t ⊆ s := by
    intro m hm
    obtain ⟨hx, ha⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hx, ((shifted_term_iff_full m).mp ha).1⟩
  refine ⟨Finset.card_le_card hsub, ?_⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  have hex {m : ℕ} (hm : m ∈ s \ t) : ∃ e : ℕ, m + 2 = 2 ^ e := by
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hx, hb⟩ := Finset.mem_filter.mp hs
    by_contra he
    exact ht (Finset.mem_filter.mpr ⟨hx, (shifted_term_iff_full m).mpr ⟨hb, he⟩⟩)
  have hlog {m : ℕ} (hm : m ∈ s \ t) : m + 2 = 2 ^ Nat.log 2 (m + 2) := by
    obtain ⟨e, he⟩ := hex hm
    rw [he, Nat.log_pow (by decide : 1 < 2)]
  calc
    _ ≤ (Finset.range (Nat.log 2 (X + 1) + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun m : ℕ => Nat.log 2 (m + 2))
      · intro m hm
        have hx := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1
        apply Finset.mem_range.mpr
        apply Nat.lt_succ_of_le
        apply Nat.le_log_of_pow_le (by decide : 1 < 2)
        rw [← hlog hm]
        omega
      · intro i hi j hj hij
        change Nat.log 2 (i + 2) = Nat.log 2 (j + 2) at hij
        have he : i + 2 = j + 2 := (hlog hi).trans ((congrArg (fun l : ℕ => 2 ^ l) hij).trans (hlog hj).symm)
        omega
    _ = _ := Finset.card_range _

end A081767Bridge
end

-- UpperDensity
section
open Filter
open scoped Topology

namespace A081767UpperDensity

private theorem succ_div_self :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply (show Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [add_div, div_self hne]

/-- A positive linear asymptotic for the one-based enumeration forces a
natural density. The finite-set case is excluded by the asymptotic itself. -/
theorem density_of_enumeration (p : ℕ → Prop) [DecidablePred p] {c : ℝ} (hc : 0 < c)
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (Nat.nth p (n - 1) : ℝ))
      (fun n : ℕ => c * n)) :
    Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 (1 / c)) := by
  obtain ⟨φ, hφ, heq⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp h
  have ha : Tendsto (fun n : ℕ => (Nat.nth p (n - 1) : ℝ) / n) atTop (𝓝 c) := by
    apply (show Tendsto (fun n => φ n * c) atTop (𝓝 c) by
      simpa using hφ.mul (tendsto_const_nhds (x := c))).congr'
    filter_upwards [heq, eventually_gt_atTop 0] with n he hn
    change (Nat.nth p (n - 1) : ℝ) = φ n * (c * n) at he
    rw [he, ← mul_assoc, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')]
  have hinf : (Set.ofPred p).Infinite := by
    by_contra! hf
    have hz : ∀ᶠ n : ℕ in atTop, (Nat.nth p (n - 1) : ℝ) / n = 0 := by
      filter_upwards [eventually_gt_atTop hf.toFinset.card] with n hn
      rw [Nat.nth_of_card_le hf (by omega)]
      simp
    exact hc.ne' (tendsto_nhds_unique ha (tendsto_const_nhds.congr' (hz.mono fun _ hn => hn.symm)))
  have hk : Tendsto (Nat.count p) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (Nat.nth p k)] with n hn
    exact (Nat.count_nth_of_infinite hinf k) ▸ (Nat.count_monotone p hn)
  have ha' : Tendsto (fun n : ℕ => (Nat.nth p n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 c) := by
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).mpr ha
  have hau : Tendsto (fun n : ℕ => (Nat.nth p n : ℝ) / n) atTop (𝓝 c) := by
    apply (show Tendsto (fun n : ℕ =>
      ((Nat.nth p n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / n)) atTop (𝓝 c) by
      simpa only [mul_one] using ha'.mul succ_div_self).congr'
    filter_upwards with n
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    exact div_mul_div_cancel₀ hne
  have hquot : Tendsto (fun n : ℕ => (n : ℝ) / (Nat.count p n : ℝ)) atTop (𝓝 c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ha.comp hk) (hau.comp hk)
    · filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
      change 0 < Nat.count p n at hn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (Nat.nth_lt_of_lt_count (by omega : Nat.count p n - 1 < Nat.count p n)).le)
        (Nat.cast_nonneg _)
    · filter_upwards with n
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_nth_count hinf n))
        (Nat.cast_nonneg _)
  simpa only [inv_div, one_div] using hquot.inv₀ hc.ne'

private abbrev B (m : ℕ) := m ∣ m.centralBinom
private abbrev A (k : ℕ) := k ^ 2 - 1 ∣ (2 * k).choose k

/-- The converse density transfer, with the same strict cutoff on both counts. -/
theorem central_density_of_registered {d : ℝ}
    (hA : Tendsto (fun n : ℕ => (Nat.count (fun k : ℕ => k ^ 2 - 1 ∣ (2 * k).choose k) n : ℝ) / n)
      atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (Nat.count (fun m : ℕ => m ∣ m.centralBinom) n : ℝ) / n)
      atTop (𝓝 d) := by
  have hf (n : ℕ) : Nat.count A n ≤ Nat.count B n ∧
      Nat.count B n ≤ Nat.count A n + Nat.log 2 n + 2 := by
    cases n with
    | zero => simp
    | succ n =>
      have he := A081767Bridge.count_error n
      change Nat.count A (n + 1) ≤ Nat.count B n ∧
        Nat.count B n - Nat.count A (n + 1) ≤ Nat.log 2 (n + 1) + 1 at he
      rw [Nat.count_succ B]
      split <;> omega
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => (Real.logb 2 n + 2) / n) atTop (𝓝 0) := by
    simpa [Real.logb, add_div, div_right_comm] using
      (hlog.div_const (Real.log 2)).add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  have hu : Tendsto (fun n : ℕ => (Nat.count A n : ℝ) / n + (Real.logb 2 n + 2) / n)
      atTop (𝓝 d) := by simpa only [add_zero] using hA.add herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hA hu
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hf n).1) (Nat.cast_nonneg n)
  · intro n
    change (Nat.count B n : ℝ) / n ≤ (Nat.count A n : ℝ) / n + (Real.logb 2 n + 2) / n
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hh : (Nat.count B n : ℝ) ≤ Nat.count A n + (Nat.log 2 n : ℝ) + 2 := by
      exact_mod_cast (hf n).2
    have hl : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb n 2
    linarith

/-- It suffices that the central-binomial counts exceed each positive
rational rate below one ninth infinitely often, even without a density limit. -/
theorem endpoint
    (hupper : ∀ r : ℚ, 0 < r → (r : ℝ) < 1 / 9 → ∃ᶠ n : ℕ in atTop,
      (r : ℝ) < (Nat.count (fun m : ℕ => m ∣ m.centralBinom) n : ℝ) / n) :
    ¬ (type_of% @OMA.S_oeis_a081767.main) := by
  rintro ⟨c, h9, _, hequiv⟩
  have hc : 0 < c := by linarith
  have ha := density_of_enumeration A hc hequiv
  have hb := central_density_of_registered ha
  have hlt : (1 : ℝ) / c < 1 / 9 := by
    exact one_div_lt_one_div_of_lt (by norm_num) h9
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hlt
  have hrpos : 0 < r := by
    exact_mod_cast ((one_div_pos.mpr hc).trans hr)
  exact hupper r hrpos hr' <|
    (hb.eventually (gt_mem_nhds hr)).mono fun n hn => not_lt.mpr hn.le

end A081767UpperDensity
end

-- RepeatedPrime
section
open Filter
open scoped Topology

namespace A081767RepeatedPrime

/-- The central binomial coefficient passes the first-power test at each prime
dividing the positive integer `m`. -/
abbrev firstPowers (m : ℕ) : Prop :=
  0 < m ∧ ∀ p ∈ m.primeFactors, p ∣ m.centralBinom

/-- A repeated prime factor of `m` fails its full divisibility test. -/
abbrev repeatedFailure (m : ℕ) : Prop :=
  ∃ p ∈ m.primeFactors, p ^ 2 ∣ m ∧ ¬ p ^ m.factorization p ∣ m.centralBinom

private abbrev largeSquare (Y m : ℕ) := 0 < m ∧ ∃ p ∈ m.primeFactors, Y < p ∧ p ^ 2 ∣ m

private theorem positive_multiples (d n : ℕ) (hd : 0 < d) :
    Nat.count (fun m => 0 < m ∧ d ∣ m) n ≤ n / d := by
  rw [Nat.count_eq_card_filter_range]
  calc
    _ ≤ (Finset.range (n / d)).card := by
      apply Finset.card_le_card_of_injOn (fun m => m / d - 1)
      · intro m hm
        obtain ⟨hx, hm0, hdm⟩ := Finset.mem_filter.mp hm
        have hle : m / d ≤ n / d := Nat.div_le_div_right (Finset.mem_range.mp hx).le
        have hpos := Nat.div_pos (Nat.le_of_dvd hm0 hdm) hd
        exact Finset.mem_range.mpr (show m / d - 1 < n / d by omega)
      · intro i hi j hj h
        obtain ⟨_, hi0, hdi⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, hj0, hdj⟩ := Finset.mem_filter.mp hj
        change i / d - 1 = j / d - 1 at h
        have hi' := Nat.div_pos (Nat.le_of_dvd hi0 hdi) hd
        have hj' := Nat.div_pos (Nat.le_of_dvd hj0 hdj) hd
        have he : i / d = j / d := by omega
        exact (Nat.div_mul_cancel hdi).symm.trans
          ((congrArg (fun x => x * d) he).trans (Nat.div_mul_cancel hdj))
    _ = _ := Finset.card_range _

private theorem reciprocal_squares (y : ℝ) (hy : 0 < y) (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (y + j + 1) ^ 2 ≤ 1 / y - 1 / (y + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy' : 0 < y + (n : ℝ) := by positivity
    have hs : 1 / (y + n + 1) ^ 2 ≤ 1 / (y + n) - 1 / (y + n + 1) := by
      field_simp
      nlinarith
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    linarith

/-- Uniform tail bound, with no additive error for any of the moduli. -/
theorem large_square_count (Y n : ℕ) (hY : 0 < Y) :
    (Nat.count (largeSquare Y) n : ℝ) ≤ n / (Y : ℝ) := by
  let T := fun j : ℕ => (Finset.range n).filter (fun m => 0 < m ∧ (Y + j + 1) ^ 2 ∣ m)
  have hsub : (Finset.range n).filter (largeSquare Y) ⊆ (Finset.range n).biUnion T := by
    intro m hm
    obtain ⟨hmn, hm0, p, hp, hYp, hpm⟩ := Finset.mem_filter.mp hm
    have hle := Nat.le_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
    have hj : Y + (p - Y - 1) + 1 = p := by omega
    refine Finset.mem_biUnion.mpr ⟨p - Y - 1, Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hmn
      omega), Finset.mem_filter.mpr ⟨hmn, hm0, by simpa [hj] using hpm⟩⟩
  have hnat : Nat.count (largeSquare Y) n ≤ ∑ j ∈ Finset.range n, (T j).card := by
    rw [Nat.count_eq_card_filter_range]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ j ∈ Finset.range n, ((T j).card : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ j ∈ Finset.range n, (n : ℝ) * (1 / ((Y : ℝ) + j + 1) ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      let d := (Y + j + 1) ^ 2
      have hd : 0 < d := by dsimp [d]; positivity
      have hm := positive_multiples d n hd
      rw [Nat.count_eq_card_filter_range] at hm
      have hr : ((T j).card : ℝ) ≤ (n : ℝ) / d := by
        apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
        exact_mod_cast (Nat.mul_le_mul_right d hm).trans (Nat.div_mul_le_self n d)
      simpa [d, div_eq_mul_inv] using hr
    _ = (n : ℝ) * ∑ j ∈ Finset.range n, (1 / ((Y : ℝ) + j + 1) ^ 2) := (Finset.mul_sum ..).symm
    _ ≤ (n : ℝ) * (1 / (Y : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hs := reciprocal_squares (Y : ℝ) (Nat.cast_pos.mpr hY) n
      have hpos : 0 ≤ 1 / ((Y : ℝ) + n) := by positivity
      linarith
    _ = _ := by simp [div_eq_mul_inv]

private theorem count_split {R P Q : ℕ → Prop} [DecidablePred R] [DecidablePred P] [DecidablePred Q]
    (h : ∀ n, R n → P n ∨ Q n) (n : ℕ) : Nat.count R n ≤ Nat.count P n + Nat.count Q n := by
  have hh := Nat.count_mono_left (p := R) (q := fun m => P m ∨ Q m) (n := n) (fun m _ => h m)
  simp only [Nat.count_eq_card_filter_range, Finset.filter_or] at hh ⊢
  exact hh.trans (Finset.card_union_le _ _)

/-- Repeated prime-power obstructions, over all primes simultaneously, have
natural density zero. -/
theorem repeated_failure_density :
    Tendsto (fun n : ℕ => (Nat.count repeatedFailure n : ℝ) / n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards with n
    exact hx.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro ε hε
    have hy := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (by linarith : 0 < ε / 2))
    obtain ⟨Y, hY, hεY⟩ := ((eventually_gt_atTop (0 : ℕ)).and hy).exists
    let S := (Finset.range (Y + 1)).filter Nat.Prime
    let P := fun m : ℕ => ∃ p ∈ S, ¬ p ^ m.factorization p ∣ m.centralBinom
    have hsmall := A081767FixedPrime.finite_prime_obstructions S
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have hbound (n : ℕ) : Nat.count repeatedFailure n ≤ Nat.count P n + Nat.count (largeSquare Y) n := by
      apply count_split
      rintro m ⟨p, hp, hpow, hbad⟩
      by_cases h : p ≤ Y
      · exact Or.inl ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          Nat.prime_of_mem_primeFactors hp⟩, hbad⟩
      · exact Or.inr ⟨Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2,
          p, hp, by omega, hpow⟩
    filter_upwards [hsmall.eventually (gt_mem_nhds (by linarith : 0 < ε / 2)),
      eventually_gt_atTop 0] with n hn hn0
    change (Nat.count P n : ℝ) / n < ε / 2 at hn
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hg := large_square_count Y n hY
    have hb : (Nat.count repeatedFailure n : ℝ) ≤ Nat.count P n + (Nat.count (largeSquare Y) n : ℝ) :=
      by exact_mod_cast hbound n
    calc
      _ ≤ ((Nat.count P n : ℝ) + n / (Y : ℝ)) / n :=
        div_le_div_of_nonneg_right (hb.trans (add_le_add_right hg _)) hnR.le
      _ = (Nat.count P n : ℝ) / n + 1 / Y := by field_simp
      _ < ε := by linarith

theorem firstPowers_iff_radical (m : ℕ) : firstPowers m ↔
    0 < m ∧ UniqueFactorizationMonoid.radical m ∣ m.centralBinom := by
  rw [Nat.radical_dvd_iff (Nat.centralBinom_ne_zero m)]
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun p hp => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      h p hp, Nat.centralBinom_ne_zero _⟩⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun p hp => Nat.dvd_of_mem_primeFactors (h hp)⟩

private abbrev exactDivisor (m : ℕ) := m ∣ m.centralBinom

private theorem first_of_exact (m : ℕ) (h : exactDivisor m) : firstPowers m := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp [exactDivisor] at h
  exact ⟨Nat.pos_of_ne_zero hm, fun p hp => (Nat.dvd_of_mem_primeFactors hp).trans h⟩

private theorem first_splits (m : ℕ) (hm : firstPowers m) :
    exactDivisor m ∨ repeatedFailure m := by
  by_cases hh : repeatedFailure m
  · exact Or.inr hh
  left
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpm
  by_cases hk : k = 0
  · simp [hk]
  have hpdvd : p ∣ m := (dvd_pow_self p hk).trans hpm
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hm.1.ne'⟩
  by_cases hk1 : k = 1
  · simpa [hk1] using hm.2 p hmem
  have hk2 : 2 ≤ k := by omega
  have hexp := (hp.pow_dvd_iff_le_factorization hm.1.ne').mp hpm
  have hfull : p ^ m.factorization p ∣ m.centralBinom := by
    by_contra hh'
    exact hh ⟨p, hmem, (pow_dvd_pow p hk2).trans hpm, hh'⟩
  exact (pow_dvd_pow p hexp).trans hfull

/-- The difference of the normalized positive radical-divisor and full
divisor counts tends to zero. -/
theorem radical_count_gap :
    Tendsto (fun n : ℕ => (Nat.count firstPowers n : ℝ) / n -
      (Nat.count (fun m : ℕ => m ∣ m.centralBinom) n : ℝ) / n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds repeated_failure_density
  · intro n
    have hle : Nat.count exactDivisor n ≤ Nat.count firstPowers n :=
      Nat.count_mono_left (fun m _ => first_of_exact m)
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _))
  · intro n
    change (Nat.count firstPowers n : ℝ) / n - (Nat.count exactDivisor n : ℝ) / n ≤
      (Nat.count repeatedFailure n : ℝ) / n
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast count_split first_splits n

/-- First-power pass counts have the same density as central-binomial divisors
whenever the latter have a density. -/
theorem first_power_density_of_central {d : ℝ}
    (hb : Tendsto (fun n : ℕ => (Nat.count (fun m : ℕ => m ∣ m.centralBinom) n : ℝ) / n)
      atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (Nat.count firstPowers n : ℝ) / n) atTop (𝓝 d) := by
  simpa only [sub_add_cancel, zero_add] using radical_count_gap.add hb

/-- The registered slope conjecture is disproved if the first-power pass
counts frequently exceed every positive rational rate less than one ninth. -/
theorem first_power_endpoint
    (hupper : ∀ r : ℚ, 0 < r → (r : ℝ) < 1 / 9 → ∃ᶠ n : ℕ in atTop,
      (r : ℝ) < (Nat.count firstPowers n : ℝ) / n) :
    ¬ (type_of% @OMA.S_oeis_a081767.main) := by
  rintro ⟨c, h9, _, hequiv⟩
  have hc : 0 < c := by linarith
  have ha := A081767UpperDensity.density_of_enumeration
    (fun k : ℕ => k ^ 2 - 1 ∣ (2 * k).choose k) hc hequiv
  have hb := A081767UpperDensity.central_density_of_registered ha
  have hrad := first_power_density_of_central hb
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn
    (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 9) h9)
  have hrpos : 0 < r := by exact_mod_cast ((one_div_pos.mpr hc).trans hr)
  exact hupper r hrpos hr' <| (hrad.eventually (gt_mem_nhds hr)).mono fun n hn => not_lt.mpr hn.le

end A081767RepeatedPrime
end

-- PrimeSieve
section
open Filter
open scoped Topology

namespace A081767PrimeSieve

/-- Prime divisors missing from the central binomial coefficient. -/
def badPrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => ¬ p ∣ n.centralBinom

theorem no_bad_primes {n : ℕ} (hn : n ≠ 0) :
    badPrimes n = ∅ ↔ A081767RepeatedPrime.firstPowers n := by
  simp [badPrimes, Finset.filter_eq_empty_iff, A081767RepeatedPrime.firstPowers,
    Nat.pos_of_ne_zero hn]

/-- Number of pairs of bad primes containing the chosen center. -/
def starPairs (n center : ℕ) : ℕ :=
  if center ∈ badPrimes n then ((badPrimes n).erase center).card else 0

/-- Each score is a pointwise lower bound on the divisibility indicator.
The term at zero follows the convention for natural-number divisibility. -/
def score (n center : ℕ) : ℤ :=
  if n = 0 then 0 else 1 - ((badPrimes n).card : ℤ) + starPairs n center

theorem score_le (n center : ℕ) :
    score n center ≤ (if A081767RepeatedPrime.firstPowers n then (1 : ℤ) else 0) := by
  by_cases hn : n = 0
  · subst n
    simp [score, A081767RepeatedPrime.firstPowers]
  by_cases he : badPrimes n = ∅
  · rw [if_pos ((no_bad_primes hn).mp he)]
    simp [score, starPairs, hn, he]
  have hnot : ¬ A081767RepeatedPrime.firstPowers n := fun h => he ((no_bad_primes hn).mpr h)
  have hpos : 0 < (badPrimes n).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  by_cases hroot : center ∈ badPrimes n
  · have hc := Finset.card_erase_of_mem hroot
    simp only [score, starPairs, if_neg hn, if_neg hnot, if_pos hroot]
    omega
  · simp only [score, starPairs, if_neg hn, if_neg hnot, if_neg hroot]
    omega

/-- Finite sieve, valid on any interval. -/
theorem finite_bound {A B : ℕ} (hab : A ≤ B) (root : ℕ → ℕ) :
    ∑ n ∈ Finset.Ico A B, score n (root n) ≤
      (Nat.count A081767RepeatedPrime.firstPowers B : ℤ) -
        Nat.count A081767RepeatedPrime.firstPowers A := by
  calc
    _ ≤ ∑ n ∈ Finset.Ico A B, if A081767RepeatedPrime.firstPowers n then (1 : ℤ) else 0 :=
      Finset.sum_le_sum fun n _ => score_le n _
    _ = _ := by simp only [Finset.sum_Ico_eq_sub _ hab, Finset.sum_boole,
      Nat.count_eq_card_filter_range]

/-- A natural density forces the same average on dyadic intervals. -/
theorem dyadic_limit (p : ℕ → Prop) [DecidablePred p] {d : ℝ}
    (hd : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => ((Nat.count p (2*n) : ℝ) - Nat.count p n) / n) atTop (𝓝 d) := by
  have h₂ : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    (show StrictMono (fun n : ℕ => 2*n) from fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)).tendsto_atTop
  have h := ((hd.comp h₂).const_mul 2).sub hd
  have he : (2 : ℝ)*d-d=d := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 2 * ((Nat.count p (2*n) : ℝ) / ((2*n : ℕ) : ℝ)) - (Nat.count p n : ℝ)/n = _
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

/-- A lower bound on just the dyadic sieve averages, allowing any choice of
center, suffices for the exact registered disproof. -/
theorem disproof_of_star (root : ℕ → ℕ)
    (hs : ∀ r : ℚ, 0 < r → (r : ℝ) < 1 / 9 → ∃ᶠ N : ℕ in atTop,
      (r : ℝ) < ((∑ n ∈ Finset.Ico N (2*N), score n (root n) : ℤ) : ℝ) / N) :
    ¬ (type_of% @OMA.S_oeis_a081767.main) := by
  rintro ⟨c, h9, _, h⟩
  have hc : 0 < c := by linarith
  have hA := A081767UpperDensity.density_of_enumeration
    (fun k : ℕ => k^2-1 ∣ (2*k).choose k) hc h
  have hB := A081767UpperDensity.central_density_of_registered hA
  have hD := dyadic_limit _ (A081767RepeatedPrime.first_power_density_of_central hB)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn
    (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<9) h9)
  have hpos : (0 : ℚ) < r := by exact_mod_cast ((one_div_pos.mpr hc).trans hr)
  apply hs r hpos hr'
  filter_upwards [hD.eventually (gt_mem_nhds hr)] with n hn
  have hb := finite_bound (A := n) (B := 2*n) (by omega) root
  have hR : ((∑ j ∈ Finset.Ico n (2*n), score j (root j) : ℤ) : ℝ) ≤
      (Nat.count A081767RepeatedPrime.firstPowers (2*n) : ℝ) -
      Nat.count A081767RepeatedPrime.firstPowers n := by exact_mod_cast hb
  exact (not_lt_of_ge ((div_le_div_of_nonneg_right hR (Nat.cast_nonneg _)).trans hn.le))

end A081767PrimeSieve
end

-- SingleMoment
section
open Filter Finset
open scoped Topology

namespace A081767SingleMoment

noncomputable section

private abbrev low (p d n : ℕ) := ∀ j < d, n / p^j % p < (p+1)/2
private abbrev mask (p d n : ℕ) := n % p < 1 ∧ low p d (n / p)
abbrev fails (p n : ℕ) := p ∣ n ∧ ¬ p ∣ n.centralBinom

private theorem split_digit (p w h : ℕ) (hp : 0 < p) (hh : h ≤ p)
    (P : ℕ → Prop) [DecidablePred P] :
    Nat.count (fun n => n%p < h ∧ P (n/p)) (w*p) = Nat.count P w * h := by
  simp only [Nat.count_eq_card_filter_range]
  let T := ((range w).filter P).product (range h)
  have hT : T.card = ((range w).filter P).card * h := by simp [T]
  rw [← hT]
  apply Finset.card_bij' (fun n _ => (n / p,n % p)) (fun z _ => z.1*p+z.2)
  · intro n hn
    obtain ⟨hx, hrem, hP⟩ := mem_filter.mp hn
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr
      (mem_range.mp hx)), hP⟩, mem_range.mpr hrem⟩
  · rintro ⟨q,r⟩ hz
    obtain ⟨hq, hr⟩ := mem_product.mp hz
    obtain ⟨hq', hP⟩ := mem_filter.mp hq
    have hqw := mem_range.mp hq'
    have hrh := mem_range.mp hr
    have hrp := hrh.trans_le hh
    have hd : (q*p+r)/p = q := by simp [Nat.add_comm, Nat.add_mul_div_right, hp, Nat.div_eq_of_lt hrp]
    have hm : (q*p+r)%p = r := by simp [Nat.add_comm, Nat.mod_eq_of_lt hrp]
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, by simpa only [hm, hd] using And.intro hrh hP⟩
    calc
      q*p + r < (q+1)*p := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ w*p := Nat.mul_le_mul_right _ hqw
  · intro n _
    simpa only [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div n p
  · rintro ⟨q,r⟩ hz
    have hr := (mem_range.mp (mem_product.mp hz).2).trans_le hh
    simp [Nat.add_comm, Nat.add_mul_div_right, hp, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

private theorem low_succ (p d n : ℕ) :
    low p (d+1) n ↔ n%p < (p+1)/2 ∧ low p d (n/p) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    intro j hj
    simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using h (j+1) (by omega)
  · rintro ⟨h0, hs⟩ j hj
    cases j with
    | zero => simpa
    | succ j => simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hs j (by omega)

private theorem low_count (p d : ℕ) (hp : 0 < p) :
    Nat.count (low p d) (p^d) = ((p+1)/2)^d := by
  induction d with
  | zero => simp [low, Nat.count_one]
  | succ d ih =>
    have he (t : ℕ) : Nat.count (low p (d+1)) t =
        Nat.count (fun n => n%p < (p+1)/2 ∧ low p d (n/p)) t := by
      apply Nat.le_antisymm <;> apply Nat.count_mono_left
      · intro n _; exact (low_succ p d n).mp
      · intro n _; exact (low_succ p d n).mpr
    rw [pow_succ, he, split_digit p _ _ hp (by omega), ih, pow_succ]

private theorem mask_count (p d : ℕ) (hp : 0 < p) :
    Nat.count (mask p d) (p^(d+1)) = ((p+1)/2)^d := by
  rw [pow_succ, split_digit p _ 1 hp hp, low_count p d hp, mul_one]

private theorem digit_mod (p d n j : ℕ) (hj : j < d) :
    (n % p^d) / p^j % p = n / p^j % p := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self n, ← pow_succ,
    Nat.mod_mod_of_dvd n (pow_dvd_pow p hj)]

private theorem mask_mod (p d n : ℕ) : mask p d (n%(p^(d+1))) ↔ mask p d n := by
  have hp : p ∣ p^(d+1) := dvd_pow_self p (by omega)
  unfold mask
  rw [Nat.mod_mod_of_dvd n hp]
  apply and_congr_right
  intro _
  unfold low
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ', digit_mod p _ _ _ (by omega)]

private theorem periodic_prefix (P : ℕ → Prop) [DecidablePred P] (q : ℕ) (hq : 0 < q)
    (hP : ∀ n, P (n%q) ↔ P n) (n : ℕ) :
    |(Nat.count P n : ℝ) - (n : ℝ) * Nat.count P q / q| ≤ Nat.count P q := by
  have hmul (k : ℕ) : Nat.count P (k*q) = k * Nat.count P q := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.count_add, ih, Nat.succ_mul]
      congr 2
      funext m
      apply propext
      exact (hP (k*q+m)).symm.trans (by simpa [Nat.add_comm] using hP m)
  have he := Nat.mod_add_div n q
  have hl : n/q*q ≤ n := Nat.div_mul_le_self _ _
  have hu : n ≤ (n/q+1)*q := by
    have := Nat.mod_lt n hq
    rw [add_mul,one_mul,mul_comm (n/q) q]
    omega
  have hcl := Nat.count_monotone P hl
  have hcu := Nat.count_monotone P hu
  rw [hmul] at hcl hcu
  have h1 : (↑(n/q) : ℝ) * Nat.count P q ≤ Nat.count P n := by exact_mod_cast hcl
  have h2 : (Nat.count P n : ℝ) ≤ ((↑(n/q) : ℝ)+1) * Nat.count P q := by exact_mod_cast hcu
  have hqR := Nat.cast_pos (α := ℝ).mpr hq
  have h3 : (↑(n/q) : ℝ) ≤ (n : ℝ)/q :=
    (le_div_iff₀ hqR).mpr (by exact_mod_cast hl)
  have h4 : (n : ℝ)/q ≤ (↑(n/q) : ℝ)+1 :=
    (div_le_iff₀ hqR).mpr (by exact_mod_cast hu)
  have hl' := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) (Nat.count P q))
  have hu' := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (Nat.count P q))
  rw [mul_div_right_comm, abs_le]
  constructor <;> nlinarith

private theorem mask_iff_fails {p d n : ℕ} (hp : p.Prime) (hn : 2*n < p^(d+2)) :
    mask p d n ↔ fails p n := by
  have hdiv : n % p < 1 ↔ p ∣ n := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  unfold mask fails
  rw [hdiv]
  apply and_congr_right
  intro hpn
  have hnp : p * (n / p) = n := by simpa [mul_comm] using Nat.div_mul_cancel hpn
  rw [← hnp] at hn ⊢
  rw [A081767SmallPrimeTail.strip_prime p _ hp, A081767SmallPrimeTail.no_carry_iff p _ hp]
  rw [hnp]
  constructor
  · intro h j
    by_cases hj : j < d
    · have hh := h j hj
      omega
    · have hpow : p^(d+2) ≤ p^(j+2) := Nat.pow_le_pow_right hp.pos (by omega)
      have hz := Nat.div_mul_le_self (n/p) (p^j)
      have hz' := Nat.mod_le (n/p/p^j) p
      by_contra! hf
      have hle := Nat.mul_le_mul_left (p*p^j) (hf.trans (Nat.mul_le_mul_left 2 hz'))
      rw [show p^(j+2) = (p*p^j)*p by ring] at hpow
      nlinarith [Nat.mul_le_mul_left p hz]
  · intro h j hj
    have := h j
    omega

/-- Prefix discrepancy in the range where all digits above the first `d`
are automatically carry-free. Divisibility by `p` is imposed on the index. -/
theorem prefix_discrepancy (p d N : ℕ) (hp : p.Prime) (hN : 2*N ≤ p^(d+2)) :
    |(Nat.count (fails p) N : ℝ) -
      (N : ℝ) * ((↑((p+1)/2) : ℝ)^d) / (p : ℝ)^(d+1)| ≤ ((↑((p+1)/2) : ℝ)^d) := by
  have he : Nat.count (fails p) N = Nat.count (mask p d) N := by
    apply Nat.le_antisymm <;> apply Nat.count_mono_left
    · intro n hn; exact (mask_iff_fails hp (by omega : 2*n < p^(d+2))).mpr
    · intro n hn; exact (mask_iff_fails hp (by omega : 2*n < p^(d+2))).mp
  have hb := periodic_prefix (mask p d) (p^(d+1)) (pow_pos hp.pos _) (mask_mod p d) N
  simpa only [he, mask_count p d hp.pos, Nat.cast_pow] using hb

/-- The count on the dyadic interval `(X,2X]` for a specified prime. -/
def dyadicCount (p X : ℕ) : ℝ :=
  (Nat.count (fails p) (2*X+1) : ℝ) - Nat.count (fails p) (X+1)

private abbrev digitRatio (p : ℕ) : ℝ := ((↑((p+1)/2) : ℝ) / p)

theorem dyadic_discrepancy (p d X : ℕ) (hp : p.Prime) (hX : 4*X+2 ≤ p^(d+2)) :
    |dyadicCount p X - (X : ℝ) * (digitRatio p)^d / p| ≤ 2 * ((↑((p+1)/2) : ℝ)^d) := by
  have h₁ := prefix_discrepancy p d (X+1) hp (by omega)
  have h₂ := prefix_discrepancy p d (2*X+1) hp (by omega)
  set H : ℝ := ((↑((p+1)/2) : ℝ)^d)
  have hd : ((X : ℝ) * digitRatio p ^d / p) =
      ((↑(2*X+1 : ℕ) : ℝ)*H/(p:ℝ)^(d+1) - (↑(X+1 : ℕ):ℝ)*H/(p:ℝ)^(d+1)) := by
    dsimp [H, digitRatio]
    push_cast
    rw [div_pow,pow_succ]
    ring
  rw [hd,dyadicCount,abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith

private theorem ratio_error (p d : ℕ) (hp : p.Prime) :
    (1/2 : ℝ)^d ≤ digitRatio p ^ d ∧ digitRatio p ^d ≤ (1/2 : ℝ)^d + (d : ℝ)/p := by
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hh (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (δ : ℝ) (hδ : v-u ≤ δ) :
      v^d - u^d ≤ (d:ℝ)*δ := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h₁ : 0 ≤ v^d-u^d := sub_nonneg.mpr (pow_le_pow_left₀ hu huv _)
      have h2 : v * (v^d-u^d) ≤ (v^d-u^d) := mul_le_of_le_one_left h₁ hv
      have hu1 : u^d ≤ 1 := pow_le_one₀ hu (huv.trans hv)
      have h3 := mul_le_mul_of_nonneg_right hu1 (sub_nonneg.mpr huv)
      rw [Nat.cast_succ,pow_succ,pow_succ]
      nlinarith
  have hlo : (1/2 : ℝ) ≤ digitRatio p := by
    apply (le_div_iff₀ hpR).mpr
    have he : (p : ℝ) ≤ 2 * (↑((p+1)/2) : ℝ) := by exact_mod_cast (by omega : p ≤ 2*((p+1)/2))
    linarith
  have hhi : digitRatio p ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast (by omega : (p+1)/2 ≤ p))
  have hdelta : digitRatio p - 1/2 ≤ 1/p := by
    have he : 2*(↑((p+1)/2) : ℝ) ≤ p+1 := by exact_mod_cast (by omega : 2*((p+1)/2) ≤ p+1)
    dsimp [digitRatio]
    field_simp
    linarith
  exact ⟨pow_le_pow_left₀ (by norm_num) hlo _, by
    have := hh (1/2) (digitRatio p) (by norm_num) hlo hhi (1/p) hdelta
    simpa only [mul_one_div] using (sub_le_iff_le_add.mp this).trans_eq (add_comm ..)⟩

private theorem scaled_error (p d X : ℕ) (hp : p.Prime) (hX : 0 < X) (hcut : 4*X+2 ≤ p^(d+2))
    {L T : ℝ} (hL : 0 < L) (hLp : L ≤ p) (hT : (p:ℝ)^(d+1) / X ≤ T) :
    |dyadicCount p X / X - (1/2 : ℝ)^d * (1/p)| ≤ (2*T + d/L) * (1/p) := by
  have hXR := Nat.cast_pos (α := ℝ).mpr hX
  have hpR := Nat.cast_pos (α := ℝ).mpr hp.pos
  have he := dyadic_discrepancy p d X hp hcut
  have hhp : (↑((p+1)/2):ℝ)^d ≤ (p:ℝ)^d := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (by omega : (p+1)/2 ≤ p)
  have hE : 2 * (↑((p+1)/2):ℝ)^d / X ≤ (2*T)/p := by
    apply (div_le_div_iff₀ hXR hpR).mpr
    have hu := (div_le_iff₀ hXR).mp hT
    rw [pow_succ] at hu
    nlinarith [mul_le_mul_of_nonneg_right hhp hpR.le]
  have he' : |dyadicCount p X / X - (digitRatio p)^d / p| ≤ (2*T)/p := by
    rw [show dyadicCount p X / X - (digitRatio p)^d / p =
      (dyadicCount p X - (X : ℝ)*(digitRatio p)^d/p)/X by field_simp]
    rw [abs_div,abs_of_pos hXR]
    exact (div_le_div_of_nonneg_right he hXR.le).trans hE
  obtain ⟨hrl, hru⟩ := ratio_error p d hp
  have hR : (digitRatio p)^d - (1/2 : ℝ)^d ≤ d/L := by
    exact (by linarith : (digitRatio p)^d - (1/2 : ℝ)^d ≤ d/p).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL hLp)
  have hr : |(digitRatio p)^d/p - (1/2 : ℝ)^d/p| ≤ (d/L)/p := by
    rw [← sub_div,abs_div,abs_of_pos hpR,abs_of_nonneg (sub_nonneg.mpr hrl)]
    exact div_le_div_of_nonneg_right hR hpR.le
  simpa only [mul_one_div,add_div] using (abs_sub_le (dyadicCount p X / X)
    ((digitRatio p)^d/p) ((1/2 : ℝ)^d/p)).trans (add_le_add he' hr)

def band (a b : ℝ) (X : ℕ) := (Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊).filter Nat.Prime

/-- Normalized first moment over primes on a compact logarithmic interval. -/
def bandMoment (a b : ℝ) (X : ℕ) := ∑ p ∈ band a b X, dyadicCount p X / X

private abbrev H (a b : ℝ) (X : ℕ) := ∑ p ∈ band a b X, (1:ℝ)/p

private theorem band_error (d : ℕ) {a b : ℝ} (_ha : 0 < a)
    (hal : 1 < a*((d:ℝ)+2)) :
    ∀ᶠ X : ℕ in atTop,
      |bandMoment a b X - (1/2 : ℝ)^d * H a b X| ≤
        (2*(X:ℝ)^(b*((d:ℝ)+1)-1) + d/(X:ℝ)^a) * H a b X := by
  have hl := (tendsto_rpow_atTop (by linarith : 0 < a*((d:ℝ)+2)-1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop (6:ℝ))] with X hX hG
  change 6 ≤ (X:ℝ)^(a*((d:ℝ)+2)-1) at hG
  have hxR : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hT : ((X:ℝ)^b)^(d+1) / X = (X:ℝ)^(b*((d:ℝ)+1)-1) := by
    rw [Real.rpow_sub hxR,Real.rpow_one,show (d:ℝ)+1 = (↑(d+1:ℕ):ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hxR.le]
  have hG' : 4*(X:ℝ)+2 ≤ ((X:ℝ)^a)^(d+2) := by
    rw [Real.rpow_sub hxR,Real.rpow_one] at hG
    have hh := (le_div_iff₀ hxR).mp hG
    rw [show (d:ℝ)+2 = (↑(d+2:ℕ):ℝ) by push_cast; ring,Real.rpow_mul_natCast hxR.le] at hh
    linarith
  unfold bandMoment
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpI, hprime⟩ := mem_filter.mp hp
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hpI
  have hpl := (Nat.floor_lt' hprime.ne_zero).mp hlo
  have hpu : (p:ℝ) ≤ (X:ℝ)^b := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (Real.rpow_nonneg hxR.le b))
  have hcut : 4*X+2 ≤ p^(d+2) := by
    exact_mod_cast hG'.trans (pow_le_pow_left₀ (Real.rpow_nonneg hxR.le a) hpl.le _)
  exact scaled_error p d X hprime hX hcut (Real.rpow_pos_of_pos hxR a) hpl.le
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg p) hpu _) hxR.le).trans_eq hT)

/-- A fixed compact band strictly inside the regime where exactly `d` digits
are tested has limiting first moment `2^(-d) log(b/a)`. -/
theorem band_first_moment (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hal : 1 < a*((d:ℝ)+2)) (hbu : b*((d:ℝ)+1) < 1) :
    Tendsto (bandMoment a b) atTop (𝓝 ((1/2 : ℝ)^d * Real.log (b/a))) := by
  have hH : Tendsto (H a b) atTop (𝓝 (Real.log (b/a))) :=
    (A081767PrimeHarmonic.prime_harmonic_interval ha hab).comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun X : ℕ => (X:ℝ)^(b*((d:ℝ)+1)-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - b*((d:ℝ)+1))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, neg_sub] using h
  have h₂ : Tendsto (fun X : ℕ => (d:ℝ)/(X:ℝ)^a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have hz : Tendsto (fun X : ℕ =>
      (2*(X:ℝ)^(b*((d:ℝ)+1)-1) + d/(X:ℝ)^a) * H a b X) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, zero_mul] using ((h₁.const_mul 2).add h₂).mul hH
  have hdiff : Tendsto (fun X : ℕ => bandMoment a b X - (1/2 : ℝ)^d * H a b X) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using band_error d ha hal (b := b)) hz
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hH.const_mul ((1/2:ℝ)^d))

theorem dyadicCount_eq_card (p X : ℕ) :
    dyadicCount p X = (((Ioc X (2*X)).filter (fails p)).card : ℝ) := by
  let S := (range (X+1)).filter (fails p)
  let T := (range (2*X+1)).filter (fails p)
  have hs : S ⊆ T := by
    intro n hn
    obtain ⟨hx,hp⟩ := mem_filter.mp hn
    have := mem_range.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  have heq : T \ S = (Ioc X (2*X)).filter (fails p) := by
    apply Finset.ext
    intro n
    rw [Finset.mem_sdiff]
    simp only [T,S,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc]
    by_cases h : fails p n
    · simp [h]; omega
    · simp [h]
  unfold dyadicCount
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,
    ← heq,Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs)]

private theorem cap (p X : ℕ) (hp : 0 < p) (hX : 0 < X) :
    0 ≤ dyadicCount p X / X ∧ dyadicCount p X / X ≤ 2*(1/p) := by
  rw [dyadicCount_eq_card]
  refine ⟨by positivity, ?_⟩
  have hsub : ((Ioc X (2*X)).filter (fails p)) ⊆ ((Ioc 0 (2*X)).filter (fun m => p ∣ m)) := by
    intro n hn
    obtain ⟨hx, hd, _⟩ := mem_filter.mp hn
    obtain ⟨hm, hu⟩ := mem_Ioc.mp hx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,hd⟩
  have h := Finset.card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h
  have hh := (Nat.mul_le_mul_right p h).trans (Nat.div_mul_le_self (2*X) p)
  have hXR := Nat.cast_pos (α := ℝ).mpr hX
  have hpR := Nat.cast_pos (α := ℝ).mpr hp
  rw [mul_one_div, div_le_div_iff₀ hXR hpR]
  exact_mod_cast hh

theorem band_cap (a b : ℝ) (X : ℕ) (hX : 0 < X) :
    0 ≤ bandMoment a b X ∧ bandMoment a b X ≤ 2 * H a b X := by
  refine ⟨sum_nonneg (fun p h => (cap p X (mem_filter.mp h).2.pos hX).1), ?_⟩
  rw [bandMoment,H,mul_sum]
  exact sum_le_sum fun p h => (cap p X (mem_filter.mp h).2.pos hX).2

theorem bandMoment_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {X : ℕ} (hX : 1 ≤ X) :
    bandMoment a b X + bandMoment b c X = bandMoment a c X := by
  simp only [bandMoment,band,sum_filter]
  apply sum_Ioc_consecutive
  · exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hab)
  · exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hbc)

/-- The endpoints contribute zero in the limit, including the reciprocal
integers at which the number of digits changes. -/
theorem closed_band_first_moment (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hal : 1 ≤ a*((d:ℝ)+2)) (hbu : b*((d:ℝ)+1) ≤ 1) :
    Tendsto (bandMoment a b) atTop (𝓝 ((1/2 : ℝ)^d * Real.log (b/a))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let t := min ((b-a)/4) (ε*a/32)
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  have ht₁ : t ≤ (b-a)/4 := min_le_left .. 
  have ht₂ : t ≤ ε*a/32 := min_le_right ..
  let u := a+t
  let v := b-t
  have hau : a < u := by dsimp [u]; linarith
  have huv : u ≤ v := by dsimp [u,v]; linarith
  have hvb : v < b := by dsimp [v]; linarith
  have hu : 0 < u := ha.trans hau
  have hv : 0 < v := hu.trans_le huv
  have hb : 0 < b := hv.trans hvb
  have hl : 1 < u*((d:ℝ)+2) := hal.trans_lt (mul_lt_mul_of_pos_right hau (by positivity))
  have hr : v*((d:ℝ)+1) < 1 := (mul_lt_mul_of_pos_right hvb (by positivity)).trans_le hbu
  have mid := band_first_moment d hu huv hl hr
  have hLeft : Tendsto (H a u) atTop (𝓝 (Real.log (u/a))) :=
    (A081767PrimeHarmonic.prime_harmonic_interval ha hau.le).comp tendsto_natCast_atTop_atTop
  have hRight : Tendsto (H v b) atTop (𝓝 (Real.log (b/v))) :=
    (A081767PrimeHarmonic.prime_harmonic_interval hv hvb.le).comp tendsto_natCast_atTop_atTop
  have he₁ : Real.log (u/a) ≤ ε/32 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu ha)
    have ht' : u/a - 1 ≤ ε/32 := by
      apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ ha).mpr
      dsimp [u]
      nlinarith
    exact h.trans ht'
  have he₂ : Real.log (b/v) ≤ ε/32 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb hv)
    apply h.trans
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hv).mpr
    have hva := hau.le.trans huv
    have hvb' : b = v+t := by dsimp [v]; ring
    nlinarith [mul_le_mul_of_nonneg_left hva he.le]
  have hlog : Real.log (b/a) - Real.log (v/u) = Real.log (u/a) + Real.log (b/v) := by
    rw [Real.log_div hb.ne' ha.ne',Real.log_div hv.ne' hu.ne',Real.log_div hu.ne' ha.ne',
      Real.log_div hb.ne' hv.ne']
    ring
  have hn₁ : 0 ≤ Real.log (u/a) := Real.log_nonneg ((one_le_div ha).mpr hau.le)
  have hn₂ : 0 ≤ Real.log (b/v) := Real.log_nonneg ((one_le_div hv).mpr hvb.le)
  let w := (1/2:ℝ)^d
  have hw : 0 ≤ w := by positivity
  have hw' : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hval : w*Real.log (v/u) ≤ w*Real.log (b/a) := by
    apply mul_le_mul_of_nonneg_left _ hw
    linarith
  have hclose : w*Real.log (b/a) - w*Real.log (v/u) ≤ ε/16 := by
    rw [← mul_sub,hlog]
    exact (mul_le_of_le_one_left (add_nonneg hn₁ hn₂) hw').trans (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (Metric.tendsto_nhds.mp mid) (ε/4) (by positivity),
    hLeft.eventually (gt_mem_nhds (by linarith : Real.log (u/a) < ε/16)),
    hRight.eventually (gt_mem_nhds (by linarith : Real.log (b/v) < ε/16))] with X hX hm hle hre
  have hc₁ := band_cap a u X hX
  have hc₂ := band_cap v b X hX
  have hpart := bandMoment_add hau.le huv hX
  have hpart' := bandMoment_add (hau.le.trans huv) hvb.le hX
  rw [Real.dist_eq,abs_lt] at hm ⊢
  change - (ε / 4) < bandMoment u v X - w * Real.log (v/u) ∧
    bandMoment u v X - w*Real.log (v/u) < ε/4 at hm
  change -ε < bandMoment a b X - w*Real.log (b/a) ∧
    bandMoment a b X - w*Real.log (b/a) < ε
  constructor <;> linarith [hc₁.1,hc₁.2,hc₂.1,hc₂.2,hm.1,hm.2]

private abbrev radius (d : ℕ) : ℝ := 1 / ((d:ℝ)+1)

/-- Weight of the full band `1/(d+2) < log(p)/log(X) ≤ 1/(d+1)`. -/
noncomputable def weight (d : ℕ) : ℝ :=
  (1/2:ℝ)^d * Real.log (((d:ℝ)+2)/((d:ℝ)+1))

private theorem one_band (d : ℕ) :
    Tendsto (bandMoment (radius (d+1)) (radius d)) atTop (𝓝 (weight d)) := by
  have ha : 0 < radius (d+1) := by dsimp [radius]; positivity
  have hab : radius (d+1) < radius d := by
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    linarith
  have hcanon : radius (d+1) = 1/((d:ℝ)+2) := by dsimp [radius]; push_cast; ring
  have hl : 1 ≤ radius (d+1)*((d:ℝ)+2) := by rw [hcanon]; field_simp; exact le_rfl
  have hu : radius d*((d:ℝ)+1) ≤ 1 := by dsimp [radius]; field_simp; exact le_rfl
  have heq : radius d / radius (d+1) = ((d:ℝ)+2)/((d:ℝ)+1) := by rw [hcanon]; dsimp [radius]; field_simp
  simpa only [heq,weight] using closed_band_first_moment d ha hab hl hu

private theorem packed_eq (K X : ℕ) (hX : 1 ≤ X) :
    (∑ d ∈ range K, bandMoment (radius (d+1)) (radius d) X) = bandMoment (radius K) 1 X := by
  induction K with
  | zero => simp [bandMoment,band,radius]
  | succ K ih =>
    rw [sum_range_succ,ih,add_comm]
    apply bandMoment_add _ _ hX
    · exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    · apply (div_le_one (by positivity : 0 < (K:ℝ)+1)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) K]

theorem finite_bands (K : ℕ) :
    Tendsto (bandMoment (radius K) 1) atTop (𝓝 (∑ d ∈ range K, weight d)) := by
  apply (tendsto_finsetSum _ (fun d _ => one_band d)).congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  exact packed_eq K X hX

private theorem weights_summable : Summable weight := by
  have hh := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  apply Summable.of_nonneg_of_le (f := fun k : ℕ => (1/2:ℝ)^k) _ _ hh
  · intro d
    unfold weight
    apply mul_nonneg (by positivity) (Real.log_nonneg _)
    apply (one_le_div (by positivity)).mpr
    linarith
  · intro d
    unfold weight
    apply mul_le_of_le_one_right (by positivity)
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) d]

/-- First moment on `(X,2X]`, normalized by `X`, over all prime divisors. -/
def fullMoment (X : ℕ) : ℝ :=
  ∑ p ∈ (Ioc 0 (2*X)).filter Nat.Prime, dyadicCount p X / X

private theorem upper_band_vanishes :
    Tendsto (fun X : ℕ => ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime,
      dyadicCount p X / X) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := ε/8
  have ht : 0 < t := by dsimp [t]; positivity
  have hg := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hH : Tendsto (H 1 (1+t)) atTop (𝓝 (Real.log ((1+t)/1))) :=
    (A081767PrimeHarmonic.prime_harmonic_interval (by norm_num) (by linarith : 1 ≤ 1+t)).comp
      tendsto_natCast_atTop_atTop
  have hlim : Real.log ((1+t)/1) < ε/2 := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+t)
    simp only [div_one]
    dsimp [t] at hh
    linarith
  filter_upwards [eventually_ge_atTop 1, hg.eventually (eventually_ge_atTop (2:ℝ)),
    hH.eventually (gt_mem_nhds hlim)] with X hX hg hhh
  change 2 ≤ (X:ℝ)^t at hg
  have hxR : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hsub : (Ioc X (2*X)).filter Nat.Prime ⊆ band 1 (1+t) X := by
    intro p hp
    obtain ⟨hx, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp hx
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by simpa using hp₁, ?_⟩, hprime⟩
    apply Nat.le_floor _ 
    rw [Real.rpow_add hxR,Real.rpow_one]
    calc
      (p:ℝ) ≤ 2*X := by exact_mod_cast hp₂
      _ ≤ _ := by nlinarith
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => dyadicCount p X / X) hsub
    (fun p hp _ => (cap p X (mem_filter.mp hp).2.pos hX).1)
  have hnon : 0 ≤ ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, dyadicCount p X / X :=
    sum_nonneg (fun p hp => (cap p X (mem_filter.mp hp).2.pos hX).1)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnon]
  have hh := hu.trans (band_cap 1 (1+t) X hX).2
  linarith

private theorem dyadicCount_le_occurrences (p X : ℕ) :
    dyadicCount p X ≤ A081767SmallPrimeTail.occurrences p (2*X) := by
  rw [dyadicCount_eq_card]
  unfold A081767SmallPrimeTail.occurrences
  rw [Nat.count_eq_card_filter_range, Nat.cast_le]
  apply Finset.card_le_card_of_injOn (fun n => n/p)
  · intro n hn
    obtain ⟨hx,hpn,hbad⟩ := mem_filter.mp hn
    have hn' := (mem_Ioc.mp hx).2
    have hmul := Nat.mul_div_cancel' hpn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn')),
      by simpa only [hmul] using hbad⟩
  · intro i hi j hj hij
    have hi' := Nat.mul_div_cancel' (mem_filter.mp hi).2.1
    have hj' := Nat.mul_div_cancel' (mem_filter.mp hj).2.1
    exact hi'.symm.trans ((congrArg (fun n => p*n) hij).trans hj')

private theorem low_band_bound (K X : ℕ) (hX : 1 ≤ X) :
    (∑ p ∈ (Ioc 0 ⌊(X:ℝ)^(radius K)⌋₊).filter Nat.Prime, dyadicCount p X / X) ≤
      2*A081767SmallPrimeTail.tailConstant * (3/4:ℝ)^K := by
  have hxR : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hsub : (Ioc 0 ⌊(X:ℝ)^(radius K)⌋₊).filter Nat.Prime ⊆
      A081767SmallPrimeTail.smallPrimes K (2*X) := by
    intro p hp
    obtain ⟨hx,hp'⟩ := mem_filter.mp hp
    have hl := (mem_Ioc.mp hx).2
    have hpk := (Nat.le_floor_iff (Real.rpow_nonneg hxR.le _)).mp hl
    have hpow : p^(K+1) ≤ X := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg p) hpk (K+1)
      rw [← Real.rpow_mul_natCast hxR.le,show radius K*(↑(K+1:ℕ):ℝ)=1 by
        dsimp [radius]; push_cast; field_simp,Real.rpow_one] at hh
      exact_mod_cast hh
    have hh' : p ≤ p^(K+1) := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hp'.pos (by omega : 1 ≤ K+1))
    have hh := hh'.trans hpow
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,by omega⟩,hp',by omega⟩
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hxR).mpr
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => dyadicCount p X) hsub
    (fun p _ _ => by rw [dyadicCount_eq_card]; positivity)
  have h₂ := Finset.sum_le_sum (s := A081767SmallPrimeTail.smallPrimes K (2*X))
    (fun p _ => dyadicCount_le_occurrences p X)
  have h₃ := A081767SmallPrimeTail.total_occurrences K (2*X) (by omega)
  push_cast at h₃
  exact (h₁.trans (h₂.trans h₃)).trans_eq (by ring)

/-- Unconditional asymptotic for the entire first moment of prime failures. -/
theorem full_first_moment :
    Tendsto fullMoment atTop (𝓝 (∑' d : ℕ, weight d)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3/4:ℝ) < 1)).const_mul (2*A081767SmallPrimeTail.tailConstant)
  have ht : Tendsto (fun K : ℕ => 2*A081767SmallPrimeTail.tailConstant*(3/4:ℝ)^K) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim
  obtain ⟨K,hKt,hKs⟩ := ((ht.eventually (gt_mem_nhds (by linarith : 0 < ε/4))).and
    ((Metric.tendsto_nhds.mp weights_summable.hasSum.tendsto_sum_nat) (ε/4) (by positivity))).exists
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (Metric.tendsto_nhds.mp (finite_bands K)) (ε/4) (by positivity),
    upper_band_vanishes.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/4))] with X hX hmain hupper
  let lo := ∑ p ∈ (Ioc 0 ⌊(X:ℝ)^radius K⌋₊).filter Nat.Prime, dyadicCount p X / X
  let hi := ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, dyadicCount p X / X
  have hLo : 0 ≤ lo := Finset.sum_nonneg (fun p hp => (cap p X (mem_filter.mp hp).2.pos hX).1)
  have hHi : 0 ≤ hi := Finset.sum_nonneg (fun p hp => (cap p X (mem_filter.mp hp).2.pos hX).1)
  have hl := low_band_bound K X hX
  change lo ≤ _ at hl
  change hi < ε/4 at hupper
  have hcut : ⌊(X:ℝ)^radius K⌋₊ ≤ X := by
    have hh : radius K ≤ 1 := (div_le_one (by positivity : 0 < (K:ℝ)+1)).mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) K])
    have hxR : (1:ℝ) ≤ X := by exact_mod_cast hX
    simpa using Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hxR hh)
  have hsplit : lo + bandMoment (radius K) 1 X + hi = fullMoment X := by
    simp only [lo, hi, bandMoment, band, fullMoment, Finset.sum_filter, Real.rpow_one, Nat.floor_natCast]
    rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hcut,
      Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (by omega : X ≤ 2*X)]
  rw [Real.dist_eq,abs_lt] at hmain hKs ⊢
  change 2*A081767SmallPrimeTail.tailConstant*(3/4:ℝ)^K < ε/4 at hKt
  constructor <;> linarith [hmain.1,hmain.2,hKs.1,hKs.2]

end
end A081767SingleMoment
end

-- StarCertificate
section
/-!
Integer lower certificate for the largest-factor star integral on the subregion
where the two failure weights have a total of at most eight binary digits.
Use the coordinates u <= v, w = v/(1-u). A mesh strip starts at w = i/grid.
The factor controlling the cofactor is at least
max(0, 1 - log^+((1-w)/w)). The inner integral is increasing in w.
The first-moment bound uses the atanh series for log(1+1/k).
Every function returning a scaled weight uses integer arithmetic.
-/
namespace A081767StarCertificate

def grid : ℕ := 1280
def scale : ℕ := 1000000000000
def ceilDiv (n d : ℕ) : ℕ := (n + d - 1) / d

/-- Sum len terms starting with f start. -/
def sumFrom (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumFrom f start n + f (start+n)

theorem sumFrom_add (f : ℕ → ℕ) (a b c : ℕ) :
    sumFrom f a (b+c) = sumFrom f a b + sumFrom f (a+b) c := by
  induction c with
  | zero => simp [sumFrom]
  | succ c ih =>
    change sumFrom f a (b+c) + f (a+(b+c)) =
      sumFrom f a b + (sumFrom f (a+b) c + f ((a+b)+c))
    rw [ih, Nat.add_assoc a b c, Nat.add_assoc]

def firstTerm (k : ℕ) : ℕ :=
  let b := 2*k+1
  let q := 2^(k-1)
  ceilDiv (2*scale) (q*b) + ceilDiv (2*scale) (q*3*b^3) +
    ceilDiv (2*scale) (q*5*b^5) + ceilDiv (2*scale) (q*7*b^7) +
    ceilDiv (2*scale) (q*9*b^9) + ceilDiv (2*scale) (q*11*b^11) +
    ceilDiv (2*scale) (q*b^11*(b^2-1))

def firstUpper : ℕ := sumFrom firstTerm 1 16 + ceilDiv scale (17*2^15)

/-- A lower bound for max(0,1-log^+((1-w)/w)), scaled by scale. -/
def smooth (i : ℕ) : ℕ :=
  if 2*i ≥ grid then scale else if 4*i ≤ grid then 0 else
    let z := grid-2*i
    scale - ceilDiv (2*scale*z) grid - ceilDiv (2*scale*z^3) (3*grid^3) -
      ceilDiv (2*scale*z^5) (5*grid^5) - ceilDiv (2*scale*z^7) (grid^5*(grid^2-z^2))

/-- Two positive terms in the atanh expansion of max(0,log(n/d)). -/
def logLower (n d : ℕ) : ℕ :=
  if n ≤ d then 0 else
    let a := n-d
    let b := n+d
    (2*scale*a)/b + (2*scale*a^3)/(3*b^3)

/-- On 1/(k+1) < u < 1/k the numerator b(u) equals 2^(1-k).
The jumps in b((1-u)w) occur at 1/j with 2 <= j <= 11-k. For such a
jump the integration ceiling for u is min(1/k,w/(1+w),1-1/(jw)).
The jumps with the first two ceilings active all share the same interval
and their coefficients sum to a single power of two. -/
def cell (i k : ℕ) : ℕ :=
  let upperN := if k*i ≥ grid+i then 1 else i
  let upperD := if k*i ≥ grid+i then k else grid+i
  if (k+1)*upperN ≤ upperD then 0 else
    let last := 11-k
    let full := ceilDiv (upperD*grid) ((upperD-upperN)*i)
    let common := if full ≤ last then
      logLower ((k+1)*upperN) upperD / 2^(k-1+full-2) else 0
    let first := (k+1)*grid/(k*i)+1
    let partialCut := fun j =>
      let mass := logLower ((k+1)*(j*i-grid)) (j*i)
      mass / 2^(k-1+j-1-(if j=last then 1 else 0))
    common + sumFrom partialCut first (min (last+1) full-first)

/-- Since d w/w has mass at least 2/(2i+1) on the i-th strip,
the row contribution below scale is certified at its left endpoint. -/
def row (i : ℕ) : ℕ :=
  let h := smooth i
  if h=0 then 0 else 2*h*(sumFrom (cell i) 2 8)/((2*i+1)*scale)

def pairLower : ℕ := sumFrom row 0 grid
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in


private theorem chunk0 : sumFrom row 0 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk1 : sumFrom row 16 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk2 : sumFrom row 32 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk3 : sumFrom row 48 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk4 : sumFrom row 64 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk5 : sumFrom row 80 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk6 : sumFrom row 96 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk7 : sumFrom row 112 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk8 : sumFrom row 128 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk9 : sumFrom row 144 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk10 : sumFrom row 160 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk11 : sumFrom row 176 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk12 : sumFrom row 192 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk13 : sumFrom row 208 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk14 : sumFrom row 224 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk15 : sumFrom row 240 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk16 : sumFrom row 256 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk17 : sumFrom row 272 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk18 : sumFrom row 288 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk19 : sumFrom row 304 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk20 : sumFrom row 320 16 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk21 : sumFrom row 336 16 = 448587 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk22 : sumFrom row 352 16 = 8278391 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk23 : sumFrom row 368 16 = 23225838 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk24 : sumFrom row 384 16 = 46101326 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk25 : sumFrom row 400 16 = 80366842 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk26 : sumFrom row 416 16 = 123360075 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk27 : sumFrom row 432 16 = 165185803 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk28 : sumFrom row 448 16 = 208034861 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk29 : sumFrom row 464 16 = 252531537 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk30 : sumFrom row 480 16 = 305685674 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk31 : sumFrom row 496 16 = 371399938 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk32 : sumFrom row 512 16 = 453340474 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk33 : sumFrom row 528 16 = 551028684 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk34 : sumFrom row 544 16 = 670760974 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk35 : sumFrom row 560 16 = 792268043 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk36 : sumFrom row 576 16 = 950106395 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk37 : sumFrom row 592 16 = 1110265565 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk38 : sumFrom row 608 16 = 1263545641 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk39 : sumFrom row 624 16 = 1410621672 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk40 : sumFrom row 640 16 = 1517029998 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk41 : sumFrom row 656 16 = 1577743900 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk42 : sumFrom row 672 16 = 1632576078 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk43 : sumFrom row 688 16 = 1682081602 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk44 : sumFrom row 704 16 = 1729077053 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk45 : sumFrom row 720 16 = 1783161283 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk46 : sumFrom row 736 16 = 1840918722 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk47 : sumFrom row 752 16 = 1907760230 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk48 : sumFrom row 768 16 = 1984423318 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk49 : sumFrom row 784 16 = 2065980794 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk50 : sumFrom row 800 16 = 2158140282 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk51 : sumFrom row 816 16 = 2261422140 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk52 : sumFrom row 832 16 = 2350587122 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk53 : sumFrom row 848 16 = 2440791316 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk54 : sumFrom row 864 16 = 2564257657 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk55 : sumFrom row 880 16 = 2676247934 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk56 : sumFrom row 896 16 = 2774515384 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk57 : sumFrom row 912 16 = 2860872026 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk58 : sumFrom row 928 16 = 2936827263 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk59 : sumFrom row 944 16 = 3003650493 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk60 : sumFrom row 960 16 = 3093948376 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk61 : sumFrom row 976 16 = 3208745561 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk62 : sumFrom row 992 16 = 3311373187 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk63 : sumFrom row 1008 16 = 3403149116 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk64 : sumFrom row 1024 16 = 3485217347 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk65 : sumFrom row 1040 16 = 3558575866 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk66 : sumFrom row 1056 16 = 3624099217 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk67 : sumFrom row 1072 16 = 3682556960 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk68 : sumFrom row 1088 16 = 3734628873 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk69 : sumFrom row 1104 16 = 3780917555 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk70 : sumFrom row 1120 16 = 3821958929 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk71 : sumFrom row 1136 16 = 3858231073 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk72 : sumFrom row 1152 16 = 3890161678 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk73 : sumFrom row 1168 16 = 3918134335 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk74 : sumFrom row 1184 16 = 3942493960 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk75 : sumFrom row 1200 16 = 3963551389 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk76 : sumFrom row 1216 16 = 3981587350 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk77 : sumFrom row 1232 16 = 3996855889 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk78 : sumFrom row 1248 16 = 4009587342 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem chunk79 : sumFrom row 1264 16 = 4019990928 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in

theorem single_checked : firstUpper = 1015669287729 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto0 : sumFrom row 0 0 = 0 := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto1 : sumFrom row 0 16 = 0 :=
  (sumFrom_add row 0 0 16).trans (congrArg₂ Nat.add upto0 chunk0)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto2 : sumFrom row 0 32 = 0 :=
  (sumFrom_add row 0 16 16).trans (congrArg₂ Nat.add upto1 chunk1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto3 : sumFrom row 0 48 = 0 :=
  (sumFrom_add row 0 32 16).trans (congrArg₂ Nat.add upto2 chunk2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto4 : sumFrom row 0 64 = 0 :=
  (sumFrom_add row 0 48 16).trans (congrArg₂ Nat.add upto3 chunk3)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto5 : sumFrom row 0 80 = 0 :=
  (sumFrom_add row 0 64 16).trans (congrArg₂ Nat.add upto4 chunk4)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto6 : sumFrom row 0 96 = 0 :=
  (sumFrom_add row 0 80 16).trans (congrArg₂ Nat.add upto5 chunk5)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto7 : sumFrom row 0 112 = 0 :=
  (sumFrom_add row 0 96 16).trans (congrArg₂ Nat.add upto6 chunk6)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto8 : sumFrom row 0 128 = 0 :=
  (sumFrom_add row 0 112 16).trans (congrArg₂ Nat.add upto7 chunk7)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto9 : sumFrom row 0 144 = 0 :=
  (sumFrom_add row 0 128 16).trans (congrArg₂ Nat.add upto8 chunk8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto10 : sumFrom row 0 160 = 0 :=
  (sumFrom_add row 0 144 16).trans (congrArg₂ Nat.add upto9 chunk9)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto11 : sumFrom row 0 176 = 0 :=
  (sumFrom_add row 0 160 16).trans (congrArg₂ Nat.add upto10 chunk10)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto12 : sumFrom row 0 192 = 0 :=
  (sumFrom_add row 0 176 16).trans (congrArg₂ Nat.add upto11 chunk11)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto13 : sumFrom row 0 208 = 0 :=
  (sumFrom_add row 0 192 16).trans (congrArg₂ Nat.add upto12 chunk12)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto14 : sumFrom row 0 224 = 0 :=
  (sumFrom_add row 0 208 16).trans (congrArg₂ Nat.add upto13 chunk13)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto15 : sumFrom row 0 240 = 0 :=
  (sumFrom_add row 0 224 16).trans (congrArg₂ Nat.add upto14 chunk14)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto16 : sumFrom row 0 256 = 0 :=
  (sumFrom_add row 0 240 16).trans (congrArg₂ Nat.add upto15 chunk15)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto17 : sumFrom row 0 272 = 0 :=
  (sumFrom_add row 0 256 16).trans (congrArg₂ Nat.add upto16 chunk16)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto18 : sumFrom row 0 288 = 0 :=
  (sumFrom_add row 0 272 16).trans (congrArg₂ Nat.add upto17 chunk17)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto19 : sumFrom row 0 304 = 0 :=
  (sumFrom_add row 0 288 16).trans (congrArg₂ Nat.add upto18 chunk18)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto20 : sumFrom row 0 320 = 0 :=
  (sumFrom_add row 0 304 16).trans (congrArg₂ Nat.add upto19 chunk19)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto21 : sumFrom row 0 336 = 0 :=
  (sumFrom_add row 0 320 16).trans (congrArg₂ Nat.add upto20 chunk20)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto22 : sumFrom row 0 352 = 448587 :=
  (sumFrom_add row 0 336 16).trans (congrArg₂ Nat.add upto21 chunk21)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto23 : sumFrom row 0 368 = 8726978 :=
  (sumFrom_add row 0 352 16).trans (congrArg₂ Nat.add upto22 chunk22)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto24 : sumFrom row 0 384 = 31952816 :=
  (sumFrom_add row 0 368 16).trans (congrArg₂ Nat.add upto23 chunk23)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto25 : sumFrom row 0 400 = 78054142 :=
  (sumFrom_add row 0 384 16).trans (congrArg₂ Nat.add upto24 chunk24)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto26 : sumFrom row 0 416 = 158420984 :=
  (sumFrom_add row 0 400 16).trans (congrArg₂ Nat.add upto25 chunk25)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto27 : sumFrom row 0 432 = 281781059 :=
  (sumFrom_add row 0 416 16).trans (congrArg₂ Nat.add upto26 chunk26)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto28 : sumFrom row 0 448 = 446966862 :=
  (sumFrom_add row 0 432 16).trans (congrArg₂ Nat.add upto27 chunk27)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto29 : sumFrom row 0 464 = 655001723 :=
  (sumFrom_add row 0 448 16).trans (congrArg₂ Nat.add upto28 chunk28)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto30 : sumFrom row 0 480 = 907533260 :=
  (sumFrom_add row 0 464 16).trans (congrArg₂ Nat.add upto29 chunk29)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto31 : sumFrom row 0 496 = 1213218934 :=
  (sumFrom_add row 0 480 16).trans (congrArg₂ Nat.add upto30 chunk30)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto32 : sumFrom row 0 512 = 1584618872 :=
  (sumFrom_add row 0 496 16).trans (congrArg₂ Nat.add upto31 chunk31)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto33 : sumFrom row 0 528 = 2037959346 :=
  (sumFrom_add row 0 512 16).trans (congrArg₂ Nat.add upto32 chunk32)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto34 : sumFrom row 0 544 = 2588988030 :=
  (sumFrom_add row 0 528 16).trans (congrArg₂ Nat.add upto33 chunk33)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto35 : sumFrom row 0 560 = 3259749004 :=
  (sumFrom_add row 0 544 16).trans (congrArg₂ Nat.add upto34 chunk34)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto36 : sumFrom row 0 576 = 4052017047 :=
  (sumFrom_add row 0 560 16).trans (congrArg₂ Nat.add upto35 chunk35)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto37 : sumFrom row 0 592 = 5002123442 :=
  (sumFrom_add row 0 576 16).trans (congrArg₂ Nat.add upto36 chunk36)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto38 : sumFrom row 0 608 = 6112389007 :=
  (sumFrom_add row 0 592 16).trans (congrArg₂ Nat.add upto37 chunk37)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto39 : sumFrom row 0 624 = 7375934648 :=
  (sumFrom_add row 0 608 16).trans (congrArg₂ Nat.add upto38 chunk38)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto40 : sumFrom row 0 640 = 8786556320 :=
  (sumFrom_add row 0 624 16).trans (congrArg₂ Nat.add upto39 chunk39)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto41 : sumFrom row 0 656 = 10303586318 :=
  (sumFrom_add row 0 640 16).trans (congrArg₂ Nat.add upto40 chunk40)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto42 : sumFrom row 0 672 = 11881330218 :=
  (sumFrom_add row 0 656 16).trans (congrArg₂ Nat.add upto41 chunk41)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto43 : sumFrom row 0 688 = 13513906296 :=
  (sumFrom_add row 0 672 16).trans (congrArg₂ Nat.add upto42 chunk42)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto44 : sumFrom row 0 704 = 15195987898 :=
  (sumFrom_add row 0 688 16).trans (congrArg₂ Nat.add upto43 chunk43)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto45 : sumFrom row 0 720 = 16925064951 :=
  (sumFrom_add row 0 704 16).trans (congrArg₂ Nat.add upto44 chunk44)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto46 : sumFrom row 0 736 = 18708226234 :=
  (sumFrom_add row 0 720 16).trans (congrArg₂ Nat.add upto45 chunk45)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto47 : sumFrom row 0 752 = 20549144956 :=
  (sumFrom_add row 0 736 16).trans (congrArg₂ Nat.add upto46 chunk46)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto48 : sumFrom row 0 768 = 22456905186 :=
  (sumFrom_add row 0 752 16).trans (congrArg₂ Nat.add upto47 chunk47)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto49 : sumFrom row 0 784 = 24441328504 :=
  (sumFrom_add row 0 768 16).trans (congrArg₂ Nat.add upto48 chunk48)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto50 : sumFrom row 0 800 = 26507309298 :=
  (sumFrom_add row 0 784 16).trans (congrArg₂ Nat.add upto49 chunk49)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto51 : sumFrom row 0 816 = 28665449580 :=
  (sumFrom_add row 0 800 16).trans (congrArg₂ Nat.add upto50 chunk50)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto52 : sumFrom row 0 832 = 30926871720 :=
  (sumFrom_add row 0 816 16).trans (congrArg₂ Nat.add upto51 chunk51)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto53 : sumFrom row 0 848 = 33277458842 :=
  (sumFrom_add row 0 832 16).trans (congrArg₂ Nat.add upto52 chunk52)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto54 : sumFrom row 0 864 = 35718250158 :=
  (sumFrom_add row 0 848 16).trans (congrArg₂ Nat.add upto53 chunk53)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto55 : sumFrom row 0 880 = 38282507815 :=
  (sumFrom_add row 0 864 16).trans (congrArg₂ Nat.add upto54 chunk54)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto56 : sumFrom row 0 896 = 40958755749 :=
  (sumFrom_add row 0 880 16).trans (congrArg₂ Nat.add upto55 chunk55)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto57 : sumFrom row 0 912 = 43733271133 :=
  (sumFrom_add row 0 896 16).trans (congrArg₂ Nat.add upto56 chunk56)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto58 : sumFrom row 0 928 = 46594143159 :=
  (sumFrom_add row 0 912 16).trans (congrArg₂ Nat.add upto57 chunk57)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto59 : sumFrom row 0 944 = 49530970422 :=
  (sumFrom_add row 0 928 16).trans (congrArg₂ Nat.add upto58 chunk58)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto60 : sumFrom row 0 960 = 52534620915 :=
  (sumFrom_add row 0 944 16).trans (congrArg₂ Nat.add upto59 chunk59)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto61 : sumFrom row 0 976 = 55628569291 :=
  (sumFrom_add row 0 960 16).trans (congrArg₂ Nat.add upto60 chunk60)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto62 : sumFrom row 0 992 = 58837314852 :=
  (sumFrom_add row 0 976 16).trans (congrArg₂ Nat.add upto61 chunk61)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto63 : sumFrom row 0 1008 = 62148688039 :=
  (sumFrom_add row 0 992 16).trans (congrArg₂ Nat.add upto62 chunk62)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto64 : sumFrom row 0 1024 = 65551837155 :=
  (sumFrom_add row 0 1008 16).trans (congrArg₂ Nat.add upto63 chunk63)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto65 : sumFrom row 0 1040 = 69037054502 :=
  (sumFrom_add row 0 1024 16).trans (congrArg₂ Nat.add upto64 chunk64)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto66 : sumFrom row 0 1056 = 72595630368 :=
  (sumFrom_add row 0 1040 16).trans (congrArg₂ Nat.add upto65 chunk65)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto67 : sumFrom row 0 1072 = 76219729585 :=
  (sumFrom_add row 0 1056 16).trans (congrArg₂ Nat.add upto66 chunk66)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto68 : sumFrom row 0 1088 = 79902286545 :=
  (sumFrom_add row 0 1072 16).trans (congrArg₂ Nat.add upto67 chunk67)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto69 : sumFrom row 0 1104 = 83636915418 :=
  (sumFrom_add row 0 1088 16).trans (congrArg₂ Nat.add upto68 chunk68)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto70 : sumFrom row 0 1120 = 87417832973 :=
  (sumFrom_add row 0 1104 16).trans (congrArg₂ Nat.add upto69 chunk69)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto71 : sumFrom row 0 1136 = 91239791902 :=
  (sumFrom_add row 0 1120 16).trans (congrArg₂ Nat.add upto70 chunk70)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto72 : sumFrom row 0 1152 = 95098022975 :=
  (sumFrom_add row 0 1136 16).trans (congrArg₂ Nat.add upto71 chunk71)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto73 : sumFrom row 0 1168 = 98988184653 :=
  (sumFrom_add row 0 1152 16).trans (congrArg₂ Nat.add upto72 chunk72)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto74 : sumFrom row 0 1184 = 102906318988 :=
  (sumFrom_add row 0 1168 16).trans (congrArg₂ Nat.add upto73 chunk73)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto75 : sumFrom row 0 1200 = 106848812948 :=
  (sumFrom_add row 0 1184 16).trans (congrArg₂ Nat.add upto74 chunk74)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto76 : sumFrom row 0 1216 = 110812364337 :=
  (sumFrom_add row 0 1200 16).trans (congrArg₂ Nat.add upto75 chunk75)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto77 : sumFrom row 0 1232 = 114793951687 :=
  (sumFrom_add row 0 1216 16).trans (congrArg₂ Nat.add upto76 chunk76)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto78 : sumFrom row 0 1248 = 118790807576 :=
  (sumFrom_add row 0 1232 16).trans (congrArg₂ Nat.add upto77 chunk77)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto79 : sumFrom row 0 1264 = 122800394918 :=
  (sumFrom_add row 0 1248 16).trans (congrArg₂ Nat.add upto78 chunk78)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem upto80 : sumFrom row 0 1280 = 126820385846 :=
  (sumFrom_add row 0 1264 16).trans (congrArg₂ Nat.add upto79 chunk79)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem pair_checked : pairLower = 126820385846 := upto80
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem certified : scale + pairLower > firstUpper ∧ 9 * (scale + pairLower - firstUpper) > scale := by
  rw [single_checked, pair_checked]; decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in

/-- The analytic task is to dominate the single moment and to bound
the star correction below. These are the exact normalized premises. -/
theorem real_threshold {single pair : ℝ} (hSingle : single ≤ (firstUpper : ℝ)/scale)
    (hPair : (pairLower : ℝ)/scale ≤ pair) : (1 : ℝ)/9 < 1-single+pair := by
  rw [single_checked] at hSingle
  rw [pair_checked] at hPair
  norm_num [scale] at hSingle hPair ⊢
  linarith

end A081767StarCertificate
end

-- StarLog
section
namespace A081767StarCertificate

private theorem cast_nat_div_le (n d : ℕ) :
    ((n / d : ℕ) : ℝ) ≤ (n:ℝ) / d := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact Nat.floor_le (by positivity)

theorem le_cast_ceilDiv (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d ≤ (ceilDiv n d : ℝ) := by
  apply (div_le_iff₀ (show (0:ℝ) < d by exact_mod_cast hd)).mpr
  exact_mod_cast (show n ≤ ceilDiv n d * d by
    have h := Nat.lt_mul_div_succ (n+d-1) hd
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d] at h
    unfold ceilDiv
    omega)

/-- The integer numerator used by each positive inner cell is a certified
lower bound for the logarithmic mass of its interval. -/
theorem logLower_sound (n d : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    (logLower n d : ℝ) / scale ≤ Real.log ((n:ℝ)/d) := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn' : (0:ℝ) < n := by exact_mod_cast (hd.trans_le hn)
  by_cases heq : n = d
  · subst n; simp [logLower, hd'.ne']
  have hlt : d < n := by omega
  let a : ℝ := (n:ℝ)-d
  let b : ℝ := (n:ℝ)+d
  have ha : 0 ≤ a := sub_nonneg.mpr (show (d:ℝ) ≤ n by exact_mod_cast hn)
  have hb : 0 < b := by dsimp [b]; linarith
  have hz : 0 ≤ a/b := div_nonneg ha hb.le
  have hz' : a/b < 1 := (div_lt_one hb).mpr (by dsimp [a,b]; linarith)
  have h := Real.sum_range_le_log_div hz hz' 2
  norm_num [Finset.sum_range_succ] at h
  have he : (1+a/b)/(1-a/b) = (n:ℝ)/d := by
    apply (div_eq_div_iff (show 1-a/b ≠ 0 by linarith) hd'.ne').mpr
    field_simp [hb.ne']; dsimp [a,b]; ring
  rw [he] at h
  have h₁ := cast_nat_div_le (2*scale*(n-d)) (n+d)
  have h₂ := cast_nat_div_le (2*scale*(n-d)^3) (3*(n+d)^3)
  rw [logLower, if_neg (by omega : ¬ n ≤ d), Nat.cast_add]
  push_cast [Nat.cast_sub hn] at h₁ h₂
  apply (div_le_iff₀ hs).mpr
  calc _ ≤ 2*(scale:ℝ)*a/b + 2*(scale:ℝ)*a^3/(3*b^3) := add_le_add h₁ h₂
       _ = (scale:ℝ)*(2*(a/b + (a/b)^3/3)) := by field_simp
       _ ≤ _ := by
         have h' : 2*(a/b+(a/b)^3/3) ≤ Real.log ((n:ℝ)/d) := by linarith
         simpa only [mul_comm (Real.log _) (scale:ℝ)] using mul_le_mul_of_nonneg_left h' hs.le

theorem firstTerm_sound (k : ℕ) (hk : 0 < k) :
    Real.log (1 + 1/(k:ℝ)) / (2:ℝ)^(k-1) ≤ (firstTerm k : ℝ) / scale := by
  let b : ℕ := 2*k+1
  let q : ℕ := 2^(k-1)
  let z : ℝ := 1/(b:ℝ)
  let v (d : ℕ) : ℝ := (ceilDiv (2*scale) d : ℝ)/scale
  have hb : 1 < b := by dsimp [b]; omega
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have hbpos : (0:ℝ) < b := by linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z < 1 := (div_lt_one hbpos).mpr hb'
  have hv (d : ℕ) (hd : 0 < d) : (2:ℝ)/d ≤ v d := by
    have hh := le_cast_ceilDiv (2*scale) d hd
    apply (le_div_iff₀ hs).mpr
    calc
      (2:ℝ)/d*scale = ((2*scale:ℕ):ℝ)/d := by push_cast; ring
      _ ≤ _ := hh
  have hterm (r : ℕ) (hr : 0 < r) : (2/(q:ℝ))*(z^r / r) ≤ v (q*r*b^r) := by
    have hh := hv (q*r*b^r) (by positivity)
    apply le_trans (le_of_eq ?_) hh
    push_cast
    dsimp [z]
    ring
  have hbb : 2*2 ≤ b^2 := by simpa [pow_two] using Nat.mul_le_mul hb hb
  have hb2 : 1 ≤ b^2 := by omega
  have positive : 0 < b^2-1 := by omega
  have htail : (2/(q:ℝ))*(z^13/(1-z^2)) ≤ v (q*b^11*(b^2-1)) := by
    refine le_trans (le_of_eq ?_) (hv _ (by positivity))
    push_cast [Nat.cast_sub hb2]
    dsimp [z]
    field_simp
  have harg : (1+z)/(1-z) = 1+1/(k:ℝ) := by
    apply (div_eq_iff (show 1-z ≠ 0 by linarith)).mpr
    dsimp [z,b]; push_cast
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    field_simp <;> ring
  have hlog := Real.log_div_le_sum_range_add hz hz1 6
  rw [harg] at hlog
  norm_num [Finset.sum_range_succ] at hlog
  have h₁ := hterm 1 (by decide)
  have h₃ := hterm 3 (by decide)
  have h₅ := hterm 5 (by decide)
  have h₇ := hterm 7 (by decide)
  have h₉ := hterm 9 (by decide)
  have h₁₁ := hterm 11 (by decide)
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one, div_one, pow_one] at h₁ h₃ h₅ h₇ h₉ h₁₁
  have hw := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2/(q:ℝ) by positivity)
  rw [show (2:ℝ)^(k-1)=(q:ℝ) by dsimp [q]; norm_cast]
  have rhs : (firstTerm k:ℝ)/(scale:ℝ) = v (q*b) + v (q*3*b^3) + v (q*5*b^5) +
        v (q*7*b^7) + v (q*9*b^9) + v (q*11*b^11) + v (q*b^11*(b^2-1)) := by
    dsimp [firstTerm,v,b,q]; push_cast; ring
  rw [rhs]
  rw [one_div (k:ℝ)]
  calc
    _ = (2/(q:ℝ)) * ((1/2)* Real.log (1+(k:ℝ)⁻¹)) := by ring
    _ ≤ _ := hw
    _ = (2/(q:ℝ))*z + (2/(q:ℝ))*(z^3/3) + (2/(q:ℝ))*(z^5/5) +
         (2/(q:ℝ))*(z^7/7) + (2/(q:ℝ))*(z^9/9) + (2/(q:ℝ))*(z^11/11) +
         (2/(q:ℝ))*(z^13/(1-z^2)) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add h₁ h₃) h₅) h₇) h₉) h₁₁) htail

end A081767StarCertificate
end

-- PairCounting
section
open Filter Finset
open scoped Topology
open A081767PrimeSieve A081767SingleMoment

namespace A081767PairCounting

noncomputable section

/-- An index-wise marked center is allowed to depend on the dyadic scale. -/
def markedAverage (mark : ℕ → ℕ → ℕ) (X : ℕ) : ℝ :=
  (∑ n ∈ Ioc X (2*X), (starPairs n (mark X n) : ℝ)) / X

private theorem row (n X : ℕ) (hn : n ∈ Ioc X (2*X)) :
    (badPrimes n).card =
      ∑ p ∈ (Ioc 0 (2*X)).filter Nat.Prime, if fails p n then 1 else 0 := by
  rw [sum_boole]
  apply congrArg Finset.card
  ext p
  simp only [badPrimes,mem_filter,mem_Ioc, Nat.mem_primeFactors, fails]
  have hn' := mem_Ioc.mp hn
  constructor
  · rintro ⟨⟨hp,hpn,hn0⟩,hbad⟩
    exact ⟨⟨⟨hp.pos,(Nat.le_of_dvd (by omega) hpn).trans hn'.2⟩,hp⟩,hpn,hbad⟩
  · rintro ⟨⟨_,hp⟩,hpn,hbad⟩
    exact ⟨⟨hp,hpn,by omega⟩,hbad⟩

/-- Double counting identifies the single moment with the mean number of bad
prime divisors of the integers in precisely the same dyadic interval. -/
theorem fullMoment_eq (X : ℕ) :
    fullMoment X = (∑ n ∈ Ioc X (2*X), ((badPrimes n).card : ℝ)) / X := by
  unfold fullMoment
  rw [← sum_div]
  congr 1
  calc
    _ = ∑ p ∈ (Ioc 0 (2*X)).filter Nat.Prime,
        ∑ n ∈ Ioc X (2*X), if fails p n then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro p _
      rw [sum_boole,dyadicCount_eq_card]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      exact_mod_cast (row n X hn).symm

/-- Exact decomposition of the score on the right-closed dyadic interval. -/
theorem score_identity (mark : ℕ → ℕ → ℕ) (X : ℕ) (hX : 0 < X) :
    (∑ n ∈ Ioc X (2*X), (score n (mark X n) : ℝ)) / X =
      1 - fullMoment X + markedAverage mark X := by
  have he (n : ℕ) (hn : n ∈ Ioc X (2*X)) : (score n (mark X n) : ℝ) =
      (1:ℝ) - (badPrimes n).card + starPairs n (mark X n) := by
    have := (mem_Ioc.mp hn).1
    rw [score,if_neg (by omega)]
    push_cast
    rfl
  rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib,fullMoment_eq,markedAverage]
  simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]
  have hd : 2*X-X=X := by omega
  rw [hd,add_div,sub_div,div_self (Nat.cast_ne_zero.mpr hX.ne')]

private theorem right_score_bound (mark : ℕ → ℕ → ℕ) (X : ℕ) (hX : 0 < X) :
    markedAverage mark X ≤
      ((Nat.count A081767RepeatedPrime.firstPowers (2*X) : ℝ) -
        Nat.count A081767RepeatedPrime.firstPowers X) / X + 1/X + fullMoment X - 1 := by
  have hset : Ioc X (2*X) = Ico (X+1) (2*X+1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  have hscore := finite_bound (A := X+1) (B := 2*X+1) (by omega) (mark X)
  have hscoreR : (∑ n ∈ Ioc X (2*X), (score n (mark X n) : ℝ)) ≤
      (Nat.count A081767RepeatedPrime.firstPowers (2*X+1) : ℝ) -
      Nat.count A081767RepeatedPrime.firstPowers (X+1) := by
    rw [hset]
    exact_mod_cast hscore
  let P := A081767RepeatedPrime.firstPowers
  have hle : Nat.count P (2*X+1) ≤ Nat.count P (2*X) + 1 := by
    rw [Nat.count_succ]
    split <;> omega
  have hmono := Nat.count_monotone P (Nat.le_succ X)
  have ha : (Nat.count P (2*X+1) : ℝ) ≤ (Nat.count P (2*X) : ℝ) + 1 := by exact_mod_cast hle
  have hb : (Nat.count P X : ℝ) ≤ Nat.count P (X+1) := by exact_mod_cast hmono
  have hh : (∑ n ∈ Ioc X (2*X), (score n (mark X n) : ℝ)) ≤
      ((Nat.count P (2*X) : ℝ) - Nat.count P X) + 1 := by
    change _ ≤ (Nat.count P (2*X+1) : ℝ) - Nat.count P (X+1) at hscoreR
    linarith
  have hj := div_le_div_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) X)
  rw [score_identity mark X hX,add_div] at hj
  change _ ≤ ((Nat.count P (2*X) : ℝ) - Nat.count P X) / X + 1/X + fullMoment X - 1
  linarith

/-- Any infinitely-often lower bound on the marked-pair average producing
the displayed strict margin disproves the exact registered conjecture. -/
theorem disproof_of_pairs (mark : ℕ → ℕ → ℕ) {L : ℝ}
    (margin : (1:ℝ)/9 < 1 - (∑' d : ℕ, weight d) + L)
    (hpair : ∀ r : ℝ, r < L → ∃ᶠ X : ℕ in atTop, r < markedAverage mark X) :
    ¬ (type_of% @OMA.S_oeis_a081767.main) := by
  rintro ⟨c, hc9, _, hequiv⟩
  have hc : 0 < c := by linarith
  have ha := A081767UpperDensity.density_of_enumeration
    (fun k : ℕ => k^2-1 ∣ (2*k).choose k) hc hequiv
  have hb := A081767UpperDensity.central_density_of_registered ha
  have hd := dyadic_limit _ (A081767RepeatedPrime.first_power_density_of_central hb)
  have hu := ((hd.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).add full_first_moment).sub
    (tendsto_const_nhds (x := (1:ℝ)))
  have hh : 1/c + (∑' d : ℕ, weight d) - 1 < L := by
    have hc' := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 9) hc9
    linarith
  obtain ⟨r,hr,hr'⟩ := exists_between hh
  apply hpair r hr'
  filter_upwards [hu.eventually (gt_mem_nhds (by simpa only [add_zero] using hr)),
      eventually_gt_atTop 0] with X hX hpos
  exact not_lt.mpr ((right_score_bound mark X hpos).trans hX.le)

/-- The remaining tail of the exact single-prime series after sixteen terms
is at most `2^(-15)/17`. -/
theorem single_tail :
    (∑' n : ℕ, weight (n+16)) ≤ 1 / (17*2^15 : ℝ) := by
  let f := fun n : ℕ => (1/2:ℝ)^n * ((1/2:ℝ)^16 / 17)
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
  have hs : Summable f := hg.mul_right ((1/2:ℝ)^16 / 17)
  have hn (n : ℕ) : 0 ≤ weight (n+16) := by
    unfold weight
    apply mul_nonneg (by positivity) (Real.log_nonneg _)
    apply (one_le_div (by positivity)).mpr
    linarith
  have hle (n : ℕ) : weight (n+16) ≤ f n := by
    have heq : f n = (1/2:ℝ)^(n+16) * (17:ℝ)⁻¹ := by
      dsimp [f]; rw [pow_add]; ring
    rw [heq,weight]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hsum := (Summable.of_nonneg_of_le hn hle hs).tsum_le_tsum hle hs
  apply hsum.trans_eq
  change (∑' n : ℕ, (1/2:ℝ)^n * ((1/2:ℝ)^16 / 17)) = _
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

open A081767StarCertificate

theorem certified_single_of_terms
    (hT : ∀ k : ℕ, 0 < k → Real.log (1 + 1/(k:ℝ))/(2:ℝ)^(k-1) ≤ (firstTerm k : ℝ)/scale) :
    (∑' d : ℕ, weight d) ≤ (firstUpper : ℝ) / scale := by
  have hW (d : ℕ) : weight d ≤ (firstTerm (d+1) : ℝ) / scale := by
    have he : ((d:ℝ)+2)/((d:ℝ)+1) = 1 + 1/((d:ℝ)+1) := by field_simp; ring
    simpa only [weight,he,one_div,inv_pow,Nat.cast_succ,Nat.add_sub_cancel,div_eq_mul_inv,one_mul,mul_comm]
      using hT (d+1) (by omega)
  have hsum (K : ℕ) : (∑ d ∈ range K, firstTerm (d+1)) = sumFrom firstTerm 1 K := by
    induction K with
    | zero => simp [sumFrom]
    | succ K ih => rw [sum_range_succ,ih,sumFrom,add_comm K 1]
  have hf : (∑ d ∈ range 16, weight d) ≤ (sumFrom firstTerm 1 16 : ℝ) / scale := by
    rw [← hsum]
    push_cast
    rw [Finset.sum_div]
    exact sum_le_sum fun d _ => hW d
  have ht : (1 : ℝ)/(17*2^15) ≤ (ceilDiv scale (17*2^15) : ℝ)/scale := by
    norm_num [ceilDiv,scale]
  have hs : Summable weight := by
    apply Summable.of_nonneg_of_le (f := fun n : ℕ => (1/2:ℝ)^n) _ _
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    · intro d
      apply mul_nonneg (by positivity) (Real.log_nonneg _)
      apply (one_le_div (by positivity)).mpr
      linarith
    · intro d
      apply mul_le_of_le_one_right (by positivity)
      apply (Real.log_le_sub_one_of_pos (by positivity)).trans
      rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) d]
  rw [← hs.sum_add_tsum_nat_add 16,firstUpper,Nat.cast_add,add_div]
  exact add_le_add hf (single_tail.trans ht)

abbrev primeSet (X : ℕ) := (Ioc 0 (2*X)).filter Nat.Prime

/-- An oriented pair is counted when its first prime is the marked center and
its second prime is a different bad prime divisor. -/
abbrev marked (mark : ℕ → ℕ → ℕ) (X p q n : ℕ) :=
  p = mark X n ∧ p ∈ badPrimes n ∧ q ∈ (badPrimes n).erase p

def pairCount (mark : ℕ → ℕ → ℕ) (X p q : ℕ) : ℕ :=
  ((Ioc X (2*X)).filter (marked mark X p q)).card

private theorem pair_row (mark : ℕ → ℕ → ℕ) (X n : ℕ) (hn : n ∈ Ioc X (2*X)) :
    (∑ p ∈ primeSet X, ∑ q ∈ primeSet X, if marked mark X p q n then 1 else 0) =
      starPairs n (mark X n) := by
  let c := mark X n
  have sub : badPrimes n ⊆ primeSet X := by
    intro p hp
    have hh := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.1.pos,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hh.2.2) hh.2.1).trans (mem_Ioc.mp hn).2⟩,hh.1⟩
  by_cases hc : c ∈ badPrimes n
  · rw [sum_eq_single_of_mem c (sub hc)]
    · change _ = starPairs n c
      rw [starPairs,if_pos hc]
      simp only [marked,show mark X n = c from rfl,hc,true_and,sum_boole]
      apply congrArg Finset.card
      apply Finset.ext
      intro q
      exact Finset.mem_filter.trans ⟨And.right,fun hq => ⟨sub (Finset.mem_of_mem_erase hq),hq⟩⟩
    · intro p hp hpc
      apply sum_eq_zero
      intro q hq
      simp only [marked,show mark X n = c from rfl,hpc,false_and,if_false]
  · change _ = starPairs n c
    rw [starPairs,if_neg hc]
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro q hq
    apply if_neg
    rintro ⟨rfl,h,_⟩
    exact hc h

/-- The pair correction is an exact sum over oriented pairs of primes. -/
theorem pair_expansion (mark : ℕ → ℕ → ℕ) (X : ℕ) :
    markedAverage mark X = (∑ p ∈ primeSet X, ∑ q ∈ primeSet X, (pairCount mark X p q : ℝ)) / X := by
  unfold markedAverage
  congr 1
  have he : (∑ n ∈ Ioc X (2*X), starPairs n (mark X n)) =
      ∑ p ∈ primeSet X, ∑ q ∈ primeSet X, pairCount mark X p q := by
    calc
      _ = ∑ n ∈ Ioc X (2*X), ∑ p ∈ primeSet X, ∑ q ∈ primeSet X,
          if marked mark X p q n then 1 else 0 :=
        sum_congr rfl fun n hn => (pair_row mark X n hn).symm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        rw [sum_comm]
        apply sum_congr rfl
        intro q hq
        simp [pairCount,sum_boole]
  exact_mod_cast he

/-- Exact upper certificate for the first moment. -/
theorem certified_single : (∑' d : ℕ, weight d) ≤ (1015669287729:ℝ) / 1000000000000 := by
  simpa only [single_checked,scale,Nat.cast_ofNat] using certified_single_of_terms firstTerm_sound

/-- The remaining hypothesis is solely the indicated lower bound on the
arithmetic counts of marked pairs. -/
theorem disproof_of_certified_pair_count (mark : ℕ → ℕ → ℕ)
    (hpair : ∀ r : ℝ, r < (126820385846:ℝ)/1000000000000 → ∃ᶠ X : ℕ in atTop,
      r < (∑ p ∈ primeSet X, ∑ q ∈ primeSet X, (pairCount mark X p q : ℝ)) / X) :
    ¬ (type_of% @OMA.S_oeis_a081767.main) := by
  apply disproof_of_pairs mark (L := (pairLower:ℝ)/scale)
  · exact real_threshold (certified_single_of_terms firstTerm_sound) le_rfl
  · intro r hr
    have hr' : r < (126820385846:ℝ)/1000000000000 := by simpa only [pair_checked,scale,Nat.cast_ofNat] using hr
    simpa only [pair_expansion] using hpair r hr'

end
end A081767PairCounting
end

-- PairSamples
section
open Finset A081767PrimeSieve A081767PairCounting A081767PairDigits

namespace A081767PairSamples

noncomputable section
open Classical in
/-- Largest prime divisor, with value zero when the set of prime divisors is empty. -/
def root (n : ℕ) : ℕ := n.primeFactors.sup id

def markLargest (_X n : ℕ) : ℕ := root n

/-- The remaining cofactor may include more copies of the two marked primes. -/
def smooth (m p : ℕ) : Prop := ∀ r ∈ m.primeFactors, r ≤ p

def cofactorRange (X p q : ℕ) : Finset ℕ :=
  Ioc (X/(p*q)) ((2*X)/(p*q))

theorem mem_cofactorRange {X p q m : ℕ} (h : 0 < p*q) :
    m ∈ cofactorRange X p q ↔ p*q*m ∈ Ioc X (2*X) := by
  simp only [cofactorRange, mem_Ioc, Nat.div_lt_iff_lt_mul h, Nat.le_div_iff_mul_le h,
    mul_comm m (p*q)]

private theorem factors_marked {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : 0 < m) :
    p ∈ (p*q*m).primeFactors ∧ q ∈ (p*q*m).primeFactors := by
  have hn := (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hm).ne'
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left (dvd_mul_right p q) m, hn⟩,
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_left (dvd_mul_left q p) m, hn⟩⟩

theorem root_eq_iff {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) (hm : 0 < m) :
    p = root (p*q*m) ↔ smooth m p := by
  have hn := (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hm).ne'
  constructor
  · intro he r hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
    have hmem := Nat.mem_primeFactors.mpr ⟨hrp, dvd_mul_of_dvd_right hrd (p*q), hn⟩
    rw [he]
    exact le_sup (f := id) hmem
  · intro hs
    apply le_antisymm (le_sup (f := id) (factors_marked hp hq hm).1)
    apply Finset.sup_le
    intro r hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
    rcases hrp.dvd_mul.mp hrd with hr' | hr'
    · rcases hrp.dvd_mul.mp hr' with hrp' | hrq'
      · exact Nat.le_of_dvd hp.pos hrp'
      · exact (Nat.le_of_dvd hq.pos hrq').trans hqp
    · exact hs r (Nat.mem_primeFactors.mpr ⟨hrp,hr',hm.ne'⟩)

theorem marked_iff {X p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hm : 0 < m) :
    marked markLargest X p q (p*q*m) ↔
      smooth m p ∧ (¬ p ∣ (p*q*m).centralBinom) ∧ (¬ q ∣ (p*q*m).centralBinom) := by
  have hh := factors_marked hp hq hm
  simp only [marked, markLargest, root_eq_iff hp hq hqp.le hm, badPrimes, mem_filter,
    Finset.mem_erase, hh.1, hh.2, true_and]
  have hn : q ≠ p := hqp.ne
  tauto

open Classical in
/-- For fixed oriented primes every counted integer has a unique cofactor,
and the permitted cofactors are exactly the smooth half-box samples. -/
theorem pairCount_eq_half (X p q D E : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hD : 4*X < p^(D+2)) (hE : 4*X < q^(E+2)) :
    pairCount markLargest X p q =
      ((cofactorRange X p q).filter (fun m => smooth m p ∧
        ∀ i, Int.fract (coords p q m D E i) < 1/2)).card := by
  classical
  have hpq := Nat.mul_pos hp.pos hq.pos
  have he (m : ℕ) (hm : m ∈ cofactorRange X p q) :
      marked markLargest X p q (p*q*m) ↔
      smooth m p ∧ ∀ i, Int.fract (coords p q m D E i) < 1/2 := by
    have hw := mem_Ioc.mp ((mem_cofactorRange hpq).mp hm)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hw)
    rw [marked_iff hp hq hqp hm0, pair_half_box X p q m D E hp hq hw.2 hD hE]
  have divides (n : ℕ) (hn : marked markLargest X p q n) : p*q ∣ n := by
    have hp' := (Nat.mem_primeFactors.mp (mem_filter.mp hn.2.1).1).2.1
    have hq' := (Nat.mem_primeFactors.mp (mem_filter.mp (mem_erase.mp hn.2.2).2).1).2.1
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hqp)).mul_dvd_of_dvd_of_dvd hp' hq'
  unfold pairCount
  apply Finset.card_bij' (fun n _ => n/(p*q)) (fun m _ => p*q*m)
  · intro n hn
    obtain ⟨hxn, hmarked⟩ := mem_filter.mp hn
    have h := Nat.mul_div_cancel' (divides n hmarked)
    have hm : n/(p*q) ∈ cofactorRange X p q := (mem_cofactorRange hpq).mpr (by rw [h]; exact hxn)
    exact mem_filter.mpr ⟨hm, (he _ hm).mp (by rw [h]; exact hmarked)⟩
  · intro m hm
    obtain ⟨hr, hh⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_cofactorRange hpq).mp hr, (he m hr).mpr hh⟩
  · intro n hn
    exact Nat.mul_div_cancel' (divides n (mem_filter.mp hn).2)
  · intro m _
    exact Nat.mul_div_cancel_left m hpq

open Classical in
/-- Every cofactor removed by the largest-prime restriction is covered by
at least one rough certificate, without changing its carry coordinates. -/
theorem unrestricted_le_smooth_add_rough (X p q : ℕ) (hpq : 0 < p*q) (H : ℕ → Prop) :
    ((cofactorRange X p q).filter H).card ≤
      ((cofactorRange X p q).filter (fun m => smooth m p ∧ H m)).card +
      ((A081767RoughMass.roughSample X (p*q) p).filter (fun rt => H (rt.1*rt.2))).card := by
  classical
  let G := (cofactorRange X p q).filter (fun m => smooth m p ∧ H m)
  let R := (A081767RoughMass.roughSample X (p*q) p).filter (fun rt => H (rt.1*rt.2))
  have hsub : (cofactorRange X p q).filter H ⊆ G ∪ R.image (fun rt => rt.1*rt.2) := by
    intro m hm
    obtain ⟨hm, hh⟩ := mem_filter.mp hm
    by_cases hs : smooth m p
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, hs, hh⟩)
    · unfold smooth at hs
      push Not at hs
      obtain ⟨r, hr, hgt⟩ := hs
      obtain ⟨t,rfl⟩ := (Nat.mem_primeFactors.mp hr).2.1
      have hw := mem_Ioc.mp ((mem_cofactorRange hpq).mp hm)
      apply mem_union_right G
      apply mem_image.mpr
      refine ⟨(⟨r,t⟩ : Σ _ : ℕ, ℕ), ?_, rfl⟩
      apply mem_filter.mpr
      refine ⟨(A081767RoughMass.mem_roughSample hpq).mpr ⟨(Nat.mem_primeFactors.mp hr).1,
        hgt, ?_⟩, hh⟩
      simpa only [mul_assoc] using hw
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

open Classical in
/-- Direct finite lower bound for the marked pair count from the full and
rough half-box counts on precisely the two samples of the Fourier argument. -/
theorem unrestricted_half_le_pair_add_rough (X p q D E : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (hD : 4*X < p^(D+2)) (hE : 4*X < q^(E+2)) :
    ((cofactorRange X p q).filter (fun m => ∀ i, Int.fract (coords p q m D E i) < 1/2)).card ≤
      pairCount markLargest X p q + ((A081767RoughMass.roughSample X (p*q) p).filter
        (fun rt => ∀ i, Int.fract (coords p q (rt.1*rt.2) D E i) < 1/2)).card := by
  rw [pairCount_eq_half X p q D E hp hq hqp hD hE]
  simpa using unrestricted_le_smooth_add_rough X p q (Nat.mul_pos hp.pos hq.pos)
    (fun m => ∀ i, Int.fract (coords p q m D E i) < 1/2)

open A081767PrimeBoxes A081767RoughMass
open Filter
open scoped Topology

/-- Full cofactor sample with coordinates (p,q,m) in a prime rectangle. -/
def fullBox (a b c d : ℝ) (X : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (band a b X).sigma fun p => (band c d X).sigma fun q => cofactorRange X p q

def fullCoords (D E : ℕ) (v : Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  coords v.1 v.2.1 v.2.2 D E

def roughCoords (D E : ℕ) (v : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  coords v.1 v.2.1 (v.2.2.1 * v.2.2.2) D E

theorem card_fullBox (a b c d : ℝ) (X : ℕ) :
    ((fullBox a b c d X).card : ℝ) =
      ∑ p ∈ band a b X, ∑ q ∈ band c d X, (A081767PrimeBoxes.multiplicity X (p*q) : ℝ) := by
  simp only [fullBox, cofactorRange, card_sigma, Nat.card_Ioc, Nat.cast_sum, A081767PrimeBoxes.multiplicity]

open Classical in
private theorem card_filter_double {κ : Type*} (P Q : Finset ℕ) (S : ℕ → ℕ → Finset κ)
    (H : (Σ _ : ℕ, Σ _ : ℕ, κ) → Prop) [DecidablePred H] :
    ((P.sigma (fun p => Q.sigma (fun q => S p q))).filter H).card =
      ∑ p ∈ P, ∑ q ∈ Q, ((S p q).filter (fun m => H ⟨p,q,m⟩)).card := by
  classical
  rw [Finset.filter_sigma _ _ _, Finset.card_sigma]
  apply sum_congr rfl
  intro p _
  rw [Finset.filter_sigma _ _ _, Finset.card_sigma]

open Classical in
/-- A rectangle-level comparison on the actual full and rough samples. -/
theorem full_le_pairs_add_rough {a b c d : ℝ} (X D E : ℕ)
    (hinputs : ∀ p ∈ band a b X, ∀ q ∈ band c d X,
      q < p ∧ 4*X < p^(D+2) ∧ 4*X < q^(E+2)) :
    ((fullBox a b c d X).filter (fun v => ∀ i, Int.fract (fullCoords D E v i) < 1/2)).card ≤
      (∑ p ∈ band a b X, ∑ q ∈ band c d X, pairCount markLargest X p q) +
      ((roughBox a b c d X).filter (fun v => ∀ i, Int.fract (roughCoords D E v i) < 1/2)).card := by
  classical
  have hh (p : ℕ) (hp : p ∈ band a b X) (q : ℕ) (hq : q ∈ band c d X) :=
    unrestricted_half_le_pair_add_rough X p q D E (mem_filter.mp hp).2 (mem_filter.mp hq).2
      (hinputs p hp q hq).1 (hinputs p hp q hq).2.1 (hinputs p hp q hq).2.2
  unfold fullBox roughBox fullCoords roughCoords
  rw [card_filter_double (band a b X) (band c d X) (cofactorRange X) _,
    card_filter_double (band a b X) (band c d X) (fun p q => roughSample X (p*q) p) _]
  simpa only [sum_add_distrib] using sum_le_sum (fun p hp => sum_le_sum (fun q hq => hh p hp q hq))

/-- Strict separation from the top-digit endpoint gives the power bound
uniformly for all primes in a logarithmic band. -/
theorem band_power {a b : ℝ} (D : ℕ) (h : 1 < a*((D:ℝ)+2)) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ band a b X, 4*X < p^(D+2) := by
  have hg := (tendsto_rpow_atTop (by linarith : 0 < a*((D:ℝ)+2)-1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hg.eventually (eventually_gt_atTop (4:ℝ))] with X hx hX
  intro p hp
  have hxR : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  change 4 < (X:ℝ)^(a*((D:ℝ)+2)-1) at hX
  rw [Real.rpow_sub hxR, Real.rpow_one] at hX
  have ht := (lt_div_iff₀ hxR).mp hX
  rw [show (D:ℝ)+2 = (↑(D+2:ℕ):ℝ) by push_cast; ring, Real.rpow_mul_natCast hxR.le] at ht
  obtain ⟨hI,hp⟩ := mem_filter.mp hp
  have hlo := (Nat.floor_lt' hp.ne_zero).mp (mem_Ioc.mp hI).1
  exact_mod_cast ht.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg hxR.le a) hlo.le _)

theorem rectangle_inputs {a b c d : ℝ} (D E : ℕ) (horder : d ≤ a)
    (hD : 1 < a*((D:ℝ)+2)) (hE : 1 < c*((E:ℝ)+2)) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ band a b X, ∀ q ∈ band c d X,
      q < p ∧ 4*X < p^(D+2) ∧ 4*X < q^(E+2) := by
  filter_upwards [eventually_ge_atTop 1, band_power (b:=b) D hD, band_power (b:=d) E hE]
    with X hx h1 h2
  intro p hp q hq
  refine ⟨?_, h1 _ hp, h2 _ hq⟩
  have hf : ⌊(X:ℝ)^d⌋₊ ≤ ⌊(X:ℝ)^a⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) horder)
  exact ((mem_Ioc.mp (mem_filter.mp hq).1).2.trans hf).trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1

/-- The first logarithmic interval contains the larger marked prime. -/
structure Rectangle where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  D : ℕ
  E : ℕ
  ha : 0 < a
  hab : a ≤ b
  hc : 0 < c
  hcd : c ≤ d
  horder : d ≤ a
  hbox : b+d < 1
  hD : 1 < a*((D:ℝ)+2)
  hE : 1 < c*((E:ℝ)+2)

def Rectangle.mass (B : Rectangle) := Real.log (B.b/B.a)*Real.log (B.d/B.c)
def Rectangle.payment (B : Rectangle) :=
  (1/2 : ℝ)^(B.D+B.E) * B.mass * (1-Real.log (max B.a (1-B.a-B.c)/B.a))
def Rectangle.pairRate (B : Rectangle) (X : ℕ) : ℝ :=
  ((∑ p ∈ band B.a B.b X, ∑ q ∈ band B.c B.d X, pairCount markLargest X p q : ℕ) : ℝ)/X

/-- Only nontrivial Fourier characters occur in these two hypotheses. -/
def cancellation {κ J : Type*} [Fintype J] (S : ℕ → Finset κ) (x : κ → J → ℝ) : Prop :=
  ∀ n : J → ℤ, n ≠ 0 → Tendsto (fun X : ℕ =>
    (∑ v ∈ S X, Complex.exp (Complex.I *
      ((2*Real.pi*(∑ j, (n j : ℝ)*x v j) : ℝ) : ℂ))) / (X:ℂ)) atTop (𝓝 0)

def Rectangle.fullCancellation (B : Rectangle) := cancellation
  (fullBox B.a B.b B.c B.d) (fullCoords B.D B.E)

def Rectangle.roughCancellation (B : Rectangle) := cancellation
  (roughBox B.a B.b B.c B.d) (roughCoords B.D B.E)

/-- Two arithmetic Fourier bounds for a regular rectangle imply the
certified lower rate for its actual marked-pair counts. -/
theorem rectangle_eventually (B : Rectangle) (hf : B.fullCancellation) (hr : B.roughCancellation)
    (t : ℝ) (ht : t < B.payment) : ∀ᶠ X : ℕ in atTop, t < B.pairRate X := by
  classical
  let θ := (1/2:ℝ)^(B.D+B.E)
  let U := B.mass * Real.log (max B.a (1-B.a-B.c)/B.a)
  let F (X : ℕ) := fullBox B.a B.b B.c B.d X
  let R (X : ℕ) := roughBox B.a B.b B.c B.d X
  let FC (X : ℕ) : ℝ := ((F X).filter (fun v => ∀ i, Int.fract (fullCoords B.D B.E v i) < 1/2)).card
  let RC (X : ℕ) : ℝ := ((R X).filter (fun v => ∀ i, Int.fract (roughCoords B.D B.E v i) < 1/2)).card
  have hmass : Tendsto (fun X : ℕ => ((F X).card:ℝ)/X) atTop (𝓝 B.mass) := by
    simpa only [F, card_fullBox, Rectangle.mass] using unrestricted_mass B.ha B.hab B.hc B.hcd B.hbox
  have hbound : ∀ᶠ X : ℕ in atTop, 0 < (X:ℝ) ∧ ((F X).card:ℝ) ≤ (|B.mass|+1)*X := by
    have hu : B.mass < |B.mass|+1 := by linarith [le_abs_self B.mass]
    filter_upwards [hmass.eventually (gt_mem_nhds hu), eventually_gt_atTop 0] with X hx hX
    have hXR : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
    exact ⟨hXR, ((div_lt_iff₀ hXR).mp hx).le⟩
  have hf0 := A081767ScaledBox.scaled_half_box_eventually F (fun _ => fullCoords B.D B.E)
    (fun X : ℕ => (X:ℝ)) (C:=|B.mass|+1) (by positivity) hbound hf
  have hr0 := roughBox_half_event B.ha B.hab B.hc B.hcd (fun _ => roughCoords B.D B.E) hr
  simp only [Fintype.card_sum, Fintype.card_fin] at hf0 hr0
  change Tendsto (fun X => FC X/X - θ*(((F X).card:ℝ)/X)) atTop (𝓝 0) at hf0
  change Tendsto (fun X => RC X/X - θ*(((R X).card:ℝ)/X)) atTop (𝓝 0) at hr0
  have hfull := hf0.add (hmass.const_mul θ)
  simp only [sub_add_cancel,zero_add] at hfull
  have hgap : t < θ*(B.mass-U) := by
    dsimp only [Rectangle.payment] at ht
    dsimp only [θ,U]
    linarith only [ht]
  let ε := (θ*(B.mass-U)-t)/4
  have he : 0 < ε := by dsimp [ε]; linarith
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu := rough_box_eventually_lt B.ha B.hab B.hc B.hcd
    (Z:=U+ε) (by change U < U+ε; linarith)
  filter_upwards [hfull.eventually (lt_mem_nhds (by linarith : θ*B.mass-ε < θ*B.mass)),
    hr0.eventually (gt_mem_nhds he), hu, rectangle_inputs (b:=B.b) B.D B.E B.horder B.hD B.hE,
    eventually_gt_atTop 0] with X hfx hrx hux hi hX
  have hXR : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hfc : FC X ≤ ((∑ p ∈ band B.a B.b X, ∑ q ∈ band B.c B.d X,
      pairCount markLargest X p q : ℕ) : ℝ) + RC X := by
    dsimp only [FC, RC, F, R]
    exact_mod_cast full_le_pairs_add_rough X B.D B.E hi
  have hcompare : FC X/X ≤ B.pairRate X + RC X/X := by
    simpa only [Rectangle.pairRate,add_div] using div_le_div_of_nonneg_right hfc hXR.le
  have hrmass : ((R X).card:ℝ)/X < U+ε := by simpa only [R,card_roughBox] using hux
  have hru := mul_le_mul_of_nonneg_left hrmass.le hθ
  have heθ := mul_le_mul_of_nonneg_right hθ1 he.le
  change θ*B.mass-ε < FC X/X at hfx
  change RC X/X - θ*(((R X).card:ℝ)/X) < ε at hrx
  dsimp only [ε] at *
  linarith only [hfx,hcompare,hru,heθ,hrx,hgap]

/-- Separation of logarithmic rectangles allows contact at endpoints,
since the prime bands are open on the lower edge and closed on the upper. -/
def Rectangle.separated (B C : Rectangle) : Prop :=
  B.b ≤ C.a ∨ C.b ≤ B.a ∨ B.d ≤ C.c ∨ C.d ≤ B.c

private def primePairs (B : Rectangle) (X : ℕ) :=
  (band B.a B.b X).product (band B.c B.d X)

private theorem disjoint_bands {a b c d : ℝ} (h : b ≤ c) {X : ℕ} (hX : 1 ≤ X) :
    Disjoint (band a b X) (band c d X) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hf : ⌊(X:ℝ)^b⌋₊ ≤ ⌊(X:ℝ)^c⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) h)
  exact (not_lt.mpr ((mem_Ioc.mp (mem_filter.mp hp).1).2.trans hf)) (mem_Ioc.mp (mem_filter.mp hq).1).1

private theorem separated_primePairs {B C : Rectangle} (h : B.separated C) {X : ℕ} (hX : 1 ≤ X) :
    Disjoint (primePairs B X) (primePairs C X) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨hp,hq⟩ := mem_product.mp hv
  obtain ⟨hp',hq'⟩ := mem_product.mp hw
  rcases h with h | h | h | h
  · exact Finset.disjoint_left.mp (disjoint_bands h hX) hp hp'
  · exact Finset.disjoint_left.mp (disjoint_bands h hX) hp' hp
  · exact Finset.disjoint_left.mp (disjoint_bands h hX) hq hq'
  · exact Finset.disjoint_left.mp (disjoint_bands h hX) hq' hq

private theorem band_sub {a b : ℝ} (hb : b ≤ 1) {X : ℕ} (hX : 1 ≤ X) :
    band a b X ⊆ primeSet X := by
  intro p hp
  obtain ⟨hw, hp⟩ := mem_filter.mp hp
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hb' : (X:ℝ)^b ≤ X := by simpa using Real.rpow_le_rpow_of_exponent_le hx hb
  have hf : ⌊(X:ℝ)^b⌋₊ ≤ X := by simpa using Nat.floor_le_floor hb'
  have hle := (mem_Ioc.mp hw).2.trans hf
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, by omega⟩, hp⟩

/-- Each ordered prime pair occurs in at most one member of a separated
finite family, so its rectangle rates can be summed before taking limits. -/
theorem finite_rates_le {ι : Type*} (s : Finset ι) (B : ι → Rectangle)
    (hdis : (s : Set ι).Pairwise (fun i j => (B i).separated (B j)))
    (X : ℕ) (hX : 1 ≤ X) :
    ∑ i ∈ s, (B i).pairRate X ≤ markedAverage markLargest X := by
  classical
  let P (i : ι) := primePairs (B i) X
  have hpw : Set.PairwiseDisjoint (s : Set ι) P := by
    intro i hi j hj hij
    exact separated_primePairs (hdis hi hj hij) hX
  have hsub : s.biUnion P ⊆ (primeSet X).product (primeSet X) := by
    intro v hv
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hv
    obtain ⟨hp,hq⟩ := mem_product.mp h
    have h1 := (B i).hbox
    have h2 := (B i).hc
    have h3 := (B i).hcd
    have h4 := (B i).ha
    have h5 := (B i).hab
    exact mem_product.mpr ⟨band_sub (by linarith) hX hp, band_sub (by linarith) hX hq⟩
  let f (v : ℕ × ℕ) := (pairCount markLargest X v.1 v.2 : ℝ)
  have hu : ∑ v ∈ s.biUnion P, f v ≤ ∑ v ∈ (primeSet X).product (primeSet X), f v :=
    sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => Nat.cast_nonneg _)
  rw [sum_biUnion hpw] at hu
  rw [pair_expansion]
  simp only [Rectangle.pairRate, Nat.cast_sum, ← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  have hprod (A C : Finset ℕ) :
      ∑ v ∈ A.product C, f v = ∑ p ∈ A, ∑ q ∈ C, (pairCount markLargest X p q : ℝ) :=
    Finset.sum_product A C f
  simpa only [P, primePairs, hprod] using hu

/-- Finite rectangle payments remain additive under the two cancellation
conditions on each rectangle. -/
theorem finite_rectangles_eventually {ι : Type*} (s : Finset ι) (B : ι → Rectangle)
    (hdis : (s : Set ι).Pairwise (fun i j => (B i).separated (B j)))
    (hf : ∀ i ∈ s, (B i).fullCancellation) (hr : ∀ i ∈ s, (B i).roughCancellation)
    (t : ℝ) (ht : t < ∑ i ∈ s, (B i).payment) :
    ∀ᶠ X : ℕ in atTop, t < markedAverage markLargest X := by
  let L := ∑ i ∈ s, (B i).payment
  let ε := (L-t)/((s.card:ℝ)+1)
  have hp : 0 < (s.card:ℝ)+1 := by positivity
  have he : 0 < ε := div_pos (sub_pos.mpr ht) hp
  have hrel : ε*((s.card:ℝ)+1) = L-t := div_mul_cancel₀ _ hp.ne'
  have hpre : t < L-(s.card:ℝ)*ε := by linarith only [he, hrel]
  have hrate : ∀ᶠ X : ℕ in atTop, ∀ i ∈ s, (B i).payment-ε < (B i).pairRate X :=
    (eventually_all_finset s).mpr (fun i hi =>
      rectangle_eventually (B i) (hf i hi) (hr i hi) _ (by linarith))
  filter_upwards [hrate, eventually_ge_atTop 1] with X hx hX
  have hh := sum_le_sum (fun i hi => (hx i hi).le)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  exact hpre.trans_le (hh.trans (finite_rates_le s B hdis X hX))

/-- Exact interface for a geometric exhaustion of the certified constant.
The finite disjoint family can depend on the requested accuracy. -/
theorem disproof_of_rectangle_exhaustion
    (h : ∀ t : ℝ, t < (126820385846:ℝ)/1000000000000 → ∃ s : Finset Rectangle,
      (s : Set Rectangle).Pairwise Rectangle.separated ∧
      (∀ B ∈ s, B.fullCancellation) ∧ (∀ B ∈ s, B.roughCancellation) ∧
      t < ∑ B ∈ s, B.payment) :
    ¬ (type_of% @OMA.S_oeis_a081767.main) := by
  apply disproof_of_certified_pair_count markLargest
  intro t ht
  obtain ⟨s,hd,hf,hr,hp⟩ := h t ht
  simpa only [← pair_expansion] using
    (finite_rectangles_eventually s id hd hf hr t hp).frequently

end
end A081767PairSamples
end

-- UnrestrictedCharacters
section
open Finset Filter A081767PrimeBoxes A081767PairSamples A081767PairDigits
open A081767RoughCharacters A081767BlockRegime
open scoped Topology

namespace A081767UnrestrictedCharacters

noncomputable section

def cofactorSum (X p q : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ cofactorRange X p q, A081767Cofactor.phase ((m:ℝ)*α)

def scalar (D E : ℕ) (v : Fin D ⊕ Fin E → ℤ) (p q : ℕ) : ℝ :=
  ∑ j, (v j:ℝ)*frequency p q D E j

theorem coords_dot (D E : ℕ) (v : Fin D ⊕ Fin E → ℤ) (p q m : ℕ) :
    (∑ j, (v j:ℝ)*coords p q m D E j) = (m:ℝ)*scalar D E v p q := by
  rw [scalar, mul_sum]
  apply sum_congr rfl
  intro j _
  unfold coords
  ring

/-- The literal Fourier count on the registered full sample equals the
sum of ordinary one-dimensional geometric progressions. -/
theorem fullCoords_sum_eq (a b c d : ℝ) (X D E : ℕ) (v : Fin D ⊕ Fin E → ℤ) :
    (∑ z ∈ fullBox a b c d X, A081767Cofactor.phase (∑ j, (v j:ℝ)*fullCoords D E z j)) =
    ∑ p ∈ band a b X, ∑ q ∈ band c d X, cofactorSum X p q (scalar D E v p q) := by
  simp only [fullBox, fullCoords, sum_sigma, coords_dot, cofactorSum]

theorem roughCoords_sum_eq (a b c d : ℝ) (X D E : ℕ) (v : Fin D ⊕ Fin E → ℤ) :
    (∑ z ∈ A081767RoughMass.roughBox a b c d X,
      A081767Cofactor.phase (∑ j, (v j:ℝ)*roughCoords D E z j)) =
    ∑ p ∈ band a b X, ∑ q ∈ band c d X, fullSum X (p*q) p (scalar D E v p q) := by
  simp only [A081767RoughMass.roughBox, A081767RoughMass.roughSample, roughCoords, sum_sigma,
    coords_dot, fullSum, row, Nat.cast_mul]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro t _
  congr 1
  ring

theorem cofactor_trivial (X p q : ℕ) (α : ℝ) :
    ‖cofactorSum X p q α‖ ≤ 2*(X:ℝ)/((p:ℝ)*q) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [cofactorRange, A081767Cofactor.norm_phase, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  push_cast
  exact Nat.floor_le (by positivity)

/-- An ordinary m-row with a nonresonant first multiple costs at most N+1. -/
theorem cofactor_separated (X p q n : ℕ) (α : ℝ)
    (hsep : 1/((n:ℝ)+1) < |α - round α|) : ‖cofactorSum X p q α‖ ≤ (n:ℝ)+1 := by
  have h := A081767PairBlock.geometric_cofactor α (1/((n:ℝ)+1)) (by positivity) hsep
    (X/(p*q)+1) ((2*X)/(p*q)+1) (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))
  simpa only [Ico_add_one_add_one_eq_Ioc, cofactorSum, cofactorRange, one_div, inv_inv] using h

/-- Both generic mode alternatives on the unrestricted rectangle yield the
same normalized blockError as the rough cofactor estimate. -/
theorem ordinary_regime_block {X P q : ℕ} {ζ η τ B : ℝ} (g : ℕ → ℝ)
    (par : Parameters X P q ζ η τ) (hη : 0 < η)
    (mask : Finset ℕ) (hm : mask ⊆ Icc P (2*P))
    (alt : Separated X P q ζ (fun p => B*p+g p) ∨ Large X P ζ B g) :
    ‖∑ p ∈ mask, cofactorSum X p q (B*p+g p)‖ ≤ ((X:ℝ)/q)*blockError X ζ η := by
  let U := (X:ℝ)/((P:ℝ)*q)
  let F (p : ℕ) := cofactorSum X p q (B*p+g p)
  let e := (X:ℝ)^ζ
  let T := 2*U
  let G := 2*U/(X:ℝ)^η
  have hx : (2:ℝ) ≤ X := by exact_mod_cast par.hx
  have hx' : 0 < (X:ℝ) := by linarith
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr par.hP
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr par.hq
  have hU : 0 ≤ U := by unfold U; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have he : 0 < e := Real.rpow_pos_of_pos hx' _
  have hPU : (P:ℝ)*U = (X:ℝ)/q := by unfold U; field_simp
  have hC : (mask.card:ℝ) ≤ (P:ℝ)+1 := by
    have hc := card_le_card hm
    rw [Nat.card_Icc] at hc
    exact_mod_cast (show mask.card ≤ P+1 by omega)
  have trivial (p : ℕ) (hi : p ∈ mask) : ‖F p‖ ≤ T := by
    apply (cofactor_trivial X p q _).trans
    have H : (X:ℝ)/((p:ℝ)*q) ≤ U := div_le_div_of_nonneg_left hx'.le (mul_pos hp hq)
      (by exact_mod_cast Nat.mul_le_mul_right q (mem_Icc.mp (hm hi)).1)
    calc _ = 2*((X:ℝ)/((p:ℝ)*q)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left H (by norm_num)
  have hL : 1 ≤ L X ζ := by
    have hh := Real.one_le_rpow (by linarith : 1 ≤ (X:ℝ)) hη.le
    exact_mod_cast hh.trans par.hLmin
  have ordinary (p : ℕ) (_hi : p ∈ mask) (sep : ∀ k : ℕ, 0 < k → k ≤ L X ζ → ∀ z : ℤ,
      delta X P q ζ < |(k:ℝ)*(B*p+g p) - z|) : ‖F p‖ ≤ G := by
    have h := sep 1 Nat.one_pos hL (round (B*p+g p))
    have hs := cofactor_separated X p q (N X P q ζ) (B*p+g p) (by
      simpa only [delta, Nat.cast_one, one_mul] using h)
    have hN : (1:ℝ) ≤ N X P q ζ := by exact_mod_cast par.hN
    have hMU : M X P q ≤ U := by unfold M U; gcongr; linarith
    have hh := par.hM.trans hMU
    refine hs.trans ?_
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hx' η)).mpr
    calc
      _ ≤ (2*(N X P q ζ:ℝ))*(X:ℝ)^η := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by dsimp [U] at hh ⊢; nlinarith
  have sumBound : ‖∑ p ∈ mask, F p‖ ≤ (30/e^3)*P*T+((P:ℝ)+1)*G := by
    rcases alt with small | ⟨hB,hcoef,hsize,hmain,hg⟩
    · calc
        _ ≤ ∑ p ∈ mask, ‖F p‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ mask, G := sum_le_sum fun p hi => ordinary p hi (small p (hm hi))
        _ = (mask.card:ℝ)*G := by simp
        _ ≤ ((P:ℝ)+1)*G := mul_le_mul_of_nonneg_right hC hG
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · exact A081767PairBlock.dyadic_partner_sum P (L X ζ) B (delta X P q ζ) e g par.hP hB
        par.hE par.hL (by unfold delta; positivity) par.hδ hcoef hsize hmain hg mask hm F hT hG trivial ordinary
  have H : ‖∑ p ∈ mask, F p‖ ≤ ((X:ℝ)/q)*(60/e^3+4/(X:ℝ)^η) := by
    apply sumBound.trans
    calc
      _ ≤ (30/e^3)*P*T+(2*P)*G := by gcongr; exact_mod_cast (show P+1≤2*P by have := par.hP; omega)
      _ = _ := by dsimp [T,G]; rw [← hPU]; ring
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
  have hlog₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hC' : (4:ℝ) ≤ (192/Real.log 2)*Real.log X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog₂]
    linarith
  apply H.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · have hl := Real.log_nonneg (by linarith : 1 ≤ 2*(X:ℝ))
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · exact div_le_div₀ (by linarith) hC' (Real.rpow_pos_of_pos hx' _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

theorem rough_regime_block {X P q : ℕ} {ζ η τ B : ℝ} (g : ℕ → ℝ)
    (par : Parameters X P q ζ η τ) (hη : 0 < η)
    (mask : Finset ℕ) (hm : mask ⊆ Icc P (2*P))
    (alt : Separated X P q ζ (fun p => B*p+g p) ∨ Large X P ζ B g) :
    ‖∑ p ∈ mask, retained X (p*q) p ((X:ℝ)^τ) (B*p+g p)‖ ≤ ((X:ℝ)/q)*blockError X ζ η := by
  rcases alt with small | ⟨hB,hcoef,hsize,hmain,hg⟩
  · exact partner_small_error X q P (L X ζ) (N X P q ζ) _ ζ η _ par.hx par.hq par.hP par.hN
      hη.le par.hPmin par.hW par.hLmin par.hM mask hm (fun p hi => small p (hm hi))
  · exact partner_block X q P (L X ζ) (N X P q ζ) B (delta X P q ζ) ((X:ℝ)^ζ) _ η g
      par.hx par.hq par.hP par.hN hη.le par.hPmin par.hW par.hLmin par.hM le_rfl
      hB par.hE par.hL par.hδ hcoef hsize hmain hg mask hm

/-- A positive exponent is chosen only after the logarithmic scales of
an occupied-block sequence have converged. This is shared by both samples. -/
theorem rectangle_of_power_subsequences {a b c d : ℝ} (hb : b ≤ 1) (hd : d ≤ 1)
    (F : ℕ → ℕ → ℕ → ℂ)
    (hsub : ∀ X q j : ℕ → ℕ, Tendsto X atTop atTop →
      (∀ n, q n ∈ band c d (X n)) →
      (∀ n, j n ∈ range (Nat.log 2 (2*X n)+1)) →
      (∀ n, (pBlock a b (X n) (j n)).Nonempty) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ η : ℝ, 0 < ζ ∧ 0 < η ∧ ∀ᶠ k : ℕ in atTop,
        ‖∑ p ∈ pBlock a b (X (φ k)) (j (φ k)), F (X (φ k)) p (q (φ k))‖ ≤
          ((X (φ k):ℝ)/q (φ k))*blockError (X (φ k)) ζ η) :
    Tendsto (fun X : ℕ => (∑ p ∈ band a b X, ∑ q ∈ band c d X, F X p q)/(X:ℂ)) atTop (𝓝 0) := by
  apply of_partner_subsequences hb hd F
  intro X q j hx hq hj hm
  obtain ⟨φ,hφ,ζ,η,hζ,hη,hs⟩ := hsub X q j hx hq hj hm
  refine ⟨φ, hφ, ?_⟩
  have hXt := hx.comp hφ.tendsto_atTop
  have hlimit := (blockError_decay hζ hη).comp hXt
  refine squeeze_zero' ?_ ?_ hlimit
  · filter_upwards [hXt.eventually_ge_atTop 2] with k hk
    have hX : 2 ≤ X (φ k) := hk
    have hlog := Real.log_nonneg (by exact_mod_cast (show 1≤X (φ k) by omega) : 1 ≤ (X (φ k):ℝ))
    unfold logCost
    positivity
  · filter_upwards [hs, hXt.eventually_ge_atTop 2] with k he hx'
    have hX : 2 ≤ X (φ k) := hx'
    have hp : 0 < (X (φ k):ℝ) := Nat.cast_pos.mpr (by omega)
    have hq' : 0 < (q (φ k):ℝ) := Nat.cast_pos.mpr (mem_filter.mp (hq (φ k))).2.pos
    have hlog := Real.log_nonneg (by exact_mod_cast (show 1≤X (φ k) by omega) : 1 ≤ (X (φ k):ℝ))
    have hC : 0 ≤ logCost (X (φ k)) := by unfold logCost; positivity
    apply mul_le_mul_of_nonneg_left _ hC
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by
      simp only [Function.comp_apply]
      field_simp)

/-- The two Fourier sums vanish simultaneously once each selected sequence
of occupied partner blocks has a subsequence in one of the analytic regimes. -/
theorem both_cancellations_of_regimes {a b c d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ 1)
    (B : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hreg : ∀ τ : ℝ, 0 < τ → ∀ X q j : ℕ → ℕ, Tendsto X atTop atTop →
      (∀ n, q n ∈ band c d (X n)) →
      (∀ n, j n ∈ range (Nat.log 2 (2*X n)+1)) →
      (∀ n, (pBlock a b (X n) (j n)).Nonempty) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ η : ℝ, 0 < ζ ∧ 0 < η ∧ ∀ᶠ k : ℕ in atTop,
        let x := X (φ k)
        let Q := q (φ k)
        let P := 2^(j (φ k))
        Parameters x P Q ζ η τ ∧
          (Separated x P Q ζ (fun p => B Q*p+g Q p) ∨ Large x P ζ (B Q) (g Q))) :
    Tendsto (fun X : ℕ => (∑ p ∈ band a b X, ∑ q ∈ band c d X,
      cofactorSum X p q (B q*p+g q p))/(X:ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun X : ℕ => (∑ p ∈ band a b X, ∑ q ∈ band c d X,
      fullSum X (p*q) p (B q*p+g q p))/(X:ℂ)) atTop (𝓝 0) := by
  have aux (τ : ℝ) (ht : 0 < τ) (F : ℕ → ℕ → ℕ → ℂ)
      (had : ∀ x Q j ζ η, Parameters x (2^j) Q ζ η τ → 0 < η →
        (Separated x (2^j) Q ζ (fun p => B Q*p+g Q p) ∨ Large x (2^j) ζ (B Q) (g Q)) →
        ‖∑ p ∈ pBlock a b x j, F x p Q‖ ≤ ((x:ℝ)/Q)*blockError x ζ η) :
      Tendsto (fun X : ℕ => (∑ p ∈ band a b X, ∑ q ∈ band c d X, F X p q)/(X:ℂ)) atTop (𝓝 0) := by
    apply rectangle_of_power_subsequences hb hd F
    intro X q j hx hq hj hm
    obtain ⟨φ,hφ,ζ,η,hζ,hη,hs⟩ := hreg τ ht X q j hx hq hj hm
    refine ⟨φ,hφ,ζ,η,hζ,hη,?_⟩
    filter_upwards [hs] with k hk
    exact had _ _ _ ζ η hk.1 hη hk.2
  constructor
  · exact aux 1 zero_lt_one _ (fun x Q j ζ η par he alt =>
      ordinary_regime_block (g Q) par he _ (pBlock_subset a b x j) alt)
  · apply full_rectangle_of_retained ha hab hc hcd (fun p q => B q*p+g q p)
    intro τ ht
    exact aux τ ht _ (fun x Q j ζ η par he alt =>
      rough_regime_block (g Q) par he _ (pBlock_subset a b x j) alt)

end
end A081767UnrestrictedCharacters
end

-- PairModeBridge
section
open Finset Filter A081767PairSamples A081767PairDigits A081767RoughCharacters
open A081767PrimeBoxes A081767RoughMass
open scoped Topology

namespace A081767PairSamples.Rectangle

/-- A closed exponent box on which every possible leading mode stays away
from transition and tie lines, including modes supported on one side. -/
def regular (B : Rectangle) : Prop :=
  B.d < B.a ∧ ((B.D:ℝ)+1)*B.b < 1 ∧ ((B.E:ℝ)+1)*B.d < 1 ∧
  ∀ u ∈ Set.Icc B.a B.b, ∀ v ∈ Set.Icc B.c B.d,
    (∀ r ∈ Icc 1 B.E, u ≠ (r:ℝ)*v) ∧
    (∀ s ∈ Icc 1 B.D, ∀ r ∈ Icc 1 B.E, ((s:ℝ)+1)*u ≠ ((r:ℝ)+1)*v)

end A081767PairSamples.Rectangle

namespace A081767PairModeBridge

noncomputable section

def powers (D : ℕ) := Icc 1 D

def powerEquiv (D : ℕ) : Fin D ≃ ↥(powers D) where
  toFun i := ⟨i.val+1, mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩⟩
  invFun j := ⟨j.val-1, by have := mem_Icc.mp j.property; omega⟩
  left_inv i := by ext; simp
  right_inv j := by apply Subtype.ext; dsimp; have := mem_Icc.mp j.property; omega

def indexEquiv (D E : ℕ) : (Fin D ⊕ Fin E) ≃ (↥(powers D) ⊕ ↥(powers E)) :=
  Equiv.sumCongr (powerEquiv D) (powerEquiv E)

def positiveMode {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) :
    (↥(powers D) ⊕ ↥(powers E)) → ℤ := fun j => v ((indexEquiv D E).symm j)

theorem positiveMode_ne_zero {D E : ℕ} {v : (Fin D ⊕ Fin E) → ℤ} (h : v ≠ 0) :
    positiveMode v ≠ 0 := by
  intro hv
  apply h
  funext i
  simpa only [positiveMode, Equiv.symm_apply_apply, Pi.zero_apply] using
    congrFun hv (indexEquiv D E i)

def leftCoeff {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) := leftMode (powers D) (powers E) (positiveMode v)
def rightCoeff {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) := rightMode (powers D) (powers E) (positiveMode v)

def leftSupport {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) :=
  (powers D).filter (fun j => leftCoeff v j ≠ 0)
def rightSupport {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) :=
  (powers E).filter (fun j => rightCoeff v j ≠ 0)

theorem support_nonempty {D E : ℕ} {v : (Fin D ⊕ Fin E) → ℤ} (hv : v ≠ 0) :
    (leftSupport v).Nonempty ∨ (rightSupport v).Nonempty := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (positiveMode_ne_zero hv)
  cases j with
  | inl j =>
    left
    refine ⟨j.val, mem_filter.mpr ⟨j.property, ?_⟩⟩
    simpa [leftCoeff, leftMode, j.property] using hj
  | inr j =>
    right
    refine ⟨j.val, mem_filter.mpr ⟨j.property, ?_⟩⟩
    simpa [rightCoeff, rightMode, j.property] using hj

theorem left_leader {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) (h : (leftSupport v).Nonempty) :
    ∃ s ∈ leftSupport v, s ∈ powers D ∧ leftCoeff v s ≠ 0 ∧ ∀ j ∈ leftSupport v, s ≤ j := by
  let s := (leftSupport v).min' h
  have hs : s ∈ leftSupport v := min'_mem _ h
  exact ⟨s, hs, (mem_filter.mp hs).1, (mem_filter.mp hs).2, fun j hj => min'_le _ j hj⟩

theorem right_leader {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) (h : (rightSupport v).Nonempty) :
    ∃ r ∈ rightSupport v, r ∈ powers E ∧ rightCoeff v r ≠ 0 ∧ ∀ j ∈ rightSupport v, r ≤ j := by
  let r := (rightSupport v).min' h
  have hr : r ∈ rightSupport v := min'_mem _ h
  exact ⟨r, hr, (mem_filter.mp hr).1, (mem_filter.mp hr).2, fun j hj => min'_le _ j hj⟩

/-- The numerical assumptions for the leading-exponent analysis hold
uniformly on the closed rectangle and on every actual support. -/
theorem regular_modes {B : Rectangle} (h : B.regular) {u v : ℝ}
    (hu : u ∈ Set.Icc B.a B.b) (hv : v ∈ Set.Icc B.c B.d) :
    0 < u ∧ 0 < v ∧ v < u ∧ u+v < 1 ∧
    (∀ s ∈ powers B.D, ((s+1:ℕ):ℝ)*u < 1) ∧
    (∀ r ∈ powers B.E, ((r+1:ℕ):ℝ)*v < 1 ∧ u ≠ (r:ℝ)*v) ∧
    (∀ s ∈ powers B.D, ∀ r ∈ powers B.E, u-(r:ℝ)*v ≠ v-(s:ℝ)*u) := by
  obtain ⟨horder,hD,hE,hspec⟩ := h
  obtain ⟨htrans,htie⟩ := hspec u hu v hv
  have top {K k : ℕ} {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b)
      (hk : k ∈ powers K) (hb : ((K:ℝ)+1)*b < 1) : ((k+1:ℕ):ℝ)*x < 1 := by
    have hle : ((k+1:ℕ):ℝ) ≤ (K:ℝ)+1 := by
      push_cast
      have hkk : (k:ℝ) ≤ K := Nat.cast_le.mpr (mem_Icc.mp hk).2
      linarith
    exact (mul_le_mul hle hxb hx (by positivity)).trans_lt hb
  have hup := B.ha.trans_le hu.1
  have hvp := B.hc.trans_le hv.1
  refine ⟨hup,hvp,(hv.2.trans_lt horder).trans_le hu.1,
    (add_le_add hu.2 hv.2).trans_lt B.hbox, fun s hs => top hup.le hu.2 hs hD,
    (fun r hr => ⟨top hvp.le hv.2 hr hE, htrans r hr⟩), ?_⟩
  intro s hs r hr he
  exact htie s hs r hr (by linarith only [he])

def modePhase {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) (p q : ℝ) :=
  A081767PairPhase.phase (leftSupport v) (rightSupport v) (leftCoeff v) (rightCoeff v) p q

def slope {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) (q : ℕ) : ℝ :=
  ∑ j ∈ rightSupport v, rightCoeff v j*(q:ℝ)⁻¹^j

def remainder {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) (q p : ℕ) : ℝ :=
  A081767Nonresonance.inversePart (leftSupport v) (leftCoeff v) q p

theorem modePhase_eq_slope_remainder {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) (p q : ℕ) :
    modePhase v p q = slope v q*p+remainder v q p := by
  unfold modePhase A081767PairPhase.phase slope remainder
  rw [mul_comm (p:ℝ)]

private theorem trim_sum (S : Finset ℕ) (f g : ℕ → ℝ) :
    ∑ j ∈ S.filter (fun j => f j ≠ 0), f j*g j = ∑ j ∈ S, f j*g j := by
  apply sum_subset (filter_subset _ _)
  intro j hj hm
  have hz : f j = 0 := by by_contra h; exact hm (mem_filter.mpr ⟨hj,h⟩)
  simp [hz]

theorem phase_eq_trimmed {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) (p q : ℝ) :
    A081767PairPhase.phase (powers D) (powers E) (leftCoeff v) (rightCoeff v) p q =
      modePhase v p q := by
  simp only [modePhase, A081767PairPhase.phase, A081767Nonresonance.inversePart,
    leftSupport, rightSupport, trim_sum]

theorem rough_reindex {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) (z : Tuple) :
    ∑ i, (v i:ℝ)*roughCoords D E z i = ∑ j, (positiveMode v j:ℝ)*carryCoord (powers D) (powers E) z j := by
  obtain ⟨p,q,r,t⟩ := z
  apply Fintype.sum_equiv (indexEquiv D E)
  intro i
  simp only [positiveMode, Equiv.symm_apply_apply]
  congr 1
  cases i <;> simp [roughCoords, coords, frequency, indexEquiv, powerEquiv, carryCoord,
    div_eq_mul_inv, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc]

/-- Exact scalar phase used by both integer samples, with zero modes omitted. -/
theorem dot_frequency {D E : ℕ} (v : (Fin D ⊕ Fin E) → ℤ) (p q : ℕ) :
    ∑ i, (v i:ℝ)*frequency p q D E i = modePhase v p q := by
  have hh := (rough_reindex v ⟨p,q,1,1⟩).trans
    (split_phase (powers D) (powers E) (positiveMode v) p q 1 1)
  refine Eq.trans ?_ (phase_eq_trimmed v p q)
  simpa only [roughCoords, coords, Nat.one_mul, Nat.cast_one, one_mul, leftCoeff, rightCoeff] using hh

/-- Block input in the analytic agent's variables: the phase uses exactly
the nonzero coefficients of the submitted torus character. -/
def roughBlocks (B : Rectangle) (v : (Fin B.D ⊕ Fin B.E) → ℤ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ ζ η : ℝ, 0 < ζ ∧ 0 < η ∧
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ band B.c B.d X, ∀ j ∈ range (Nat.log 2 (2*X)+1),
      ‖∑ p ∈ pBlock B.a B.b X j, retained X (p*q) p ((X:ℝ)^τ)
          (modePhase v p q)‖ ≤ ((X:ℝ)/q)*blockError X ζ η

theorem roughCancellation_of_blocks (B : Rectangle)
    (h : ∀ v : (Fin B.D ⊕ Fin B.E) → ℤ, v ≠ 0 → roughBlocks B v) :
    B.roughCancellation := by
  intro v hv
  have hb := B.hbox
  have hh1 := B.hc
  have hh2 := B.hcd
  have hh3 := B.ha
  have hh4 := B.hab
  have van := rough_fourier_vanishes_of_blocks (powers B.D) (powers B.E) (positiveMode v)
    B.ha B.hab (by linarith) B.hc B.hcd (by linarith) (by
      simpa only [roughBlocks, ← phase_eq_trimmed, leftCoeff, rightCoeff] using h v hv)
  apply van.congr
  intro X
  simp only [rough_reindex]

open A081767UnrestrictedCharacters

/-- The two scalar limits are precisely those produced by
`both_cancellations_of_regimes` after splitting the phase into its linear
coefficient and its inverse powers. They imply the Fourier hypotheses for
the actual arithmetic samples and their original Fin-sum coordinate types. -/
theorem cancellations_of_mode_sums (B : Rectangle)
    (h : ∀ v : (Fin B.D ⊕ Fin B.E) → ℤ, v ≠ 0 →
      Tendsto (fun X : ℕ => (∑ p ∈ band B.a B.b X, ∑ q ∈ band B.c B.d X,
        cofactorSum X p q (modePhase v p q))/(X:ℂ)) atTop (𝓝 0) ∧
      Tendsto (fun X : ℕ => (∑ p ∈ band B.a B.b X, ∑ q ∈ band B.c B.d X,
        fullSum X (p*q) p (modePhase v p q))/(X:ℂ)) atTop (𝓝 0)) :
    B.fullCancellation ∧ B.roughCancellation := by
  constructor
  · intro v hv
    apply (h v hv).1.congr
    intro X
    apply congrArg (fun w : ℂ => w/(X:ℂ))
    symm
    change (∑ z ∈ fullBox B.a B.b B.c B.d X,
      A081767Cofactor.phase (∑ i, (v i:ℝ)*fullCoords B.D B.E z i)) = _
    simpa only [scalar, dot_frequency] using fullCoords_sum_eq B.a B.b B.c B.d X B.D B.E v
  · intro v hv
    apply (h v hv).2.congr
    intro X
    apply congrArg (fun w : ℂ => w/(X:ℂ))
    symm
    change (∑ z ∈ roughBox B.a B.b B.c B.d X,
      A081767Cofactor.phase (∑ i, (v i:ℝ)*roughCoords B.D B.E z i)) = _
    simpa only [scalar, dot_frequency] using roughCoords_sum_eq B.a B.b B.c B.d X B.D B.E v

open A081767BlockRegime

/-- Every diverging sequence of occupied dyadic blocks has a subsequence
in one of the two regimes for this particular nonzero character. The
exponents are chosen after the subsequence and the truncation parameter. -/
def modeRegimes (B : Rectangle) (v : (Fin B.D ⊕ Fin B.E) → ℤ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ X q j : ℕ → ℕ, Tendsto X atTop atTop →
    (∀ n, q n ∈ band B.c B.d (X n)) →
    (∀ n, j n ∈ range (Nat.log 2 (2*X n)+1)) →
    (∀ n, (pBlock B.a B.b (X n) (j n)).Nonempty) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ η : ℝ, 0 < ζ ∧ 0 < η ∧ ∀ᶠ k : ℕ in atTop,
      let x := X (φ k)
      let Q := q (φ k)
      let P := 2^(j (φ k))
      Parameters x P Q ζ η τ ∧ (Separated x P Q ζ (fun p => slope v Q*p+remainder v Q p) ∨
        Large x P ζ (slope v Q) (remainder v Q))

theorem cancellations_of_mode_regimes (B : Rectangle)
    (h : ∀ v : (Fin B.D ⊕ Fin B.E) → ℤ, v ≠ 0 → modeRegimes B v) :
    B.fullCancellation ∧ B.roughCancellation := by
  apply cancellations_of_mode_sums
  intro v hv
  have hh1 := B.hbox
  have hh2 := B.ha
  have hh3 := B.hab
  have hh4 := B.hc
  have hh5 := B.hcd
  simpa only [modePhase_eq_slope_remainder] using
    both_cancellations_of_regimes B.ha B.hab (by linarith) B.hc B.hcd (by linarith)
      (slope v) (remainder v) (h v hv)

/-- A disjoint geometric exhaustion can now be supplied independently of
the mode-by-mode cancellation theorem for regular rectangles. -/
def geometricExhaustion : Prop :=
  ∀ t : ℝ, t < (126820385846:ℝ)/1000000000000 → ∃ s : Finset Rectangle,
    (s : Set Rectangle).Pairwise Rectangle.separated ∧ (∀ B ∈ s, B.regular) ∧
    t < ∑ B ∈ s, B.payment

theorem disproof_of_regular_cancellation (hg : geometricExhaustion)
    (h : ∀ B : Rectangle, B.regular → B.fullCancellation ∧ B.roughCancellation) :
    ¬ (type_of% @OMA.S_oeis_a081767.main) := by
  apply disproof_of_rectangle_exhaustion
  intro t ht
  obtain ⟨s, hs, hr, ht⟩ := hg t ht
  exact ⟨s, hs, fun B hB => (h B (hr B hB)).1, fun B hB => (h B (hr B hB)).2, ht⟩

theorem disproof_of_mode_regimes (hg : geometricExhaustion)
    (h : ∀ B : Rectangle, B.regular → ∀ v : (Fin B.D ⊕ Fin B.E) → ℤ, v ≠ 0 → modeRegimes B v) :
    ¬ (type_of% @OMA.S_oeis_a081767.main) :=
  disproof_of_regular_cancellation hg (fun B hB => cancellations_of_mode_regimes B (h B hB))

end
end A081767PairModeBridge
end

-- RegularSequences
section
open Filter Finset A081767PairSamples A081767PairModeBridge
open A081767Scale A081767RoughCharacters A081767PrimeBoxes
open A081767Alternatives A081767Nonresonance
open scoped Topology

namespace A081767Regular
noncomputable section

/-- Compactness supplies limiting exponents even when the occupied
dyadic interval is chosen adversarially for each X. Regularity of the
closed rectangle gives the strict inequalities needed for that limit. -/
theorem usable_subsequence (B : Rectangle) (hr : B.regular)
    (m : (Fin B.D ⊕ Fin B.E) → ℤ) (hm : m ≠ 0)
    (τ : ℝ) (hτ : 0<τ) (X q j : ℕ → ℕ) (hX : Tendsto X atTop atTop)
    (hq : ∀ n, q n ∈ band B.c B.d (X n))
    (hp : ∀ n, (pBlock B.a B.b (X n) (j n)).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ζ η : ℝ, 0<ζ ∧ 0<η ∧ ∀ᶠ n : ℕ in atTop,
      Usable (X (φ n)) (2^(j (φ n))) (q (φ n)) ζ η τ
        (∑ i ∈ rightSupport m, rightCoeff m i * (q (φ n):ℝ)⁻¹^i)
        (fun p => inversePart (leftSupport m) (leftCoeff m) (q (φ n)) p) := by
  let P n := (2:ℕ)^(j n)
  have hx : Tendsto (fun n => (X n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have pp : ∀ᶠ n in atTop, 0 < (P n:ℝ) := Eventually.of_forall fun n => by dsimp [P]; positivity
  have qp : ∀ᶠ n in atTop, 0 < (q n:ℝ) :=
    Eventually.of_forall fun n => Nat.cast_pos.mpr (mem_filter.mp (hq n)).2.pos
  obtain ⟨u,hu,v,hv,φ,hφ,hPu,hqv⟩ := A081767Compact.exponent_subsequence
    (fun n => (X n:ℝ)) (fun n => (P n:ℝ)) (fun n => (q n:ℝ)) hx pp qp (a := B.a)
    (b := B.b) (c := B.c) (d := B.d) (by
      filter_upwards [hX.eventually (eventually_gt_atTop 0)] with n hn
      have hp' := pBlock_log_bounds hn (hp n)
      have hq' := band_log_bounds hn (hq n)
      exact ⟨hp'.1,hp'.2,hq'.1.le,hq'.2⟩)
  obtain ⟨_,hv',hvu,hsum,hspec,jspec,lines⟩ := regular_modes hr hu hv
  refine ⟨φ,hφ,?_⟩
  apply A081767ModeCore.mode (X := X ∘ φ) (P := P ∘ φ) (q := q ∘ φ)
    (hx.comp hφ.tendsto_atTop) hPu hqv hv' hvu hsum hτ
    (leftSupport m) (rightSupport m) (leftCoeff m) (rightCoeff m) (support_nonempty hm)
  · intro s hs
    obtain ⟨hs',hne⟩ := mem_filter.mp hs
    refine ⟨(mem_Icc.mp hs').1,hne,?_⟩
    simpa only [Nat.cast_add,Nat.cast_one] using hspec s hs'
  · intro r hr'
    obtain ⟨hr'',hne⟩ := mem_filter.mp hr'
    refine ⟨(mem_Icc.mp hr'').1,hne,?_,(jspec r hr'').2⟩
    simpa only [Nat.cast_add,Nat.cast_one] using (jspec r hr'').1
  · exact fun s hs r h => lines s (mem_filter.mp hs).1 r (mem_filter.mp h).1

theorem all_mode_regimes (B : Rectangle) (hr : B.regular)
    (m : (Fin B.D ⊕ Fin B.E) → ℤ) (hm : m ≠ 0) : modeRegimes B m := by
  intro τ hτ X q j hX hq _ hp
  exact usable_subsequence B hr m hm τ hτ X q j hX hq hp

theorem disproof_of_geometry (hg : geometricExhaustion) :
    ¬ (type_of% @OMA.S_oeis_a081767.main) :=
  disproof_of_mode_regimes hg all_mode_regimes

end
end A081767Regular
end

-- StarSmooth
section
namespace A081767StarCertificate

private theorem ceil_ratio (n d : ℕ) (hd : 0 < d) :
    2*((n:ℝ)/d) ≤ (ceilDiv (2*scale*n) d:ℝ)/scale := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  apply (le_div_iff₀ hs).mpr
  calc
    2*((n:ℝ)/d)*scale = ((2*scale*n:ℕ):ℝ)/d := by push_cast; ring
    _ ≤ _ := le_cast_ceilDiv _ _ hd

/-- Every positive left mesh endpoint uses a lower estimate on the weight
for the absence of a larger prime factor in the residual cofactor. -/
theorem smooth_sound (i : ℕ) (hi : 0 < i) (hN : i < grid) :
    (smooth i:ℝ)/scale ≤ max 0 (1-max 0 (Real.log (((grid-i:ℕ):ℝ)/i))) := by
  let N := grid
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hG : 0 < N := by norm_num [N,grid]
  have hG' : (0:ℝ) < N := by exact_mod_cast hG
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  by_cases hi2 : 2*i ≥ grid
  · have hy : ((grid-i:ℕ):ℝ)/i ≤ 1 := (div_le_one hi').mpr (by exact_mod_cast (show grid-i ≤ i by omega))
    have hp : 0 ≤ ((grid-i:ℕ):ℝ)/i := by positivity
    rw [smooth, if_pos hi2, div_self hs.ne', max_eq_left (Real.log_nonpos hp hy)]
    norm_num
  by_cases hz0 : smooth i = 0
  · rw [hz0]; norm_num only [Nat.cast_zero, zero_div]; apply le_max_left
  have hi4 : ¬ 4*i ≤ grid := by
    intro h
    exact hz0 (by simp [smooth, if_neg hi2, if_pos h])
  let z := N-2*i
  let t : ℝ := (z:ℝ)/N
  have hzi : z < N := by dsimp [z,N]; omega
  have hzn : z^2 < N^2 := Nat.pow_lt_pow_left hzi (by decide)
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hG'.le
  have ht1 : t < 1 := (div_lt_one hG').mpr (by exact_mod_cast hzi)
  let u1 := ceilDiv (2*scale*z) N
  let u3 := ceilDiv (2*scale*z^3) (3*N^3)
  let u5 := ceilDiv (2*scale*z^5) (5*N^5)
  let u7 := ceilDiv (2*scale*z^7) (N^5*(N^2-z^2))
  have he : smooth i = scale - u1 - u3 - u5 - u7 := by
    simp only [smooth, if_neg hi2, if_neg hi4]; rfl
  have hsum : smooth i + u1 + u3 + u5 + u7 = scale := by omega
  have hv : (smooth i:ℝ)/scale + u1/scale + u3/scale + u5/scale + u7/scale = 1 := by
    have h : (smooth i:ℝ) + (u1:ℝ) + (u3:ℝ) + (u5:ℝ) + (u7:ℝ) = scale := by exact_mod_cast hsum
    field_simp; linarith
  have h₁ : 2*t ≤ (u1:ℝ)/scale := ceil_ratio _ _ hG
  have h₃ : 2*(t^3/3) ≤ (u3:ℝ)/scale := by
    refine (le_of_eq ?_).trans (ceil_ratio (z^3) (3*N^3) (by positivity))
    dsimp [t]; push_cast; ring
  have h₅ : 2*(t^5/5) ≤ (u5:ℝ)/scale := by
    refine (le_of_eq ?_).trans (ceil_ratio (z^5) (5*N^5) (by positivity))
    dsimp [t]; push_cast; ring
  have h₇ : 2*(t^7/(1-t^2)) ≤ (u7:ℝ)/scale := by
    have hpos : 0 < N^2-z^2 := by omega
    refine (le_of_eq ?_).trans (ceil_ratio (z^7) (N^5*(N^2-z^2)) (by positivity))
    dsimp [t]
    push_cast [Nat.cast_sub hzn.le]
    field_simp
  have heq : (1+t)/(1-t) = ((grid-i:ℕ):ℝ)/i := by
    apply (div_eq_div_iff (show 1-t ≠ 0 by linarith) hi'.ne').mpr
    dsimp [t,z,N]
    push_cast [Nat.cast_sub hN.le, Nat.cast_sub (show 2*i ≤ grid by omega)]
    field_simp [show (grid:ℝ) ≠ 0 by norm_num [grid]]; ring
  have hl := Real.log_div_le_sum_range_add ht ht1 3
  rw [heq] at hl
  norm_num [Finset.sum_range_succ] at hl
  have hlo : 0 ≤ Real.log (((grid-i:ℕ):ℝ)/i) := by
    apply Real.log_nonneg
    apply (one_le_div hi').mpr
    exact_mod_cast (show i ≤ grid-i by omega)
  rw [max_eq_right hlo]
  apply (le_max_right 0 _).trans' ?_
  linarith only [hv,h₁,h₃,h₅,h₇,hl]

end A081767StarCertificate
end

-- StarAtoms
section
open Finset Set MeasureTheory
open scoped BigOperators

namespace A081767StarGeometry
open A081767StarCertificate

/-! We write u for the smaller and v for the larger logarithmic prime-factor
coordinate. The change of variable is w=v/(1-u). Each certificate atom uses
a strip i/grid < w < (i+1)/grid and an interval 1/(k+1) < u < capNum/capDen.
All endpoint comparisons below are strict on the atoms. -/

structure Atom where
  capNum : ℕ
  capDen : ℕ
  bits : ℕ
  jump : ℕ
  deriving DecidableEq, Repr

def capN (i k : ℕ) := if k*i ≥ grid+i then 1 else i
def capD (i k : ℕ) := if k*i ≥ grid+i then k else grid+i
def commonJump (i k : ℕ) := ceilDiv (capD i k*grid) ((capD i k-capN i k)*i)
def firstJump (i k : ℕ) := (k+1)*grid/(k*i)+1
def partialEnd (i k : ℕ) := min ((11-k)+1) (commonJump i k)

def commonAtom (i k : ℕ) : Atom :=
  ⟨capN i k, capD i k, k-1+commonJump i k-2, commonJump i k⟩

def partialAtom (i k j : ℕ) : Atom :=
  ⟨j*i-grid, j*i, k-1+j-1-(if j = 11-k then 1 else 0), j⟩

def atoms (i k : ℕ) : List Atom :=
  if (k+1)*capN i k ≤ capD i k then [] else
    (if commonJump i k ≤ 11-k then [commonAtom i k] else []) ++
      (List.range (partialEnd i k-firstJump i k)).map
        (fun r => partialAtom i k (firstJump i k+r))

def natPay (k : ℕ) (t : Atom) := logLower ((k+1)*t.capNum) t.capDen / 2^t.bits

theorem sumFrom_list (f : ℕ → ℕ) (a n : ℕ) :
    sumFrom f a n = ((List.range n).map fun r => f (a+r)).sum := by
  induction n with
  | zero => simp [sumFrom]
  | succ n ih => rw [sumFrom,List.range_succ, List.map_append,List.sum_append,ih]; simp

theorem cell_as_atoms (i k : ℕ) :
    cell i k = ((atoms i k).map (natPay k)).sum := by
  unfold cell
  change (if (k+1)*capN i k ≤ capD i k then 0 else
    (if commonJump i k ≤ 11-k then natPay k (commonAtom i k) else 0) +
    sumFrom (fun j => natPay k (partialAtom i k j)) (firstJump i k)
      (partialEnd i k-firstJump i k)) = _
  unfold atoms
  by_cases hb : (k+1)*capN i k ≤ capD i k
  · simp [hb]
  · by_cases hc : commonJump i k ≤ 11-k <;>
      simp [hb,hc,sumFrom_list,List.map_map,Function.comp_def]

noncomputable def mass (a b : ℝ) : ℝ := ∫ x in Set.Ioo a b, x⁻¹

theorem mass_formula {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    mass a b = max 0 (Real.log (b/a)) := by
  by_cases hab : a < b
  · have hpos := ha.trans hab
    have hlog : 0 ≤ Real.log (b/a) :=
      Real.log_nonneg ((one_le_div ha).mpr hab.le)
    rw [mass, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab.le,
      integral_inv_of_pos ha hpos, max_eq_right hlog]
  · have hlog := Real.log_nonpos (div_nonneg hb ha.le) ((div_le_one ha).mpr (le_of_not_gt hab))
    simp [mass, Set.Ioo_eq_empty_of_le (le_of_not_gt hab),max_eq_left hlog]

noncomputable def weight (t : Atom) : ℝ := ((2:ℝ)^t.bits)⁻¹
noncomputable def lower (k : ℕ) : ℝ := 1/(k+1:ℕ)
noncomputable def upper (t : Atom) : ℝ := (t.capNum:ℝ)/t.capDen
noncomputable def atomPayment (k : ℕ) (t : Atom) :
    ℝ → ℝ := (Set.Ioo (lower k) (upper t)).indicator (fun u => weight t * u⁻¹)

private theorem lower_pos (k : ℕ) : 0 < lower k := by
  dsimp [lower]; positivity

private theorem upper_nonneg (t : Atom) : 0 ≤ upper t := by
  dsimp [upper]; positivity

theorem atom_integrable (k : ℕ) (t : Atom) : Integrable (atomPayment k t) := by
  rw [atomPayment,integrable_indicator_iff measurableSet_Ioo]
  by_cases h : lower k < upper t
  · apply MeasureTheory.Integrable.const_mul _ (weight t)
    apply IntegrableOn.mono_set _ Set.Ioo_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    exact (continuousAt_inv₀ (ne_of_gt ((lower_pos k).trans_le hx.1))).continuousWithinAt
  · simp [Set.Ioo_eq_empty_of_le (le_of_not_gt h)]

theorem atom_integral (k : ℕ) (t : Atom) :
    (∫ u, atomPayment k t u) = weight t * mass (lower k) (upper t) := by
  rw [atomPayment, integral_indicator measurableSet_Ioo, integral_const_mul, mass]

private theorem cast_div_le (a d : ℕ) : ((a/d:ℕ):ℝ) ≤ (a:ℝ)/d := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact Nat.floor_le (by positivity)

theorem natPay_sound (k : ℕ) (t : Atom) (ht : 0 < t.capDen) :
    (natPay k t:ℝ)/scale ≤ ∫ u, atomPayment k t u := by
  rw [atom_integral, mass_formula (lower_pos k) (upper_nonneg t)]
  let m := (k+1)*t.capNum
  have hscale : 0 < (scale:ℝ) := by norm_num [scale]
  have hw : 0 ≤ weight t := by dsimp [weight]; positivity
  have hr : upper t / lower k = (m:ℝ)/t.capDen := by
    dsimp [upper,lower,m]; push_cast; field_simp
  rw [hr]
  by_cases h : t.capDen ≤ m
  · have hh := logLower_sound m t.capDen ht h
    have hfloor := cast_div_le (logLower m t.capDen) (2^t.bits)
    push_cast at hfloor
    change ((logLower m t.capDen / 2^t.bits : ℕ):ℝ)/scale ≤ _
    calc
      _ ≤ ((logLower m t.capDen:ℝ)/(2:ℝ)^t.bits)/scale :=
        div_le_div_of_nonneg_right hfloor hscale.le
      _ = weight t * ((logLower m t.capDen:ℝ)/scale) := by dsimp [weight]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans (le_max_right _ _)) hw
  · have hzero : natPay k t = 0 := by
      change logLower m t.capDen / _ = 0
      simp [logLower, le_of_not_ge h]
    rw [hzero]; push_cast
    simpa only [zero_div] using mul_nonneg hw (le_max_left _ _)

end A081767StarGeometry
end

-- StarAtomSums
section
open MeasureTheory Set

namespace A081767StarGeometry
open A081767StarCertificate

noncomputable def geomSum (k : ℕ) (ts : List Atom) (u : ℝ) : ℝ :=
  (ts.map (fun t => atomPayment k t u)).sum

theorem geomSum_integrable (k : ℕ) (ts : List Atom) : Integrable (geomSum k ts) := by
  induction ts with
  | nil => exact integrable_zero ℝ ℝ volume
  | cons t ts ih =>
    change Integrable (fun u => atomPayment k t u + geomSum k ts u)
    exact (atom_integrable k t).add ih

theorem sumPay_le_integral (k : ℕ) (ts : List Atom) (hd : ∀ t ∈ ts, 0 < t.capDen) :
    (((ts.map (natPay k)).sum : ℕ) : ℝ)/scale ≤ ∫ u, geomSum k ts u := by
  induction ts with
  | nil => simp [geomSum]
  | cons t ts ih =>
    change ((natPay k t + (ts.map (natPay k)).sum : ℕ):ℝ)/scale ≤
      ∫ u, atomPayment k t u + geomSum k ts u
    rw [Nat.cast_add,add_div,integral_add (atom_integrable k t) (geomSum_integrable k ts)]
    exact add_le_add (natPay_sound k t (hd t (by simp))) (ih (fun t ht => hd t (by simp [ht])))

theorem atom_den_pos {i k : ℕ} (hk : 0 < k) {t : Atom} (ht : t ∈ atoms i k) :
    0 < t.capDen := by
  by_cases hi : i = 0
  · simp [atoms,capN,capD,hi,grid] at ht
  have hi' : 0 < i := Nat.pos_of_ne_zero hi
  unfold atoms at ht
  split at ht
  · simp at ht
  rw [List.mem_append] at ht
  rcases ht with hv | hv
  · split at hv
    · simp only [List.mem_singleton] at hv
      subst t
      dsimp [commonAtom,capD]
      split <;> omega
    · simp at hv
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    dsimp [partialAtom,firstJump]
    exact Nat.mul_pos (Nat.add_pos_left (Nat.succ_pos _) _) hi'

theorem cell_le_integral (i k : ℕ) (hk : 0 < k) :
    (cell i k:ℝ)/scale ≤ ∫ u, geomSum k (atoms i k) u := by
  rw [cell_as_atoms]
  exact sumPay_le_integral _ _ (fun _ ht => atom_den_pos hk ht)

end A081767StarGeometry
end

-- StarCheckDefs
section
namespace A081767StarGeometry
open A081767StarCertificate

def validAtom (i k : ℕ) (t : Atom) : Bool := decide (
    0 < t.capDen ∧ t.capNum ≤ t.capDen ∧ k*t.capNum ≤ t.capDen ∧
    (grid+i)*t.capNum ≤ i*t.capDen ∧
    grid*t.capDen ≤ t.jump*i*(t.capDen-t.capNum) ∧
    2 ≤ t.jump ∧ t.jump ≤ 11-k ∧ t.bits ≤ 8)

def units (t : Atom) := 2^(8-t.bits)
def capacity (k l : ℕ) := if k+l ≤ 10 then 2^(10-k-l) else 0
def payUnits (l : ℕ) (t : Atom) := if l < t.jump then units t else 0

def rowOK (i : ℕ) : Bool :=
  (List.range 8).all (fun z =>
    let k := z+2
    (atoms i k).all (validAtom i k) &&
      (List.range 9).all (fun r =>
        decide (((atoms i k).map (payUnits (r+1))).sum ≤ capacity k (r+1))))

def blockOK (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => blockOK start n && rowOK (start+n)

theorem blockOK_add (a b c : ℕ) : blockOK a (b+c) = (blockOK a b && blockOK (a+b) c) := by
  induction c with
  | zero => simp [blockOK]
  | succ c ih =>
    rw [Nat.add_succ,blockOK,ih,blockOK,Bool.and_assoc,Nat.add_assoc]

theorem getRow {a n i : ℕ} (h : blockOK a n = true) (hl : a ≤ i) (hr : i < a+n) :
    rowOK i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blockOK,Bool.and_eq_true] at h
    by_cases hlast : i = a+n
    · exact hlast ▸ h.2
    · exact ih h.1 (by omega)

theorem atom_and_colors {i k : ℕ} (h : rowOK i = true) (hk : 2 ≤ k) (hK : k ≤ 9) :
    (∀ t ∈ atoms i k, validAtom i k t = true) ∧
    ∀ l, 1 ≤ l → l ≤ 9 → ((atoms i k).map (payUnits l)).sum ≤ capacity k l := by
  have hki : k-2 ∈ List.range 8 := by simp; omega
  have hh := (List.all_eq_true.mp h) (k-2) hki
  dsimp at hh
  rw [show k-2+2=k by omega, Bool.and_eq_true] at hh
  refine ⟨List.all_eq_true.mp hh.1, ?_⟩
  intro l h0 h9
  have hr : l-1 ∈ List.range 9 := by simp; omega
  have hs := List.all_eq_true.mp hh.2 (l-1) hr
  simpa [show l-1+1=l by omega] using hs

end A081767StarGeometry
end

-- StarBands
section
open Set MeasureTheory

namespace A081767StarGeometry
open A081767StarCertificate

noncomputable def band (x : ℝ) : ℕ := ⌊1/x⌋₊
noncomputable def stripLo (i : ℕ) : ℝ := (i:ℝ)/grid
noncomputable def stripHi (i : ℕ) : ℝ := ((i:ℝ)+1)/grid

/-- A paying atom has the claimed smaller-prime digit count. Its larger-prime
digit count is strictly below its jump, even at reciprocal breakpoints. -/
theorem atom_location {i k : ℕ} {t : Atom} (ht : validAtom i k t = true)
    (hk : 2 ≤ k) (hi : i < grid) {u w : ℝ}
    (hu : u ∈ Ioo (lower k) (upper t)) (hw : w ∈ Ioo (stripLo i) (stripHi i)) :
    0 < u ∧ u < (1-u)*w ∧ u+(1-u)*w < 1 ∧ band u = k ∧
    1 ≤ band ((1-u)*w) ∧ band ((1-u)*w) < t.jump := by
  obtain ⟨hd, hn, hK, hI, hJ, hj, _, _⟩ := of_decide_eq_true ht
  have hD : 0 < (t.capDen:ℝ) := by exact_mod_cast hd
  have hG : 0 < (grid:ℝ) := by norm_num [grid]
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hi' : 0 ≤ (i:ℝ) := by positivity
  have hj' : 0 < (t.jump:ℝ) := by exact_mod_cast (show 0 < t.jump by omega)
  have hh : (grid:ℝ)+(i:ℝ) > 0 := by positivity
  have hdif : 0 ≤ (t.capDen:ℝ) - t.capNum := by exact_mod_cast (Int.sub_nonneg_of_le (by exact_mod_cast hn : (t.capNum:ℤ) ≤ t.capDen))
  have hup : upper t ≤ 1/(k:ℝ) := by
    apply (div_le_div_iff₀ hD hk').mpr
    simpa [mul_comm] using (show (k:ℝ)*t.capNum ≤ t.capDen by exact_mod_cast hK)
  have horder : upper t ≤ (i:ℝ)/(grid+i) := by
    apply (div_le_div_iff₀ hD hh).mpr
    simpa only [mul_comm (t.capNum:ℝ)] using (show (grid+i:ℝ)*t.capNum ≤ (i:ℝ)*t.capDen by exact_mod_cast hI)
  have hjump : 1/(t.jump:ℝ) ≤ (1-upper t)*stripLo i := by
    have hc : (grid:ℝ)*t.capDen ≤ (t.jump:ℝ)*i*((t.capDen:ℝ)-t.capNum) := by
      exact_mod_cast (show grid*t.capDen ≤ t.jump*i*(t.capDen-t.capNum) from hJ)
    dsimp [upper,stripLo]
    field_simp
    linarith only [hc]
  have hu0 : 0 < u := lt_trans (by unfold lower; positivity) hu.1
  have huK : u < 1/(k:ℝ) := hu.2.trans_le hup
  have hu1 : u < 1 := lt_of_lt_of_le huK ((div_le_one hk').mpr (by exact_mod_cast (show 1 ≤ k by omega)))
  have hw0 : 0 < w := lt_of_le_of_lt (by dsimp [stripLo]; positivity) hw.1
  have hw1 : w < 1 := lt_of_lt_of_le hw.2 (by
    apply (div_le_one hG).mpr
    exact_mod_cast (show i+1 ≤ grid by omega))
  have hbefore : u < (1-u)*stripLo i := by
    have hx := (lt_div_iff₀ hh).mp (hu.2.trans_le horder)
    dsimp [stripLo]
    field_simp
    linarith only [hx]
  have hraise := mul_lt_mul_of_pos_left hw.1 (sub_pos.mpr hu1)
  have hvu := hbefore.trans hraise
  have hv0 := hu0.trans hvu
  have htop : u+(1-u)*w < 1 := by nlinarith [mul_lt_mul_of_pos_left hw1 (sub_pos.mpr hu1)]
  have hvband : 1/(t.jump:ℝ) < (1-u)*w := by
    apply lt_of_le_of_lt hjump
    exact (mul_le_mul_of_nonneg_right (by linarith only [hu.2]) (by dsimp [stripLo]; positivity)).trans_lt hraise
  refine ⟨hu0,hvu,htop,?_,?_,?_⟩
  · apply (Nat.floor_eq_iff (by positivity : 0 ≤ 1/u)).mpr
    constructor
    · apply (le_div_iff₀ hu0).mpr
      have hx := (lt_div_iff₀ hk').mp huK
      linarith only [hx]
    · apply (div_lt_iff₀ hu0).mpr
      have hx : 1 / ((k:ℝ)+1) < u := by simpa [lower] using hu.1
      have hh' := (div_lt_iff₀ (show 0 < (k:ℝ)+1 by positivity)).mp hx
      linarith only [hh']
  · apply Nat.le_floor
    rw [Nat.cast_one]
    exact (one_le_div hv0).mpr (by linarith only [htop,hu0])
  · apply (Nat.floor_lt (by positivity : 0 ≤ 1/((1-u)*w))).mpr
    apply (div_lt_iff₀ hv0).mpr
    have hx := (div_lt_iff₀ hj').mp hvband
    linarith only [hx]

end A081767StarGeometry
end

-- StarColor
section
open MeasureTheory Set Finset
open scoped BigOperators

namespace A081767StarGeometry
open A081767StarCertificate

noncomputable def digitWeight (k : ℕ) : ℝ := ((2:ℝ)^(k-1))⁻¹

/-- The smaller-coordinate inverse-density weight with at most eight total
digits. The larger-coordinate Jacobian v⁻¹ is handled by the strip measure. -/
noncomputable def core (u v : ℝ) : ℝ := if 0 < u ∧ u < v ∧ u+v < 1 ∧
    band u + band v ≤ 10 then digitWeight (band u) * digitWeight (band v) * u⁻¹ else 0

theorem core_nonneg (u v : ℝ) : 0 ≤ core u v := by
  unfold core; split
  · rename_i h
    exact mul_nonneg (by dsimp [digitWeight]; positivity) (inv_nonneg.mpr h.1.le)
  · rfl

private theorem weight_eq_units (t : Atom) (hb : t.bits ≤ 8) :
    weight t = (units t : ℝ)/256 := by
  dsimp [weight, units]
  push_cast
  field_simp
  rw [← pow_add,show t.bits+(8-t.bits)=8 by omega]
  norm_num

private theorem capacity_eq_weight (k l : ℕ) (hk : 2 ≤ k) (hl : 1 ≤ l) (hkl : k+l ≤ 10) :
    (capacity k l:ℝ)/256 = digitWeight k * digitWeight l := by
  dsimp [capacity,digitWeight]; rw [if_pos hkl]
  push_cast
  field_simp
  ring_nf
  rw [← pow_add,← pow_add,show (10-k-l)+(k-1)+(l-1)=8 by omega]
  norm_num

private theorem sum_units_dom {i k : ℕ} {u w : ℝ} (hi : i < grid) (hk : 2 ≤ k)
    (hw : w ∈ Ioo (stripLo i) (stripHi i)) (hu : 0 < u) (ts : List Atom)
    (hval : ∀ t ∈ ts, validAtom i k t = true) :
    geomSum k ts u ≤ (((ts.map (payUnits (band ((1-u)*w)))).sum:ℕ):ℝ)/256 * u⁻¹ := by
  induction ts with
  | nil => simp [geomSum]
  | cons t ts ih =>
    have h' := hval t (by simp)
    have hInd := ih (fun t ht => hval t (by simp [ht]))
    change atomPayment k t u + geomSum k ts u ≤
      ((payUnits (band ((1-u)*w)) t + (ts.map (payUnits (band ((1-u)*w)))).sum : ℕ):ℝ)/256 * u⁻¹
    rw [Nat.cast_add,add_div,add_mul]
    apply add_le_add _ hInd
    by_cases ht : u ∈ Ioo (lower k) (upper t)
    · have hh := atom_location h' hk hi ht hw
      have hbits := (of_decide_eq_true h').2.2.2.2.2.2.2
      rw [atomPayment,indicator_of_mem ht,payUnits,if_pos hh.2.2.2.2.2,weight_eq_units t hbits]
    · rw [atomPayment,indicator_of_notMem ht]
      positivity

theorem geomSum_eq_zero_of_no_support (k : ℕ) (ts : List Atom) (u : ℝ)
    (h : ∀ t ∈ ts, u ∉ Ioo (lower k) (upper t)) : geomSum k ts u = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change atomPayment k t u + geomSum k ts u = 0
    rw [atomPayment,indicator_of_notMem (h _ (by simp)),ih (fun t ht => h _ (by simp [ht])),add_zero]

theorem geomSum_dom {i k : ℕ} {u w : ℝ} (hrow : rowOK i = true)
    (hi : i < grid) (hk : 2 ≤ k) (hK : k ≤ 9)
    (hw : w ∈ Ioo (stripLo i) (stripHi i)) :
    geomSum k (atoms i k) u ≤ if band u = k then core u ((1-u)*w) else 0 := by
  obtain ⟨hat,hcol⟩ := atom_and_colors hrow hk hK
  by_cases hs : ∃ t ∈ atoms i k, u ∈ Ioo (lower k) (upper t)
  · obtain ⟨t,ht,hut⟩ := hs
    obtain ⟨hu0,hord,htop,hband,hl,hj⟩ := atom_location (hat t ht) hk hi hut hw
    have hJ := (of_decide_eq_true (hat t ht)).2.2.2.2.2.2.1
    have hl' : band ((1-u)*w) ≤ 9 := by omega
    have hkl : k+band ((1-u)*w) ≤ 10 := by omega
    rw [if_pos hband,core,if_pos ⟨hu0,hord,htop,hband ▸ hkl⟩,hband,← capacity_eq_weight k _ hk hl hkl]
    refine (sum_units_dom hi hk hw hu0 _ hat).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by exact_mod_cast hcol _ hl hl') (by norm_num)) (inv_nonneg.mpr hu0.le)
  · push Not at hs
    rw [geomSum_eq_zero_of_no_support _ _ _ hs]
    split <;> first | exact core_nonneg _ _ | rfl

theorem allCells_dom {i : ℕ} {u w : ℝ} (hrow : rowOK i = true) (hi : i < grid)
    (hw : w ∈ Ioo (stripLo i) (stripHi i)) :
    ∑ z ∈ range 8, geomSum (z+2) (atoms i (z+2)) u ≤ core u ((1-u)*w) := by
  classical
  calc
    _ ≤ ∑ z ∈ range 8, (if band u = z+2 then core u ((1-u)*w) else 0) := by
      apply sum_le_sum; intro z hz
      exact geomSum_dom hrow hi (by omega) (by have := Finset.mem_range.mp hz; omega) hw
    _ ≤ core u ((1-u)*w) := by
      by_cases hz : 2 ≤ band u
      · have he (z : ℕ) : band u = z+2 ↔ z = band u-2 := by omega
        simp_rw [he]
        simp only [sum_ite_eq', Finset.mem_range]
        split <;> first | exact le_rfl | exact core_nonneg _ _
      · have he (z : ℕ) : band u ≠ z+2 := by omega
        simp [he,core_nonneg]

end A081767StarGeometry
end

-- StarRows
section
open MeasureTheory Set Finset
open scoped BigOperators

namespace A081767StarGeometry
open A081767StarCertificate

noncomputable def inner (i : ℕ) (u : ℝ) : ℝ :=
  ∑ z ∈ range 8, geomSum (z+2) (atoms i (z+2)) u

noncomputable def height (i : ℕ) : ℝ := (smooth i:ℝ)/scale

noncomputable def stripMass (i : ℕ) : ℝ := mass (stripLo i) (stripHi i)

theorem inner_integrable (i : ℕ) : Integrable (inner i) :=
  integrable_finsetSum _ (fun _ _ => geomSum_integrable _ _)

theorem inner_lower (i : ℕ) : (sumFrom (cell i) 2 8:ℝ)/scale ≤ ∫ u, inner i u := by
  have hs (n : ℕ) : sumFrom (cell i) 2 n = ∑ r ∈ range n, cell i (r+2) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumFrom,Finset.sum_range_succ,ih,Nat.add_comm 2 n]
  rw [hs]
  push_cast
  rw [Finset.sum_div]
  unfold inner
  rw [integral_finsetSum _ (fun z _ => geomSum_integrable _ _)]
  exact sum_le_sum (fun z _ => cell_le_integral _ _ (by omega))

theorem stripMass_lower (i : ℕ) (hi : 0 < i) :
    2/(2*(i:ℝ)+1) ≤ stripMass i := by
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hg : 0 < (grid:ℝ) := by norm_num [grid]
  have hS : 0 < stripLo i := div_pos hi' hg
  have ht : 0 ≤ stripHi i := by dsimp [stripHi]; positivity
  rw [stripMass,mass_formula hS ht]
  apply (le_max_right _ _).trans' ?_
  have hz : 0 ≤ 1/(2*(i:ℝ)+1) := by positivity
  have hz' : 1/(2*(i:ℝ)+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hh := Real.sum_range_le_log_div hz hz' 1
  norm_num [Finset.sum_range_succ] at hh
  have he : (1+1/(2*(i:ℝ)+1))/(1-1/(2*(i:ℝ)+1)) = stripHi i / stripLo i := by
    dsimp [stripHi,stripLo]
    field_simp
    ring
  simp only [one_div] at he
  rw [he] at hh
  rw [div_eq_mul_inv]
  linarith only [hh]

theorem height_nonneg (i : ℕ) : 0 ≤ height i := by unfold height; positivity

theorem stripMass_nonneg (i : ℕ) : 0 ≤ stripMass i := by
  unfold stripMass mass
  apply setIntegral_nonneg measurableSet_Ioo
  intro x hx
  apply inv_nonneg.mpr
  exact (by dsimp [stripLo]; positivity : 0 ≤ stripLo i).trans hx.1.le

theorem row_lower (i : ℕ) :
    (row i:ℝ)/scale ≤ height i * stripMass i * ∫ u, inner i u := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hu := inner_lower i
  have hU : 0 ≤ ∫ u, inner i u := (by positivity : 0 ≤ (sumFrom (cell i) 2 8:ℝ)/scale).trans hu
  by_cases h0 : smooth i = 0
  · simp [row,h0,height]
  have hi : 0 < i := by
    by_contra! h
    have he : i=0 := by omega
    simp [he,smooth,grid] at h0
  have hr : (((2*smooth i*sumFrom (cell i) 2 8)/((2*i+1)*scale):ℕ):ℝ) ≤
      ((2*smooth i*sumFrom (cell i) 2 8:ℕ):ℝ)/(((2*i+1)*scale:ℕ):ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.floor_le (by positivity)
  push_cast at hr
  rw [row,if_neg h0]
  calc
    _ ≤ (2*(smooth i:ℝ)*(sumFrom (cell i) 2 8:ℝ) / ((2*(i:ℝ)+1)*scale))/scale :=
      div_le_div_of_nonneg_right hr hs.le
    _ = height i * (2/(2*(i:ℝ)+1)) * ((sumFrom (cell i) 2 8:ℝ)/scale) := by
      unfold height; field_simp
    _ ≤ height i * stripMass i * ((sumFrom (cell i) 2 8:ℝ)/scale) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (stripMass_lower i hi) (height_nonneg i)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (mul_nonneg (height_nonneg i) (stripMass_nonneg i))

theorem pair_lower_integral_sum : (pairLower:ℝ)/scale ≤
    ∑ i ∈ range grid, height i * stripMass i * ∫ u, inner i u := by
  have hs (n : ℕ) : sumFrom row 0 n = ∑ r ∈ range n, row r := by
    induction n with
    | zero => rfl
    | succ n ih => simp [sumFrom,Finset.sum_range_succ,ih]
  rw [pairLower,hs]; push_cast
  rw [Finset.sum_div]
  exact sum_le_sum (fun i _ => row_lower i)

end A081767StarGeometry
end

-- StarGrid
section
namespace A081767StarGeometry
open A081767StarCertificate
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in

private theorem part0 : blockOK 0 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part1 : blockOK 8 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part2 : blockOK 16 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part3 : blockOK 24 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part4 : blockOK 32 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part5 : blockOK 40 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part6 : blockOK 48 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part7 : blockOK 56 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part8 : blockOK 64 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part9 : blockOK 72 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part10 : blockOK 80 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part11 : blockOK 88 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part12 : blockOK 96 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part13 : blockOK 104 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part14 : blockOK 112 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part15 : blockOK 120 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part16 : blockOK 128 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part17 : blockOK 136 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part18 : blockOK 144 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part19 : blockOK 152 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part20 : blockOK 160 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part21 : blockOK 168 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part22 : blockOK 176 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part23 : blockOK 184 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part24 : blockOK 192 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part25 : blockOK 200 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part26 : blockOK 208 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part27 : blockOK 216 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part28 : blockOK 224 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part29 : blockOK 232 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part30 : blockOK 240 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part31 : blockOK 248 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part32 : blockOK 256 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part33 : blockOK 264 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part34 : blockOK 272 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part35 : blockOK 280 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part36 : blockOK 288 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part37 : blockOK 296 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part38 : blockOK 304 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part39 : blockOK 312 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part40 : blockOK 320 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part41 : blockOK 328 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part42 : blockOK 336 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part43 : blockOK 344 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part44 : blockOK 352 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part45 : blockOK 360 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part46 : blockOK 368 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part47 : blockOK 376 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part48 : blockOK 384 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part49 : blockOK 392 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part50 : blockOK 400 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part51 : blockOK 408 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part52 : blockOK 416 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part53 : blockOK 424 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part54 : blockOK 432 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part55 : blockOK 440 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part56 : blockOK 448 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part57 : blockOK 456 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part58 : blockOK 464 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part59 : blockOK 472 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part60 : blockOK 480 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part61 : blockOK 488 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part62 : blockOK 496 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part63 : blockOK 504 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part64 : blockOK 512 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part65 : blockOK 520 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part66 : blockOK 528 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part67 : blockOK 536 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part68 : blockOK 544 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part69 : blockOK 552 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part70 : blockOK 560 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part71 : blockOK 568 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part72 : blockOK 576 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part73 : blockOK 584 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part74 : blockOK 592 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part75 : blockOK 600 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part76 : blockOK 608 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part77 : blockOK 616 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part78 : blockOK 624 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part79 : blockOK 632 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part80 : blockOK 640 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part81 : blockOK 648 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part82 : blockOK 656 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part83 : blockOK 664 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part84 : blockOK 672 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part85 : blockOK 680 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part86 : blockOK 688 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part87 : blockOK 696 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part88 : blockOK 704 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part89 : blockOK 712 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part90 : blockOK 720 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part91 : blockOK 728 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part92 : blockOK 736 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part93 : blockOK 744 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part94 : blockOK 752 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part95 : blockOK 760 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part96 : blockOK 768 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part97 : blockOK 776 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part98 : blockOK 784 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part99 : blockOK 792 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part100 : blockOK 800 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part101 : blockOK 808 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part102 : blockOK 816 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part103 : blockOK 824 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part104 : blockOK 832 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part105 : blockOK 840 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part106 : blockOK 848 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part107 : blockOK 856 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part108 : blockOK 864 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part109 : blockOK 872 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part110 : blockOK 880 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part111 : blockOK 888 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part112 : blockOK 896 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part113 : blockOK 904 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part114 : blockOK 912 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part115 : blockOK 920 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part116 : blockOK 928 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part117 : blockOK 936 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part118 : blockOK 944 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part119 : blockOK 952 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part120 : blockOK 960 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part121 : blockOK 968 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part122 : blockOK 976 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part123 : blockOK 984 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part124 : blockOK 992 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part125 : blockOK 1000 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part126 : blockOK 1008 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part127 : blockOK 1016 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part128 : blockOK 1024 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part129 : blockOK 1032 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part130 : blockOK 1040 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part131 : blockOK 1048 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part132 : blockOK 1056 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part133 : blockOK 1064 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part134 : blockOK 1072 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part135 : blockOK 1080 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part136 : blockOK 1088 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part137 : blockOK 1096 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part138 : blockOK 1104 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part139 : blockOK 1112 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part140 : blockOK 1120 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part141 : blockOK 1128 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part142 : blockOK 1136 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part143 : blockOK 1144 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part144 : blockOK 1152 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part145 : blockOK 1160 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part146 : blockOK 1168 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part147 : blockOK 1176 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part148 : blockOK 1184 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part149 : blockOK 1192 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part150 : blockOK 1200 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part151 : blockOK 1208 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part152 : blockOK 1216 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part153 : blockOK 1224 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part154 : blockOK 1232 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part155 : blockOK 1240 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part156 : blockOK 1248 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part157 : blockOK 1256 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part158 : blockOK 1264 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem part159 : blockOK 1272 8 = true := by rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto0 : blockOK 0 0 = true := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto1 : blockOK 0 8 = true :=
  (blockOK_add 0 0 8).trans (congrArg₂ Bool.and upto0 part0)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto2 : blockOK 0 16 = true :=
  (blockOK_add 0 8 8).trans (congrArg₂ Bool.and upto1 part1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto3 : blockOK 0 24 = true :=
  (blockOK_add 0 16 8).trans (congrArg₂ Bool.and upto2 part2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto4 : blockOK 0 32 = true :=
  (blockOK_add 0 24 8).trans (congrArg₂ Bool.and upto3 part3)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto5 : blockOK 0 40 = true :=
  (blockOK_add 0 32 8).trans (congrArg₂ Bool.and upto4 part4)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto6 : blockOK 0 48 = true :=
  (blockOK_add 0 40 8).trans (congrArg₂ Bool.and upto5 part5)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto7 : blockOK 0 56 = true :=
  (blockOK_add 0 48 8).trans (congrArg₂ Bool.and upto6 part6)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto8 : blockOK 0 64 = true :=
  (blockOK_add 0 56 8).trans (congrArg₂ Bool.and upto7 part7)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto9 : blockOK 0 72 = true :=
  (blockOK_add 0 64 8).trans (congrArg₂ Bool.and upto8 part8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto10 : blockOK 0 80 = true :=
  (blockOK_add 0 72 8).trans (congrArg₂ Bool.and upto9 part9)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto11 : blockOK 0 88 = true :=
  (blockOK_add 0 80 8).trans (congrArg₂ Bool.and upto10 part10)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto12 : blockOK 0 96 = true :=
  (blockOK_add 0 88 8).trans (congrArg₂ Bool.and upto11 part11)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto13 : blockOK 0 104 = true :=
  (blockOK_add 0 96 8).trans (congrArg₂ Bool.and upto12 part12)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto14 : blockOK 0 112 = true :=
  (blockOK_add 0 104 8).trans (congrArg₂ Bool.and upto13 part13)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto15 : blockOK 0 120 = true :=
  (blockOK_add 0 112 8).trans (congrArg₂ Bool.and upto14 part14)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto16 : blockOK 0 128 = true :=
  (blockOK_add 0 120 8).trans (congrArg₂ Bool.and upto15 part15)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto17 : blockOK 0 136 = true :=
  (blockOK_add 0 128 8).trans (congrArg₂ Bool.and upto16 part16)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto18 : blockOK 0 144 = true :=
  (blockOK_add 0 136 8).trans (congrArg₂ Bool.and upto17 part17)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto19 : blockOK 0 152 = true :=
  (blockOK_add 0 144 8).trans (congrArg₂ Bool.and upto18 part18)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto20 : blockOK 0 160 = true :=
  (blockOK_add 0 152 8).trans (congrArg₂ Bool.and upto19 part19)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto21 : blockOK 0 168 = true :=
  (blockOK_add 0 160 8).trans (congrArg₂ Bool.and upto20 part20)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto22 : blockOK 0 176 = true :=
  (blockOK_add 0 168 8).trans (congrArg₂ Bool.and upto21 part21)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto23 : blockOK 0 184 = true :=
  (blockOK_add 0 176 8).trans (congrArg₂ Bool.and upto22 part22)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto24 : blockOK 0 192 = true :=
  (blockOK_add 0 184 8).trans (congrArg₂ Bool.and upto23 part23)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto25 : blockOK 0 200 = true :=
  (blockOK_add 0 192 8).trans (congrArg₂ Bool.and upto24 part24)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto26 : blockOK 0 208 = true :=
  (blockOK_add 0 200 8).trans (congrArg₂ Bool.and upto25 part25)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto27 : blockOK 0 216 = true :=
  (blockOK_add 0 208 8).trans (congrArg₂ Bool.and upto26 part26)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto28 : blockOK 0 224 = true :=
  (blockOK_add 0 216 8).trans (congrArg₂ Bool.and upto27 part27)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto29 : blockOK 0 232 = true :=
  (blockOK_add 0 224 8).trans (congrArg₂ Bool.and upto28 part28)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto30 : blockOK 0 240 = true :=
  (blockOK_add 0 232 8).trans (congrArg₂ Bool.and upto29 part29)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto31 : blockOK 0 248 = true :=
  (blockOK_add 0 240 8).trans (congrArg₂ Bool.and upto30 part30)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto32 : blockOK 0 256 = true :=
  (blockOK_add 0 248 8).trans (congrArg₂ Bool.and upto31 part31)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto33 : blockOK 0 264 = true :=
  (blockOK_add 0 256 8).trans (congrArg₂ Bool.and upto32 part32)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto34 : blockOK 0 272 = true :=
  (blockOK_add 0 264 8).trans (congrArg₂ Bool.and upto33 part33)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto35 : blockOK 0 280 = true :=
  (blockOK_add 0 272 8).trans (congrArg₂ Bool.and upto34 part34)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto36 : blockOK 0 288 = true :=
  (blockOK_add 0 280 8).trans (congrArg₂ Bool.and upto35 part35)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto37 : blockOK 0 296 = true :=
  (blockOK_add 0 288 8).trans (congrArg₂ Bool.and upto36 part36)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto38 : blockOK 0 304 = true :=
  (blockOK_add 0 296 8).trans (congrArg₂ Bool.and upto37 part37)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto39 : blockOK 0 312 = true :=
  (blockOK_add 0 304 8).trans (congrArg₂ Bool.and upto38 part38)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto40 : blockOK 0 320 = true :=
  (blockOK_add 0 312 8).trans (congrArg₂ Bool.and upto39 part39)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto41 : blockOK 0 328 = true :=
  (blockOK_add 0 320 8).trans (congrArg₂ Bool.and upto40 part40)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto42 : blockOK 0 336 = true :=
  (blockOK_add 0 328 8).trans (congrArg₂ Bool.and upto41 part41)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto43 : blockOK 0 344 = true :=
  (blockOK_add 0 336 8).trans (congrArg₂ Bool.and upto42 part42)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto44 : blockOK 0 352 = true :=
  (blockOK_add 0 344 8).trans (congrArg₂ Bool.and upto43 part43)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto45 : blockOK 0 360 = true :=
  (blockOK_add 0 352 8).trans (congrArg₂ Bool.and upto44 part44)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto46 : blockOK 0 368 = true :=
  (blockOK_add 0 360 8).trans (congrArg₂ Bool.and upto45 part45)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto47 : blockOK 0 376 = true :=
  (blockOK_add 0 368 8).trans (congrArg₂ Bool.and upto46 part46)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto48 : blockOK 0 384 = true :=
  (blockOK_add 0 376 8).trans (congrArg₂ Bool.and upto47 part47)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto49 : blockOK 0 392 = true :=
  (blockOK_add 0 384 8).trans (congrArg₂ Bool.and upto48 part48)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto50 : blockOK 0 400 = true :=
  (blockOK_add 0 392 8).trans (congrArg₂ Bool.and upto49 part49)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto51 : blockOK 0 408 = true :=
  (blockOK_add 0 400 8).trans (congrArg₂ Bool.and upto50 part50)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto52 : blockOK 0 416 = true :=
  (blockOK_add 0 408 8).trans (congrArg₂ Bool.and upto51 part51)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto53 : blockOK 0 424 = true :=
  (blockOK_add 0 416 8).trans (congrArg₂ Bool.and upto52 part52)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto54 : blockOK 0 432 = true :=
  (blockOK_add 0 424 8).trans (congrArg₂ Bool.and upto53 part53)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto55 : blockOK 0 440 = true :=
  (blockOK_add 0 432 8).trans (congrArg₂ Bool.and upto54 part54)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto56 : blockOK 0 448 = true :=
  (blockOK_add 0 440 8).trans (congrArg₂ Bool.and upto55 part55)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto57 : blockOK 0 456 = true :=
  (blockOK_add 0 448 8).trans (congrArg₂ Bool.and upto56 part56)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto58 : blockOK 0 464 = true :=
  (blockOK_add 0 456 8).trans (congrArg₂ Bool.and upto57 part57)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto59 : blockOK 0 472 = true :=
  (blockOK_add 0 464 8).trans (congrArg₂ Bool.and upto58 part58)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto60 : blockOK 0 480 = true :=
  (blockOK_add 0 472 8).trans (congrArg₂ Bool.and upto59 part59)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto61 : blockOK 0 488 = true :=
  (blockOK_add 0 480 8).trans (congrArg₂ Bool.and upto60 part60)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto62 : blockOK 0 496 = true :=
  (blockOK_add 0 488 8).trans (congrArg₂ Bool.and upto61 part61)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto63 : blockOK 0 504 = true :=
  (blockOK_add 0 496 8).trans (congrArg₂ Bool.and upto62 part62)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto64 : blockOK 0 512 = true :=
  (blockOK_add 0 504 8).trans (congrArg₂ Bool.and upto63 part63)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto65 : blockOK 0 520 = true :=
  (blockOK_add 0 512 8).trans (congrArg₂ Bool.and upto64 part64)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto66 : blockOK 0 528 = true :=
  (blockOK_add 0 520 8).trans (congrArg₂ Bool.and upto65 part65)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto67 : blockOK 0 536 = true :=
  (blockOK_add 0 528 8).trans (congrArg₂ Bool.and upto66 part66)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto68 : blockOK 0 544 = true :=
  (blockOK_add 0 536 8).trans (congrArg₂ Bool.and upto67 part67)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto69 : blockOK 0 552 = true :=
  (blockOK_add 0 544 8).trans (congrArg₂ Bool.and upto68 part68)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto70 : blockOK 0 560 = true :=
  (blockOK_add 0 552 8).trans (congrArg₂ Bool.and upto69 part69)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto71 : blockOK 0 568 = true :=
  (blockOK_add 0 560 8).trans (congrArg₂ Bool.and upto70 part70)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto72 : blockOK 0 576 = true :=
  (blockOK_add 0 568 8).trans (congrArg₂ Bool.and upto71 part71)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto73 : blockOK 0 584 = true :=
  (blockOK_add 0 576 8).trans (congrArg₂ Bool.and upto72 part72)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto74 : blockOK 0 592 = true :=
  (blockOK_add 0 584 8).trans (congrArg₂ Bool.and upto73 part73)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto75 : blockOK 0 600 = true :=
  (blockOK_add 0 592 8).trans (congrArg₂ Bool.and upto74 part74)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto76 : blockOK 0 608 = true :=
  (blockOK_add 0 600 8).trans (congrArg₂ Bool.and upto75 part75)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto77 : blockOK 0 616 = true :=
  (blockOK_add 0 608 8).trans (congrArg₂ Bool.and upto76 part76)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto78 : blockOK 0 624 = true :=
  (blockOK_add 0 616 8).trans (congrArg₂ Bool.and upto77 part77)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto79 : blockOK 0 632 = true :=
  (blockOK_add 0 624 8).trans (congrArg₂ Bool.and upto78 part78)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto80 : blockOK 0 640 = true :=
  (blockOK_add 0 632 8).trans (congrArg₂ Bool.and upto79 part79)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto81 : blockOK 0 648 = true :=
  (blockOK_add 0 640 8).trans (congrArg₂ Bool.and upto80 part80)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto82 : blockOK 0 656 = true :=
  (blockOK_add 0 648 8).trans (congrArg₂ Bool.and upto81 part81)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto83 : blockOK 0 664 = true :=
  (blockOK_add 0 656 8).trans (congrArg₂ Bool.and upto82 part82)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto84 : blockOK 0 672 = true :=
  (blockOK_add 0 664 8).trans (congrArg₂ Bool.and upto83 part83)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto85 : blockOK 0 680 = true :=
  (blockOK_add 0 672 8).trans (congrArg₂ Bool.and upto84 part84)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto86 : blockOK 0 688 = true :=
  (blockOK_add 0 680 8).trans (congrArg₂ Bool.and upto85 part85)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto87 : blockOK 0 696 = true :=
  (blockOK_add 0 688 8).trans (congrArg₂ Bool.and upto86 part86)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto88 : blockOK 0 704 = true :=
  (blockOK_add 0 696 8).trans (congrArg₂ Bool.and upto87 part87)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto89 : blockOK 0 712 = true :=
  (blockOK_add 0 704 8).trans (congrArg₂ Bool.and upto88 part88)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto90 : blockOK 0 720 = true :=
  (blockOK_add 0 712 8).trans (congrArg₂ Bool.and upto89 part89)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto91 : blockOK 0 728 = true :=
  (blockOK_add 0 720 8).trans (congrArg₂ Bool.and upto90 part90)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto92 : blockOK 0 736 = true :=
  (blockOK_add 0 728 8).trans (congrArg₂ Bool.and upto91 part91)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto93 : blockOK 0 744 = true :=
  (blockOK_add 0 736 8).trans (congrArg₂ Bool.and upto92 part92)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto94 : blockOK 0 752 = true :=
  (blockOK_add 0 744 8).trans (congrArg₂ Bool.and upto93 part93)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto95 : blockOK 0 760 = true :=
  (blockOK_add 0 752 8).trans (congrArg₂ Bool.and upto94 part94)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto96 : blockOK 0 768 = true :=
  (blockOK_add 0 760 8).trans (congrArg₂ Bool.and upto95 part95)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto97 : blockOK 0 776 = true :=
  (blockOK_add 0 768 8).trans (congrArg₂ Bool.and upto96 part96)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto98 : blockOK 0 784 = true :=
  (blockOK_add 0 776 8).trans (congrArg₂ Bool.and upto97 part97)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto99 : blockOK 0 792 = true :=
  (blockOK_add 0 784 8).trans (congrArg₂ Bool.and upto98 part98)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto100 : blockOK 0 800 = true :=
  (blockOK_add 0 792 8).trans (congrArg₂ Bool.and upto99 part99)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto101 : blockOK 0 808 = true :=
  (blockOK_add 0 800 8).trans (congrArg₂ Bool.and upto100 part100)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto102 : blockOK 0 816 = true :=
  (blockOK_add 0 808 8).trans (congrArg₂ Bool.and upto101 part101)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto103 : blockOK 0 824 = true :=
  (blockOK_add 0 816 8).trans (congrArg₂ Bool.and upto102 part102)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto104 : blockOK 0 832 = true :=
  (blockOK_add 0 824 8).trans (congrArg₂ Bool.and upto103 part103)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto105 : blockOK 0 840 = true :=
  (blockOK_add 0 832 8).trans (congrArg₂ Bool.and upto104 part104)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto106 : blockOK 0 848 = true :=
  (blockOK_add 0 840 8).trans (congrArg₂ Bool.and upto105 part105)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto107 : blockOK 0 856 = true :=
  (blockOK_add 0 848 8).trans (congrArg₂ Bool.and upto106 part106)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto108 : blockOK 0 864 = true :=
  (blockOK_add 0 856 8).trans (congrArg₂ Bool.and upto107 part107)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto109 : blockOK 0 872 = true :=
  (blockOK_add 0 864 8).trans (congrArg₂ Bool.and upto108 part108)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto110 : blockOK 0 880 = true :=
  (blockOK_add 0 872 8).trans (congrArg₂ Bool.and upto109 part109)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto111 : blockOK 0 888 = true :=
  (blockOK_add 0 880 8).trans (congrArg₂ Bool.and upto110 part110)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto112 : blockOK 0 896 = true :=
  (blockOK_add 0 888 8).trans (congrArg₂ Bool.and upto111 part111)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto113 : blockOK 0 904 = true :=
  (blockOK_add 0 896 8).trans (congrArg₂ Bool.and upto112 part112)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto114 : blockOK 0 912 = true :=
  (blockOK_add 0 904 8).trans (congrArg₂ Bool.and upto113 part113)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto115 : blockOK 0 920 = true :=
  (blockOK_add 0 912 8).trans (congrArg₂ Bool.and upto114 part114)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto116 : blockOK 0 928 = true :=
  (blockOK_add 0 920 8).trans (congrArg₂ Bool.and upto115 part115)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto117 : blockOK 0 936 = true :=
  (blockOK_add 0 928 8).trans (congrArg₂ Bool.and upto116 part116)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto118 : blockOK 0 944 = true :=
  (blockOK_add 0 936 8).trans (congrArg₂ Bool.and upto117 part117)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto119 : blockOK 0 952 = true :=
  (blockOK_add 0 944 8).trans (congrArg₂ Bool.and upto118 part118)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto120 : blockOK 0 960 = true :=
  (blockOK_add 0 952 8).trans (congrArg₂ Bool.and upto119 part119)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto121 : blockOK 0 968 = true :=
  (blockOK_add 0 960 8).trans (congrArg₂ Bool.and upto120 part120)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto122 : blockOK 0 976 = true :=
  (blockOK_add 0 968 8).trans (congrArg₂ Bool.and upto121 part121)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto123 : blockOK 0 984 = true :=
  (blockOK_add 0 976 8).trans (congrArg₂ Bool.and upto122 part122)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto124 : blockOK 0 992 = true :=
  (blockOK_add 0 984 8).trans (congrArg₂ Bool.and upto123 part123)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto125 : blockOK 0 1000 = true :=
  (blockOK_add 0 992 8).trans (congrArg₂ Bool.and upto124 part124)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto126 : blockOK 0 1008 = true :=
  (blockOK_add 0 1000 8).trans (congrArg₂ Bool.and upto125 part125)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto127 : blockOK 0 1016 = true :=
  (blockOK_add 0 1008 8).trans (congrArg₂ Bool.and upto126 part126)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto128 : blockOK 0 1024 = true :=
  (blockOK_add 0 1016 8).trans (congrArg₂ Bool.and upto127 part127)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto129 : blockOK 0 1032 = true :=
  (blockOK_add 0 1024 8).trans (congrArg₂ Bool.and upto128 part128)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto130 : blockOK 0 1040 = true :=
  (blockOK_add 0 1032 8).trans (congrArg₂ Bool.and upto129 part129)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto131 : blockOK 0 1048 = true :=
  (blockOK_add 0 1040 8).trans (congrArg₂ Bool.and upto130 part130)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto132 : blockOK 0 1056 = true :=
  (blockOK_add 0 1048 8).trans (congrArg₂ Bool.and upto131 part131)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto133 : blockOK 0 1064 = true :=
  (blockOK_add 0 1056 8).trans (congrArg₂ Bool.and upto132 part132)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto134 : blockOK 0 1072 = true :=
  (blockOK_add 0 1064 8).trans (congrArg₂ Bool.and upto133 part133)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto135 : blockOK 0 1080 = true :=
  (blockOK_add 0 1072 8).trans (congrArg₂ Bool.and upto134 part134)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto136 : blockOK 0 1088 = true :=
  (blockOK_add 0 1080 8).trans (congrArg₂ Bool.and upto135 part135)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto137 : blockOK 0 1096 = true :=
  (blockOK_add 0 1088 8).trans (congrArg₂ Bool.and upto136 part136)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto138 : blockOK 0 1104 = true :=
  (blockOK_add 0 1096 8).trans (congrArg₂ Bool.and upto137 part137)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto139 : blockOK 0 1112 = true :=
  (blockOK_add 0 1104 8).trans (congrArg₂ Bool.and upto138 part138)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto140 : blockOK 0 1120 = true :=
  (blockOK_add 0 1112 8).trans (congrArg₂ Bool.and upto139 part139)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto141 : blockOK 0 1128 = true :=
  (blockOK_add 0 1120 8).trans (congrArg₂ Bool.and upto140 part140)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto142 : blockOK 0 1136 = true :=
  (blockOK_add 0 1128 8).trans (congrArg₂ Bool.and upto141 part141)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto143 : blockOK 0 1144 = true :=
  (blockOK_add 0 1136 8).trans (congrArg₂ Bool.and upto142 part142)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto144 : blockOK 0 1152 = true :=
  (blockOK_add 0 1144 8).trans (congrArg₂ Bool.and upto143 part143)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto145 : blockOK 0 1160 = true :=
  (blockOK_add 0 1152 8).trans (congrArg₂ Bool.and upto144 part144)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto146 : blockOK 0 1168 = true :=
  (blockOK_add 0 1160 8).trans (congrArg₂ Bool.and upto145 part145)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto147 : blockOK 0 1176 = true :=
  (blockOK_add 0 1168 8).trans (congrArg₂ Bool.and upto146 part146)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto148 : blockOK 0 1184 = true :=
  (blockOK_add 0 1176 8).trans (congrArg₂ Bool.and upto147 part147)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto149 : blockOK 0 1192 = true :=
  (blockOK_add 0 1184 8).trans (congrArg₂ Bool.and upto148 part148)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto150 : blockOK 0 1200 = true :=
  (blockOK_add 0 1192 8).trans (congrArg₂ Bool.and upto149 part149)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto151 : blockOK 0 1208 = true :=
  (blockOK_add 0 1200 8).trans (congrArg₂ Bool.and upto150 part150)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto152 : blockOK 0 1216 = true :=
  (blockOK_add 0 1208 8).trans (congrArg₂ Bool.and upto151 part151)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto153 : blockOK 0 1224 = true :=
  (blockOK_add 0 1216 8).trans (congrArg₂ Bool.and upto152 part152)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto154 : blockOK 0 1232 = true :=
  (blockOK_add 0 1224 8).trans (congrArg₂ Bool.and upto153 part153)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto155 : blockOK 0 1240 = true :=
  (blockOK_add 0 1232 8).trans (congrArg₂ Bool.and upto154 part154)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto156 : blockOK 0 1248 = true :=
  (blockOK_add 0 1240 8).trans (congrArg₂ Bool.and upto155 part155)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto157 : blockOK 0 1256 = true :=
  (blockOK_add 0 1248 8).trans (congrArg₂ Bool.and upto156 part156)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto158 : blockOK 0 1264 = true :=
  (blockOK_add 0 1256 8).trans (congrArg₂ Bool.and upto157 part157)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto159 : blockOK 0 1272 = true :=
  (blockOK_add 0 1264 8).trans (congrArg₂ Bool.and upto158 part158)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem upto160 : blockOK 0 1280 = true :=
  (blockOK_add 0 1272 8).trans (congrArg₂ Bool.and upto159 part159)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in

theorem grid_valid {i : ℕ} (hi : i < grid) : rowOK i = true :=
  getRow upto160 (Nat.zero_le _) hi

end A081767StarGeometry
end

-- StarKernel
section
open MeasureTheory Set
open scoped BigOperators

namespace A081767StarGeometry
open A081767StarCertificate

/-- The unmarked cofactor bound from the largest marked prime. -/
noncomputable def penalty (r : ℝ) : ℝ := max 0 (1-max 0 (Real.log r))

/-- Lebesgue density in the original ordered coordinates (smaller, larger). -/
noncomputable def pairKernel (u v : ℝ) : ℝ := core u v * penalty ((1-u-v)/v) * v⁻¹

/-- Pullback density for v=(1-u)w, including the Jacobian. -/
noncomputable def movedKernel (u w : ℝ) : ℝ := (1-u)*pairKernel u ((1-u)*w)

theorem penalty_nonneg (r : ℝ) : 0 ≤ penalty r := le_max_left _ _
theorem penalty_le_one (r : ℝ) : penalty r ≤ 1 := by
  unfold penalty; apply max_le (by norm_num); linarith only [le_max_left 0 (Real.log r)]

private theorem digit_bounds (k : ℕ) : 0 ≤ digitWeight k ∧ digitWeight k ≤ 1 := by
  dsimp [digitWeight]
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

theorem pairKernel_bounds (u v : ℝ) : 0 ≤ pairKernel u v ∧ pairKernel u v ≤ 121 := by
  unfold pairKernel core
  split
  · rename_i h
    obtain ⟨hu,hv,_,hd⟩ := h
    have h0v := hu.trans hv
    have hbu : (band u:ℝ) ≤ 10 := by exact_mod_cast (show band u ≤ 10 by omega)
    have h1 := Nat.lt_floor_add_one (1/u)
    change 1/u < (band u:ℝ)+1 at h1
    have hui : u⁻¹ ≤ 11 := by rw [← one_div]; linarith only [h1,hbu]
    have hvi : v⁻¹ ≤ 11 := (inv_le_inv₀ h0v hu).mpr hv.le |>.trans hui
    have hu0 := inv_nonneg.mpr hu.le
    have hv0 := inv_nonneg.mpr h0v.le
    have ⟨hpu,hPu⟩ := digit_bounds (band u)
    have ⟨hpv,hPv⟩ := digit_bounds (band v)
    have hp := penalty_nonneg ((1-u-v)/v)
    constructor
    · positivity
    · calc
        digitWeight (band u)*digitWeight (band v)*u⁻¹*penalty ((1-u-v)/v)*v⁻¹ ≤
            (1:ℝ)*1*11*1*11 := by gcongr <;> first | assumption | apply penalty_le_one
        _ = 121 := by norm_num
  · simp

theorem original_support {u v : ℝ} (h : pairKernel u v ≠ 0) :
    u ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧ u < v ∧ u+v<1 := by
  by_cases hd : 0 < u ∧ u < v ∧ u+v < 1 ∧ band u + band v ≤ 10
  · obtain ⟨hu,hv,hs,_⟩ := hd
    exact ⟨⟨hu,by linarith⟩,⟨hu.trans hv,by linarith⟩,hv,hs⟩
  · simp [pairKernel,core,hd] at h

theorem moved_support {u w : ℝ} (h : movedKernel u w ≠ 0) :
    u ∈ Ioo 0 1 ∧ w ∈ Ioo 0 1 := by
  have hb : pairKernel u ((1-u)*w) ≠ 0 := by intro he; simp [movedKernel,he] at h
  obtain ⟨hu,hv,_,hs⟩ := original_support hb
  have hx : 0 < 1-u := sub_pos.mpr hu.2
  exact ⟨hu, (mul_pos_iff_of_pos_left hx).mp hv.1,
    (mul_lt_mul_iff_right₀ hx).mp (by nlinarith only [hs])⟩

theorem moved_bounds (u w : ℝ) : 0 ≤ movedKernel u w ∧ movedKernel u w ≤ 121 := by
  by_cases h : movedKernel u w = 0
  · simp [h]
  obtain ⟨hu,_⟩ := moved_support h
  have ⟨hp,hp'⟩ := pairKernel_bounds u ((1-u)*w)
  refine ⟨mul_nonneg (sub_nonneg.mpr hu.2.le) hp, ?_⟩
  exact (mul_le_of_le_one_left hp (by linarith only [hu.1] : 1-u ≤ 1)).trans hp'

theorem pairKernel_meas : Measurable (fun x : ℝ × ℝ => pairKernel x.1 x.2) := by
  have he : MeasurableSet {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < x.2 ∧ x.1+x.2 < 1 ∧
      band x.1 + band x.2 ≤ 10} := by
    have h1 : MeasurableSet {x : ℝ × ℝ | 0 < x.1} := measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {x : ℝ × ℝ | x.1 < x.2} := measurableSet_lt measurable_fst measurable_snd
    have h3 : MeasurableSet {x : ℝ × ℝ | x.1+x.2 < 1} := measurableSet_lt (by fun_prop) measurable_const
    have h4 : MeasurableSet {x : ℝ × ℝ | band x.1 + band x.2 ≤ 10} := by
      apply measurableSet_le _ measurable_const
      unfold band; fun_prop
    exact h1.inter (h2.inter (h3.inter h4))
  have hc : Measurable (fun x : ℝ × ℝ => core x.1 x.2) := by
    unfold core
    apply Measurable.ite he _ measurable_const
    unfold digitWeight band; fun_prop
  unfold pairKernel penalty; fun_prop

theorem movedKernel_meas : Measurable (fun x : ℝ × ℝ => movedKernel x.1 x.2) := by
  exact (by fun_prop : Measurable fun x : ℝ × ℝ => 1-x.1).mul
    (pairKernel_meas.comp (by fun_prop : Measurable (fun x : ℝ × ℝ => (x.1,(1-x.1)*x.2))))

theorem movedKernel_integrable : Integrable (fun x : ℝ × ℝ => movedKernel x.1 x.2)
    (volume.prod volume) := by
  let s := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hsc : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have hm : (volume.prod volume) s < ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hs : IntegrableOn (fun x : ℝ × ℝ => movedKernel x.1 x.2) s (volume.prod volume) :=
    .of_bound hm movedKernel_meas.aestronglyMeasurable 121 (ae_of_all _ (by
      intro x; rw [Real.norm_of_nonneg (moved_bounds _ _).1]; exact (moved_bounds _ _).2))
  apply ((integrable_indicator_iff hsc.measurableSet).mpr hs).congr
  apply ae_of_all; intro x
  by_cases hx : x ∈ s
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    symm; by_contra hh
    obtain ⟨hu,hw⟩ := moved_support hh
    exact hx ⟨⟨hu.1.le,hu.2.le⟩,⟨hw.1.le,hw.2.le⟩⟩

theorem height_le_penalty {i : ℕ} (hi : i < grid) {w : ℝ} (hw : w ∈ Ioo (stripLo i) (stripHi i)) :
    height i ≤ penalty ((1-w)/w) := by
  by_cases hz : i = 0
  · subst i; simpa [height,smooth,grid,scale] using penalty_nonneg ((1-w)/w)
  have hi0 : 0 < i := Nat.pos_of_ne_zero hz
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi0
  have hG : 0 < (grid:ℝ) := by norm_num [grid]
  have hw' : 0 < w := (div_pos hi' hG).trans hw.1
  have hw1 : w < 1 := hw.2.trans_le ((div_le_one hG).mpr (by exact_mod_cast (show i+1 ≤ grid by omega)))
  have hs := smooth_sound i hi0 hi
  refine hs.trans (max_le_max_left _ (sub_le_sub_left (max_le_max_left _ ?_) _))
  apply Real.log_le_log (div_pos (sub_pos.mpr hw1) hw')
  apply (div_le_div_iff₀ hw' hi').mpr
  rw [Nat.cast_sub hi.le]
  have hx := (div_lt_iff₀ hG).mp hw.1
  nlinarith only [hx]

theorem moved_formula {u w : ℝ} (hu : 0<u) (hu' : u<1) (hw : 0<w) :
    movedKernel u w = core u ((1-u)*w) * penalty ((1-w)/w) * w⁻¹ := by
  have hne : 1-u ≠ 0 := (sub_pos.mpr hu').ne'
  have he : (1-u-(1-u)*w)/((1-u)*w)=(1-w)/w := by field_simp
  unfold movedKernel pairKernel
  rw [he,mul_inv_rev]
  field_simp

end A081767StarGeometry
end

-- StarTotal
section
open MeasureTheory Set
open scoped BigOperators

namespace A081767StarGeometry
open A081767StarCertificate

noncomputable def stripFn (i : ℕ) : ℝ → ℝ :=
  (Ioo (stripLo i) (stripHi i)).indicator (fun w => height i*w⁻¹)

theorem stripFn_integrable (i : ℕ) : Integrable (stripFn i) := by
  by_cases hi : i=0
  · subst i
    have he : stripFn 0 = 0 := by ext; simp [stripFn,height,smooth,grid,scale]
    rw [he]; exact integrable_zero ℝ ℝ _
  have hi0 : 0 < i := Nat.pos_of_ne_zero hi
  have hl : 0 < stripLo i := div_pos (by exact_mod_cast hi0) (by norm_num [grid])
  rw [stripFn,integrable_indicator_iff measurableSet_Ioo]
  apply Integrable.const_mul _ (height i)
  apply IntegrableOn.mono_set _ Set.Ioo_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  intro x hx
  exact (continuousAt_inv₀ (ne_of_gt (hl.trans_le hx.1))).continuousWithinAt

theorem stripFn_integral (i : ℕ) : (∫w, stripFn i w)=height i * stripMass i := by
  rw [stripFn,integral_indicator measurableSet_Ioo,integral_const_mul]; rfl

private theorem intervals_separate {i j : ℕ} (h : i < j) : stripHi i ≤ stripLo j := by
  apply div_le_div_of_nonneg_right _ (by dsimp [grid]; norm_num)
  exact_mod_cast (show i+1≤j by omega)

private theorem strip_unique {i j : ℕ} {w : ℝ} (hi : w ∈ Ioo (stripLo i) (stripHi i))
    (hj : w ∈ Ioo (stripLo j) (stripHi j)) : i=j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (not_lt_of_ge (intervals_separate h) (hj.1.trans hi.2))
  · exact h
  · exact False.elim (not_lt_of_ge (intervals_separate h) (hi.1.trans hj.2))

theorem weighted_inner_le_moved (u w : ℝ) : ∑ i ∈ Finset.range grid, inner i u * stripFn i w ≤
    movedKernel u w := by
  classical
  by_cases hs : ∃ i ∈ Finset.range grid, w ∈ Ioo (stripLo i) (stripHi i)
  · obtain ⟨i,hi,hw⟩ := hs
    rw [Finset.sum_eq_single_of_mem i hi (by
      intro j _ hj
      have hnot : w ∉ Ioo (stripLo j) (stripHi j) := fun h => hj (strip_unique h hw)
      simp [stripFn,hnot])]
    have hI := Finset.mem_range.mp hi
    have hiu := allCells_dom (u:=u) (grid_valid hI) hI hw
    change inner i u ≤ _ at hiu
    rw [stripFn,indicator_of_mem hw]
    have hw0 : 0 < w := (by dsimp [stripLo]; positivity : 0 ≤ stripLo i).trans_lt hw.1
    have hfac := mul_nonneg (height_nonneg i) (inv_nonneg.mpr hw0.le)
    by_cases h : core u ((1-u)*w)=0
    · rw [h] at hiu
      exact (mul_nonpos_of_nonpos_of_nonneg hiu hfac).trans (moved_bounds u w).1
    have hdom : 0 < u ∧ u < (1-u)*w ∧ u+(1-u)*w<1 ∧ band u + band ((1-u)*w) ≤ 10 := by
      by_contra hh; simp [core,hh] at h
    have hu1 : u<1 := by linarith only [hdom.1,hdom.2.1,hdom.2.2.1]
    rw [moved_formula hdom.1 hu1 hw0,mul_assoc]
    exact mul_le_mul hiu (mul_le_mul_of_nonneg_right (height_le_penalty hI hw) (inv_nonneg.mpr hw0.le))
      hfac (core_nonneg _ _)
  · push Not at hs
    calc
      _ = 0 := by apply Finset.sum_eq_zero; intro i hi; simp [stripFn,hs i hi]
      _ ≤ _ := (moved_bounds u w).1

theorem move_slice (u : ℝ) : (∫ w, movedKernel u w) = ∫ v, pairKernel u v := by
  by_cases h : u ∈ Ioo 0 1
  · have hp := sub_pos.mpr h.2
    unfold movedKernel
    rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr hp)]
    field_simp
  · have he (v : ℝ) : pairKernel u v=0 := by
      by_contra hh; exact h (original_support hh).1
    simp [movedKernel,he]

/-- Iterated integral over the ordered original prime exponents.
The density has support 0<u<v, u+v<1, with floor(1/u)+floor(1/v)≤10. -/
noncomputable def pairIntegral : ℝ := ∫ u, ∫ v, pairKernel u v

theorem pairLower_le_pairIntegral : (pairLower:ℝ)/scale ≤ pairIntegral := by
  refine pair_lower_integral_sum.trans ?_
  calc
    _ = ∫ x : ℝ × ℝ, ∑ i ∈ Finset.range grid, inner i x.1 * stripFn i x.2 ∂volume.prod volume := by
      rw [integral_finsetSum _ (fun i _ => (inner_integrable i).mul_prod (stripFn_integrable i))]
      apply Finset.sum_congr rfl; intro i _
      rw [integral_prod_mul,stripFn_integral,mul_comm]
    _ ≤ ∫ x : ℝ × ℝ, movedKernel x.1 x.2 ∂volume.prod volume := by
      exact integral_mono
        (integrable_finsetSum _ (fun i _ => (inner_integrable i).mul_prod (stripFn_integrable i)))
        movedKernel_integrable (fun x => weighted_inner_le_moved x.1 x.2)
    _ = pairIntegral := by
      rw [integral_prod _ movedKernel_integrable]
      simp_rw [move_slice]; rfl

theorem threshold_from_pairIntegral {single : ℝ} (h : single ≤ (firstUpper:ℝ)/scale) :
    (1:ℝ)/9 < 1-single+pairIntegral := real_threshold h pairLower_le_pairIntegral

end A081767StarGeometry
end

-- StarGeneric
section
open Set MeasureTheory Filter
open scoped Topology
namespace A081767StarGeometry

def genericPoint (x : ℝ × ℝ) : Prop :=
  (∀ n : ℕ, x.1 ≠ 1/(n:ℝ)) ∧ (∀ n : ℕ, x.2 ≠ 1/(n:ℝ)) ∧
    ∀ n m : ℕ, x.2 ≠ (n:ℝ)/(m:ℝ)*x.1

theorem ae_genericPoint : ∀ᵐ x ∂(volume.prod volume), genericPoint x := by
  have h1 (n : ℕ) : ∀ᵐ x : ℝ × ℝ ∂volume.prod volume, x.1 ≠ 1/(n:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne _)
  have h2 (n : ℕ) : ∀ᵐ x : ℝ × ℝ ∂volume.prod volume, x.2 ≠ 1/(n:ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne _)
  have hl (n m : ℕ) : ∀ᵐ x : ℝ × ℝ ∂volume.prod volume, x.2 ≠ (n:ℝ)/(m:ℝ)*x.1 := by
    apply (Measure.ae_prod_iff_ae_ae _).2
    · exact ae_of_all _ (fun u => volume.ae_ne ((n:ℝ)/(m:ℝ)*u))
    · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  exact ((ae_all_iff.mpr h1).and ((ae_all_iff.mpr h2).and (ae_all_iff.mpr (fun n =>
    ae_all_iff.mpr (hl n)))))

theorem pairKernel_integrable : Integrable (fun x : ℝ × ℝ => pairKernel x.1 x.2)
    (volume.prod volume) := by
  let s := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hsc : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have hm : (volume.prod volume) s < ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hs : IntegrableOn (fun x : ℝ × ℝ => pairKernel x.1 x.2) s (volume.prod volume) :=
    .of_bound hm pairKernel_meas.aestronglyMeasurable 121 (ae_of_all _ (by
      intro x; rw [Real.norm_of_nonneg (pairKernel_bounds _ _).1]; exact (pairKernel_bounds _ _).2))
  apply ((integrable_indicator_iff hsc.measurableSet).mpr hs).congr
  apply ae_of_all; intro x
  by_cases hx : x ∈ s
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    symm; by_contra hh
    obtain ⟨hu,hv,_⟩ := original_support hh
    exact hx ⟨⟨hu.1.le,hu.2.le⟩,⟨hv.1.le,hv.2.le⟩⟩

theorem generic_digit {u : ℝ} (hu : u ∈ Ioo 0 1) (hg : ∀ n : ℕ, u ≠ 1/(n:ℝ)) :
    let D := band u - 1
    1 ≤ band u ∧ ((D:ℝ)+1)*u < 1 ∧ 1 < u*((D:ℝ)+2) := by
  have h1 : 1 ≤ band u := Nat.le_floor (by simpa using (one_le_div hu.1).mpr hu.2.le)
  have hpos : 0 < (band u:ℝ) := by exact_mod_cast (show 0 < band u by omega)
  have hx := Nat.floor_le (div_nonneg zero_le_one hu.1.le : 0 ≤ 1/u)
  change (band u:ℝ) ≤ 1/u at hx
  have hlow := (le_div_iff₀ hu.1).mp hx
  have hhigh := Nat.lt_floor_add_one (1/u)
  change 1/u < (band u:ℝ)+1 at hhigh
  have hhi := (div_lt_iff₀ hu.1).mp hhigh
  have hd : ((band u-1:ℕ):ℝ)=(band u:ℝ)-1 := by exact_mod_cast (Nat.cast_sub h1 : ((band u-1:ℕ):ℝ)=_)
  dsimp
  rw [hd]
  refine ⟨h1,?_,by linarith only [hhi]⟩
  have hne : (band u:ℝ)*u ≠ 1 := by
    intro he; apply hg (band u); apply (eq_div_iff hpos.ne').mpr; linarith only [he]
  linarith only [lt_of_le_of_ne hlow hne]

noncomputable def lowerPenalty (x : ℝ × ℝ) : ℝ :=
  1-Real.log (max x.2 (1-x.2-x.1)/x.2)

theorem base_penalty {u v : ℝ} (hv : 0<v) (hs : u+v<1) :
    penalty ((1-u-v)/v) = max 0 (lowerPenalty (u,v)) := by
  have hx : 0 < 1-u-v := by linarith
  have he : 1-v-u=1-u-v := by ring
  unfold penalty lowerPenalty; dsimp; rw [he]
  by_cases h : v ≤ 1-u-v
  · rw [max_eq_right h,max_eq_right (Real.log_nonneg ((one_le_div hv).mpr h))]
  · have hh := le_of_not_ge h
    rw [max_eq_left hh,div_self hv.ne',Real.log_one,max_eq_left (Real.log_nonpos
      (div_nonneg hx.le hv.le) ((div_le_one hv).mpr hh))]

theorem lowerPenalty_cont {x : ℝ × ℝ} (hx : 0 < x.2) : ContinuousAt lowerPenalty x := by
  have h0 : 0 < max x.2 (1-x.2-x.1)/x.2 := div_pos (hx.trans_le (le_max_left _ _)) hx
  unfold lowerPenalty
  fun_prop (disch := first | exact hx.ne' | exact h0.ne')

end A081767StarGeometry
end

-- StarRegion
section
open Set MeasureTheory Filter Metric A081767PairSamples
open scoped Topology BigOperators

namespace A081767StarGeometry

structure RegularAt (D E : ℕ) (x : ℝ × ℝ) : Prop where
  hsmall : 0 < x.1
  horder : x.1 < x.2
  hsum : x.1+x.2 < 1
  hLD : 1 < x.2*((D:ℝ)+2)
  hLE : 1 < x.1*((E:ℝ)+2)
  hUD : ((D:ℝ)+1)*x.2 < 1
  hUE : ((E:ℝ)+1)*x.1 < 1
  hfirst : ∀ r ∈ Finset.Icc 1 E, x.2 ≠ (r:ℝ)*x.1
  hties : ∀ s ∈ Finset.Icc 1 D, ∀ r ∈ Finset.Icc 1 E, ((s:ℝ)+1)*x.2 ≠ ((r:ℝ)+1)*x.1

private theorem lt_nhds {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : f x < g x)
    (hf : Continuous f) (hg : Continuous g) : ∀ᶠ y in 𝓝 x, f y < g y :=
  (isOpen_lt hf hg).mem_nhds h
private theorem ne_nhds {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : f x ≠ g x)
    (hf : Continuous f) (hg : Continuous g) : ∀ᶠ y in 𝓝 x, f y ≠ g y :=
  (isOpen_ne_fun hf hg).mem_nhds h

theorem regularAt_nhds {D E : ℕ} {x : ℝ × ℝ} (h : RegularAt D E x) :
    ∀ᶠ y in 𝓝 x, RegularAt D E y := by
  have h0 : ∀ᶠ y in 𝓝 x, 0 < y.1 := lt_nhds h.hsmall continuous_const continuous_fst
  have h1 : ∀ᶠ y in 𝓝 x, y.1 < y.2 := lt_nhds h.horder continuous_fst continuous_snd
  have h2 : ∀ᶠ y in 𝓝 x, y.1+y.2 < 1 := lt_nhds h.hsum (by fun_prop) continuous_const
  have h3 : ∀ᶠ y in 𝓝 x, 1 < y.2*((D:ℝ)+2) := lt_nhds h.hLD continuous_const (by fun_prop)
  have h4 : ∀ᶠ y in 𝓝 x, 1 < y.1*((E:ℝ)+2) := lt_nhds h.hLE continuous_const (by fun_prop)
  have h5 : ∀ᶠ y in 𝓝 x, ((D:ℝ)+1)*y.2 < 1 := lt_nhds h.hUD (by fun_prop) continuous_const
  have h6 : ∀ᶠ y in 𝓝 x, ((E:ℝ)+1)*y.1 < 1 := lt_nhds h.hUE (by fun_prop) continuous_const
  have h7 : ∀ᶠ y in 𝓝 x, ∀ r ∈ Finset.Icc 1 E, y.2 ≠ (r:ℝ)*y.1 :=
    (eventually_all_finset _).mpr (fun r hr => ne_nhds (h.hfirst r hr) continuous_snd (by fun_prop))
  have h8 : ∀ᶠ y in 𝓝 x, ∀ s ∈ Finset.Icc 1 D, ∀ r ∈ Finset.Icc 1 E,
      ((s:ℝ)+1)*y.2 ≠ ((r:ℝ)+1)*y.1 := (eventually_all_finset _).mpr (fun s hs =>
    (eventually_all_finset _).mpr (fun r hr => ne_nhds (h.hties s hs r hr) (by fun_prop) (by fun_prop)))
  filter_upwards [h0,h1,h2,h3,h4,h5,h6,h7,h8] with y a b c d e f g i j
  exact ⟨a,b,c,d,e,f,g,i,j⟩

theorem positive_generic_regular {x : ℝ × ℝ} (hg : genericPoint x) (hx : pairKernel x.1 x.2 ≠ 0) :
    ∃ D E : ℕ, D+E ≤ 8 ∧ RegularAt D E x := by
  obtain ⟨hu,hv,hord,hs⟩ := original_support hx
  have hdom : 0 < x.1 ∧ x.1 < x.2 ∧ x.1+x.2<1 ∧ band x.1 + band x.2 ≤ 10 := by
    by_contra hh; simp [pairKernel,core,hh] at hx
  obtain ⟨hsm,hue,hle⟩ := generic_digit hu hg.1
  obtain ⟨hbg,hud,hld⟩ := generic_digit hv hg.2.1
  refine ⟨band x.2-1, band x.1-1, by have := hdom.2.2.2; omega,
    hu.1,hord,hs,hld,hle,hud,hue,?_,?_⟩
  · intro r _; simpa using hg.2.2 r 1
  · intro s _ r _ he
    apply hg.2.2 (r+1) (s+1)
    push_cast; field_simp; linarith only [he]

private theorem digit_from_bounds {d : ℕ} {t : ℝ} (h : 0<t)
    (hl : 1<t*((d:ℝ)+2)) (hr : ((d:ℝ)+1)*t<1) : band t = d+1 := by
  apply (Nat.floor_eq_iff (div_nonneg zero_le_one h.le)).mpr
  push_cast
  constructor
  · exact (le_div_iff₀ h).mpr hr.le
  · apply (div_lt_iff₀ h).mpr; linarith only [hl]

theorem region_core {D E : ℕ} {x : ℝ × ℝ} (h : RegularAt D E x) (hd : D+E ≤ 8) :
    core x.1 x.2 = (1/2:ℝ)^(D+E)*x.1⁻¹ := by
  have hu := digit_from_bounds h.hsmall h.hLE h.hUE
  have hv := digit_from_bounds (h.hsmall.trans h.horder) h.hLD h.hUD
  rw [core,if_pos ⟨h.hsmall,h.horder,h.hsum,by omega⟩,hu,hv]
  simp [digitWeight,pow_add,mul_comm]

def rectCarrier (b : Rectangle) : Set (ℝ × ℝ) := Icc b.c b.d ×ˢ Icc b.a b.b

theorem disjoint_carrier_separated {b c : Rectangle} (h : Disjoint (rectCarrier b) (rectCarrier c)) :
    b.separated c := by
  by_contra hn
  unfold Rectangle.separated at hn
  push Not at hn
  have hxy : (max b.c c.c,max b.a c.a) ∈ rectCarrier b :=
    ⟨⟨le_max_left _ _,max_le b.hcd hn.2.2.1.le⟩,⟨le_max_left _ _,max_le b.hab hn.1.le⟩⟩
  apply Set.disjoint_left.mp h hxy
  exact ⟨⟨le_max_right _ _,max_le hn.2.2.2.le c.hcd⟩,⟨le_max_right _ _,max_le hn.2.1.le c.hab⟩⟩

theorem closedBall_rect (x : ℝ × ℝ) (r : ℝ) : closedBall x r =
    Icc (x.1-r) (x.1+r) ×ˢ Icc (x.2-r) (x.2+r) := by
  rw [← Real.closedBall_eq_Icc,← Real.closedBall_eq_Icc,closedBall_prod_same]

end A081767StarGeometry
end

-- StarLocal
section
open Set Filter MeasureTheory Metric
open scoped Topology

namespace A081767StarGeometry

/-- At almost every point with positive density a sufficiently small square
has constant digit counts, no Fourier transition lines and uniform room in
the lower continuous cofactor estimate at its bottom-left corner. -/
theorem neighborhood_square {x : ℝ × ℝ} {k : ℝ} (hx : pairKernel x.1 x.2 ≠ 0)
    (hgen : genericPoint x) (hk : k<1) (δ : ℝ) (hδ : 0<δ) :
    ∃ r ∈ Ioo 0 δ, ∃ D E : ℕ, ∃ m : ℝ, D+E ≤ 8 ∧ ∀ y ∈ closedBall x r,
      RegularAt D E y ∧ k*penalty ((1-y.1-y.2)/y.2) < m ∧ m < lowerPenalty y := by
  obtain ⟨D,E,hde,hreg⟩ := positive_generic_regular hgen hx
  have hv := hreg.hsmall.trans hreg.horder
  have hh := base_penalty hv hreg.hsum
  have hpos : 0<lowerPenalty x := by
    by_contra! hn
    rw [max_eq_left hn] at hh
    simp [pairKernel,hh] at hx
  let m := (k*lowerPenalty x + lowerPenalty x)/2
  have hgap := mul_lt_of_lt_one_left hpos hk
  have hlow : k * max 0 (lowerPenalty x) < m := by
    rw [max_eq_right hpos.le]; dsimp [m]; linarith only [hgap]
  have hhi : m < lowerPenalty x := by dsimp [m]; linarith only [hgap]
  have hcont := lowerPenalty_cont hv
  have hcont' : ContinuousAt (fun y => k * max 0 (lowerPenalty y)) x :=
    continuousAt_const.mul (continuousAt_const.max hcont)
  have h1 : ∀ᶠ y in 𝓝 x, k*max 0 (lowerPenalty y) < m :=
    hcont'.tendsto.eventually (gt_mem_nhds hlow)
  have h2 : ∀ᶠ y in 𝓝 x, m < lowerPenalty y := hcont.tendsto.eventually (lt_mem_nhds hhi)
  have hall : {y | RegularAt D E y ∧ k*penalty ((1-y.1-y.2)/y.2) < m ∧ m < lowerPenalty y}
      ∈ 𝓝 x := by
    filter_upwards [regularAt_nhds hreg,h1,h2] with y hr h1' h2'
    exact ⟨hr,by rwa [base_penalty (hr.hsmall.trans hr.horder) hr.hsum],h2'⟩
  obtain ⟨e,he,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  let r := min e (δ/2)
  refine ⟨r,⟨lt_min he (by positivity),(min_le_right _ _).trans_lt (by linarith)⟩,D,E,m,hde,?_⟩
  intro y hy
  exact hball (closedBall_subset_closedBall (min_le_left _ _) hy)

end A081767StarGeometry
end

-- StarVitali
section
open Set Filter MeasureTheory Metric
open scoped BigOperators Topology Function

namespace A081767StarGeometry

/-- A local certificate on arbitrarily small closed squares gives a finite
disjoint certificate for any strict lower bound on the integral. The default
product norm on ℝ×ℝ makes these metric balls axis-parallel closed squares. -/
theorem finite_cover_payment {B : Type*} (carrier : B → Set (ℝ × ℝ)) (pay : B → ℝ)
    (eligible : B → Prop) (g : ℝ × ℝ → ℝ) (hg : Integrable g (volume.prod volume))
    (s : Set (ℝ × ℝ)) (hfull : ∀ᵐ x ∂volume.prod volume, x ∈ s ∨ g x = 0) (k t : ℝ)
    (ht : t < k * ∫ x, g x ∂volume.prod volume)
    (hlocal : ∀ x ∈ s, ∀ δ > 0, ∃ r ∈ Ioo 0 δ, ∃ b, eligible b ∧
      carrier b = closedBall x r ∧ k * (∫ y in closedBall x r, g y ∂volume.prod volume) ≤ pay b) :
    ∃ F : Finset B, (F:Set B).PairwiseDisjoint carrier ∧ (∀ b ∈ F, eligible b) ∧ t < ∑ b ∈ F, pay b := by
  classical
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let f (x : ℝ × ℝ) := {r : ℝ | 0 < r ∧ ∃ b, eligible b ∧ carrier b = closedBall x r ∧
    k * (∫ y in closedBall x r, g y ∂μ) ≤ pay b}
  have hfine : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨r,hr,b,hb⟩ := hlocal x hx δ hδ
    exact ⟨r, ⟨hr.1,b,hb⟩,hr⟩
  obtain ⟨T,r,hcount,_,hr,hnull,hd⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae μ f s
    hfine (fun _ => 1) (fun _ _ => by norm_num)
  let _ : Countable T := hcount.to_subtype
  have hchoose (x : T) : ∃ b, eligible b ∧ carrier b = closedBall x.val (r x) ∧
      k * (∫ y in closedBall x.val (r x), g y ∂μ) ≤ pay b := (hr x x.property).1.2
  choose box hgood hcar hpay using hchoose
  have hdis : Pairwise (Disjoint on (fun x : T => closedBall x.val (r x))) := by
    intro x y hxy; exact hd x.property y.property (fun h => hxy (Subtype.ext h))
  have hinj : Function.Injective box := by
    intro x y hxy; by_contra hne
    have hdxy := hdis hne
    have hsame := (hcar x).symm.trans ((congrArg carrier hxy).trans (hcar y))
    have hx : x.val ∈ closedBall x.val (r x) := mem_closedBall_self (le_of_lt (hr x x.property).2.1)
    apply (Set.disjoint_left.mp hdxy) hx
    change x.val ∈ closedBall y.val (r y)
    rwa [← hsame]
  let unionSet := ⋃ x : T, closedBall x.val (r x)
  have hU : MeasurableSet unionSet := MeasurableSet.iUnion (fun _ => measurableSet_closedBall)
  have hn : μ (s \ unionSet) = 0 := by simpa [unionSet,iUnion_subtype] using hnull
  have hi : (∫ y in unionSet, g y ∂μ) = ∫ y, g y ∂μ := by
    rw [← integral_indicator hU]; apply integral_congr_ae
    have hn' : ∀ᵐ x ∂μ, x ∉ s \ unionSet := compl_mem_ae_iff.mpr hn
    filter_upwards [hfull,hn'] with x hx hh
    by_cases hxU : x ∈ unionSet
    · exact indicator_of_mem hxU _
    · rw [indicator_of_notMem hxU]
      exact (hx.resolve_left (fun hs => hh ⟨hs,hxU⟩)).symm
  have hsum := hasSum_integral_iUnion (μ:=μ) (f:=g) (fun x : T => measurableSet_closedBall
    (x:=x.val) (ε:=r x)) hdis hg.integrableOn
  change HasSum _ (∫ y in unionSet, g y ∂μ) at hsum
  rw [hi] at hsum
  have hforms := hsum.mul_left k
  obtain ⟨F,hF⟩ := (hforms.eventually (lt_mem_nhds ht)).exists
  refine ⟨F.image box, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    change Disjoint (carrier (box x)) (carrier (box y))
    rw [hcar x,hcar y]
    exact hdis (fun h => hab (congrArg box h))
  · intro b hb; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb; exact hgood x
  · rw [Finset.sum_image (fun _ _ _ _ he => hinj he)]
    exact hF.trans_le (Finset.sum_le_sum fun x _ => hpay x)

end A081767StarGeometry
end

-- StarExhaust
section
open Set Filter MeasureTheory Metric A081767PairSamples A081767StarCertificate
open scoped BigOperators

namespace A081767StarGeometry

theorem geometricExhaustion_of_square
    (H : ∀ {x : ℝ × ℝ} {r k m : ℝ} {D E : ℕ}, 0<r → 0<k → D+E≤8 →
      (∀ y ∈ closedBall x r, RegularAt D E y ∧ k * penalty ((1-y.1-y.2)/y.2) < m ∧
        m < lowerPenalty y) → ∃ b : Rectangle, b.regular ∧ rectCarrier b = closedBall x r ∧
        k * (∫ y in closedBall x r, pairKernel y.1 y.2 ∂volume.prod volume) ≤ b.payment) :
    A081767PairModeBridge.geometricExhaustion := by
  intro t ht
  have hh := pairLower_le_pairIntegral
  rw [pair_checked] at hh
  change (126820385846:ℝ)/1000000000000 ≤ pairIntegral at hh
  have hI : 0 < pairIntegral := (by norm_num : 0 < (126820385846:ℝ)/1000000000000).trans_le hh
  obtain ⟨a,ha,hA⟩ := exists_between (max_lt hI (ht.trans_le hh) : max 0 t < pairIntegral)
  let k := a/pairIntegral
  have hk : 0<k := div_pos ((le_max_left _ _).trans_lt ha) hI
  have hk1 : k < 1 := (div_lt_one hI).mpr hA
  have hprod : t < k*(∫ y : ℝ × ℝ, pairKernel y.1 y.2 ∂volume.prod volume) := by
    rw [integral_prod _ pairKernel_integrable]
    change t < a/pairIntegral*pairIntegral
    rw [div_mul_cancel₀ _ hI.ne']
    exact (le_max_right _ _).trans_lt ha
  let s := {x : ℝ × ℝ | genericPoint x ∧ pairKernel x.1 x.2 ≠ 0}
  have hfull : ∀ᵐ x ∂volume.prod volume, x∈s ∨ pairKernel x.1 x.2 = 0 := by
    filter_upwards [ae_genericPoint] with x hx
    by_cases h : pairKernel x.1 x.2 = 0
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  obtain ⟨F,hdis,hreg,hpay⟩ := finite_cover_payment rectCarrier Rectangle.payment Rectangle.regular
    (fun x => pairKernel x.1 x.2) pairKernel_integrable s hfull k t hprod (by
      intro x hx δ hδ
      obtain ⟨r,hr,D,E,m,hd,hs⟩ := neighborhood_square hx.2 hx.1 hk1 δ hδ
      exact ⟨r,hr,H hr.1 hk hd hs⟩)
  exact ⟨F,(fun _ hb _ hc hbc => disjoint_carrier_separated (hdis hb hc hbc)),hreg,hpay⟩

end A081767StarGeometry
end

-- StarSquare
section
open Set MeasureTheory Metric A081767PairSamples
open scoped Topology

namespace A081767StarGeometry

private theorem inv_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Icc a b, t⁻¹) = Real.log (b/a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

private theorem rectangle_weight (b : Rectangle) :
    (∫ y : ℝ × ℝ in rectCarrier b, y.1⁻¹*y.2⁻¹ ∂volume.prod volume) =
      Real.log (b.d/b.c)*Real.log (b.b/b.a) := by
  exact (setIntegral_prod_mul (fun t : ℝ => t⁻¹) (fun t : ℝ => t⁻¹)
    (Icc b.c b.d) (Icc b.a b.b)).trans (by rw [inv_interval b.hc b.hcd,inv_interval b.ha b.hab])

private theorem rectangle_payment {b : Rectangle} {k : ℝ} (hd : b.D+b.E ≤ 8)
    (h : ∀ y ∈ rectCarrier b, RegularAt b.D b.E y ∧
      k * penalty ((1-y.1-y.2)/y.2) ≤ lowerPenalty (b.c,b.a)) :
    k*(∫ y in rectCarrier b, pairKernel y.1 y.2 ∂volume.prod volume) ≤ b.payment := by
  let C := (1/2:ℝ)^(b.D+b.E)*lowerPenalty (b.c,b.a)
  have hs : IsCompact (rectCarrier b) := isCompact_Icc.prod isCompact_Icc
  have hf : ContinuousOn (fun y : ℝ × ℝ => y.1⁻¹*y.2⁻¹) (rectCarrier b) :=
    (continuous_fst.continuousOn.inv₀ (fun y hy => (b.hc.trans_le hy.1.1).ne')).mul
      (continuous_snd.continuousOn.inv₀ (fun y hy => (b.ha.trans_le hy.2.1).ne'))
  calc
    _ = ∫ y in rectCarrier b, k*pairKernel y.1 y.2 ∂volume.prod volume := (integral_const_mul ..).symm
    _ ≤ ∫ y in rectCarrier b, C*(y.1⁻¹*y.2⁻¹) ∂volume.prod volume := by
      apply setIntegral_mono_on (pairKernel_integrable.const_mul k).integrableOn
        ((continuousOn_const.mul hf).integrableOn_compact hs) hs.measurableSet
      intro y hy
      obtain ⟨hreg,hpen⟩ := h y hy
      have h1 := hreg.hsmall
      have h2 := h1.trans hreg.horder
      calc
        k*pairKernel y.1 y.2 =
            (k*penalty ((1-y.1-y.2)/y.2))*((1/2:ℝ)^(b.D+b.E)*y.1⁻¹*y.2⁻¹) := by
              rw [pairKernel,region_core hreg hd]; ring
        _ ≤ lowerPenalty (b.c,b.a)*((1/2:ℝ)^(b.D+b.E)*y.1⁻¹*y.2⁻¹) :=
            mul_le_mul_of_nonneg_right hpen (by positivity)
        _ = _ := by change _ = ((1/2:ℝ)^(b.D+b.E)*lowerPenalty (b.c,b.a))*(y.1⁻¹*y.2⁻¹); ring
    _ = _ := by
      rw [integral_const_mul,rectangle_weight]
      dsimp only [C,Rectangle.payment,Rectangle.mass,lowerPenalty]
      ring

/-- A square on which the local margin holds gives a single regular
rectangle paying at least the required fraction of its kernel integral. -/
theorem square_from_local {x : ℝ × ℝ} {r k m : ℝ} {D E : ℕ}
    (hr : 0 < r) (_hk : 0 < k) (hd : D+E ≤ 8)
    (hsite : ∀ y ∈ closedBall x r, RegularAt D E y ∧
      k * penalty ((1-y.1-y.2)/y.2) < m ∧ m < lowerPenalty y) :
    ∃ b : Rectangle, b.regular ∧ rectCarrier b = closedBall x r ∧
      k * (∫ y in closedBall x r, pairKernel y.1 y.2 ∂volume.prod volume) ≤ b.payment := by
  let a := x.2-r
  let b := x.2+r
  let c := x.1-r
  let d := x.1+r
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hcd : c ≤ d := by dsimp [c,d]; linarith
  have site (u v : ℝ) (hu : u ∈ Icc c d) (hv : v ∈ Icc a b) :=
    hsite (u,v) (by rw [closedBall_rect]; exact ⟨hu,hv⟩)
  have hll := site c a ⟨le_rfl,hcd⟩ ⟨le_rfl,hab⟩
  have hhh := site d b ⟨hcd,le_rfl⟩ ⟨hab,le_rfl⟩
  have hord := (site d a ⟨hcd,le_rfl⟩ ⟨le_rfl,hab⟩).1.horder
  let B : Rectangle := {
    a := a, b := b, c := c, d := d, D := D, E := E,
    ha := hll.1.hsmall.trans hll.1.horder, hab := hab, hc := hll.1.hsmall,
    hcd := hcd, horder := hord.le, hbox := by simpa only [add_comm] using hhh.1.hsum,
    hD := hll.1.hLD, hE := hll.1.hLE }
  have hcarrier : rectCarrier B = closedBall x r := (closedBall_rect x r).symm
  refine ⟨B, ⟨hord,hhh.1.hUD,hhh.1.hUE,?_⟩, hcarrier, ?_⟩
  · intro v hv u hu
    exact ⟨(site u v hu hv).1.hfirst, (site u v hu hv).1.hties⟩
  · rw [← hcarrier]
    apply rectangle_payment hd
    intro y hy
    have hh := hsite y (hcarrier ▸ hy)
    exact ⟨hh.1, (hh.2.1.trans hll.2.2).le⟩

end A081767StarGeometry
end

-- StarGeometry
section
/-! Finite, pairwise separated regular logarithmic rectangles exhaust the
certified largest-prime star correction in the original (smaller, larger)
prime coordinates. -/
namespace A081767StarGeometry

theorem geometricExhaustion : A081767PairModeBridge.geometricExhaustion :=
  geometricExhaustion_of_square square_from_local

end A081767StarGeometry
end

-- SubmissionRoot
section
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a081767.main) := by
  exact A081767Regular.disproof_of_geometry A081767StarGeometry.geometricExhaustion
end
