import OMAStatements.S_mo_152288

namespace OMA.MO152288

open Finset

private theorem norm_sum_union_lt_right {ι : Type*} [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℚ)
    (hbig : 1 < padicNorm p (∑ i ∈ s, f i))
    (hsmall : ∀ i ∈ t \ s, padicNorm p (f i) ≤ 1) :
    1 < padicNorm p (∑ i ∈ t, f i) := by
  have hrest : padicNorm p (∑ i ∈ t \ s, f i) ≤ 1 :=
    padicNorm.sum_le' hsmall zero_le_one
  have hlt := hrest.trans_lt hbig
  rw [← Finset.sum_sdiff hst, padicNorm.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le]
  exact hbig

private theorem norm_inv_nat_eq_pow {p d : ℕ} [Fact p.Prime] (hd : d ≠ 0) :
    padicNorm p (1 / (d : ℚ)) = (p : ℚ) ^ padicValNat p d := by
  have hq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [padicNorm.eq_zpow_of_nonzero (div_ne_zero one_ne_zero hq)]
  rw [one_div, padicValRat.inv, padicValRat.of_nat, neg_neg, zpow_natCast]

theorem sum_inv_ne_int_of_unique_val {ι : Type*} [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] {t : Finset ι} {u : ι} (hu : u ∈ t) (d : ι → ℕ)
    (hd : ∀ i ∈ t, d i ≠ 0) (hpos : 0 < padicValNat p (d u))
    (hmax : ∀ i ∈ t.erase u, padicValNat p (d i) < padicValNat p (d u)) :
    ¬ ∃ z : ℤ, ∑ i ∈ t, 1 / (d i : ℚ) = (z : ℚ) := by
  let f (i : ι) : ℚ := 1 / (d i : ℚ)
  let m := padicNorm p (f u)
  have hp : 1 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hmu : 1 < m := by
    dsimp [m, f]
    rw [norm_inv_nat_eq_pow (hd _ hu)]
    exact one_lt_pow₀ hp hpos.ne'
  have hrest : padicNorm p (∑ i ∈ t.erase u, f i) < m := by
    apply padicNorm.sum_lt' _ (zero_lt_one.trans hmu)
    intro i hi
    dsimp [m, f]
    rw [norm_inv_nat_eq_pow (hd i (mem_of_mem_erase hi)), norm_inv_nat_eq_pow (hd u hu)]
    exact pow_lt_pow_right₀ hp (hmax i hi)
  rintro ⟨z, hz⟩
  have ht : 1 < padicNorm p (∑ i ∈ t, f i) := by
    rw [← Finset.sum_erase_add _ f hu, padicNorm.add_eq_max_of_ne hrest.ne, max_eq_right hrest.le]
    exact hmu
  exact (not_lt_of_ge (padicNorm.of_int (p := p) z)) (by simpa only [f, hz] using ht)

theorem sum_inv_ne_int_of_unique_divisor {ι : Type*} [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] {t : Finset ι} {u : ι} (hu : u ∈ t) (d : ι → ℕ)
    (hd : ∀ i ∈ t, d i ≠ 0) (hdiv : p ∣ d u) (hother : ∀ i ∈ t.erase u, ¬ p ∣ d i) :
    ¬ ∃ z : ℤ, ∑ i ∈ t, 1 / (d i : ℚ) = (z : ℚ) := by
  have hpos : 0 < padicValNat p (d u) :=
    one_le_padicValNat_of_dvd (hd _ hu) hdiv
  refine sum_inv_ne_int_of_unique_val hu d hd hpos ?_
  intro i hi
  simpa only [padicValNat.eq_zero_of_not_dvd (hother i hi)] using hpos

theorem sum_inv_ne_int_of_two_divisors {ι : Type*} [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] {t : Finset ι} {u v : ι}
    (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) (d : ι → ℕ)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hdu : d u = p * x) (hdv : d v = p * y)
    (hxy : ¬ p ∣ x + y) (hother : ∀ i ∈ t \ {u, v}, ¬ p ∣ d i) :
    ¬ ∃ z : ℤ, ∑ i ∈ t, 1 / (d i : ℚ) = (z : ℚ) := by
  let f (i : ι) : ℚ := 1 / (d i : ℚ)
  have hs : ({u, v} : Finset ι) ⊆ t := by simp [insert_subset_iff, hu, hv]
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpair : (∑ i ∈ ({u, v} : Finset ι), f i) = ((x + y : ℕ) : ℚ) / (p * (x * y : ℕ) : ℕ) := by
    rw [Finset.sum_pair huv]
    dsimp [f]
    rw [hdu, hdv]
    push_cast
    field_simp
    ring
  have hbig : 1 < padicNorm p (∑ i ∈ ({u, v} : Finset ι), f i) := by
    rw [hpair, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 hxy]
    have hdenlt : padicNorm p (↑(p * (x * y)) : ℚ) < 1 :=
      (padicNorm.nat_lt_one_iff _).2 (dvd_mul_right p _)
    have hdenpos : 0 < padicNorm p (↑(p * (x * y)) : ℚ) := by
      apply lt_of_le_of_ne (padicNorm.nonneg _)
      exact (padicNorm.nonzero (by push_cast; exact mul_ne_zero hp0 (mul_ne_zero hxq hyq))).symm
    exact (one_lt_div₀ hdenpos).2 hdenlt
  have hsmall : ∀ i ∈ t \ ({u, v} : Finset ι), padicNorm p (f i) ≤ 1 := by
    intro i hi
    change padicNorm p (1 / (d i : ℚ)) ≤ 1
    rw [padicNorm.div, (padicNorm.nat_eq_one_iff _).2 (hother _ hi)]
    simp
  rintro ⟨z, hz⟩
  have hb := norm_sum_union_lt_right hs f hbig hsmall
  exact (not_lt_of_ge (padicNorm.of_int (p := p) z)) (by simpa only [f, hz] using hb)

end OMA.MO152288

namespace OMA.MO152288

open Finset

theorem odd_step {N a b : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : b % 2 = 1) :
    ¬ ∃ z : ℤ, ∑ i ∈ Finset.range N, 1 / ((a + b * i : ℕ) : ℚ) = (z : ℚ) := by
  let d (i : ℕ) : ℕ := a + b * i
  have hd (i : ℕ) : d i ≠ 0 := by dsimp [d]; omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e (i : ℕ) : ℕ := padicValNat 2 (d i)
  obtain ⟨u, hu, hmax⟩ := (range N).exists_max_image e
    (nonempty_range_iff.mpr (by omega))
  have hepos : 0 < e u := by
    have hdiv : ∃ i ∈ range N, 2 ∣ d i := by
      by_cases ha2 : a % 2 = 0
      · exact ⟨0, mem_range.mpr (by omega), Nat.dvd_iff_mod_eq_zero.mpr (by simpa [d])⟩
      · refine ⟨1, mem_range.mpr (by omega), Nat.dvd_iff_mod_eq_zero.mpr ?_⟩
        simp only [d, mul_one]
        omega
    obtain ⟨i, hi, hdiv⟩ := hdiv
    exact (one_le_padicValNat_of_dvd (hd _) hdiv).trans (hmax i hi)
  let D : ℕ := 2 ^ e u
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hcoprime : D.Coprime b := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hb)
  have hdiv (i : ℕ) (hi : e i = e u) : D ∣ d i :=
    (padicValNat_dvd_iff_le (hd i)).mpr hi.ge
  have hno_tie {i j : ℕ} (hij : i < j) (hj : j ∈ range N)
      (hei : e i = e u) (hej : e j = e u) : False := by
    have hsplit : d j = d i + b * (j - i) := by
      dsimp [d]
      conv_lhs => rw [show j = i + (j - i) by omega]
      ring
    have hsum : D ∣ d i + b * (j - i) := by
      rw [← hsplit]
      exact hdiv j hej
    have hdiff : D ∣ j - i :=
      hcoprime.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right (hdiv i hei)).mpr hsum)
    have hDle := Nat.le_of_dvd (by omega : 0 < j - i) hdiff
    have hmem : i + D ∈ range N := mem_range.mpr (by have := mem_range.mp hj; omega)
    obtain ⟨q, hq⟩ := hdiv i hei
    have hqodd : q % 2 = 1 := by
      by_contra! heven
      obtain ⟨r, hr⟩ := Nat.dvd_iff_mod_eq_zero.mpr (by omega : q % 2 = 0)
      have hpow : 2 ^ (e u + 1) ∣ d i := by
        refine ⟨r, ?_⟩
        rw [hq, hr, pow_succ]
        change D * (2 * r) = D * 2 * r
        ring
      have hle := (padicValNat_dvd_iff_le (hd i)).mp hpow
      change e u + 1 ≤ e i at hle
      omega
    obtain ⟨r, hr⟩ := Nat.dvd_iff_mod_eq_zero.mpr (by omega : (q + b) % 2 = 0)
    have hpow : 2 ^ (e u + 1) ∣ d (i + D) := by
      refine ⟨r, ?_⟩
      rw [pow_succ]
      change a + b * (i + D) = D * 2 * r
      calc
        a + b * (i + D) = d i + D * b := by dsimp [d]; ring
        _ = D * (q + b) := by rw [hq]; ring
        _ = D * 2 * r := by rw [hr]; ring
    have hle := (padicValNat_dvd_iff_le (hd (i + D))).mp hpow
    change e u + 1 ≤ e (i + D) at hle
    exact Nat.not_succ_le_self _ (hle.trans (hmax _ hmem))
  apply sum_inv_ne_int_of_unique_val hu d (fun i _ => hd i) hepos
  intro i hi
  change e i < e u
  have hile := hmax i (mem_of_mem_erase hi)
  refine lt_of_le_of_ne hile ?_
  intro heq
  rcases lt_or_gt_of_ne (ne_of_mem_erase hi) with hij | hij
  · exact hno_tie hij hu heq rfl
  · exact hno_tie hij (mem_of_mem_erase hi) rfl heq

end OMA.MO152288

namespace OMA.MO152288

open Finset

private def harmonicTail (i : ℕ) : ℚ :=
  if 2 ≤ i then 1 / i else 0

private theorem harmonic_tail_bound (n : ℕ) (hn : 15 ≤ n) :
    ∑ i ∈ range n, harmonicTail i ≤ (11 / 63 : ℚ) * ((n : ℚ) - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ, harmonicTail]
  | succ n hn ih =>
    have hnq : (15 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hnext : harmonicTail n ≤ (11 / 63 : ℚ) := by
      rw [harmonicTail, if_pos (by omega), div_le_iff₀ (by positivity)]
      linarith
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

private theorem reciprocal_lt_one_of_large_step
    {N a b : ℕ} (hN : 0 < N) (ha : 3 ≤ a) (hb : 4 ≤ b) (hlarge : N ≤ 3 * b + 2) :
    ∑ i ∈ range N, 1 / ((a + b * i : ℕ) : ℚ) < 1 := by
  let f (i : ℕ) : ℚ := 1 / ((a + b * i : ℕ) : ℚ)
  let f0 (i : ℕ) : ℚ := 1 / ((3 + 4 * i : ℕ) : ℚ)
  change ∑ i ∈ range N, f i < 1
  by_cases hn : 15 ≤ N
  · let g (i : ℕ) : ℚ :=
      (if i = 0 then 1 / 3 else 0) +
      (if i = 1 then 1 / 7 else 0) + harmonicTail i / b
    have hbq : 0 < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
    have hthird (i : ℕ) (hi : 2 ≤ i) : f i < g i := by
      have ha0 : 0 < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
      simp only [f, g, harmonicTail, if_pos hi, if_neg (by omega : i ≠ 0),
        if_neg (by omega : i ≠ 1), add_zero, zero_add, Nat.cast_add, Nat.cast_mul]
      rw [div_div, mul_comm (i : ℚ) (b : ℚ)]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hpoint (i : ℕ) : f i ≤ g i := by
      rcases lt_or_ge i 2 with h | h
      · interval_cases i
        · have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
          simpa [f, g, harmonicTail] using
            one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3) haq
        · have hsum : (7 : ℚ) ≤ (a : ℚ) + (b : ℚ) := by
            have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
            have hb4 : (4 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
            linarith
          simpa [f, g, harmonicTail] using
            one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 7) hsum
      · exact (hthird i h).le
    have hlt : (∑ i ∈ range N, f i) < ∑ i ∈ range N, g i :=
      Finset.sum_lt_sum (fun i _ => hpoint i) ⟨2, mem_range.mpr (by omega), hthird 2 (by norm_num)⟩
    have hg : (∑ i ∈ range N, g i) =
        1 / 3 + 1 / 7 + (∑ i ∈ range N, harmonicTail i) / (b : ℚ) := by
      have h0 : 0 ∈ range N := mem_range.mpr hN
      have h1 : 1 ∈ range N := mem_range.mpr (by omega)
      simp [g, Finset.sum_add_distrib, Finset.sum_div, h0, h1]
    apply hlt.trans_le
    rw [hg]
    have hscale : (N : ℚ) - 2 ≤ 3 * b := by
      have hq : (N : ℚ) ≤ 3 * b + 2 := by exact_mod_cast hlarge
      linarith
    have htail : (∑ i ∈ range N, harmonicTail i) / (b : ℚ) ≤ 11 / 21 := by
      rw [div_le_iff₀ hbq]
      apply (harmonic_tail_bound N hn).trans
      linarith
    linarith
  · have hp (i : ℕ) : f i ≤ f0 i := by
      have hden : 3 + 4 * i ≤ a + b * i :=
        Nat.add_le_add ha (Nat.mul_le_mul_right i hb)
      have hpos : (0 : ℚ) < ((3 + 4 * i : ℕ) : ℚ) := by positivity
      exact one_div_le_one_div_of_le hpos (by exact_mod_cast hden)
    calc
      (∑ i ∈ range N, f i) ≤ ∑ i ∈ range N, f0 i := sum_le_sum (fun i _ => hp i)
      _ ≤ ∑ i ∈ range 14, f0 i := by
        have hsub : range N ⊆ range 14 := range_subset_range.mpr (by omega)
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _
        dsimp [f0]
        positivity
      _ < 1 := by norm_num [f0, Finset.sum_range_succ]

theorem large_even {N a b : ℕ} (hN : 0 < N) (ha : 3 ≤ a) (hb : 4 ≤ b)
    (hlarge : N ≤ 3 * b + 2) :
    ¬ ∃ z : ℤ, ∑ i ∈ range N, 1 / ((a + b * i : ℕ) : ℚ) = (z : ℚ) := by
  rintro ⟨z, hz⟩
  have hpos : (0 : ℚ) < ∑ i ∈ range N, 1 / ((a + b * i : ℕ) : ℚ) := by
    apply sum_pos _ (nonempty_range_iff.mpr hN.ne')
    intro i _
    positivity
  have hlt := reciprocal_lt_one_of_large_step hN ha hb hlarge
  rw [hz] at hpos hlt
  have hzpos : 0 < z := by exact_mod_cast hpos
  have hzlt : z < 1 := by exact_mod_cast hlt
  omega

end OMA.MO152288

namespace OMA.MO152288

open Finset

def reciprocalSum (N a b : ℕ) : ℚ :=
  ∑ i ∈ range N, 1 / ((a + b * i : ℕ) : ℚ)

theorem single_not_int {a b : ℕ} (ha : 2 ≤ a) :
    ¬ ∃ z : ℤ, reciprocalSum 1 a b = (z : ℚ) := by
  rintro ⟨z, hz⟩
  simp [reciprocalSum] at hz
  have haq : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have hpos : 0 < (a : ℚ)⁻¹ := by positivity
  have hlt : (a : ℚ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).2 (by linarith)
  rw [hz] at hpos hlt
  have hzpos : 0 < z := by exact_mod_cast hpos
  have hzlt : z < 1 := by exact_mod_cast hlt
  omega

theorem first_lt_length_of_int {N a b : ℕ} (hN : 2 ≤ N) (ha : 2 ≤ a) (hb : 0 < b)
    {z : ℤ} (hz : reciprocalSum N a b = (z : ℚ)) : a < N := by
  have haq : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  let f (i : ℕ) : ℚ := 1 / ((a + b * i : ℕ) : ℚ)
  have hapos : (0 : ℚ) < (a : ℚ) := by linarith
  have hpos : 0 < reciprocalSum N a b := by
    apply sum_pos _ (nonempty_range_iff.mpr (by omega))
    intro i _
    positivity
  have hpoint (i : ℕ) : f i ≤ 1 / (a : ℚ) := by
    have hden : a ≤ a + b * i := Nat.le_add_right _ _
    exact one_div_le_one_div_of_le hapos (by exact_mod_cast hden)
  have hpoint1 : f 1 < 1 / (a : ℚ) := by
    have hden : a < a + b * 1 := by simpa using hb
    exact one_div_lt_one_div_of_lt hapos (by exact_mod_cast hden)
  have hbound : reciprocalSum N a b < (N : ℚ) / a := by
    calc
      reciprocalSum N a b = ∑ i ∈ range N, f i := rfl
      _ < ∑ _i ∈ range N, (1 / (a : ℚ)) :=
        sum_lt_sum (fun i _ => hpoint i) ⟨1, mem_range.mpr (by omega), hpoint1⟩
      _ = (N : ℚ) / a := by simp [div_eq_mul_inv]
  rw [hz] at hpos hbound
  have hzpos : 0 < z := by exact_mod_cast hpos
  have hz1 : 1 ≤ z := by omega
  have hzq : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz1
  have hnq : (a : ℚ) < N := by
    simpa only [one_mul] using (lt_div_iff₀ hapos).mp (hzq.trans_lt hbound)
  exact_mod_cast hnq

theorem reduce_to_coprime
    (core : ∀ {N a b : ℕ}, 2 ≤ N → 2 ≤ a → 0 < b → a.Coprime b →
      ¬ ∃ z : ℤ, reciprocalSum N a b = (z : ℚ))
    {N a b : ℕ} (hN : 0 < N) (ha : 2 ≤ a) (hb : 0 < b) :
    ¬ ∃ z : ℤ, reciprocalSum N a b = (z : ℚ) := by
  by_cases hone : N = 1
  · subst N
    exact single_not_int ha
  have hN2 : 2 ≤ N := by omega
  let d := Nat.gcd a b
  let A := a / d
  let B := b / d
  have hd : 0 < d := (Nat.gcd_ne_zero_right hb.ne').bot_lt
  have hda : d * A = a := by
    simpa only [A, mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hdb : d * B = b := by
    simpa only [B, mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hA : 0 < A := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hda
    omega
  have hB : 0 < B := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hdb
    omega
  have hcoprime : A.Coprime B := Nat.coprime_div_gcd_div_gcd hd
  have hscale : reciprocalSum N A B = (d : ℚ) * reciprocalSum N a b := by
    unfold reciprocalSum
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have hdi : a + b * i = d * (A + B * i) := by rw [mul_add, ← mul_assoc, hda, hdb]
    rw [hdi]
    push_cast
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hpos : 0 < (A : ℚ) := by exact_mod_cast hA
    have hden : (A : ℚ) + (B : ℚ) * i ≠ 0 := by positivity
    field_simp
  rintro ⟨z, hz⟩
  have hint : reciprocalSum N A B = ((d : ℤ) * z : ℤ) := by
    rw [hscale, hz]
    push_cast
    rfl
  by_cases hA2 : 2 ≤ A
  · exact core hN2 hA2 hB hcoprime ⟨(d : ℤ) * z, hint⟩
  have hA1 : A = 1 := by omega
  have htail : reciprocalSum (N - 1) (A + B) B + 1 = reciprocalSum N A B := by
    unfold reciprocalSum
    conv_rhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
    have htranslate (i : ℕ) : A + B * (i + 1) = (A + B) + B * i := by ring
    simp only [htranslate, mul_zero, add_zero]
    simp [hA1]
  have htailint : reciprocalSum (N - 1) (A + B) B = ((d : ℤ) * z - 1 : ℤ) := by
    rw [hint] at htail
    rw [Int.cast_sub, Int.cast_one]
    exact eq_sub_of_add_eq htail
  have hAB2 : 2 ≤ A + B := by omega
  have hABcoprime : (A + B).Coprime B := by simpa using hcoprime
  by_cases hN1 : N - 1 = 1
  · rw [hN1] at htailint
    exact single_not_int hAB2 ⟨(d : ℤ) * z - 1, htailint⟩
  · exact core (by omega) hAB2 hB hABcoprime ⟨(d : ℤ) * z - 1, htailint⟩

theorem sum_Icc_eq_reciprocalSum (N m k : ℕ) :
    ∑ j ∈ Icc 1 N, (1 : ℚ) / ((k : ℚ) + m * (j : ℚ)) = reciprocalSum N (k + m) m := by
  unfold reciprocalSum
  refine sum_bij' (fun j _ => j - 1) (fun i _ => i + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc] at hj
    exact mem_range.mpr (by omega)
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Icc.mpr (by omega)
  · intro j hj
    simp only [mem_Icc] at hj
    omega
  · intro i hi
    omega
  · intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hsub : (↑(j - 1) : ℚ) = (j : ℚ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    simp only [Nat.cast_add, Nat.cast_mul, hsub]
    congr 1
    ring

end OMA.MO152288

namespace OMA.MO152288

open Finset

private theorem small_two {N a : ℕ} (ha : 3 ≤ a) (haodd : a % 2 = 1)
    (haN : a < N) :
    ¬ ∃ z : ℤ, ∑ i ∈ range N, 1 / ((a + 2 * i : ℕ) : ℚ) = (z : ℚ) := by
  obtain ⟨p, hp, hpN, hp₂N⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  let u := (p - a) / 2
  have hu_eq : a + 2 * u = p := by dsimp [u]; omega
  have hu : u ∈ range N := mem_range.mpr (by omega)
  refine sum_inv_ne_int_of_unique_divisor (p := p) hu (fun i => a + 2 * i)
    (fun i _ => by omega) (by rw [hu_eq]) ?_
  intro i hi hdiv
  have hiN := mem_range.mp (mem_of_mem_erase hi)
  have hiu := ne_of_mem_erase hi
  obtain ⟨k, hk⟩ := hdiv
  change a + 2 * i = p * k at hk
  have hk0 : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at hk
    omega
  have hk3 : k < 3 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left p h
    omega
  have hk1 : k = 1 := by
    interval_cases k <;> omega
  simp [hk1] at hk
  exact hiu (by omega)

private theorem prime_residue {a b p : ℕ} (hp : p.Prime) (hb : 0 < b) (hbp : b < p) :
    ∃ u < p, ∀ i : ℕ, p ∣ a + b * i ↔ i % p = u := by
  let : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hd => (not_le_of_gt hbp) (Nat.le_of_dvd hb hd)
  let z : ZMod p := -(a : ZMod p) / (b : ZMod p)
  refine ⟨z.val, z.val_lt, fun i => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul,
    ← ZMod.val_natCast]
  constructor
  · intro h
    have he : (i : ZMod p) = z := by
      apply (eq_div_iff hb0).2
      linear_combination h
    rw [he]
  · intro h
    have he : (i : ZMod p) = z := by
      rw [← ZMod.natCast_zmod_val (i : ZMod p), h, ZMod.natCast_zmod_val]
    have hh := (eq_div_iff hb0).1 he
    linear_combination hh

theorem small_even {N a b : ℕ} (ha : 3 ≤ a) (haodd : a % 2 = 1) (hb : 0 < b)
    (hbeven : b % 2 = 0) (_hab : a.Coprime b) (haN : a < N)
    (hsmall : b = 2 ∨ 3 * b + 3 ≤ N) :
    ¬ ∃ z : ℤ, ∑ i ∈ range N, 1 / ((a + b * i : ℕ) : ℚ) = (z : ℚ) := by
  rcases hsmall with rfl | hsmall
  · exact small_two ha haodd haN
  obtain ⟨p, hp, hpHalf, hpLe⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hbp : b < p := by omega
  have hpN : p ≤ N := by omega
  have hNpp : N < 2 * p := by omega
  have hpodd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  obtain ⟨u, hup, hu_res⟩ := prime_residue (a := a) hp hb hbp
  let d (i : ℕ) := a + b * i
  have hu : u ∈ range N := mem_range.mpr (hup.trans_le hpN)
  have hdu : p ∣ d u := (hu_res u).2 (Nat.mod_eq_of_lt hup)
  have hd : ∀ i ∈ range N, d i ≠ 0 := fun i _ => by dsimp [d]; omega
  have hcases (i : ℕ) (hi : i ∈ range N) (hdi : p ∣ d i) :
      i = u ∨ i = u + p := by
    have his := mem_range.mp hi
    have hmod := (hu_res i).1 hdi
    have hdiv := Nat.mod_add_div i p
    rw [hmod] at hdiv
    have hquot : i / p < 2 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p h
      omega
    have hq : i / p = 0 ∨ i / p = 1 := by
      rcases Nat.eq_zero_or_pos (i / p) with hz | hpos
      · exact Or.inl hz
      · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hquot) hpos)
    rcases hq with h | h <;> simp [h] at hdiv <;> omega
  by_cases hvN : u + p < N
  · obtain ⟨x, hx⟩ := hdu
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hd u hu (by simpa using hx)
    have hdx : d (u + p) = p * (x + b) := by
      dsimp [d] at hx ⊢
      nlinarith
    have hu_lt_p : u < p := hup
    have hmul := Nat.mul_lt_mul_of_pos_left hu_lt_p hb
    have hxb : x < b + 2 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p h
      dsimp [d] at hx
      nlinarith
    have hndvd : ¬ p ∣ x + (x + b) := by
      rintro ⟨k, hk⟩
      have hk0 : 0 < k := by
        by_contra! h
        have hz : k = 0 := by omega
        simp [hz] at hk
        omega
      have hk2 : k < 2 := by
        by_contra! h
        have hm := Nat.mul_le_mul_left p h
        omega
      have hk1 : k = 1 := by omega
      simp [hk1] at hk
      omega
    refine sum_inv_ne_int_of_two_divisors (p := p) hu (mem_range.mpr hvN)
      (by omega) d hx0 (by omega) hx hdx hndvd ?_
    intro i hi hdi
    obtain ⟨hir, hin⟩ := mem_sdiff.mp hi
    rcases hcases i hir hdi with rfl | rfl <;> exact hin (by simp)
  · refine sum_inv_ne_int_of_unique_divisor (p := p) hu d hd hdu ?_
    intro i hi hdi
    have hir := mem_of_mem_erase hi
    rcases hcases i hir hdi with h | h
    · exact (ne_of_mem_erase hi) h
    · exact hvN (h ▸ mem_range.mp hir)

end OMA.MO152288

namespace OMA.MO152288

private theorem coprime_progression {N a b : ℕ} (hN : 2 ≤ N) (ha : 2 ≤ a)
    (hb : 0 < b) (hab : a.Coprime b) :
    ¬ ∃ z : ℤ, reciprocalSum N a b = (z : ℚ) := by
  by_cases hbeven : b % 2 = 0
  · have haodd : a % 2 = 1 := by
      by_contra! h
      have hdiv : 2 ∣ Nat.gcd a b := Nat.dvd_gcd
        (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (Nat.dvd_iff_mod_eq_zero.mpr hbeven)
      change Nat.gcd a b = 1 at hab
      rw [hab] at hdiv
      norm_num at hdiv
    have ha3 : 3 ≤ a := by omega
    by_cases hsmall : b = 2 ∨ 3 * b + 3 ≤ N
    · rintro ⟨z, hz⟩
      have haN : a < N := first_lt_length_of_int hN ha hb hz
      exact small_even ha3 haodd hb hbeven hab haN hsmall ⟨z, hz⟩
    · have hb4 : 4 ≤ b := by omega
      exact large_even (by omega) ha3 hb4 (by omega)
  · exact odd_step hN (by omega) (by omega)

end OMA.MO152288

/-- The reciprocal sums are nonintegral. The proof follows Henry Cohn's answer
at https://mathoverflow.net/a/152296, with a separate Bertrand argument when
the step is two. -/
theorem OMA.solution : type_of% @OMA.S_mo_152288.main := by
  intro n m k hn hm hk
  rw [OMA.MO152288.sum_Icc_eq_reciprocalSum]
  exact OMA.MO152288.reduce_to_coprime OMA.MO152288.coprime_progression hn (by omega) hm
