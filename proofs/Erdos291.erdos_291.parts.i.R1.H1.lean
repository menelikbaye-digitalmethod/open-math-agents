import OMAReductions.R_Erdos291_erdos_291_parts_i_R1

-- Step Erdos291.erdos_291.parts.i.R1.H1: hypothesis H1 of reduction Erdos291.erdos_291.parts.i.R1
-- Credit: @ehsanmok
-- Lemmas OMA.steiner and OMA.numDvd reuse the merged proof of Erdos291.erdos_291.variants.steinerberger_generalization (by Value-DD).

open Finset

theorem OMA.numDvd {p D S : ℕ} (hp : p.Prime) (hD : ¬ p ∣ D) {r : ℚ}
    (hr : r = (S : ℚ) / D) : (p ∣ S) ↔ (p : ℤ) ∣ r.num := by
  obtain ⟨c, hc, hc'⟩ := Rat.num_den_mk (n := S) (d := D)
    (Nat.cast_ne_zero.2 fun h => hD (h.symm ▸ dvd_zero p)) (by simpa [Rat.divInt_eq_div] using hr)
  rw [← Int.natCast_dvd_natCast, hc, (Nat.prime_iff_prime_int.mp hp).dvd_mul, or_iff_right]
  exact fun h => hD (by exact_mod_cast (show (p : ℤ) ∣ D from hc'.symm ▸ dvd_mul_of_dvd_left h _))

theorem OMA.steiner (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ Nat.gcd (Erdos291.a n) (Erdos291.L n) ↔
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (1 : ℚ) / i).num := by
  let e := Nat.log p n
  let b := p ^ e
  let J := Icc 1 (n / b)
  let L := Erdos291.L n
  let D := L / b
  change p ∣ Nat.gcd (Erdos291.a n) L ↔ (p : ℤ) ∣ (∑ j ∈ J, (1 : ℚ) / j).num
  have hb0 : 0 < b := pow_pos hp.pos _
  have hlcm (j : ℕ) (hj : j ∈ Icc 1 n) : j ∣ L := dvd_lcm (f := id) hj
  have hL0 : L ≠ 0 := Nat.lcmUpto_ne_zero n
  have he : L.factorization p = e := Nat.factorization_lcmUpto n hp
  have hD : ¬ p ∣ D := by have := Nat.not_dvd_ordCompl hp hL0; rwa [he] at this
  have hm (j : ℕ) (hj : j ∈ J) : b * j ∈ Icc 1 n := by
    have := mem_Icc.1 hj
    exact mem_Icc.2 ⟨Nat.mul_pos hb0 this.1, (Nat.mul_le_mul_left b this.2).trans (Nat.mul_div_le n b)⟩
  have hdiv (t : ℕ) (ht : t ∈ Icc 1 n \ J.image (b * ·)) : p ∣ L / t := by
    obtain ⟨ht, hB⟩ := mem_sdiff.1 ht
    have h := mem_Icc.1 ht
    have hLt := hlcm t ht
    rw [hp.dvd_iff_one_le_factorization ((Nat.div_pos (Nat.le_of_dvd (by omega) hLt) (by omega)).ne'),
      Nat.factorization_div hLt, Finsupp.coe_tsub, Pi.sub_apply, he]
    by_contra! hc
    obtain ⟨j, rfl⟩ := (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega : e ≤ t.factorization p)
    exact hB (mem_image.2 ⟨j, mem_Icc.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h),
      (Nat.le_div_iff_mul_le hb0).2 (by rw [mul_comm]; exact h.2)⟩, rfl⟩)
  have hrat : (∑ j ∈ J, (1 : ℚ) / j) = ((∑ j ∈ J, D / j : ℕ) : ℚ) / D := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 fun h => hD (h.symm ▸ dvd_zero p) : (D : ℚ) ≠ 0), sum_mul]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_div (Nat.dvd_div_of_mul_dvd (hlcm _ (hm j hj)) : j ∣ D)
      (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hj).1))]
    ring
  rw [Nat.dvd_gcd_iff, and_iff_left (hlcm p (mem_Icc.2 ⟨hp.pos, hpn⟩)), ← OMA.numDvd hp hD hrat]
  change p ∣ ∑ t ∈ Icc 1 n, L / t ↔ _
  rw [← sum_sdiff (image_subset_iff.2 hm), sum_image]
  · simp only [D, Nat.div_div_eq_div_mul]
    exact Nat.dvd_add_right (Finset.dvd_sum hdiv : p ∣ ∑ t ∈ _, L / t)
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hb0

theorem OMA.solution : OMA.R_Erdos291_erdos_291_parts_i_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  obtain ⟨n, hbn, hn1, hn⟩ := h (b + 1)
  refine ⟨n, ?_, by omega⟩
  change Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpL : p ∣ Erdos291.L n := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpn : p ≤ n := by
    by_contra hlt
    have he : (Erdos291.L n).factorization p = Nat.log p n := Nat.factorization_lcmUpto n hp
    have h1 : 1 ≤ Nat.log p n :=
      le_of_le_of_eq ((hp.dvd_iff_one_le_factorization (Nat.lcmUpto_ne_zero n)).1 hpL) he
    rw [Nat.log_of_lt (by omega)] at h1
    omega
  have key := (OMA.steiner n p hp hpn).1 hpg
  refine hn p hp hpn ?_
  change p ∣ ∑ j ∈ Icc 1 (n / p ^ Nat.log p n), (n / p ^ Nat.log p n).factorial / j
  obtain ⟨d, hd⟩ : ∃ d, d = n / p ^ Nat.log p n := ⟨_, rfl⟩
  rw [← hd] at key ⊢
  have hdp : d < p := by
    rw [hd]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self hp.one_lt n
  have hD : ¬ p ∣ d.factorial := fun hh => by
    have := (hp.dvd_factorial).1 hh
    omega
  refine (OMA.numDvd hp hD ?_).2 key
  rw [eq_div_iff (Nat.cast_ne_zero.2 d.factorial_ne_zero), sum_mul]
  push_cast
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_Icc.1 hj
  rw [Nat.cast_div (Nat.dvd_factorial hj'.1 hj'.2) (Nat.cast_ne_zero.2 (by omega))]
  field_simp
