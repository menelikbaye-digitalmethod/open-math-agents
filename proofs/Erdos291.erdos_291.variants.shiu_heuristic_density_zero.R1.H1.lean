import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1
import Mathlib

namespace A9E291

open Finset

theorem numDvd {p D S : ℕ} (hp : p.Prime) (hD : ¬ p ∣ D) {r : ℚ}
    (hr : r = (S : ℚ) / D) : (p ∣ S) ↔ (p : ℤ) ∣ r.num := by
  obtain ⟨c, hc, hc'⟩ := Rat.num_den_mk (n := S) (d := D)
    (Nat.cast_ne_zero.2 fun h => hD (h.symm ▸ dvd_zero p)) (by simpa [Rat.divInt_eq_div] using hr)
  rw [← Int.natCast_dvd_natCast, hc, (Nat.prime_iff_prime_int.mp hp).dvd_mul, or_iff_right]
  exact fun h => hD (by exact_mod_cast (show (p : ℤ) ∣ D from hc'.symm ▸ dvd_mul_of_dvd_left h _))

theorem stein (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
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
  rw [Nat.dvd_gcd_iff, and_iff_left (hlcm p (mem_Icc.2 ⟨hp.pos, hpn⟩)), ← numDvd hp hD hrat]
  change p ∣ ∑ t ∈ Icc 1 n, L / t ↔ _
  rw [← sum_sdiff (image_subset_iff.2 hm), sum_image]
  · simp only [D, Nat.div_div_eq_div_mul]
    exact Nat.dvd_add_right (Finset.dvd_sum hdiv : p ∣ ∑ t ∈ _, L / t)
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hb0

theorem fact_iff (p k : ℕ) (hp : p.Prime) (hk : k < p) :
    p ∣ ∑ i ∈ Finset.Icc 1 k, k.factorial / i ↔
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num := by
  have hD : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]
    omega
  apply numDvd hp hD
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [eq_div_iff hk0, sum_mul]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Icc.1 hi
  rw [Nat.cast_div (Nat.dvd_factorial hi'.1 hi'.2) (Nat.cast_ne_zero.2 (by omega))]
  have : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

theorem digit_lt (n p : ℕ) (hp : p.Prime) : n / p ^ Nat.log p n < p := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_succ']
  exact Nat.lt_pow_succ_log_self hp.one_lt n

theorem gcd_one_iff (n : ℕ) :
    Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1 ↔
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i := by
  constructor
  · intro h p hpI hp hdvd
    have hpn : p ≤ n := (mem_Icc.1 hpI).2
    rw [fact_iff p _ hp (digit_lt n p hp), ← stein n p hp hpn, h] at hdvd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hdvd)
  · intro h
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpL : p ∣ Erdos291.L n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hLf : Erdos291.L n ∣ n.factorial := by
      unfold Erdos291.L
      apply Finset.lcm_dvd
      intro i hi
      have := mem_Icc.1 hi
      exact Nat.dvd_factorial this.1 this.2
    have hpn : p ≤ n := (hp.dvd_factorial).mp (hpL.trans hLf)
    apply h p (mem_Icc.2 ⟨hp.one_lt.le, hpn⟩) hp
    rw [fact_iff p _ hp (digit_lt n p hp), ← stein n p hp hpn]
    exact hpd

theorem card_eq (x : ℕ) :
    ((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card =
      ((Finset.Icc 1 x).filter (fun n =>
        ∀ p ∈ Finset.Icc 1 n, p.Prime →
          ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
            (n / p ^ Nat.log p n).factorial / i)).card := by
  congr 1
  ext n
  simp only [Finset.mem_filter]
  rw [gcd_one_iff n]

end A9E291

namespace A9E291

theorem density
    (hyp : ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      M * ((Finset.Icc 1 N).filter (fun n =>
        ∀ p ∈ Finset.Icc 1 n, p.Prime →
          ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
            (n / p ^ Nat.log p n).factorial / i)).card ≤ N) :
    Filter.Tendsto (fun N : ℕ ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card : ℝ) /
        (N : ℝ))) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℕ := ⌈1 / ε⌉₊ + 1 with hMdef
  have hMε : 1 / ε < (M : ℝ) := by
    rw [hMdef]; push_cast; linarith [Nat.le_ceil (1 / ε)]
  have hMpos : (0 : ℝ) < M := by positivity
  obtain ⟨N₀, hN⟩ := hyp M (by omega)
  refine ⟨max N₀ 1, fun N hN' => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN'
  have hb := hN N (le_of_max_le_left hN')
  rw [← card_eq N] at hb
  set c := ((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card
  have hb' : (M : ℝ) * c ≤ N := by exact_mod_cast hb
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  have h1 : 1 < ε * M := by rw [div_lt_iff₀ hε] at hMε; linarith
  have h2 : (c : ℝ) ≤ N / M := by rw [le_div_iff₀ hMpos]; linarith
  have h3 : (N : ℝ) / M < ε * N := by
    rw [div_lt_iff₀ hMpos]
    nlinarith
  linarith

end A9E291

theorem OMA.solution : OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1.H1 :=
  A9E291.density
