import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1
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

theorem theta
    (hyp : ∃ C₁ C₂ X₀ : ℕ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ ∀ x ≥ X₀,
      x ≤ C₁ * Nat.log 2 x * ((Finset.Icc 1 x).filter (fun n =>
        ∀ p ∈ Finset.Icc 1 n, p.Prime →
          ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
            (n / p ^ Nat.log p n).factorial / i)).card ∧
      Nat.log 2 x * ((Finset.Icc 1 x).filter (fun n =>
        ∀ p ∈ Finset.Icc 1 n, p.Prime →
          ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
            (n / p ^ Nat.log p n).factorial / i)).card ≤ C₂ * x) :
    Asymptotics.IsTheta Filter.atTop
      (fun x : ℕ ↦
        ((((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card : ℝ)))
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) := by
  obtain ⟨C₁, C₂, X₀, _, _, h⟩ := hyp
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hk_le : ∀ x : ℕ, 1 ≤ x → (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
    intro x hx
    have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Nat.cast_pow, Real.log_pow] at h3
    push_cast at h3
    linarith
  have hk_gt : ∀ x : ℕ, 1 ≤ x → Real.log x < ((Nat.log 2 x : ℝ) + 1) * Real.log 2 := by
    intro x hx
    have h1 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have h2 : (x : ℝ) < ((2 ^ (Nat.log 2 x + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := Real.log_lt_log (by exact_mod_cast hx) h2
    rw [Nat.cast_pow, Real.log_pow] at h3
    push_cast at h3
    linarith
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * Real.log 2 * C₂, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨max X₀ 2, fun x hx => ?_⟩
    have hx2 : 2 ≤ x := le_of_max_le_right hx
    obtain ⟨_, hup⟩ := h x (le_of_max_le_left hx)
    rw [← card_eq x] at hup
    set c := ((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card
    have hx1 : (1 : ℝ) < x := by exact_mod_cast hx2
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hk1 : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by simpa using hx2)
    have hk1' : (1 : ℝ) ≤ Nat.log 2 x := by exact_mod_cast hk1
    rw [Real.norm_natCast, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlogx.le)]
    have hup' : (Nat.log 2 x : ℝ) * c ≤ C₂ * x := by exact_mod_cast hup
    have hgt := hk_gt x (by omega)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hlx : Real.log x ≤ 2 * (Nat.log 2 x : ℝ) * Real.log 2 := by nlinarith
    rw [mul_div_assoc', le_div_iff₀ hlogx]
    calc (c : ℝ) * Real.log x ≤ c * (2 * (Nat.log 2 x : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlx hc0
      _ = 2 * Real.log 2 * ((Nat.log 2 x : ℝ) * c) := by ring
      _ ≤ 2 * Real.log 2 * (C₂ * x) := mul_le_mul_of_nonneg_left hup' (by positivity)
      _ = 2 * Real.log 2 * C₂ * x := by ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C₁ / Real.log 2, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨max X₀ 2, fun x hx => ?_⟩
    have hx2 : 2 ≤ x := le_of_max_le_right hx
    obtain ⟨hlow, _⟩ := h x (le_of_max_le_left hx)
    rw [← card_eq x] at hlow
    set c := ((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card
    have hx1 : (1 : ℝ) < x := by exact_mod_cast hx2
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hlow' : (x : ℝ) ≤ C₁ * Nat.log 2 x * c := by exact_mod_cast hlow
    have hle := hk_le x (by omega)
    have hk' : (Nat.log 2 x : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; exact hle
    rw [Real.norm_natCast, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlogx.le),
      div_le_iff₀ hlogx]
    calc (x : ℝ) ≤ C₁ * Nat.log 2 x * c := hlow'
      _ ≤ C₁ * (Real.log x / Real.log 2) * c := by gcongr
      _ = C₁ / Real.log 2 * c * Real.log x := by ring

end A9E291

theorem OMA.solution : OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1.H1 :=
  A9E291.theta
