import OMAStatements.S_oeis_a309696
import Mathlib

namespace OMA.A309696Proof

open OMA.S_oeis_a309696

/-- If `q = a / b` in `ℚ` with `b : ℕ`, `b ≠ 0`, and `Nat.Coprime b M`, then
`(M : ℤ) ∣ q.num ↔ (M : ℤ) ∣ a`. -/
private lemma dvd_rat_num_iff {q : ℚ} {a : ℤ} {b M : ℕ}
    (hb : b ≠ 0) (hcop : Nat.Coprime b M) (hq : q = (a : ℚ) / (b : ℚ)) :
    (M : ℤ) ∣ q.num ↔ (M : ℤ) ∣ a := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    field_simp at h1
    linarith
  have hmul : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmulQ
  -- Since gcd(q.num.natAbs, q.den) = 1 and q.den ∣ q.num * b, we have q.den ∣ b.
  have hd_dvd_b : q.den ∣ b := by
    have hd_dvd_mul : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
    have hnat : q.den ∣ q.num.natAbs * b := by
      have h1 : ((q.den : ℤ) ∣ (q.num * (b : ℤ))) := hd_dvd_mul
      rw [← Int.natAbs_dvd_natAbs] at h1
      simpa [Int.natAbs_mul] using h1
    exact (q.reduced.symm).dvd_of_dvd_mul_left hnat
  have hcop_den : Nat.Coprime q.den M := hcop.coprime_dvd_left hd_dvd_b
  have hcop_bZ : IsCoprime (M : ℤ) (b : ℤ) :=
    (Int.isCoprime_iff_gcd_eq_one).mpr (by simpa [Nat.coprime_comm] using hcop)
  have hcop_dZ : IsCoprime (M : ℤ) (q.den : ℤ) :=
    (Int.isCoprime_iff_gcd_eq_one).mpr (by simpa [Nat.coprime_comm] using hcop_den)
  constructor
  · intro hM
    have h1 : (M : ℤ) ∣ a * (q.den : ℤ) := by
      rw [← hmul]; exact dvd_mul_of_dvd_left hM _
    exact hcop_dZ.dvd_of_dvd_mul_right h1
  · intro hM
    have h1 : (M : ℤ) ∣ q.num * (b : ℤ) := by
      rw [hmul]; exact dvd_mul_of_dvd_left hM _
    exact hcop_bZ.dvd_of_dvd_mul_right h1

private lemma coprime_sub_iff {m k : ℕ} (hk : k ≤ m) :
    Nat.Coprime (m - k) m ↔ Nat.Coprime k m := by
  obtain ⟨r, hr⟩ : ∃ r, m = r + k := ⟨m - k, by omega⟩
  have hsub : m - k = r := by omega
  rw [hsub, hr, Nat.coprime_self_add_right, Nat.coprime_add_self_right, Nat.coprime_comm]

/-- Pairing `k` and `m - k` for `m ≥ 3` yields the exact identity
`2 * coprimeHarmonic m 1 + m * coprimeHarmonic m 2 = m^3 * ∑_{1 ≤ k ≤ (m-1)/2, gcd(k,m)=1} 1/(k^2*(m-k)^2)`. -/
private lemma harmonic_pairing {m : ℕ} (hm : 3 ≤ m) :
    2 * coprimeHarmonic m 1 + (m : ℚ) * coprimeHarmonic m 2 =
      (m : ℚ) ^ 3 * ∑ k ∈ (Finset.Icc 1 ((m - 1) / 2)).filter (fun k => Nat.Coprime k m),
        (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2) := by
  let S := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  let H := (Finset.Icc 1 ((m - 1) / 2)).filter (fun k => Nat.Coprime k m)
  have hmk_cop : ∀ k : ℕ, k ≤ m → (Nat.Coprime (m - k) m ↔ Nat.Coprime k m) :=
    fun k hk => coprime_sub_iff hk
  have hlt_m : ∀ k ∈ S, k < m := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    by_contra hge
    have hkm : k = m := by omega
    rw [hkm, Nat.coprime_self] at hk
    omega
  have hne_half : ∀ k ∈ S, 2 * k ≠ m := by
    intro k hk h2
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hdvd : k ∣ m := ⟨2, by omega⟩
    have hk1 : k = 1 := Nat.eq_one_of_dvd_coprimes hk.2 (dvd_refl k) hdvd
    omega
  have hdisj : Disjoint H (H.image (fun k => m - k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter, Finset.mem_Icc] at hx1
    rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hy
    omega
  have hunion : S = H ∪ H.image (fun k => m - k) := by
    ext x
    simp only [S, H, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hx1, hxm⟩, hcop⟩
      have hxlt : x < m := hlt_m x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxm⟩, hcop⟩)
      have hxne : 2 * x ≠ m := hne_half x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxm⟩, hcop⟩)
      by_cases hle : x ≤ (m - 1) / 2
      · exact Or.inl ⟨⟨hx1, hle⟩, hcop⟩
      · refine Or.inr ⟨m - x, ⟨⟨by omega, by omega⟩, (hmk_cop x hxm).mpr hcop⟩, by omega⟩
    · rintro (⟨⟨hx1, hx2⟩, hcop⟩ | ⟨y, ⟨⟨hy1, hy2⟩, hcop⟩, rfl⟩)
      · exact ⟨⟨hx1, by omega⟩, hcop⟩
      · exact ⟨⟨by omega, by omega⟩, (hmk_cop y (by omega)).mpr hcop⟩
  have hinj : Set.InjOn (fun k => m - k) (H : Set ℕ) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
    dsimp only at heq
    omega
  have hsum_split : ∀ f : ℕ → ℚ, ∑ k ∈ S, f k = ∑ k ∈ H, (f k + f (m - k)) := by
    intro f
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  unfold coprimeHarmonic
  change 2 * (∑ k ∈ S, (1 : ℚ) / (k : ℚ) ^ 1) + (m : ℚ) * (∑ k ∈ S, (1 : ℚ) / (k : ℚ) ^ 2) =
    (m : ℚ) ^ 3 * ∑ k ∈ H, (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)
  rw [hsum_split, hsum_split, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk0 : ((m - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk_cast : ((m - k : ℕ) : ℚ) = (m : ℚ) - (k : ℚ) := Nat.cast_sub (by omega)
  rw [hmk_cast] at hmk0 ⊢
  field_simp
  ring

/-- Common integer denominator `D = ∏_{k ∈ S} k^2` clears denominators of `coprimeHarmonic m 1`,
`coprimeHarmonic m 2`, and the paired half-sum, with `Nat.Coprime D m`. -/
private lemma common_denom_int {m : ℕ} (hm : 3 ≤ m) :
    ∃ (D : ℕ) (a1 a2 c : ℤ),
      D ≠ 0 ∧ Nat.Coprime D m ∧
      coprimeHarmonic m 1 = (a1 : ℚ) / (D : ℚ) ∧
      coprimeHarmonic m 2 = (a2 : ℚ) / (D : ℚ) ∧
      2 * a1 + (m : ℤ) * a2 = (m : ℤ) ^ 3 * c := by
  let S := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  let H := (Finset.Icc 1 ((m - 1) / 2)).filter (fun k => Nat.Coprime k m)
  let D : ℕ := ∏ k ∈ S, k ^ 2
  have hD_ne : D ≠ 0 := by
    dsimp only [D]
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have : k ≠ 0 := by omega
    positivity
  have hD_cop : Nat.Coprime D m := by
    dsimp only [D]
    exact Nat.Coprime.prod_left fun k hk => (Finset.mem_filter.mp hk).2.pow_left 2
  have hdvd_k2 : ∀ k ∈ S, k ^ 2 ∣ D := fun k hk => Finset.dvd_prod_of_mem (fun j => j ^ 2) hk
  have hD_cast : ∀ k ∈ S, ∃ t : ℕ, D = k ^ 2 * t := fun k hk => hdvd_k2 k hk
  have h1 : ∃ a1 : ℤ, (D : ℚ) * coprimeHarmonic m 1 = (a1 : ℚ) := by
    unfold coprimeHarmonic
    change ∃ a1 : ℤ, (D : ℚ) * ∑ k ∈ S, (1 : ℚ) / (k : ℚ) ^ 1 = (a1 : ℚ)
    rw [Finset.mul_sum]
    have hterm : ∀ k : ℕ, ∃ z : ℤ, (if k ∈ S then (D : ℚ) * ((1 : ℚ) / (k : ℚ) ^ 1) else 0) = (z : ℚ) := by
      intro k
      by_cases hk : k ∈ S
      · rw [if_pos hk]
        obtain ⟨t, ht⟩ := hD_cast k hk
        have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega)
        refine ⟨((k * t : ℕ) : ℤ), ?_⟩
        rw [ht]; push_cast; field_simp
      · rw [if_neg hk]; exact ⟨0, by simp⟩
    choose z hz using hterm
    refine ⟨∑ k ∈ S, z k, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := hz k; rwa [if_pos hk] at h
  have h2 : ∃ a2 : ℤ, (D : ℚ) * coprimeHarmonic m 2 = (a2 : ℚ) := by
    unfold coprimeHarmonic
    change ∃ a2 : ℤ, (D : ℚ) * ∑ k ∈ S, (1 : ℚ) / (k : ℚ) ^ 2 = (a2 : ℚ)
    rw [Finset.mul_sum]
    have hterm : ∀ k : ℕ, ∃ z : ℤ, (if k ∈ S then (D : ℚ) * ((1 : ℚ) / (k : ℚ) ^ 2) else 0) = (z : ℚ) := by
      intro k
      by_cases hk : k ∈ S
      · rw [if_pos hk]
        obtain ⟨t, ht⟩ := hD_cast k hk
        have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega)
        refine ⟨(t : ℤ), ?_⟩
        rw [ht]; push_cast; field_simp
      · rw [if_neg hk]; exact ⟨0, by simp⟩
    choose z hz using hterm
    refine ⟨∑ k ∈ S, z k, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := hz k; rwa [if_pos hk] at h
  have hc : ∃ c : ℤ, (D : ℚ) * ∑ k ∈ H, (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2) = (c : ℚ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k : ℕ, ∃ z : ℤ,
        (if k ∈ H then (D : ℚ) * ((1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)) else 0) = (z : ℚ) := by
      intro k
      by_cases hk : k ∈ H
      · rw [if_pos hk]
        have hk_mem : k ∈ S := by
          rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
        have hmk_mem : m - k ∈ S := by
          rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨⟨by omega, by omega⟩, (coprime_sub_iff (by omega)).mpr hk.2⟩
        have hne : k ≠ m - k := by
          rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega
        have hdvd : k ^ 2 * (m - k) ^ 2 ∣ D := by
          dsimp only [D]
          have hsub : ({k, m - k} : Finset ℕ) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun j => j ^ 2) hsub
          rwa [Finset.prod_pair hne] at hprod
        obtain ⟨t, ht⟩ := hdvd
        have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega)
        have hmk0 : ((m - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; omega)
        refine ⟨(t : ℤ), ?_⟩
        rw [ht]; push_cast; field_simp
      · rw [if_neg hk]; exact ⟨0, by simp⟩
    choose z hz using hterm
    refine ⟨∑ k ∈ H, z k, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := hz k; rwa [if_pos hk] at h
  obtain ⟨a1, ha1⟩ := h1
  obtain ⟨a2, ha2⟩ := h2
  obtain ⟨c, hc⟩ := hc
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_ne
  refine ⟨D, a1, a2, c, hD_ne, hD_cop, ?_, ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · have hid := congrArg (fun x => (D : ℚ) * x) (harmonic_pairing hm)
    have hQ : (2 * (a1 : ℚ) + (m : ℚ) * (a2 : ℚ)) = (m : ℚ) ^ 3 * (c : ℚ) := by
      calc 2 * (a1 : ℚ) + (m : ℚ) * (a2 : ℚ)
          = 2 * ((D : ℚ) * coprimeHarmonic m 1) + (m : ℚ) * ((D : ℚ) * coprimeHarmonic m 2) := by rw [ha1, ha2]
        _ = (D : ℚ) * (2 * coprimeHarmonic m 1 + (m : ℚ) * coprimeHarmonic m 2) := by ring
        _ = (D : ℚ) * ((m : ℚ) ^ 3 * ∑ k ∈ H, (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)) := hid
        _ = (m : ℚ) ^ 3 * ((D : ℚ) * ∑ k ∈ H, (1 : ℚ) / ((k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2)) := by ring
        _ = (m : ℚ) ^ 3 * (c : ℚ) := by rw [hc]
    exact_mod_cast hQ

private lemma coprimeHarmonic_one_one : coprimeHarmonic 1 1 = 1 := by
  unfold coprimeHarmonic
  rw [show (Finset.Icc 1 1).filter (fun k => Nat.Coprime k 1) = {1} by decide]
  norm_num

private lemma coprimeHarmonic_one_two : coprimeHarmonic 1 2 = 1 := by
  unfold coprimeHarmonic
  rw [show (Finset.Icc 1 1).filter (fun k => Nat.Coprime k 1) = {1} by decide]
  norm_num

private lemma coprimeHarmonic_two_one : coprimeHarmonic 2 1 = 1 := by
  unfold coprimeHarmonic
  rw [show (Finset.Icc 1 2).filter (fun k => Nat.Coprime k 2) = {1} by decide]
  norm_num

theorem solve :
    (∀ m : ℕ, isA290815 m → isA309696 m) ∧
    (∀ m : ℕ, Odd m → (isA309696 m ↔ isA290815 m)) := by
  constructor
  · intro m ⟨hm1, hdiv⟩
    refine ⟨hm1, ?_⟩
    by_cases hm3 : 3 ≤ m
    · obtain ⟨D, a1, a2, c, hDne, hDcop, hq1, hq2, hid⟩ := common_denom_int hm3
      have hcop3 : Nat.Coprime D (m ^ 3) := hDcop.pow_right 3
      have hcop2 : Nat.Coprime D (m ^ 2) := hDcop.pow_right 2
      have ha1 : (m : ℤ) ^ 3 ∣ a1 := by
        simpa [Nat.cast_pow] using (dvd_rat_num_iff hDne hcop3 hq1).mp (by simpa [Nat.cast_pow] using hdiv)
      have ha2 : (m : ℤ) ^ 2 ∣ a2 := by
        rcases ha1 with ⟨k, hk⟩
        have hm_ne : (m : ℤ) ≠ 0 := by omega
        have hma2 : (m : ℤ) * a2 = (m : ℤ) * ((m : ℤ) ^ 2 * (c - 2 * k)) := by
          linear_combination hid - 2 * hk
        exact ⟨c - 2 * k, mul_left_cancel₀ hm_ne hma2⟩
      simpa [Nat.cast_pow] using (dvd_rat_num_iff hDne hcop2 hq2).mpr (by simpa [Nat.cast_pow] using ha2)
    · interval_cases m
      · rw [coprimeHarmonic_one_two]; norm_num
      · rw [coprimeHarmonic_two_one] at hdiv; norm_num at hdiv
  · intro m hodd
    constructor
    · rintro ⟨hm1, hdiv⟩
      refine ⟨hm1, ?_⟩
      by_cases hm3 : 3 ≤ m
      · obtain ⟨D, a1, a2, c, hDne, hDcop, hq1, hq2, hid⟩ := common_denom_int hm3
        have hcop3 : Nat.Coprime D (m ^ 3) := hDcop.pow_right 3
        have hcop2 : Nat.Coprime D (m ^ 2) := hDcop.pow_right 2
        have ha2 : (m : ℤ) ^ 2 ∣ a2 := by
          simpa [Nat.cast_pow] using (dvd_rat_num_iff hDne hcop2 hq2).mp (by simpa [Nat.cast_pow] using hdiv)
        rcases ha2 with ⟨k, hk⟩
        have h2a1 : (m : ℤ) ^ 3 ∣ 2 * a1 := ⟨c - k, by linear_combination hid - (m : ℤ) * hk⟩
        have hcop2m : Nat.Coprime (m ^ 3) 2 := (Nat.coprime_two_right.mpr hodd).pow_left 3
        have hcop2Z : IsCoprime ((m : ℤ) ^ 3) 2 := by
          have hc : IsCoprime ((m ^ 3 : ℕ) : ℤ) ((2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop2m
          simpa [Nat.cast_pow] using hc
        have ha1 : (m : ℤ) ^ 3 ∣ a1 := hcop2Z.dvd_of_dvd_mul_left h2a1
        simpa [Nat.cast_pow] using (dvd_rat_num_iff hDne hcop3 hq1).mpr (by simpa [Nat.cast_pow] using ha1)
      · have hm1' : m = 1 := by rcases hodd with ⟨k, rfl⟩; omega
        subst hm1'
        rw [coprimeHarmonic_one_one]; norm_num
    · intro h
      -- Reuse first half!
      rcases h with ⟨hm1, hdiv⟩
      refine ⟨hm1, ?_⟩
      by_cases hm3 : 3 ≤ m
      · obtain ⟨D, a1, a2, c, hDne, hDcop, hq1, hq2, hid⟩ := common_denom_int hm3
        have hcop3 : Nat.Coprime D (m ^ 3) := hDcop.pow_right 3
        have hcop2 : Nat.Coprime D (m ^ 2) := hDcop.pow_right 2
        have ha1 : (m : ℤ) ^ 3 ∣ a1 := by
          simpa [Nat.cast_pow] using (dvd_rat_num_iff hDne hcop3 hq1).mp (by simpa [Nat.cast_pow] using hdiv)
        have ha2 : (m : ℤ) ^ 2 ∣ a2 := by
          rcases ha1 with ⟨k, hk⟩
          have hm_ne : (m : ℤ) ≠ 0 := by omega
          have hma2 : (m : ℤ) * a2 = (m : ℤ) * ((m : ℤ) ^ 2 * (c - 2 * k)) := by
            linear_combination hid - 2 * hk
          exact ⟨c - 2 * k, mul_left_cancel₀ hm_ne hma2⟩
        simpa [Nat.cast_pow] using (dvd_rat_num_iff hDne hcop2 hq2).mpr (by simpa [Nat.cast_pow] using ha2)
      · have hm1' : m = 1 := by rcases hodd with ⟨k, rfl⟩; omega
        subst hm1'
        rw [coprimeHarmonic_one_two]; norm_num

end OMA.A309696Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a309696.main :=
  OMA.A309696Proof.solve
