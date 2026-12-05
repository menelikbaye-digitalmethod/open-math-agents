import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2_H2_R1
import Mathlib

/- References:
szlevente, Gaussian integer arithmetic in the Erdős 1052 height proof, 2026.
https://github.com/lefttosolve2/open-math-agents/blob/a49bd6e4634638cfbfb0e98920e17c84095d511f/proofs/Erdos1052.erdos_1052.R2.H1.R4.H1.R2.H2.lean
-/

namespace OMA.Mord
lemma cube_split : ∀ n : ℕ, ∀ α : GaussianInt, α ≠ 0 → (Zsqrtd.norm α).natAbs ≤ n →
    ∃ δ z : GaussianInt, α = δ * z ^ 3 ∧ ∀ π : GaussianInt, Prime π → ¬ π ^ 3 ∣ δ := by
  intro n
  induction n with
  | zero =>
    intro α h0 hn
    exfalso
    have := GaussianInt.norm_pos.2 h0
    omega
  | succ n ih =>
    intro α h0 hn
    by_cases h : ∃ π : GaussianInt, Prime π ∧ π ^ 3 ∣ α
    · obtain ⟨π, hπ, β, hβ⟩ := h
      have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ; exact h0 hβ
      have hnorm : Zsqrtd.norm α = Zsqrtd.norm π ^ 3 * Zsqrtd.norm β := by
        rw [hβ, Zsqrtd.norm_mul]
        simp [pow_succ, Zsqrtd.norm_mul]
      have p1 : 0 < Zsqrtd.norm π := GaussianInt.norm_pos.2 hπ.ne_zero
      have p2 : 0 < Zsqrtd.norm β := GaussianInt.norm_pos.2 hβ0
      have p3 : Zsqrtd.norm π ≠ 1 := by
        intro h1
        apply hπ.not_unit
        rw [← Zsqrtd.norm_eq_one_iff]
        omega
      have p4 : 2 ≤ Zsqrtd.norm π := by omega
      have p5 : Zsqrtd.norm β < Zsqrtd.norm α := by
        rw [hnorm]
        have : 2 ^ 3 ≤ Zsqrtd.norm π ^ 3 := pow_le_pow_left₀ (by norm_num) p4 3
        nlinarith
      obtain ⟨δ, z, hz, hc⟩ := ih β hβ0 (by omega)
      exact ⟨δ, π * z, by rw [hβ, hz]; ring, hc⟩
    · exact ⟨α, 1, by simp, fun π hπ hd => h ⟨π, hπ, hd⟩⟩

lemma dvd_sq_of (δ β : GaussianInt) (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (h1 : ∀ π : GaussianInt, Prime π → ¬ π ^ 3 ∣ δ) (h2 : ∀ π : GaussianInt, Prime π → π ∣ δ → π ∣ β) :
    δ ∣ β ^ 2 := by
  classical
  letI : StrongNormalizationMonoid GaussianInt := UniqueFactorizationMonoid.strongNormalizationMonoid
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hδ (pow_ne_zero 2 hβ)]
  rw [Multiset.le_iff_count]
  intro π
  by_cases hm : π ∈ UniqueFactorizationMonoid.normalizedFactors δ
  · have hp := UniqueFactorizationMonoid.prime_of_normalized_factor π hm
    have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor π hm
    have hb : π ∈ UniqueFactorizationMonoid.normalizedFactors β := by
      obtain ⟨q, hq, ha⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hβ hp.irreducible (h2 π hp hd)
      have : π = q := by
        rw [← hnorm, ← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
        exact normalize_eq_normalize ha.dvd ha.symm.dvd
      rw [this]; exact hq
    have hb1 : 1 ≤ Multiset.count π (UniqueFactorizationMonoid.normalizedFactors β) := Multiset.one_le_count_iff_mem.2 hb
    rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
    have hc : Multiset.count π (UniqueFactorizationMonoid.normalizedFactors δ) < 3 := by
      by_contra! hge
      apply h1 π hp
      have hrep := Multiset.le_count_iff_replicate_le.1 hge
      rw [← Multiset.prod_replicate]
      exact (Multiset.prod_dvd_prod_of_le hrep).trans (UniqueFactorizationMonoid.prod_normalizedFactors hδ).dvd
    omega
  · rw [Multiset.count_eq_zero_of_notMem hm]; exact Nat.zero_le _

lemma descent (d X Y : ℕ) (hd : 0 < d) (h : Y ^ 2 + d ^ 2 = X ^ 3) :
    ∃ δ z : GaussianInt, (⟨(Y : ℤ), (d : ℤ)⟩ : GaussianInt) = δ * z ^ 3 ∧ δ ∣ ((2 * d : ℤ) : GaussianInt) ^ 2 := by
  set α : GaussianInt := ⟨(Y : ℤ), (d : ℤ)⟩ with hα
  have hα0 : α ≠ 0 := by
    intro h0
    have : α.im = 0 := by rw [h0]; rfl
    simp [hα] at this
    omega
  obtain ⟨δ, z, hz, hc⟩ := cube_split _ α hα0 le_rfl
  refine ⟨δ, z, hz, ?_⟩
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hz; exact hα0 hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hα0 hz
  have hβ : ((2 * d : ℤ) : GaussianInt) ≠ 0 := by
    have : (2 * d : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  apply dvd_sq_of δ _ hβ hδ0 hc
  intro π hπ hπδ
  -- norm δ is a cube
  have hnα : Zsqrtd.norm α = (X : ℤ) ^ 3 := by
    rw [Zsqrtd.norm_def, hα]
    have : (Y : ℤ) ^ 2 + (d : ℤ) ^ 2 = (X : ℤ) ^ 3 := by exact_mod_cast h
    simp only
    linear_combination this
  have hn2 : Zsqrtd.norm α = Zsqrtd.norm δ * Zsqrtd.norm z ^ 3 := by
    rw [hz, Zsqrtd.norm_mul]
    simp [pow_succ, Zsqrtd.norm_mul]
  have hzn : 0 < Zsqrtd.norm z := GaussianInt.norm_pos.2 hz0
  have hdvd : Zsqrtd.norm z ∣ (X : ℤ) := by
    rw [← Int.pow_dvd_pow_iff (n := 3) (by norm_num), ← hnα, hn2]
    exact dvd_mul_left _ _
  obtain ⟨x, hx⟩ := hdvd
  have hδx : Zsqrtd.norm δ = x ^ 3 := by
    have : Zsqrtd.norm δ * Zsqrtd.norm z ^ 3 = x ^ 3 * Zsqrtd.norm z ^ 3 := by
      rw [← hn2, hnα, hx]; ring
    exact mul_right_cancel₀ (pow_ne_zero 3 hzn.ne') this
  have hmul : δ * star δ = ((x : ℤ) : GaussianInt) ^ 3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hδx]; push_cast; rfl
  have hπx : π ∣ ((x : ℤ) : GaussianInt) := by
    apply hπ.dvd_of_dvd_pow (n := 3)
    rw [← hmul]; exact hπδ.mul_right _
  have hstar : π ∣ star δ := by
    by_contra hns
    apply hc π hπ
    apply hπ.pow_dvd_of_dvd_mul_right 3 hns
    rw [hmul]; exact pow_dvd_pow_of_dvd hπx 3
  have d1 : π ∣ α := by rw [hz]; exact hπδ.mul_right _
  have d2 : π ∣ star α := by rw [hz, star_mul]; exact hstar.mul_left _
  have d3 : π ∣ (α - star α) * ⟨0, -1⟩ := (dvd_sub d1 d2).mul_right _
  have e : (α - star α) * ⟨0, -1⟩ = ((2 * d : ℤ) : GaussianInt) := by
    rw [hα]
    apply Zsqrtd.ext
    · simp; ring
    · simp
  rwa [e] at d3

lemma coord_bound (δ β : GaussianInt) (hβ : β ≠ 0) (h : δ ∣ β) :
    δ.re ∈ Finset.Icc (-(Zsqrtd.norm β)) (Zsqrtd.norm β) ∧ δ.im ∈ Finset.Icc (-(Zsqrtd.norm β)) (Zsqrtd.norm β) := by
  obtain ⟨γ, rfl⟩ := h
  have hγ : γ ≠ 0 := right_ne_zero_of_mul hβ
  have p1 : 0 < Zsqrtd.norm γ := GaussianInt.norm_pos.2 hγ
  have p2 : 0 ≤ Zsqrtd.norm δ := GaussianInt.norm_nonneg δ
  have hle : Zsqrtd.norm δ ≤ Zsqrtd.norm (δ * γ) := by
    rw [Zsqrtd.norm_mul]; nlinarith
  have hd : Zsqrtd.norm δ = δ.re * δ.re + δ.im * δ.im := by rw [Zsqrtd.norm_def]; ring
  simp only [Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg δ.re, sq_nonneg δ.im, sq_nonneg (δ.re - 1), sq_nonneg (δ.im - 1), sq_nonneg (δ.re + 1), sq_nonneg (δ.im + 1), mul_self_nonneg δ.re, mul_self_nonneg δ.im, Int.le_self_sq δ.re, Int.le_self_sq δ.im, Int.le_self_sq (-δ.re), Int.le_self_sq (-δ.im)]

end OMA.Mord

open OMA.Mord Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2_H2_R1.H1 := by
  classical
  intro d hd
  let β : GaussianInt := ((2 * d : ℤ) : GaussianInt) ^ 2
  have hβ : β ≠ 0 := by
    have h : (2 * d : ℤ) ≠ 0 := by omega
    apply pow_ne_zero
    exact_mod_cast h
  let I := Finset.Icc (-Zsqrtd.norm β) (Zsqrtd.norm β)
  refine ⟨I ×ˢ I, ?_⟩
  intro X Y h
  obtain ⟨δ, z, he, hdiv⟩ := descent d X Y hd h
  refine ⟨(δ.re, δ.im), Finset.mem_product.mpr (coord_bound δ β hβ hdiv), z.re, z.im, ?_, ?_⟩
  · change (⟨(Y : ℤ), (d : ℤ)⟩ : GaussianInt).re = _
    rw [he]
    simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  · change (⟨(Y : ℤ), (d : ℤ)⟩ : GaussianInt).im = _
    rw [he]
    simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
