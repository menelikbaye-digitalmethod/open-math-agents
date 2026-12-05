import OMAReductions.R_Erdos770_erdos_770_parts_ii_R1
import Mathlib
open Filter in
theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R1.H1 := by
  intro hyp
  rw [ENat.eq_top_iff_forall_ge]
  intro M
  obtain ⟨N, hN⟩ := hyp (max M 2) (le_max_right _ _)
  apply le_liminf_of_le
  · isBoundedDefault
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨p, hp, hMp, hpow⟩ := hN n hn
  unfold Erdos770.h
  apply le_sInf
  rintro m ⟨hm2, hg⟩
  by_contra hlt
  rw [not_le] at hlt
  have hmtop : m ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hmtop
  have hkM : k < M := by exact_mod_cast hlt
  have hdvd : p ∣ ((Finset.Icc 2 (k : ℕ∞).toNat).image fun i => (i ^ n - 1)).gcd id := by
    apply Finset.dvd_gcd
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    rw [Finset.mem_Icc] at hi
    have hik : i ≤ k := by simpa using hi.2
    have h1 := hpow i hi.1 (le_trans hik (le_trans hkM.le (le_max_left _ _)))
    have h2 : p ∣ i ^ n - i ^ n % p := Nat.dvd_sub_mod _
    rw [h1] at h2
    exact h2
  rw [hg] at hdvd
  exact hp.one_lt.ne' (Nat.dvd_one.mp hdvd)
