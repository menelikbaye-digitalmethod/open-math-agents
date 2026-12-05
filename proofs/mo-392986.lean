import OMAStatements.S_mo_392986
import Mathlib

open OMA.S_mo_392986 Filter Set
open scoped Topology

private lemma prime_maximal_product (P : Ideal (ℕ → ℝ)) (hp : P.IsPrime) : P.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨(Ideal.ne_top_iff_one P).mp hp.ne_top, ?_⟩
  intro J x hPJ hxP hxJ
  let y : ℕ → ℝ := fun i => (x i)⁻¹
  have hz : x * (1 - x * y) = 0 := by
    ext i
    change x i * (1 - x i * (x i)⁻¹) = 0
    by_cases hi : x i = 0 <;> simp [hi]
  have hmem : 1 - x * y ∈ P := (hp.mem_or_mem_of_mul_eq_zero hz).resolve_left hxP
  have hm : x * y ∈ J := by
    rw [mul_comm]
    exact J.mul_mem_left y hxJ
  have := J.add_mem (hPJ hmem) hm
  simpa using this

private lemma product_units_not_open : ¬ IsOpen {x : ℕ → ℝ | IsUnit x} := by
  let f : ℕ → ℕ → ℝ := fun n i => if n = i then 0 else 1
  have hlim : Tendsto f atTop (𝓝 (1 : ℕ → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hni
    simp [f, hni.ne']
  intro hopen
  have hnear : {x : ℕ → ℝ | IsUnit x} ∈ 𝓝 (1 : ℕ → ℝ) := hopen.mem_nhds isUnit_one
  have hunit : ∀ᶠ n in atTop, IsUnit (f n) := hlim.eventually hnear
  obtain ⟨n, hn⟩ := hunit.exists
  have h := hn.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n)
  simp [f] at h

theorem OMA.solution : type_of% @OMA.S_mo_392986.main := by
  refine ⟨⟨⟨isOpen_discrete _, continuous_of_discreteTopology⟩, ?_⟩, ?_, ?_⟩
  · intro h
    obtain ⟨P, _, hP⟩ := h ⊥ Ideal.isPrime_bot
    let I : Ideal ℤ := Ideal.span {2}
    let J : Ideal ℤ := Ideal.span {3}
    have hI : I.IsMaximal :=
      ((Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr (by norm_num)).isMaximal
        (by simp)
    have hJ : J.IsMaximal :=
      ((Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr (by norm_num)).isMaximal
        (by simp)
    have he : I = J := (hP I ⟨hI, bot_le⟩).trans (hP J ⟨hJ, bot_le⟩).symm
    have hdvd : (3 : ℤ) ∣ 2 := Ideal.span_singleton_le_span_singleton.mp he.le
    norm_num at hdvd
  · intro P hp
    have hm := prime_maximal_product P hp
    exact ⟨P, ⟨hm, le_rfl⟩, fun M hM => (hm.eq_of_le hM.1.ne_top hM.2).symm⟩
  · exact fun h => product_units_not_open h.1
