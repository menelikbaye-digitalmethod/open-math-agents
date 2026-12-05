import OMAStatements.S_mo_437597
import Mathlib
open MeasureTheory Set
open scoped NNReal
private def I := Icc (1:ℝ) 2
private def rel (x y : I) : Prop := ∃ q : ℚ, (x:ℝ) = y + (q:ℝ)
private def R : Setoid I where
  r := rel
  iseqv := ⟨fun x => ⟨0, by simp⟩, by
    rintro x y ⟨q,hq⟩; exact ⟨-q, by push_cast; linarith⟩, by
    rintro x y z ⟨q,hq⟩ ⟨r,hr⟩; exact ⟨q+r, by push_cast; linarith⟩⟩
private noncomputable def rep (a : Quotient R) : ℝ := a.out.val
private def V := range rep
private def T (q : ℚ) := (fun x : ℝ => x - (q:ℝ)) ⁻¹' V
private theorem bad : ¬ NullMeasurableSet V volume := by
  classical
  intro hm
  have hI : V ⊆ I := by rintro _ ⟨a,rfl⟩; exact a.out.property
  have ht (q : ℚ) : volume (T q) = volume V := by
    simpa [T, sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ) (-(q:ℝ))).measure_preimage hm
  have htm (q : ℚ) : NullMeasurableSet (T q) volume := by
    simpa [T,sub_eq_add_neg] using hm.preimage (measurePreserving_add_right (volume : Measure ℝ) (-(q:ℝ))).quasiMeasurePreserving
  have hd {q r : ℚ} (h : q ≠ r) : Disjoint (T q) (T r) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha⟩ ⟨b,hb⟩
    change rep a = x - q at ha
    change rep b = x - r at hb
    have hh : R.r a.out b.out := ⟨r-q, by change rep a = rep b + _; push_cast; linarith⟩
    have hab := Quotient.sound hh
    rw [Quotient.out_eq, Quotient.out_eq] at hab
    subst b
    apply h
    exact_mod_cast (show (q:ℝ) = r by linarith)
  have cover : I ⊆ ⋃ q, T q := by
    intro x hx
    let a : I := ⟨x,hx⟩
    let b := Quotient.mk R a
    have hh : R.r a b.out := Quotient.exact (Quotient.out_eq b).symm
    obtain ⟨q,hq⟩ := hh
    apply mem_iUnion.mpr
    exact ⟨q,b,by change rep b = x - q; change x = rep b + q at hq; linarith⟩
  have hp : volume V ≠ 0 := by
    intro hz
    have hz' := measure_mono cover (μ := (volume : Measure ℝ))
    rw [measure_iUnion_null (fun q => (ht q).trans hz)] at hz'
    norm_num [I,Real.volume_Icc] at hz'
  let u (n : ℕ) : ℚ := 1 / ((n:ℚ)+1)
  have hu : Function.Injective u := by
    intro i j hij
    have : (i:ℚ)+1 = j+1 := inv_injective (by simpa [u,one_div] using hij)
    exact_mod_cast (add_right_cancel this)
  have hb : (⋃ n, T (u n)) ⊆ Icc (0:ℝ) 3 := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    have hh := hI hn
    change 1 ≤ x - (u n:ℝ) ∧ x - (u n:ℝ) ≤ 2 at hh
    have hu' : 0 ≤ (u n : ℝ) ∧ (u n : ℝ) ≤ 1 := by
      dsimp [u]; push_cast; constructor <;> first | positivity | apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor <;> linarith
  have hh := measure_mono hb (μ := (volume : Measure ℝ))
  rw [measure_iUnion₀ (fun i j hij => (hd (hu.ne hij)).aedisjoint) (fun n => htm (u n))] at hh
  simp only [ht, ENNReal.tsum_const_eq_top_of_ne_zero hp, Real.volume_Icc] at hh
  exact ENNReal.ofReal_ne_top (top_unique hh)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437597.main) := by
  classical
  intro h
  let G (y : ℝ≥0) : ℝ := if Real.sqrt y ∈ V then 1 else 0
  let f := I.indicator (fun _ : ℝ => (1:ℂ))
  have hf : MemLp f 2 volume := memLp_indicator_const 2 measurableSet_Icc 1 (by simp [Real.volume_Icc])
  have hm := (h G (by intro y; dsimp [G]; split <;> norm_num) f hf).aestronglyMeasurable.aemeasurable
  apply bad
  convert hm.nullMeasurableSet_preimage (measurableSet_singleton (1:ℂ)) using 1
  ext x
  by_cases hx : x ∈ I
  · have hpos : 0 ≤ x := le_trans zero_le_one hx.1
    by_cases hv : x ∈ V
    · simp [G,f,hx,hv]
      change Real.sqrt (x^2) ∈ V
      rwa [Real.sqrt_sq hpos]
    · simp [G,f,hx,hv]
      change Real.sqrt (x^2) ∉ V
      rwa [Real.sqrt_sq hpos]
  · have hv : x ∉ V := by rintro ⟨a,rfl⟩; exact hx a.out.property
    simp [hv,G,f,hx]
