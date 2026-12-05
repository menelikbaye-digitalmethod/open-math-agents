import OMAStatements.S_mo_407900
import Mathlib

open Set OMA.S_mo_407900

private theorem image_iff {E F M : Type*} (e : E → M) (e' : F → M) (f : M → M)
    (V : Set F) (U : Set E) :
    Admissible e e' f V U ↔ U ⊆ e ⁻¹' (f ⁻¹' (e' '' V)) := by
  constructor
  · rintro ⟨L, hL⟩ u hu
    exact ⟨L ⟨u, hu⟩, (L ⟨u, hu⟩).property, hL ⟨u, hu⟩⟩
  · intro h
    have H (u : U) : ∃ v : V, e' v = f (e u) := by
      obtain ⟨v, hv, hq⟩ := h u.property
      exact ⟨⟨v, hv⟩, hq⟩
    choose L hL using H
    exact ⟨L, hL⟩

private theorem circle_eq (P x y : ℝ) :
    (x : AddCircle P) = (y : AddCircle P) ↔ ∃ n : ℤ, x - y = n * P := by
  change QuotientAddGroup.mk x = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  exact exists_congr (fun n => eq_comm)

private theorem interval_inj (P a : ℝ) (hP : 0 < P) :
    InjOn (fun t : ℝ => (t : AddCircle P)) (Ioo a (a + P)) := by
  intro x hx y hy h
  obtain ⟨n, hn⟩ := (circle_eq P x y).mp h
  have hx' := hx.1
  have hx'' := hx.2
  have hy' := hy.1
  have hy'' := hy.2
  have hn0 : n = 0 := by
    by_contra H
    rcases lt_or_gt_of_ne H with hn' | hn'
    · have hn'' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (n : ℝ) + 1 ≤ 0 by linarith) hP.le]
    · have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) hP.le]
  simp [hn0] at hn
  linarith

private theorem no_all (P : ℝ) (hP : 0 < P) (V : Set ℝ) (hVo : IsOpen V)
    (hV0 : 0 ∈ V) (hi : InjOn (fun t : ℝ => (t : AddCircle P)) V) :
    ¬ SurjOn (fun t : ℝ => (t : AddCircle P)) V univ := by
  intro hs
  let q : ℝ → AddCircle P := fun t => t
  have hcov : ∀ x : ℝ, ∃ n : ℤ, x + n * P ∈ V := by
    intro x
    obtain ⟨v, hv, h⟩ := hs (mem_univ (q x))
    obtain ⟨n, hn⟩ := (circle_eq P v x).mp h
    exact ⟨n, by rwa [show x + n * P = v by linarith]⟩
  have hclosed : IsClosed V := by
    rw [← isOpen_compl_iff]
    have he : Vᶜ = ⋃ n : {n : ℤ // n ≠ 0}, (fun x : ℝ => x + (n : ℤ) * P) ⁻¹' V := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, mem_preimage]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := hcov x
        refine ⟨⟨n, ?_⟩, hn⟩
        rintro rfl
        exact hx (by simpa using hn)
      · rintro ⟨⟨n, hn0⟩, hn⟩ hx
        have hh : x + n * P = x := hi hn hx ((circle_eq P _ _).mpr ⟨n, by ring⟩)
        have hz : (n : ℝ) = 0 := (mul_eq_zero.mp (show (n : ℝ) * P = 0 by linarith)).resolve_right hP.ne'
        exact hn0 (by exact_mod_cast hz)
    rw [he]
    exact isOpen_iUnion fun n => hVo.preimage (continuous_id.add continuous_const)
  have hh : V = univ := by
    rcases (isClopen_iff.mp ⟨hclosed, hVo⟩) with he | he
    · simp [he] at hV0
    · exact he
  have he := hi hV0 (show P ∈ V by simp [hh]) ((circle_eq P 0 P).mpr ⟨-1, by simp⟩)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_407900.main := by
  constructor
  · intro E F M e e' f V hi
    exact ⟨(image_iff e e' f V _).mpr (Subset.rfl),
      fun _ h => (image_iff e e' f V _).mp h⟩
  · intro P hP
    letI : Fact (0 < P) := ⟨hP⟩
    rintro ⟨U, hU, hg⟩
    obtain ⟨_, _, V, hVo, hV0, hVi, hVL⟩ := hU
    let q : ℝ → AddCircle P := fun t => t
    have hD (a : ℝ) (h0 : (0 : ℝ) ∈ Ioo a (a + P)) :
        CircleDomain P (Ioo a (a + P)) := by
      refine ⟨isOpen_Ioo, h0, Ioo a (a + P), isOpen_Ioo, h0, interval_inj P a hP, ?_⟩
      exact ⟨id, fun _ => rfl⟩
    have hall : SurjOn q V univ := by
      intro z hz
      have he : (fun z => z ∈ q '' Ico (-P/2) (-P/2 + P)) = (fun _ : AddCircle P => True) := by
        apply AddCircle.Ico_ext P (-P/2)
        intro x hx
        exact propext ⟨fun _ => trivial, fun _ => ⟨x, hx, rfl⟩⟩
      have hz' : z ∈ q '' Ico (-P/2) (-P/2 + P) := by
        rw [show (z ∈ q '' Ico (-P/2) (-P/2 + P)) = True from congrFun he z]
        trivial
      obtain ⟨t, ht, rfl⟩ := hz'
      have ht0 : t ∈ U := by
        rcases eq_or_lt_of_le ht.1 with h | h
        · exact hg (hD (-3*P/4) ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
        · exact hg (hD (-P/2) ⟨by linarith, by linarith⟩) ⟨h, ht.2⟩
      exact (image_iff q q id V U).mp hVL ht0
    exact no_all P hP V hVo hV0 hVi hall
