import OMAStatements.S_mo_202294
import Mathlib
open OMA.S_mo_202294 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_202294.main := by
  rintro ⟨T, hinj, h⟩
  let v : induced := ⟨ContinuousMap.const G 1, by intro b hb g; rfl⟩
  obtain ⟨f,u,_,hu⟩ := h v
  obtain ⟨g,w,_,hw⟩ := h (Complex.I • v)
  rw [T.map_smul] at hw
  have hv : T v = 0 := by
    apply Lp.ext
    filter_upwards [hu, hw, Lp.coeFn_smul Complex.I (T v), Lp.coeFn_zero ℂ 2 (volume : Measure UpperHalfPlane)] with z hz hwz hs h0
    rw [hs] at hwz
    change Complex.I * (T v z) = _ at hwz
    rw [hz] at hwz
    have he := congrArg Complex.im hwz
    simp [Complex.mul_im] at he
    rw [hz, he, h0]
    simp
  have hz := hinj (hv.trans T.map_zero.symm)
  have he := congrArg (fun a : induced => a.val (1:G)) hz
  change (1:ℂ) = 0 at he
  exact one_ne_zero he
