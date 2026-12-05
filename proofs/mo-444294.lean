import OMAStatements.S_mo_444294
import Mathlib

open OMA.S_mo_444294

theorem OMA.solution : type_of% @OMA.S_mo_444294.main := by
  intro G _
  refine { refl := ?_, trans := ?_, antisymm := ?_ }
  · intro x
    refine ⟨le_rfl, fun h hh => ⟨1, x.N.one_mem, h, hh, (one_mul h).symm⟩⟩
  · intro x y z hxy hyz
    refine ⟨hyz.1.trans hxy.1, fun h hh => ?_⟩
    obtain ⟨n, hn, h', hh', rfl⟩ := hxy.2 h hh
    obtain ⟨n', hn', h'', hh'', rfl⟩ := hyz.2 h' hh'
    exact ⟨n * n', x.N.mul_mem hn (hxy.1 hn'), h'', hh'', (mul_assoc n n' h'').symm⟩
  · intro x y hxy hyx
    have hN : x.N = y.N := le_antisymm hyx.1 hxy.1
    have hH1 : x.H ≤ y.H := by
      intro h hh
      obtain ⟨n, hn, h', hh', rfl⟩ := hxy.2 h hh
      have hn' : n ∈ y.H := y.le (hN ▸ hn)
      exact y.H.mul_mem hn' hh'
    have hH2 : y.H ≤ x.H := by
      intro h hh
      obtain ⟨n, hn, h', hh', rfl⟩ := hyx.2 h hh
      have hn' : n ∈ x.H := x.le (hN ▸ hn)
      exact x.H.mul_mem hn' hh'
    have hH : x.H = y.H := le_antisymm hH1 hH2
    cases x
    cases y
    simp only at hN hH
    subst hN
    subst hH
    rfl
