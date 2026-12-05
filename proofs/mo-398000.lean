import OMAStatements.S_mo_398000
import Mathlib
open OMA.S_mo_398000

private lemma gap (a k : ℕ) : H ((a+1)*k+a) a (a+1) = H ((a+1)*k) a (a+1) := by
  classical
  unfold H
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn, hx⟩, w⟩
    refine ⟨⟨hn, ?_⟩, w⟩
    obtain ⟨d, hd, h1, h2⟩ := w
    have he : d = a+1 := by omega
    subst d
    obtain ⟨j,rfl⟩ := hd
    by_cases hj : j ≤ k
    · exact Nat.mul_le_mul_left _ hj
    · have hb := Nat.mul_le_mul_left (a+1) (show k+1 ≤ j by omega)
      rw [Nat.mul_add, Nat.mul_one] at hb
      omega
  · rintro ⟨⟨hn,hx⟩, w⟩
    exact ⟨⟨hn, by omega⟩, w⟩

private lemma posH (a : ℕ) : 0 < H ((a+1)*(a+1)) a (a+1) := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨a+1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩⟩
  exact ⟨a+1, dvd_rfl, by omega, le_rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398000.main) := by
  rintro ⟨c,hc,N,h⟩
  let a := N+2
  let b := (a+1)*(a+1)
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; positivity
  have hh := h (b+a) a (a+1) a (by dsimp [a]; omega) (by dsimp [a]; omega) (by omega) (by simp [b,pow_two]) (by dsimp [a]; omega) ha (by omega)
  have hg : H (b+a) a (a+1) = H b a (a+1) := gap a (a+1)
  rw [hg, Nat.add_sub_cancel, sub_self] at hh
  have hp : 0 < H b a (a+1) := posH a
  exact (not_lt_of_ge hh) (by positivity)
