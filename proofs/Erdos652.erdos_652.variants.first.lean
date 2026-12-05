import FormalConjectures.ErdosProblems.«652»

/-! Use the complex roots of unity as equally spaced points on the unit circle. -/

open Finset Polynomial
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos652.erdos_652.variants.first := by
  let : DecidableEq ℝ² := Classical.decEq _
  intro n hn
  let k := n - 1
  have hk : 0 < k := by dsimp [k]; omega
  let e := Complex.orthonormalBasisOneI.repr
  let s := (nthRootsFinset k (1 : ℂ)).map e.toEquiv.toEmbedding
  have hc : s.card = k := (card_map _).trans (Complex.isPrimitiveRoot_exp k hk.ne').card_nthRootsFinset
  have hd (x) (hx : x ∈ s) : dist x 0 = 1 := by
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hx
    simpa [dist_zero_right] using
      (e.norm_map z).trans (Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hk 1).1 hz) hk.ne')
  have hz : 0 ∉ s := fun h => by simpa using hd 0 h
  refine ⟨insert 0 s, by rw [card_insert_of_notMem hz, hc]; omega, 0, mem_insert_self .., ?_⟩
  rw [distinctDistancesFrom, erase_insert hz, image_congr hd, image_const (card_pos.1 (hc ▸ hk))]
  simp
