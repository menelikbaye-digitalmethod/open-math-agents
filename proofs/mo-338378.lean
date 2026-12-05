import OMAStatements.S_mo_338378

open OMA.S_mo_338378

namespace PlaneWitness

private def ringAt : ℕ → List ℕ
  | 0 => [1, 44, 3, 43, 2, 42]
  | 1 => [0, 42, 2, 45, 4, 46, 3, 44]
  | 2 => [1, 42, 0, 43, 3, 47, 5, 48, 4, 45]
  | 3 => [2, 43, 0, 44, 1, 46, 4, 49, 6, 50, 5, 47]
  | 4 => [46, 1, 45, 2, 48, 5, 51, 7, 52, 6, 49, 3]
  | 5 => [48, 2, 47, 3, 50, 6, 53, 8, 54, 7, 51, 4]
  | 6 => [50, 3, 49, 4, 52, 7, 55, 9, 56, 8, 53, 5]
  | 7 => [52, 4, 51, 5, 54, 8, 57, 10, 58, 9, 55, 6]
  | 8 => [54, 5, 53, 6, 56, 9, 59, 11, 60, 10, 57, 7]
  | 9 => [56, 6, 55, 7, 58, 10, 61, 12, 62, 11, 59, 8]
  | 10 => [58, 7, 57, 8, 60, 11, 63, 13, 64, 12, 61, 9]
  | 11 => [60, 8, 59, 9, 62, 12, 65, 14, 66, 13, 63, 10]
  | 12 => [62, 9, 61, 10, 64, 13, 67, 15, 68, 14, 65, 11]
  | 13 => [64, 10, 63, 11, 66, 14, 69, 16, 70, 15, 67, 12]
  | 14 => [66, 11, 65, 12, 68, 15, 71, 17, 72, 16, 69, 13]
  | 15 => [68, 12, 67, 13, 70, 16, 73, 18, 74, 17, 71, 14]
  | 16 => [70, 13, 69, 14, 72, 17, 75, 19, 76, 18, 73, 15]
  | 17 => [72, 14, 71, 15, 74, 18, 77, 20, 78, 19, 75, 16]
  | 18 => [74, 15, 73, 16, 76, 19, 79, 21, 80, 20, 77, 17]
  | 19 => [76, 16, 75, 17, 78, 20, 81, 22, 82, 21, 79, 18]
  | 20 => [78, 17, 77, 18, 80, 21, 83, 23, 84, 22, 81, 19]
  | 21 => [80, 18, 79, 19, 82, 22, 85, 24, 86, 23, 83, 20]
  | 22 => [82, 19, 81, 20, 84, 23, 87, 25, 88, 24, 85, 21]
  | 23 => [84, 20, 83, 21, 86, 24, 89, 26, 90, 25, 87, 22]
  | 24 => [86, 21, 85, 22, 88, 25, 91, 27, 92, 26, 89, 23]
  | 25 => [88, 22, 87, 23, 90, 26, 93, 28, 94, 27, 91, 24]
  | 26 => [90, 23, 89, 24, 92, 27, 95, 29, 96, 28, 93, 25]
  | 27 => [92, 24, 91, 25, 94, 28, 97, 30, 98, 29, 95, 26]
  | 28 => [94, 25, 93, 26, 96, 29, 99, 31, 100, 30, 97, 27]
  | 29 => [96, 26, 95, 27, 98, 30, 101, 32, 102, 31, 99, 28]
  | 30 => [98, 27, 97, 28, 100, 31, 103, 33, 104, 32, 101, 29]
  | 31 => [100, 28, 99, 29, 102, 32, 105, 34, 106, 33, 103, 30]
  | 32 => [102, 29, 101, 30, 104, 33, 107, 35, 108, 34, 105, 31]
  | 33 => [104, 30, 103, 31, 106, 34, 109, 36, 110, 35, 107, 32]
  | 34 => [106, 31, 105, 32, 108, 35, 111, 37, 112, 36, 109, 33]
  | 35 => [108, 32, 107, 33, 110, 36, 113, 38, 114, 37, 111, 34]
  | 36 => [110, 33, 109, 34, 112, 37, 115, 39, 116, 38, 113, 35]
  | 37 => [112, 34, 111, 35, 114, 38, 117, 40, 118, 39, 115, 36]
  | 38 => [114, 35, 113, 36, 116, 39, 119, 41, 121, 40, 117, 37]
  | 39 => [116, 36, 115, 37, 118, 40, 120, 41, 119, 38]
  | 40 => [118, 37, 117, 38, 121, 41, 120, 39]
  | 41 => [40, 121, 38, 119, 39, 120]
  | 42 => [2, 1, 0]
  | 43 => [3, 2, 0]
  | 44 => [3, 0, 1]
  | 45 => [4, 1, 2]
  | 46 => [3, 1, 4]
  | 47 => [5, 2, 3]
  | 48 => [4, 2, 5]
  | 49 => [6, 3, 4]
  | 50 => [5, 3, 6]
  | 51 => [7, 4, 5]
  | 52 => [6, 4, 7]
  | 53 => [8, 5, 6]
  | 54 => [7, 5, 8]
  | 55 => [9, 6, 7]
  | 56 => [8, 6, 9]
  | 57 => [10, 7, 8]
  | 58 => [9, 7, 10]
  | 59 => [11, 8, 9]
  | 60 => [10, 8, 11]
  | 61 => [12, 9, 10]
  | 62 => [11, 9, 12]
  | 63 => [13, 10, 11]
  | 64 => [12, 10, 13]
  | 65 => [14, 11, 12]
  | 66 => [13, 11, 14]
  | 67 => [15, 12, 13]
  | 68 => [14, 12, 15]
  | 69 => [16, 13, 14]
  | 70 => [15, 13, 16]
  | 71 => [17, 14, 15]
  | 72 => [16, 14, 17]
  | 73 => [18, 15, 16]
  | 74 => [17, 15, 18]
  | 75 => [19, 16, 17]
  | 76 => [18, 16, 19]
  | 77 => [20, 17, 18]
  | 78 => [19, 17, 20]
  | 79 => [21, 18, 19]
  | 80 => [20, 18, 21]
  | 81 => [22, 19, 20]
  | 82 => [21, 19, 22]
  | 83 => [23, 20, 21]
  | 84 => [22, 20, 23]
  | 85 => [24, 21, 22]
  | 86 => [23, 21, 24]
  | 87 => [25, 22, 23]
  | 88 => [24, 22, 25]
  | 89 => [26, 23, 24]
  | 90 => [25, 23, 26]
  | 91 => [27, 24, 25]
  | 92 => [26, 24, 27]
  | 93 => [28, 25, 26]
  | 94 => [27, 25, 28]
  | 95 => [29, 26, 27]
  | 96 => [28, 26, 29]
  | 97 => [30, 27, 28]
  | 98 => [29, 27, 30]
  | 99 => [31, 28, 29]
  | 100 => [30, 28, 31]
  | 101 => [32, 29, 30]
  | 102 => [31, 29, 32]
  | 103 => [33, 30, 31]
  | 104 => [32, 30, 33]
  | 105 => [34, 31, 32]
  | 106 => [33, 31, 34]
  | 107 => [35, 32, 33]
  | 108 => [34, 32, 35]
  | 109 => [36, 33, 34]
  | 110 => [35, 33, 36]
  | 111 => [37, 34, 35]
  | 112 => [36, 34, 37]
  | 113 => [38, 35, 36]
  | 114 => [37, 35, 38]
  | 115 => [39, 36, 37]
  | 116 => [38, 36, 39]
  | 117 => [40, 37, 38]
  | 118 => [39, 37, 40]
  | 119 => [41, 38, 39]
  | 120 => [41, 39, 40]
  | 121 => [41, 40, 38]
  | _ => []

private def good := Finset.Icc 49 114
private def bad : Finset Edge := ([(0, 42), (0, 43), (0, 44), (1, 42), (1, 44), (1, 45), (1, 46), (2, 42), (2, 43), (2, 45), (2, 47), (2, 48), (39, 115), (39, 116), (39, 118), (39, 119), (39, 120), (40, 117), (40, 118), (40, 120), (40, 121), (41, 119), (41, 120), (41, 121)] : List Edge).toFinset
private def deficit (e : Edge) : ℕ := 14 - ((ringAt e.1).length + (ringAt e.2).length)
private def penalty (e : Edge) : ℕ := if e ∈ bad then deficit e else 0

end PlaneWitness

open PlaneWitness

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem local_stars : ∀ u ∈ Finset.range 122,
    (ringAt u).Nodup ∧ u ∉ ringAt u ∧ 3 ≤ (ringAt u).length ∧
    ∀ v ∈ ringAt u, v < 122 ∧ u ∈ ringAt v ∧
      turn ringAt v (turn ringAt u v) = u ∧ turn ringAt (turn ringAt u v) u = v := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem connected_ranks : ∀ u ∈ Finset.range 122, u ≠ 0 →
    ∃ v ∈ ringAt u, v < u := by decide +kernel

set_option maxRecDepth 12000 in
private theorem euler : (∑ u ∈ Finset.range 122, (ringAt u).length) + 12 = 6 * 122 := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem local_charges : ∀ u ∈ Finset.range 122, ∀ v ∈ ringAt u, u < v →
    u ∉ good ∧ 14 + (if v ∈ good then 1 else 0) ≤
      (ringAt u).length + (ringAt v).length + penalty (u,v) := by decide +kernel

set_option maxRecDepth 12000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338378.main) := by
  intro h
  have hs : sphereTriangulation 122 ringAt :=
    ⟨by decide, local_stars, ⟨id, connected_ranks⟩, euler⟩
  have hp : planar 122 ringAt := ⟨122, le_rfl, ringAt, hs, fun _ _ _ hv => hv⟩
  obtain ⟨C, hCE, hcover, hcost⟩ := h 122 ringAt hp (by
    intro u hu
    obtain ⟨hn, _, hd, hnb⟩ := local_stars u hu
    exact ⟨hn, hd, fun v hv => ⟨(hnb v hv).1, (hnb v hv).2.1⟩⟩)
  have hh (e : Edge) (he : e ∈ C) := by
    obtain ⟨huv, hv, hadj⟩ := hCE e he
    exact local_charges e.1 (Finset.mem_range.mpr (huv.trans hv)) e.2 hadj huv
  have goodV : good ⊆ Finset.range 122 := by decide +kernel
  let selected := C.filter (fun e => e.2 ∈ good)
  have hgood : good ⊆ selected.image Prod.snd := by
    intro v hv
    obtain ⟨e, he, hi⟩ := hcover v (goodV hv)
    have h2 : e.2 = v := hi.resolve_left (fun h1 => (hh e he).1 (h1 ▸ hv))
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h2 ▸ hv⟩, h2⟩
  have card_bound := (Finset.card_le_card hgood).trans Finset.card_image_le
  have card_good : good.card = 66 := by decide +kernel
  have total_deficit : ∑ e ∈ bad, deficit e = 64 := by decide +kernel
  have penalty_bound : ∑ e ∈ C, penalty e ≤ 64 := by
    simp only [penalty, ← Finset.sum_filter]
    rw [← total_deficit]
    exact Finset.sum_le_sum_of_subset fun e he => (Finset.mem_filter.mp he).2
  have total := Finset.sum_le_sum (s := C) fun e he => (hh e he).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at total
  have count : (∑ e ∈ C, if e.2 ∈ good then 1 else 0) = selected.card := by
    simp [selected, Finset.sum_boole]
  rw [count] at total
  simp only [Finset.sum_const, smul_eq_mul] at total
  have penalty_pair : ∑ e ∈ C, penalty (e.1, e.2) ≤ 64 := penalty_bound
  omega
