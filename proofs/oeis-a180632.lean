import OMAStatements.S_oeis_a180632
import Mathlib.Tactic

namespace OMA.P_oeis_a180632

open OMA.S_oeis_a180632

private def c0 : List (Fin 6) :=
  [
  0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 5, 1, 2, 3, 4, 0, 1, 5, 2, 3, 4, 0, 1, 2, 5, 3, 4, 0,
  2, 1, 5, 3, 4, 0, 2, 5, 1, 3, 4, 0, 2, 5, 3, 1, 4, 0, 2, 5, 3, 4, 1, 0, 2
  ]

private def c1 : List (Fin 6) :=
  [
  5, 3, 4, 0, 1, 2, 3, 5, 4, 0, 1, 2, 3, 0, 4, 5, 1, 2, 3, 0, 4, 1, 5, 2, 3, 0, 4, 1, 2, 5,
  3, 0, 4, 1, 2, 3, 5, 0, 4, 1, 2, 3, 0, 5, 4, 1, 2, 3, 0, 1, 4, 5, 2, 3, 0
  ]

private def c2 : List (Fin 6) :=
  [
  1, 4, 2, 5, 3, 0, 1, 4, 2, 3, 5, 0, 1, 4, 2, 3, 0, 5, 1, 4, 2, 3, 0, 1, 5, 4, 2, 3, 0, 1,
  2, 4, 5, 3, 0, 1, 2, 4, 3, 5, 0, 1, 2, 4, 3, 0, 5, 1, 2, 4, 3, 0, 1, 5, 2
  ]

private def c3 : List (Fin 6) :=
  [
  4, 3, 0, 1, 2, 5, 4, 3, 0, 2, 1, 5, 4, 3, 2, 0, 1, 5, 3, 4, 2, 0, 5, 1, 3, 2, 4, 0, 5, 1,
  3, 2, 0, 4, 5, 1, 3, 2, 0, 5, 4, 1, 3, 2, 0, 5, 1, 4, 3, 2, 0, 5, 1, 3, 4
  ]

private def c4 : List (Fin 6) :=
  [
  2, 0, 5, 3, 1, 4, 2, 0, 3, 5, 1, 4, 2, 0, 3, 1, 5, 4, 2, 0, 3, 1, 4, 5, 2, 0, 3, 1, 4, 2,
  5, 0, 3, 1, 4, 2, 0, 5, 3, 4, 1, 2, 0, 3, 5, 4, 1, 2, 0, 3, 4, 5, 1, 2, 0
  ]

private def c5 : List (Fin 6) :=
  [
  3, 4, 1, 5, 2, 0, 3, 4, 1, 2, 5, 0, 3, 4, 1, 2, 0, 5, 3, 4, 2, 1, 0, 5, 3, 4, 2, 0, 1, 5,
  3, 2, 4, 0, 1, 5, 3, 2, 0, 4, 1, 5, 3, 2, 0, 1, 4, 5, 3, 2, 1, 0, 4, 5, 3
  ]

private def c6 : List (Fin 6) :=
  [
  1, 2, 0, 4, 3, 5, 1, 2, 0, 4, 3, 1, 5, 2, 0, 4, 3, 1, 2, 5, 0, 4, 3, 1, 2, 0, 5, 4, 3, 1,
  2, 0, 4, 5, 3, 1, 0, 2, 4, 5, 3, 1, 0, 4, 2, 5, 1, 3, 0, 4, 2, 5, 1, 0, 3
  ]

private def c7 : List (Fin 6) :=
  [
  4, 2, 5, 1, 0, 4, 3, 2, 5, 1, 0, 4, 2, 3, 5, 1, 0, 2, 4, 3, 5, 1, 0, 2, 3, 4, 5, 1, 0, 2,
  3, 5, 4, 1, 0, 2, 3, 5, 1, 4, 0, 2, 3, 5, 1, 0, 4, 2, 5, 3, 1, 0, 4, 5, 2
  ]

private def c8 : List (Fin 6) :=
  [
  3, 1, 0, 5, 4, 2, 3, 1, 0, 5, 2, 4, 3, 1, 0, 5, 2, 3, 4, 1, 0, 5, 2, 3, 1, 4, 0, 5, 2, 3,
  1, 0, 4, 5, 3, 2, 1, 4, 0, 5, 3, 2, 1, 4, 5, 0, 3, 2, 1, 4, 5, 3, 0, 2, 1
  ]

private def c9 : List (Fin 6) :=
  [
  4, 5, 3, 2, 0, 1, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 5, 0, 4, 2, 3, 1, 5, 0, 2, 4, 3, 1, 5,
  0, 2, 3, 4, 1, 5, 0, 2, 3, 1, 4, 5, 0, 2, 3, 1, 5, 4, 0, 2, 3, 1, 5, 0, 4
  ]

private def c10 : List (Fin 6) :=
  [
  2, 1, 3, 5, 4, 0, 2, 1, 3, 5, 4, 2, 0, 1, 3, 5, 2, 4, 0, 1, 3, 5, 2, 0, 4, 1, 3, 5, 2, 0,
  1, 4, 3, 5, 2, 1, 0, 4, 3, 5, 2, 1, 4, 0, 3, 5, 2, 1, 4, 3, 0, 5, 2, 1, 4
  ]

private def c11 : List (Fin 6) :=
  [
  3, 5, 0, 2, 1, 4, 3, 5, 2, 0, 1, 3, 4, 5, 2, 1, 0, 3, 4, 5, 2, 1, 3, 0, 4, 5, 2, 1, 3, 4,
  0, 5, 2, 1, 3, 4, 5, 0, 2, 1, 3, 4, 5, 2, 0, 1, 3, 5, 4, 2, 1, 0, 3, 5, 4
  ]

private def c12 : List (Fin 6) :=
  [
  2, 1, 3, 0, 5, 4, 2, 1, 3, 5, 0, 4, 2, 1, 5, 3, 0, 4, 2, 1, 5, 0, 3, 4, 2, 1, 5, 0, 4, 3,
  2, 1, 5, 4, 0, 3, 2, 5, 1, 4, 0, 3, 2, 5, 4, 1, 0, 3, 2, 4, 5, 1, 0, 3, 2
  ]

private def c13 : List (Fin 6) :=
  [
  4, 1, 5, 0, 3, 2, 4, 1, 0, 5, 3, 2, 4, 1, 0, 3, 5, 2, 4, 1, 0, 3, 2, 5, 4, 0, 1, 3, 2, 5,
  0, 4, 1, 3, 2, 5, 0, 1, 4, 3, 2, 5, 0, 1, 3, 4, 2, 5, 0, 1, 3, 2, 4, 5, 0
  ]

private def c14 : List (Fin 6) :=
  [
  1, 3, 2, 5, 4, 0, 3, 1, 2, 4, 5, 0, 3, 1, 2, 4, 0, 5, 3, 1, 2, 4, 0, 3, 5, 1, 2, 4, 0, 3,
  1, 5, 2, 4, 0, 3, 1, 2, 5, 4, 0, 3, 2, 1, 5, 4, 3, 0, 2, 5, 1, 4, 3, 0, 2
  ]

private def c15 : List (Fin 6) :=
  [
  5, 4, 1, 3, 0, 2, 4, 5, 1, 3, 0, 2, 4, 1, 5, 3, 0, 2, 4, 1, 3, 5, 0, 2, 4, 1, 3, 0, 5, 2,
  4, 1, 3, 0, 2, 5, 4, 3, 1, 0, 2, 5, 4, 3, 0, 1, 2
  ]

private def chunkList : List (List (Fin 6)) :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]

/-- Robin Houston's 2014 superpermutation of `Fin 6` of length `872 < 873 = A007489(6)`. -/
private def houston872 : List (Fin 6) :=
  chunkList.flatten

private def sl0 : List (Fin 6) := c0
private def sl1 : List (Fin 6) := c0.drop 50 ++ c1
private def sl2 : List (Fin 6) := c1.drop 50 ++ c2
private def sl3 : List (Fin 6) := c2.drop 50 ++ c3
private def sl4 : List (Fin 6) := c3.drop 50 ++ c4
private def sl5 : List (Fin 6) := c4.drop 50 ++ c5
private def sl6 : List (Fin 6) := c5.drop 50 ++ c6
private def sl7 : List (Fin 6) := c6.drop 50 ++ c7
private def sl8 : List (Fin 6) := c7.drop 50 ++ c8
private def sl9 : List (Fin 6) := c8.drop 50 ++ c9
private def sl10 : List (Fin 6) := c9.drop 50 ++ c10
private def sl11 : List (Fin 6) := c10.drop 50 ++ c11
private def sl12 : List (Fin 6) := c11.drop 50 ++ c12
private def sl13 : List (Fin 6) := c12.drop 50 ++ c13
private def sl14 : List (Fin 6) := c13.drop 50 ++ c14
private def sl15 : List (Fin 6) := c14.drop 50 ++ c15

private lemma chunk_len (k : Fin 16) :
    (chunkList.getD k.val []).length = if k.val < 15 then 55 else 47 := by
  fin_cases k <;> rfl

private lemma houston872_length : houston872.length = 872 := by
  have h0 : c0.length = 55 := rfl
  have h1 : c1.length = 55 := rfl
  have h2 : c2.length = 55 := rfl
  have h3 : c3.length = 55 := rfl
  have h4 : c4.length = 55 := rfl
  have h5 : c5.length = 55 := rfl
  have h6 : c6.length = 55 := rfl
  have h7 : c7.length = 55 := rfl
  have h8 : c8.length = 55 := rfl
  have h9 : c9.length = 55 := rfl
  have h10 : c10.length = 55 := rfl
  have h11 : c11.length = 55 := rfl
  have h12 : c12.length = 55 := rfl
  have h13 : c13.length = 55 := rfl
  have h14 : c14.length = 55 := rfl
  have h15 : c15.length = 47 := rfl
  rw [houston872, List.length_flatten, chunkList]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  decide

private lemma getElem?_mid {α : Type*} (pre mid suf : List α) (i : ℕ) (hi : i < mid.length) :
    (pre ++ (mid ++ suf))[pre.length + i]? = mid[i]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]

private lemma getElem?_overlap {α : Type*} (pre a b suf : List α) (d : ℕ)
    (hd : d ≤ a.length) (i : ℕ) (hi : i < (a.drop d ++ b).length) :
    (pre ++ (a ++ (b ++ suf)))[pre.length + d + i]? = (a.drop d ++ b)[i]? := by
  have h1 : pre ++ (a ++ (b ++ suf)) = (pre ++ a.take d) ++ ((a.drop d ++ b) ++ suf) := by
    have ha : a = a.take d ++ a.drop d := (List.take_append_drop d a).symm
    conv_lhs => rw [ha]
    simp only [List.append_assoc]
  have hlen : (pre ++ a.take d).length = pre.length + d := by
    simp [List.length_append, List.length_take, Nat.min_eq_left hd]
  rw [h1, ← hlen]
  exact getElem?_mid (pre ++ a.take d) (a.drop d ++ b) suf i hi

private lemma slice_embed (k : Fin 16) :
    let sl := ([sl0, sl1, sl2, sl3, sl4, sl5, sl6, sl7, sl8, sl9, sl10, sl11, sl12, sl13, sl14, sl15].getD k.val [])
    let base := if k.val = 0 then 0 else 55 * k.val - 5
    base + sl.length ≤ houston872.length ∧
    ∀ i < sl.length, houston872[base + i]? = sl[i]? := by
  have hc0 : c0.length = 55 := rfl
  have hc1 : c1.length = 55 := rfl
  have hc2 : c2.length = 55 := rfl
  have hc3 : c3.length = 55 := rfl
  have hc4 : c4.length = 55 := rfl
  have hc5 : c5.length = 55 := rfl
  have hc6 : c6.length = 55 := rfl
  have hc7 : c7.length = 55 := rfl
  have hc8 : c8.length = 55 := rfl
  have hc9 : c9.length = 55 := rfl
  have hc10 : c10.length = 55 := rfl
  have hc11 : c11.length = 55 := rfl
  have hc12 : c12.length = 55 := rfl
  have hc13 : c13.length = 55 := rfl
  have hc14 : c14.length = 55 := rfl
  have hc15 : c15.length = 47 := rfl
  have hflat : houston872 = c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++
      (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15)))))))))))))) := by
    simp [houston872, chunkList]
  fin_cases k
  · -- k = 0
    refine ⟨by simp [sl0, hc0, houston872_length], fun i hi => ?_⟩
    dsimp only at hi ⊢
    simp only [↓reduceIte, zero_add, List.getD, List.getElem?_cons_zero, Option.getD_some] at hi ⊢
    rw [hflat]; exact List.getElem?_append_left hi
  · -- k = 1
    refine ⟨by simp [sl1, hc0, hc1, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap [] c0 c1 (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15))))))))))))) 50 (by omega) i hi
    simpa [hflat, sl1] using h
  · -- k = 2
    refine ⟨by simp [sl2, hc1, hc2, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap c0 c1 c2 (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15)))))))))))) 50 (by omega) i hi
    simpa [hflat, sl2, hc0, List.append_assoc] using h
  · -- k = 3
    refine ⟨by simp [sl3, hc2, hc3, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1) c2 c3 (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15))))))))))) 50 (by omega) i hi
    simpa [hflat, sl3, hc0, hc1, List.append_assoc] using h
  · -- k = 4
    refine ⟨by simp [sl4, hc3, hc4, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2) c3 c4 (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15)))))))))) 50 (by omega) i hi
    simpa [hflat, sl4, hc0, hc1, hc2, List.append_assoc] using h
  · -- k = 5
    refine ⟨by simp [sl5, hc4, hc5, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3) c4 c5 (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15))))))))) 50 (by omega) i hi
    simpa [hflat, sl5, hc0, hc1, hc2, hc3, List.append_assoc] using h
  · -- k = 6
    refine ⟨by simp [sl6, hc5, hc6, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4) c5 c6 (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15)))))))) 50 (by omega) i hi
    simpa [hflat, sl6, hc0, hc1, hc2, hc3, hc4, List.append_assoc] using h
  · -- k = 7
    refine ⟨by simp [sl7, hc6, hc7, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5) c6 c7 (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15))))))) 50 (by omega) i hi
    simpa [hflat, sl7, hc0, hc1, hc2, hc3, hc4, hc5, List.append_assoc] using h
  · -- k = 8
    refine ⟨by simp [sl8, hc7, hc8, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6) c7 c8 (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15)))))) 50 (by omega) i hi
    simpa [hflat, sl8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, List.append_assoc] using h
  · -- k = 9
    refine ⟨by simp [sl9, hc8, hc9, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7) c8 c9 (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15))))) 50 (by omega) i hi
    simpa [hflat, sl9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, List.append_assoc] using h
  · -- k = 10
    refine ⟨by simp [sl10, hc9, hc10, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8) c9 c10 (c11 ++ (c12 ++ (c13 ++ (c14 ++ c15)))) 50 (by omega) i hi
    simpa [hflat, sl10, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, List.append_assoc] using h
  · -- k = 11
    refine ⟨by simp [sl11, hc10, hc11, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9) c10 c11 (c12 ++ (c13 ++ (c14 ++ c15))) 50 (by omega) i hi
    simpa [hflat, sl11, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, List.append_assoc] using h
  · -- k = 12
    refine ⟨by simp [sl12, hc11, hc12, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10) c11 c12 (c13 ++ (c14 ++ c15)) 50 (by omega) i hi
    simpa [hflat, sl12, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, List.append_assoc] using h
  · -- k = 13
    refine ⟨by simp [sl13, hc12, hc13, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11) c12 c13 (c14 ++ c15) 50 (by omega) i hi
    simpa [hflat, sl13, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, List.append_assoc] using h
  · -- k = 14
    refine ⟨by simp [sl14, hc13, hc14, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12) c13 c14 c15 50 (by omega) i hi
    simpa [hflat, sl14, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, List.append_assoc] using h
  · -- k = 15
    refine ⟨by simp [sl15, hc14, hc15, houston872_length], fun i hi => ?_⟩
    have h := getElem?_overlap (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13) c14 c15 [] 50 (by omega) i hi
    simpa [hflat, sl15, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, List.append_assoc] using h

private abbrev Tup6 := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6

private def isPermTup (t : Tup6) : Bool :=
  let (a, b, c, d, e, f) := t
  a != b && a != c && a != d && a != e && a != f &&
  b != c && b != d && b != e && b != f &&
  c != d && c != e && c != f &&
  d != e && d != f &&
  e != f

private def ltCount (S : List ℕ) (x : ℕ) : ℕ :=
  (S.filter (fun s => decide (s < x))).length

private def lehmer (t : Tup6) : ℕ :=
  let (a, b, c, d, e, _) := t
  let d0 := a.val
  let d1 := b.val - ltCount [a.val] b.val
  let d2 := c.val - ltCount [a.val, b.val] c.val
  let d3 := d.val - ltCount [a.val, b.val, c.val] d.val
  let d4 := e.val - ltCount [a.val, b.val, c.val, d.val] e.val
  (((d0 * 5 + d1) * 4 + d2) * 3 + d3) * 2 + d4

private lemma ltCount_le_card_lt (S : List ℕ) (hnodup : S.Nodup) (x : ℕ)
    (hbound : ∀ s ∈ S, s < 6) (hx : x < 6) (hxnot : x ∉ S) :
    x - ltCount S x < 6 - S.length := by
  have h1 : (S.filter (fun s => decide (s < x))).length + (S.filter (fun s => decide (x < s))).length = S.length := by
    induction S with
    | nil => simp
    | cons a rest ih =>
      have hne : a ≠ x := fun h => hxnot (by rw [h]; exact List.mem_cons_self)
      have hrest : x ∉ rest := fun h => hxnot (List.mem_cons_of_mem _ h)
      have hnd : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hbd : ∀ s ∈ rest, s < 6 := fun s hs => hbound s (List.mem_cons_of_mem _ hs)
      have hih := ih hnd hbd hrest
      simp only [List.filter_cons, List.length_cons]
      by_cases hax : a < x
      · have hnot : ¬ (x < a) := by omega
        simp only [hax, hnot, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
        omega
      · have hgt : x < a := by omega
        simp only [hax, hgt, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
        omega
  have hgt_le : (S.filter (fun s => decide (x < s))).length ≤ 5 - x := by
    have hsub : (S.filter (fun s => decide (x < s))).toFinset ⊆ Finset.Ioo x 6 := by
      intro s hs
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hs
      exact Finset.mem_Ioo.mpr ⟨hs.2, hbound s hs.1⟩
    have hnd : (S.filter (fun s => decide (x < s))).Nodup := hnodup.filter _
    have hcard : (S.filter (fun s => decide (x < s))).length =
        (S.filter (fun s => decide (x < s))).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have hle : (S.filter (fun s => decide (x < s))).length ≤ 6 - x - 1 := by
      rw [hcard]
      calc (S.filter (fun s => decide (x < s))).toFinset.card
          ≤ (Finset.Ioo x 6).card := Finset.card_le_card hsub
        _ = 6 - x - 1 := Nat.card_Ioo x 6
    omega
  have hlt_le : (S.filter (fun s => decide (s < x))).length ≤ x := by
    have hsub : (S.filter (fun s => decide (s < x))).toFinset ⊆ Finset.range x := by
      intro s hs
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hs
      exact Finset.mem_range.mpr hs.2
    have hnd : (S.filter (fun s => decide (s < x))).Nodup := hnodup.filter _
    have hcard : (S.filter (fun s => decide (s < x))).length =
        (S.filter (fun s => decide (s < x))).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  unfold ltCount
  omega

private lemma ltCount_split (S : List ℕ) {x y : ℕ} (hxnot : x ∉ S) (hxy : x < y) :
    ltCount S y = ltCount S x + (S.filter (fun s => decide (x < s ∧ s < y))).length := by
  unfold ltCount
  induction S with
  | nil => simp
  | cons a rest ih =>
    have hne : a ≠ x := fun h => hxnot (by rw [h]; exact List.mem_cons_self)
    have hrest : x ∉ rest := fun h => hxnot (List.mem_cons_of_mem _ h)
    have hih := ih hrest
    simp only [List.filter_cons]
    by_cases hay : a < y
    · by_cases hax : a < x
      · have hnot : ¬ (x < a ∧ a < y) := by omega
        rw [decide_eq_true hay, decide_eq_true hax, decide_eq_false hnot]
        simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · have hmid : x < a ∧ a < y := by omega
        rw [decide_eq_true hay, decide_eq_false hax, decide_eq_true hmid]
        simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
    · have hnotx : ¬ (a < x) := by omega
      have hnotm : ¬ (x < a ∧ a < y) := by omega
      rw [decide_eq_false hay, decide_eq_false hnotx, decide_eq_false hnotm]
      simp only [Bool.false_eq_true, ite_false]; omega

private lemma rank_strictMono (S : List ℕ) (hnodup : S.Nodup) {x y : ℕ}
    (hxnot : x ∉ S) (hxy : x < y) :
    x - ltCount S x < y - ltCount S y := by
  have hle_x : ltCount S x ≤ x := by
    have hsub : (S.filter (fun s => decide (s < x))).toFinset ⊆ Finset.range x := by
      intro s hs
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hs
      exact Finset.mem_range.mpr hs.2
    have hnd : (S.filter (fun s => decide (s < x))).Nodup := hnodup.filter _
    have hcard := (List.toFinset_card_of_nodup hnd).symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    unfold ltCount; omega
  have hdiff := ltCount_split S hxnot hxy
  have hmid : (S.filter (fun s => decide (x < s ∧ s < y))).length ≤ y - x - 1 := by
    have hsub : (S.filter (fun s => decide (x < s ∧ s < y))).toFinset ⊆ Finset.Ioo x y := by
      intro s hs
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hs
      exact Finset.mem_Ioo.mpr hs.2
    have hnd : (S.filter (fun s => decide (x < s ∧ s < y))).Nodup := hnodup.filter _
    have hcard := (List.toFinset_card_of_nodup hnd).symm
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Ioo] at hle
    omega
  omega

private lemma rank_inj (S : List ℕ) (hnodup : S.Nodup) {x y : ℕ}
    (hxnot : x ∉ S) (hynot : y ∉ S)
    (heq : x - ltCount S x = y - ltCount S y) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have := rank_strictMono S hnodup hxnot hlt; omega
  · rfl
  · have := rank_strictMono S hnodup hynot hgt; omega

private lemma permTup_nodup (t : Tup6) (hp : isPermTup t = true) :
    [t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.val].Nodup := by
  rcases t with ⟨a, b, c, d, e, f⟩
  unfold isPermTup at hp
  simp only [Bool.and_eq_true, bne_iff_ne] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hae⟩, haf⟩, hbc⟩, hbd⟩, hbe⟩, hbf⟩, hcd⟩, hce⟩, hcf⟩, hde⟩, hdf⟩, hef⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true]
  exact ⟨⟨fun h => hab (Fin.ext h), fun h => hac (Fin.ext h), fun h => had (Fin.ext h),
          fun h => hae (Fin.ext h), fun h => haf (Fin.ext h)⟩,
         ⟨fun h => hbc (Fin.ext h), fun h => hbd (Fin.ext h), fun h => hbe (Fin.ext h),
          fun h => hbf (Fin.ext h)⟩,
         ⟨fun h => hcd (Fin.ext h), fun h => hce (Fin.ext h), fun h => hcf (Fin.ext h)⟩,
         ⟨fun h => hde (Fin.ext h), fun h => hdf (Fin.ext h)⟩,
         fun h => hef (Fin.ext h)⟩

private lemma permTup_digits_lt (t : Tup6) (hp : isPermTup t = true) :
    t.1.val < 6 ∧
    t.2.1.val - ltCount [t.1.val] t.2.1.val < 5 ∧
    t.2.2.1.val - ltCount [t.1.val, t.2.1.val] t.2.2.1.val < 4 ∧
    t.2.2.2.1.val - ltCount [t.1.val, t.2.1.val, t.2.2.1.val] t.2.2.2.1.val < 3 ∧
    t.2.2.2.2.1.val - ltCount [t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val] t.2.2.2.2.1.val < 2 := by
  have hnd := permTup_nodup t hp
  rcases t with ⟨a, b, c, d, e, f⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  refine ⟨a.isLt, ?_, ?_, ?_, ?_⟩
  · exact ltCount_le_card_lt [a.val] (by simp) b.val (by simp [a.isLt]) b.isLt (by simp; tauto)
  · exact ltCount_le_card_lt [a.val, b.val] (by simp; tauto) c.val (by simp [a.isLt, b.isLt]) c.isLt (by simp; tauto)
  · exact ltCount_le_card_lt [a.val, b.val, c.val] (by simp; tauto) d.val (by simp [a.isLt, b.isLt, c.isLt]) d.isLt (by simp; tauto)
  · exact ltCount_le_card_lt [a.val, b.val, c.val, d.val] (by simp; tauto) e.val (by simp [a.isLt, b.isLt, c.isLt, d.isLt]) e.isLt (by simp; tauto)

private lemma mixed_radix_lt {d0 d1 d2 d3 d4 : ℕ}
    (h0 : d0 < 6) (h1 : d1 < 5) (h2 : d2 < 4) (h3 : d3 < 3) (h4 : d4 < 2) :
    (((d0 * 5 + d1) * 4 + d2) * 3 + d3) * 2 + d4 < 720 := by
  omega

private lemma mixed_radix_inj {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ}
    (ha1 : a1 < 5) (ha2 : a2 < 4) (ha3 : a3 < 3) (ha4 : a4 < 2)
    (hb1 : b1 < 5) (hb2 : b2 < 4) (hb3 : b3 < 3) (hb4 : b4 < 2)
    (heq : (((a0 * 5 + a1) * 4 + a2) * 3 + a3) * 2 + a4 =
           (((b0 * 5 + b1) * 4 + b2) * 3 + b3) * 2 + b4) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  omega

private lemma lehmer_lt_720 (t : Tup6) (hp : isPermTup t = true) : lehmer t < 720 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := permTup_digits_lt t hp
  rcases t with ⟨a, b, c, d, e, f⟩
  exact mixed_radix_lt h0 h1 h2 h3 h4

private lemma permTup_sum (t : Tup6) (hp : isPermTup t = true) :
    t.1.val + t.2.1.val + t.2.2.1.val + t.2.2.2.1.val + t.2.2.2.2.1.val + t.2.2.2.2.2.val = 15 := by
  have hnd := permTup_nodup t hp
  set L := [t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val, t.2.2.2.2.1.val, t.2.2.2.2.2.val]
  have hsub : L.toFinset ⊆ Finset.range 6 := by
    intro x hx
    rw [List.mem_toFinset] at hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.isLt _
  have hcard : L.toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  have heq : L.toFinset = Finset.range 6 := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard])
  have hsum : L.sum = ∑ x ∈ L.toFinset, x := by
    have h := List.sum_toFinset (fun x : ℕ => x) hnd
    simpa using h.symm
  rw [heq] at hsum
  have h15 : ∑ x ∈ Finset.range 6, x = 15 := by decide
  rw [h15] at hsum
  simp only [L, List.sum_cons, List.sum_nil, add_zero] at hsum
  omega

private lemma lehmer_inj (t1 t2 : Tup6) (hp1 : isPermTup t1 = true) (hp2 : isPermTup t2 = true)
    (heq : lehmer t1 = lehmer t2) : t1 = t2 := by
  obtain ⟨_, h1, h2, h3, h4⟩ := permTup_digits_lt t1 hp1
  obtain ⟨_, g1, g2, g3, g4⟩ := permTup_digits_lt t2 hp2
  have hnd1 := permTup_nodup t1 hp1
  have hnd2 := permTup_nodup t2 hp2
  have hsum1 := permTup_sum t1 hp1
  have hsum2 := permTup_sum t2 hp2
  rcases t1 with ⟨a1, b1, c1, d1, e1, f1⟩
  rcases t2 with ⟨a2, b2, c2, d2, e2, f2⟩
  unfold lehmer at heq
  dsimp only at heq h1 h2 h3 h4 g1 g2 g3 g4 hnd1 hnd2 hsum1 hsum2
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := mixed_radix_inj h1 h2 h3 h4 g1 g2 g3 g4 heq
  have ha : a1 = a2 := Fin.ext hd0
  subst ha
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd1 hnd2
  rcases hnd1 with ⟨⟨hab1, hac1, had1, hae1, _⟩, ⟨hbc1, hbd1, hbe1, _⟩, ⟨hcd1, hce1, _⟩, ⟨hde1, _⟩, _⟩
  rcases hnd2 with ⟨⟨hab2, hac2, had2, hae2, _⟩, ⟨hbc2, hbd2, hbe2, _⟩, ⟨hcd2, hce2, _⟩, ⟨hde2, _⟩, _⟩
  have hb : b1 = b2 := Fin.ext (rank_inj [a1.val] (List.nodup_singleton _)
    (by simp only [List.mem_singleton]; exact Ne.symm hab1)
    (by simp only [List.mem_singleton]; exact Ne.symm hab2) hd1)
  subst hb
  have hnd_ab : [a1.val, b1.val].Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil, and_true, not_false_eq_true]
    exact hab1
  have hc : c1 = c2 := Fin.ext (rank_inj [a1.val, b1.val] hnd_ab
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm hac1, Ne.symm hbc1⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm hac2, Ne.symm hbc2⟩) hd2)
  subst hc
  have hnd_abc : [a1.val, b1.val, c1.val].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hab1, hac1⟩, hbc1⟩
  have hd : d1 = d2 := Fin.ext (rank_inj [a1.val, b1.val, c1.val] hnd_abc
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm had1, Ne.symm hbd1, Ne.symm hcd1⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm had2, Ne.symm hbd2, Ne.symm hcd2⟩) hd3)
  subst hd
  have hnd_abcd : [a1.val, b1.val, c1.val, d1.val].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hab1, hac1, had1⟩, ⟨hbc1, hbd1⟩, hcd1⟩
  have he : e1 = e2 := Fin.ext (rank_inj [a1.val, b1.val, c1.val, d1.val] hnd_abcd
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm hae1, Ne.symm hbe1, Ne.symm hce1, Ne.symm hde1⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm hae2, Ne.symm hbe2, Ne.symm hce2, Ne.symm hde2⟩) hd4)
  subst he
  have hf : f1 = f2 := Fin.ext (by omega)
  subst hf
  rfl

private def allWindows : ℕ → List (Fin 6) → List (ℕ × Tup6)
  | i, a :: b :: c :: d :: e :: f :: rest =>
      (i, (a, b, c, d, e, f)) :: allWindows (i + 1) (b :: c :: d :: e :: f :: rest)
  | _, _ => []

private lemma mem_allWindows :
    ∀ (l : List (Fin 6)) (k i : ℕ) (t : Tup6),
      (i, t) ∈ allWindows k l →
      k ≤ i ∧ (i - k) + 6 ≤ l.length ∧
      l[i - k]? = some t.1 ∧ l[i - k + 1]? = some t.2.1 ∧ l[i - k + 2]? = some t.2.2.1 ∧
      l[i - k + 3]? = some t.2.2.2.1 ∧ l[i - k + 4]? = some t.2.2.2.2.1 ∧ l[i - k + 5]? = some t.2.2.2.2.2 := by
  intro l
  induction l with
  | nil => intro k i t h; simp [allWindows] at h
  | cons a rest ih =>
    intro k i t h
    match rest with
    | b :: c :: d :: e :: f :: tail =>
      simp only [allWindows, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | htail
      · refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
      · obtain ⟨hki, hlen, h0, h1, h2, h3, h4, h5⟩ := ih (k + 1) i t htail
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons] at hlen ⊢; omega
        · rw [hsub]; simpa using h0
        · rw [hsub, show i - (k + 1) + 1 + 1 = (i - (k + 1) + 1) + 1 by omega]; simpa using h1
        · rw [hsub, show i - (k + 1) + 1 + 2 = (i - (k + 1) + 2) + 1 by omega]; simpa using h2
        · rw [hsub, show i - (k + 1) + 1 + 3 = (i - (k + 1) + 3) + 1 by omega]; simpa using h3
        · rw [hsub, show i - (k + 1) + 1 + 4 = (i - (k + 1) + 4) + 1 by omega]; simpa using h4
        · rw [hsub, show i - (k + 1) + 1 + 5 = (i - (k + 1) + 5) + 1 by omega]; simpa using h5
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
      simp [allWindows] at h

private def permMaskBucket (lo hi : ℕ) : List (ℕ × Tup6) → ℕ
  | [] => 0
  | (_, t) :: rest =>
      let r := permMaskBucket lo hi rest
      if isPermTup t then
        let k := lehmer t
        if lo ≤ k ∧ k < hi then (1 <<< (k - lo)) ||| r else r
      else r

private lemma exists_of_testBit_permMaskBucket (lo hi : ℕ) (L : List (ℕ × Tup6)) (j : ℕ)
    (h : (permMaskBucket lo hi L).testBit j = true) :
    ∃ p ∈ L, isPermTup p.2 = true ∧ lehmer p.2 = lo + j := by
  induction L with
  | nil => simp [permMaskBucket] at h
  | cons p rest ih =>
    rcases p with ⟨i, t⟩
    unfold permMaskBucket at h
    dsimp only at h
    by_cases hp : isPermTup t = true
    · rw [if_pos hp] at h
      by_cases hr : lo ≤ lehmer t ∧ lehmer t < hi
      · rw [if_pos hr, Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with hbit | hrest
        · rw [Nat.testBit_shiftLeft] at hbit
          have heq : lehmer t - lo = j := by
            by_contra hne
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
            have hsub : j - (lehmer t - lo) ≠ 0 := by omega
            have h1 : (1 : ℕ).testBit (j - (lehmer t - lo)) = false := by
              rcases Nat.exists_eq_succ_of_ne_zero hsub with ⟨m, hm⟩
              rw [hm]; simp [Nat.testBit_succ]
            rw [h1] at hbit; simp at hbit
          exact ⟨(i, t), List.mem_cons_self, hp, by dsimp only; omega⟩
        · obtain ⟨q, hq, hqp, hqk⟩ := ih hrest
          exact ⟨q, List.mem_cons_of_mem _ hq, hqp, hqk⟩
      · rw [if_neg hr] at h
        obtain ⟨q, hq, hqp, hqk⟩ := ih h
        exact ⟨q, List.mem_cons_of_mem _ hq, hqp, hqk⟩
    · rw [if_neg hp] at h
      obtain ⟨q, hq, hqp, hqk⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hqp, hqk⟩

private def totalBucketMask (lo hi : ℕ) : ℕ :=
  permMaskBucket lo hi (allWindows 0 sl0) |||
  permMaskBucket lo hi (allWindows 0 sl1) |||
  permMaskBucket lo hi (allWindows 0 sl2) |||
  permMaskBucket lo hi (allWindows 0 sl3) |||
  permMaskBucket lo hi (allWindows 0 sl4) |||
  permMaskBucket lo hi (allWindows 0 sl5) |||
  permMaskBucket lo hi (allWindows 0 sl6) |||
  permMaskBucket lo hi (allWindows 0 sl7) |||
  permMaskBucket lo hi (allWindows 0 sl8) |||
  permMaskBucket lo hi (allWindows 0 sl9) |||
  permMaskBucket lo hi (allWindows 0 sl10) |||
  permMaskBucket lo hi (allWindows 0 sl11) |||
  permMaskBucket lo hi (allWindows 0 sl12) |||
  permMaskBucket lo hi (allWindows 0 sl13) |||
  permMaskBucket lo hi (allWindows 0 sl14) |||
  permMaskBucket lo hi (allWindows 0 sl15)

private lemma bucket0_full : totalBucketMask 0 144 = 2 ^ 144 - 1 := by rfl
private lemma bucket1_full : totalBucketMask 144 288 = 2 ^ 144 - 1 := by rfl
private lemma bucket2_full : totalBucketMask 288 432 = 2 ^ 144 - 1 := by rfl
private lemma bucket3_full : totalBucketMask 432 576 = 2 ^ 144 - 1 := by rfl
private lemma bucket4_full : totalBucketMask 576 720 = 2 ^ 144 - 1 := by rfl

private lemma exists_window_of_slice (k : Fin 16) (lo hi j : ℕ)
    (h : (permMaskBucket lo hi (allWindows 0
      ([sl0, sl1, sl2, sl3, sl4, sl5, sl6, sl7, sl8, sl9, sl10, sl11, sl12, sl13, sl14, sl15].getD k.val []))).testBit j = true) :
    ∃ (base : ℕ) (sl : List (Fin 6)) (i : ℕ) (w : Tup6),
      base + sl.length ≤ houston872.length ∧
      (∀ idx < sl.length, houston872[base + idx]? = sl[idx]?) ∧
      (i, w) ∈ allWindows 0 sl ∧ isPermTup w = true ∧ lehmer w = lo + j := by
  obtain ⟨⟨i, w⟩, hmem, hwp, hwk⟩ := exists_of_testBit_permMaskBucket lo hi _ j h
  obtain ⟨hlen, hget⟩ := slice_embed k
  exact ⟨if k.val = 0 then 0 else 55 * k.val - 5, _, i, w, hlen, hget, hmem, hwp, hwk⟩

private lemma exists_window_of_totalBucket (lo hi j : ℕ)
    (hfull : totalBucketMask lo hi = 2 ^ 144 - 1) (hj : j < 144) :
    ∃ (base : ℕ) (sl : List (Fin 6)) (i : ℕ) (w : Tup6),
      base + sl.length ≤ houston872.length ∧
      (∀ idx < sl.length, houston872[base + idx]? = sl[idx]?) ∧
      (i, w) ∈ allWindows 0 sl ∧ isPermTup w = true ∧ lehmer w = lo + j := by
  have hbit : (totalBucketMask lo hi).testBit j = true := by
    rw [hfull, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  unfold totalBucketMask at hbit
  simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with ((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15
  · exact exists_window_of_slice 0 lo hi j h0
  · exact exists_window_of_slice 1 lo hi j h1
  · exact exists_window_of_slice 2 lo hi j h2
  · exact exists_window_of_slice 3 lo hi j h3
  · exact exists_window_of_slice 4 lo hi j h4
  · exact exists_window_of_slice 5 lo hi j h5
  · exact exists_window_of_slice 6 lo hi j h6
  · exact exists_window_of_slice 7 lo hi j h7
  · exact exists_window_of_slice 8 lo hi j h8
  · exact exists_window_of_slice 9 lo hi j h9
  · exact exists_window_of_slice 10 lo hi j h10
  · exact exists_window_of_slice 11 lo hi j h11
  · exact exists_window_of_slice 12 lo hi j h12
  · exact exists_window_of_slice 13 lo hi j h13
  · exact exists_window_of_slice 14 lo hi j h14
  · exact exists_window_of_slice 15 lo hi j h15

private lemma houston872_isSuperperm : IsSuperperm 6 houston872 := by
  intro σ
  let t : Tup6 := (σ 0, σ 1, σ 2, σ 3, σ 4, σ 5)
  have ht_perm : isPermTup t = true := by
    unfold isPermTup
    simp only [t, Bool.and_eq_true, bne_iff_ne]
    repeat' first | constructor | (intro h; exact absurd (σ.injective h) (by decide))
  have hk_lt : lehmer t < 720 := lehmer_lt_720 t ht_perm
  have hex :
      ∃ (base : ℕ) (sl : List (Fin 6)) (i : ℕ) (w : Tup6),
        base + sl.length ≤ houston872.length ∧
        (∀ idx < sl.length, houston872[base + idx]? = sl[idx]?) ∧
        (i, w) ∈ allWindows 0 sl ∧ isPermTup w = true ∧ lehmer w = lehmer t := by
    by_cases h0 : lehmer t < 144
    · simpa using exists_window_of_totalBucket 0 144 (lehmer t) bucket0_full h0
    · by_cases h1 : lehmer t < 288
      · obtain ⟨b, sl, i, w, hlen, hget, hmem, hwp, hwk⟩ :=
          exists_window_of_totalBucket 144 288 (lehmer t - 144) bucket1_full (by omega)
        exact ⟨b, sl, i, w, hlen, hget, hmem, hwp, by omega⟩
      · by_cases h2 : lehmer t < 432
        · obtain ⟨b, sl, i, w, hlen, hget, hmem, hwp, hwk⟩ :=
            exists_window_of_totalBucket 288 432 (lehmer t - 288) bucket2_full (by omega)
          exact ⟨b, sl, i, w, hlen, hget, hmem, hwp, by omega⟩
        · by_cases h3 : lehmer t < 576
          · obtain ⟨b, sl, i, w, hlen, hget, hmem, hwp, hwk⟩ :=
              exists_window_of_totalBucket 432 576 (lehmer t - 432) bucket3_full (by omega)
            exact ⟨b, sl, i, w, hlen, hget, hmem, hwp, by omega⟩
          · obtain ⟨b, sl, i, w, hlen, hget, hmem, hwp, hwk⟩ :=
              exists_window_of_totalBucket 576 720 (lehmer t - 576) bucket4_full (by omega)
            exact ⟨b, sl, i, w, hlen, hget, hmem, hwp, by omega⟩
  obtain ⟨base, sl, i, w, hblen, hget, hmem, hw_perm, hw_eq⟩ := hex
  have hwt : w = t := lehmer_inj w t hw_perm ht_perm hw_eq
  subst hwt
  obtain ⟨_, hlen, h0, h1, h2, h3, h4, h5⟩ := mem_allWindows sl 0 i t hmem
  simp only [Nat.sub_zero] at hlen h0 h1 h2 h3 h4 h5
  refine ⟨base + i, by omega, ?_⟩
  intro j
  fin_cases j
  · simpa [Nat.add_assoc] using (hget i (by omega)).trans h0
  · simpa [Nat.add_assoc] using (hget (i + 1) (by omega)).trans h1
  · simpa [Nat.add_assoc] using (hget (i + 2) (by omega)).trans h2
  · simpa [Nat.add_assoc] using (hget (i + 3) (by omega)).trans h3
  · simpa [Nat.add_assoc] using (hget (i + 4) (by omega)).trans h4
  · simpa [Nat.add_assoc] using (hget (i + 5) (by omega)).trans h5

private lemma disprove_main :
    ¬ (∀ n : ℕ, 1 ≤ n →
      (∃ w : List (Fin n), IsSuperperm n w ∧ w.length = a007489 n) ∧
      (∀ w : List (Fin n), IsSuperperm n w → a007489 n ≤ w.length)) := by
  intro h
  have hle := (h 6 (by decide)).2 houston872 houston872_isSuperperm
  have h873 : a007489 6 = 873 := by decide
  rw [h873, houston872_length] at hle
  omega

end OMA.P_oeis_a180632

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a180632.main) :=
  OMA.P_oeis_a180632.disprove_main
