import OMAStatements.S_mo_326843

namespace OMA.S_mo_326843

private theorem word_append (p q : List ℕ) : word (p ++ q) = word p * word q := by
  simp [word]

private theorem dynkin_word (p : List ℕ) : dynkin (word p) = leftNormed p := by
  simp [dynkin, word]

private theorem bracket_append (p : List ℕ) (hp : p ≠ []) (i : ℕ) :
    leftNormed (p ++ [i]) = ⁅leftNormed p, word [i]⁆ := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons j q => simp [leftNormed, List.foldl_append]

private theorem dynkin_append (p : List ℕ) (hp : p ≠ []) (b : A) (i : ℕ) :
    dynkin ((word p * b) * word [i]) = ⁅dynkin (word p * b), word [i]⁆ := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp [Ring.lie_def]
  | add b c hb hc =>
    simp only [mul_add, add_mul, map_add, hb, hc, Ring.lie_def]
    noncomm_ring
  | single w r =>
    simp only [word, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      dynkin, MonoidAlgebra.liftNC_single]
    change (r : A) * leftNormed ((p ++ FreeMonoid.toList w) ++ [i]) =
      ⁅(r : A) * leftNormed (p ++ FreeMonoid.toList w), word [i]⁆
    rw [bracket_append _ (List.append_ne_nil_of_left_ne_nil hp _) i]
    simp only [Ring.lie_def, ← zsmul_eq_mul, smul_sub, smul_mul_assoc, mul_smul_comm]

private theorem dynkin_bracket (s p : List ℕ) (hp : p ≠ []) :
    dynkin (word p * leftNormed s) = ⁅leftNormed p, leftNormed s⁆ := by
  induction s using List.reverseRecOn generalizing p with
  | nil => simp [leftNormed, Ring.lie_def]
  | append_singleton s i ih =>
    rcases eq_or_ne s [] with rfl | hs
    · change dynkin (word p * word [i]) = ⁅leftNormed p, word [i]⁆
      rw [← word_append, dynkin_word, bracket_append p hp]
    · rw [bracket_append s hs]
      calc
        dynkin (word p * ⁅leftNormed s, word [i]⁆) =
            dynkin ((word p * leftNormed s) * word [i]) -
              dynkin (word (p ++ [i]) * leftNormed s) := by
                rw [Ring.lie_def, mul_sub, map_sub, word_append, mul_assoc, mul_assoc]
        _ = ⁅⁅leftNormed p, leftNormed s⁆, word [i]⁆ -
              ⁅⁅leftNormed p, word [i]⁆, leftNormed s⁆ := by
                rw [dynkin_append p hp, ih p hp, ih (p ++ [i]) (by simp),
                  bracket_append p hp]
        _ = ⁅leftNormed p, ⁅leftNormed s, word [i]⁆⁆ := by
                simp only [Ring.lie_def]
                noncomm_ring

end OMA.S_mo_326843

open OMA.S_mo_326843

theorem OMA.solution : type_of% @OMA.S_mo_326843.main := by
  intro k l _ hl
  apply dynkin_bracket
  apply List.ne_nil_of_length_pos
  simpa using hl
