import OMAReductions.R_oeis_a230223_R1
import Mathlib

open OMA.S_oeis_a230223

namespace A230223W
lemma t7 : IsTerm 7 := by unfold IsTerm; norm_num
lemma t11 : IsTerm 11 := by unfold IsTerm; norm_num
lemma t17 : IsTerm 17 := by unfold IsTerm; norm_num
lemma t19 : IsTerm 19 := by unfold IsTerm; norm_num
lemma t31 : IsTerm 31 := by unfold IsTerm; norm_num
lemma t37 : IsTerm 37 := by unfold IsTerm; norm_num
lemma t47 : IsTerm 47 := by unfold IsTerm; norm_num
lemma t59 : IsTerm 59 := by unfold IsTerm; norm_num
lemma t79 : IsTerm 79 := by unfold IsTerm; norm_num
lemma t107 : IsTerm 107 := by unfold IsTerm; norm_num
lemma t131 : IsTerm 131 := by unfold IsTerm; norm_num
lemma t151 : IsTerm 151 := by unfold IsTerm; norm_num
lemma t157 : IsTerm 157 := by unfold IsTerm; norm_num
lemma t229 : IsTerm 229 := by unfold IsTerm; norm_num
end A230223W

open A230223W in
theorem OMA.solution : OMA.R_oeis_a230223_R1.H1 := by
  intro n hn h35 hev
  interval_cases n
  · exact ⟨7, 7, 11, 11, t7, t7, t11, t11, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 17, t7, t7, t7, t17, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 19, t7, t7, t7, t19, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 17, t7, t7, t11, t17, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 19, t7, t7, t11, t19, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 11, 17, t7, t11, t11, t17, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 17, 17, t7, t7, t17, t17, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 17, 19, t7, t7, t17, t19, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 31, t7, t7, t7, t31, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 17, 19, t7, t11, t17, t19, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 31, t7, t7, t11, t31, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 37, t7, t7, t7, t37, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 11, 31, t7, t11, t11, t31, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 37, t7, t7, t11, t37, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 19, 31, t7, t7, t19, t31, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 11, 37, t7, t11, t11, t37, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 47, t7, t7, t7, t47, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 19, 37, t7, t7, t19, t37, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 47, t7, t7, t11, t47, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 19, 37, t7, t11, t19, t37, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 31, 31, t7, t7, t31, t31, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 17, 47, t7, t7, t17, t47, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 59, t7, t7, t7, t59, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 31, 37, t7, t7, t31, t37, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 59, t7, t7, t11, t59, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 31, 37, t7, t11, t31, t37, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 37, 37, t7, t7, t37, t37, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 17, 59, t7, t7, t17, t59, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 19, 59, t7, t7, t19, t59, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 17, 59, t7, t11, t17, t59, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 19, 59, t7, t11, t19, t59, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 37, 47, t7, t7, t37, t47, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 79, t7, t7, t7, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 37, 47, t7, t11, t37, t47, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 79, t7, t7, t11, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 31, 31, 37, t7, t31, t31, t37, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 47, 47, t7, t7, t47, t47, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 17, 79, t7, t7, t17, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 19, 79, t7, t7, t19, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 17, 79, t7, t11, t17, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 19, 79, t7, t11, t19, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 47, 47, t7, t17, t47, t47, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 47, 59, t7, t7, t47, t59, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 19, 79, t7, t17, t19, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 31, 79, t7, t7, t31, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, 17, 19, 79, t11, t17, t19, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 107, t7, t7, t7, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 37, 79, t7, t7, t37, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 107, t7, t7, t11, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 37, 79, t7, t11, t37, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 11, 107, t7, t11, t11, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 17, 107, t7, t7, t17, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 19, 107, t7, t7, t19, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 17, 107, t7, t11, t17, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 19, 107, t7, t11, t19, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, 11, 17, 107, t11, t11, t17, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 17, 107, t7, t17, t17, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 19, 107, t7, t17, t19, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 131, t7, t7, t7, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 31, 37, 79, t7, t31, t37, t79, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 131, t7, t7, t11, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 37, 107, t7, t7, t37, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 11, 131, t7, t11, t11, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 17, 131, t7, t7, t17, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 19, 131, t7, t7, t19, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 17, 131, t7, t11, t17, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 47, 107, t7, t7, t47, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 19, 37, 107, t7, t19, t37, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 151, t7, t7, t7, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 19, 131, t7, t17, t19, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 151, t7, t7, t11, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 157, t7, t7, t7, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 59, 107, t7, t7, t59, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 157, t7, t7, t11, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 19, 151, t7, t7, t19, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 11, 157, t7, t11, t11, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 17, 157, t7, t7, t17, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 19, 157, t7, t7, t19, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 47, 131, t7, t7, t47, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 19, 157, t7, t11, t19, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 31, 151, t7, t7, t31, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 17, 157, t7, t17, t17, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 79, 107, t7, t7, t79, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 31, 157, t7, t7, t31, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 59, 131, t7, t7, t59, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 31, 157, t7, t11, t31, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 37, 157, t7, t7, t37, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 79, 107, t7, t17, t79, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 47, 151, t7, t7, t47, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 59, 131, t7, t17, t59, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 47, 151, t7, t11, t47, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 47, 157, t7, t7, t47, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 19, 37, 157, t7, t19, t37, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 47, 157, t7, t11, t47, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 59, 151, t7, t7, t59, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 31, 31, 157, t7, t31, t31, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 107, 107, t7, t7, t107, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 59, 157, t7, t7, t59, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 107, 107, t7, t11, t107, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 59, 157, t7, t11, t59, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 19, 59, 151, t7, t19, t59, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 107, 107, t7, t17, t107, t107, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 59, 157, t7, t17, t59, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 19, 59, 157, t7, t19, t59, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 79, 151, t7, t7, t79, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, 19, 59, 157, t11, t19, t59, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 79, 151, t7, t11, t79, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 7, 229, t7, t7, t7, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 107, 131, t7, t7, t107, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 11, 229, t7, t7, t11, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 107, 131, t7, t11, t107, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 11, 229, t7, t11, t11, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 17, 229, t7, t7, t17, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 19, 229, t7, t7, t19, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 17, 229, t7, t11, t17, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 19, 229, t7, t11, t19, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 31, 79, 151, t7, t31, t79, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 17, 229, t7, t17, t17, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 107, 151, t7, t7, t107, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 31, 229, t7, t7, t31, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 131, 131, t7, t7, t131, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 107, 157, t7, t7, t107, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 37, 229, t7, t7, t37, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 107, 157, t7, t11, t107, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 37, 229, t7, t11, t37, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 131, 131, t7, t17, t131, t131, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 17, 107, 157, t7, t17, t107, t157, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 47, 229, t7, t7, t47, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 19, 37, 229, t7, t19, t37, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 47, 229, t7, t11, t47, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 7, 131, 151, t7, t7, t131, t151, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 31, 31, 229, t7, t31, t31, t229, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, 11, 131, 151, t7, t11, t131, t151, by norm_num⟩
