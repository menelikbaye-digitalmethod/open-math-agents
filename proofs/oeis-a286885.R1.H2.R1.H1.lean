import OMAReductions.R_oeis_a286885_R1_H2_R1
import Mathlib

/-! Each `n ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a286885_R1_H2_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, 0, 0, by norm_num⟩
  · exact ⟨1, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨2, 3, 1, by norm_num⟩
  · exact ⟨8, 3, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, 2, 1, by norm_num⟩
  · exact ⟨11, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨11, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨8, 3, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, 0, 0, by norm_num⟩
  · exact ⟨10, 5, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨11, 2, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨2, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨13, 4, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, 2, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨10, 7, 0, by norm_num⟩
  · exact ⟨14, 1, 1, by norm_num⟩
  · exact ⟨16, 1, 0, by norm_num⟩
  · exact ⟨8, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, 0, 0, by norm_num⟩
  · exact ⟨7, 8, 1, by norm_num⟩
  · exact ⟨17, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨10, 1, 2, by norm_num⟩
  · exact ⟨5, 10, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨14, 7, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨17, 2, 1, by norm_num⟩
  · exact ⟨19, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨16, 5, 1, by norm_num⟩
  · exact ⟨17, 4, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨20, 1, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨20, 3, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, 6, 2, by norm_num⟩
  · exact ⟨17, 6, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, 6, 0, by norm_num⟩
  · exact ⟨20, 5, 0, by norm_num⟩
  · exact ⟨17, 8, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨14, 9, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨17, 0, 2, by norm_num⟩
  · exact ⟨22, 3, 0, by norm_num⟩
  · exact ⟨10, 11, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨23, 0, 0, by norm_num⟩
  · exact ⟨17, 8, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, 8, 0, by norm_num⟩
  · exact ⟨22, 5, 0, by norm_num⟩
  · exact ⟨22, 3, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, 0, 1, by norm_num⟩
  · exact ⟨17, 10, 0, by norm_num⟩
  · exact ⟨23, 2, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨25, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨25, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨1, 12, 2, by norm_num⟩
  · exact ⟨13, 12, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨5, 14, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨26, 1, 0, by norm_num⟩
  · exact ⟨22, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨20, 9, 1, by norm_num⟩
  · exact ⟨26, 3, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, 10, 1, by norm_num⟩
  · exact ⟨23, 8, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨4, 15, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨20, 11, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨10, 15, 0, by norm_num⟩
  · exact ⟨22, 9, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, 12, 0, by norm_num⟩
  · exact ⟨11, 8, 3, by norm_num⟩
  · exact ⟨26, 5, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨25, 8, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨16, 11, 2, by norm_num⟩
  · exact ⟨29, 0, 0, by norm_num⟩
  · exact ⟨22, 11, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨28, 3, 1, by norm_num⟩
  · exact ⟨14, 15, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, 4, 0, by norm_num⟩
  · exact ⟨29, 0, 1, by norm_num⟩
  · exact ⟨22, 11, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨28, 5, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨25, 10, 0, by norm_num⟩
  · exact ⟨28, 7, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨29, 4, 1, by norm_num⟩
  · exact ⟨29, 6, 0, by norm_num⟩
  · exact ⟨8, 15, 2, by norm_num⟩
  · exact ⟨31, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨31, 2, 0, by norm_num⟩
  · exact ⟨25, 10, 1, by norm_num⟩
  · exact ⟨28, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, 6, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨31, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨32, 1, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨22, 13, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨25, 12, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨20, 15, 0, by norm_num⟩
  · exact ⟨32, 1, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨32, 5, 0, by norm_num⟩
  · exact ⟨32, 3, 1, by norm_num⟩
  · exact ⟨25, 12, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨26, 9, 2, by norm_num⟩
  · exact ⟨29, 10, 0, by norm_num⟩
  · exact ⟨28, 11, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨34, 1, 0, by norm_num⟩
  · exact ⟨29, 6, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨16, 17, 1, by norm_num⟩
  · exact ⟨34, 3, 0, by norm_num⟩
  · exact ⟨31, 2, 2, by norm_num⟩
  · exact ⟨29, 10, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨31, 8, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨25, 6, 3, by norm_num⟩
  · exact ⟨35, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨32, 1, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨1, 20, 1, by norm_num⟩
  · exact ⟨31, 10, 0, by norm_num⟩
  · exact ⟨32, 9, 0, by norm_num⟩
  · exact ⟨35, 4, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨34, 5, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨11, 18, 2, by norm_num⟩
  · exact ⟨31, 10, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨35, 6, 0, by norm_num⟩
  · exact ⟨16, 19, 0, by norm_num⟩
  · exact ⟨28, 13, 1, by norm_num⟩
  · exact ⟨26, 15, 0, by norm_num⟩
  · exact ⟨34, 7, 1, by norm_num⟩
  · exact ⟨28, 11, 2, by norm_num⟩
  · exact ⟨37, 0, 0, by norm_num⟩
  · exact ⟨11, 20, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨32, 11, 0, by norm_num⟩
  · exact ⟨31, 12, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨26, 15, 1, by norm_num⟩
  · exact ⟨25, 10, 3, by norm_num⟩
  · exact ⟨37, 4, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨37, 2, 1, by norm_num⟩
  · exact ⟨32, 11, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, 20, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨37, 6, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨14, 19, 2, by norm_num⟩
  · exact ⟨23, 18, 0, by norm_num⟩
  · exact ⟨1, 22, 1, by norm_num⟩
  · exact ⟨28, 15, 1, by norm_num⟩
  · exact ⟨38, 5, 0, by norm_num⟩
  · exact ⟨35, 10, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨20, 19, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, 18, 1, by norm_num⟩
  · exact ⟨37, 8, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨11, 22, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨32, 13, 1, by norm_num⟩
  · exact ⟨38, 7, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨40, 1, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨37, 8, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨16, 21, 1, by norm_num⟩
  · exact ⟨10, 21, 2, by norm_num⟩
  · exact ⟨38, 7, 1, by norm_num⟩
  · exact ⟨28, 17, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨40, 5, 0, by norm_num⟩
  · exact ⟨41, 0, 0, by norm_num⟩
  · exact ⟨38, 9, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨28, 17, 1, by norm_num⟩
  · exact ⟨35, 12, 1, by norm_num⟩
  · exact ⟨34, 13, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 4, 0, by norm_num⟩
  · exact ⟨41, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨31, 14, 2, by norm_num⟩
  · exact ⟨20, 13, 4, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨17, 22, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨38, 11, 0, by norm_num⟩
  · exact ⟨35, 14, 0, by norm_num⟩
  · exact ⟨40, 1, 2, by norm_num⟩
  · exact ⟨25, 20, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨14, 23, 1, by norm_num⟩
  · exact ⟨40, 9, 0, by norm_num⟩
  · exact ⟨43, 0, 0, by norm_num⟩
  · exact ⟨37, 12, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨34, 15, 1, by norm_num⟩
  · exact ⟨32, 17, 0, by norm_num⟩
  · exact ⟨43, 4, 0, by norm_num⟩
  · exact ⟨43, 0, 1, by norm_num⟩
  · exact ⟨41, 2, 2, by norm_num⟩
  · exact ⟨43, 2, 1, by norm_num⟩
  · exact ⟨28, 19, 1, by norm_num⟩
  · exact ⟨41, 8, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨44, 1, 0, by norm_num⟩
  · exact ⟨32, 17, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨43, 6, 0, by norm_num⟩
  · exact ⟨44, 3, 0, by norm_num⟩
  · exact ⟨5, 24, 2, by norm_num⟩
  · exact ⟨10, 25, 0, by norm_num⟩
  · exact ⟨41, 10, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨38, 13, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨34, 17, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 10, 1, by norm_num⟩
  · exact ⟨43, 8, 0, by norm_num⟩
  · exact ⟨35, 16, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨40, 9, 2, by norm_num⟩
  · exact ⟨44, 5, 1, by norm_num⟩
  · exact ⟨22, 23, 0, by norm_num⟩
  · exact ⟨25, 22, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨43, 8, 1, by norm_num⟩
  · exact ⟨35, 2, 4, by norm_num⟩
  · exact ⟨40, 13, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨46, 1, 0, by norm_num⟩
  · exact ⟨22, 23, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨43, 10, 0, by norm_num⟩
  · exact ⟨44, 1, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 12, 1, by norm_num⟩
  · exact ⟨46, 1, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨16, 25, 1, by norm_num⟩
  · exact ⟨46, 5, 0, by norm_num⟩
  · exact ⟨35, 18, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 0, 0, by norm_num⟩
  · exact ⟨31, 20, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨44, 5, 2, by norm_num⟩
  · exact ⟨44, 9, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨46, 5, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 4, 0, by norm_num⟩
  · exact ⟨46, 7, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨40, 15, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨44, 11, 0, by norm_num⟩
  · exact ⟨8, 27, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 6, 0, by norm_num⟩
  · exact ⟨41, 14, 1, by norm_num⟩
  · exact ⟨40, 15, 1, by norm_num⟩
  · exact ⟨43, 12, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨25, 24, 0, by norm_num⟩
  · exact ⟨46, 9, 0, by norm_num⟩
  · exact ⟨38, 17, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨37, 18, 1, by norm_num⟩
  · exact ⟨49, 0, 0, by norm_num⟩
  · exact ⟨25, 24, 1, by norm_num⟩
  · exact ⟨49, 2, 0, by norm_num⟩
  · exact ⟨4, 27, 2, by norm_num⟩
  · exact ⟨35, 20, 0, by norm_num⟩
  · exact ⟨5, 28, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨44, 13, 0, by norm_num⟩
  · exact ⟨49, 4, 0, by norm_num⟩
  · exact ⟨49, 0, 1, by norm_num⟩
  · exact ⟨10, 25, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨46, 11, 0, by norm_num⟩
  · exact ⟨41, 14, 2, by norm_num⟩
  · exact ⟨43, 14, 1, by norm_num⟩
  · exact ⟨44, 13, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨49, 6, 0, by norm_num⟩
  · exact ⟨44, 11, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨50, 3, 0, by norm_num⟩
  · exact ⟨46, 11, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 0, 4, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨49, 6, 1, by norm_num⟩
  · exact ⟨37, 20, 0, by norm_num⟩
  · exact ⟨50, 5, 0, by norm_num⟩
  · exact ⟨50, 3, 1, by norm_num⟩
  · exact ⟨20, 27, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨14, 27, 2, by norm_num⟩
  · exact ⟨26, 25, 1, by norm_num⟩
  · exact ⟨44, 15, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨46, 13, 0, by norm_num⟩
  · exact ⟨50, 5, 1, by norm_num⟩
  · exact ⟨43, 10, 3, by norm_num⟩
  · exact ⟨47, 12, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 18, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨44, 15, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨47, 12, 1, by norm_num⟩
  · exact ⟨49, 10, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨5, 30, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨40, 19, 1, by norm_num⟩
  · exact ⟨50, 9, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨49, 10, 1, by norm_num⟩
  · exact ⟨52, 1, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨14, 29, 1, by norm_num⟩
  · exact ⟨52, 5, 0, by norm_num⟩
  · exact ⟨52, 3, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨53, 0, 0, by norm_num⟩
  · exact ⟨38, 13, 4, by norm_num⟩
  · exact ⟨53, 2, 0, by norm_num⟩
  · exact ⟨44, 15, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨46, 13, 2, by norm_num⟩
  · exact ⟨46, 15, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨50, 11, 0, by norm_num⟩
  · exact ⟨29, 26, 0, by norm_num⟩
  · exact ⟨53, 2, 1, by norm_num⟩
  · exact ⟨41, 20, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨35, 22, 2, by norm_num⟩
  · exact ⟨32, 25, 0, by norm_num⟩
  · exact ⟨52, 7, 1, by norm_num⟩
  · exact ⟨53, 4, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨40, 21, 0, by norm_num⟩
  · exact ⟨19, 28, 2, by norm_num⟩
  · exact ⟨41, 20, 1, by norm_num⟩
  · exact ⟨2, 31, 1, by norm_num⟩
  · exact ⟨52, 9, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨50, 9, 2, by norm_num⟩
  · exact ⟨7, 30, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 16, 0, by norm_num⟩
  · exact ⟨46, 17, 0, by norm_num⟩
  · exact ⟨49, 14, 0, by norm_num⟩
  · exact ⟨52, 5, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨50, 13, 0, by norm_num⟩
  · exact ⟨47, 14, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨55, 0, 0, by norm_num⟩
  · exact ⟨38, 23, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨49, 14, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨53, 8, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨55, 4, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨38, 23, 1, by norm_num⟩
  · exact ⟨55, 2, 1, by norm_num⟩
  · exact ⟨37, 24, 0, by norm_num⟩
  · exact ⟨43, 20, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, 30, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨55, 4, 1, by norm_num⟩
  · exact ⟨55, 6, 0, by norm_num⟩
  · exact ⟨56, 1, 0, by norm_num⟩
  · exact ⟨28, 25, 3, by norm_num⟩
  · exact ⟨37, 24, 1, by norm_num⟩
  · exact ⟨22, 27, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨50, 15, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, 28, 0, by norm_num⟩
  · exact ⟨46, 19, 0, by norm_num⟩
  · exact ⟨49, 14, 2, by norm_num⟩
  · exact ⟨56, 5, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨49, 16, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 18, 1, by norm_num⟩
  · exact ⟨53, 12, 0, by norm_num⟩
  · exact ⟨29, 28, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨56, 5, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨19, 30, 2, by norm_num⟩
  · exact ⟨56, 7, 0, by norm_num⟩
  · exact ⟨55, 4, 2, by norm_num⟩
  · exact ⟨53, 12, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨55, 10, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨56, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨55, 6, 2, by norm_num⟩
  · exact ⟨43, 22, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨58, 1, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨56, 9, 0, by norm_num⟩
  · exact ⟨8, 33, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨53, 14, 0, by norm_num⟩
  · exact ⟨40, 23, 2, by norm_num⟩
  · exact ⟨47, 20, 0, by norm_num⟩
  · exact ⟨17, 32, 1, by norm_num⟩
  · exact ⟨58, 1, 1, by norm_num⟩
  · exact ⟨49, 18, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨58, 5, 0, by norm_num⟩
  · exact ⟨58, 3, 1, by norm_num⟩
  · exact ⟨53, 14, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨40, 25, 0, by norm_num⟩
  · exact ⟨59, 0, 0, by norm_num⟩
  · exact ⟨19, 32, 1, by norm_num⟩
  · exact ⟨59, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨44, 19, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨44, 23, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨59, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨56, 11, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨58, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨53, 16, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨59, 6, 0, by norm_num⟩
  · exact ⟨29, 30, 1, by norm_num⟩
  · exact ⟨49, 20, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨55, 6, 3, by norm_num⟩
  · exact ⟨52, 17, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, 32, 2, by norm_num⟩
  · exact ⟨49, 20, 1, by norm_num⟩
  · exact ⟨47, 22, 0, by norm_num⟩
  · exact ⟨28, 31, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨34, 29, 0, by norm_num⟩
  · exact ⟨38, 27, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨46, 23, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 22, 1, by norm_num⟩
  · exact ⟨61, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨4, 35, 1, by norm_num⟩
  · exact ⟨22, 33, 0, by norm_num⟩
  · exact ⟨17, 34, 0, by norm_num⟩
  · exact ⟨41, 26, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨10, 35, 0, by norm_num⟩
  · exact ⟨59, 10, 0, by norm_num⟩
  · exact ⟨52, 19, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨50, 19, 2, by norm_num⟩
  · exact ⟨22, 33, 1, by norm_num⟩
  · exact ⟨56, 15, 0, by norm_num⟩
  · exact ⟨49, 20, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨61, 6, 0, by norm_num⟩
  · exact ⟨59, 10, 1, by norm_num⟩
  · exact ⟨52, 19, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨56, 13, 2, by norm_num⟩
  · exact ⟨56, 15, 1, by norm_num⟩
  · exact ⟨62, 3, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨61, 6, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨34, 29, 2, by norm_num⟩
  · exact ⟨62, 1, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨61, 8, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨35, 30, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 24, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨61, 2, 2, by norm_num⟩
  · exact ⟨8, 35, 2, by norm_num⟩
  · exact ⟨32, 31, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨62, 5, 1, by norm_num⟩
  · exact ⟨35, 30, 1, by norm_num⟩
  · exact ⟨16, 35, 1, by norm_num⟩
  · exact ⟨62, 7, 0, by norm_num⟩
  · exact ⟨55, 18, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨53, 20, 0, by norm_num⟩
  · exact ⟨59, 4, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨41, 28, 0, by norm_num⟩
  · exact ⟨58, 15, 0, by norm_num⟩
  · exact ⟨62, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨53, 20, 1, by norm_num⟩
  · exact ⟨59, 14, 0, by norm_num⟩
  · exact ⟨20, 35, 0, by norm_num⟩
  · exact ⟨52, 21, 1, by norm_num⟩
  · exact ⟨62, 9, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨28, 33, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨38, 27, 3, by norm_num⟩
  · exact ⟨64, 3, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨62, 5, 2, by norm_num⟩
  · exact ⟨62, 9, 1, by norm_num⟩
  · exact ⟨25, 34, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨2, 37, 1, by norm_num⟩
  · exact ⟨64, 5, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨49, 24, 1, by norm_num⟩
  · exact ⟨46, 23, 3, by norm_num⟩
  · exact ⟨41, 26, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨62, 11, 0, by norm_num⟩
  · exact ⟨22, 35, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨65, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨65, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨59, 16, 0, by norm_num⟩
  · exact ⟨43, 28, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨28, 33, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨65, 0, 1, by norm_num⟩
  · exact ⟨58, 17, 1, by norm_num⟩
  · exact ⟨52, 23, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨46, 27, 0, by norm_num⟩
  · exact ⟨61, 14, 0, by norm_num⟩
  · exact ⟨53, 22, 1, by norm_num⟩
  · exact ⟨55, 12, 4, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨65, 6, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨52, 23, 1, by norm_num⟩
  · exact ⟨62, 13, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨61, 12, 2, by norm_num⟩
  · exact ⟨50, 25, 0, by norm_num⟩
  · exact ⟨41, 30, 0, by norm_num⟩
  · exact ⟨65, 6, 1, by norm_num⟩
  · exact ⟨64, 9, 1, by norm_num⟩
  · exact ⟨61, 8, 3, by norm_num⟩
  · exact ⟨62, 13, 1, by norm_num⟩
  · exact ⟨5, 38, 1, by norm_num⟩
  · exact ⟨65, 8, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨49, 26, 0, by norm_num⟩
  · exact ⟨41, 30, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨59, 18, 0, by norm_num⟩
  · exact ⟨64, 11, 0, by norm_num⟩
  · exact ⟨59, 16, 2, by norm_num⟩
  · exact ⟨65, 8, 1, by norm_num⟩
  · exact ⟨55, 22, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨67, 0, 0, by norm_num⟩
  · exact ⟨37, 32, 1, by norm_num⟩
  · exact ⟨67, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨65, 10, 0, by norm_num⟩
  · exact ⟨55, 22, 1, by norm_num⟩
  · exact ⟨67, 4, 0, by norm_num⟩
  · exact ⟨67, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨67, 2, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨62, 15, 1, by norm_num⟩
  · exact ⟨52, 25, 0, by norm_num⟩
  · exact ⟨64, 1, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨64, 3, 3, by norm_num⟩
  · exact ⟨47, 28, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨68, 1, 0, by norm_num⟩
  · exact ⟨52, 25, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨22, 37, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨59, 18, 2, by norm_num⟩
  · exact ⟨17, 38, 1, by norm_num⟩
  · exact ⟨67, 8, 0, by norm_num⟩
  · exact ⟨58, 21, 0, by norm_num⟩
  · exact ⟨61, 18, 0, by norm_num⟩
  · exact ⟨68, 5, 0, by norm_num⟩
  · exact ⟨68, 3, 1, by norm_num⟩
  · exact ⟨62, 17, 0, by norm_num⟩
  · exact ⟨10, 39, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨67, 8, 1, by norm_num⟩
  · exact ⟨58, 21, 1, by norm_num⟩
  · exact ⟨61, 18, 1, by norm_num⟩
  · exact ⟨55, 24, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨62, 17, 1, by norm_num⟩
  · exact ⟨68, 7, 0, by norm_num⟩
  · exact ⟨56, 23, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨52, 25, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨55, 24, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨44, 31, 0, by norm_num⟩
  · exact ⟨5, 40, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨53, 26, 0, by norm_num⟩
  · exact ⟨67, 10, 1, by norm_num⟩
  · exact ⟨31, 36, 0, by norm_num⟩
  · exact ⟨1, 40, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨68, 9, 0, by norm_num⟩
  · exact ⟨44, 31, 1, by norm_num⟩
  · exact ⟨5, 40, 1, by norm_num⟩
  · exact ⟨34, 35, 1, by norm_num⟩
  · exact ⟨52, 27, 0, by norm_num⟩
  · exact ⟨67, 8, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨23, 38, 1, by norm_num⟩
  · exact ⟨67, 12, 0, by norm_num⟩
  · exact ⟨70, 3, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨56, 23, 2, by norm_num⟩
  · exact ⟨52, 27, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨64, 17, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨70, 5, 0, by norm_num⟩
  · exact ⟨70, 3, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨58, 23, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨64, 17, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨70, 5, 1, by norm_num⟩
  · exact ⟨44, 31, 2, by norm_num⟩
  · exact ⟨71, 0, 0, by norm_num⟩
  · exact ⟨70, 7, 0, by norm_num⟩
  · exact ⟨71, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨56, 25, 1, by norm_num⟩
  · exact ⟨62, 11, 4, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨68, 9, 2, by norm_num⟩
  · exact ⟨71, 4, 0, by norm_num⟩
  · exact ⟨71, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨47, 30, 2, by norm_num⟩
  · exact ⟨68, 13, 0, by norm_num⟩
  · exact ⟨67, 12, 2, by norm_num⟩
  · exact ⟨70, 9, 0, by norm_num⟩
  · exact ⟨71, 6, 0, by norm_num⟩
  · exact ⟨49, 30, 1, by norm_num⟩
  · exact ⟨53, 28, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨61, 22, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨68, 13, 1, by norm_num⟩
  · exact ⟨70, 5, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨44, 33, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨53, 28, 1, by norm_num⟩
  · exact ⟨62, 21, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨58, 25, 0, by norm_num⟩
  · exact ⟨14, 39, 3, by norm_num⟩
  · exact ⟨65, 18, 1, by norm_num⟩
  · exact ⟨67, 16, 0, by norm_num⟩
  · exact ⟨70, 11, 0, by norm_num⟩
  · exact ⟨71, 2, 2, by norm_num⟩
  · exact ⟨40, 35, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨71, 8, 1, by norm_num⟩
  · exact ⟨31, 38, 0, by norm_num⟩
  · exact ⟨68, 15, 0, by norm_num⟩
  · exact ⟨71, 4, 2, by norm_num⟩
  · exact ⟨67, 16, 1, by norm_num⟩
  · exact ⟨43, 34, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨73, 0, 0, by norm_num⟩
  · exact ⟨47, 32, 1, by norm_num⟩
  · exact ⟨73, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨68, 15, 1, by norm_num⟩
  · exact ⟨70, 9, 2, by norm_num⟩
  · exact ⟨71, 6, 2, by norm_num⟩
  · exact ⟨43, 34, 1, by norm_num⟩
  · exact ⟨73, 4, 0, by norm_num⟩
  · exact ⟨50, 31, 0, by norm_num⟩
  · exact ⟨61, 22, 2, by norm_num⟩
  · exact ⟨73, 2, 1, by norm_num⟩
  · exact ⟨28, 39, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨65, 20, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨58, 25, 2, by norm_num⟩
  · exact ⟨67, 18, 0, by norm_num⟩
  · exact ⟨11, 42, 1, by norm_num⟩
  · exact ⟨71, 12, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨62, 23, 1, by norm_num⟩
  · exact ⟨68, 17, 0, by norm_num⟩
  · exact ⟨20, 41, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨59, 26, 0, by norm_num⟩
  · exact ⟨67, 18, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨74, 1, 1, by norm_num⟩
  · exact ⟨56, 27, 2, by norm_num⟩
  · exact ⟨68, 17, 1, by norm_num⟩
  · exact ⟨74, 5, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨70, 15, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨52, 31, 0, by norm_num⟩
  · exact ⟨73, 4, 2, by norm_num⟩
  · exact ⟨50, 31, 2, by norm_num⟩
  · exact ⟨74, 5, 1, by norm_num⟩
  · exact ⟨44, 35, 0, by norm_num⟩
  · exact ⟨4, 43, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨73, 10, 0, by norm_num⟩
  · exact ⟨17, 42, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨44, 35, 1, by norm_num⟩
  · exact ⟨58, 11, 6, by norm_num⟩
  · exact ⟨65, 22, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨29, 40, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨68, 19, 0, by norm_num⟩
  · exact ⟨56, 29, 1, by norm_num⟩
  · exact ⟨74, 9, 0, by norm_num⟩
  · exact ⟨55, 30, 0, by norm_num⟩
  · exact ⟨65, 22, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨37, 38, 1, by norm_num⟩
  · exact ⟨73, 12, 0, by norm_num⟩
  · exact ⟨70, 17, 0, by norm_num⟩
  · exact ⟨74, 9, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 36, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨14, 43, 1, by norm_num⟩
  · exact ⟨76, 3, 0, by norm_num⟩
  · exact ⟨71, 16, 0, by norm_num⟩
  · exact ⟨73, 12, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨59, 28, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨46, 35, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨71, 16, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨23, 42, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨58, 29, 0, by norm_num⟩
  · exact ⟨74, 11, 1, by norm_num⟩
  · exact ⟨64, 23, 2, by norm_num⟩
  · exact ⟨76, 5, 1, by norm_num⟩
  · exact ⟨7, 44, 1, by norm_num⟩
  · exact ⟨73, 14, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨77, 0, 0, by norm_num⟩
  · exact ⟨53, 32, 1, by norm_num⟩
  · exact ⟨77, 2, 0, by norm_num⟩
  · exact ⟨68, 21, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨14, 43, 2, by norm_num⟩
  · exact ⟨61, 26, 2, by norm_num⟩
  · exact ⟨64, 25, 0, by norm_num⟩
  · exact ⟨77, 4, 0, by norm_num⟩
  · exact ⟨74, 13, 0, by norm_num⟩
  · exact ⟨74, 3, 3, by norm_num⟩
  · exact ⟨77, 2, 1, by norm_num⟩
  · exact ⟨68, 21, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨71, 18, 0, by norm_num⟩
  · exact ⟨76, 9, 0, by norm_num⟩
  · exact ⟨35, 40, 0, by norm_num⟩
  · exact ⟨62, 27, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨59, 28, 2, by norm_num⟩
  · exact ⟨74, 11, 2, by norm_num⟩
  · exact ⟨38, 39, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨62, 27, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨73, 16, 0, by norm_num⟩
  · exact ⟨58, 29, 2, by norm_num⟩
  · exact ⟨74, 7, 3, by norm_num⟩
  · exact ⟨73, 10, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨61, 28, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨76, 11, 0, by norm_num⟩
  · exact ⟨4, 45, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨77, 2, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨37, 40, 0, by norm_num⟩
  · exact ⟨50, 35, 0, by norm_num⟩
  · exact ⟨59, 30, 0, by norm_num⟩
  · exact ⟨29, 42, 1, by norm_num⟩
  · exact ⟨76, 11, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨74, 15, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨70, 21, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨59, 30, 1, by norm_num⟩
  · exact ⟨79, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨79, 2, 0, by norm_num⟩
  · exact ⟨44, 37, 2, by norm_num⟩
  · exact ⟨68, 23, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨76, 13, 0, by norm_num⟩
  · exact ⟨79, 4, 0, by norm_num⟩
  · exact ⟨79, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨79, 2, 1, by norm_num⟩
  · exact ⟨73, 16, 2, by norm_num⟩
  · exact ⟨59, 28, 3, by norm_num⟩
  · exact ⟨14, 45, 1, by norm_num⟩
  · exact ⟨28, 43, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨79, 6, 0, by norm_num⟩
  · exact ⟨73, 18, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨28, 43, 1, by norm_num⟩
  · exact ⟨23, 44, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 1, 0, by norm_num⟩
  · exact ⟨76, 7, 3, by norm_num⟩
  · exact ⟨77, 12, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨79, 8, 0, by norm_num⟩
  · exact ⟨70, 21, 2, by norm_num⟩
  · exact ⟨77, 10, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 1, 1, by norm_num⟩
  · exact ⟨58, 31, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 5, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨70, 23, 0, by norm_num⟩
  · exact ⟨71, 22, 0, by norm_num⟩
  · exact ⟨68, 25, 0, by norm_num⟩
  · exact ⟨76, 15, 1, by norm_num⟩
  · exact ⟨35, 40, 3, by norm_num⟩
  · exact ⟨77, 14, 0, by norm_num⟩
  · exact ⟨11, 46, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 40, 1, by norm_num⟩
  · exact ⟨79, 10, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨74, 19, 0, by norm_num⟩
  · exact ⟨79, 6, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨73, 20, 1, by norm_num⟩
  · exact ⟨5, 46, 2, by norm_num⟩
  · exact ⟨79, 10, 1, by norm_num⟩
  · exact ⟨80, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨74, 19, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨32, 43, 1, by norm_num⟩
  · exact ⟨58, 33, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 9, 0, by norm_num⟩
  · exact ⟨43, 40, 0, by norm_num⟩
  · exact ⟨37, 40, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨76, 15, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨58, 33, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨77, 16, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨37, 42, 1, by norm_num⟩
  · exact ⟨7, 44, 4, by norm_num⟩
  · exact ⟨82, 1, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨79, 2, 3, by norm_num⟩
  · exact ⟨8, 47, 1, by norm_num⟩
  · exact ⟨82, 3, 0, by norm_num⟩
  · exact ⟨34, 43, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨71, 24, 0, by norm_num⟩
  · exact ⟨70, 25, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨49, 38, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨82, 5, 0, by norm_num⟩
  · exact ⟨82, 3, 1, by norm_num⟩
  · exact ⟨68, 27, 0, by norm_num⟩
  · exact ⟨80, 11, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨73, 22, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨61, 32, 1, by norm_num⟩
  · exact ⟨82, 5, 1, by norm_num⟩
  · exact ⟨76, 19, 0, by norm_num⟩
  · exact ⟨68, 27, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨23, 46, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨83, 0, 0, by norm_num⟩
  · exact ⟨67, 28, 1, by norm_num⟩
  · exact ⟨83, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨55, 36, 0, by norm_num⟩
  · exact ⟨34, 43, 2, by norm_num⟩
  · exact ⟨65, 30, 0, by norm_num⟩
  · exact ⟨23, 46, 1, by norm_num⟩
  · exact ⟨83, 4, 0, by norm_num⟩
  · exact ⟨83, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨83, 2, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨41, 42, 0, by norm_num⟩
  · exact ⟨64, 31, 0, by norm_num⟩
  · exact ⟨71, 24, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨59, 34, 1, by norm_num⟩
  · exact ⟨79, 16, 0, by norm_num⟩
  · exact ⟨7, 48, 1, by norm_num⟩
  · exact ⟨82, 9, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨35, 44, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨38, 43, 1, by norm_num⟩
  · exact ⟨83, 6, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨74, 23, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 15, 0, by norm_num⟩
  · exact ⟨83, 8, 0, by norm_num⟩
  · exact ⟨82, 11, 0, by norm_num⟩
  · exact ⟨58, 35, 1, by norm_num⟩
  · exact ⟨76, 21, 0, by norm_num⟩
  · exact ⟨83, 0, 2, by norm_num⟩
  · exact ⟨62, 33, 0, by norm_num⟩
  · exact ⟨74, 23, 1, by norm_num⟩
  · exact ⟨71, 26, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨83, 8, 1, by norm_num⟩
  · exact ⟨53, 38, 0, by norm_num⟩
  · exact ⟨68, 29, 0, by norm_num⟩
  · exact ⟨76, 21, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨62, 33, 1, by norm_num⟩
  · exact ⟨23, 42, 5, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨77, 20, 1, by norm_num⟩
  · exact ⟨83, 10, 0, by norm_num⟩
  · exact ⟨53, 38, 1, by norm_num⟩
  · exact ⟨49, 40, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨85, 0, 0, by norm_num⟩
  · exact ⟨82, 13, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨35, 44, 2, by norm_num⟩
  · exact ⟨49, 40, 1, by norm_num⟩
  · exact ⟨2, 49, 1, by norm_num⟩
  · exact ⟨80, 17, 0, by norm_num⟩
  · exact ⟨85, 4, 0, by norm_num⟩
  · exact ⟨85, 0, 1, by norm_num⟩
  · exact ⟨82, 13, 1, by norm_num⟩
  · exact ⟨85, 2, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨26, 47, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨76, 21, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨85, 4, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 5, 4, by norm_num⟩
  · exact ⟨77, 20, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨73, 26, 0, by norm_num⟩
  · exact ⟨76, 23, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨83, 12, 1, by norm_num⟩
  · exact ⟨77, 22, 0, by norm_num⟩
  · exact ⟨85, 6, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨86, 1, 0, by norm_num⟩
  · exact ⟨74, 25, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨86, 3, 0, by norm_num⟩
  · exact ⟨79, 18, 2, by norm_num⟩
  · exact ⟨77, 22, 1, by norm_num⟩
  · exact ⟨79, 20, 0, by norm_num⟩
  · exact ⟨71, 28, 1, by norm_num⟩
  · exact ⟨86, 1, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨28, 47, 1, by norm_num⟩
  · exact ⟨86, 5, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 19, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨79, 20, 1, by norm_num⟩
  · exact ⟨47, 42, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨16, 49, 1, by norm_num⟩
  · exact ⟨62, 35, 0, by norm_num⟩
  · exact ⟨85, 10, 0, by norm_num⟩
  · exact ⟨83, 14, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨86, 7, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 42, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨74, 25, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨85, 10, 1, by norm_num⟩
  · exact ⟨59, 36, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨86, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨61, 36, 0, by norm_num⟩
  · exact ⟨67, 32, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨35, 46, 1, by norm_num⟩
  · exact ⟨85, 8, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨82, 17, 1, by norm_num⟩
  · exact ⟨76, 25, 0, by norm_num⟩
  · exact ⟨85, 12, 0, by norm_num⟩
  · exact ⟨74, 27, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨40, 45, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨79, 22, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨76, 25, 1, by norm_num⟩
  · exact ⟨85, 12, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨40, 45, 1, by norm_num⟩
  · exact ⟨73, 28, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨88, 1, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨7, 50, 2, by norm_num⟩
  · exact ⟨88, 3, 0, by norm_num⟩
  · exact ⟨80, 21, 1, by norm_num⟩
  · exact ⟨70, 31, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨71, 30, 1, by norm_num⟩
  · exact ⟨88, 1, 1, by norm_num⟩
  · exact ⟨82, 19, 0, by norm_num⟩
  · exact ⟨85, 14, 0, by norm_num⟩
  · exact ⟨88, 5, 0, by norm_num⟩
  · exact ⟨55, 40, 0, by norm_num⟩
  · exact ⟨82, 9, 4, by norm_num⟩
  · exact ⟨70, 31, 1, by norm_num⟩
  · exact ⟨17, 50, 1, by norm_num⟩
  · exact ⟨76, 23, 3, by norm_num⟩
  · exact ⟨86, 9, 2, by norm_num⟩
  · exact ⟨83, 18, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨13, 50, 2, by norm_num⟩
  · exact ⟨88, 7, 0, by norm_num⟩
  · exact ⟨73, 28, 2, by norm_num⟩
  · exact ⟨86, 13, 0, by norm_num⟩
  · exact ⟨79, 22, 2, by norm_num⟩
  · exact ⟨83, 18, 1, by norm_num⟩
  · exact ⟨89, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨80, 21, 2, by norm_num⟩
  · exact ⟨88, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨77, 26, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨89, 4, 0, by norm_num⟩
  · exact ⟨89, 0, 1, by norm_num⟩
  · exact ⟨58, 39, 1, by norm_num⟩
  · exact ⟨88, 9, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨74, 29, 0, by norm_num⟩
  · exact ⟨62, 37, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨89, 4, 1, by norm_num⟩
  · exact ⟨89, 6, 0, by norm_num⟩
  · exact ⟨88, 5, 2, by norm_num⟩
  · exact ⟨88, 9, 1, by norm_num⟩
  · exact ⟨82, 21, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨44, 45, 1, by norm_num⟩
  · exact ⟨86, 15, 0, by norm_num⟩
  · exact ⟨83, 18, 2, by norm_num⟩
  · exact ⟨89, 6, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨26, 49, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨88, 11, 0, by norm_num⟩
  · exact ⟨89, 8, 0, by norm_num⟩
  · exact ⟨86, 13, 2, by norm_num⟩
  · exact ⟨25, 50, 0, by norm_num⟩
  · exact ⟨80, 17, 4, by norm_num⟩
  · exact ⟨35, 48, 0, by norm_num⟩
  · exact ⟨83, 20, 1, by norm_num⟩
  · exact ⟨89, 2, 2, by norm_num⟩
  · exact ⟨53, 42, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨77, 26, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨89, 4, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨85, 18, 0, by norm_num⟩
  · exact ⟨64, 37, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨7, 52, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨40, 47, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨29, 48, 3, by norm_num⟩
  · exact ⟨46, 45, 1, by norm_num⟩
  · exact ⟨88, 13, 0, by norm_num⟩
  · exact ⟨64, 37, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨80, 25, 0, by norm_num⟩
  · exact ⟨91, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨76, 29, 0, by norm_num⟩
  · exact ⟨88, 13, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨79, 26, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨91, 0, 1, by norm_num⟩
  · exact ⟨83, 22, 0, by norm_num⟩
  · exact ⟨91, 2, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨74, 31, 0, by norm_num⟩
  · exact ⟨82, 23, 1, by norm_num⟩
  · exact ⟨55, 42, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨91, 4, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨83, 22, 1, by norm_num⟩
  · exact ⟨73, 32, 0, by norm_num⟩
  · exact ⟨62, 39, 0, by norm_num⟩
  · exact ⟨74, 31, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨85, 20, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨89, 10, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨11, 52, 2, by norm_num⟩
  · exact ⟨73, 32, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨91, 8, 0, by norm_num⟩
  · exact ⟨86, 19, 0, by norm_num⟩
  · exact ⟨2, 53, 1, by norm_num⟩
  · exact ⟨92, 3, 0, by norm_num⟩
  · exact ⟨4, 53, 1, by norm_num⟩
  · exact ⟨22, 51, 2, by norm_num⟩
  · exact ⟨89, 14, 0, by norm_num⟩
  · exact ⟨31, 50, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨86, 19, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨92, 3, 1, by norm_num⟩
  · exact ⟨22, 49, 4, by norm_num⟩
  · exact ⟨65, 38, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨89, 12, 2, by norm_num⟩
  · exact ⟨70, 35, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 27, 0, by norm_num⟩
  · exact ⟨79, 28, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨91, 6, 2, by norm_num⟩
  · exact ⟨92, 7, 0, by norm_num⟩
  · exact ⟨83, 24, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨91, 10, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨82, 25, 1, by norm_num⟩
  · exact ⟨76, 31, 0, by norm_num⟩
  · exact ⟨92, 7, 1, by norm_num⟩
  · exact ⟨83, 24, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨56, 43, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨23, 52, 1, by norm_num⟩
  · exact ⟨38, 49, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨35, 50, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨74, 33, 0, by norm_num⟩
  · exact ⟨49, 46, 0, by norm_num⟩
  · exact ⟨92, 5, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨91, 12, 1, by norm_num⟩
  · exact ⟨59, 42, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨68, 37, 1, by norm_num⟩
  · exact ⟨25, 52, 1, by norm_num⟩
  · exact ⟨73, 34, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨79, 28, 2, by norm_num⟩
  · exact ⟨43, 48, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨92, 11, 0, by norm_num⟩
  · exact ⟨55, 44, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨77, 30, 2, by norm_num⟩
  · exact ⟨73, 34, 1, by norm_num⟩
  · exact ⟨40, 49, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨91, 14, 0, by norm_num⟩
  · exact ⟨67, 38, 1, by norm_num⟩
  · exact ⟨92, 11, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨56, 43, 2, by norm_num⟩
  · exact ⟨89, 16, 2, by norm_num⟩
  · exact ⟨94, 5, 0, by norm_num⟩
  · exact ⟨83, 26, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨86, 21, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨89, 18, 1, by norm_num⟩
  · exact ⟨85, 24, 0, by norm_num⟩
  · exact ⟨34, 51, 0, by norm_num⟩
  · exact ⟨94, 5, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 29, 1, by norm_num⟩
  · exact ⟨94, 7, 0, by norm_num⟩
  · exact ⟨59, 42, 2, by norm_num⟩
  · exact ⟨79, 30, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨40, 49, 2, by norm_num⟩
  · exact ⟨95, 0, 0, by norm_num⟩
  · exact ⟨70, 33, 4, by norm_num⟩
  · exact ⟨95, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨77, 32, 1, by norm_num⟩
  · exact ⟨70, 37, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨95, 4, 0, by norm_num⟩
  · exact ⟨94, 9, 0, by norm_num⟩
  · exact ⟨91, 14, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨76, 33, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨77, 30, 3, by norm_num⟩
  · exact ⟨89, 20, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨92, 15, 0, by norm_num⟩
  · exact ⟨4, 55, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, 54, 1, by norm_num⟩
  · exact ⟨85, 24, 2, by norm_num⟩
  · exact ⟨10, 55, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨92, 15, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨74, 35, 1, by norm_num⟩
  · exact ⟨56, 45, 0, by norm_num⟩
  · exact ⟨95, 8, 0, by norm_num⟩
  · exact ⟨70, 37, 2, by norm_num⟩
  · exact ⟨10, 55, 1, by norm_num⟩
  · exact ⟨41, 50, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨82, 29, 0, by norm_num⟩
  · exact ⟨91, 18, 0, by norm_num⟩
  · exact ⟨76, 33, 2, by norm_num⟩
  · exact ⟨56, 45, 1, by norm_num⟩
  · exact ⟨86, 25, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨67, 40, 0, by norm_num⟩
  · exact ⟨83, 28, 1, by norm_num⟩
  · exact ⟨82, 29, 1, by norm_num⟩
  · exact ⟨91, 18, 1, by norm_num⟩
  · exact ⟨79, 32, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨95, 10, 0, by norm_num⟩
  · exact ⟨92, 17, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨92, 15, 2, by norm_num⟩
  · exact ⟨44, 45, 5, by norm_num⟩
  · exact ⟨79, 32, 1, by norm_num⟩
  · exact ⟨89, 22, 0, by norm_num⟩
  · exact ⟨95, 10, 1, by norm_num⟩
  · exact ⟨92, 17, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨97, 0, 0, by norm_num⟩
  · exact ⟨94, 11, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨89, 22, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨62, 43, 1, by norm_num⟩
  · exact ⟨76, 35, 0, by norm_num⟩
  · exact ⟨97, 4, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨91, 18, 2, by norm_num⟩
  · exact ⟨20, 55, 0, by norm_num⟩
  · exact ⟨91, 20, 0, by norm_num⟩
  · exact ⟨5, 56, 1, by norm_num⟩
  · exact ⟨58, 45, 1, by norm_num⟩
  · exact ⟨80, 31, 2, by norm_num⟩
  · exact ⟨76, 35, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨97, 6, 0, by norm_num⟩
  · exact ⟨95, 2, 3, by norm_num⟩
  · exact ⟨61, 44, 0, by norm_num⟩
  · exact ⟨91, 20, 1, by norm_num⟩
  · exact ⟨95, 10, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨35, 52, 2, by norm_num⟩
  · exact ⟨22, 55, 0, by norm_num⟩
  · exact ⟨94, 15, 1, by norm_num⟩
  · exact ⟨97, 6, 1, by norm_num⟩
  · exact ⟨85, 28, 0, by norm_num⟩
  · exact ⟨86, 27, 0, by norm_num⟩
  · exact ⟨83, 30, 0, by norm_num⟩
  · exact ⟨19, 54, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨98, 1, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨97, 0, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨86, 27, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨97, 8, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 33, 0, by norm_num⟩
  · exact ⟨88, 25, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨98, 3, 1, by norm_num⟩
  · exact ⟨20, 55, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨94, 17, 0, by norm_num⟩
  · exact ⟨97, 10, 0, by norm_num⟩
  · exact ⟨73, 38, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨94, 15, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨61, 44, 2, by norm_num⟩
  · exact ⟨98, 7, 0, by norm_num⟩
  · exact ⟨94, 17, 1, by norm_num⟩
  · exact ⟨56, 47, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨53, 48, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨95, 16, 0, by norm_num⟩
  · exact ⟨86, 27, 2, by norm_num⟩
  · exact ⟨98, 7, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, 56, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨67, 42, 1, by norm_num⟩
  · exact ⟨97, 12, 0, by norm_num⟩
  · exact ⟨98, 9, 0, by norm_num⟩
  · exact ⟨2, 49, 7, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨8, 57, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨73, 38, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨40, 51, 3, by norm_num⟩
  · exact ⟨97, 12, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨28, 55, 1, by norm_num⟩
  · exact ⟨94, 19, 0, by norm_num⟩
  · exact ⟨85, 30, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨55, 48, 0, by norm_num⟩
  · exact ⟨70, 41, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨49, 50, 1, by norm_num⟩
  · exact ⟨83, 32, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨85, 30, 1, by norm_num⟩
  · exact ⟨88, 27, 1, by norm_num⟩
  · exact ⟨82, 33, 0, by norm_num⟩
  · exact ⟨97, 14, 0, by norm_num⟩
  · exact ⟨100, 1, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨83, 32, 1, by norm_num⟩
  · exact ⟨98, 11, 1, by norm_num⟩
  · exact ⟨100, 3, 0, by norm_num⟩
  · exact ⟨65, 44, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨82, 33, 1, by norm_num⟩
  · exact ⟨92, 23, 0, by norm_num⟩
  · exact ⟨100, 1, 1, by norm_num⟩
  · exact ⟨91, 24, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨100, 5, 0, by norm_num⟩
  · exact ⟨100, 3, 1, by norm_num⟩
  · exact ⟨65, 44, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨92, 23, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨37, 54, 0, by norm_num⟩
  · exact ⟨61, 46, 1, by norm_num⟩
  · exact ⟨79, 36, 0, by norm_num⟩
  · exact ⟨94, 19, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨100, 7, 0, by norm_num⟩
  · exact ⟨32, 55, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨98, 13, 1, by norm_num⟩
  · exact ⟨68, 43, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨79, 36, 1, by norm_num⟩
  · exact ⟨35, 54, 2, by norm_num⟩
  · exact ⟨7, 58, 1, by norm_num⟩
  · exact ⟨101, 0, 0, by norm_num⟩
  · exact ⟨82, 33, 2, by norm_num⟩
  · exact ⟨101, 2, 0, by norm_num⟩
  · exact ⟨100, 1, 2, by norm_num⟩
  · exact ⟨95, 20, 0, by norm_num⟩
  · exact ⟨34, 55, 0, by norm_num⟩
  · exact ⟨98, 7, 3, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨101, 4, 0, by norm_num⟩
  · exact ⟨101, 0, 1, by norm_num⟩
  · exact ⟨77, 38, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨98, 15, 0, by norm_num⟩
  · exact ⟨34, 55, 1, by norm_num⟩
  · exact ⟨100, 5, 2, by norm_num⟩
  · exact ⟨85, 32, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨101, 6, 0, by norm_num⟩
  · exact ⟨77, 38, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨89, 28, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨92, 25, 0, by norm_num⟩
  · exact ⟨79, 36, 2, by norm_num⟩
  · exact ⟨85, 32, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨100, 11, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 52, 1, by norm_num⟩
  · exact ⟨97, 18, 0, by norm_num⟩
  · exact ⟨71, 42, 1, by norm_num⟩
  · exact ⟨101, 8, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨94, 19, 3, by norm_num⟩
  · exact ⟨83, 34, 1, by norm_num⟩
  · exact ⟨100, 11, 1, by norm_num⟩
  · exact ⟨94, 23, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨97, 18, 1, by norm_num⟩
  · exact ⟨95, 20, 2, by norm_num⟩
  · exact ⟨70, 43, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨101, 4, 2, by norm_num⟩
  · exact ⟨98, 17, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 54, 1, by norm_num⟩
  · exact ⟨89, 28, 2, by norm_num⟩
  · exact ⟨98, 15, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨100, 13, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨74, 41, 0, by norm_num⟩
  · exact ⟨55, 50, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨47, 52, 2, by norm_num⟩
  · exact ⟨46, 53, 0, by norm_num⟩
  · exact ⟨71, 42, 2, by norm_num⟩
  · exact ⟨101, 10, 1, by norm_num⟩
  · exact ⟨100, 13, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨79, 38, 0, by norm_num⟩
  · exact ⟨55, 50, 1, by norm_num⟩
  · exact ⟨28, 57, 1, by norm_num⟩
  · exact ⟨83, 28, 5, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨37, 54, 3, by norm_num⟩
  · exact ⟨103, 0, 0, by norm_num⟩
  · exact ⟨82, 35, 2, by norm_num⟩
  · exact ⟨103, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨101, 12, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 54, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨19, 58, 2, by norm_num⟩
  · exact ⟨100, 15, 0, by norm_num⟩
  · exact ⟨88, 31, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨85, 34, 0, by norm_num⟩
  · exact ⟨68, 45, 0, by norm_num⟩
  · exact ⟨92, 27, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨103, 6, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨74, 41, 2, by norm_num⟩
  · exact ⟨98, 19, 1, by norm_num⟩
  · exact ⟨85, 34, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨46, 53, 2, by norm_num⟩
  · exact ⟨94, 25, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨83, 36, 0, by norm_num⟩
  · exact ⟨77, 40, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨101, 6, 3, by norm_num⟩
  · exact ⟨103, 8, 0, by norm_num⟩
  · exact ⟨95, 24, 1, by norm_num⟩
  · exact ⟨43, 54, 2, by norm_num⟩
  · exact ⟨104, 1, 0, by norm_num⟩
  · exact ⟨5, 60, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨104, 3, 0, by norm_num⟩
  · exact ⟨71, 44, 0, by norm_num⟩
  · exact ⟨103, 8, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨104, 1, 1, by norm_num⟩
  · exact ⟨5, 60, 1, by norm_num⟩
  · exact ⟨82, 37, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨104, 3, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨97, 22, 1, by norm_num⟩
  · exact ⟨53, 52, 0, by norm_num⟩
  · exact ⟨98, 21, 0, by norm_num⟩
  · exact ⟨29, 58, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨104, 5, 1, by norm_num⟩
  · exact ⟨97, 8, 5, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨104, 7, 0, by norm_num⟩
  · exact ⟨101, 16, 0, by norm_num⟩
  · exact ⟨70, 45, 0, by norm_num⟩
  · exact ⟨91, 30, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨49, 52, 3, by norm_num⟩
  · exact ⟨101, 14, 2, by norm_num⟩
  · exact ⟨88, 33, 0, by norm_num⟩
  · exact ⟨104, 7, 1, by norm_num⟩
  · exact ⟨94, 27, 0, by norm_num⟩
  · exact ⟨70, 45, 1, by norm_num⟩
  · exact ⟨91, 30, 1, by norm_num⟩
  · exact ⟨103, 12, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨95, 26, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨88, 33, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨94, 27, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨41, 56, 0, by norm_num⟩
  · exact ⟨103, 12, 1, by norm_num⟩
  · exact ⟨62, 49, 1, by norm_num⟩
  · exact ⟨95, 26, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨86, 35, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨97, 24, 0, by norm_num⟩
  · exact ⟨41, 56, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨56, 51, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨58, 51, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨104, 11, 0, by norm_num⟩
  · exact ⟨52, 53, 1, by norm_num⟩
  · exact ⟨98, 23, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨49, 54, 1, by norm_num⟩
  · exact ⟨89, 32, 2, by norm_num⟩
  · exact ⟨19, 60, 1, by norm_num⟩
  · exact ⟨83, 38, 0, by norm_num⟩
  · exact ⟨28, 59, 0, by norm_num⟩
  · exact ⟨104, 11, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨98, 23, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨106, 3, 0, by norm_num⟩
  · exact ⟨95, 26, 2, by norm_num⟩
  · exact ⟨83, 38, 1, by norm_num⟩
  · exact ⟨28, 59, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨106, 1, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨68, 47, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨104, 13, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨26, 59, 2, by norm_num⟩
  · exact ⟨82, 39, 1, by norm_num⟩
  · exact ⟨92, 31, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨94, 29, 0, by norm_num⟩
  · exact ⟨106, 5, 1, by norm_num⟩
  · exact ⟨35, 58, 1, by norm_num⟩
  · exact ⟨103, 16, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨89, 34, 0, by norm_num⟩
  · exact ⟨104, 11, 2, by norm_num⟩
  · exact ⟨101, 20, 0, by norm_num⟩
  · exact ⟨91, 32, 1, by norm_num⟩
  · exact ⟨94, 29, 1, by norm_num⟩
  · exact ⟨88, 35, 0, by norm_num⟩
  · exact ⟨25, 60, 0, by norm_num⟩
  · exact ⟨103, 16, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨107, 0, 0, by norm_num⟩
  · exact ⟨101, 20, 1, by norm_num⟩
  · exact ⟨107, 2, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨88, 35, 1, by norm_num⟩
  · exact ⟨106, 9, 0, by norm_num⟩
  · exact ⟨103, 2, 4, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨94, 27, 3, by norm_num⟩
  · exact ⟨107, 2, 1, by norm_num⟩
  · exact ⟨32, 59, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨79, 42, 0, by norm_num⟩
  · exact ⟨104, 13, 2, by norm_num⟩
  · exact ⟨104, 15, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨107, 6, 0, by norm_num⟩
  · exact ⟨56, 53, 0, by norm_num⟩
  · exact ⟨91, 32, 2, by norm_num⟩
  · exact ⟨50, 55, 0, by norm_num⟩
  · exact ⟨103, 18, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨106, 11, 0, by norm_num⟩
  · exact ⟨74, 45, 1, by norm_num⟩
  · exact ⟨107, 6, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨97, 24, 3, by norm_num⟩
  · exact ⟨50, 55, 1, by norm_num⟩
  · exact ⟨103, 18, 1, by norm_num⟩
  · exact ⟨107, 8, 0, by norm_num⟩
  · exact ⟨62, 51, 0, by norm_num⟩
  · exact ⟨101, 22, 0, by norm_num⟩
  · exact ⟨80, 41, 2, by norm_num⟩
  · exact ⟨107, 0, 2, by norm_num⟩
  · exact ⟨47, 56, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨104, 17, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨107, 8, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨101, 22, 1, by norm_num⟩
  · exact ⟨107, 4, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨95, 30, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨77, 44, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨107, 10, 0, by norm_num⟩
  · exact ⟨13, 62, 1, by norm_num⟩
  · exact ⟨97, 28, 0, by norm_num⟩
  · exact ⟨82, 41, 0, by norm_num⟩
  · exact ⟨55, 54, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨92, 33, 1, by norm_num⟩
  · exact ⟨98, 27, 0, by norm_num⟩
  · exact ⟨106, 13, 1, by norm_num⟩
  · exact ⟨107, 10, 1, by norm_num⟩
  · exact ⟨103, 20, 0, by norm_num⟩
  · exact ⟨97, 28, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨98, 27, 1, by norm_num⟩
  · exact ⟨88, 37, 0, by norm_num⟩
  · exact ⟨107, 8, 2, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨101, 22, 2, by norm_num⟩
  · exact ⟨100, 25, 0, by norm_num⟩
  · exact ⟨109, 0, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨109, 2, 0, by norm_num⟩
  · exact ⟨104, 19, 0, by norm_num⟩
  · exact ⟨88, 37, 1, by norm_num⟩
  · exact ⟨106, 15, 0, by norm_num⟩
  · exact ⟨46, 57, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨109, 4, 0, by norm_num⟩
  · exact ⟨109, 0, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨80, 43, 0, by norm_num⟩
  · exfalso; norm_num at h1
  · exfalso; norm_num at h1
  · exact ⟨106, 15, 1, by norm_num⟩
  · exfalso; norm_num at h1
  · exact ⟨4, 63, 1, by norm_num⟩
  · exact ⟨109, 4, 1, by norm_num⟩
  · exact ⟨109, 6, 0, by norm_num⟩
  · exact ⟨43, 58, 1, by norm_num⟩
  · exact ⟨80, 43, 1, by norm_num⟩
