import OMAReductions.R_oeis_a399669_R1

namespace OMA.A399669Certificate

private def Claim (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ¬ (2 * n - p).Prime ∧ (2 * n + 2 - p).Prime

-- The intervals keep each finite certificate small enough for kernel reduction.
private theorem block106 (n : ℕ) (hl : 106 ≤ n) (hu : n ≤ 125) :
    Claim n := by
  interval_cases n
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block126 (n : ℕ) (hl : 126 ≤ n) (hu : n ≤ 145) :
    Claim n := by
  interval_cases n
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨67, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block146 (n : ℕ) (hl : 146 ≤ n) (hu : n ≤ 165) :
    Claim n := by
  interval_cases n
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨79, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨31, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨109, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block166 (n : ℕ) (hl : 166 ≤ n) (hu : n ≤ 185) :
    Claim n := by
  interval_cases n
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨29, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨31, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block186 (n : ℕ) (hl : 186 ≤ n) (hu : n ≤ 205) :
    Claim n := by
  interval_cases n
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block206 (n : ℕ) (hl : 206 ≤ n) (hu : n ≤ 225) :
    Claim n := by
  interval_cases n
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨31, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block226 (n : ℕ) (hl : 226 ≤ n) (hu : n ≤ 245) :
    Claim n := by
  interval_cases n
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨31, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block246 (n : ℕ) (hl : 246 ≤ n) (hu : n ≤ 265) :
    Claim n := by
  interval_cases n
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨31, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block266 (n : ℕ) (hl : 266 ≤ n) (hu : n ≤ 285) :
    Claim n := by
  interval_cases n
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨43, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block286 (n : ℕ) (hl : 286 ≤ n) (hu : n ≤ 305) :
    Claim n := by
  interval_cases n
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨31, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨31, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block306 (n : ℕ) (hl : 306 ≤ n) (hu : n ≤ 325) :
    Claim n := by
  interval_cases n
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem block326 (n : ℕ) (hl : 326 ≤ n) (hu : n ≤ 345) :
    Claim n := by
  interval_cases n
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨43, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨19, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

theorem solve : OMA.R_oeis_a399669_R1.H1 := by
  intro n hn hlo
  by_cases h106 : n ≤ 125
  · exact block106 n (by omega) h106
  by_cases h126 : n ≤ 145
  · exact block126 n (by omega) h126
  by_cases h146 : n ≤ 165
  · exact block146 n (by omega) h146
  by_cases h166 : n ≤ 185
  · exact block166 n (by omega) h166
  by_cases h186 : n ≤ 205
  · exact block186 n (by omega) h186
  by_cases h206 : n ≤ 225
  · exact block206 n (by omega) h206
  by_cases h226 : n ≤ 245
  · exact block226 n (by omega) h226
  by_cases h246 : n ≤ 265
  · exact block246 n (by omega) h246
  by_cases h266 : n ≤ 285
  · exact block266 n (by omega) h266
  by_cases h286 : n ≤ 305
  · exact block286 n (by omega) h286
  by_cases h306 : n ≤ 325
  · exact block306 n (by omega) h306
  exact block326 n (by omega) hn

end OMA.A399669Certificate

theorem OMA.solution : OMA.R_oeis_a399669_R1.H1 :=
  OMA.A399669Certificate.solve
