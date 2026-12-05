import OMAReductions.R_oeis_a155860_R1

namespace OMA.A155860Certificate

private def Claim (n : ℕ) : Prop :=
  ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ p + 2 ^ x + 3 * 2 ^ y = n

private theorem block11 (n : ℕ) (hl : 11 ≤ n) (hu : n ≤ 26) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 5 ≤ m := by omega
  have hu' : m ≤ 12 := by omega
  interval_cases m
  · exact ⟨3, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨5, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨7, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨11, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨13, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨13, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨17, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block27 (n : ℕ) (hl : 27 ≤ n) (hu : n ≤ 42) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 13 ≤ m := by omega
  have hu' : m ≤ 20 := by omega
  interval_cases m
  · exact ⟨19, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨23, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨19, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨19, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨29, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨31, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨31, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block43 (n : ℕ) (hl : 43 ≤ n) (hu : n ≤ 58) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 21 ≤ m := by omega
  have hu' : m ≤ 28 := by omega
  interval_cases m
  · exact ⟨29, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨37, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨37, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨41, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨43, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 1, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨47, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨43, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block59 (n : ℕ) (hl : 59 ≤ n) (hu : n ≤ 74) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 29 ≤ m := by omega
  have hu' : m ≤ 36 := by omega
  interval_cases m
  · exact ⟨43, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨53, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨37, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨37, 2, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨59, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨61, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨61, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨59, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block75 (n : ℕ) (hl : 75 ≤ n) (hu : n ≤ 90) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 37 ≤ m := by omega
  have hu' : m ≤ 44 := by omega
  interval_cases m
  · exact ⟨67, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨67, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨71, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨73, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨73, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨71, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨79, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨79, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block91 (n : ℕ) (hl : 91 ≤ n) (hu : n ≤ 106) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 45 ≤ m := by omega
  have hu' : m ≤ 52 := by omega
  interval_cases m
  · exact ⟨83, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨79, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨79, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨89, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨73, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 1, 5, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨89, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨97, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block107 (n : ℕ) (hl : 107 ≤ n) (hu : n ≤ 122) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 53 ≤ m := by omega
  have hu' : m ≤ 60 := by omega
  interval_cases m
  · exact ⟨97, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨101, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨103, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨103, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨107, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨109, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨109, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨113, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block123 (n : ℕ) (hl : 123 ≤ n) (hu : n ≤ 138) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 61 ≤ m := by omega
  have hu' : m ≤ 68 := by omega
  interval_cases m
  · exact ⟨109, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨109, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨113, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨103, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨103, 2, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨107, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨127, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨127, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block139 (n : ℕ) (hl : 139 ≤ n) (hu : n ≤ 154) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 69 ≤ m := by omega
  have hu' : m ≤ 76 := by omega
  interval_cases m
  · exact ⟨131, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨127, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨127, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨137, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨139, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨139, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨137, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨139, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block155 (n : ℕ) (hl : 155 ≤ n) (hu : n ≤ 170) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 77 ≤ m := by omega
  have hu' : m ≤ 84 := by omega
  interval_cases m
  · exact ⟨139, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨149, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨151, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨151, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨149, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨157, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨157, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨71, 1, 5, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block171 (n : ℕ) (hl : 171 ≤ n) (hu : n ≤ 186) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 85 ≤ m := by omega
  have hu' : m ≤ 92 := by omega
  interval_cases m
  · exact ⟨163, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨163, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨167, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨163, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨163, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨173, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨157, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨157, 2, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block187 (n : ℕ) (hl : 187 ≤ n) (hu : n ≤ 202) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 93 ≤ m := by omega
  have hu' : m ≤ 100 := by omega
  interval_cases m
  · exact ⟨179, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨181, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨181, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨179, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨181, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨3, 1, 6, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨191, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨193, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block203 (n : ℕ) (hl : 203 ≤ n) (hu : n ≤ 218) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 101 ≤ m := by omega
  have hu' : m ≤ 108 := by omega
  interval_cases m
  · exact ⟨193, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨197, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨199, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨199, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨197, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨199, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨199, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨191, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block219 (n : ℕ) (hl : 219 ≤ n) (hu : n ≤ 234) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 109 ≤ m := by omega
  have hu' : m ≤ 116 := by omega
  interval_cases m
  · exact ⟨211, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨211, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨197, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨211, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨211, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨179, 1, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨223, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨223, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block235 (n : ℕ) (hl : 235 ≤ n) (hu : n ≤ 250) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 117 ≤ m := by omega
  have hu' : m ≤ 124 := by omega
  interval_cases m
  · exact ⟨227, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨229, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨229, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨233, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨229, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨229, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨239, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨241, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block251 (n : ℕ) (hl : 251 ≤ n) (hu : n ≤ 266) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 125 ≤ m := by omega
  have hu' : m ≤ 132 := by omega
  interval_cases m
  · exact ⟨241, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨239, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨241, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨241, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨251, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨211, 1, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨211, 2, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨257, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block267 (n : ℕ) (hl : 267 ≤ n) (hu : n ≤ 282) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 133 ≤ m := by omega
  have hu' : m ≤ 140 := by omega
  interval_cases m
  · exact ⟨241, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨241, 2, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨263, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨223, 1, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨223, 2, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨269, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨271, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨271, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block283 (n : ℕ) (hl : 283 ≤ n) (hu : n ≤ 298) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 141 ≤ m := by omega
  have hu' : m ≤ 148 := by omega
  interval_cases m
  · exact ⟨269, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨277, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨277, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨281, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨283, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨283, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨281, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ⟨283, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

private theorem block299 (n : ℕ) (hl : 299 ≤ n) (hu : n ≤ 300) (odd : Odd n) : Claim n := by
  obtain ⟨m, rfl⟩ := odd
  have hl' : 149 ≤ m := by omega
  have hu' : m ≤ 149 := by omega
  interval_cases m
  · exact ⟨283, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

theorem bounded : OMA.R_oeis_a155860_R1.H1 := by
  intro n hi odd lo
  obtain h11 | h27 | h43 | h59 | h75 | h91 | h107 | h123 | h139 | h155 | h171 | h187 | h203 | h219 | h235 | h251 | h267 | h283 | h299 :
    (11 ≤ n ∧ n ≤ 26) ∨ (27 ≤ n ∧ n ≤ 42) ∨ (43 ≤ n ∧ n ≤ 58) ∨ (59 ≤ n ∧ n ≤ 74) ∨ (75 ≤ n ∧ n ≤ 90) ∨ (91 ≤ n ∧ n ≤ 106) ∨ (107 ≤ n ∧ n ≤ 122) ∨ (123 ≤ n ∧ n ≤ 138) ∨ (139 ≤ n ∧ n ≤ 154) ∨ (155 ≤ n ∧ n ≤ 170) ∨ (171 ≤ n ∧ n ≤ 186) ∨ (187 ≤ n ∧ n ≤ 202) ∨ (203 ≤ n ∧ n ≤ 218) ∨ (219 ≤ n ∧ n ≤ 234) ∨ (235 ≤ n ∧ n ≤ 250) ∨ (251 ≤ n ∧ n ≤ 266) ∨ (267 ≤ n ∧ n ≤ 282) ∨ (283 ≤ n ∧ n ≤ 298) ∨ (299 ≤ n ∧ n ≤ 300) := by omega
  · exact block11 n h11.1 h11.2 odd
  · exact block27 n h27.1 h27.2 odd
  · exact block43 n h43.1 h43.2 odd
  · exact block59 n h59.1 h59.2 odd
  · exact block75 n h75.1 h75.2 odd
  · exact block91 n h91.1 h91.2 odd
  · exact block107 n h107.1 h107.2 odd
  · exact block123 n h123.1 h123.2 odd
  · exact block139 n h139.1 h139.2 odd
  · exact block155 n h155.1 h155.2 odd
  · exact block171 n h171.1 h171.2 odd
  · exact block187 n h187.1 h187.2 odd
  · exact block203 n h203.1 h203.2 odd
  · exact block219 n h219.1 h219.2 odd
  · exact block235 n h235.1 h235.2 odd
  · exact block251 n h251.1 h251.2 odd
  · exact block267 n h267.1 h267.2 odd
  · exact block283 n h283.1 h283.2 odd
  · exact block299 n h299.1 h299.2 odd

end OMA.A155860Certificate

theorem OMA.solution : OMA.R_oeis_a155860_R1.H1 := OMA.A155860Certificate.bounded
