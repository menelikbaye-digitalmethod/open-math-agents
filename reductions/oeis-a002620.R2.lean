import OMAStatements.S_oeis_a002620

/-!
# Reduction oeis-a002620.R2: the Oppermann halves from m = 300 on

A002620: quarter-squares. `a (2m) = m^2`, `a (2m+1) = m^2 + m`, `a (2m+2) = (m+1)^2`, so the
target `a n < p < a (n+1)` is the two halves of Oppermann. This splits off the finite base
`m < 300` (proved here by explicit prime witnesses) and leaves the open halves for `m >= 300`.
-/

namespace OMA.R_oeis_a002620_R2

open OMA.S_oeis_a002620

/-- Oppermann on the left half of the interval between consecutive squares, for m >= 300. -/
def H1 : Prop := ∀ m : ℕ, 300 ≤ m → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m

/-- Oppermann on the right half of the interval between consecutive squares, for m >= 300. -/
def H2 : Prop := ∀ m : ℕ, 300 ≤ m → ∃ p : ℕ, p.Prime ∧ m * m + m < p ∧ p < (m + 1) * (m + 1)

/-- The quarter-squares at even indices are the squares. -/
lemma a_two_mul (m : ℕ) : a (2 * m) = m * m := by
  simp only [OMA.S_oeis_a002620.a]
  ring_nf
  omega

/-- The quarter-squares at odd indices are the pronic numbers. -/
lemma a_two_mul_add_one (m : ℕ) : a (2 * m + 1) = m * m + m := by
  simp only [OMA.S_oeis_a002620.a]
  ring_nf
  omega

/-- The quarter-square two steps past an odd index is the next square. -/
lemma a_two_mul_add_two (m : ℕ) : a (2 * m + 2) = (m + 1) * (m + 1) := by
  simp only [OMA.S_oeis_a002620.a]
  ring_nf
  omega

/-- Left half, finite base m < 300, by explicit prime witnesses. -/
lemma baseL : ∀ m : ℕ, 2 ≤ m → m < 300 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  intro m hm2 hm300
  interval_cases m
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2707, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2819, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2917, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3037, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3371, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3989, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4783, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4903, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5189, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5639, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5779, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5939, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6247, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6899, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7057, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7573, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7927, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8837, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9221, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9413, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9803, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12323, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12781, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13001, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16139, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16649, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17707, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17957, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19603, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22807, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23417, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26573, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26903, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27581, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27893, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31687, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32771, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34603, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34981, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35729, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37253, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39209, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40813, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42043, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45817, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47527, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47963, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48407, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50177, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52453, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61507, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨64013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨64553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65537, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66067, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68141, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71837, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73453, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨75079, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨75629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨76207, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨76733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77849, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨80107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨80657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨81233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨81799, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82963, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83537, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84121, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨87037, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨87623, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨88211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨88807, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89413, by norm_num, by norm_num, by norm_num⟩

/-- Right half, finite base m < 300, by explicit prime witnesses. -/
lemma baseR : ∀ m : ℕ, 1 ≤ m → m < 300 → ∃ p : ℕ, p.Prime ∧ m * m + m < p ∧ p < (m + 1) * (m + 1) := by
  intro m hm1 hm300
  interval_cases m
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1483, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3083, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3671, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3793, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4177, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4561, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4703, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5261, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5407, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6323, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7841, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8191, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10303, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10513, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13121, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13807, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14533, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16519, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17033, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19183, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19463, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20023, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20323, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22651, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22961, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25763, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26083, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26407, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26737, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28057, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28393, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29077, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30803, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32957, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33679, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34057, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34807, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35159, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35533, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37057, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41413, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41843, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43891, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44351, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45161, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46441, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48623, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49957, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53147, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54059, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55001, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55469, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56417, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56891, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59791, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60763, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61261, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62273, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨64271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨64781, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨66841, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67343, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68909, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71023, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨75353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨75913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨76463, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78121, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨80387, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨80953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨81517, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83813, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84391, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86143, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨86743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨87323, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨87917, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨88513, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89753, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002620.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := he
    have h2m : 2 ≤ m := by omega
    by_cases hm : m < 300
    · rw [show m + m = 2 * m by omega, a_two_mul, a_two_mul_add_one]
      exact baseL m h2m hm
    · push_neg at hm
      obtain ⟨p, hp, hlt, hgt⟩ := h1 m hm
      rw [show m + m = 2 * m by omega, a_two_mul, a_two_mul_add_one]
      exact ⟨p, hp, hlt, hgt⟩
  · obtain ⟨m, rfl⟩ := ho
    have h1m : 1 ≤ m := by omega
    by_cases hm : m < 300
    · rw [a_two_mul_add_one, show (2 * m + 1) + 1 = 2 * m + 2 by omega, a_two_mul_add_two]
      exact baseR m h1m hm
    · push_neg at hm
      obtain ⟨p, hp, hlt, hgt⟩ := h2 m hm
      rw [a_two_mul_add_one, show (2 * m + 1) + 1 = 2 * m + 2 by omega, a_two_mul_add_two]
      exact ⟨p, hp, hlt, hgt⟩

end OMA.R_oeis_a002620_R2
