import OMAReductions.R_Brocard_brocard_conjecture_R1

/-! # A checked finite range and parity split for the first half-square interval -/

namespace OMA.R_Brocard_brocard_conjecture_R1_H1_R1

private def intervalAt (x : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ x^2 < p ∧ p < x*(x+1)

private theorem checked_0 : ∀ i : Fin 16, intervalAt (2 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide⟩
  · exact ⟨29, by norm_num, by decide, by decide⟩
  · exact ⟨37, by norm_num, by decide, by decide⟩
  · exact ⟨53, by norm_num, by decide, by decide⟩
  · exact ⟨67, by norm_num, by decide, by decide⟩
  · exact ⟨83, by norm_num, by decide, by decide⟩
  · exact ⟨101, by norm_num, by decide, by decide⟩
  · exact ⟨127, by norm_num, by decide, by decide⟩
  · exact ⟨149, by norm_num, by decide, by decide⟩
  · exact ⟨173, by norm_num, by decide, by decide⟩
  · exact ⟨197, by norm_num, by decide, by decide⟩
  · exact ⟨227, by norm_num, by decide, by decide⟩
  · exact ⟨257, by norm_num, by decide, by decide⟩
  · exact ⟨293, by norm_num, by decide, by decide⟩

private theorem checked_1 : ∀ i : Fin 16, intervalAt (18 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨331, by norm_num, by decide, by decide⟩
  · exact ⟨367, by norm_num, by decide, by decide⟩
  · exact ⟨401, by norm_num, by decide, by decide⟩
  · exact ⟨443, by norm_num, by decide, by decide⟩
  · exact ⟨487, by norm_num, by decide, by decide⟩
  · exact ⟨541, by norm_num, by decide, by decide⟩
  · exact ⟨577, by norm_num, by decide, by decide⟩
  · exact ⟨631, by norm_num, by decide, by decide⟩
  · exact ⟨677, by norm_num, by decide, by decide⟩
  · exact ⟨733, by norm_num, by decide, by decide⟩
  · exact ⟨787, by norm_num, by decide, by decide⟩
  · exact ⟨853, by norm_num, by decide, by decide⟩
  · exact ⟨907, by norm_num, by decide, by decide⟩
  · exact ⟨967, by norm_num, by decide, by decide⟩
  · exact ⟨1031, by norm_num, by decide, by decide⟩
  · exact ⟨1091, by norm_num, by decide, by decide⟩

private theorem checked_2 : ∀ i : Fin 16, intervalAt (34 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨1163, by norm_num, by decide, by decide⟩
  · exact ⟨1229, by norm_num, by decide, by decide⟩
  · exact ⟨1297, by norm_num, by decide, by decide⟩
  · exact ⟨1373, by norm_num, by decide, by decide⟩
  · exact ⟨1447, by norm_num, by decide, by decide⟩
  · exact ⟨1523, by norm_num, by decide, by decide⟩
  · exact ⟨1601, by norm_num, by decide, by decide⟩
  · exact ⟨1693, by norm_num, by decide, by decide⟩
  · exact ⟨1777, by norm_num, by decide, by decide⟩
  · exact ⟨1861, by norm_num, by decide, by decide⟩
  · exact ⟨1949, by norm_num, by decide, by decide⟩
  · exact ⟨2027, by norm_num, by decide, by decide⟩
  · exact ⟨2129, by norm_num, by decide, by decide⟩
  · exact ⟨2213, by norm_num, by decide, by decide⟩
  · exact ⟨2309, by norm_num, by decide, by decide⟩
  · exact ⟨2411, by norm_num, by decide, by decide⟩

private theorem checked_3 : ∀ i : Fin 16, intervalAt (50 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨2503, by norm_num, by decide, by decide⟩
  · exact ⟨2609, by norm_num, by decide, by decide⟩
  · exact ⟨2707, by norm_num, by decide, by decide⟩
  · exact ⟨2819, by norm_num, by decide, by decide⟩
  · exact ⟨2917, by norm_num, by decide, by decide⟩
  · exact ⟨3037, by norm_num, by decide, by decide⟩
  · exact ⟨3137, by norm_num, by decide, by decide⟩
  · exact ⟨3251, by norm_num, by decide, by decide⟩
  · exact ⟨3371, by norm_num, by decide, by decide⟩
  · exact ⟨3491, by norm_num, by decide, by decide⟩
  · exact ⟨3607, by norm_num, by decide, by decide⟩
  · exact ⟨3727, by norm_num, by decide, by decide⟩
  · exact ⟨3847, by norm_num, by decide, by decide⟩
  · exact ⟨3989, by norm_num, by decide, by decide⟩
  · exact ⟨4099, by norm_num, by decide, by decide⟩
  · exact ⟨4229, by norm_num, by decide, by decide⟩

private theorem checked_4 : ∀ i : Fin 16, intervalAt (66 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨4357, by norm_num, by decide, by decide⟩
  · exact ⟨4493, by norm_num, by decide, by decide⟩
  · exact ⟨4637, by norm_num, by decide, by decide⟩
  · exact ⟨4783, by norm_num, by decide, by decide⟩
  · exact ⟨4903, by norm_num, by decide, by decide⟩
  · exact ⟨5051, by norm_num, by decide, by decide⟩
  · exact ⟨5189, by norm_num, by decide, by decide⟩
  · exact ⟨5333, by norm_num, by decide, by decide⟩
  · exact ⟨5477, by norm_num, by decide, by decide⟩
  · exact ⟨5639, by norm_num, by decide, by decide⟩
  · exact ⟨5779, by norm_num, by decide, by decide⟩
  · exact ⟨5939, by norm_num, by decide, by decide⟩
  · exact ⟨6089, by norm_num, by decide, by decide⟩
  · exact ⟨6247, by norm_num, by decide, by decide⟩
  · exact ⟨6421, by norm_num, by decide, by decide⟩
  · exact ⟨6563, by norm_num, by decide, by decide⟩

private theorem checked_5 : ∀ i : Fin 16, intervalAt (82 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨6733, by norm_num, by decide, by decide⟩
  · exact ⟨6899, by norm_num, by decide, by decide⟩
  · exact ⟨7057, by norm_num, by decide, by decide⟩
  · exact ⟨7229, by norm_num, by decide, by decide⟩
  · exact ⟨7411, by norm_num, by decide, by decide⟩
  · exact ⟨7573, by norm_num, by decide, by decide⟩
  · exact ⟨7753, by norm_num, by decide, by decide⟩
  · exact ⟨7927, by norm_num, by decide, by decide⟩
  · exact ⟨8101, by norm_num, by decide, by decide⟩
  · exact ⟨8287, by norm_num, by decide, by decide⟩
  · exact ⟨8467, by norm_num, by decide, by decide⟩
  · exact ⟨8663, by norm_num, by decide, by decide⟩
  · exact ⟨8837, by norm_num, by decide, by decide⟩
  · exact ⟨9029, by norm_num, by decide, by decide⟩
  · exact ⟨9221, by norm_num, by decide, by decide⟩
  · exact ⟨9413, by norm_num, by decide, by decide⟩

private theorem checked_6 : ∀ i : Fin 16, intervalAt (98 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨9613, by norm_num, by decide, by decide⟩
  · exact ⟨9803, by norm_num, by decide, by decide⟩
  · exact ⟨10007, by norm_num, by decide, by decide⟩
  · exact ⟨10211, by norm_num, by decide, by decide⟩
  · exact ⟨10427, by norm_num, by decide, by decide⟩
  · exact ⟨10613, by norm_num, by decide, by decide⟩
  · exact ⟨10831, by norm_num, by decide, by decide⟩
  · exact ⟨11027, by norm_num, by decide, by decide⟩
  · exact ⟨11239, by norm_num, by decide, by decide⟩
  · exact ⟨11467, by norm_num, by decide, by decide⟩
  · exact ⟨11677, by norm_num, by decide, by decide⟩
  · exact ⟨11887, by norm_num, by decide, by decide⟩
  · exact ⟨12101, by norm_num, by decide, by decide⟩
  · exact ⟨12323, by norm_num, by decide, by decide⟩
  · exact ⟨12547, by norm_num, by decide, by decide⟩
  · exact ⟨12781, by norm_num, by decide, by decide⟩

private theorem checked_7 : ∀ i : Fin 16, intervalAt (114 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨13001, by norm_num, by decide, by decide⟩
  · exact ⟨13229, by norm_num, by decide, by decide⟩
  · exact ⟨13457, by norm_num, by decide, by decide⟩
  · exact ⟨13691, by norm_num, by decide, by decide⟩
  · exact ⟨13931, by norm_num, by decide, by decide⟩
  · exact ⟨14173, by norm_num, by decide, by decide⟩
  · exact ⟨14401, by norm_num, by decide, by decide⟩
  · exact ⟨14653, by norm_num, by decide, by decide⟩
  · exact ⟨14887, by norm_num, by decide, by decide⟩
  · exact ⟨15131, by norm_num, by decide, by decide⟩
  · exact ⟨15377, by norm_num, by decide, by decide⟩
  · exact ⟨15629, by norm_num, by decide, by decide⟩
  · exact ⟨15877, by norm_num, by decide, by decide⟩
  · exact ⟨16139, by norm_num, by decide, by decide⟩
  · exact ⟨16411, by norm_num, by decide, by decide⟩
  · exact ⟨16649, by norm_num, by decide, by decide⟩

private theorem checked_8 : ∀ i : Fin 16, intervalAt (130 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨16901, by norm_num, by decide, by decide⟩
  · exact ⟨17167, by norm_num, by decide, by decide⟩
  · exact ⟨17431, by norm_num, by decide, by decide⟩
  · exact ⟨17707, by norm_num, by decide, by decide⟩
  · exact ⟨17957, by norm_num, by decide, by decide⟩
  · exact ⟨18229, by norm_num, by decide, by decide⟩
  · exact ⟨18503, by norm_num, by decide, by decide⟩
  · exact ⟨18773, by norm_num, by decide, by decide⟩
  · exact ⟨19051, by norm_num, by decide, by decide⟩
  · exact ⟨19333, by norm_num, by decide, by decide⟩
  · exact ⟨19603, by norm_num, by decide, by decide⟩
  · exact ⟨19889, by norm_num, by decide, by decide⟩
  · exact ⟨20173, by norm_num, by decide, by decide⟩
  · exact ⟨20477, by norm_num, by decide, by decide⟩
  · exact ⟨20743, by norm_num, by decide, by decide⟩
  · exact ⟨21031, by norm_num, by decide, by decide⟩

private theorem checked_9 : ∀ i : Fin 16, intervalAt (146 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨21317, by norm_num, by decide, by decide⟩
  · exact ⟨21611, by norm_num, by decide, by decide⟩
  · exact ⟨21911, by norm_num, by decide, by decide⟩
  · exact ⟨22229, by norm_num, by decide, by decide⟩
  · exact ⟨22501, by norm_num, by decide, by decide⟩
  · exact ⟨22807, by norm_num, by decide, by decide⟩
  · exact ⟨23117, by norm_num, by decide, by decide⟩
  · exact ⟨23417, by norm_num, by decide, by decide⟩
  · exact ⟨23719, by norm_num, by decide, by decide⟩
  · exact ⟨24029, by norm_num, by decide, by decide⟩
  · exact ⟨24337, by norm_num, by decide, by decide⟩
  · exact ⟨24659, by norm_num, by decide, by decide⟩
  · exact ⟨24967, by norm_num, by decide, by decide⟩
  · exact ⟨25301, by norm_num, by decide, by decide⟩
  · exact ⟨25601, by norm_num, by decide, by decide⟩
  · exact ⟨25931, by norm_num, by decide, by decide⟩

private theorem checked_10 : ∀ i : Fin 16, intervalAt (162 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨26249, by norm_num, by decide, by decide⟩
  · exact ⟨26573, by norm_num, by decide, by decide⟩
  · exact ⟨26903, by norm_num, by decide, by decide⟩
  · exact ⟨27239, by norm_num, by decide, by decide⟩
  · exact ⟨27581, by norm_num, by decide, by decide⟩
  · exact ⟨27893, by norm_num, by decide, by decide⟩
  · exact ⟨28229, by norm_num, by decide, by decide⟩
  · exact ⟨28571, by norm_num, by decide, by decide⟩
  · exact ⟨28901, by norm_num, by decide, by decide⟩
  · exact ⟨29243, by norm_num, by decide, by decide⟩
  · exact ⟨29587, by norm_num, by decide, by decide⟩
  · exact ⟨29947, by norm_num, by decide, by decide⟩
  · exact ⟨30293, by norm_num, by decide, by decide⟩
  · exact ⟨30631, by norm_num, by decide, by decide⟩
  · exact ⟨30977, by norm_num, by decide, by decide⟩
  · exact ⟨31333, by norm_num, by decide, by decide⟩

private theorem checked_11 : ∀ i : Fin 16, intervalAt (178 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨31687, by norm_num, by decide, by decide⟩
  · exact ⟨32051, by norm_num, by decide, by decide⟩
  · exact ⟨32401, by norm_num, by decide, by decide⟩
  · exact ⟨32771, by norm_num, by decide, by decide⟩
  · exact ⟨33149, by norm_num, by decide, by decide⟩
  · exact ⟨33493, by norm_num, by decide, by decide⟩
  · exact ⟨33857, by norm_num, by decide, by decide⟩
  · exact ⟨34231, by norm_num, by decide, by decide⟩
  · exact ⟨34603, by norm_num, by decide, by decide⟩
  · exact ⟨34981, by norm_num, by decide, by decide⟩
  · exact ⟨35353, by norm_num, by decide, by decide⟩
  · exact ⟨35729, by norm_num, by decide, by decide⟩
  · exact ⟨36107, by norm_num, by decide, by decide⟩
  · exact ⟨36493, by norm_num, by decide, by decide⟩
  · exact ⟨36871, by norm_num, by decide, by decide⟩
  · exact ⟨37253, by norm_num, by decide, by decide⟩

private theorem checked_12 : ∀ i : Fin 16, intervalAt (194 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨37643, by norm_num, by decide, by decide⟩
  · exact ⟨38039, by norm_num, by decide, by decide⟩
  · exact ⟨38431, by norm_num, by decide, by decide⟩
  · exact ⟨38821, by norm_num, by decide, by decide⟩
  · exact ⟨39209, by norm_num, by decide, by decide⟩
  · exact ⟨39607, by norm_num, by decide, by decide⟩
  · exact ⟨40009, by norm_num, by decide, by decide⟩
  · exact ⟨40423, by norm_num, by decide, by decide⟩
  · exact ⟨40813, by norm_num, by decide, by decide⟩
  · exact ⟨41213, by norm_num, by decide, by decide⟩
  · exact ⟨41617, by norm_num, by decide, by decide⟩
  · exact ⟨42043, by norm_num, by decide, by decide⟩
  · exact ⟨42437, by norm_num, by decide, by decide⟩
  · exact ⟨42853, by norm_num, by decide, by decide⟩
  · exact ⟨43271, by norm_num, by decide, by decide⟩
  · exact ⟨43691, by norm_num, by decide, by decide⟩

private theorem checked_13 : ∀ i : Fin 16, intervalAt (210 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨44101, by norm_num, by decide, by decide⟩
  · exact ⟨44531, by norm_num, by decide, by decide⟩
  · exact ⟨44953, by norm_num, by decide, by decide⟩
  · exact ⟨45377, by norm_num, by decide, by decide⟩
  · exact ⟨45817, by norm_num, by decide, by decide⟩
  · exact ⟨46229, by norm_num, by decide, by decide⟩
  · exact ⟨46663, by norm_num, by decide, by decide⟩
  · exact ⟨47093, by norm_num, by decide, by decide⟩
  · exact ⟨47527, by norm_num, by decide, by decide⟩
  · exact ⟨47963, by norm_num, by decide, by decide⟩
  · exact ⟨48407, by norm_num, by decide, by decide⟩
  · exact ⟨48847, by norm_num, by decide, by decide⟩
  · exact ⟨49297, by norm_num, by decide, by decide⟩
  · exact ⟨49739, by norm_num, by decide, by decide⟩
  · exact ⟨50177, by norm_num, by decide, by decide⟩
  · exact ⟨50627, by norm_num, by decide, by decide⟩

private theorem checked_14 : ∀ i : Fin 16, intervalAt (226 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨51109, by norm_num, by decide, by decide⟩
  · exact ⟨51539, by norm_num, by decide, by decide⟩
  · exact ⟨51991, by norm_num, by decide, by decide⟩
  · exact ⟨52453, by norm_num, by decide, by decide⟩
  · exact ⟨52901, by norm_num, by decide, by decide⟩
  · exact ⟨53377, by norm_num, by decide, by decide⟩
  · exact ⟨53831, by norm_num, by decide, by decide⟩
  · exact ⟨54293, by norm_num, by decide, by decide⟩
  · exact ⟨54767, by norm_num, by decide, by decide⟩
  · exact ⟨55229, by norm_num, by decide, by decide⟩
  · exact ⟨55697, by norm_num, by decide, by decide⟩
  · exact ⟨56171, by norm_num, by decide, by decide⟩
  · exact ⟨56659, by norm_num, by decide, by decide⟩
  · exact ⟨57131, by norm_num, by decide, by decide⟩
  · exact ⟨57601, by norm_num, by decide, by decide⟩
  · exact ⟨58099, by norm_num, by decide, by decide⟩

private theorem checked_15 : ∀ i : Fin 16, intervalAt (242 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨58567, by norm_num, by decide, by decide⟩
  · exact ⟨59051, by norm_num, by decide, by decide⟩
  · exact ⟨59539, by norm_num, by decide, by decide⟩
  · exact ⟨60029, by norm_num, by decide, by decide⟩
  · exact ⟨60521, by norm_num, by decide, by decide⟩
  · exact ⟨61027, by norm_num, by decide, by decide⟩
  · exact ⟨61507, by norm_num, by decide, by decide⟩
  · exact ⟨62003, by norm_num, by decide, by decide⟩
  · exact ⟨62501, by norm_num, by decide, by decide⟩
  · exact ⟨63029, by norm_num, by decide, by decide⟩
  · exact ⟨63521, by norm_num, by decide, by decide⟩
  · exact ⟨64013, by norm_num, by decide, by decide⟩
  · exact ⟨64553, by norm_num, by decide, by decide⟩
  · exact ⟨65027, by norm_num, by decide, by decide⟩
  · exact ⟨65537, by norm_num, by decide, by decide⟩
  · exact ⟨66067, by norm_num, by decide, by decide⟩

private theorem checked_16 : ∀ i : Fin 16, intervalAt (258 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨66569, by norm_num, by decide, by decide⟩
  · exact ⟨67103, by norm_num, by decide, by decide⟩
  · exact ⟨67601, by norm_num, by decide, by decide⟩
  · exact ⟨68141, by norm_num, by decide, by decide⟩
  · exact ⟨68659, by norm_num, by decide, by decide⟩
  · exact ⟨69191, by norm_num, by decide, by decide⟩
  · exact ⟨69697, by norm_num, by decide, by decide⟩
  · exact ⟨70229, by norm_num, by decide, by decide⟩
  · exact ⟨70769, by norm_num, by decide, by decide⟩
  · exact ⟨71293, by norm_num, by decide, by decide⟩
  · exact ⟨71837, by norm_num, by decide, by decide⟩
  · exact ⟨72367, by norm_num, by decide, by decide⟩
  · exact ⟨72901, by norm_num, by decide, by decide⟩
  · exact ⟨73453, by norm_num, by decide, by decide⟩
  · exact ⟨73999, by norm_num, by decide, by decide⟩
  · exact ⟨74531, by norm_num, by decide, by decide⟩

private theorem checked_17 : ∀ i : Fin 16, intervalAt (274 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨75079, by norm_num, by decide, by decide⟩
  · exact ⟨75629, by norm_num, by decide, by decide⟩
  · exact ⟨76207, by norm_num, by decide, by decide⟩
  · exact ⟨76733, by norm_num, by decide, by decide⟩
  · exact ⟨77291, by norm_num, by decide, by decide⟩
  · exact ⟨77849, by norm_num, by decide, by decide⟩
  · exact ⟨78401, by norm_num, by decide, by decide⟩
  · exact ⟨78977, by norm_num, by decide, by decide⟩
  · exact ⟨79531, by norm_num, by decide, by decide⟩
  · exact ⟨80107, by norm_num, by decide, by decide⟩
  · exact ⟨80657, by norm_num, by decide, by decide⟩
  · exact ⟨81233, by norm_num, by decide, by decide⟩
  · exact ⟨81799, by norm_num, by decide, by decide⟩
  · exact ⟨82373, by norm_num, by decide, by decide⟩
  · exact ⟨82963, by norm_num, by decide, by decide⟩
  · exact ⟨83537, by norm_num, by decide, by decide⟩

private theorem checked_18 : ∀ i : Fin 16, intervalAt (290 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨84121, by norm_num, by decide, by decide⟩
  · exact ⟨84691, by norm_num, by decide, by decide⟩
  · exact ⟨85297, by norm_num, by decide, by decide⟩
  · exact ⟨85853, by norm_num, by decide, by decide⟩
  · exact ⟨86441, by norm_num, by decide, by decide⟩
  · exact ⟨87037, by norm_num, by decide, by decide⟩
  · exact ⟨87623, by norm_num, by decide, by decide⟩
  · exact ⟨88211, by norm_num, by decide, by decide⟩
  · exact ⟨88807, by norm_num, by decide, by decide⟩
  · exact ⟨89413, by norm_num, by decide, by decide⟩
  · exact ⟨90001, by norm_num, by decide, by decide⟩
  · exact ⟨90617, by norm_num, by decide, by decide⟩
  · exact ⟨91229, by norm_num, by decide, by decide⟩
  · exact ⟨91811, by norm_num, by decide, by decide⟩
  · exact ⟨92419, by norm_num, by decide, by decide⟩
  · exact ⟨93047, by norm_num, by decide, by decide⟩

private theorem checked_19 : ∀ i : Fin 16, intervalAt (306 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨93637, by norm_num, by decide, by decide⟩
  · exact ⟨94253, by norm_num, by decide, by decide⟩
  · exact ⟨94873, by norm_num, by decide, by decide⟩
  · exact ⟨95483, by norm_num, by decide, by decide⟩
  · exact ⟨96137, by norm_num, by decide, by decide⟩
  · exact ⟨96731, by norm_num, by decide, by decide⟩
  · exact ⟨97367, by norm_num, by decide, by decide⟩
  · exact ⟨97973, by norm_num, by decide, by decide⟩
  · exact ⟨98597, by norm_num, by decide, by decide⟩
  · exact ⟨99233, by norm_num, by decide, by decide⟩
  · exact ⟨99859, by norm_num, by decide, by decide⟩
  · exact ⟨100493, by norm_num, by decide, by decide⟩
  · exact ⟨101141, by norm_num, by decide, by decide⟩
  · exact ⟨101771, by norm_num, by decide, by decide⟩
  · exact ⟨102407, by norm_num, by decide, by decide⟩
  · exact ⟨103043, by norm_num, by decide, by decide⟩

private theorem checked_20 : ∀ i : Fin 16, intervalAt (322 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨103687, by norm_num, by decide, by decide⟩
  · exact ⟨104347, by norm_num, by decide, by decide⟩
  · exact ⟨104987, by norm_num, by decide, by decide⟩
  · exact ⟨105649, by norm_num, by decide, by decide⟩
  · exact ⟨106277, by norm_num, by decide, by decide⟩
  · exact ⟨106937, by norm_num, by decide, by decide⟩
  · exact ⟨107599, by norm_num, by decide, by decide⟩
  · exact ⟨108247, by norm_num, by decide, by decide⟩
  · exact ⟨108907, by norm_num, by decide, by decide⟩
  · exact ⟨109567, by norm_num, by decide, by decide⟩
  · exact ⟨110233, by norm_num, by decide, by decide⟩
  · exact ⟨110899, by norm_num, by decide, by decide⟩
  · exact ⟨111577, by norm_num, by decide, by decide⟩
  · exact ⟨112237, by norm_num, by decide, by decide⟩
  · exact ⟨112901, by norm_num, by decide, by decide⟩
  · exact ⟨113591, by norm_num, by decide, by decide⟩

private theorem checked_21 : ∀ i : Fin 16, intervalAt (338 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨114259, by norm_num, by decide, by decide⟩
  · exact ⟨114941, by norm_num, by decide, by decide⟩
  · exact ⟨115601, by norm_num, by decide, by decide⟩
  · exact ⟨116293, by norm_num, by decide, by decide⟩
  · exact ⟨116969, by norm_num, by decide, by decide⟩
  · exact ⟨117659, by norm_num, by decide, by decide⟩
  · exact ⟨118343, by norm_num, by decide, by decide⟩
  · exact ⟨119027, by norm_num, by decide, by decide⟩
  · exact ⟨119723, by norm_num, by decide, by decide⟩
  · exact ⟨120413, by norm_num, by decide, by decide⟩
  · exact ⟨121123, by norm_num, by decide, by decide⟩
  · exact ⟨121843, by norm_num, by decide, by decide⟩
  · exact ⟨122501, by norm_num, by decide, by decide⟩
  · exact ⟨123203, by norm_num, by decide, by decide⟩
  · exact ⟨123911, by norm_num, by decide, by decide⟩
  · exact ⟨124633, by norm_num, by decide, by decide⟩

private theorem checked_22 : ∀ i : Fin 16, intervalAt (354 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨125329, by norm_num, by decide, by decide⟩
  · exact ⟨126031, by norm_num, by decide, by decide⟩
  · exact ⟨126739, by norm_num, by decide, by decide⟩
  · exact ⟨127453, by norm_num, by decide, by decide⟩
  · exact ⟨128173, by norm_num, by decide, by decide⟩
  · exact ⟨128903, by norm_num, by decide, by decide⟩
  · exact ⟨129607, by norm_num, by decide, by decide⟩
  · exact ⟨130337, by norm_num, by decide, by decide⟩
  · exact ⟨131059, by norm_num, by decide, by decide⟩
  · exact ⟨131771, by norm_num, by decide, by decide⟩
  · exact ⟨132499, by norm_num, by decide, by decide⟩
  · exact ⟨133241, by norm_num, by decide, by decide⟩
  · exact ⟨133963, by norm_num, by decide, by decide⟩
  · exact ⟨134699, by norm_num, by decide, by decide⟩
  · exact ⟨135427, by norm_num, by decide, by decide⟩
  · exact ⟨136163, by norm_num, by decide, by decide⟩

private theorem checked_23 : ∀ i : Fin 16, intervalAt (370 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨136943, by norm_num, by decide, by decide⟩
  · exact ⟨137653, by norm_num, by decide, by decide⟩
  · exact ⟨138389, by norm_num, by decide, by decide⟩
  · exact ⟨139133, by norm_num, by decide, by decide⟩
  · exact ⟨139883, by norm_num, by decide, by decide⟩
  · exact ⟨140627, by norm_num, by decide, by decide⟩
  · exact ⟨141397, by norm_num, by decide, by decide⟩
  · exact ⟨142151, by norm_num, by decide, by decide⟩
  · exact ⟨142897, by norm_num, by decide, by decide⟩
  · exact ⟨143651, by norm_num, by decide, by decide⟩
  · exact ⟨144407, by norm_num, by decide, by decide⟩
  · exact ⟨145177, by norm_num, by decide, by decide⟩
  · exact ⟨145931, by norm_num, by decide, by decide⟩
  · exact ⟨146701, by norm_num, by decide, by decide⟩
  · exact ⟨147457, by norm_num, by decide, by decide⟩
  · exact ⟨148229, by norm_num, by decide, by decide⟩

private theorem checked_24 : ∀ i : Fin 16, intervalAt (386 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨148997, by norm_num, by decide, by decide⟩
  · exact ⟨149771, by norm_num, by decide, by decide⟩
  · exact ⟨150551, by norm_num, by decide, by decide⟩
  · exact ⟨151337, by norm_num, by decide, by decide⟩
  · exact ⟨152111, by norm_num, by decide, by decide⟩
  · exact ⟨152897, by norm_num, by decide, by decide⟩
  · exact ⟨153689, by norm_num, by decide, by decide⟩
  · exact ⟨154459, by norm_num, by decide, by decide⟩
  · exact ⟨155251, by norm_num, by decide, by decide⟩
  · exact ⟨156041, by norm_num, by decide, by decide⟩
  · exact ⟨156817, by norm_num, by decide, by decide⟩
  · exact ⟨157627, by norm_num, by decide, by decide⟩
  · exact ⟨158407, by norm_num, by decide, by decide⟩
  · exact ⟨159209, by norm_num, by decide, by decide⟩
  · exact ⟨160001, by norm_num, by decide, by decide⟩
  · exact ⟨160807, by norm_num, by decide, by decide⟩

private theorem checked_25 : ∀ i : Fin 16, intervalAt (402 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨161611, by norm_num, by decide, by decide⟩
  · exact ⟨162413, by norm_num, by decide, by decide⟩
  · exact ⟨163223, by norm_num, by decide, by decide⟩
  · exact ⟨164039, by norm_num, by decide, by decide⟩
  · exact ⟨164837, by norm_num, by decide, by decide⟩
  · exact ⟨165653, by norm_num, by decide, by decide⟩
  · exact ⟨166471, by norm_num, by decide, by decide⟩
  · exact ⟨167309, by norm_num, by decide, by decide⟩
  · exact ⟨168109, by norm_num, by decide, by decide⟩
  · exact ⟨168937, by norm_num, by decide, by decide⟩
  · exact ⟨169751, by norm_num, by decide, by decide⟩
  · exact ⟨170579, by norm_num, by decide, by decide⟩
  · exact ⟨171401, by norm_num, by decide, by decide⟩
  · exact ⟨172243, by norm_num, by decide, by decide⟩
  · exact ⟨173059, by norm_num, by decide, by decide⟩
  · exact ⟨173891, by norm_num, by decide, by decide⟩

private theorem checked_26 : ∀ i : Fin 16, intervalAt (418 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨174737, by norm_num, by decide, by decide⟩
  · exact ⟨175573, by norm_num, by decide, by decide⟩
  · exact ⟨176401, by norm_num, by decide, by decide⟩
  · exact ⟨177257, by norm_num, by decide, by decide⟩
  · exact ⟨178091, by norm_num, by decide, by decide⟩
  · exact ⟨178931, by norm_num, by decide, by decide⟩
  · exact ⟨179779, by norm_num, by decide, by decide⟩
  · exact ⟨180629, by norm_num, by decide, by decide⟩
  · exact ⟨181499, by norm_num, by decide, by decide⟩
  · exact ⟨182333, by norm_num, by decide, by decide⟩
  · exact ⟨183191, by norm_num, by decide, by decide⟩
  · exact ⟨184043, by norm_num, by decide, by decide⟩
  · exact ⟨184901, by norm_num, by decide, by decide⟩
  · exact ⟨185767, by norm_num, by decide, by decide⟩
  · exact ⟨186629, by norm_num, by decide, by decide⟩
  · exact ⟨187507, by norm_num, by decide, by decide⟩

private theorem checked_27 : ∀ i : Fin 16, intervalAt (434 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨188359, by norm_num, by decide, by decide⟩
  · exact ⟨189229, by norm_num, by decide, by decide⟩
  · exact ⟨190097, by norm_num, by decide, by decide⟩
  · exact ⟨190979, by norm_num, by decide, by decide⟩
  · exact ⟨191861, by norm_num, by decide, by decide⟩
  · exact ⟨192737, by norm_num, by decide, by decide⟩
  · exact ⟨193601, by norm_num, by decide, by decide⟩
  · exact ⟨194483, by norm_num, by decide, by decide⟩
  · exact ⟨195389, by norm_num, by decide, by decide⟩
  · exact ⟨196271, by norm_num, by decide, by decide⟩
  · exact ⟨197137, by norm_num, by decide, by decide⟩
  · exact ⟨198031, by norm_num, by decide, by decide⟩
  · exact ⟨198929, by norm_num, by decide, by decide⟩
  · exact ⟨199811, by norm_num, by decide, by decide⟩
  · exact ⟨200713, by norm_num, by decide, by decide⟩
  · exact ⟨201611, by norm_num, by decide, by decide⟩

private theorem checked_28 : ∀ i : Fin 16, intervalAt (450 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨202519, by norm_num, by decide, by decide⟩
  · exact ⟨203417, by norm_num, by decide, by decide⟩
  · exact ⟨204311, by norm_num, by decide, by decide⟩
  · exact ⟨205211, by norm_num, by decide, by decide⟩
  · exact ⟨206123, by norm_num, by decide, by decide⟩
  · exact ⟨207029, by norm_num, by decide, by decide⟩
  · exact ⟨207941, by norm_num, by decide, by decide⟩
  · exact ⟨208877, by norm_num, by decide, by decide⟩
  · exact ⟨209767, by norm_num, by decide, by decide⟩
  · exact ⟨210709, by norm_num, by decide, by decide⟩
  · exact ⟨211619, by norm_num, by decide, by decide⟩
  · exact ⟨212557, by norm_num, by decide, by decide⟩
  · exact ⟨213449, by norm_num, by decide, by decide⟩
  · exact ⟨214373, by norm_num, by decide, by decide⟩
  · exact ⟨215297, by norm_num, by decide, by decide⟩
  · exact ⟨216233, by norm_num, by decide, by decide⟩

private theorem checked_29 : ∀ i : Fin 16, intervalAt (466 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨217157, by norm_num, by decide, by decide⟩
  · exact ⟨218107, by norm_num, by decide, by decide⟩
  · exact ⟨219031, by norm_num, by decide, by decide⟩
  · exact ⟨219971, by norm_num, by decide, by decide⟩
  · exact ⟨220901, by norm_num, by decide, by decide⟩
  · exact ⟨221849, by norm_num, by decide, by decide⟩
  · exact ⟨222787, by norm_num, by decide, by decide⟩
  · exact ⟨223747, by norm_num, by decide, by decide⟩
  · exact ⟨224677, by norm_num, by decide, by decide⟩
  · exact ⟨225629, by norm_num, by decide, by decide⟩
  · exact ⟨226601, by norm_num, by decide, by decide⟩
  · exact ⟨227531, by norm_num, by decide, by decide⟩
  · exact ⟨228509, by norm_num, by decide, by decide⟩
  · exact ⟨229459, by norm_num, by decide, by decide⟩
  · exact ⟨230431, by norm_num, by decide, by decide⟩
  · exact ⟨231367, by norm_num, by decide, by decide⟩

private theorem checked_30 : ∀ i : Fin 16, intervalAt (482 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨232333, by norm_num, by decide, by decide⟩
  · exact ⟨233293, by norm_num, by decide, by decide⟩
  · exact ⟨234259, by norm_num, by decide, by decide⟩
  · exact ⟨235231, by norm_num, by decide, by decide⟩
  · exact ⟨236207, by norm_num, by decide, by decide⟩
  · exact ⟨237173, by norm_num, by decide, by decide⟩
  · exact ⟨238151, by norm_num, by decide, by decide⟩
  · exact ⟨239137, by norm_num, by decide, by decide⟩
  · exact ⟨240101, by norm_num, by decide, by decide⟩
  · exact ⟨241093, by norm_num, by decide, by decide⟩
  · exact ⟨242069, by norm_num, by decide, by decide⟩
  · exact ⟨243073, by norm_num, by decide, by decide⟩
  · exact ⟨244043, by norm_num, by decide, by decide⟩
  · exact ⟨245029, by norm_num, by decide, by decide⟩
  · exact ⟨246017, by norm_num, by decide, by decide⟩
  · exact ⟨247031, by norm_num, by decide, by decide⟩

private theorem checked_31 : ∀ i : Fin 16, intervalAt (498 + i.val) := by
  intro i
  fin_cases i
  · exact ⟨248021, by norm_num, by decide, by decide⟩
  · exact ⟨249017, by norm_num, by decide, by decide⟩
  · exact ⟨250007, by norm_num, by decide, by decide⟩
  · exact ⟨251003, by norm_num, by decide, by decide⟩
  · exact ⟨252013, by norm_num, by decide, by decide⟩
  · exact ⟨253013, by norm_num, by decide, by decide⟩
  · exact ⟨254021, by norm_num, by decide, by decide⟩
  · exact ⟨255043, by norm_num, by decide, by decide⟩
  · exact ⟨256049, by norm_num, by decide, by decide⟩
  · exact ⟨257053, by norm_num, by decide, by decide⟩
  · exact ⟨258067, by norm_num, by decide, by decide⟩
  · exact ⟨259099, by norm_num, by decide, by decide⟩
  · exact ⟨260111, by norm_num, by decide, by decide⟩
  · exact ⟨261127, by norm_num, by decide, by decide⟩
  · exact ⟨262147, by norm_num, by decide, by decide⟩
  · exact ⟨263171, by norm_num, by decide, by decide⟩

private theorem checked_chunk (b : ℕ) (hb : b < 32) :
    ∀ i : Fin 16, intervalAt (2 + 16*b + i.val) := by
  interval_cases b
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31

private theorem initial (x : ℕ) (hl : 2 ≤ x) (hu : x ≤ 513) :
    ∃ p : ℕ, p.Prime ∧ x^2 < p ∧ p < x*(x+1) := by
  let b := (x-2)/16
  let i : Fin 16 := ⟨(x-2)%16, Nat.mod_lt _ (by decide)⟩
  have hb : b < 32 := by dsimp [b]; omega
  have he : 2+16*b+i.val=x := by dsimp [b,i]; omega
  have h := checked_chunk b hb i
  rw [he] at h
  exact h

/-- Above the verified range, an even square requires an odd offset. -/
def H1 : Prop := ∀ x : ℕ, 513 < x → Even x →
  ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime

/-- Above the verified range, an odd square requires a positive even offset. -/
def H2 : Prop := ∀ x : ℕ, 513 < x → Odd x →
  ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1.H1 := by
  intro he ho x hx
  by_cases hb : x ≤ 513
  · exact initial x hx hb
  have hlarge : 513 < x := by omega
  rw [Nat.mul_add, mul_one, pow_two]
  rcases Nat.even_or_odd x with hev | hod
  · obtain ⟨j,hj,hp⟩ := he x hlarge hev
    exact ⟨_, by simpa [pow_two] using hp, by omega, by omega⟩
  · obtain ⟨j,hj,hbound,hp⟩ := ho x hlarge hod
    exact ⟨_, by simpa [pow_two] using hp, by omega, by omega⟩

end OMA.R_Brocard_brocard_conjecture_R1_H1_R1
