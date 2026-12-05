import OMAReductions.R_oeis_a238646_R1
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.R_oeis_a238646_R1_H2_R1
open OMA.S_oeis_a238646

/-- Two distinct witnesses give the required count. -/
private theorem two (n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpn : p < n) (hqn : q < n) (hne : p ≠ q)
    (hrp : (squarefreeCount (n-p)).Prime) (hrq : (squarefreeCount (n-q)).Prime) :
    2 ≤ a n := by
  unfold a
  have hs : ({p,q} : Finset ℕ) ⊆ (Finset.range n).filter
      (fun r => r.Prime ∧ (squarefreeCount (n-r)).Prime) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn,hp,hrp⟩
    · have hr' := Finset.mem_singleton.mp hr
      subst r
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqn,hq,hrq⟩
  have hnot : p ∉ ({q} : Finset ℕ) := by simpa using hne
  simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hs

private theorem rank2 : (squarefreeCount 2).Prime := by
  have h : squarefreeCount 2 = 2 := by decide +kernel
  rw [h]
  norm_num

private theorem rank3 : (squarefreeCount 3).Prime := by
  have h : squarefreeCount 3 = 3 := by decide +kernel
  rw [h]
  norm_num

private theorem rank4 : (squarefreeCount 4).Prime := by
  have h : squarefreeCount 4 = 3 := by decide +kernel
  rw [h]
  norm_num

private theorem rank6 : (squarefreeCount 6).Prime := by
  have h : squarefreeCount 6 = 5 := by decide +kernel
  rw [h]
  norm_num

private theorem rank10 : (squarefreeCount 10).Prime := by
  have h : squarefreeCount 10 = 7 := by decide +kernel
  rw [h]
  norm_num

private theorem rank15 : (squarefreeCount 15).Prime := by
  have h : squarefreeCount 15 = 11 := by decide +kernel
  rw [h]
  norm_num

private theorem rank16 : (squarefreeCount 16).Prime := by
  have h : squarefreeCount 16 = 11 := by decide +kernel
  rw [h]
  norm_num

private theorem rank19 : (squarefreeCount 19).Prime := by
  have h : squarefreeCount 19 = 13 := by decide +kernel
  rw [h]
  norm_num

private theorem rank20 : (squarefreeCount 20).Prime := by
  have h : squarefreeCount 20 = 13 := by decide +kernel
  rw [h]
  norm_num

private theorem rank26 : (squarefreeCount 26).Prime := by
  have h : squarefreeCount 26 = 17 := by decide +kernel
  rw [h]
  norm_num

private theorem rank27 : (squarefreeCount 27).Prime := by
  have h : squarefreeCount 27 = 17 := by decide +kernel
  rw [h]
  norm_num

private theorem rank28 : (squarefreeCount 28).Prime := by
  have h : squarefreeCount 28 = 17 := by decide +kernel
  rw [h]
  norm_num

private theorem rank30 : (squarefreeCount 30).Prime := by
  have h : squarefreeCount 30 = 19 := by decide +kernel
  rw [h]
  norm_num

private theorem rank35 : (squarefreeCount 35).Prime := by
  have h : squarefreeCount 35 = 23 := by decide +kernel
  rw [h]
  norm_num

private theorem rank36 : (squarefreeCount 36).Prime := by
  have h : squarefreeCount 36 = 23 := by decide +kernel
  rw [h]
  norm_num

private theorem rank43 : (squarefreeCount 43).Prime := by
  have h : squarefreeCount 43 = 29 := by decide +kernel
  rw [h]
  norm_num

private theorem rank44 : (squarefreeCount 44).Prime := by
  have h : squarefreeCount 44 = 29 := by decide +kernel
  rw [h]
  norm_num

private theorem rank45 : (squarefreeCount 45).Prime := by
  have h : squarefreeCount 45 = 29 := by decide +kernel
  rw [h]
  norm_num

private theorem rank47 : (squarefreeCount 47).Prime := by
  have h : squarefreeCount 47 = 31 := by decide +kernel
  rw [h]
  norm_num

private theorem rank48 : (squarefreeCount 48).Prime := by
  have h : squarefreeCount 48 = 31 := by decide +kernel
  rw [h]
  norm_num

private theorem rank49 : (squarefreeCount 49).Prime := by
  have h : squarefreeCount 49 = 31 := by decide +kernel
  rw [h]
  norm_num

private theorem rank59 : (squarefreeCount 59).Prime := by
  have h : squarefreeCount 59 = 37 := by decide +kernel
  rw [h]
  norm_num

private theorem rank69 : (squarefreeCount 69).Prime := by
  have h : squarefreeCount 69 = 43 := by decide +kernel
  rw [h]
  norm_num

private theorem rank74 : (squarefreeCount 74).Prime := by
  have h : squarefreeCount 74 = 47 := by decide +kernel
  rw [h]
  norm_num

private theorem rank75 : (squarefreeCount 75).Prime := by
  have h : squarefreeCount 75 = 47 := by decide +kernel
  rw [h]
  norm_num

private theorem rank85 : (squarefreeCount 85).Prime := by
  have h : squarefreeCount 85 = 53 := by decide +kernel
  rw [h]
  norm_num

private theorem rank97 : (squarefreeCount 97).Prime := by
  have h : squarefreeCount 97 = 61 := by decide +kernel
  rw [h]
  norm_num

private theorem part0 (i : Fin 16) : 2 ≤ a (101+i.val) := by
  fin_cases i
  · exact two 101 97 73 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank28
  · exact two 102 83 67 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35
  · exact two 103 101 97 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 104 101 89 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 105 103 101 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 106 103 79 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27
  · exact two 107 103 101 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 108 89 73 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35
  · exact two 109 107 103 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 110 107 83 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27
  · exact two 111 109 107 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 112 109 97 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 113 109 107 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 114 79 71 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank43
  · exact two 115 113 109 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 116 113 101 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15

private theorem part1 (i : Fin 16) : 2 ≤ a (117+i.val) := by
  fin_cases i
  · exact two 117 113 107 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 118 103 83 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank35
  · exact two 119 113 109 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank10
  · exact two 120 101 73 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank47
  · exact two 121 101 73 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank20 rank48
  · exact two 122 107 103 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank19
  · exact two 123 113 107 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank16
  · exact two 124 109 97 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27
  · exact two 125 109 97 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank16 rank28
  · exact two 126 107 83 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank43
  · exact two 127 107 101 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank20 rank26
  · exact two 128 113 109 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank19
  · exact two 129 127 113 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank16
  · exact two 130 127 103 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27
  · exact two 131 127 103 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank28
  · exact two 132 113 97 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35

private theorem part2 (i : Fin 16) : 2 ≤ a (133+i.val) := by
  fin_cases i
  · exact two 133 131 127 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 134 131 107 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27
  · exact two 135 131 109 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank26
  · exact two 136 109 101 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank27 rank35
  · exact two 137 131 127 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank10
  · exact two 138 103 89 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank49
  · exact two 139 137 113 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank26
  · exact two 140 137 113 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27
  · exact two 141 139 137 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 142 139 127 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 143 139 137 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 144 109 101 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank43
  · exact two 145 139 109 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank36
  · exact two 146 131 127 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank19
  · exact two 147 137 131 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank16
  · exact two 148 113 103 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank45

private theorem part3 (i : Fin 16) : 2 ≤ a (149+i.val) := by
  fin_cases i
  · exact two 149 139 113 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank36
  · exact two 150 131 107 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank43
  · exact two 151 149 131 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank20
  · exact two 152 149 137 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 153 151 149 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 154 151 139 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 155 151 149 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 156 137 113 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank43
  · exact two 157 151 137 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank20
  · exact two 158 139 131 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank27
  · exact two 159 157 149 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank10
  · exact two 160 157 113 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank47
  · exact two 161 157 151 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 162 127 113 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank49
  · exact two 163 157 137 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank26
  · exact two 164 149 137 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27

private theorem part4 (i : Fin 16) : 2 ≤ a (165+i.val) := by
  fin_cases i
  · exact two 165 163 149 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank16
  · exact two 166 163 151 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 167 163 157 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 168 149 109 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank59
  · exact two 169 167 163 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 170 167 151 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank19
  · exact two 171 167 151 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank20
  · exact two 172 157 137 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank35
  · exact two 173 167 163 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank10
  · exact two 174 139 131 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank43
  · exact two 175 173 149 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank26
  · exact two 176 173 157 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank19
  · exact two 177 173 167 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 178 163 151 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27
  · exact two 179 173 163 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank16
  · exact two 180 137 131 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank43 rank49

private theorem part5 (i : Fin 16) : 2 ≤ a (181+i.val) := by
  fin_cases i
  · exact two 181 179 151 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank30
  · exact two 182 179 167 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 183 181 179 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 184 181 157 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27
  · exact two 185 181 179 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 186 167 151 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35
  · exact two 187 181 167 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank20
  · exact two 188 173 139 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank49
  · exact two 189 179 173 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank16
  · exact two 190 163 131 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank27 rank59
  · exact two 191 181 163 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank28
  · exact two 192 173 157 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35
  · exact two 193 191 173 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank20
  · exact two 194 191 179 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 195 193 191 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 196 193 181 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15

private theorem part6 (i : Fin 16) : 2 ≤ a (197+i.val) := by
  fin_cases i
  · exact two 197 193 191 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 198 179 163 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35
  · exact two 199 197 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 200 197 181 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank19
  · exact two 201 199 197 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 202 199 167 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank35
  · exact two 203 199 197 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 204 157 107 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank47 rank97
  · exact two 205 199 179 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank26
  · exact two 206 191 179 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27
  · exact two 207 197 191 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank16
  · exact two 208 193 181 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27
  · exact two 209 199 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank16
  · exact two 210 191 167 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank43
  · exact two 211 191 181 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank20 rank30
  · exact two 212 197 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank19

private theorem part7 (i : Fin 16) : 2 ≤ a (213+i.val) := by
  fin_cases i
  · exact two 213 211 197 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank16
  · exact two 214 211 199 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 215 211 199 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank16
  · exact two 216 197 181 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35
  · exact two 217 211 197 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank20
  · exact two 218 199 191 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank27
  · exact two 219 199 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank20 rank26
  · exact two 220 193 173 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank27 rank47
  · exact two 221 211 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank28
  · exact two 222 179 173 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank43 rank49
  · exact two 223 197 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank26 rank30
  · exact two 224 197 181 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank27 rank43
  · exact two 225 223 199 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank26
  · exact two 226 223 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 227 223 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank16
  · exact two 228 193 181 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank47

private theorem part8 (i : Fin 16) : 2 ≤ a (229+i.val) := by
  fin_cases i
  · exact two 229 227 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 230 227 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank19
  · exact two 231 229 227 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 232 229 197 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank35
  · exact two 233 229 227 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 234 199 191 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank43
  · exact two 235 233 229 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 236 233 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank43
  · exact two 237 233 227 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 238 223 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27
  · exact two 239 233 229 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank10
  · exact two 240 197 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank43 rank47
  · exact two 241 239 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank30
  · exact two 242 239 227 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 243 241 239 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 244 241 229 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15

private theorem part9 (i : Fin 16) : 2 ≤ a (245+i.val) := by
  fin_cases i
  · exact two 245 241 239 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 246 227 211 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35
  · exact two 247 241 227 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank20
  · exact two 248 233 229 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank19
  · exact two 249 239 233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank16
  · exact two 250 223 191 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank27 rank59
  · exact two 251 241 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank28
  · exact two 252 233 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank59
  · exact two 253 251 233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank20
  · exact two 254 251 239 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 255 251 239 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank16
  · exact two 256 241 229 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27
  · exact two 257 251 241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank16
  · exact two 258 239 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35
  · exact two 259 257 239 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank20
  · exact two 260 257 241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank19

private theorem part10 (i : Fin 16) : 2 ≤ a (261+i.val) := by
  fin_cases i
  · exact two 261 257 251 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 262 227 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank69
  · exact two 263 257 233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank30
  · exact two 264 229 179 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank85
  · exact two 265 263 239 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank26
  · exact two 266 263 251 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 267 263 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 268 241 233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank27 rank35
  · exact two 269 263 241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank28
  · exact two 270 251 227 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank43
  · exact two 271 269 251 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank20
  · exact two 272 269 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 273 271 269 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 274 271 239 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank35
  · exact two 275 271 269 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 276 257 241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35

private theorem part11 (i : Fin 16) : 2 ≤ a (277+i.val) := by
  fin_cases i
  · exact two 277 271 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank20
  · exact two 278 263 251 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27
  · exact two 279 277 269 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank10
  · exact two 280 277 233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank47
  · exact two 281 277 271 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 282 263 239 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank43
  · exact two 283 281 277 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 284 281 269 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 285 283 281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 286 283 271 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 287 283 281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 288 269 241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank47
  · exact two 289 283 269 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank20
  · exact two 290 271 263 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank27
  · exact two 291 281 271 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank20
  · exact two 292 277 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank35

private theorem part12 (i : Fin 16) : 2 ≤ a (293+i.val) := by
  fin_cases i
  · exact two 293 283 277 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank16
  · exact two 294 251 197 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank43 rank97
  · exact two 295 293 269 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank26
  · exact two 296 293 281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 297 293 281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank16
  · exact two 298 283 271 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27
  · exact two 299 293 283 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank16
  · exact two 300 281 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank43
  · exact two 301 281 271 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank20 rank30
  · exact two 302 283 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank45
  · exact two 303 293 283 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank20
  · exact two 304 277 269 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank27 rank35
  · exact two 305 277 269 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank28 rank36
  · exact two 306 271 263 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank43
  · exact two 307 281 277 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank26 rank30
  · exact two 308 293 281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank27

private theorem part13 (i : Fin 16) : 2 ≤ a (309+i.val) := by
  fin_cases i
  · exact two 309 307 293 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank16
  · exact two 310 307 283 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27
  · exact two 311 307 283 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank28
  · exact two 312 293 277 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank35
  · exact two 313 311 307 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 314 311 271 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank43
  · exact two 315 313 311 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 316 313 281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank35
  · exact two 317 313 311 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 318 283 271 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank47
  · exact two 319 317 313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 320 317 293 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27
  · exact two 321 317 311 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 322 307 277 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank45
  · exact two 323 317 313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank10
  · exact two 324 281 277 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank43 rank47

private theorem part14 (i : Fin 16) : 2 ≤ a (325+i.val) := by
  fin_cases i
  · exact two 325 281 277 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank44 rank48
  · exact two 326 311 307 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank19
  · exact two 327 317 311 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank16
  · exact two 328 313 293 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank35
  · exact two 329 313 293 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank16 rank36
  · exact two 330 311 283 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank47
  · exact two 331 311 283 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank20 rank48
  · exact two 332 317 313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank19
  · exact two 333 331 317 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank16
  · exact two 334 331 307 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27
  · exact two 335 331 307 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank28
  · exact two 336 317 293 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank19 rank43
  · exact two 337 331 317 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank20
  · exact two 338 311 293 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank27 rank45
  · exact two 339 337 313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank26
  · exact two 340 337 313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank27

private theorem part15 (i : Fin 16) : 2 ≤ a (341+i.val) := by
  fin_cases i
  · exact two 341 337 331 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank10
  · exact two 342 307 293 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank49
  · exact two 343 337 317 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank6 rank26
  · exact two 344 317 269 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank27 rank75
  · exact two 345 317 271 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank28 rank74
  · exact two 346 331 311 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank15 rank35
  · exact two 347 337 331 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank10 rank16
  · exact two 348 313 263 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank35 rank85
  · exact two 349 347 313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank36
  · exact two 350 347 331 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank19
  · exact two 351 349 347 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank4
  · exact two 352 349 337 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank15
  · exact two 353 349 347 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank4 rank6
  · exact two 354 311 307 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank43 rank47
  · exact two 355 353 349 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank2 rank6
  · exact two 356 353 337 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rank3 rank19

private theorem checked (n : ℕ) (hlo : 100 < n) (hhi : n ≤ 356) : 2 ≤ a n := by
  let q := (n-101)/16
  let j : Fin 16 := ⟨(n-101)%16,Nat.mod_lt _ (by decide)⟩
  have hq : q < 16 := by dsimp [q]; omega
  have he : n = 101+16*q+j.val := by dsimp [q,j]; omega
  revert he
  interval_cases q
  · intro he
    exact he.symm ▸ part0 j
  · intro he
    exact he.symm ▸ part1 j
  · intro he
    exact he.symm ▸ part2 j
  · intro he
    exact he.symm ▸ part3 j
  · intro he
    exact he.symm ▸ part4 j
  · intro he
    exact he.symm ▸ part5 j
  · intro he
    exact he.symm ▸ part6 j
  · intro he
    exact he.symm ▸ part7 j
  · intro he
    exact he.symm ▸ part8 j
  · intro he
    exact he.symm ▸ part9 j
  · intro he
    exact he.symm ▸ part10 j
  · intro he
    exact he.symm ▸ part11 j
  · intro he
    exact he.symm ▸ part12 j
  · intro he
    exact he.symm ▸ part13 j
  · intro he
    exact he.symm ▸ part14 j
  · intro he
    exact he.symm ▸ part15 j

/-- Odd inputs beyond the certified range have two prime witnesses. -/
def H1 : Prop := ∀ n : ℕ, 356 < n → n % 2 = 1 →
    ∃ p q : ℕ, p < n ∧ q < n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧
      (squarefreeCount (n-p)).Prime ∧ (squarefreeCount (n-q)).Prime

/-- The corresponding witness condition for even inputs. -/
def H2 : Prop := ∀ n : ℕ, 356 < n → n % 2 = 0 →
    ∃ p q : ℕ, p < n ∧ q < n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧
      (squarefreeCount (n-p)).Prime ∧ (squarefreeCount (n-q)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a238646_R1.H2 := by
  intro h1 h2 n hn
  by_cases hh : n ≤ 356
  · exact checked n hn hh
  have hw : ∃ p q : ℕ, p < n ∧ q < n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧
      (squarefreeCount (n-p)).Prime ∧ (squarefreeCount (n-q)).Prime := by
    by_cases h : n % 2 = 1
    · exact h1 n (by omega) h
    · exact h2 n (by omega) (by omega)
  obtain ⟨p,q,hp,hq,hne,hpp,hqp,hrp,hrq⟩ := hw
  exact two n p q hpp hqp hp hq hne hrp hrq

end OMA.R_oeis_a238646_R1_H2_R1

