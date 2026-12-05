import OMAReductions.R_OeisA231577_conjecture_R1

/-!
For 386 integers in [61, 480], supply an explicit positive summand and certify its
primality with norm_num. The remaining 34 integers in that range have larger witness primes
and form the first hypothesis. The second hypothesis covers 481 through 20000.
-/

namespace OMA.R_OeisA231577_conjecture_R1_H1_R1

open OeisA231577


set_option maxRecDepth 4000 in
private theorem block61 (n : ℕ) (h1 : 61 ≤ n) (h2 : n < 76) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 61 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 62 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 63 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 64 14 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 65 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 66 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 67 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 68 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 69 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 70 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 71 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 72 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 73 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 74 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 75 1 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block76 (n : ℕ) (h1 : 76 ≤ n) (h2 : n < 91) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 76 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 77 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 78 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 79 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 80 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 81 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 82 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 83 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 84 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 85 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 86 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 87 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 88 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 89 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 90 1 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block91 (n : ℕ) (h1 : 91 ≤ n) (h2 : n < 106) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 91 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 92 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 93 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 94 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 95 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 96 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 97 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 98 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 99 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 100 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 101 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 102 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 103 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 104 14 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 105 3 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block106 (n : ℕ) (h1 : 106 ≤ n) (h2 : n < 121) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 106 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 107 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 108 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 109 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 110 16 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 111 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 112 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 113 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 114 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 115 18 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 116 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 117 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 118 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 119 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 120 3 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block121 (n : ℕ) (h1 : 121 ≤ n) (h2 : n < 136) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 121 12 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 123 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 124 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 125 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 126 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 127 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 128 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 129 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 130 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 131 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 132 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 133 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 134 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 135 9 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block136 (n : ℕ) (h1 : 136 ≤ n) (h2 : n < 151) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 136 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 137 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 138 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 139 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 140 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 141 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 142 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 143 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 144 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 145 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 146 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 147 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 148 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 149 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 150 1 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block151 (n : ℕ) (h1 : 151 ≤ n) (h2 : n < 166) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 151 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 152 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 153 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 154 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 155 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 156 2 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 158 5 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 160 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 161 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 162 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 163 17 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 164 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 165 7 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block166 (n : ℕ) (h1 : 166 ≤ n) (h2 : n < 181) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 166 1 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 168 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 169 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 170 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 171 1 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 173 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 174 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 175 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 176 14 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 177 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 178 4 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 180 3 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block181 (n : ℕ) (h1 : 181 ≤ n) (h2 : n < 196) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 181 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 182 16 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 183 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 184 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 185 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 186 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 187 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 188 15 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 190 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 191 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 192 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 193 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 194 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 195 1 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block196 (n : ℕ) (h1 : 196 ≤ n) (h2 : n < 211) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 196 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 197 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 198 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 199 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 200 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 201 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 202 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 203 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 204 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 205 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 206 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 207 1 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 209 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 210 8 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block211 (n : ℕ) (h1 : 211 ≤ n) (h2 : n < 226) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 211 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 212 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 213 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 214 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 215 18 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 216 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 217 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 218 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 219 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 220 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 221 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 222 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 223 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 224 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 225 4 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block226 (n : ℕ) (h1 : 226 ≤ n) (h2 : n < 241) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 226 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 227 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 228 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 229 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 230 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 231 2 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 233 3 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 235 5 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 237 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 238 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 239 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 240 3 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block241 (n : ℕ) (h1 : 241 ≤ n) (h2 : n < 256) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 241 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 242 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 243 13 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 245 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 246 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 247 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 248 15 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 249 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 250 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 251 14 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 252 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 253 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 254 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 255 6 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block256 (n : ℕ) (h1 : 256 ≤ n) (h2 : n < 271) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 256 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 257 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 258 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 259 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 260 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 261 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 262 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 263 17 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 264 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 265 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 266 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 267 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 268 7 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 270 4 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block271 (n : ℕ) (h1 : 271 ≤ n) (h2 : n < 286) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 271 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 272 15 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 273 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 274 16 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 275 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 276 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 277 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 278 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 279 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 280 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 281 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 282 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 283 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 284 10 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)

set_option maxRecDepth 4000 in
private theorem block286 (n : ℕ) (h1 : 286 ≤ n) (h2 : n < 301) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 286 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 287 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 288 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 289 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 290 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 291 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 292 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 293 8 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 295 5 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 297 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 298 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 299 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 300 15 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block301 (n : ℕ) (h1 : 301 ≤ n) (h2 : n < 316) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 301 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 302 17 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 303 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 304 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 305 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 306 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 307 17 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 308 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 309 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 310 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 311 14 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 312 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 313 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 314 4 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)

set_option maxRecDepth 4000 in
private theorem block316 (n : ℕ) (h1 : 316 ≤ n) (h2 : n < 331) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 316 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 317 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 318 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 319 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 320 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 321 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 322 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 323 5 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 325 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 326 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 327 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 328 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 329 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 330 1 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block331 (n : ℕ) (h1 : 331 ≤ n) (h2 : n < 346) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 331 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 332 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 333 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 334 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 335 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 336 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 337 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 338 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 339 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 340 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 341 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 342 1 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 344 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 345 3 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block346 (n : ℕ) (h1 : 346 ≤ n) (h2 : n < 361) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 346 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 347 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 348 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 349 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 350 8 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 353 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 354 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 355 18 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 356 14 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 357 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 358 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 359 2 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)

set_option maxRecDepth 4000 in
private theorem block361 (n : ℕ) (h1 : 361 ≤ n) (h2 : n < 376) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 361 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 362 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 363 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 364 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 365 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 366 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 367 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 368 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 369 3 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 371 14 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 372 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 373 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 374 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 375 6 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block376 (n : ℕ) (h1 : 376 ≤ n) (h2 : n < 391) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 376 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 377 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 378 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 379 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 380 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 381 15 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 382 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 383 5 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 385 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 386 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 387 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 388 14 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 389 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 390 4 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block391 (n : ℕ) (h1 : 391 ≤ n) (h2 : n < 406) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 391 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 392 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 393 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 394 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 395 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 396 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 397 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 398 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 399 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 400 7 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 402 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 403 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 404 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 405 8 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block406 (n : ℕ) (h1 : 406 ≤ n) (h2 : n < 421) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 406 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 407 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 408 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 409 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 410 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 411 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 412 18 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 413 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 414 9 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 416 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 417 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 418 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 419 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 420 7 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block421 (n : ℕ) (h1 : 421 ≤ n) (h2 : n < 436) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 422 4 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 424 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 425 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 426 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 427 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 428 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 429 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 430 1 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 432 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 433 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 434 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 435 1 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block436 (n : ℕ) (h1 : 436 ≤ n) (h2 : n < 451) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 436 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 437 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 438 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 439 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 440 18 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 441 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 442 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 443 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 444 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 445 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 446 4 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 447 13 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 448 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 449 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 450 1 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block451 (n : ℕ) (h1 : 451 ≤ n) (h2 : n < 466) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 451 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 452 10 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 453 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 454 12 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 455 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 456 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 457 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 458 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 459 9 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 460 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 461 8 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 463 5 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 464 2 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 465 3 (by decide) (by decide) (by norm_num))

set_option maxRecDepth 4000 in
private theorem block466 (n : ℕ) (h1 : 466 ≤ n) (h2 : n < 481) :
    0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] := by
  interval_cases n
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 466 1 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 468 7 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 469 8 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 470 4 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 473 11 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 474 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 475 1 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 476 6 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 477 3 (by decide) (by decide) (by norm_num))
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 478 13 (by decide) (by decide) (by norm_num))
  · exact Or.inr (by decide)
  · exact Or.inl (OMA.R_OeisA231577_conjecture_R1.pos_of 480 18 (by decide) (by decide) (by norm_num))

def H1 : Prop :=
  ∀ n : ℕ, n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 480 < n → n ≤ 20000 → 0 < a n

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_OeisA231577_conjecture_R1.H1 := by
  intro large tail n hlo hhi
  by_cases htail : 480 < n
  · exact tail n htail hhi
  suffices h : 0 < a n ∨ n ∈ [122, 157, 159, 167, 172, 179, 189, 208, 232, 234, 236, 244, 269, 285, 294, 296, 315, 324, 343, 351, 352, 360, 370, 384, 401, 415, 421, 423, 431, 462, 467, 471, 472, 479] by
    rcases h with h | h
    · exact h
    · exact large n h
  by_cases h76 : n < 76
  · exact block61 n (by omega) h76
  by_cases h91 : n < 91
  · exact block76 n (by omega) h91
  by_cases h106 : n < 106
  · exact block91 n (by omega) h106
  by_cases h121 : n < 121
  · exact block106 n (by omega) h121
  by_cases h136 : n < 136
  · exact block121 n (by omega) h136
  by_cases h151 : n < 151
  · exact block136 n (by omega) h151
  by_cases h166 : n < 166
  · exact block151 n (by omega) h166
  by_cases h181 : n < 181
  · exact block166 n (by omega) h181
  by_cases h196 : n < 196
  · exact block181 n (by omega) h196
  by_cases h211 : n < 211
  · exact block196 n (by omega) h211
  by_cases h226 : n < 226
  · exact block211 n (by omega) h226
  by_cases h241 : n < 241
  · exact block226 n (by omega) h241
  by_cases h256 : n < 256
  · exact block241 n (by omega) h256
  by_cases h271 : n < 271
  · exact block256 n (by omega) h271
  by_cases h286 : n < 286
  · exact block271 n (by omega) h286
  by_cases h301 : n < 301
  · exact block286 n (by omega) h301
  by_cases h316 : n < 316
  · exact block301 n (by omega) h316
  by_cases h331 : n < 331
  · exact block316 n (by omega) h331
  by_cases h346 : n < 346
  · exact block331 n (by omega) h346
  by_cases h361 : n < 361
  · exact block346 n (by omega) h361
  by_cases h376 : n < 376
  · exact block361 n (by omega) h376
  by_cases h391 : n < 391
  · exact block376 n (by omega) h391
  by_cases h406 : n < 406
  · exact block391 n (by omega) h406
  by_cases h421 : n < 421
  · exact block406 n (by omega) h421
  by_cases h436 : n < 436
  · exact block421 n (by omega) h436
  by_cases h451 : n < 451
  · exact block436 n (by omega) h451
  by_cases h466 : n < 466
  · exact block451 n (by omega) h466
  exact block466 n (by omega) (by omega)

end OMA.R_OeisA231577_conjecture_R1_H1_R1
